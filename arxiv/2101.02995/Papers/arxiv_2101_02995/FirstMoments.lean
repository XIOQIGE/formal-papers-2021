module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bethany Austhof, Patrick Bennett, and Nick
   Christo, "The Set of Ratios of Derangements to Permutations in Digraphs is Dense in $[0,1/2]$",
   arXiv:2101.02995 (arXiv:2101.02995v1), https://arxiv.org/abs/2101.02995, published in The
   Electronic Journal of Combinatorics (2022), DOI: https://doi.org/10.37236/10293.
   Original paper copyright (c) 2021-2022 Bethany Austhof, Patrick Bennett, Nick Christo, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5,
   Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied.
   See README.md.
-/

public import Papers.arxiv_2101_02995.AnalyticEstimates
public import Papers.arxiv_2101_02995.RandomSubgraph

/-!
# First Moments of Derangements and Permutations in $G_{k,\ell}(m)$

Asymptotics of the first moments $\mathbb{E}[X]$ and $\mathbb{E}[Y]$ for the random $m$-arc
subgraph $G_{k,\ell}(m)$ of the directed cycle blow-up $D_{k,\ell}$ with
$m = \lfloor p k^2 \ell \rfloor$, $0 < p < 1$, and fixed $\ell \ge 2$.

## Main declarations

- `edgeCount`, `edgeCount_def`, `edgeCount_zero_left`,
  `edgeCount_zero_right`, `edgeCount_le_real`, `sub_one_lt_edgeCount`,
  `edgeCount_le`, `mul_le_edgeCount`, `eventually_le_edgeCount`.
- `firstMomentScale`, `firstMomentScale_def`, `firstMomentScale_pos`.
- `unifExpect_derangementRV_le_permRV`, `unifExpect_derangementRV_pos`,
  `unifExpect_permRV_pos`.
- `choose_edgeCount_sub_div_choose_le_pow`,
  `choose_edgeCount_sub_div_choose_eq_mul_exp`,
  `choose_edgeCount_sub_div_choose_approx`.
- `unifExpect_derangementRV_tendsto`, `unifExpect_permRV_sum_exp_error`,
  `unifExpect_permRV_sqrt_split`, `unifExpect_permRV_tendsto`,
  `unifExpect_derangementRV_div_permRV_tendsto`,
  `eventually_unifExpect_derangementRV_ge`, `eventually_unifExpect_permRV_ge`.

## Source correspondence

- `01_05_21.tex` (`arXiv:2101.02995v1`, Section 2.2.1,
  lines 303–345):
  - Edge count $m = \lfloor p k^2 \ell \rfloor$ and normalizing scale: `edgeCount`,
    `firstMomentScale`.
  - `\label{eqn:EX}`: `unifExpect_derangementRV_tendsto`.
  - `\label{eqn:EY1}`: `unifExpect_permRV_sum_exp_error`.
  - `\label{eqn:EY2}`: `unifExpect_permRV_sqrt_split`.
  - `\label{eqn:EY}`: `unifExpect_permRV_tendsto`.
  - Expected ratio $\mathbb{E}[X] / \mathbb{E}[Y] \to 1 / f_\ell(1/p)$:
    `unifExpect_derangementRV_div_permRV_tendsto`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_02995

/-! ### Edge Count and Normalizing Scale -/

/-- The canonical arc count `m = ⌊p * k^2 * ℓ⌋` for the random subgraph `G_{k, ℓ}(m)`. -/
noncomputable def edgeCount (p : ℝ) (k ℓ : ℕ) : ℕ :=
  Nat.floor (p * (k : ℝ) ^ 2 * (ℓ : ℝ))

/-- Definitional unfolding of `edgeCount`. -/
lemma edgeCount_def (p : ℝ) (k ℓ : ℕ) :
    edgeCount p k ℓ = Nat.floor (p * (k : ℝ) ^ 2 * (ℓ : ℝ)) := rfl

@[simp]
theorem edgeCount_zero_left (p : ℝ) (ℓ : ℕ) : edgeCount p 0 ℓ = 0 := by
  simp [edgeCount_def]

@[simp]
theorem edgeCount_zero_right (p : ℝ) (k : ℕ) : edgeCount p k 0 = 0 := by
  simp [edgeCount_def]

/-- Real upper bound `(edgeCount p k ℓ : ℝ) ≤ p * k^2 * ℓ` for `0 ≤ p`. -/
theorem edgeCount_le_real {p : ℝ} (hp : 0 ≤ p) (k ℓ : ℕ) :
    (edgeCount p k ℓ : ℝ) ≤ p * (k : ℝ) ^ 2 * (ℓ : ℝ) := by
  rw [edgeCount_def]
  exact Nat.floor_le (by positivity)

/-- Real lower bound `p * k^2 * ℓ - 1 < (edgeCount p k ℓ : ℝ)`. -/
theorem sub_one_lt_edgeCount (p : ℝ) (k ℓ : ℕ) :
    p * (k : ℝ) ^ 2 * (ℓ : ℝ) - 1 < (edgeCount p k ℓ : ℝ) := by
  rw [edgeCount_def]
  linarith [Nat.lt_floor_add_one (p * (k : ℝ) ^ 2 * (ℓ : ℝ))]

/-- When `p ≤ 1`, `edgeCount p k ℓ ≤ k^2 * ℓ`. -/
theorem edgeCount_le {p : ℝ} (hp : p ≤ 1) (k ℓ : ℕ) :
    edgeCount p k ℓ ≤ k ^ 2 * ℓ := by
  rw [edgeCount_def]
  refine Nat.floor_le_of_le ?_
  have hle : p * (k : ℝ) ^ 2 * (ℓ : ℝ) ≤ 1 * (k : ℝ) ^ 2 * (ℓ : ℝ) := by gcongr
  simpa using hle

/-- Explicit threshold for `c * k * ℓ ≤ edgeCount p k ℓ` when `0 < p`. -/
theorem mul_le_edgeCount {p : ℝ} (hp : 0 < p) {k ℓ c : ℕ}
    (hk : Nat.ceil ((c : ℝ) / p) ≤ k) :
    c * k * ℓ ≤ edgeCount p k ℓ := by
  rw [edgeCount_def]
  refine Nat.le_floor ?_
  have hk_real : (c : ℝ) / p ≤ (k : ℝ) :=
    (Nat.le_ceil ((c : ℝ) / p)).trans (Nat.cast_le.mpr hk)
  have hc_le : (c : ℝ) ≤ p * (k : ℝ) := (div_le_iff₀ hp).mp hk_real |>.trans_eq (mul_comm _ _)
  push_cast
  have hmul : (c : ℝ) * (k : ℝ) * (ℓ : ℝ) ≤ (p * (k : ℝ)) * (k : ℝ) * (ℓ : ℝ) := by gcongr
  linarith [show (p * (k : ℝ)) * (k : ℝ) * (ℓ : ℝ) = p * (k : ℝ) ^ 2 * (ℓ : ℝ) by ring]

/-- For `0 < p` and any `c : ℕ`, `c * k * ℓ ≤ edgeCount p k ℓ` holds for all sufficiently large
`k`. -/
theorem eventually_le_edgeCount {p : ℝ} (hp : 0 < p) (ℓ c : ℕ) :
    ∀ᶠ k in Filter.atTop, c * k * ℓ ≤ edgeCount p k ℓ :=
  Filter.eventually_atTop.mpr ⟨Nat.ceil ((c : ℝ) / p), fun _ hk ↦ mul_le_edgeCount hp hk⟩

/-- The asymptotic normalizing scale `(k!)^ℓ * p^(k * ℓ) * exp ((ℓ / 2) * (1 - 1 / p))`
for the expected number of derangements in `G_{k, ℓ}(edgeCount p k ℓ)`. -/
noncomputable def firstMomentScale (p : ℝ) (k ℓ : ℕ) : ℝ :=
  (k.factorial : ℝ) ^ ℓ * p ^ (k * ℓ) * Real.exp ((ℓ : ℝ) / 2 * (1 - 1 / p))

/-- Definitional unfolding of `firstMomentScale`. -/
lemma firstMomentScale_def (p : ℝ) (k ℓ : ℕ) :
    firstMomentScale p k ℓ =
      (k.factorial : ℝ) ^ ℓ * p ^ (k * ℓ) * Real.exp ((ℓ : ℝ) / 2 * (1 - 1 / p)) := rfl

/-- For `0 < p`, `firstMomentScale p k ℓ` is strictly positive. -/
theorem firstMomentScale_pos {p : ℝ} (hp : 0 < p) (k ℓ : ℕ) :
    0 < firstMomentScale p k ℓ := by
  rw [firstMomentScale_def]
  positivity

/-! ### Positivity and Comparison of First Moments -/

/-- Every derangement is a permutation, so `E[derangementRV] ≤ E[permRV]`. -/
theorem unifExpect_derangementRV_le_permRV (k ℓ m : ℕ) :
    unifExpect k ℓ m (derangementRV k ℓ) ≤ unifExpect k ℓ m (permRV k ℓ) := by
  rw [unifExpect_def, unifExpect_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun E _ ↦ ?_
  rw [derangementRV_def, permRV_def]
  exact_mod_cast derangementCount_le_permCount (ofArcFinset E)

/-- For `2 ≤ ℓ` and `k * ℓ ≤ m ≤ k^2 * ℓ`, the expected number of derangements in
`G_{k, ℓ}(m)` is strictly positive. -/
theorem unifExpect_derangementRV_pos {k ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hm_lo : k * ℓ ≤ m)
    (hm_hi : m ≤ k ^ 2 * ℓ) :
    0 < unifExpect k ℓ m (derangementRV k ℓ) := by
  rw [unifExpect_derangementRV_eq hℓ hm_lo]
  have hkk : k ≤ k ^ 2 := Nat.le_self_pow (by omega) k
  have hkℓ_le : k * ℓ ≤ k ^ 2 * ℓ := Nat.mul_le_mul_right ℓ hkk
  have hnum_pos : (0 : ℝ) < ((k ^ 2 * ℓ - k * ℓ).choose (m - k * ℓ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : m - k * ℓ ≤ k ^ 2 * ℓ - k * ℓ)
  have hden_pos : (0 : ℝ) < ((k ^ 2 * ℓ).choose m : ℝ) := by
    exact_mod_cast Nat.choose_pos hm_hi
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) ^ ℓ := by positivity
  exact mul_pos hfac_pos (div_pos hnum_pos hden_pos)

/-- For `2 ≤ ℓ` and `k * ℓ ≤ m ≤ k^2 * ℓ`, the expected number of permutations in
`G_{k, ℓ}(m)` is strictly positive. -/
theorem unifExpect_permRV_pos {k ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hm_lo : k * ℓ ≤ m)
    (hm_hi : m ≤ k ^ 2 * ℓ) :
    0 < unifExpect k ℓ m (permRV k ℓ) :=
  lt_of_lt_of_le (unifExpect_derangementRV_pos hℓ hm_lo hm_hi)
    (unifExpect_derangementRV_le_permRV k ℓ m)

/-! ### Edge Probability Estimates for `edgeCount` -/

/-- Upper bound `choose (k^2 * ℓ - x) (m - x) / choose (k^2 * ℓ) m ≤ p ^ x` for
`m = edgeCount p k ℓ` when `0 ≤ p ≤ 1`, `0 < k`, `0 < ℓ`, and `x ≤ m`. -/
theorem choose_edgeCount_sub_div_choose_le_pow {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    {k ℓ x : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) (hxm : x ≤ edgeCount p k ℓ) :
    (((k ^ 2 * ℓ - x).choose (edgeCount p k ℓ - x) : ℝ) /
        ((k ^ 2 * ℓ).choose (edgeCount p k ℓ) : ℝ)) ≤ p ^ x := by
  have ha_pos : 0 < k ^ 2 * ℓ := Nat.mul_pos (pow_pos hk 2) hℓ
  have hma : edgeCount p k ℓ ≤ k ^ 2 * ℓ := edgeCount_le hp₁ k ℓ
  have hle := choose_sub_div_choose_le_pow_div hxm hma ha_pos
  have ha_real : (0 : ℝ) < ((k ^ 2 * ℓ : ℕ) : ℝ) := by exact_mod_cast ha_pos
  have hdiv_le : ((edgeCount p k ℓ : ℝ) / ((k ^ 2 * ℓ : ℕ) : ℝ)) ≤ p := by
    rw [div_le_iff₀ ha_real]
    have hreal := edgeCount_le_real hp₀ k ℓ
    push_cast
    simpa [mul_assoc] using hreal
  have hpow_le : ((edgeCount p k ℓ : ℝ) / ((k ^ 2 * ℓ : ℕ) : ℝ)) ^ x ≤ p ^ x :=
    pow_le_pow_left₀ (by positivity) hdiv_le x
  exact hle.trans hpow_le

/-- Quantitative exponential expansion of
`choose (k^2 * ℓ - x) (edgeCount p k ℓ - x) / choose (k^2 * ℓ) (edgeCount p k ℓ)`
for `0 < p ≤ 1`, `0 < edgeCount p k ℓ`, and `2 * x ≤ edgeCount p k ℓ`. -/
theorem choose_edgeCount_sub_div_choose_eq_mul_exp {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {k ℓ x : ℕ} (hm_pos : 0 < edgeCount p k ℓ) (hxm : 2 * x ≤ edgeCount p k ℓ) :
    ∃ Δ : ℝ,
      |Δ| ≤ 2 * (x : ℝ) / (edgeCount p k ℓ : ℝ) +
          (x : ℝ) ^ 2 / (2 * p * ((k ^ 2 * ℓ : ℕ) : ℝ) * (edgeCount p k ℓ : ℝ)) +
          2 * (x : ℝ) ^ 3 / (edgeCount p k ℓ : ℝ) ^ 2 ∧
      (((k ^ 2 * ℓ - x).choose (edgeCount p k ℓ - x) : ℝ) /
          ((k ^ 2 * ℓ).choose (edgeCount p k ℓ) : ℝ)) =
        p ^ x * Real.exp ((x : ℝ) ^ 2 / (2 * (k : ℝ) ^ 2 * (ℓ : ℝ)) * (1 - 1 / p) + Δ) := by
  let a : ℕ := k ^ 2 * ℓ
  let m : ℕ := edgeCount p k ℓ
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := Nat.eq_zero_of_not_pos hk0
    subst hk_eq
    have hm0 : m = 0 := by simp [m, edgeCount_def]
    omega
  have hℓ_pos : 0 < ℓ := by
    by_contra hℓ0
    have hℓ_eq : ℓ = 0 := Nat.eq_zero_of_not_pos hℓ0
    subst hℓ_eq
    have hm0 : m = 0 := by simp [m, edgeCount_def]
    omega
  have ha_pos : 0 < a := Nat.mul_pos (pow_pos hk_pos 2) hℓ_pos
  have hma : m ≤ a := edgeCount_le hp₁ k ℓ
  obtain ⟨E, hE_bound, hE_eq⟩ := choose_sub_div_choose_eq_mul_exp hm_pos hma hxm
  have ha_real_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hpa_pos : 0 < p * (a : ℝ) := mul_pos hp₀ ha_real_pos
  let u : ℝ := (m : ℝ) / (p * (a : ℝ))
  have hu_pos : 0 < u := div_pos hm_real_pos hpa_pos
  have hm_le_pa : (m : ℝ) ≤ p * (a : ℝ) := by
    have hreal := edgeCount_le_real hp₀.le k ℓ
    simpa [m, a, Nat.cast_mul, Nat.cast_pow, mul_assoc] using hreal
  have hpa_sub_lt : p * (a : ℝ) - (m : ℝ) < 1 := by
    have hreal := sub_one_lt_edgeCount p k ℓ
    have hpa_eq : p * (k : ℝ) ^ 2 * (ℓ : ℝ) = p * (a : ℝ) := by
      simp [a, Nat.cast_mul, Nat.cast_pow]; ring
    linarith
  have hu_le_one : u ≤ 1 := (div_le_one hpa_pos).mpr hm_le_pa
  have hlog_bound : |Real.log u| ≤ 1 / (m : ℝ) := by
    have hlog_nonpos : Real.log u ≤ 0 := Real.log_nonpos hu_pos.le hu_le_one
    have hinv_le : Real.log u⁻¹ ≤ u⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)
    have hlog_ge : -(u⁻¹ - 1) ≤ Real.log u := by
      rw [Real.log_inv] at hinv_le
      linarith
    have hinv_sub : u⁻¹ - 1 ≤ 1 / (m : ℝ) := by
      have hu_inv : u⁻¹ - 1 = (p * (a : ℝ) - (m : ℝ)) / (m : ℝ) := by
        dsimp [u]
        field_simp [hm_real_pos.ne', hpa_pos.ne']
      rw [hu_inv]
      exact div_le_div_of_nonneg_right hpa_sub_lt.le hm_real_pos.le
    exact abs_le.mpr ⟨by linarith, by linarith [div_nonneg zero_le_one hm_real_pos.le]⟩
  have hdiff_bound :
      |(x : ℝ) ^ 2 / 2 * (1 / (p * (a : ℝ)) - 1 / (m : ℝ))| ≤
        (x : ℝ) ^ 2 / (2 * p * (a : ℝ) * (m : ℝ)) := by
    have hsub_eq : 1 / (p * (a : ℝ)) - 1 / (m : ℝ) =
        ((m : ℝ) - p * (a : ℝ)) / (p * (a : ℝ) * (m : ℝ)) := by
      field_simp [hpa_pos.ne', hm_real_pos.ne']
    have hnum_abs : |(m : ℝ) - p * (a : ℝ)| ≤ 1 := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hm_le_pa)]
      linarith
    have hdiv_abs : |1 / (p * (a : ℝ)) - 1 / (m : ℝ)| ≤ 1 / (p * (a : ℝ) * (m : ℝ)) := by
      rw [hsub_eq, abs_div, abs_of_pos (mul_pos hpa_pos hm_real_pos)]
      exact div_le_div_of_nonneg_right hnum_abs (mul_pos hpa_pos hm_real_pos).le
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc
      (x : ℝ) ^ 2 / 2 * |1 / (p * (a : ℝ)) - 1 / (m : ℝ)|
          ≤ (x : ℝ) ^ 2 / 2 * (1 / (p * (a : ℝ) * (m : ℝ))) := by gcongr
      _ = (x : ℝ) ^ 2 / (2 * p * (a : ℝ) * (m : ℝ)) := by ring
  let Δ : ℝ := (x : ℝ) * Real.log u + (x : ℝ) ^ 2 / 2 * (1 / (p * (a : ℝ)) - 1 / (m : ℝ)) + E
  refine ⟨Δ, ?_, ?_⟩
  · have hx_log : |(x : ℝ) * Real.log u| ≤ (x : ℝ) / (m : ℝ) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg x)]
      calc
        (x : ℝ) * |Real.log u| ≤ (x : ℝ) * (1 / (m : ℝ)) := by gcongr
        _ = (x : ℝ) / (m : ℝ) := by ring
    change |E| ≤ 2 * (x : ℝ) ^ 3 / (m : ℝ) ^ 2 + (x : ℝ) / (m : ℝ) at hE_bound
    calc
      |Δ| ≤ |(x : ℝ) * Real.log u + (x : ℝ) ^ 2 / 2 * (1 / (p * (a : ℝ)) - 1 / (m : ℝ))| + |E| :=
          abs_add_le _ _
      _ ≤ |(x : ℝ) * Real.log u| + |(x : ℝ) ^ 2 / 2 * (1 / (p * (a : ℝ)) - 1 / (m : ℝ))| +
            |E| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (x : ℝ) / (m : ℝ) + (x : ℝ) ^ 2 / (2 * p * (a : ℝ) * (m : ℝ)) +
            (2 * (x : ℝ) ^ 3 / (m : ℝ) ^ 2 + (x : ℝ) / (m : ℝ)) :=
          add_le_add (add_le_add hx_log hdiff_bound) hE_bound
      _ = 2 * (x : ℝ) / (m : ℝ) + (x : ℝ) ^ 2 / (2 * p * (a : ℝ) * (m : ℝ)) +
            2 * (x : ℝ) ^ 3 / (m : ℝ) ^ 2 := by ring
  · have hpow_eq : ((m : ℝ) / (a : ℝ)) ^ x = p ^ x * Real.exp ((x : ℝ) * Real.log u) := by
      have hma_eq : (m : ℝ) / (a : ℝ) = p * Real.exp (Real.log u) := by
        rw [Real.exp_log hu_pos]
        dsimp [u]
        field_simp [hp₀.ne', ha_real_pos.ne']
      rw [hma_eq, mul_pow, ← Real.exp_nat_mul]
    have hexp_eq :
        (x : ℝ) * Real.log u + ((x : ℝ) ^ 2 / 2 * (1 / (a : ℝ) - 1 / (m : ℝ)) + E) =
          (x : ℝ) ^ 2 / (2 * (k : ℝ) ^ 2 * (ℓ : ℝ)) * (1 - 1 / p) + Δ := by
      have ha_cast : (a : ℝ) = (k : ℝ) ^ 2 * (ℓ : ℝ) := by
        simp [a, Nat.cast_mul, Nat.cast_pow]
      dsimp only [Δ]
      rw [ha_cast]
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      have hℓ_ne : (ℓ : ℝ) ≠ 0 := by positivity
      field_simp [hp₀.ne', hk_ne, hℓ_ne]
      ring
    calc
      (((k ^ 2 * ℓ - x).choose (edgeCount p k ℓ - x) : ℝ) /
          ((k ^ 2 * ℓ).choose (edgeCount p k ℓ) : ℝ))
          = ((m : ℝ) / (a : ℝ)) ^ x *
              Real.exp ((x : ℝ) ^ 2 / 2 * (1 / (a : ℝ) - 1 / (m : ℝ)) + E) := hE_eq
      _ = p ^ x * (Real.exp ((x : ℝ) * Real.log u) *
            Real.exp ((x : ℝ) ^ 2 / 2 * (1 / (a : ℝ) - 1 / (m : ℝ)) + E)) := by
          rw [hpow_eq, mul_assoc]
      _ = p ^ x * Real.exp ((x : ℝ) ^ 2 / (2 * (k : ℝ) ^ 2 * (ℓ : ℝ)) * (1 - 1 / p) + Δ) := by
          rw [← Real.exp_add, hexp_eq]

/-- Uniform asymptotic expansion of
`choose (k^2 * ℓ - x) (edgeCount p k ℓ - x) / choose (k^2 * ℓ) (edgeCount p k ℓ)`
with error `O(1 / k)` uniformly over all `x ≤ c * k * ℓ`. -/
theorem choose_edgeCount_sub_div_choose_approx {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (c : ℕ) :
    ∃ (C : ℝ) (k₀ : ℕ), 0 < C ∧ 1 ≤ k₀ ∧
      ∀ k, k₀ ≤ k → ∀ x, x ≤ c * k * ℓ →
        ∃ Δ : ℝ,
          |Δ| ≤ C / (k : ℝ) ∧
          (((k ^ 2 * ℓ - x).choose (edgeCount p k ℓ - x) : ℝ) /
              ((k ^ 2 * ℓ).choose (edgeCount p k ℓ) : ℝ)) =
            p ^ x * Real.exp ((x : ℝ) ^ 2 / (2 * (k : ℝ) ^ 2 * (ℓ : ℝ)) * (1 - 1 / p) + Δ) := by
  let C : ℝ := 4 * (c : ℝ) / p + (c : ℝ) ^ 2 / p ^ 2 + 8 * (c : ℝ) ^ 3 * (ℓ : ℝ) / p ^ 2 + 1
  let k₀ : ℕ := max 1 (max (Nat.ceil (2 / p)) (Nat.ceil ((2 * c : ℝ) / p)))
  refine ⟨C, k₀, by positivity, le_max_left _ _, fun k hk x hx ↦ ?_⟩
  have hk_ge_1 : 1 ≤ k := le_trans (le_max_left _ _) hk
  have hk_ge_2p : Nat.ceil (2 / p) ≤ k :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hk_ge_2cp : Nat.ceil ((2 * c : ℝ) / p) ≤ k :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_ge_1
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have h2_le_pk : 2 ≤ p * (k : ℝ) := by
    have hceil : 2 / p ≤ (k : ℝ) := (Nat.le_ceil (2 / p)).trans (Nat.cast_le.mpr hk_ge_2p)
    linarith [(div_le_iff₀ hp₀).mp hceil]
  have hk_le_k2ℓ : (k : ℝ) ≤ (k : ℝ) ^ 2 * (ℓ : ℝ) := by
    have h1k : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge_1
    have h1ℓ : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    nlinarith
  have h2_le_pa : 2 ≤ p * (k : ℝ) ^ 2 * (ℓ : ℝ) := by
    have hpk_le : p * (k : ℝ) ≤ p * (k : ℝ) ^ 2 * (ℓ : ℝ) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hk_le_k2ℓ hp₀.le
    linarith
  have hm_pos : 0 < edgeCount p k ℓ := by
    rw [edgeCount_def]
    exact Nat.lt_of_lt_of_le (by norm_num) (Nat.le_floor h2_le_pa)
  have hm_ge_half : p * (k : ℝ) ^ 2 * (ℓ : ℝ) / 2 ≤ (edgeCount p k ℓ : ℝ) := by
    have hsub := sub_one_lt_edgeCount p k ℓ
    linarith
  have h2c_le_m : (2 * c) * k * ℓ ≤ edgeCount p k ℓ := by
    refine mul_le_edgeCount hp₀ ?_
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hk_ge_2cp
  have hxm : 2 * x ≤ edgeCount p k ℓ := by
    calc
      2 * x ≤ 2 * (c * k * ℓ) := Nat.mul_le_mul_left 2 hx
      _ = (2 * c) * k * ℓ := by ring
      _ ≤ edgeCount p k ℓ := h2c_le_m
  obtain ⟨Δ, hΔ_bound, hΔ_eq⟩ :=
    choose_edgeCount_sub_div_choose_eq_mul_exp hp₀ hp₁ hm_pos hxm
  refine ⟨Δ, ?_, hΔ_eq⟩
  have hx_real : (x : ℝ) ≤ (c : ℝ) * (k : ℝ) * (ℓ : ℝ) := by exact_mod_cast hx
  have hhalf_pos : 0 < p * (k : ℝ) ^ 2 * (ℓ : ℝ) / 2 := by positivity
  have h1 : 2 * (x : ℝ) / (edgeCount p k ℓ : ℝ) ≤ 4 * (c : ℝ) / p / (k : ℝ) := by
    calc
      2 * (x : ℝ) / (edgeCount p k ℓ : ℝ)
          ≤ 2 * ((c : ℝ) * (k : ℝ) * (ℓ : ℝ)) / (p * (k : ℝ) ^ 2 * (ℓ : ℝ) / 2) :=
            div_le_div₀ (by positivity) (by gcongr) hhalf_pos hm_ge_half
      _ = 4 * (c : ℝ) / p / (k : ℝ) := by
          field_simp [hp₀.ne', hk_pos.ne', hℓ_pos.ne']; ring
  have ha_eq : ((k ^ 2 * ℓ : ℕ) : ℝ) = (k : ℝ) ^ 2 * (ℓ : ℝ) := by
    simp [Nat.cast_mul, Nat.cast_pow]
  have h1_le_k : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge_1
  have h2 : (x : ℝ) ^ 2 / (2 * p * ((k ^ 2 * ℓ : ℕ) : ℝ) * (edgeCount p k ℓ : ℝ)) ≤
      (c : ℝ) ^ 2 / p ^ 2 / (k : ℝ) := by
    have hden_ge : 2 * p * (k : ℝ) ^ 2 * (ℓ : ℝ) * (p * (k : ℝ) ^ 2 * (ℓ : ℝ) / 2) ≤
        2 * p * ((k ^ 2 * ℓ : ℕ) : ℝ) * (edgeCount p k ℓ : ℝ) := by
      rw [ha_eq]
      have hden_pref : 0 ≤ 2 * p * (k : ℝ) ^ 2 * (ℓ : ℝ) := by positivity
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hm_ge_half hden_pref
    have hden_pos : 0 < 2 * p * (k : ℝ) ^ 2 * (ℓ : ℝ) * (p * (k : ℝ) ^ 2 * (ℓ : ℝ) / 2) := by
      positivity
    calc
      (x : ℝ) ^ 2 / (2 * p * ((k ^ 2 * ℓ : ℕ) : ℝ) * (edgeCount p k ℓ : ℝ))
          ≤ ((c : ℝ) * (k : ℝ) * (ℓ : ℝ)) ^ 2 /
              (2 * p * (k : ℝ) ^ 2 * (ℓ : ℝ) * (p * (k : ℝ) ^ 2 * (ℓ : ℝ) / 2)) :=
            div_le_div₀ (by positivity) (by gcongr) hden_pos hden_ge
      _ = (c : ℝ) ^ 2 / p ^ 2 / (k : ℝ) ^ 2 := by
          field_simp [hp₀.ne', hk_pos.ne', hℓ_pos.ne']
      _ ≤ (c : ℝ) ^ 2 / p ^ 2 / (k : ℝ) := by
          have hk_le_k2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
          exact div_le_div_of_nonneg_left (by positivity) hk_pos hk_le_k2
  have h3 : 2 * (x : ℝ) ^ 3 / (edgeCount p k ℓ : ℝ) ^ 2 ≤
      8 * (c : ℝ) ^ 3 * (ℓ : ℝ) / p ^ 2 / (k : ℝ) := by
    have hden_ge : (p * (k : ℝ) ^ 2 * (ℓ : ℝ) / 2) ^ 2 ≤ (edgeCount p k ℓ : ℝ) ^ 2 := by
      gcongr
    calc
      2 * (x : ℝ) ^ 3 / (edgeCount p k ℓ : ℝ) ^ 2
          ≤ 2 * ((c : ℝ) * (k : ℝ) * (ℓ : ℝ)) ^ 3 / (p * (k : ℝ) ^ 2 * (ℓ : ℝ) / 2) ^ 2 :=
            div_le_div₀ (by positivity) (by gcongr) (by positivity) hden_ge
      _ = 8 * (c : ℝ) ^ 3 * (ℓ : ℝ) / p ^ 2 / (k : ℝ) := by
          field_simp [hp₀.ne', hk_pos.ne', hℓ_pos.ne']; ring
  have hsum_le :
      |Δ| ≤ (4 * (c : ℝ) / p + (c : ℝ) ^ 2 / p ^ 2 + 8 * (c : ℝ) ^ 3 * (ℓ : ℝ) / p ^ 2) /
          (k : ℝ) := by
    calc
      |Δ| ≤ 2 * (x : ℝ) / (edgeCount p k ℓ : ℝ) +
              (x : ℝ) ^ 2 / (2 * p * ((k ^ 2 * ℓ : ℕ) : ℝ) * (edgeCount p k ℓ : ℝ)) +
              2 * (x : ℝ) ^ 3 / (edgeCount p k ℓ : ℝ) ^ 2 := hΔ_bound
      _ ≤ 4 * (c : ℝ) / p / (k : ℝ) + (c : ℝ) ^ 2 / p ^ 2 / (k : ℝ) +
            8 * (c : ℝ) ^ 3 * (ℓ : ℝ) / p ^ 2 / (k : ℝ) := by linarith
      _ = (4 * (c : ℝ) / p + (c : ℝ) ^ 2 / p ^ 2 + 8 * (c : ℝ) ^ 3 * (ℓ : ℝ) / p ^ 2) /
            (k : ℝ) := by ring
  have hC_le :
      (4 * (c : ℝ) / p + (c : ℝ) ^ 2 / p ^ 2 + 8 * (c : ℝ) ^ 3 * (ℓ : ℝ) / p ^ 2) / (k : ℝ) ≤
        C / (k : ℝ) := by
    gcongr
    dsimp [C]
    linarith
  exact hsum_le.trans hC_le

/-! ### Asymptotics of First Moments -/

/-- Asymptotic formula for the expected number of derangements in `G_{k, ℓ}(edgeCount p k ℓ)`:
`E[X] / firstMomentScale p k ℓ → 1` as `k → ∞`. -/
theorem unifExpect_derangementRV_tendsto {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {p : ℝ} (hp₀ : 0 < p)
    (hp₁ : p < 1) :
    Filter.Tendsto
      (fun k ↦ unifExpect k ℓ (edgeCount p k ℓ) (derangementRV k ℓ) /
        firstMomentScale p k ℓ)
      Filter.atTop (nhds 1) := by
  obtain ⟨C, k₀, _, hk₀, happrox⟩ :=
    choose_edgeCount_sub_div_choose_approx hp₀ hp₁.le (by omega : 1 ≤ ℓ) 1
  have hC_tend : Filter.Tendsto (fun k : ℕ ↦ C / (k : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlo_tend : Filter.Tendsto (fun k : ℕ ↦ Real.exp (-(C / (k : ℝ)))) Filter.atTop (nhds 1) := by
    have hneg : Filter.Tendsto (fun k : ℕ ↦ -(C / (k : ℝ))) Filter.atTop (nhds 0) := by
      simpa using hC_tend.neg
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hneg
  have hhi_tend : Filter.Tendsto (fun k : ℕ ↦ Real.exp (C / (k : ℝ))) Filter.atTop (nhds 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hC_tend
  have hratio_ev :
      ∀ᶠ k : ℕ in Filter.atTop,
        Real.exp (-(C / (k : ℝ))) ≤
          unifExpect k ℓ (edgeCount p k ℓ) (derangementRV k ℓ) / firstMomentScale p k ℓ ∧
        unifExpect k ℓ (edgeCount p k ℓ) (derangementRV k ℓ) / firstMomentScale p k ℓ ≤
          Real.exp (C / (k : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop k₀, eventually_le_edgeCount hp₀ ℓ 1] with k hk hkm
    obtain ⟨Δ, hΔ_abs, hΔ_eq⟩ := happrox k hk (k * ℓ) (by rw [one_mul])
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast lt_of_lt_of_le (by omega : 0 < k₀) hk
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
    have hexp_arg :
        ((k * ℓ : ℕ) : ℝ) ^ 2 / (2 * (k : ℝ) ^ 2 * (ℓ : ℝ)) * (1 - 1 / p) =
          (ℓ : ℝ) / 2 * (1 - 1 / p) := by
      push_cast
      field_simp [hk_pos.ne', hℓ_pos.ne']
    have hratio :
        unifExpect k ℓ (edgeCount p k ℓ) (derangementRV k ℓ) / firstMomentScale p k ℓ =
          Real.exp Δ := by
      rw [unifExpect_derangementRV_eq hℓ (by simpa using hkm), hΔ_eq, hexp_arg, Real.exp_add,
        firstMomentScale_def]
      have hscale_ne : firstMomentScale p k ℓ ≠ 0 := (firstMomentScale_pos hp₀ k ℓ).ne'
      rw [firstMomentScale_def] at hscale_ne
      field_simp [hscale_ne]
    rw [hratio, Real.exp_le_exp, Real.exp_le_exp]
    exact abs_le.mp hΔ_abs
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tend hhi_tend
    (hratio_ev.mono fun _ h ↦ h.1) (hratio_ev.mono fun _ h ↦ h.2)

private lemma choose_mul_sub_factorial_pow_eq {k i ℓ : ℕ} (hik : i ≤ k) :
    ((k.choose i : ℝ) * ((k - i).factorial : ℝ)) ^ ℓ =
      (k.factorial : ℝ) ^ ℓ * (1 / (i.factorial : ℝ)) ^ ℓ := by
  have hfac : (k.choose i : ℝ) * ((k - i).factorial : ℝ) * (i.factorial : ℝ) =
      (k.factorial : ℝ) := by
    exact_mod_cast (by
      calc
        k.choose i * (k - i).factorial * i.factorial =
            k.choose i * i.factorial * (k - i).factorial := by ring
        _ = k.factorial := Nat.choose_mul_factorial_mul_factorial hik)
  have hi_ne : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hcoeff : (k.choose i : ℝ) * ((k - i).factorial : ℝ) =
      (k.factorial : ℝ) * (1 / (i.factorial : ℝ)) := by
    rw [mul_one_div, eq_div_iff hi_ne]
    exact hfac
  rw [hcoeff, mul_pow]

private lemma tendsto_nat_sqrt_div_self :
    Filter.Tendsto (fun k : ℕ ↦ (Nat.sqrt k : ℝ) / (k : ℝ)) Filter.atTop (nhds 0) := by
  have hinv_sqrt : Filter.Tendsto (fun k : ℕ ↦ 1 / Real.sqrt (k : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_sqrt ?_ ?_
  · filter_upwards with k
    positivity
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hsq : (Nat.sqrt k : ℝ) ^ 2 ≤ (k : ℝ) := by
      exact_mod_cast (by simpa [sq] using Nat.sqrt_le k)
    have hle_sqrt : (Nat.sqrt k : ℝ) ≤ Real.sqrt (k : ℝ) := Real.le_sqrt_of_sq_le hsq
    have hsqrt_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
    calc
      (Nat.sqrt k : ℝ) / (k : ℝ) ≤ Real.sqrt (k : ℝ) / (k : ℝ) := by gcongr
      _ = 1 / Real.sqrt (k : ℝ) := by
          rw [div_eq_div_iff hk_pos.ne' hsqrt_pos.ne', one_mul, Real.mul_self_sqrt hk_pos.le]

private lemma tendsto_nat_sqrt_add_one :
    Filter.Tendsto (fun k : ℕ ↦ Nat.sqrt k + 1) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b ^ 2, fun k hk ↦ ?_⟩
  have hb : b ≤ Nat.sqrt k := Nat.le_sqrt.mpr (by simpa [sq] using hk)
  omega

private lemma pow_sub_div_pow_eq_inv_pow {p : ℝ} (hp : 0 < p) {k i ℓ : ℕ} (hik : i ≤ k) :
    p ^ ((k - i) * ℓ) / p ^ (k * ℓ) = (1 / p) ^ (i * ℓ) := by
  have hkℓ : (k - i) * ℓ + i * ℓ = k * ℓ := by
    rw [← add_mul, Nat.sub_add_cancel hik]
  have hp_ne : p ^ (k * ℓ) ≠ 0 := pow_ne_zero _ hp.ne'
  rw [div_eq_iff hp_ne, one_div, inv_pow,
    show (p ^ (i * ℓ))⁻¹ * p ^ (k * ℓ) = p ^ (k * ℓ) * (p ^ (i * ℓ))⁻¹ by ring]
  have h1 : p ^ (k * ℓ) = p ^ ((k - i) * ℓ) * p ^ (i * ℓ) := by
    rw [← pow_add, hkℓ]
  rw [h1]
  have hpi_ne : p ^ (i * ℓ) ≠ 0 := pow_ne_zero _ hp.ne'
  field_simp [hpi_ne]

private lemma permRV_exponent_diff_bound {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {p : ℝ} (hp₀ : 0 < p)
    (hp₁ : p < 1) {k i : ℕ} (hk : 1 ≤ k) (hik : i ≤ k) :
    |(((k - i) * ℓ : ℕ) : ℝ) ^ 2 / (2 * (k : ℝ) ^ 2 * (ℓ : ℝ)) * (1 - 1 / p) -
        (ℓ : ℝ) / 2 * (1 - 1 / p)| ≤
      (ℓ : ℝ) * (1 / p - 1) * (i : ℝ) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hfac_eq :
      (((k - i) * ℓ : ℕ) : ℝ) ^ 2 / (2 * (k : ℝ) ^ 2 * (ℓ : ℝ)) * (1 - 1 / p) -
          (ℓ : ℝ) / 2 * (1 - 1 / p) =
        ((ℓ : ℝ) / 2 * (1 / p - 1)) * ((2 * (k : ℝ) * (i : ℝ) - (i : ℝ) ^ 2) / (k : ℝ) ^ 2) := by
    rw [Nat.cast_mul, Nat.cast_sub hik]
    field_simp [hk_pos.ne', hℓ_pos.ne', hp₀.ne']
    ring
  have hp_inv_gt : 0 ≤ 1 / p - 1 := by
    have : 1 < 1 / p := (one_lt_div hp₀).mpr hp₁
    linarith
  have hik_real : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast hik
  have hi_nn : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
  have hquad_nn : 0 ≤ 2 * (k : ℝ) * (i : ℝ) - (i : ℝ) ^ 2 := by nlinarith
  have hquad_le : 2 * (k : ℝ) * (i : ℝ) - (i : ℝ) ^ 2 ≤ 2 * (k : ℝ) * (i : ℝ) := by
    nlinarith [sq_nonneg (i : ℝ)]
  rw [hfac_eq, abs_mul, abs_of_nonneg (by positivity),
    abs_of_nonneg (div_nonneg hquad_nn (sq_nonneg (k : ℝ)))]
  calc
    ((ℓ : ℝ) / 2 * (1 / p - 1)) * ((2 * (k : ℝ) * (i : ℝ) - (i : ℝ) ^ 2) / (k : ℝ) ^ 2)
        ≤ ((ℓ : ℝ) / 2 * (1 / p - 1)) * ((2 * (k : ℝ) * (i : ℝ)) / (k : ℝ) ^ 2) := by gcongr
    _ = (ℓ : ℝ) * (1 / p - 1) * (i : ℝ) / (k : ℝ) := by
        field_simp [hk_pos.ne']

private lemma unifExpect_permRV_div_scale_eq {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {p : ℝ} {k : ℕ}
    (hkm : k * ℓ ≤ edgeCount p k ℓ) :
    unifExpect k ℓ (edgeCount p k ℓ) (permRV k ℓ) / firstMomentScale p k ℓ =
      ∑ i ∈ Finset.range (k + 1),
        ((1 / (i.factorial : ℝ)) ^ ℓ /
            (p ^ (k * ℓ) * Real.exp ((ℓ : ℝ) / 2 * (1 - 1 / p)))) *
          (((k ^ 2 * ℓ - (k - i) * ℓ).choose (edgeCount p k ℓ - (k - i) * ℓ) : ℝ) /
            ((k ^ 2 * ℓ).choose (edgeCount p k ℓ) : ℝ)) := by
  rw [unifExpect_permRV_eq hℓ hkm, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [choose_mul_sub_factorial_pow_eq hik, firstMomentScale_def]
  have hkfac_ne : (k.factorial : ℝ) ^ ℓ ≠ 0 := by positivity
  rw [← div_eq_mul_inv]
  field_simp [hkfac_ne]

private lemma permRV_head_term_bounds {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {k : ℕ} (hk1 : 1 ≤ k) {C : ℝ}
    (happrox_k : ∀ x ≤ 1 * k * ℓ, ∃ Δ : ℝ, |Δ| ≤ C / (k : ℝ) ∧
      (((k ^ 2 * ℓ - x).choose (edgeCount p k ℓ - x) : ℝ) /
          ((k ^ 2 * ℓ).choose (edgeCount p k ℓ) : ℝ)) =
        p ^ x * Real.exp ((x : ℝ) ^ 2 / (2 * (k : ℝ) ^ 2 * (ℓ : ℝ)) * (1 - 1 / p) + Δ))
    {i : ℕ} (hi_sqrt : i ≤ Nat.sqrt k) :
    let E₀ : ℝ := (ℓ : ℝ) / 2 * (1 - 1 / p)
    let a : ℝ := (1 / p) ^ (i * ℓ) / (i.factorial : ℝ) ^ ℓ
    let ε : ℝ := (ℓ : ℝ) * (1 / p - 1) * ((Nat.sqrt k : ℝ) / (k : ℝ)) + C / (k : ℝ)
    let t : ℝ :=
      ((1 / (i.factorial : ℝ)) ^ ℓ / (p ^ (k * ℓ) * Real.exp E₀)) *
        (((k ^ 2 * ℓ - (k - i) * ℓ).choose (edgeCount p k ℓ - (k - i) * ℓ) : ℝ) /
          ((k ^ 2 * ℓ).choose (edgeCount p k ℓ) : ℝ))
    a * Real.exp (-ε) ≤ t ∧ t ≤ a * Real.exp ε := by
  intro E₀ a ε t
  have hik : i ≤ k := hi_sqrt.trans (Nat.sqrt_le_self k)
  obtain ⟨Δ, hΔ_abs, hΔ_eq⟩ :=
    happrox_k ((k - i) * ℓ) (Nat.mul_le_mul_right ℓ (Nat.sub_le k i) |>.trans (by simp))
  have hdiff := permRV_exponent_diff_bound (by omega : 1 ≤ ℓ) hp₀ hp₁ hk1 hik
  have hδ_le :
      |(((k - i) * ℓ : ℕ) : ℝ) ^ 2 / (2 * (k : ℝ) ^ 2 * (ℓ : ℝ)) * (1 - 1 / p) + Δ - E₀| ≤ ε := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hp_inv_gt : 0 ≤ 1 / p - 1 := by
      have : 1 < 1 / p := (one_lt_div hp₀).mpr hp₁
      linarith
    have hsqrt_le : (i : ℝ) ≤ (Nat.sqrt k : ℝ) := by exact_mod_cast hi_sqrt
    have hdiff' :
        |(((k - i) * ℓ : ℕ) : ℝ) ^ 2 / (2 * (k : ℝ) ^ 2 * (ℓ : ℝ)) * (1 - 1 / p) - E₀| ≤
          (ℓ : ℝ) * (1 / p - 1) * ((Nat.sqrt k : ℝ) / (k : ℝ)) := by
      calc
        |(((k - i) * ℓ : ℕ) : ℝ) ^ 2 / (2 * (k : ℝ) ^ 2 * (ℓ : ℝ)) * (1 - 1 / p) - E₀|
            ≤ (ℓ : ℝ) * (1 / p - 1) * (i : ℝ) / (k : ℝ) := hdiff
        _ ≤ (ℓ : ℝ) * (1 / p - 1) * (Nat.sqrt k : ℝ) / (k : ℝ) := by gcongr
        _ = (ℓ : ℝ) * (1 / p - 1) * ((Nat.sqrt k : ℝ) / (k : ℝ)) := by ring
    have hrearr :
        (((k - i) * ℓ : ℕ) : ℝ) ^ 2 / (2 * (k : ℝ) ^ 2 * (ℓ : ℝ)) * (1 - 1 / p) + Δ - E₀ =
          ((((k - i) * ℓ : ℕ) : ℝ) ^ 2 / (2 * (k : ℝ) ^ 2 * (ℓ : ℝ)) * (1 - 1 / p) - E₀) + Δ := by
      ring
    rw [hrearr]
    exact (abs_add_le _ _).trans (add_le_add hdiff' hΔ_abs)
  have ht_eq :
      t = a * Real.exp
        ((((k - i) * ℓ : ℕ) : ℝ) ^ 2 / (2 * (k : ℝ) ^ 2 * (ℓ : ℝ)) * (1 - 1 / p) + Δ - E₀) := by
    dsimp only [t, a]
    rw [hΔ_eq, Real.exp_sub]
    have hpow := pow_sub_div_pow_eq_inv_pow hp₀ (ℓ := ℓ) hik
    have hp_ne : p ^ (k * ℓ) ≠ 0 := pow_ne_zero _ hp₀.ne'
    have hexp_ne : Real.exp E₀ ≠ 0 := (Real.exp_pos E₀).ne'
    calc
      (1 / (i.factorial : ℝ)) ^ ℓ / (p ^ (k * ℓ) * Real.exp E₀) *
          (p ^ ((k - i) * ℓ) *
            Real.exp ((((k - i) * ℓ : ℕ) : ℝ) ^ 2 /
              (2 * (k : ℝ) ^ 2 * (ℓ : ℝ)) * (1 - 1 / p) + Δ))
          = (p ^ ((k - i) * ℓ) / p ^ (k * ℓ)) * (1 / (i.factorial : ℝ)) ^ ℓ *
              (Real.exp ((((k - i) * ℓ : ℕ) : ℝ) ^ 2 /
                (2 * (k : ℝ) ^ 2 * (ℓ : ℝ)) * (1 - 1 / p) + Δ) / Real.exp E₀) := by
            field_simp [hp_ne, hexp_ne]
      _ = (1 / p) ^ (i * ℓ) / (i.factorial : ℝ) ^ ℓ *
            (Real.exp ((((k - i) * ℓ : ℕ) : ℝ) ^ 2 /
              (2 * (k : ℝ) ^ 2 * (ℓ : ℝ)) * (1 - 1 / p) + Δ) / Real.exp E₀) := by
            rw [hpow, one_div_pow]; ring
  have hbound := abs_le.mp hδ_le
  have ha_nn : 0 ≤ a := by dsimp [a]; positivity
  rw [ht_eq]
  exact ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hbound.1) ha_nn,
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hbound.2) ha_nn⟩

private lemma permRV_tail_sum_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k * ℓ ≤ edgeCount p k ℓ) :
    let E₀ : ℝ := (ℓ : ℝ) / 2 * (1 - 1 / p)
    let F : ℝ := cycleRatioSeries ℓ (1 / p)
    let a : ℕ → ℝ := fun i ↦ (1 / p) ^ (i * ℓ) / (i.factorial : ℝ) ^ ℓ
    let P : ℝ := ∑ i ∈ Finset.range (Nat.sqrt k + 1), a i
    let t : ℕ → ℝ := fun i ↦
      ((1 / (i.factorial : ℝ)) ^ ℓ / (p ^ (k * ℓ) * Real.exp E₀)) *
        (((k ^ 2 * ℓ - (k - i) * ℓ).choose (edgeCount p k ℓ - (k - i) * ℓ) : ℝ) /
          ((k ^ 2 * ℓ).choose (edgeCount p k ℓ) : ℝ))
    ∑ i ∈ Finset.Ico (Nat.sqrt k + 1) (k + 1), t i ≤ Real.exp (-E₀) * (F - P) := by
  intro E₀ F a P t
  have hterm_le :
      ∑ i ∈ Finset.Ico (Nat.sqrt k + 1) (k + 1), t i ≤
        ∑ i ∈ Finset.Ico (Nat.sqrt k + 1) (k + 1), Real.exp (-E₀) * a i := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2
    have hxm : (k - i) * ℓ ≤ edgeCount p k ℓ :=
      (Nat.mul_le_mul_right ℓ (Nat.sub_le k i)).trans hkm
    have hch := choose_edgeCount_sub_div_choose_le_pow hp₀.le hp₁.le
      hk1 (by omega : 0 < ℓ) hxm
    have hpow := pow_sub_div_pow_eq_inv_pow hp₀ (ℓ := ℓ) hik
    have hp_ne : p ^ (k * ℓ) ≠ 0 := pow_ne_zero _ hp₀.ne'
    have hexp_ne : Real.exp E₀ ≠ 0 := (Real.exp_pos E₀).ne'
    dsimp only [t, a]
    calc
      (1 / (i.factorial : ℝ)) ^ ℓ / (p ^ (k * ℓ) * Real.exp E₀) *
          (((k ^ 2 * ℓ - (k - i) * ℓ).choose (edgeCount p k ℓ - (k - i) * ℓ) : ℝ) /
            ((k ^ 2 * ℓ).choose (edgeCount p k ℓ) : ℝ))
          ≤ (1 / (i.factorial : ℝ)) ^ ℓ / (p ^ (k * ℓ) * Real.exp E₀) *
              p ^ ((k - i) * ℓ) := by gcongr
      _ = Real.exp (-E₀) * ((1 / p) ^ (i * ℓ) / (i.factorial : ℝ) ^ ℓ) := by
          rw [Real.exp_neg, ← hpow, one_div_pow]
          field_simp [hp_ne, hexp_ne]
  have hsum_tail : ∑ i ∈ Finset.Ico (Nat.sqrt k + 1) (k + 1), a i ≤ F - P := by
    have hadd : P + ∑ i ∈ Finset.Ico (Nat.sqrt k + 1) (k + 1), a i =
        ∑ i ∈ Finset.range (k + 1), a i :=
      Finset.sum_range_add_sum_Ico a (Nat.succ_le_succ (Nat.sqrt_le_self k))
    have hleF : ∑ i ∈ Finset.range (k + 1), a i ≤ F :=
      sum_range_le_cycleRatioSeries (by omega) (by positivity) (k + 1)
    linarith
  calc
    ∑ i ∈ Finset.Ico (Nat.sqrt k + 1) (k + 1), t i
        ≤ ∑ i ∈ Finset.Ico (Nat.sqrt k + 1) (k + 1), Real.exp (-E₀) * a i := hterm_le
    _ = Real.exp (-E₀) * ∑ i ∈ Finset.Ico (Nat.sqrt k + 1) (k + 1), a i :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (-E₀) * (F - P) := by gcongr

/-- Exact exponential-error expansion of `E[permRV]` in `G_{k, ℓ}(edgeCount p k ℓ)` with
uniform error `|Δ i| ≤ C * (i + 1) / k` across `0 ≤ i ≤ k`. -/
theorem unifExpect_permRV_sum_exp_error {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {p : ℝ} (hp₀ : 0 < p)
    (hp₁ : p < 1) :
    ∃ (C : ℝ) (k₀ : ℕ), 0 < C ∧ 1 ≤ k₀ ∧
      ∀ k, k₀ ≤ k → ∃ Δ : ℕ → ℝ,
        (∀ i ≤ k, |Δ i| ≤ C * ((i : ℝ) + 1) / (k : ℝ)) ∧
        unifExpect k ℓ (edgeCount p k ℓ) (permRV k ℓ) =
          (k.factorial : ℝ) ^ ℓ * p ^ (k * ℓ) *
            ∑ i ∈ Finset.range (k + 1),
              (1 / (i.factorial : ℝ)) ^ ℓ * (1 / p) ^ (i * ℓ) *
                Real.exp ((ℓ : ℝ) / 2 * (1 - 1 / p) + Δ i) := by
  obtain ⟨C_ch, k_ch, hC_ch, hk_ch, happrox⟩ :=
    choose_edgeCount_sub_div_choose_approx hp₀ hp₁.le (by omega : 1 ≤ ℓ) 1
  let k₀ : ℕ := max k_ch (Nat.ceil (((1 : ℕ) : ℝ) / p))
  let C : ℝ := C_ch + (ℓ : ℝ) * (1 / p - 1) + 1
  have hp_inv_gt : 0 ≤ 1 / p - 1 := sub_nonneg.mpr ((one_lt_div hp₀).mpr hp₁).le
  refine ⟨C, k₀, by positivity, le_trans hk_ch (le_max_left _ _), fun k hk ↦ ?_⟩
  have hk_ch_le : k_ch ≤ k := le_trans (le_max_left _ _) hk
  have hk1 : 1 ≤ k := le_trans hk_ch hk_ch_le
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hkm : k * ℓ ≤ edgeCount p k ℓ := by
    simpa [one_mul] using mul_le_edgeCount hp₀ (c := 1) (le_trans (le_max_right _ _) hk)
  let E₀ : ℝ := (ℓ : ℝ) / 2 * (1 - 1 / p)
  have hterm : ∀ i ≤ k, ∃ δ : ℝ, |δ| ≤ C * ((i : ℝ) + 1) / (k : ℝ) ∧
      (((k ^ 2 * ℓ - (k - i) * ℓ).choose (edgeCount p k ℓ - (k - i) * ℓ) : ℝ) /
        ((k ^ 2 * ℓ).choose (edgeCount p k ℓ) : ℝ)) =
        p ^ (k * ℓ) * (1 / p) ^ (i * ℓ) * Real.exp (E₀ + δ) := by
    intro i hik
    obtain ⟨Δ_ch, hΔ_ch, hch_eq⟩ := happrox k hk_ch_le ((k - i) * ℓ)
      ((Nat.mul_le_mul_right ℓ (Nat.sub_le k i)).trans (by simp))
    let Ei : ℝ := (((k - i) * ℓ : ℕ) : ℝ) ^ 2 / (2 * (k : ℝ) ^ 2 * (ℓ : ℝ)) * (1 - 1 / p)
    refine ⟨(Ei - E₀) + Δ_ch, ?_, ?_⟩
    · have hi_le : (i : ℝ) ≤ (i : ℝ) + 1 := by linarith
      have h1_le : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
      have h2 : |Δ_ch| ≤ C_ch * ((i : ℝ) + 1) / (k : ℝ) :=
        hΔ_ch.trans (by rw [show C_ch / (k : ℝ) = C_ch * 1 / (k : ℝ) by ring]; gcongr)
      calc |(Ei - E₀) + Δ_ch| ≤ |Ei - E₀| + |Δ_ch| := abs_add_le _ _
        _ ≤ (ℓ : ℝ) * (1 / p - 1) * ((i : ℝ) + 1) / (k : ℝ) +
              C_ch * ((i : ℝ) + 1) / (k : ℝ) := add_le_add
          ((permRV_exponent_diff_bound (by omega : 1 ≤ ℓ) hp₀ hp₁ hk1 hik).trans (by gcongr)) h2
        _ ≤ C * ((i : ℝ) + 1) / (k : ℝ) := by
          rw [← add_div, ← add_mul]; gcongr; dsimp [C]; linarith
    · rw [hch_eq, show Ei + Δ_ch = E₀ + ((Ei - E₀) + Δ_ch) by ring]
      have hpow := (div_eq_iff (pow_ne_zero _ hp₀.ne')).mp
        (pow_sub_div_pow_eq_inv_pow hp₀ (ℓ := ℓ) hik)
      rw [hpow, mul_comm ((1 / p) ^ (i * ℓ))]
  classical
  refine ⟨fun i ↦ if hi : i ≤ k then Classical.choose (hterm i hi) else 0, fun i hi ↦ ?_, ?_⟩
  · dsimp only; rw [dite_eq_left hi]; exact (Classical.choose_spec (hterm i hi)).1
  · rw [unifExpect_permRV_eq hℓ hkm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    dsimp only; rw [dite_eq_left hik, choose_mul_sub_factorial_pow_eq hik]
    set δ := Classical.choose (hterm i hik)
    have hδ : (((k ^ 2 * ℓ - (k - i) * ℓ).choose (edgeCount p k ℓ - (k - i) * ℓ) : ℝ) /
        ((k ^ 2 * ℓ).choose (edgeCount p k ℓ) : ℝ)) =
        p ^ (k * ℓ) * (1 / p) ^ (i * ℓ) * Real.exp (E₀ + δ) :=
      (Classical.choose_spec (hterm i hik)).2
    rw [hδ]; ring

/-- Split-range asymptotic expansion of `E[permRV]` in `G_{k, ℓ}(edgeCount p k ℓ)` at
`i ≤ √k` versus `√k < i ≤ k`, with `O(1 / √k)` head error and `O(1)` tail factor. -/
theorem unifExpect_permRV_sqrt_split {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {p : ℝ} (hp₀ : 0 < p)
    (hp₁ : p < 1) :
    ∃ (C₁ C₂ : ℝ) (k₀ : ℕ), 0 < C₁ ∧ 0 < C₂ ∧ 1 ≤ k₀ ∧
      ∀ k, k₀ ≤ k → ∃ (δ₁ : ℝ) (δ₂ : ℝ),
        |δ₁| ≤ C₁ / Real.sqrt (k : ℝ) ∧ |δ₂| ≤ C₂ ∧
        unifExpect k ℓ (edgeCount p k ℓ) (permRV k ℓ) =
          (k.factorial : ℝ) ^ ℓ * p ^ (k * ℓ) *
            ((1 + δ₁) * Real.exp ((ℓ : ℝ) / 2 * (1 - 1 / p)) *
                ∑ i ∈ Finset.range (Nat.sqrt k + 1),
                  (1 / (i.factorial : ℝ)) ^ ℓ * (1 / p) ^ (i * ℓ) +
              δ₂ *
                ∑ i ∈ Finset.Ico (Nat.sqrt k + 1) (k + 1),
                  (1 / (i.factorial : ℝ)) ^ ℓ * (1 / p) ^ (i * ℓ)) := by
  obtain ⟨C, k_sum, _, hk_sum, hEY1⟩ := unifExpect_permRV_sum_exp_error hℓ hp₀ hp₁
  let E₀ : ℝ := (ℓ : ℝ) / 2 * (1 - 1 / p)
  let C₁ : ℝ := 4 * C
  let C₂ : ℝ := Real.exp (E₀ + 2 * C)
  refine ⟨C₁, C₂, max k_sum (Nat.ceil (4 * C ^ 2)), by positivity, Real.exp_pos _,
    le_trans hk_sum (le_max_left _ _), fun k hk ↦ ?_⟩
  have hk_sum_le : k_sum ≤ k := le_trans (le_max_left _ _) hk
  have hk1 : 1 ≤ k := le_trans hk_sum hk_sum_le
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hsqrt_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have h1_le_sqrt : 1 ≤ Real.sqrt (k : ℝ) := by
    simpa using Real.sqrt_le_sqrt (by exact_mod_cast hk1 : (1 : ℝ) ≤ (k : ℝ))
  obtain ⟨Δ, hΔ_bound, hEY_eq⟩ := hEY1 k hk_sum_le
  let a : ℕ → ℝ := fun i ↦ (1 / (i.factorial : ℝ)) ^ ℓ * (1 / p) ^ (i * ℓ)
  let S₁ : ℝ := ∑ i ∈ Finset.range (Nat.sqrt k + 1), a i
  let S₂ : ℝ := ∑ i ∈ Finset.Ico (Nat.sqrt k + 1) (k + 1), a i
  have ha_nn : ∀ i, 0 ≤ a i := fun i ↦ by dsimp [a]; positivity
  have hS₁_pos : 0 < S₁ := lt_of_lt_of_le zero_lt_one ((by simp [a] : (1 : ℝ) = a 0).le.trans
    (Finset.single_le_sum (fun i _ ↦ ha_nn i) (Finset.mem_range.mpr (Nat.succ_pos _))))
  have hS₂_nn : 0 ≤ S₂ := Finset.sum_nonneg fun i _ ↦ ha_nn i
  have hnat_sqrt : (Nat.sqrt k : ℝ) ≤ Real.sqrt (k : ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast (by simpa [sq] using Nat.sqrt_le k))
  have h2C_le_sqrt : 2 * C ≤ Real.sqrt (k : ℝ) := Real.le_sqrt_of_sq_le (by
    have h4C2 : 4 * C ^ 2 ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hk))
    linarith [show (2 * C) ^ 2 = 4 * C ^ 2 by ring])
  have hhead_err : ∀ i ∈ Finset.range (Nat.sqrt k + 1),
      |Real.exp (Δ i) - 1| ≤ C₁ / Real.sqrt (k : ℝ) := by
    intro i hi
    have hi_sqrt : i ≤ Nat.sqrt k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hi_real : (i : ℝ) ≤ (Nat.sqrt k : ℝ) := by exact_mod_cast hi_sqrt
    have hΔi_le : |Δ i| ≤ 2 * C / Real.sqrt (k : ℝ) := by
      refine (hΔ_bound i (hi_sqrt.trans (Nat.sqrt_le_self k))).trans ?_
      rw [div_le_div_iff₀ hk_pos hsqrt_pos]
      calc C * ((i : ℝ) + 1) * Real.sqrt (k : ℝ)
          ≤ C * (2 * Real.sqrt (k : ℝ)) * Real.sqrt (k : ℝ) := by gcongr; linarith
        _ = 2 * C * (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) := by ring
        _ = 2 * C * (k : ℝ) := by rw [Real.mul_self_sqrt hk_pos.le]
    exact (Real.abs_exp_sub_one_le (hΔi_le.trans ((div_le_one hsqrt_pos).mpr h2C_le_sqrt))).trans
      (by rw [show C₁ / Real.sqrt (k : ℝ) = 2 * (2 * C / Real.sqrt (k : ℝ)) by
        dsimp [C₁]; ring]; gcongr)
  let T : ℝ := ∑ i ∈ Finset.Ico (Nat.sqrt k + 1) (k + 1), a i * Real.exp (E₀ + Δ i)
  have hT_nn : 0 ≤ T := Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha_nn i) (Real.exp_pos _).le
  have hT_le : T ≤ S₂ * C₂ := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (ha_nn i)
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2
    have hik_real : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast hik
    have h1_le_k : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hΔi_le : |Δ i| ≤ 2 * C := (hΔ_bound i hik).trans (by
      rw [show 2 * C = C * (2 * (k : ℝ)) / (k : ℝ) by field_simp [hk_pos.ne']]; gcongr; linarith)
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hΔi_le).2])
  let δ₁ : ℝ := (∑ i ∈ Finset.range (Nat.sqrt k + 1), a i * (Real.exp (Δ i) - 1)) / S₁
  let δ₂ : ℝ := if S₂ = 0 then 0 else T / S₂
  refine ⟨δ₁, δ₂, ?_, ?_, ?_⟩
  · rw [show δ₁ = (∑ i ∈ Finset.range (Nat.sqrt k + 1), a i * (Real.exp (Δ i) - 1)) / S₁
      from rfl, abs_div, abs_of_pos hS₁_pos, div_le_iff₀ hS₁_pos, mul_comm, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    rw [abs_mul, abs_of_nonneg (ha_nn i)]
    exact mul_le_mul_of_nonneg_left (hhead_err i hi) (ha_nn i)
  · dsimp only [δ₂]; split_ifs with hS₂
    · rw [abs_zero]; exact (Real.exp_pos _).le
    · have hS₂_pos : 0 < S₂ := lt_of_le_of_ne hS₂_nn (Ne.symm hS₂)
      rw [abs_of_nonneg (div_nonneg hT_nn hS₂_pos.le), div_le_iff₀ hS₂_pos, mul_comm]; exact hT_le
  · have hmul : (1 + δ₁) * S₁ = ∑ i ∈ Finset.range (Nat.sqrt k + 1), a i * Real.exp (Δ i) := by
      dsimp only [δ₁, S₁]; rw [add_mul, one_mul, div_mul_cancel₀ _ hS₁_pos.ne',
        ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hH_eq : (1 + δ₁) * Real.exp E₀ * S₁ =
        ∑ i ∈ Finset.range (Nat.sqrt k + 1), a i * Real.exp (E₀ + Δ i) := by
      rw [mul_comm (1 + δ₁), mul_assoc, hmul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.exp_add]; ring
    rw [hEY_eq, ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ (Nat.sqrt_le_self k))]
    change (k.factorial : ℝ) ^ ℓ * p ^ (k * ℓ) *
      ((∑ i ∈ Finset.range (Nat.sqrt k + 1), a i * Real.exp (E₀ + Δ i)) + T) =
      (k.factorial : ℝ) ^ ℓ * p ^ (k * ℓ) * ((1 + δ₁) * Real.exp E₀ * S₁ + δ₂ * S₂)
    rw [hH_eq]; congr 1; dsimp only [δ₂]; split_ifs with hS₂
    · rw [hS₂, zero_mul, add_left_cancel_iff]; exact le_antisymm (by simpa [hS₂] using hT_le) hT_nn
    · rw [div_mul_cancel₀ _ hS₂]

/-- Asymptotic formula for the expected number of permutations in `G_{k, ℓ}(edgeCount p k ℓ)`:
`E[Y] / (firstMomentScale p k ℓ * cycleRatioSeries ℓ (1 / p)) → 1` as `k → ∞`. -/
theorem unifExpect_permRV_tendsto {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    Filter.Tendsto
      (fun k ↦ unifExpect k ℓ (edgeCount p k ℓ) (permRV k ℓ) /
        (firstMomentScale p k ℓ * cycleRatioSeries ℓ (1 / p)))
      Filter.atTop (nhds 1) := by
  let E₀ : ℝ := (ℓ : ℝ) / 2 * (1 - 1 / p)
  let F : ℝ := cycleRatioSeries ℓ (1 / p)
  let a : ℕ → ℝ := fun i ↦ (1 / p) ^ (i * ℓ) / (i.factorial : ℝ) ^ ℓ
  let P : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.range (Nat.sqrt k + 1), a i
  have hF_pos : 0 < F := cycleRatioSeries_pos (by omega) (by positivity)
  have hs_a : Summable a := summable_cycleRatioSeries_term (by omega) (1 / p)
  have hF_eq : F = ∑' i : ℕ, a i := cycleRatioSeries_def ℓ (1 / p)
  have hP_tend : Filter.Tendsto P Filter.atTop (nhds F) := by
    rw [hF_eq]
    exact hs_a.tendsto_sum_tsum_nat.comp tendsto_nat_sqrt_add_one
  obtain ⟨C, k₀, _, hk₀, happrox⟩ :=
    choose_edgeCount_sub_div_choose_approx hp₀ hp₁.le (by omega : 1 ≤ ℓ) 1
  let ε : ℕ → ℝ := fun k ↦
    (ℓ : ℝ) * (1 / p - 1) * ((Nat.sqrt k : ℝ) / (k : ℝ)) + C / (k : ℝ)
  have hε_tend : Filter.Tendsto ε Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun k : ℕ ↦ (ℓ : ℝ) * (1 / p - 1) * ((Nat.sqrt k : ℝ) / (k : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul tendsto_nat_sqrt_div_self
    have h2 : Filter.Tendsto (fun k : ℕ ↦ C / (k : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [ε] using h1.add h2
  have hlo_tend : Filter.Tendsto (fun k ↦ Real.exp (-ε k) * P k) Filter.atTop (nhds F) := by
    have hneg : Filter.Tendsto (fun k ↦ -ε k) Filter.atTop (nhds 0) := by
      simpa using hε_tend.neg
    have h1 : Filter.Tendsto (fun k ↦ Real.exp (-ε k)) Filter.atTop (nhds 1) := by
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hneg
    simpa using h1.mul hP_tend
  have hhi_tend :
      Filter.Tendsto (fun k ↦ Real.exp (ε k) * P k + Real.exp (-E₀) * (F - P k))
        Filter.atTop (nhds F) := by
    have h1 : Filter.Tendsto (fun k ↦ Real.exp (ε k)) Filter.atTop (nhds 1) := by
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hε_tend
    have h2 : Filter.Tendsto (fun k ↦ F - P k) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := F)).sub hP_tend
    simpa using (h1.mul hP_tend).add (tendsto_const_nhds.mul h2)
  have hbounds_ev :
      ∀ᶠ k in Filter.atTop,
        Real.exp (-ε k) * P k ≤
          unifExpect k ℓ (edgeCount p k ℓ) (permRV k ℓ) / firstMomentScale p k ℓ ∧
        unifExpect k ℓ (edgeCount p k ℓ) (permRV k ℓ) / firstMomentScale p k ℓ ≤
          Real.exp (ε k) * P k + Real.exp (-E₀) * (F - P k) := by
    filter_upwards [Filter.eventually_ge_atTop k₀, eventually_le_edgeCount hp₀ ℓ 1] with k hk hkm
    have hk1 : 1 ≤ k := le_trans hk₀ hk
    have hkm' : k * ℓ ≤ edgeCount p k ℓ := by simpa using hkm
    let t : ℕ → ℝ := fun i ↦
      ((1 / (i.factorial : ℝ)) ^ ℓ / (p ^ (k * ℓ) * Real.exp E₀)) *
        (((k ^ 2 * ℓ - (k - i) * ℓ).choose (edgeCount p k ℓ - (k - i) * ℓ) : ℝ) /
          ((k ^ 2 * ℓ).choose (edgeCount p k ℓ) : ℝ))
    have hEY_eq : unifExpect k ℓ (edgeCount p k ℓ) (permRV k ℓ) / firstMomentScale p k ℓ =
        ∑ i ∈ Finset.range (k + 1), t i :=
      unifExpect_permRV_div_scale_eq hℓ hkm'
    have hsplit : ∑ i ∈ Finset.range (k + 1), t i =
        (∑ i ∈ Finset.range (Nat.sqrt k + 1), t i) +
          ∑ i ∈ Finset.Ico (Nat.sqrt k + 1) (k + 1), t i :=
      (Finset.sum_range_add_sum_Ico t (Nat.succ_le_succ (Nat.sqrt_le_self k))).symm
    have hhead_bounds : ∀ i ∈ Finset.range (Nat.sqrt k + 1),
        a i * Real.exp (-ε k) ≤ t i ∧ t i ≤ a i * Real.exp (ε k) := fun i hi ↦
      permRV_head_term_bounds hℓ hp₀ hp₁ hk1 (happrox k hk)
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    have hhead_lo : Real.exp (-ε k) * P k ≤ ∑ i ∈ Finset.range (Nat.sqrt k + 1), t i := by
      dsimp only [P]
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi ↦ by simpa [mul_comm] using (hhead_bounds i hi).1
    have hhead_hi : ∑ i ∈ Finset.range (Nat.sqrt k + 1), t i ≤ Real.exp (ε k) * P k := by
      dsimp only [P]
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi ↦ by simpa [mul_comm] using (hhead_bounds i hi).2
    have htail_nn : 0 ≤ ∑ i ∈ Finset.Ico (Nat.sqrt k + 1) (k + 1), t i :=
      Finset.sum_nonneg fun i _ ↦ by dsimp [t]; positivity
    have htail_hi := permRV_tail_sum_le hℓ hp₀ hp₁ hk1 hkm'
    exact ⟨by linarith, by linarith⟩
  have hratio_tend :
      Filter.Tendsto
        (fun k ↦ unifExpect k ℓ (edgeCount p k ℓ) (permRV k ℓ) / firstMomentScale p k ℓ)
        Filter.atTop (nhds F) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tend hhi_tend
      (hbounds_ev.mono fun _ h ↦ h.1) (hbounds_ev.mono fun _ h ↦ h.2)
  have hdiv_tend := hratio_tend.div_const F
  rw [div_self hF_pos.ne'] at hdiv_tend
  exact hdiv_tend.congr fun k ↦ by rw [div_div]

/-- Asymptotic ratio of expected derangements to expected permutations in
`G_{k, ℓ}(edgeCount p k ℓ)`: `E[X] / E[Y] → 1 / cycleRatioSeries ℓ (1 / p)` as `k → ∞`. -/
theorem unifExpect_derangementRV_div_permRV_tendsto {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {p : ℝ} (hp₀ : 0 < p)
    (hp₁ : p < 1) :
    Filter.Tendsto
      (fun k ↦ unifExpect k ℓ (edgeCount p k ℓ) (derangementRV k ℓ) /
        unifExpect k ℓ (edgeCount p k ℓ) (permRV k ℓ))
      Filter.atTop (nhds (1 / cycleRatioSeries ℓ (1 / p))) := by
  have hX := unifExpect_derangementRV_tendsto hℓ hp₀ hp₁
  have hY := unifExpect_permRV_tendsto hℓ hp₀ hp₁
  have hF_pos : 0 < cycleRatioSeries ℓ (1 / p) := cycleRatioSeries_pos (by omega) (by positivity)
  have hY' :
      Filter.Tendsto
        (fun k ↦ unifExpect k ℓ (edgeCount p k ℓ) (permRV k ℓ) / firstMomentScale p k ℓ)
        Filter.atTop (nhds (cycleRatioSeries ℓ (1 / p))) := by
    have hmul := hY.mul_const (cycleRatioSeries ℓ (1 / p))
    rw [one_mul] at hmul
    exact hmul.congr fun k ↦ by rw [← div_div, div_mul_cancel₀ _ hF_pos.ne']
  exact (hX.div hY' hF_pos.ne').congr fun k ↦
    div_div_div_cancel_right₀ (firstMomentScale_pos hp₀ k ℓ).ne' _ _

/-- Lower bound `1 / 2 * firstMomentScale p k ℓ ≤ E[derangementRV]` for all sufficiently large
`k`. -/
theorem eventually_unifExpect_derangementRV_ge {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {p : ℝ} (hp₀ : 0 < p)
    (hp₁ : p < 1) :
    ∀ᶠ k in Filter.atTop,
      (1 / 2 : ℝ) * firstMomentScale p k ℓ ≤
        unifExpect k ℓ (edgeCount p k ℓ) (derangementRV k ℓ) := by
  have ht := (unifExpect_derangementRV_tendsto hℓ hp₀ hp₁).eventually
    (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  filter_upwards [ht] with k hk
  have hpos : 0 < firstMomentScale p k ℓ := firstMomentScale_pos hp₀ k ℓ
  exact (le_div_iff₀ hpos).mp hk

/-- Lower bound `1 / 2 * (firstMomentScale p k ℓ * cycleRatioSeries ℓ (1 / p)) ≤ E[permRV]`
for all sufficiently large `k`. -/
theorem eventually_unifExpect_permRV_ge {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {p : ℝ} (hp₀ : 0 < p)
    (hp₁ : p < 1) :
    ∀ᶠ k in Filter.atTop,
      (1 / 2 : ℝ) * (firstMomentScale p k ℓ * cycleRatioSeries ℓ (1 / p)) ≤
        unifExpect k ℓ (edgeCount p k ℓ) (permRV k ℓ) := by
  have ht := (unifExpect_permRV_tendsto hℓ hp₀ hp₁).eventually
    (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  filter_upwards [ht] with k hk
  have hpos : 0 < firstMomentScale p k ℓ * cycleRatioSeries ℓ (1 / p) :=
    mul_pos (firstMomentScale_pos hp₀ k ℓ) (cycleRatioSeries_pos (by omega) (by positivity))
  exact (le_div_iff₀ hpos).mp hk

end Papers.arxiv_2101_02995
