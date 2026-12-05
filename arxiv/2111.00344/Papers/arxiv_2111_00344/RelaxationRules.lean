module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Mirzapour, Andrzej Cegielski, Tommy
   Elfving, "Convergence and Semi-convergence of a class of constrained block iterative
   methods", arXiv:2111.00344, https://arxiv.org/abs/2111.00344. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00344.Defs
public import Papers.arxiv_2111_00344.NoiseErrorBounds

/-!
# Relaxation Rules `Ψ₁`, `Ψ₂`, `Ψ₃`, and `Γ`: Monotonicity and Noise-Error Upper Bounds

Formalization under standard Lean axioms of Section 4 (`relaxation:par`) of `arXiv:2111.00344`
("Convergence and Semi-convergence of a Class of Constrained Block Iterative Methods", Mahdi
Mirzapour, Andrzej Cegielski, Tommy Elfving):

- Positivity, strict descending monotonicity on `k ≥ 2`, and `k = 1` vs. `k = 2` boundary behavior
  for the `Ψ₁`, `Ψ₂`, and `Ψ₃` rules (`Final-black.tex:1238-1260`).
- Block-weighted bounds `δ̂ ≤ σ̄ β_{δb}` and `‖u(0, b_t)‖ ≤ σ̄ β_b`, properties of `ℬ` and
  `𝒵_{k,r}`, exact quadratic derivation of the `Γ`-rule, and sharp characterization of `θ_k ≤ θ_0`
  (`Final-black.tex:1295-1391`).
- Descending Lemma for `𝒵_{k,r}` and the `Γ`-rule (`Final-black.tex:1422-1462`), boundary
  constantness when `β_{δb} = 0`, and conditional `Gamma_upper` bounds for both the shifted
  (`θ_j` at index `j + 1`, `k ≥ 2`) and unshifted (`θ_j` at index `j`, `k ≥ 3`) rules
  (`Final-black.tex:1364, 1376, 1398`).
- Analytic upper-bound hierarchy `upper:property`: `‖·‖_Γ ≤ ‖·‖_{Ψ₃}` and `‖·‖_{Ψ₂} ≤ ‖·‖_{Ψ₁}`
  (`Final-black.tex:1414-1418`).

## Source correspondence

- `Final-black.tex:1238-1260` (`Psi1:Block`, `Psi2:Block`, `Psi3`): `psi1Rule_pos`,
  `psi1Rule_strictAnti`, `psi2Rule_pos`, `psi2Rule_strictAnti`, `psi3Rule_pos`,
  `psi3Rule_strictAnti`, plus boundary lemmas at `k = 1, 2`.
- `Final-black.tex:1295-1320` (`heuristic`): `deltaHat_le_sigmaMax_mul_betaWeighted`,
  `regGradStep_zero_norm_le`, `uHatMax_zero_le`.
- `Final-black.tex:1350-1391` (`Gamma2bar`): `gammaB_pos`, `gammaZ_pos`, `one_le_gammaZ`,
  `gammaRule_pos`, `gammaRule_const_of_betaDeltaB_eq_zero`, `gammaRule_le_init_iff`,
  `gammaRule_satisfies_design_eq`, `exists_gammaRule_gt_init`.
- `Final-black.tex:1398` (`Gamma_upper`): `noiseError_gammaRule_upper_shifted`,
  `noiseError_gammaRule_upper`, `exists_decreasingRelax_rhs_gt_gammaUpper_unshifted_two`.
- `Final-black.tex:1414-1418` (`upper:property`): `gammaUpper_le_psi3Upper`,
  `psi2Upper_le_psi1Upper`, `gammaUpper_zero_eq`, `psi2Upper_zero_eq_psi1Upper_zero`,
  `not_exists_elfvingPoly_root_zero`, `not_exists_elfvingPoly_root_one`.
- `Final-black.tex:1422-1462` (Descending Lemma): `gammaZ_strictMono`, `gammaRule_strictAnti`,
  `not_gammaRule_strictAnti_of_betaDeltaB_zero`.

## Source discrepancies

- At `Final-black.tex:1309`, the source writes `A_t M_t b^t` instead of `A_tᵀ M_t b^t`;
  `regGradStep_zero_norm_le` proves the bound for
  `regGradStep (M t) (A t) α 0 (b t) = (A t)ᵀ M_t b^t`.
- `Final-black.tex:1364` solves for `θ_{k-1}` using `𝒵_{k,r}`, whereas `Final-black.tex:1376`
  writes `θ_k` using `𝒵_{k,r}` and also takes `θ_k ≤ θ_0` for granted. In fact, when `β_{δb} > 0`
  and `k ≥ 2`, `θ_k ≤ θ_0 ↔ √2 ≤ 𝒵_{k,r}^2`, which fails e.g. at `k = 2, r = 3/2`
  (`exists_gammaRule_gt_init`), so `Antitone θ` is required for `Gamma_upper` (and holds
  unconditionally at `r = 2`).
- At `Final-black.tex:1417`, `upper:property` writes `for k ≥ 0`, whereas `g_{k-1}` has no root
  in `(0, 1)` at `k = 0, 1` (`not_exists_elfvingPoly_root_zero`,
  `not_exists_elfvingPoly_root_one`); for `k ≥ 2` both inequalities hold unconditionally
  (`gammaUpper_le_psi3Upper`, `psi2Upper_le_psi1Upper`), and at `k = 0` `gammaUpper_zero_eq` and
  `psi2Upper_zero_eq_psi1Upper_zero` hold.
-/

public section

open Set
open scoped Matrix MatrixOrder

namespace Papers.arxiv_2111_00344

private lemma strictAntiOn_Ici_of_step {f : ℕ → ℝ} {n₀ : ℕ}
    (hstep : ∀ k, n₀ ≤ k → f (k + 1) < f k) : StrictAntiOn f (Set.Ici n₀) := by
  intro a ha b _ hab
  induction b, hab using Nat.le_induction with
  | base => exact hstep a ha
  | succ m hm ih =>
    have hm' : n₀ ≤ m := ha.trans (Nat.le_of_succ_le hm)
    exact (hstep m hm').trans (ih hm')

private lemma strictMonoOn_Ici_of_step {f : ℕ → ℝ} {n₀ : ℕ}
    (hstep : ∀ k, n₀ ≤ k → f k < f (k + 1)) : StrictMonoOn f (Set.Ici n₀) := by
  intro a ha b _ hab
  induction b, hab using Nat.le_induction with
  | base => exact hstep a ha
  | succ m hm ih =>
    have hm' : n₀ ≤ m := ha.trans (Nat.le_of_succ_le hm)
    exact (ih hm').trans (hstep m hm')

private lemma elfvingZeta_two : elfvingZeta 2 = 1 / 3 := by
  symm
  rw [← elfvingPoly_eq_zero_iff (k := 2) le_rfl (by norm_num), elfvingPoly_def]
  simp
  norm_num

private lemma elfvingZeta_step_pos_facts {k : ℕ} (hk : 2 ≤ k) :
    0 < 1 - elfvingZeta k ∧ 0 < 1 - elfvingZeta (k + 1) ∧
      0 < 1 - elfvingZeta k ^ k ∧ 0 < 1 - elfvingZeta (k + 1) ^ (k + 1) ∧
      elfvingZeta k < elfvingZeta (k + 1) ∧
      elfvingZeta k ^ k < elfvingZeta (k + 1) ^ (k + 1) := by
  have hζ₁ := elfvingZeta_mem_Ioo hk
  have hζ₂ := elfvingZeta_mem_Ioo (by omega : 2 ≤ k + 1)
  have h1ζ₁ : 0 < 1 - elfvingZeta k := sub_pos.mpr hζ₁.2
  have h1ζ₂ : 0 < 1 - elfvingZeta (k + 1) := sub_pos.mpr hζ₂.2
  have h1ζ₁k : 0 < 1 - elfvingZeta k ^ k :=
    sub_pos.mpr (pow_lt_one₀ hζ₁.1.le hζ₁.2 (by omega))
  have h1ζ₂k : 0 < 1 - elfvingZeta (k + 1) ^ (k + 1) :=
    sub_pos.mpr (pow_lt_one₀ hζ₂.1.le hζ₂.2 (by omega))
  have hζ_lt : elfvingZeta k < elfvingZeta (k + 1) :=
    elfvingZeta_strictMono (Set.mem_Ici.mpr hk) (Set.mem_Ici.mpr (by omega)) (Nat.lt_succ_self k)
  exact ⟨h1ζ₁, h1ζ₂, h1ζ₁k, h1ζ₂k, hζ_lt, elfvingZeta_pow_strictMono hk⟩

/-! ### Part 1: `Ψ₁`, `Ψ₂`, and `Ψ₃` Relaxation Rules -/

section PsiRules

/-- Positivity of the `Ψ₁` relaxation rule for `0 < sbar` and every `k : ℕ`. -/
theorem psi1Rule_pos {sbar : ℝ} (hs : 0 < sbar) (k : ℕ) : 0 < psi1Rule sbar k := by
  rw [psi1Rule_def]
  split_ifs with hk
  · positivity
  · have hζ := elfvingZeta_mem_Ioo (by omega : 2 ≤ k)
    have h1ζ : 0 < 1 - elfvingZeta k := sub_pos.mpr hζ.2
    positivity

/-- Single-step strict decrease `psi1Rule sbar (k + 1) < psi1Rule sbar k` for `k ≥ 2`. -/
theorem psi1Rule_step_lt {sbar : ℝ} (hs : 0 < sbar) {k : ℕ} (hk : 2 ≤ k) :
    psi1Rule sbar (k + 1) < psi1Rule sbar k := by
  rw [psi1Rule_def, psi1Rule_def]
  split_ifs <;> try omega
  have hζ_lt : elfvingZeta k < elfvingZeta (k + 1) :=
    elfvingZeta_strictMono (Set.mem_Ici.mpr hk) (Set.mem_Ici.mpr (by omega)) (Nat.lt_succ_self k)
  gcongr

/-- At the boundary `k = 1 → 2`, `psi1Rule sbar 2 < psi1Rule sbar 1` holds unconditionally. -/
theorem psi1Rule_two_lt_one {sbar : ℝ} (hs : 0 < sbar) :
    psi1Rule sbar 2 < psi1Rule sbar 1 := by
  rw [psi1Rule_def, psi1Rule_def]
  split_ifs <;> try omega
  rw [elfvingZeta_two]
  have hsqrt : (4 / 3 : ℝ) < Real.sqrt 2 :=
    (Real.lt_sqrt (by positivity)).mpr (by norm_num)
  have hmul : 2 * sbar⁻¹ ^ 2 * (1 - (1 / 3 : ℝ)) = (4 / 3 : ℝ) * sbar⁻¹ ^ 2 := by ring
  rw [hmul]
  exact mul_lt_mul_of_pos_right hsqrt (by positivity)

/-- Strict descending monotonicity of `psi1Rule sbar` on `Set.Ici 2`. -/
theorem psi1Rule_strictAnti {sbar : ℝ} (hs : 0 < sbar) :
    StrictAntiOn (psi1Rule sbar) (Set.Ici 2) :=
  strictAntiOn_Ici_of_step fun _ hk ↦ psi1Rule_step_lt hs hk

/-- Strict descending monotonicity of `psi1Rule sbar` on `Set.Ici 1`. -/
theorem psi1Rule_strictAnti_one {sbar : ℝ} (hs : 0 < sbar) :
    StrictAntiOn (psi1Rule sbar) (Set.Ici 1) :=
  strictAntiOn_Ici_of_step fun k hk ↦ by
    rcases eq_or_lt_of_le hk with rfl | hk2
    · exact psi1Rule_two_lt_one hs
    · exact psi1Rule_step_lt hs hk2

/-- Positivity of the `Ψ₂` relaxation rule for `0 < sbar` and every `k : ℕ`. -/
theorem psi2Rule_pos {sbar : ℝ} (hs : 0 < sbar) (k : ℕ) : 0 < psi2Rule sbar k := by
  rw [psi2Rule_def]
  split_ifs with hk
  · positivity
  · have hζ := elfvingZeta_mem_Ioo (by omega : 2 ≤ k)
    have h1ζ : 0 < 1 - elfvingZeta k := sub_pos.mpr hζ.2
    have h1ζk : 0 < 1 - elfvingZeta k ^ k :=
      sub_pos.mpr (pow_lt_one₀ hζ.1.le hζ.2 (by omega))
    positivity

/-- Single-step strict decrease `psi2Rule sbar (k + 1) < psi2Rule sbar k` for `k ≥ 2`, derived
via `psiFn_le_elfving_max`. -/
theorem psi2Rule_step_lt {sbar : ℝ} (hs : 0 < sbar) {k : ℕ} (hk : 2 ≤ k) :
    psi2Rule sbar (k + 1) < psi2Rule sbar k := by
  obtain ⟨h1ζ₁, h1ζ₂, h1ζ₁k, h1ζ₂k, _, _⟩ := elfvingZeta_step_pos_facts hk
  have hζ₁ := elfvingZeta_mem_Ioo hk
  set σ : ℝ := Real.sqrt (1 - elfvingZeta k)
  have hσ0 : 0 < σ := Real.sqrt_pos.mpr h1ζ₁
  have hσ_le1 : σ ≤ 1 / Real.sqrt 1 := by
    rw [Real.sqrt_one, div_one, Real.sqrt_le_one]
    linarith [hζ₁.1]
  have hσ_sq : 1 - 1 * σ ^ 2 = elfvingZeta k := by
    rw [one_mul, Real.sq_sqrt h1ζ₁.le]
    ring
  have hpsi_lt : psiFn k σ 1 < psiFn (k + 1) σ 1 := by
    rw [psiFn_def, psiFn_def, hσ_sq]
    exact div_lt_div_of_pos_right (sub_lt_sub_left (pow_lt_pow_right_of_lt_one₀ hζ₁.1 hζ₁.2
      (Nat.lt_succ_self k)) 1) hσ0
  have hpsi_max := psiFn_le_elfving_max (by omega : 2 ≤ k + 1) one_pos hσ0 hσ_le1
  rw [Real.sqrt_one, one_mul] at hpsi_max
  have hphi_lt : (1 - elfvingZeta k ^ k) / Real.sqrt (1 - elfvingZeta k) <
      (1 - elfvingZeta (k + 1) ^ (k + 1)) / Real.sqrt (1 - elfvingZeta (k + 1)) := by
    have h_eq : psiFn k σ 1 = (1 - elfvingZeta k ^ k) / Real.sqrt (1 - elfvingZeta k) := by
      rw [psiFn_def, hσ_sq]
    rw [← h_eq]
    exact hpsi_lt.trans_le hpsi_max
  have hsq_lt : (1 - elfvingZeta k ^ k) ^ 2 / (1 - elfvingZeta k) <
      (1 - elfvingZeta (k + 1) ^ (k + 1)) ^ 2 / (1 - elfvingZeta (k + 1)) := by
    have hpow := pow_lt_pow_left₀ hphi_lt
      (div_nonneg h1ζ₁k.le (Real.sqrt_nonneg _)) (by omega : 2 ≠ 0)
    rwa [div_pow, div_pow, Real.sq_sqrt h1ζ₁.le, Real.sq_sqrt h1ζ₂.le] at hpow
  have hinv_lt : (1 - elfvingZeta (k + 1)) / (1 - elfvingZeta (k + 1) ^ (k + 1)) ^ 2 <
      (1 - elfvingZeta k) / (1 - elfvingZeta k ^ k) ^ 2 := by
    have hpos1 : 0 < (1 - elfvingZeta k ^ k) ^ 2 / (1 - elfvingZeta k) :=
      div_pos (sq_pos_of_pos h1ζ₁k) h1ζ₁
    have hinv := inv_strictAnti₀ hpos1 hsq_lt
    rwa [inv_div, inv_div] at hinv
  rw [psi2Rule_def, psi2Rule_def]
  split_ifs <;> try omega
  exact mul_lt_mul_of_pos_left hinv_lt (by positivity)

/-- Strict descending monotonicity of `psi2Rule sbar` on `Set.Ici 2`. -/
theorem psi2Rule_strictAnti {sbar : ℝ} (hs : 0 < sbar) :
    StrictAntiOn (psi2Rule sbar) (Set.Ici 2) :=
  strictAntiOn_Ici_of_step fun _ hk ↦ psi2Rule_step_lt hs hk

/-- Boundary counterexample showing `psi2Rule` increases from `k = 1` to `k = 2`. -/
theorem psi2Rule_one_lt_two {sbar : ℝ} (hs : 0 < sbar) :
    psi2Rule sbar 1 < psi2Rule sbar 2 := by
  rw [psi2Rule_def, psi2Rule_def]
  split_ifs <;> try omega
  rw [elfvingZeta_two]
  have hsqrt : Real.sqrt 2 < (27 / 16 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hmul : 2 * sbar⁻¹ ^ 2 * ((1 - (1 / 3 : ℝ)) / (1 - (1 / 3 : ℝ) ^ 2) ^ 2) =
      (27 / 16 : ℝ) * sbar⁻¹ ^ 2 := by ring
  rw [hmul]
  exact mul_lt_mul_of_pos_right hsqrt (by positivity)

/-- Positivity of the `Ψ₃` relaxation rule for `0 < sbar`, any `r : ℝ`, and every `k : ℕ`. -/
theorem psi3Rule_pos {sbar r : ℝ} (hs : 0 < sbar) (k : ℕ) : 0 < psi3Rule sbar r k := by
  rw [psi3Rule_def]
  split_ifs with hk
  · positivity
  · have hζ := elfvingZeta_mem_Ioo (by omega : 2 ≤ k)
    have h1ζ : 0 < 1 - elfvingZeta k := sub_pos.mpr hζ.2
    have h1ζk : 0 < 1 - elfvingZeta k ^ k :=
      sub_pos.mpr (pow_lt_one₀ hζ.1.le hζ.2 (by omega))
    have hrpow : 0 < (1 - elfvingZeta k) ^ (1 - r) := Real.rpow_pos_of_pos h1ζ _
    positivity

/-- Single-step strict decrease `psi3Rule sbar r (k + 1) < psi3Rule sbar r k` for `1 < r` and
`k ≥ 2`, combining `elfvingZeta_strictMono` and `elfvingZeta_pow_strictMono`. -/
theorem psi3Rule_step_lt {sbar r : ℝ} (hs : 0 < sbar) (hr : 1 < r) {k : ℕ} (hk : 2 ≤ k) :
    psi3Rule sbar r (k + 1) < psi3Rule sbar r k := by
  obtain ⟨h1ζ₁, h1ζ₂, _, h1ζ₂k, hζ_lt, hζk_lt⟩ := elfvingZeta_step_pos_facts hk
  have hnum_lt : (1 - elfvingZeta (k + 1) ^ (k + 1)) ^ 2 < (1 - elfvingZeta k ^ k) ^ 2 :=
    pow_lt_pow_left₀ (sub_lt_sub_left hζk_lt 1) h1ζ₂k.le (by omega)
  have hpow_lt : (1 - elfvingZeta (k + 1)) ^ (r - 1) < (1 - elfvingZeta k) ^ (r - 1) :=
    Real.rpow_lt_rpow h1ζ₂.le (sub_lt_sub_left hζ_lt 1) (sub_pos.mpr hr)
  have hrewrite : ∀ x : ℝ, 0 ≤ x → (x ^ (1 - r))⁻¹ = x ^ (r - 1) := fun x hx ↦ by
    rw [← Real.rpow_neg hx, neg_sub]
  rw [psi3Rule_def, psi3Rule_def]
  split_ifs <;> try omega
  rw [div_eq_mul_inv, div_eq_mul_inv, hrewrite (1 - elfvingZeta (k + 1)) h1ζ₂.le,
    hrewrite (1 - elfvingZeta k) h1ζ₁.le]
  have hprod : (1 - elfvingZeta (k + 1) ^ (k + 1)) ^ 2 * (1 - elfvingZeta (k + 1)) ^ (r - 1) <
      (1 - elfvingZeta k ^ k) ^ 2 * (1 - elfvingZeta k) ^ (r - 1) :=
    mul_lt_mul'' hnum_lt hpow_lt (sq_nonneg _) (Real.rpow_nonneg h1ζ₂.le _)
  exact mul_lt_mul_of_pos_left hprod (by positivity)

/-- Strict descending monotonicity of `psi3Rule sbar r` on `Set.Ici 2` for `1 < r`. -/
theorem psi3Rule_strictAnti {sbar r : ℝ} (hs : 0 < sbar) (hr : 1 < r) :
    StrictAntiOn (psi3Rule sbar r) (Set.Ici 2) :=
  strictAntiOn_Ici_of_step fun _ hk ↦ psi3Rule_step_lt hs hr hk

/-- At `r = 3 / 2`, `psi3Rule sbar (3 / 2) 2 < psi3Rule sbar (3 / 2) 1`. -/
theorem psi3Rule_two_lt_one_three_halves {sbar : ℝ} (hs : 0 < sbar) :
    psi3Rule sbar (3 / 2) 2 < psi3Rule sbar (3 / 2) 1 := by
  rw [psi3Rule_def, psi3Rule_def]
  split_ifs <;> try omega
  rw [elfvingZeta_two]
  have hrw : ((1 - (1 / 3 : ℝ)) ^ (1 - (3 / 2 : ℝ)))⁻¹ = Real.sqrt (2 / 3) := by
    rw [show (1 - (3 / 2 : ℝ)) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by norm_num), inv_inv,
      ← Real.sqrt_eq_rpow]
    norm_num
  rw [div_eq_mul_inv, hrw]
  have hnum : 2 * (1 - (1 / 3 : ℝ) ^ 2) ^ 2 * Real.sqrt (2 / 3) < Real.sqrt 2 := by
    have h1 : 2 * (1 - (1 / 3 : ℝ) ^ 2) ^ 2 * Real.sqrt (2 / 3) =
        (128 / 81 : ℝ) * Real.sqrt (2 / 3) := by ring
    rw [h1]
    refine (sq_lt_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  calc
    2 * sbar⁻¹ ^ 2 * ((1 - (1 / 3 : ℝ) ^ 2) ^ 2 * Real.sqrt (2 / 3))
        = (2 * (1 - (1 / 3 : ℝ) ^ 2) ^ 2 * Real.sqrt (2 / 3)) * sbar⁻¹ ^ 2 := by ring
    _ < Real.sqrt 2 * sbar⁻¹ ^ 2 := mul_lt_mul_of_pos_right hnum (by positivity)

/-- At `r = 2`, `psi3Rule sbar 2 2 < psi3Rule sbar 2 1`. -/
theorem psi3Rule_two_lt_one_two {sbar : ℝ} (hs : 0 < sbar) :
    psi3Rule sbar 2 2 < psi3Rule sbar 2 1 := by
  rw [psi3Rule_def, psi3Rule_def]
  split_ifs <;> try omega
  rw [elfvingZeta_two]
  have hrw : (1 - (1 / 3 : ℝ)) ^ (1 - (2 : ℝ)) = (3 / 2 : ℝ) := by
    rw [show (1 - (2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]; norm_num
  rw [hrw]
  have hcoeff : (256 / 243 : ℝ) < Real.sqrt 2 :=
    (Real.lt_sqrt (by positivity)).mpr (by norm_num)
  calc
    2 * sbar⁻¹ ^ 2 * ((1 - (1 / 3 : ℝ) ^ 2) ^ 2 / (3 / 2 : ℝ))
        = (256 / 243 : ℝ) * sbar⁻¹ ^ 2 := by ring
    _ < Real.sqrt 2 * sbar⁻¹ ^ 2 := mul_lt_mul_of_pos_right hcoeff (by positivity)

/-- At `r = 5 / 4`, `psi3Rule` increases from `k = 1` to `k = 2`, showing `k ≥ 2` is necessary in
`psi3Rule_strictAnti` for general `r ∈ (1, 2]`. -/
theorem psi3Rule_one_lt_two_five_fourths {sbar : ℝ} (hs : 0 < sbar) :
    psi3Rule sbar (5 / 4) 1 < psi3Rule sbar (5 / 4) 2 := by
  rw [psi3Rule_def, psi3Rule_def]
  split_ifs <;> try omega
  rw [elfvingZeta_two]
  have hrw : ((1 - (1 / 3 : ℝ)) ^ (1 - (5 / 4 : ℝ)))⁻¹ = (2 / 3 : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [show (1 - (5 / 4 : ℝ)) = -((1 : ℝ) / 4) by norm_num, Real.rpow_neg (by norm_num), inv_inv]
    norm_num
  rw [div_eq_mul_inv, hrw]
  have hrpow_gt : (9 / 10 : ℝ) < (2 / 3 : ℝ) ^ ((1 : ℝ) / 4) := by
    refine (pow_lt_pow_iff_left₀ (by norm_num) (Real.rpow_nonneg (by norm_num) _)
      (by omega : 4 ≠ 0)).mp ?_
    rw [← Real.rpow_natCast ((2 / 3 : ℝ) ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hsqrt : Real.sqrt 2 < (64 / 45 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hcoeff : Real.sqrt 2 < 2 * (1 - (1 / 3 : ℝ) ^ 2) ^ 2 * (2 / 3 : ℝ) ^ ((1 : ℝ) / 4) := by
    calc
      Real.sqrt 2 < (64 / 45 : ℝ) := hsqrt
      _ = 2 * (1 - (1 / 3 : ℝ) ^ 2) ^ 2 * (9 / 10 : ℝ) := by norm_num
      _ < 2 * (1 - (1 / 3 : ℝ) ^ 2) ^ 2 * (2 / 3 : ℝ) ^ ((1 : ℝ) / 4) :=
        mul_lt_mul_of_pos_left hrpow_gt (by norm_num)
  calc
    Real.sqrt 2 * sbar⁻¹ ^ 2
        < (2 * (1 - (1 / 3 : ℝ) ^ 2) ^ 2 * (2 / 3 : ℝ) ^ ((1 : ℝ) / 4)) * sbar⁻¹ ^ 2 :=
      mul_lt_mul_of_pos_right hcoeff (by positivity)
    _ = 2 * sbar⁻¹ ^ 2 * ((1 - (1 / 3 : ℝ) ^ 2) ^ 2 * (2 / 3 : ℝ) ^ ((1 : ℝ) / 4)) := by ring

end PsiRules

/-! ### Part 2: Block-Weighted Norm Bounds and `Γ`-Rule Properties -/

section GammaRuleProps

private lemma cfcSqrt_transpose_eq {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    (CFC.sqrt M)ᵀ = CFC.sqrt M := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg M)).isHermitian.eq]

private lemma cfcSqrt_det_ne_zero {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef) :
    (CFC.sqrt M).det ≠ 0 := by
  intro hd
  have hpos := hM.det_pos
  rw [← CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg, Matrix.det_mul, hd, mul_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma hatMatrix_ne_zero {m n : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) : CFC.sqrt M * A ≠ 0 := by
  intro h0
  apply hA
  calc
    A = ((CFC.sqrt M)⁻¹ * CFC.sqrt M) * A := by
      rw [Matrix.nonsing_inv_mul _ (cfcSqrt_det_ne_zero hM).isUnit, Matrix.one_mul]
    _ = (CFC.sqrt M)⁻¹ * (CFC.sqrt M * A) := Matrix.mul_assoc _ _ _
    _ = 0 := by rw [h0, Matrix.mul_zero]

private lemma norm_transpose_mul_posSemidef_le {m n : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    ‖Aᵀ.toEuclideanLin (M.toEuclideanLin v)‖ ≤
      Matrix.spectralNorm (CFC.sqrt M * A) * ‖(CFC.sqrt M).toEuclideanLin v‖ := by
  have hfac : Aᵀ.toEuclideanLin (M.toEuclideanLin v) =
      (CFC.sqrt M * A)ᵀ.toEuclideanLin ((CFC.sqrt M).toEuclideanLin v) := by
    apply WithLp.ofLp_injective 2
    calc
      Aᵀ *ᵥ (M *ᵥ v.ofLp)
          = Aᵀ *ᵥ ((CFC.sqrt M * CFC.sqrt M) *ᵥ v.ofLp) := by
            rw [CFC.sqrt_mul_sqrt_self M hM.nonneg]
      _ = (Aᵀ * CFC.sqrt M) *ᵥ (CFC.sqrt M *ᵥ v.ofLp) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = (CFC.sqrt M * A)ᵀ *ᵥ (CFC.sqrt M *ᵥ v.ofLp) := by
            rw [Matrix.transpose_mul, cfcSqrt_transpose_eq]
  rw [hfac, ← Matrix.spectralNorm_transpose (CFC.sqrt M * A)]
  exact Matrix.norm_toEuclideanLin_le_spectralNorm _ _

/-- Positivity of `sigmaMin M A` when `A t ≠ 0` and `(M t).PosDef` for all `t`. -/
theorem sigmaMin_pos {p n : ℕ} [NeZero p] {m : Fin p → ℕ}
    {M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ}
    {A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ}
    (hMA : ∀ t, A t ≠ 0 ∧ (M t).PosDef) : 0 < sigmaMin M A := by
  rw [sigmaMin_def, Finset.lt_inf'_iff]
  exact fun t _ ↦ Matrix.minPosSingularValue_pos_iff.mpr (hatMatrix_ne_zero (hMA t).2 (hMA t).1)

/-- Positivity of `sigmaMax M A` when `A t ≠ 0` and `(M t).PosDef` for all `t`. -/
theorem sigmaMax_pos {p n : ℕ} [NeZero p] {m : Fin p → ℕ}
    {M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ}
    {A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ}
    (hMA : ∀ t, A t ≠ 0 ∧ (M t).PosDef) : 0 < sigmaMax M A := by
  rw [sigmaMax_def]
  have hne := hatMatrix_ne_zero (hMA 0).2 (hMA 0).1
  have hpos : 0 < Matrix.spectralNorm (CFC.sqrt (M 0) * A 0) :=
    lt_of_le_of_ne (Matrix.spectralNorm_nonneg _)
      (Ne.symm (mt (Matrix.spectralNorm_eq_zero_iff _).mp hne))
  exact hpos.trans_le (Finset.le_sup'
    (fun t : Fin p ↦ Matrix.spectralNorm (CFC.sqrt (M t) * A t)) (Finset.mem_univ (0 : Fin p)))

/-- Nonnegativity of `deltaHat M A deltaB`. -/
theorem deltaHat_nonneg {p n : ℕ} [NeZero p] {m : Fin p → ℕ}
    (M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ)
    (A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ)
    (deltaB : ∀ t : Fin p, EuclideanSpace ℝ (Fin (m t))) : 0 ≤ deltaHat M A deltaB := by
  rw [deltaHat_def]
  exact (norm_nonneg _).trans (Finset.le_sup'
    (fun t : Fin p ↦ ‖(A t)ᵀ.toEuclideanLin ((M t).toEuclideanLin (deltaB t))‖)
    (Finset.mem_univ (0 : Fin p)))

/-- Nonnegativity of `betaWeighted M v`. -/
theorem betaWeighted_nonneg {p : ℕ} [NeZero p] {m : Fin p → ℕ}
    (M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ)
    (v : ∀ t : Fin p, EuclideanSpace ℝ (Fin (m t))) : 0 ≤ betaWeighted M v := by
  rw [betaWeighted_def]
  exact (norm_nonneg _).trans (Finset.le_sup'
    (fun t : Fin p ↦ ‖(CFC.sqrt (M t)).toEuclideanLin (v t)‖) (Finset.mem_univ (0 : Fin p)))

/-- Positivity of `betaWeighted M v` when each `M t` is positive definite and some `v t ≠ 0`. -/
theorem betaWeighted_pos_of_ne_zero {p : ℕ} [NeZero p] {m : Fin p → ℕ}
    (M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ) (hM : ∀ t, (M t).PosDef)
    (v : ∀ t : Fin p, EuclideanSpace ℝ (Fin (m t))) (hv : ∃ t, v t ≠ 0) :
    0 < betaWeighted M v := by
  obtain ⟨t, ht⟩ := hv
  have hne : (CFC.sqrt (M t)).toEuclideanLin (v t) ≠ 0 := fun h0 ↦ ht <|
    WithLp.ofLp_injective 2 <| by
      have hvec : CFC.sqrt (M t) *ᵥ (v t).ofLp = 0 := congrArg WithLp.ofLp h0
      calc
        (v t).ofLp = ((CFC.sqrt (M t))⁻¹ * CFC.sqrt (M t)) *ᵥ (v t).ofLp := by
          rw [Matrix.nonsing_inv_mul _ (cfcSqrt_det_ne_zero (hM t)).isUnit, Matrix.one_mulVec]
        _ = (CFC.sqrt (M t))⁻¹ *ᵥ (CFC.sqrt (M t) *ᵥ (v t).ofLp) :=
          (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hvec, Matrix.mulVec_zero]
  rw [betaWeighted_def]
  exact (norm_pos_iff.mpr hne).trans_le (Finset.le_sup'
    (fun s : Fin p ↦ ‖(CFC.sqrt (M s)).toEuclideanLin (v s)‖) (Finset.mem_univ t))

/-- Exact bound `δ̂ ≤ σ̄ * β_{δb}` for positive-semidefinite weights `M_t`. -/
theorem deltaHat_le_sigmaMax_mul_betaWeighted {p n : ℕ} [NeZero p] {m : Fin p → ℕ}
    (M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ)
    (A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ)
    (hM : ∀ t, (M t).PosSemidef)
    (deltaB : ∀ t : Fin p, EuclideanSpace ℝ (Fin (m t))) :
    deltaHat M A deltaB ≤ sigmaMax M A * betaWeighted M deltaB := by
  rw [deltaHat_def]
  refine Finset.sup'_le Finset.univ_nonempty _ fun t _ ↦ ?_
  have h1 := norm_transpose_mul_posSemidef_le (hM t) (A t) (deltaB t)
  have hσ : Matrix.spectralNorm (CFC.sqrt (M t) * A t) ≤ sigmaMax M A := by
    rw [sigmaMax_def]
    exact Finset.le_sup' (fun s : Fin p ↦ Matrix.spectralNorm (CFC.sqrt (M s) * A s))
      (Finset.mem_univ t)
  have hβ : ‖(CFC.sqrt (M t)).toEuclideanLin (deltaB t)‖ ≤ betaWeighted M deltaB := by
    rw [betaWeighted_def]
    exact Finset.le_sup' (fun s : Fin p ↦ ‖(CFC.sqrt (M s)).toEuclideanLin (deltaB s)‖)
      (Finset.mem_univ t)
  exact h1.trans (mul_le_mul hσ hβ (norm_nonneg _)
    ((Matrix.spectralNorm_nonneg _).trans hσ))

/-- Single-block initial gradient norm bound `‖u(0, b)‖ ≤ ‖M^{1/2} A‖ ‖M^{1/2} b‖`. -/
theorem regGradStep_zero_norm_le_block {m n : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : M.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ) (α : ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    ‖regGradStep M A α 0 b‖ ≤
      Matrix.spectralNorm (CFC.sqrt M * A) * ‖(CFC.sqrt M).toEuclideanLin b‖ := by
  rw [regGradStep_apply, map_zero, sub_zero, smul_zero, sub_zero]
  exact norm_transpose_mul_posSemidef_le hM A b

/-- Block-uniform bound `‖u_t(0, b^t)‖ ≤ σ̄ * β_b` (`‖A_tᵀ M_t b^t‖ ≤ σ̄ β_b`). -/
theorem regGradStep_zero_norm_le {p n : ℕ} [NeZero p] {m : Fin p → ℕ}
    (M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ)
    (A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ)
    (hM : ∀ t, (M t).PosSemidef) (b : ∀ t : Fin p, EuclideanSpace ℝ (Fin (m t)))
    (α : ℝ) (t : Fin p) :
    ‖regGradStep (M t) (A t) α 0 (b t)‖ ≤ sigmaMax M A * betaWeighted M b := by
  have h1 := regGradStep_zero_norm_le_block (M t) (hM t) (A t) α (b t)
  have hσ : Matrix.spectralNorm (CFC.sqrt (M t) * A t) ≤ sigmaMax M A := by
    rw [sigmaMax_def]
    exact Finset.le_sup' (fun s : Fin p ↦ Matrix.spectralNorm (CFC.sqrt (M s) * A s))
      (Finset.mem_univ t)
  have hβ : ‖(CFC.sqrt (M t)).toEuclideanLin (b t)‖ ≤ betaWeighted M b := by
    rw [betaWeighted_def]
    exact Finset.le_sup' (fun s : Fin p ↦ ‖(CFC.sqrt (M s)).toEuclideanLin (b s)‖)
      (Finset.mem_univ t)
  exact h1.trans (mul_le_mul hσ hβ (norm_nonneg _)
    ((Matrix.spectralNorm_nonneg _).trans hσ))

/-- Initial heuristic anchor `û_0 ≤ σ̄ * β_bBar` when `xBar 0 = 0`. -/
theorem uHatMax_zero_le {p n : ℕ} [NeZero p] {m : Fin p → ℕ}
    (M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ)
    (A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ)
    (hM : ∀ t, (M t).PosSemidef) (bBar : ∀ t : Fin p, EuclideanSpace ℝ (Fin (m t)))
    (idx : ℕ → Fin p) (α : ℝ) (xBar : ℕ → EuclideanSpace ℝ (Fin n)) (hx0 : xBar 0 = 0) :
    uHatMax M A bBar idx α xBar 0 ≤ sigmaMax M A * betaWeighted M bBar := by
  rw [uHatMax_def]
  refine Finset.sup'_le Finset.nonempty_range_add_one _ fun s hs ↦ ?_
  have hs0 : s = 0 := Nat.lt_one_iff.mp (Finset.mem_range.mp hs)
  rw [hs0, hx0]
  exact regGradStep_zero_norm_le M A hM bBar α (idx 0)

/-- Positivity of `ℬ = gammaB betaB betaDeltaB` for `0 < betaB` and `0 ≤ betaDeltaB`. -/
theorem gammaB_pos {betaB betaDeltaB : ℝ} (hβ : 0 < betaB) (hd : 0 ≤ betaDeltaB) :
    0 < gammaB betaB betaDeltaB := by
  rw [gammaB_def]
  positivity

/-- Positivity of `𝒵_{k,r} = gammaZ r k` for `k ≥ 2` and any `r : ℝ`. -/
theorem gammaZ_pos (r : ℝ) {k : ℕ} (hk : 2 ≤ k) : 0 < gammaZ r k := by
  have hζ := elfvingZeta_mem_Ioo hk
  have h1ζ : 0 < 1 - elfvingZeta k := sub_pos.mpr hζ.2
  have h1ζk : 0 < 1 - elfvingZeta k ^ k :=
    sub_pos.mpr (pow_lt_one₀ hζ.1.le hζ.2 (by omega))
  rw [gammaZ_def]
  positivity

/-- Strict lower bound `1 < 𝒵_{k,r}` for `1 ≤ r` and `k ≥ 2`. -/
theorem one_lt_gammaZ {r : ℝ} (hr : 1 ≤ r) {k : ℕ} (hk : 2 ≤ k) : 1 < gammaZ r k := by
  have hζ := elfvingZeta_mem_Ioo hk
  have h1ζ : 0 < 1 - elfvingZeta k := sub_pos.mpr hζ.2
  have h1ζ_lt1 : 1 - elfvingZeta k < 1 := by linarith [hζ.1]
  have h1ζk : 0 < 1 - elfvingZeta k ^ k :=
    sub_pos.mpr (pow_lt_one₀ hζ.1.le hζ.2 (by omega))
  have h1ζk_lt1 : 1 - elfvingZeta k ^ k < 1 := by linarith [pow_pos hζ.1 k]
  have hnum : 1 ≤ (1 - elfvingZeta k) ^ ((1 - r) / 2) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1ζ h1ζ_lt1.le (by linarith)
  have hden : Real.sqrt (1 - elfvingZeta k ^ k) < 1 :=
    (Real.sqrt_lt' one_pos).mpr (by linarith)
  rw [gammaZ_def]
  exact (one_lt_div (Real.sqrt_pos.mpr h1ζk)).mpr (hden.trans_le hnum)

/-- Lower bound `1 ≤ 𝒵_{k,r}` for `1 ≤ r` and `k ≥ 2`. -/
theorem one_le_gammaZ {r : ℝ} (hr : 1 ≤ r) {k : ℕ} (hk : 2 ≤ k) : 1 ≤ gammaZ r k :=
  (one_lt_gammaZ hr hk).le

/-- Single-step strict increase `𝒵_{k,r} < 𝒵_{k+1,r}` for `1 ≤ r` and `k ≥ 2`. -/
theorem gammaZ_step_lt {r : ℝ} (hr : 1 ≤ r) {k : ℕ} (hk : 2 ≤ k) :
    gammaZ r k < gammaZ r (k + 1) := by
  obtain ⟨_, h1ζ₂, h1ζ₁k, h1ζ₂k, hζ_lt, hζk_lt⟩ := elfvingZeta_step_pos_facts hk
  have hnum : (1 - elfvingZeta k) ^ ((1 - r) / 2) ≤ (1 - elfvingZeta (k + 1)) ^ ((1 - r) / 2) :=
    Real.rpow_le_rpow_of_nonpos h1ζ₂ (sub_le_sub_left hζ_lt.le 1) (by linarith)
  have hden : Real.sqrt (1 - elfvingZeta (k + 1) ^ (k + 1)) < Real.sqrt (1 - elfvingZeta k ^ k) :=
    Real.sqrt_lt_sqrt h1ζ₂k.le (sub_lt_sub_left hζk_lt 1)
  have hinv : (Real.sqrt (1 - elfvingZeta k ^ k))⁻¹ <
      (Real.sqrt (1 - elfvingZeta (k + 1) ^ (k + 1)))⁻¹ :=
    inv_strictAnti₀ (Real.sqrt_pos.mpr h1ζ₂k) hden
  rw [gammaZ_def, gammaZ_def, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hnum hinv
    (inv_pos.mpr (Real.sqrt_pos.mpr h1ζ₁k)).le (Real.rpow_pos_of_pos h1ζ₂ _)

/-- Strict monotonicity of `gammaZ r` on `Set.Ici 2` for `1 ≤ r`. -/
theorem gammaZ_strictMono {r : ℝ} (hr : 1 ≤ r) : StrictMonoOn (gammaZ r) (Set.Ici 2) :=
  strictMonoOn_Ici_of_step fun _ hk ↦ gammaZ_step_lt hr hk

private lemma gammaRule_of_le_one (sbar betaB betaDeltaB r : ℝ) {k : ℕ} (hk : k ≤ 1) :
    gammaRule sbar betaB betaDeltaB r k = Real.sqrt 2 / sbar ^ 2 := by
  rw [gammaRule_def, ite_eq_left_iff.mpr fun h ↦ absurd hk h]

/-- Rationalized positive-denominator form of `gammaRule sbar betaB betaDeltaB r k` for
`k ≥ 2`. -/
theorem gammaRule_eq_inv {sbar betaB betaDeltaB r : ℝ} (hs : 0 < sbar) (hβ : 0 < betaB)
    (hd : 0 ≤ betaDeltaB) {k : ℕ} (hk : 2 ≤ k) :
    gammaRule sbar betaB betaDeltaB r k =
      gammaB betaB betaDeltaB ^ 2 /
        (2 * sbar ^ 2 * betaB ^ 2 *
          (gammaB betaB betaDeltaB + (gammaZ r k * betaDeltaB) ^ 2 +
            gammaZ r k * betaDeltaB *
              Real.sqrt ((gammaZ r k * betaDeltaB) ^ 2 + 2 * gammaB betaB betaDeltaB))) := by
  set B := gammaB betaB betaDeltaB
  set Z := gammaZ r k
  set u := Z * betaDeltaB
  have hB : 0 < B := gammaB_pos hβ hd
  have hZ : 0 < Z := gammaZ_pos r hk
  have hu : 0 ≤ u := mul_nonneg hZ.le hd
  have hrad : 0 < u ^ 2 + 2 * B := by positivity
  have hP : 0 < B + u ^ 2 + u * Real.sqrt (u ^ 2 + 2 * B) := by positivity
  have hmul : (B + u ^ 2 - u * Real.sqrt (u ^ 2 + 2 * B)) *
      (B + u ^ 2 + u * Real.sqrt (u ^ 2 + 2 * B)) = B ^ 2 := by
    have hsq : Real.sqrt (u ^ 2 + 2 * B) ^ 2 = u ^ 2 + 2 * B := Real.sq_sqrt hrad.le
    linear_combination -u ^ 2 * hsq
  rw [gammaRule_def]
  split_ifs <;> try omega
  rw [show Z ^ 2 * betaDeltaB ^ 2 = u ^ 2 by dsimp [u]; ring, show Z * betaDeltaB = u from rfl]
  exact eq_div_of_mul_eq (by positivity) (by
    calc
      (B + u ^ 2 - u * Real.sqrt (u ^ 2 + 2 * B)) / (2 * sbar ^ 2 * betaB ^ 2) *
          (2 * sbar ^ 2 * betaB ^ 2 * (B + u ^ 2 + u * Real.sqrt (u ^ 2 + 2 * B)))
          = (B + u ^ 2 - u * Real.sqrt (u ^ 2 + 2 * B)) *
              (B + u ^ 2 + u * Real.sqrt (u ^ 2 + 2 * B)) := by
            field_simp [hs.ne', hβ.ne']
      _ = B ^ 2 := hmul)

/-- Positivity of `gammaRule sbar betaB betaDeltaB r k` for all `k : ℕ` under `0 < sbar`,
`0 < betaB`, `0 ≤ betaDeltaB`. -/
theorem gammaRule_pos {sbar betaB betaDeltaB r : ℝ} (hs : 0 < sbar) (hβ : 0 < betaB)
    (hd : 0 ≤ betaDeltaB) (k : ℕ) : 0 < gammaRule sbar betaB betaDeltaB r k := by
  by_cases hk : k ≤ 1
  · rw [gammaRule_of_le_one sbar betaB betaDeltaB r hk]; positivity
  · have hk2 : 2 ≤ k := by omega
    rw [gammaRule_eq_inv hs hβ hd hk2]
    have hB : 0 < gammaB betaB betaDeltaB := gammaB_pos hβ hd
    have hZ : 0 < gammaZ r k := gammaZ_pos r hk2
    positivity

/-- In the noise-free case `β_{δb} = 0`, the `Γ`-rule reduces to the constant `θ_0`. -/
theorem gammaRule_const_of_betaDeltaB_eq_zero {sbar betaB : ℝ} (hβ : 0 < betaB) (r : ℝ)
    (k : ℕ) : gammaRule sbar betaB 0 r k = Real.sqrt 2 / sbar ^ 2 := by
  rw [gammaRule_def]
  split_ifs
  · rfl
  · simp only [gammaB_def, add_zero, mul_zero, zero_mul, sub_zero]
    by_cases hs : sbar = 0
    · simp [hs]
    · field_simp [hs, hβ.ne']
      ring

/-- Exact characterization of `θ_k ≤ θ_0` for `k ≥ 2` and `0 < β_{δb}`: it holds if and only
if `√2 ≤ 𝒵_{k,r}^2` (equivalently `2 ≤ 𝒵_{k,r}^4`). -/
theorem gammaRule_le_init_iff {sbar betaB betaDeltaB r : ℝ} (hs : 0 < sbar) (hβ : 0 < betaB)
    (hd : 0 < betaDeltaB) {k : ℕ} (hk : 2 ≤ k) :
    gammaRule sbar betaB betaDeltaB r k ≤ Real.sqrt 2 / sbar ^ 2 ↔
      Real.sqrt 2 ≤ gammaZ r k ^ 2 := by
  set B := gammaB betaB betaDeltaB
  set Z := gammaZ r k
  have hB : 0 < B := gammaB_pos hβ hd.le
  have hZ : 0 < Z := gammaZ_pos r hk
  have hB_def : B = 2 * Real.sqrt 2 * betaB * (betaB + betaDeltaB) := gammaB_def _ _
  rw [gammaRule_def]
  split_ifs <;> try omega
  have hdiv : (B + Z ^ 2 * betaDeltaB ^ 2 -
        Z * betaDeltaB * Real.sqrt (Z ^ 2 * betaDeltaB ^ 2 + 2 * B)) /
      (2 * sbar ^ 2 * betaB ^ 2) ≤ Real.sqrt 2 / sbar ^ 2 ↔
      B + Z ^ 2 * betaDeltaB ^ 2 -
        Z * betaDeltaB * Real.sqrt (Z ^ 2 * betaDeltaB ^ 2 + 2 * B) ≤
      2 * Real.sqrt 2 * betaB ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : (B + Z ^ 2 * betaDeltaB ^ 2 -
          Z * betaDeltaB * Real.sqrt (Z ^ 2 * betaDeltaB ^ 2 + 2 * B)) * sbar ^ 2 ≤
        Real.sqrt 2 * (2 * sbar ^ 2 * betaB ^ 2) ↔
        (B + Z ^ 2 * betaDeltaB ^ 2 -
          Z * betaDeltaB * Real.sqrt (Z ^ 2 * betaDeltaB ^ 2 + 2 * B)) * sbar ^ 2 ≤
        (2 * Real.sqrt 2 * betaB ^ 2) * sbar ^ 2 := by ring_nf
    rw [hmul, mul_le_mul_iff_left₀ (sq_pos_of_pos hs)]
  rw [hdiv]
  have hB_diff : B - 2 * Real.sqrt 2 * betaB ^ 2 = 2 * Real.sqrt 2 * betaB * betaDeltaB := by
    rw [hB_def]; ring
  have hrearr : B + Z ^ 2 * betaDeltaB ^ 2 -
        Z * betaDeltaB * Real.sqrt (Z ^ 2 * betaDeltaB ^ 2 + 2 * B) ≤
      2 * Real.sqrt 2 * betaB ^ 2 ↔
      betaDeltaB * (2 * Real.sqrt 2 * betaB + Z ^ 2 * betaDeltaB) ≤
      betaDeltaB * (Z * Real.sqrt (Z ^ 2 * betaDeltaB ^ 2 + 2 * B)) := by
    constructor <;> intro h <;> linarith
  rw [hrearr, mul_le_mul_iff_right₀ hd]
  have hsq : 2 * Real.sqrt 2 * betaB + Z ^ 2 * betaDeltaB ≤
      Z * Real.sqrt (Z ^ 2 * betaDeltaB ^ 2 + 2 * B) ↔
      (2 * Real.sqrt 2 * betaB + Z ^ 2 * betaDeltaB) ^ 2 ≤
      (Z * Real.sqrt (Z ^ 2 * betaDeltaB ^ 2 + 2 * B)) ^ 2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).symm
  rw [hsq, mul_pow, Real.sq_sqrt (by positivity), hB_def]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hid : (2 * Real.sqrt 2 * betaB + Z ^ 2 * betaDeltaB) ^ 2 +
      4 * Real.sqrt 2 * Z ^ 2 * betaB ^ 2 - 4 * Real.sqrt 2 ^ 2 * betaB ^ 2 =
      Z ^ 2 * (Z ^ 2 * betaDeltaB ^ 2 +
        2 * (2 * Real.sqrt 2 * betaB * (betaB + betaDeltaB))) := by
    ring
  have hid2 : 4 * Real.sqrt 2 * betaB ^ 2 * Real.sqrt 2 =
      4 * Real.sqrt 2 ^ 2 * betaB ^ 2 := by
    ring
  constructor
  · intro h
    have h4' : 4 * Real.sqrt 2 * betaB ^ 2 * Real.sqrt 2 ≤
        4 * Real.sqrt 2 * betaB ^ 2 * Z ^ 2 := by
      linarith [h, hid, hid2]
    exact le_of_mul_le_mul_left h4' (by positivity)
  · intro hZ2
    have hmul : 4 * Real.sqrt 2 * betaB ^ 2 * Real.sqrt 2 ≤
        4 * Real.sqrt 2 * betaB ^ 2 * Z ^ 2 :=
      mul_le_mul_of_nonneg_left hZ2 (by positivity)
    linarith [hmul, hid, hid2]

/-- Sufficient condition for `θ_k ≤ θ_0` under the `Γ`-rule for `k ≥ 2`. -/
theorem gammaRule_le_init {sbar betaB betaDeltaB r : ℝ} (hs : 0 < sbar) (hβ : 0 < betaB)
    (hd : 0 ≤ betaDeltaB) {k : ℕ} (hk : 2 ≤ k)
    (hcond : betaDeltaB = 0 ∨ Real.sqrt 2 ≤ gammaZ r k ^ 2) :
    gammaRule sbar betaB betaDeltaB r k ≤ Real.sqrt 2 / sbar ^ 2 := by
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · rw [gammaRule_const_of_betaDeltaB_eq_zero hβ r k]
  · exact (gammaRule_le_init_iff hs hβ hd_pos hk).mpr (hcond.resolve_left hd_pos.ne')

/-- For `r = 2` and every `k ≥ 2`, `√2 ≤ 𝒵_{k,2}^2`, so `θ_k ≤ θ_0` holds unconditionally. -/
theorem sqrt_two_le_sq_gammaZ_two {k : ℕ} (hk : 2 ≤ k) :
    Real.sqrt 2 ≤ gammaZ 2 k ^ 2 := by
  have hζ := elfvingZeta_mem_Ioo hk
  have h1ζ : 0 < 1 - elfvingZeta k := sub_pos.mpr hζ.2
  have h1ζk : 0 < 1 - elfvingZeta k ^ k :=
    sub_pos.mpr (pow_lt_one₀ hζ.1.le hζ.2 (by omega))
  have hζ_ge : elfvingZeta 2 ≤ elfvingZeta k := by
    rcases eq_or_lt_of_le hk with rfl | hgt
    · exact le_rfl
    · exact (elfvingZeta_strictMono (Set.mem_Ici.mpr (le_refl 2))
        (Set.mem_Ici.mpr (by omega)) hgt).le
  have hζk_ge : elfvingZeta 2 ^ 2 ≤ elfvingZeta k ^ k := by
    clear hζ h1ζ h1ζk hζ_ge
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => exact ih.trans (elfvingZeta_pow_strictMono hm).le
  rw [elfvingZeta_two] at hζ_ge hζk_ge
  have hprod : (1 - elfvingZeta k) * (1 - elfvingZeta k ^ k) ≤ 16 / 27 := by
    have h1 : 1 - elfvingZeta k ≤ 2 / 3 := by linarith
    have h2 : 1 - elfvingZeta k ^ k ≤ 8 / 9 := by linarith
    exact (mul_le_mul h1 h2 h1ζk.le (by norm_num)).trans_eq (by norm_num)
  have hgam : gammaZ 2 k ^ 2 = ((1 - elfvingZeta k) * (1 - elfvingZeta k ^ k))⁻¹ := by
    rw [gammaZ_def, div_pow, Real.sq_sqrt h1ζk.le, show ((1 - (2 : ℝ)) / 2) = -(1 / 2 : ℝ) by
      norm_num, ← Real.rpow_natCast ((1 - elfvingZeta k) ^ (-(1 / 2 : ℝ))) 2,
      ← Real.rpow_mul h1ζ.le, show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num,
      Real.rpow_neg_one]
    field_simp [h1ζ.ne', h1ζk.ne']
  rw [hgam]
  have hinv : (27 / 16 : ℝ) ≤ ((1 - elfvingZeta k) * (1 - elfvingZeta k ^ k))⁻¹ := by
    rw [show (27 / 16 : ℝ) = (16 / 27 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (mul_pos h1ζ h1ζk) hprod
  have hsqrt : Real.sqrt 2 ≤ (27 / 16 : ℝ) :=
    (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  exact hsqrt.trans hinv

/-- Counterexample showing `θ_k ≤ θ_0` under the `Γ`-rule fails in general on `r ∈ (1, 2]`:
at `k = 2, r = 3 / 2` (with `sbar = β_b = β_{δb} = 1`), `θ_0 < θ_2`. -/
theorem exists_gammaRule_gt_init :
    Real.sqrt 2 / 1 ^ 2 < gammaRule 1 1 1 (3 / 2) 2 := by
  by_contra hle
  push Not at hle
  have hZ2 := (gammaRule_le_init_iff one_pos one_pos one_pos (k := 2) le_rfl).mp hle
  rw [gammaZ_def, elfvingZeta_two] at hZ2
  have hZ2_eq : (((1 - (1 / 3 : ℝ)) ^ ((1 - (3 / 2 : ℝ)) / 2)) /
      Real.sqrt (1 - (1 / 3 : ℝ) ^ 2)) ^ 2 =
      (9 / 8 : ℝ) * (3 / 2 : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [div_pow, Real.sq_sqrt (by norm_num),
      ← Real.rpow_natCast ((1 - (1 / 3 : ℝ)) ^ ((1 - (3 / 2 : ℝ)) / 2)) 2,
      ← Real.rpow_mul (by norm_num)]
    have hpow : (1 - (1 / 3 : ℝ)) ^ (((1 - (3 / 2 : ℝ)) / 2) * (2 : ℕ)) =
        (3 / 2 : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [show (((1 - (3 / 2 : ℝ)) / 2) * (2 : ℕ)) = -(1 / 2 : ℝ) by norm_num,
        Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]
      norm_num
    rw [hpow]
    ring
  rw [hZ2_eq, ← Real.sqrt_eq_rpow] at hZ2
  have hsq : (Real.sqrt 2) ^ 2 ≤ ((9 / 8 : ℝ) * Real.sqrt (3 / 2)) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hZ2 2
  rw [Real.sq_sqrt (by norm_num), mul_pow, Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- Closed-form square root of `gammaRule sbar betaB betaDeltaB r k` for `k ≥ 2`. -/
theorem sqrt_gammaRule_eq {sbar betaB betaDeltaB r : ℝ} (hs : 0 < sbar) (hβ : 0 < betaB)
    (hd : 0 ≤ betaDeltaB) {k : ℕ} (hk : 2 ≤ k) :
    Real.sqrt (gammaRule sbar betaB betaDeltaB r k) =
      (Real.sqrt ((gammaZ r k * betaDeltaB) ^ 2 + 2 * gammaB betaB betaDeltaB) -
        gammaZ r k * betaDeltaB) / (2 * sbar * betaB) := by
  set B := gammaB betaB betaDeltaB
  set Z := gammaZ r k
  set u := Z * betaDeltaB
  set rhs : ℝ := (Real.sqrt (u ^ 2 + 2 * B) - u) / (2 * sbar * betaB)
  have hB : 0 < B := gammaB_pos hβ hd
  have hZ : 0 < Z := gammaZ_pos r hk
  have hu : 0 ≤ u := mul_nonneg hZ.le hd
  have hrad : 0 ≤ u ^ 2 + 2 * B := by positivity
  have hrhs_nn : 0 ≤ rhs := by
    have hlt : u < Real.sqrt (u ^ 2 + 2 * B) :=
      (Real.lt_sqrt hu).mpr (by linarith)
    exact div_nonneg (sub_nonneg.mpr hlt.le) (by positivity)
  have hsq : rhs ^ 2 = gammaRule sbar betaB betaDeltaB r k := by
    rw [gammaRule_def]
    split_ifs <;> try omega
    rw [show Z ^ 2 * betaDeltaB ^ 2 = u ^ 2 by dsimp [u]; ring, show Z * betaDeltaB = u from rfl]
    have hsqrt_sq : Real.sqrt (u ^ 2 + 2 * B) ^ 2 = u ^ 2 + 2 * B := Real.sq_sqrt hrad
    dsimp [rhs]
    rw [div_pow, sub_sq, hsqrt_sq]
    field_simp [hs.ne', hβ.ne']
    ring
  rw [← hsq, Real.sqrt_sq hrhs_nn]

/-- Exact quadratic design identity for the `Γ`-rule: for `k ≥ 2`, `0 < sbar`, `0 < betaB`,
`0 ≤ betaDeltaB`, and `θ_0 = √2 / sbar^2`,
`sbar * ((θ_0 - θ_k) * betaB + θ_0 * betaDeltaB) / √(θ_k) = betaDeltaB * 𝒵_{k,r}`. -/
theorem gammaRule_satisfies_design_eq {sbar betaB betaDeltaB r : ℝ} (hs : 0 < sbar)
    (hβ : 0 < betaB) (hd : 0 ≤ betaDeltaB) {k : ℕ} (hk : 2 ≤ k) :
    sbar * ((Real.sqrt 2 / sbar ^ 2 - gammaRule sbar betaB betaDeltaB r k) * betaB +
        (Real.sqrt 2 / sbar ^ 2) * betaDeltaB) /
      Real.sqrt (gammaRule sbar betaB betaDeltaB r k) = betaDeltaB * gammaZ r k := by
  set B := gammaB betaB betaDeltaB
  set Z := gammaZ r k
  set u := Z * betaDeltaB
  set θk := gammaRule sbar betaB betaDeltaB r k
  have hθk_pos : 0 < θk := gammaRule_pos hs hβ hd k
  have hsqrt_pos : 0 < Real.sqrt θk := Real.sqrt_pos.mpr hθk_pos
  have hB_def : B = 2 * Real.sqrt 2 * betaB * (betaB + betaDeltaB) := gammaB_def _ _
  have hnum : sbar * ((Real.sqrt 2 / sbar ^ 2 - θk) * betaB +
      (Real.sqrt 2 / sbar ^ 2) * betaDeltaB) = u * Real.sqrt θk := by
    have hB_init : (Real.sqrt 2 / sbar ^ 2) * (betaB + betaDeltaB) =
        B / (2 * sbar ^ 2 * betaB) := by
      rw [hB_def]
      field_simp [hs.ne', hβ.ne']
    have hθk_def : θk = (B + u ^ 2 - u * Real.sqrt (u ^ 2 + 2 * B)) /
        (2 * sbar ^ 2 * betaB ^ 2) := by
      rw [show θk = gammaRule sbar betaB betaDeltaB r k from rfl, gammaRule_def]
      split_ifs <;> try omega
      rw [show Z ^ 2 * betaDeltaB ^ 2 = u ^ 2 by dsimp [u]; ring,
        show Z * betaDeltaB = u from rfl]
    have hsqrt_eq : Real.sqrt θk = (Real.sqrt (u ^ 2 + 2 * B) - u) / (2 * sbar * betaB) :=
      sqrt_gammaRule_eq hs hβ hd hk
    rw [show (Real.sqrt 2 / sbar ^ 2 - θk) * betaB + (Real.sqrt 2 / sbar ^ 2) * betaDeltaB =
        (Real.sqrt 2 / sbar ^ 2) * (betaB + betaDeltaB) - θk * betaB by ring,
      hB_init, hsqrt_eq, hθk_def]
    field_simp [hs.ne', hβ.ne']
    ring
  rw [hnum, mul_div_cancel_right₀ _ hsqrt_pos.ne', mul_comm]

end GammaRuleProps

/-! ### Part 3: Descending Lemma and `Gamma_upper` -/

section DescendingAndGammaUpper

/-- Single-step strict decrease `gammaRule ... (k + 1) < gammaRule ... k` for `k ≥ 2`, `1 ≤ r`,
`0 < sbar`, `0 < betaB`, and `0 < betaDeltaB`. -/
theorem gammaRule_step_lt {sbar betaB betaDeltaB r : ℝ} (hs : 0 < sbar) (hβ : 0 < betaB)
    (hd : 0 < betaDeltaB) (hr : 1 ≤ r) {k : ℕ} (hk : 2 ≤ k) :
    gammaRule sbar betaB betaDeltaB r (k + 1) < gammaRule sbar betaB betaDeltaB r k := by
  set B := gammaB betaB betaDeltaB
  have hB : 0 < B := gammaB_pos hβ hd.le
  have hZ1 : 0 < gammaZ r k := gammaZ_pos r hk
  have hZ_lt : gammaZ r k < gammaZ r (k + 1) := gammaZ_step_lt hr hk
  have hu_lt : gammaZ r k * betaDeltaB < gammaZ r (k + 1) * betaDeltaB :=
    mul_lt_mul_of_pos_right hZ_lt hd
  have hu1_nn : 0 ≤ gammaZ r k * betaDeltaB := mul_nonneg hZ1.le hd.le
  have hsq_lt : (gammaZ r k * betaDeltaB) ^ 2 < (gammaZ r (k + 1) * betaDeltaB) ^ 2 :=
    pow_lt_pow_left₀ hu_lt hu1_nn (by omega)
  have hsqrt_lt : Real.sqrt ((gammaZ r k * betaDeltaB) ^ 2 + 2 * B) <
      Real.sqrt ((gammaZ r (k + 1) * betaDeltaB) ^ 2 + 2 * B) :=
    Real.sqrt_lt_sqrt (by positivity) (by gcongr)
  have hP_pos : 0 < B + (gammaZ r k * betaDeltaB) ^ 2 +
      gammaZ r k * betaDeltaB * Real.sqrt ((gammaZ r k * betaDeltaB) ^ 2 + 2 * B) := by
    positivity
  have hP_lt : B + (gammaZ r k * betaDeltaB) ^ 2 +
        gammaZ r k * betaDeltaB * Real.sqrt ((gammaZ r k * betaDeltaB) ^ 2 + 2 * B) <
      B + (gammaZ r (k + 1) * betaDeltaB) ^ 2 +
        gammaZ r (k + 1) * betaDeltaB *
          Real.sqrt ((gammaZ r (k + 1) * betaDeltaB) ^ 2 + 2 * B) := by
    refine add_lt_add (by gcongr) ?_
    exact mul_lt_mul'' hu_lt hsqrt_lt hu1_nn (Real.sqrt_nonneg _)
  rw [gammaRule_eq_inv hs hβ hd.le (by omega : 2 ≤ k + 1), gammaRule_eq_inv hs hβ hd.le hk]
  exact div_lt_div_of_pos_left (pow_pos hB 2) (by positivity)
    (mul_lt_mul_of_pos_left hP_lt (by positivity))

/-- Descending Lemma for the `Γ`-rule: `StrictAntiOn (gammaRule sbar betaB betaDeltaB r)
(Set.Ici 2)` for `1 ≤ r`, `0 < sbar`, `0 < betaB`, and `0 < betaDeltaB`. -/
theorem gammaRule_strictAnti {sbar betaB betaDeltaB r : ℝ} (hs : 0 < sbar) (hβ : 0 < betaB)
    (hd : 0 < betaDeltaB) (hr : 1 ≤ r) :
    StrictAntiOn (gammaRule sbar betaB betaDeltaB r) (Set.Ici 2) :=
  strictAntiOn_Ici_of_step fun _ hk ↦ gammaRule_step_lt hs hβ hd hr hk

/-- Non-strict monotonicity of `gammaRule sbar betaB betaDeltaB r` on `Set.Ici 2` for
`0 ≤ β_{δb}`. -/
theorem gammaRule_antitoneOn {sbar betaB betaDeltaB r : ℝ} (hs : 0 < sbar) (hβ : 0 < betaB)
    (hd : 0 ≤ betaDeltaB) (hr : 1 ≤ r) :
    AntitoneOn (gammaRule sbar betaB betaDeltaB r) (Set.Ici 2) := by
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · intro a _ b _ _
    simp only [gammaRule_const_of_betaDeltaB_eq_zero hβ r, le_refl]
  · exact (gammaRule_strictAnti hs hβ hd_pos hr).antitoneOn

/-- Global antitonicity of the unshifted `Γ`-rule holds if and only if `β_{δb} = 0` or
`√2 ≤ 𝒵_{2,r}^2`. -/
theorem antitone_gammaRule_iff {sbar betaB betaDeltaB r : ℝ} (hs : 0 < sbar) (hβ : 0 < betaB)
    (hd : 0 ≤ betaDeltaB) (hr : 1 ≤ r) :
    Antitone (gammaRule sbar betaB betaDeltaB r) ↔
      betaDeltaB = 0 ∨ Real.sqrt 2 ≤ gammaZ r 2 ^ 2 := by
  have hanti2 := gammaRule_antitoneOn (sbar := sbar) (betaB := betaB) (r := r) hs hβ hd hr
  constructor
  · intro hanti
    rcases eq_or_lt_of_le hd with rfl | hd_pos
    · exact Or.inl rfl
    · right
      refine (gammaRule_le_init_iff hs hβ hd_pos (k := 2) le_rfl).mp ?_
      rw [← gammaRule_of_le_one sbar betaB betaDeltaB r (k := 1) le_rfl]
      exact hanti (by omega : 1 ≤ 2)
  · intro hcond a b hab
    have h2 : gammaRule sbar betaB betaDeltaB r 2 ≤ Real.sqrt 2 / sbar ^ 2 :=
      gammaRule_le_init hs hβ hd le_rfl hcond
    by_cases hb : b ≤ 1
    · have ha : a ≤ 1 := hab.trans hb
      rw [gammaRule_of_le_one sbar betaB betaDeltaB r ha,
        gammaRule_of_le_one sbar betaB betaDeltaB r hb]
    · have hb2 : 2 ≤ b := by omega
      by_cases ha : a ≤ 1
      · rw [gammaRule_of_le_one sbar betaB betaDeltaB r ha]
        exact (hanti2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hb2) hb2).trans h2
      · exact hanti2 (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr hb2) hab

/-- Global antitonicity of the shifted `Γ`-rule `j ↦ gammaRule ... (j + 1)` holds if and only if
`β_{δb} = 0` or `√2 ≤ 𝒵_{2,r}^2`. -/
theorem antitone_gammaRule_shifted_iff {sbar betaB betaDeltaB r : ℝ} (hs : 0 < sbar)
    (hβ : 0 < betaB) (hd : 0 ≤ betaDeltaB) (hr : 1 ≤ r) :
    Antitone (fun j ↦ gammaRule sbar betaB betaDeltaB r (j + 1)) ↔
      betaDeltaB = 0 ∨ Real.sqrt 2 ≤ gammaZ r 2 ^ 2 := by
  constructor
  · intro hanti
    rcases eq_or_lt_of_le hd with rfl | hd_pos
    · exact Or.inl rfl
    · right
      refine (gammaRule_le_init_iff hs hβ hd_pos (k := 2) le_rfl).mp ?_
      rw [← gammaRule_of_le_one sbar betaB betaDeltaB r (k := 0 + 1) le_rfl]
      exact hanti (by omega : 0 ≤ 1)
  · intro hcond a b hab
    exact (antitone_gammaRule_iff hs hβ hd hr).mpr hcond (Nat.succ_le_succ hab)

/-- At `r = 2`, the unshifted `Γ`-rule is antitone on all `ℕ`. -/
theorem antitone_gammaRule_two {sbar betaB betaDeltaB : ℝ} (hs : 0 < sbar) (hβ : 0 < betaB)
    (hd : 0 ≤ betaDeltaB) : Antitone (gammaRule sbar betaB betaDeltaB 2) :=
  (antitone_gammaRule_iff hs hβ hd (by norm_num)).mpr
    (Or.inr (sqrt_two_le_sq_gammaZ_two le_rfl))

/-- At `r = 2`, the shifted `Γ`-rule `j ↦ gammaRule ... (j + 1)` is antitone on all `ℕ`. -/
theorem antitone_gammaRule_shifted_two {sbar betaB betaDeltaB : ℝ} (hs : 0 < sbar)
    (hβ : 0 < betaB) (hd : 0 ≤ betaDeltaB) :
    Antitone (fun j ↦ gammaRule sbar betaB betaDeltaB 2 (j + 1)) :=
  (antitone_gammaRule_shifted_iff hs hβ hd (by norm_num)).mpr
    (Or.inr (sqrt_two_le_sq_gammaZ_two le_rfl))

/-- Boundary counterexample: when `β_{δb} = 0`, `gammaRule` is constant (`θ_k = θ_0`) and
therefore not strictly descending. -/
theorem not_gammaRule_strictAnti_of_betaDeltaB_zero {sbar betaB : ℝ} (hβ : 0 < betaB) (r : ℝ) :
    ¬ StrictAntiOn (gammaRule sbar betaB 0 r) (Set.Ici 2) := by
  intro hanti
  have hlt := hanti (Set.mem_Ici.mpr (le_refl 2)) (Set.mem_Ici.mpr (by omega : 2 ≤ 3))
    (by omega : 2 < 3)
  rw [gammaRule_const_of_betaDeltaB_eq_zero hβ r 2,
    gammaRule_const_of_betaDeltaB_eq_zero hβ r 3] at hlt
  exact lt_irrefl _ hlt

private lemma gammaZ_mul_elfving_factor {r : ℝ} {k : ℕ} (hk : 2 ≤ k) :
    gammaZ r k * ((1 - elfvingZeta k ^ k) / Real.sqrt (1 - elfvingZeta k)) =
      (1 - elfvingZeta k ^ k) ^ ((1 : ℝ) / 2) * (1 - elfvingZeta k) ^ (-r / 2) := by
  have hζ := elfvingZeta_mem_Ioo hk
  have h1ζ : 0 < 1 - elfvingZeta k := sub_pos.mpr hζ.2
  have h1ζk : 0 < 1 - elfvingZeta k ^ k :=
    sub_pos.mpr (pow_lt_one₀ hζ.1.le hζ.2 (by omega))
  rw [gammaZ_def]
  have hfac1 : (1 - elfvingZeta k ^ k) / Real.sqrt (1 - elfvingZeta k ^ k) =
      (1 - elfvingZeta k ^ k) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow, div_eq_iff (Real.sqrt_pos.mpr h1ζk).ne', Real.mul_self_sqrt h1ζk.le]
  have hfac2 : (1 - elfvingZeta k) ^ ((1 - r) / 2) / Real.sqrt (1 - elfvingZeta k) =
      (1 - elfvingZeta k) ^ (-r / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub h1ζ]
    congr 1
    ring
  calc
    (1 - elfvingZeta k) ^ ((1 - r) / 2) / Real.sqrt (1 - elfvingZeta k ^ k) *
        ((1 - elfvingZeta k ^ k) / Real.sqrt (1 - elfvingZeta k))
        = ((1 - elfvingZeta k ^ k) / Real.sqrt (1 - elfvingZeta k ^ k)) *
            ((1 - elfvingZeta k) ^ ((1 - r) / 2) / Real.sqrt (1 - elfvingZeta k)) := by ring
    _ = (1 - elfvingZeta k ^ k) ^ ((1 : ℝ) / 2) * (1 - elfvingZeta k) ^ (-r / 2) := by
      rw [hfac1, hfac2]

private lemma noiseError_gammaRule_upper_shifted_of_betaB {p n : ℕ} [NeZero p]
    {m : Fin p → ℕ}
    (C : Fin p → Set (EuclideanSpace ℝ (Fin n)))
    (hC_ne : ∀ t, (C t).Nonempty) (hC_closed : ∀ t, IsClosed (C t))
    (hC_conv : ∀ t, Convex ℝ (C t))
    (M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ)
    (A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ) (hMA : ∀ t, A t ≠ 0 ∧ (M t).PosDef)
    (b bBar deltaB : ∀ t : Fin p, EuclideanSpace ℝ (Fin (m t)))
    (hb : ∀ t, b t = bBar t + deltaB t) (idx : ℕ → Fin p) (α : ℝ)
    (hα : α = sigmaMin M A ^ 2) {betaB r : ℝ} (hbetaB : 0 < betaB) (θ θBar : ℕ → ℝ)
    (x₀ xBar₀ : EuclideanSpace ℝ (Fin n)) (hx0 : x₀ = xBar₀) {k : ℕ} (hk : 2 ≤ k)
    (hθ_anti : Antitone θ)
    (hθ_rule : ∀ j < k,
      θ j = gammaRule (sigmaMax M A) betaB (betaWeighted M deltaB) r (j + 1))
    (hθ_step : ∀ j < k, 0 < θ j ∧
      θ j ≤ 2 / (Matrix.spectralNorm (CFC.sqrt (M (idx j)) * A (idx j)) ^ 2 + 2 * α))
    (hθBar : ∀ j < k, θ (k - 1) ≤ θBar j ∧ θBar j ≤ θ 0)
    (hu_heur : uHatMax M A bBar idx α (pbimRegSeq C M A bBar idx α θBar xBar₀) (k - 1) ≤
      sigmaMax M A * betaB) :
    ‖pbimRegSeq C M A b idx α θ x₀ k - pbimRegSeq C M A bBar idx α θBar xBar₀ k‖ ≤
      gammaUpper (betaWeighted M deltaB) (sigmaMin M A) r k := by
  have hbase := noiseError_decreasingRelax_repaired C hC_ne hC_closed hC_conv M A hMA
    b bBar deltaB hb idx α hα θ θBar x₀ xBar₀ hx0 hk hθ_anti hθ_step hθBar
  have hσmin_pos : 0 < sigmaMin M A := sigmaMin_pos hMA
  have hσmax_pos : 0 < sigmaMax M A := sigmaMax_pos hMA
  have hβd_nn : 0 ≤ betaWeighted M deltaB := betaWeighted_nonneg M deltaB
  have hδ_le : deltaHat M A deltaB ≤ sigmaMax M A * betaWeighted M deltaB :=
    deltaHat_le_sigmaMax_mul_betaWeighted M A (fun t ↦ (hMA t).2.posSemidef) deltaB
  have hθ0_eq : θ 0 = Real.sqrt 2 / sigmaMax M A ^ 2 := by
    rw [hθ_rule 0 (by omega), gammaRule_of_le_one _ _ _ _ (by omega)]
  have hθk_eq : θ (k - 1) =
      gammaRule (sigmaMax M A) betaB (betaWeighted M deltaB) r k := by
    rw [hθ_rule (k - 1) (by omega), Nat.sub_add_cancel (by omega)]
  have hθ0_nn : 0 ≤ θ 0 := (hθ_step 0 (by omega)).1.le
  have hdiff_nn : 0 ≤ θ 0 - θ (k - 1) := sub_nonneg.mpr (hθ_anti (Nat.zero_le (k - 1)))
  have hθk_pos : 0 < θ (k - 1) := (hθ_step (k - 1) (by omega)).1
  have hζ := elfvingZeta_mem_Ioo hk
  have h1ζ : 0 < 1 - elfvingZeta k := sub_pos.mpr hζ.2
  have h1ζk : 0 < 1 - elfvingZeta k ^ k :=
    sub_pos.mpr (pow_lt_one₀ hζ.1.le hζ.2 (by omega))
  have helf_nn : 0 ≤ (1 - elfvingZeta k ^ k) / Real.sqrt (1 - elfvingZeta k) := by positivity
  have hnum_le : (θ 0 - θ (k - 1)) *
        uHatMax M A bBar idx α (pbimRegSeq C M A bBar idx α θBar xBar₀) (k - 1) +
      θ 0 * deltaHat M A deltaB ≤
      sigmaMax M A * ((θ 0 - θ (k - 1)) * betaB + θ 0 * betaWeighted M deltaB) := by
    have h1 := mul_le_mul_of_nonneg_left hu_heur hdiff_nn
    have h2 := mul_le_mul_of_nonneg_left hδ_le hθ0_nn
    linarith
  have hmid : (1 / sigmaMin M A) *
      (((θ 0 - θ (k - 1)) *
          uHatMax M A bBar idx α (pbimRegSeq C M A bBar idx α θBar xBar₀) (k - 1) +
        θ 0 * deltaHat M A deltaB) / Real.sqrt (θ (k - 1))) *
      ((1 - elfvingZeta k ^ k) / Real.sqrt (1 - elfvingZeta k)) ≤
      (1 / sigmaMin M A) *
        (sigmaMax M A * ((θ 0 - θ (k - 1)) * betaB + θ 0 * betaWeighted M deltaB) /
          Real.sqrt (θ (k - 1))) *
        ((1 - elfvingZeta k ^ k) / Real.sqrt (1 - elfvingZeta k)) := by
    gcongr
  refine hbase.trans (hmid.trans_eq ?_)
  rw [hθ0_eq, hθk_eq, gammaRule_satisfies_design_eq hσmax_pos hbetaB hβd_nn hk, gammaUpper_def]
  rw [show (1 / sigmaMin M A) * (betaWeighted M deltaB * gammaZ r k) *
      ((1 - elfvingZeta k ^ k) / Real.sqrt (1 - elfvingZeta k)) =
      (betaWeighted M deltaB / sigmaMin M A) *
        (gammaZ r k * ((1 - elfvingZeta k ^ k) / Real.sqrt (1 - elfvingZeta k))) by ring,
    gammaZ_mul_elfving_factor hk]
  ring

/-- Conditional `Gamma_upper` bound for the shifted `Γ`-rule (`θ j = gammaRule ... (j + 1)` for
`j < k`, matching `θ_{k-1}` at index `k`), valid for all `k ≥ 2` under `Antitone θ`, step-size
admissibility, and the heuristic `û_{k-1} ≤ σ̄ β_b`. -/
theorem noiseError_gammaRule_upper_shifted {p n : ℕ} [NeZero p] {m : Fin p → ℕ}
    (C : Fin p → Set (EuclideanSpace ℝ (Fin n)))
    (hC_ne : ∀ t, (C t).Nonempty) (hC_closed : ∀ t, IsClosed (C t))
    (hC_conv : ∀ t, Convex ℝ (C t))
    (M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ)
    (A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ) (hMA : ∀ t, A t ≠ 0 ∧ (M t).PosDef)
    (b bBar deltaB : ∀ t : Fin p, EuclideanSpace ℝ (Fin (m t)))
    (hb : ∀ t, b t = bBar t + deltaB t) (idx : ℕ → Fin p) (α : ℝ)
    (hα : α = sigmaMin M A ^ 2) (hb_pos : 0 < betaWeighted M b) (r : ℝ)
    (θ θBar : ℕ → ℝ) (x₀ xBar₀ : EuclideanSpace ℝ (Fin n)) (hx0 : x₀ = xBar₀)
    {k : ℕ} (hk : 2 ≤ k) (hθ_anti : Antitone θ)
    (hθ_rule : ∀ j < k, θ j =
      gammaRule (sigmaMax M A) (betaWeighted M b) (betaWeighted M deltaB) r (j + 1))
    (hθ_step : ∀ j < k, 0 < θ j ∧
      θ j ≤ 2 / (Matrix.spectralNorm (CFC.sqrt (M (idx j)) * A (idx j)) ^ 2 + 2 * α))
    (hθBar : ∀ j < k, θ (k - 1) ≤ θBar j ∧ θBar j ≤ θ 0)
    (hu_heur : uHatMax M A bBar idx α (pbimRegSeq C M A bBar idx α θBar xBar₀) (k - 1) ≤
      sigmaMax M A * betaWeighted M b) :
    ‖pbimRegSeq C M A b idx α θ x₀ k - pbimRegSeq C M A bBar idx α θBar xBar₀ k‖ ≤
      gammaUpper (betaWeighted M deltaB) (sigmaMin M A) r k :=
  noiseError_gammaRule_upper_shifted_of_betaB C hC_ne hC_closed hC_conv M A hMA
    b bBar deltaB hb idx α hα hb_pos θ θBar x₀ xBar₀ hx0 hk hθ_anti hθ_rule hθ_step hθBar
    hu_heur

private lemma noiseError_gammaRule_upper_of_betaB {p n : ℕ} [NeZero p] {m : Fin p → ℕ}
    (C : Fin p → Set (EuclideanSpace ℝ (Fin n)))
    (hC_ne : ∀ t, (C t).Nonempty) (hC_closed : ∀ t, IsClosed (C t))
    (hC_conv : ∀ t, Convex ℝ (C t))
    (M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ)
    (A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ) (hMA : ∀ t, A t ≠ 0 ∧ (M t).PosDef)
    (b bBar deltaB : ∀ t : Fin p, EuclideanSpace ℝ (Fin (m t)))
    (hb : ∀ t, b t = bBar t + deltaB t) (idx : ℕ → Fin p) (α : ℝ)
    (hα : α = sigmaMin M A ^ 2) {betaB r : ℝ} (hbetaB : 0 < betaB) (hr : 1 ≤ r)
    (θ θBar : ℕ → ℝ) (x₀ xBar₀ : EuclideanSpace ℝ (Fin n)) (hx0 : x₀ = xBar₀)
    {k : ℕ} (hk : 3 ≤ k) (hθ_anti : Antitone θ)
    (hθ_rule : ∀ j < k,
      θ j = gammaRule (sigmaMax M A) betaB (betaWeighted M deltaB) r j)
    (hθ_step : ∀ j < k, 0 < θ j ∧
      θ j ≤ 2 / (Matrix.spectralNorm (CFC.sqrt (M (idx j)) * A (idx j)) ^ 2 + 2 * α))
    (hθBar : ∀ j < k, θ (k - 1) ≤ θBar j ∧ θBar j ≤ θ 0)
    (hu_heur : uHatMax M A bBar idx α (pbimRegSeq C M A bBar idx α θBar xBar₀) (k - 1) ≤
      sigmaMax M A * betaB) :
    ‖pbimRegSeq C M A b idx α θ x₀ k - pbimRegSeq C M A bBar idx α θBar xBar₀ k‖ ≤
      gammaUpper (betaWeighted M deltaB) (sigmaMin M A) r k := by
  have hk2 : 2 ≤ k := by omega
  have hbase := noiseError_decreasingRelax_repaired C hC_ne hC_closed hC_conv M A hMA
    b bBar deltaB hb idx α hα θ θBar x₀ xBar₀ hx0 hk2 hθ_anti hθ_step hθBar
  have hσmin_pos : 0 < sigmaMin M A := sigmaMin_pos hMA
  have hσmax_pos : 0 < sigmaMax M A := sigmaMax_pos hMA
  have hβd_nn : 0 ≤ betaWeighted M deltaB := betaWeighted_nonneg M deltaB
  have hδ_le : deltaHat M A deltaB ≤ sigmaMax M A * betaWeighted M deltaB :=
    deltaHat_le_sigmaMax_mul_betaWeighted M A (fun t ↦ (hMA t).2.posSemidef) deltaB
  have hθ0_eq : θ 0 = Real.sqrt 2 / sigmaMax M A ^ 2 := by
    rw [hθ_rule 0 (by omega), gammaRule_of_le_one _ _ _ _ (by omega)]
  have hθkm1_eq : θ (k - 1) =
      gammaRule (sigmaMax M A) betaB (betaWeighted M deltaB) r (k - 1) :=
    hθ_rule (k - 1) (by omega)
  set tk : ℝ := gammaRule (sigmaMax M A) betaB (betaWeighted M deltaB) r k
  have htk_pos : 0 < tk := gammaRule_pos hσmax_pos hbetaB hβd_nn k
  have htk_le : tk ≤ θ (k - 1) := by
    rw [hθkm1_eq]
    exact gammaRule_antitoneOn hσmax_pos hbetaB hβd_nn hr
      (Set.mem_Ici.mpr (by omega : 2 ≤ k - 1)) (Set.mem_Ici.mpr hk2) (by omega)
  have hθ0_nn : 0 ≤ θ 0 := (hθ_step 0 (by omega)).1.le
  have hdiff_nn : 0 ≤ θ 0 - θ (k - 1) := sub_nonneg.mpr (hθ_anti (Nat.zero_le (k - 1)))
  have hnum_le1 : (θ 0 - θ (k - 1)) *
        uHatMax M A bBar idx α (pbimRegSeq C M A bBar idx α θBar xBar₀) (k - 1) +
      θ 0 * deltaHat M A deltaB ≤
      sigmaMax M A * ((θ 0 - θ (k - 1)) * betaB + θ 0 * betaWeighted M deltaB) := by
    have h1 := mul_le_mul_of_nonneg_left hu_heur hdiff_nn
    have h2 := mul_le_mul_of_nonneg_left hδ_le hθ0_nn
    linarith
  have hnum_le2 : sigmaMax M A * ((θ 0 - θ (k - 1)) * betaB + θ 0 * betaWeighted M deltaB) ≤
      sigmaMax M A * ((θ 0 - tk) * betaB + θ 0 * betaWeighted M deltaB) := by
    gcongr
  have hnum_nn : 0 ≤ sigmaMax M A * ((θ 0 - θ (k - 1)) * betaB + θ 0 * betaWeighted M deltaB) :=
    mul_nonneg hσmax_pos.le (add_nonneg (mul_nonneg hdiff_nn hbetaB.le)
      (mul_nonneg hθ0_nn hβd_nn))
  have hsqrt_le : Real.sqrt tk ≤ Real.sqrt (θ (k - 1)) := Real.sqrt_le_sqrt htk_le
  have hdiv_le :
      ((θ 0 - θ (k - 1)) *
          uHatMax M A bBar idx α (pbimRegSeq C M A bBar idx α θBar xBar₀) (k - 1) +
        θ 0 * deltaHat M A deltaB) / Real.sqrt (θ (k - 1)) ≤
      (sigmaMax M A * ((θ 0 - tk) * betaB + θ 0 * betaWeighted M deltaB)) / Real.sqrt tk := by
    refine (div_le_div_of_nonneg_right (hnum_le1.trans hnum_le2)
      (Real.sqrt_nonneg _)).trans ?_
    exact div_le_div_of_nonneg_left (hnum_nn.trans hnum_le2)
      (Real.sqrt_pos.mpr htk_pos) hsqrt_le
  have hζ := elfvingZeta_mem_Ioo hk2
  have h1ζ : 0 < 1 - elfvingZeta k := sub_pos.mpr hζ.2
  have h1ζk : 0 < 1 - elfvingZeta k ^ k :=
    sub_pos.mpr (pow_lt_one₀ hζ.1.le hζ.2 (by omega))
  have helf_nn : 0 ≤ (1 - elfvingZeta k ^ k) / Real.sqrt (1 - elfvingZeta k) := by positivity
  have hmid : (1 / sigmaMin M A) *
      (((θ 0 - θ (k - 1)) *
          uHatMax M A bBar idx α (pbimRegSeq C M A bBar idx α θBar xBar₀) (k - 1) +
        θ 0 * deltaHat M A deltaB) / Real.sqrt (θ (k - 1))) *
      ((1 - elfvingZeta k ^ k) / Real.sqrt (1 - elfvingZeta k)) ≤
      (1 / sigmaMin M A) *
        (sigmaMax M A * ((θ 0 - tk) * betaB + θ 0 * betaWeighted M deltaB) / Real.sqrt tk) *
        ((1 - elfvingZeta k ^ k) / Real.sqrt (1 - elfvingZeta k)) := by
    gcongr
  refine hbase.trans (hmid.trans_eq ?_)
  rw [hθ0_eq]
  rw [gammaRule_satisfies_design_eq hσmax_pos hbetaB hβd_nn hk2, gammaUpper_def]
  rw [show (1 / sigmaMin M A) * (betaWeighted M deltaB * gammaZ r k) *
      ((1 - elfvingZeta k ^ k) / Real.sqrt (1 - elfvingZeta k)) =
      (betaWeighted M deltaB / sigmaMin M A) *
        (gammaZ r k * ((1 - elfvingZeta k ^ k) / Real.sqrt (1 - elfvingZeta k))) by ring,
    gammaZ_mul_elfving_factor hk2]
  ring

/-- Conditional `Gamma_upper` bound for the unshifted `Γ`-rule (`θ j = gammaRule ... j` for
`j < k`), valid for all `k ≥ 3` and `1 ≤ r` under `Antitone θ`, step-size admissibility, and
the heuristic `û_{k-1} ≤ σ̄ β_b`. -/
theorem noiseError_gammaRule_upper {p n : ℕ} [NeZero p] {m : Fin p → ℕ}
    (C : Fin p → Set (EuclideanSpace ℝ (Fin n)))
    (hC_ne : ∀ t, (C t).Nonempty) (hC_closed : ∀ t, IsClosed (C t))
    (hC_conv : ∀ t, Convex ℝ (C t))
    (M : ∀ t : Fin p, Matrix (Fin (m t)) (Fin (m t)) ℝ)
    (A : ∀ t : Fin p, Matrix (Fin (m t)) (Fin n) ℝ) (hMA : ∀ t, A t ≠ 0 ∧ (M t).PosDef)
    (b bBar deltaB : ∀ t : Fin p, EuclideanSpace ℝ (Fin (m t)))
    (hb : ∀ t, b t = bBar t + deltaB t) (idx : ℕ → Fin p) (α : ℝ)
    (hα : α = sigmaMin M A ^ 2) (hb_pos : 0 < betaWeighted M b) {r : ℝ} (hr : 1 ≤ r)
    (θ θBar : ℕ → ℝ) (x₀ xBar₀ : EuclideanSpace ℝ (Fin n)) (hx0 : x₀ = xBar₀)
    {k : ℕ} (hk : 3 ≤ k) (hθ_anti : Antitone θ)
    (hθ_rule : ∀ j < k, θ j =
      gammaRule (sigmaMax M A) (betaWeighted M b) (betaWeighted M deltaB) r j)
    (hθ_step : ∀ j < k, 0 < θ j ∧
      θ j ≤ 2 / (Matrix.spectralNorm (CFC.sqrt (M (idx j)) * A (idx j)) ^ 2 + 2 * α))
    (hθBar : ∀ j < k, θ (k - 1) ≤ θBar j ∧ θBar j ≤ θ 0)
    (hu_heur : uHatMax M A bBar idx α (pbimRegSeq C M A bBar idx α θBar xBar₀) (k - 1) ≤
      sigmaMax M A * betaWeighted M b) :
    ‖pbimRegSeq C M A b idx α θ x₀ k - pbimRegSeq C M A bBar idx α θBar xBar₀ k‖ ≤
      gammaUpper (betaWeighted M deltaB) (sigmaMin M A) r k :=
  noiseError_gammaRule_upper_of_betaB C hC_ne hC_closed hC_conv M A hMA
    b bBar deltaB hb idx α hα hb_pos hr θ θBar x₀ xBar₀ hx0 hk hθ_anti hθ_rule hθ_step hθBar
    hu_heur

/-- Boundary check explaining why the unshifted `Γ`-rule requires `k ≥ 3` in
`noiseError_gammaRule_upper`: at `k = 2` with `r = 3 / 2`, plugging `θ 1 = θ 0 = √2 / σ̄^2`
into the decreasing-relaxation bound produces a factor strictly larger than `gammaUpper`. -/
theorem exists_decreasingRelax_rhs_gt_gammaUpper_unshifted_two {betaDeltaB smin : ℝ}
    (hbd : 0 < betaDeltaB / smin) :
    gammaUpper betaDeltaB smin (3 / 2) 2 <
      (betaDeltaB / smin) * (Real.sqrt 2 / Real.sqrt (Real.sqrt 2)) *
        ((1 - elfvingZeta 2 ^ 2) / Real.sqrt (1 - elfvingZeta 2)) := by
  rw [gammaUpper_def, elfvingZeta_two]
  have hcoeff :
      (1 - (1 / 3 : ℝ) ^ 2) ^ ((1 : ℝ) / 2) * (1 - (1 / 3 : ℝ)) ^ (-(3 / 2 : ℝ) / 2) <
        (Real.sqrt 2 / Real.sqrt (Real.sqrt 2)) *
          ((1 - (1 / 3 : ℝ) ^ 2) / Real.sqrt (1 - (1 / 3 : ℝ))) := by
    have h4_lhs : ((1 - (1 / 3 : ℝ) ^ 2) ^ ((1 : ℝ) / 2) *
        (1 - (1 / 3 : ℝ)) ^ (-(3 / 2 : ℝ) / 2)) ^ 4 = 8 / 3 := by
      rw [mul_pow, ← Real.rpow_natCast (_ ^ ((1 : ℝ) / 2)) 4, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (_ ^ (-(3 / 2 : ℝ) / 2)) 4, ← Real.rpow_mul (by norm_num)]
      have hexp1 : ((1 : ℝ) / 2) * (4 : ℕ) = 2 := by norm_num
      have hexp2 : (-(3 / 2 : ℝ) / 2) * (4 : ℕ) = -3 := by norm_num
      rw [hexp1, hexp2, Real.rpow_two, Real.rpow_neg (by norm_num)]
      norm_num
    have h4_rhs : ((Real.sqrt 2 / Real.sqrt (Real.sqrt 2)) *
        ((1 - (1 / 3 : ℝ) ^ 2) / Real.sqrt (1 - (1 / 3 : ℝ)))) ^ 4 = 2048 / 729 := by
      have hsq : (Real.sqrt 2 / Real.sqrt (Real.sqrt 2)) ^ 4 = 2 := by
        have h4 (x : ℝ) : x ^ 4 = (x * x) * (x * x) := by ring
        rw [div_pow, h4 (Real.sqrt 2), h4 (Real.sqrt (Real.sqrt 2)),
          Real.mul_self_sqrt (by norm_num), Real.mul_self_sqrt (Real.sqrt_nonneg _),
          Real.mul_self_sqrt (by norm_num)]
        norm_num
      have hsq2 : ((1 - (1 / 3 : ℝ) ^ 2) / Real.sqrt (1 - (1 / 3 : ℝ))) ^ 4 = 1024 / 729 := by
        rw [div_pow, show (Real.sqrt (1 - (1 / 3 : ℝ))) ^ 4 =
            ((Real.sqrt (1 - (1 / 3 : ℝ))) ^ 2) ^ 2 by ring,
          Real.sq_sqrt (by norm_num)]
        norm_num
      rw [mul_pow, hsq, hsq2]; norm_num
    refine (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by omega : 4 ≠ 0)).mp ?_
    rw [h4_lhs, h4_rhs]
    norm_num
  calc
    (betaDeltaB / smin) * (1 - (1 / 3 : ℝ) ^ 2) ^ ((1 : ℝ) / 2) *
        (1 - (1 / 3 : ℝ)) ^ (-(3 / 2 : ℝ) / 2)
        = (betaDeltaB / smin) * ((1 - (1 / 3 : ℝ) ^ 2) ^ ((1 : ℝ) / 2) *
            (1 - (1 / 3 : ℝ)) ^ (-(3 / 2 : ℝ) / 2)) := by ring
    _ < (betaDeltaB / smin) * ((Real.sqrt 2 / Real.sqrt (Real.sqrt 2)) *
            ((1 - (1 / 3 : ℝ) ^ 2) / Real.sqrt (1 - (1 / 3 : ℝ)))) :=
      mul_lt_mul_of_pos_left hcoeff hbd
    _ = (betaDeltaB / smin) * (Real.sqrt 2 / Real.sqrt (Real.sqrt 2)) *
            ((1 - (1 / 3 : ℝ) ^ 2) / Real.sqrt (1 - (1 / 3 : ℝ))) := by ring

end DescendingAndGammaUpper

/-! ### Part 4: Noise-Error Upper-Bound Comparison (`upper:property`) -/

section UpperBoundComparison

private lemma gammaUpper_le_psi3Upper_of_mem_Ico {betaDeltaB smin r : ℝ} (k : ℕ)
    (hζ : elfvingZeta k ∈ Set.Ico (0 : ℝ) 1) (hbd : 0 ≤ betaDeltaB / smin) :
    gammaUpper betaDeltaB smin r k ≤ psi3Upper betaDeltaB smin r k := by
  have h1ζ : 0 < 1 - elfvingZeta k := sub_pos.mpr hζ.2
  have hζk_nn : 0 ≤ elfvingZeta k ^ k := pow_nonneg hζ.1 k
  have hζk_le1 : elfvingZeta k ^ k ≤ 1 := pow_le_one₀ hζ.1 hζ.2.le
  have hpow : (1 - elfvingZeta k ^ k) ^ ((1 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one (sub_nonneg.mpr hζk_le1) (sub_le_self 1 hζk_nn) (by norm_num)
  have hrpow_nn : 0 ≤ (1 - elfvingZeta k) ^ (-r / 2) := Real.rpow_nonneg h1ζ.le _
  rw [gammaUpper_def, psi3Upper_def]
  calc
    (betaDeltaB / smin) * (1 - elfvingZeta k ^ k) ^ ((1 : ℝ) / 2) *
        (1 - elfvingZeta k) ^ (-r / 2)
        = (betaDeltaB / smin) * ((1 - elfvingZeta k ^ k) ^ ((1 : ℝ) / 2) *
            (1 - elfvingZeta k) ^ (-r / 2)) := by ring
    _ ≤ (betaDeltaB / smin) * (1 * (1 - elfvingZeta k) ^ (-r / 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hrpow_nn) hbd
    _ = (betaDeltaB / smin) * (1 - elfvingZeta k) ^ (-r / 2) := by ring

/-- Analytic comparison `‖x^k - xBar^k‖_Γ ≤ ‖x^k - xBar^k‖_{Ψ₃}` for `k ≥ 2` and
`0 ≤ betaDeltaB / smin`. -/
theorem gammaUpper_le_psi3Upper {betaDeltaB smin r : ℝ} {k : ℕ} (hk : 2 ≤ k)
    (hbd : 0 ≤ betaDeltaB / smin) :
    gammaUpper betaDeltaB smin r k ≤ psi3Upper betaDeltaB smin r k :=
  gammaUpper_le_psi3Upper_of_mem_Ico k
    ⟨(elfvingZeta_mem_Ioo hk).1.le, (elfvingZeta_mem_Ioo hk).2⟩ hbd

/-- At `k = 0`, `gammaUpper` vanishes identically (`0`). -/
theorem gammaUpper_zero_eq (betaDeltaB smin r : ℝ) :
    gammaUpper betaDeltaB smin r 0 = 0 := by
  rw [gammaUpper_def, pow_zero, sub_self, Real.zero_rpow (by norm_num), mul_zero, zero_mul]

private lemma psi2Upper_le_psi1Upper_of_mem_Ico {betaDeltaB smin : ℝ} (k : ℕ)
    (hζ : elfvingZeta k ∈ Set.Ico (0 : ℝ) 1) (hbd : 0 ≤ betaDeltaB / smin) :
    psi2Upper betaDeltaB smin k ≤ psi1Upper betaDeltaB smin k := by
  have h1ζ : 0 < 1 - elfvingZeta k := sub_pos.mpr hζ.2
  have hζk_nn : 0 ≤ elfvingZeta k ^ k := pow_nonneg hζ.1 k
  have hζk_le1 : elfvingZeta k ^ k ≤ 1 := pow_le_one₀ hζ.1 hζ.2.le
  have hsq : (1 - elfvingZeta k ^ k) ^ 2 ≤ 1 - elfvingZeta k ^ k := by
    have hle1 : 1 - elfvingZeta k ^ k ≤ 1 := sub_le_self 1 hζk_nn
    nlinarith [sub_nonneg.mpr hζk_le1]
  rw [psi2Upper_def, psi1Upper_def]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hbd) h1ζ.le

/-- Analytic comparison `‖x^k - xBar^k‖_{Ψ₂} ≤ ‖x^k - xBar^k‖_{Ψ₁}` for `k ≥ 2` and
`0 ≤ betaDeltaB / smin`. -/
theorem psi2Upper_le_psi1Upper {betaDeltaB smin : ℝ} {k : ℕ} (hk : 2 ≤ k)
    (hbd : 0 ≤ betaDeltaB / smin) :
    psi2Upper betaDeltaB smin k ≤ psi1Upper betaDeltaB smin k :=
  psi2Upper_le_psi1Upper_of_mem_Ico k
    ⟨(elfvingZeta_mem_Ioo hk).1.le, (elfvingZeta_mem_Ioo hk).2⟩ hbd

/-- At `k = 0`, `psi2Upper` and `psi1Upper` both vanish identically. -/
theorem psi2Upper_zero_eq_psi1Upper_zero (betaDeltaB smin : ℝ) :
    psi2Upper betaDeltaB smin 0 = psi1Upper betaDeltaB smin 0 := by
  simp [psi2Upper_def, psi1Upper_def]

/-- For `k = 0`, the Elfving polynomial `g_{-1}` has no root in `(0, 1)`. -/
theorem not_exists_elfvingPoly_root_zero :
    ¬ ∃ y ∈ Set.Ioo (0 : ℝ) 1, elfvingPoly 0 y = 0 := by
  rintro ⟨y, _, hy⟩
  rw [elfvingPoly_def] at hy
  simp at hy

/-- For `k = 1`, the Elfving polynomial `g_0` has no root in `(0, 1)`. -/
theorem not_exists_elfvingPoly_root_one :
    ¬ ∃ y ∈ Set.Ioo (0 : ℝ) 1, elfvingPoly 1 y = 0 := by
  rintro ⟨y, _, hy⟩
  rw [elfvingPoly_def] at hy
  simp at hy
  norm_num at hy

end UpperBoundComparison

end Papers.arxiv_2111_00344
