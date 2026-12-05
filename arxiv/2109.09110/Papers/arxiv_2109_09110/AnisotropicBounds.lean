module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Małgorzata Moczurad, Piotr Zgliczyński,
   "Central configurations on the plane with $N$ heavy and $k$ light bodies", arXiv:2109.09110
   (v1), https://arxiv.org/abs/2109.09110, DOI: https://doi.org/10.1016/j.cnsns.2022.106533.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_09110.AnisotropicCC

/-!
# Anisotropic Axis Enumerations and A-Priori Bounds for Central Configurations

This module develops the Moulton axis classifications for mixed-sign and boundary anisotropy
parameters, the anisotropic pairwise distance lower bound, the cluster-based coordinate upper
bounds, and the resulting a-priori upper and lower bounds for planar normalized central
configurations, formalizing Section 5.1 (``), Section 5.2, Section 5.3,
Appendices A.2–A.3, and Section 4.1 of Moczurad and Zgliczyński,
*Central configurations on the plane with $N$ heavy and $k$ light bodies* (`arXiv:2109.09110v1`).

## Main declarations

- `yAxisAnisotropicEquiv`, `card_yAxis_isAnisotropicCC`,
  `xAxisAnisotropicEquiv`, `card_xAxis_isAnisotropicCC`,
  `x_eq_zero_of_isAnisotropicCC_neg_pos`, `anisotropicEquivPermNegPos`,
  `card_isAnisotropicCC_of_neg_pos`, `y_eq_zero_of_isAnisotropicCC_pos_neg`,
  `anisotropicEquivPermPosNeg`, `card_isAnisotropicCC_of_pos_neg`,
  `anisotropicEquivRealProdPermZeroPos`,
  `anisotropicEquivRealProdPermPosZero`: $k!$ collinear Moulton equivalences on the
  coordinate axes and in the strict mixed-sign regimes $a < 0 < b$ and $b < 0 < a$, and
  $\mathbb{R} \times S_k$ classification at $a = 0 < b$ and $b = 0 < a$.
- `dist_ge_of_isAnisotropicCC`, `abs_x_sub_lt_of_isAnisotropicCC`,
  `sup_abs_x_sub_lt_of_isAnisotropicCC`, `abs_y_sub_lt_of_isAnisotropicCC`,
  `sup_abs_y_sub_lt_of_isAnisotropicCC`, `abs_x_le_of_isAnisotropicCC`,
  `abs_x_le_four_of_isAnisotropicCC`, `abs_y_le_of_isAnisotropicCC`,
  `abs_y_le_four_of_isAnisotropicCC`: pairwise distance lower bound and cluster upper
  bounds on $|x_i|$ and $|y_i|$ for $k \ge 2$ and $k \ge 4$.
- `norm_le_of_isNormalizedCC`, `norm_le_four_of_isNormalizedCC`,
  `not_strict_dist_lower_bound_twoBodyPrimaryConfig`,
  `dist_ge_of_isNormalizedCC`, `dist_gt_of_isNormalizedCC`: a-priori size upper
  bounds and mutual-distance lower bounds for normalized central configurations.

## Source correspondence

From `loc-pot-main.tex`:
- `` (Section 5.1): `yAxisAnisotropicEquiv`,
  `xAxisAnisotropicEquiv`, `anisotropicEquivPermNegPos`,
  `card_isAnisotropicCC_of_neg_pos`, `anisotropicEquivPermPosNeg`,
  `card_isAnisotropicCC_of_pos_neg`,
  `anisotropicEquivRealProdPermZeroPos`,
  `anisotropicEquivRealProdPermPosZero`.
- `` and `` (Section 5.2 and Appendix A.2):
  `dist_ge_of_isAnisotropicCC`.
- ``, ``, ``, ``,
  and `` (Section 5.3 and Appendix A.3):
  `abs_x_sub_lt_of_isAnisotropicCC`, `sup_abs_x_sub_lt_of_isAnisotropicCC`,
  `abs_y_sub_lt_of_isAnisotropicCC`, `sup_abs_y_sub_lt_of_isAnisotropicCC`,
  `abs_x_le_of_isAnisotropicCC`, `abs_x_le_four_of_isAnisotropicCC`,
  `abs_y_le_of_isAnisotropicCC`, `abs_y_le_four_of_isAnisotropicCC`.
- ``, ``, ``,
  `` (Section 4.1): `norm_le_of_isNormalizedCC`,
  `norm_le_four_of_isNormalizedCC`,
  `not_strict_dist_lower_bound_twoBodyPrimaryConfig`,
  `dist_ge_of_isNormalizedCC`, `dist_gt_of_isNormalizedCC`.

## Formalization Notes

Two boundary statement discrepancies in `arXiv:2109.09110v1` are recorded alongside
counterexamples and sharp repaired theorems:
- In Section 5 (`` and ``), at the boundary $a = 0, b > 0$
  (and symmetrically $a > 0, b = 0$), solutions form a one-parameter translation family
  $\mathbb{R} \times S_k$ (`anisotropicEquivRealProdPermZeroPos`,
  `anisotropicEquivRealProdPermPosZero`) rather than $k!$ isolated axis solutions,
  whereas strict mixed signs $a < 0 < b$ and $b < 0 < a$ yield exact $k!$ Moulton enumerations
  (`card_isAnisotropicCC_of_neg_pos`, `card_isAnisotropicCC_of_pos_neg`).
- In Section 4.1 (``, ``), for $n = 2$ equal masses
  $m = (1/2, 1/2)$ in the normalized central configuration $q = ((-1/2, 0), (1/2, 0))$ with
  $R = 1/2$, both $r_{12}$ and $m_1 m_2 / (M R^2)$ equal $1$
  (`not_strict_dist_lower_bound_twoBodyPrimaryConfig`). The non-strict lower bound
  $r_{ij} \ge m_i m_j / (M R^2)$ holds for all $n$ (`dist_ge_of_isNormalizedCC`), and the
  strict bound $r_{ij} > m_i m_j / (M R^2)$ holds whenever $n \ge 3$
  (`dist_gt_of_isNormalizedCC`).
-/

public section

namespace Papers.arxiv_2109_09110

open Dynamics

private lemma norm_sq_planarVec_eq_add_sq' (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma abs_coord_le_planarNorm' (v : EuclideanSpace ℝ (Fin 2)) (c : Fin 2) :
    |v c| ≤ ‖v‖ := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg v)]
  refine Real.sqrt_le_sqrt ?_
  rw [norm_sq_planarVec_eq_add_sq']
  fin_cases c
  · change (v 0) ^ 2 ≤ (v 0) ^ 2 + (v 1) ^ 2; nlinarith [sq_nonneg (v 1)]
  · change (v 1) ^ 2 ≤ (v 0) ^ 2 + (v 1) ^ 2; nlinarith [sq_nonneg (v 0)]

/-! ### Collinear Moulton equivalences and boundary classification -/

section ClassificationAndMoulton

variable {k : ℕ}

/-- **Moulton $y$-axis equivalence**: for $k \ge 2$, positive masses $\mu$, $b > 0$, and arbitrary
$a \in \mathbb{R}$, permutations `Equiv.Perm (Fin k)` are in canonical bijection with anisotropic
central configurations supported on the $y$-axis (`∀ i, p i 0 = 0`). -/
noncomputable def yAxisAnisotropicEquiv (hk : 2 ≤ k) {μ : Fin k → ℝ} (hμ : ∀ i, 0 < μ i)
    (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Equiv.Perm (Fin k) ≃
      { p : Fin k → EuclideanSpace ℝ (Fin 2) //
          (∀ i, p i 0 = 0) ∧ IsAnisotropicCC μ a b p } :=
  (moultonCenteredEquiv hk hμ hb).trans
    { toFun := fun y ↦ ⟨yAxisEmbed ∘ y.1,
        ⟨fun i ↦ by simp, (isAnisotropicCC_yAxisEmbed_iff hμ a hb).mpr y.2⟩⟩
      invFun := fun p ↦ ⟨fun i ↦ p.1 i 1, by
        have hp_eq : yAxisEmbed ∘ (fun i ↦ p.1 i 1) = p.1 := by
          ext i c; fin_cases c <;> simp [p.2.1 i]
        exact (isAnisotropicCC_yAxisEmbed_iff hμ a hb).mp (hp_eq.symm ▸ p.2.2)⟩
      left_inv := fun y ↦ by ext i; simp
      right_inv := fun p ↦ by ext i c; fin_cases c <;> simp [p.2.1 i] }

@[simp, grind =]
lemma yAxisAnisotropicEquiv_apply (hk : 2 ≤ k) {μ : Fin k → ℝ} (hμ : ∀ i, 0 < μ i) (a : ℝ)
    {b : ℝ} (hb : 0 < b) (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    (yAxisAnisotropicEquiv hk hμ a hb σ).1 i =
      planarVec 0 (moultonConfig (μ ∘ σ) b (σ.symm i)) := by
  dsimp [yAxisAnisotropicEquiv]
  rw [moultonCenteredEquiv_apply]
  simp [yAxisEmbed_apply]

@[simp, grind =]
lemma yAxisAnisotropicEquiv_symm_apply (hk : 2 ≤ k) {μ : Fin k → ℝ} (hμ : ∀ i, 0 < μ i) (a : ℝ)
    {b : ℝ} (hb : 0 < b)
    (p : { p : Fin k → EuclideanSpace ℝ (Fin 2) //
      (∀ i, p i 0 = 0) ∧ IsAnisotropicCC μ a b p }) :
    (yAxisAnisotropicEquiv hk hμ a hb).symm p = Tuple.sort (fun i ↦ p.1 i 1) := by
  dsimp [yAxisAnisotropicEquiv]
  rw [moultonCenteredEquiv_symm_apply]

/-- For $k \ge 2$, positive masses $\mu$, $b > 0$, and arbitrary $a \in \mathbb{R}$, there are
exactly $k!$ anisotropic central configurations supported on the $y$-axis. -/
theorem card_yAxis_isAnisotropicCC (hk : 2 ≤ k) {μ : Fin k → ℝ} (hμ : ∀ i, 0 < μ i) (a : ℝ)
    {b : ℝ} (hb : 0 < b) :
    Nat.card { p : Fin k → EuclideanSpace ℝ (Fin 2) |
      (∀ i, p i 0 = 0) ∧ IsAnisotropicCC μ a b p } = k.factorial := by
  calc Nat.card { p : Fin k → EuclideanSpace ℝ (Fin 2) |
        (∀ i, p i 0 = 0) ∧ IsAnisotropicCC μ a b p }
      = Nat.card (Equiv.Perm (Fin k)) :=
          (Nat.card_congr (yAxisAnisotropicEquiv hk hμ a hb)).symm
    _ = Fintype.card (Equiv.Perm (Fin k)) := Nat.card_eq_fintype_card
    _ = k.factorial := by rw [Fintype.card_perm, Fintype.card_fin]

/-- **Moulton $x$-axis equivalence**: for $k \ge 2$, positive masses $\mu$, $a > 0$, and arbitrary
$b \in \mathbb{R}$, permutations `Equiv.Perm (Fin k)` are in canonical bijection with anisotropic
central configurations supported on the $x$-axis (`∀ i, p i 1 = 0`). -/
noncomputable def xAxisAnisotropicEquiv (hk : 2 ≤ k) {μ : Fin k → ℝ} (hμ : ∀ i, 0 < μ i)
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Equiv.Perm (Fin k) ≃
      { p : Fin k → EuclideanSpace ℝ (Fin 2) //
          (∀ i, p i 1 = 0) ∧ IsAnisotropicCC μ a b p } :=
  (moultonCenteredEquiv hk hμ ha).trans
    { toFun := fun x ↦ ⟨xAxisEmbed ∘ x.1,
        ⟨fun i ↦ by simp, (isAnisotropicCC_xAxisEmbed_iff hμ ha b).mpr x.2⟩⟩
      invFun := fun p ↦ ⟨fun i ↦ p.1 i 0, by
        have hp_eq : xAxisEmbed ∘ (fun i ↦ p.1 i 0) = p.1 := by
          ext i c; fin_cases c <;> simp [p.2.1 i]
        exact (isAnisotropicCC_xAxisEmbed_iff hμ ha b).mp (hp_eq.symm ▸ p.2.2)⟩
      left_inv := fun x ↦ by ext i; simp
      right_inv := fun p ↦ by ext i c; fin_cases c <;> simp [p.2.1 i] }

@[simp, grind =]
lemma xAxisAnisotropicEquiv_apply (hk : 2 ≤ k) {μ : Fin k → ℝ} (hμ : ∀ i, 0 < μ i) {a : ℝ}
    (ha : 0 < a) (b : ℝ) (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    (xAxisAnisotropicEquiv hk hμ ha b σ).1 i =
      planarVec (moultonConfig (μ ∘ σ) a (σ.symm i)) 0 := by
  dsimp [xAxisAnisotropicEquiv]
  rw [moultonCenteredEquiv_apply]
  simp [xAxisEmbed_apply]

@[simp, grind =]
lemma xAxisAnisotropicEquiv_symm_apply (hk : 2 ≤ k) {μ : Fin k → ℝ} (hμ : ∀ i, 0 < μ i) {a : ℝ}
    (ha : 0 < a) (b : ℝ)
    (p : { p : Fin k → EuclideanSpace ℝ (Fin 2) //
      (∀ i, p i 1 = 0) ∧ IsAnisotropicCC μ a b p }) :
    (xAxisAnisotropicEquiv hk hμ ha b).symm p = Tuple.sort (fun i ↦ p.1 i 0) := by
  dsimp [xAxisAnisotropicEquiv]
  rw [moultonCenteredEquiv_symm_apply]

/-- For $k \ge 2$, positive masses $\mu$, $a > 0$, and arbitrary $b \in \mathbb{R}$, there are
exactly $k!$ anisotropic central configurations supported on the $x$-axis. -/
theorem card_xAxis_isAnisotropicCC (hk : 2 ≤ k) {μ : Fin k → ℝ} (hμ : ∀ i, 0 < μ i) {a : ℝ}
    (ha : 0 < a) (b : ℝ) :
    Nat.card { p : Fin k → EuclideanSpace ℝ (Fin 2) |
      (∀ i, p i 1 = 0) ∧ IsAnisotropicCC μ a b p } = k.factorial := by
  calc Nat.card { p : Fin k → EuclideanSpace ℝ (Fin 2) |
        (∀ i, p i 1 = 0) ∧ IsAnisotropicCC μ a b p }
      = Nat.card (Equiv.Perm (Fin k)) :=
          (Nat.card_congr (xAxisAnisotropicEquiv hk hμ ha b)).symm
    _ = Fintype.card (Equiv.Perm (Fin k)) := Nat.card_eq_fintype_card
    _ = k.factorial := by rw [Fintype.card_perm, Fintype.card_fin]

/-- **Strict mixed-sign axis confinement ($a < 0$)**: when $a < 0$ and all masses are positive,
every solution of `IsAnisotropicCC μ a b p` lies on the $y$-axis (`∀ i, p i 0 = 0`). -/
theorem x_eq_zero_of_isAnisotropicCC_neg_pos {μ : Fin k → ℝ} (hμ : ∀ i, 0 < μ i) {a b : ℝ}
    (ha : a < 0) {p : Fin k → EuclideanSpace ℝ (Fin 2)} (hp : IsAnisotropicCC μ a b p) :
    ∀ i : Fin k, p i 0 = 0 := by
  have hforce := anisotropic_moment_x_eq_force hp
  have hrhs_nn : 0 ≤ ∑ ij ∈ Finset.univ.filter (fun ij : Fin k × Fin k ↦ ij.1 < ij.2),
      μ ij.1 * μ ij.2 * (p ij.1 0 - p ij.2 0) ^ 2 / ‖p ij.1 - p ij.2‖ ^ 3 :=
    Finset.sum_nonneg fun ij _ ↦
      div_nonneg (mul_nonneg (mul_nonneg (hμ ij.1).le (hμ ij.2).le) (sq_nonneg _))
        (pow_nonneg (norm_nonneg _) 3)
  have hsum_nn : 0 ≤ ∑ i : Fin k, μ i * (p i 0) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hμ i).le (sq_nonneg _)
  have hsum_zero : ∑ i : Fin k, μ i * (p i 0) ^ 2 = 0 := by
    nlinarith
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hμ i).le (sq_nonneg _)] at hsum_zero
  intro i
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (hsum_zero i (Finset.mem_univ i))).resolve_left
    (hμ i).ne')

/-- **Complete Moulton classification for $a < 0 < b$**: for $k \ge 2$, positive masses $\mu$,
$a < 0$, and $b > 0$, all anisotropic central configurations lie on the $y$-axis and are in
bijection with `Equiv.Perm (Fin k)`. -/
noncomputable def anisotropicEquivPermNegPos (hk : 2 ≤ k) {μ : Fin k → ℝ}
    (hμ : ∀ i, 0 < μ i) {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    Equiv.Perm (Fin k) ≃ { p : Fin k → EuclideanSpace ℝ (Fin 2) // IsAnisotropicCC μ a b p } :=
  (yAxisAnisotropicEquiv hk hμ a hb).trans
    (Equiv.subtypeEquivRight fun _ ↦
      and_iff_right_of_imp (x_eq_zero_of_isAnisotropicCC_neg_pos hμ ha))

@[simp, grind =]
lemma anisotropicEquivPermNegPos_apply (hk : 2 ≤ k) {μ : Fin k → ℝ} (hμ : ∀ i, 0 < μ i)
    {a b : ℝ} (ha : a < 0) (hb : 0 < b) (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    (anisotropicEquivPermNegPos hk hμ ha hb σ).1 i =
      planarVec 0 (moultonConfig (μ ∘ σ) b (σ.symm i)) := by
  dsimp [anisotropicEquivPermNegPos]
  exact yAxisAnisotropicEquiv_apply hk hμ a hb σ i

@[simp, grind =]
lemma anisotropicEquivPermNegPos_symm_apply (hk : 2 ≤ k) {μ : Fin k → ℝ} (hμ : ∀ i, 0 < μ i)
    {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (p : { p : Fin k → EuclideanSpace ℝ (Fin 2) // IsAnisotropicCC μ a b p }) :
    (anisotropicEquivPermNegPos hk hμ ha hb).symm p = Tuple.sort (fun i ↦ p.1 i 1) := by
  dsimp [anisotropicEquivPermNegPos]
  exact yAxisAnisotropicEquiv_symm_apply hk hμ a hb _

/-- **Exact $k!$ count for $a < 0 < b$**: for $k \ge 2$, positive masses $\mu$, $a < 0$, and
$b > 0$, there are exactly $k!$ anisotropic central configurations. -/
theorem card_isAnisotropicCC_of_neg_pos (hk : 2 ≤ k) {μ : Fin k → ℝ} (hμ : ∀ i, 0 < μ i)
    {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    Nat.card { p : Fin k → EuclideanSpace ℝ (Fin 2) | IsAnisotropicCC μ a b p } = k.factorial := by
  calc Nat.card { p : Fin k → EuclideanSpace ℝ (Fin 2) | IsAnisotropicCC μ a b p }
      = Nat.card (Equiv.Perm (Fin k)) :=
          (Nat.card_congr (anisotropicEquivPermNegPos hk hμ ha hb)).symm
    _ = Fintype.card (Equiv.Perm (Fin k)) := Nat.card_eq_fintype_card
    _ = k.factorial := by rw [Fintype.card_perm, Fintype.card_fin]

/-- **Strict mixed-sign axis confinement ($b < 0$)**: when $b < 0$ and all masses are positive,
every solution of `IsAnisotropicCC μ a b p` lies on the $x$-axis (`∀ i, p i 1 = 0`). -/
theorem y_eq_zero_of_isAnisotropicCC_pos_neg {μ : Fin k → ℝ} (hμ : ∀ i, 0 < μ i) {a b : ℝ}
    (hb : b < 0) {p : Fin k → EuclideanSpace ℝ (Fin 2)} (hp : IsAnisotropicCC μ a b p) :
    ∀ i : Fin k, p i 1 = 0 := by
  intro i
  simpa using x_eq_zero_of_isAnisotropicCC_neg_pos hμ hb
    (isAnisotropicCC_planarSwap_iff.mpr hp) i

/-- **Complete Moulton classification for $a > 0 > b$**: for $k \ge 2$, positive masses $\mu$,
$a > 0$, and $b < 0$, all anisotropic central configurations lie on the $x$-axis and are in
bijection with `Equiv.Perm (Fin k)`. -/
noncomputable def anisotropicEquivPermPosNeg (hk : 2 ≤ k) {μ : Fin k → ℝ}
    (hμ : ∀ i, 0 < μ i) {a b : ℝ} (ha : 0 < a) (hb : b < 0) :
    Equiv.Perm (Fin k) ≃ { p : Fin k → EuclideanSpace ℝ (Fin 2) // IsAnisotropicCC μ a b p } :=
  (xAxisAnisotropicEquiv hk hμ ha b).trans
    (Equiv.subtypeEquivRight fun _ ↦
      and_iff_right_of_imp (y_eq_zero_of_isAnisotropicCC_pos_neg hμ hb))

@[simp, grind =]
lemma anisotropicEquivPermPosNeg_apply (hk : 2 ≤ k) {μ : Fin k → ℝ} (hμ : ∀ i, 0 < μ i)
    {a b : ℝ} (ha : 0 < a) (hb : b < 0) (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    (anisotropicEquivPermPosNeg hk hμ ha hb σ).1 i =
      planarVec (moultonConfig (μ ∘ σ) a (σ.symm i)) 0 := by
  dsimp [anisotropicEquivPermPosNeg]
  exact xAxisAnisotropicEquiv_apply hk hμ ha b σ i

@[simp, grind =]
lemma anisotropicEquivPermPosNeg_symm_apply (hk : 2 ≤ k) {μ : Fin k → ℝ} (hμ : ∀ i, 0 < μ i)
    {a b : ℝ} (ha : 0 < a) (hb : b < 0)
    (p : { p : Fin k → EuclideanSpace ℝ (Fin 2) // IsAnisotropicCC μ a b p }) :
    (anisotropicEquivPermPosNeg hk hμ ha hb).symm p = Tuple.sort (fun i ↦ p.1 i 0) := by
  dsimp [anisotropicEquivPermPosNeg]
  exact xAxisAnisotropicEquiv_symm_apply hk hμ ha b _

/-- **Exact $k!$ count for $a > 0 > b$**: for $k \ge 2$, positive masses $\mu$, $a > 0$, and
$b < 0$, there are exactly $k!$ anisotropic central configurations. -/
theorem card_isAnisotropicCC_of_pos_neg (hk : 2 ≤ k) {μ : Fin k → ℝ} (hμ : ∀ i, 0 < μ i)
    {a b : ℝ} (ha : 0 < a) (hb : b < 0) :
    Nat.card { p : Fin k → EuclideanSpace ℝ (Fin 2) | IsAnisotropicCC μ a b p } = k.factorial := by
  calc Nat.card { p : Fin k → EuclideanSpace ℝ (Fin 2) | IsAnisotropicCC μ a b p }
      = Nat.card (Equiv.Perm (Fin k)) :=
          (Nat.card_congr (anisotropicEquivPermPosNeg hk hμ ha hb)).symm
    _ = Fintype.card (Equiv.Perm (Fin k)) := Nat.card_eq_fintype_card
    _ = k.factorial := by rw [Fintype.card_perm, Fintype.card_fin]

/-- At $a = 0$ with positive masses, every solution of `IsAnisotropicCC μ 0 b p` lies on a
common vertical line $x_i = c$ (so $x_i = (\mathrm{barycenter}\, \mu\, p)_0$ for all $i$). -/
theorem x_eq_of_isAnisotropicCC_zero_left {μ : Fin k → ℝ} (hμ : ∀ i, 0 < μ i) {b : ℝ}
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} (hp : IsAnisotropicCC μ 0 b p) (i j : Fin k) :
    p i 0 = p j 0 := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hforce := anisotropic_moment_x_eq_force hp
    rw [zero_mul] at hforce
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun pq _ ↦
      div_nonneg (mul_nonneg (mul_nonneg (hμ pq.1).le (hμ pq.2).le) (sq_nonneg _))
        (pow_nonneg (norm_nonneg _) 3)).mp hforce.symm (i, j) (by simp [hij])
    have hnum : μ i * μ j * (p i 0 - p j 0) ^ 2 = 0 :=
      (div_eq_zero_iff.mp hzero).resolve_right
        (pow_ne_zero 3 (hp.isCollisionFree.norm_sub_ne_zero (ne_of_lt hij)))
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp hnum).resolve_left (mul_pos (hμ i) (hμ j)).ne'))
  · rfl
  · have hforce := anisotropic_moment_x_eq_force hp
    rw [zero_mul] at hforce
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun pq _ ↦
      div_nonneg (mul_nonneg (mul_nonneg (hμ pq.1).le (hμ pq.2).le) (sq_nonneg _))
        (pow_nonneg (norm_nonneg _) 3)).mp hforce.symm (j, i) (by simp [hji])
    have hnum : μ j * μ i * (p j 0 - p i 0) ^ 2 = 0 :=
      (div_eq_zero_iff.mp hzero).resolve_right
        (pow_ne_zero 3 (hp.isCollisionFree.norm_sub_ne_zero (ne_of_lt hji)))
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp hnum).resolve_left (mul_pos (hμ j) (hμ i)).ne'))).symm

/-- At $b = 0$ with positive masses, every solution of `IsAnisotropicCC μ a 0 p` lies on a
common horizontal line $y_i = c$. -/
theorem y_eq_of_isAnisotropicCC_zero_right {μ : Fin k → ℝ} (hμ : ∀ i, 0 < μ i) {a : ℝ}
    {p : Fin k → EuclideanSpace ℝ (Fin 2)} (hp : IsAnisotropicCC μ a 0 p) (i j : Fin k) :
    p i 1 = p j 1 := by
  simpa using x_eq_of_isAnisotropicCC_zero_left hμ (isAnisotropicCC_planarSwap_iff.mpr hp) i j

/-- **Boundary classification for $a = 0 < b$**: for $k \ge 2$, positive masses $\mu$, and $b > 0$,
the space of solutions to `IsAnisotropicCC μ 0 b p` is in bijection with
`ℝ × Equiv.Perm (Fin k)`, parametrized by horizontal line position $c \in \mathbb{R}$ and vertical
Moulton ordering $\sigma \in S_k$. -/
noncomputable def anisotropicEquivRealProdPermZeroPos (hk : 2 ≤ k) {μ : Fin k → ℝ}
    (hμ : ∀ i, 0 < μ i) {b : ℝ} (hb : 0 < b) :
    ℝ × Equiv.Perm (Fin k) ≃
      { p : Fin k → EuclideanSpace ℝ (Fin 2) // IsAnisotropicCC μ 0 b p } where
  toFun cσ := ⟨fun i ↦ (yAxisAnisotropicEquiv hk hμ 0 hb cσ.2).1 i + planarVec cσ.1 0,
    (isAnisotropicCC_zero_left_add_x_iff cσ.1).mpr (yAxisAnisotropicEquiv hk hμ 0 hb cσ.2).2.2⟩
  invFun p := (barycenter μ p.1 0, Tuple.sort (fun i ↦ p.1 i 1))
  left_inv cσ := by
    have hM : totalMass μ ≠ 0 := totalMass_ne_zero (by omega) hμ
    have hp0 := (yAxisAnisotropicEquiv hk hμ 0 hb cσ.2).2
    have hbary0 : barycenter μ (yAxisAnisotropicEquiv hk hμ 0 hb cσ.2).1 = 0 := by
      have hp_eq : (yAxisAnisotropicEquiv hk hμ 0 hb cσ.2).1 =
          yAxisEmbed.toLinearMap ∘ (fun i ↦ (yAxisAnisotropicEquiv hk hμ 0 hb cσ.2).1 i 1) := by
        ext i d; fin_cases d <;> simp
      have hy0 : barycenter μ (fun i ↦ (yAxisAnisotropicEquiv hk hμ 0 hb cσ.2).1 i 1) = 0 := by
        have hp_eq' : yAxisEmbed ∘ (fun i ↦ (yAxisAnisotropicEquiv hk hμ 0 hb cσ.2).1 i 1) =
            (yAxisAnisotropicEquiv hk hμ 0 hb cσ.2).1 := by
          ext i d; fin_cases d <;> simp
        exact ((isAnisotropicCC_yAxisEmbed_iff hμ 0 hb).mp (hp_eq'.symm ▸ hp0.2)).1
      rw [hp_eq, barycenter_comp_linearMap, hy0, map_zero]
    refine Prod.ext ?_ ?_
    · change barycenter μ (fun i ↦ (yAxisAnisotropicEquiv hk hμ 0 hb cσ.2).1 i +
          planarVec cσ.1 0) 0 = cσ.1
      rw [barycenter_add_const hM, hbary0, PiLp.add_apply, PiLp.zero_apply, zero_add,
        planarVec_apply_zero]
    · have hy_eq : (fun i ↦ ((yAxisAnisotropicEquiv hk hμ 0 hb cσ.2).1 i + planarVec cσ.1 0) 1) =
          fun i ↦ (yAxisAnisotropicEquiv hk hμ 0 hb cσ.2).1 i 1 := by
        ext i; simp
      change Tuple.sort (fun i ↦ ((yAxisAnisotropicEquiv hk hμ 0 hb cσ.2).1 i +
          planarVec cσ.1 0) 1) = cσ.2
      rw [hy_eq, ← yAxisAnisotropicEquiv_symm_apply hk hμ 0 hb]
      exact (yAxisAnisotropicEquiv hk hμ 0 hb).left_inv cσ.2
  right_inv p := by
    have hM : totalMass μ ≠ 0 := totalMass_ne_zero (by omega) hμ
    let c : ℝ := barycenter μ p.1 0
    have hx_eq_c : ∀ i : Fin k, p.1 i 0 = c := by
      intro i
      have hconst : ∀ j : Fin k, p.1 j 0 = p.1 i 0 := fun j ↦
        x_eq_of_isAnisotropicCC_zero_left hμ p.2 j i
      have hsum : ∑ j : Fin k, μ j * p.1 j 0 = totalMass μ * p.1 i 0 := by
        calc ∑ j : Fin k, μ j * p.1 j 0
            = ∑ j : Fin k, μ j * p.1 i 0 := Finset.sum_congr rfl fun j _ ↦ by rw [hconst j]
          _ = totalMass μ * p.1 i 0 := by rw [totalMass_def, Finset.sum_mul]
      dsimp only [c]
      rw [barycenter_def]
      change p.1 i 0 = ((totalMass μ)⁻¹ • ∑ j : Fin k, μ j • p.1 j) 0
      rw [WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      have hsum' : ∑ j : Fin k, μ j * (p.1 j).ofLp 0 = totalMass μ * (p.1 i).ofLp 0 := hsum
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      rw [hsum', inv_mul_cancel_left₀ hM]
    let p₀ : Fin k → EuclideanSpace ℝ (Fin 2) := fun i ↦ p.1 i + planarVec (-c) 0
    have hp₀_x : ∀ i : Fin k, p₀ i 0 = 0 := fun i ↦ by simp [p₀, hx_eq_c i]
    have hp₀_cc : IsAnisotropicCC μ 0 b p₀ :=
      (isAnisotropicCC_zero_left_add_x_iff (-c)).mpr p.2
    have hsort : Tuple.sort (fun i ↦ p.1 i 1) =
        (yAxisAnisotropicEquiv hk hμ 0 hb).symm ⟨p₀, hp₀_x, hp₀_cc⟩ := by
      rw [yAxisAnisotropicEquiv_symm_apply]
      congr 1; ext i; simp [p₀]
    ext i d
    change ((yAxisAnisotropicEquiv hk hμ 0 hb (Tuple.sort (fun i ↦ p.1 i 1))).1 i +
        planarVec c 0) d = p.1 i d
    rw [hsort, Equiv.apply_symm_apply]
    fin_cases d
    · simp [p₀, hx_eq_c i]
    · simp [p₀]

@[simp, grind =]
lemma anisotropicEquivRealProdPermZeroPos_apply (hk : 2 ≤ k) {μ : Fin k → ℝ}
    (hμ : ∀ i, 0 < μ i) {b : ℝ} (hb : 0 < b) (cσ : ℝ × Equiv.Perm (Fin k)) (i : Fin k) :
    (anisotropicEquivRealProdPermZeroPos hk hμ hb cσ).1 i =
      planarVec cσ.1 (moultonConfig (μ ∘ cσ.2) b (cσ.2.symm i)) := by
  dsimp [anisotropicEquivRealProdPermZeroPos]
  rw [yAxisAnisotropicEquiv_apply, planarVec_add, zero_add, add_zero]

@[simp, grind =]
lemma anisotropicEquivRealProdPermZeroPos_symm_apply (hk : 2 ≤ k) {μ : Fin k → ℝ}
    (hμ : ∀ i, 0 < μ i) {b : ℝ} (hb : 0 < b)
    (p : { p : Fin k → EuclideanSpace ℝ (Fin 2) // IsAnisotropicCC μ 0 b p }) :
    (anisotropicEquivRealProdPermZeroPos hk hμ hb).symm p =
      (barycenter μ p.1 0, Tuple.sort (fun i ↦ p.1 i 1)) := by rfl

/-- **Boundary classification for $a > 0$ and $b = 0$**: for $k \ge 2$, positive masses $\mu$, and
$a > 0$, the space of solutions to `IsAnisotropicCC μ a 0 p` is in bijection with
`ℝ × Equiv.Perm (Fin k)`, parametrized by vertical line position $c \in \mathbb{R}$ and
horizontal Moulton ordering $\sigma \in S_k$. -/
noncomputable def anisotropicEquivRealProdPermPosZero (hk : 2 ≤ k) {μ : Fin k → ℝ}
    (hμ : ∀ i, 0 < μ i) {a : ℝ} (ha : 0 < a) :
    ℝ × Equiv.Perm (Fin k) ≃
      { p : Fin k → EuclideanSpace ℝ (Fin 2) // IsAnisotropicCC μ a 0 p } :=
  (anisotropicEquivRealProdPermZeroPos hk hμ ha).trans
    { toFun := fun p ↦ ⟨fun i ↦ planarSwap (p.1 i), isAnisotropicCC_planarSwap_iff.mpr p.2⟩
      invFun := fun p ↦ ⟨fun i ↦ planarSwap (p.1 i), isAnisotropicCC_planarSwap_iff.mpr p.2⟩
      left_inv := fun p ↦ by ext i d; fin_cases d <;> simp
      right_inv := fun p ↦ by ext i d; fin_cases d <;> simp }

@[simp, grind =]
lemma anisotropicEquivRealProdPermPosZero_apply (hk : 2 ≤ k) {μ : Fin k → ℝ}
    (hμ : ∀ i, 0 < μ i) {a : ℝ} (ha : 0 < a) (cσ : ℝ × Equiv.Perm (Fin k)) (i : Fin k) :
    (anisotropicEquivRealProdPermPosZero hk hμ ha cσ).1 i =
      planarVec (moultonConfig (μ ∘ cσ.2) a (cσ.2.symm i)) cσ.1 := by
  dsimp [anisotropicEquivRealProdPermPosZero]
  rw [anisotropicEquivRealProdPermZeroPos_apply, planarSwap_apply, planarVec_apply_one,
    planarVec_apply_zero]

@[simp, grind =]
lemma anisotropicEquivRealProdPermPosZero_symm_apply (hk : 2 ≤ k) {μ : Fin k → ℝ}
    (hμ : ∀ i, 0 < μ i) {a : ℝ} (ha : 0 < a)
    (p : { p : Fin k → EuclideanSpace ℝ (Fin 2) // IsAnisotropicCC μ a 0 p }) :
    (anisotropicEquivRealProdPermPosZero hk hμ ha).symm p =
      (barycenter μ p.1 1, Tuple.sort (fun i ↦ p.1 i 0)) := by
  dsimp [anisotropicEquivRealProdPermPosZero]
  rw [anisotropicEquivRealProdPermZeroPos_symm_apply]
  refine Prod.ext ?_ ?_
  · change barycenter μ (planarSwap.toLinearMap ∘ p.1) 0 = barycenter μ p.1 1
    rw [barycenter_comp_linearMap]
    simp
  · ext i
    simp

end ClassificationAndMoulton

/-! ### Lower bound on pairwise distances (`` / Appendix A.2) -/

section LowerBound

variable {k : ℕ}

/-- **Pairwise distance lower bound in anisotropic space**: assuming $\sum_i \mu_i = 1$, positive
masses $\mu$, $a > 0$, $b > 0$, `IsAnisotropicCC μ a b p`, and $\|p_l\| \le R$ for all $l$, every
pair $i \ne j$ satisfies $\mu_i \mu_j / (\max(a, b) R^2) \le \|p_i - p_j\|$. -/
theorem dist_ge_of_isAnisotropicCC {μ : Fin k → ℝ} (hM : totalMass μ = 1) (hμ : ∀ i, 0 < μ i)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {p : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hp : IsAnisotropicCC μ a b p) {R : ℝ} (hR : ∀ l : Fin k, ‖p l‖ ≤ R)
    {i j : Fin k} (hij : i ≠ j) :
    μ i * μ j / (max a b * R ^ 2) ≤ ‖p i - p j‖ := by
  have hk2 : 2 ≤ k := by
    by_contra hk
    have hlt : k ≤ 1 := by omega
    exact hij (Fin.ext (by omega))
  have hR_pos : 0 < R := by
    by_contra hle
    push Not at hle
    have hp_zero : ∀ l : Fin k, p l = 0 := fun l ↦ norm_le_zero_iff.mp ((hR l).trans hle)
    exact hp.isCollisionFree.ne hij (by rw [hp_zero i, hp_zero j])
  have hmax_pos : 0 < max a b :=
    lt_of_lt_of_le (lt_min ha hb) ((min_le_left a b).trans (le_max_left a b))
  have hdist_pos : 0 < ‖p i - p j‖ := hp.isCollisionFree.norm_sub_pos hij
  have hterm_le : μ i * μ j / ‖p i - p j‖ ≤ newtonianPotential μ p := by
    rw [newtonianPotential_def]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Finset.single_le_sum (f := fun q : Fin k × Fin k ↦ μ q.1 * μ q.2 / ‖p q.1 - p q.2‖)
        (fun q _ ↦ div_nonneg (mul_nonneg (hμ q.1).le (hμ q.2).le) (norm_nonneg _))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hlt⟩)
    · have hmem : (j, i) ∈ Finset.univ.filter (fun q : Fin k × Fin k ↦ q.1 < q.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ (j, i), hgt⟩
      have hle := Finset.single_le_sum
        (f := fun q : Fin k × Fin k ↦ μ q.1 * μ q.2 / ‖p q.1 - p q.2‖)
        (fun q _ ↦ div_nonneg (mul_nonneg (hμ q.1).le (hμ q.2).le) (norm_nonneg _)) hmem
      rwa [mul_comm (μ j) (μ i), norm_sub_rev (p j) (p i)] at hle
  have hI_le : a * (∑ l : Fin k, μ l * (p l 0) ^ 2) + b * (∑ l : Fin k, μ l * (p l 1) ^ 2) ≤
      max a b * R ^ 2 := by
    calc a * (∑ l : Fin k, μ l * (p l 0) ^ 2) + b * (∑ l : Fin k, μ l * (p l 1) ^ 2)
        ≤ max a b * (∑ l : Fin k, μ l * (p l 0) ^ 2) +
            max a b * (∑ l : Fin k, μ l * (p l 1) ^ 2) := by
          gcongr
          · exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (hμ l).le (sq_nonneg _)
          · exact le_max_left a b
          · exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (hμ l).le (sq_nonneg _)
          · exact le_max_right a b
      _ = max a b * ∑ l : Fin k, μ l * ‖p l‖ ^ 2 := by
          rw [← mul_add, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [norm_sq_planarVec_eq_add_sq']
          ring
      _ ≤ max a b * ∑ l : Fin k, μ l * R ^ 2 := by
          gcongr with l
          · exact (hμ l).le
          · exact hR l
      _ = max a b * R ^ 2 := by
          rw [← Finset.sum_mul, ← totalMass_def, hM, one_mul]
  have hvir := anisotropic_virial_identity hp
  have hpot_le : μ i * μ j / ‖p i - p j‖ ≤ max a b * R ^ 2 := by linarith
  have hdenom_pos : 0 < max a b * R ^ 2 := mul_pos hmax_pos (sq_pos_of_pos hR_pos)
  rw [div_le_iff₀ hdenom_pos]
  rw [div_le_iff₀ hdist_pos] at hpot_le
  linarith

end LowerBound

/-! ### Cluster argument and coordinate upper bounds (`` & ``)
-/

section UpperBounds

variable {k : ℕ}

private noncomputable def clusterStep (p : Fin k → EuclideanSpace ℝ (Fin 2)) (ε : ℝ)
    (S : Finset (Fin k)) : Finset (Fin k) :=
  S ∪ Finset.univ.filter (fun l ↦ ∃ j ∈ S, ‖p l - p j‖ ≤ ε)

private lemma clusterStep_subset {p : Fin k → EuclideanSpace ℝ (Fin 2)} {ε : ℝ}
    (S : Finset (Fin k)) : S ⊆ clusterStep p ε S :=
  Finset.subset_union_left

private lemma dist_iterate_clusterStep_le {p : Fin k → EuclideanSpace ℝ (Fin 2)} {ε : ℝ}
    (hε : 0 ≤ ε) (i₀ : Fin k) :
    ∀ s : ℕ, ∀ j ∈ (clusterStep p ε)^[s] {i₀}, ‖p j - p i₀‖ ≤ (s : ℝ) * ε
  | 0, j, hj => by
    simp only [Function.iterate_zero, id_eq, Finset.mem_singleton] at hj
    simp [hj]
  | s + 1, j, hj => by
    rw [Function.iterate_succ_apply'] at hj
    rcases Finset.mem_union.mp hj with hj_prev | hj_new
    · exact (dist_iterate_clusterStep_le hε i₀ s j hj_prev).trans (by
        push_cast; linarith)
    · rcases Finset.mem_filter.mp hj_new with ⟨_, l, hl, hjl⟩
      have hli := dist_iterate_clusterStep_le hε i₀ s l hl
      have htri : ‖p j - p i₀‖ ≤ ‖p j - p l‖ + ‖p l - p i₀‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      push_cast
      linarith

private lemma exists_stable_cluster_lt {p : Fin k → EuclideanSpace ℝ (Fin 2)} {ε : ℝ}
    (hk : 2 ≤ k) (i₀ : Fin k)
    (hne_univ : (clusterStep p ε)^[k - 1] {i₀} ≠ Finset.univ) :
    ∃ m : ℕ, m ≤ k - 2 ∧
      clusterStep p ε ((clusterStep p ε)^[m] {i₀}) = (clusterStep p ε)^[m] {i₀} := by
  by_contra hno
  push Not at hno
  have hcard : ∀ s : ℕ, s ≤ k - 1 →
      s + 1 ≤ ((clusterStep p ε)^[s] {i₀}).card := by
    intro s
    induction s with
    | zero => intro _; simp
    | succ s ih =>
      intro hs
      have hlt_s : s ≤ k - 2 := by omega
      have hne := hno s hlt_s
      have hssub : (clusterStep p ε)^[s] {i₀} ⊂
          clusterStep p ε ((clusterStep p ε)^[s] {i₀}) :=
        ssubset_iff_subset_ne.mpr ⟨clusterStep_subset _, fun h ↦ hne h.symm⟩
      have hlt_card := Finset.card_lt_card hssub
      rw [← Function.iterate_succ_apply' (clusterStep p ε) s {i₀}] at hlt_card
      have ihs := ih (by omega)
      change ((clusterStep p ε)^[s] {i₀}).card < ((clusterStep p ε)^[s + 1] {i₀}).card at hlt_card
      omega
  have hk_card : k ≤ ((clusterStep p ε)^[k - 1] {i₀}).card := by
    have h := hcard (k - 1) le_rfl
    omega
  have hle_univ : ((clusterStep p ε)^[k - 1] {i₀}).card ≤ (Finset.univ : Finset (Fin k)).card :=
    Finset.card_le_univ _
  rw [Finset.card_univ, Fintype.card_fin] at hle_univ
  have heq_univ : ((clusterStep p ε)^[k - 1] {i₀}).card = (Finset.univ : Finset (Fin k)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  exact hne_univ (Finset.eq_univ_of_card _ heq_univ)

/-- **Cluster distance-gap inequality for $x$-coordinates (nonnegative maximizing coordinate
version)**: for positive masses $\mu$, $a > 0$, $k \ge 2$, a solution `IsAnisotropicCC μ a b p`,
and an index $i_0$ maximizing $|p_i 0|$ with $p_{i_0} 0 \ge 0$, every
$\varepsilon \in (0, p_{i_0} 0 / (k - 1))$ satisfies
$p_{i_0} 0 - (k - 2) \varepsilon < \mathrm{totalMass}\, \mu / (a \varepsilon^2)$. -/
theorem abs_x_sub_lt_of_isAnisotropicCC_nonneg (hk : 2 ≤ k) {μ : Fin k → ℝ} (hμ : ∀ i, 0 < μ i)
    {a b : ℝ} (ha : 0 < a) {p : Fin k → EuclideanSpace ℝ (Fin 2)} (hp : IsAnisotropicCC μ a b p)
    {i₀ : Fin k} (hmax : ∀ i : Fin k, |p i 0| ≤ p i₀ 0) {ε : ℝ} (hε : 0 < ε)
    (hεR : ε < p i₀ 0 / (k - 1 : ℝ)) :
    p i₀ 0 - (k - 2 : ℝ) * ε < totalMass μ / (a * ε ^ 2) := by
  have hk1_pos : (0 : ℝ) < (k - 1 : ℝ) := by
    have : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
    linarith
  have hR_gt : (k - 1 : ℝ) * ε < p i₀ 0 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hk1_pos).mp hεR
  have hR_nonneg : 0 ≤ p i₀ 0 := (abs_nonneg (p i₀ 0)).trans (hmax i₀)
  have hne_univ : (clusterStep p ε)^[k - 1] {i₀} ≠ Finset.univ := by
    intro huniv
    have hpos_all : ∀ j : Fin k, 0 < p j 0 := by
      intro j
      have hj : j ∈ (clusterStep p ε)^[k - 1] {i₀} := by rw [huniv]; exact Finset.mem_univ j
      have hdist := dist_iterate_clusterStep_le hε.le i₀ (k - 1) j hj
      have hcast : ((k - 1 : ℕ) : ℝ) = (k - 1 : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      have hcoord : p i₀ 0 - p j 0 ≤ ‖p j - p i₀‖ := by
        calc p i₀ 0 - p j 0 ≤ |p i₀ 0 - p j 0| := le_abs_self _
          _ = |p j 0 - p i₀ 0| := abs_sub_comm _ _
          _ = |(p j - p i₀) 0| := by rfl
          _ ≤ ‖p j - p i₀‖ := abs_coord_le_planarNorm' (p j - p i₀) 0
      rw [hcast] at hdist
      linarith
    have hsum_pos : 0 < ∑ j : Fin k, μ j * p j 0 :=
      Finset.sum_pos (fun j _ ↦ mul_pos (hμ j) (hpos_all j))
        ⟨i₀, Finset.mem_univ i₀⟩
    have hsum_zero := sum_x_eq_zero_of_isAnisotropicCC hp ha.ne'
    linarith
  obtain ⟨m, hm_le, hm_fix⟩ := exists_stable_cluster_lt hk i₀ hne_univ
  let C : Finset (Fin k) := (clusterStep p ε)^[m] {i₀}
  have hi₀_mem : i₀ ∈ C := by
    clear hm_fix hne_univ
    dsimp only [C]
    induction m with
    | zero => simp
    | succ s ih =>
      rw [Function.iterate_succ_apply']
      exact clusterStep_subset _ (ih (by omega))
  have hC_ball : ∀ i ∈ C, ‖p i - p i₀‖ ≤ (k - 2 : ℝ) * ε := by
    intro i hi
    have hdist := dist_iterate_clusterStep_le hε.le i₀ m i hi
    have hm_real : (m : ℝ) ≤ (k - 2 : ℝ) := by
      have : (m : ℝ) ≤ ((k - 2 : ℕ) : ℝ) := by exact_mod_cast hm_le
      rwa [Nat.cast_sub hk, Nat.cast_two] at this
    exact hdist.trans (mul_le_mul_of_nonneg_right hm_real hε.le)
  have hC_gap : ∀ i ∈ C, ∀ j ∉ C, ε < ‖p i - p j‖ := by
    intro i hi j hj
    by_contra hle
    push Not at hle
    have hj_step : j ∈ clusterStep p ε C :=
      Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, i, hi, by rwa [norm_sub_rev]⟩))
    rw [hm_fix] at hj_step
    exact hj hj_step
  have hC_nonempty : C.Nonempty := ⟨i₀, hi₀_mem⟩
  have hC_compl_nonempty : (Finset.univ \ C).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
    have hC_univ : C = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun j ↦ hempty (Finset.mem_univ j)
    have hsub_all : ∀ s : ℕ, m ≤ s → C ⊆ (clusterStep p ε)^[s] {i₀} := by
      intro s hs
      induction s with
      | zero =>
        have hm0 : m = 0 := by omega
        subst hm0; exact Finset.Subset.rfl
      | succ s ih =>
        rcases eq_or_lt_of_le hs with rfl | hlt
        · exact Finset.Subset.rfl
        · rw [Function.iterate_succ_apply']
          exact (ih (by omega)).trans (clusterStep_subset _)
    have huniv_sub : Finset.univ ⊆ (clusterStep p ε)^[k - 1] {i₀} := by
      rw [← hC_univ]
      exact hsub_all (k - 1) (by omega)
    exact hne_univ (Finset.eq_univ_iff_forall.mpr fun j ↦ huniv_sub (Finset.mem_univ j))
  let μC : ℝ := ∑ i ∈ C, μ i
  have hμC_pos : 0 < μC := Finset.sum_pos (fun i _ ↦ hμ i) hC_nonempty
  have hx_C : ∀ i ∈ C, p i₀ 0 - (k - 2 : ℝ) * ε ≤ p i 0 := by
    intro i hi
    have hcoord : p i₀ 0 - p i 0 ≤ ‖p i - p i₀‖ := by
      calc p i₀ 0 - p i 0 ≤ |p i₀ 0 - p i 0| := le_abs_self _
        _ = |p i 0 - p i₀ 0| := abs_sub_comm _ _
        _ = |(p i - p i₀) 0| := by rfl
        _ ≤ ‖p i - p i₀‖ := abs_coord_le_planarNorm' (p i - p i₀) 0
    linarith [hC_ball i hi]
  have hpos_C : 0 < p i₀ 0 - (k - 2 : ℝ) * ε := by
    have : (k - 2 : ℝ) * ε < (k - 1 : ℝ) * ε := by nlinarith
    linarith
  have hlhs_bound : a * (p i₀ 0 - (k - 2 : ℝ) * ε) * μC ≤ a * ∑ i ∈ C, μ i * p i 0 := by
    have hsum_lb : (p i₀ 0 - (k - 2 : ℝ) * ε) * μC ≤ ∑ i ∈ C, μ i * p i 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [mul_comm (p i₀ 0 - (k - 2 : ℝ) * ε) (μ i)]
      exact mul_le_mul_of_nonneg_left (hx_C i hi) (hμ i).le
    rw [mul_assoc a (p i₀ 0 - (k - 2 : ℝ) * ε) μC]
    exact mul_le_mul_of_nonneg_left hsum_lb ha.le
  have hcluster_eq : a * ∑ i ∈ C, μ i * p i 0 =
      ∑ i ∈ C, ∑ j ∈ Finset.univ \ C, μ i * μ j * (p i 0 - p j 0) / ‖p i - p j‖ ^ 3 := by
    have hrow : ∀ i ∈ C,
        μ i * a * p i 0 =
          (∑ j ∈ C.erase i, μ i * μ j * (p i 0 - p j 0) / ‖p i - p j‖ ^ 3) +
          ∑ j ∈ Finset.univ \ C, μ i * μ j * (p i 0 - p j 0) / ‖p i - p j‖ ^ 3 := by
      intro i hi
      rw [hp.eq_x i]
      have hsplit : Finset.univ.erase i = C.erase i ∪ (Finset.univ \ C) := by
        ext j
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_sdiff,
          true_and]
        by_cases hjC : j ∈ C
        · simp [hjC]
        · have hij : j ≠ i := fun h ↦ hjC (h ▸ hi)
          simp [hjC, hij]
      have hdisj : Disjoint (C.erase i) (Finset.univ \ C) := by
        refine Finset.disjoint_left.mpr fun j hj1 hj2 ↦ ?_
        exact (Finset.mem_sdiff.mp hj2).2 (Finset.mem_erase.mp hj1).2
      rw [hsplit, Finset.sum_union hdisj]
    have hsum_row : a * ∑ i ∈ C, μ i * p i 0 =
        (∑ i ∈ C, ∑ j ∈ C.erase i, μ i * μ j * (p i 0 - p j 0) / ‖p i - p j‖ ^ 3) +
        ∑ i ∈ C, ∑ j ∈ Finset.univ \ C, μ i * μ j * (p i 0 - p j 0) / ‖p i - p j‖ ^ 3 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [show a * (μ i * p i 0) = μ i * a * p i 0 by ring, hrow i hi]
    have hinternal :
        ∑ i ∈ C, ∑ j ∈ C.erase i, μ i * μ j * (p i 0 - p j 0) / ‖p i - p j‖ ^ 3 = 0 := by
      let T : Fin k → Fin k → ℝ := fun i j ↦ μ i * μ j * (p i 0 - p j 0) / ‖p i - p j‖ ^ 3
      have hdiag : ∀ i, T i i = 0 := fun i ↦ by simp [T]
      have hskew : ∀ i j, T j i = -T i j := fun i j ↦ by
        dsimp only [T]; rw [norm_sub_rev (p j) (p i)]; ring
      have hrewrite :
          (∑ i ∈ C, ∑ j ∈ C.erase i, T i j) = ∑ i ∈ C, ∑ j ∈ C, T i j := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [← Finset.add_sum_erase C (fun j ↦ T i j) hi, hdiag i, zero_add]
      rw [hrewrite]
      have hneg : (∑ i ∈ C, ∑ j ∈ C, T i j) = -(∑ i ∈ C, ∑ j ∈ C, T i j) := by
        calc ∑ i ∈ C, ∑ j ∈ C, T i j
            = ∑ j ∈ C, ∑ i ∈ C, T i j := Finset.sum_comm
          _ = ∑ j ∈ C, ∑ i ∈ C, -T j i :=
              Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ hskew j i
          _ = -(∑ i ∈ C, ∑ j ∈ C, T i j) := by simp only [Finset.sum_neg_distrib]
      linarith
    rw [hsum_row, hinternal, zero_add]
  have hrhs_bound :
      ∑ i ∈ C, ∑ j ∈ Finset.univ \ C, μ i * μ j * (p i 0 - p j 0) / ‖p i - p j‖ ^ 3 ≤
        μC * (∑ j ∈ Finset.univ \ C, μ j) / ε ^ 2 := by
    have hterm_le : ∀ i ∈ C, ∀ j ∈ Finset.univ \ C,
        μ i * μ j * (p i 0 - p j 0) / ‖p i - p j‖ ^ 3 ≤ μ i * μ j / ε ^ 2 := by
      intro i hi j hj
      have hjC : j ∉ C := (Finset.mem_sdiff.mp hj).2
      have hgap : ε < ‖p i - p j‖ := hC_gap i hi j hjC
      have hdist_pos : 0 < ‖p i - p j‖ := hε.trans hgap
      have hcoord_le : p i 0 - p j 0 ≤ ‖p i - p j‖ :=
        (le_abs_self _).trans (abs_coord_le_planarNorm' (p i - p j) 0)
      calc μ i * μ j * (p i 0 - p j 0) / ‖p i - p j‖ ^ 3
          ≤ μ i * μ j * ‖p i - p j‖ / ‖p i - p j‖ ^ 3 := by
            gcongr
            exact mul_nonneg (hμ i).le (hμ j).le
        _ = μ i * μ j / ‖p i - p j‖ ^ 2 := by
            field_simp [hdist_pos.ne']
        _ ≤ μ i * μ j / ε ^ 2 := by
            gcongr
            exact mul_nonneg (hμ i).le (hμ j).le
    calc ∑ i ∈ C, ∑ j ∈ Finset.univ \ C, μ i * μ j * (p i 0 - p j 0) / ‖p i - p j‖ ^ 3
        ≤ ∑ i ∈ C, ∑ j ∈ Finset.univ \ C, μ i * μ j / ε ^ 2 :=
          Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hterm_le i hi j hj
      _ = μC * (∑ j ∈ Finset.univ \ C, μ j) / ε ^ 2 := by
          simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
          ring
  have hcompl_lt : ∑ j ∈ Finset.univ \ C, μ j < totalMass μ := by
    have hsplit : ∑ j ∈ C, μ j + ∑ j ∈ Finset.univ \ C, μ j = totalMass μ := by
      rw [totalMass_def, add_comm, Finset.sum_sdiff (Finset.subset_univ C)]
    linarith
  have hstrict_prod : μC * (∑ j ∈ Finset.univ \ C, μ j) / ε ^ 2 < μC * totalMass μ / ε ^ 2 := by
    gcongr
  have hchain : a * (p i₀ 0 - (k - 2 : ℝ) * ε) * μC < μC * totalMass μ / ε ^ 2 := by
    linarith [hlhs_bound, hcluster_eq, hrhs_bound, hstrict_prod]
  rw [lt_div_iff₀ (mul_pos ha (sq_pos_of_pos hε))]
  have hchain' : a * (p i₀ 0 - (k - 2 : ℝ) * ε) * μC * ε ^ 2 < μC * totalMass μ := by
    rw [lt_div_iff₀ (sq_pos_of_pos hε)] at hchain
    exact hchain
  nlinarith [hμC_pos]

/-- **Cluster distance-gap inequality for $x$-coordinates (``)**:
for positive masses $\mu$, $a > 0$, $k \ge 2$, a solution `IsAnisotropicCC μ a b p`, and an index
$i_0$ maximizing $|p_i 0|$ with $R = |p_{i_0} 0|$, every $\varepsilon \in (0, R / (k - 1))$
satisfies $R - (k - 2) \varepsilon < \mathrm{totalMass}\, \mu / (a \varepsilon^2)$. -/
theorem abs_x_sub_lt_of_isAnisotropicCC (hk : 2 ≤ k) {μ : Fin k → ℝ} (hμ : ∀ i, 0 < μ i)
    {a b : ℝ} (ha : 0 < a) {p : Fin k → EuclideanSpace ℝ (Fin 2)} (hp : IsAnisotropicCC μ a b p)
    {i₀ : Fin k} (hmax : ∀ i : Fin k, |p i 0| ≤ |p i₀ 0|) {ε : ℝ} (hε : 0 < ε)
    (hεR : ε < |p i₀ 0| / (k - 1 : ℝ)) :
    |p i₀ 0| - (k - 2 : ℝ) * ε < totalMass μ / (a * ε ^ 2) := by
  rcases le_or_gt 0 (p i₀ 0) with hnonneg | hneg
  · have hmax' : ∀ i : Fin k, |p i 0| ≤ p i₀ 0 := fun i ↦ (hmax i).trans_eq (abs_of_nonneg hnonneg)
    rw [abs_of_nonneg hnonneg] at hεR ⊢
    exact abs_x_sub_lt_of_isAnisotropicCC_nonneg hk hμ ha hp hmax' hε hεR
  · have hp_ref : IsAnisotropicCC μ a b (fun i ↦ planarReflectX (p i)) :=
      isAnisotropicCC_planarReflectX_iff.mpr hp
    have hmax' : ∀ i : Fin k, |(planarReflectX (p i)) 0| ≤ (planarReflectX (p i₀)) 0 := by
      intro i
      simpa [abs_of_neg hneg] using hmax i
    have hεR' : ε < (planarReflectX (p i₀)) 0 / (k - 1 : ℝ) := by
      simpa [abs_of_neg hneg] using hεR
    have hres := abs_x_sub_lt_of_isAnisotropicCC_nonneg hk hμ ha hp_ref hmax' hε hεR'
    simpa [abs_of_neg hneg] using hres

/-- **Supremum distance-gap inequality for $x$-coordinates**: setting
$R = \sup_{i} |x_i|$ for $k \ge 2$, positive masses $\mu$, and $a > 0$, every
$\varepsilon \in (0, R / (k - 1))$ satisfies
$R - (k - 2) \varepsilon < \mathrm{totalMass}\, \mu / (a \varepsilon^2)$. -/
theorem sup_abs_x_sub_lt_of_isAnisotropicCC (hk : 2 ≤ k) {μ : Fin k → ℝ} (hμ : ∀ i, 0 < μ i)
    {a b : ℝ} (ha : 0 < a) {p : Fin k → EuclideanSpace ℝ (Fin 2)} (hp : IsAnisotropicCC μ a b p)
    {ε : ℝ} (hε : 0 < ε)
    (hεR : ε <
      Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i ↦ |p i 0|) / (k - 1 : ℝ)) :
    Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i ↦ |p i 0|) - (k - 2 : ℝ) * ε <
      totalMass μ / (a * ε ^ 2) := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_mem_eq_sup' hne (fun i ↦ |p i 0|)
  have hR_eq : (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i ↦ |p i 0|) = |p i₀ 0| :=
    hi₀_max
  rw [hR_eq] at hεR ⊢
  exact abs_x_sub_lt_of_isAnisotropicCC hk hμ ha hp
    (fun i ↦ hi₀_max ▸ Finset.le_sup' (fun j ↦ |p j 0|) (Finset.mem_univ i)) hε hεR

/-- **Cluster distance-gap inequality for $y$-coordinates (``)**:
for positive masses $\mu$, $b > 0$, $k \ge 2$, a solution `IsAnisotropicCC μ a b p`, and an index
$i_0$ maximizing $|p_i 1|$ with $R = |p_{i_0} 1|$, every $\varepsilon \in (0, R / (k - 1))$
satisfies $R - (k - 2) \varepsilon < \mathrm{totalMass}\, \mu / (b \varepsilon^2)$. -/
theorem abs_y_sub_lt_of_isAnisotropicCC (hk : 2 ≤ k) {μ : Fin k → ℝ} (hμ : ∀ i, 0 < μ i)
    {a b : ℝ} (hb : 0 < b) {p : Fin k → EuclideanSpace ℝ (Fin 2)} (hp : IsAnisotropicCC μ a b p)
    {i₀ : Fin k} (hmax : ∀ i : Fin k, |p i 1| ≤ |p i₀ 1|) {ε : ℝ} (hε : 0 < ε)
    (hεR : ε < |p i₀ 1| / (k - 1 : ℝ)) :
    |p i₀ 1| - (k - 2 : ℝ) * ε < totalMass μ / (b * ε ^ 2) := by
  simpa using abs_x_sub_lt_of_isAnisotropicCC hk hμ hb (isAnisotropicCC_planarSwap_iff.mpr hp)
    (fun i ↦ by simpa using hmax i) hε (by simpa using hεR)

/-- **Supremum distance-gap inequality for $y$-coordinates**. -/
theorem sup_abs_y_sub_lt_of_isAnisotropicCC (hk : 2 ≤ k) {μ : Fin k → ℝ} (hμ : ∀ i, 0 < μ i)
    {a b : ℝ} (hb : 0 < b) {p : Fin k → EuclideanSpace ℝ (Fin 2)} (hp : IsAnisotropicCC μ a b p)
    {ε : ℝ} (hε : 0 < ε)
    (hεR : ε <
      Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i ↦ |p i 1|) / (k - 1 : ℝ)) :
    Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i ↦ |p i 1|) - (k - 2 : ℝ) * ε <
      totalMass μ / (b * ε ^ 2) := by
  simpa using sup_abs_x_sub_lt_of_isAnisotropicCC hk hμ hb
    (isAnisotropicCC_planarSwap_iff.mpr hp) hε (by simpa using hεR)

/-- **Anisotropic coordinate upper bound for $k \ge 2$ (``, $x$-coordinates)**:
for $k \ge 2$, positive masses $\mu$, $a > 0$, and any solution `IsAnisotropicCC μ a b p`,
$|p_i 0| \le (k - 1) (\mathrm{totalMass}\, \mu / a)^{1/3}$ for all $i$. -/
theorem abs_x_le_of_isAnisotropicCC (hk : 2 ≤ k) {μ : Fin k → ℝ} (hμ : ∀ i, 0 < μ i) {a b : ℝ}
    (ha : 0 < a) {p : Fin k → EuclideanSpace ℝ (Fin 2)} (hp : IsAnisotropicCC μ a b p)
    (i : Fin k) :
    |p i 0| ≤ (k - 1 : ℝ) * (totalMass μ / a) ^ ((1 : ℝ) / 3) := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne (fun j ↦ |p j 0|)
  have hmax : ∀ j : Fin k, |p j 0| ≤ |p i₀ 0| := fun j ↦
    hi₀ ▸ Finset.le_sup' (fun l ↦ |p l 0|) (Finset.mem_univ j)
  have hM_pos : 0 < totalMass μ := totalMass_pos (by omega) hμ
  set ε : ℝ := (totalMass μ / a) ^ ((1 : ℝ) / 3)
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos (div_pos hM_pos ha) _
  have hε_cube : ε ^ 3 = totalMass μ / a := rpow_one_third_cube (div_pos hM_pos ha).le
  have hk1_pos : (0 : ℝ) < (k - 1 : ℝ) := by
    have : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
    linarith
  have hR_le : |p i₀ 0| ≤ (k - 1 : ℝ) * ε := by
    by_contra hlt
    push Not at hlt
    have hεR : ε < |p i₀ 0| / (k - 1 : ℝ) := (lt_div_iff₀ hk1_pos).mpr (by linarith)
    have hgap := abs_x_sub_lt_of_isAnisotropicCC hk hμ ha hp hmax hε_pos hεR
    have hrhs : totalMass μ / (a * ε ^ 2) = ε := by
      have hcube : a * ε ^ 3 = totalMass μ := by
        rw [hε_cube, mul_div_cancel₀ _ ha.ne']
      calc totalMass μ / (a * ε ^ 2)
          = (a * ε ^ 3) / (a * ε ^ 2) := by rw [hcube]
        _ = ε := by field_simp [ha.ne', hε_pos.ne']
    rw [hrhs] at hgap
    linarith
  exact (hmax i).trans hR_le

/-- **Anisotropic coordinate upper bound for $k \ge 4$ (``, $x$-coordinates)**:
for $k \ge 4$, positive masses $\mu$, $a > 0$, and any solution `IsAnisotropicCC μ a b p`,
$|p_i 0| \le (2^{1/3} + 2^{-2/3}) (k - 2)^{2/3} (\mathrm{totalMass}\, \mu / a)^{1/3}$
for all $i$. -/
theorem abs_x_le_four_of_isAnisotropicCC (hk : 4 ≤ k) {μ : Fin k → ℝ} (hμ : ∀ i, 0 < μ i)
    {a b : ℝ} (ha : 0 < a) {p : Fin k → EuclideanSpace ℝ (Fin 2)} (hp : IsAnisotropicCC μ a b p)
    (i : Fin k) :
    |p i 0| ≤
      ((2 : ℝ) ^ ((1 : ℝ) / 3) + (2 : ℝ) ^ (-(2 : ℝ) / 3)) * (k - 2 : ℝ) ^ ((2 : ℝ) / 3) *
        (totalMass μ / a) ^ ((1 : ℝ) / 3) := by
  have hk2 : 2 ≤ k := by omega
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne (fun j ↦ |p j 0|)
  have hmax : ∀ j : Fin k, |p j 0| ≤ |p i₀ 0| := fun j ↦
    hi₀ ▸ Finset.le_sup' (fun l ↦ |p l 0|) (Finset.mem_univ j)
  have hM_pos : 0 < totalMass μ := totalMass_pos (by omega) hμ
  have hk2_real : (2 : ℝ) ≤ (k - 2 : ℝ) := by
    have : (4 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hk2_pos : (0 : ℝ) < (k - 2 : ℝ) := by linarith
  have hk1_pos : (0 : ℝ) < (k - 1 : ℝ) := by linarith
  set ε₀ : ℝ := (2 * totalMass μ / ((k - 2 : ℝ) * a)) ^ ((1 : ℝ) / 3)
  have hε₀_pos : 0 < ε₀ := Real.rpow_pos_of_pos (div_pos (by positivity) (by positivity)) _
  have hε₀_cube : ε₀ ^ 3 = 2 * totalMass μ / ((k - 2 : ℝ) * a) :=
    rpow_one_third_cube (div_pos (by positivity) (by positivity)).le
  have hval : (k - 2 : ℝ) * ε₀ + totalMass μ / (a * ε₀ ^ 2) =
      ((2 : ℝ) ^ ((1 : ℝ) / 3) + (2 : ℝ) ^ (-(2 : ℝ) / 3)) * (k - 2 : ℝ) ^ ((2 : ℝ) / 3) *
        (totalMass μ / a) ^ ((1 : ℝ) / 3) := by
    have hMa_pos : 0 < totalMass μ / a := div_pos hM_pos ha
    have hε₀_factor : ε₀ =
        (2 : ℝ) ^ ((1 : ℝ) / 3) * (k - 2 : ℝ) ^ (-(1 : ℝ) / 3) *
          (totalMass μ / a) ^ ((1 : ℝ) / 3) := by
      have harg : 2 * totalMass μ / ((k - 2 : ℝ) * a) =
          (2 : ℝ) * (k - 2 : ℝ)⁻¹ * (totalMass μ / a) := by
        field_simp [hk2_pos.ne', ha.ne']
      have hneg_inv : (k - 2 : ℝ)⁻¹ ^ ((1 : ℝ) / 3) = (k - 2 : ℝ) ^ (-(1 : ℝ) / 3) := by
        rw [Real.inv_rpow hk2_pos.le, ← Real.rpow_neg hk2_pos.le, neg_div]
      rw [show ε₀ = (2 * totalMass μ / ((k - 2 : ℝ) * a)) ^ ((1 : ℝ) / 3) from rfl, harg,
        Real.mul_rpow (by positivity) hMa_pos.le,
        Real.mul_rpow (by norm_num) (inv_nonneg.mpr hk2_pos.le), hneg_inv]
    have hterm1 : (k - 2 : ℝ) * ε₀ =
        (2 : ℝ) ^ ((1 : ℝ) / 3) * (k - 2 : ℝ) ^ ((2 : ℝ) / 3) *
          (totalMass μ / a) ^ ((1 : ℝ) / 3) := by
      rw [hε₀_factor]
      have hpow : (k - 2 : ℝ) * (k - 2 : ℝ) ^ (-(1 : ℝ) / 3) = (k - 2 : ℝ) ^ ((2 : ℝ) / 3) := by
        nth_rw 1 [← Real.rpow_one (k - 2 : ℝ)]
        rw [← Real.rpow_add hk2_pos]
        congr 1; norm_num
      calc (k - 2 : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / 3) * (k - 2 : ℝ) ^ (-(1 : ℝ) / 3) *
              (totalMass μ / a) ^ ((1 : ℝ) / 3))
          = (2 : ℝ) ^ ((1 : ℝ) / 3) * ((k - 2 : ℝ) * (k - 2 : ℝ) ^ (-(1 : ℝ) / 3)) *
              (totalMass μ / a) ^ ((1 : ℝ) / 3) := by ring
        _ = (2 : ℝ) ^ ((1 : ℝ) / 3) * (k - 2 : ℝ) ^ ((2 : ℝ) / 3) *
              (totalMass μ / a) ^ ((1 : ℝ) / 3) := by rw [hpow]
    have hterm2 : totalMass μ / (a * ε₀ ^ 2) =
        (2 : ℝ) ^ (-(2 : ℝ) / 3) * (k - 2 : ℝ) ^ ((2 : ℝ) / 3) *
          (totalMass μ / a) ^ ((1 : ℝ) / 3) := by
      have hM_eq : totalMass μ / a = ((k - 2 : ℝ) / 2) * ε₀ ^ 3 := by
        rw [hε₀_cube]; field_simp [hk2_pos.ne', ha.ne']
      have hleft : totalMass μ / (a * ε₀ ^ 2) = ((k - 2 : ℝ) / 2) * ε₀ := by
        calc totalMass μ / (a * ε₀ ^ 2)
            = (totalMass μ / a) / ε₀ ^ 2 := by ring
          _ = (((k - 2 : ℝ) / 2) * ε₀ ^ 3) / ε₀ ^ 2 := by rw [hM_eq]
          _ = ((k - 2 : ℝ) / 2) * ε₀ := by field_simp [hε₀_pos.ne']
      rw [hleft, hε₀_factor]
      have hpow2 : (2 : ℝ) ^ ((1 : ℝ) / 3) / 2 = (2 : ℝ) ^ (-(2 : ℝ) / 3) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add (by norm_num)]
        congr 1; norm_num
      have hpowk : (k - 2 : ℝ) * (k - 2 : ℝ) ^ (-(1 : ℝ) / 3) = (k - 2 : ℝ) ^ ((2 : ℝ) / 3) := by
        nth_rw 1 [← Real.rpow_one (k - 2 : ℝ)]
        rw [← Real.rpow_add hk2_pos]
        congr 1; norm_num
      calc ((k - 2 : ℝ) / 2) * ((2 : ℝ) ^ ((1 : ℝ) / 3) * (k - 2 : ℝ) ^ (-(1 : ℝ) / 3) *
              (totalMass μ / a) ^ ((1 : ℝ) / 3))
          = ((2 : ℝ) ^ ((1 : ℝ) / 3) / 2) * ((k - 2 : ℝ) * (k - 2 : ℝ) ^ (-(1 : ℝ) / 3)) *
              (totalMass μ / a) ^ ((1 : ℝ) / 3) := by ring
        _ = (2 : ℝ) ^ (-(2 : ℝ) / 3) * (k - 2 : ℝ) ^ ((2 : ℝ) / 3) *
              (totalMass μ / a) ^ ((1 : ℝ) / 3) := by rw [hpow2, hpowk]
    rw [hterm1, hterm2]
    ring
  have hk1_le : (k - 1 : ℝ) * ε₀ ≤ (k - 2 : ℝ) * ε₀ + totalMass μ / (a * ε₀ ^ 2) := by
    have hMa : totalMass μ / (a * ε₀ ^ 2) = ((k - 2 : ℝ) / 2) * ε₀ := by
      have hM_eq : totalMass μ / a = ((k - 2 : ℝ) / 2) * ε₀ ^ 3 := by
        rw [hε₀_cube]; field_simp [hk2_pos.ne', ha.ne']
      calc totalMass μ / (a * ε₀ ^ 2)
          = (totalMass μ / a) / ε₀ ^ 2 := by ring
        _ = (((k - 2 : ℝ) / 2) * ε₀ ^ 3) / ε₀ ^ 2 := by rw [hM_eq]
        _ = ((k - 2 : ℝ) / 2) * ε₀ := by field_simp [hε₀_pos.ne']
    rw [hMa]
    nlinarith [hε₀_pos, hk2_real]
  rw [← hval]
  refine (hmax i).trans ?_
  by_cases hlt : (k - 1 : ℝ) * ε₀ < |p i₀ 0|
  · have hεR : ε₀ < |p i₀ 0| / (k - 1 : ℝ) := (lt_div_iff₀ hk1_pos).mpr (by linarith)
    have hgap := abs_x_sub_lt_of_isAnisotropicCC hk2 hμ ha hp hmax hε₀_pos hεR
    linarith
  · push Not at hlt
    exact hlt.trans hk1_le

/-- **Anisotropic coordinate upper bound for $k \ge 2$ (``, $y$-coordinates)**:
for $k \ge 2$, positive masses $\mu$, $b > 0$, and any solution `IsAnisotropicCC μ a b p`,
$|p_i 1| \le (k - 1) (\mathrm{totalMass}\, \mu / b)^{1/3}$ for all $i$. -/
theorem abs_y_le_of_isAnisotropicCC (hk : 2 ≤ k) {μ : Fin k → ℝ} (hμ : ∀ i, 0 < μ i) {a b : ℝ}
    (hb : 0 < b) {p : Fin k → EuclideanSpace ℝ (Fin 2)} (hp : IsAnisotropicCC μ a b p)
    (i : Fin k) :
    |p i 1| ≤ (k - 1 : ℝ) * (totalMass μ / b) ^ ((1 : ℝ) / 3) := by
  simpa using abs_x_le_of_isAnisotropicCC hk hμ hb (isAnisotropicCC_planarSwap_iff.mpr hp) i

/-- **Anisotropic coordinate upper bound for $k \ge 4$ (``, $y$-coordinates)**:
for $k \ge 4$, positive masses $\mu$, $b > 0$, and any solution `IsAnisotropicCC μ a b p`,
$|p_i 1| \le (2^{1/3} + 2^{-2/3}) (k - 2)^{2/3} (\mathrm{totalMass}\, \mu / b)^{1/3}$
for all $i$. -/
theorem abs_y_le_four_of_isAnisotropicCC (hk : 4 ≤ k) {μ : Fin k → ℝ} (hμ : ∀ i, 0 < μ i)
    {a b : ℝ} (hb : 0 < b) {p : Fin k → EuclideanSpace ℝ (Fin 2)} (hp : IsAnisotropicCC μ a b p)
    (i : Fin k) :
    |p i 1| ≤
      ((2 : ℝ) ^ ((1 : ℝ) / 3) + (2 : ℝ) ^ (-(2 : ℝ) / 3)) * (k - 2 : ℝ) ^ ((2 : ℝ) / 3) *
        (totalMass μ / b) ^ ((1 : ℝ) / 3) := by
  simpa using abs_x_le_four_of_isAnisotropicCC hk hμ hb (isAnisotropicCC_planarSwap_iff.mpr hp) i

end UpperBounds

/-! ### Section 4.1: A-priori bounds for normalized central configurations -/

section NormalizedCCBounds

variable {n : ℕ}

/-- **A-priori size upper bound for normalized CCs ($n \ge 2$, ``)**:
for $n \ge 2$, positive masses $m$, and any planar normalized central configuration $q$,
$\|q_i\| \le (\mathrm{totalMass}\, m)^{1/3} (n - 1)$ for all $i$. -/
theorem norm_le_of_isNormalizedCC (hn : 2 ≤ n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q : Fin n → EuclideanSpace ℝ (Fin 2)} (hq : IsNormalizedCC m q) (i : Fin n) :
    ‖q i‖ ≤ (totalMass m) ^ ((1 : ℝ) / 3) * (n - 1 : ℝ) := by
  obtain ⟨θ, hθ⟩ := exists_planarRot_eq_planarVec_norm (q i)
  have hrot : IsAnisotropicCC m 1 1 (fun j ↦ planarRot θ (q j)) :=
    (isAnisotropicCC_one_one_iff hm).mpr ((isNormalizedCC_planarRot_iff θ).mpr hq)
  have hx := abs_x_le_of_isAnisotropicCC hn hm zero_lt_one hrot i
  have hi0 : |(planarRot θ (q i)) 0| = ‖q i‖ := by
    rw [hθ, planarVec_apply_zero, abs_of_nonneg (norm_nonneg (q i))]
  rw [hi0, div_one] at hx
  linarith

/-- **A-priori size upper bound for normalized CCs ($n \ge 4$, ``)**:
for $n \ge 4$, positive masses $m$, and any planar normalized central configuration $q$,
$\|q_i\| \le (\mathrm{totalMass}\, m)^{1/3} (2^{1/3} + 2^{-2/3}) (n - 2)^{2/3}$ for all $i$. -/
theorem norm_le_four_of_isNormalizedCC (hn : 4 ≤ n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q : Fin n → EuclideanSpace ℝ (Fin 2)} (hq : IsNormalizedCC m q) (i : Fin n) :
    ‖q i‖ ≤
      (totalMass m) ^ ((1 : ℝ) / 3) *
        ((2 : ℝ) ^ ((1 : ℝ) / 3) + (2 : ℝ) ^ (-(2 : ℝ) / 3)) * (n - 2 : ℝ) ^ ((2 : ℝ) / 3) := by
  obtain ⟨θ, hθ⟩ := exists_planarRot_eq_planarVec_norm (q i)
  have hrot : IsAnisotropicCC m 1 1 (fun j ↦ planarRot θ (q j)) :=
    (isAnisotropicCC_one_one_iff hm).mpr ((isNormalizedCC_planarRot_iff θ).mpr hq)
  have hx := abs_x_le_four_of_isAnisotropicCC hn hm zero_lt_one hrot i
  have hi0 : |(planarRot θ (q i)) 0| = ‖q i‖ := by
    rw [hθ, planarVec_apply_zero, abs_of_nonneg (norm_nonneg (q i))]
  rw [hi0, div_one] at hx
  linarith

/-- Two-body boundary equality for `` (``): the equal-mass
normalized central configuration `twoBodyPrimaryConfig` ($m = (1/2, 1/2)$,
$q = ((-1/2, 0), (1/2, 0))$) satisfies $\|q_l\| \le 1/2$ for all $l$, yet
$m_0 m_1 / (M (1/2)^2) = 1 = \|q_0 - q_1\|$, so the strict inequality fails at $n = 2$. -/
theorem not_strict_dist_lower_bound_twoBodyPrimaryConfig :
    IsNormalizedCC twoBodyEqualMass twoBodyPrimaryConfig ∧
      (∀ l : Fin 2, ‖twoBodyPrimaryConfig l‖ ≤ (1 / 2 : ℝ)) ∧
      ¬ (twoBodyEqualMass 0 * twoBodyEqualMass 1 /
          (totalMass twoBodyEqualMass * (1 / 2 : ℝ) ^ 2) <
          ‖twoBodyPrimaryConfig 0 - twoBodyPrimaryConfig 1‖) := by
  refine ⟨isNormalizedCC_twoBodyPrimaryConfig, fun l ↦ ?_, ?_⟩
  · fin_cases l
    · change ‖twoBodyPrimaryConfig 0‖ ≤ 1 / 2
      rw [twoBodyPrimaryConfig_zero, norm_planarVec]
      norm_num
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    · change ‖twoBodyPrimaryConfig 1‖ ≤ 1 / 2
      rw [twoBodyPrimaryConfig_one, norm_planarVec]
      norm_num
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
  · have hdist : ‖twoBodyPrimaryConfig 0 - twoBodyPrimaryConfig 1‖ = 1 := by
      rw [twoBodyPrimaryConfig_zero, twoBodyPrimaryConfig_one, planarVec_sub, norm_planarVec]
      norm_num
    rw [totalMass_twoBodyEqualMass, twoBodyEqualMass_apply, twoBodyEqualMass_apply, hdist]
    norm_num

private lemma isNormalizedCC_inv_totalMass_smul {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q : Fin n → EuclideanSpace ℝ (Fin 2)} (hq : IsNormalizedCC m q) :
    IsAnisotropicCC ((totalMass m)⁻¹ • m) 1 1 ((totalMass m) ^ (-(1 : ℝ) / 3) • q) := by
  by_cases hn : 0 < n
  · have hM : 0 < totalMass m := totalMass_pos hn hm
    have hr : 0 < (totalMass m) ^ (-(1 : ℝ) / 3) := Real.rpow_pos_of_pos hM _
    have hcube : ((totalMass m) ^ (-(1 : ℝ) / 3)) ^ 3 = (totalMass m)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM.le]
      norm_num
      exact Real.rpow_neg_one (totalMass m)
    rw [isAnisotropicCC_smul_pos_iff hr, isAnisotropicCC_smul_mass_iff (inv_ne_zero hM.ne'),
      inv_inv, hcube]
    have h1 : totalMass m * ((totalMass m)⁻¹ * 1) = 1 := by field_simp [hM.ne']
    rw [h1]
    exact (isAnisotropicCC_one_one_iff hm).mpr hq
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    rw [isAnisotropicCC_iff]
    exact ⟨isCollisionFree_iff.mpr fun a ↦ Fin.elim0 a, fun i ↦ Fin.elim0 i⟩

/-- **Sharp non-strict distance lower bound for normalized CCs (all $n$)**: for positive masses $m$,
any planar normalized central configuration $q$ satisfying $\|q_l\| \le R$ for all $l$ obeys
$m_i m_j / (\mathrm{totalMass}\, m \cdot R^2) \le \|q_i - q_j\|$ for all $i \ne j$. -/
theorem dist_ge_of_isNormalizedCC {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q : Fin n → EuclideanSpace ℝ (Fin 2)} (hq : IsNormalizedCC m q) {R : ℝ}
    (hR : ∀ l : Fin n, ‖q l‖ ≤ R) {i j : Fin n} (hij : i ≠ j) :
    m i * m j / (totalMass m * R ^ 2) ≤ ‖q i - q j‖ := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hM : 0 < totalMass m := totalMass_pos hn hm
  set c : ℝ := (totalMass m) ^ (-(1 : ℝ) / 3)
  have hc : 0 < c := Real.rpow_pos_of_pos hM _
  have hM_scaled : totalMass ((totalMass m)⁻¹ • m) = 1 := by
    rw [totalMass_smul, inv_mul_cancel₀ hM.ne']
  have hm_scaled : ∀ l, 0 < ((totalMass m)⁻¹ • m) l := fun l ↦ mul_pos (inv_pos.mpr hM) (hm l)
  have hq_scaled : IsAnisotropicCC ((totalMass m)⁻¹ • m) 1 1 (c • q) :=
    isNormalizedCC_inv_totalMass_smul hm hq
  have hR_scaled : ∀ l : Fin n, ‖(c • q) l‖ ≤ c * R := fun l ↦ by
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc.le]
    exact mul_le_mul_of_nonneg_left (hR l) hc.le
  have hbound := dist_ge_of_isAnisotropicCC hM_scaled hm_scaled zero_lt_one zero_lt_one hq_scaled
    hR_scaled hij
  have hnorm_sc : ‖(c • q) i - (c • q) j‖ = c * ‖q i - q j‖ := by
    rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le]
  rw [hnorm_sc, max_self, one_mul] at hbound
  have hc3 : c ^ 3 = (totalMass m)⁻¹ := by
    dsimp only [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM.le]
    norm_num
    exact Real.rpow_neg_one (totalMass m)
  have hR_pos : 0 < R := by
    by_contra hle
    push Not at hle
    have hq_zero : ∀ l : Fin n, q l = 0 := fun l ↦ norm_le_zero_iff.mp ((hR l).trans hle)
    exact hq.isCollisionFree.ne hij (by rw [hq_zero i, hq_zero j])
  have hle_scaled : ((totalMass m)⁻¹ * m i) * ((totalMass m)⁻¹ * m j) / (c * R) ^ 2 ≤
      c * ‖q i - q j‖ := by
    simpa [Pi.smul_apply, smul_eq_mul] using hbound
  have hdiv : m i * m j / (totalMass m * R ^ 2) =
      (((totalMass m)⁻¹ * m i) * ((totalMass m)⁻¹ * m j) / (c * R) ^ 2) / c := by
    calc m i * m j / (totalMass m * R ^ 2)
        = (m i * m j * (totalMass m)⁻¹) / R ^ 2 := by field_simp [hM.ne', hR_pos.ne']
      _ = (m i * m j * c ^ 3) / R ^ 2 := by rw [hc3]
      _ = (((totalMass m)⁻¹ * m i) * ((totalMass m)⁻¹ * m j) / (c * R) ^ 2) / c := by
          field_simp [hM.ne', hR_pos.ne', hc.ne']
          rw [show c ^ 6 = (c ^ 3) ^ 2 by ring, hc3]
          field_simp [hM.ne']
  rw [hdiv, div_le_iff₀ hc, mul_comm ‖q i - q j‖ c]
  exact hle_scaled

/-- **Sharp strict distance lower bound for normalized CCs ($n \ge 3$, ``)**:
for $n \ge 3$, positive masses $m$, any planar normalized central configuration $q$ satisfying
$\|q_l\| \le R$ for all $l$, and any $i \ne j$,
$m_i m_j / (\mathrm{totalMass}\, m \cdot R^2) < \|q_i - q_j\|$. -/
theorem dist_gt_of_isNormalizedCC (hn : 3 ≤ n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q : Fin n → EuclideanSpace ℝ (Fin 2)} (hq : IsNormalizedCC m q) {R : ℝ}
    (hR : ∀ l : Fin n, ‖q l‖ ≤ R) {i j : Fin n} (hij : i ≠ j) :
    m i * m j / (totalMass m * R ^ 2) < ‖q i - q j‖ := by
  have hM : 0 < totalMass m := totalMass_pos (by omega) hm
  have hR_pos : 0 < R := by
    by_contra hle
    push Not at hle
    have hq_zero : ∀ l : Fin n, q l = 0 := fun l ↦ norm_le_zero_iff.mp ((hR l).trans hle)
    exact hq.isCollisionFree.ne hij (by rw [hq_zero i, hq_zero j])
  have hdistinct : ∃ k' : Fin n, k' ≠ i ∧ k' ≠ j := by
    have hcard : ({i, j} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    have hlt : ({i, j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨k', _, hk'⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨k', fun h ↦ hk' (by simp [h]), fun h ↦ hk' (by simp [h])⟩
  obtain ⟨k', hk'i, hk'j⟩ := hdistinct
  have hvir : ∑ l : Fin n, m l * ‖q l‖ ^ 2 = newtonianPotential m q := by
    have h := anisotropic_virial_identity ((isAnisotropicCC_one_one_iff hm).mpr hq)
    simpa [one_mul, ← Finset.sum_add_distrib, ← mul_add, ← norm_sq_planarVec_eq_add_sq'] using h
  have hextra_pos : 0 < m i * m k' / ‖q i - q k'‖ :=
    div_pos (mul_pos (hm i) (hm k')) (hq.isCollisionFree.norm_sub_pos hk'i.symm)
  have hpair_lt : m i * m j / ‖q i - q j‖ < newtonianPotential m q := by
    let p₁ : Fin n × Fin n := if i < j then (i, j) else (j, i)
    let p₂ : Fin n × Fin n := if i < k' then (i, k') else (k', i)
    have hp₁ : p₁ ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2) := by
      dsimp only [p₁]
      split_ifs with hlt
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (le_of_not_gt hlt) hij.symm⟩
    have hp₂ : p₂ ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2) := by
      dsimp only [p₂]
      split_ifs with hlt
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (le_of_not_gt hlt) hk'i⟩
    have hp_ne : p₁ ≠ p₂ := by
      dsimp only [p₁, p₂]
      split_ifs with h1 h2
      · intro h; exact hk'j (congr_arg Prod.snd h).symm
      · intro h; exact hk'i (congr_arg Prod.fst h).symm
      · intro h; exact hk'i (congr_arg Prod.snd h).symm
      · intro h; exact hk'j (congr_arg Prod.fst h).symm
    have hsub_le : (m p₁.1 * m p₁.2 / ‖q p₁.1 - q p₁.2‖) +
          (m p₂.1 * m p₂.2 / ‖q p₂.1 - q p₂.2‖) ≤ newtonianPotential m q := by
      rw [newtonianPotential_def]
      exact Finset.add_le_sum (f := fun p : Fin n × Fin n ↦ m p.1 * m p.2 / ‖q p.1 - q p.2‖)
        (fun p _ ↦ div_nonneg (mul_nonneg (hm p.1).le (hm p.2).le) (norm_nonneg _))
        hp₁ hp₂ hp_ne
    have hp₁_val : m p₁.1 * m p₁.2 / ‖q p₁.1 - q p₁.2‖ = m i * m j / ‖q i - q j‖ := by
      dsimp only [p₁]
      split_ifs with hlt
      · rfl
      · rw [mul_comm (m j) (m i), norm_sub_rev (q j) (q i)]
    have hp₂_val : m p₂.1 * m p₂.2 / ‖q p₂.1 - q p₂.2‖ = m i * m k' / ‖q i - q k'‖ := by
      dsimp only [p₂]
      split_ifs with hlt
      · rfl
      · rw [mul_comm (m k') (m i), norm_sub_rev (q k') (q i)]
    rw [hp₁_val, hp₂_val] at hsub_le
    linarith
  have hI_le : ∑ l : Fin n, m l * ‖q l‖ ^ 2 ≤ totalMass m * R ^ 2 := by
    calc ∑ l : Fin n, m l * ‖q l‖ ^ 2
        ≤ ∑ l : Fin n, m l * R ^ 2 := by
          gcongr with l
          · exact (hm l).le
          · exact hR l
      _ = totalMass m * R ^ 2 := by rw [← Finset.sum_mul, totalMass_def]
  have hpot_lt : m i * m j / ‖q i - q j‖ < totalMass m * R ^ 2 := by linarith
  have hdist_pos : 0 < ‖q i - q j‖ := hq.isCollisionFree.norm_sub_pos hij
  have hdenom_pos : 0 < totalMass m * R ^ 2 := mul_pos hM (sq_pos_of_pos hR_pos)
  rw [div_lt_iff₀ hdenom_pos]
  rw [div_lt_iff₀ hdist_pos] at hpot_lt
  linarith

end NormalizedCCBounds

end Papers.arxiv_2109_09110
