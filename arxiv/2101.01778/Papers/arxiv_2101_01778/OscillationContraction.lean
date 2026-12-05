module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sung Chan Choi, "Spatial Parrondo games and
   an interacting particle system", arXiv:2101.01778, https://arxiv.org/abs/2101.01778. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2101_01778.Defs
public import «Papers».arxiv_2101_01778.ErgodicityConstants
public import «Papers».arxiv_2101_01778.FellerSemigroup
public import «Papers».arxiv_2101_01778.OscillationSeminorm
public import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Finite-Circle Bond Identity and Resolvent Oscillation Contraction

This module establishes the finite-circle spin-flip plus exclusion decomposition of
$\Omega^N_{A'}$ (`discGenAPrime_eq_flip_add_swap`) and proves Liggett's key resolvent
oscillation contraction inequality (`totalOsc_smul_resolvent_discCPrimeSemigroup_le`) under
`ergodicityCondition p γ`.

## Main declarations

- `Papers.arxiv_2101_01778.rateAPrimeFin`,
  `Papers.arxiv_2101_01778.rateAPrimeFin_add_flipAt`,
  `Papers.arxiv_2101_01778.rateBFin_add_flipAt`: finite-circle spin-flip rates and unit
  complementary identities $c'_N(x,\eta) + c'_N(x,\eta_x) = 1$, $c_N(x,\eta) + c_N(x,\eta_x) = 1$.
- `Papers.arxiv_2101_01778.transferFin_bond_identity`,
  `Papers.arxiv_2101_01778.discGenAPrime_eq_flip_add_swap`: finite-circle bond decomposition
  of $\Omega^N_{A'}$.
- `Papers.arxiv_2101_01778.totalOsc_smul_resolvent_discCPrimeSemigroup_le`: contraction of
  `totalOsc n` by $\mu / (\mu + (\varepsilon - M))$ under normalized resolvents of
  `discCPrimeSemigroup p γ n`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2101.01778`), Section 2
(``, ``, lines 173–256), finite-circle resolvent analogue of
Liggett's Theorem I.4.1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_01778

open MeasureTheory ProbabilityTheory

noncomputable section

/-! ### Finite-circle bond identity and resolvent oscillation contraction -/

section FiniteCircleResolvent

/-- Circular game-$A'$ single-site flip rate
$c'_N(x, \eta) := \frac{1}{2}[\mathbf{1}_{\{\eta(x) = \eta(x+1)\}} +
\mathbf{1}_{\{\eta(x) = \eta(x-1)\}}]$ on $\Sigma_N$. -/
def rateAPrimeFin (N : ℕ) (x : PlayerSite N) (η : PlayerSite N → Bool) : ℝ :=
  ((if η x = η (circSucc N x) then (1 : ℝ) else 0) +
   (if η x = η (circPred N x) then 1 else 0)) / 2

/-- Evaluation of `rateAPrimeFin`. -/
@[simp, grind =]
theorem rateAPrimeFin_apply (N : ℕ) (x : PlayerSite N) (η : PlayerSite N → Bool) :
    rateAPrimeFin N x η =
      ((if η x = η (circSucc N x) then (1 : ℝ) else 0) +
       (if η x = η (circPred N x) then 1 else 0)) / 2 := by
  simp [rateAPrimeFin]

/-- `rateAPrimeFin` takes values in `[0, 1]`. -/
theorem rateAPrimeFin_mem_Icc (N : ℕ) (x : PlayerSite N) (η : PlayerSite N → Bool) :
    rateAPrimeFin N x η ∈ Set.Icc (0 : ℝ) 1 := by
  rw [rateAPrimeFin_apply, Set.mem_Icc]
  constructor <;> split_ifs <;> norm_num

/-- Complementary flip-rate sum for circular game $A'$ ($3 \le N$):
$c'_N(x, \eta) + c'_N(x, \eta_x) = 1$. -/
theorem rateAPrimeFin_add_flipAt {N : ℕ} (hN : 3 ≤ N) (x : PlayerSite N)
    (η : PlayerSite N → Bool) :
    rateAPrimeFin N x η + rateAPrimeFin N x (flipAt x η) = 1 := by
  have h1 : circSucc N x ≠ x := circSucc_ne_self hN x
  have h2 : circPred N x ≠ x := circPred_ne_self hN x
  simp only [rateAPrimeFin_apply, flipAt_self, flipAt_of_ne η h1, flipAt_of_ne η h2]
  cases η x <;> cases η (circSucc N x) <;> cases η (circPred N x) <;> norm_num

/-- Complementary flip-rate sum for circular game $B$ ($3 \le N$):
$c_N(x, \eta) + c_N(x, \eta_x) = 1$. -/
theorem rateBFin_add_flipAt (p : Fin 4 → ℝ) {N : ℕ} (hN : 3 ≤ N) (x : PlayerSite N)
    (η : PlayerSite N → Bool) :
    rateBFin p N x η + rateBFin p N x (flipAt x η) = 1 := by
  have h1 : circPred N x ≠ x := circPred_ne_self hN x
  have h2 : circSucc N x ≠ x := circSucc_ne_self hN x
  have hm : neighborCodeFin N x (flipAt x η) = neighborCodeFin N x η := by
    simp only [neighborCodeFin_apply, flipAt_of_ne η h1, flipAt_of_ne η h2]
  simp only [rateBFin_apply, flipAt_self, hm]
  cases η x <;> simp

private def circSuccEquiv (N : ℕ) : PlayerSite N ≃ PlayerSite N where
  toFun := circSucc N
  invFun := circPred N
  left_inv := circPred_circSucc N
  right_inv := circSucc_circPred N

/-- Pointwise nearest-neighbor bond identity on $\Sigma_N$ ($3 \le N$) decomposing directed
transfers across $\{x, \mathrm{succ}(x)\}$ into spin flips and nearest-neighbor exchange. -/
theorem transferFin_bond_identity {N : ℕ} (hN : 3 ≤ N) (x : PlayerSite N)
    (η : PlayerSite N → Bool) (f : (PlayerSite N → Bool) → ℝ) :
    (1 / 2 : ℝ) * (f (transferFin N x true η) - f η) +
      (1 / 2 : ℝ) * (f (transferFin N (circSucc N x) false η) - f η) =
      (if η x = η (circSucc N x) then (1 / 2 : ℝ) else 0) *
        ((f (flipAt x η) - f η) + (f (flipAt (circSucc N x) η) - f η)) +
      (1 / 2 : ℝ) * (f (swapCoord x (circSucc N x) η) - f η) := by
  have hne : x ≠ circSucc N x := (circSucc_ne_self hN x).symm
  cases hx : η x <;> cases hs : η (circSucc N x)
  · have htr1 : transferFin N x true η = flipAt (circSucc N x) η := by
      ext y; simp only [transferFin_true_apply hN, flipAt_apply]
      split_ifs with h1 h2 <;> simp_all
    have htr2 : transferFin N (circSucc N x) false η = flipAt x η := by
      ext y; simp only [transferFin_false_apply, circPred_circSucc, flipAt_apply]
      split_ifs with h1 h2 <;> simp_all
    have hsw : swapCoord x (circSucc N x) η = η := by
      ext y; by_cases hy1 : y = x
      · subst hy1; simp [swapCoord_left, hx, hs]
      · by_cases hy2 : y = circSucc N x
        · subst hy2; simp [swapCoord_right, hx, hs]
        · simp [swapCoord_of_ne η hy1 hy2]
    rw [htr1, htr2, hsw]
    simp only [↓reduceIte, sub_self, mul_zero, add_zero]
    ring
  · have htr1 : transferFin N x true η = η := by
      ext y; simp only [transferFin_true_apply hN]
      split_ifs with h1 h2 <;> simp_all
    have htr2 : transferFin N (circSucc N x) false η = swapCoord x (circSucc N x) η := by
      ext y; simp only [transferFin_false_apply, circPred_circSucc]
      by_cases hy1 : y = x
      · subst hy1; simp [swapCoord_left, hs]
      · by_cases hy2 : y = circSucc N x
        · subst hy2; simp [swapCoord_right, hx, hy1]
        · simp [swapCoord_of_ne η hy1 hy2, hy1, hy2]
    rw [htr1, htr2]
    simp only [Bool.false_eq_true, ↓reduceIte, sub_self, mul_zero, zero_mul, zero_add]
  · have htr1 : transferFin N x true η = swapCoord x (circSucc N x) η := by
      ext y; simp only [transferFin_true_apply hN]
      by_cases hy1 : y = x
      · subst hy1; simp [swapCoord_left, hs]
      · by_cases hy2 : y = circSucc N x
        · subst hy2; simp [swapCoord_right, hx, hy1]
        · simp [swapCoord_of_ne η hy1 hy2, hy1, hy2]
    have htr2 : transferFin N (circSucc N x) false η = η := by
      ext y; simp only [transferFin_false_apply, circPred_circSucc]
      split_ifs with h1 h2 <;> simp_all
    rw [htr1, htr2]
    simp only [Bool.true_eq_false, ↓reduceIte, sub_self, mul_zero, add_zero]
    ring
  · have htr1 : transferFin N x true η = flipAt x η := by
      ext y; simp only [transferFin_true_apply hN, flipAt_apply]
      split_ifs with h1 h2 <;> simp_all
    have htr2 : transferFin N (circSucc N x) false η = flipAt (circSucc N x) η := by
      ext y; simp only [transferFin_false_apply, circPred_circSucc, flipAt_apply]
      split_ifs with h1 h2 <;> simp_all
    have hsw : swapCoord x (circSucc N x) η = η := by
      ext y; by_cases hy1 : y = x
      · subst hy1; simp [swapCoord_left, hx, hs]
      · by_cases hy2 : y = circSucc N x
        · subst hy2; simp [swapCoord_right, hx, hs]
        · simp [swapCoord_of_ne η hy1 hy2]
    rw [htr1, htr2, hsw]
    simp only [↓reduceIte, sub_self, mul_zero, add_zero]
    ring

/-- Spin-flip plus exclusion identity for the finite-circle generator $\Omega^N_{A'}$ ($3 \le N$):
$(\Omega^N_{A'} f)(\eta) = \sum_{x \in \Sigma_N} c'_N(x, \eta)[f(\eta_x) - f(\eta)] +
\frac{1}{2} \sum_{x \in \Sigma_N} [f({}_x\eta_{\mathrm{succ}(x)}) - f(\eta)]$. -/
theorem discGenAPrime_eq_flip_add_swap {N : ℕ} (hN : 3 ≤ N)
    (f : (PlayerSite N → Bool) → ℝ) (η : PlayerSite N → Bool) :
    discGenAPrime N f η =
      ∑ x : PlayerSite N, rateAPrimeFin N x η * (f (flipAt x η) - f η) +
        (1 / 2 : ℝ) * ∑ x : PlayerSite N, (f (swapCoord x (circSucc N x) η) - f η) := by
  have hshift1 :
      ∑ x : PlayerSite N, (f (transferFin N x false η) - f η) =
        ∑ x : PlayerSite N, (f (transferFin N (circSucc N x) false η) - f η) :=
    (Fintype.sum_equiv (circSuccEquiv N) _ _ fun _ ↦ rfl).symm
  have hsplit : discGenAPrime N f η =
      ∑ x : PlayerSite N,
        ((1 / 2 : ℝ) * (f (transferFin N x true η) - f η) +
         (1 / 2 : ℝ) * (f (transferFin N (circSucc N x) false η) - f η)) := by
    rw [discGenAPrime_apply]
    calc ∑ x : PlayerSite N,
            ((1 / 2 : ℝ) * f (transferFin N x false η) +
             (1 / 2 : ℝ) * f (transferFin N x true η) - f η)
        = (1 / 2 : ℝ) * ∑ x : PlayerSite N, (f (transferFin N x false η) - f η) +
          (1 / 2 : ℝ) * ∑ x : PlayerSite N, (f (transferFin N x true η) - f η) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
      _ = (1 / 2 : ℝ) * ∑ x : PlayerSite N, (f (transferFin N (circSucc N x) false η) - f η) +
          (1 / 2 : ℝ) * ∑ x : PlayerSite N, (f (transferFin N x true η) - f η) := by rw [hshift1]
      _ = ∑ x : PlayerSite N,
            ((1 / 2 : ℝ) * (f (transferFin N x true η) - f η) +
             (1 / 2 : ℝ) * (f (transferFin N (circSucc N x) false η) - f η)) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hsplit]
  simp_rw [transferFin_bond_identity hN, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  have hshift2 :
      ∑ x : PlayerSite N,
          (if η x = η (circSucc N x) then (1 / 2 : ℝ) else 0) *
            (f (flipAt (circSucc N x) η) - f η) =
        ∑ x : PlayerSite N,
          (if η (circPred N x) = η x then (1 / 2 : ℝ) else 0) * (f (flipAt x η) - f η) := by
    refine Fintype.sum_equiv (circSuccEquiv N) _ _ fun x ↦ ?_
    simp [circSuccEquiv]
  calc ∑ x : PlayerSite N,
          (if η x = η (circSucc N x) then (1 / 2 : ℝ) else 0) *
            ((f (flipAt x η) - f η) + (f (flipAt (circSucc N x) η) - f η))
      = ∑ x : PlayerSite N,
          (if η x = η (circSucc N x) then (1 / 2 : ℝ) else 0) * (f (flipAt x η) - f η) +
        ∑ x : PlayerSite N,
          (if η x = η (circSucc N x) then (1 / 2 : ℝ) else 0) *
            (f (flipAt (circSucc N x) η) - f η) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ x : PlayerSite N, rateAPrimeFin N x η * (f (flipAt x η) - f η) := by
        rw [hshift2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [rateAPrimeFin_apply]
        cases η x <;> cases η (circSucc N x) <;> cases η (circPred N x) <;> simp <;> ring

private def rightOscBound (p : Fin 4 → ℝ) (γ : ℝ) : ℝ :=
  max |γ / 2 + (1 - γ) * (p 0 - p 1)| |γ / 2 + (1 - γ) * (p 2 - p 3)|

private def leftOscBound (p : Fin 4 → ℝ) (γ : ℝ) : ℝ :=
  max |γ / 2 + (1 - γ) * (p 0 - p 2)| |γ / 2 + (1 - γ) * (p 1 - p 3)|

private lemma flipAt_comm {α : Type*} [DecidableEq α] (x y : α) (η : α → Bool) :
    flipAt x (flipAt y η) = flipAt y (flipAt x η) := by
  ext z
  by_cases hxy : x = y
  · subst hxy; rfl
  · by_cases hzx : z = x
    · subst hzx; simp [flipAt_self, flipAt_of_ne _ hxy]
    · by_cases hzy : z = y
      · subst hzy; simp [flipAt_self, flipAt_of_ne _ (Ne.symm hxy)]
      · simp [flipAt_of_ne _ hzx, flipAt_of_ne _ hzy]

private lemma combinedRateFin_nonneg {p : Fin 4 → ℝ} (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (N : ℕ) (x : PlayerSite N)
    (η : PlayerSite N → Bool) :
    0 ≤ γ * rateAPrimeFin N x η + (1 - γ) * rateBFin p N x η := by
  have hA := (rateAPrimeFin_mem_Icc N x η).1
  have hB : 0 ≤ rateBFin p N x η := by
    rw [rateBFin_apply]; have hm := hp (neighborCodeFin N x η); split_ifs <;> linarith [hm.1, hm.2]
  exact add_nonneg (mul_nonneg hγ0 hA) (mul_nonneg (sub_nonneg.mpr hγ1) hB)

private lemma combinedRateFin_flipAt_of_ne (p : Fin 4 → ℝ) (γ : ℝ) {N : ℕ}
    {x u : PlayerSite N} (hux : u ≠ x) (hus : u ≠ circSucc N x) (hup : u ≠ circPred N x)
    (η : PlayerSite N → Bool) :
    γ * rateAPrimeFin N x (flipAt u η) + (1 - γ) * rateBFin p N x (flipAt u η) =
      γ * rateAPrimeFin N x η + (1 - γ) * rateBFin p N x η := by
  simp only [rateAPrimeFin_apply, rateBFin_apply, neighborCodeFin_apply,
    flipAt_of_ne η hux.symm, flipAt_of_ne η hus.symm, flipAt_of_ne η hup.symm]

private lemma abs_combinedRateFin_right_le (p : Fin 4 → ℝ) (γ : ℝ) (bm1 bx bp1 : Bool) :
    |(γ * (((if bx = !bp1 then (1 : ℝ) else 0) + (if bx = bm1 then 1 else 0)) / 2) +
        (1 - γ) * (if bx then 1 - p ⟨2 * (if bm1 then 1 else 0) + (if !bp1 then 1 else 0),
            by split_ifs <;> omega⟩
          else p ⟨2 * (if bm1 then 1 else 0) + (if !bp1 then 1 else 0),
            by split_ifs <;> omega⟩)) -
      (γ * (((if bx = bp1 then (1 : ℝ) else 0) + (if bx = bm1 then 1 else 0)) / 2) +
        (1 - γ) * (if bx then 1 - p ⟨2 * (if bm1 then 1 else 0) + (if bp1 then 1 else 0),
            by split_ifs <;> omega⟩
          else p ⟨2 * (if bm1 then 1 else 0) + (if bp1 then 1 else 0),
            by split_ifs <;> omega⟩))| ≤ rightOscBound p γ := by
  cases bm1 <;> cases bx <;> cases bp1 <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Bool.not_false, Bool.not_true]
  all_goals
    have hfin0 : (⟨2 * 0 + 0, by omega⟩ : Fin 4) = 0 := rfl
    have hfin1 : (⟨2 * 0 + 1, by omega⟩ : Fin 4) = 1 := rfl
    have hfin2 : (⟨2 * 1 + 0, by omega⟩ : Fin 4) = 2 := rfl
    have hfin3 : (⟨2 * 1 + 1, by omega⟩ : Fin 4) = 3 := rfl
    simp only [hfin0, hfin1, hfin2, hfin3, rightOscBound]
    solve
    | refine le_max_of_le_left (le_of_eq (abs_eq_abs.mpr (Or.inl ?_))); ring
    | refine le_max_of_le_left (le_of_eq (abs_eq_abs.mpr (Or.inr ?_))); ring
    | refine le_max_of_le_right (le_of_eq (abs_eq_abs.mpr (Or.inl ?_))); ring
    | refine le_max_of_le_right (le_of_eq (abs_eq_abs.mpr (Or.inr ?_))); ring

private lemma abs_combinedRateFin_sub_flipAt_circSucc (p : Fin 4 → ℝ) (γ : ℝ) {N : ℕ}
    (hN : 3 ≤ N) (x : PlayerSite N) (η : PlayerSite N → Bool) :
    |(γ * rateAPrimeFin N x (flipAt (circSucc N x) η) +
       (1 - γ) * rateBFin p N x (flipAt (circSucc N x) η)) -
      (γ * rateAPrimeFin N x η + (1 - γ) * rateBFin p N x η)| ≤ rightOscBound p γ := by
  have hx : x ≠ circSucc N x := (circSucc_ne_self hN x).symm
  have hp : circPred N x ≠ circSucc N x := circPred_ne_circSucc hN x
  simp only [rateAPrimeFin_apply, rateBFin_apply, neighborCodeFin_apply,
    flipAt_self, flipAt_of_ne η hx, flipAt_of_ne η hp]
  exact abs_combinedRateFin_right_le p γ (η (circPred N x)) (η x) (η (circSucc N x))

private lemma abs_combinedRateFin_left_le (p : Fin 4 → ℝ) (γ : ℝ) (bm1 bx bp1 : Bool) :
    |(γ * (((if bx = bp1 then (1 : ℝ) else 0) + (if bx = !bm1 then 1 else 0)) / 2) +
        (1 - γ) * (if bx then 1 - p ⟨2 * (if !bm1 then 1 else 0) + (if bp1 then 1 else 0),
            by split_ifs <;> omega⟩
          else p ⟨2 * (if !bm1 then 1 else 0) + (if bp1 then 1 else 0),
            by split_ifs <;> omega⟩)) -
      (γ * (((if bx = bp1 then (1 : ℝ) else 0) + (if bx = bm1 then 1 else 0)) / 2) +
        (1 - γ) * (if bx then 1 - p ⟨2 * (if bm1 then 1 else 0) + (if bp1 then 1 else 0),
            by split_ifs <;> omega⟩
          else p ⟨2 * (if bm1 then 1 else 0) + (if bp1 then 1 else 0),
            by split_ifs <;> omega⟩))| ≤ leftOscBound p γ := by
  cases bm1 <;> cases bx <;> cases bp1 <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Bool.not_false, Bool.not_true]
  all_goals
    have hfin0 : (⟨2 * 0 + 0, by omega⟩ : Fin 4) = 0 := rfl
    have hfin1 : (⟨2 * 0 + 1, by omega⟩ : Fin 4) = 1 := rfl
    have hfin2 : (⟨2 * 1 + 0, by omega⟩ : Fin 4) = 2 := rfl
    have hfin3 : (⟨2 * 1 + 1, by omega⟩ : Fin 4) = 3 := rfl
    simp only [hfin0, hfin1, hfin2, hfin3, leftOscBound]
    solve
    | refine le_max_of_le_left (le_of_eq (abs_eq_abs.mpr (Or.inl ?_))); ring
    | refine le_max_of_le_left (le_of_eq (abs_eq_abs.mpr (Or.inr ?_))); ring
    | refine le_max_of_le_right (le_of_eq (abs_eq_abs.mpr (Or.inl ?_))); ring
    | refine le_max_of_le_right (le_of_eq (abs_eq_abs.mpr (Or.inr ?_))); ring

private lemma abs_combinedRateFin_sub_flipAt_circPred (p : Fin 4 → ℝ) (γ : ℝ) {N : ℕ}
    (hN : 3 ≤ N) (x : PlayerSite N) (η : PlayerSite N → Bool) :
    |(γ * rateAPrimeFin N x (flipAt (circPred N x) η) +
       (1 - γ) * rateBFin p N x (flipAt (circPred N x) η)) -
      (γ * rateAPrimeFin N x η + (1 - γ) * rateBFin p N x η)| ≤ leftOscBound p γ := by
  have hx : x ≠ circPred N x := (circPred_ne_self hN x).symm
  have hs : circSucc N x ≠ circPred N x := (circPred_ne_circSucc hN x).symm
  simp only [rateAPrimeFin_apply, rateBFin_apply, neighborCodeFin_apply,
    flipAt_self, flipAt_of_ne η hx, flipAt_of_ne η hs]
  exact abs_combinedRateFin_left_le p γ (η (circPred N x)) (η x) (η (circSucc N x))

private lemma swapCoord_circSucc_flipAt_self {N : ℕ} (hN : 3 ≤ N) (y : PlayerSite N)
    (η : PlayerSite N → Bool) :
    swapCoord y (circSucc N y) (flipAt y η) =
      flipAt (circSucc N y) (swapCoord y (circSucc N y) η) := by
  have hne : circSucc N y ≠ y := circSucc_ne_self hN y
  ext z
  by_cases hz1 : z = y
  · subst hz1; simp [swapCoord_left, flipAt_of_ne _ hne.symm, flipAt_of_ne _ hne]
  · by_cases hz2 : z = circSucc N y
    · subst hz2; simp [swapCoord_right, flipAt_self]
    · simp [swapCoord_of_ne _ hz1 hz2, flipAt_of_ne _ hz1, flipAt_of_ne _ hz2]

private lemma swapCoord_circSucc_flipAt_circPred {N : ℕ} (hN : 3 ≤ N) (y : PlayerSite N)
    (η : PlayerSite N → Bool) :
    swapCoord (circPred N y) (circSucc N (circPred N y)) (flipAt y η) =
      flipAt (circPred N y) (swapCoord (circPred N y) (circSucc N (circPred N y)) η) := by
  rw [circSucc_circPred]
  have hne : circPred N y ≠ y := circPred_ne_self hN y
  ext z
  by_cases hz1 : z = circPred N y
  · subst hz1; simp [swapCoord_left, flipAt_self]
  · by_cases hz2 : z = y
    · subst hz2; simp [swapCoord_right, flipAt_of_ne _ hne.symm, flipAt_of_ne _ hne]
    · simp [swapCoord_of_ne _ hz1 hz2, flipAt_of_ne _ hz1, flipAt_of_ne _ hz2]

private lemma swapCoord_circSucc_flipAt_of_ne {N : ℕ} {x y : PlayerSite N}
    (h1 : x ≠ y) (h2 : x ≠ circPred N y) (η : PlayerSite N → Bool) :
    swapCoord x (circSucc N x) (flipAt y η) = flipAt y (swapCoord x (circSucc N x) η) := by
  have h3 : circSucc N x ≠ y := fun h ↦ h2 (by rw [← h, circPred_circSucc])
  ext z
  by_cases hzx : z = x
  · subst hzx; simp [swapCoord_left, flipAt_of_ne _ h1, flipAt_of_ne _ h3]
  · by_cases hzs : z = circSucc N x
    · subst hzs; simp [swapCoord_right, flipAt_of_ne _ h3, flipAt_of_ne _ h1]
    · by_cases hzy : z = y
      · subst hzy; simp [swapCoord_of_ne _ hzx hzs]
      · simp [swapCoord_of_ne _ hzx hzs, flipAt_of_ne _ hzy]

private lemma discGenCPrime_flipAt_sub_le {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {N : ℕ} (hN : 3 ≤ N) (u : (PlayerSite N → Bool) → ℝ) (y : PlayerSite N)
    {η : PlayerSite N → Bool} (hη : u (flipAt y η) - u η = siteOsc N u y) :
    discGenCPrime p γ N u (flipAt y η) - discGenCPrime p γ N u η ≤
      -siteOsc N u y +
        rightOscBound p γ * siteOsc N u (circPred N y) +
        leftOscBound p γ * siteOsc N u (circSucc N y) +
        (γ / 2) *
          ((siteOsc N u (circSucc N y) - siteOsc N u y) +
           (siteOsc N u (circPred N y) - siteOsc N u y)) := by
  let c : PlayerSite N → (PlayerSite N → Bool) → ℝ := fun x ξ ↦
    γ * rateAPrimeFin N x ξ + (1 - γ) * rateBFin p N x ξ
  have hgen_eq : ∀ ξ, discGenCPrime p γ N u ξ =
      (∑ x : PlayerSite N, c x ξ * (u (flipAt x ξ) - u ξ)) +
        (γ / 2) * ∑ x : PlayerSite N, (u (swapCoord x (circSucc N x) ξ) - u ξ) := fun ξ ↦ by
    rw [discGenCPrime_apply, discGenAPrime_eq_flip_add_swap hN, discGenB_apply]
    have hmul :
        γ * (∑ x, rateAPrimeFin N x ξ * (u (flipAt x ξ) - u ξ) +
          (1 / 2 : ℝ) * ∑ x, (u (swapCoord x (circSucc N x) ξ) - u ξ)) +
        (1 - γ) * ∑ x, rateBFin p N x ξ * (u (flipAt x ξ) - u ξ) =
        ∑ x, c x ξ * (u (flipAt x ξ) - u ξ) +
          (γ / 2) * ∑ x, (u (swapCoord x (circSucc N x) ξ) - u ξ) := by
      simp_rw [c, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    exact hmul
  rw [hgen_eq (flipAt y η), hgen_eq η]
  have hflip_diff :
      ∑ x : PlayerSite N,
          (c x (flipAt y η) * (u (flipAt x (flipAt y η)) - u (flipAt y η)) -
           c x η * (u (flipAt x η) - u η)) ≤
        -siteOsc N u y +
          rightOscBound p γ * siteOsc N u (circPred N y) +
          leftOscBound p γ * siteOsc N u (circSucc N y) := by
    let b : PlayerSite N → ℝ := fun x ↦
      (if x = y then -siteOsc N u y else 0) +
        (if x = circPred N y then rightOscBound p γ * siteOsc N u x else 0) +
        (if x = circSucc N y then leftOscBound p γ * siteOsc N u x else 0)
    have hterm : ∀ x : PlayerSite N,
        c x (flipAt y η) * (u (flipAt x (flipAt y η)) - u (flipAt y η)) -
          c x η * (u (flipAt x η) - u η) ≤ b x := by
      intro x
      by_cases hxy : x = y
      · subst hxy
        have h1 : circPred N x ≠ x := circPred_ne_self hN x
        have h2 : circSucc N x ≠ x := circSucc_ne_self hN x
        have hsum1 : c x (flipAt x η) + c x η = 1 := by
          dsimp only [c]
          linear_combination γ * rateAPrimeFin_add_flipAt hN x η +
            (1 - γ) * rateBFin_add_flipAt p hN x η
        simp only [b, ↓reduceIte, h1.symm, h2.symm, add_zero, flipAt_flipAt]
        have hneg : u η - u (flipAt x η) = -siteOsc N u x := by linarith
        rw [hneg, hη]
        linear_combination -(siteOsc N u x * hsum1)
      · have hid :
            c x (flipAt y η) * (u (flipAt x (flipAt y η)) - u (flipAt y η)) -
              c x η * (u (flipAt x η) - u η) =
            c x (flipAt y η) *
              ((u (flipAt y (flipAt x η)) - u (flipAt x η)) - (u (flipAt y η) - u η)) +
            (c x (flipAt y η) - c x η) * (u (flipAt x η) - u η) := by
          rw [flipAt_comm x y η]; ring
        have hfirst : c x (flipAt y η) *
            ((u (flipAt y (flipAt x η)) - u (flipAt x η)) - (u (flipAt y η) - u η)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (combinedRateFin_nonneg hp hγ0 hγ1 N x (flipAt y η))
            (by linarith [sub_flipAt_le_siteOsc N u y (flipAt x η)])
        have hsecond : (c x (flipAt y η) - c x η) * (u (flipAt x η) - u η) ≤
            |c x (flipAt y η) - c x η| * siteOsc N u x :=
          (le_abs_self _).trans <| by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (abs_sub_flipAt_le_siteOsc N u x η) (abs_nonneg _)
        rw [hid]
        refine (add_le_add hfirst hsecond).trans ?_
        rw [zero_add]
        by_cases hxp : x = circPred N y
        · have hxne : x ≠ circSucc N y := by rw [hxp]; exact circPred_ne_circSucc hN y
          subst hxp
          simp only [b, hxy, ↓reduceIte, hxne, zero_add, add_zero]
          refine mul_le_mul_of_nonneg_right ?_ (siteOsc_nonneg N u (circPred N y))
          simpa only [c, circSucc_circPred] using
            abs_combinedRateFin_sub_flipAt_circSucc p γ hN (circPred N y) η
        · by_cases hxs : x = circSucc N y
          · subst hxs
            simp only [b, hxy, hxp, ↓reduceIte, zero_add]
            refine mul_le_mul_of_nonneg_right ?_ (siteOsc_nonneg N u (circSucc N y))
            simpa only [c, circPred_circSucc] using
              abs_combinedRateFin_sub_flipAt_circPred p γ hN (circSucc N y) η
          · have hy1 : y ≠ x := Ne.symm hxy
            have hy2 : y ≠ circSucc N x := fun h ↦ hxp (by rw [h, circPred_circSucc])
            have hy3 : y ≠ circPred N x := fun h ↦ hxs (by rw [h, circSucc_circPred])
            have hce : c x (flipAt y η) = c x η :=
              combinedRateFin_flipAt_of_ne p γ hy1 hy2 hy3 η
            simp only [b, hxy, hxp, hxs, ↓reduceIte, add_zero, hce, sub_self, abs_zero, zero_mul,
              le_refl]
    calc ∑ x : PlayerSite N,
            (c x (flipAt y η) * (u (flipAt x (flipAt y η)) - u (flipAt y η)) -
             c x η * (u (flipAt x η) - u η))
        ≤ ∑ x : PlayerSite N, b x := Finset.sum_le_sum fun x _ ↦ hterm x
      _ = -siteOsc N u y +
            rightOscBound p γ * siteOsc N u (circPred N y) +
            leftOscBound p γ * siteOsc N u (circSucc N y) := by
          simp [b, Finset.sum_add_distrib]
  have hswap_diff :
      ∑ x : PlayerSite N,
          ((u (swapCoord x (circSucc N x) (flipAt y η)) - u (flipAt y η)) -
           (u (swapCoord x (circSucc N x) η) - u η)) ≤
        (siteOsc N u (circSucc N y) - siteOsc N u y) +
          (siteOsc N u (circPred N y) - siteOsc N u y) := by
    let bs : PlayerSite N → ℝ := fun x ↦
      (if x = y then siteOsc N u (circSucc N y) - siteOsc N u y else 0) +
        (if x = circPred N y then siteOsc N u (circPred N y) - siteOsc N u y else 0)
    have hterm : ∀ x : PlayerSite N,
        (u (swapCoord x (circSucc N x) (flipAt y η)) - u (flipAt y η)) -
          (u (swapCoord x (circSucc N x) η) - u η) ≤ bs x := by
      intro x
      by_cases hxy : x = y
      · subst hxy
        have hne : x ≠ circPred N x := (circPred_ne_self hN x).symm
        simp only [bs, ↓reduceIte, hne, add_zero]
        rw [swapCoord_circSucc_flipAt_self hN x η]
        have hle := sub_flipAt_le_siteOsc N u (circSucc N x) (swapCoord x (circSucc N x) η)
        linarith
      · by_cases hxp : x = circPred N y
        · subst hxp
          simp only [bs, hxy, ↓reduceIte, zero_add]
          rw [swapCoord_circSucc_flipAt_circPred hN y η]
          have hle := sub_flipAt_le_siteOsc N u (circPred N y)
            (swapCoord (circPred N y) (circSucc N (circPred N y)) η)
          linarith
        · simp only [bs, hxy, hxp, ↓reduceIte, add_zero]
          rw [swapCoord_circSucc_flipAt_of_ne hxy hxp η]
          have hle := sub_flipAt_le_siteOsc N u y (swapCoord x (circSucc N x) η)
          linarith
    calc ∑ x : PlayerSite N,
            ((u (swapCoord x (circSucc N x) (flipAt y η)) - u (flipAt y η)) -
             (u (swapCoord x (circSucc N x) η) - u η))
        ≤ ∑ x : PlayerSite N, bs x := Finset.sum_le_sum fun x _ ↦ hterm x
      _ = (siteOsc N u (circSucc N y) - siteOsc N u y) +
            (siteOsc N u (circPred N y) - siteOsc N u y) := by
          simp [bs, Finset.sum_add_distrib]
  have hcomb_eq :
      (∑ x : PlayerSite N, c x (flipAt y η) * (u (flipAt x (flipAt y η)) - u (flipAt y η)) +
        (γ / 2) * ∑ x : PlayerSite N,
          (u (swapCoord x (circSucc N x) (flipAt y η)) - u (flipAt y η))) -
      (∑ x : PlayerSite N, c x η * (u (flipAt x η) - u η) +
        (γ / 2) * ∑ x : PlayerSite N, (u (swapCoord x (circSucc N x) η) - u η)) =
      ∑ x : PlayerSite N,
        (c x (flipAt y η) * (u (flipAt x (flipAt y η)) - u (flipAt y η)) -
         c x η * (u (flipAt x η) - u η)) +
      (γ / 2) * ∑ x : PlayerSite N,
        ((u (swapCoord x (circSucc N x) (flipAt y η)) - u (flipAt y η)) -
         (u (swapCoord x (circSucc N x) η) - u η)) := by
    simp only [Finset.sum_sub_distrib, mul_sub]
    ring
  rw [hcomb_eq]
  exact add_le_add hflip_diff (mul_le_mul_of_nonneg_left hswap_diff (by positivity))

/-- **Key finite-circle resolvent oscillation contraction**: under `ergodicityCondition p γ`,
for every `μ > 0` and $g \in Z_n$, the normalized resolvent $\mu R(\mu, \Omega^{n+3}_{C'}) g$
contracts `totalOsc n` by $\frac{\mu}{\mu + (\varepsilon - M)}$. -/
theorem totalOsc_smul_resolvent_discCPrimeSemigroup_le {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hErg : ergodicityCondition p γ) {μ : ℝ} (hμ : 0 < μ) (n : ℕ) (g : Z_N n) :
    totalOsc n (μ • LinearPMap.resolvent (discCPrimeSemigroup p γ n).generator μ g) ≤
      (μ / (μ + (liggettEps p γ - liggettM p γ))) * totalOsc n g := by
  let Sₙ := discCPrimeSemigroup p γ n
  have hres : μ ∈ LinearPMap.resolventSet Sₙ.generator :=
    Sₙ.mem_resolventSet_generator (hasGrowthBound_discCPrimeSemigroup hp hγ0 hγ1 n) hμ
  let u : Z_N n := LinearPMap.resolvent Sₙ.generator μ g
  have hu_eq : μ • u - discGenCPrime p γ (n + 3) u = g := by
    have h0 := LinearPMap.smul_sub_apply_resolvent hres g
    rwa [discCPrimeSemigroup_generator_apply p γ n ⟨u, LinearPMap.resolvent_mem_domain hres g⟩]
      at h0
  let θ : ℝ := liggettEps p γ - liggettM p γ
  have hθ_pos : 0 < θ := sub_pos.mpr ((liggettM_lt_liggettEps_iff p γ).mpr hErg)
  have hθ_eq : θ = 1 - (rightOscBound p γ + leftOscBound p γ) := by
    dsimp only [θ, rightOscBound, leftOscBound]
    rw [liggettEps_apply, liggettM_apply]
    ring
  have hsite : ∀ y : PlayerSite (n + 3),
      μ * siteOsc (n + 3) u y -
        (-siteOsc (n + 3) u y +
          rightOscBound p γ * siteOsc (n + 3) u (circPred (n + 3) y) +
          leftOscBound p γ * siteOsc (n + 3) u (circSucc (n + 3) y) +
          (γ / 2) *
            ((siteOsc (n + 3) u (circSucc (n + 3) y) - siteOsc (n + 3) u y) +
             (siteOsc (n + 3) u (circPred (n + 3) y) - siteOsc (n + 3) u y))) ≤
        siteOsc (n + 3) g y := by
    intro y
    obtain ⟨η, hη⟩ := exists_flipAt_sub_eq_siteOsc (n + 3) u y
    have hdisc := discGenCPrime_flipAt_sub_le hp hγ0 hγ1 (by omega : 3 ≤ n + 3) u y hη
    have hg_eq : g (flipAt y η) - g η =
        μ * siteOsc (n + 3) u y -
          (discGenCPrime p γ (n + 3) u (flipAt y η) - discGenCPrime p γ (n + 3) u η) := by
      have h1 := congrFun hu_eq (flipAt y η)
      have h2 := congrFun hu_eq η
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
      rw [← hη]
      linarith
    have hgle := sub_flipAt_le_siteOsc (n + 3) g y η
    linarith
  have hsum := Finset.sum_le_sum fun y (_ : y ∈ (Finset.univ : Finset (PlayerSite (n + 3)))) ↦
    hsite y
  have hpred : ∑ y : PlayerSite (n + 3), siteOsc (n + 3) u (circPred (n + 3) y) = totalOsc n u := by
    rw [totalOsc_def]
    exact Fintype.sum_equiv (circSuccEquiv (n + 3)).symm _ _ fun _ ↦ rfl
  have hsucc : ∑ y : PlayerSite (n + 3), siteOsc (n + 3) u (circSucc (n + 3) y) = totalOsc n u := by
    rw [totalOsc_def]
    exact Fintype.sum_equiv (circSuccEquiv (n + 3)) _ _ fun _ ↦ rfl
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← Finset.mul_sum] at hsum
  rw [← totalOsc_def, ← totalOsc_def, hpred, hsucc] at hsum
  have hmain : (μ + θ) * totalOsc n u ≤ totalOsc n g := by
    calc (μ + θ) * totalOsc n u
        = μ * totalOsc n u -
            (-totalOsc n u + rightOscBound p γ * totalOsc n u +
              leftOscBound p γ * totalOsc n u +
              (γ / 2) *
                ((totalOsc n u - totalOsc n u) + (totalOsc n u - totalOsc n u))) := by
          rw [hθ_eq]; ring
      _ ≤ totalOsc n g := hsum
  have hμθ : 0 < μ + θ := add_pos hμ hθ_pos
  rw [totalOsc_smul, abs_of_pos hμ]
  calc μ * totalOsc n u
      ≤ μ * (totalOsc n g / (μ + θ)) :=
        mul_le_mul_of_nonneg_left ((le_div_iff₀ hμθ).mpr (by linarith)) hμ.le
    _ = (μ / (μ + θ)) * totalOsc n g := by ring

end FiniteCircleResolvent

end

end Papers.arxiv_2101_01778
