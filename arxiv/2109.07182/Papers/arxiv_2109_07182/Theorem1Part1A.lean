module

public import Papers.arxiv_2109_07182.Defs
import Papers.arxiv_2109_07182.Perturbation
import Papers.arxiv_2109_07182.Z2Action
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Theorem 1(1), Part A: Canonical Hyperbolic Polynomial in $\Pi^*_d(\sigma_\bullet)$

This module formalizes Part A of the proof of Theorem 1(1) (`\label{tmbasic}` (1)) of Kostov
(`arXiv:2109.07182`): for every $d \ge 6$, constructing an explicit monic hyperbolic polynomial
$Q^* \in \Pi^*_d(\sigma_\bullet)$ whose positive roots
$0 < \alpha_0 < \alpha_1 < \alpha_2 < \alpha_3$ and negative roots
$-\beta_{d-5} < \dots < -\beta_0 < 0$ satisfy the canonical interlacing
$\alpha_0 < \alpha_1 < \beta_0 < \dots < \beta_{d-5} < \alpha_2 < \alpha_3$
(`\label{eqalphabeta}`), together with a helper `realizes_sigmaBullet_two_of_two_nonreal` for
constructing realizations in $A(\sigma_\bullet, (2, d - 4))$.

## Main declarations

- `realizes_sigmaBullet_two_of_two_nonreal`: realization criterion in
  $A(\sigma_\bullet, (2, d - 4))$ from two non-real complex roots and explicit real roots.
- `exists_hyperbolic_sigmaBullet_canonical`: Part A construction of
  $Q^* \in \Pi^*_d(\sigma_\bullet)$ satisfying `\label{eqalphabeta}`.
- `realizes_sigmaBullet_two_of_two_nonreal` helper documentation ends here.

## Source correspondence

- `disconnect.tex` (`arXiv:2109.07182`, CC0 1.0):
  Section 3, Part A (`\label{secprtmbasic}`, lines 499–518, `\label{eqalphabeta}`).
-/

namespace Papers.arxiv_2109_07182

open Polynomial Set

public section

/-- Realization criterion for $A(\sigma_\bullet, (2, d - 4))$ from the coefficient sign pattern
$\sigma_\bullet$, at least two non-real complex roots counted with multiplicity, two distinct
positive roots, and $d - 4$ distinct negative roots. -/
theorem realizes_sigmaBullet_two_of_two_nonreal {d : ℕ} (hd : 6 ≤ d) {a : Fin d → ℝ}
    (hsign : HasSignPattern a (sigmaBullet d (by omega)))
    (hnonreal : 2 ≤ (((polyOf a).map (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦
      z.im ≠ 0).card)
    (γ : Fin 2 → ℝ) (hγ_mono : StrictMono γ) (hγ0 : 0 < γ 0)
    (hroot_γ : ∀ i : Fin 2, (polyOf a).IsRoot (γ i))
    (β : Fin (d - 4) → ℝ) (hβ_mono : StrictMono β) (hβ0 : 0 < β ⟨0, by omega⟩)
    (hroot_β : ∀ j : Fin (d - 4), (polyOf a).IsRoot (-β j)) :
    Realizes a (sigmaBullet d (by omega)) 2 (d - 4) := by
  have hcard : (polyOf a).roots.card ≤ 2 + (d - 4) := by
    have hle := roots_card_le_of_nonreal_ge (polyOf_ne_zero a) (natDegree_polyOf a) (k := d - 2)
      (by omega) (by rw [show d - (d - 2) = 2 by omega]; exact hnonreal)
    omega
  refine realizes_of_bounds hsign hcard (Finset.univ.image γ) ?_ ?_
    (Finset.univ.image fun j ↦ -β j) ?_ ?_
  · rw [Finset.card_image_of_injective _ hγ_mono.injective]; simp
  · intro r hr
    rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
    exact ⟨lt_of_lt_of_le hγ0 (hγ_mono.monotone (Fin.zero_le i)), hroot_γ i⟩
  · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ hβ_mono.injective (neg_injective h))]; simp
  · intro r hr
    rcases Finset.mem_image.mp hr with ⟨j, _, rfl⟩
    exact ⟨neg_lt_zero.mpr (lt_of_lt_of_le hβ0
      (hβ_mono.monotone (show (⟨0, by omega⟩ : Fin (d - 4)) ≤ j from Nat.zero_le _))),
      hroot_β j⟩

private noncomputable def negRootProd (n : ℕ) : ℝ[X] :=
  ∏ j : Fin n, (X + C ((j.val + 1 : ℝ)))

private noncomputable def fourPosFactor (M : ℝ) : ℝ[X] :=
  (X - C (1 / M ^ 2)) * (X - C (1 / M)) * (X - C M) * (X - C (M ^ 2))

private lemma mul_X_sub_C_eq (a b : ℝ) :
    (X - C a) * (X - C b) = X ^ 2 + C (-(a + b)) * X + C (a * b) := by
  apply eq_of_sub_eq_zero
  simp only [map_add, map_neg, map_mul]
  ring

private lemma fourPosFactor_eq (M : ℝ) (hM : M ≠ 0) :
    let f3 := -(M ^ 2 + M + M⁻¹ + M⁻¹ ^ 2)
    let f2 := M ^ 3 + M + 2 + M⁻¹ + M⁻¹ ^ 3
    let f1 := -(M ^ 2 + M + M⁻¹ + M⁻¹ ^ 2)
    fourPosFactor M = X ^ 4 + C f3 * X ^ 3 + C f2 * X ^ 2 + C f1 * X + C 1 := by
  dsimp only [fourPosFactor]
  rw [mul_assoc ((X - C (1 / M ^ 2)) * (X - C (1 / M))), mul_X_sub_C_eq, mul_X_sub_C_eq]
  set s1 := -((1 / M ^ 2) + (1 / M))
  set p1 := (1 / M ^ 2) * (1 / M)
  set s2 := -(M + M ^ 2)
  set p2 := M * M ^ 2
  have hexp : (X ^ 2 + C s1 * X + C p1) * (X ^ 2 + C s2 * X + C p2) =
      X ^ 4 + C (s1 + s2) * X ^ 3 + C (p2 + s1 * s2 + p1) * X ^ 2 +
        C (s1 * p2 + p1 * s2) * X + C (p1 * p2) := by
    simp only [C_add, C_mul]; ring
  have hs : s1 + s2 = -(M ^ 2 + M + M⁻¹ + M⁻¹ ^ 2) := by
    dsimp [s1, s2]; field_simp; ring
  have hm : p2 + s1 * s2 + p1 = M ^ 3 + M + 2 + M⁻¹ + M⁻¹ ^ 3 := by
    dsimp [s1, p1, s2, p2]; field_simp; ring
  have hl : s1 * p2 + p1 * s2 = -(M ^ 2 + M + M⁻¹ + M⁻¹ ^ 2) := by
    dsimp [s1, p1, s2, p2]; field_simp; ring
  have hp : p1 * p2 = 1 := by
    dsimp [p1, p2]; field_simp
  rw [hexp, hs, hm, hl, hp]

private lemma coeff_canonicalPoly_mul (M : ℝ) (hM : M ≠ 0) (B : ℝ[X]) (k : ℕ) :
    let f3 := -(M ^ 2 + M + M⁻¹ + M⁻¹ ^ 2)
    let f2 := M ^ 3 + M + 2 + M⁻¹ + M⁻¹ ^ 3
    let f1 := -(M ^ 2 + M + M⁻¹ + M⁻¹ ^ 2)
    (fourPosFactor M * B).coeff k =
      (if 4 ≤ k then B.coeff (k - 4) else 0) +
        f3 * (if 3 ≤ k then B.coeff (k - 3) else 0) +
        f2 * (if 2 ≤ k then B.coeff (k - 2) else 0) +
        f1 * (if 1 ≤ k then B.coeff (k - 1) else 0) +
        B.coeff k := by
  dsimp only
  rw [fourPosFactor_eq M hM]
  have h1 : (X ^ 4 * B).coeff k = if 4 ≤ k then B.coeff (k - 4) else 0 := coeff_X_pow_mul' B 4 k
  have h2 : (C (-(M ^ 2 + M + M⁻¹ + M⁻¹ ^ 2)) * X ^ 3 * B).coeff k =
      -(M ^ 2 + M + M⁻¹ + M⁻¹ ^ 2) * (if 3 ≤ k then B.coeff (k - 3) else 0) := by
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  have h3 : (C (M ^ 3 + M + 2 + M⁻¹ + M⁻¹ ^ 3) * X ^ 2 * B).coeff k =
      (M ^ 3 + M + 2 + M⁻¹ + M⁻¹ ^ 3) * (if 2 ≤ k then B.coeff (k - 2) else 0) := by
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  have h4 : (C (-(M ^ 2 + M + M⁻¹ + M⁻¹ ^ 2)) * X * B).coeff k =
      -(M ^ 2 + M + M⁻¹ + M⁻¹ ^ 2) * (if 1 ≤ k then B.coeff (k - 1) else 0) := by
    rw [mul_assoc, coeff_C_mul, ← pow_one X, coeff_X_pow_mul']
  have h5 : (C (1 : ℝ) * B).coeff k = B.coeff k := by simp
  simp only [add_mul, coeff_add, h1, h2, h3, h4, h5]

/-- **Part A**: For every $d \ge 6$, there exists a monic polynomial
$Q^* \in \Pi^*_d(\sigma_\bullet)$ whose positive roots
$0 < \alpha_0 < \alpha_1 < \alpha_2 < \alpha_3$ and negative roots
$-\beta_{d-5} < \dots < -\beta_0 < 0$ satisfy
$\alpha_0 < \alpha_1 < \beta_0 < \dots < \beta_{d-5} < \alpha_2 < \alpha_3$
(`\label{eqalphabeta}`). -/
theorem exists_hyperbolic_sigmaBullet_canonical {d : ℕ} (hd : 6 ≤ d) :
    ∃ (aStar : Fin d → ℝ) (α : Fin 4 → ℝ) (β : Fin (d - 4) → ℝ),
      aStar ∈ hyperbolicSetSigmaBullet d (by omega) ∧
      StrictMono α ∧
      StrictMono β ∧
      0 < α 0 ∧
      0 < β ⟨0, by omega⟩ ∧
      α 1 < β ⟨0, by omega⟩ ∧
      β ⟨d - 5, by omega⟩ < α 2 ∧
      (∀ i : Fin 4, (polyOf aStar).IsRoot (α i)) ∧
      (∀ j : Fin (d - 4), (polyOf aStar).IsRoot (-β j)) := by
  let n : ℕ := d - 4
  let β : Fin n → ℝ := fun j ↦ (j.val + 1 : ℝ)
  let B : ℝ[X] := negRootProd n
  have hB_mon : B.Monic := prod_X_add_C_monic β
  have hB_deg : B.natDegree = n := prod_X_add_C_natDegree β
  have hB_pos : ∀ k ≤ n, 0 < B.coeff k :=
    prod_X_add_C_coeff_pos (β := β) fun j ↦ by dsimp [β]; positivity
  let S_mid : Finset ℕ := Finset.Icc 2 (d - 2)
  have hS_mid_ne : S_mid.Nonempty := ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  let M_mid : ℝ := S_mid.sup' hS_mid_ne fun k ↦
    4 * (B.coeff (k - 3) + B.coeff (k - 1)) / B.coeff (k - 2)
  let M : ℝ := max (max ((d : ℝ) + 1) (B.coeff 1 / B.coeff 0 + 1))
    (max (B.coeff (n - 1) + 1) (M_mid + 1))
  have hM_gt_d : (d : ℝ) + 1 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM_gt_one : 1 < M := by
    have hd6 : (6 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hM_pos : 0 < M := by linarith
  have hM_ne : M ≠ 0 := hM_pos.ne'
  have hM_gt_c0 : B.coeff 1 / B.coeff 0 < M := by
    have h1 : B.coeff 1 / B.coeff 0 + 1 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
    linarith
  have hM_gt_cn : B.coeff (n - 1) < M := by
    have h1 : B.coeff (n - 1) + 1 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    linarith
  have hM_gt_mid : ∀ k ∈ S_mid,
      4 * (B.coeff (k - 3) + B.coeff (k - 1)) / B.coeff (k - 2) < M := by
    intro k hk
    have h1 : M_mid + 1 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 := Finset.le_sup'
      (fun k ↦ 4 * (B.coeff (k - 3) + B.coeff (k - 1)) / B.coeff (k - 2)) hk
    linarith
  let Q : ℝ[X] := fourPosFactor M * B
  have h4_mon : (fourPosFactor M).Monic :=
    (((monic_X_sub_C _).mul (monic_X_sub_C _)).mul (monic_X_sub_C _)).mul (monic_X_sub_C _)
  have h4_deg : (fourPosFactor M).natDegree = 4 := by
    dsimp [fourPosFactor]
    have hm1 := (monic_X_sub_C (1 / M ^ 2)).ne_zero
    have hm2 := (monic_X_sub_C (1 / M)).ne_zero
    have hm3 := (monic_X_sub_C M).ne_zero
    have hm4 := (monic_X_sub_C (M ^ 2)).ne_zero
    rw [Polynomial.natDegree_mul (mul_ne_zero (mul_ne_zero hm1 hm2) hm3) hm4,
      Polynomial.natDegree_mul (mul_ne_zero hm1 hm2) hm3,
      Polynomial.natDegree_mul hm1 hm2,
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C,
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  have hQ_mon : Q.Monic := h4_mon.mul hB_mon
  have hQ_deg : Q.natDegree = d := by
    rw [Polynomial.natDegree_mul h4_mon.ne_zero hB_mon.ne_zero, h4_deg, hB_deg]; omega
  have hQ_sign : HasSignPattern (coeffsOf d Q) (sigmaBullet d (by omega)) := by
    rw [hasSignPattern_iff]; intro j
    rw [coeffsOf_apply, coeff_canonicalPoly_mul M hM_ne B j.val]
    have hinv_le1 : M⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM_gt_one.le
    have hinv2_le1 : M⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hM_pos.le) hinv_le1
    have hsum_bound : M ^ 2 + M + M⁻¹ + M⁻¹ ^ 2 ≤ 4 * M ^ 2 := by
      have hM_le_M2 : M ≤ M ^ 2 := le_self_pow₀ hM_gt_one.le (by omega)
      have h1_le_M2 : (1 : ℝ) ≤ M ^ 2 := one_le_pow₀ hM_gt_one.le
      linarith
    rcases eq_or_ne j.val 0 with hj0 | hj0
    · simp only [hj0, not_le_of_gt (by omega : 0 < 4), not_le_of_gt (by omega : 0 < 3),
        not_le_of_gt (by omega : 0 < 2), not_le_of_gt (by omega : 0 < 1), ↓reduceIte, mul_zero,
        zero_add]
      have hsig : (sigmaBullet d (by omega)).signs j.castSucc = true := by
        have : j.castSucc = 0 := Fin.ext hj0
        rw [this]
        exact sigmaBullet_signs_zero d (by omega)
      rw [hsig]; have hc0 : 0 < B.coeff 0 := hB_pos 0 (Nat.zero_le _)
      exact ⟨hc0.ne', decide_eq_true hc0⟩
    · rcases eq_or_ne j.val 1 with hj1 | hj1
      · simp only [hj1, not_le_of_gt (by omega : 1 < 4), not_le_of_gt (by omega : 1 < 3),
          not_le_of_gt (by omega : 1 < 2), le_rfl, ↓reduceIte, mul_zero, zero_add, Nat.sub_self]
        have hsig : (sigmaBullet d (by omega)).signs j.castSucc = false := by
          have : j.castSucc = ⟨1, by omega⟩ := Fin.ext hj1
          rw [this]
          exact sigmaBullet_signs_one d (by omega)
        rw [hsig]; have hc0 : 0 < B.coeff 0 := hB_pos 0 (Nat.zero_le _)
        have hM2_gt : B.coeff 1 / B.coeff 0 < M ^ 2 :=
          lt_of_lt_of_le hM_gt_c0 (le_self_pow₀ hM_gt_one.le (by omega))
        have hmul_gt : B.coeff 1 < M ^ 2 * B.coeff 0 := (div_lt_iff₀ hc0).mp hM2_gt
        have hpos_rest : 0 < M + M⁻¹ + M⁻¹ ^ 2 := by positivity
        have hneg : -(M ^ 2 + M + M⁻¹ + M⁻¹ ^ 2) * B.coeff 0 + B.coeff 1 < 0 := by nlinarith
        exact ⟨hneg.ne, decide_eq_false (not_lt.mpr hneg.le)⟩
      · rcases eq_or_ne j.val (d - 1) with hjd | hjd
        · simp only [hjd, show 4 ≤ d - 1 by omega, show 3 ≤ d - 1 by omega,
            show 2 ≤ d - 1 by omega, show 1 ≤ d - 1 by omega, ↓reduceIte]
          have hsig : (sigmaBullet d (by omega)).signs j.castSucc = false := by
            have : j.castSucc = ⟨d - 1, by omega⟩ := Fin.ext hjd
            rw [this]
            exact sigmaBullet_signs_pred d (by omega)
          rw [hsig]
          have hsub4 : d - 1 - 4 = n - 1 := by omega
          have hsub3 : d - 1 - 3 = n := by omega
          rw [hsub4, hsub3,
            coeff_eq_zero_of_natDegree_lt (by omega : B.natDegree < d - 1 - 2),
            coeff_eq_zero_of_natDegree_lt (by omega : B.natDegree < d - 1 - 1),
            coeff_eq_zero_of_natDegree_lt (by omega : B.natDegree < d - 1)]
          have hBn : B.coeff n = 1 := by rw [← hB_deg, ← leadingCoeff, hB_mon.leadingCoeff]
          rw [hBn]
          have hM2_gt : B.coeff (n - 1) < M ^ 2 :=
            lt_of_lt_of_le hM_gt_cn (le_self_pow₀ hM_gt_one.le (by omega))
          have hpos_rest : 0 < M + M⁻¹ + M⁻¹ ^ 2 := by positivity
          have hneg : B.coeff (n - 1) + -(M ^ 2 + M + M⁻¹ + M⁻¹ ^ 2) * 1 +
              (M ^ 3 + M + 2 + M⁻¹ + M⁻¹ ^ 3) * 0 +
              -(M ^ 2 + M + M⁻¹ + M⁻¹ ^ 2) * 0 + 0 < 0 := by linarith
          exact ⟨hneg.ne, decide_eq_false (not_lt.mpr hneg.le)⟩
        · have hj_mid : j.val ∈ S_mid := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hsig : (sigmaBullet d (by omega)).signs j.castSucc = true :=
            sigmaBullet_signs_mid d (by omega) (by omega) (by omega)
          rw [hsig]; have hc_mid : 0 < B.coeff (j.val - 2) := hB_pos (j.val - 2) (by omega)
          simp only [show 2 ≤ j.val by omega, show 1 ≤ j.val by omega, ↓reduceIte]
          have ht4 : 0 ≤ if 4 ≤ j.val then B.coeff (j.val - 4) else 0 := by
            split_ifs with h4
            · exact (hB_pos (j.val - 4) (by omega)).le
            · exact le_rfl
          have ht3 : (if 3 ≤ j.val then B.coeff (j.val - 3) else 0) ≤ B.coeff (j.val - 3) := by
            split_ifs with h3
            · exact le_rfl
            · have hj2 : j.val = 2 := by omega
              rw [hj2]
              simp [(hB_pos 0 (Nat.zero_le _)).le]
          have ht1 : 0 ≤ B.coeff (j.val - 1) := by
            by_cases h1n : j.val - 1 ≤ n
            · exact (hB_pos (j.val - 1) h1n).le
            · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
          have ht0 : 0 ≤ B.coeff j.val := by
            by_cases h0n : j.val ≤ n
            · exact (hB_pos j.val h0n).le
            · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
          have hmul_bound : 4 * (B.coeff (j.val - 3) + B.coeff (j.val - 1)) <
              M * B.coeff (j.val - 2) := (div_lt_iff₀ hc_mid).mp (hM_gt_mid j.val hj_mid)
          have hM2_mul : M ^ 2 * (4 * (B.coeff (j.val - 3) + B.coeff (j.val - 1))) <
              M ^ 2 * (M * B.coeff (j.val - 2)) :=
            mul_lt_mul_of_pos_left hmul_bound (sq_pos_of_pos hM_pos)
          have hf2_ge : M ^ 3 ≤ M ^ 3 + M + 2 + M⁻¹ + M⁻¹ ^ 3 := by
            have : 0 < M + 2 + M⁻¹ + M⁻¹ ^ 3 := by positivity
            linarith
          have ht3_nonneg : 0 ≤ if 3 ≤ j.val then B.coeff (j.val - 3) else 0 := by
            split_ifs with h3
            · exact (hB_pos (j.val - 3) (by omega)).le
            · exact le_rfl
          have hneg3 : -(4 * M ^ 2) * B.coeff (j.val - 3) ≤
              -(M ^ 2 + M + M⁻¹ + M⁻¹ ^ 2) *
                (if 3 ≤ j.val then B.coeff (j.val - 3) else 0) := by nlinarith
          have hneg1 : -(4 * M ^ 2) * B.coeff (j.val - 1) ≤
              -(M ^ 2 + M + M⁻¹ + M⁻¹ ^ 2) * B.coeff (j.val - 1) := by nlinarith
          have hpos2 : M ^ 3 * B.coeff (j.val - 2) ≤
              (M ^ 3 + M + 2 + M⁻¹ + M⁻¹ ^ 3) * B.coeff (j.val - 2) := by nlinarith
          have htot_pos : 0 < (if 4 ≤ j.val then B.coeff (j.val - 4) else 0) +
              -(M ^ 2 + M + M⁻¹ + M⁻¹ ^ 2) * (if 3 ≤ j.val then B.coeff (j.val - 3) else 0) +
              (M ^ 3 + M + 2 + M⁻¹ + M⁻¹ ^ 3) * B.coeff (j.val - 2) +
              -(M ^ 2 + M + M⁻¹ + M⁻¹ ^ 2) * B.coeff (j.val - 1) +
              B.coeff j.val := by
            linarith [show M ^ 2 * (M * B.coeff (j.val - 2)) =
              M ^ 3 * B.coeff (j.val - 2) by ring]
          exact ⟨htot_pos.ne', decide_eq_true htot_pos⟩
  let α : Fin 4 → ℝ := ![1 / M ^ 2, 1 / M, M, M ^ 2]
  have hα0_pos : 0 < α 0 := by dsimp [α]; positivity
  have hα01 : α 0 < α 1 := by
    dsimp [α]; rw [div_lt_div_iff₀ (sq_pos_of_pos hM_pos) hM_pos]; nlinarith
  have hα1_lt_1 : α 1 < 1 := by dsimp [α]; rw [div_lt_one hM_pos]; exact hM_gt_one
  have hα23 : α 2 < α 3 := by dsimp [α]; nlinarith
  have hα12 : α 1 < α 2 := lt_trans hα1_lt_1 (by dsimp [α]; exact hM_gt_one)
  have hα_mono : StrictMono α := fun i j hij ↦ by
    match i, j with
    | 0, 1 => exact hα01
    | 0, 2 => exact hα01.trans hα12
    | 0, 3 => exact (hα01.trans hα12).trans hα23
    | 1, 2 => exact hα12
    | 1, 3 => exact hα12.trans hα23
    | 2, 3 => exact hα23
    | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
      exact absurd hij (by decide)
  have hβ_mono : StrictMono β := fun i j hij ↦ by
    dsimp [β]; exact_mod_cast Nat.add_lt_add_right hij 1
  have hβ0 : β ⟨0, by omega⟩ = 1 := by simp [β]
  have hβ_last : β ⟨d - 5, by omega⟩ = (d - 4 : ℝ) := by
    dsimp [β]
    have hnat : (d - 5) + 1 = d - 4 := by omega
    have hcast : (((d - 5) + 1 : ℕ) : ℝ) = ((d - 4 : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 4 ≤ d)] at hcast
    simpa using hcast
  have hβ_lt_α2 : β ⟨d - 5, by omega⟩ < α 2 := by rw [hβ_last]; dsimp [α]; linarith
  have hQ_eq : polyOf (coeffsOf d Q) = Q := polyOf_coeffsOf hQ_mon hQ_deg
  have hQ_root_α : ∀ i : Fin 4, Q.IsRoot (α i) := fun i ↦ by
    rw [Polynomial.IsRoot.def]; dsimp [Q, fourPosFactor]; fin_cases i <;> simp [α]
  have hQ_root_β : ∀ j : Fin n, Q.IsRoot (-β j) := fun j ↦ by
    rw [Polynomial.IsRoot.def]; dsimp [Q, B, negRootProd]; rw [eval_mul, eval_prod]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [β]), mul_zero]
  have hcard_le : (polyOf (coeffsOf d Q)).roots.card ≤ 4 + n := by
    rw [hQ_eq]; calc Q.roots.card ≤ Q.natDegree := Polynomial.card_roots' Q
      _ = d := hQ_deg
      _ = 4 + n := by omega
  have hreal : Realizes (coeffsOf d Q) (sigmaBullet d (by omega)) 4 n := by
    refine realizes_of_bounds hQ_sign hcard_le (Finset.univ.image α) ?_ ?_
      (Finset.univ.image fun j ↦ -β j) ?_ ?_
    · rw [Finset.card_image_of_injective _ hα_mono.injective]; simp
    · intro r hr; rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
      refine ⟨lt_of_lt_of_le hα0_pos (hα_mono.monotone (Fin.zero_le i)), ?_⟩
      rw [hQ_eq]; exact hQ_root_α i
    · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ hβ_mono.injective (neg_injective h))]
      simp
    · intro r hr; rcases Finset.mem_image.mp hr with ⟨j, _, rfl⟩
      have h0_lt : (0 : ℝ) < β ⟨0, by omega⟩ := by rw [hβ0]; exact zero_lt_one
      refine ⟨neg_lt_zero.mpr (lt_of_lt_of_le h0_lt
        (hβ_mono.monotone (show (⟨0, by omega⟩ : Fin n) ≤ j from Nat.zero_le _))), ?_⟩
      rw [hQ_eq]; exact hQ_root_β j
  refine ⟨coeffsOf d Q, α, β, (mem_hyperbolicSetSigmaBullet_iff d (by omega) _).mpr hreal,
    hα_mono, hβ_mono, hα0_pos, by rw [hβ0]; exact zero_lt_one,
    by rw [hβ0]; exact hα1_lt_1, hβ_lt_α2, ?_, ?_⟩
  · intro i; rw [hQ_eq]; exact hQ_root_α i
  · intro j; rw [hQ_eq]; exact hQ_root_β j

end

end Papers.arxiv_2109_07182
