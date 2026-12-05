module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Hansol Park, Seoyeon Yang,
   "Relaxation dynamics of SIR-flocks with random epidemic states", arXiv:2110.15539 (v1),
   https://arxiv.org/abs/2110.15539. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2110_15539.SwarmalatorWellPosedness

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.Basic

/-!
# Section 2.2: Uniform Maximal-Distance Bounds for the Swarmalator Model

Proves Proposition 2.3 of Ha, Park, and Yang (`arXiv:2110.15539v1`):

- `proposition_2_3_F1`: uniform upper bound `maxDist (X t) ≤ δ̃_∞` unconditionally under `(ℱ1)`
  (`α = 1 ∧ velDiam < gamma1`).
- `proposition_2_3_F2`, `proposition_2_3_F2_of_crit`: uniform upper bound `maxDist (X t) ≤ R` under
  repaired `(ℱ2)` (`1 < α`, `N = 2` or `minDist (X t) ≥ (Mr / ma)^(1/(β - α))`, `diamRate R ≤ 0`).
- `proposition_2_3`: combined statement under `(ℱ1)` or repaired `(ℱ2)`.
-/

public section

namespace Papers.arxiv_2110_15539

open Filter Set Topology
open scoped BigOperators NNReal RealInnerProductSpace

/-- **Proposition 2.3, Framework `(ℱ1)` (`\label{P2.3}`, `\eqref{B-7-1}`)**: when `S.α = 1` and
`S.velDiam < S.gamma1`, any global classical solution `(X, Θ)` has uniformly bounded maximal
distance `maxDist (X t) ≤ δ̃_∞` unconditionally (without requiring `Λ`). -/
theorem proposition_2_3_F1 {N d : ℕ} {S : SwarmalatorCoupling N d} (hα1 : S.α = 1)
    (hvel : S.velDiam < S.gamma1) {X₀ : Fin N → EuclideanSpace ℝ (Fin d)} {Θ₀ : Fin N → ℝ}
    {X : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {Θ : ℝ → Fin N → ℝ}
    (hSol : IsSwarmalatorSolution S X₀ Θ₀ X Θ) :
    ∃ δ_inf > 0, ∀ t ≥ 0, maxDist (X t) ≤ δ_inf := by
  have hX₀ : 0 < minDist X₀ := (minDist_pos_iff S.hN).mpr (hSol.X_zero ▸ hSol.noncollisional le_rfl)
  let δ₁ := swarmMinDistLowerBound S X₀
  have hδ₁ : 0 < δ₁ := swarmMinDistLowerBound_pos S hX₀
  have hmin : ∀ t ≥ 0, δ₁ ≤ minDist (X t) := minDist_ge_of_isSwarmalatorSolution S hX₀ hSol
  have hma_gt : 0 < S.ma - S.velDiam := sub_pos.mpr (hvel.trans_le S.gamma1_le_ma)
  let η : ℝ := (S.ma - S.velDiam) / 2
  have hη : 0 < η := half_pos hma_gt
  let R₀ : ℝ := max δ₁ ((S.Mr / η) ^ (1 / (S.β - 1)))
  have hR₀_pos : 0 < R₀ := hδ₁.trans_le (le_max_left _ _)
  let C_pair : ℝ := S.Mr * δ₁ ^ (2 - S.β) + S.Mr * R₀ ^ (2 - S.β)
  have hC_pair_nn : 0 ≤ C_pair :=
    add_nonneg (mul_nonneg S.Mr_pos.le (Real.rpow_pos_of_pos hδ₁ _).le)
      (mul_nonneg S.Mr_pos.le (Real.rpow_pos_of_pos hR₀_pos _).le)
  let C_tot : ℝ := (N : ℝ) ^ 2 * C_pair / 2
  have hC_tot_nn : 0 ≤ C_tot := div_nonneg (mul_nonneg (sq_nonneg _) hC_pair_nn) zero_le_two
  let E_max : ℝ := max (clusterVar Finset.univ X₀ + 1) ((C_tot / η + 1) ^ 2)
  have hE_max_pos : 0 < E_max := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  let E : ℝ → ℝ := fun t ↦ clusterVar Finset.univ (X t)
  have hE_cont : ContinuousOn E (Ici 0) :=
    (continuous_clusterVar _).comp_continuousOn hSol.continuousOn_X
  have hE_deriv : ∀ t > (0 : ℝ), ∃ dE : ℝ, HasDerivAt E dE t ∧
      dE ≤ -η * Real.sqrt (E t) + C_tot := fun t ht ↦ by
    refine ⟨_, hasDerivAt_clusterVar Finset.univ fun i _ ↦ hSol.hasDerivAt_X ht i, ?_⟩
    let K : Fin N → Fin N → ℝ := fun i j ↦ S.Ψa (Θ t j - Θ t i) * ‖X t j - X t i‖ ^ (-S.α) -
      S.Ψr (Θ t j - Θ t i) * ‖X t j - X t i‖ ^ (-S.β)
    have hK_sym : ∀ i ∈ (Finset.univ : Finset (Fin N)), ∀ j ∈ (Finset.univ : Finset (Fin N)),
        K i j = K j i := fun i _ j _ ↦ by
      dsimp [K]; rw [show Θ t i - Θ t j = -(Θ t j - Θ t i) by ring, S.hΨa_even, S.hΨr_even,
        norm_sub_rev]
    have hsplit : (∑ i : Fin N, ∑ b : Fin N, ⟪X t i - X t b, swarmPosDeriv S (X t) (Θ t) i⟫) =
        (∑ i : Fin N, ∑ b : Fin N, ⟪X t i - X t b, S.w i⟫) + ((1 : ℝ) / N) *
          ∑ i : Fin N, ∑ b : Fin N, ⟪X t i - X t b,
            ∑ j ∈ Finset.univ.erase i, K i j • (X t j - X t i)⟫ := by
      simp_rw [swarmPosDeriv_def, inner_add_right, inner_smul_right, Finset.sum_add_distrib,
        ← Finset.mul_sum]; rfl
    have hw_sym : (∑ i : Fin N, ∑ b : Fin N, ⟪X t i - X t b, S.w i⟫) ≤
        (S.velDiam / 2) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ‖X t i - X t j‖ := by
      have havg : 2 * ∑ i : Fin N, ∑ b : Fin N, ⟪X t i - X t b, S.w i⟫ =
          ∑ i : Fin N, ∑ b : Fin N, ⟪X t i - X t b, S.w i - S.w b⟫ := by
        have hswap : (∑ i : Fin N, ∑ b : Fin N, ⟪X t i - X t b, S.w i⟫) =
            -(∑ i : Fin N, ∑ b : Fin N, ⟪X t i - X t b, S.w b⟫) := by
          rw [Finset.sum_comm, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [← inner_neg_left, neg_sub]
        rw [two_mul]; conv_lhs => rhs; rw [hswap]
        rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun b _ ↦ by rw [inner_sub_right]
      have hle_sum : ∑ i : Fin N, ∑ b : Fin N, ⟪X t i - X t b, S.w i - S.w b⟫ ≤
          S.velDiam * ∑ i : Fin N, ∑ b : Fin N, ‖X t i - X t b‖ := by
        rw [Finset.mul_sum, SwarmalatorCoupling.velDiam_def]
        refine Finset.sum_le_sum fun i _ ↦ ?_; rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun b _ ↦ (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          (norm_le_maxDist S.w i b) (norm_nonneg _)) |>.trans_eq (mul_comm _ _)
      have hdiag : ∑ i : Fin N, ∑ b : Fin N, ‖X t i - X t b‖ =
          ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ‖X t i - X t j‖ :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [← Finset.add_sum_erase Finset.univ _ hi, sub_self, norm_zero, zero_add]
      rw [hdiag] at hle_sum; linarith
    have hint_eq : ((1 : ℝ) / N) * ∑ i : Fin N, ∑ b : Fin N,
        ⟪X t i - X t b, ∑ j ∈ Finset.univ.erase i, K i j • (X t j - X t i)⟫ =
        -(1 / 2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, K i j * ‖X t i - X t j‖ ^ 2 := by
      rw [sum_inner_cluster_symm Finset.univ (X t) K hK_sym, Finset.card_univ, Fintype.card_fin,
        ← mul_assoc]
      congr 1; field_simp [S.N_pos.ne']
    have hpair : ∀ i : Fin N, ∀ j ∈ Finset.univ.erase i,
        (S.velDiam / 2) * ‖X t i - X t j‖ - (1 / 2 : ℝ) * (K i j * ‖X t i - X t j‖ ^ 2) ≤
        -(η / 2) * ‖X t i - X t j‖ + C_pair / 2 := fun i j hj ↦ by
      have hij := (Finset.mem_erase.mp hj).1.symm
      have hr_ge : δ₁ ≤ ‖X t i - X t j‖ := (hmin t ht.le).trans (minDist_le_norm (X t) hij)
      have hr_pos : 0 < ‖X t i - X t j‖ := hδ₁.trans_le hr_ge
      set r := ‖X t i - X t j‖
      have hK_lb : S.ma * r ^ (-1 : ℝ) - S.Mr * r ^ (-S.β) ≤ K i j := by
        dsimp [K]; rw [norm_sub_rev (X t j) (X t i), hα1]
        have h1 := mul_le_mul_of_nonneg_right (S.hΨa_mem (Θ t j - Θ t i)).1
          (Real.rpow_pos_of_pos hr_pos (-1 : ℝ)).le
        have h2 := mul_le_mul_of_nonneg_right (S.hΨr_mem (Θ t j - Θ t i)).2
          (Real.rpow_pos_of_pos hr_pos (-S.β)).le
        linarith
      have hpow : -(K i j * r ^ 2) ≤ -S.ma * r + S.Mr * r ^ (2 - S.β) := by
        have hmul := mul_le_mul_of_nonneg_right hK_lb (sq_nonneg r)
        rw [sub_mul, mul_assoc, mul_assoc, ← Real.rpow_two r, ← Real.rpow_add hr_pos,
          ← Real.rpow_add hr_pos, show (-1 : ℝ) + 2 = 1 by norm_num, Real.rpow_one,
          show -S.β + 2 = 2 - S.β by ring, Real.rpow_two] at hmul
        calc -(K i j * r ^ 2) ≤ -(S.ma * r - S.Mr * r ^ (2 - S.β)) := neg_le_neg hmul
          _ = -S.ma * r + S.Mr * r ^ (2 - S.β) := by ring
      have hrep : S.Mr * r ^ (2 - S.β) ≤ η * r + C_pair := by
        have h1_nn : 0 ≤ S.Mr * δ₁ ^ (2 - S.β) :=
          mul_nonneg S.Mr_pos.le (Real.rpow_pos_of_pos hδ₁ _).le
        have h2_nn : 0 ≤ S.Mr * R₀ ^ (2 - S.β) :=
          mul_nonneg S.Mr_pos.le (Real.rpow_pos_of_pos hR₀_pos _).le
        rcases le_or_gt (2 - S.β) 0 with h2b | h2b
        · have hle := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hδ₁ hr_ge h2b)
            S.Mr_pos.le
          dsimp [C_pair]; linarith [mul_nonneg hη.le hr_pos.le]
        · rcases le_or_gt r R₀ with hr_le | hr_gt
          · have hle := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr_pos.le hr_le h2b.le)
              S.Mr_pos.le
            dsimp [C_pair]; linarith [mul_nonneg hη.le hr_pos.le]
          · have hgt1 : (S.Mr / η) ^ (1 / (S.β - 1)) ≤ r := (le_max_right _ _).trans hr_gt.le
            have hpow1 := Real.rpow_le_rpow (Real.rpow_pos_of_pos (div_pos S.Mr_pos hη) _).le
              hgt1 S.β_sub_one_pos.le
            rw [← Real.rpow_mul (div_pos S.Mr_pos hη).le,
              one_div_mul_cancel S.β_sub_one_pos.ne', Real.rpow_one, div_le_iff₀ hη] at hpow1
            have hmul := mul_le_mul_of_nonneg_right hpow1 (Real.rpow_pos_of_pos hr_pos (1 - S.β)).le
            rw [mul_assoc, mul_comm η (r ^ (1 - S.β)), ← mul_assoc, ← Real.rpow_add hr_pos,
              show S.β - 1 + (1 - S.β) = 0 by ring, Real.rpow_zero, one_mul] at hmul
            have h2 := mul_le_mul_of_nonneg_right hmul hr_pos.le
            rw [mul_assoc S.Mr, ← Real.rpow_add_one hr_pos.ne',
              show 1 - S.β + 1 = 2 - S.β by ring] at h2
            linarith [hC_pair_nn]
      calc (S.velDiam / 2) * r - (1 / 2 : ℝ) * (K i j * r ^ 2)
          = (S.velDiam / 2) * r + (1 / 2 : ℝ) * -(K i j * r ^ 2) := by ring
        _ ≤ (S.velDiam / 2) * r + (1 / 2 : ℝ) * (-S.ma * r + S.Mr * r ^ (2 - S.β)) := by
            linarith [hpow]
        _ ≤ (S.velDiam / 2) * r + (1 / 2 : ℝ) * (-S.ma * r + (η * r + C_pair)) := by
            linarith [hrep]
        _ = -(η / 2) * r + C_pair / 2 := by dsimp [η]; ring
    have hsum_all := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      Finset.sum_le_sum fun j hj ↦ hpair i j hj
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul] at hsum_all
    have hcard_le : ∑ _i : Fin N, ((Finset.univ.erase _i).card : ℝ) * (C_pair / 2) ≤ C_tot := by
      calc ∑ _i : Fin N, ((Finset.univ.erase _i).card : ℝ) * (C_pair / 2)
          ≤ ∑ _i : Fin N, (N : ℝ) * (C_pair / 2) := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr ((Finset.card_erase_le).trans_eq (Fintype.card_fin N)))
              (by positivity)
        _ = C_tot := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, C_tot]; ring
    have hE_le_sum :
        2 * Real.sqrt (E t) ≤ ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ‖X t i - X t j‖ := by
      have hsq : 4 * E t ≤ (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ‖X t i - X t j‖) ^ 2 := by
        have hdiag : 4 * E t = ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ‖X t i - X t j‖ ^ 2 := by
          dsimp [E]; rw [clusterVar_def]
          rw [show 4 * ((1 / 4 : ℝ) * ∑ i : Fin N, ∑ b : Fin N, ‖X t i - X t b‖ ^ 2) =
            ∑ i : Fin N, ∑ b : Fin N, ‖X t i - X t b‖ ^ 2 by ring]
          exact Finset.sum_congr rfl fun i hi ↦ by
            rw [← Finset.add_sum_erase Finset.univ _ hi, sub_self, norm_zero, sq, mul_zero,
              zero_add]
        rw [hdiag]
        exact (Finset.sum_le_sum fun i _ ↦
          Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _).trans
          (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      have hsqrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
        Real.sqrt_mul (by norm_num), show Real.sqrt (4 : ℝ) = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hsqrt
      exact hsqrt
    rw [hsplit, hint_eq]; linarith [mul_le_mul_of_nonneg_left hE_le_sum (half_pos hη).le]
  have hE_ub : ∀ t ≥ 0, E t ≤ E_max := fun t ht ↦ by
    by_contra hgt
    let A : Set ℝ := {s ∈ Icc 0 t | E s ≤ E_max}
    have h0_mem : (0 : ℝ) ∈ A := ⟨⟨le_rfl, ht⟩, by
      dsimp [E, E_max]; rw [hSol.X_zero]; exact le_trans (by linarith) (le_max_left _ _)⟩
    let t_a := sSup A
    have hta_mem : t_a ∈ A := ((hE_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic).csSup_mem ⟨0, h0_mem⟩ ⟨t, fun _ h ↦ h.1.2⟩
    have hta_lt : t_a < t := lt_of_le_of_ne hta_mem.1.2 fun heq ↦ by
      have h := hta_mem.2; rw [heq] at h; exact hgt h
    have hgt_on : ∀ s ∈ Ioo t_a t, E_max < E s := fun s hs ↦ by_contra fun hle ↦
      hs.1.not_ge (le_csSup ⟨t, fun _ h ↦ h.1.2⟩ ⟨⟨hta_mem.1.1.trans hs.1.le, hs.2.le⟩,
        not_lt.mp hle⟩)
    have hanti : AntitoneOn E (Icc t_a t) := antitoneOn_of_deriv_nonpos (convex_Icc t_a t)
      (hE_cont.mono fun s hs ↦ hta_mem.1.1.trans hs.1)
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        exact (hE_deriv s (hta_mem.1.1.trans_lt hs.1)).choose_spec.1.differentiableAt
          |>.differentiableWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        obtain ⟨dE, hd, _⟩ := hE_deriv s (hta_mem.1.1.trans_lt hs.1); rw [hd.deriv]
        have hsq : C_tot / η + 1 < Real.sqrt (E s) := by
          have h1 : (C_tot / η + 1) ^ 2 < E s := (le_max_right _ _).trans_lt (hgt_on s hs)
          simpa only [Real.sqrt_sq (by positivity : 0 ≤ C_tot / η + 1)] using Real.sqrt_lt_sqrt
            (by positivity) h1
        have hmul := mul_lt_mul_of_pos_left hsq hη
        rw [mul_add, mul_div_cancel₀ _ hη.ne'] at hmul; linarith)
    have hle := hanti ⟨le_rfl, hta_lt.le⟩ ⟨hta_lt.le, le_rfl⟩ hta_lt.le
    linarith [hta_mem.2, not_le.mp hgt]
  refine ⟨Real.sqrt (2 * E_max), Real.sqrt_pos.mpr (mul_pos two_pos hE_max_pos), fun t ht ↦ ?_⟩
  rw [maxDist_eq_sup' S.hN (X t), Finset.sup'_le_iff]
  intro ⟨i, j⟩ hij
  have hij' : i ≠ j := (mem_upperPairs.mp hij).ne
  have hsq : ‖X t i - X t j‖ ^ 2 ≤ 2 * E_max := by
    have h1 : (1 / 4 : ℝ) * ∑ a : Fin N, ∑ b : Fin N, ‖X t a - X t b‖ ^ 2 ≤ E_max := by
      have h := hE_ub t ht; dsimp [E] at h; rwa [clusterVar_def] at h
    let row : Fin N → ℝ := fun a ↦ ∑ b : Fin N, ‖X t a - X t b‖ ^ 2
    have hs_ij : ‖X t i - X t j‖ ^ 2 ≤ row i :=
      Finset.single_le_sum (f := fun b ↦ ‖X t i - X t b‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ j)
    have hs_ji : ‖X t i - X t j‖ ^ 2 ≤ row j := by
      rw [norm_sub_rev]
      exact Finset.single_le_sum (f := fun b ↦ ‖X t j - X t b‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i)
    have hsub : row i + row j ≤ ∑ a : Fin N, row a := by
      calc row i + row j = ∑ a ∈ ({i, j} : Finset (Fin N)), row a :=
            (Finset.sum_pair hij').symm
        _ ≤ ∑ a : Fin N, row a :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h1' : ∑ a : Fin N, row a ≤ 4 * E_max := by
      change ∑ a : Fin N, ∑ b : Fin N, ‖X t a - X t b‖ ^ 2 ≤ 4 * E_max; linarith
    calc ‖X t i - X t j‖ ^ 2 = (‖X t i - X t j‖ ^ 2 + ‖X t i - X t j‖ ^ 2) / 2 := by ring
      _ ≤ (row i + row j) / 2 := div_le_div_of_nonneg_right (add_le_add hs_ij hs_ji) zero_le_two
      _ ≤ (∑ a : Fin N, row a) / 2 := div_le_div_of_nonneg_right hsub zero_le_two
      _ ≤ 2 * E_max := by linarith
  exact Real.le_sqrt_of_sq_le hsq

private lemma diamRate_lip_Icc {N d : ℕ} {S : SwarmalatorCoupling N d} (hα1 : 1 < S.α)
    {R : ℝ} (hR : 0 < R) (hRate : S.diamRate R ≤ 0) :
    ∃ K ≥ 0, ∀ y ∈ Icc R (2 * R), S.diamRate y ≤ K * (y - R) := by
  let K : ℝ := (S.α - 1) * S.gamma1 * R ^ (-S.α) + (S.β - 1) * S.gamma2 * R ^ (-S.β)
  have hK_nn : 0 ≤ K := by
    have := S.gamma1_pos; have := S.gamma2_pos; have := S.β_sub_one_pos
    have : 0 < S.α - 1 := sub_pos.mpr hα1; positivity
  refine ⟨K, hK_nn, fun y hy ↦ ?_⟩
  rcases eq_or_lt_of_le hy.1 with rfl | hlt
  · simpa using hRate
  · let dRate : ℝ → ℝ := fun r ↦
      (S.α - 1) * S.gamma1 * r ^ (-S.α) - (S.β - 1) * S.gamma2 * r ^ (-S.β)
    have hfn : S.diamRate = fun r ↦ -S.gamma1 * r ^ (1 - S.α) + S.gamma2 * r ^ (1 - S.β) +
        S.velDiam := funext fun r ↦ S.diamRate_def r
    have hderiv : ∀ r ∈ Ioo R y, HasDerivAt S.diamRate (dRate r) r := fun r hr ↦ by
      have hr0 := (hR.trans hr.1).ne'
      have h1 := ((Real.hasDerivAt_rpow_const (p := 1 - S.α) (Or.inl hr0)).const_mul
        (-S.gamma1)).add ((Real.hasDerivAt_rpow_const (p := 1 - S.β) (Or.inl hr0)).const_mul
        S.gamma2) |>.add_const S.velDiam
      rw [hfn]; refine h1.congr_deriv ?_; dsimp [dRate]
      rw [show 1 - S.α - 1 = -S.α by ring, show 1 - S.β - 1 = -S.β by ring]; ring
    have hcont : ContinuousOn S.diamRate (Icc R y) := by
      have hp : ∀ r ∈ Icc R y, r ≠ 0 := fun r hr ↦ (hR.trans_le hr.1).ne'
      have hc1 : ContinuousOn (fun r : ℝ ↦ r ^ (1 - S.α)) (Icc R y) := fun r hr ↦
        (Real.continuousAt_rpow_const r _ (Or.inl (hp r hr))).continuousWithinAt
      have hc2 : ContinuousOn (fun r : ℝ ↦ r ^ (1 - S.β)) (Icc R y) := fun r hr ↦
        (Real.continuousAt_rpow_const r _ (Or.inl (hp r hr))).continuousWithinAt
      rw [hfn]; exact ((hc1.const_mul (-S.gamma1)).add (hc2.const_mul S.gamma2)).add
        continuousOn_const
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope S.diamRate dRate hlt hcont hderiv
    have hc_gt : R < c := hc.1
    have hd_le : dRate c ≤ K := by
      dsimp [dRate, K]
      have h1 : c ^ (-S.α) ≤ R ^ (-S.α) :=
        Real.rpow_le_rpow_of_nonpos hR hc_gt.le (by linarith)
      have h2 : 0 ≤ (S.β - 1) * S.gamma2 * c ^ (-S.β) :=
        mul_nonneg (mul_nonneg S.β_sub_one_pos.le S.gamma2_pos.le)
          (Real.rpow_nonneg (hR.trans hc_gt).le _)
      have h3 : 0 ≤ (S.β - 1) * S.gamma2 * R ^ (-S.β) :=
        mul_nonneg (mul_nonneg S.β_sub_one_pos.le S.gamma2_pos.le) (Real.rpow_nonneg hR.le _)
      linarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg (sub_pos.mpr hα1).le S.gamma1_pos.le)]
    have heq : S.diamRate y - S.diamRate R = dRate c * (y - R) :=
      ((eq_div_iff (sub_pos.mpr hlt).ne').mp hslope).symm
    linarith [mul_le_mul_of_nonneg_right hd_le (sub_pos.mpr hlt).le]

private lemma prop_2_3_F2_deriv_bound {N d : ℕ} (S : SwarmalatorCoupling N d)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (θ : Fin N → ℝ)
    (hmin : N = 2 ∨ (S.Mr / S.ma) ^ (1 / (S.β - S.α)) ≤ minDist x)
    {i j : Fin N} (hij : i ≠ j) (hmax_eq : ‖x i - x j‖ = maxDist x) (hD_pos : 0 < maxDist x) :
    2 * ⟪x i - x j, swarmPosDeriv S x θ i - swarmPosDeriv S x θ j⟫ ≤
      2 * maxDist x * S.diamRate (maxDist x) := by
  set D := maxDist x
  let K_wt : Fin N → Fin N → ℝ := fun a b ↦
    S.Ψa (θ b - θ a) * ‖x b - x a‖ ^ (-S.α) - S.Ψr (θ b - θ a) * ‖x b - x a‖ ^ (-S.β)
  have hK_sym : ∀ a b, K_wt a b = K_wt b a := fun a b ↦ by
    dsimp [K_wt]; rw [show θ b - θ a = -(θ a - θ b) by ring, S.hΨa_even,
      S.hΨr_even, norm_sub_rev]
  have hswarm : ∀ m : Fin N, swarmPosDeriv S x θ m = S.w m +
      ((1 : ℝ) / N) • ∑ k ∈ Finset.univ.erase m, K_wt m k • (x k - x m) :=
    fun m ↦ swarmPosDeriv_def S x θ m
  have hfin2_empty : ∀ {u v : Fin 2}, u ≠ v → (Finset.univ.erase u).erase v = ∅ :=
    fun {u v} huv ↦ by ext k; fin_cases u <;> fin_cases v <;> fin_cases k <;> simp_all
  have hK_nn : N ≠ 2 → ∀ {a b : Fin N}, a ≠ b → 0 ≤ K_wt a b := fun hN2 {a b} hab ↦ by
    have hr_ge : (S.Mr / S.ma) ^ (1 / (S.β - S.α)) ≤ ‖x b - x a‖ := by
      rcases hmin with rfl | hm
      · exact absurd rfl hN2
      · exact hm.trans (minDist_le_norm x hab.symm)
    have hr_pos := (Real.rpow_pos_of_pos (div_pos S.Mr_pos S.hma) _).trans_le hr_ge
    have hpow := Real.rpow_le_rpow (Real.rpow_pos_of_pos (div_pos S.Mr_pos S.hma) _).le hr_ge
      S.β_sub_α_pos.le
    rw [← Real.rpow_mul (div_pos S.Mr_pos S.hma).le, one_div_mul_cancel S.β_sub_α_pos.ne',
      Real.rpow_one, div_le_iff₀ S.hma] at hpow
    have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_pos_of_pos hr_pos (-S.β)).le
    rw [mul_assoc, mul_comm S.ma _, ← mul_assoc, ← Real.rpow_add hr_pos,
      show S.β - S.α + -S.β = -S.α by ring, mul_comm _ S.ma] at hmul
    have h1 := mul_le_mul_of_nonneg_right (S.hΨa_mem (θ b - θ a)).1
      (Real.rpow_pos_of_pos hr_pos (-S.α)).le
    have h2 := mul_le_mul_of_nonneg_right (S.hΨr_mem (θ b - θ a)).2
      (Real.rpow_pos_of_pos hr_pos (-S.β)).le
    dsimp [K_wt]; linarith
  have hcross_i : ∑ k ∈ (Finset.univ.erase i).erase j,
      K_wt i k * ⟪x i - x j, x k - x i⟫ ≤ 0 := by
    rcases eq_or_ne N 2 with rfl | hN2
    · rw [hfin2_empty hij, Finset.sum_empty]
    · refine Finset.sum_nonpos fun k hk ↦ mul_nonpos_of_nonneg_of_nonpos
        (hK_nn hN2 (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)).symm) ?_
      rw [show x k - x i = (x k - x j) - (x i - x j) by abel, inner_sub_right,
        real_inner_self_eq_norm_sq, hmax_eq]
      have hcs : ⟪x i - x j, x k - x j⟫ ≤ D * D :=
        (real_inner_le_norm (x i - x j) (x k - x j)).trans <| by
          rw [hmax_eq]
          exact mul_le_mul_of_nonneg_left (norm_le_maxDist x k j) hD_pos.le
      linarith [show D * D = D ^ 2 by ring]
  have hcross_j : 0 ≤ ∑ k ∈ (Finset.univ.erase j).erase i,
      K_wt j k * ⟪x i - x j, x k - x j⟫ := by
    rcases eq_or_ne N 2 with rfl | hN2
    · rw [hfin2_empty hij.symm, Finset.sum_empty]
    · refine Finset.sum_nonneg fun k hk ↦ mul_nonneg
        (hK_nn hN2 (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)).symm) ?_
      rw [show x k - x j = (x k - x i) + (x i - x j) by abel, inner_add_right,
        real_inner_self_eq_norm_sq, hmax_eq]
      have hcs : -⟪x i - x j, x k - x i⟫ ≤ D * D := by
        rw [← inner_neg_right]; exact (real_inner_le_norm _ _).trans (by
          rw [norm_neg, hmax_eq]; exact mul_le_mul_of_nonneg_left
            (norm_le_maxDist x k i) hD_pos.le)
      linarith [show D * D = D ^ 2 by ring]
  have hexp_i : ⟪x i - x j, swarmPosDeriv S x θ i⟫ =
      ⟪x i - x j, S.w i⟫ + (1 / (N : ℝ)) * (-(K_wt i j * D ^ 2) +
        ∑ k ∈ (Finset.univ.erase i).erase j, K_wt i k * ⟪x i - x j, x k - x i⟫) := by
    rw [hswarm i, inner_add_right, inner_smul_right, inner_sum]
    rw [← Finset.add_sum_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨hij.symm,
      Finset.mem_univ j⟩)]
    simp only [inner_smul_right]
    rw [show x j - x i = -(x i - x j) by abel, inner_neg_right,
      real_inner_self_eq_norm_sq, hmax_eq]
    ring
  have hexp_j : ⟪x i - x j, swarmPosDeriv S x θ j⟫ =
      ⟪x i - x j, S.w j⟫ + (1 / (N : ℝ)) * (K_wt i j * D ^ 2 +
        ∑ k ∈ (Finset.univ.erase j).erase i, K_wt j k * ⟪x i - x j, x k - x j⟫) := by
    rw [hswarm j, inner_add_right, inner_smul_right, inner_sum]
    rw [← Finset.add_sum_erase (Finset.univ.erase j) _ (Finset.mem_erase.mpr ⟨hij,
      Finset.mem_univ i⟩)]
    simp only [inner_smul_right]
    rw [real_inner_self_eq_norm_sq, hmax_eq, hK_sym j i]
  have hK_pair : -(K_wt i j * D ^ 2) ≤ -S.ma * D ^ (2 - S.α) + S.Mr * D ^ (2 - S.β) := by
    have h1 : S.ma * D ^ (2 - S.α) ≤ S.Ψa (θ j - θ i) * D ^ (2 - S.α) :=
      mul_le_mul_of_nonneg_right (S.hΨa_mem (θ j - θ i)).1
        (Real.rpow_pos_of_pos hD_pos (2 - S.α)).le
    have h2 : S.Ψr (θ j - θ i) * D ^ (2 - S.β) ≤ S.Mr * D ^ (2 - S.β) :=
      mul_le_mul_of_nonneg_right (S.hΨr_mem (θ j - θ i)).2
        (Real.rpow_pos_of_pos hD_pos (2 - S.β)).le
    have hKw_eq : K_wt i j * D ^ 2 = S.Ψa (θ j - θ i) * D ^ (2 - S.α) -
        S.Ψr (θ j - θ i) * D ^ (2 - S.β) := by
      dsimp [K_wt]
      rw [norm_sub_rev (x j) (x i), hmax_eq, sub_mul, mul_assoc, mul_assoc,
        ← Real.rpow_two D, ← Real.rpow_add hD_pos, ← Real.rpow_add hD_pos,
        show -S.α + 2 = 2 - S.α by ring, show -S.β + 2 = 2 - S.β by ring]
    rw [hKw_eq]; calc -(S.Ψa (θ j - θ i) * D ^ (2 - S.α) -
        S.Ψr (θ j - θ i) * D ^ (2 - S.β))
        ≤ -(S.ma * D ^ (2 - S.α) - S.Mr * D ^ (2 - S.β)) := by linarith
      _ = -S.ma * D ^ (2 - S.α) + S.Mr * D ^ (2 - S.β) := by ring
  have hw : ⟪x i - x j, S.w i⟫ - ⟪x i - x j, S.w j⟫ ≤ D * S.velDiam := by
    rw [← inner_sub_right]
    refine (real_inner_le_norm _ _).trans ?_
    rw [hmax_eq, SwarmalatorCoupling.velDiam_def]
    exact mul_le_mul_of_nonneg_left (norm_le_maxDist S.w i j) hD_pos.le
  rw [inner_sub_right, hexp_i, hexp_j]
  set w1 := ⟪x i - x j, S.w i⟫
  set w2 := ⟪x i - x j, S.w j⟫
  set kd := K_wt i j * D ^ 2
  set s1 := ∑ k ∈ (Finset.univ.erase i).erase j, K_wt i k * ⟪x i - x j, x k - x i⟫
  set s2 := ∑ k ∈ (Finset.univ.erase j).erase i, K_wt j k * ⟪x i - x j, x k - x j⟫
  set C := -S.ma * D ^ (2 - S.α) + S.Mr * D ^ (2 - S.β)
  have hA : -kd + s1 ≤ C := (add_le_add hK_pair hcross_i).trans_eq (add_zero _)
  have hB : -kd - s2 ≤ C := sub_le_iff_le_add.mpr (hK_pair.trans (le_add_of_nonneg_right hcross_j))
  have hsum_le : 2 * ((w1 + (1 / (N : ℝ)) * (-kd + s1)) - (w2 + (1 / (N : ℝ)) * (kd + s2))) ≤
      2 * (D * S.velDiam + (2 / (N : ℝ)) * C) := by
    have heq : 2 * ((w1 + (1 / (N : ℝ)) * (-kd + s1)) - (w2 + (1 / (N : ℝ)) * (kd + s2))) =
        2 * ((w1 - w2) + (1 / (N : ℝ)) * ((-kd + s1) + (-kd - s2))) := by ring
    have hAB : (-kd + s1) + (-kd - s2) ≤ 2 * C := (add_le_add hA hB).trans_eq (two_mul _).symm
    have hN' : (1 / (N : ℝ)) * ((-kd + s1) + (-kd - s2)) ≤ (2 / (N : ℝ)) * C := by
      calc (1 / (N : ℝ)) * ((-kd + s1) + (-kd - s2))
          ≤ (1 / (N : ℝ)) * (2 * C) :=
            mul_le_mul_of_nonneg_left hAB (one_div_nonneg.mpr S.N_pos.le)
        _ = (2 / (N : ℝ)) * C := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (add_le_add hw hN') zero_le_two
  refine hsum_le.trans_eq ?_
  have hDa : D ^ (2 - S.α) = D * D ^ (1 - S.α) := by
    rw [show 2 - S.α = 1 + (1 - S.α) by ring, Real.rpow_add hD_pos, Real.rpow_one]
  have hDb : D ^ (2 - S.β) = D * D ^ (1 - S.β) := by
    rw [show 2 - S.β = 1 + (1 - S.β) by ring, Real.rpow_add hD_pos, Real.rpow_one]
  dsimp only [C]
  rw [SwarmalatorCoupling.diamRate_def, SwarmalatorCoupling.gamma1_def,
    SwarmalatorCoupling.gamma2_def, hDa, hDb]
  ring

/-- **Proposition 2.3, Repaired Framework `(ℱ2)`**: for `1 < S.α`, if `N = 2` or
`minDist (X t) ≥ (Mr / ma)^(1/(β - α))` for all `t ≥ 0`, and `0 < R` satisfies `maxDist X₀ ≤ R`
and `S.diamRate R ≤ 0`, then `maxDist (X t) ≤ R` for all `t ≥ 0`. -/
theorem proposition_2_3_F2 {N d : ℕ} {S : SwarmalatorCoupling N d} (hα1 : 1 < S.α)
    {X₀ : Fin N → EuclideanSpace ℝ (Fin d)} {Θ₀ : Fin N → ℝ}
    {X : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {Θ : ℝ → Fin N → ℝ}
    (hSol : IsSwarmalatorSolution S X₀ Θ₀ X Θ)
    (hmin : N = 2 ∨ ∀ t ≥ 0, (S.Mr / S.ma) ^ (1 / (S.β - S.α)) ≤ minDist (X t))
    {R : ℝ} (hR : 0 < R) (hX₀ : maxDist X₀ ≤ R) (hRate : S.diamRate R ≤ 0) :
    ∀ t ≥ 0, maxDist (X t) ≤ R := by
  obtain ⟨K, hK_nn, hK_ub⟩ := diamRate_lip_Icc hα1 hR hRate
  intro t₀ ht₀; by_contra hgt₀
  have ht₀_gt : R < maxDist (X t₀) := not_le.mp hgt₀
  have hmax0 : maxDist (X 0) ≤ R := by rwa [hSol.X_zero]
  let A : Set ℝ := {s ∈ Icc 0 t₀ | maxDist (X s) ≤ R}
  let t_a := sSup A
  have hta_mem : t_a ∈ A := ((continuous_maxDist.comp_continuousOn
    (hSol.continuousOn_X.mono Icc_subset_Ici_self)).preimage_isClosed_of_isClosed
    isClosed_Icc isClosed_Iic).csSup_mem ⟨0, ⟨le_rfl, ht₀⟩, hmax0⟩ ⟨t₀, fun _ h ↦ h.1.2⟩
  have hta_lt : t_a < t₀ := lt_of_le_of_ne hta_mem.1.2 fun heq ↦ by
    have h := hta_mem.2; rw [heq] at h; linarith
  have hmax_cont := (continuous_maxDist.comp_continuousOn hSol.continuousOn_X) t_a hta_mem.1.1
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhdsWithin_iff.mp
    (hmax_cont.eventually (Iic_mem_nhds (hta_mem.2.trans_lt (by linarith) :
      maxDist (X t_a) < 2 * R)))
  let t₁ := min t₀ (t_a + r / 2)
  have hta_t₁ : t_a < t₁ := lt_min hta_lt (by linarith)
  have hgt_on : ∀ s ∈ Ioc t_a t₁, R < maxDist (X s) := fun s hs ↦ by_contra fun hle ↦
    hs.1.not_ge (le_csSup ⟨t₀, fun _ h ↦ h.1.2⟩ ⟨⟨hta_mem.1.1.trans hs.1.le,
      hs.2.trans (min_le_left _ _)⟩, not_lt.mp hle⟩)
  have hle_2R : ∀ s ∈ Ioc t_a t₁, maxDist (X s) ≤ 2 * R := fun s hs ↦ by
    refine hr_sub ⟨?_, hta_mem.1.1.trans hs.1.le⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
    have h2 : s ≤ t_a + r / 2 := hs.2.trans (min_le_right _ _)
    linarith
  let f : Fin N × Fin N → ℝ → ℝ :=
    fun p s ↦ Real.exp (-2 * K * (s - t_a)) * (‖X s p.1 - X s p.2‖ ^ 2 - R ^ 2)
  let f' : Fin N × Fin N → ℝ → ℝ := fun p s ↦ Real.exp (-2 * K * (s - t_a)) *
    (-2 * K * (‖X s p.1 - X s p.2‖ ^ 2 - R ^ 2) +
      2 * ⟪X s p.1 - X s p.2, swarmPosDeriv S (X s) (Θ s) p.1 - swarmPosDeriv S (X s) (Θ s) p.2⟫)
  have hf_cont : ∀ p ∈ upperPairs N, ContinuousOn (f p) (Icc t_a t₁) := fun p _ ↦
    (Continuous.continuousOn (by fun_prop)).mul
      (((((continuous_apply p.1).comp_continuousOn (hSol.continuousOn_X.mono
        fun _ (h : _ ∈ Icc t_a t₁) ↦ hta_mem.1.1.trans h.1)).sub
        ((continuous_apply p.2).comp_continuousOn (hSol.continuousOn_X.mono
          fun _ (h : _ ∈ Icc t_a t₁) ↦ hta_mem.1.1.trans h.1))).norm.pow 2).sub
        continuousOn_const)
  have hB0 : (upperPairs N).sup' (upperPairs_nonempty S.hN) (fun p ↦ f p t_a) ≤ 0 := by
    rw [Finset.sup'_le_iff]; intro p _
    simp only [f, sub_self, mul_zero, Real.exp_zero, one_mul, sub_nonpos]
    exact sq_le_sq' (by linarith [norm_nonneg (X t_a p.1 - X t_a p.2), hta_mem.2])
      ((norm_le_maxDist (X t_a) p.1 p.2).trans hta_mem.2)
  have hub := sup_le_of_deriv_nonpos_Icc (upperPairs_nonempty S.hN) hta_t₁.le hf_cont hB0
    fun s hs ⟨i, j⟩ hij_mem hsup _ ↦ by
      have hs_pos : 0 < s := hta_mem.1.1.trans_lt hs.1
      have hexp_pos : 0 < Real.exp (-2 * K * (s - t_a)) := Real.exp_pos _
      have hdiff_sq : HasDerivAt (fun τ ↦ ‖X τ i - X τ j‖ ^ 2 - R ^ 2)
          (2 * ⟪X s i - X s j,
            swarmPosDeriv S (X s) (Θ s) i - swarmPosDeriv S (X s) (Θ s) j⟫) s := by
        have hsub := (hSol.hasDerivAt_X hs_pos i).sub (hSol.hasDerivAt_X hs_pos j)
        refine ((hsub.inner ℝ hsub).sub_const (R ^ 2)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ by simp)
          |>.congr_deriv ?_
        simp only [Pi.sub_apply]
        rw [real_inner_comm (swarmPosDeriv S (X s) (Θ s) i - _) (X s i - X s j), ← two_mul]
      have hexp_d : HasDerivAt (fun τ ↦ Real.exp (-2 * K * (τ - t_a)))
          (-2 * K * Real.exp (-2 * K * (s - t_a))) s := by
        have hlin : HasDerivAt (fun τ ↦ -2 * K * (τ - t_a)) (-2 * K) s := by
          simpa using ((hasDerivAt_id s).sub_const t_a).const_mul (-2 * K)
        exact ((Real.hasDerivAt_exp _).comp s hlin).congr_deriv (by ring)
      have hdf : HasDerivAt (f (i, j)) (f' (i, j) s) s := by
        refine (hexp_d.mul hdiff_sq).congr_deriv ?_; dsimp only [f']; ring
      refine ⟨hdf, mul_nonpos_of_nonneg_of_nonpos hexp_pos.le ?_⟩
      have hmax_eq : ‖X s i - X s j‖ = maxDist (X s) := by
        rw [maxDist_eq_sup' S.hN]
        refine le_antisymm (Finset.le_sup' (fun p : Fin N × Fin N ↦ ‖X s p.1 - X s p.2‖) hij_mem)
          (Finset.sup'_le _ _ fun q hq ↦ ?_)
        have hq_le := (Finset.le_sup' (fun p : Fin N × Fin N ↦ f p s) hq).trans_eq hsup.symm
        dsimp [f] at hq_le
        exact le_of_sq_le_sq (by linarith [(mul_le_mul_iff_right₀ hexp_pos).mp hq_le])
          (norm_nonneg _)
      set D := maxDist (X s)
      have hD_gt : R < D := hgt_on s hs
      have hD_pos : 0 < D := hR.trans hD_gt
      have hij : i ≠ j := (mem_upperPairs.mp hij_mem).ne
      have hderiv_le := prop_2_3_F2_deriv_bound S (X s) (Θ s)
        (hmin.imp id fun h ↦ h s hs_pos.le) hij hmax_eq hD_pos
      have hK_step := mul_le_mul_of_nonneg_left (hK_ub D ⟨hD_gt.le, hle_2R s hs⟩)
        (by positivity : 0 ≤ 2 * D)
      have hK_sq : 2 * D * (K * (D - R)) ≤ 2 * K * (D ^ 2 - R ^ 2) := by
        nlinarith [mul_nonneg hK_nn (sub_pos.mpr hD_gt).le]
      rw [hmax_eq]; linarith
  have ht₁_le := hub t₁ ⟨hta_t₁.le, le_rfl⟩
  obtain ⟨i, j, hij, hij_eq⟩ := exists_pair_eq_maxDist S.hN (X t₁)
  have hm_ij : (i, j) ∈ upperPairs N ∨ (j, i) ∈ upperPairs N :=
    (lt_or_gt_of_ne hij).imp mem_upperPairs.mpr mem_upperPairs.mpr
  have hf_le : (‖X t₁ i - X t₁ j‖ ^ 2 - R ^ 2) ≤ 0 := by
    have hexp_pos : 0 < Real.exp (-2 * K * (t₁ - t_a)) := Real.exp_pos _
    rcases hm_ij with hm | hm
    · exact nonpos_of_mul_nonpos_right ((Finset.le_sup' (fun p ↦ f p t₁) hm).trans ht₁_le) hexp_pos
    · have h1 := (Finset.le_sup' (fun p ↦ f p t₁) hm).trans ht₁_le
      dsimp [f] at h1; rw [norm_sub_rev (X t₁ j) (X t₁ i)] at h1
      exact nonpos_of_mul_nonpos_right h1 hexp_pos
  rw [hij_eq] at hf_le
  have hlt_R := hgt_on t₁ ⟨hta_t₁, le_rfl⟩
  nlinarith

/-- **Proposition 2.3, Repaired Framework `(ℱ2)` via root `y_star`**: recovers
`maxDist (X t) ≤ y_star` from `0 < y_star`, `S.diamRate y_star = 0`, and `maxDist X₀ < y_star`
(omitting the discriminant and maximality hypotheses of `\eqref{B-7-2}`, which are not needed once
the root `y_star` is supplied). -/
theorem proposition_2_3_F2_of_crit {N d : ℕ} {S : SwarmalatorCoupling N d} (hα1 : 1 < S.α)
    {X₀ : Fin N → EuclideanSpace ℝ (Fin d)} {Θ₀ : Fin N → ℝ}
    {X : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {Θ : ℝ → Fin N → ℝ}
    (hSol : IsSwarmalatorSolution S X₀ Θ₀ X Θ)
    (hmin : N = 2 ∨ ∀ t ≥ 0, (S.Mr / S.ma) ^ (1 / (S.β - S.α)) ≤ minDist (X t))
    {y_star : ℝ} (hy_pos : 0 < y_star) (hy_root : S.diamRate y_star = 0)
    (hX₀ : maxDist X₀ < y_star) :
    ∀ t ≥ 0, maxDist (X t) ≤ y_star := by
  exact proposition_2_3_F2 hα1 hSol hmin hy_pos hX₀.le hy_root.le

/-- **Proposition 2.3**: uniform upper bound
`∃ δ̃_∞ > 0, ∀ t ≥ 0, maxDist (X t) ≤ δ̃_∞` under either `(ℱ1)` unconditionally or repaired `(ℱ2)`.
-/
theorem proposition_2_3 {N d : ℕ} {S : SwarmalatorCoupling N d}
    {X₀ : Fin N → EuclideanSpace ℝ (Fin d)} {Θ₀ : Fin N → ℝ}
    {X : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {Θ : ℝ → Fin N → ℝ}
    (hSol : IsSwarmalatorSolution S X₀ Θ₀ X Θ)
    (hF : (S.α = 1 ∧ S.velDiam < S.gamma1) ∨
      (1 < S.α ∧ (N = 2 ∨ ∀ t ≥ 0, (S.Mr / S.ma) ^ (1 / (S.β - S.α)) ≤ minDist (X t)) ∧
        ∃ R > 0, maxDist X₀ ≤ R ∧ S.diamRate R ≤ 0)) :
    ∃ δ_inf > 0, ∀ t ≥ 0, maxDist (X t) ≤ δ_inf := by
  rcases hF with ⟨hα1, hvel⟩ | ⟨hα1, hmin, R, hR, hX₀, hRate⟩
  · exact proposition_2_3_F1 hα1 hvel hSol
  · exact ⟨R, hR, proposition_2_3_F2 hα1 hSol hmin hR hX₀ hRate⟩

end Papers.arxiv_2110_15539
