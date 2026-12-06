module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Soon-Mo Jung, "Hyers-Ulam stability of isometries on bounded domains",
arXiv:2105.00179 (v1), https://arxiv.org/abs/2105.00179.
Original paper copyright (c) 2021 Soon-Mo Jung, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author or copyright holder is implied.
See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Topology.MetricSpace.QuasiIsometry
import Papers.arxiv_2105_00179.Defs

/-!
# Orthogonal-Projection Induction Engine for Fickett's Stability Theorem

This module provides the quantitative recurrence estimates and dimension-reducing
orthogonal-projection induction (`fickettConst`, `fickettConst_le_twentySeven`, and
`fickett_aux`) used to prove Fickett's stability theorem for rough isometric embeddings on
bounded subsets of Euclidean space inside `namespace Papers.arxiv_2105_00179`.
-/

public section

namespace Papers.arxiv_2105_00179

/-! ### 1. Quantitative helpers for Fickett's orthogonal-projection induction -/

/-- Dimension-dependent constant `27 * 36 ^ (-1 / 2 ^ m)` (and `0` for `m = 0`) appearing in
the orthogonal-projection induction for Fickett's theorem. -/
noncomputable def fickettConst (m : ℕ) : ℝ :=
  if m = 0 then 0 else 27 * (36 : ℝ) ^ (-(1 : ℝ) / (2 ^ m : ℝ))

/-- Definitional unfolding of `fickettConst`. -/
theorem fickettConst_def (m : ℕ) :
    fickettConst m = if m = 0 then 0 else 27 * (36 : ℝ) ^ (-(1 : ℝ) / (2 ^ m : ℝ)) := by
  rw [fickettConst]

/-- Upper bound `fickettConst m ≤ 27` for every dimension `m : ℕ`. -/
theorem fickettConst_le_twentySeven (m : ℕ) : fickettConst m ≤ 27 := by
  rw [fickettConst]
  split_ifs with hm
  · norm_num
  · have hexp : -(1 : ℝ) / (2 ^ m : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
    have hrpow : (36 : ℝ) ^ (-(1 : ℝ) / (2 ^ m : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hexp
    linarith

private lemma fickettConst_one : fickettConst 1 = 9 / 2 := by
  have h36 : (36 : ℝ) = 6 ^ (2 : ℕ) := by norm_num
  rw [fickettConst]
  simp only [one_ne_zero, ↓reduceIte, pow_one]
  rw [h36, ← Real.rpow_natCast 6 2, ← Real.rpow_mul (by norm_num)]
  norm_num

private lemma nine_div_two_le_fickettConst {m : ℕ} (hm : 1 ≤ m) : 9 / 2 ≤ fickettConst m := by
  have hm0 : m ≠ 0 := by omega
  have h2m : (2 : ℝ) ≤ (2 ^ m : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hm
  have hexp : -(1 : ℝ) / 2 ≤ -(1 : ℝ) / (2 ^ m : ℝ) := by
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact one_div_le_one_div_of_le (by norm_num) h2m
  have hrpow : (36 : ℝ) ^ (-(1 : ℝ) / 2) ≤ (36 : ℝ) ^ (-(1 : ℝ) / (2 ^ m : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  rw [← fickettConst_one, fickettConst, fickettConst]
  simp only [one_ne_zero, hm0, ↓reduceIte, pow_one]
  linarith

private lemma eleven_lt_fickettConst {m : ℕ} (hm : 2 ≤ m) : 11 < fickettConst m := by
  have hm0 : m ≠ 0 := by omega
  have h2m : (4 : ℝ) ≤ (2 ^ m : ℝ) := by
    exact_mod_cast (Nat.pow_le_pow_right (by norm_num) hm : 2 ^ 2 ≤ 2 ^ m)
  have hexp : -(1 : ℝ) / 4 ≤ -(1 : ℝ) / (2 ^ m : ℝ) := by
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact one_div_le_one_div_of_le (by norm_num) h2m
  have hrpow : (36 : ℝ) ^ (-(1 : ℝ) / 4) ≤ (36 : ℝ) ^ (-(1 : ℝ) / (2 ^ m : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have hbase_lt : 11 < 27 * (36 : ℝ) ^ (-(1 : ℝ) / 4) := by
    have hpow4 : (11 : ℝ) ^ 4 < (27 * (36 : ℝ) ^ (-(1 : ℝ) / 4)) ^ 4 := by
      rw [mul_pow, ← Real.rpow_natCast ((36 : ℝ) ^ (-(1 : ℝ) / 4)) 4,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    by_contra! hle
    have hle4 : (27 * (36 : ℝ) ^ (-(1 : ℝ) / 4)) ^ 4 ≤ (11 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hle 4
    linarith
  rw [fickettConst]
  simp only [hm0, ↓reduceIte]
  linarith

private lemma rpow_inv_two_pow_pow {ε : ℝ} (hε : 0 ≤ ε) (m : ℕ) :
    (ε ^ ((1 : ℝ) / (2 ^ m : ℝ))) ^ (2 ^ m) = ε := by
  have h2m_ne : (2 ^ m : ℝ) ≠ 0 := by positivity
  rw [← Real.rpow_natCast _ (2 ^ m), Nat.cast_pow, Nat.cast_ofNat,
    ← Real.rpow_mul hε, one_div_mul_cancel h2m_ne, Real.rpow_one]

private lemma five_ninths_rpow_inv_le {K : ℕ} (hK : 4 ≤ K) :
    ((5 : ℝ) / 9) ^ ((1 : ℝ) / (K : ℝ)) ≤ 1 - 4 / (9 * (K : ℝ)) := by
  have hK_pos : (0 : ℝ) < K := by positivity
  have h9K_ne : 9 * (K : ℝ) ≠ 0 := by positivity
  let a : ℝ := -(4 / (9 * (K : ℝ)))
  have ha_ge : -2 ≤ a := by
    have hK4 : (4 : ℝ) ≤ K := by exact_mod_cast hK
    have hfrac : 4 / (9 * (K : ℝ)) ≤ 4 / 36 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    dsimp [a]; linarith
  have hbern := one_add_mul_le_pow ha_ge K
  have hlhs : 1 + (K : ℝ) * a = 5 / 9 := by dsimp [a]; field_simp [h9K_ne]; ring
  rw [hlhs] at hbern
  have hrhs_nonneg : 0 ≤ 1 + a := by
    have hK4 : (4 : ℝ) ≤ K := by exact_mod_cast hK
    have hfrac : 4 / (9 * (K : ℝ)) ≤ 4 / 36 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    dsimp [a]; linarith
  have hrpow := Real.rpow_le_rpow (by norm_num) hbern (by positivity : (0 : ℝ) ≤ 1 / (K : ℝ))
  rw [← Real.rpow_natCast (1 + a) K, ← Real.rpow_mul hrhs_nonneg,
    mul_one_div_cancel hK_pos.ne', Real.rpow_one] at hrpow
  simpa only [a, sub_eq_add_neg] using hrpow

private lemma two_pow_mul_pow_pred_le {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu₀ : 0 ≤ u)
    (hu₁ : u ≤ 1 / 5) : ((2 : ℝ) ^ m) * u ^ (2 ^ m - 1) ≤ 2 / 5 := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
    · norm_num; linarith
    · have hih := ih hk_pos
      have hM_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      have hexp : 2 ^ (k + 1) - 1 = (2 ^ k - 1) + 2 ^ k := by omega
      have huM : u ^ (2 ^ k) ≤ 1 / 5 :=
        (pow_le_pow_of_le_one hu₀ (by linarith) hM_pos).trans (by simpa using hu₁)
      rw [hexp, pow_add u, pow_succ (2 : ℝ) k]
      have hprod : (2 : ℝ) ^ k * 2 * (u ^ (2 ^ k - 1) * u ^ (2 ^ k)) =
          2 * ((2 : ℝ) ^ k * u ^ (2 ^ k - 1)) * u ^ (2 ^ k) := by ring
      rw [hprod]
      have hstep : 2 * ((2 : ℝ) ^ k * u ^ (2 ^ k - 1)) * u ^ (2 ^ k) ≤ 2 * (2 / 5) * (1 / 5) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hih (by norm_num)) huM (pow_nonneg hu₀ _)
          (by norm_num)
      linarith

private lemma fickett_step_bound {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε₀ : 0 < ε)
    (hu₁ : ε ^ ((1 : ℝ) / (2 ^ (m + 1) : ℝ)) < 1 / 5) :
    (17 / 4) * ε + Real.sqrt (20 * ε) +
        fickettConst m * (Real.sqrt (20 * ε)) ^ ((1 : ℝ) / (2 ^ m : ℝ)) ≤
      fickettConst (m + 1) * ε ^ ((1 : ℝ) / (2 ^ (m + 1) : ℝ)) := by
  let u : ℝ := ε ^ ((1 : ℝ) / (2 ^ (m + 1) : ℝ))
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hε₀ _
  let M : ℕ := 2 ^ m
  have hM_cast : (M : ℝ) = (2 : ℝ) ^ m := by simp [M]
  have hM_ge : 2 ≤ M := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hm
  have h2M_eq : 2 ^ (m + 1) = 2 * M := by dsimp [M]; ring
  have hε_eq : ε = u ^ (2 ^ (m + 1)) := (rpow_inv_two_pow_pow hε₀.le (m + 1)).symm
  have hε_sq : ε = (u ^ M) ^ 2 := by rw [hε_eq, h2M_eq, mul_comm, pow_mul]
  have huM_nonneg : 0 ≤ u ^ M := pow_nonneg hu_pos.le M
  have huM_le : u ^ M ≤ 1 / 25 := by
    calc u ^ M ≤ u ^ 2 := pow_le_pow_of_le_one hu_pos.le (by linarith [hu₁.le]) hM_ge
      _ ≤ (1 / 5) ^ 2 := pow_le_pow_left₀ hu_pos.le hu₁.le 2
      _ = 1 / 25 := by norm_num
  have hε_le : ε ≤ (1 / 25) * u ^ M := by
    rw [hε_sq, sq]; exact mul_le_mul_of_nonneg_right huM_le huM_nonneg
  have hsqrt_le : Real.sqrt (20 * ε) ≤ (9 / 2) * u ^ M := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (9 / 2) * u ^ M)]
    apply Real.sqrt_le_sqrt; rw [hε_sq]; nlinarith [sq_nonneg (u ^ M)]
  have hsmall_uM : (17 / 4) * ε + Real.sqrt (20 * ε) ≤ 5 * u ^ M := by linarith
  have hMu : (M : ℝ) * u ^ (M - 1) ≤ 2 / 5 := by
    rw [hM_cast]; exact two_pow_mul_pow_pred_le hm hu_pos.le hu₁.le
  have huM_split : u ^ M = u ^ (M - 1) * u := by
    conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ]
  have h5uM : 5 * u ^ M ≤ (44 / (9 * (2 ^ (m + 1) : ℝ))) * u := by
    have hM_pos : (0 : ℝ) < M := by positivity
    have h1 : 5 * ((M : ℝ) * u ^ M) ≤ 2 * u := by
      rw [huM_split, ← mul_assoc]
      have hmul := mul_le_mul_of_nonneg_right hMu hu_pos.le
      linarith
    have h2 : 5 * u ^ M ≤ (2 / (M : ℝ)) * u := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hM_pos]; linarith
    have h3 : (2 / (M : ℝ)) ≤ 44 / (9 * (2 ^ (m + 1) : ℝ)) := by
      have hpow_real : (2 ^ (m + 1) : ℝ) = 2 * (M : ℝ) := by rw [hM_cast, pow_succ]; ring
      rw [hpow_real]
      exact (div_le_div_iff₀ hM_pos (by positivity)).mpr (by linarith)
    exact h2.trans (mul_le_mul_of_nonneg_right h3 hu_pos.le)
  have hih_rewrite :
      fickettConst m * (Real.sqrt (20 * ε)) ^ ((1 : ℝ) / (2 ^ m : ℝ)) =
        fickettConst (m + 1) * ((5 : ℝ) / 9) ^ ((1 : ℝ) / (2 ^ (m + 1) : ℝ)) * u := by
    have hm0 : m ≠ 0 := by omega
    have hm10 : m + 1 ≠ 0 := by omega
    have hsqrt_rpow :
        (Real.sqrt (20 * ε)) ^ ((1 : ℝ) / (2 ^ m : ℝ)) =
          (20 : ℝ) ^ ((1 : ℝ) / (2 ^ (m + 1) : ℝ)) * u := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      have hexp : (1 / (2 : ℝ)) * ((1 : ℝ) / (2 ^ m : ℝ)) = (1 : ℝ) / (2 ^ (m + 1) : ℝ) := by
        rw [pow_succ]; ring
      rw [hexp, Real.mul_rpow (by norm_num) hε₀.le]
    rw [hsqrt_rpow, fickettConst, fickettConst]
    simp only [hm0, hm10, ↓reduceIte]
    have h36_split :
        (36 : ℝ) ^ (-(1 : ℝ) / (2 ^ m : ℝ)) =
          (36 : ℝ) ^ (-(1 : ℝ) / (2 ^ (m + 1) : ℝ)) *
            (36 : ℝ) ^ (-(1 : ℝ) / (2 ^ (m + 1) : ℝ)) := by
      rw [← Real.rpow_add (by norm_num), pow_succ]; congr 1; ring
    have h20_36 :
        (36 : ℝ) ^ (-(1 : ℝ) / (2 ^ (m + 1) : ℝ)) *
            (20 : ℝ) ^ ((1 : ℝ) / (2 ^ (m + 1) : ℝ)) =
          ((5 : ℝ) / 9) ^ ((1 : ℝ) / (2 ^ (m + 1) : ℝ)) := by
      rw [neg_div, Real.rpow_neg (by norm_num), inv_mul_eq_div,
        ← Real.div_rpow (by norm_num) (by norm_num)]
      norm_num
    rw [h36_split]
    calc 27 * ((36 : ℝ) ^ (-(1 : ℝ) / (2 ^ (m + 1) : ℝ)) *
            (36 : ℝ) ^ (-(1 : ℝ) / (2 ^ (m + 1) : ℝ))) *
            ((20 : ℝ) ^ ((1 : ℝ) / (2 ^ (m + 1) : ℝ)) * u)
        = 27 * (36 : ℝ) ^ (-(1 : ℝ) / (2 ^ (m + 1) : ℝ)) *
            ((36 : ℝ) ^ (-(1 : ℝ) / (2 ^ (m + 1) : ℝ)) *
              (20 : ℝ) ^ ((1 : ℝ) / (2 ^ (m + 1) : ℝ))) * u := by ring
      _ = 27 * (36 : ℝ) ^ (-(1 : ℝ) / (2 ^ (m + 1) : ℝ)) *
            ((5 : ℝ) / 9) ^ ((1 : ℝ) / (2 ^ (m + 1) : ℝ)) * u := by rw [h20_36]
  have hK4 : 4 ≤ 2 ^ (m + 1) := by omega
  have hbern : ((5 : ℝ) / 9) ^ ((1 : ℝ) / (2 ^ (m + 1) : ℝ)) ≤
      1 - 4 / (9 * (2 ^ (m + 1) : ℝ)) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using five_ninths_rpow_inv_le hK4
  have hc11 : 11 < fickettConst (m + 1) := eleven_lt_fickettConst (by omega)
  have hc_pos : 0 < fickettConst (m + 1) := by linarith
  have hih_le :
      fickettConst m * (Real.sqrt (20 * ε)) ^ ((1 : ℝ) / (2 ^ m : ℝ)) ≤
        fickettConst (m + 1) * u - (44 / (9 * (2 ^ (m + 1) : ℝ))) * u := by
    rw [hih_rewrite]
    have hstep1 :
        fickettConst (m + 1) * ((5 : ℝ) / 9) ^ ((1 : ℝ) / (2 ^ (m + 1) : ℝ)) * u ≤
          fickettConst (m + 1) * (1 - 4 / (9 * (2 ^ (m + 1) : ℝ))) * u :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbern hc_pos.le) hu_pos.le
    have hstep2 :
        (44 / (9 * (2 ^ (m + 1) : ℝ))) * u ≤
          fickettConst (m + 1) * (4 / (9 * (2 ^ (m + 1) : ℝ))) * u := by
      have h44 : 44 / (9 * (2 ^ (m + 1) : ℝ)) = 11 * (4 / (9 * (2 ^ (m + 1) : ℝ))) := by ring
      rw [h44]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc11.le (by positivity)) hu_pos.le
    linarith
  linarith [hsmall_uM.trans h5uM]

/-! ### 2. Geometric and orthogonal-projection helpers -/

private noncomputable def canonicalInclusion {m N : ℕ} (hN : m ≤ N) :
    EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) where
  toFun x := WithLp.toLp 2 fun j : Fin N ↦ if hj : (j : ℕ) < m then x.ofLp ⟨j, hj⟩ else 0
  map_add' x y := by ext j; simp only [PiLp.add_apply]; split_ifs <;> simp
  map_smul' r x := by
    ext j; simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs <;> simp
  norm_map' x := by
    have hsq :
        ‖(WithLp.toLp 2 fun j : Fin N ↦
          if hj : (j : ℕ) < m then x.ofLp ⟨j, hj⟩ else 0 : EuclideanSpace ℝ (Fin N))‖ ^ 2 =
          ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      have hite : ∀ j : Fin N,
          (if hj : (j : ℕ) < m then x.ofLp ⟨j, hj⟩ else 0) ^ 2 =
            if hj : (j : ℕ) < m then (x.ofLp ⟨j, hj⟩) ^ 2 else 0 := fun j ↦ by split_ifs <;> simp
      simp_rw [hite]
      let s : Finset (Fin N) := Finset.univ.map (Fin.castLEEmb hN)
      rw [← Finset.sum_subset (Finset.subset_univ s)]
      · rw [Finset.sum_map]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [Fin.castLEEmb]
      · intro j _ hj
        split_ifs with hlt
        · exact False.elim (hj (Finset.mem_map.mpr ⟨⟨j, hlt⟩, Finset.mem_univ _, by ext; rfl⟩))
        · rfl
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma abs_sq_sub_sq_of_abs_sub_le {a b ε L : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hbL : b ≤ L) (hab : |a - b| ≤ ε) : |a ^ 2 - b ^ 2| ≤ ε * (2 * L + ε) := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans hab
  have ha_le : a ≤ L + ε := by linarith [(abs_le.mp hab).2]
  have hsum_nonneg : 0 ≤ a + b := by linarith
  have hsum_le : a + b ≤ 2 * L + ε := by linarith
  have hfac : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
  rw [hfac, abs_mul, abs_of_nonneg hsum_nonneg]
  exact mul_le_mul hab hsum_le hsum_nonneg hε

private lemma abs_sub_le_sqrt_of_abs_sq_sub_sq_le {a b M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : |a ^ 2 - b ^ 2| ≤ M) : |a - b| ≤ Real.sqrt M := by
  have hab_le_sum : |a - b| ≤ a + b := by rw [abs_le]; constructor <;> linarith
  have hsq : |a - b| ^ 2 ≤ M := by
    calc |a - b| ^ 2 = |a - b| * |a - b| := sq _
      _ ≤ |a - b| * (a + b) := mul_le_mul_of_nonneg_left hab_le_sum (abs_nonneg _)
      _ = |a - b| * |a + b| := by rw [abs_of_nonneg (a := a + b) (by linarith)]
      _ = |a ^ 2 - b ^ 2| := by rw [← abs_mul]; ring_nf
      _ ≤ M := h
  rw [← Real.sqrt_sq (abs_nonneg (a - b))]
  exact Real.sqrt_le_sqrt hsq

private lemma polarization_coord_bound {m' N : ℕ} {D₀ : Set (EuclideanSpace ℝ (Fin m'))}
    {ε L : ℝ} (hε_nonneg : 0 ≤ ε) {f₀ : D₀ → EuclideanSpace ℝ (Fin N)}
    (hf₀ : Metric.IsRoughIsometricEmbedding ε f₀)
    (hD₀_L : ∀ x y : D₀, ‖(x : EuclideanSpace ℝ (Fin m')) - y‖ ≤ L)
    {z₀ q₀ : D₀} (hz₀ : (z₀ : EuclideanSpace ℝ (Fin m')) = 0) (hfz₀ : f₀ z₀ = 0)
    {d₀ d₀' : ℝ} (hd₀_eq : d₀ = ‖(q₀ : EuclideanSpace ℝ (Fin m'))‖) (hd₀_pos : 0 < d₀)
    (hd₀'_eq : d₀' = ‖f₀ q₀‖) (hd₀'_pos : 0 < d₀') (w : D₀) :
    2 * d₀ * |inner ℝ (f₀ w) (d₀'⁻¹ • f₀ q₀) - inner ℝ w.1 (d₀⁻¹ • q₀.1)| ≤
      ε * (8 * L + 5 * ε) := by
  let e : EuclideanSpace ℝ (Fin m') := d₀⁻¹ • q₀.1
  let e' : EuclideanSpace ℝ (Fin N) := d₀'⁻¹ • f₀ q₀
  have he_smul : d₀ • e = q₀.1 := by simp [e, smul_smul, mul_inv_cancel₀ hd₀_pos.ne']
  have he'_smul : d₀' • e' = f₀ q₀ := by simp [e', smul_smul, mul_inv_cancel₀ hd₀'_pos.ne']
  have he'_norm : ‖e'‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd₀'_pos), ← hd₀'_eq,
      inv_mul_cancel₀ hd₀'_pos.ne']
  have hw_L : ‖w.1‖ ≤ L := by simpa [hz₀] using hD₀_L w z₀
  have hd₀_L : d₀ ≤ L := by rw [hd₀_eq]; simpa [hz₀] using hD₀_L q₀ z₀
  have hf_iso := (isRoughIsometricEmbedding_subtype_iff.mp hf₀).2
  have hw_dist : |‖f₀ w‖ - ‖w.1‖| ≤ ε := by simpa [hz₀, hfz₀] using hf_iso w z₀
  have hq_dist : |d₀' - d₀| ≤ ε := by
    rw [hd₀'_eq, hd₀_eq]; simpa [hz₀, hfz₀] using hf_iso q₀ z₀
  have hwq_dist : |‖f₀ w - f₀ q₀‖ - ‖w.1 - q₀.1‖| ≤ ε := hf_iso w q₀
  have hsq1 : |‖f₀ w‖ ^ 2 - ‖w.1‖ ^ 2| ≤ ε * (2 * L + ε) :=
    abs_sq_sub_sq_of_abs_sub_le (norm_nonneg _) (norm_nonneg _) hw_L hw_dist
  have hsq2 : |d₀' ^ 2 - d₀ ^ 2| ≤ ε * (2 * L + ε) :=
    abs_sq_sub_sq_of_abs_sub_le hd₀'_pos.le hd₀_pos.le hd₀_L hq_dist
  have hsq3 : |‖f₀ w - f₀ q₀‖ ^ 2 - ‖w.1 - q₀.1‖ ^ 2| ≤ ε * (2 * L + ε) :=
    abs_sq_sub_sq_of_abs_sub_le (norm_nonneg _) (norm_nonneg _) (hD₀_L w q₀) hwq_dist
  let t : ℝ := inner ℝ w.1 e
  let s : ℝ := inner ℝ (f₀ w) e'
  have ht_pol : 2 * d₀ * t = ‖w.1‖ ^ 2 + d₀ ^ 2 - ‖w.1 - q₀.1‖ ^ 2 := by
    have hnsq := norm_sub_sq_real w.1 q₀.1
    have hinn : inner ℝ w.1 q₀.1 = d₀ * t := by rw [← he_smul, real_inner_smul_right]
    rw [hinn, ← hd₀_eq] at hnsq; linarith
  have hs_pol : 2 * d₀' * s = ‖f₀ w‖ ^ 2 + d₀' ^ 2 - ‖f₀ w - f₀ q₀‖ ^ 2 := by
    have hnsq := norm_sub_sq_real (f₀ w) (f₀ q₀)
    have hinn : inner ℝ (f₀ w) (f₀ q₀) = d₀' * s := by rw [← he'_smul, real_inner_smul_right]
    rw [hinn, ← hd₀'_eq] at hnsq; linarith
  have hs_abs : |s| ≤ L + ε := by
    have hcs := abs_real_inner_le_norm (f₀ w) e'
    rw [he'_norm, mul_one] at hcs
    have hfw : ‖f₀ w‖ ≤ L + ε := by linarith [(abs_le.mp hw_dist).2]
    exact hcs.trans hfw
  have hshift_abs : |2 * (d₀ - d₀') * s| ≤ 2 * ε * (L + ε) := by
    have hdd : |d₀ - d₀'| ≤ ε := by rwa [abs_sub_comm]
    calc |2 * (d₀ - d₀') * s| = 2 * (|d₀ - d₀'| * |s|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
      _ ≤ 2 * (ε * (L + ε)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hdd hs_abs (abs_nonneg _) hε_nonneg) (by norm_num)
      _ = 2 * ε * (L + ε) := by ring
  have hident : 2 * d₀ * (s - t) =
      (‖f₀ w‖ ^ 2 - ‖w.1‖ ^ 2) + (d₀' ^ 2 - d₀ ^ 2) -
        (‖f₀ w - f₀ q₀‖ ^ 2 - ‖w.1 - q₀.1‖ ^ 2) + 2 * (d₀ - d₀') * s := by
    linarith [ht_pol, hs_pol]
  have habs_tot : |2 * d₀ * (s - t)| ≤ ε * (8 * L + 5 * ε) := by
    rw [abs_le]
    have b1 := abs_le.mp hsq1; have b2 := abs_le.mp hsq2
    have b3 := abs_le.mp hsq3; have b4 := abs_le.mp hshift_abs
    constructor <;> linarith [hident]
  simpa only [e, e', t, s, abs_mul, abs_of_pos (by positivity : 0 < 2 * d₀)] using habs_tot

private lemma finOne_eq_inner_smul {e : EuclideanSpace ℝ (Fin 1)} (he : ‖e‖ = 1)
    (z : EuclideanSpace ℝ (Fin 1)) : z = (inner ℝ z e) • e := by
  have he_sq : (e.ofLp 0) ^ 2 = 1 := by
    have hnsq : ‖e‖ ^ 2 = 1 := by rw [he, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] at hnsq
    exact hnsq
  ext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  simp only [PiLp.smul_apply, PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply,
    conj_trivial, smul_eq_mul]
  calc z.ofLp 0 = z.ofLp 0 * 1 := (mul_one _).symm
    _ = z.ofLp 0 * (e.ofLp 0) ^ 2 := by rw [he_sq]
    _ = e.ofLp 0 * z.ofLp 0 * e.ofLp 0 := by ring

private lemma fickett_step_one {N : ℕ} {D₀ : Set (EuclideanSpace ℝ (Fin 1))}
    {ε L : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hL₁ : L ≤ 1)
    (hB : fickettConst 1 * ε ^ ((1 : ℝ) / (2 ^ 1 : ℝ)) < 2 * L + ε)
    {f₀ : D₀ → EuclideanSpace ℝ (Fin N)} (hf₀ : Metric.IsRoughIsometricEmbedding ε f₀)
    (hD₀_L : ∀ x y : D₀, ‖(x : EuclideanSpace ℝ (Fin 1)) - y‖ ≤ L)
    {z₀ q₀ : D₀} (hz₀ : (z₀ : EuclideanSpace ℝ (Fin 1)) = 0) (hfz₀ : f₀ z₀ = 0)
    (hq₀_ge : (39 / 40) * L ≤ ‖(q₀ : EuclideanSpace ℝ (Fin 1))‖) :
    ∃ U₀ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin N), Isometry U₀ ∧
      ∀ w : D₀, ‖f₀ w - U₀ w.1‖ ≤ fickettConst 1 * ε ^ ((1 : ℝ) / (2 ^ 1 : ℝ)) := by
  let u : ℝ := ε ^ ((1 : ℝ) / (2 ^ 1 : ℝ))
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hε₀ _
  have hu_le_one : u ≤ 1 := Real.rpow_le_one hε₀.le hε₁ (by positivity)
  have hu_sq : u ^ 2 = ε := rpow_inv_two_pow_pow hε₀.le 1
  have hc1 : fickettConst 1 = 9 / 2 := fickettConst_one
  have hBu : (9 / 2) * u < 2 * L + u ^ 2 := by rw [← hc1, hu_sq]; exact hB
  have hu_lt_half : u < 1 / 2 := by
    by_contra! hu_ge
    have hfac : 0 ≤ (u - 1 / 2) * (4 - u) := mul_nonneg (by linarith) (by linarith)
    nlinarith [hBu, hL₁, hfac]
  have hL_gt : 4 * ε < L := by
    have hfac : 0 < u * (1 / 2 - u) := mul_pos hu_pos (by linarith)
    nlinarith [hBu, hu_sq, hfac]
  let d₀ : ℝ := ‖(q₀ : EuclideanSpace ℝ (Fin 1))‖
  have hd₀_gt_ε : ε < d₀ := by linarith
  have hd₀_pos : 0 < d₀ := by linarith
  let d₀' : ℝ := ‖f₀ q₀‖
  have hq_dist : |d₀' - d₀| ≤ ε := by
    simpa [d₀, d₀', hz₀, hfz₀] using (isRoughIsometricEmbedding_subtype_iff.mp hf₀).2 q₀ z₀
  have hd₀'_pos : 0 < d₀' := by linarith [(abs_le.mp hq_dist).1]
  let e : EuclideanSpace ℝ (Fin 1) := d₀⁻¹ • q₀.1
  let e' : EuclideanSpace ℝ (Fin N) := d₀'⁻¹ • f₀ q₀
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd₀_pos),
      inv_mul_cancel₀ hd₀_pos.ne']
  have he'_norm : ‖e'‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd₀'_pos),
      inv_mul_cancel₀ hd₀'_pos.ne']
  let U₀ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin N) := fun z ↦ (inner ℝ z e) • e'
  have hU₀_iso : Isometry U₀ := by
    refine Isometry.of_dist_eq fun z₁ z₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsubU : U₀ z₁ - U₀ z₂ = (inner ℝ (z₁ - z₂) e) • e' := by
      simp [U₀, inner_sub_left, sub_smul]
    have hsubz : z₁ - z₂ = (inner ℝ (z₁ - z₂) e) • e := finOne_eq_inner_smul he_norm (z₁ - z₂)
    rw [hsubU, norm_smul, he'_norm, mul_one]
    conv_rhs => rw [hsubz, norm_smul, he_norm, mul_one]
  refine ⟨U₀, hU₀_iso, fun w ↦ ?_⟩
  let t : ℝ := inner ℝ w.1 e
  let s : ℝ := inner ℝ (f₀ w) e'
  have hw_eq : w.1 = t • e := finOne_eq_inner_smul he_norm w.1
  have htw_norm : ‖w.1‖ = |t| := by
    conv_lhs => rw [hw_eq]; rw [norm_smul, Real.norm_eq_abs, he_norm, mul_one]
  have ht_le_L : |t| ≤ L := by rw [← htw_norm]; simpa [hz₀] using hD₀_L w z₀
  have hpol : 2 * d₀ * |s - t| ≤ ε * (8 * L + 5 * ε) :=
    polarization_coord_bound hε₀.le hf₀ hD₀_L hz₀ hfz₀ rfl hd₀_pos rfl hd₀'_pos w
  have hw_dist : |‖f₀ w‖ - ‖w.1‖| ≤ ε := by
    simpa [hz₀, hfz₀] using (isRoughIsometricEmbedding_subtype_iff.mp hf₀).2 w z₀
  have hsq_fw : |‖f₀ w‖ ^ 2 - ‖w.1‖ ^ 2| ≤ ε * (2 * L + ε) :=
    abs_sq_sub_sq_of_abs_sub_le (norm_nonneg _) (norm_nonneg _)
      (by rwa [htw_norm]) hw_dist
  have herr_sq_id : ‖f₀ w - U₀ w.1‖ ^ 2 = (‖f₀ w‖ ^ 2 - ‖w.1‖ ^ 2) + 2 * t * (t - s) := by
    dsimp [U₀]
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, he'_norm, mul_one,
      sq_abs, htw_norm, sq_abs]
    dsimp [t, s]; ring
  have ht_d₀ : |t| ≤ (40 / 39) * d₀ := by linarith
  have hterm2 : 2 * t * (t - s) ≤ (40 / 39) * (ε * (8 * L + 5 * ε)) := by
    have hle_abs : 2 * t * (t - s) ≤ 2 * |t| * |s - t| := by
      have habs : t * (t - s) ≤ |t * (t - s)| := le_abs_self _
      rw [abs_mul, abs_sub_comm] at habs; linarith
    have hmul : 2 * |t| * |s - t| ≤ (40 / 39) * (2 * d₀ * |s - t|) := by
      have h1 := mul_le_mul_of_nonneg_right ht_d₀ (abs_nonneg (s - t)); linarith
    exact hle_abs.trans (hmul.trans (mul_le_mul_of_nonneg_left hpol (by norm_num)))
  have herr_sq_le : ‖f₀ w - U₀ w.1‖ ^ 2 ≤ (fickettConst 1 * u) ^ 2 := by
    have hfw_up : ‖f₀ w‖ ^ 2 - ‖w.1‖ ^ 2 ≤ ε * (2 * L + ε) := (abs_le.mp hsq_fw).2
    rw [herr_sq_id, hc1, mul_pow, hu_sq]
    nlinarith [hL₁, hε₁, hε₀]
  exact (sq_le_sq₀ (norm_nonneg _) (by rw [hc1]; positivity)).mp herr_sq_le

private lemma orthogonal_span_finrank_pred {k : ℕ} (hk : 1 ≤ k)
    {v : EuclideanSpace ℝ (Fin k)} (hv : v ≠ 0) :
    Module.finrank ℝ (ℝ ∙ v)ᗮ = k - 1 := by
  have htot := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
  rw [finrank_span_singleton hv, finrank_euclideanSpace_fin] at htot
  omega

private lemma orthProj_mem {k : ℕ} {v : EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ = 1)
    (z : EuclideanSpace ℝ (Fin k)) : z - (inner ℝ z v) • v ∈ (ℝ ∙ v)ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hv, one_pow, mul_one, sub_self]

private lemma orthProj_sub_norm_sq {k : ℕ} {v : EuclideanSpace ℝ (Fin k)} (hv : ‖v‖ = 1)
    (z₁ z₂ : EuclideanSpace ℝ (Fin k)) :
    ‖(z₁ - (inner ℝ z₁ v) • v) - (z₂ - (inner ℝ z₂ v) • v)‖ ^ 2 =
      ‖z₁ - z₂‖ ^ 2 - (inner ℝ z₁ v - inner ℝ z₂ v) ^ 2 := by
  let a : EuclideanSpace ℝ (Fin k) := (inner ℝ z₁ v - inner ℝ z₂ v) • v
  let b : EuclideanSpace ℝ (Fin k) := (z₁ - (inner ℝ z₁ v) • v) - (z₂ - (inner ℝ z₂ v) • v)
  have hdecomp : z₁ - z₂ = a + b := by dsimp [a, b]; rw [sub_smul]; abel
  have horth : inner ℝ a b = 0 := by
    have hb_mem : b ∈ (ℝ ∙ v)ᗮ := by
      have hb_eq : b = (z₁ - z₂) - (inner ℝ (z₁ - z₂) v) • v := by
        dsimp [b]; rw [inner_sub_left, sub_smul]; abel
      rw [hb_eq]; exact orthProj_mem hv (z₁ - z₂)
    have hvb : inner ℝ v b = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hb_mem
    dsimp [a]; rw [real_inner_smul_left, hvb, mul_zero]
  have hpyth : ‖z₁ - z₂‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    rw [hdecomp, norm_add_sq_real, horth]; ring
  have ha_sq : ‖a‖ ^ 2 = (inner ℝ z₁ v - inner ℝ z₂ v) ^ 2 := by
    dsimp [a]; rw [norm_smul, Real.norm_eq_abs, hv, mul_one, sq_abs]
  dsimp [b] at hpyth; linarith

private lemma orthProj_dist_distortion {m' N : ℕ} {D₀ : Set (EuclideanSpace ℝ (Fin m'))}
    {ε L : ℝ} (hε₀ : 0 < ε) (hε_small : ε < 1 / 625) (hL₁ : L ≤ 1)
    {e : EuclideanSpace ℝ (Fin m')} (he_norm : ‖e‖ = 1)
    {e' : EuclideanSpace ℝ (Fin N)} (he'_norm : ‖e'‖ = 1)
    {f₀ : D₀ → EuclideanSpace ℝ (Fin N)} (hf₀ : Metric.IsRoughIsometricEmbedding ε f₀)
    (hD₀_L : ∀ x y : D₀, ‖(x : EuclideanSpace ℝ (Fin m')) - y‖ ≤ L)
    (hcoord_err : ∀ w : D₀, |inner ℝ (f₀ w) e' - inner ℝ w.1 e| ≤ (17 / 4) * ε)
    (w₁ w₂ : D₀) :
    |‖(f₀ w₁ - (inner ℝ (f₀ w₁) e') • e') - (f₀ w₂ - (inner ℝ (f₀ w₂) e') • e')‖ -
      ‖(w₁.1 - (inner ℝ w₁.1 e) • e) - (w₂.1 - (inner ℝ w₂.1 e) • e)‖| ≤
      Real.sqrt (20 * ε) := by
  have hnsq_dom := orthProj_sub_norm_sq he_norm w₁.1 w₂.1
  have hnsq_cod := orthProj_sub_norm_sq he'_norm (f₀ w₁) (f₀ w₂)
  have hf_sq : |‖f₀ w₁ - f₀ w₂‖ ^ 2 - ‖w₁.1 - w₂.1‖ ^ 2| ≤ ε * (2 * L + ε) :=
    abs_sq_sub_sq_of_abs_sub_le (norm_nonneg _) (norm_nonneg _) (hD₀_L w₁ w₂)
      ((isRoughIsometricEmbedding_subtype_iff.mp hf₀).2 w₁ w₂)
  let Δs : ℝ := inner ℝ (f₀ w₁) e' - inner ℝ (f₀ w₂) e'
  let Δt : ℝ := inner ℝ w₁.1 e - inner ℝ w₂.1 e
  have hΔ_diff : |Δs - Δt| ≤ (17 / 2) * ε := by
    have hsplit : Δs - Δt = (inner ℝ (f₀ w₁) e' - inner ℝ w₁.1 e) -
        (inner ℝ (f₀ w₂) e' - inner ℝ w₂.1 e) := by ring
    rw [hsplit]; exact (abs_sub _ _).trans (by linarith [hcoord_err w₁, hcoord_err w₂])
  have hΔt_abs : |Δt| ≤ L := by
    have hcs := abs_real_inner_le_norm (w₁.1 - w₂.1) e
    rw [inner_sub_left, he_norm, mul_one] at hcs
    exact hcs.trans (hD₀_L w₁ w₂)
  have hΔs_abs : |Δs| ≤ L + ε := by
    have hcs := abs_real_inner_le_norm (f₀ w₁ - f₀ w₂) e'
    rw [inner_sub_left, he'_norm, mul_one] at hcs
    have hfw : ‖f₀ w₁ - f₀ w₂‖ ≤ L + ε := by
      linarith [(abs_le.mp ((isRoughIsometricEmbedding_subtype_iff.mp hf₀).2 w₁ w₂)).2,
        hD₀_L w₁ w₂]
    exact hcs.trans hfw
  have hΔ_sum : |Δs + Δt| ≤ 2 * L + ε := (abs_add_le _ _).trans (by linarith)
  have hΔ_sq : |Δs ^ 2 - Δt ^ 2| ≤ (17 / 2) * ε * (2 * L + ε) := by
    have hfac : Δs ^ 2 - Δt ^ 2 = (Δs - Δt) * (Δs + Δt) := by ring
    rw [hfac, abs_mul]; exact mul_le_mul hΔ_diff hΔ_sum (abs_nonneg _) (by positivity)
  have htot_sq :
      |‖(f₀ w₁ - (inner ℝ (f₀ w₁) e') • e') - (f₀ w₂ - (inner ℝ (f₀ w₂) e') • e')‖ ^ 2 -
        ‖(w₁.1 - (inner ℝ w₁.1 e) • e) - (w₂.1 - (inner ℝ w₂.1 e) • e)‖ ^ 2| ≤ 20 * ε := by
    have hid :
        ‖(f₀ w₁ - (inner ℝ (f₀ w₁) e') • e') - (f₀ w₂ - (inner ℝ (f₀ w₂) e') • e')‖ ^ 2 -
            ‖(w₁.1 - (inner ℝ w₁.1 e) • e) - (w₂.1 - (inner ℝ w₂.1 e) • e)‖ ^ 2 =
          (‖f₀ w₁ - f₀ w₂‖ ^ 2 - ‖w₁.1 - w₂.1‖ ^ 2) - (Δs ^ 2 - Δt ^ 2) := by
      dsimp [Δs, Δt]; linarith [hnsq_dom, hnsq_cod]
    rw [hid]
    have habs := abs_sub (‖f₀ w₁ - f₀ w₂‖ ^ 2 - ‖w₁.1 - w₂.1‖ ^ 2) (Δs ^ 2 - Δt ^ 2)
    nlinarith [hf_sq, hΔ_sq, hL₁, hε₀, hε_small]
  exact abs_sub_le_sqrt_of_abs_sq_sub_sq_le (norm_nonneg _) (norm_nonneg _) htot_sq

private lemma isometry_lift_orthProj {m N : ℕ}
    {e : EuclideanSpace ℝ (Fin (m + 1))} (he_norm : ‖e‖ = 1)
    {e' : EuclideanSpace ℝ (Fin N)} (he'_norm : ‖e'‖ = 1)
    (φ : (ℝ ∙ e)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (ψ : (ℝ ∙ e')ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (N - 1)))
    {UH : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (N - 1))} (hUH_iso : Isometry UH) :
    Isometry (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦
      (inner ℝ z e) • e' +
        (ψ.symm (UH (φ ⟨z - (inner ℝ z e) • e, orthProj_mem he_norm z⟩)) :
          EuclideanSpace ℝ (Fin N))) := by
  let πSub : EuclideanSpace ℝ (Fin (m + 1)) → (ℝ ∙ e)ᗮ :=
    fun z ↦ ⟨z - (inner ℝ z e) • e, orthProj_mem he_norm z⟩
  refine Isometry.of_dist_eq fun z₁ z₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  let v₁ : EuclideanSpace ℝ (Fin N) := (inner ℝ z₁ e - inner ℝ z₂ e) • e'
  let uH : (ℝ ∙ e')ᗮ := ψ.symm (UH (φ (πSub z₁))) - ψ.symm (UH (φ (πSub z₂)))
  have hsub_eq :
      ((inner ℝ z₁ e) • e' + (ψ.symm (UH (φ (πSub z₁))) : EuclideanSpace ℝ (Fin N))) -
        ((inner ℝ z₂ e) • e' + (ψ.symm (UH (φ (πSub z₂))) : EuclideanSpace ℝ (Fin N))) =
        v₁ + (uH : EuclideanSpace ℝ (Fin N)) := by
    simp only [v₁, uH, sub_smul, Submodule.coe_sub]; abel
  have horth : inner ℝ v₁ (uH : EuclideanSpace ℝ (Fin N)) = 0 := by
    have he'u : inner ℝ e' (uH : EuclideanSpace ℝ (Fin N)) = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp uH.2
    simp only [v₁, real_inner_smul_left, he'u, mul_zero]
  have hv₁_sq : ‖v₁‖ ^ 2 = (inner ℝ z₁ e - inner ℝ z₂ e) ^ 2 := by
    simp only [v₁, norm_smul, Real.norm_eq_abs, he'_norm, mul_one, sq_abs]
  have huH_norm :
      ‖(uH : EuclideanSpace ℝ (Fin N))‖ =
        ‖(πSub z₁ : EuclideanSpace ℝ (Fin (m + 1))) - πSub z₂‖ := by
    rw [Submodule.norm_coe]
    simp only [uH, ← map_sub, LinearIsometryEquiv.norm_map]
    rw [← dist_eq_norm, hUH_iso.dist_eq, dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map]
    rfl
  have hsq :
      ‖((inner ℝ z₁ e) • e' + (ψ.symm (UH (φ (πSub z₁))) : EuclideanSpace ℝ (Fin N))) -
          ((inner ℝ z₂ e) • e' + (ψ.symm (UH (φ (πSub z₂))) : EuclideanSpace ℝ (Fin N)))‖ ^ 2 =
        ‖z₁ - z₂‖ ^ 2 := by
    rw [hsub_eq, norm_add_sq_real, horth, hv₁_sq, huH_norm]
    have hdom_pyth := orthProj_sub_norm_sq he_norm z₁ z₂
    dsimp [πSub]; linarith
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma fickett_step_ge_two {m N : ℕ} (hm : 1 ≤ m) (hN : m + 1 ≤ N)
    (ih : ∀ (N' : ℕ), m ≤ N' → ∀ (D' : Set (EuclideanSpace ℝ (Fin m))),
      (∀ x ∈ D', ∀ y ∈ D', ‖x - y‖ ≤ 1) → ∀ {ε' : ℝ}, 0 < ε' → ε' ≤ 1 →
      ∀ (g : D' → EuclideanSpace ℝ (Fin N')), Metric.IsRoughIsometricEmbedding ε' g →
      ∃ U' : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N'), Isometry U' ∧
        ∀ x : D', ‖g x - U' x.1‖ ≤ fickettConst m * ε' ^ ((1 : ℝ) / (2 ^ m : ℝ)))
    {D₀ : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {ε L : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hL₁ : L ≤ 1)
    (hB : fickettConst (m + 1) * ε ^ ((1 : ℝ) / (2 ^ (m + 1) : ℝ)) < 2 * L + ε)
    {f₀ : D₀ → EuclideanSpace ℝ (Fin N)} (hf₀ : Metric.IsRoughIsometricEmbedding ε f₀)
    (hD₀_L : ∀ x y : D₀, ‖(x : EuclideanSpace ℝ (Fin (m + 1))) - y‖ ≤ L)
    {z₀ q₀ : D₀} (hz₀ : (z₀ : EuclideanSpace ℝ (Fin (m + 1))) = 0) (hfz₀ : f₀ z₀ = 0)
    (hq₀_ge : (39 / 40) * L ≤ ‖(q₀ : EuclideanSpace ℝ (Fin (m + 1)))‖) :
    ∃ U₀ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin N), Isometry U₀ ∧
      ∀ w : D₀,
        ‖f₀ w - U₀ w.1‖ ≤ fickettConst (m + 1) * ε ^ ((1 : ℝ) / (2 ^ (m + 1) : ℝ)) := by
  classical
  let u : ℝ := ε ^ ((1 : ℝ) / (2 ^ (m + 1) : ℝ))
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hε₀ _
  have hu_le_one : u ≤ 1 := Real.rpow_le_one hε₀.le hε₁ (by positivity)
  have hc11 : 11 < fickettConst (m + 1) := eleven_lt_fickettConst (by omega)
  have hε_le_u4 : ε ≤ u ^ 4 := by
    rw [← rpow_inv_two_pow_pow hε₀.le (m + 1)]
    exact pow_le_pow_of_le_one hu_pos.le hu_le_one
      (calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega))
  have hε_le_u : ε ≤ u :=
    hε_le_u4.trans ((pow_le_pow_of_le_one hu_pos.le hu_le_one (by omega)).trans (pow_one u).le)
  have hu_lt_fifth : u < 1 / 5 := by
    by_contra! hu_ge; linarith [mul_lt_mul_of_pos_right hc11 hu_pos]
  have hε_lt_u125 : ε < (1 / 125) * u := by
    have hu3 : u ^ 3 < (1 / 5) ^ 3 := pow_lt_pow_left₀ hu_lt_fifth hu_pos.le (by norm_num)
    exact lt_of_le_of_lt hε_le_u4 (by nlinarith)
  have hL_gt_5u : 5 * u < L := by linarith [mul_lt_mul_of_pos_right hc11 hu_pos]
  have hε_lt_L625 : 625 * ε < L := by linarith
  let d₀ : ℝ := ‖(q₀ : EuclideanSpace ℝ (Fin (m + 1)))‖
  have hd₀_pos : 0 < d₀ := by linarith
  let d₀' : ℝ := ‖f₀ q₀‖
  have hq_dist : |d₀' - d₀| ≤ ε := by
    simpa [d₀, d₀', hz₀, hfz₀] using (isRoughIsometricEmbedding_subtype_iff.mp hf₀).2 q₀ z₀
  have hd₀'_pos : 0 < d₀' := by linarith [(abs_le.mp hq_dist).1]
  let e : EuclideanSpace ℝ (Fin (m + 1)) := d₀⁻¹ • q₀.1
  let e' : EuclideanSpace ℝ (Fin N) := d₀'⁻¹ • f₀ q₀
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd₀_pos),
      inv_mul_cancel₀ hd₀_pos.ne']
  have he'_norm : ‖e'‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd₀'_pos),
      inv_mul_cancel₀ hd₀'_pos.ne']
  have he_ne : e ≠ 0 := fun h ↦ by simp [h] at he_norm
  have he'_ne : e' ≠ 0 := fun h ↦ by simp [h] at he'_norm
  have hcoord_err : ∀ w : D₀, |inner ℝ (f₀ w) e' - inner ℝ w.1 e| ≤ (17 / 4) * ε := fun w ↦ by
    have hpol :=
      polarization_coord_bound hε₀.le hf₀ hD₀_L hz₀ hfz₀ rfl hd₀_pos rfl hd₀'_pos w
    exact le_of_mul_le_mul_left
      (hpol.trans (by nlinarith [hq₀_ge, hε_lt_L625, hε₀])) (by positivity)
  let πSub : EuclideanSpace ℝ (Fin (m + 1)) → (ℝ ∙ e)ᗮ :=
    fun z ↦ ⟨z - (inner ℝ z e) • e, orthProj_mem he_norm z⟩
  let π'Sub : D₀ → (ℝ ∙ e')ᗮ :=
    fun w ↦ ⟨f₀ w - (inner ℝ (f₀ w) e') • e', orthProj_mem he'_norm (f₀ w)⟩
  let ε₁ : ℝ := Real.sqrt (20 * ε)
  have hε₁_pos : 0 < ε₁ := Real.sqrt_pos.mpr (by positivity)
  have hε₁_le_one : ε₁ ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hproj_dist : ∀ w₁ w₂ : D₀,
      |‖(π'Sub w₁ : EuclideanSpace ℝ (Fin N)) - π'Sub w₂‖ -
        ‖(πSub w₁.1 : EuclideanSpace ℝ (Fin (m + 1))) - πSub w₂.1‖| ≤ ε₁ :=
    orthProj_dist_distortion hε₀ (by linarith) hL₁ he_norm he'_norm hf₀ hD₀_L hcoord_err
  have hdim_dom : Module.finrank ℝ (ℝ ∙ e)ᗮ = m := by
    simpa using orthogonal_span_finrank_pred (by omega : 1 ≤ m + 1) he_ne
  have hdim_cod : Module.finrank ℝ (ℝ ∙ e')ᗮ = N - 1 :=
    orthogonal_span_finrank_pred (by omega : 1 ≤ N) he'_ne
  let φ : (ℝ ∙ e)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
    ((stdOrthonormalBasis ℝ (ℝ ∙ e)ᗮ).reindex (finCongr hdim_dom)).repr
  let ψ : (ℝ ∙ e')ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (N - 1)) :=
    ((stdOrthonormalBasis ℝ (ℝ ∙ e')ᗮ).reindex (finCongr hdim_cod)).repr
  let pH : D₀ → EuclideanSpace ℝ (Fin m) := fun w ↦ φ (πSub w.1)
  let DH : Set (EuclideanSpace ℝ (Fin m)) := Set.range pH
  have hDH_diam : ∀ x ∈ DH, ∀ y ∈ DH, ‖x - y‖ ≤ 1 := by
    rintro _ ⟨w₁, rfl⟩ _ ⟨w₂, rfl⟩
    have hnorm_φ :
        ‖pH w₁ - pH w₂‖ = ‖(πSub w₁.1 : EuclideanSpace ℝ (Fin (m + 1))) - πSub w₂.1‖ := by
      simp only [pH, ← map_sub, LinearIsometryEquiv.norm_map]; rfl
    rw [hnorm_φ]
    have hsq := orthProj_sub_norm_sq he_norm w₁.1 w₂.1
    have hle_dom :
        ‖(πSub w₁.1 : EuclideanSpace ℝ (Fin (m + 1))) - πSub w₂.1‖ ≤ ‖w₁.1 - w₂.1‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      dsimp [πSub]; nlinarith [sq_nonneg (inner ℝ w₁.1 e - inner ℝ w₂.1 e)]
    exact hle_dom.trans ((hD₀_L w₁ w₂).trans hL₁)
  let σ : DH → D₀ := fun z ↦ z.2.choose
  have hσ_spec : ∀ z : DH, pH (σ z) = z.1 := fun z ↦ z.2.choose_spec
  let g : DH → EuclideanSpace ℝ (Fin (N - 1)) := fun z ↦ ψ (π'Sub (σ z))
  have hg_eps : Metric.IsRoughIsometricEmbedding ε₁ g := by
    rw [isRoughIsometricEmbedding_subtype_iff]
    refine ⟨hε₁_pos.le, fun z₁ z₂ ↦ ?_⟩
    have hcod_eq : ‖g z₁ - g z₂‖ =
        ‖(π'Sub (σ z₁) : EuclideanSpace ℝ (Fin N)) - π'Sub (σ z₂)‖ := by
      simp only [g, ← map_sub, LinearIsometryEquiv.norm_map]; rfl
    have hdom_eq : ‖(z₁ : EuclideanSpace ℝ (Fin m)) - z₂‖ =
        ‖(πSub (σ z₁).1 : EuclideanSpace ℝ (Fin (m + 1))) - πSub (σ z₂).1‖ := by
      rw [← hσ_spec z₁, ← hσ_spec z₂]
      simp only [pH, ← map_sub, LinearIsometryEquiv.norm_map]; rfl
    rw [hcod_eq, hdom_eq]; exact hproj_dist (σ z₁) (σ z₂)
  obtain ⟨UH, hUH_iso, hUH_bound⟩ :=
    ih (N - 1) (by omega) DH hDH_diam hε₁_pos hε₁_le_one g hg_eps
  let U₀ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin N) :=
    fun z ↦ (inner ℝ z e) • e' + (ψ.symm (UH (φ (πSub z))) : EuclideanSpace ℝ (Fin N))
  refine ⟨U₀, isometry_lift_orthProj he_norm he'_norm φ ψ hUH_iso, fun w ↦ ?_⟩
  let zw : DH := ⟨pH w, ⟨w, rfl⟩⟩
  let w' : D₀ := σ zw
  have hπ_eq : πSub w'.1 = πSub w.1 := φ.injective (hσ_spec zw)
  have hfiber_err : ‖(π'Sub w : EuclideanSpace ℝ (Fin N)) - π'Sub w'‖ ≤ ε₁ := by
    have hp := hproj_dist w w'
    rw [hπ_eq, sub_self, norm_zero, sub_zero, abs_of_nonneg (norm_nonneg _)] at hp
    exact hp
  have hih_w :
      ‖(π'Sub w' : EuclideanSpace ℝ (Fin N)) - ψ.symm (UH zw.1)‖ ≤
        fickettConst m * ε₁ ^ ((1 : ℝ) / (2 ^ m : ℝ)) := by
    have hrew : π'Sub w' = ψ.symm (g zw) := by simp [g, w']
    rw [hrew, ← Submodule.coe_sub, Submodule.norm_coe, ← map_sub, LinearIsometryEquiv.norm_map]
    exact hUH_bound zw
  have hdecomp_err :
      f₀ w - U₀ w.1 =
        (inner ℝ (f₀ w) e' - inner ℝ w.1 e) • e' +
          ((π'Sub w : EuclideanSpace ℝ (Fin N)) - π'Sub w') +
          ((π'Sub w' : EuclideanSpace ℝ (Fin N)) - ψ.symm (UH zw.1)) := by
    have hfw : f₀ w = (inner ℝ (f₀ w) e') • e' + (π'Sub w : EuclideanSpace ℝ (Fin N)) := by
      dsimp [π'Sub]; abel
    calc f₀ w - U₀ w.1
        = ((inner ℝ (f₀ w) e') • e' + (π'Sub w : EuclideanSpace ℝ (Fin N))) -
            ((inner ℝ w.1 e) • e' + (ψ.symm (UH zw.1) : EuclideanSpace ℝ (Fin N))) := by rw [← hfw]
      _ = _ := by rw [sub_smul]; abel
  have hterm1 : ‖(inner ℝ (f₀ w) e' - inner ℝ w.1 e) • e'‖ ≤ (17 / 4) * ε := by
    rw [norm_smul, Real.norm_eq_abs, he'_norm, mul_one]; exact hcoord_err w
  have htri_tot :
      ‖f₀ w - U₀ w.1‖ ≤ (17 / 4) * ε + ε₁ + fickettConst m * ε₁ ^ ((1 : ℝ) / (2 ^ m : ℝ)) := by
    rw [hdecomp_err]
    exact (norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add hterm1 hfiber_err)) hih_w)
  exact htri_tot.trans (fickett_step_bound hm hε₀ hu_lt_fifth)

private lemma fickett_small_diam {k N : ℕ} (hN : k ≤ N) {D : Set (EuclideanSpace ℝ (Fin k))}
    (p : D) {ε L B : ℝ} (hA : 2 * L + ε ≤ B)
    {f : D → EuclideanSpace ℝ (Fin N)} (hf : Metric.IsRoughIsometricEmbedding ε f)
    (hD_L : ∀ x y : D, ‖(x : EuclideanSpace ℝ (Fin k)) - y‖ ≤ L) :
    ∃ U : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin N), Isometry U ∧
      ∀ x : D, ‖f x - U x.1‖ ≤ B := by
  let J := canonicalInclusion hN
  let U : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin N) := fun z ↦ f p + J (z - p.1)
  have hU_iso : Isometry U := by
    refine Isometry.of_dist_eq fun z₁ z₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : U z₁ - U z₂ = J (z₁ - z₂) := by
      simp only [U, add_sub_add_left_eq_sub, ← map_sub, sub_sub_sub_cancel_right]
    rw [hsub, J.norm_map]
  refine ⟨U, hU_iso, fun x ↦ ?_⟩
  have herr : f x - U x.1 = (f x - f p) - J (x.1 - p.1) := by simp only [U, sub_add_eq_sub_sub]
  have hfxp : ‖f x - f p‖ ≤ L + ε := by
    linarith [(abs_le.mp ((isRoughIsometricEmbedding_subtype_iff.mp hf).2 x p)).2, hD_L x p]
  have hJxp : ‖J (x.1 - p.1)‖ ≤ L := by rw [J.norm_map]; exact hD_L x p
  rw [herr]; exact (norm_sub_le _ _).trans (by linarith)

/-- Inductive orthogonal-projection approximation theorem: any `ε`-rough isometric embedding
`f : D → EuclideanSpace ℝ (Fin N)` on a subset `D ⊆ EuclideanSpace ℝ (Fin m)` (`m ≤ N`) of
pairwise distance at most `1`, with `0 < ε ≤ 1`, admits an ambient isometry
`U : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N)` within `fickettConst m * ε ^ (1 / 2 ^ m)`
of `f` on `D`. -/
theorem fickett_aux (m : ℕ) :
    ∀ (N : ℕ), m ≤ N → ∀ (D : Set (EuclideanSpace ℝ (Fin m))),
      (∀ x ∈ D, ∀ y ∈ D, ‖x - y‖ ≤ 1) → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ (f : D → EuclideanSpace ℝ (Fin N)), Metric.IsRoughIsometricEmbedding ε f →
      ∃ U : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N), Isometry U ∧
        ∀ x : D, ‖f x - U x.1‖ ≤ fickettConst m * ε ^ ((1 : ℝ) / (2 ^ m : ℝ)) := by
  induction m with
  | zero =>
    intro N hN D _ ε _ _ f _
    by_cases hD_ne : D.Nonempty
    · obtain ⟨p, hp⟩ := hD_ne
      refine ⟨fun _ ↦ f ⟨p, hp⟩, ?_, fun x ↦ ?_⟩
      · refine Isometry.of_dist_eq fun y z ↦ ?_
        rw [Subsingleton.elim y z, dist_self, dist_self]
      · have hx : x = ⟨p, hp⟩ := Subtype.ext (Subsingleton.elim x.1 p)
        subst hx; simp [fickettConst]
    · exact ⟨canonicalInclusion hN, (canonicalInclusion hN).isometry,
        fun x ↦ False.elim (hD_ne ⟨x.1, x.2⟩)⟩
  | succ m ih =>
    intro N hN D hD ε hε₀ hε₁ f hf
    by_cases hD_ne : D.Nonempty
    · obtain ⟨p₀, hp₀⟩ := hD_ne
      let S : Set ℝ :=
        (fun q : D × D ↦ ‖(q.1 : EuclideanSpace ℝ (Fin (m + 1))) - q.2‖) '' Set.univ
      have hS_ne : S.Nonempty := ⟨‖p₀ - p₀‖, ⟨(⟨p₀, hp₀⟩, ⟨p₀, hp₀⟩), Set.mem_univ _, rfl⟩⟩
      have hS_bdd : BddAbove S := ⟨1, by rintro _ ⟨⟨x, y⟩, -, rfl⟩; exact hD x.1 x.2 y.1 y.2⟩
      let L : ℝ := sSup S
      have hD_L : ∀ x y : D, ‖(x : EuclideanSpace ℝ (Fin (m + 1))) - y‖ ≤ L := fun x y ↦
        le_csSup hS_bdd ⟨(x, y), Set.mem_univ _, rfl⟩
      have hL_nonneg : 0 ≤ L := by simpa using hD_L ⟨p₀, hp₀⟩ ⟨p₀, hp₀⟩
      have hL_le_one : L ≤ 1 :=
        csSup_le hS_ne (by rintro _ ⟨⟨x, y⟩, -, rfl⟩; exact hD x.1 x.2 y.1 y.2)
      by_cases hA : 2 * L + ε ≤ fickettConst (m + 1) * ε ^ ((1 : ℝ) / (2 ^ (m + 1) : ℝ))
      · exact fickett_small_diam hN ⟨p₀, hp₀⟩ hA hf hD_L
      · push Not at hA
        have hu_pos : 0 < ε ^ ((1 : ℝ) / (2 ^ (m + 1) : ℝ)) := Real.rpow_pos_of_pos hε₀ _
        have hu_le_one : ε ^ ((1 : ℝ) / (2 ^ (m + 1) : ℝ)) ≤ 1 :=
          Real.rpow_le_one hε₀.le hε₁ (by positivity)
        have hc_ge : 9 / 2 ≤ fickettConst (m + 1) := nine_div_two_le_fickettConst (by omega)
        have hε_le_u : ε ≤ ε ^ ((1 : ℝ) / (2 ^ (m + 1) : ℝ)) := by
          conv_lhs => rw [← rpow_inv_two_pow_pow hε₀.le (m + 1)]
          calc (ε ^ ((1 : ℝ) / (2 ^ (m + 1) : ℝ))) ^ (2 ^ (m + 1))
              ≤ (ε ^ ((1 : ℝ) / (2 ^ (m + 1) : ℝ))) ^ 1 :=
                pow_le_pow_of_le_one hu_pos.le hu_le_one (Nat.one_le_pow (m + 1) 2 (by norm_num))
            _ = ε ^ ((1 : ℝ) / (2 ^ (m + 1) : ℝ)) := pow_one _
        have hL_pos : 0 < L := by
          by_contra! hL0
          have hL_eq : L = 0 := le_antisymm hL0 hL_nonneg
          have hcu :
              (9 / 2) * ε ^ ((1 : ℝ) / (2 ^ (m + 1) : ℝ)) ≤
                fickettConst (m + 1) * ε ^ ((1 : ℝ) / (2 ^ (m + 1) : ℝ)) :=
            mul_le_mul_of_nonneg_right hc_ge hu_pos.le
          linarith
        obtain ⟨_, ⟨⟨q, p⟩, -, rfl⟩, hqp_gt⟩ :=
          exists_lt_of_lt_csSup hS_ne (by linarith : (39 / 40) * L < L)
        let D₀ : Set (EuclideanSpace ℝ (Fin (m + 1))) := {w | w + p.1 ∈ D}
        let z₀ : D₀ := ⟨0, by change 0 + p.1 ∈ D; rw [zero_add]; exact p.2⟩
        let q₀ : D₀ := ⟨q.1 - p.1, by change q.1 - p.1 + p.1 ∈ D; rw [sub_add_cancel]; exact q.2⟩
        let f₀ : D₀ → EuclideanSpace ℝ (Fin N) := fun w ↦ f ⟨w.1 + p.1, w.2⟩ - f p
        have hfz₀ : f₀ z₀ = 0 := by
          have hp_ext : (⟨z₀.1 + p.1, z₀.2⟩ : D) = p := Subtype.ext (zero_add p.1)
          dsimp [f₀]; rw [hp_ext, sub_self]
        have hf₀_eps : Metric.IsRoughIsometricEmbedding ε f₀ := by
          rw [isRoughIsometricEmbedding_subtype_iff]
          refine ⟨hε₀.le, fun w₁ w₂ ↦ ?_⟩
          have hsub_dom : w₁.1 - w₂.1 = (w₁.1 + p.1) - (w₂.1 + p.1) := by abel
          have hsub_cod : f₀ w₁ - f₀ w₂ = f ⟨w₁.1 + p.1, w₁.2⟩ - f ⟨w₂.1 + p.1, w₂.2⟩ := by
            dsimp [f₀]; abel
          rw [hsub_dom, hsub_cod]
          exact (isRoughIsometricEmbedding_subtype_iff.mp hf).2
            ⟨w₁.1 + p.1, w₁.2⟩ ⟨w₂.1 + p.1, w₂.2⟩
        have hD₀_L : ∀ w₁ w₂ : D₀, ‖(w₁ : EuclideanSpace ℝ (Fin (m + 1))) - w₂‖ ≤ L := by
          intro w₁ w₂
          rw [show w₁.1 - w₂.1 = (w₁.1 + p.1) - (w₂.1 + p.1) by abel]
          exact hD_L ⟨w₁.1 + p.1, w₁.2⟩ ⟨w₂.1 + p.1, w₂.2⟩
        have hz₀_val : (z₀ : EuclideanSpace ℝ (Fin (m + 1))) = 0 := rfl
        have hq₀_ge : (39 / 40) * L ≤ ‖(q₀ : EuclideanSpace ℝ (Fin (m + 1)))‖ := hqp_gt.le
        have hU₀_ex :
            ∃ U₀ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin N),
              Isometry U₀ ∧ ∀ w : D₀,
                ‖f₀ w - U₀ w.1‖ ≤
                  fickettConst (m + 1) * ε ^ ((1 : ℝ) / (2 ^ (m + 1) : ℝ)) := by
          rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
          · exact fickett_step_one hε₀ hε₁ hL_le_one hA hf₀_eps hD₀_L hz₀_val hfz₀ hq₀_ge
          · exact fickett_step_ge_two hm_pos hN ih hε₀ hε₁ hL_le_one hA hf₀_eps hD₀_L
              hz₀_val hfz₀ hq₀_ge
        obtain ⟨U₀, hU₀_iso, hU₀_bound⟩ := hU₀_ex
        refine ⟨fun z ↦ U₀ (z - p.1) + f p, ?_, fun x ↦ ?_⟩
        · refine Isometry.of_dist_eq fun z₁ z₂ ↦ ?_
          rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← dist_eq_norm,
            hU₀_iso.dist_eq, dist_eq_norm, sub_sub_sub_cancel_right]
        · let wx : D₀ := ⟨x.1 - p.1, by change x.1 - p.1 + p.1 ∈ D; rw [sub_add_cancel]; exact x.2⟩
          have hfwx : f₀ wx = f x - f p := by
            have hx_ext : (⟨wx.1 + p.1, wx.2⟩ : D) = x := Subtype.ext (sub_add_cancel x.1 p.1)
            dsimp [f₀]; rw [hx_ext]
          have herr_eq : f x - (U₀ (x.1 - p.1) + f p) = f₀ wx - U₀ wx.1 := by
            rw [hfwx]; dsimp [wx]; abel
          rw [herr_eq]; exact hU₀_bound wx
    · exact ⟨canonicalInclusion hN, (canonicalInclusion hN).isometry,
        fun x ↦ False.elim (hD_ne ⟨x.1, x.2⟩)⟩

end Papers.arxiv_2105_00179
