module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Dolera, Stefano Favaro, "A
   compound Poisson perspective of Ewens-Pitman sampling model", arXiv:2111.02731,
   https://arxiv.org/abs/2111.02731. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02731.NegativeRegimeAsymptotics
public import Papers.arxiv_2111_02731.PositiveRegimeAsymptotics

/-!
# Negative-Regime Weak Limits (`arXiv:2111.02731v1`, Section 2, Theorems 1 (ii) & 3 (ii))

This module completes the negative-regime ($\alpha < 0$, $z < 0$) asymptotic theorems of
Dolera and Favaro (`arXiv:2111.02731v1`, Section 2):

1. **Lower geometric tail & weak convergence of $\tilde{X}_{\alpha, z, n} / n^{-\alpha/(1-\alpha)}$
   (`tendsto_tildeXMeasure_lower_tail`, `tendsto_tildeXMeasure_div_rpow`)**:
   $$\frac{\tilde{X}_{\alpha, z, n}}{n^{-\alpha/(1-\alpha)}}
     \stackrel{w}{\longrightarrow} \frac{(\alpha z)^{1/(1-\alpha)}}{-\alpha}.$$
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Nat

namespace Papers.arxiv_2111_02731

@[expose] public section

/-! ### 1. Lower Tail & Concentration of $\tilde{X}_{\alpha, z, n} / n^{-\alpha/(1-\alpha)}$ -/

/-- Lower geometric tail decay of `tildeXMeasure α z n` below any threshold $0 < c < c_\ast$
where $c_\ast = (\alpha z)^{1/(1-\alpha)} / (-\alpha)$. -/
theorem tendsto_tildeXMeasure_lower_tail {α z : ℝ} (hα : α < 0) (hz : z < 0)
    {c : ℝ} (hc0 : 0 < c) (hc : c < (α * z) ^ ((1 : ℝ) / (1 - α)) / (-α)) :
    Tendsto (fun n : ℕ ↦
      (tildeXMeasure α z n).real {m : ℕ | (m : ℝ) ≤ c * (n : ℝ) ^ (-α / (1 - α))})
      atTop (𝓝 0) := by
  set σ : ℝ := -α
  set ζ : ℝ := -z
  have hσ : 0 < σ := neg_pos.mpr hα
  have hζ : 0 < ζ := neg_pos.mpr hz
  set γ : ℝ := σ / (1 + σ)
  have hγ_eq : -α / (1 - α) = γ := by dsimp only [γ, σ]; ring
  rw [hγ_eq]
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ < 1 := by
    dsimp only [γ]
    rw [div_lt_one (by linarith)]
    linarith
  set cstar : ℝ := (σ * ζ) ^ ((1 : ℝ) / (1 + σ)) / σ
  have hcstar_eq : (α * z) ^ ((1 : ℝ) / (1 - α)) / (-α) = cstar := by
    dsimp only [cstar, σ, ζ]
    congr 2
    ring
  rw [hcstar_eq] at hc
  have hcstar_pos : 0 < cstar := by positivity
  set cmid : ℝ := (c + cstar) / 2
  have hcmid_gt : c < cmid := by dsimp only [cmid]; linarith
  have hcmid_lt : cmid < cstar := by dsimp only [cmid]; linarith
  have hcmid_pos : 0 < cmid := lt_trans hc0 hcmid_gt
  set r : ℝ := (1 + (cstar / cmid) ^ (1 + σ)) / 2
  have hratio_gt1 : 1 < (cstar / cmid) ^ (1 + σ) :=
    Real.one_lt_rpow ((one_lt_div hcmid_pos).mpr hcmid_lt) (by linarith)
  have hr_gt1 : 1 < r := by dsimp only [r]; linarith
  have hr_pos : 0 < r := lt_trans zero_lt_one hr_gt1
  have hlim_ratio :
      Tendsto (fun n : ℕ ↦
        (ζ / (cmid * (n : ℝ) ^ γ + 1)) *
          (((cmid * (n : ℝ) ^ γ + 1) * σ + (n : ℝ)) /
            ((cmid * (n : ℝ) ^ γ + 1) * σ)) ^ σ)
        atTop (𝓝 ((cstar / cmid) ^ (1 + σ))) := by
    have hpow_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ γ) atTop atTop :=
      (tendsto_rpow_atTop hγ0).comp tendsto_natCast_atTop_atTop
    have hden_atTop : Tendsto (fun n : ℕ ↦ cmid * (n : ℝ) ^ γ + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 (Tendsto.const_mul_atTop hcmid_pos hpow_atTop)
    have hinv_zero : Tendsto (fun n : ℕ ↦ (cmid * (n : ℝ) ^ γ + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hden_atTop
    have hfront :
        Tendsto (fun n : ℕ ↦ (cmid * (n : ℝ) ^ γ + 1) * (n : ℝ) ^ (-γ)) atTop (𝓝 cmid) := by
      have heq : ∀ᶠ n : ℕ in atTop,
          (cmid * (n : ℝ) ^ γ + 1) * (n : ℝ) ^ (-γ) = cmid + ((n : ℝ) ^ γ)⁻¹ := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hny_ne : (n : ℝ) ^ γ ≠ 0 := (Real.rpow_pos_of_pos hn_pos γ).ne'
        rw [Real.rpow_neg hn_pos.le]
        field_simp [hny_ne]
      have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ γ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hpow_atTop
      simpa using (tendsto_const_nhds.add h0).congr' (EventuallyEq.symm heq)
    have hbase_lim :
        Tendsto (fun n : ℕ ↦
          ((n : ℝ) ^ (γ - 1)) *
            (((cmid * (n : ℝ) ^ γ + 1) * σ + (n : ℝ)) /
              ((cmid * (n : ℝ) ^ γ + 1) * σ)))
          atTop (𝓝 (1 / (cmid * σ))) := by
      have heq : ∀ᶠ n : ℕ in atTop,
          ((n : ℝ) ^ (γ - 1)) *
            (((cmid * (n : ℝ) ^ γ + 1) * σ + (n : ℝ)) /
              ((cmid * (n : ℝ) ^ γ + 1) * σ)) =
          (n : ℝ) ^ (γ - 1) + 1 / (((cmid * (n : ℝ) ^ γ + 1) * (n : ℝ) ^ (-γ)) * σ) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have h1_ne : (cmid * (n : ℝ) ^ γ + 1) * σ ≠ 0 := by positivity
        have h2_ne : (n : ℝ) ^ (-γ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
        have hsub : (n : ℝ) ^ (γ - 1) * (n : ℝ) = ((n : ℝ) ^ (-γ))⁻¹ := by
          rw [Real.rpow_sub hn_pos, Real.rpow_one, div_mul_cancel₀ _ hn_pos.ne',
            Real.rpow_neg hn_pos.le, inv_inv]
        calc
          ((n : ℝ) ^ (γ - 1)) *
              (((cmid * (n : ℝ) ^ γ + 1) * σ + (n : ℝ)) /
                ((cmid * (n : ℝ) ^ γ + 1) * σ))
            = (n : ℝ) ^ (γ - 1) +
                ((n : ℝ) ^ (γ - 1) * (n : ℝ)) / ((cmid * (n : ℝ) ^ γ + 1) * σ) := by
                field_simp [h1_ne]
          _ = (n : ℝ) ^ (γ - 1) + 1 / (((cmid * (n : ℝ) ^ γ + 1) * (n : ℝ) ^ (-γ)) * σ) := by
                rw [hsub]
                field_simp [h1_ne, h2_ne]
      have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (γ - 1)) atTop (𝓝 0) := by
        have h1 := (tendsto_rpow_neg_atTop (by linarith : 0 < -(γ - 1))).comp
          tendsto_natCast_atTop_atTop
        refine h1.congr fun n ↦ ?_
        simp only [Function.comp_apply, neg_neg]
      have hden_lim :
          Tendsto (fun n : ℕ ↦ 1 / (((cmid * (n : ℝ) ^ γ + 1) * (n : ℝ) ^ (-γ)) * σ))
            atTop (𝓝 (1 / (cmid * σ))) := by
        have hm := hfront.mul_const σ
        exact tendsto_const_nhds.div hm (by positivity)
      simpa using (h0.add hden_lim).congr' (EventuallyEq.symm heq)
    have hpow_lim :
        Tendsto (fun n : ℕ ↦
          (((n : ℝ) ^ (γ - 1)) *
            (((cmid * (n : ℝ) ^ γ + 1) * σ + (n : ℝ)) /
              ((cmid * (n : ℝ) ^ γ + 1) * σ))) ^ σ)
          atTop (𝓝 ((1 / (cmid * σ)) ^ σ)) :=
      ((Real.continuousAt_rpow_const _ _
        (Or.inl (by positivity : (1 / (cmid * σ)) ≠ 0))).tendsto).comp hbase_lim
    have hfront_inv :
        Tendsto (fun n : ℕ ↦ ζ / ((cmid * (n : ℝ) ^ γ + 1) * (n : ℝ) ^ (-γ)))
          atTop (𝓝 (ζ / cmid)) :=
      tendsto_const_nhds.div hfront hcmid_pos.ne'
    have hprod_eq : ∀ᶠ n : ℕ in atTop,
        (ζ / (cmid * (n : ℝ) ^ γ + 1)) *
          (((cmid * (n : ℝ) ^ γ + 1) * σ + (n : ℝ)) /
            ((cmid * (n : ℝ) ^ γ + 1) * σ)) ^ σ =
        (ζ / ((cmid * (n : ℝ) ^ γ + 1) * (n : ℝ) ^ (-γ))) *
          (((n : ℝ) ^ (γ - 1)) *
            (((cmid * (n : ℝ) ^ γ + 1) * σ + (n : ℝ)) /
              ((cmid * (n : ℝ) ^ γ + 1) * σ))) ^ σ := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hbase_nn :
          0 ≤ ((cmid * (n : ℝ) ^ γ + 1) * σ + (n : ℝ)) /
            ((cmid * (n : ℝ) ^ γ + 1) * σ) := by positivity
      rw [Real.mul_rpow (Real.rpow_nonneg hn_pos.le _) hbase_nn, ← Real.rpow_mul hn_pos.le]
      have hpow_inv : (n : ℝ) ^ ((γ - 1) * σ) = (n : ℝ) ^ (-γ) := by
        congr 1
        dsimp only [γ]
        have hne : 1 + σ ≠ 0 := by linarith
        field_simp [hne]
        ring
      have hny_ne : (n : ℝ) ^ (-γ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
      rw [hpow_inv]
      field_simp [hny_ne]
    have hconst_eq :
        (ζ / cmid) * (1 / (cmid * σ)) ^ σ = (cstar / cmid) ^ (1 + σ) := by
      have h1 : (cstar / cmid) ^ (1 + σ) =
          (cstar ^ (1 + σ)) / (cmid ^ (1 + σ)) :=
        Real.div_rpow hcstar_pos.le hcmid_pos.le _
      have h2 : cstar ^ (1 + σ) = ζ / (σ ^ σ) := by
        dsimp only [cstar]
        rw [Real.div_rpow (Real.rpow_nonneg (by positivity) _) hσ.le,
          ← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : 1 + σ ≠ 0),
          Real.rpow_one]
        have hσ_pow : σ ^ (1 + σ) = σ * σ ^ σ := by
          rw [Real.rpow_add hσ, Real.rpow_one]
        have hσ_ne : σ ^ σ ≠ 0 := (Real.rpow_pos_of_pos hσ σ).ne'
        rw [hσ_pow]
        field_simp [hσ_ne]
      have h3 : cmid ^ (1 + σ) = cmid * (cmid ^ σ) := by
        rw [Real.rpow_add hcmid_pos, Real.rpow_one]
      have h4 : (1 / (cmid * σ)) ^ σ = 1 / (cmid ^ σ * σ ^ σ) := by
        rw [Real.div_rpow zero_le_one (by positivity), Real.one_rpow,
          Real.mul_rpow hcmid_pos.le hσ.le]
      rw [h1, h2, h3, h4]
      have hcm_ne : cmid ≠ 0 := hcmid_pos.ne'
      have hcms_ne : cmid ^ σ ≠ 0 := (Real.rpow_pos_of_pos hcmid_pos σ).ne'
      have hss_ne : σ ^ σ ≠ 0 := (Real.rpow_pos_of_pos hσ σ).ne'
      field_simp [hcm_ne, hcms_ne, hss_ne]
    have hlim := (hfront_inv.mul hpow_lim).congr' (EventuallyEq.symm hprod_eq)
    rwa [hconst_eq] at hlim
  have hev_cond : ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧
      2 ≤ cmid * (n : ℝ) ^ γ ∧
      2 ≤ (cmid - c) * (n : ℝ) ^ γ ∧
      r ≤ (ζ / (cmid * (n : ℝ) ^ γ + 1)) *
        (((cmid * (n : ℝ) ^ γ + 1) * σ + (n : ℝ)) /
          ((cmid * (n : ℝ) ^ γ + 1) * σ)) ^ σ := by
    have hpow_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ γ) atTop atTop :=
      (tendsto_rpow_atTop hγ0).comp tendsto_natCast_atTop_atTop
    have hcmid_atTop : Tendsto (fun n : ℕ ↦ cmid * (n : ℝ) ^ γ) atTop atTop :=
      Tendsto.const_mul_atTop hcmid_pos hpow_atTop
    have hdiff_atTop : Tendsto (fun n : ℕ ↦ (cmid - c) * (n : ℝ) ^ γ) atTop atTop :=
      Tendsto.const_mul_atTop (by linarith : 0 < cmid - c) hpow_atTop
    filter_upwards [eventually_ge_atTop 1,
      hcmid_atTop.eventually_ge_atTop 2,
      hdiff_atTop.eventually_ge_atTop 2,
      hlim_ratio.eventually (le_mem_nhds (by
        change r < (cstar / cmid) ^ (1 + σ)
        dsimp only [r]
        linarith))] with
      n hn1 hcm2 hdiff2 hrat
    exact ⟨hn1, hcm2, hdiff2, hrat⟩
  have hgeom_zero :
      Tendsto (fun n : ℕ ↦
        (r⁻¹) ^ (⌊(cmid - c) * (n : ℝ) ^ γ⌋₊ - 1) / (1 - r⁻¹)) atTop (𝓝 0) := by
    have hpow_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ γ) atTop atTop :=
      (tendsto_rpow_atTop hγ0).comp tendsto_natCast_atTop_atTop
    have hdiff_atTop : Tendsto (fun n : ℕ ↦ (cmid - c) * (n : ℝ) ^ γ) atTop atTop :=
      Tendsto.const_mul_atTop (by linarith : 0 < cmid - c) hpow_atTop
    have hfl_atTop : Tendsto (fun n : ℕ ↦ ⌊(cmid - c) * (n : ℝ) ^ γ⌋₊ - 1) atTop atTop := by
      rw [tendsto_atTop] at hdiff_atTop ⊢
      intro b
      filter_upwards [hdiff_atTop ((b + 2 : ℕ) : ℝ)] with n hn
      have hle : b + 2 ≤ ⌊(cmid - c) * (n : ℝ) ^ γ⌋₊ := Nat.le_floor hn
      omega
    have hrinv_nn : 0 ≤ r⁻¹ := inv_nonneg.mpr hr_pos.le
    have hrinv_lt1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr_gt1
    have hr_pow : Tendsto (fun k : ℕ ↦ (r⁻¹) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hrinv_nn hrinv_lt1
    simpa [zero_div] using (hr_pow.comp hfl_atTop).div_const (1 - r⁻¹)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hgeom_zero
  filter_upwards [hev_cond] with n ⟨hn1, hcm2, hdiff2, hrat⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set m1 : ℕ := ⌊cmid * (n : ℝ) ^ γ⌋₊
  have hm1_le : (m1 : ℝ) ≤ cmid * (n : ℝ) ^ γ := Nat.floor_le (by positivity)
  have hm1_ge2 : 2 ≤ m1 := Nat.le_floor (by norm_num; linarith)
  have hstep_ge : ∀ m : ℕ, 1 ≤ m → m < m1 →
      r * negRegimeWeight σ ζ n m ≤ negRegimeWeight σ ζ n (m + 1) := by
    intro m hm hm_lt
    have hw_pos : 0 < negRegimeWeight σ ζ n m := negRegimeWeight_pos hσ hζ n hm
    rw [← le_div_iff₀ hw_pos, negRegimeWeight_succ_div hσ hζ n hm]
    have hprod_low := (prod_one_add_div_bounds hσ hm n).1
    have hm1_le_c : (m : ℝ) + 1 ≤ cmid * (n : ℝ) ^ γ := by
      have hm_le_m1 : (m : ℝ) + 1 ≤ (m1 : ℝ) := by exact_mod_cast hm_lt
      linarith
    have h1 : ζ / (cmid * (n : ℝ) ^ γ + 1) ≤ ζ / ((m : ℝ) + 1) :=
      div_le_div_of_nonneg_left hζ.le (by positivity) (by linarith)
    have h2 :
        (((cmid * (n : ℝ) ^ γ + 1) * σ + (n : ℝ)) /
          ((cmid * (n : ℝ) ^ γ + 1) * σ)) ^ σ ≤
        ((((m : ℝ) + 1) * σ + (n : ℝ)) / (((m : ℝ) + 1) * σ)) ^ σ := by
      refine Real.rpow_le_rpow (by positivity) ?_ hσ.le
      have hrew1 :
          ((cmid * (n : ℝ) ^ γ + 1) * σ + (n : ℝ)) /
            ((cmid * (n : ℝ) ^ γ + 1) * σ) =
            1 + (n : ℝ) / ((cmid * (n : ℝ) ^ γ + 1) * σ) := by
        have hne : (cmid * (n : ℝ) ^ γ + 1) * σ ≠ 0 := by positivity
        field_simp [hne]
      have hrew2 :
          (((m : ℝ) + 1) * σ + (n : ℝ)) / (((m : ℝ) + 1) * σ) =
            1 + (n : ℝ) / (((m : ℝ) + 1) * σ) := by
        have hne : ((m : ℝ) + 1) * σ ≠ 0 := by positivity
        field_simp [hne]
      rw [hrew1, hrew2]
      have hden_le : ((m : ℝ) + 1) * σ ≤ (cmid * (n : ℝ) ^ γ + 1) * σ :=
        mul_le_mul_of_nonneg_right (by linarith) hσ.le
      exact add_le_add_right (div_le_div_of_nonneg_left hn_pos.le (by positivity) hden_le) 1
    calc
      r ≤ (ζ / (cmid * (n : ℝ) ^ γ + 1)) *
            (((cmid * (n : ℝ) ^ γ + 1) * σ + (n : ℝ)) /
              ((cmid * (n : ℝ) ^ γ + 1) * σ)) ^ σ := hrat
      _ ≤ (ζ / ((m : ℝ) + 1)) *
            ((((m : ℝ) + 1) * σ + (n : ℝ)) / (((m : ℝ) + 1) * σ)) ^ σ :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ ≤ (ζ / ((m : ℝ) + 1)) *
            ∏ k ∈ Finset.range n, (1 + σ / ((m : ℝ) * σ + (k : ℝ))) :=
          mul_le_mul_of_nonneg_left hprod_low (by positivity)
  have hgeom_down : ∀ k : ℕ, 1 ≤ m1 - k →
      negRegimeWeight σ ζ n (m1 - k) ≤ (r⁻¹) ^ k * negRegimeWeight σ ζ n m1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk1
      have hstep := hstep_ge (m1 - (k + 1)) hk1 (by omega)
      have hsucc_eq : m1 - (k + 1) + 1 = m1 - k := by omega
      rw [hsucc_eq] at hstep
      have hih := ih (by omega)
      have hle1 : negRegimeWeight σ ζ n (m1 - (k + 1)) ≤
          r⁻¹ * negRegimeWeight σ ζ n (m1 - k) := by
        rw [inv_mul_eq_div, le_div_iff₀' hr_pos]
        exact hstep
      calc
        negRegimeWeight σ ζ n (m1 - (k + 1))
          ≤ r⁻¹ * negRegimeWeight σ ζ n (m1 - k) := hle1
        _ ≤ r⁻¹ * ((r⁻¹) ^ k * negRegimeWeight σ ζ n m1) :=
            mul_le_mul_of_nonneg_left hih (inv_nonneg.mpr hr_pos.le)
        _ = (r⁻¹) ^ (k + 1) * negRegimeWeight σ ζ n m1 := by rw [pow_succ']; ring
  let m0 : ℕ := ⌊c * (n : ℝ) ^ γ⌋₊
  let d : ℕ := ⌊(cmid - c) * (n : ℝ) ^ γ⌋₊ - 1
  have hm0_le : (m0 : ℝ) ≤ c * (n : ℝ) ^ γ := Nat.floor_le (by positivity)
  have hd_ge1 : 1 ≤ d := by
    have h1 : 2 ≤ ⌊(cmid - c) * (n : ℝ) ^ γ⌋₊ := Nat.le_floor (by norm_num; linarith)
    dsimp only [d]
    omega
  have hm0_add_d : m0 + d ≤ m1 := by
    have hd_le : (d : ℝ) ≤ (cmid - c) * (n : ℝ) ^ γ - 1 := by
      have hfl : (⌊(cmid - c) * (n : ℝ) ^ γ⌋₊ : ℝ) ≤ (cmid - c) * (n : ℝ) ^ γ :=
        Nat.floor_le (by positivity)
      have h1 : 1 ≤ ⌊(cmid - c) * (n : ℝ) ^ γ⌋₊ := Nat.le_floor (by norm_num; linarith)
      dsimp only [d]
      rw [Nat.cast_sub h1, Nat.cast_one]
      linarith
    have hm1_gt : cmid * (n : ℝ) ^ γ - 1 < (m1 : ℝ) := Nat.sub_one_lt_floor _
    have hlt : ((m0 + d : ℕ) : ℝ) < (m1 : ℝ) := by
      push_cast
      linarith
    exact Nat.le_of_lt (Nat.cast_lt.mp hlt)
  have hmeas_eq :
      (tildeXMeasure α z n).real {m : ℕ | (m : ℝ) ≤ c * (n : ℝ) ^ γ} =
        ∑ m ∈ Finset.Icc 1 m0, tildeXPMF α z n m := by
    rw [measureReal_def, tildeXMeasure_def, Measure.sum_apply _ MeasurableSet.of_discrete]
    have hterm : ∀ m : ℕ,
        (ENNReal.ofReal (tildeXPMF α z n m) • Measure.dirac m)
            {k : ℕ | (k : ℝ) ≤ c * (n : ℝ) ^ γ} =
          ENNReal.ofReal ({k : ℕ | (k : ℝ) ≤ c * (n : ℝ) ^ γ}.indicator (tildeXPMF α z n) m) := by
      intro m
      by_cases hm : m ∈ {k : ℕ | (k : ℝ) ≤ c * (n : ℝ) ^ γ}
      · simp [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete, hm]
      · simp [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete, hm]
    simp_rw [hterm]
    have hsumm : Summable
        ({k : ℕ | (k : ℝ) ≤ c * (n : ℝ) ^ γ}.indicator (tildeXPMF α z n)) :=
      (hasSum_tildeXPMF hα hz hn1).summable.indicator _
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun m ↦ indicator_nonneg (fun k _ ↦ tildeXPMF_nonneg hα hz hn1 k) m) hsumm,
      ENNReal.toReal_ofReal (tsum_nonneg fun m ↦
        indicator_nonneg (fun k _ ↦ tildeXPMF_nonneg hα hz hn1 k) m)]
    have hfin_supp :
        ({k : ℕ | (k : ℝ) ≤ c * (n : ℝ) ^ γ}.indicator (tildeXPMF α z n)) =
          ((Finset.Icc 1 m0 : Finset ℕ) : Set ℕ).indicator (tildeXPMF α z n) := by
      ext m
      cases m with
      | zero => simp [tildeXPMF_zero]
      | succ m =>
        simp only [indicator, mem_ofPred_eq, Finset.coe_Icc, mem_Icc, Nat.one_le_iff_ne_zero,
          ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, true_and]
        have hiff : ((m + 1 : ℕ) : ℝ) ≤ c * (n : ℝ) ^ γ ↔ m + 1 ≤ m0 :=
          (Nat.le_floor_iff (by positivity)).symm
        split_ifs with h1 h2 h2
        · rfl
        · exact False.elim (h2 (hiff.mp h1))
        · exact False.elim (h1 (hiff.mpr h2))
        · rfl
    rw [hfin_supp, tsum_eq_sum fun m hm ↦ indicator_of_notMem hm _]
    exact Finset.sum_congr rfl fun m hm ↦ indicator_of_mem hm _
  rw [hmeas_eq]
  have hhs_w := hasSum_negRegimeWeight hα hz hn1
  have hB_pos : 0 < Real.exp (-z) * nbNormalizer α z n :=
    mul_pos (Real.exp_pos _) (nbNormalizer_pos_of_neg hα hz hn1)
  have hm1_le_sum : negRegimeWeight σ ζ n m1 ≤ Real.exp (-z) * nbNormalizer α z n := by
    rw [← hhs_w.tsum_eq]
    exact hhs_w.summable.le_tsum m1 fun k _ ↦ negRegimeWeight_nonneg hσ.le hζ.le n k
  have hcomb :
      (Real.exp z / nbNormalizer α z n) * negRegimeWeight σ ζ n m1 ≤ 1 := by
    have hexp_eq : Real.exp z = (Real.exp (-z))⁻¹ := by rw [Real.exp_neg, inv_inv]
    rw [hexp_eq, div_eq_mul_inv, ← mul_inv, mul_comm _ (negRegimeWeight σ ζ n m1),
      ← div_eq_mul_inv]
    exact (div_le_one hB_pos).mpr hm1_le_sum
  have hrinv_nn : 0 ≤ r⁻¹ := inv_nonneg.mpr hr_pos.le
  have hrinv_lt1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr_gt1
  have hsum_le :
      (∑ m ∈ Finset.Icc 1 m0, tildeXPMF α z n m) ≤
        ((Real.exp z / nbNormalizer α z n) * negRegimeWeight σ ζ n m1) *
          ∑ m ∈ Finset.Icc 1 m0, (r⁻¹) ^ (m1 - m) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    rcases Finset.mem_Icc.mp hm with ⟨hm_pos, hm_le_m0⟩
    rw [tildeXPMF_eq_negRegimeWeight_div hα hn1 m]
    have hpref_nn : 0 ≤ Real.exp z / nbNormalizer α z n :=
      div_nonneg (Real.exp_pos z).le (nbNormalizer_pos_of_neg hα hz hn1).le
    have hgd := hgeom_down (m1 - m) (by omega)
    have hsub_sub : m1 - (m1 - m) = m := by omega
    rw [hsub_sub] at hgd
    calc
      (Real.exp z / nbNormalizer α z n) * negRegimeWeight σ ζ n m
        ≤ (Real.exp z / nbNormalizer α z n) *
            ((r⁻¹) ^ (m1 - m) * negRegimeWeight σ ζ n m1) :=
          mul_le_mul_of_nonneg_left hgd hpref_nn
      _ = ((Real.exp z / nbNormalizer α z n) * negRegimeWeight σ ζ n m1) *
            (r⁻¹) ^ (m1 - m) := by ring
  have hgeom_part :
      (∑ m ∈ Finset.Icc 1 m0, (r⁻¹) ^ (m1 - m)) ≤ (r⁻¹) ^ d / (1 - r⁻¹) := by
    have hshift :
        (∑ m ∈ Finset.Icc 1 m0, (r⁻¹) ^ (m1 - m)) ≤
          ∑ j ∈ Finset.range m0, (r⁻¹) ^ (d + j) := by
      have hbi :
          (∑ m ∈ Finset.Icc 1 m0, (r⁻¹) ^ (m1 - m)) =
            ∑ j ∈ Finset.range m0, (r⁻¹) ^ (m1 - (m0 - j)) := by
        refine Finset.sum_bij (fun m _ ↦ m0 - m) ?_ ?_ ?_ ?_
        · intro m hm
          rcases Finset.mem_Icc.mp hm with ⟨hm1, hmm0⟩
          exact Finset.mem_range.mpr (by omega)
        · intro a ha b hb hab
          rcases Finset.mem_Icc.mp ha with ⟨_, ha0⟩
          rcases Finset.mem_Icc.mp hb with ⟨_, hb0⟩
          omega
        · intro j hj
          have hjm : j < m0 := Finset.mem_range.mp hj
          exact ⟨m0 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro m hm
          rcases Finset.mem_Icc.mp hm with ⟨_, hmm0⟩
          congr 1
          omega
      rw [hbi]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjm : j < m0 := Finset.mem_range.mp hj
      exact pow_le_pow_of_le_one hrinv_nn hrinv_lt1.le (by omega)
    have hpart_le :
        (∑ j ∈ Finset.range m0, (r⁻¹) ^ (d + j)) ≤ (r⁻¹) ^ d / (1 - r⁻¹) := by
      have h1 : (∑ j ∈ Finset.range m0, (r⁻¹) ^ (d + j)) =
          (r⁻¹) ^ d * ∑ j ∈ Finset.range m0, (r⁻¹) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ pow_add r⁻¹ d j
      rw [h1, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hrinv_nn d)
      exact sum_le_hasSum (Finset.range m0) (fun _ _ ↦ pow_nonneg hrinv_nn _)
        (hasSum_geometric_of_lt_one hrinv_nn hrinv_lt1)
    exact hshift.trans hpart_le
  calc
    ∑ m ∈ Finset.Icc 1 m0, tildeXPMF α z n m
      ≤ ((Real.exp z / nbNormalizer α z n) * negRegimeWeight σ ζ n m1) *
          ∑ m ∈ Finset.Icc 1 m0, (r⁻¹) ^ (m1 - m) := hsum_le
    _ ≤ 1 * ((r⁻¹) ^ d / (1 - r⁻¹)) :=
        mul_le_mul hcomb hgeom_part (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hrinv_nn _) zero_le_one
    _ = (r⁻¹) ^ (⌊(cmid - c) * (n : ℝ) ^ γ⌋₊ - 1) / (1 - r⁻¹) := by ring

/-- **Concentration of the tilted Poisson latent variable** (`main.tex`):
for $\alpha < 0$ and $z < 0$,
$$\frac{\tilde{X}_{\alpha, z, n}}{n^{-\alpha / (1 - \alpha)}}
  \stackrel{w}{\longrightarrow} \frac{(\alpha z)^{1 / (1 - \alpha)}}{-\alpha}$$
in `ProbabilityMeasure ℝ` as $n \to \infty$. -/
theorem tendsto_tildeXMeasure_div_rpow {α z : ℝ} (hα : α < 0) (hz : z < 0) :
    Tendsto (fun n : ℕ ↦
      if hn : 1 ≤ n then
        (⟨(tildeXMeasure α z n).map
            (fun m : ℕ ↦ (m : ℝ) / (n : ℝ) ^ (-α / (1 - α))),
          isProbabilityMeasure_map_of_discrete _
            (isProbabilityMeasure_tildeXMeasure hα hz hn) _⟩ : ProbabilityMeasure ℝ)
      else
        (⟨Measure.dirac ((α * z) ^ ((1 : ℝ) / (1 - α)) / (-α)), inferInstance⟩ :
          ProbabilityMeasure ℝ))
      atTop
      (nhds (X := ProbabilityMeasure ℝ)
        ⟨Measure.dirac ((α * z) ^ ((1 : ℝ) / (1 - α)) / (-α)), inferInstance⟩) := by
  set σ : ℝ := -α
  set ζ : ℝ := -z
  have hσ : 0 < σ := neg_pos.mpr hα
  have hζ : 0 < ζ := neg_pos.mpr hz
  set γ : ℝ := -α / (1 - α)
  have hγ_pos : 0 < γ := by
    dsimp only [γ]
    have h1 : 0 < -α := neg_pos.mpr hα
    have h2 : 0 < 1 - α := by linarith
    positivity
  set cstar : ℝ := (α * z) ^ ((1 : ℝ) / (1 - α)) / (-α)
  have hcstar_pos : 0 < cstar := by
    have haz : 0 < α * z := mul_pos_of_neg_of_neg hα hz
    have hna : 0 < -α := neg_pos.mpr hα
    dsimp only [cstar]
    positivity
  refine tendsto_dirac_of_tendsto_measureReal_abs_sub_ge fun ε hε ↦ ?_
  let clow : ℝ := max (cstar / 2) (cstar - ε / 2)
  let chigh : ℝ := cstar + ε / 2
  have hclow_pos : 0 < clow := lt_max_of_lt_left (by positivity)
  have hclow_lt : clow < cstar := max_lt (by linarith) (by linarith)
  have hchigh_gt : cstar < chigh := by dsimp only [chigh]; linarith
  have htail_sum :
      Tendsto (fun n : ℕ ↦
        (tildeXMeasure α z n).real {m : ℕ | (m : ℝ) ≤ clow * (n : ℝ) ^ γ} +
          (tildeXMeasure α z n).real {m : ℕ | chigh * (n : ℝ) ^ γ ≤ (m : ℝ)})
        atTop (𝓝 0) := by
    simpa using (tendsto_tildeXMeasure_lower_tail hα hz hclow_pos hclow_lt).add
      (tendsto_tildeXMeasure_upper_tail hα hz hchigh_gt)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ htail_sum
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hny_pos : 0 < (n : ℝ) ^ γ := Real.rpow_pos_of_pos hn_pos γ
  rw [dite_eq_left hn1]
  have : IsProbabilityMeasure (tildeXMeasure α z n) :=
    isProbabilityMeasure_tildeXMeasure hα hz hn1
  change ((tildeXMeasure α z n).map (fun m : ℕ ↦ (m : ℝ) / (n : ℝ) ^ γ)).real
      {x : ℝ | ε ≤ |x - cstar|} ≤ _
  rw [map_measureReal_apply (Measurable.of_discrete (α := ℕ))
    (measurableSet_le measurable_const (by fun_prop))]
  change (tildeXMeasure α z n).real {m : ℕ | ε ≤ |(m : ℝ) / (n : ℝ) ^ γ - cstar|} ≤ _
  have hsub_union :
      {m : ℕ | ε ≤ |(m : ℝ) / (n : ℝ) ^ γ - cstar|} ⊆
        {m : ℕ | (m : ℝ) ≤ clow * (n : ℝ) ^ γ} ∪
          {m : ℕ | chigh * (n : ℝ) ^ γ ≤ (m : ℝ)} := by
    intro m hm
    simp only [mem_ofPred_eq, mem_union] at hm ⊢
    rcases le_or_gt (m : ℝ) (clow * (n : ℝ) ^ γ) with hle | hgt
    · exact Or.inl hle
    · right
      have h1 : clow < (m : ℝ) / (n : ℝ) ^ γ := (lt_div_iff₀ hny_pos).mpr hgt
      have h2 : cstar - ε / 2 < (m : ℝ) / (n : ℝ) ^ γ :=
        lt_of_le_of_lt (le_max_right _ _) h1
      rcases le_total cstar ((m : ℝ) / (n : ℝ) ^ γ) with hge | hlt
      · rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hm
        dsimp only [chigh]
        rw [← le_div_iff₀ hny_pos]
        linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr hlt)] at hm
        linarith
  have : IsProbabilityMeasure (tildeXMeasure α z n) :=
    isProbabilityMeasure_tildeXMeasure hα hz hn1
  calc
    (tildeXMeasure α z n).real {m : ℕ | ε ≤ |(m : ℝ) / (n : ℝ) ^ γ - cstar|}
      ≤ (tildeXMeasure α z n).real
          ({m : ℕ | (m : ℝ) ≤ clow * (n : ℝ) ^ γ} ∪
            {m : ℕ | chigh * (n : ℝ) ^ γ ≤ (m : ℝ)}) :=
        measureReal_mono hsub_union (measure_ne_top _ _)
    _ ≤ (tildeXMeasure α z n).real {m : ℕ | (m : ℝ) ≤ clow * (n : ℝ) ^ γ} +
          (tildeXMeasure α z n).real {m : ℕ | chigh * (n : ℝ) ^ γ ≤ (m : ℝ)} :=
        measureReal_union_le _ _

end

end Papers.arxiv_2111_02731
