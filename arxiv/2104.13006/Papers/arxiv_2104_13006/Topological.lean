module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lei Shang and Min Wu,
"On the exponent of convergence of Engel series", arXiv:2104.13006 (v1),
https://arxiv.org/abs/2104.13006. Original paper copyright (c) 2021 Lei Shang and Min Wu,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.MeasureTheory.Geometric.PackingMeasure
public import PaperLib.Topology.MetricSpace.LowerBoxDimension
public import Papers.arxiv_2104_13006.Exponent

import Mathlib.Analysis.PSeries

/-!
# Topological, Baire Category, and Box/Packing Dimension Properties of Engel Level Sets

This module formalizes under standard Lean axioms the topological, Baire category, box-counting
dimension, and packing dimension results of Section 3 of Lei Shang and Min Wu, *On the exponent of
convergence of Engel series* (`arXiv:2104.13006v1`):

1. **Intermediate value property**: For every $\alpha \in [0, \infty]$, there exists an irrational
   $x \in (0, 1)$ with $\lambda(x) = \alpha$.
2. **Uncountability and density**: Every level set $\{x \in (0, 1) : \lambda(x) = \alpha\}$
   ($\alpha \in [0, \infty]$) contains uncountably many irrational numbers and is dense in $(0, 1)$,
   with closure $[0, 1]$.
3. **Full box-counting dimension and everywhere discontinuity**: Every level set
   $\{x \in (0, 1) : \lambda(x) = \alpha\}$ has lower and upper box-counting dimensions equal to
   $1$, and $\lambda$ is discontinuous at every point of $(0, 1)$.
4. **$G_\delta$ structure and Baire category dichotomy**: For $0 < \alpha < \infty$, the superlevel
   set $\{x \in (0, 1) : \lambda(x) \ge \alpha\}$ is a $G_\delta$ set. Consequently, for every
   finite $\alpha < \infty$, $\{x \in (0, 1) : \lambda(x) \le \alpha\}$ and
   $\{x \in (0, 1) : \lambda(x) = \alpha\}$ are meagre in $(0, 1)$, whereas
   $\{x \in (0, 1) : \lambda(x) = \infty\}$ and $\{x \in (0, 1) : \lambda(x) \ge \alpha\}$ (for all
   $\alpha \in [0, \infty]$) are residual in $(0, 1)$.
5. **Edgar's packing–Baire lemma and full packing dimension**: Every subset $E \subseteq \mathbb{R}$
   with $\dim_{\mathrm{P}}(E) < 1$ is meagre in $\mathbb{R}$ (and its trace on $(0, 1)$ is meagre in
   $(0, 1)$), whence $\dim_{\mathrm{P}}\{x \in (0, 1) : \lambda(x) \ge \alpha\} = 1$ for every
   $\alpha \in [0, \infty]$.

## Main declarations (in `Papers.arxiv_2104_13006`)

- **Intermediate value property**:
  - `exists_irrational_engelConvExp_eq`.
- **Uncountability and density of level sets**:
  - `uncountable_irrational_engelLevelSet`, `dense_engelLevelSet`,
    `closure_engelLevelSet`, `uncountable_and_dense_engelLevelSet`.
- **Box-counting dimension and everywhere discontinuity**:
  - `boxDim_engelLevelSet`.
  - `not_continuousAt_engelConvExp_subtype`, `not_continuousWithinAt_engelConvExp`,
    `not_continuousAt_engelConvExp`.
- **$G_\delta$ structure and Baire category**:
  - `isGδ_engelSuperlevelSet_real`, `isGδ_engelSuperlevelSet`.
  - `isMeagre_engelSublevelSet_and_residual_top`, `isMeagre_engelLevelSet`,
    `residual_engelSuperlevelSet`.
- **Packing dimension and Baire category**:
  - `isMeagre_of_packingDim_lt_one`, `isMeagre_subtype_Ioo_of_packingDim_lt_one`,
    `packingDim_engelSuperlevelSet`.

## Source correspondence

- `main.tex` (`arXiv:2104.13006v1`), Section 3:
  - Lemma 3.1 (lines 288–300): `exists_irrational_engelConvExp_eq`.
  - Theorem 3.2 (lines 320–385): `uncountable_irrational_engelLevelSet`,
    `dense_engelLevelSet`, `closure_engelLevelSet`,
    `uncountable_and_dense_engelLevelSet`.
  - Corollary 3.3 (box-counting dimension, lines 394–396): `boxDim_engelLevelSet`.
  - Corollary 3.4 (everywhere discontinuity, lines 403–410):
    `not_continuousAt_engelConvExp_subtype`, `not_continuousWithinAt_engelConvExp`,
    `not_continuousAt_engelConvExp`.
  - Lemma 3.8 (lines 458–477): `isGδ_engelSuperlevelSet`,
    `isGδ_engelSuperlevelSet_real`.
  - Theorem 3.5 and Remark 3.6 (lines 423–433, 484–497):
    `isMeagre_engelSublevelSet_and_residual_top`, `isMeagre_engelLevelSet`,
    `residual_engelSuperlevelSet`.
  - Corollary 3.7 and cited packing–Baire property (lines 436–443):
    `isMeagre_of_packingDim_lt_one`, `isMeagre_subtype_Ioo_of_packingDim_lt_one`,
    `packingDim_engelSuperlevelSet`.
-/

@[expose] public section

open Real
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2104_13006

/-! ### 1. Intermediate value property of `Real.engelConvExp` -/

private lemma exists_irrational_engelConvExp_eq_zero :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, Irrational x ∧ engelConvExp x = 0 := by
  let σ : ℕ → ℕ := fun n ↦ 2 ^ n
  have hσ1 : 2 ≤ σ 1 := by simp [σ]
  have hmono : ∀ k ≥ 1, σ k ≤ σ (k + 1) := fun k _ ↦
    Nat.pow_le_pow_right (by decide) (Nat.le_succ k)
  have htend : Filter.Tendsto σ Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun n ↦ Nat.lt_two_pow_self.le) Filter.tendsto_id
  refine ⟨engelEvalInf σ, engelEvalInf_mem_Ioo hσ1 hmono htend,
    irrational_engelEvalInf hσ1 hmono htend, ?_⟩
  rw [engelConvExp_eq_seqConvExp_of_irrational (engelEvalInf_mem_Ioo hσ1 hmono htend)
    (irrational_engelEvalInf hσ1 hmono htend)]
  refine le_antisymm (le_of_forall_gt fun b hb ↦ ?_) zero_le
  obtain ⟨s, hs0, hsb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs0
  refine (seqConvExp_le_of_summable (s := s) ?_).trans_lt hsb
  let r : ℝ := (2 : ℝ) ^ (-(s : ℝ))
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt_one : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hs_pos)
  have hgeom : Summable (fun n : ℕ ↦ r ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hr_nonneg hr_lt_one)
  refine hgeom.congr fun n ↦ ?_
  rw [engelDigit_engelEvalInf hσ1 hmono htend (Nat.le_add_left 1 n)]
  dsimp [σ, r]
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) (n + 1),
    ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast r (n + 1), ← Real.rpow_mul zero_le_two,
    mul_comm]

private lemma exists_irrational_engelConvExp_eq_of_pos_ne_top {α : ℝ≥0∞}
    (hα₀ : 0 < α) (hα_top : α ≠ ⊤) :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, Irrational x ∧ engelConvExp x = α := by
  set a : ℝ := α.toReal
  have ha_pos : 0 < a := ENNReal.toReal_pos hα₀.ne' hα_top
  have ha_ofReal : ENNReal.ofReal a = α := ENNReal.ofReal_toReal hα_top
  set b : ℝ := a⁻¹
  have hb_pos : 0 < b := inv_pos.mpr ha_pos
  let σ : ℕ → ℕ := fun n ↦ max 2 ⌈((n + 1 : ℕ) : ℝ) ^ b⌉₊
  have hσ1 : 2 ≤ σ 1 := le_max_left 2 _
  have hmono : ∀ k ≥ 1, σ k ≤ σ (k + 1) := fun k _ ↦
    max_le_max_left 2 (Nat.ceil_mono
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_succ (k + 1)) hb_pos.le))
  have hrpow_tend : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ b)
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hb_pos).comp
      (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
  have htend : Filter.Tendsto σ Filter.atTop Filter.atTop := by
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    refine Filter.tendsto_atTop_mono (fun n ↦ ?_) hrpow_tend
    exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
  refine ⟨engelEvalInf σ, engelEvalInf_mem_Ioo hσ1 hmono htend,
    irrational_engelEvalInf hσ1 hmono htend, ?_⟩
  have hdig_ev : ∀ᶠ n in Filter.atTop, engelDigit n (engelEvalInf σ) = σ n := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact engelDigit_engelEvalInf hσ1 hmono htend hn
  rw [engelConvExp_eq_seqConvExp_of_irrational (engelEvalInf_mem_Ioo hσ1 hmono htend)
      (irrational_engelEvalInf hσ1 hmono htend),
    seqConvExp_congr_eventually hdig_ev]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt fun c hc ↦ ?_
    obtain ⟨s, hαs, hsc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hc
    have has_real : a < (s : ℝ) := by
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hα₀.trans hαs
      rw [← ha_ofReal, ← ENNReal.ofReal_coe_nnreal] at hαs
      exact (ENNReal.ofReal_lt_ofReal_iff hs_pos).mp hαs
    have hbs_gt : 1 < b * (s : ℝ) := by
      dsimp [b]; rwa [inv_mul_eq_div, one_lt_div ha_pos]
    have hp_sum : Summable (fun m : ℕ ↦ (m : ℝ) ^ (-(b * (s : ℝ)))) :=
      (Real.summable_nat_rpow (p := -(b * (s : ℝ)))).mpr (by linarith)
    have hp_shift : Summable (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) ^ (-(b * (s : ℝ)))) :=
      (summable_nat_add_iff 2).mpr hp_sum
    refine (seqConvExp_le_of_summable (s := s) ?_).trans_lt hsc
    refine hp_shift.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    have hlo : ((n + 2 : ℕ) : ℝ) ^ b ≤ (σ (n + 1) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
    calc
      (σ (n + 1) : ℝ) ^ (-(s : ℝ))
          ≤ (((n + 2 : ℕ) : ℝ) ^ b) ^ (-(s : ℝ)) :=
        rpow_le_rpow_of_nonpos (by positivity) hlo (neg_nonpos.mpr s.coe_nonneg)
      _ = ((n + 2 : ℕ) : ℝ) ^ (-(b * (s : ℝ))) := by
        rw [← Real.rpow_mul (by positivity), mul_neg]
  · refine le_iInf₂ fun s hs ↦ ?_
    by_contra! hlt
    have hsa_real : (s : ℝ) < a := by
      have hsa : ENNReal.ofReal (s : ℝ) < ENNReal.ofReal a := by
        rwa [ENNReal.ofReal_coe_nnreal, ha_ofReal]
      exact (ENNReal.ofReal_lt_ofReal_iff ha_pos).mp hsa
    have hbs_le : b * (s : ℝ) ≤ 1 := by
      dsimp [b]; rw [inv_mul_eq_div, div_le_one ha_pos]; exact hsa_real.le
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hrpow_tend.eventually_ge_atTop 2)
    have hs_shift : Summable (fun k : ℕ ↦ (σ (k + N + 1) : ℝ) ^ (-(s : ℝ))) := by
      simpa [Nat.add_right_comm] using (summable_nat_add_iff N).mpr hs
    have hmul_sum : Summable (fun k : ℕ ↦
        (2 : ℝ) ^ (s : ℝ) * (σ (k + N + 1) : ℝ) ^ (-(s : ℝ))) :=
      hs_shift.mul_left ((2 : ℝ) ^ (s : ℝ))
    have hp_shift : Summable (fun k : ℕ ↦ ((k + (N + 2) : ℕ) : ℝ) ^ (-(b * (s : ℝ)))) := by
      refine hmul_sum.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
      set m : ℕ := k + N + 1
      have hmN : N ≤ m := by omega
      have hr2 : 2 ≤ ((m + 1 : ℕ) : ℝ) ^ b := hN m hmN
      have hhi : (σ m : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) ^ b := by
        have hceil_lt : (⌈((m + 1 : ℕ) : ℝ) ^ b⌉₊ : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ b + 1 :=
          (Nat.ceil_lt_add_one (by positivity)).le
        have hmax_le : (σ m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ b + 1 := by
          dsimp [σ]
          rw [Nat.cast_max, Nat.cast_ofNat]
          exact max_le (by linarith) hceil_lt
        linarith
      have hpow_le : (2 * ((m + 1 : ℕ) : ℝ) ^ b) ^ (-(s : ℝ)) ≤ (σ m : ℝ) ^ (-(s : ℝ)) :=
        rpow_le_rpow_of_nonpos (by dsimp [σ]; positivity) hhi (neg_nonpos.mpr s.coe_nonneg)
      rw [Real.mul_rpow zero_le_two (by positivity), Real.rpow_neg zero_le_two,
        ← Real.rpow_mul (by positivity), mul_neg] at hpow_le
      have hm_eq : k + (N + 2) = m + 1 := by omega
      rw [hm_eq]
      have h2pos : 0 < (2 : ℝ) ^ (s : ℝ) := by positivity
      calc
        ((m + 1 : ℕ) : ℝ) ^ (-(b * (s : ℝ)))
            = (2 : ℝ) ^ (s : ℝ) * (((2 : ℝ) ^ (s : ℝ))⁻¹ *
                ((m + 1 : ℕ) : ℝ) ^ (-(b * (s : ℝ)))) := by
          rw [← mul_assoc, mul_inv_cancel₀ h2pos.ne', one_mul]
        _ ≤ (2 : ℝ) ^ (s : ℝ) * (σ m : ℝ) ^ (-(s : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow_le h2pos.le
    have hp_sum : Summable (fun m : ℕ ↦ (m : ℝ) ^ (-(b * (s : ℝ)))) :=
      (summable_nat_add_iff (N + 2)).mp hp_shift
    have hp_lt : -(b * (s : ℝ)) < -1 := (Real.summable_nat_rpow).mp hp_sum
    linarith

private lemma exists_irrational_engelConvExp_eq_top :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, Irrational x ∧ engelConvExp x = ⊤ := by
  let σ : ℕ → ℕ := fun n ↦ max 2 ⌈Real.log (n : ℝ)⌉₊
  have hσ1 : 2 ≤ σ 1 := le_max_left 2 _
  have hmono : ∀ k ≥ 1, σ k ≤ σ (k + 1) := fun k hk ↦ by
    refine max_le_max_left 2 (Nat.ceil_mono (Real.log_le_log ?_ ?_))
    · exact_mod_cast (by omega : 0 < k)
    · exact_mod_cast Nat.le_succ k
  have hlog_tend : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have htend : Filter.Tendsto σ Filter.atTop Filter.atTop := by
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    refine Filter.tendsto_atTop_mono (fun n ↦ ?_) hlog_tend
    exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
  refine ⟨engelEvalInf σ, engelEvalInf_mem_Ioo hσ1 hmono htend,
    irrational_engelEvalInf hσ1 hmono htend, ?_⟩
  have hdig_ev : ∀ᶠ n in Filter.atTop, engelDigit n (engelEvalInf σ) = σ n := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact engelDigit_engelEvalInf hσ1 hmono htend hn
  rw [engelConvExp_eq_seqConvExp_of_irrational (engelEvalInf_mem_Ioo hσ1 hmono htend)
      (irrational_engelEvalInf hσ1 hmono htend),
    seqConvExp_congr_eventually hdig_ev, seqConvExp_def, eq_top_iff]
  refine le_iInf₂ fun s hs ↦ False.elim ?_
  rcases eq_or_lt_of_le s.coe_nonneg with hs0 | hs_pos
  · have h1 : Summable (fun _ : ℕ ↦ (1 : ℝ)) := by
      simpa [← hs0] using hs
    exact zero_ne_one (tendsto_nhds_unique h1.tendsto_atTop_zero tendsto_const_nhds)
  · set c : ℝ := (2 * (s : ℝ))⁻¹
    have hc_pos : 0 < c := by positivity
    have hu_tend : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ c)
        Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hc_pos).comp
        (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (hu_tend.eventually_ge_atTop (max 2 (2 * (s : ℝ) + 1)))
    have hs_shift : Summable (fun k : ℕ ↦ (σ (k + N + 1) : ℝ) ^ (-(s : ℝ))) := by
      simpa [Nat.add_right_comm] using (summable_nat_add_iff N).mpr hs
    have hharm_shift : Summable (fun k : ℕ ↦ ((k + (N + 1) : ℕ) : ℝ)⁻¹) := by
      refine hs_shift.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
      set n : ℕ := k + N
      have hnN : N ≤ n := by omega
      set u : ℝ := ((n + 1 : ℕ) : ℝ) ^ c
      have hu_ge : max 2 (2 * (s : ℝ) + 1) ≤ u := hN n hnN
      have hu2 : 2 ≤ u := (le_max_left _ _).trans hu_ge
      have hu_lin : 2 * (s : ℝ) + 1 ≤ u := (le_max_right _ _).trans hu_ge
      have hu_pos : 0 < u := by linarith
      have hlog_u : Real.log u ≤ u :=
        (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
      have hlog_eq : Real.log ((n + 1 : ℕ) : ℝ) = 2 * (s : ℝ) * Real.log u := by
        have h := Real.log_rpow (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) c
        have hne : (2 * (s : ℝ)) ≠ 0 := by positivity
        dsimp [u, c] at h ⊢
        exact ((eq_inv_mul_iff_mul_eq₀ hne).mp h).symm
      have hlog_le_sq : Real.log ((n + 1 : ℕ) : ℝ) + 1 ≤ u ^ 2 := by
        have h1 : 2 * (s : ℝ) * Real.log u + 1 ≤ 2 * (s : ℝ) * u + 1 := by nlinarith
        have h2 : 2 * (s : ℝ) * u + 1 ≤ u * u := by nlinarith
        rw [hlog_eq, sq]
        linarith
      have hσ_le : (σ (n + 1) : ℝ) ≤ u ^ 2 := by
        have hlog_nonneg : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 n)
        have hceil_le : (⌈Real.log ((n + 1 : ℕ) : ℝ)⌉₊ : ℝ) ≤ u ^ 2 :=
          (Nat.ceil_lt_add_one hlog_nonneg).le.trans hlog_le_sq
        dsimp [σ]
        rw [Nat.cast_max, Nat.cast_ofNat]
        exact max_le (by nlinarith) hceil_le
      have hrpow_le : (u ^ 2) ^ (-(s : ℝ)) ≤ (σ (n + 1) : ℝ) ^ (-(s : ℝ)) :=
        rpow_le_rpow_of_nonpos (by dsimp [σ]; positivity) hσ_le (neg_nonpos.mpr s.coe_nonneg)
      have hu_pow_eq : (u ^ 2) ^ (-(s : ℝ)) = ((n + 1 : ℕ) : ℝ)⁻¹ := by
        have hc2 : c * (2 * -(s : ℝ)) = -1 := by
          dsimp [c]; field_simp
        rw [← Real.rpow_natCast u 2, Nat.cast_ofNat, ← Real.rpow_mul (by positivity),
          ← Real.rpow_mul (by positivity), hc2, Real.rpow_neg_one]
      have hidx : k + (N + 1) = n + 1 := by omega
      rw [hidx, ← hu_pow_eq]
      exact hrpow_le
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff (N + 1)).mp hharm_shift)

/-- Intermediate value property for `Real.engelConvExp`: for every $\alpha \in [0, \infty]$, there
exists an irrational number $x \in (0, 1)$ with `engelConvExp x = α`. -/
theorem exists_irrational_engelConvExp_eq (α : ℝ≥0∞) :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, Irrational x ∧ engelConvExp x = α := by
  rcases eq_or_ne α 0 with rfl | hα0
  · exact exists_irrational_engelConvExp_eq_zero
  · rcases eq_or_ne α ⊤ with rfl | hα_top
    · exact exists_irrational_engelConvExp_eq_top
    · exact exists_irrational_engelConvExp_eq_of_pos_ne_top (pos_iff_ne_zero.mpr hα0) hα_top

/-! ### 2. Uncountability and density of level sets -/

/-- For every $\alpha \in [0, \infty]$, the set of irrational numbers $x \in (0, 1)$ with
`engelConvExp x = α` is uncountable. -/
theorem uncountable_irrational_engelLevelSet (α : ℝ≥0∞) :
    ¬ ({x ∈ Set.Ioo (0 : ℝ) 1 | Irrational x ∧ engelConvExp x = α}).Countable := by
  obtain ⟨x₀, hx₀, hirr₀, hexp₀⟩ := exists_irrational_engelConvExp_eq α
  set d : ℕ → ℕ := fun n ↦ engelDigit n x₀
  have hd2 : ∀ n ≥ 1, 2 ≤ d n := (irrational_iff_forall_two_le_engelDigit hx₀).mp hirr₀
  have hd_mono : ∀ ⦃m n : ℕ⦄, 1 ≤ m → m ≤ n → d m ≤ d n :=
    engelDigit_mono_of_irrational hx₀ hirr₀
  have hd_tend : Filter.Tendsto d Filter.atTop Filter.atTop :=
    tendsto_engelDigit_atTop_of_irrational hx₀ hirr₀
  have hex_jump : ∀ N ≥ 1, ∃ n ≥ N, d n < d (n + 1) := by
    intro N hN
    by_contra! hconst_step
    have hconst : ∀ m ≥ N, d m = d N := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => rfl
      | succ k hk ih =>
        exact le_antisymm (ih ▸ hconst_step k hk) (ih ▸ hd_mono (hN.trans hk) (Nat.le_succ k))
    obtain ⟨M, hM⟩ := (Filter.tendsto_atTop_atTop.mp hd_tend) (d N + 1)
    have hge := hM (max N M) (le_max_right N M)
    rw [hconst (max N M) (le_max_left N M)] at hge
    omega
  let idx : ℕ → ℕ := fun k ↦
    Nat.recOn k (hex_jump 1 le_rfl).choose fun _ prev ↦
      (hex_jump (prev + 1) (Nat.le_add_left 1 prev)).choose
  have hidx_pos : ∀ k, 1 ≤ idx k := by
    intro k
    cases k with
    | zero => exact (hex_jump 1 le_rfl).choose_spec.1
    | succ k =>
      exact (Nat.le_add_left 1 (idx k)).trans
        (hex_jump (idx k + 1) (Nat.le_add_left 1 (idx k))).choose_spec.1
  have hidx_strict : StrictMono idx :=
    strictMono_nat_of_lt_succ fun k ↦
      (hex_jump (idx k + 1) (Nat.le_add_left 1 (idx k))).choose_spec.1
  have hidx_jump : ∀ k, d (idx k) < d (idx k + 1) := by
    intro k
    cases k with
    | zero => exact (hex_jump 1 le_rfl).choose_spec.2
    | succ k => exact (hex_jump (idx k + 1) (Nat.le_add_left 1 (idx k))).choose_spec.2
  let σ (ε : ℕ → Bool) (n : ℕ) : ℕ :=
    match (List.range (n + 1)).find? (fun m ↦ idx m == n) with
    | some m => d n + (if ε m then 1 else 0)
    | none => d n
  have hσ_lo : ∀ ε n, d n ≤ σ ε n := fun ε n ↦ by
    dsimp only [σ]
    rcases (List.range (n + 1)).find? (fun m ↦ idx m == n) with _ | m <;> simp
  have hσ_hi : ∀ ε n, σ ε n ≤ d n + 1 := fun ε n ↦ by
    dsimp only [σ]
    rcases (List.range (n + 1)).find? (fun m ↦ idx m == n) with _ | m <;> dsimp
    · omega
    · split_ifs <;> omega
  have hσ_idx : ∀ ε k, σ ε (idx k) = d (idx k) + (if ε k then 1 else 0) := fun ε k ↦ by
    dsimp only [σ]
    rcases hfind : (List.range (idx k + 1)).find? (fun m ↦ idx m == idx k) with _ | m
    · exfalso
      have hmem : k ∈ List.range (idx k + 1) :=
        List.mem_range.mpr (Nat.lt_succ_of_le (hidx_strict.id_le k))
      have hnone := (List.find?_eq_none.mp hfind) k hmem
      simp at hnone
    · have hbeq := List.find?_some hfind
      have hm : m = k := hidx_strict.injective (beq_iff_eq.mp hbeq)
      dsimp
      rw [hm]
  have hσ1 : ∀ ε, 2 ≤ σ ε 1 := fun ε ↦ (hd2 1 le_rfl).trans (hσ_lo ε 1)
  have hσ_mono : ∀ ε, ∀ n ≥ 1, σ ε n ≤ σ ε (n + 1) := fun ε n hn ↦ by
    refine le_trans ?_ (hσ_lo ε (n + 1))
    dsimp only [σ]
    rcases hfind : (List.range (n + 1)).find? (fun m ↦ idx m == n) with _ | m <;> dsimp
    · exact hd_mono hn (Nat.le_succ n)
    · have hbeq := List.find?_some hfind
      have hmn : idx m = n := beq_iff_eq.mp hbeq
      have hlt : d n < d (n + 1) := hmn ▸ hidx_jump m
      split_ifs <;> omega
  have hσ_tend : ∀ ε, Filter.Tendsto (σ ε) Filter.atTop Filter.atTop := fun ε ↦
    Filter.tendsto_atTop_mono (hσ_lo ε) hd_tend
  intro hcnt
  obtain ⟨e, he⟩ := hcnt.exists_eq_range ⟨x₀, hx₀, hirr₀, hexp₀⟩
  let ε : ℕ → Bool := fun k ↦ decide (engelDigit (idx k) (e k) = d (idx k))
  let x : ℝ := engelEvalInf (σ ε)
  have hx_mem : x ∈ Set.Ioo (0 : ℝ) 1 := engelEvalInf_mem_Ioo (hσ1 ε) (hσ_mono ε) (hσ_tend ε)
  have hx_irr : Irrational x := irrational_engelEvalInf (hσ1 ε) (hσ_mono ε) (hσ_tend ε)
  have hx_dig_ev : ∀ᶠ n in Filter.atTop, engelDigit n x = σ ε n := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact engelDigit_engelEvalInf (hσ1 ε) (hσ_mono ε) (hσ_tend ε) hn
  have hx_exp : engelConvExp x = α := by
    rw [engelConvExp_eq_seqConvExp_of_irrational hx_mem hx_irr,
      seqConvExp_congr_eventually hx_dig_ev,
      seqConvExp_eq_of_le_add_const 1 (fun n hn ↦ ( by decide : 1 ≤ 2).trans (hd2 n hn))
        (fun n _ ↦ hσ_lo ε n) (fun n _ ↦ hσ_hi ε n),
      ← engelConvExp_eq_seqConvExp_of_irrational hx₀ hirr₀, hexp₀]
  have hx_in : x ∈ {x ∈ Set.Ioo (0 : ℝ) 1 | Irrational x ∧ engelConvExp x = α} :=
    ⟨hx_mem, hx_irr, hx_exp⟩
  obtain ⟨k, hk⟩ := Set.mem_range.mp (he ▸ hx_in)
  have hdig_eq : engelDigit (idx k) (e k) = d (idx k) + (if ε k then 1 else 0) := by
    rw [hk]
    exact (engelDigit_engelEvalInf (hσ1 ε) (hσ_mono ε) (hσ_tend ε) (hidx_pos k)).trans
      (hσ_idx ε k)
  by_cases hdec : engelDigit (idx k) (e k) = d (idx k)
  · simp [ε, hdec] at hdig_eq
  · simp [ε, hdec] at hdig_eq

private lemma exists_irrational_engelConvExp_eq_dist_lt (α : ℝ≥0∞) {y : ℝ}
    (hy : y ∈ Set.Ioo (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w ∈ Set.Ioo (0 : ℝ) 1, Irrational w ∧ engelConvExp w = α ∧ dist w y < δ := by
  obtain ⟨x₀, hx₀, hirr₀, hexp₀⟩ := exists_irrational_engelConvExp_eq α
  have hlo_lt_hi : max (0 : ℝ) (y - δ / 2) < min 1 (y + δ / 2) :=
    max_lt (lt_min one_pos (by linarith [hy.1])) (lt_min (by linarith [hy.2]) (by linarith))
  obtain ⟨z, hirr_z, hz_lo, hz_hi⟩ := exists_irrational_btwn hlo_lt_hi
  have hz_Ioo : z ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨(le_max_left 0 _).trans_lt hz_lo, hz_hi.trans_le (min_le_left 1 _)⟩
  have hdist_zy : dist z y < δ / 2 := by
    rw [Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith [hz_hi.trans_le (min_le_right 1 (y + δ / 2))],
      by linarith [(le_max_right 0 (y - δ / 2)).trans_lt hz_lo]⟩
  have hpow_tend : Filter.Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  obtain ⟨m, hm1, hm_pow⟩ := ((Filter.eventually_ge_atTop 1).and
    (hpow_tend.eventually (gt_mem_nhds (half_pos hδ)))).exists
  obtain ⟨L_raw, hL_raw⟩ :=
    (Filter.tendsto_atTop_atTop.mp (tendsto_engelDigit_atTop_of_irrational hx₀ hirr₀))
      (engelDigit m z)
  set L : ℕ := max L_raw (m + 1)
  have hmL : m + 1 ≤ L := le_max_right _ _
  have hd_m_le_L : engelDigit m z ≤ engelDigit L x₀ := hL_raw L (le_max_left _ _)
  let σ : ℕ → ℕ := fun k ↦
    if k ≤ m then engelDigit k z else if k ≤ L then engelDigit L x₀ else engelDigit k x₀
  have hz_d2 : ∀ k ≥ 1, 2 ≤ engelDigit k z :=
    (irrational_iff_forall_two_le_engelDigit hz_Ioo).mp hirr_z
  have hz_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → engelDigit i z ≤ engelDigit j z :=
    engelDigit_mono_of_irrational hz_Ioo hirr_z
  have hx₀_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → engelDigit i x₀ ≤ engelDigit j x₀ :=
    engelDigit_mono_of_irrational hx₀ hirr₀
  have hσ1 : 2 ≤ σ 1 := by
    simp only [σ, hm1, ↓reduceIte]
    exact hz_d2 1 le_rfl
  have hσ_mono : ∀ k ≥ 1, σ k ≤ σ (k + 1) := by
    intro k hk
    dsimp [σ]
    split_ifs with hkm hk1m hk1L hkL
    · exact hz_mono hk (Nat.le_succ k)
    · have hkeq : k = m := by omega
      rwa [hkeq]
    · omega
    · omega
    · exact le_rfl
    · have hkeq : k = L := by omega
      rw [← hkeq]
      exact hx₀_mono hk (Nat.le_succ k)
    · omega
    · omega
    · exact hx₀_mono hk (Nat.le_succ k)
  have hσ_ev : ∀ᶠ k in Filter.atTop, σ k = engelDigit k x₀ := by
    filter_upwards [Filter.eventually_ge_atTop (L + 1)] with k hk
    dsimp only [σ]
    split_ifs <;> omega
  have hσ_tend : Filter.Tendsto σ Filter.atTop Filter.atTop :=
    (tendsto_engelDigit_atTop_of_irrational hx₀ hirr₀).congr' (hσ_ev.mono fun _ hk ↦ hk.symm)
  let w : ℝ := engelEvalInf σ
  have hw_Ioo : w ∈ Set.Ioo (0 : ℝ) 1 := engelEvalInf_mem_Ioo hσ1 hσ_mono hσ_tend
  have hw_irr : Irrational w := irrational_engelEvalInf hσ1 hσ_mono hσ_tend
  have hw_ev : ∀ᶠ k in Filter.atTop, engelDigit k w = engelDigit k x₀ := by
    filter_upwards [Filter.eventually_ge_atTop 1, hσ_ev] with k hk1 hk_eq
    exact (engelDigit_engelEvalInf hσ1 hσ_mono hσ_tend hk1).trans hk_eq
  have hw_exp : engelConvExp w = α :=
    (engelConvExp_eq_of_eventually_engelDigit_eq hw_Ioo hx₀ hw_ev).trans hexp₀
  let τ : Fin m → ℕ := fun i ↦ engelDigit (i.1 + 1) z
  have hτ1 : ∀ i : Fin m, 1 ≤ τ i := fun i ↦
    (by decide : 1 ≤ 2).trans (hz_d2 (i.1 + 1) (Nat.le_add_left 1 i.1))
  have hz_cyl : z ∈ engelCylinder m τ :=
    (mem_engelCylinder_iff_of_one_le hτ1).mpr ⟨hz_Ioo, fun _ ↦ rfl⟩
  have hw_cyl : w ∈ engelCylinder m τ := by
    refine (mem_engelCylinder_iff_of_one_le hτ1).mpr ⟨hw_Ioo, fun i ↦ ?_⟩
    rw [engelDigit_engelEvalInf hσ1 hσ_mono hσ_tend (Nat.le_add_left 1 i.1)]
    have him : i.1 + 1 ≤ m := by omega
    simp only [σ, τ, him, ↓reduceIte]
  have hcyl_bdd : Bornology.IsBounded (engelCylinder m τ) :=
    Metric.isBounded_Ioo (0 : ℝ) 1 |>.subset (engelCylinder_subset_Ioo m τ)
  have hdist_wz : dist w z ≤ (1 / 2 : ℝ) ^ m :=
    (Metric.dist_le_diam_of_mem hcyl_bdd hw_cyl hz_cyl).trans (diam_engelCylinder_le_two_pow m τ)
  refine ⟨w, hw_Ioo, hw_irr, hw_exp, ?_⟩
  linarith [dist_triangle w z y]

/-- For every $\alpha \in [0, \infty]$, the level set $\{x \in (0, 1) : \lambda(x) = \alpha\}$ is
dense in the open unit interval $(0, 1)$. -/
theorem dense_engelLevelSet (α : ℝ≥0∞) :
    Dense {x : Set.Ioo (0 : ℝ) 1 | engelConvExp (x : ℝ) = α} := by
  rw [Metric.dense_iff]
  intro y δ hδ
  obtain ⟨w, hw_Ioo, _, hw_exp, hdist⟩ :=
    exists_irrational_engelConvExp_eq_dist_lt α y.2 hδ
  refine ⟨⟨w, hw_Ioo⟩, ?_, hw_exp⟩
  rw [Metric.mem_ball, Subtype.dist_eq]
  exact hdist

/-- For every $\alpha \in [0, \infty]$, the closure in $\mathbb{R}$ of the level set
$\{x \in (0, 1) : \lambda(x) = \alpha\}$ equals $[0, 1]$. -/
theorem closure_engelLevelSet (α : ℝ≥0∞) :
    closure {x ∈ Set.Ioo (0 : ℝ) 1 | engelConvExp x = α} = Set.Icc 0 1 := by
  refine Set.Subset.antisymm
    (closure_minimal (fun _ hx ↦ Set.Ioo_subset_Icc_self hx.1) isClosed_Icc) ?_
  have hIoo_sub : Set.Ioo (0 : ℝ) 1 ⊆ closure {x ∈ Set.Ioo (0 : ℝ) 1 | engelConvExp x = α} := by
    intro y hy
    rw [Metric.mem_closure_iff]
    intro δ hδ
    obtain ⟨w, hw_Ioo, _, hw_exp, hdist⟩ :=
      exists_irrational_engelConvExp_eq_dist_lt α hy hδ
    exact ⟨w, ⟨hw_Ioo, hw_exp⟩, dist_comm y w ▸ hdist⟩
  simpa [closure_Ioo (zero_ne_one' ℝ)] using closure_minimal hIoo_sub isClosed_closure

/-- For every $\alpha \in [0, \infty]$, the level set $\{x \in (0, 1) : \lambda(x) = \alpha\}$ is
both uncountable and dense in $(0, 1)$. -/
theorem uncountable_and_dense_engelLevelSet (α : ℝ≥0∞) :
    ¬ ({x ∈ Set.Ioo (0 : ℝ) 1 | engelConvExp x = α}).Countable ∧
      Dense {x : Set.Ioo (0 : ℝ) 1 | engelConvExp (x : ℝ) = α} :=
  ⟨fun hcnt ↦ uncountable_irrational_engelLevelSet α
      (hcnt.mono fun _ hx ↦ by
        simp only [Set.mem_ofPred_eq] at hx ⊢
        exact ⟨hx.1, hx.2.2⟩),
    dense_engelLevelSet α⟩

/-! ### 3. Full box-counting dimension and everywhere discontinuity -/

/-- For every $\alpha \in [0, \infty]$, both the lower and upper box-counting dimensions of the
level set $\{x \in (0, 1) : \lambda(x) = \alpha\}$ equal $1$. -/
theorem boxDim_engelLevelSet (α : ℝ≥0∞) :
    Metric.lowerBoxDim {x ∈ Set.Ioo (0 : ℝ) 1 | engelConvExp x = α} = 1 ∧
      Metric.upperBoxDim {x ∈ Set.Ioo (0 : ℝ) 1 | engelConvExp x = α} = 1 := by
  refine ⟨?_, ?_⟩
  · rw [← Metric.lowerBoxDim_closure, closure_engelLevelSet, Metric.lowerBoxDim_Icc_zero_one]
  · rw [← Metric.upperBoxDim_closure, closure_engelLevelSet, Metric.upperBoxDim_Icc_zero_one]

/-- The restriction of `Real.engelConvExp` to the open unit interval $(0, 1)$ is discontinuous at
every point $z \in (0, 1)$. -/
theorem not_continuousAt_engelConvExp_subtype (z : Set.Ioo (0 : ℝ) 1) :
    ¬ ContinuousAt (fun x : Set.Ioo (0 : ℝ) 1 ↦ engelConvExp (x : ℝ)) z := by
  intro hc
  let γ : ℝ≥0∞ := if engelConvExp (z : ℝ) = 0 then 1 else 0
  have hγ_ne : engelConvExp (z : ℝ) ≠ γ := by
    dsimp [γ]; split_ifs with h0
    · simp [h0]
    · exact h0
  have hnhds : (fun x : Set.Ioo (0 : ℝ) 1 ↦ engelConvExp (x : ℝ)) ⁻¹' ({γ}ᶜ) ∈ 𝓝 z :=
    hc.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hγ_ne)
  obtain ⟨x, hx_compl, hx_eq⟩ :=
    (mem_closure_iff_nhds.mp (dense_engelLevelSet γ z)) _ hnhds
  exact hx_compl hx_eq

/-- For every $z \in (0, 1)$, `Real.engelConvExp` is not continuous within $(0, 1)$ at $z$. -/
theorem not_continuousWithinAt_engelConvExp {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ ContinuousWithinAt engelConvExp (Set.Ioo 0 1) z := by
  intro hc
  have hval : Filter.Tendsto (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) (𝓝 ⟨z, hz⟩)
      (𝓝[Set.Ioo 0 1] z) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      continuous_subtype_val.continuousAt (Filter.Eventually.of_forall fun x ↦ x.2)
  exact not_continuousAt_engelConvExp_subtype ⟨z, hz⟩ (hc.tendsto.comp hval)

/-- For every $z \in (0, 1)$, `Real.engelConvExp` is discontinuous at $z$. -/
theorem not_continuousAt_engelConvExp {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ ContinuousAt engelConvExp z :=
  fun hc ↦ not_continuousWithinAt_engelConvExp hz hc.continuousWithinAt

/-! ### 4. $G_\delta$ structure of superlevel sets -/

private lemma engelDigit_le_iff_exists_boundedTuple_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hirr : Irrational x) {n : ℕ} (hn : 2 ≤ n) (M : ℕ) :
    engelDigit n x ≤ M ↔
      ∃ σ ∈ engelBoundedTuples n M,
        x ∈ Set.Ioo (engelCylinderLeft n σ) (engelCylinderRight n σ) := by
  have hn_pos : 0 < n := by omega
  constructor
  · intro hd_le
    let σ : Fin n → ℕ := fun i ↦ engelDigit (i.1 + 1) x
    have hd2 : ∀ k ≥ 1, 2 ≤ engelDigit k x :=
      (irrational_iff_forall_two_le_engelDigit hx).mp hirr
    have hd_mono := engelDigit_mono_of_irrational hx hirr
    have hσ_bounds : ∀ i : Fin n, 2 ≤ σ i ∧ σ i ≤ M := fun i ↦
      ⟨hd2 (i.1 + 1) (Nat.le_add_left 1 i.1),
        (hd_mono (Nat.le_add_left 1 i.1) (by omega)).trans hd_le⟩
    have hσ_mono : Monotone σ := fun i j hij ↦
      hd_mono (Nat.le_add_left 1 i.1) (Nat.add_le_add_right hij 1)
    have hσ_adm : IsEngelAdmissibleFin n σ :=
      isEngelAdmissibleFin_iff.mpr ⟨fun i ↦ (hσ_bounds i).1, hσ_mono⟩
    have hx_cyl : x ∈ engelCylinder n σ :=
      (mem_engelCylinder_iff_of_one_le (fun i ↦ (by decide : 1 ≤ 2).trans (hσ_bounds i).1)).mpr
        ⟨hx, fun _ ↦ rfl⟩
    rw [engelCylinder_eq_Ico hn_pos hσ_adm, Set.mem_Ico] at hx_cyl
    have hx_ne_left : engelCylinderLeft n σ ≠ x := by
      obtain ⟨q, hq⟩ := exists_rat_eq_engelCylinderLeft n σ
      exact fun heq ↦ hirr ⟨q, hq.trans heq⟩
    exact ⟨σ, mem_engelBoundedTuples.mpr ⟨hσ_bounds, hσ_mono⟩,
      lt_of_le_of_ne hx_cyl.1 hx_ne_left, hx_cyl.2⟩
  · rintro ⟨σ, hσ_mem, hx_Ioo⟩
    obtain ⟨hσ_bounds, hσ_mono⟩ := mem_engelBoundedTuples.mp hσ_mem
    have hσ_adm : IsEngelAdmissibleFin n σ :=
      isEngelAdmissibleFin_iff.mpr ⟨fun i ↦ (hσ_bounds i).1, hσ_mono⟩
    have hx_cyl : x ∈ engelCylinder n σ := by
      rw [engelCylinder_eq_Ico hn_pos hσ_adm]
      exact Set.Ioo_subset_Ico_self hx_Ioo
    let ilast : Fin n := ⟨n - 1, Nat.sub_lt hn_pos zero_lt_one⟩
    have hdig : engelDigit n x = σ ilast := by
      simpa [ilast, Nat.sub_add_cancel (by omega : 1 ≤ n)] using
        ((mem_engelCylinder_iff.mp hx_cyl).2 ilast).2
    exact hdig ▸ (hσ_bounds ilast).2

private lemma engelDigit_le_floor_rpow_iff {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) {c : ℝ}
    (hc : 0 < c) :
    d ≤ ⌊(n : ℝ) ^ (c⁻¹)⌋₊ ↔ c ≤ Real.log (n : ℝ) / Real.log (d : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hlog_d_pos : 0 < Real.log (d : ℝ) := Real.log_pos hd_gt1
  rw [Nat.le_floor_iff (by positivity), ← Real.log_le_log_iff hd_pos (by positivity),
    Real.log_rpow hn_pos, inv_mul_eq_div, le_div_iff₀ hc, mul_comm, ← le_div_iff₀ hlog_d_pos]

/-- For every finite positive exponent $0 < \alpha < \infty$, the superlevel set
$\{x \in (0, 1) : \lambda(x) \ge \alpha\}$ is a $G_\delta$ subset of $\mathbb{R}$. -/
theorem isGδ_engelSuperlevelSet_real {α : ℝ≥0∞} (hα₀ : 0 < α) (hα_top : α ≠ ⊤) :
    IsGδ {x ∈ Set.Ioo (0 : ℝ) 1 | α ≤ engelConvExp x} := by
  set a : ℝ := α.toReal
  have ha_pos : 0 < a := ENNReal.toReal_pos hα₀.ne' hα_top
  have ha_ofReal : ENNReal.ofReal a = α := ENNReal.ofReal_toReal hα_top
  let k₀ : ℕ := ⌊1 / a⌋₊ + 1
  have hc_pos : ∀ k : ℕ, k₀ ≤ k → 0 < a - 1 / (k : ℝ) := by
    intro k hk
    have hk_gt : 1 / a < (k : ℝ) :=
      (Nat.lt_floor_add_one (1 / a)).trans_le (by exact_mod_cast hk)
    have hk_pos : (0 : ℝ) < (k : ℝ) := (div_pos one_pos ha_pos).trans hk_gt
    have hinv_lt : 1 / (k : ℝ) < a := (div_lt_iff₀ hk_pos).mpr
      ((div_lt_iff₀ ha_pos).mp hk_gt |>.trans_eq (mul_comm _ _))
    linarith
  let 𝕀 : Set ℝ := Set.Ioo (0 : ℝ) 1 ∩ ⋂ q : ℚ, ({(q : ℝ)} : Set ℝ)ᶜ
  have h𝕀_Gδ : IsGδ 𝕀 :=
    isOpen_Ioo.isGδ.inter (IsGδ.iInter_of_isOpen fun _ ↦ isOpen_compl_singleton)
  have hmem_𝕀 : ∀ x : ℝ, x ∈ 𝕀 ↔ x ∈ Set.Ioo (0 : ℝ) 1 ∧ Irrational x := by
    intro x
    simp only [𝕀, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Set.mem_singleton_iff,
      Irrational, Set.mem_range, not_exists]
    exact and_congr_right' ⟨fun h q hq ↦ h q hq.symm, fun h q hq ↦ h q hq.symm⟩
  let U : ℕ → ℕ → Set ℝ := fun k N ↦
    ⋃ (n : ℕ) (_ : N ≤ n),
      ⋃ σ ∈ engelBoundedTuples n ⌊(n : ℝ) ^ ((a - 1 / (k : ℝ))⁻¹)⌋₊,
        Set.Ioo (engelCylinderLeft n σ) (engelCylinderRight n σ)
  have hU_open : ∀ k N : ℕ, IsOpen (U k N) := fun _ _ ↦
    isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦
      isOpen_Ioo
  have hinter_Gδ :
      IsGδ (⋂ (k : {k : ℕ // k₀ ≤ k}) (N : {N : ℕ // 2 ≤ N}), U k.1 N.1) :=
    IsGδ.iInter fun k ↦ IsGδ.iInter_of_isOpen fun N ↦ hU_open k.1 N.1
  suffices heq :
      {x ∈ Set.Ioo (0 : ℝ) 1 | α ≤ engelConvExp x} =
        𝕀 ∩ ⋂ (k : {k : ℕ // k₀ ≤ k}) (N : {N : ℕ // 2 ≤ N}), U k.1 N.1 by
    rw [heq]
    exact h𝕀_Gδ.inter hinter_Gδ
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, hmem_𝕀, Set.mem_iInter, Subtype.forall]
  constructor
  · rintro ⟨hx, hαx⟩
    have hirr : Irrational x := by
      by_contra hrat
      rw [engelConvExp_of_not_irrational hx hrat] at hαx
      exact hα₀.not_ge hαx
    refine ⟨⟨hx, hirr⟩, fun k hk N hN ↦ ?_⟩
    set c : ℝ := a - 1 / (k : ℝ)
    have hc0 : 0 < c := hc_pos k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      have : 1 ≤ k₀ := Nat.le_add_left 1 _
      exact_mod_cast (by omega : 0 < k)
    have hca : c < a := by dsimp [c]; linarith [div_pos one_pos hk_pos]
    have hc_lt_lim :
        ENNReal.ofReal c <
          Filter.limsup
            (fun n : ℕ ↦ ENNReal.ofReal (Real.log n / Real.log (engelDigit n x)))
            Filter.atTop := by
      calc
        ENNReal.ofReal c < ENNReal.ofReal a := (ENNReal.ofReal_lt_ofReal_iff ha_pos).mpr hca
        _ = α := ha_ofReal
        _ ≤ engelConvExp x := hαx
        _ = _ := engelConvExp_eq_limsup_of_irrational hx hirr
    obtain ⟨n, hnN, hn_lt⟩ := Filter.frequently_atTop.mp
      (Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hc_lt_lim) N
    have hn2 : 2 ≤ n := hN.trans hnN
    have hc_le_div : c ≤ Real.log (n : ℝ) / Real.log (engelDigit n x : ℝ) := by
      by_contra! hgt
      exact hn_lt.not_ge (ENNReal.ofReal_le_ofReal hgt.le)
    have hd2 : 2 ≤ engelDigit n x :=
      (irrational_iff_forall_two_le_engelDigit hx).mp hirr n (by omega)
    have hd_le : engelDigit n x ≤ ⌊(n : ℝ) ^ (c⁻¹)⌋₊ :=
      (engelDigit_le_floor_rpow_iff hd2 hn2 hc0).mpr hc_le_div
    obtain ⟨σ, hσ_mem, hx_Ioo⟩ :=
      (engelDigit_le_iff_exists_boundedTuple_mem_Ioo hx hirr hn2 _).mp hd_le
    exact Set.mem_iUnion₂.mpr ⟨n, hnN, Set.mem_iUnion₂.mpr ⟨σ, hσ_mem, hx_Ioo⟩⟩
  · rintro ⟨⟨hx, hirr⟩, hU⟩
    refine ⟨hx, ?_⟩
    rw [engelConvExp_eq_limsup_of_irrational hx hirr]
    set L :=
      Filter.limsup
        (fun n : ℕ ↦ ENNReal.ofReal (Real.log n / Real.log (engelDigit n x))) Filter.atTop
    have hle_L : ∀ k : ℕ, k₀ ≤ k → ENNReal.ofReal (a - 1 / (k : ℝ)) ≤ L := by
      intro k hk
      by_contra! hlt
      obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt hlt)
      set N : ℕ := max N₁ 2
      have hmem := hU k hk N (le_max_right N₁ 2)
      simp only [U, Set.mem_iUnion, exists_prop] at hmem
      obtain ⟨n, hnN, σ, hσ_mem, hx_Ioo⟩ := hmem
      have hn2 : 2 ≤ n := (le_max_right N₁ 2).trans hnN
      have hd_le : engelDigit n x ≤ ⌊(n : ℝ) ^ ((a - 1 / (k : ℝ))⁻¹)⌋₊ :=
        (engelDigit_le_iff_exists_boundedTuple_mem_Ioo hx hirr hn2 _).mpr ⟨σ, hσ_mem, hx_Ioo⟩
      have hd2 : 2 ≤ engelDigit n x :=
        (irrational_iff_forall_two_le_engelDigit hx).mp hirr n (by omega)
      have hc_le_div :
          a - 1 / (k : ℝ) ≤ Real.log (n : ℝ) / Real.log (engelDigit n x : ℝ) :=
        (engelDigit_le_floor_rpow_iff hd2 hn2 (hc_pos k hk)).mp hd_le
      exact (hN₁ n ((le_max_left N₁ 2).trans hnN)).not_ge (ENNReal.ofReal_le_ofReal hc_le_div)
    have htend_a : Filter.Tendsto
        (fun m : ℕ ↦ ENNReal.ofReal (a - 1 / ((m + k₀ : ℕ) : ℝ))) Filter.atTop (𝓝 α) := by
      have hinv0 : Filter.Tendsto (fun m : ℕ ↦ 1 / ((m + k₀ : ℕ) : ℝ)) Filter.atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat k₀))).congr
          fun m ↦ (one_div _).symm
      have hsub : Filter.Tendsto (fun m : ℕ ↦ a - 1 / ((m + k₀ : ℕ) : ℝ)) Filter.atTop (𝓝 a) := by
        simpa using tendsto_const_nhds.sub hinv0
      simpa [Function.comp_def, ha_ofReal] using (ENNReal.continuous_ofReal.tendsto a).comp hsub
    exact le_of_tendsto htend_a (Filter.Eventually.of_forall fun m ↦ hle_L (m + k₀) (by omega))

/-- For every finite positive exponent $0 < \alpha < \infty$, the superlevel set
$\{x \in (0, 1) : \lambda(x) \ge \alpha\}$ is a $G_\delta$ subset of the subspace $(0, 1)$. -/
theorem isGδ_engelSuperlevelSet {α : ℝ≥0∞} (hα₀ : 0 < α) (hα_top : α ≠ ⊤) :
    IsGδ {x : Set.Ioo (0 : ℝ) 1 | α ≤ engelConvExp (x : ℝ)} := by
  have hpre :
      (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) ⁻¹' {x ∈ Set.Ioo (0 : ℝ) 1 | α ≤ engelConvExp x} =
        {x : Set.Ioo (0 : ℝ) 1 | α ≤ engelConvExp (x : ℝ)} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨x.2, h⟩⟩
  rw [← hpre]
  exact (isGδ_engelSuperlevelSet_real hα₀ hα_top).preimage continuous_subtype_val

/-! ### 5. Baire category dichotomy -/

private lemma residual_engelSuperlevelSet_of_pos_ne_top {β : ℝ≥0∞} (hβ₀ : 0 < β) (hβ_top : β ≠ ⊤) :
    {x : Set.Ioo (0 : ℝ) 1 | β ≤ engelConvExp (x : ℝ)} ∈ residual (Set.Ioo (0 : ℝ) 1) :=
  residual_of_dense_Gδ (isGδ_engelSuperlevelSet hβ₀ hβ_top)
    ((dense_engelLevelSet β).mono fun _ hx ↦ by
      simp only [Set.mem_ofPred_eq] at hx ⊢
      exact hx.symm.le)

/-- For every finite $\alpha < \infty$, the sublevel set
$\{x \in (0, 1) : \lambda(x) \le \alpha\}$ is meagre in $(0, 1)$, while the infinite-exponent level
set $\{x \in (0, 1) : \lambda(x) = \infty\}$ is residual in $(0, 1)$. -/
theorem isMeagre_engelSublevelSet_and_residual_top {α : ℝ≥0∞} (hα : α ≠ ⊤) :
    IsMeagre {x : Set.Ioo (0 : ℝ) 1 | engelConvExp (x : ℝ) ≤ α} ∧
      {x : Set.Ioo (0 : ℝ) 1 | engelConvExp (x : ℝ) = ⊤} ∈ residual (Set.Ioo (0 : ℝ) 1) := by
  refine ⟨?_, ?_⟩
  · have hβ₀ : 0 < α + 1 := by positivity
    have hβ_top : α + 1 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hα, ENNReal.one_ne_top⟩
    refine Filter.mem_of_superset (residual_engelSuperlevelSet_of_pos_ne_top hβ₀ hβ_top) ?_
    intro x hx hle
    simp only [Set.mem_ofPred_eq] at hx hle
    have hlt : α < α + 1 := ENNReal.lt_add_right hα one_ne_zero
    exact hlt.not_ge (hx.trans hle)
  · have hiInter :
        (⋂ N : ℕ, {x : Set.Ioo (0 : ℝ) 1 | ((N + 1 : ℕ) : ℝ≥0∞) ≤ engelConvExp (x : ℝ)}) ∈
          residual (Set.Ioo (0 : ℝ) 1) :=
      countable_iInter_mem.mpr fun N ↦
        residual_engelSuperlevelSet_of_pos_ne_top (by positivity) (ENNReal.natCast_ne_top (N + 1))
    refine Filter.mem_of_superset hiInter fun x hx ↦ ?_
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hx ⊢
    by_contra hne_top
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hne_top
    exact (hN.trans_le (Nat.cast_le.mpr (Nat.le_succ N))).not_ge (hx N)

/-- For every finite $\alpha < \infty$, the level set $\{x \in (0, 1) : \lambda(x) = \alpha\}$ is
meagre in $(0, 1)$. -/
theorem isMeagre_engelLevelSet {α : ℝ≥0∞} (hα : α ≠ ⊤) :
    IsMeagre {x : Set.Ioo (0 : ℝ) 1 | engelConvExp (x : ℝ) = α} :=
  (isMeagre_engelSublevelSet_and_residual_top hα).1.mono fun _ hx ↦ by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    exact hx.le

/-- For every $\alpha \in [0, \infty]$, the superlevel set
$\{x \in (0, 1) : \lambda(x) \ge \alpha\}$ is residual in $(0, 1)$. -/
theorem residual_engelSuperlevelSet (α : ℝ≥0∞) :
    {x : Set.Ioo (0 : ℝ) 1 | α ≤ engelConvExp (x : ℝ)} ∈ residual (Set.Ioo (0 : ℝ) 1) :=
  Filter.mem_of_superset (isMeagre_engelSublevelSet_and_residual_top ENNReal.zero_ne_top).2
    fun _ hx ↦ by
      simp only [Set.mem_ofPred_eq] at hx ⊢
      rw [hx]
      exact le_top

/-! ### 6. Edgar's packing–Baire lemma and full packing dimension -/

/-- Any subset $E \subseteq \mathbb{R}$ with packing dimension $\dim_{\mathrm{P}}(E) < 1$ is meagre
in $\mathbb{R}$. -/
theorem isMeagre_of_packingDim_lt_one {E : Set ℝ} (hE : Metric.packingDim E < 1) :
    IsMeagre E := by
  obtain ⟨s, hs_dim, hs1⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hE
  obtain ⟨t, hst, ht1⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hs1
  have hst_real : (s : ℝ) < (t : ℝ) := by exact_mod_cast hst
  have hout_lt : MeasureTheory.packingOuterMeasure (s : ℝ) E < 1 := by
    rw [Metric.packingOuterMeasure_of_packingDim_lt hs_dim]
    exact zero_lt_one
  rw [MeasureTheory.packingOuterMeasure_apply, iInf_lt_iff] at hout_lt
  obtain ⟨A, hA⟩ := hout_lt
  rw [iInf_lt_iff] at hA
  obtain ⟨hEA, hsum_lt⟩ := hA
  refine (isMeagre_iUnion fun n : ℕ ↦ ?_).mono hEA
  have hpre_ne_top : MeasureTheory.packingPreMeasure (s : ℝ) (closure (A n)) ≠ ⊤ := by
    rw [MeasureTheory.packingPreMeasure_closure]
    exact ((le_tsum (fun k ↦ MeasureTheory.packingPreMeasure (s : ℝ) (A k)) n).trans_lt
      (hsum_lt.trans ENNReal.one_lt_top)).ne
  have hpre_zero : MeasureTheory.packingPreMeasure (t : ℝ) (closure (A n)) = 0 :=
    MeasureTheory.packingPreMeasure_eq_zero_of_lt hst_real hpre_ne_top
  have hout_zero : MeasureTheory.packingOuterMeasure (t : ℝ) (closure (A n)) = 0 :=
    le_antisymm
      ((MeasureTheory.packingOuterMeasure_le_packingPreMeasure (t : ℝ) (closure (A n))).trans_eq
        hpre_zero)
      zero_le
  have hdimH_lt : dimH (closure (A n)) < 1 :=
    (Metric.dimH_le_packingDim (closure (A n))).trans_lt
      ((Metric.packingDim_le_of_packingOuterMeasure_eq_zero hout_zero).trans_lt ht1)
  have hint_empty : interior (closure (A n)) = ∅ := by
    rw [← Set.not_nonempty_iff_eq_empty]
    intro hne
    have hdim1 : dimH (closure (A n)) = 1 := by
      rw [Real.dimH_of_nonempty_interior hne, Module.finrank_self, Nat.cast_one]
    exact hdimH_lt.ne hdim1
  have hnd_cl : IsNowhereDense (closure (A n)) :=
    isClosed_closure.isNowhereDense_iff.mpr hint_empty
  exact (hnd_cl.mono subset_closure).isMeagre

/-- For any subset $E \subseteq \mathbb{R}$ with packing dimension $\dim_{\mathrm{P}}(E) < 1$, its
trace $\{x \in (0, 1) : x \in E\}$ is meagre in the subspace $(0, 1)$. -/
theorem isMeagre_subtype_Ioo_of_packingDim_lt_one {E : Set ℝ} (hE : Metric.packingDim E < 1) :
    IsMeagre {x : Set.Ioo (0 : ℝ) 1 | (x : ℝ) ∈ E} := by
  have hmE : Eᶜ ∈ residual ℝ := isMeagre_of_packingDim_lt_one hE
  obtain ⟨S, hSo, hSd, hSc, hS_sub⟩ := mem_residual_iff.mp hmE
  have hp := (isOpen_Ioo (a := (0 : ℝ)) (b := 1)).isOpenEmbedding_subtypeVal
  change ((Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) ⁻¹' E)ᶜ ∈ residual (Set.Ioo (0 : ℝ) 1)
  rw [← Set.preimage_compl, mem_residual_iff]
  refine ⟨(fun t : Set ℝ ↦ (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) ⁻¹' t) '' S, ?_, ?_,
    hSc.image _, ?_⟩
  · rintro _ ⟨t, htS, rfl⟩
    exact hp.continuous.isOpen_preimage t (hSo t htS)
  · rintro _ ⟨t, htS, rfl⟩
    exact (hSd t htS).preimage hp.isOpenMap
  · intro x hx
    refine hS_sub fun t htS ↦ hx ((Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ) ⁻¹' t) ⟨t, htS, rfl⟩

/-- For every $\alpha \in [0, \infty]$, the superlevel set
$\{x \in (0, 1) : \lambda(x) \ge \alpha\}$ has packing dimension $1$. -/
theorem packingDim_engelSuperlevelSet (α : ℝ≥0∞) :
    Metric.packingDim {x ∈ Set.Ioo (0 : ℝ) 1 | α ≤ engelConvExp x} = 1 := by
  set E : Set ℝ := {x ∈ Set.Ioo (0 : ℝ) 1 | α ≤ engelConvExp x}
  refine le_antisymm ?_ ?_
  · calc
      Metric.packingDim E ≤ Metric.packingDim (Set.Icc (0 : ℝ) 1) :=
        Metric.packingDim_mono fun _ hx ↦ Set.Ioo_subset_Icc_self hx.1
      _ = 1 := Metric.packingDim_Icc_zero_one
  · by_contra! hlt
    have : BaireSpace (Set.Ioo (0 : ℝ) 1) := isOpen_Ioo.baireSpace
    set R : Set (Set.Ioo (0 : ℝ) 1) := {x : Set.Ioo (0 : ℝ) 1 | α ≤ engelConvExp (x : ℝ)}
    have hRE : R = {x : Set.Ioo (0 : ℝ) 1 | (x : ℝ) ∈ E} := by
      ext x
      exact ⟨fun h ↦ ⟨x.2, h⟩, fun h ↦ h.2⟩
    have hm_R : IsMeagre R := hRE ▸ isMeagre_subtype_Ioo_of_packingDim_lt_one hlt
    have hm_R_compl : IsMeagre Rᶜ := by
      change Rᶜᶜ ∈ residual (Set.Ioo (0 : ℝ) 1)
      rw [compl_compl]
      exact residual_engelSuperlevelSet α
    have hm_univ : IsMeagre (Set.univ : Set (Set.Ioo (0 : ℝ) 1)) := by
      rw [← Set.union_compl_self R]
      exact hm_R.union hm_R_compl
    exact not_isMeagre_of_isOpen isOpen_univ ⟨⟨1 / 2, by norm_num⟩, Set.mem_univ _⟩ hm_univ

end Papers.arxiv_2104_13006

end
