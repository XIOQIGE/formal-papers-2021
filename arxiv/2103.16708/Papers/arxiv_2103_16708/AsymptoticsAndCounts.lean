module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caio Alves, Rodrigo Ribeiro, "Spread of
   Infection over P.A. random graphs with edge insertion", arXiv:2103.16708v1,
   https://arxiv.org/abs/2103.16708v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16708.Appendix
public import Papers.arxiv_2103_16708.DegreeTransitions
public import PaperLib.Probability.Concentration.SequentialChernoff

/-!
# Asymptotics, Expected Vertex Counts, Chernoff Bounds, and Degree-1 Lower Bound

Formalizes the regular-variation decay `f(t) log t → 0` (Lemma 3.1), expected vertex
count asymptotic `\mathbb{E} V_t(f) \sim f(t) t / (1 - \gamma)` (`bootstrap.tex:21`),
vertex-count Chernoff concentration bounds (`bootstrap.tex:94`), and the exponential lower bound on
the degree-`1` vertex count `N_t(1)` from Section 3 (`bootstrap.tex`)
of Alves and Ribeiro (`arXiv:2103.16708v1`), proved unconditionally under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_16708.tendsto_mul_log_nhds_zero`: `f(t) log t → 0` for `f ∈ RES(-γ)`
  satisfying `(S)`.
- `Papers.arxiv_2103_16708.tendsto_mul_self_atTop`,
  `Papers.arxiv_2103_16708.isEquivalent_div_rpow_neg`,
  `Papers.arxiv_2103_16708.tendsto_rpow_neg_one_sub_atTop`,
  `Papers.arxiv_2103_16708.isEquivalent_mul_nat_mul`: divergence of `f(t) t` and regular
  variation scaling relations.
- `Papers.arxiv_2103_16708.expected_paVertexCount_isEquivalent`,
  `Papers.arxiv_2103_16708.eventually_integral_paVertexCount_le`: asymptotic equivalence and
  upper bound for `𝔼[V_t(f)]`.
- `Papers.arxiv_2103_16708.measureReal_sum_Ico_paVertexStepInd_ge_le_exp_bennettRate`,
  `Papers.arxiv_2103_16708.measureReal_sum_Ico_paVertexStepInd_le_le_exp`,
  `Papers.arxiv_2103_16708.eventually_measureReal_paVertexCount_ge_le`: Chernoff bounds for
  vertex-step increments and `V_t(f)`.
- `Papers.arxiv_2103_16708.eventually_measureReal_paDegOneCard_lt_le_exp`,
  `Papers.arxiv_2103_16708.tendsto_measureReal_paDegOneCard_mul_ge_one`: exponential lower tail
  and w.h.p. lower bound for the degree-`1` vertex count `N_t(1)`.

## Source correspondence

- Lemma 3.1 (`bootstrap.tex:5-18`): `tendsto_mul_log_nhds_zero`.
- Expected vertex count (`bootstrap.tex:19-23`): `expected_paVertexCount_isEquivalent`,
  `eventually_integral_paVertexCount_le`.
- Vertex-count Chernoff bound (`bootstrap.tex:92-95`): `eventually_measureReal_paVertexCount_ge_le`.
- `bootstrap.tex:230, 239-241`: `eventually_measureReal_paDegOneCard_lt_le_exp`,
  `tendsto_measureReal_paDegOneCard_mul_ge_one`, `tendsto_rpow_neg_one_sub_atTop`.
-/

public section

noncomputable section

open Asymptotics Filter Finset MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2103_16708

/-! ### 1. Regular-variation decay and scaling asymptotics -/

private lemma sum_Ico_sub_succ (a : ℕ → ℝ) {m n : ℕ} (h : m ≤ n) :
    ∑ k ∈ Finset.Ico m n, (a (k + 1) - a k) = a n - a m := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]
    ring

private lemma sum_Ico_inv_add_one_ge {K m : ℕ} (hK : 2 ≤ K) (hm : 1 ≤ m) :
    Real.log (m : ℝ) - Real.log 2 ≤ ∑ s ∈ Finset.Ico K (K * m), 1 / ((s : ℝ) + 1) := by
  have hKm : K ≤ K * m := Nat.le_mul_of_pos_right K hm
  have hterm : ∀ s ∈ Finset.Ico K (K * m),
      Real.log ((s : ℝ) + 2) - Real.log ((s : ℝ) + 1) ≤ 1 / ((s : ℝ) + 1) := by
    intro s _
    have hs1 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
    have hs2 : (0 : ℝ) < (s : ℝ) + 2 := by positivity
    rw [← Real.log_div hs2.ne' hs1.ne']
    have hlog := Real.log_le_sub_one_of_pos (div_pos hs2 hs1)
    have hid : ((s : ℝ) + 2) / ((s : ℝ) + 1) - 1 = 1 / ((s : ℝ) + 1) := by
      field_simp [hs1.ne']
      ring
    linarith
  have hsum_le : ∑ s ∈ Finset.Ico K (K * m),
      (Real.log (((s + 1 : ℕ) : ℝ) + 1) - Real.log ((s : ℝ) + 1)) ≤
      ∑ s ∈ Finset.Ico K (K * m), 1 / ((s : ℝ) + 1) := by
    refine Finset.sum_le_sum fun s hs ↦ ?_
    have h := hterm s hs
    have hs_eq : ((s + 1 : ℕ) : ℝ) + 1 = (s : ℝ) + 2 := by push_cast; ring
    rw [hs_eq]
    exact h
  rw [sum_Ico_sub_succ (fun k : ℕ ↦ Real.log ((k : ℝ) + 1)) hKm] at hsum_le
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have htop : Real.log (K : ℝ) + Real.log (m : ℝ) ≤
      Real.log (((K * m : ℕ) : ℝ) + 1) := by
    rw [← Real.log_mul hK_pos.ne' hm_pos.ne']
    refine Real.log_le_log (mul_pos hK_pos hm_pos) ?_
    push_cast
    linarith
  have hbot : Real.log ((K : ℝ) + 1) ≤ Real.log 2 + Real.log (K : ℝ) := by
    rw [← Real.log_mul two_ne_zero hK_pos.ne']
    refine Real.log_le_log (by positivity) ?_
    have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  linarith

/-- If `f ∈ RES(-γ)` with `0 ≤ γ < 1` satisfies condition `(S)`, then `f(t) log t → 0` as
`t → +∞`. -/
theorem tendsto_mul_log_nhds_zero {f : ℝ → ℝ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hf : InRES f γ) (hS : SatisfiesCondS f) :
    Tendsto (fun t : ℝ ↦ f t * Real.log t) atTop (𝓝 0) := by
  have hf_edge : IsEdgeStepFn f := (inRES_iff.mp hf).1
  have hf_dec : DecreasesTo f 0 := (inRES_iff.mp hf).2.1
  have hf_rv : IsRegularlyVarying f (-γ) := (inRES_iff.mp hf).2.2
  rcases lt_or_eq_of_le hγ0 with hγ_pos | rfl
  · obtain ⟨ℓ, hℓ_meas, hℓ_sv, _, hℓ_rep⟩ :=
      karamata_representation hf_dec.measurable_clampOne hf.isRegularlyVarying_clampOne
    have hℓ₁_meas : Measurable (fun t : ℝ ↦ ℓ t * Real.log t) := hℓ_meas.mul Real.measurable_log
    have hℓ₁_sv : IsSlowlyVarying (fun t : ℝ ↦ ℓ t * Real.log t) :=
      hℓ_sv.mul isSlowlyVarying_log
    have hlim := slowlyVarying_rpow_neg_tendsto_zero hℓ₁_meas hℓ₁_sv hγ_pos
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    rw [← clampOne_eq_of_one_le (f := f) ht, hℓ_rep t ht_pos]
    ring
  · have hf_sv : IsSlowlyVarying f :=
      isRegularlyVarying_zero_iff.mp (by simpa only [neg_zero] using hf_rv)
    have h_anti : AntitoneOn f (Set.Ici 1) := (decreasesTo_iff.mp hf_dec).1
    have hsum : Summable (fun s : ℕ ↦ f ((s : ℝ) + 1) / ((s : ℝ) + 1)) :=
      satisfiesCondS_iff.mp hS
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htend := hsum.hasSum.tendsto_sum_nat
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
      (htend.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 8)))
    let K : ℕ := max 2 K₀
    have hK2 : 2 ≤ K := le_max_left 2 K₀
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    have htail : ∀ N : ℕ, K ≤ N →
        ∑ s ∈ Finset.Ico K N, f ((s : ℝ) + 1) / ((s : ℝ) + 1) ≤ ε / 8 := by
      intro N hKN
      have hNN : ∀ s : ℕ, 0 ≤ f ((s : ℝ) + 1) / ((s : ℝ) + 1) := fun s ↦
        div_nonneg (hf_edge.nonneg (by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]))
          (by positivity)
      have hsumN : ∑ s ∈ Finset.range N, f ((s : ℝ) + 1) / ((s : ℝ) + 1) ≤
          ∑' s : ℕ, f ((s : ℝ) + 1) / ((s : ℝ) + 1) :=
        hsum.sum_le_tsum (Finset.range N) fun s _ ↦ hNN s
      have hdist := hK₀ K (le_max_right 2 K₀)
      rw [Real.dist_eq, abs_lt] at hdist
      have hsplit : ∑ s ∈ Finset.range N, f ((s : ℝ) + 1) / ((s : ℝ) + 1) =
          (∑ s ∈ Finset.range K, f ((s : ℝ) + 1) / ((s : ℝ) + 1)) +
            ∑ s ∈ Finset.Ico K N, f ((s : ℝ) + 1) / ((s : ℝ) + 1) := by
        rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
          Finset.sum_Ico_consecutive _ (Nat.zero_le K) hKN]
      linarith
    have hratio : ∀ᶠ t : ℝ in atTop, (1 / 2 : ℝ) ≤ f ((K : ℝ) * t) / f t :=
      (hf_sv.tendsto_div hK_pos).eventually
        ((lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)).mono fun _ h ↦ h.le)
    obtain ⟨T, hT⟩ := eventually_atTop.mp hratio
    refine ⟨max 16 T, fun t ht ↦ ?_⟩
    have ht16 : 16 ≤ t := (le_max_left 16 T).trans ht
    have ht1 : 1 ≤ t := by linarith
    have htT : T ≤ t := (le_max_right 16 T).trans ht
    have hft_pos : 0 < f t := hf.pos_of_one_le ht1
    have hrat := hT t htT
    have hft_le : f t ≤ 2 * f ((K : ℝ) * t) := by
      have h := (le_div_iff₀ hft_pos).mp hrat
      linarith
    let m : ℕ := ⌊t⌋₊
    have hm1 : 1 ≤ m := Nat.floor_pos.mpr ht1
    have hm_lt : t < (m : ℝ) + 1 := Nat.lt_floor_add_one t
    have hm_le : (m : ℝ) ≤ t := Nat.floor_le (by linarith)
    have hm_half : t / 2 ≤ (m : ℝ) := by linarith
    have hlog_m : Real.log t - Real.log 2 ≤ Real.log (m : ℝ) := by
      rw [← Real.log_div (by linarith) two_ne_zero]
      exact Real.log_le_log (by linarith) hm_half
    have hlog_t16 : 4 * Real.log 2 ≤ Real.log t := by
      have h16 : Real.log (16 : ℝ) ≤ Real.log t := Real.log_le_log (by norm_num) ht16
      have hpow : (4 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (4 : ℕ)) := by
        rw [Real.log_pow]; norm_num
      rw [hpow, show (2 : ℝ) ^ (4 : ℕ) = 16 by norm_num]
      exact h16
    have hlog_half : (1 / 2 : ℝ) * Real.log t ≤
        ∑ s ∈ Finset.Ico K (K * m), 1 / ((s : ℝ) + 1) := by
      have h1 := sum_Ico_inv_add_one_ge hK2 hm1
      linarith
    have hK1 : 1 ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
    have hKt_ge1 : 1 ≤ (K : ℝ) * t := one_le_mul_of_one_le_of_one_le hK1 ht1
    have hKt_le : ∀ s ∈ Finset.Ico K (K * m),
        f ((K : ℝ) * t) / ((s : ℝ) + 1) ≤ f ((s : ℝ) + 1) / ((s : ℝ) + 1) := by
      intro s hs
      rw [Finset.mem_Ico] at hs
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      refine h_anti (show (1 : ℝ) ≤ (s : ℝ) + 1 by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)])
        hKt_ge1 ?_
      have hsm : (s : ℝ) + 1 ≤ (K : ℝ) * (m : ℝ) := by
        exact_mod_cast (by omega : s + 1 ≤ K * m)
      exact hsm.trans (mul_le_mul_of_nonneg_left hm_le hK_pos.le)
    have hfKt_nn : 0 ≤ f ((K : ℝ) * t) := hf_edge.nonneg (by linarith)
    have hprod_le : f ((K : ℝ) * t) * ((1 / 2 : ℝ) * Real.log t) ≤ ε / 8 := by
      calc f ((K : ℝ) * t) * ((1 / 2 : ℝ) * Real.log t)
          ≤ f ((K : ℝ) * t) * ∑ s ∈ Finset.Ico K (K * m), 1 / ((s : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hlog_half hfKt_nn
        _ = ∑ s ∈ Finset.Ico K (K * m), f ((K : ℝ) * t) / ((s : ℝ) + 1) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            ring
        _ ≤ ∑ s ∈ Finset.Ico K (K * m), f ((s : ℝ) + 1) / ((s : ℝ) + 1) :=
            Finset.sum_le_sum hKt_le
        _ ≤ ε / 8 := htail (K * m) (Nat.le_mul_of_pos_right K hm1)
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht1
    have hfinal : f t * Real.log t ≤ ε / 2 := by
      calc f t * Real.log t
          ≤ (2 * f ((K : ℝ) * t)) * Real.log t := mul_le_mul_of_nonneg_right hft_le hlog_nn
        _ = 4 * (f ((K : ℝ) * t) * ((1 / 2 : ℝ) * Real.log t)) := by ring
        _ ≤ 4 * (ε / 8) := by linarith
        _ = ε / 2 := by ring
    have hnonneg : 0 ≤ f t * Real.log t := mul_nonneg hft_pos.le hlog_nn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    exact hfinal.trans_lt (by linarith)

/-- For any `f ∈ RES(-γ)` with `γ < 1`, `f(t) * t → +∞` as `t → +∞`. -/
theorem tendsto_mul_self_atTop {f : ℝ → ℝ} {γ : ℝ} (hγ1 : γ < 1) (hf : InRES f γ) :
    Tendsto (fun t : ℝ ↦ f t * t) atTop atTop := by
  have hf_dec : DecreasesTo f 0 := (inRES_iff.mp hf).2.1
  obtain ⟨ℓ, hℓ_meas, hℓ_sv, _, hℓ_rep⟩ :=
    karamata_representation hf_dec.measurable_clampOne hf.isRegularlyVarying_clampOne
  have hlim := slowlyVarying_rpow_pos_tendsto_atTop hℓ_meas hℓ_sv (sub_pos.mpr hγ1)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  rw [← clampOne_eq_of_one_le (f := f) ht, hℓ_rep t ht_pos]
  calc t ^ (1 - γ) * ℓ t
      = t ^ (-γ + 1) * ℓ t := by rw [show 1 - γ = -γ + 1 by ring]
    _ = t ^ (-γ) * t ^ (1 : ℝ) * ℓ t := by rw [Real.rpow_add ht_pos]
    _ = t ^ (-γ) * ℓ t * t := by rw [Real.rpow_one]; ring

/-- Asymptotic equivalence `f(c * t) / f(t) ~ c ^ (-γ)` for `f ∈ RES(-γ)` and `c > 0`. -/
theorem isEquivalent_div_rpow_neg {f : ℝ → ℝ} {γ : ℝ} (hf : InRES f γ) {c : ℝ} (hc : 0 < c) :
    (fun t : ℝ ↦ f (c * t) / f t) ~[atTop] fun _ ↦ c ^ (-γ) :=
  (isEquivalent_const_iff_tendsto (Real.rpow_pos_of_pos hc (-γ)).ne').mpr
    ((inRES_iff.mp hf).2.2.tendsto_div hc)

/-- Ratio limit `(f(t) * t) / (f(c * t) * (c * t)) → c ^ (-(1 - γ))` for `f ∈ RES(-γ)` and
`c > 0`. -/
theorem tendsto_rpow_neg_one_sub_atTop {f : ℝ → ℝ} {γ : ℝ} (hf : InRES f γ) {c : ℝ}
    (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ (f t * t) / (f (c * t) * (c * t))) atTop (𝓝 (c ^ (-(1 - γ)))) := by
  have hdiv := (inRES_iff.mp hf).2.2.tendsto_div hc
  have hinv := hdiv.inv₀ (Real.rpow_pos_of_pos hc (-γ)).ne'
  have hmul := hinv.mul_const c⁻¹
  have hval : (c ^ (-γ))⁻¹ * c⁻¹ = c ^ (-(1 - γ)) := by
    rw [← Real.rpow_neg hc.le, neg_neg, ← Real.rpow_neg_one, ← Real.rpow_add hc]
    congr 1
    ring
  rw [hval] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop (max 1 (1 / c))] with t ht
  have ht1 : 1 ≤ t := (le_max_left 1 (1 / c)).trans ht
  have hct1 : 1 ≤ c * t := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp ((le_max_right 1 (1 / c)).trans ht)
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hft_ne : f t ≠ 0 := (hf.pos_of_one_le ht1).ne'
  have hfct_ne : f (c * t) ≠ 0 := (hf.pos_of_one_le hct1).ne'
  field_simp [hc.ne', ht_pos.ne', hft_ne, hfct_ne]

/-- Natural-number scaling equivalence `f(c * t) * (c * t) ~ c ^ (1 - γ) * (f(t) * t)` as
`t : ℕ → ∞` for `f ∈ RES(-γ)` and `c ≥ 1`. -/
theorem isEquivalent_mul_nat_mul {f : ℝ → ℝ} {γ : ℝ} (hf : InRES f γ) (c : ℕ) (hc : 0 < c) :
    (fun t : ℕ ↦ f ((c : ℝ) * (t : ℝ)) * ((c : ℝ) * (t : ℝ))) ~[atTop]
      (fun t : ℕ ↦ (c : ℝ) ^ (1 - γ) * (f (t : ℝ) * (t : ℝ))) := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have hdiv := ((inRES_iff.mp hf).2.2.tendsto_div hc_pos).comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun t : ℕ ↦
      (f ((c : ℝ) * (t : ℝ)) * ((c : ℝ) * (t : ℝ))) /
        ((c : ℝ) ^ (1 - γ) * (f (t : ℝ) * (t : ℝ)))) atTop (𝓝 1) := by
    have hmul := (hdiv.mul_const (c : ℝ)).div_const ((c : ℝ) ^ (1 - γ))
    have hval : (c : ℝ) ^ (-γ) * (c : ℝ) / (c : ℝ) ^ (1 - γ) = 1 := by
      conv_lhs =>
        arg 1; arg 2
        rw [← Real.rpow_one (c : ℝ)]
      rw [← Real.rpow_add hc_pos, neg_add_eq_sub, div_self (Real.rpow_pos_of_pos hc_pos _).ne']
    rw [hval] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    have hft_ne : f (t : ℝ) ≠ 0 := (hf.pos_of_one_le (by exact_mod_cast ht)).ne'
    have hcr_ne : (c : ℝ) ^ (1 - γ) ≠ 0 := (Real.rpow_pos_of_pos hc_pos _).ne'
    dsimp only [Function.comp_apply]
    field_simp [ht_pos.ne', hft_ne, hcr_ne]
  exact isEquivalent_of_tendsto_one hlim

/-! ### 2. Expected vertex count and Chernoff concentration for `V_t(f)` -/

/-- Exact asymptotic equivalence `𝔼[V_t(f)] ~ f(t) t / (1 - γ)` (`bootstrap.tex:21`) for
`f ∈ RES(-γ)` with `0 ≤ γ < 1`. -/
theorem expected_paVertexCount_isEquivalent {f : ℝ → ℝ} {γ : ℝ} (_hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hf : InRES f γ) :
    (fun t : ℕ ↦ ∫ ω, (paVertexCount t ω : ℝ) ∂(paLaw f)) ~[atTop]
      fun t : ℕ ↦ f (t : ℝ) * (t : ℝ) / (1 - γ) := by
  have hf_edge : IsEdgeStepFn f := (inRES_iff.mp hf).1
  have hf_dec : DecreasesTo f 0 := (inRES_iff.mp hf).2.1
  obtain ⟨ℓ, hℓ_meas, hℓ_sv, _, hℓ_rep⟩ :=
    karamata_representation hf_dec.measurable_clampOne hf.isRegularlyVarying_clampOne
  have hsum_eq := hℓ_sv.isEquivalent_sum_Icc_rpow_mul hℓ_meas (by linarith : -1 < -γ)
  have hS_equiv : (fun t : ℕ ↦ ∑ k ∈ Finset.Icc 1 t, clampOne f (k : ℝ)) ~[atTop]
      fun t : ℕ ↦ f (t : ℝ) * (t : ℝ) / (1 - γ) := by
    refine (hsum_eq.congr_left ?_).congr_right ?_
    · filter_upwards with t
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      exact (hℓ_rep (k : ℝ) hk_pos).symm
    · filter_upwards [eventually_ge_atTop 1] with t ht
      have ht1 : 1 ≤ (t : ℝ) := by exact_mod_cast ht
      have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
      rw [Real.rpow_add ht_pos, Real.rpow_one, mul_assoc, mul_comm (t : ℝ) (ℓ (t : ℝ)),
        ← mul_assoc, ← hℓ_rep (t : ℝ) ht_pos, clampOne_eq_of_one_le ht1,
        show -γ + 1 = 1 - γ by ring]
  have hR_top : Tendsto (fun t : ℕ ↦ f (t : ℝ) * (t : ℝ) / (1 - γ)) atTop atTop :=
    ((tendsto_mul_self_atTop hγ1 hf).comp tendsto_natCast_atTop_atTop).atTop_div_const
      (sub_pos.mpr hγ1)
  have hc_littleO : (fun _ : ℕ ↦ 1 - f 1) =o[atTop]
      fun t : ℕ ↦ f (t : ℝ) * (t : ℝ) / (1 - γ) :=
    isLittleO_const_left.mpr (Or.inr (tendsto_abs_atTop_atTop.comp hR_top))
  have hadd_equiv : (fun t : ℕ ↦ (∑ k ∈ Finset.Icc 1 t, clampOne f (k : ℝ)) + (1 - f 1)) ~[atTop]
      fun t : ℕ ↦ f (t : ℝ) * (t : ℝ) / (1 - γ) := by
    rw [IsEquivalent] at hS_equiv ⊢
    have hsum_lo := hS_equiv.add hc_littleO
    refine hsum_lo.congr_left ?_
    intro t
    simp only [Pi.sub_apply]
    ring
  refine hadd_equiv.congr_left ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  rw [integral_paVertexCount_eq f ht]
  have hrange : ∑ n ∈ Finset.range (t - 1), paStepProb f n =
      ∑ k ∈ Finset.Icc 2 t, clampOne f (k : ℝ) := by
    refine Finset.sum_nbij' (fun n ↦ n + 2) (fun k ↦ k - 2) ?_ ?_ ?_ ?_ ?_
    · intro n hn; rw [Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro n _; omega
    · intro k hk; rw [Finset.mem_Icc] at hk; omega
    · intro n _
      rw [paStepProb_eq_of_isEdgeStepFn hf_edge,
        clampOne_eq_of_one_le (by exact_mod_cast (by omega : 1 ≤ n + 2))]
      push_cast; ring_nf
  have hIcc : Finset.Icc 1 t = insert 1 (Finset.Icc 2 t) := by
    ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have h1_not : (1 : ℕ) ∉ Finset.Icc 2 t := by simp [Finset.mem_Icc]
  rw [hIcc, Finset.sum_insert h1_not, hrange, Nat.cast_one, clampOne_eq_of_one_le le_rfl]
  ring

private lemma eventually_integral_paVertexCount_le_factor {f : ℝ → ℝ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hf : InRES f γ) {c : ℝ} (hc : 1 < c) :
    ∀ᶠ t : ℕ in atTop,
      ∫ ω, (paVertexCount t ω : ℝ) ∂(paLaw f) ≤ c * (f (t : ℝ) * (t : ℝ) / (1 - γ)) := by
  have heq := expected_paVertexCount_isEquivalent hγ0 hγ1 hf
  have hR_top : Tendsto (fun t : ℕ ↦ f (t : ℝ) * (t : ℝ) / (1 - γ)) atTop atTop :=
    ((tendsto_mul_self_atTop hγ1 hf).comp tendsto_natCast_atTop_atTop).atTop_div_const
      (sub_pos.mpr hγ1)
  have hratio := (isEquivalent_iff_tendsto_one (hR_top.eventually_ne_atTop 0)).mp heq
  filter_upwards [hR_top.eventually_gt_atTop 0,
    hratio.eventually ((gt_mem_nhds hc).mono fun _ h ↦ h.le)] with t hpos hle
  exact (div_le_iff₀ hpos).mp hle

/-- Eventually `𝔼[V_t(f)] ≤ 5 / (4 * (1 - γ)) * (f(t) * t)` (`bootstrap.tex:21`). -/
theorem eventually_integral_paVertexCount_le {f : ℝ → ℝ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hf : InRES f γ) :
    ∀ᶠ t : ℕ in atTop,
      ∫ ω, (paVertexCount t ω : ℝ) ∂(paLaw f) ≤ 5 / (4 * (1 - γ)) * (f (t : ℝ) * (t : ℝ)) := by
  filter_upwards [eventually_integral_paVertexCount_le_factor hγ0 hγ1 hf
    (by norm_num : (1 : ℝ) < 5 / 4)] with t ht
  rw [show 5 / (4 * (1 - γ)) * (f (t : ℝ) * (t : ℝ)) =
    5 / 4 * (f (t : ℝ) * (t : ℝ) / (1 - γ)) by field_simp [(sub_pos.mpr hγ1).ne']]
  exact ht

private lemma integrable_exp_mul_sum_Ico_paVertexStepInd (f : ℝ → ℝ) (θ : ℝ) (a b : ℕ) :
    Integrable (fun ω ↦ Real.exp (θ * ∑ n ∈ Finset.Ico a b, paVertexStepInd n ω)) (paLaw f) := by
  have hS_meas : Measurable (fun ω ↦ ∑ n ∈ Finset.Ico a b, paVertexStepInd n ω) :=
    Finset.measurable_sum _ fun n _ ↦
      (measurable_paVertexStepInd n).mono (paFiltration.le (n + 1)) le_rfl
  refine Integrable.of_bound
    (Real.continuous_exp.measurable.comp (measurable_const.mul hS_meas)).aestronglyMeasurable
    (Real.exp (|θ| * ((b - a : ℕ) : ℝ))) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.mpr ?_
  have h0 : 0 ≤ ∑ n ∈ Finset.Ico a b, paVertexStepInd n ω :=
    Finset.sum_nonneg fun n _ ↦ (paVertexStepInd_mem_Icc n ω).1
  have hle : ∑ n ∈ Finset.Ico a b, paVertexStepInd n ω ≤ ((b - a : ℕ) : ℝ) := by
    calc ∑ n ∈ Finset.Ico a b, paVertexStepInd n ω
        ≤ ∑ _n ∈ Finset.Ico a b, (1 : ℝ) :=
          Finset.sum_le_sum fun n _ ↦ (paVertexStepInd_mem_Icc n ω).2
      _ = ((b - a : ℕ) : ℝ) := by simp [Nat.card_Ico]
  exact (mul_le_mul_of_nonneg_right (le_abs_self θ) h0).trans
    (mul_le_mul_of_nonneg_left hle (abs_nonneg θ))

/-- Upper-tail Bennett-rate Chernoff bound for vertex-step indicator sums on `Finset.Ico a b`. -/
theorem measureReal_sum_Ico_paVertexStepInd_ge_le_exp_bennettRate (f : ℝ → ℝ) (a b : ℕ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (paLaw f).real {ω | (1 + δ) * (∑ n ∈ Finset.Ico a b, paStepProb f n) ≤
        ∑ n ∈ Finset.Ico a b, paVertexStepInd n ω} ≤
      Real.exp (-(∑ n ∈ Finset.Ico a b, paStepProb f n) * bennettRate δ) := by
  let μ := ∑ n ∈ Finset.Ico a b, paStepProb f n
  let S : PAOmega → ℝ := fun ω ↦ ∑ n ∈ Finset.Ico a b, paVertexStepInd n ω
  let θ : ℝ := Real.log (1 + δ)
  have hθ : 0 ≤ θ := Real.log_nonneg (by linarith)
  have h1δ : 0 < 1 + δ := by linarith
  let c : ℝ := Real.exp (θ * ((1 + δ) * μ))
  have hc_pos : 0 < c := Real.exp_pos _
  have hsub : {ω | (1 + δ) * μ ≤ S ω} ⊆ {ω | c ≤ Real.exp (θ * S ω)} := fun ω hω ↦ by
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hθ)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω ↦ (Real.exp_pos (θ * S ω)).le)
    (integrable_exp_mul_sum_Ico_paVertexStepInd f θ a b) c
  have hmeas_le : c * (paLaw f).real {ω | (1 + δ) * μ ≤ S ω} ≤
      ∫ ω, Real.exp (θ * S ω) ∂(paLaw f) := by
    calc c * (paLaw f).real {ω | (1 + δ) * μ ≤ S ω}
        ≤ c * (paLaw f).real {ω | c ≤ Real.exp (θ * S ω)} :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsub) hc_pos.le
      _ ≤ ∫ ω, Real.exp (θ * S ω) ∂(paLaw f) := hmarkov
  have hmgf : ∫ ω, Real.exp (θ * S ω) ∂(paLaw f) ≤ Real.exp (μ * δ) := by
    rw [integral_exp_sum_Ico_paVertexStepInd]
    calc ∏ n ∈ Finset.Ico a b, (1 - paStepProb f n + paStepProb f n * Real.exp θ)
        ≤ ∏ n ∈ Finset.Ico a b, Real.exp (paStepProb f n * δ) := by
          refine Finset.prod_le_prod₀ (fun n _ ↦ ?_) (fun n _ ↦ ?_)
          · have hp0 : 0 ≤ paStepProb f n := paStepProb_nonneg f n
            have hp1 : paStepProb f n ≤ 1 := paStepProb_le_one f n
            linarith [mul_nonneg hp0 (Real.exp_pos θ).le]
          · have hexp : Real.exp θ = 1 + δ := Real.exp_log h1δ
            rw [hexp]
            have hlin : 1 - paStepProb f n + paStepProb f n * (1 + δ) =
                paStepProb f n * δ + 1 := by ring
            rw [hlin]
            exact Real.add_one_le_exp (paStepProb f n * δ)
      _ = Real.exp (∑ n ∈ Finset.Ico a b, paStepProb f n * δ) := (Real.exp_sum _ _).symm
      _ = Real.exp (μ * δ) := by rw [← Finset.sum_mul]
  have hdiv : (paLaw f).real {ω | (1 + δ) * μ ≤ S ω} ≤ Real.exp (μ * δ) / c :=
    (le_div_iff₀' hc_pos).mpr (hmeas_le.trans hmgf)
  refine hdiv.trans_eq ?_
  dsimp only [c]
  rw [← Real.exp_sub]
  congr 1
  rw [bennettRate_def]
  dsimp only [θ]
  ring

/-- Lower-tail quadratic Chernoff bound for vertex-step indicator sums on `Finset.Ico a b`. -/
theorem measureReal_sum_Ico_paVertexStepInd_le_le_exp (f : ℝ → ℝ) {a b : ℕ}
    (hμ : 0 < ∑ n ∈ Finset.Ico a b, paStepProb f n) {ε : ℝ} (hε : 0 ≤ ε) :
    (paLaw f).real {ω | ∑ n ∈ Finset.Ico a b, paVertexStepInd n ω ≤
        (∑ n ∈ Finset.Ico a b, paStepProb f n) - ε} ≤
      Real.exp (-ε ^ 2 / (2 * ∑ n ∈ Finset.Ico a b, paStepProb f n)) := by
  let μ := ∑ n ∈ Finset.Ico a b, paStepProb f n
  let S : PAOmega → ℝ := fun ω ↦ ∑ n ∈ Finset.Ico a b, paVertexStepInd n ω
  let u : ℝ := ε / μ
  have hu : 0 ≤ u := div_nonneg hε hμ.le
  let c : ℝ := Real.exp (-u * (μ - ε))
  have hc_pos : 0 < c := Real.exp_pos _
  have hsub : {ω | S ω ≤ μ - ε} ⊆ {ω | c ≤ Real.exp ((-u) * S ω)} := fun ω hω ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hω (neg_nonpos.mpr hu))
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω ↦ (Real.exp_pos ((-u) * S ω)).le)
    (integrable_exp_mul_sum_Ico_paVertexStepInd f (-u) a b) c
  have hmeas_le : c * (paLaw f).real {ω | S ω ≤ μ - ε} ≤
      ∫ ω, Real.exp ((-u) * S ω) ∂(paLaw f) := by
    calc c * (paLaw f).real {ω | S ω ≤ μ - ε}
        ≤ c * (paLaw f).real {ω | c ≤ Real.exp ((-u) * S ω)} :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsub) hc_pos.le
      _ ≤ ∫ ω, Real.exp ((-u) * S ω) ∂(paLaw f) := hmarkov
  have hmgf : ∫ ω, Real.exp ((-u) * S ω) ∂(paLaw f) ≤ Real.exp (-μ * u + μ * u ^ 2 / 2) := by
    rw [integral_exp_sum_Ico_paVertexStepInd]
    calc ∏ n ∈ Finset.Ico a b, (1 - paStepProb f n + paStepProb f n * Real.exp (-u))
        ≤ ∏ n ∈ Finset.Ico a b,
            Real.exp (-(paStepProb f n) * u + paStepProb f n * u ^ 2 / 2) := by
          refine Finset.prod_le_prod₀ (fun n _ ↦ ?_) (fun n _ ↦ ?_)
          · have hp0 : 0 ≤ paStepProb f n := paStepProb_nonneg f n
            have hp1 : paStepProb f n ≤ 1 := paStepProb_le_one f n
            linarith [mul_nonneg hp0 (Real.exp_pos (-u)).le]
          · exact one_sub_add_mul_exp_neg_le_exp (paStepProb_nonneg f n) hu
      _ = Real.exp (∑ n ∈ Finset.Ico a b,
            (-(paStepProb f n) * u + paStepProb f n * u ^ 2 / 2)) := (Real.exp_sum _ _).symm
      _ = Real.exp (-μ * u + μ * u ^ 2 / 2) := by
          congr 1
          simp only [neg_mul]
          rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
          simp only [← Finset.sum_mul, ← Finset.sum_div]
          dsimp only [μ]
  have hdiv : (paLaw f).real {ω | S ω ≤ μ - ε} ≤ Real.exp (-μ * u + μ * u ^ 2 / 2) / c :=
    (le_div_iff₀' hc_pos).mpr (hmeas_le.trans hmgf)
  refine hdiv.trans_eq ?_
  dsimp only [c]
  rw [← Real.exp_sub]
  congr 1
  dsimp only [u]
  change -μ * (ε / μ) + μ * (ε / μ) ^ 2 / 2 - -(ε / μ) * (μ - ε) = -ε ^ 2 / (2 * μ)
  field_simp [hμ.ne']
  ring

private lemma bennettRate_83_div_100_gt : (268 / 1000 : ℝ) < bennettRate (83 / 100) := by
  have hb := Real.exp_bound (x := (3 / 5 : ℝ)) (by norm_num) (n := 6) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 6, (3 / 5 : ℝ) ^ m / m.factorial) +
      |(3 / 5 : ℝ)| ^ 6 * ((Nat.succ 6 : ℝ) / ((Nat.factorial 6 : ℝ) * 6)) < 183 / 100 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hexp35 : Real.exp (3 / 5 : ℝ) < 183 / 100 := by
    linarith [(abs_le.mp hb).2]
  have hlog : (3 / 5 : ℝ) < Real.log (183 / 100) :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp35
  rw [bennettRate_def]
  linarith

private lemma measureReal_mono_ae' {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {s t : Set Ω} (h : ∀ᵐ ω ∂P, ω ∈ s → ω ∈ t) :
    P.real s ≤ P.real t :=
  ENNReal.toReal_mono (measure_ne_top P t) (measure_mono_ae h)

/-- Eventually `ℙ(V_t(f) ≥ 15 f(t) t / (8 (1 - γ))) ≤ exp (-𝔼[V_t(f)] / 4)`
(`bootstrap.tex:94`). -/
theorem eventually_measureReal_paVertexCount_ge_le {f : ℝ → ℝ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hf : InRES f γ) :
    ∀ᶠ t : ℕ in atTop,
      (paLaw f).real {ω | 15 * f (t : ℝ) * (t : ℝ) / (8 * (1 - γ)) ≤ (paVertexCount t ω : ℝ)} ≤
        Real.exp (-(∫ ω, (paVertexCount t ω : ℝ) ∂(paLaw f)) / 4) := by
  have heq := expected_paVertexCount_isEquivalent hγ0 hγ1 hf
  have hR_top : Tendsto (fun t : ℕ ↦ f (t : ℝ) * (t : ℝ) / (1 - γ)) atTop atTop :=
    ((tendsto_mul_self_atTop hγ1 hf).comp tendsto_natCast_atTop_atTop).atTop_div_const
      (sub_pos.mpr hγ1)
  have hE_top : Tendsto (fun t : ℕ ↦ ∫ ω, (paVertexCount t ω : ℝ) ∂(paLaw f)) atTop atTop :=
    heq.symm.tendsto_atTop hR_top
  filter_upwards [eventually_ge_atTop 1,
    eventually_integral_paVertexCount_le_factor hγ0 hγ1 hf (by norm_num : (1 : ℝ) < 101 / 100),
    hE_top.eventually_ge_atTop 100] with t ht1 hE_le hE100
  let μ := ∑ n ∈ Finset.range (t - 1), paStepProb f n
  have hE_eq : ∫ ω, (paVertexCount t ω : ℝ) ∂(paLaw f) = 1 + μ :=
    integral_paVertexCount_eq f ht1
  have hμ_eq : μ = (∫ ω, (paVertexCount t ω : ℝ) ∂(paLaw f)) - 1 := by linarith
  have hsub_ae : ∀ᵐ ω ∂(paLaw f),
      ω ∈ {ω | 15 * f (t : ℝ) * (t : ℝ) / (8 * (1 - γ)) ≤ (paVertexCount t ω : ℝ)} →
      ω ∈ {ω | (1 + (83 / 100 : ℝ)) * (∑ n ∈ Finset.Ico 0 (t - 1), paStepProb f n) ≤
        ∑ n ∈ Finset.Ico 0 (t - 1), paVertexStepInd n ω} := by
    filter_upwards [paLaw_validTraj f] with ω hω hge
    simp only [Nat.Ico_zero_eq_range] at hge ⊢
    change 15 * f (t : ℝ) * (t : ℝ) / (8 * (1 - γ)) ≤ (paVertexCount t ω : ℝ) at hge
    change (1 + (83 / 100 : ℝ)) * (∑ n ∈ Finset.range (t - 1), paStepProb f n) ≤
      ∑ n ∈ Finset.range (t - 1), paVertexStepInd n ω
    rw [hω.paVertexCount_eq_one_add_sum ht1] at hge
    have hbound : 1 + (1 + (83 / 100 : ℝ)) * μ ≤
        15 * f (t : ℝ) * (t : ℝ) / (8 * (1 - γ)) := by
      rw [hμ_eq]
      have h183 : 1 + (1 + (83 / 100 : ℝ)) * ((∫ ω, (paVertexCount t ω : ℝ) ∂(paLaw f)) - 1) ≤
          (183 / 100 : ℝ) * ∫ ω, (paVertexCount t ω : ℝ) ∂(paLaw f) := by linarith
      have hnonneg : 0 ≤ f (t : ℝ) * (t : ℝ) / (1 - γ) :=
        div_nonneg (mul_nonneg ((inRES_iff.mp hf).1.nonneg (by exact_mod_cast ht1))
          (Nat.cast_nonneg t)) (sub_pos.mpr hγ1).le
      calc 1 + (1 + (83 / 100 : ℝ)) * ((∫ ω, (paVertexCount t ω : ℝ) ∂(paLaw f)) - 1)
          ≤ (183 / 100 : ℝ) * ∫ ω, (paVertexCount t ω : ℝ) ∂(paLaw f) := h183
        _ ≤ (183 / 100 : ℝ) * ((101 / 100 : ℝ) * (f (t : ℝ) * (t : ℝ) / (1 - γ))) := by
            linarith
        _ ≤ (15 / 8 : ℝ) * (f (t : ℝ) * (t : ℝ) / (1 - γ)) := by
            nlinarith
        _ = 15 * f (t : ℝ) * (t : ℝ) / (8 * (1 - γ)) := by
            field_simp [(sub_pos.mpr hγ1).ne']
    linarith
  have hmono := measureReal_mono_ae' hsub_ae
  have hch := measureReal_sum_Ico_paVertexStepInd_ge_le_exp_bennettRate f 0 (t - 1)
    (by norm_num : (0 : ℝ) ≤ 83 / 100)
  refine (hmono.trans hch).trans (Real.exp_le_exp.mpr ?_)
  have hrate := bennettRate_83_div_100_gt
  have hμ_ge : (99 / 100 : ℝ) * (∫ ω, (paVertexCount t ω : ℝ) ∂(paLaw f)) ≤ μ := by
    rw [hμ_eq]; linarith
  have hprod : (∫ ω, (paVertexCount t ω : ℝ) ∂(paLaw f)) / 4 ≤ μ * bennettRate (83 / 100) := by
    have h1 : (∫ ω, (paVertexCount t ω : ℝ) ∂(paLaw f)) / 4 ≤
        (99 / 100 : ℝ) * (∫ ω, (paVertexCount t ω : ℝ) ∂(paLaw f)) * (268 / 1000 : ℝ) := by
      linarith
    have h2 : (99 / 100 : ℝ) * (∫ ω, (paVertexCount t ω : ℝ) ∂(paLaw f)) * (268 / 1000 : ℝ) ≤
        μ * bennettRate (83 / 100) :=
      mul_le_mul hμ_ge hrate.le (by norm_num) (by linarith)
    exact h1.trans h2
  change -(∑ n ∈ Finset.Ico 0 (t - 1), paStepProb f n) * bennettRate (83 / 100) ≤
    -(∫ ω, (paVertexCount t ω : ℝ) ∂(paLaw f)) / 4
  rw [Nat.Ico_zero_eq_range]
  linarith

/-! ### 3. Exponential lower bound on the degree-1 vertex count `N_t(1)` -/

private lemma paDegAboveExcess_self (m : ℕ) (ω : PAOmega) : paDegAboveExcess m m ω = 0 := by
  rw [paDegAboveExcess_def, Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self _), Finset.sum_empty]

private lemma condExp_indicator_eq_ae_of_eq_ae {Ω : Type*} {m₀ mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {A : Set Ω}
    (hA : MeasurableSet[m₀] A) {J g : Ω → ℝ}
    (hg_int : Integrable g P)
    (heq : J =ᵐ[P] A.indicator g) :
    P[J | m₀] =ᵐ[P] A.indicator (P[g | m₀]) := by
  have h1 := condExp_congr_ae (m := m₀) heq
  have h2 := condExp_indicator hg_int hA
  exact h1.trans h2

private def stoppedBox (B : ℕ → Set PAOmega) : ℕ → Set PAOmega
  | 0 => Set.univ
  | j + 1 => stoppedBox B j ∩ B j

private lemma stoppedBox_zero (B : ℕ → Set PAOmega) : stoppedBox B 0 = Set.univ := rfl

private lemma stoppedBox_succ (B : ℕ → Set PAOmega) (j : ℕ) :
    stoppedBox B (j + 1) = stoppedBox B j ∩ B j := rfl

private lemma stoppedBox_anti (B : ℕ → Set PAOmega) (j : ℕ) :
    stoppedBox B (j + 1) ⊆ stoppedBox B j :=
  Set.inter_subset_left

private lemma stoppedBox_anti_le {B : ℕ → Set PAOmega} {j k : ℕ} (h : j ≤ k) :
    stoppedBox B k ⊆ stoppedBox B j := by
  induction k, h using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ l _ ih => exact (stoppedBox_anti B l).trans ih

private lemma mem_stoppedBox_iff {B : ℕ → Set PAOmega} {k : ℕ} {ω : PAOmega} :
    ω ∈ stoppedBox B k ↔ ∀ j < k, ω ∈ B j := by
  induction k with
  | zero => simp [stoppedBox_zero]
  | succ k ih =>
    rw [stoppedBox_succ, Set.mem_inter_iff, ih]
    exact ⟨fun ⟨h1, h2⟩ j hj ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (h1 j)
      (by rintro rfl; exact h2),
      fun h ↦ ⟨fun j hj ↦ h j (Nat.lt_succ_of_lt hj), h k (Nat.lt_succ_self k)⟩⟩

private lemma mem_stoppedBox_of_lt {B : ℕ → Set PAOmega} {k j : ℕ} (hj : j < k) {ω : PAOmega}
    (hω : ω ∈ stoppedBox B k) : ω ∈ B j :=
  mem_stoppedBox_iff.mp hω j hj

/-- Exponential tail lower bound for `N_t(1)`: there exists `c > 0` such that eventually
`ℙ(N_t(1) < (1 / 64) f(t) t) ≤ exp (-c f(t) t)`. -/
theorem eventually_measureReal_paDegOneCard_lt_le_exp {f : ℝ → ℝ} {γ : ℝ} (_hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hf : InRES f γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in atTop,
      (paLaw f).real {ω | (paDegOneCard t ω : ℝ) < (1 / 64 : ℝ) * f (t : ℝ) * (t : ℝ)} ≤
        Real.exp (-c * f (t : ℝ) * (t : ℝ)) := by
  classical
  have hf_edge : IsEdgeStepFn f := (inRES_iff.mp hf).1
  have hf_dec : DecreasesTo f 0 := (inRES_iff.mp hf).2.1
  have hf_rv : IsRegularlyVarying f (-γ) := (inRES_iff.mp hf).2.2
  have hf_anti : AntitoneOn f (Set.Ici 1) := (decreasesTo_iff.mp hf_dec).1
  let c_L : ℝ := 9 / 3520
  let c_U : ℝ := (1 / 20 : ℝ) * bennettRate (1 / 2)
  let c_E : ℝ := 3 / 4400
  let c₀ : ℝ := min c_L (min c_U c_E)
  have hcL_pos : 0 < c_L := by norm_num
  have hcU_pos : 0 < c_U := mul_pos (by norm_num) (bennettRate_pos (by norm_num))
  have hcE_pos : 0 < c_E := by norm_num
  have hc₀_pos : 0 < c₀ := lt_min hcL_pos (lt_min hcU_pos hcE_pos)
  let c : ℝ := c₀ / 2
  have hc_pos : 0 < c := half_pos hc₀_pos
  refine ⟨c, hc_pos, ?_⟩
  have h1516 : (15 / 16 : ℝ) ^ (-γ) ≤ 16 / 15 := by
    rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num), inv_div]
    calc (16 / 15 : ℝ) ^ γ ≤ (16 / 15 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ1.le
      _ = 16 / 15 := Real.rpow_one _
  have hdiv_nat : Tendsto (fun t : ℕ ↦ f ((15 / 16 : ℝ) * (t : ℝ)) / f (t : ℝ)) atTop
      (𝓝 ((15 / 16 : ℝ) ^ (-γ))) :=
    (hf_rv.tendsto_div (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hft_top : Tendsto (fun t : ℕ ↦ f (t : ℝ) * (t : ℝ)) atTop atTop :=
    (tendsto_mul_self_atTop hγ1 hf).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 256,
    hdiv_nat.eventually ((gt_mem_nhds (h1516.trans_lt (by norm_num : (16 / 15 : ℝ) < 11 / 10))).mono
      fun _ h ↦ h.le),
    hft_top.eventually_ge_atTop (Real.log 3 / c)] with t ht256 hratio hft_log
  let n : ℕ := t / 16
  let m : ℕ := t - n
  have hn_pos : 1 ≤ n := by dsimp only [n]; omega
  have hm_ge1 : 1 ≤ m := by dsimp only [m, n]; omega
  have hm_le_t : m ≤ t := Nat.sub_le t n
  have hmn : m + n = t := by dsimp only [m, n]; omega
  have hm_real : (15 / 16 : ℝ) * (t : ℝ) ≤ (m : ℝ) := by
    have hn_le : (n : ℝ) ≤ (t : ℝ) / 16 :=
      (le_div_iff₀ (by norm_num : (0 : ℝ) < 16)).mpr (by exact_mod_cast Nat.div_mul_le_self t 16)
    have hm_cast : (m : ℝ) = (t : ℝ) - (n : ℝ) := by
      rw [Nat.cast_sub (Nat.div_le_self t 16)]
    linarith
  have hn_ge_real : (1 / 20 : ℝ) * (t : ℝ) ≤ (n : ℝ) := by
    have ht_lt : (t : ℝ) < 16 * ((n : ℝ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ t (by norm_num : 0 < 16)
    have ht_real : (256 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht256
    linarith
  have hn_le_real : (n : ℝ) ≤ (t : ℝ) / 16 :=
    (le_div_iff₀ (by norm_num : (0 : ℝ) < 16)).mpr (by exact_mod_cast Nat.div_mul_le_self t 16)
  have hm_real_ge1 : 1 ≤ (15 / 16 : ℝ) * (t : ℝ) := by
    have : (256 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht256
    linarith
  have hft_pos : 0 < f (t : ℝ) := hf.pos_of_one_le (by exact_mod_cast (by omega : 1 ≤ t))
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hf1516_le : f ((15 / 16 : ℝ) * (t : ℝ)) ≤ (11 / 10 : ℝ) * f (t : ℝ) :=
    (div_le_iff₀ hft_pos).mp hratio
  let μ_win : ℝ := ∑ j ∈ Finset.Ico (m - 1) (t - 1), paStepProb f j
  have hcard_win : #(Finset.Ico (m - 1) (t - 1)) = n := by rw [Nat.card_Ico]; omega
  have hj_bounds : ∀ j ∈ Finset.Ico (m - 1) (t - 1),
      f (t : ℝ) ≤ paStepProb f j ∧ paStepProb f j ≤ (11 / 10 : ℝ) * f (t : ℝ) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    rw [paStepProb_eq_of_isEdgeStepFn hf_edge]
    have hj_ge1 : 1 ≤ (j : ℝ) + 2 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
    have hj_le_t : (j : ℝ) + 2 ≤ (t : ℝ) := by exact_mod_cast (by omega : j + 2 ≤ t)
    have hj_ge_m : (15 / 16 : ℝ) * (t : ℝ) ≤ (j : ℝ) + 2 := by
      have : (m : ℝ) ≤ (j : ℝ) + 2 := by exact_mod_cast (by omega : m ≤ j + 2)
      exact hm_real.trans this
    exact ⟨hf_anti hj_ge1 ht_ge1 hj_le_t, (hf_anti hm_real_ge1 hj_ge1 hj_ge_m).trans hf1516_le⟩
  have hμ_win_ge : (1 / 20 : ℝ) * f (t : ℝ) * (t : ℝ) ≤ μ_win := by
    calc (1 / 20 : ℝ) * f (t : ℝ) * (t : ℝ)
        ≤ (n : ℝ) * f (t : ℝ) := by
          rw [mul_assoc, mul_comm (f (t : ℝ)) (t : ℝ), ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hn_ge_real hft_pos.le
      _ = ∑ _j ∈ Finset.Ico (m - 1) (t - 1), f (t : ℝ) := by simp [hcard_win]
      _ ≤ μ_win := Finset.sum_le_sum fun j hj ↦ (hj_bounds j hj).1
  have hμ_win_le : μ_win ≤ (11 / 160 : ℝ) * f (t : ℝ) * (t : ℝ) := by
    calc μ_win
        ≤ ∑ _j ∈ Finset.Ico (m - 1) (t - 1), ((11 / 10 : ℝ) * f (t : ℝ)) :=
          Finset.sum_le_sum fun j hj ↦ (hj_bounds j hj).2
      _ = (n : ℝ) * ((11 / 10 : ℝ) * f (t : ℝ)) := by simp [hcard_win]
      _ ≤ ((t : ℝ) / 16) * ((11 / 10 : ℝ) * f (t : ℝ)) :=
          mul_le_mul_of_nonneg_right hn_le_real (by positivity)
      _ = (11 / 160 : ℝ) * f (t : ℝ) * (t : ℝ) := by ring
  have hμ_win_pos : 0 < μ_win := lt_of_lt_of_le (by positivity) hμ_win_ge
  let E₁ : Set PAOmega :=
    {ω | ∑ j ∈ Finset.Ico (m - 1) (t - 1), paVertexStepInd j ω ≤
      (1 / 32 : ℝ) * f (t : ℝ) * (t : ℝ)}
  let E₂ : Set PAOmega :=
    {ω | (1 / 8 : ℝ) * f (t : ℝ) * (t : ℝ) ≤
      ∑ j ∈ Finset.Ico (m - 1) (t - 1), paVertexStepInd j ω}
  have hP_E₁ : (paLaw f).real E₁ ≤ Real.exp (-c_L * f (t : ℝ) * (t : ℝ)) := by
    let ε_L : ℝ := μ_win - (1 / 32 : ℝ) * f (t : ℝ) * (t : ℝ)
    have hεL_ge : (3 / 160 : ℝ) * f (t : ℝ) * (t : ℝ) ≤ ε_L := by dsimp only [ε_L]; linarith
    have hεL_nn : 0 ≤ ε_L := le_trans (by positivity) hεL_ge
    have hE₁_eq : E₁ = {ω | ∑ j ∈ Finset.Ico (m - 1) (t - 1), paVertexStepInd j ω ≤
        μ_win - ε_L} := by ext ω; simp only [E₁, ε_L]; ring_nf
    rw [hE₁_eq]
    refine (measureReal_sum_Ico_paVertexStepInd_le_le_exp f hμ_win_pos hεL_nn).trans ?_
    refine Real.exp_le_exp.mpr ?_
    have hnum : ((3 / 160 : ℝ) * f (t : ℝ) * (t : ℝ)) ^ 2 ≤ ε_L ^ 2 :=
      pow_le_pow_left₀ (by positivity) hεL_ge 2
    have hden : 0 < 2 * μ_win := by linarith
    have hdiv1 : ((3 / 160 : ℝ) * f (t : ℝ) * (t : ℝ)) ^ 2 /
        (2 * ((11 / 160 : ℝ) * f (t : ℝ) * (t : ℝ))) ≤
        ((3 / 160 : ℝ) * f (t : ℝ) * (t : ℝ)) ^ 2 / (2 * μ_win) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hden (by linarith)
    have hdiv2 : ((3 / 160 : ℝ) * f (t : ℝ) * (t : ℝ)) ^ 2 / (2 * μ_win) ≤
        ε_L ^ 2 / (2 * μ_win) :=
      div_le_div_of_nonneg_right hnum hden.le
    have hid : ((3 / 160 : ℝ) * f (t : ℝ) * (t : ℝ)) ^ 2 /
        (2 * ((11 / 160 : ℝ) * f (t : ℝ) * (t : ℝ))) = c_L * f (t : ℝ) * (t : ℝ) := by
      dsimp only [c_L]; field_simp [hft_pos.ne', ht_pos.ne']; ring
    have hneg : -c_L * f (t : ℝ) * (t : ℝ) = -(c_L * f (t : ℝ) * (t : ℝ)) := by ring
    change -ε_L ^ 2 / (2 * μ_win) ≤ -c_L * f (t : ℝ) * (t : ℝ)
    rw [neg_div, hneg]
    linarith [hdiv1.trans hdiv2]
  have hP_E₂ : (paLaw f).real E₂ ≤ Real.exp (-c_U * f (t : ℝ) * (t : ℝ)) := by
    have hE₂_sub : E₂ ⊆ {ω | (1 + (1 / 2 : ℝ)) * μ_win ≤
        ∑ j ∈ Finset.Ico (m - 1) (t - 1), paVertexStepInd j ω} := by
      intro ω hω
      change (1 / 8 : ℝ) * f (t : ℝ) * (t : ℝ) ≤
        ∑ j ∈ Finset.Ico (m - 1) (t - 1), paVertexStepInd j ω at hω
      change (1 + (1 / 2 : ℝ)) * μ_win ≤ ∑ j ∈ Finset.Ico (m - 1) (t - 1), paVertexStepInd j ω
      linarith
    have hch := measureReal_sum_Ico_paVertexStepInd_ge_le_exp_bennettRate f (m - 1) (t - 1)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    refine ((measureReal_mono hE₂_sub).trans hch).trans (Real.exp_le_exp.mpr ?_)
    have hbr_nn : 0 ≤ bennettRate (1 / 2) := (bennettRate_pos (by norm_num)).le
    have h1 : c_U * f (t : ℝ) * (t : ℝ) ≤ μ_win * bennettRate (1 / 2) := by
      dsimp only [c_U]
      calc (1 / 20 : ℝ) * bennettRate (1 / 2) * f (t : ℝ) * (t : ℝ)
          = ((1 / 20 : ℝ) * f (t : ℝ) * (t : ℝ)) * bennettRate (1 / 2) := by ring
        _ ≤ μ_win * bennettRate (1 / 2) := mul_le_mul_of_nonneg_right hμ_win_ge hbr_nn
    have hneg1 : -μ_win * bennettRate (1 / 2) = -(μ_win * bennettRate (1 / 2)) := by ring
    have hneg2 : -c_U * f (t : ℝ) * (t : ℝ) = -(c_U * f (t : ℝ) * (t : ℝ)) := by ring
    change -μ_win * bennettRate (1 / 2) ≤ -c_U * f (t : ℝ) * (t : ℝ)
    linarith
  let ℋ : ℕ → MeasurableSpace PAOmega := fun j ↦ paFiltration (m + j - 1)
  have hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1) := fun j ↦ paFiltration.mono (by omega)
  have hℋ_le : ∀ j, ℋ j ≤ (inferInstance : MeasurableSpace PAOmega) := fun j ↦
    paFiltration.le (m + j - 1)
  let B : ℕ → Set PAOmega := fun j ↦
    {ω | (paVertexCount (m + j) ω : ℝ) - (paVertexCount m ω : ℝ) ≤
        (1 / 8 : ℝ) * f (t : ℝ) * (t : ℝ) ∧
      (paDegAboveExcess m (m + j) ω : ℝ) ≤ (1 / 64 : ℝ) * f (t : ℝ) * (t : ℝ)}
  let A : ℕ → Set PAOmega := stoppedBox B
  have hB_meas : ∀ j, MeasurableSet[ℋ j] (B j) := fun j ↦ by
    have hV_mj : Measurable[ℋ j] (fun ω ↦ (paVertexCount (m + j) ω : ℝ)) :=
      (stronglyMeasurable_paVertexCount_real (by omega : m + j - 1 ≤ m + j - 1)).measurable
    have hV_m : Measurable[ℋ j] (fun ω ↦ (paVertexCount m ω : ℝ)) :=
      (stronglyMeasurable_paVertexCount_real (by omega : m - 1 ≤ m + j - 1)).measurable
    have hE_mj : Measurable[ℋ j] (fun ω ↦ (paDegAboveExcess m (m + j) ω : ℝ)) :=
      (stronglyMeasurable_paDegAboveExcess_real (by omega : m - 1 ≤ m + j - 1)
        (by omega : m + j - 1 ≤ m + j - 1)).measurable
    exact (measurableSet_le (hV_mj.sub hV_m) measurable_const).inter
      (measurableSet_le hE_mj measurable_const)
  have hA_meas : ∀ j, MeasurableSet[ℋ j] (A (j + 1)) := by
    intro j
    induction j with
    | zero =>
      rw [show A (0 + 1) = Set.univ ∩ B 0 from rfl]
      exact (@MeasurableSet.univ _ (ℋ 0)).inter (hB_meas 0)
    | succ k ih =>
      rw [show A (k + 1 + 1) = A (k + 1) ∩ B (k + 1) from rfl]
      exact ((hℋ_mono k) _ ih).inter (hB_meas (k + 1))
  let J : ℕ → PAOmega → ℝ := fun j ω ↦
    if ω ∈ A (j + 1) then
      min 1 (max 0 (((paDegAboveExcess m (m + j + 1) ω : ℝ) -
        (paDegAboveExcess m (m + j) ω : ℝ)) / 2))
    else 0
  have hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j) := fun j ↦ by
    have hm1 : Measurable[ℋ (j + 1)] (fun ω ↦ (paDegAboveExcess m (m + j + 1) ω : ℝ)) :=
      (stronglyMeasurable_paDegAboveExcess_real (by omega : m - 1 ≤ m + (j + 1) - 1)
        (by omega : m + j + 1 - 1 ≤ m + (j + 1) - 1)).measurable
    have hm0 : Measurable[ℋ (j + 1)] (fun ω ↦ (paDegAboveExcess m (m + j) ω : ℝ)) :=
      (stronglyMeasurable_paDegAboveExcess_real (by omega : m - 1 ≤ m + (j + 1) - 1)
        (by omega : m + j - 1 ≤ m + (j + 1) - 1)).measurable
    have hm_inner : Measurable[ℋ (j + 1)]
        (fun ω ↦ min (1 : ℝ) (max (0 : ℝ) (((paDegAboveExcess m (m + j + 1) ω : ℝ) -
          (paDegAboveExcess m (m + j) ω : ℝ)) / 2))) :=
      measurable_const.min (measurable_const.max ((hm1.sub hm0).div_const 2))
    have hA_m : MeasurableSet[ℋ (j + 1)] (A (j + 1)) := (hℋ_mono j) _ (hA_meas j)
    have hJ_eq : J j = (A (j + 1)).indicator
        (fun ω ↦ min (1 : ℝ) (max (0 : ℝ) (((paDegAboveExcess m (m + j + 1) ω : ℝ) -
          (paDegAboveExcess m (m + j) ω : ℝ)) / 2))) := by
      ext ω; dsimp only [J]; by_cases hω : ω ∈ A (j + 1) <;> simp [hω]
    rw [hJ_eq]
    exact (hm_inner.indicator hA_m).stronglyMeasurable
  have hJ01 : ∀ j, ∀ᵐ ω ∂(paLaw f), J j ω ∈ Set.Icc (0 : ℝ) 1 := fun j ↦
    ae_of_all _ fun ω ↦ by
      dsimp only [J]; split_ifs
      · exact ⟨le_min zero_le_one (le_max_left 0 _), min_le_left 1 _⟩
      · norm_num
  let p_E : ℝ := (3 / 40 : ℝ) * f (t : ℝ)
  let ε_E : ℝ := (1 / 20 : ℝ) * f (t : ℝ)
  have hpE_pos : 0 < p_E := by positivity
  have hεE_nn : 0 ≤ ε_E := by positivity
  have hcond_E : ∀ j < n, ∀ᵐ ω ∂(paLaw f), (paLaw f)[J j | ℋ j] ω ≤ p_E := by
    intro j _
    let g : PAOmega → ℝ := fun ω ↦
      ((paDegAboveExcess m (m + j + 1) ω : ℝ) - (paDegAboveExcess m (m + j) ω : ℝ)) / 2
    have hJ_ae : J j =ᵐ[paLaw f] (A (j + 1)).indicator g := by
      filter_upwards [paLaw_validTraj f] with ω hω
      dsimp only [J, g]
      by_cases hωA : ω ∈ A (j + 1)
      · rw [Set.indicator_of_mem hωA, ite_eq_left_iff.mpr fun hn ↦ absurd hωA hn]
        have hstep := hω.paDegAboveExcess_step_bound hm_ge1 (by omega : m ≤ m + j)
        have h0 : (0 : ℝ) ≤ (paDegAboveExcess m (m + j + 1) ω : ℝ) -
            (paDegAboveExcess m (m + j) ω : ℝ) :=
          sub_nonneg.mpr (Nat.cast_le.mpr hstep.1)
        have h2 : (paDegAboveExcess m (m + j + 1) ω : ℝ) -
            (paDegAboveExcess m (m + j) ω : ℝ) ≤ 2 := by
          have h1 := hstep.1; have hsub := hstep.2
          have hcast : (paDegAboveExcess m (m + j + 1) ω : ℝ) ≤
              (paDegAboveExcess m (m + j) ω : ℝ) + 2 := by exact_mod_cast (by omega :
            paDegAboveExcess m (m + j + 1) ω ≤ paDegAboveExcess m (m + j) ω + 2)
          linarith
        rw [max_eq_right (by linarith), min_eq_right (by linarith)]
      · rw [Set.indicator_of_notMem hωA, ite_eq_right_iff.mpr fun hp ↦ absurd hp hωA]
    have hg_meas : Measurable g := by
      have hm1 := (stronglyMeasurable_paDegAboveExcess_real (by omega : m - 1 ≤ m + j)
        (by omega : m + j + 1 - 1 ≤ m + j)).mono (paFiltration.le (m + j))
      have hm0 := (stronglyMeasurable_paDegAboveExcess_real (by omega : m - 1 ≤ m + j)
        (by omega : m + j - 1 ≤ m + j)).mono (paFiltration.le (m + j))
      exact (hm1.measurable.sub hm0.measurable).div_const 2
    have hg_int : Integrable g (paLaw f) := by
      refine Integrable.of_bound hg_meas.aestronglyMeasurable 1 ?_
      filter_upwards [paLaw_validTraj f] with ω hω
      have hstep := hω.paDegAboveExcess_step_bound hm_ge1 (by omega : m ≤ m + j)
      have h0 : 0 ≤ g ω := by
        dsimp only [g]; have := Nat.cast_le (α := ℝ).mpr hstep.1; linarith
      have h1 : g ω ≤ 1 := by
        dsimp only [g]
        have h1' := hstep.1; have h2' := hstep.2
        have hcast : (paDegAboveExcess m (m + j + 1) ω : ℝ) ≤
            (paDegAboveExcess m (m + j) ω : ℝ) + 2 := by exact_mod_cast (by omega :
          paDegAboveExcess m (m + j + 1) ω ≤ paDegAboveExcess m (m + j) ω + 2)
        linarith
      rw [Real.norm_of_nonneg h0]
      exact h1
    have hce_ind := condExp_indicator_eq_ae_of_eq_ae (hA_meas j) hg_int hJ_ae
    have hsmul : (paLaw f)[g | ℋ j] =ᵐ[paLaw f]
        fun ω ↦ (1 / 2 : ℝ) * (paLaw f)[fun ω' ↦ (paDegAboveExcess m (m + j + 1) ω' : ℝ) -
          (paDegAboveExcess m (m + j) ω' : ℝ) | paFiltration (m + j - 1)] ω := by
      have hgf : g = (1 / 2 : ℝ) • fun ω' ↦ (paDegAboveExcess m (m + j + 1) ω' : ℝ) -
          (paDegAboveExcess m (m + j) ω' : ℝ) := by
        ext ω; dsimp only [g, Pi.smul_apply, smul_eq_mul]; ring
      rw [hgf]
      exact condExp_smul (1 / 2 : ℝ) _ (ℋ j)
    have hinc := condExp_paDegAboveExcess_inc_le f hm_ge1 (by omega : m ≤ m + j)
    filter_upwards [hce_ind, hsmul, hinc, paLaw_validTraj f] with ω h1 h2 h3 hω
    rw [h1]
    by_cases hωA : ω ∈ A (j + 1)
    · rw [Set.indicator_of_mem hωA, h2]
      have hωB : ω ∈ B j := mem_stoppedBox_of_lt (Nat.lt_succ_self j) hωA
      have hsum_eq := hω.paDegAboveSum_eq_sub_add_paDegAboveExcess hm_ge1 (by omega : m ≤ m + j)
      have hsum_cast : (paDegAboveSum m (m + j) ω : ℝ) =
          ((paVertexCount (m + j) ω : ℝ) - (paVertexCount m ω : ℝ)) +
            (paDegAboveExcess m (m + j) ω : ℝ) := by
        have hV_le := hω.paVertexCount_mono hm_ge1 (by omega : m ≤ m + j)
        have hcast : (paDegAboveSum m (m + j) ω : ℝ) =
            ((paVertexCount (m + j) ω - paVertexCount m ω : ℕ) : ℝ) +
              (paDegAboveExcess m (m + j) ω : ℝ) := by exact_mod_cast hsum_eq
        rwa [Nat.cast_sub hV_le] at hcast
      have hsum_le : (paDegAboveSum m (m + j) ω : ℝ) ≤ (9 / 64 : ℝ) * f (t : ℝ) * (t : ℝ) := by
        rw [hsum_cast]; linarith [hωB.1, hωB.2]
      have hmj_ge : (15 / 16 : ℝ) * (t : ℝ) ≤ ((m + j : ℕ) : ℝ) :=
        hm_real.trans (by exact_mod_cast Nat.le_add_right m j)
      have hinv_le : 1 / ((m + j : ℕ) : ℝ) ≤ 16 / (15 * (t : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      have hinc_le : (paLaw f)[fun ω' ↦ (paDegAboveExcess m (m + j + 1) ω' : ℝ) -
          (paDegAboveExcess m (m + j) ω' : ℝ) | paFiltration (m + j - 1)] ω ≤
          (16 / (15 * (t : ℝ))) * ((9 / 64 : ℝ) * f (t : ℝ) * (t : ℝ)) :=
        h3.trans (mul_le_mul hinv_le hsum_le (Nat.cast_nonneg _) (by positivity))
      calc (1 / 2 : ℝ) * (paLaw f)[fun ω' ↦ (paDegAboveExcess m (m + j + 1) ω' : ℝ) -
            (paDegAboveExcess m (m + j) ω' : ℝ) | paFiltration (m + j - 1)] ω
          ≤ (1 / 2 : ℝ) * ((16 / (15 * (t : ℝ))) * ((9 / 64 : ℝ) * f (t : ℝ) * (t : ℝ))) :=
            mul_le_mul_of_nonneg_left hinc_le (by norm_num)
        _ = (3 / 40 : ℝ) * f (t : ℝ) := by field_simp [ht_pos.ne']; ring
    · rw [Set.indicator_of_notMem hωA]; exact hpE_pos.le
  let E₃ : Set PAOmega := {ω | (p_E + ε_E) * (n : ℝ) ≤ ∑ j ∈ Finset.range n, J j ω}
  have hP_E₃ : (paLaw f).real E₃ ≤ Real.exp (-c_E * f (t : ℝ) * (t : ℝ)) := by
    have hch := measureReal_sum_range_ge_le_exp_of_condExp_le hℋ_mono hℋ_le hJ_meas hJ01
      hpE_pos hεE_nn n hcond_E
    refine hch.trans (Real.exp_le_exp.mpr ?_)
    have hden_pos : 0 < 2 * p_E + 2 * ε_E / 3 := by positivity
    have hid : ((1 / 20 : ℝ) * (t : ℝ)) * ε_E ^ 2 / (2 * p_E + 2 * ε_E / 3) =
        c_E * f (t : ℝ) * (t : ℝ) := by
      dsimp only [p_E, ε_E, c_E]; field_simp [hft_pos.ne']; ring
    have hle : ((1 / 20 : ℝ) * (t : ℝ)) * ε_E ^ 2 / (2 * p_E + 2 * ε_E / 3) ≤
        (n : ℝ) * ε_E ^ 2 / (2 * p_E + 2 * ε_E / 3) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hn_ge_real (sq_nonneg _)) hden_pos.le
    have hneg1 : -(n : ℝ) * ε_E ^ 2 / (2 * p_E + 2 * ε_E / 3) =
        -((n : ℝ) * ε_E ^ 2 / (2 * p_E + 2 * ε_E / 3)) := by ring
    have hneg2 : -c_E * f (t : ℝ) * (t : ℝ) = -(c_E * f (t : ℝ) * (t : ℝ)) := by ring
    change -(n : ℝ) * ε_E ^ 2 / (2 * p_E + 2 * ε_E / 3) ≤ -c_E * f (t : ℝ) * (t : ℝ)
    linarith
  have hJ_ge_of_fail : ∀ ω : PAOmega, IsValidPATraj ω →
      (paVertexCount t ω : ℝ) - (paVertexCount m ω : ℝ) ≤ (1 / 8 : ℝ) * f (t : ℝ) * (t : ℝ) →
      (1 / 64 : ℝ) * f (t : ℝ) * (t : ℝ) ≤ (paDegAboveExcess m t ω : ℝ) →
      ω ∈ E₃ := by
    intro ω hω hV_le hE_ge
    have hJ_nn : ∀ j, 0 ≤ J j ω := fun j ↦ by
      dsimp only [J]; split_ifs
      · exact le_min zero_le_one (le_max_left 0 _)
      · exact le_rfl
    have hJ_telescope : ∀ k ≤ n, ω ∈ A k →
        ∑ j ∈ Finset.range k, J j ω = (paDegAboveExcess m (m + k) ω : ℝ) / 2 := by
      intro k hk hωA
      have hterm : ∀ j ∈ Finset.range k,
          J j ω = ((paDegAboveExcess m (m + (j + 1)) ω : ℝ) -
            (paDegAboveExcess m (m + j) ω : ℝ)) / 2 := by
        intro j hj
        rw [Finset.mem_range] at hj
        have hωAj1 : ω ∈ A (j + 1) := stoppedBox_anti_le hj hωA
        dsimp only [J]
        rw [ite_eq_left_iff.mpr fun hn ↦ absurd hωAj1 hn]
        have hstep := hω.paDegAboveExcess_step_bound hm_ge1 (by omega : m ≤ m + j)
        have h0 : 0 ≤ ((paDegAboveExcess m (m + j + 1) ω : ℝ) -
            (paDegAboveExcess m (m + j) ω : ℝ)) / 2 := by
          have := Nat.cast_le (α := ℝ).mpr hstep.1; linarith
        have h1 : ((paDegAboveExcess m (m + j + 1) ω : ℝ) -
            (paDegAboveExcess m (m + j) ω : ℝ)) / 2 ≤ 1 := by
          have h1' := hstep.1; have h2' := hstep.2
          have hcast : (paDegAboveExcess m (m + j + 1) ω : ℝ) ≤
              (paDegAboveExcess m (m + j) ω : ℝ) + 2 := by exact_mod_cast (by omega :
            paDegAboveExcess m (m + j + 1) ω ≤ paDegAboveExcess m (m + j) ω + 2)
          linarith
        rw [max_eq_right h0, min_eq_right h1, add_assoc]
      rw [Finset.sum_congr rfl hterm, ← Nat.Ico_zero_eq_range, ← Finset.sum_div,
        sum_Ico_sub_succ (fun j ↦ (paDegAboveExcess m (m + j) ω : ℝ)) (Nat.zero_le k),
        add_zero, paDegAboveExcess_self, Nat.cast_zero, sub_zero]
    have hpe_le : (p_E + ε_E) * (n : ℝ) ≤ (1 / 128 : ℝ) * f (t : ℝ) * (t : ℝ) := by
      have hpe : p_E + ε_E = (1 / 8 : ℝ) * f (t : ℝ) := by dsimp only [p_E, ε_E]; ring
      rw [hpe]
      calc (1 / 8 : ℝ) * f (t : ℝ) * (n : ℝ)
          ≤ (1 / 8 : ℝ) * f (t : ℝ) * ((t : ℝ) / 16) :=
            mul_le_mul_of_nonneg_left hn_le_real (by positivity)
        _ = (1 / 128 : ℝ) * f (t : ℝ) * (t : ℝ) := by ring
    change (p_E + ε_E) * (n : ℝ) ≤ ∑ j ∈ Finset.range n, J j ω
    by_cases hAn : ω ∈ A n
    · rw [hJ_telescope n le_rfl hAn, hmn]; linarith
    · have hex : ∃ k < n, ω ∉ B k := by
        by_contra hnot; push Not at hnot
        exact hAn (mem_stoppedBox_iff.mpr hnot)
      let k : ℕ := Nat.find hex
      have hk_spec : k < n ∧ ω ∉ B k := Nat.find_spec hex
      have hk_lt : k < n := hk_spec.1
      have hωAk : ω ∈ A k := mem_stoppedBox_iff.mpr fun j hj ↦
        by_contra fun hnot ↦ Nat.find_min hex hj ⟨hj.trans hk_lt, hnot⟩
      have hVk_le : (paVertexCount (m + k) ω : ℝ) - (paVertexCount m ω : ℝ) ≤
          (1 / 8 : ℝ) * f (t : ℝ) * (t : ℝ) := by
        have hmono : (paVertexCount (m + k) ω : ℝ) ≤ (paVertexCount t ω : ℝ) := by
          exact_mod_cast hω.paVertexCount_mono (by omega) (by omega)
        linarith
      have hEk_gt : (1 / 64 : ℝ) * f (t : ℝ) * (t : ℝ) < (paDegAboveExcess m (m + k) ω : ℝ) := by
        by_contra hnot; push Not at hnot; exact hk_spec.2 ⟨hVk_le, hnot⟩
      have hsum_ge : ∑ j ∈ Finset.range k, J j ω ≤ ∑ j ∈ Finset.range n, J j ω :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk_lt.le) fun j _ _ ↦ hJ_nn j
      rw [hJ_telescope k hk_lt.le hωAk] at hsum_ge
      linarith
  have hcover_ae : ∀ᵐ ω ∂(paLaw f),
      ω ∈ {ω | (paDegOneCard t ω : ℝ) < (1 / 64 : ℝ) * f (t : ℝ) * (t : ℝ)} →
      ω ∈ E₁ ∪ E₂ ∪ E₃ := by
    filter_upwards [paLaw_validTraj f] with ω hω hlt
    change (paDegOneCard t ω : ℝ) < (1 / 64 : ℝ) * f (t : ℝ) * (t : ℝ) at hlt
    simp only [Set.mem_union]
    by_cases hE₁ : ω ∈ E₁
    · exact Or.inl (Or.inl hE₁)
    by_cases hE₂ : ω ∈ E₂
    · exact Or.inl (Or.inr hE₂)
    refine Or.inr (hJ_ge_of_fail ω hω ?_ ?_)
    · change ¬ ((1 / 8 : ℝ) * f (t : ℝ) * (t : ℝ) ≤
        ∑ j ∈ Finset.Ico (m - 1) (t - 1), paVertexStepInd j ω) at hE₂
      rw [hω.paVertexCount_sub_eq_sum_Ico hm_ge1 hm_le_t]; linarith
    · change ¬ (∑ j ∈ Finset.Ico (m - 1) (t - 1), paVertexStepInd j ω ≤
        (1 / 32 : ℝ) * f (t : ℝ) * (t : ℝ)) at hE₁
      rw [← hω.paVertexCount_sub_eq_sum_Ico hm_ge1 hm_le_t] at hE₁
      have hdiff_le := hω.paVertexCount_sub_le_paDegOneCard_add_paDegAboveExcess hm_ge1 hm_le_t
      have hV_mono := hω.paVertexCount_mono hm_ge1 hm_le_t
      have hcast : ((paVertexCount t ω - paVertexCount m ω : ℕ) : ℝ) ≤
          (paDegOneCard t ω : ℝ) + (paDegAboveExcess m t ω : ℝ) := by exact_mod_cast hdiff_le
      rw [Nat.cast_sub hV_mono] at hcast
      linarith
  have hunion : (paLaw f).real
      {ω | (paDegOneCard t ω : ℝ) < (1 / 64 : ℝ) * f (t : ℝ) * (t : ℝ)} ≤
      (paLaw f).real E₁ + (paLaw f).real E₂ + (paLaw f).real E₃ := by
    have hm1 := measureReal_mono_ae' hcover_ae
    have hm2 := measureReal_union_le (E₁ ∪ E₂) E₃ (μ := paLaw f)
    have hm3 := measureReal_union_le E₁ E₂ (μ := paLaw f)
    linarith
  have hsum_exp : (paLaw f).real E₁ + (paLaw f).real E₂ + (paLaw f).real E₃ ≤
      3 * Real.exp (-c₀ * f (t : ℝ) * (t : ℝ)) := by
    have hft_nn : 0 ≤ f (t : ℝ) * (t : ℝ) := mul_nonneg hft_pos.le ht_pos.le
    have hle_exp : ∀ a : ℝ, c₀ ≤ a →
        Real.exp (-a * f (t : ℝ) * (t : ℝ)) ≤ Real.exp (-c₀ * f (t : ℝ) * (t : ℝ)) := by
      intro a ha
      refine Real.exp_le_exp.mpr ?_
      rw [show -a * f (t : ℝ) * (t : ℝ) = (-a) * (f (t : ℝ) * (t : ℝ)) by ring,
        show -c₀ * f (t : ℝ) * (t : ℝ) = (-c₀) * (f (t : ℝ) * (t : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_right (neg_le_neg ha) hft_nn
    have hL := hle_exp c_L (min_le_left _ _)
    have hU := hle_exp c_U ((min_le_right _ _).trans (min_le_left _ _))
    have hE := hle_exp c_E ((min_le_right _ _).trans (min_le_right _ _))
    linarith [hP_E₁, hP_E₂, hP_E₃]
  have h3_le : (3 : ℝ) ≤ Real.exp (c * f (t : ℝ) * (t : ℝ)) := by
    have hlog3 : Real.log 3 ≤ c * f (t : ℝ) * (t : ℝ) := by
      have hmul1 := mul_le_mul_of_nonneg_left hft_log hc_pos.le
      have hmul2 : c * (Real.log 3 / c) = Real.log 3 := mul_div_cancel₀ _ hc_pos.ne'
      linarith [show c * (f (t : ℝ) * (t : ℝ)) = c * f (t : ℝ) * (t : ℝ) by ring]
    calc (3 : ℝ) = Real.exp (Real.log 3) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (c * f (t : ℝ) * (t : ℝ)) := Real.exp_le_exp.mpr hlog3
  calc (paLaw f).real {ω | (paDegOneCard t ω : ℝ) < (1 / 64 : ℝ) * f (t : ℝ) * (t : ℝ)}
      ≤ (paLaw f).real E₁ + (paLaw f).real E₂ + (paLaw f).real E₃ := hunion
    _ ≤ 3 * Real.exp (-c₀ * f (t : ℝ) * (t : ℝ)) := hsum_exp
    _ ≤ Real.exp (c * f (t : ℝ) * (t : ℝ)) * Real.exp (-c₀ * f (t : ℝ) * (t : ℝ)) :=
        mul_le_mul_of_nonneg_right h3_le (Real.exp_pos _).le
    _ = Real.exp (-c * f (t : ℝ) * (t : ℝ)) := by
        rw [← Real.exp_add]; congr 1; dsimp only [c]; ring

/-- For every `r : ℕ`, `ℙ(N_{(r + 1) t}(1) ≥ (1 / 64) f(t) t) → 1` as `t → ∞`. -/
theorem tendsto_measureReal_paDegOneCard_mul_ge_one {f : ℝ → ℝ} {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hf : InRES f γ) (r : ℕ) :
    Tendsto (fun t : ℕ ↦ (paLaw f).real
      {ω | (1 / 64 : ℝ) * f (t : ℝ) * (t : ℝ) ≤ (paDegOneCard ((r + 1) * t) ω : ℝ)})
      atTop (𝓝 1) := by
  obtain ⟨c, hc_pos, htail⟩ := eventually_measureReal_paDegOneCard_lt_le_exp hγ0 hγ1 hf
  have hmul_top : Tendsto (fun t : ℕ ↦ (r + 1) * t) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ le_trans ha (Nat.le_mul_of_pos_left a
      (Nat.succ_pos r))⟩
  have htail_r := hmul_top.eventually htail
  have hscale : ∀ᶠ t : ℕ in atTop,
      f (t : ℝ) * (t : ℝ) ≤ f (((r + 1) * t : ℕ) : ℝ) * (((r + 1) * t : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · exact Eventually.of_forall fun t ↦ by simp
    · have hr1_gt : (1 : ℝ) < ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < r + 1)
      have hpow_gt : (1 : ℝ) < ((r + 1 : ℕ) : ℝ) ^ (1 - γ) :=
        Real.one_lt_rpow hr1_gt (sub_pos.mpr hγ1)
      have hdiv_lim := ((inRES_iff.mp hf).2.2.tendsto_div (by positivity :
        (0 : ℝ) < ((r + 1 : ℕ) : ℝ))).comp tendsto_natCast_atTop_atTop
      have hmul_lim : Tendsto (fun t : ℕ ↦
          (f (((r + 1 : ℕ) : ℝ) * (t : ℝ)) * (((r + 1 : ℕ) : ℝ) * (t : ℝ))) /
            (f (t : ℝ) * (t : ℝ))) atTop (𝓝 (((r + 1 : ℕ) : ℝ) ^ (1 - γ))) := by
        have h := hdiv_lim.mul_const ((r + 1 : ℕ) : ℝ)
        have hval : ((r + 1 : ℕ) : ℝ) ^ (-γ) * ((r + 1 : ℕ) : ℝ) =
            ((r + 1 : ℕ) : ℝ) ^ (1 - γ) := by
          conv_lhs => arg 2; rw [← Real.rpow_one ((r + 1 : ℕ) : ℝ)]
          rw [← Real.rpow_add (by positivity), neg_add_eq_sub]
        rw [hval] at h
        refine h.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with t ht
        have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
        have hft_ne : f (t : ℝ) ≠ 0 := (hf.pos_of_one_le (by exact_mod_cast ht)).ne'
        dsimp only [Function.comp_apply]
        field_simp [ht_pos.ne', hft_ne]
      filter_upwards [eventually_ge_atTop 1,
        hmul_lim.eventually ((lt_mem_nhds hpow_gt).mono fun _ h ↦ h.le)] with t ht hle
      have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
      have hft_pos : 0 < f (t : ℝ) := hf.pos_of_one_le (by exact_mod_cast ht)
      have h1 := (le_div_iff₀ (mul_pos hft_pos ht_pos)).mp hle
      push_cast at h1 ⊢
      linarith
  have hexp_lim : Tendsto (fun t : ℕ ↦
      Real.exp (-c * f (((r + 1) * t : ℕ) : ℝ) * (((r + 1) * t : ℕ) : ℝ))) atTop (𝓝 0) := by
    have hft_top : Tendsto (fun t : ℕ ↦
        f (((r + 1) * t : ℕ) : ℝ) * (((r + 1) * t : ℕ) : ℝ)) atTop atTop :=
      ((tendsto_mul_self_atTop hγ1 hf).comp tendsto_natCast_atTop_atTop).comp hmul_top
    have hneg : Tendsto (fun t : ℕ ↦
        -c * f (((r + 1) * t : ℕ) : ℝ) * (((r + 1) * t : ℕ) : ℝ)) atTop atBot := by
      have h := Filter.tendsto_neg_atTop_atBot.comp (hft_top.const_mul_atTop hc_pos)
      refine h.congr fun t ↦ ?_
      dsimp only [Function.comp_apply]
      ring
    exact Real.tendsto_exp_atBot.comp hneg
  have hcompl_lim : Tendsto (fun t : ℕ ↦ (paLaw f).real
      {ω | (paDegOneCard ((r + 1) * t) ω : ℝ) < (1 / 64 : ℝ) * f (t : ℝ) * (t : ℝ)})
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [htail_r, hscale] with t ht_tail ht_scale
    have hsub : {ω | (paDegOneCard ((r + 1) * t) ω : ℝ) < (1 / 64 : ℝ) * f (t : ℝ) * (t : ℝ)} ⊆
        {ω | (paDegOneCard ((r + 1) * t) ω : ℝ) <
          (1 / 64 : ℝ) * f (((r + 1) * t : ℕ) : ℝ) * (((r + 1) * t : ℕ) : ℝ)} := fun ω hω ↦ by
      change (paDegOneCard ((r + 1) * t) ω : ℝ) < (1 / 64 : ℝ) * f (t : ℝ) * (t : ℝ) at hω
      change (paDegOneCard ((r + 1) * t) ω : ℝ) <
        (1 / 64 : ℝ) * f (((r + 1) * t : ℕ) : ℝ) * (((r + 1) * t : ℕ) : ℝ)
      linarith
    exact (measureReal_mono hsub).trans ht_tail
  have hcompl_eq : (fun t : ℕ ↦ (paLaw f).real
      {ω | (1 / 64 : ℝ) * f (t : ℝ) * (t : ℝ) ≤ (paDegOneCard ((r + 1) * t) ω : ℝ)}) =
      fun t : ℕ ↦ 1 - (paLaw f).real
        {ω | (paDegOneCard ((r + 1) * t) ω : ℝ) < (1 / 64 : ℝ) * f (t : ℝ) * (t : ℝ)} := by
    ext t
    let S : Set PAOmega :=
      {ω | (1 / 64 : ℝ) * f (t : ℝ) * (t : ℝ) ≤ (paDegOneCard ((r + 1) * t) ω : ℝ)}
    have hS_meas : MeasurableSet S := by
      have hm : Measurable (fun ω ↦ (paDegOneCard ((r + 1) * t) ω : ℝ)) :=
        ((Measurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ))).comp
          ((measurable_paDegOneCard le_rfl).mono
            (paFiltration.le ((r + 1) * t - 1)) le_rfl))
      exact measurableSet_le measurable_const hm
    have hc_eq : Sᶜ =
        {ω | (paDegOneCard ((r + 1) * t) ω : ℝ) < (1 / 64 : ℝ) * f (t : ℝ) * (t : ℝ)} := by
      ext ω; simp [S, not_le]
    have hcompl := measureReal_compl hS_meas (μ := paLaw f)
    rw [probReal_univ, hc_eq] at hcompl
    change (paLaw f).real S = 1 - (paLaw f).real
      {ω | (paDegOneCard ((r + 1) * t) ω : ℝ) < (1 / 64 : ℝ) * f (t : ℝ) * (t : ℝ)}
    linarith
  rw [hcompl_eq]
  simpa using tendsto_const_nhds.sub hcompl_lim

end Papers.arxiv_2103_16708
