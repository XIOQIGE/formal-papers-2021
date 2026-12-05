module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lulu Fang, Lei Shang, Min Wu, "On upper and
   lower fast Knintchine spectra of continued fractions", arXiv:2110.00787,
   https://arxiv.org/abs/2110.00787. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_00787.Defs
public import Papers.arxiv_2110_00787.ProdSpectrum

import PaperLib.Algebra.ContinuedFractions.Evaluation
import PaperLib.Algebra.GeneralisedGaussKuzmin.GaussMap

/-!
# Lower Fast Khintchine Spectrum

Formalizes under standard Lean axioms the nonemptiness characterization, universal nonemptiness,
eventual product-growth Hausdorff dimension, and exact Hausdorff dimension of the lower fast
Khintchine set $\underline{E}(\psi)$ for Lulu Fang, Lei Shang, and Min Wu's paper on upper and
lower fast Khintchine spectra of continued fractions:

* `Papers.arxiv_2110_00787.lowerFastKhintchineSet_nonempty_iff`: characterization of
  nonemptiness of $\underline{E}(\psi)$ via liminf-equivalence to a positive non-decreasing
  sequence.
* `Papers.arxiv_2110_00787.lowerFastKhintchineSet_nonempty`: $\underline{E}(\psi)$ is always
  nonempty whenever $\psi(n) > 0$ and $\psi(n) / n \to \infty$.
* `Papers.arxiv_2110_00787.lowerFastKhintchineSet_subset_lowerLimsupProdSet`: inclusion of
  $\underline{E}(\psi)$ into the eventual product-growth set $\widehat{F}((1 - \varepsilon)\psi,
  e)$.
* `Papers.arxiv_2110_00787.dimH_lowerLimsupProdSet`: exact Hausdorff dimension
  $\dim_{\mathrm{H}} \widehat{F}(\psi, A) = (B + 1)^{-1}$.
* `Papers.arxiv_2110_00787.dimH_lowerFastKhintchineSet_le`,
  `Papers.arxiv_2110_00787.dimH_lowerFastKhintchineSet_ge`,
  `Papers.arxiv_2110_00787.dimH_lowerFastKhintchineSet`: exact Hausdorff dimension
  $\dim_{\mathrm{H}} \underline{E}(\psi) = (B + 1)^{-1}$.
-/

public section

open Filter Function GenContFract MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2110_00787

section Helpers

private lemma log_natCast_nonneg (n : ℕ) : (0 : ℝ) ≤ Real.log (n : ℝ) := by
  rcases n with _ | n
  · simp
  · exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos n)

private lemma liminf_ereal_add_eq_of_tendsto_zero {f g : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 0)) :
    liminf (fun n ↦ ((f n + g n : ℝ) : EReal)) atTop =
      liminf (fun n ↦ ((g n : ℝ) : EReal)) atTop := by
  have hle : ∀ {u v : ℕ → ℝ}, Tendsto u atTop (𝓝 0) →
      liminf (fun n ↦ ((v n : ℝ) : EReal)) atTop ≤
        liminf (fun n ↦ ((u n + v n : ℝ) : EReal)) atTop := by
    intro u v hu
    refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
    induction b with
    | bot => exact bot_le
    | top => exact absurd hb not_top_lt
    | coe r =>
      obtain ⟨s, hs1, hs2⟩ := EReal.exists_between_coe_real hb
      have hsr : 0 < s - r := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hs1)
      have hv_ev : ∀ᶠ n : ℕ in atTop, (s : EReal) < ((v n : ℝ) : EReal) :=
        eventually_lt_of_lt_liminf hs2
      have hu_ev : ∀ᶠ n : ℕ in atTop, -(s - r) < u n :=
        hu.eventually (lt_mem_nhds (by linarith))
      refine le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [hv_ev, hu_ev] with n hvn hun
      exact EReal.coe_le_coe_iff.mpr (by linarith [EReal.coe_lt_coe_iff.mp hvn])
  refine le_antisymm ?_ (hle hf)
  have hneg : Tendsto (fun n ↦ -f n) atTop (𝓝 0) := by simpa using hf.neg
  simpa only [neg_add_cancel_left] using hle hneg (v := fun n ↦ f n + g n)

private lemma liminf_ofReal_eq_one_iff {f : ℕ → ℝ} (hf : ∀ᶠ n : ℕ in atTop, 0 ≤ f n) :
    liminf (fun n ↦ ENNReal.ofReal (f n)) atTop = 1 ↔
      liminf (fun n ↦ ((f n : ℝ) : EReal)) atTop = 1 := by
  have hcoe : ∀ r : ℝ, 0 ≤ r → ((ENNReal.ofReal r : ℝ≥0∞) : EReal) = (r : EReal) := by
    intro r hr
    rw [ENNReal.ofReal_eq_coe_nnreal hr]
    rfl
  have heq : ((liminf (fun n ↦ ENNReal.ofReal (f n)) atTop : ℝ≥0∞) : EReal) =
      liminf (fun n ↦ ((f n : ℝ) : EReal)) atTop := by
    refine le_antisymm ?_ ?_
    · refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
      induction b with
      | bot => exact bot_le
      | top => exact absurd hb not_top_lt
      | coe r =>
        rcases le_or_gt r 0 with hr0 | hr0
        · refine le_liminf_of_le (by isBoundedDefault) ?_
          filter_upwards [hf] with n hn
          exact EReal.coe_le_coe_iff.mpr (hr0.trans hn)
        · rw [← hcoe r hr0.le, EReal.coe_ennreal_lt_coe_ennreal_iff] at hb
          refine le_liminf_of_le (by isBoundedDefault) ?_
          filter_upwards [eventually_lt_of_lt_liminf hb] with n hn
          exact EReal.coe_le_coe_iff.mpr
            (((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr0.le).mp hn).le)
    · refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
      induction b with
      | bot => exact bot_le
      | top => exact absurd hb not_top_lt
      | coe r =>
        rcases le_or_gt r 0 with hr0 | hr0
        · exact (EReal.coe_le_coe_iff.mpr hr0).trans (EReal.coe_ennreal_nonneg _)
        · rw [← hcoe r hr0.le, EReal.coe_ennreal_le_coe_ennreal_iff]
          refine le_liminf_of_le (by isBoundedDefault) ?_
          filter_upwards [eventually_lt_of_lt_liminf hb] with n hn
          exact ENNReal.ofReal_le_ofReal (EReal.coe_lt_coe_iff.mp hn).le
  rw [← heq, ← EReal.coe_ennreal_one]
  exact ⟨fun h ↦ by rw [h], fun h ↦ le_antisymm
    (EReal.coe_ennreal_le_coe_ennreal_iff.mp h.le)
    (EReal.coe_ennreal_le_coe_ennreal_iff.mp h.ge)⟩

private lemma one_le_cfDigit_of_mem_lowerFastKhintchineSet {ψ : ℕ → ℝ} {x : ℝ}
    (hdiv : Tendsto (fun n : ℕ ↦ ψ n / n) atTop atTop)
    (hx : x ∈ lowerFastKhintchineSet ψ) :
    ∀ k : ℕ, 1 ≤ k → 1 ≤ cfDigit x k := by
  rw [mem_lowerFastKhintchineSet_iff] at hx
  obtain ⟨hx01, hlim⟩ := hx
  intro k hk
  by_contra hlt
  have hzero : cfDigit x k = 0 := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hgm0 : gaussMap^[m] x = 0 := by
    have hmem := GenContFract.iterate_gaussMap_mem_Ico (Ioo_subset_Ico_self hx01) m
    by_contra hne
    have hpos : 0 < gaussMap^[m] x := lt_of_le_of_ne hmem.1 (Ne.symm hne)
    have h1 := (GenContFract.one_le_cfDigit_succ_iff (Ioo_subset_Ico_self hx01) m).mpr hpos
    omega
  have hiter0 : ∀ j : ℕ, gaussMap^[m + j] x = 0 := by
    intro j
    induction j with
    | zero => simpa using hgm0
    | succ j ih =>
      rw [← add_assoc, Function.iterate_succ_apply', ih]
      exact GenContFract.gaussMap_zero
  have hdig0 : ∀ r : ℕ, m + 1 ≤ r → cfDigit x r = 0 := by
    intro r hr
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [show m + 1 + j = (m + j) + 1 by omega, GenContFract.cfDigit_succ, hiter0 j,
      GenContFract.gaussDigit_zero]
    rfl
  let C : ℝ := ∑ j ∈ Finset.Icc 1 m, Real.log (cfDigit x j)
  have hsum_const : ∀ n : ℕ, m ≤ n →
      (∑ j ∈ Finset.Icc 1 n, Real.log (cfDigit x j)) = C := by
    intro n hn
    have hsub : Finset.Icc 1 m ⊆ Finset.Icc 1 n := Finset.Icc_subset_Icc_right hn
    symm
    refine Finset.sum_subset hsub fun r hr hrm ↦ ?_
    have hr1 : m + 1 ≤ r := by
      have hr' := Finset.mem_Icc.mp hr
      by_contra hle
      exact hrm (Finset.mem_Icc.mpr ⟨hr'.1, by omega⟩)
    simp [hdig0 r hr1]
  have hψtop : Tendsto ψ atTop atTop := tendsto_atTop_of_div_nat_tendsto_atTop hdiv
  have htend0 : Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.Icc 1 n, Real.log (cfDigit x j)) / ψ n)
      atTop (𝓝 0) := by
    refine ((tendsto_const_nhds (x := C)).div_atTop hψtop).congr' ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    rw [hsum_const n hn]
  have hlim0 : liminf
      (fun n : ℕ ↦ (((∑ j ∈ Finset.Icc 1 n, Real.log (cfDigit x j)) / ψ n : ℝ) : EReal))
      atTop = 0 := (EReal.tendsto_coe.mpr htend0).liminf_eq
  rw [hlim0] at hlim
  exact zero_ne_one hlim

private lemma eventually_le_pow_of_upperGrowthRate_lt {ψ : ℕ → ℝ}
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ψ n) {c : ℝ} (hc : 0 < c)
    (hlt : upperGrowthRate ψ < ENNReal.ofReal c) :
    ∀ᶠ n : ℕ in atTop, ψ n ≤ c ^ n := by
  rw [upperGrowthRate_def] at hlt
  have hexp : EReal.exp (Real.log c : EReal) = ENNReal.ofReal c := by
    rw [EReal.exp_coe, Real.exp_log hc]
  rw [← hexp, EReal.exp_lt_exp_iff] at hlt
  have hev := eventually_lt_of_limsup_lt hlt
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  have hn' : Real.log (ψ n) / n < Real.log c := EReal.coe_lt_coe_iff.mp hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hlog : Real.log (ψ n) < Real.log (c ^ n) := by
    rw [Real.log_pow, mul_comm]
    exact (div_lt_iff₀ hn_pos).mp hn'
  exact ((Real.log_lt_log_iff (hpos n hn1) (pow_pos hc n)).mp hlog).le

private lemma frequently_pow_le_of_lt_upperGrowthRate {ψ : ℕ → ℝ}
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ψ n) {c : ℝ} (hc : 0 < c)
    (hlt : ENNReal.ofReal c < upperGrowthRate ψ) :
    ∃ᶠ n : ℕ in atTop, c ^ n ≤ ψ n := by
  rw [upperGrowthRate_def] at hlt
  have hexp : EReal.exp (Real.log c : EReal) = ENNReal.ofReal c := by
    rw [EReal.exp_coe, Real.exp_log hc]
  rw [← hexp, EReal.exp_lt_exp_iff] at hlt
  have hfreq := frequently_lt_of_lt_limsup (h := hlt)
  refine (hfreq.and_eventually (eventually_ge_atTop 1)).mono fun n ⟨hn, hn1⟩ ↦ ?_
  have hn' : Real.log c < Real.log (ψ n) / n := EReal.coe_lt_coe_iff.mp hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hlog : Real.log (c ^ n) < Real.log (ψ n) := by
    rw [Real.log_pow, mul_comm]
    exact (lt_div_iff₀ hn_pos).mp hn'
  exact ((Real.log_lt_log_iff (pow_pos hc n) (hpos n hn1)).mp hlog).le

private lemma tendsto_ofReal_inv_add_right (b : ℝ) (hb : 0 ≤ b) :
    Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (1 / (b + ε + 1))) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (1 / (b + 1)))) := by
  have hlin : Tendsto (fun ε : ℝ ↦ b + ε + 1) (𝓝[>] 0) (𝓝 (b + 0 + 1)) :=
    ((tendsto_const_nhds (x := b)).add (tendsto_id.mono_left nhdsWithin_le_nhds)).add
      tendsto_const_nhds
  have hinv : Tendsto (fun ε : ℝ ↦ 1 / (b + ε + 1)) (𝓝[>] 0) (𝓝 (1 / (b + 1))) := by
    simpa only [one_div, add_zero] using hlin.inv₀ (by linarith)
  exact (ENNReal.continuous_ofReal.tendsto _).comp hinv

private lemma tendsto_ofReal_inv_sub_right (b : ℝ) (hb : 0 ≤ b) :
    Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (1 / (b - ε + 1))) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (1 / (b + 1)))) := by
  have hlin : Tendsto (fun ε : ℝ ↦ b - ε + 1) (𝓝[>] 0) (𝓝 (b - 0 + 1)) :=
    ((tendsto_const_nhds (x := b)).sub (tendsto_id.mono_left nhdsWithin_le_nhds)).add
      tendsto_const_nhds
  have hinv : Tendsto (fun ε : ℝ ↦ 1 / (b - ε + 1)) (𝓝[>] 0) (𝓝 (1 / (b + 1))) := by
    simpa only [one_div, sub_zero] using hlin.inv₀ (by linarith)
  exact (ENNReal.continuous_ofReal.tendsto _).comp hinv

private lemma ofReal_inv_add_one_eq_inv {B : ℝ≥0∞} (hBtop : B ≠ ⊤) :
    ENNReal.ofReal (1 / (B.toReal + 1)) = (B + 1)⁻¹ := by
  have h1 : 0 < B.toReal + 1 := by linarith [ENNReal.toReal_nonneg (a := B)]
  rw [one_div, ENNReal.ofReal_inv_of_pos h1, ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one,
    ENNReal.ofReal_toReal hBtop, ENNReal.ofReal_one]

end Helpers

section Nonemptiness

/-- The lower fast Khintchine set is nonempty if and only if `ψ` is liminf-equivalent to a
positive non-decreasing sequence. -/
theorem lowerFastKhintchineSet_nonempty_iff {ψ : ℕ → ℝ}
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ψ n)
    (hdiv : Tendsto (fun n : ℕ ↦ ψ n / n) atTop atTop) :
    (lowerFastKhintchineSet ψ).Nonempty ↔
      ∃ φ : ℕ → ℝ, (∀ n : ℕ, 1 ≤ n → 0 < φ n) ∧
        (∀ m n : ℕ, 1 ≤ m → m ≤ n → φ m ≤ φ n) ∧ IsLiminfEquiv ψ φ := by
  constructor
  · rintro ⟨x, hx⟩
    rw [mem_lowerFastKhintchineSet_iff] at hx
    obtain ⟨_, hlim⟩ := hx
    refine ⟨fun n ↦ (∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k)) + 1, ?_, ?_, ?_⟩
    · intro n _
      have hsum : 0 ≤ ∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k) :=
        Finset.sum_nonneg fun k _ ↦ log_natCast_nonneg _
      linarith
    · intro m n _ hmn
      have hsub : Finset.Icc 1 m ⊆ Finset.Icc 1 n := Finset.Icc_subset_Icc_right hmn
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k ↦ Real.log (cfDigit x k))
        hsub fun k _ _ ↦ log_natCast_nonneg _
      linarith
    · rw [isLiminfEquiv_def]
      have hnonneg : ∀ᶠ n : ℕ in atTop,
          0 ≤ ((∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k)) + 1) / ψ n := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hsum : 0 ≤ ∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k) :=
          Finset.sum_nonneg fun k _ ↦ log_natCast_nonneg _
        exact div_nonneg (by linarith) (hpos n hn).le
      rw [liminf_ofReal_eq_one_iff hnonneg]
      have hcongr :
          (fun n : ℕ ↦
              ((((∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k)) + 1) / ψ n : ℝ) : EReal)) =
            fun n : ℕ ↦
              ((1 / ψ n + (∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k)) / ψ n : ℝ) : EReal) := by
        funext n
        rw [add_div, add_comm]
      rw [hcongr]
      have hinv0 : Tendsto (fun n : ℕ ↦ 1 / ψ n) atTop (𝓝 0) :=
        (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_atTop_of_div_nat_tendsto_atTop hdiv)
      rw [liminf_ereal_add_eq_of_tendsto_zero hinv0]
      exact hlim
  · rintro ⟨φ, hφpos, hφmono, hequiv⟩
    rw [isLiminfEquiv_def] at hequiv
    have hnonneg : ∀ᶠ n : ℕ in atTop, 0 ≤ φ n / ψ n := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact div_nonneg (hφpos n hn).le (hpos n hn).le
    have hlim_er : liminf (fun n : ℕ ↦ ((φ n / ψ n : ℝ) : EReal)) atTop = 1 :=
      (liminf_ofReal_eq_one_iff hnonneg).mp hequiv
    have hhalf : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) < φ n / ψ n := by
      have hlt : ((1 / 2 : ℝ) : EReal) <
          liminf (fun n : ℕ ↦ ((φ n / ψ n : ℝ) : EReal)) atTop := by
        rw [hlim_er]
        exact EReal.coe_lt_coe_iff.mpr (by norm_num)
      exact (eventually_lt_of_lt_liminf hlt).mono fun _ h ↦ EReal.coe_lt_coe_iff.mp h
    let φ₀ : ℕ → ℝ := fun n ↦ if n = 0 then 0 else φ n
    have hφ₀0 : φ₀ 0 = 0 := by simp [φ₀]
    have hφ₀_eq : ∀ n : ℕ, 1 ≤ n → φ₀ n = φ n := fun n hn ↦ by
      have hn0 : n ≠ 0 := by omega
      simp [φ₀, hn0]
    have hφ₀pos : ∀ n : ℕ, 1 ≤ n → 0 < φ₀ n := fun n hn ↦ by
      rw [hφ₀_eq n hn]; exact hφpos n hn
    have hφ₀mono : ∀ m n : ℕ, 1 ≤ m → m ≤ n → φ₀ m ≤ φ₀ n := fun m n hm hmn ↦ by
      rw [hφ₀_eq m hm, hφ₀_eq n (hm.trans hmn)]; exact hφmono m n hm hmn
    have hφ₀div : Tendsto (fun n : ℕ ↦ φ₀ n / n) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ (hdiv.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [hhalf, eventually_ge_atTop 1] with n hn hn1
      rw [hφ₀_eq n hn1]
      have hψn : 0 < ψ n := hpos n hn1
      have hle : (1 / 2 : ℝ) * ψ n ≤ φ n := ((lt_div_iff₀ hψn).mp hn).le
      have hn_pos : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      calc (1 / 2 : ℝ) * (ψ n / n) = ((1 / 2 : ℝ) * ψ n) / n := by ring
        _ ≤ φ n / n := div_le_div_of_nonneg_right hle hn_pos
    obtain ⟨hx01, _, htend⟩ := cf_log_sum_div_tendsto_one hφ₀0 hφ₀pos hφ₀mono hφ₀div
    set x : ℝ := GenContFract.infEvalInt 0
      (fun n ↦ if n = 0 then 1 else ⌊Real.exp (φ₀ n - φ₀ (n - 1))⌋₊)
    refine ⟨x, ?_⟩
    rw [mem_lowerFastKhintchineSet_iff]
    refine ⟨hx01, ?_⟩
    have htend_φ : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k)) / φ n)
        atTop (𝓝 1) := by
      refine htend.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [hφ₀_eq n hn]
    have hmul := liminf_ereal_eq_one_of_tendsto_one_mul htend_φ hlim_er
    refine (liminf_congr ?_).trans hmul
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hφne : φ n ≠ 0 := (hφpos n hn).ne'
    congr 1
    field_simp [hφne]

/-- The lower fast Khintchine set is always nonempty for positive sequences `ψ` with
`ψ n / n → ∞`. -/
theorem lowerFastKhintchineSet_nonempty {ψ : ℕ → ℝ}
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ψ n)
    (hdiv : Tendsto (fun n : ℕ ↦ ψ n / n) atTop atTop) :
    (lowerFastKhintchineSet ψ).Nonempty := by
  rw [lowerFastKhintchineSet_nonempty_iff hpos hdiv]
  let φ : ℕ → ℝ := fun n ↦
    if h : 1 ≤ n then (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr h) ψ else 0
  have hle_φ : ∀ n : ℕ, 1 ≤ n → ψ n ≤ φ n := by
    intro n hn
    dsimp only [φ]
    split_ifs
    exact Finset.le_sup' ψ (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)
  have hφpos : ∀ n : ℕ, 1 ≤ n → 0 < φ n := fun n hn ↦ (hpos n hn).trans_le (hle_φ n hn)
  have hφmono : ∀ m n : ℕ, 1 ≤ m → m ≤ n → φ m ≤ φ n := by
    intro m n hm hmn
    dsimp only [φ]
    split_ifs
    · exact Finset.sup'_mono ψ (Finset.Icc_subset_Icc_right hmn) _
    · omega
  have hφ_step : ∀ n : ℕ, 2 ≤ n → φ n = max (φ (n - 1)) (ψ n) := by
    intro n hn
    have hn1 : 1 ≤ n := by omega
    have hnp : 1 ≤ n - 1 := by omega
    dsimp only [φ]
    split_ifs
    have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hne : (Finset.Icc 1 (n - 1)).Nonempty := Finset.nonempty_Icc.mpr hnp
    simp_rw [hIcc]
    rw [Finset.sup'_insert hne, max_comm]
  have hfreq_eq : ∃ᶠ n : ℕ in atTop, φ n = ψ n := by
    by_contra hnot
    rw [Filter.not_frequently] at hnot
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hnot
    let N : ℕ := max N₀ 1
    have hconst : ∀ k : ℕ, φ (N + k) = φ N := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have h2 : 2 ≤ N + (k + 1) := by omega
        have hne : φ (N + (k + 1)) ≠ ψ (N + (k + 1)) :=
          hN₀ (N + (k + 1)) (by omega)
        have hmax := hφ_step (N + (k + 1)) h2
        rw [show N + (k + 1) - 1 = N + k by omega] at hmax
        have hlt : ψ (N + (k + 1)) < φ (N + k) := by
          by_contra! hge
          exact hne (by rw [hmax, max_eq_right hge])
        rw [hmax, max_eq_left hlt.le, ih]
    have hψtop : Tendsto ψ atTop atTop := tendsto_atTop_of_div_nat_tendsto_atTop hdiv
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hψtop.eventually_gt_atTop (φ N))
    let n : ℕ := max M N
    have h1 : φ N < ψ n := hM n (le_max_left M N)
    have h2 : ψ n ≤ φ n := hle_φ n (by omega)
    have h3 : φ n = φ N := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (le_max_right M N)
      dsimp only [n]
      rw [hk, hconst k]
    linarith
  refine ⟨φ, hφpos, hφmono, ?_⟩
  rw [isLiminfEquiv_def]
  refine le_antisymm ?_ ?_
  · refine liminf_le_of_frequently_le ?_ (by isBoundedDefault)
    refine (hfreq_eq.and_eventually (eventually_ge_atTop 1)).mono fun n ⟨heq, hn⟩ ↦ ?_
    rw [heq, div_self (hpos n hn).ne', ENNReal.ofReal_one]
  · refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hge : 1 ≤ φ n / ψ n := (one_le_div (hpos n hn)).mpr (hle_φ n hn)
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hge

end Nonemptiness

section UpperBoundAndProductSet

/-- For any `ε > 0`, the lower fast Khintchine set is contained in the eventual product-growth
set with reduced exponent `(1 - ε) * ψ` and base `e`. -/
theorem lowerFastKhintchineSet_subset_lowerLimsupProdSet {ψ : ℕ → ℝ}
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ψ n)
    (hdiv : Tendsto (fun n : ℕ ↦ ψ n / n) atTop atTop)
    {ε : ℝ} (hε0 : 0 < ε) :
    lowerFastKhintchineSet ψ ⊆ lowerLimsupProdSet (fun n ↦ (1 - ε) * ψ n) (Real.exp 1) := by
  intro x hx
  have hdig : ∀ k : ℕ, 1 ≤ k → 1 ≤ cfDigit x k :=
    one_le_cfDigit_of_mem_lowerFastKhintchineSet hdiv hx
  rw [mem_lowerFastKhintchineSet_iff] at hx
  obtain ⟨hx01, hlim⟩ := hx
  rw [mem_lowerLimsupProdSet_iff]
  refine ⟨hx01, ?_⟩
  have hlt : ((1 - ε : ℝ) : EReal) <
      liminf (fun n : ℕ ↦ (((∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k)) / ψ n : ℝ) : EReal))
        atTop := by
    rw [hlim]
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  have hev := eventually_lt_of_lt_liminf hlt
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  have hn' : 1 - ε < (∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k)) / ψ n :=
    EReal.coe_lt_coe_iff.mp hn
  have hsum : (1 - ε) * ψ n < ∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k) :=
    (lt_div_iff₀ (hpos n hn1)).mp hn'
  have hlog_eq : Real.log (cfPartialQuotProd x n : ℝ) =
      ∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k) :=
    log_cfPartialQuotProd_eq_sum_log fun k hk _ ↦ hdig k hk
  have hprod_pos : (0 : ℝ) < (cfPartialQuotProd x n : ℝ) := by
    rw [cfPartialQuotProd_def, Nat.cast_prod]
    exact Finset.prod_pos fun k hk ↦ Nat.cast_pos.mpr (hdig k (Finset.mem_Icc.mp hk).1)
  rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul, ← Real.exp_log hprod_pos]
  exact Real.exp_le_exp.mpr (hlog_eq ▸ hsum.le)

/-- Hausdorff dimension of the eventual product-growth set `lowerLimsupProdSet ψ A` for `A > 1`,
positive `ψ`, and `ψ n / n → ∞`. -/
theorem dimH_lowerLimsupProdSet {ψ : ℕ → ℝ} {A : ℝ} (hA : 1 < A)
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ψ n)
    (hdiv : Tendsto (fun n : ℕ ↦ ψ n / n) atTop atTop) :
    dimH (lowerLimsupProdSet ψ A) = (upperGrowthRate ψ + 1)⁻¹ := by
  set B : ℝ≥0∞ := upperGrowthRate ψ
  have h1B : 1 ≤ B :=
    (one_le_lowerGrowthRate hdiv).trans (lowerGrowthRate_le_upperGrowthRate ψ)
  have hApos : 0 < A := by linarith
  have hsub_of_ev : ∀ {c : ℝ}, 1 < c → (∀ᶠ n : ℕ in atTop, ψ n ≤ c ^ n) →
      lowerLimsupProdSet (fun n ↦ c ^ n) A ⊆ lowerLimsupProdSet ψ A := by
    intro c _ hev x hx
    rw [mem_lowerLimsupProdSet_iff] at hx ⊢
    refine ⟨hx.1, ?_⟩
    filter_upwards [hx.2, hev] with n hxn hψn
    exact (Real.rpow_le_rpow_of_exponent_le hA.le hψn).trans hxn
  have hsub_of_freq : ∀ {c : ℝ}, 1 < c → (∃ᶠ n : ℕ in atTop, c ^ n ≤ ψ n) →
      lowerLimsupProdSet ψ A ⊆ upperLimsupProdSet (fun n ↦ c ^ n) A := by
    intro c _ hfreq x hx
    rw [mem_lowerLimsupProdSet_iff] at hx
    rw [mem_upperLimsupProdSet_iff]
    refine ⟨hx.1, ?_⟩
    refine (hfreq.and_eventually hx.2).mono fun n ⟨hψn, hxn⟩ ↦ ?_
    exact (Real.rpow_le_rpow_of_exponent_le hA.le hψn).trans hxn
  by_cases hBtop : B = ⊤
  · rw [hBtop, top_add, ENNReal.inv_top]
    refine le_antisymm ?_ bot_le
    have hle_C : ∀ C : ℝ, 1 < C →
        dimH (lowerLimsupProdSet ψ A) ≤ ENNReal.ofReal (1 / (C + 1)) := by
      intro C hC
      have hlt : ENNReal.ofReal C < upperGrowthRate ψ := by
        change ENNReal.ofReal C < B
        rw [hBtop]
        exact ENNReal.ofReal_lt_top
      have hfreq := frequently_pow_le_of_lt_upperGrowthRate hpos (by linarith) hlt
      exact (dimH_mono (hsub_of_freq hC hfreq)).trans (dimH_upperLimsupProdSet_pow hA hC).le
    have hbound : ∀ᶠ C : ℝ in atTop,
        dimH (lowerLimsupProdSet ψ A) ≤ ENNReal.ofReal (1 / (C + 1)) :=
      (eventually_gt_atTop (1 : ℝ)).mono fun C hC ↦ hle_C C hC
    have htend : Tendsto (fun C : ℝ ↦ ENNReal.ofReal (1 / (C + 1))) atTop (𝓝 0) := by
      have hadd : Tendsto (fun C : ℝ ↦ C + 1) atTop atTop :=
        tendsto_id.atTop_add tendsto_const_nhds
      have hinv : Tendsto (fun C : ℝ ↦ 1 / (C + 1)) atTop (𝓝 0) :=
        (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hadd
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hinv
    exact ge_of_tendsto htend hbound
  · set bR : ℝ := B.toReal
    have hbR_eq : ENNReal.ofReal bR = B := ENNReal.ofReal_toReal hBtop
    have h1bR : 1 ≤ bR := by
      have h := ENNReal.toReal_mono hBtop h1B
      simpa [bR] using h
    have hlower : ENNReal.ofReal (1 / (bR + 1)) ≤ dimH (lowerLimsupProdSet ψ A) := by
      have hbound : ∀ᶠ ε : ℝ in 𝓝[>] 0,
          ENNReal.ofReal (1 / (bR + ε + 1)) ≤ dimH (lowerLimsupProdSet ψ A) := by
        refine eventually_mem_nhdsWithin.mono fun ε hε ↦ ?_
        have hε0 : 0 < ε := hε
        have hlt : upperGrowthRate ψ < ENNReal.ofReal (bR + ε) := by
          change B < ENNReal.ofReal (bR + ε)
          rw [← hbR_eq]
          exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
        have hev := eventually_le_pow_of_upperGrowthRate_lt hpos (by linarith) hlt
        exact (dimH_lowerLimsupProdSet_pow hA (by linarith)).symm.trans_le
          (dimH_mono (hsub_of_ev (by linarith) hev))
      have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
      exact le_of_tendsto (tendsto_ofReal_inv_add_right bR (by linarith)) hbound
    have hupper : dimH (lowerLimsupProdSet ψ A) ≤ ENNReal.ofReal (1 / (bR + 1)) := by
      rcases eq_or_lt_of_le h1bR with hbR1 | hbR1
      · have hsub_inf : lowerLimsupProdSet ψ A ⊆ partialQuotProdInfSet := by
          intro x hx
          rw [mem_lowerLimsupProdSet_iff] at hx
          obtain ⟨hx01, hev⟩ := hx
          rw [mem_partialQuotProdInfSet_iff]
          refine ⟨hx01, ?_⟩
          have hlow : ∀ᶠ n : ℕ in atTop,
              Real.log A * (ψ n / n) ≤ Real.log (cfPartialQuotProd x n : ℝ) / n := by
            filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
            have hlog : ψ n * Real.log A ≤ Real.log (cfPartialQuotProd x n : ℝ) := by
              have h := Real.log_le_log (Real.rpow_pos_of_pos hApos _) hn
              rwa [Real.log_rpow hApos] at h
            have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
            rw [mul_div_assoc', mul_comm (Real.log A) (ψ n)]
            exact div_le_div_of_nonneg_right hlog hn_pos.le
          have htend : Tendsto (fun n : ℕ ↦ Real.log (cfPartialQuotProd x n : ℝ) / n)
              atTop atTop :=
            tendsto_atTop_mono' atTop hlow (hdiv.const_mul_atTop (Real.log_pos hA))
          exact (EReal.tendsto_coe_atTop.comp htend).limsup_eq
        have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / (bR + 1)) := by
          rw [← hbR1, show (1 : ℝ) + 1 = 2 by norm_num, one_div, one_div,
            ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
        exact (dimH_mono hsub_inf).trans (by rw [dimH_partialQuotProdInfSet, h12])
      · have hbound : ∀ᶠ ε : ℝ in 𝓝[>] 0,
            dimH (lowerLimsupProdSet ψ A) ≤ ENNReal.ofReal (1 / (bR - ε + 1)) := by
          have hIoo : Ioo (0 : ℝ) (bR - 1) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (sub_pos.mpr hbR1)
          filter_upwards [hIoo] with ε ⟨hε0, hεb⟩
          have hlt : ENNReal.ofReal (bR - ε) < upperGrowthRate ψ := by
            change ENNReal.ofReal (bR - ε) < B
            rw [← hbR_eq]
            exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
          have hfreq := frequently_pow_le_of_lt_upperGrowthRate hpos (by linarith) hlt
          exact (dimH_mono (hsub_of_freq (by linarith) hfreq)).trans
            (dimH_upperLimsupProdSet_pow hA (by linarith)).le
        have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
        exact ge_of_tendsto (tendsto_ofReal_inv_sub_right bR (by linarith)) hbound
    rw [← ofReal_inv_add_one_eq_inv hBtop]
    exact le_antisymm hupper hlower

/-- Upper bound for the Hausdorff dimension of the lower fast Khintchine set. -/
theorem dimH_lowerFastKhintchineSet_le {ψ : ℕ → ℝ}
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ψ n)
    (hdiv : Tendsto (fun n : ℕ ↦ ψ n / n) atTop atTop) :
    dimH (lowerFastKhintchineSet ψ) ≤ (upperGrowthRate ψ + 1)⁻¹ := by
  have hsub := lowerFastKhintchineSet_subset_lowerLimsupProdSet hpos hdiv
    (ε := (1 / 2 : ℝ)) (by norm_num)
  have hc : (0 : ℝ) < 1 - (1 / 2 : ℝ) := by norm_num
  have hpos' : ∀ n : ℕ, 1 ≤ n → 0 < (1 - (1 / 2 : ℝ)) * ψ n :=
    fun n hn ↦ mul_pos hc (hpos n hn)
  have hdiv' : Tendsto (fun n : ℕ ↦ ((1 - (1 / 2 : ℝ)) * ψ n) / n) atTop atTop := by
    simpa only [mul_div_assoc] using hdiv.const_mul_atTop hc
  calc dimH (lowerFastKhintchineSet ψ)
      ≤ dimH (lowerLimsupProdSet (fun n ↦ (1 - (1 / 2 : ℝ)) * ψ n) (Real.exp 1)) :=
        dimH_mono hsub
    _ = (upperGrowthRate (fun n ↦ (1 - (1 / 2 : ℝ)) * ψ n) + 1)⁻¹ :=
        dimH_lowerLimsupProdSet (Real.one_lt_exp_iff.mpr zero_lt_one) hpos' hdiv'
    _ = (upperGrowthRate ψ + 1)⁻¹ := by
        rw [upperGrowthRate_const_mul hc hpos]

end UpperBoundAndProductSet

section LowerBoundAndMainTheorem

private lemma dimH_lowerFastKhintchineSet_ge_of_eps {ψ : ℕ → ℝ}
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ψ n)
    (hdiv : Tendsto (fun n : ℕ ↦ ψ n / n) atTop atTop)
    {bR ε : ℝ} (h1bR : 1 ≤ bR) (hB_eq : upperGrowthRate ψ = ENNReal.ofReal bR)
    (hε0 : 0 < ε) :
    ENNReal.ofReal (1 / (bR + ε + 1)) ≤ dimH (lowerFastKhintchineSet ψ) := by
  classical
  set Bε : ℝ := bR + ε
  have hBε1 : 1 < Bε := by dsimp only [Bε]; linarith
  have hBε_pos : 0 < Bε := by linarith
  have hlt_half : upperGrowthRate ψ < ENNReal.ofReal (bR + ε / 2) := by
    rw [hB_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  have hψ_ub : ∀ᶠ k : ℕ in atTop, ψ k ≤ (bR + ε / 2) ^ k :=
    eventually_le_pow_of_upperGrowthRate_lt hpos (by linarith) hlt_half
  let L : ℕ → ℕ → ℝ := fun j k ↦ ψ k / Bε ^ (k - j)
  have hL_self : ∀ j : ℕ, L j j = ψ j := fun j ↦ by simp [L]
  have hL_pos : ∀ j k : ℕ, 1 ≤ k → 0 < L j k := fun j k hk ↦
    div_pos (hpos k hk) (pow_pos hBε_pos _)
  have hL_tend : ∀ j : ℕ, Tendsto (fun k : ℕ ↦ L j k) atTop (𝓝 0) := by
    intro j
    have hratio : (bR + ε / 2) / Bε < 1 := (div_lt_one hBε_pos).mpr (by dsimp only [Bε]; linarith)
    have hpow0 : Tendsto (fun k : ℕ ↦ Bε ^ j * ((bR + ε / 2) / Bε) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := Bε ^ j)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio)
    refine squeeze_zero' ?_ ?_ hpow0
    · filter_upwards [eventually_ge_atTop 1] with k hk
      exact (hL_pos j k hk).le
    · filter_upwards [hψ_ub, eventually_ge_atTop j] with k hk hkj
      dsimp only [L]
      have hpow_eq : Bε ^ j * ((bR + ε / 2) / Bε) ^ k = (bR + ε / 2) ^ k / Bε ^ (k - j) := by
        rw [div_pow]
        have hsplit : Bε ^ k = Bε ^ j * Bε ^ (k - j) := by
          rw [← pow_add, Nat.add_sub_of_le hkj]
        have h1 : Bε ^ j ≠ 0 := (pow_pos hBε_pos j).ne'
        have h2 : Bε ^ (k - j) ≠ 0 := (pow_pos hBε_pos (k - j)).ne'
        rw [hsplit]
        field_simp [h1, h2]
      rw [hpow_eq]
      exact div_le_div_of_nonneg_right hk (pow_nonneg hBε_pos.le _)
  have hmax : ∀ j : ℕ, 1 ≤ j → ∃ k : ℕ, 1 ≤ k ∧ ∀ m : ℕ, 1 ≤ m → L j m ≤ L j k := by
    intro j hj
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp ((hL_tend j).eventually (gt_mem_nhds (hpos j hj)))
    let K : ℕ := max K₀ j
    have hne : (Finset.Icc 1 K).Nonempty := Finset.nonempty_Icc.mpr (by omega)
    obtain ⟨k₀, hk₀_mem, hk₀_max⟩ := Finset.exists_max_image (Finset.Icc 1 K) (L j) hne
    refine ⟨k₀, (Finset.mem_Icc.mp hk₀_mem).1, fun m hm ↦ ?_⟩
    by_cases hmK : m ≤ K
    · exact hk₀_max m (Finset.mem_Icc.mpr ⟨hm, hmK⟩)
    · have hlt : L j m < ψ j := hK₀ m (by omega)
      have hj_mem : j ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hj, le_max_right K₀ j⟩
      exact hlt.le.trans ((hL_self j).symm.trans_le (hk₀_max j hj_mem))
  let t : ℕ → ℕ := fun j ↦ if hj : 1 ≤ j then Nat.find (hmax j hj) else 1
  let M : ℕ → ℝ := fun j ↦ L j (t j)
  have ht_pos : ∀ j : ℕ, 1 ≤ t j := by
    intro j
    dsimp only [t]
    split_ifs with hj
    · exact (Nat.find_spec (hmax j hj)).1
    · exact le_rfl
  have hL_le_M : ∀ j k : ℕ, 1 ≤ j → 1 ≤ k → L j k ≤ M j := by
    intro j k hj hk
    dsimp only [M, t]
    split_ifs
    exact (Nat.find_spec (hmax j hj)).2 k hk
  have hψ_le_M : ∀ j : ℕ, 1 ≤ j → ψ j ≤ M j := fun j hj ↦
    (hL_self j).symm.trans_le (hL_le_M j j hj hj)
  have hM_pos : ∀ j : ℕ, 1 ≤ j → 0 < M j := fun j hj ↦ (hpos j hj).trans_le (hψ_le_M j hj)
  have hL_step : ∀ j k : ℕ, 1 ≤ k → L j k ≤ L (j + 1) k ∧ L (j + 1) k ≤ Bε * L j k := by
    intro j k hk
    dsimp only [L]
    by_cases hkj : k ≤ j
    · have h1 : k - j = 0 := by omega
      have h2 : k - (j + 1) = 0 := by omega
      rw [h1, h2, pow_zero, div_one]
      exact ⟨le_rfl, le_mul_of_one_le_left (hpos k hk).le hBε1.le⟩
    · have h1 : k - j = (k - (j + 1)) + 1 := by omega
      have hEq : ψ k / Bε ^ (k - (j + 1)) = Bε * (ψ k / Bε ^ (k - j)) := by
        rw [h1, pow_succ]
        have hp : Bε ^ (k - (j + 1)) ≠ 0 := (pow_pos hBε_pos _).ne'
        field_simp [hp, hBε_pos.ne']
      rw [hEq]
      exact ⟨le_mul_of_one_le_left (div_nonneg (hpos k hk).le (pow_nonneg hBε_pos.le _)) hBε1.le,
        le_rfl⟩
  have hM_step : ∀ j : ℕ, 1 ≤ j → M j ≤ M (j + 1) ∧ M (j + 1) ≤ Bε * M j := by
    intro j hj
    refine ⟨?_, ?_⟩
    · exact (hL_step j (t j) (ht_pos j)).1.trans (hL_le_M (j + 1) (t j) (by omega) (ht_pos j))
    · exact (hL_step j (t (j + 1)) (ht_pos (j + 1))).2.trans
        (mul_le_mul_of_nonneg_left (hL_le_M j (t (j + 1)) hj (ht_pos (j + 1))) hBε_pos.le)
  have hM_t_eq : ∀ j : ℕ, 1 ≤ j → M (t j) = ψ (t j) := by
    intro j hj
    set r : ℕ := t j
    have hr1 : 1 ≤ r := ht_pos j
    refine le_antisymm ?_ (hψ_le_M r hr1)
    have hall : ∀ k : ℕ, 1 ≤ k → L r k ≤ ψ r := by
      intro k hk
      by_cases hrj : r ≤ j
      · have hLj_r : L j r = ψ r := by
          dsimp only [L]
          rw [Nat.sub_eq_zero_of_le hrj, pow_zero, div_one]
        have hsub : k - j ≤ k - r := by omega
        have hpow : Bε ^ (k - j) ≤ Bε ^ (k - r) := pow_le_pow_right₀ hBε1.le hsub
        have hLrk_le : L r k ≤ L j k :=
          div_le_div_of_nonneg_left (hpos k hk).le (pow_pos hBε_pos _) hpow
        exact hLrk_le.trans ((hL_le_M j k hj hk).trans_eq hLj_r)
      · have hsub : k - j ≤ (k - r) + (r - j) := by omega
        have hpow : Bε ^ (k - j) ≤ Bε ^ (k - r) * Bε ^ (r - j) := by
          rw [← pow_add]
          exact pow_le_pow_right₀ hBε1.le hsub
        have hLrk_le : L r k ≤ Bε ^ (r - j) * L j k := by
          dsimp only [L]
          rw [mul_div_assoc', div_le_div_iff₀ (pow_pos hBε_pos _) (pow_pos hBε_pos _)]
          calc ψ k * Bε ^ (k - j)
              ≤ ψ k * (Bε ^ (k - r) * Bε ^ (r - j)) :=
                mul_le_mul_of_nonneg_left hpow (hpos k hk).le
            _ = Bε ^ (r - j) * ψ k * Bε ^ (k - r) := by ring
        have hLj_r_mul : Bε ^ (r - j) * L j r = ψ r := by
          dsimp only [L]
          have hp : Bε ^ (r - j) ≠ 0 := (pow_pos hBε_pos _).ne'
          field_simp [hp]
        exact hLrk_le.trans ((mul_le_mul_of_nonneg_left (hL_le_M j k hj hk)
          (pow_nonneg hBε_pos.le _)).trans_eq hLj_r_mul)
    exact hall (t r) (ht_pos r)
  have ht_top : Tendsto t atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    let C : ℝ := ∑ k ∈ Finset.Icc 1 N, ψ k
    have hψtop : Tendsto ψ atTop atTop := tendsto_atTop_of_div_nat_tendsto_atTop hdiv
    obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp (hψtop.eventually_gt_atTop C)
    refine ⟨max (max J₀ N) 1, fun j hj ↦ ?_⟩
    by_contra hlt
    have ht_le_N : t j ≤ N := by omega
    have ht_le_j : t j ≤ j := by omega
    have hMj_eq : M j = ψ (t j) := by
      dsimp only [M, L]
      rw [Nat.sub_eq_zero_of_le ht_le_j, pow_zero, div_one]
    have hψtj_le : ψ (t j) ≤ C :=
      Finset.single_le_sum (fun k hk ↦ (hpos k (Finset.mem_Icc.mp hk).1).le)
        (Finset.mem_Icc.mpr ⟨ht_pos j, ht_le_N⟩)
    have hC_lt : C < ψ j := hJ₀ j (by omega)
    have hψj_le : ψ j ≤ M j := hψ_le_M j (by omega)
    linarith
  have hlim_M : liminf (fun j : ℕ ↦ ((M j / ψ j : ℝ) : EReal)) atTop = 1 := by
    refine le_antisymm ?_ ?_
    · have hcomp : liminf (fun j : ℕ ↦ ((M j / ψ j : ℝ) : EReal)) atTop ≤
          liminf (fun j : ℕ ↦ ((M (t j) / ψ (t j) : ℝ) : EReal)) atTop :=
        ht_top.liminf_le_liminf_comp (u := fun j : ℕ ↦ ((M j / ψ j : ℝ) : EReal))
      have hcongr :
          (fun j : ℕ ↦ ((M (t j) / ψ (t j) : ℝ) : EReal)) =ᶠ[atTop] fun _ ↦ (1 : EReal) := by
        filter_upwards [eventually_ge_atTop 1] with j hj
        rw [hM_t_eq j hj, div_self (hpos (t j) (ht_pos j)).ne']
        rfl
      rw [liminf_congr hcongr, liminf_const] at hcomp
      exact hcomp
    · refine le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [eventually_ge_atTop 1] with j hj
      exact EReal.coe_le_coe_iff.mpr ((one_le_div (hpos j hj)).mpr (hψ_le_M j hj))
  let s : ℕ → ℝ := fun n ↦
    if n = 0 then 1 else if n = 1 then Real.exp (M 1) else Real.exp (M n - M (n - 1))
  have hs1 : ∀ n : ℕ, 1 ≤ n → 1 ≤ s n := by
    intro n hn
    dsimp only [s]
    have hn0 : n ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn0]
    by_cases hn1 : n = 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hn1 h]
      exact Real.one_le_exp (hM_pos 1 le_rfl).le
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn1]
      have hnp : 1 ≤ n - 1 := by omega
      have hstep := (hM_step (n - 1) hnp).1
      rw [Nat.sub_add_cancel (by omega)] at hstep
      exact Real.one_le_exp (sub_nonneg.mpr hstep)
  have hsum_s : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, Real.log (s k) = M n := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction m with
    | zero =>
      simp [s]
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih (by omega)]
      have h1 : m + 1 + 1 ≠ 0 := by omega
      have h2 : m + 1 + 1 ≠ 1 := by omega
      dsimp only [s]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2,
        Real.log_exp, Nat.add_sub_cancel]
      ring
  have hMdiv : Tendsto (fun n : ℕ ↦ M n / n) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hdiv
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_le_div_of_nonneg_right (hψ_le_M n hn) (Nat.cast_nonneg n)
  have hsinf : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, Real.log (s k)) / n) atTop atTop := by
    refine hMdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hsum_s n hn]
  have hsub : twoScaleSet s ⊆ lowerFastKhintchineSet ψ := by
    intro x hx
    rw [mem_twoScaleSet_iff] at hx
    obtain ⟨hx01, hdig⟩ := hx
    rw [mem_lowerFastKhintchineSet_iff]
    refine ⟨hx01, ?_⟩
    have hlog_bounds : ∀ k : ℕ, 1 ≤ k →
        Real.log (s k) ≤ Real.log (cfDigit x k) ∧
          Real.log (cfDigit x k) ≤ Real.log (s k) + Real.log 2 := by
      intro k hk
      obtain ⟨hlo, hhi⟩ := hdig k hk
      have hsk_pos : 0 < s k := lt_of_lt_of_le zero_lt_one (hs1 k hk)
      have hdk_pos : (0 : ℝ) < (cfDigit x k : ℝ) := hsk_pos.trans_le hlo
      refine ⟨Real.log_le_log hsk_pos hlo, ?_⟩
      have h := Real.log_le_log hdk_pos hhi
      rwa [Real.log_mul (by norm_num) hsk_pos.ne', add_comm] at h
    have htend_M : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k)) / M n)
        atTop (𝓝 1) := by
      have hlow : ∀ᶠ n : ℕ in atTop,
          (1 : ℝ) ≤ (∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k)) / M n := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hsum_ge : M n ≤ ∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k) := by
          rw [← hsum_s n hn]
          exact Finset.sum_le_sum fun k hk ↦ (hlog_bounds k (Finset.mem_Icc.mp hk).1).1
        exact (one_le_div (hM_pos n hn)).mpr hsum_ge
      have hhigh : ∀ᶠ n : ℕ in atTop,
          (∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k)) / M n ≤ 1 + Real.log 2 / (M n / n) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hMn : 0 < M n := hM_pos n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hsum_le : ∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k) ≤ M n + n * Real.log 2 := by
          calc ∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k)
              ≤ ∑ k ∈ Finset.Icc 1 n, (Real.log (s k) + Real.log 2) :=
                Finset.sum_le_sum fun k hk ↦ (hlog_bounds k (Finset.mem_Icc.mp hk).1).2
            _ = M n + n * Real.log 2 := by
                rw [Finset.sum_add_distrib, hsum_s n hn, Finset.sum_const, Nat.card_Icc,
                  show n + 1 - 1 = n by omega, nsmul_eq_mul]
        have hdiv_eq : 1 + Real.log 2 / (M n / n) = (M n + n * Real.log 2) / M n := by
          field_simp [hMn.ne', hn_pos.ne']
        rw [hdiv_eq]
        exact div_le_div_of_nonneg_right hsum_le hMn.le
      have htend_hi : Tendsto (fun n : ℕ ↦ 1 + Real.log 2 / (M n / n)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := Real.log 2)).div_atTop hMdiv)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_hi hlow hhigh
    have hmul := liminf_ereal_eq_one_of_tendsto_one_mul htend_M hlim_M
    refine (liminf_congr ?_).trans hmul
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hMne : M n ≠ 0 := (hM_pos n hn).ne'
    congr 1
    field_simp [hMne]
  have hlimsup_le :
      limsup (fun n : ℕ ↦ ENNReal.ofReal
        (Real.log (s (n + 1)) / ∑ k ∈ Finset.Icc 1 n, Real.log (s k))) atTop ≤
        ENNReal.ofReal (Bε - 1) := by
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hsum_s n hn]
    have h1 : n + 1 ≠ 0 := by omega
    have h2 : n + 1 ≠ 1 := by omega
    have hlog_s : Real.log (s (n + 1)) = M (n + 1) - M n := by
      dsimp only [s]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2,
        Real.log_exp, Nat.add_sub_cancel]
    rw [hlog_s]
    have hMn : 0 < M n := hM_pos n hn
    have hle : (M (n + 1) - M n) / M n ≤ Bε - 1 := by
      rw [div_le_iff₀ hMn]
      linarith [(hM_step n hn).2]
    exact ENNReal.ofReal_le_ofReal hle
  have hden_le :
      2 + limsup (fun n : ℕ ↦ ENNReal.ofReal
        (Real.log (s (n + 1)) / ∑ k ∈ Finset.Icc 1 n, Real.log (s k))) atTop ≤
        ENNReal.ofReal (bR + ε + 1) := by
    have hsum_eq : (2 : ℝ≥0∞) + ENNReal.ofReal (Bε - 1) = ENNReal.ofReal (bR + ε + 1) := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_add (by norm_num) (by linarith)]
      congr 1
      dsimp only [Bε]
      ring
    rw [← hsum_eq]
    exact add_le_add_right hlimsup_le 2
  have hdim_two := dimH_twoScaleSet hs1 hsinf
  calc ENNReal.ofReal (1 / (bR + ε + 1))
      = (ENNReal.ofReal (bR + ε + 1))⁻¹ := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by linarith)]
    _ ≤ (2 + limsup (fun n : ℕ ↦ ENNReal.ofReal
          (Real.log (s (n + 1)) / ∑ k ∈ Finset.Icc 1 n, Real.log (s k))) atTop)⁻¹ :=
        ENNReal.inv_le_inv.mpr hden_le
    _ = dimH (twoScaleSet s) := hdim_two.symm
    _ ≤ dimH (lowerFastKhintchineSet ψ) := dimH_mono hsub

/-- Lower bound for the Hausdorff dimension of the lower fast Khintchine set. -/
theorem dimH_lowerFastKhintchineSet_ge {ψ : ℕ → ℝ}
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ψ n)
    (hdiv : Tendsto (fun n : ℕ ↦ ψ n / n) atTop atTop) :
    (upperGrowthRate ψ + 1)⁻¹ ≤ dimH (lowerFastKhintchineSet ψ) := by
  set B : ℝ≥0∞ := upperGrowthRate ψ
  by_cases hBtop : B = ⊤
  · rw [hBtop, top_add, ENNReal.inv_top]
    exact bot_le
  · have h1B : 1 ≤ B :=
      (one_le_lowerGrowthRate hdiv).trans (lowerGrowthRate_le_upperGrowthRate ψ)
    set bR : ℝ := B.toReal
    have hbR_eq : upperGrowthRate ψ = ENNReal.ofReal bR := (ENNReal.ofReal_toReal hBtop).symm
    have h1bR : 1 ≤ bR := by
      have h := ENNReal.toReal_mono hBtop h1B
      simpa [bR] using h
    have hbound : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        ENNReal.ofReal (1 / (bR + ε + 1)) ≤ dimH (lowerFastKhintchineSet ψ) :=
      eventually_mem_nhdsWithin.mono fun ε hε ↦
        dimH_lowerFastKhintchineSet_ge_of_eps hpos hdiv h1bR hbR_eq hε
    have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have hle := le_of_tendsto (tendsto_ofReal_inv_add_right bR (by linarith)) hbound
    rwa [ofReal_inv_add_one_eq_inv hBtop] at hle

/-- Exact Hausdorff dimension of the lower fast Khintchine set. -/
theorem dimH_lowerFastKhintchineSet {ψ : ℕ → ℝ}
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ψ n)
    (hdiv : Tendsto (fun n : ℕ ↦ ψ n / n) atTop atTop) :
    dimH (lowerFastKhintchineSet ψ) = (upperGrowthRate ψ + 1)⁻¹ :=
  le_antisymm (dimH_lowerFastKhintchineSet_le hpos hdiv)
    (dimH_lowerFastKhintchineSet_ge hpos hdiv)

end LowerBoundAndMainTheorem

end Papers.arxiv_2110_00787
