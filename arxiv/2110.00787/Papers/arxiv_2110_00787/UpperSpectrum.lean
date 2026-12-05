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
# Upper Fast Khintchine Spectrum and Its Hausdorff Dimension

Formalizes the non-emptiness characterization, universal non-emptiness, auxiliary limsup
product-set dimension formula, and Hausdorff dimension of the upper fast Khintchine spectrum
$\overline{E}(\psi)$:

* `Papers.arxiv_2110_00787.isLiminfEquiv_iff_isLimsupEquiv`: duality between liminf-equivalence
  and limsup-equivalence of positive sequences.
* `Papers.arxiv_2110_00787.upperFastKhintchineSet_nonempty_iff`: characterization of
  non-emptiness of $\overline{E}(\psi)$ via limsup-equivalence to a non-decreasing positive
  function.
* `Papers.arxiv_2110_00787.upperFastKhintchineSet_nonempty`: universal non-emptiness of
  $\overline{E}(\psi)$ for every positive sequence with $\psi(n) / n \to \infty$.
* `Papers.arxiv_2110_00787.upperFastKhintchineSet_subset_upperLimsupProdSet`: inclusion of
  $\overline{E}(\psi)$ into the upper product set $F((1 - \varepsilon)\psi, e)$.
* `Papers.arxiv_2110_00787.dimH_upperLimsupProdSet`: exact Hausdorff dimension
  $\dim_{\mathrm{H}} F(\psi, A) = (b + 1)^{-1}$.
* `Papers.arxiv_2110_00787.dimH_upperFastKhintchineSet_le`,
  `Papers.arxiv_2110_00787.dimH_upperFastKhintchineSet_ge`,
  `Papers.arxiv_2110_00787.dimH_upperFastKhintchineSet`: upper bound, lower bound, and exact
  Hausdorff dimension $\dim_{\mathrm{H}} \overline{E}(\psi) = (b + 1)^{-1}$.
-/

public section

open Filter Function GenContFract MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2110_00787

section EquivalenceAndNonemptiness

private lemma limsup_inv_eq_inv_liminf (f : ℕ → ℝ≥0∞) :
    limsup (fun n ↦ (f n)⁻¹) atTop = (liminf f atTop)⁻¹ := by
  refine le_antisymm ?_ ?_
  · rw [ENNReal.le_inv_iff_le_inv, liminf_eq]
    refine sSup_le fun a ha ↦ ?_
    rw [ENNReal.le_inv_iff_le_inv]
    refine limsup_le_of_le (by isBoundedDefault) ?_
    exact ha.mono fun n hn ↦ ENNReal.inv_le_inv.mpr hn
  · rw [limsup_eq]
    refine le_sInf fun b hb ↦ ?_
    rw [← ENNReal.inv_le_inv, inv_inv]
    refine le_liminf_of_le (by isBoundedDefault) ?_
    exact hb.mono fun n hn ↦ by simpa [inv_inv] using ENNReal.inv_le_inv.mpr hn

/-- Two positive sequences satisfy `IsLiminfEquiv φ φ'` if and only if `IsLimsupEquiv φ' φ`. -/
theorem isLiminfEquiv_iff_isLimsupEquiv {φ φ' : ℕ → ℝ}
    (hφ : ∀ n : ℕ, 1 ≤ n → 0 < φ n) (hφ' : ∀ n : ℕ, 1 ≤ n → 0 < φ' n) :
    IsLiminfEquiv φ φ' ↔ IsLimsupEquiv φ' φ := by
  rw [isLiminfEquiv_def, isLimsupEquiv_def]
  have hcongr : (fun n : ℕ ↦ ENNReal.ofReal (φ n / φ' n)) =ᶠ[atTop]
      fun n : ℕ ↦ (ENNReal.ofReal (φ' n / φ n))⁻¹ := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : 0 < φ' n / φ n := div_pos (hφ' n hn) (hφ n hn)
    rw [← ENNReal.ofReal_inv_of_pos hpos, inv_div]
  rw [limsup_congr hcongr, limsup_inv_eq_inv_liminf]
  constructor
  · intro h
    rw [h, inv_one]
  · intro h
    simpa [inv_inv] using congrArg Inv.inv h

private lemma limsup_ennreal_ofReal_eq_one_iff {g : ℕ → ℝ}
    (hg : ∀ᶠ n : ℕ in atTop, 0 ≤ g n) :
    limsup (fun n ↦ ENNReal.ofReal (g n)) atTop = 1 ↔
      limsup (fun n ↦ ((g n : ℝ) : EReal)) atTop = 1 := by
  have hle_iff :
      limsup (fun n ↦ ENNReal.ofReal (g n)) atTop ≤ 1 ↔
        limsup (fun n ↦ ((g n : ℝ) : EReal)) atTop ≤ 1 := by
    constructor
    · intro h
      refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
      induction b with
      | bot => exact absurd hb not_lt_bot
      | top => exact le_top
      | coe r =>
        have hr1 : 1 < r := EReal.coe_lt_coe_iff.mp (by simpa using hb)
        have hlt : limsup (fun n ↦ ENNReal.ofReal (g n)) atTop < ENNReal.ofReal r :=
          lt_of_le_of_lt h (by simpa using (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hr1)
        have hev := eventually_lt_of_limsup_lt hlt
        refine limsup_le_of_le (by isBoundedDefault) ?_
        filter_upwards [hev, hg] with n hgn h0
        exact EReal.coe_le_coe_iff.mpr
          ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hgn).le
    · intro h
      refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
      induction b with
      | top => exact le_top
      | coe r =>
        have hr1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hb
        have hlt : limsup (fun n ↦ ((g n : ℝ) : EReal)) atTop < ((r : ℝ) : EReal) :=
          lt_of_le_of_lt h (EReal.coe_lt_coe_iff.mpr hr1)
        have hev := eventually_lt_of_limsup_lt hlt
        refine limsup_le_of_le (by isBoundedDefault) ?_
        filter_upwards [hev] with n hgn
        have hgn' : g n < (r : ℝ) := EReal.coe_lt_coe_iff.mp hgn
        exact (ENNReal.ofReal_le_ofReal hgn'.le).trans_eq (ENNReal.ofReal_coe_nnreal)
  have hge_iff :
      1 ≤ limsup (fun n ↦ ENNReal.ofReal (g n)) atTop ↔
        1 ≤ limsup (fun n ↦ ((g n : ℝ) : EReal)) atTop := by
    constructor
    · intro h
      refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
      induction b with
      | bot => exact bot_le
      | top => exact absurd hb not_top_lt
      | coe r =>
        have hr1 : r < 1 := EReal.coe_lt_coe_iff.mp (by simpa using hb)
        rcases le_or_gt r 0 with hr0 | hr0
        · exact (EReal.coe_le_coe_iff.mpr hr0).trans <|
            (le_liminf_of_le (by isBoundedDefault)
              (hg.mono fun _ h0 ↦ EReal.coe_nonneg.mpr h0)).trans
              (liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault))
        · have hlt : ENNReal.ofReal r < limsup (fun n ↦ ENNReal.ofReal (g n)) atTop :=
            lt_of_lt_of_le
              (by simpa using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hr1) h
          have hfreq := frequently_lt_of_lt_limsup (h := hlt)
          refine le_limsup_of_frequently_le ?_ (by isBoundedDefault)
          exact (hfreq.and_eventually hg).mono fun n ⟨hgn, _⟩ ↦
            EReal.coe_le_coe_iff.mpr ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr0.le).mp hgn).le
    · intro h
      refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
      induction b with
      | top => exact absurd hb not_top_lt
      | coe r =>
        have hr1 : (r : ℝ) < 1 := by exact_mod_cast hb
        have hlt : ((r : ℝ) : EReal) < limsup (fun n ↦ ((g n : ℝ) : EReal)) atTop :=
          lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hr1) h
        have hfreq := frequently_lt_of_lt_limsup (h := hlt)
        refine le_limsup_of_frequently_le ?_ (by isBoundedDefault)
        exact hfreq.mono fun n hgn ↦
          (ENNReal.ofReal_coe_nnreal (p := r)).symm.trans_le
            (ENNReal.ofReal_le_ofReal (EReal.coe_lt_coe_iff.mp hgn).le)
  exact ⟨fun h ↦ le_antisymm (hle_iff.mp h.le) (hge_iff.mp h.ge),
    fun h ↦ le_antisymm (hle_iff.mpr h.le) (hge_iff.mpr h.ge)⟩

private lemma limsup_ereal_add_eq_of_tendsto_zero {f g : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 0)) :
    limsup (fun n ↦ ((f n + g n : ℝ) : EReal)) atTop =
      limsup (fun n ↦ ((g n : ℝ) : EReal)) atTop := by
  have hle : ∀ {u v : ℕ → ℝ}, Tendsto u atTop (𝓝 0) →
      limsup (fun n ↦ ((u n + v n : ℝ) : EReal)) atTop ≤
        limsup (fun n ↦ ((v n : ℝ) : EReal)) atTop := by
    intro u v hu
    refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
    induction b with
    | bot => exact absurd hb not_lt_bot
    | top => exact le_top
    | coe r =>
      obtain ⟨s, hs1, hs2⟩ := EReal.exists_between_coe_real hb
      have hr_s : 0 < r - s := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hs2)
      have hv_ev := eventually_lt_of_limsup_lt hs1
      have hu_ev := hu.eventually (gt_mem_nhds hr_s)
      refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [hv_ev, hu_ev] with n hvn hun
      have hvn' : v n < s := EReal.coe_lt_coe_iff.mp hvn
      exact EReal.coe_le_coe_iff.mpr (by linarith)
  refine le_antisymm (hle hf) ?_
  have hneg : Tendsto (fun n ↦ -f n) atTop (𝓝 0) := by simpa using hf.neg
  simpa only [neg_add_cancel_left] using hle (v := fun n ↦ f n + g n) hneg

private lemma log_natCast_nonneg (m : ℕ) : 0 ≤ Real.log (m : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · exact Real.log_nonneg (Nat.one_le_cast.mpr hm)

/-- Characterization of non-emptiness of `upperFastKhintchineSet ψ`: it is non-empty if and only
if `ψ` is limsup-equivalent to a positive non-decreasing function. -/
theorem upperFastKhintchineSet_nonempty_iff {ψ : ℕ → ℝ}
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ψ n)
    (hdiv : Tendsto (fun n : ℕ ↦ ψ n / n) atTop atTop) :
    (upperFastKhintchineSet ψ).Nonempty ↔
      ∃ φ : ℕ → ℝ, (∀ n : ℕ, 1 ≤ n → 0 < φ n) ∧
        (∀ m n : ℕ, 1 ≤ m → m ≤ n → φ m ≤ φ n) ∧
        IsLimsupEquiv ψ φ := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    rw [mem_upperFastKhintchineSet_iff] at hx
    let φ : ℕ → ℝ := fun n ↦ (∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k)) + 1
    refine ⟨φ, ?_, ?_, ?_⟩
    · intro n _
      have hsum : 0 ≤ ∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k) :=
        Finset.sum_nonneg fun k _ ↦ log_natCast_nonneg _
      dsimp only [φ]
      linarith
    · intro m n _ hmn
      dsimp only [φ]
      have hsub : Finset.Icc 1 m ⊆ Finset.Icc 1 n := Finset.Icc_subset_Icc_right hmn
      linarith [Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
        log_natCast_nonneg (cfDigit x k)]
    · rw [isLimsupEquiv_def, limsup_ennreal_ofReal_eq_one_iff]
      · have hcongr : (fun n : ℕ ↦ ((φ n / ψ n : ℝ) : EReal)) =
            fun n : ℕ ↦ ((1 / ψ n +
              (∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k)) / ψ n : ℝ) : EReal) := by
          ext n
          dsimp only [φ]
          rw [add_div, add_comm]
        rw [hcongr]
        have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ψ n) atTop (𝓝 0) :=
          (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_atTop_of_div_nat_tendsto_atTop hdiv)
        rw [limsup_ereal_add_eq_of_tendsto_zero hinv]
        exact hx.2
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hsum : 0 ≤ ∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k) :=
          Finset.sum_nonneg fun k _ ↦ log_natCast_nonneg _
        exact div_nonneg (by dsimp only [φ]; linarith) (hpos n hn).le
  · rintro ⟨φ, hφpos, hφmono, hequiv⟩
    have hex : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ((k + 1 : ℕ) : ℝ) ^ 2 ≤ ψ n / n :=
      fun k ↦ eventually_atTop.mp (hdiv.eventually_ge_atTop (((k + 1 : ℕ) : ℝ) ^ 2))
    let seq : ℕ → ℕ := Nat.rec 1 fun k prev ↦ max (prev + 1) (Classical.choose (hex k))
    have hseq0 : seq 0 = 1 := rfl
    have hseq_lt : ∀ k : ℕ, seq k < seq (k + 1) := fun k ↦
      lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    have hseq_strict : StrictMono seq := strictMono_nat_of_lt_succ hseq_lt
    have hseq_ge_succ : ∀ k : ℕ, k + 1 ≤ seq k := by
      intro k
      induction k with
      | zero => simp [hseq0]
      | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hseq_lt k))
    have hseq_bound : ∀ k : ℕ, 1 ≤ k → ∀ n ≥ seq k, (k : ℝ) ^ 2 ≤ ψ n / n := by
      intro k hk n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      exact Classical.choose_spec (hex m) n (le_trans (le_max_right _ _) hn)
    have hidx_ex : ∀ n : ℕ, ∃ k : ℕ, n < seq (k + 1) :=
      fun n ↦ ⟨n, by have := hseq_ge_succ (n + 1); omega⟩
    let idx : ℕ → ℕ := fun n ↦ Nat.find (hidx_ex n)
    have hidx_lt : ∀ n : ℕ, n < seq (idx n + 1) := fun n ↦ Nat.find_spec (hidx_ex n)
    have hidx_le : ∀ n : ℕ, 1 ≤ n → seq (idx n) ≤ n := by
      intro n hn
      rcases Nat.eq_zero_or_pos (idx n) with h0 | hpos_idx
      · rw [h0, hseq0]
        exact hn
      · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hpos_idx
        have hnot := Nat.find_min (hidx_ex n) (show m < idx n by omega)
        rw [hm]
        exact not_lt.mp hnot
    have hidx_mono : Monotone idx := by
      intro m n hmn
      exact Nat.find_min' (hidx_ex m) (lt_of_le_of_lt hmn (hidx_lt n))
    have hidx_tend : Tendsto idx atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro K
      refine ⟨seq K, fun n hn ↦ ?_⟩
      have hlt : K < idx n + 1 := hseq_strict.lt_iff_lt.mp (lt_of_le_of_lt hn (hidx_lt n))
      omega
    let α : ℕ → ℝ := fun n ↦ (idx n : ℝ) + 1
    have hα_ge : ∀ n : ℕ, 1 ≤ α n := fun n ↦ by
      dsimp only [α]
      linarith [Nat.cast_nonneg (α := ℝ) (idx n)]
    have hα_mono : Monotone α := fun m n hmn ↦ by
      dsimp only [α]
      have : (idx m : ℝ) ≤ (idx n : ℝ) := Nat.cast_le.mpr (hidx_mono hmn)
      linarith
    have hlogα_nonneg : ∀ n : ℕ, 0 ≤ Real.log (α n) := fun n ↦ Real.log_nonneg (hα_ge n)
    have hlogα_tend : Tendsto (fun n ↦ Real.log (α n)) atTop atTop := by
      refine Real.tendsto_log_atTop.comp ?_
      exact (tendsto_natCast_atTop_atTop.comp hidx_tend).atTop_add tendsto_const_nhds
    have hsumα_div_nat :
        Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.Icc 1 n, Real.log (α j)) / n) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro M
      let M' : ℝ := max M 0
      have hM'0 : 0 ≤ M' := le_max_right M 0
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hlogα_tend.eventually_ge_atTop (2 * M'))
      let N₁ : ℕ := max N 1
      refine ⟨2 * N₁, fun n hn ↦ ?_⟩
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hsub : Finset.Icc N₁ n ⊆ Finset.Icc 1 n :=
        Finset.Icc_subset_Icc_left (le_max_right _ _)
      have hsum1 : (∑ j ∈ Finset.Icc N₁ n, (2 * M')) ≤ ∑ j ∈ Finset.Icc 1 n, Real.log (α j) := by
        calc (∑ j ∈ Finset.Icc N₁ n, (2 * M'))
            ≤ ∑ j ∈ Finset.Icc N₁ n, Real.log (α j) :=
              Finset.sum_le_sum fun j hj ↦
                hN j (le_trans (le_max_left N 1) (Finset.mem_Icc.mp hj).1)
          _ ≤ ∑ j ∈ Finset.Icc 1 n, Real.log (α j) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hlogα_nonneg j
      have hcard : (n : ℝ) / 2 ≤ ((n + 1 - N₁ : ℕ) : ℝ) := by
        have hnat : n ≤ 2 * (n + 1 - N₁) := by omega
        have hcast : (n : ℝ) ≤ 2 * ((n + 1 - N₁ : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hsum2 : (n : ℝ) * M' ≤ ∑ j ∈ Finset.Icc 1 n, Real.log (α j) := by
        have hconst : ∑ j ∈ Finset.Icc N₁ n, (2 * M') = ((n + 1 - N₁ : ℕ) : ℝ) * (2 * M') := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        rw [hconst] at hsum1
        nlinarith
      have hdiv_ge : M' ≤ (∑ j ∈ Finset.Icc 1 n, Real.log (α j)) / n :=
        (le_div_iff₀ hn_pos).mpr (by linarith)
      exact (le_max_left M 0).trans hdiv_ge
    have hsumα_div_ψ :
        Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.Icc 1 n, Real.log (α j)) / ψ n) atTop (𝓝 0) := by
      have hinv_idx : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (idx n : ℝ)) atTop (𝓝 0) :=
        (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.comp hidx_tend)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_idx ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn
        exact div_nonneg (Finset.sum_nonneg fun j _ ↦ hlogα_nonneg j) (hpos n hn).le
      · filter_upwards [eventually_ge_atTop (seq 1)] with n hn
        have hn1 : 1 ≤ n := le_trans (by have := hseq_ge_succ 1; omega) hn
        have hk1 : 1 ≤ idx n := by
          have hlt : 1 < idx n + 1 := hseq_strict.lt_iff_lt.mp (lt_of_le_of_lt hn (hidx_lt n))
          omega
        have hk_pos : (0 : ℝ) < (idx n : ℝ) := Nat.cast_pos.mpr hk1
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
        have hψ_ge : ((idx n : ℝ) ^ 2) * n ≤ ψ n :=
          (le_div_iff₀ hn_pos).mp (hseq_bound (idx n) hk1 n (hidx_le n hn1))
        have hsum_le : (∑ j ∈ Finset.Icc 1 n, Real.log (α j)) ≤ n * Real.log (α n) := by
          calc (∑ j ∈ Finset.Icc 1 n, Real.log (α j))
              ≤ ∑ j ∈ Finset.Icc 1 n, Real.log (α n) :=
                Finset.sum_le_sum fun j hj ↦
                  Real.log_le_log (by linarith [hα_ge j]) (hα_mono (Finset.mem_Icc.mp hj).2)
            _ = n * Real.log (α n) := by
                rw [Finset.sum_const, Nat.card_Icc, show n + 1 - 1 = n by omega, nsmul_eq_mul]
        have hlog_le : Real.log (α n) ≤ (idx n : ℝ) := by
          have h := Real.log_le_sub_one_of_pos (by linarith [hα_ge n] : 0 < α n)
          dsimp only [α] at h ⊢
          linarith
        have hnum_le : (∑ j ∈ Finset.Icc 1 n, Real.log (α j)) ≤ n * (idx n : ℝ) :=
          hsum_le.trans (mul_le_mul_of_nonneg_left hlog_le hn_pos.le)
        have hden_pos : 0 < ((idx n : ℝ) ^ 2) * n := by positivity
        calc (∑ j ∈ Finset.Icc 1 n, Real.log (α j)) / ψ n
            ≤ (n * (idx n : ℝ)) / (((idx n : ℝ) ^ 2) * n) :=
              div_le_div₀ (by positivity) hnum_le hden_pos hψ_ge
          _ = 1 / (idx n : ℝ) := by field_simp [hk_pos.ne', hn_pos.ne']
    let φ' : ℕ → ℝ := fun n ↦ if n = 0 then 0 else φ n + ∑ j ∈ Finset.Icc 1 n, Real.log (α j)
    have hφ'0 : φ' 0 = 0 := rfl
    have hφ'pos : ∀ n : ℕ, 1 ≤ n → 0 < φ' n := by
      intro n hn
      dsimp only [φ']
      rw [ite_eq_right_iff.mpr (by omega)]
      have hsum : 0 ≤ ∑ j ∈ Finset.Icc 1 n, Real.log (α j) :=
        Finset.sum_nonneg fun j _ ↦ hlogα_nonneg j
      linarith [hφpos n hn]
    have hφ'mono : ∀ m n : ℕ, 1 ≤ m → m ≤ n → φ' m ≤ φ' n := by
      intro m n hm hmn
      dsimp only [φ']
      rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
      have hsub : Finset.Icc 1 m ⊆ Finset.Icc 1 n := Finset.Icc_subset_Icc_right hmn
      linarith [hφmono m n hm hmn,
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hlogα_nonneg j]
    have hφ'div : Tendsto (fun n : ℕ ↦ φ' n / n) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ hsumα_div_nat
      filter_upwards [eventually_ge_atTop 1] with n hn
      dsimp only [φ']
      rw [ite_eq_right_iff.mpr (by omega)]
      have hle : ∑ j ∈ Finset.Icc 1 n, Real.log (α j) ≤
          φ n + ∑ j ∈ Finset.Icc 1 n, Real.log (α j) := by linarith [hφpos n hn]
      exact div_le_div_of_nonneg_right hle (Nat.cast_nonneg n)
    obtain ⟨hx01, _, hxtend⟩ := cf_log_sum_div_tendsto_one hφ'0 hφ'pos hφ'mono hφ'div
    refine ⟨GenContFract.infEvalInt 0
      (fun n ↦ if n = 0 then 1 else ⌊Real.exp (φ' n - φ' (n - 1))⌋₊), ?_⟩
    rw [mem_upperFastKhintchineSet_iff]
    refine ⟨hx01, ?_⟩
    have hφ_lim : limsup (fun n : ℕ ↦ ((φ n / ψ n : ℝ) : EReal)) atTop = 1 := by
      rw [isLimsupEquiv_def] at hequiv
      refine (limsup_ennreal_ofReal_eq_one_iff ?_).mp hequiv
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact div_nonneg (hφpos n hn).le (hpos n hn).le
    have hφ'_lim : limsup (fun n : ℕ ↦ ((φ' n / ψ n : ℝ) : EReal)) atTop = 1 := by
      have hcongr : (fun n : ℕ ↦ ((φ' n / ψ n : ℝ) : EReal)) =ᶠ[atTop]
          fun n : ℕ ↦
            (((∑ j ∈ Finset.Icc 1 n, Real.log (α j)) / ψ n + φ n / ψ n : ℝ) : EReal) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        dsimp only [φ']
        rw [ite_eq_right_iff.mpr (by omega), add_div, add_comm]
      rw [limsup_congr hcongr, limsup_ereal_add_eq_of_tendsto_zero hsumα_div_ψ, hφ_lim]
    have hmul_congr :
        (fun n : ℕ ↦ (((∑ k ∈ Finset.Icc 1 n,
          Real.log (cfDigit (GenContFract.infEvalInt 0
            (fun n ↦ if n = 0 then 1 else ⌊Real.exp (φ' n - φ' (n - 1))⌋₊)) k)) /
              ψ n : ℝ) : EReal)) =ᶠ[atTop]
        fun n : ℕ ↦ ((((∑ k ∈ Finset.Icc 1 n,
          Real.log (cfDigit (GenContFract.infEvalInt 0
            (fun n ↦ if n = 0 then 1 else ⌊Real.exp (φ' n - φ' (n - 1))⌋₊)) k)) / φ' n) *
              (φ' n / ψ n) : ℝ) : EReal) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      congr 1
      have hne : φ' n ≠ 0 := (hφ'pos n hn).ne'
      field_simp [hne]
    rw [limsup_congr hmul_congr]
    exact limsup_ereal_eq_one_of_tendsto_one_mul hxtend hφ'_lim

private noncomputable def tailMin (ψ : ℕ → ℝ) (n : ℕ) : ℝ :=
  sInf (ψ '' Set.Ici n)

private lemma tailMin_exists_min {ψ : ℕ → ℝ}
    (hdiv : Tendsto (fun n : ℕ ↦ ψ n / n) atTop atTop) (n : ℕ) :
    ∃ k : ℕ, n ≤ k ∧ tailMin ψ n = ψ k ∧ ∀ j : ℕ, n ≤ j → ψ k ≤ ψ j := by
  have hinf : Tendsto ψ atTop atTop := tendsto_atTop_of_div_nat_tendsto_atTop hdiv
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hinf.eventually_ge_atTop (ψ n))
  let M' : ℕ := max M n
  have hne : (Finset.Icc n M').Nonempty := ⟨n, Finset.left_mem_Icc.mpr (le_max_right M n)⟩
  obtain ⟨k, hk_mem, hk_min⟩ := Finset.exists_min_image (Finset.Icc n M') ψ hne
  have hnk : n ≤ k := (Finset.mem_Icc.mp hk_mem).1
  have hleast : ∀ j : ℕ, n ≤ j → ψ k ≤ ψ j := by
    intro j hj
    rcases le_or_gt j M' with hjM | hjM
    · exact hk_min j (Finset.mem_Icc.mpr ⟨hj, hjM⟩)
    · exact (hk_min n (Finset.left_mem_Icc.mpr (le_max_right M n))).trans
        (hM j (le_trans (le_max_left M n) hjM.le))
  have hisLeast : IsLeast (ψ '' Set.Ici n) (ψ k) :=
    ⟨⟨k, hnk, rfl⟩, by rintro _ ⟨j, hj, rfl⟩; exact hleast j hj⟩
  exact ⟨k, hnk, hisLeast.csInf_eq, hleast⟩

private lemma tailMin_le {ψ : ℕ → ℝ}
    (hdiv : Tendsto (fun n : ℕ ↦ ψ n / n) atTop atTop) (n : ℕ) :
    tailMin ψ n ≤ ψ n := by
  obtain ⟨k, _, hkeq, hmin⟩ := tailMin_exists_min hdiv n
  rw [hkeq]
  exact hmin n le_rfl

private lemma tailMin_pos {ψ : ℕ → ℝ} (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ψ n)
    (hdiv : Tendsto (fun n : ℕ ↦ ψ n / n) atTop atTop) {n : ℕ} (hn : 1 ≤ n) :
    0 < tailMin ψ n := by
  obtain ⟨k, hnk, hkeq, _⟩ := tailMin_exists_min hdiv n
  rw [hkeq]
  exact hpos k (le_trans hn hnk)

private lemma tailMin_mono {ψ : ℕ → ℝ}
    (hdiv : Tendsto (fun n : ℕ ↦ ψ n / n) atTop atTop) {m n : ℕ} (hmn : m ≤ n) :
    tailMin ψ m ≤ tailMin ψ n := by
  obtain ⟨k₁, _, hk₁eq, hk₁min⟩ := tailMin_exists_min hdiv m
  obtain ⟨k₂, hnk₂, hk₂eq, _⟩ := tailMin_exists_min hdiv n
  rw [hk₁eq, hk₂eq]
  exact hk₁min k₂ (le_trans hmn hnk₂)

private lemma tailMin_div_nat_tendsto_atTop {ψ : ℕ → ℝ} (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ψ n)
    (hdiv : Tendsto (fun n : ℕ ↦ ψ n / n) atTop atTop) :
    Tendsto (fun n : ℕ ↦ tailMin ψ n / n) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro C
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hdiv.eventually_ge_atTop C)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  obtain ⟨k, hnk, hkeq, _⟩ := tailMin_exists_min hdiv n
  have hkN : N ≤ k := le_trans (le_trans (le_max_left N 1) hn) hnk
  have hψk_pos : 0 < ψ k := hpos k (le_trans hn1 hnk)
  have hdiv_le : ψ k / k ≤ ψ k / n :=
    div_le_div_of_nonneg_left hψk_pos.le (Nat.cast_pos.mpr hn1) (Nat.cast_le.mpr hnk)
  rw [hkeq]
  exact (hN k hkN).trans hdiv_le

private lemma tailMin_eq_succ_of_ne {ψ : ℕ → ℝ}
    (hdiv : Tendsto (fun n : ℕ ↦ ψ n / n) atTop atTop) {n : ℕ} (hne : tailMin ψ n ≠ ψ n) :
    tailMin ψ n = tailMin ψ (n + 1) := by
  refine le_antisymm (tailMin_mono hdiv (Nat.le_succ n)) ?_
  obtain ⟨k, hnk, hkeq, _⟩ := tailMin_exists_min hdiv n
  have hk_ne : k ≠ n := by
    intro hk
    rw [hk] at hkeq
    exact hne hkeq
  have hk_ge : n + 1 ≤ k := by omega
  obtain ⟨j, _, hjeq, hjmin⟩ := tailMin_exists_min hdiv (n + 1)
  rw [hjeq, hkeq]
  exact hjmin k hk_ge

private lemma tailMin_frequently_eq {ψ : ℕ → ℝ} (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ψ n)
    (hdiv : Tendsto (fun n : ℕ ↦ ψ n / n) atTop atTop) :
    ∃ᶠ n in atTop, tailMin ψ n = ψ n := by
  by_contra hnot
  rw [Filter.not_frequently] at hnot
  obtain ⟨N, hN⟩ := eventually_atTop.mp hnot
  have hconst : ∀ m : ℕ, tailMin ψ (N + m) = tailMin ψ N := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← add_assoc, ← tailMin_eq_succ_of_ne hdiv (hN (N + m) (Nat.le_add_right N m)), ih]
  have hinf : Tendsto (tailMin ψ) atTop atTop :=
    tendsto_atTop_of_div_nat_tendsto_atTop (tailMin_div_nat_tendsto_atTop hpos hdiv)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hinf.eventually_gt_atTop (tailMin ψ N))
  have hlt := hM (N + M) (Nat.le_add_left M N)
  rw [hconst M] at hlt
  exact lt_irrefl _ hlt

/-- The upper fast Khintchine set `upperFastKhintchineSet ψ` is always non-empty whenever
`ψ n > 0` for `n ≥ 1` and `ψ n / n → ∞`. -/
theorem upperFastKhintchineSet_nonempty {ψ : ℕ → ℝ}
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ψ n)
    (hdiv : Tendsto (fun n : ℕ ↦ ψ n / n) atTop atTop) :
    (upperFastKhintchineSet ψ).Nonempty := by
  rw [upperFastKhintchineSet_nonempty_iff hpos hdiv]
  refine ⟨tailMin ψ, fun n hn ↦ tailMin_pos hpos hdiv hn,
    fun _ _ _ hmn ↦ tailMin_mono hdiv hmn, ?_⟩
  rw [isLimsupEquiv_def]
  refine le_antisymm ?_ ?_
  · refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hle : tailMin ψ n / ψ n ≤ 1 := (div_le_one (hpos n hn)).mpr (tailMin_le hdiv n)
    simpa using ENNReal.ofReal_le_ofReal hle
  · refine le_limsup_of_frequently_le ?_ (by isBoundedDefault)
    refine ((tailMin_frequently_eq hpos hdiv).and_eventually (eventually_ge_atTop 1)).mono ?_
    rintro n ⟨heq, hn⟩
    rw [heq, div_self (hpos n hn).ne', ENNReal.ofReal_one]

end EquivalenceAndNonemptiness

section UpperBoundAndProductDimension

private lemma one_le_cfDigit_of_mem_upperFastKhintchineSet {ψ : ℕ → ℝ}
    (hdiv : Tendsto (fun n : ℕ ↦ ψ n / n) atTop atTop)
    {x : ℝ} (hx : x ∈ upperFastKhintchineSet ψ) :
    ∀ k : ℕ, 1 ≤ k → 1 ≤ cfDigit x k := by
  rw [mem_upperFastKhintchineSet_iff] at hx
  obtain ⟨hx01, hlim⟩ := hx
  have hxIco : x ∈ Ico (0 : ℝ) 1 := ⟨hx01.1.le, hx01.2⟩
  intro k hk
  by_contra hlt
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hgm_not_pos : ¬ 0 < gaussMap^[m] x := fun hpos ↦
    hlt ((GenContFract.one_le_cfDigit_succ_iff hxIco m).mpr hpos)
  have hgm0 : gaussMap^[m] x = 0 :=
    le_antisymm (not_lt.mp hgm_not_pos) (GenContFract.iterate_gaussMap_mem_Ico hxIco m).1
  have hgm_all : ∀ j : ℕ, gaussMap^[m + j] x = 0 := by
    intro j
    induction j with
    | zero => simpa using hgm0
    | succ j ih =>
      rw [← add_assoc, Function.iterate_succ_apply', ih, GenContFract.gaussMap_zero]
  have hdigit_zero : ∀ i : ℕ, m < i → cfDigit x i = 0 := by
    intro i hi
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = m + j + 1 := ⟨i - m - 1, by omega⟩
    rw [GenContFract.cfDigit_succ, hgm_all j, GenContFract.gaussDigit_zero]
    rfl
  have hsum_const : ∀ n : ℕ, m ≤ n →
      ∑ i ∈ Finset.Icc 1 n, Real.log (cfDigit x i) =
        ∑ i ∈ Finset.Icc 1 m, Real.log (cfDigit x i) := by
    intro n hmn
    refine (Finset.sum_subset (Finset.Icc_subset_Icc_right hmn) fun i hi hni ↦ ?_).symm
    have hi_gt : m < i := by
      have hi' := Finset.mem_Icc.mp hi
      rw [Finset.mem_Icc] at hni
      omega
    rw [hdigit_zero i hi_gt, Nat.cast_zero, Real.log_zero]
  set C : ℝ := ∑ i ∈ Finset.Icc 1 m, Real.log (cfDigit x i)
  have htend0 : Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.Icc 1 n, Real.log (cfDigit x i)) / ψ n)
      atTop (𝓝 0) := by
    have hC0 : Tendsto (fun n : ℕ ↦ C / ψ n) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := C)).div_atTop (tendsto_atTop_of_div_nat_tendsto_atTop hdiv)
    refine hC0.congr' ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    rw [hsum_const n hn]
  have hlim0 :
      limsup (fun n : ℕ ↦ (((∑ i ∈ Finset.Icc 1 n, Real.log (cfDigit x i)) / ψ n : ℝ) : EReal))
        atTop = 0 :=
    ((EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp htend0).limsup_eq
  rw [hlim0] at hlim
  exact zero_ne_one hlim

/-- For any `ε > 0`, the upper fast Khintchine set `upperFastKhintchineSet ψ` is contained
in the upper product set `upperLimsupProdSet (fun n ↦ (1 - ε) * ψ n) (Real.exp 1)`. -/
theorem upperFastKhintchineSet_subset_upperLimsupProdSet {ψ : ℕ → ℝ}
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ψ n)
    (hdiv : Tendsto (fun n : ℕ ↦ ψ n / n) atTop atTop)
    {ε : ℝ} (hε0 : 0 < ε) :
    upperFastKhintchineSet ψ ⊆
      upperLimsupProdSet (fun n ↦ (1 - ε) * ψ n) (Real.exp 1) := by
  intro x hx
  have ha1 : ∀ k : ℕ, 1 ≤ k → 1 ≤ cfDigit x k :=
    one_le_cfDigit_of_mem_upperFastKhintchineSet hdiv hx
  rw [mem_upperFastKhintchineSet_iff] at hx
  rw [mem_upperLimsupProdSet_iff]
  refine ⟨hx.1, ?_⟩
  have hlt : ((1 - ε : ℝ) : EReal) <
      limsup (fun n : ℕ ↦ (((∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k)) / ψ n : ℝ) : EReal))
        atTop := by
    rw [hx.2]
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  have hfreq := frequently_lt_of_lt_limsup (h := hlt)
  refine (hfreq.and_eventually (eventually_ge_atTop 1)).mono fun n ⟨hn, hn1⟩ ↦ ?_
  have hn' : 1 - ε < (∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k)) / ψ n :=
    EReal.coe_lt_coe_iff.mp hn
  have hmul : (1 - ε) * ψ n < ∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k) :=
    (lt_div_iff₀ (hpos n hn1)).mp hn'
  have hprod_pos : (0 : ℝ) < (cfPartialQuotProd x n : ℝ) := by
    rw [cfPartialQuotProd_def, Nat.cast_prod]
    exact Finset.prod_pos fun k hk ↦ Nat.cast_pos.mpr (ha1 k (Finset.mem_Icc.mp hk).1)
  rw [← log_cfPartialQuotProd_eq_sum_log (fun k hk _ ↦ ha1 k hk)] at hmul
  rw [Real.exp_one_rpow]
  exact ((Real.lt_log_iff_exp_lt hprod_pos).mp hmul).le

private lemma frequently_le_pow_of_lowerGrowthRate_lt {ψ : ℕ → ℝ}
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ψ n) {c : ℝ} (hc : 0 < c)
    (hb : lowerGrowthRate ψ < ENNReal.ofReal c) :
    ∃ᶠ n in atTop, ψ n ≤ c ^ n := by
  rw [lowerGrowthRate_def] at hb
  have hof : ENNReal.ofReal c = EReal.exp ((Real.log c : ℝ) : EReal) := by
    rw [EReal.exp_coe, Real.exp_log hc]
  rw [hof, EReal.exp_lt_exp_iff] at hb
  have hfreq := frequently_lt_of_liminf_lt (h := hb)
  refine (hfreq.and_eventually (eventually_ge_atTop 1)).mono fun n ⟨hn, hn1⟩ ↦ ?_
  have hn' : Real.log (ψ n) / n < Real.log c := EReal.coe_lt_coe_iff.mp hn
  have hmul : Real.log (ψ n) < n * Real.log c := by
    rw [mul_comm]
    exact (div_lt_iff₀ (Nat.cast_pos.mpr hn1)).mp hn'
  rw [← Real.log_pow] at hmul
  exact ((Real.log_lt_log_iff (hpos n hn1) (pow_pos hc n)).mp hmul).le

private lemma eventually_pow_le_of_lt_lowerGrowthRate {ψ : ℕ → ℝ}
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ψ n) {c : ℝ} (hc : 0 < c)
    (hb : ENNReal.ofReal c < lowerGrowthRate ψ) :
    ∀ᶠ n in atTop, c ^ n ≤ ψ n := by
  rw [lowerGrowthRate_def] at hb
  have hof : ENNReal.ofReal c = EReal.exp ((Real.log c : ℝ) : EReal) := by
    rw [EReal.exp_coe, Real.exp_log hc]
  rw [hof, EReal.exp_lt_exp_iff] at hb
  have hev := eventually_lt_of_lt_liminf hb
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  have hn' : Real.log c < Real.log (ψ n) / n := EReal.coe_lt_coe_iff.mp hn
  have hmul : n * Real.log c < Real.log (ψ n) := by
    rw [mul_comm]
    exact (lt_div_iff₀ (Nat.cast_pos.mpr hn1)).mp hn'
  rw [← Real.log_pow] at hmul
  exact ((Real.log_lt_log_iff (pow_pos hc n) (hpos n hn1)).mp hmul).le

private lemma upperLimsupProdSet_subset_of_eventually_le {φ ψ : ℕ → ℝ} {A : ℝ} (hA : 1 < A)
    (hle : ∀ᶠ n in atTop, φ n ≤ ψ n) :
    upperLimsupProdSet ψ A ⊆ upperLimsupProdSet φ A := by
  intro x hx
  rw [mem_upperLimsupProdSet_iff] at hx ⊢
  refine ⟨hx.1, (hx.2.and_eventually hle).mono fun n ⟨hprod, hle'⟩ ↦ ?_⟩
  exact (Real.rpow_le_rpow_of_exponent_le hA.le hle').trans hprod

private lemma lowerLimsupProdSet_subset_upperLimsupProdSet_of_frequently_le {φ ψ : ℕ → ℝ}
    {A : ℝ} (hA : 1 < A) (hle : ∃ᶠ n in atTop, ψ n ≤ φ n) :
    lowerLimsupProdSet φ A ⊆ upperLimsupProdSet ψ A := by
  intro x hx
  rw [mem_lowerLimsupProdSet_iff] at hx
  rw [mem_upperLimsupProdSet_iff]
  refine ⟨hx.1, (hle.and_eventually hx.2).mono fun n ⟨hle', hprod⟩ ↦ ?_⟩
  exact (Real.rpow_le_rpow_of_exponent_le hA.le hle').trans hprod

private lemma upperLimsupProdSet_subset_partialQuotProdInfSet {ψ : ℕ → ℝ} {A : ℝ} (hA : 1 < A)
    (hdiv : Tendsto (fun n : ℕ ↦ ψ n / n) atTop atTop) :
    upperLimsupProdSet ψ A ⊆ partialQuotProdInfSet := by
  intro x hx
  rw [mem_upperLimsupProdSet_iff] at hx
  rw [mem_partialQuotProdInfSet_iff]
  refine ⟨hx.1, eq_top_iff.mpr (le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_)⟩
  induction b with
  | bot => exact bot_le
  | top => exact absurd hb not_top_lt
  | coe r =>
    have hlogA : 0 < Real.log A := Real.log_pos hA
    have hmul_tend : Tendsto (fun n : ℕ ↦ Real.log A * (ψ n / n)) atTop atTop :=
      hdiv.const_mul_atTop hlogA
    have hev := hmul_tend.eventually_ge_atTop r
    refine le_limsup_of_frequently_le ?_ (by isBoundedDefault)
    refine (hx.2.and_eventually (hev.and (eventually_ge_atTop 1))).mono ?_
    rintro n ⟨hprod, hr, hn1⟩
    have hApos : 0 < A ^ ψ n := Real.rpow_pos_of_pos (by linarith) (ψ n)
    have hlog : ψ n * Real.log A ≤ Real.log (cfPartialQuotProd x n : ℝ) := by
      have h := Real.log_le_log hApos hprod
      rwa [Real.log_rpow (by linarith)] at h
    have hdiv_le : Real.log A * (ψ n / n) ≤ Real.log (cfPartialQuotProd x n : ℝ) / n := by
      rw [mul_div_assoc', mul_comm (Real.log A) (ψ n)]
      exact div_le_div_of_nonneg_right hlog (Nat.cast_nonneg n)
    exact EReal.coe_le_coe_iff.mpr (hr.trans hdiv_le)

private lemma ennreal_inv_add_one_eq_ofReal {b : ℝ≥0∞} (hb : b ≠ ⊤) :
    (b + 1)⁻¹ = ENNReal.ofReal (1 / (b.toReal + 1)) := by
  have hb0 : 0 ≤ b.toReal := ENNReal.toReal_nonneg
  rw [one_div, ENNReal.ofReal_inv_of_pos (by linarith), ENNReal.ofReal_add hb0 zero_le_one,
    ENNReal.ofReal_toReal hb, ENNReal.ofReal_one]

/-- Hausdorff dimension of the upper product set `upperLimsupProdSet ψ A` equals
`(lowerGrowthRate ψ + 1)⁻¹` for every `A > 1` and every positive `ψ` with `ψ n / n → ∞`. -/
theorem dimH_upperLimsupProdSet {ψ : ℕ → ℝ} {A : ℝ} (hA : 1 < A)
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ψ n)
    (hdiv : Tendsto (fun n : ℕ ↦ ψ n / n) atTop atTop) :
    dimH (upperLimsupProdSet ψ A) = (lowerGrowthRate ψ + 1)⁻¹ := by
  have hb1 : 1 ≤ lowerGrowthRate ψ := one_le_lowerGrowthRate hdiv
  by_cases hb_top : lowerGrowthRate ψ = ⊤
  · rw [hb_top, top_add, ENNReal.inv_top]
    refine le_antisymm ?_ bot_le
    have hbound : ∀ᶠ C : ℝ in atTop,
        dimH (upperLimsupProdSet ψ A) ≤ ENNReal.ofReal (1 / (C + 1)) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with C hC
      have hev := eventually_pow_le_of_lt_lowerGrowthRate hpos (by linarith)
        (hb_top ▸ ENNReal.ofReal_lt_top (r := C))
      exact (dimH_mono (upperLimsupProdSet_subset_of_eventually_le hA hev)).trans
        (dimH_upperLimsupProdSet_pow hA hC).le
    have htend : Tendsto (fun C : ℝ ↦ ENNReal.ofReal (1 / (C + 1))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun C : ℝ ↦ (1 : ℝ) / (C + 1)) atTop (𝓝 0) :=
        (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_id.atTop_add tendsto_const_nhds)
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h0
    exact ge_of_tendsto htend hbound
  · set r : ℝ := (lowerGrowthRate ψ).toReal
    have hr1 : 1 ≤ r := by
      have h1 : (1 : ℝ≥0∞).toReal ≤ (lowerGrowthRate ψ).toReal :=
        ENNReal.toReal_mono hb_top hb1
      simpa [r] using h1
    have hof_r : ENNReal.ofReal r = lowerGrowthRate ψ := ENNReal.ofReal_toReal hb_top
    have htarget : (lowerGrowthRate ψ + 1)⁻¹ = ENNReal.ofReal (1 / (r + 1)) :=
      ennreal_inv_add_one_eq_ofReal hb_top
    rw [htarget]
    refine le_antisymm ?_ ?_
    · rcases eq_or_lt_of_le hr1 with hr_eq | hr_gt
      · have hhalf : ENNReal.ofReal (1 / (r + 1)) = 1 / 2 := by
          rw [← hr_eq, show (1 : ℝ) + 1 = 2 by norm_num, one_div,
            ENNReal.ofReal_inv_of_pos (by norm_num), one_div]
          norm_num
        rw [hhalf, ← dimH_partialQuotProdInfSet]
        exact dimH_mono (upperLimsupProdSet_subset_partialQuotProdInfSet hA hdiv)
      · have hbound : ∀ᶠ ε : ℝ in 𝓝[>] 0,
            dimH (upperLimsupProdSet ψ A) ≤ ENNReal.ofReal (1 / (r - ε + 1)) := by
          filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hr_gt)] with ε ⟨hε0, hεr⟩
          have hlt_b : ENNReal.ofReal (r - ε) < lowerGrowthRate ψ := by
            rw [← hof_r]
            exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
          have hev := eventually_pow_le_of_lt_lowerGrowthRate hpos (by linarith) hlt_b
          exact (dimH_mono (upperLimsupProdSet_subset_of_eventually_le hA hev)).trans
            (dimH_upperLimsupProdSet_pow hA (by linarith)).le
        have htend : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (1 / (r - ε + 1)))
            (𝓝[>] 0) (𝓝 (ENNReal.ofReal (1 / (r + 1)))) := by
          have hlin : Tendsto (fun ε : ℝ ↦ r - ε + 1) (𝓝[>] 0) (𝓝 (r - 0 + 1)) :=
            ((tendsto_const_nhds (x := r)).sub (tendsto_id.mono_left nhdsWithin_le_nhds)).add
              tendsto_const_nhds
          have hinv : Tendsto (fun ε : ℝ ↦ 1 / (r - ε + 1)) (𝓝[>] 0) (𝓝 (1 / (r + 1))) := by
            simpa only [one_div, sub_zero] using hlin.inv₀ (by linarith)
          exact (ENNReal.continuous_ofReal.tendsto _).comp hinv
        have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
        exact ge_of_tendsto htend hbound
    · have hbound : ∀ᶠ ε : ℝ in 𝓝[>] 0,
          ENNReal.ofReal (1 / (r + ε + 1)) ≤ dimH (upperLimsupProdSet ψ A) := by
        filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε)
        have hlt_b : lowerGrowthRate ψ < ENNReal.ofReal (r + ε) := by
          rw [← hof_r]
          exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
        have hfreq := frequently_le_pow_of_lowerGrowthRate_lt hpos (by linarith) hlt_b
        exact (dimH_lowerLimsupProdSet_pow hA (by linarith)).symm.trans_le
          (dimH_mono (lowerLimsupProdSet_subset_upperLimsupProdSet_of_frequently_le hA hfreq))
      have htend : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (1 / (r + ε + 1)))
          (𝓝[>] 0) (𝓝 (ENNReal.ofReal (1 / (r + 1)))) := by
        have hlin : Tendsto (fun ε : ℝ ↦ r + ε + 1) (𝓝[>] 0) (𝓝 (r + 0 + 1)) :=
          ((tendsto_const_nhds (x := r)).add (tendsto_id.mono_left nhdsWithin_le_nhds)).add
            tendsto_const_nhds
        have hinv : Tendsto (fun ε : ℝ ↦ 1 / (r + ε + 1)) (𝓝[>] 0) (𝓝 (1 / (r + 1))) := by
          simpa only [one_div, add_zero] using hlin.inv₀ (by linarith)
        exact (ENNReal.continuous_ofReal.tendsto _).comp hinv
      have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
      exact le_of_tendsto htend hbound

/-- Upper bound for the Hausdorff dimension of `upperFastKhintchineSet ψ`. -/
theorem dimH_upperFastKhintchineSet_le {ψ : ℕ → ℝ}
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ψ n)
    (hdiv : Tendsto (fun n : ℕ ↦ ψ n / n) atTop atTop) :
    dimH (upperFastKhintchineSet ψ) ≤ (lowerGrowthRate ψ + 1)⁻¹ := by
  have hsub := upperFastKhintchineSet_subset_upperLimsupProdSet hpos hdiv (ε := 1 / 2)
    (by norm_num)
  have hc : (0 : ℝ) < 1 - 1 / 2 := by norm_num
  have hpos' : ∀ n : ℕ, 1 ≤ n → 0 < (1 - 1 / 2) * ψ n :=
    fun n hn ↦ mul_pos hc (hpos n hn)
  have hdiv' : Tendsto (fun n : ℕ ↦ (1 - 1 / 2) * ψ n / n) atTop atTop := by
    have h := hdiv.const_mul_atTop hc
    exact h.congr fun n ↦ by rw [mul_div_assoc]
  have hdim := dimH_upperLimsupProdSet (Real.one_lt_exp_iff.mpr zero_lt_one) hpos' hdiv'
  rw [lowerGrowthRate_const_mul hc hpos] at hdim
  exact (dimH_mono hsub).trans hdim.le

end UpperBoundAndProductDimension

section LowerBoundAndMainTheorem

private noncomputable def liaoRamsLog (φ : ℕ → ℝ) (c : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => φ 1
  | n + 2 => min (φ (n + 2)) (c * liaoRamsLog φ c (n + 1))

private lemma liaoRamsLog_pos {φ : ℕ → ℝ} {c : ℝ} (hc : 1 < c)
    (hφpos : ∀ n : ℕ, 1 ≤ n → 0 < φ n) :
    ∀ n : ℕ, 1 ≤ n → 0 < liaoRamsLog φ c n := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro _
    cases m with
    | zero => exact hφpos 1 le_rfl
    | succ k =>
      exact lt_min (hφpos (k + 2) (by omega)) (mul_pos (by linarith) (ih (by omega)))

private lemma liaoRamsLog_le_self (φ : ℕ → ℝ) (c : ℝ) :
    ∀ n : ℕ, 1 ≤ n → liaoRamsLog φ c n ≤ φ n
  | 0, h => absurd h (by omega)
  | 1, _ => le_rfl
  | _ + 2, _ => min_le_left _ _

private lemma liaoRamsLog_le_succ {φ : ℕ → ℝ} {c : ℝ} (hc : 1 < c)
    (hφpos : ∀ n : ℕ, 1 ≤ n → 0 < φ n)
    (hφmono : ∀ m n : ℕ, m ≤ n → φ m ≤ φ n) :
    ∀ n : ℕ, 1 ≤ n → liaoRamsLog φ c n ≤ liaoRamsLog φ c (n + 1) := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  change liaoRamsLog φ c (k + 1) ≤ min (φ (k + 2)) (c * liaoRamsLog φ c (k + 1))
  refine le_min ?_ ?_
  · exact (liaoRamsLog_le_self φ c (k + 1) (by omega)).trans (hφmono _ _ (Nat.le_succ _))
  · have hpos := liaoRamsLog_pos hc hφpos (k + 1) (by omega)
    nlinarith

private lemma liaoRamsLog_succ_le_mul (φ : ℕ → ℝ) (c : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    liaoRamsLog φ c (n + 1) ≤ c * liaoRamsLog φ c n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact min_le_right _ _

private lemma liaoRamsLog_frequently_eq_tailMin {ψ : ℕ → ℝ}
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ψ n)
    (hdiv : Tendsto (fun n : ℕ ↦ ψ n / n) atTop atTop)
    {bε : ℝ} (hbε1 : 1 < bε) (hb_lt : lowerGrowthRate ψ < ENNReal.ofReal bε) :
    ∃ᶠ n in atTop, liaoRamsLog (tailMin ψ) bε n = tailMin ψ n := by
  let φ := tailMin ψ
  let L := liaoRamsLog φ bε
  have hφpos : ∀ n : ℕ, 1 ≤ n → 0 < φ n := fun n hn ↦ tailMin_pos hpos hdiv hn
  by_contra hnot
  rw [Filter.not_frequently] at hnot
  obtain ⟨N, hN⟩ := eventually_atTop.mp hnot
  let N₀ : ℕ := max N 1
  have hN₀1 : 1 ≤ N₀ := le_max_right N 1
  have hgeom : ∀ m : ℕ, L (N₀ + m) = bε ^ m * L N₀ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hge1 : 1 ≤ N₀ + m := by omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hge1
      have hstep : L (N₀ + m + 1) = min (φ (N₀ + m + 1)) (bε * L (N₀ + m)) := by
        dsimp only [L]
        rw [hk]
        rfl
      have hne : L (N₀ + m + 1) ≠ φ (N₀ + m + 1) :=
        hN (N₀ + m + 1) (by omega)
      have hmin : min (φ (N₀ + m + 1)) (bε * L (N₀ + m)) = bε * L (N₀ + m) := by
        rcases min_cases (φ (N₀ + m + 1)) (bε * L (N₀ + m)) with ⟨heq, _⟩ | ⟨heq, _⟩
        · exact absurd (hstep.trans heq) hne
        · exact heq
      rw [← add_assoc, hstep, hmin, ih, pow_succ', mul_assoc]
  have hb_ne : lowerGrowthRate ψ ≠ ⊤ := ne_top_of_lt (hb_lt.trans ENNReal.ofReal_lt_top)
  let r : ℝ := (lowerGrowthRate ψ).toReal
  have hr_lt : r < bε := by
    have hof : ENNReal.ofReal r < ENNReal.ofReal bε := by
      rwa [ENNReal.ofReal_toReal hb_ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hof
  have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
  let c : ℝ := (r + bε) / 2
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  have hc_lt : c < bε := by dsimp only [c]; linarith
  have hb_lt_c : lowerGrowthRate ψ < ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_toReal hb_ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hc_pos).mpr (by dsimp only [c]; linarith)
  have hfreq := frequently_le_pow_of_lowerGrowthRate_lt hpos hc_pos hb_lt_c
  let C : ℝ := L N₀ / bε ^ N₀
  have hC_pos : 0 < C :=
    div_pos (liaoRamsLog_pos hbε1 hφpos N₀ hN₀1) (pow_pos (by linarith) N₀)
  have hratio_zero : Tendsto (fun n : ℕ ↦ (c / bε) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one (by linarith)).mpr hc_lt)
  have hev_lt : ∀ᶠ n : ℕ in atTop, c ^ n < ψ n := by
    filter_upwards [eventually_ge_atTop N₀, hratio_zero.eventually (gt_mem_nhds hC_pos)]
      with n hn hrat
    have hL_eq : L n = C * bε ^ n := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [hgeom m]
      dsimp only [C]
      rw [pow_add]
      field_simp [(pow_pos (by linarith : 0 < bε) N₀).ne']
    have hcn_lt : c ^ n < C * bε ^ n := by
      rw [div_pow, div_lt_iff₀ (pow_pos (by linarith) n)] at hrat
      exact hrat
    exact hcn_lt.trans_le
      (hL_eq ▸ (liaoRamsLog_le_self φ bε n (by omega)).trans (tailMin_le hdiv n))
  exact hfreq (hev_lt.mono fun _ h ↦ h.not_ge)

private lemma liaoRamsLog_frequently_eq_self {ψ : ℕ → ℝ}
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ψ n)
    (hdiv : Tendsto (fun n : ℕ ↦ ψ n / n) atTop atTop)
    {bε : ℝ} (hbε1 : 1 < bε) (hb_lt : lowerGrowthRate ψ < ENNReal.ofReal bε) :
    ∃ᶠ n in atTop, liaoRamsLog (tailMin ψ) bε n = ψ n := by
  classical
  let φ := tailMin ψ
  let L := liaoRamsLog φ bε
  rw [frequently_atTop]
  intro N
  have hfreqL := liaoRamsLog_frequently_eq_tailMin hpos hdiv hbε1 hb_lt
  obtain ⟨n, hnN, hLn⟩ := (frequently_atTop.mp hfreqL) (max N 1)
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hnN
  obtain ⟨k, hnk, hφk⟩ := (frequently_atTop.mp (tailMin_frequently_eq hpos hdiv)) n
  have hex : ∃ j : ℕ, n ≤ j ∧ φ j = ψ j := ⟨k, hnk, hφk⟩
  let m : ℕ := Nat.find hex
  have hm_spec : n ≤ m ∧ φ m = ψ m := Nat.find_spec hex
  have hstay : ∀ d : ℕ, d ≤ m - n → φ (n + d) = φ n ∧ L (n + d) = φ n := by
    intro d
    induction d with
    | zero => intro _; simpa using hLn
    | succ d ih =>
      intro hd
      have hnd_lt : n + d < m := by omega
      have hprev := ih (by omega)
      have hne : φ (n + d) ≠ ψ (n + d) := fun heq ↦
        Nat.find_min hex hnd_lt ⟨Nat.le_add_right n d, heq⟩
      have hφ_next : φ (n + d + 1) = φ n :=
        (tailMin_eq_succ_of_ne hdiv hne).symm.trans hprev.1
      have hge1 : 1 ≤ n + d := by omega
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hge1
      have hL_step : L (n + d + 1) = min (φ (n + d + 1)) (bε * L (n + d)) := by
        dsimp only [L]
        rw [hj]
        rfl
      have hφn_pos : 0 < φ n := tailMin_pos hpos hdiv hn1
      have hL_next : L (n + d + 1) = φ n := by
        rw [hL_step, hφ_next, hprev.2, min_eq_left (by nlinarith)]
      exact ⟨by rwa [← add_assoc], by rwa [← add_assoc]⟩
  have hm_eq := hstay (m - n) le_rfl
  rw [Nat.add_sub_of_le hm_spec.1] at hm_eq
  exact ⟨m, le_trans (le_max_left N 1) (le_trans hnN hm_spec.1),
    hm_eq.2.trans (hm_eq.1.symm.trans hm_spec.2)⟩

private lemma liaoRamsLog_div_nat_tendsto_atTop {ψ : ℕ → ℝ}
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ψ n)
    (hdiv : Tendsto (fun n : ℕ ↦ ψ n / n) atTop atTop)
    {bε : ℝ} (hbε1 : 1 < bε) :
    Tendsto (fun n : ℕ ↦ liaoRamsLog (tailMin ψ) bε n / n) atTop atTop := by
  let φ := tailMin ψ
  let L := liaoRamsLog φ bε
  have hφpos : ∀ n : ℕ, 1 ≤ n → 0 < φ n := fun n hn ↦ tailMin_pos hpos hdiv hn
  have hφdiv : Tendsto (fun n : ℕ ↦ φ n / n) atTop atTop :=
    tailMin_div_nat_tendsto_atTop hpos hdiv
  rw [tendsto_atTop_atTop]
  intro C
  let C' : ℝ := max C 1
  have hC'pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  let r : ℝ := (1 + bε) / 2
  have hr1 : 1 < r := by dsimp only [r]; linarith
  have hrbε : r < bε := by dsimp only [r]; linarith
  have hratio_tend : Tendsto (fun n : ℕ ↦ bε * ((n : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 bε) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hsub : Tendsto (fun n : ℕ ↦ 1 - (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
      refine hsub.congr fun n ↦ ?_
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]
      ring
    simpa using (tendsto_const_nhds (x := bε)).mul h1
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hratio_tend.eventually (lt_mem_nhds hrbε))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hφdiv.eventually_ge_atTop C')
  let M : ℕ := max (max N₁ N₂) 1
  have hM1 : 1 ≤ M := le_max_right _ 1
  have hL_M_pos : 0 < L M / (M : ℝ) :=
    div_pos (liaoRamsLog_pos hbε1 hφpos M hM1) (Nat.cast_pos.mpr hM1)
  have hstep_ind : ∀ k : ℕ, min C' (r ^ k * (L M / M)) ≤ L (M + k) / (M + k : ℕ) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, one_mul, add_zero]
      exact min_le_right _ _
    | succ k ih =>
      set n : ℕ := M + k
      have hn1 : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hn1
      have hL_next : L (n + 1) = min (φ (n + 1)) (bε * L n) := by
        dsimp only [L]
        rw [hj]
        rfl
      have hdiv_next : L (M + (k + 1)) / ((M + (k + 1) : ℕ) : ℝ) =
          min (φ (n + 1) / ((n + 1 : ℕ) : ℝ)) (bε * L n / ((n + 1 : ℕ) : ℝ)) := by
        rw [show M + (k + 1) = n + 1 by omega, hL_next, div_eq_mul_inv, div_eq_mul_inv,
          div_eq_mul_inv, min_mul_of_nonneg _ _ (inv_nonneg.mpr hn1_pos.le)]
      rw [hdiv_next]
      refine le_min ?_ ?_
      · have hφ_ge : C' ≤ φ (n + 1) / ((n + 1 : ℕ) : ℝ) :=
          hN₂ (n + 1) (by omega)
        exact (min_le_left _ _).trans hφ_ge
      · have hrat_ge : r ≤ bε * ((n : ℝ) / ((n : ℝ) + 1)) :=
          (hN₁ n (by omega)).le
        have hLn_nonneg : 0 ≤ L n / n :=
          div_nonneg (liaoRamsLog_pos hbε1 hφpos n hn1).le hn_pos.le
        have hmul_eq : bε * L n / ((n + 1 : ℕ) : ℝ) =
            (bε * ((n : ℝ) / ((n : ℝ) + 1))) * (L n / n) := by
          push_cast
          field_simp [hn_pos.ne', (by positivity : (n : ℝ) + 1 ≠ 0)]
        rw [hmul_eq]
        have h1 : r * (L n / n) ≤ (bε * ((n : ℝ) / ((n : ℝ) + 1))) * (L n / n) :=
          mul_le_mul_of_nonneg_right hrat_ge hLn_nonneg
        have h2 : min C' (r ^ (k + 1) * (L M / M)) ≤ r * min C' (r ^ k * (L M / M)) := by
          rw [mul_min_of_nonneg _ _ (by linarith), ← mul_assoc, ← pow_succ']
          exact min_le_min (by nlinarith) le_rfl
        exact h2.trans ((mul_le_mul_of_nonneg_left ih (by linarith)).trans h1)
  have hpow_tend : Tendsto (fun k : ℕ ↦ r ^ k * (L M / M)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hr1).atTop_mul_const hL_M_pos
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hpow_tend.eventually_ge_atTop C')
  refine ⟨M + K, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right M K) hn)
  have hkK : K ≤ k := by omega
  have hmin_eq : min C' (r ^ k * (L M / M)) = C' := min_eq_left (hK k hkK)
  have hstep := hstep_ind k
  rw [hmin_eq] at hstep
  exact (le_max_left C 1).trans hstep

/-- Lower bound for the Hausdorff dimension of `upperFastKhintchineSet ψ`. -/
theorem dimH_upperFastKhintchineSet_ge {ψ : ℕ → ℝ}
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ψ n)
    (hdiv : Tendsto (fun n : ℕ ↦ ψ n / n) atTop atTop) :
    (lowerGrowthRate ψ + 1)⁻¹ ≤ dimH (upperFastKhintchineSet ψ) := by
  by_cases hb_top : lowerGrowthRate ψ = ⊤
  · rw [hb_top, top_add, ENNReal.inv_top]
    exact bot_le
  · set b : ℝ := (lowerGrowthRate ψ).toReal
    have hb1 : 1 ≤ b := by
      have h := ENNReal.toReal_mono hb_top (one_le_lowerGrowthRate hdiv)
      simpa [b] using h
    have hof_b : ENNReal.ofReal b = lowerGrowthRate ψ := ENNReal.ofReal_toReal hb_top
    rw [ennreal_inv_add_one_eq_ofReal hb_top]
    have hbound : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        ENNReal.ofReal (1 / (b + ε + 1)) ≤ dimH (upperFastKhintchineSet ψ) := by
      filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε)
      let bε : ℝ := b + ε
      have hbε1 : 1 < bε := by dsimp only [bε]; linarith
      have hb_lt : lowerGrowthRate ψ < ENNReal.ofReal bε := by
        rw [← hof_b]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by dsimp only [bε]; linarith)
      let φ := tailMin ψ
      let L := liaoRamsLog φ bε
      have hφpos : ∀ n : ℕ, 1 ≤ n → 0 < φ n := fun n hn ↦ tailMin_pos hpos hdiv hn
      have hφmono : ∀ m n : ℕ, m ≤ n → φ m ≤ φ n := fun _ _ hmn ↦ tailMin_mono hdiv hmn
      have hL0 : L 0 = 0 := rfl
      have hLpos : ∀ n : ℕ, 1 ≤ n → 0 < L n := liaoRamsLog_pos hbε1 hφpos
      have hLdiff : ∀ n : ℕ, 1 ≤ n → 0 ≤ L n - L (n - 1) := by
        intro n hn
        rcases eq_or_lt_of_le hn with rfl | hn2
        · simp only [Nat.sub_self, hL0, sub_zero]
          exact (hLpos 1 le_rfl).le
        · have h := liaoRamsLog_le_succ hbε1 hφpos hφmono (n - 1) (by omega)
          rw [show n - 1 + 1 = n by omega] at h
          linarith
      let s : ℕ → ℝ := fun n ↦ if n = 0 then 1 else Real.exp (L n - L (n - 1))
      have hs1 : ∀ n : ℕ, 1 ≤ n → 1 ≤ s n := by
        intro n hn
        dsimp only [s]
        rw [ite_eq_right_iff.mpr (by omega)]
        exact Real.one_le_exp (hLdiff n hn)
      have hlogs : ∀ n : ℕ, 1 ≤ n → Real.log (s n) = L n - L (n - 1) := by
        intro n hn
        dsimp only [s]
        rw [ite_eq_right_iff.mpr (by omega), Real.log_exp]
      have hsum_s : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, Real.log (s k) = L n := by
        intro n
        induction n with
        | zero => simp [hL0]
        | succ n ih =>
          rw [Finset.sum_Icc_succ_top (by omega), ih, hlogs (n + 1) (by omega),
            Nat.add_sub_cancel]
          ring
      have hLdiv : Tendsto (fun n : ℕ ↦ L n / n) atTop atTop :=
        liaoRamsLog_div_nat_tendsto_atTop hpos hdiv hbε1
      have hsinf : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, Real.log (s k)) / n) atTop atTop :=
        hLdiv.congr fun n ↦ by rw [hsum_s n]
      have hsub : twoScaleSet s ⊆ upperFastKhintchineSet ψ := by
        intro x hx
        rw [mem_twoScaleSet_iff] at hx
        rw [mem_upperFastKhintchineSet_iff]
        refine ⟨hx.1, ?_⟩
        have hlow : ∀ᶠ n : ℕ in atTop,
            1 ≤ (∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k)) / L n := by
          filter_upwards [eventually_ge_atTop 1] with n hn
          refine (one_le_div (hLpos n hn)).mpr ?_
          rw [← hsum_s n]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk1 := (Finset.mem_Icc.mp hk).1
          exact Real.log_le_log (lt_of_lt_of_le zero_lt_one (hs1 k hk1)) (hx.2 k hk1).1
        have hhigh : ∀ᶠ n : ℕ in atTop,
            (∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k)) / L n ≤
              1 + Real.log 2 / (L n / n) := by
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hLn : 0 < L n := hLpos n hn
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          have hsum_le :
              (∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k)) ≤ L n + n * Real.log 2 := by
            have hterm : ∀ k ∈ Finset.Icc 1 n,
                Real.log (cfDigit x k) ≤ Real.log (s k) + Real.log 2 := by
              intro k hk
              have hk1 := (Finset.mem_Icc.mp hk).1
              have hsk : 0 < s k := lt_of_lt_of_le zero_lt_one (hs1 k hk1)
              have hdk : 0 < (cfDigit x k : ℝ) := lt_of_lt_of_le hsk (hx.2 k hk1).1
              have hle := Real.log_le_log hdk (hx.2 k hk1).2
              rwa [Real.log_mul two_ne_zero hsk.ne', add_comm] at hle
            calc (∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k))
                ≤ ∑ k ∈ Finset.Icc 1 n, (Real.log (s k) + Real.log 2) := Finset.sum_le_sum hterm
              _ = L n + n * Real.log 2 := by
                  rw [Finset.sum_add_distrib, hsum_s n, Finset.sum_const, Nat.card_Icc,
                    show n + 1 - 1 = n by omega, nsmul_eq_mul]
          have hdiv_eq : 1 + Real.log 2 / (L n / n) = (L n + n * Real.log 2) / L n := by
            field_simp [hLn.ne', hn_pos.ne']
          rw [hdiv_eq]
          exact div_le_div_of_nonneg_right hsum_le hLn.le
        have htend_hi : Tendsto (fun n : ℕ ↦ 1 + Real.log 2 / (L n / n)) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
            ((tendsto_const_nhds (x := Real.log 2)).div_atTop hLdiv)
        have hxtend : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k)) / L n)
            atTop (𝓝 1) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_hi hlow hhigh
        have hL_lim : limsup (fun n : ℕ ↦ ((L n / ψ n : ℝ) : EReal)) atTop = 1 := by
          refine le_antisymm ?_ ?_
          · refine limsup_le_of_le (by isBoundedDefault) ?_
            filter_upwards [eventually_ge_atTop 1] with n hn
            have hle : L n / ψ n ≤ 1 := (div_le_one (hpos n hn)).mpr
              ((liaoRamsLog_le_self φ bε n hn).trans (tailMin_le hdiv n))
            exact EReal.coe_le_coe_iff.mpr hle
          · refine le_limsup_of_frequently_le ?_ (by isBoundedDefault)
            refine ((liaoRamsLog_frequently_eq_self hpos hdiv hbε1 hb_lt).and_eventually
              (eventually_ge_atTop 1)).mono ?_
            rintro n ⟨heq, hn⟩
            dsimp only [L, φ]
            rw [heq, div_self (hpos n hn).ne']
            rfl
        have hmul_congr :
            (fun n : ℕ ↦ (((∑ k ∈ Finset.Icc 1 n,
              Real.log (cfDigit x k)) / ψ n : ℝ) : EReal)) =ᶠ[atTop]
            fun n : ℕ ↦ ((((∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k)) / L n) *
              (L n / ψ n) : ℝ) : EReal) := by
          filter_upwards [eventually_ge_atTop 1] with n hn
          congr 1
          field_simp [(hLpos n hn).ne']
        rw [limsup_congr hmul_congr]
        exact limsup_ereal_eq_one_of_tendsto_one_mul hxtend hL_lim
      have hdim_s := dimH_twoScaleSet hs1 hsinf
      have hlimsup_le :
          limsup (fun n : ℕ ↦ ENNReal.ofReal
            (Real.log (s (n + 1)) / ∑ k ∈ Finset.Icc 1 n, Real.log (s k))) atTop ≤
            ENNReal.ofReal (bε - 1) := by
        refine limsup_le_of_le (by isBoundedDefault) ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        rw [hlogs (n + 1) (by omega), Nat.add_sub_cancel, hsum_s n]
        have hle : (L (n + 1) - L n) / L n ≤ bε - 1 := by
          have hstep := liaoRamsLog_succ_le_mul φ bε hn
          have hLn := hLpos n hn
          rw [div_le_iff₀ hLn]
          linarith
        exact ENNReal.ofReal_le_ofReal hle
      have hden_le :
          2 + limsup (fun n : ℕ ↦ ENNReal.ofReal
            (Real.log (s (n + 1)) / ∑ k ∈ Finset.Icc 1 n, Real.log (s k))) atTop ≤
            ENNReal.ofReal (bε + 1) := by
        calc 2 + limsup (fun n : ℕ ↦ ENNReal.ofReal
              (Real.log (s (n + 1)) / ∑ k ∈ Finset.Icc 1 n, Real.log (s k))) atTop
            ≤ ENNReal.ofReal 2 + ENNReal.ofReal (bε - 1) := by
              simpa using add_le_add_left hlimsup_le 2
          _ = ENNReal.ofReal (bε + 1) := by
              rw [← ENNReal.ofReal_add (by norm_num) (by linarith)]
              congr 1
              ring
      have hinv_le : ENNReal.ofReal (1 / (b + ε + 1)) ≤ dimH (twoScaleSet s) := by
        rw [hdim_s, one_div, ENNReal.ofReal_inv_of_pos (by linarith)]
        exact ENNReal.inv_le_inv.mpr hden_le
      exact hinv_le.trans (dimH_mono hsub)
    have htend : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (1 / (b + ε + 1)))
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal (1 / (b + 1)))) := by
      have hlin : Tendsto (fun ε : ℝ ↦ b + ε + 1) (𝓝[>] 0) (𝓝 (b + 0 + 1)) :=
        ((tendsto_const_nhds (x := b)).add (tendsto_id.mono_left nhdsWithin_le_nhds)).add
          tendsto_const_nhds
      have hinv : Tendsto (fun ε : ℝ ↦ 1 / (b + ε + 1)) (𝓝[>] 0) (𝓝 (1 / (b + 1))) := by
        simpa only [one_div, add_zero] using hlin.inv₀ (by linarith)
      exact (ENNReal.continuous_ofReal.tendsto _).comp hinv
    have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    exact le_of_tendsto htend hbound

/-- Hausdorff dimension of the upper fast Khintchine set `upperFastKhintchineSet ψ` equals
`(lowerGrowthRate ψ + 1)⁻¹`. -/
theorem dimH_upperFastKhintchineSet {ψ : ℕ → ℝ}
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ψ n)
    (hdiv : Tendsto (fun n : ℕ ↦ ψ n / n) atTop atTop) :
    dimH (upperFastKhintchineSet ψ) = (lowerGrowthRate ψ + 1)⁻¹ :=
  le_antisymm (dimH_upperFastKhintchineSet_le hpos hdiv)
    (dimH_upperFastKhintchineSet_ge hpos hdiv)

end LowerBoundAndMainTheorem

end Papers.arxiv_2110_00787
