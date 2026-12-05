module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Cruz-Uribe, Michael Penrod, Scott
   Rodney, "Poincaré Inequalities and Neumann Problems for the Variable Exponent Setting",
   arXiv:2108.09514v1, https://arxiv.org/abs/2108.09514. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MeasurableEigenframe
public import PaperLib.Analysis.VariableLebesgue.DomainSpace
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.James
import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel.Transport

/-!
# Variable-Exponent Preliminaries, Characterizations, and Counterexample (`arXiv:2108.09514v1`)

Section 2 (`main.tex`, lines 587–823, `arXiv:2108.09514v1`):
normalized-modular, separability, and reflexivity equivalences (`Proposition
\ref{normalized-mod}`, `Theorem \ref{Lpp-BSR}`), smooth counterexample under `|E_∞| = 0` alone
and sharp `p_+ < ∞` repair
for `Proposition \ref{mod-norm:ineq}`, variable-exponent Hölder and conjugate-power norm bounds
(`Theorems \ref{Holder}, \ref{norm-ineq}`), `ℓ¹`–`ℓ²`–`ℓ^∞` norm equivalences
(`\eqref{fin-norm:equiv}`), and measurable matrix diagonalization (`Lemma \ref{diagonalize}`).
-/

public section

namespace Papers.arxiv_2108_09514

open Filter MeasureTheory MeasureTheory.VariableLebesgue Set
open scoped ENNReal Matrix NNReal Topology

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma ae_domInfSet_eq_top {n : ℕ} {q : Euc n → ℝ≥0∞} {E : Set (Euc n)}
    (hq : AEMeasurable q (volume.restrict E)) :
    ∀ᵐ x ∂(volume.restrict (domInfSet q E)), q x = ⊤ ∧ hq.mk q x = ⊤ := by
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hq.ae_eq_mk)
  have hmk : ∀ᵐ x ∂(volume.restrict (domInfSet q E)), hq.mk q x = ⊤ := by
    rw [ae_iff]; change (volume.restrict (domInfSet q E)) (hq.mk q ⁻¹' {⊤}ᶜ) = 0
    rw [Measure.restrict_apply ((measurableSet_singleton ⊤).compl.preimage hq.measurable_mk)]
    exact measure_mono_null (t := N ∩ E) (fun x hx ↦ ⟨hN_sub fun h ↦ hx.1 (h ▸ hx.2.2), hx.2.1⟩)
      ((Measure.restrict_apply hN_meas).symm.trans hN_zero)
  filter_upwards [hq.ae_eq_mk.filter_mono
    (ae_mono (Measure.restrict_mono (domInfSet_subset (p := q)) le_rfl)), hmk] with _ hqeq hxtop
  exact ⟨hqeq.trans hxtop, hxtop⟩

private lemma exists_scalar_lintegral_rpow_eq {n : ℕ} {q_mk : Euc n → ℝ≥0∞}
    (hq_mk : Measurable q_mk) {E C : Set (Euc n)} (hC_meas : MeasurableSet C)
    (hC_pos : 0 < (volume.restrict E) C) (hC_fin : (volume.restrict E) C < ⊤) {m : ℕ}
    (hm2 : 2 ≤ m) (hC_mem : ∀ x ∈ C, (m : ℝ≥0∞) ≤ q_mk x ∧ q_mk x < (m + 1 : ℕ))
    {target : ℝ} (htarget : 0 < target) : ∃ s : ℝ, 0 < s ∧
      (∫⁻ x in E, C.indicator (fun x ↦ ENNReal.ofReal s ^ (q_mk x).toReal) x) =
        ENNReal.ofReal target ∧
      (∫ x in E, C.indicator (fun x ↦ s ^ (q_mk x).toReal) x) = target := by
  let μC : Measure (Euc n) := (volume.restrict E).restrict C
  have hμC_univ : μC univ = (volume.restrict E) C := by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
  have : IsFiniteMeasure μC := ⟨hμC_univ.trans_lt hC_fin⟩
  have hμC_pos : 0 < (μC univ).toReal :=
    ENNReal.toReal_pos (hμC_univ ▸ hC_pos.ne') (hμC_univ ▸ hC_fin.ne)
  have hq_bounds : ∀ x ∈ C, (2 : ℝ) ≤ (q_mk x).toReal ∧ (q_mk x).toReal ≤ (m : ℝ) + 1 :=
    fun x hx ↦ by
      obtain ⟨hlo, hhi⟩ := hC_mem x hx; have hne : q_mk x ≠ ⊤ := (hhi.trans_le le_top).ne
      have hhi' := (ENNReal.toReal_le_toReal hne (ENNReal.natCast_ne_top _)).mpr hhi.le
      rw [Nat.cast_add, Nat.cast_one, ENNReal.toReal_add (ENNReal.natCast_ne_top m)
        ENNReal.one_ne_top, ENNReal.toReal_natCast, ENNReal.toReal_one] at hhi'
      exact ⟨(by exact_mod_cast hm2 : (2 : ℝ) ≤ m).trans
        (by simpa using (ENNReal.toReal_le_toReal (ENNReal.natCast_ne_top m) hne).mpr hlo), hhi'⟩
  set T : ℝ := max 1 (target / (μC univ).toReal)
  have hT1 : 1 ≤ T := le_max_left 1 _; have hT0 : 0 ≤ T := zero_le_one.trans hT1
  let φ (t : ℝ) : ℝ := ∫ x, t ^ (q_mk x).toReal ∂μC
  have hF_meas : ∀ t ∈ Icc (0 : ℝ) T, AEStronglyMeasurable (fun x ↦ t ^ (q_mk x).toReal) μC :=
    fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · exact (aestronglyMeasurable_const (b := (0 : ℝ))).congr ((ae_restrict_mem hC_meas).mono
          fun x hx ↦ (Real.zero_rpow (by linarith [(hq_bounds x hx).1])).symm)
      · rw [show (fun x ↦ t ^ (q_mk x).toReal) = fun x ↦ Real.exp (Real.log t * (q_mk x).toReal)
          from funext fun _ ↦ Real.rpow_def_of_pos ht_pos _]
        exact (Real.continuous_exp.measurable.comp
          (measurable_const.mul hq_mk.ennreal_toReal)).aestronglyMeasurable
  have hF_bound : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂μC, ‖t ^ (q_mk x).toReal‖ ≤ T ^ ((m : ℝ) + 1) :=
    fun t ht ↦ (ae_restrict_mem hC_meas).mono fun x hx ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.1 _)]
      exact (Real.rpow_le_rpow ht.1 ht.2 (by linarith [(hq_bounds x hx).1])).trans
        (Real.rpow_le_rpow_of_exponent_le hT1 (hq_bounds x hx).2)
  have hφ_cont : ContinuousOn φ (Icc 0 T) := continuousOn_of_dominated hF_meas hF_bound
    (integrable_const _) ((ae_restrict_mem hC_meas).mono fun x hx ↦
      (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith [(hq_bounds x hx).1])).continuousOn)
  have hφ0 : φ 0 = 0 := by
    rw [show φ 0 = ∫ _, (0 : ℝ) ∂μC from integral_congr_ae ((ae_restrict_mem hC_meas).mono
      fun x hx ↦ Real.zero_rpow (by linarith [(hq_bounds x hx).1])), integral_zero]
  have hφT : target ≤ φ T := by
    have hintT := Integrable.mono' (integrable_const (T ^ ((m : ℝ) + 1)))
      (hF_meas T ⟨hT0, le_rfl⟩) (hF_bound T ⟨hT0, le_rfl⟩)
    have hle := integral_mono_ae (integrable_const T) hintT ((ae_restrict_mem hC_meas).mono
      fun x hx ↦ (Real.rpow_one T).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith [(hq_bounds x hx).1])))
    rw [integral_const, smul_eq_mul] at hle
    exact ((mul_div_cancel₀ target hμC_pos.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left (le_max_right 1 _) hμC_pos.le)).trans hle
  obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc hT0 hφ_cont ⟨hφ0.symm ▸ htarget.le, hφT⟩
  have hs_pos : 0 < s := lt_of_le_of_ne hs_mem.1 fun h ↦ by linarith [h ▸ hs_eq]
  have hint_s := Integrable.mono' (integrable_const (T ^ ((m : ℝ) + 1)))
    (hF_meas s hs_mem) (hF_bound s hs_mem)
  refine ⟨s, hs_pos, ?_, (integral_indicator hC_meas).trans hs_eq⟩
  rw [← hs_eq, ofReal_integral_eq_lintegral_ofReal hint_s
    (ae_of_all _ fun _ ↦ Real.rpow_nonneg hs_pos.le _), ← lintegral_indicator hC_meas]
  exact lintegral_congr fun x ↦ by
    by_cases hx : x ∈ C <;>
      simp [hx, ENNReal.ofReal_rpow_of_nonneg hs_pos.le ENNReal.toReal_nonneg]

private lemma exists_disjoint_fin_level_sets {n : ℕ} {q : Euc n → ℝ≥0∞} {E : Set (Euc n)}
    (hq : IsDomExponent E q) (hsup : ¬ domEssSup q (domFinSet q E) < ⊤) (lower : ℕ → ℕ)
    {target : ℕ → ℝ} (htarget : ∀ k, 0 < target k) :
    ∃ (m : ℕ → ℕ) (C : ℕ → Set (Euc n)) (s : ℕ → ℝ),
      StrictMono m ∧ (∀ k, max 2 (lower k) ≤ m k) ∧ (∀ k, MeasurableSet (C k)) ∧
      Pairwise (fun i j ↦ Disjoint (C i) (C j)) ∧
      (∀ k, 0 < (volume.restrict E) (C k) ∧ (volume.restrict E) (C k) < ⊤) ∧
      (∀ k, ∀ x ∈ C k, (m k : ℝ≥0∞) ≤ hq.1.mk q x ∧ hq.1.mk q x < (m k + 1 : ℕ)) ∧
      (∀ k, (volume.restrict (domInfSet q E)) (C k) = 0) ∧ (∀ k, 0 < s k) ∧
      (∀ k, (∫⁻ x in domFinSet q E,
        (C k).indicator (fun x ↦ ENNReal.ofReal (s k) ^ (q x).toReal) x) =
          ENNReal.ofReal (target k)) ∧
      (∀ k, (∫ x in E, (C k).indicator (fun x ↦ s k ^ (hq.1.mk q x).toReal) x) = target k) := by
  let q_mk := hq.1.mk q; have hq_mk_meas : Measurable q_mk := hq.1.measurable_mk
  let M_set (r : ℕ) : Set (Euc n) := {x | (r : ℝ≥0∞) ≤ q_mk x ∧ q_mk x < (r + 1 : ℕ)}
  have hM_meas : ∀ r, MeasurableSet (M_set r) := fun r ↦
    (measurableSet_Ici.preimage hq_mk_meas).inter (measurableSet_Iio.preimage hq_mk_meas)
  have hM_disj : Pairwise (fun i j ↦ Disjoint (M_set i) (M_set j)) := fun i j hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt <;> refine disjoint_left.mpr fun x hxi hxj ↦ ?_
    · exact not_lt_of_ge ((by exact_mod_cast hlt : ((i + 1 : ℕ) : ℝ≥0∞) ≤ j).trans hxj.1) hxi.2
    · exact not_lt_of_ge ((by exact_mod_cast hgt : ((j + 1 : ℕ) : ℝ≥0∞) ≤ i).trans hxi.1) hxj.2
  have hM_unbdd : ∀ N : ℕ, ∃ r ≥ N, (volume.restrict E) (M_set r) ≠ 0 := fun N ↦ by
    by_contra! hzero; let U : Set (Euc n) := ⋃ r : ℕ, if N ≤ r then M_set r else ∅
    have hU0 : (volume.restrict E) U = 0 :=
      measure_iUnion_null fun r ↦ by split_ifs with hr; exacts [hzero r hr, by simp]
    have hae_notU : ∀ᵐ x ∂(volume.restrict E), x ∉ U :=
      (ae_iff (p := fun x ↦ x ∉ U)).mpr (by simpa [not_not] using hU0)
    have hae_lt : ∀ᵐ x ∂(volume.restrict (domFinSet q E)), q x ≤ (N : ℝ≥0∞) := by
      filter_upwards [
        hae_notU.filter_mono (ae_mono (Measure.restrict_mono domFinSet_subset le_rfl)),
        hq.1.ae_eq_mk.filter_mono (ae_mono (Measure.restrict_mono domFinSet_subset le_rfl)),
        ae_lt_top_domFinSet hq.1] with x hxU hqeq hqfin
      have hmk_ne : q_mk x ≠ ⊤ := by dsimp only [q_mk]; rw [← hqeq]; exact hqfin.ne
      by_contra! hgt; have hgt_mk : (N : ℝ≥0∞) < q_mk x := by dsimp only [q_mk]; rwa [← hqeq]
      set r : ℕ := ⌊(q_mk x).toReal⌋₊
      have hNr : N ≤ r := Nat.le_floor (by
        simpa using (ENNReal.toReal_le_toReal (ENNReal.natCast_ne_top N) hmk_ne).mpr hgt_mk.le)
      have hxr : x ∈ M_set r := ⟨(ENNReal.ofReal_natCast r).symm.trans_le
        ((ENNReal.ofReal_le_ofReal (Nat.floor_le ENNReal.toReal_nonneg)).trans_eq
          (ENNReal.ofReal_toReal hmk_ne)), (ENNReal.ofReal_toReal hmk_ne).symm.trans_lt
        (((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (Nat.lt_floor_add_one _)).trans_eq
          (by rw [← Nat.cast_one, ← Nat.cast_add, ENNReal.ofReal_natCast]))⟩
      exact hxU (mem_iUnion.mpr ⟨r, by simp [hNr, hxr]⟩)
    exact hsup ((essSup_le_of_ae_le _ hae_lt).trans_lt (ENNReal.natCast_lt_top N))
  let step (k prev : ℕ) : ℕ :=
    Classical.choose (hM_unbdd (max (prev + 1) (max 2 (lower (k + 1)))))
  let m (k : ℕ) : ℕ := Nat.rec (Classical.choose (hM_unbdd (max 2 (lower 0)))) step k
  have hm_spec0 := Classical.choose_spec (hM_unbdd (max 2 (lower 0)))
  have hm_step : ∀ k, max (m k + 1) (max 2 (lower (k + 1))) ≤ m (k + 1) ∧
      (volume.restrict E) (M_set (m (k + 1))) ≠ 0 :=
    fun k ↦ Classical.choose_spec (hM_unbdd (max (m k + 1) (max 2 (lower (k + 1)))))
  have hm_mono : StrictMono m :=
    strictMono_nat_of_lt_succ fun k ↦ (le_max_left _ _).trans (hm_step k).1
  have hm_ge : ∀ k, max 2 (lower k) ≤ m k := fun k ↦ by
    cases k with
    | zero => exact hm_spec0.1
    | succ k => exact (le_max_right _ _).trans (hm_step k).1
  have hm_nz : ∀ k, (volume.restrict E) (M_set (m k)) ≠ 0 := fun k ↦ by
    cases k with | zero => exact hm_spec0.2 | succ k => exact (hm_step k).2
  choose C hC_meas hC_sub hC_pos hC_fin using fun k ↦
    Measure.exists_subset_measure_lt_top (hM_meas (m k)) (pos_iff_ne_zero.mpr (hm_nz k))
  have hC_disj : Pairwise (fun i j ↦ Disjoint (C i) (C j)) := fun i j hij ↦
    (hM_disj (hm_mono.injective.ne hij)).mono (hC_sub i) (hC_sub j)
  have hC_inf : ∀ k, (volume.restrict (domInfSet q E)) (C k) = 0 := fun k ↦ by
    simpa [not_not] using (ae_iff (p := fun x ↦ x ∉ C k)).mp ((ae_domInfSet_eq_top hq.1).mono
      fun _ htop hxC ↦ ((hC_sub k hxC).2.trans_le le_top).ne htop.2)
  choose s hs_pos hs_int hs_boch using fun k ↦ exists_scalar_lintegral_rpow_eq hq_mk_meas
    (hC_meas k) (hC_pos k) (hC_fin k) ((le_max_left 2 _).trans (hm_ge k))
    (fun x hx ↦ hC_sub k hx) (htarget k)
  refine ⟨m, C, s, hm_mono, hm_ge, hC_meas, hC_disj, fun k ↦ ⟨hC_pos k, hC_fin k⟩,
    fun k x hx ↦ hC_sub k hx, hC_inf, hs_pos, fun k ↦ ?_, hs_boch⟩
  have hI0 : (∫⁻ x in domInfSet q E,
      (C k).indicator (fun x ↦ ENNReal.ofReal (s k) ^ (q x).toReal) x) = 0 := by
    rw [lintegral_indicator (hC_meas k), Measure.restrict_eq_zero.mpr (hC_inf k),
      lintegral_zero_measure]
  have hsplit : (∫⁻ x in E, (C k).indicator (fun x ↦ ENNReal.ofReal (s k) ^ (q x).toReal) x) =
      ∫⁻ x in domFinSet q E, (C k).indicator (fun x ↦ ENNReal.ofReal (s k) ^ (q x).toReal) x := by
    conv_lhs => rw [← restrict_domFinSet_add_restrict_domInfSet hq.1]
    rw [lintegral_add_measure, hI0, add_zero]
  exact hsplit.symm.trans ((lintegral_congr_ae (hq.1.ae_eq_mk.mono fun x hx ↦ by
    by_cases hxC : x ∈ C k <;> simp [hxC, q_mk, hx])).trans (hs_int k))

private lemma measurable_tsum_disjoint_indicator {n : ℕ} {C : ℕ → Set (Euc n)}
    (hC_meas : ∀ k, MeasurableSet (C k)) (hC_disj : Pairwise (fun i j ↦ Disjoint (C i) (C j)))
    (c : ℕ → ℝ) : Measurable (fun x ↦ ∑' k, (C k).indicator (fun _ ↦ c k) x) ∧
      ∀ x, (∀ k₀, x ∈ C k₀ → (∑' k, (C k).indicator (fun _ ↦ c k) x) = c k₀) ∧
        ((∀ k, x ∉ C k) → (∑' k, (C k).indicator (fun _ ↦ c k) x) = 0) := by
  have heval : ∀ x, (∀ k₀, x ∈ C k₀ → (∑' k, (C k).indicator (fun _ ↦ c k) x) = c k₀) ∧
      ((∀ k, x ∉ C k) → (∑' k, (C k).indicator (fun _ ↦ c k) x) = 0) := fun x ↦
    ⟨fun k₀ hk₀ ↦ by rw [tsum_eq_single k₀ fun k hk ↦
      indicator_of_notMem (disjoint_left.mp (hC_disj hk.symm) hk₀) _, indicator_of_mem hk₀],
     fun hx ↦ by simp [hx]⟩
  let sN (N : ℕ) (x : Euc n) : ℝ := ∑ k ∈ Finset.range N, (C k).indicator (fun _ ↦ c k) x
  have hsN_meas : ∀ N, Measurable (sN N) := fun N ↦
    Finset.measurable_sum (Finset.range N) fun k _ ↦
      (measurable_const : Measurable fun _ : Euc n ↦ c k).indicator (hC_meas k)
  refine ⟨measurable_of_tendsto_metrizable hsN_meas (tendsto_pi_nhds.mpr fun x ↦ ?_), heval⟩
  by_cases hx : ∃ k, x ∈ C k
  · obtain ⟨k₀, hk₀⟩ := hx; rw [(heval x).1 k₀ hk₀]
    simpa [sN, hk₀] using (hasSum_single k₀ fun k hk ↦
      indicator_of_notMem (disjoint_left.mp (hC_disj hk.symm) hk₀) (fun _ ↦ c k)).tendsto_sum_nat
  · push Not at hx; rw [(heval x).2 hx]; exact tendsto_const_nhds.congr fun N ↦ by simp [sN, hx]

private lemma domModular_tsum_disjoint_indicator {n : ℕ} {q : Euc n → ℝ≥0∞} {E : Set (Euc n)}
    (hq : IsDomExponent E q) {C : ℕ → Set (Euc n)} (hC_meas : ∀ k, MeasurableSet (C k))
    (hC_disj : Pairwise (fun i j ↦ Disjoint (C i) (C j)))
    (hC_inf : ∀ k, (volume.restrict (domInfSet q E)) (C k) = 0) (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) :
    AEStronglyMeasurable (fun x ↦ ∑' k, (C k).indicator (fun _ ↦ c k) x) (volume.restrict E) ∧
      domModular q E (fun x ↦ ∑' k, (C k).indicator (fun _ ↦ c k) x) =
        ∑' k, ∫⁻ x in domFinSet q E,
          (C k).indicator (fun x ↦ ENNReal.ofReal (c k) ^ (q x).toReal) x := by
  obtain ⟨hf_meas, hf_eval⟩ := measurable_tsum_disjoint_indicator hC_meas hC_disj c
  let f (x : Euc n) : ℝ := ∑' k, (C k).indicator (fun _ ↦ c k) x
  have hess0 : essSup (fun x ↦ ENNReal.ofReal |f x|) (volume.restrict (domInfSet q E)) = 0 := by
    rw [ENNReal.essSup_eq_zero_iff]; filter_upwards [ae_all_iff.mpr fun k ↦
      (ae_iff (p := fun x ↦ x ∉ C k)).mpr (by simpa [not_not] using hC_inf k)] with x hx
    simp [f, (hf_eval x).2 hx]
  have hpF_meas : AEMeasurable q (volume.restrict (domFinSet q E)) :=
    hq.1.mono_measure (Measure.restrict_mono domFinSet_subset le_rfl)
  have hae_fin : (fun x ↦ ENNReal.ofReal |f x| ^ (q x).toReal) =ᵐ[volume.restrict (domFinSet q E)]
      fun x ↦ ∑' k, (C k).indicator (fun x ↦ ENNReal.ofReal (c k) ^ (q x).toReal) x := by
    filter_upwards [hq.2.filter_mono (ae_mono (Measure.restrict_mono domFinSet_subset le_rfl)),
      ae_lt_top_domFinSet hq.1] with x hqx1 hqx_fin
    by_cases hx : ∃ k, x ∈ C k
    · obtain ⟨k₀, hk₀⟩ := hx
      rw [show f x = c k₀ from (hf_eval x).1 k₀ hk₀, abs_of_nonneg (hc k₀), tsum_eq_single k₀
        (fun k hk ↦ indicator_of_notMem (disjoint_left.mp (hC_disj hk.symm) hk₀) _)]
      simp [hk₀]
    · push Not at hx; have hpos : 0 < (q x).toReal := zero_lt_one.trans_le
        (by simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hqx_fin.ne).mpr hqx1)
      simp [f, (hf_eval x).2 hx, hx, ENNReal.zero_rpow_of_pos hpos]
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  rw [domModular_def, domModularENNReal_def, hess0, add_zero, lintegral_congr_ae hae_fin,
    lintegral_tsum fun k ↦ (aemeasurable_const.pow hpF_meas.ennreal_toReal).indicator (hC_meas k)]

private lemma lintegral_indicator_rpow_le_two_inv_pow {n : ℕ} {q : Euc n → ℝ≥0∞}
    {E C : Set (Euc n)} (hq : IsDomExponent E q) {m r : ℕ}
    (hC_mem : ∀ x ∈ C, (m : ℝ≥0∞) ≤ hq.1.mk q x ∧ hq.1.mk q x < (m + 1 : ℕ))
    {s c α target : ℝ} (hs : 0 < s) (hc0 : 0 ≤ c) (hα1 : 1 ≤ α) (hc_le : c ≤ s / α)
    (hs_int : (∫⁻ x in domFinSet q E, C.indicator (fun x ↦ ENNReal.ofReal s ^ (q x).toReal) x) =
      ENNReal.ofReal target) (hpow : target * (2 : ℝ) ^ r ≤ α ^ m) :
    (∫⁻ x in domFinSet q E, C.indicator (fun x ↦ ENNReal.ofReal c ^ (q x).toReal) x) ≤
      (2⁻¹ : ℝ≥0∞) ^ r := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα1
  have h1 : (∫⁻ x in domFinSet q E, C.indicator (fun x ↦ ENNReal.ofReal c ^ (q x).toReal) x) ≤
      ENNReal.ofReal ((α ^ m)⁻¹) *
        ∫⁻ x in domFinSet q E, C.indicator (fun x ↦ ENNReal.ofReal s ^ (q x).toReal) x := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; refine lintegral_mono_ae ?_
    filter_upwards [hq.1.ae_eq_mk.filter_mono
      (ae_mono (Measure.restrict_mono domFinSet_subset le_rfl))] with x hqeq
    by_cases hxC : x ∈ C
    · simp only [indicator_of_mem hxC]; obtain ⟨hlo, hhi⟩ := hC_mem x hxC
      have hne_top : q x ≠ ⊤ := hqeq.symm ▸ (hhi.trans_le le_top).ne
      have hqx_ge : (m : ℝ) ≤ (q x).toReal := by
        rw [hqeq]
        simpa using (ENNReal.toReal_le_toReal (ENNReal.natCast_ne_top _) (hqeq ▸ hne_top)).mpr hlo
      have hpt : c ^ (q x).toReal ≤ (α ^ m)⁻¹ * s ^ (q x).toReal := by
        refine (Real.rpow_le_rpow hc0 hc_le ENNReal.toReal_nonneg).trans ?_
        rw [Real.div_rpow hs.le hα0.le, div_eq_mul_inv, mul_comm]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity)
          (Real.rpow_natCast α m ▸ Real.rpow_le_rpow_of_exponent_le hα1 hqx_ge))
          (Real.rpow_nonneg hs.le _)
      rw [ENNReal.ofReal_rpow_of_nonneg hc0 ENNReal.toReal_nonneg,
        ENNReal.ofReal_rpow_of_nonneg hs.le ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hpt
    · simp [hxC]
  have hle_r : (α ^ m)⁻¹ * target ≤ (2⁻¹ : ℝ) ^ r := by
    have hαm : 0 < α ^ m := pow_pos hα0 m
    calc (α ^ m)⁻¹ * target = (α ^ m)⁻¹ * (target * (2 : ℝ) ^ r) * ((2 : ℝ) ^ r)⁻¹ := by
          field_simp
      _ ≤ (α ^ m)⁻¹ * α ^ m * ((2 : ℝ) ^ r)⁻¹ := by gcongr
      _ = (2⁻¹ : ℝ) ^ r := by rw [inv_mul_cancel₀ hαm.ne', one_mul, inv_pow]
  rw [hs_int, ← ENNReal.ofReal_mul (by positivity)] at h1
  exact h1.trans ((ENNReal.ofReal_le_ofReal hle_r).trans_eq
    (by rw [ENNReal.ofReal_pow (by positivity), ← one_div, ENNReal.ofReal_div_of_pos two_pos,
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]))

private lemma tsum_two_inv_pow_add (d : ℕ) :
    (∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + d + 1)) = (2⁻¹ : ℝ≥0∞) ^ d := by
  have h : ∀ k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + d + 1) = (2⁻¹ : ℝ≥0∞) ^ (d + 1) * (2⁻¹ : ℝ≥0∞) ^ k :=
    fun k ↦ by rw [show k + d + 1 = d + 1 + k by omega, pow_add]
  simp_rw [h, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, pow_succ, mul_assoc,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]

/-- **Proposition `\ref{normalized-mod}`** (`main.tex:642–645`, full equivalence):
`domModular p E (fun x ↦ f x / ‖f‖) = 1` for all `f ≠ 0` iff `domEssSup p (domFinSet p E) < ⊤`. -/
theorem forall_domModular_div_norm_eq_one_iff {n : ℕ}
    {p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {E : Set (EuclideanSpace ℝ (Fin n))}
    [hp : Fact (IsDomExponent E p)] :
    (∀ f : VarLp p E, f ≠ 0 → domModular p E (fun x ↦ f x / ‖f‖) = 1) ↔
      domEssSup p (domFinSet p E) < ⊤ := by
  constructor
  · intro h_all; by_contra hsup
    obtain ⟨m, C, s, _, hm_ge, hC_meas, hC_disj, _, hC_mem, hC_inf, hs_pos, hs_int, _⟩ :=
      exists_disjoint_fin_level_sets hp.out hsup
        (fun k ↦ (k + 1) * 2 ^ (k + 3)) (target := fun _ ↦ 2) (fun _ ↦ two_pos)
    let α (k : ℕ) : ℝ := 1 + 1 / (k + 1 : ℝ)
    have hα_gt1 : ∀ k, 1 < α k := fun k ↦ lt_add_of_pos_right 1 (by positivity)
    have hα_pos : ∀ k, 0 < α k := fun k ↦ zero_lt_one.trans (hα_gt1 k)
    let c (k : ℕ) : ℝ := s k / α k
    have hc_pos : ∀ k, 0 < c k := fun k ↦ div_pos (hs_pos k) (hα_pos k)
    have hc_int_le : ∀ k, (∫⁻ x in domFinSet p E,
        (C k).indicator (fun x ↦ ENNReal.ofReal (c k) ^ (p x).toReal) x) ≤
          (2⁻¹ : ℝ≥0∞) ^ (k + 1 + 1) := fun k ↦ by
      have hm_lb : ((k + 1 : ℝ) * (2 : ℝ) ^ (k + 3)) ≤ (m k : ℝ) := by
        exact_mod_cast (le_max_right 2 _).trans (hm_ge k)
      have hmul : 2 * (2 : ℝ) ^ (k + 2) ≤ (m k : ℝ) * (1 / (k + 1 : ℝ)) :=
        (by ring : 2 * (2 : ℝ) ^ (k + 2) = (2 : ℝ) ^ (k + 3)).trans_le <|
          (by field_simp : (2 : ℝ) ^ (k + 3) = ((k + 1 : ℝ) * (2 : ℝ) ^ (k + 3)) *
            (1 / (k + 1 : ℝ))).trans_le (mul_le_mul_of_nonneg_right hm_lb (by positivity))
      exact lintegral_indicator_rpow_le_two_inv_pow hp.out (hC_mem k) (hs_pos k) (hc_pos k).le
        (hα_gt1 k).le le_rfl (hs_int k)
        ((hmul.trans (le_add_of_nonneg_left zero_le_one)).trans
          (one_add_mul_le_pow (by linarith [show (0 : ℝ) ≤ 1 / (k + 1 : ℝ) by positivity]) (m k)))
    let f (x : Euc n) : ℝ := ∑' k, (C k).indicator (fun _ ↦ c k) x
    obtain ⟨hf_meas, hf_mod⟩ := domModular_tsum_disjoint_indicator hp.out hC_meas hC_disj hC_inf
      c fun k ↦ (hc_pos k).le
    have hmod_le_half : domModular p E f ≤ 1 / 2 := by
      rw [hf_mod, one_div]
      exact (tsum_le_tsum hc_int_le).trans_eq (by simpa using tsum_two_inv_pow_add 1)
    have hnorm_le1 : domLpNorm p E f ≤ 1 := (domLpNorm_le_one_iff_domModular_le_one hp.out
      hf_meas).mpr (hmod_le_half.trans (by norm_num))
    have h1_le_norm : 1 ≤ domLpNorm p E f := by
      refine le_sInf fun η ⟨hη0, hη_top, hmod_η⟩ ↦ ?_; by_contra! hη_lt1; set μ : ℝ := η.toReal
      have hμ_pos : 0 < μ := ENNReal.toReal_pos hη0.ne' hη_top.ne
      have hμ_lt1 : μ < 1 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp
        (by rwa [ENNReal.ofReal_toReal hη_top.ne, ENNReal.ofReal_one])
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr ((one_lt_inv₀ hμ_pos).mpr hμ_lt1))
      have hdiv_mod : domModular p E (fun x ↦ f x / μ) ≤ 1 := by
        refine (le_of_eq ?_).trans hmod_η; rw [domModular_def]; congr 1; ext x
        rw [abs_div, abs_of_pos hμ_pos, ENNReal.ofReal_div_of_pos hμ_pos,
          ENNReal.ofReal_toReal hη_top.ne]
      obtain ⟨_, heval_c⟩ := measurable_tsum_disjoint_indicator hC_meas hC_disj c
      have hsk_le : s k ≤ c k / μ := by
        dsimp only [c]; rw [div_div]; exact le_div_self (hs_pos k).le (mul_pos (hα_pos k) hμ_pos)
          ((mul_le_mul_of_nonneg_right (by dsimp [α]; linarith : α k ≤ μ⁻¹) hμ_pos.le).trans_eq
            (inv_mul_cancel₀ hμ_pos.ne'))
      have h2_le : (2 : ℝ≥0∞) ≤ domModular p E (fun x ↦ f x / μ) := by
        rw [domModular_def, domModularENNReal_def]
        refine (by norm_num : (2 : ℝ≥0∞) = ENNReal.ofReal 2).trans_le
          ((hs_int k).symm.le.trans ((lintegral_mono fun x ↦ ?_).trans le_self_add))
        by_cases hxC : x ∈ C k
        · simp only [indicator_of_mem hxC]
          rw [show f x = c k from (heval_c x).1 k hxC, abs_div, abs_of_pos (hc_pos k),
            abs_of_pos hμ_pos]
          exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hsk_le) ENNReal.toReal_nonneg
        · simp [hxC]
      exact not_lt_of_ge (h2_le.trans hdiv_mod) (by norm_num)
    have hnorm_eq1 : domLpNorm p E f = 1 := le_antisymm hnorm_le1 h1_le_norm
    have hf_mem : MemDomVarLp p E f := ⟨hf_meas, hnorm_eq1.trans_lt ENNReal.one_lt_top⟩
    let F : VarLp p E := VarLp.ofFun f hf_mem
    have hF_norm : ‖F‖ = 1 := by rw [VarLp.norm_ofFun f hf_mem, hnorm_eq1, ENNReal.toReal_one]
    have h1_eq := h_all F fun h0 ↦ by simp [h0] at hF_norm
    have hmod_F : domModular p E (fun x ↦ F x / ‖F‖) = domModular p E f := by
      rw [hF_norm]; exact domModular_congr_ae
        ((VarLp.coeFn_ofFun f hf_mem).mono fun _ hx ↦ by simpa [F] using hx)
    rw [hmod_F] at h1_eq; exact absurd (h1_eq ▸ hmod_le_half) (by norm_num)
  · intro hsupF f hf_ne
    have hr₀_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf_ne; set r₀ : ℝ := ‖f‖
    have hdom_pos : 0 < domLpNorm p E f :=
      f.domLpNorm_eq_ofReal_norm ▸ ENNReal.ofReal_pos.mpr hr₀_pos
    have hle1 : domModular p E (fun x ↦ f x / r₀) ≤ 1 := by
      dsimp only [r₀]; rw [VarLp.norm_def]
      exact domModular_div_norm_le_one hp.out f.aestronglyMeasurable hdom_pos f.domLpNorm_lt_top
    refine le_antisymm hle1 ?_; by_contra! hlt
    set M : ℝ := max 1 (domEssSup p (domFinSet p E)).toReal
    have hM1 : 1 ≤ M := le_max_left 1 _; have hM0 : 0 < M := zero_lt_one.trans_le hM1
    have hpF_le : ∀ᵐ x ∂(volume.restrict (domFinSet p E)), (p x).toReal ≤ M :=
      (ae_toReal_le_domEssSup hsupF).mono fun _ hx ↦ hx.trans (le_max_right 1 _)
    set m : ℝ≥0∞ := domModular p E (fun x ↦ f x / r₀)
    have hm_lt_top : m < ⊤ := hlt.trans ENNReal.one_lt_top
    have hm_rlt1 : m.toReal < 1 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp
      (by rwa [ENNReal.ofReal_toReal hm_lt_top.ne, ENNReal.ofReal_one])
    set μ : ℝ := (1 + m.toReal) / 2
    have hμ0 : 0 < μ := by dsimp [μ]; linarith [ENNReal.toReal_nonneg (a := m)]
    have hμ1 : μ < 1 := by dsimp [μ]; linarith
    set t : ℝ := μ ^ (M⁻¹); have ht0 : 0 < t := Real.rpow_pos_of_pos hμ0 _
    have ht1 : t < 1 := Real.rpow_lt_one hμ0.le hμ1 (inv_pos.mpr hM0)
    set r : ℝ := t * r₀; have hr0 : 0 < r := mul_pos ht0 hr₀_pos
    have hrr₀ : r < r₀ := mul_lt_of_lt_one_left hr₀_pos ht1
    set c : ℝ := r₀ / r; have hc1 : 1 < c := (one_lt_div hr0).mpr hrr₀
    have hc0 : 0 < c := zero_lt_one.trans hc1
    have hdiv_abs : ∀ x, |f x / r| = c * |f x / r₀| := fun x ↦ by
      rw [abs_div, abs_of_pos hr0, abs_div, abs_of_pos hr₀_pos]; dsimp [c]
      field_simp [hr0.ne', hr₀_pos.ne']
    have hF_part : (∫⁻ x in domFinSet p E, ENNReal.ofReal |f x / r| ^ (p x).toReal) ≤
        ENNReal.ofReal (c ^ M) *
          ∫⁻ x in domFinSet p E, ENNReal.ofReal |f x / r₀| ^ (p x).toReal := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae (hpF_le.mono fun x hxM ↦ ?_)
      rw [hdiv_abs x, ENNReal.ofReal_mul hc0.le,
        ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg,
        ENNReal.ofReal_rpow_of_nonneg hc0.le ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hc1.le hxM)) (by positivity)
    have hI_part : essSup (fun x ↦ ENNReal.ofReal |f x / r|) (volume.restrict (domInfSet p E)) ≤
        ENNReal.ofReal (c ^ M) *
          essSup (fun x ↦ ENNReal.ofReal |f x / r₀|) (volume.restrict (domInfSet p E)) := by
      rw [show (fun x ↦ ENNReal.ofReal |f x / r|) =
          fun x ↦ ENNReal.ofReal c * ENNReal.ofReal |f x / r₀| from
        funext fun x ↦ by rw [hdiv_abs x, ENNReal.ofReal_mul hc0.le], ENNReal.essSup_const_mul]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
        ((Real.rpow_one c).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hc1.le hM1)))
        (by positivity)
    have hcM : c ^ M = μ⁻¹ := by
      rw [show c = t⁻¹ by dsimp only [c, r]; field_simp [hr₀_pos.ne', ht0.ne']]
      dsimp only [t]; rw [← Real.inv_rpow hμ0.le, ← Real.rpow_mul (inv_nonneg.mpr hμ0.le),
        inv_mul_cancel₀ hM0.ne', Real.rpow_one]
    have hle_one : domModular p E (fun x ↦ f x / r) ≤ 1 := by
      refine (add_le_add hF_part hI_part).trans ?_
      rw [← mul_add, show (∫⁻ x in domFinSet p E, _) + _ = m from rfl, hcM,
        ← ENNReal.ofReal_toReal hm_lt_top.ne, ← ENNReal.ofReal_mul (inv_nonneg.mpr hμ0.le)]
      exact ENNReal.ofReal_le_one.mpr ((inv_mul_le_iff₀ hμ0).mpr (by dsimp [μ]; linarith))
    have hle_norm := domLpNorm_le_of_domModular_le_one hr0 hle_one
    rw [f.domLpNorm_eq_ofReal_norm] at hle_norm
    exact not_lt_of_ge ((ENNReal.ofReal_le_ofReal_iff hr0.le).mp hle_norm) hrr₀

private lemma exists_disjoint_pos_fin_subsets {n : ℕ} [NeZero n] {E S : Set (Euc n)}
    (hS_meas : MeasurableSet S) (hS_nz : (volume.restrict E) S ≠ 0) :
    ∃ C : ℕ → Set (Euc n), (∀ k, MeasurableSet (C k)) ∧
      Pairwise (fun i j ↦ Disjoint (C i) (C j)) ∧
      (∀ k, C k ⊆ S ∧ 0 < (volume.restrict E) (C k) ∧ (volume.restrict E) (C k) < ⊤) := by
  let μ := volume.restrict E
  obtain ⟨S₀, hS₀_meas, hS₀_sub, hS₀_pos, hS₀_fin⟩ :=
    Measure.exists_subset_measure_lt_top hS_meas (pos_iff_ne_zero.mpr hS_nz)
  let Valid := {A : Set (Euc n) // MeasurableSet A ∧ A ⊆ S ∧ 0 < μ A ∧ μ A < ⊤}
  have hex_half : ∀ A : Valid, ∃ B ⊆ A.1, MeasurableSet B ∧ μ B = μ A.1 / 2 := fun A ↦
    Measure.exists_subset_measure_eq_of_nullSingleton μ A.2.1 A.2.2.2.2.ne ENNReal.half_le_self
  let leftPart (A : Valid) : Set (Euc n) := Classical.choose (hex_half A)
  let rightValid (A : Valid) : Valid := ⟨A.1 \ leftPart A, by
    obtain ⟨hsub, hmeas, hmeas_eq⟩ := Classical.choose_spec (hex_half A)
    have hB_fin : μ (leftPart A) ≠ ⊤ :=
      hmeas_eq ▸ (ENNReal.div_lt_top A.2.2.2.2.ne two_ne_zero).ne
    have hdiff_eq : μ (A.1 \ leftPart A) = μ A.1 / 2 := by
      rw [measure_sdiff hsub hmeas.nullMeasurableSet hB_fin, hmeas_eq,
        ENNReal.sub_half A.2.2.2.2.ne]
    exact ⟨A.2.1.diff hmeas, sdiff_subset.trans A.2.2.1,
      hdiff_eq ▸ ENNReal.div_pos A.2.2.2.1.ne' ENNReal.ofNat_ne_top,
      hdiff_eq ▸ ENNReal.div_lt_top A.2.2.2.2.ne two_ne_zero⟩⟩
  let seq (k : ℕ) : Valid :=
    Nat.rec ⟨S₀, hS₀_meas, hS₀_sub, hS₀_pos, hS₀_fin⟩ (fun _ ↦ rightValid) k
  let C (k : ℕ) : Set (Euc n) := leftPart (seq k)
  have hR_sub : ∀ i d, (seq (i + 1 + d)).1 ⊆ (seq (i + 1)).1 := fun i d ↦ by
    induction d with | zero => exact Subset.rfl | succ d ih => exact sdiff_subset.trans ih
  refine ⟨C, fun k ↦ (Classical.choose_spec (hex_half (seq k))).2.1, fun i j hij ↦ ?_, fun k ↦ ?_⟩
  · have hdisj : ∀ a b, a < b → Disjoint (C a) (C b) := fun a b hab ↦
      disjoint_left.mpr fun _ hxa hxb ↦ by
        have hsub_ab : (seq b).1 ⊆ (seq (a + 1)).1 :=
          Nat.add_sub_of_le hab ▸ hR_sub a (b - (a + 1))
        exact (((Classical.choose_spec (hex_half (seq b))).1.trans hsub_ab) hxb).2 hxa
    rcases lt_or_gt_of_ne hij with h | h; exacts [hdisj i j h, (hdisj j i h).symm]
  · obtain ⟨hsub, _, hmeas_eq⟩ := Classical.choose_spec (hex_half (seq k))
    exact ⟨hsub.trans (seq k).2.2.1,
      hmeas_eq ▸ ENNReal.div_pos (seq k).2.2.2.1.ne' ENNReal.ofNat_ne_top,
      hmeas_eq ▸ ENNReal.div_lt_top (seq k).2.2.2.2.ne two_ne_zero⟩

private lemma domModular_indicator_le {n : ℕ} {r : Euc n → ℝ≥0∞} {E C : Set (Euc n)}
    (hr : IsDomExponent E r) (g : Euc n → ℝ)
    (hae_fin_C : ∀ᵐ x ∂(volume.restrict E), x ∈ C → r x < ⊤) :
    domModular r E (C.indicator g) ≤
      ∫⁻ x in E, C.indicator (fun x ↦ ENNReal.ofReal |g x| ^ (r x).toReal) x := by
  have hess0 : essSup (fun x ↦ ENNReal.ofReal |C.indicator g x|)
      (volume.restrict (domInfSet r E)) = 0 := by
    rw [ENNReal.essSup_eq_zero_iff]
    filter_upwards [
      hae_fin_C.filter_mono (ae_mono (Measure.restrict_mono domInfSet_subset le_rfl)),
      ae_domInfSet_eq_top hr.1] with x hfin htop
    simp [show x ∉ C from fun hxC ↦ (hfin hxC).ne htop.1]
  have hae_le : ∀ᵐ x ∂(volume.restrict (domFinSet r E)),
      ENNReal.ofReal |C.indicator g x| ^ (r x).toReal ≤
        C.indicator (fun x ↦ ENNReal.ofReal |g x| ^ (r x).toReal) x := by
    filter_upwards [hr.2.filter_mono (ae_mono (Measure.restrict_mono domFinSet_subset le_rfl)),
      ae_lt_top_domFinSet hr.1] with x hrx1 hrx_fin
    by_cases hxC : x ∈ C
    · simp [hxC]
    · simp [hxC, ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le
        (by simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hrx_fin.ne).mpr hrx1))]
  rw [domModular_def, domModularENNReal_def, hess0, add_zero]
  exact (lintegral_mono_ae hae_le).trans
    (lintegral_mono' (Measure.restrict_mono domFinSet_subset le_rfl) le_rfl)

private lemma exists_biorthogonal_varLp {n : ℕ} [NeZero n] {q r : Euc n → ℝ≥0∞} {E : Set (Euc n)}
    [hq : Fact (IsDomExponent E q)] [hr : Fact (IsDomExponent E r)]
    (hqr : r =ᵐ[volume.restrict E] ennConj ∘ q) (hsup : ¬ domEssSup q E < ⊤) :
    ∃ (U : Set ℕ → VarLp q E) (V : ℕ → VarLp r E), (∀ A, ‖U A‖ ≤ 1) ∧ (∀ k, ‖V k‖ ≤ 1) ∧
      (∀ A k, (k ∈ A → ∫ x in E, (U A : VarLp q E) x * (V k : VarLp r E) x = 1 / 2) ∧
        (k ∉ A → ∫ x in E, (U A : VarLp q E) x * (V k : VarLp r E) x = 0)) := by
  classical
  have hraw : ∃ (C : ℕ → Set (Euc n)) (d : ℕ → ℝ) (v : ℕ → Euc n → ℝ),
      (∀ k, MeasurableSet (C k)) ∧ Pairwise (fun i j ↦ Disjoint (C i) (C j)) ∧ (∀ k, 0 < d k) ∧
      (∀ c : ℕ → ℝ, (∀ k, 0 ≤ c k ∧ c k ≤ d k) →
        AEStronglyMeasurable (fun x ↦ ∑' k, (C k).indicator (fun _ ↦ c k) x) (volume.restrict E) ∧
        domModular q E (fun x ↦ ∑' k, (C k).indicator (fun _ ↦ c k) x) ≤ 1) ∧
      (∀ k, AEStronglyMeasurable (v k) (volume.restrict E) ∧ domModular r E (v k) ≤ 1) ∧
      (∀ k, ∀ x ∉ C k, v k x = 0) ∧
      (∀ k, ∫ x in E, (C k).indicator (fun _ ↦ d k) x * v k x = 1 / 2) := by
    let S_inf : Set (Euc n) := hq.out.1.mk q ⁻¹' {⊤}
    have hS_meas : MeasurableSet S_inf :=
      (measurableSet_singleton ⊤).preimage hq.out.1.measurable_mk
    by_cases h_inf_nz : (volume.restrict E) S_inf ≠ 0
    · obtain ⟨C, hC_meas, hC_disj, hC_spec⟩ := exists_disjoint_pos_fin_subsets hS_meas h_inf_nz
      let μk (k : ℕ) : ℝ := ((volume.restrict E) (C k)).toReal
      have hμk_pos : ∀ k, 0 < μk k :=
        fun k ↦ ENNReal.toReal_pos (hC_spec k).2.1.ne' (hC_spec k).2.2.ne
      let v (k : ℕ) : Euc n → ℝ := (C k).indicator fun _ ↦ (μk k)⁻¹
      refine ⟨C, fun _ ↦ 1 / 2, v, hC_meas, hC_disj, fun _ ↦ by positivity, ?_, ?_,
        fun k x hx ↦ indicator_of_notMem hx _, ?_⟩
      · intro c hc
        obtain ⟨hf_meas, hf_eval⟩ := measurable_tsum_disjoint_indicator hC_meas hC_disj c
        let f (x : Euc n) : ℝ := ∑' k, (C k).indicator (fun _ ↦ c k) x
        have hf_abs : ∀ x, |f x| ≤ 1 := fun x ↦ by
          by_cases hx : ∃ k, x ∈ C k
          · obtain ⟨k₀, hk₀⟩ := hx
            rw [show f x = c k₀ from (hf_eval x).1 k₀ hk₀, abs_of_nonneg (hc k₀).1]
            exact (hc k₀).2.trans (by norm_num)
          · push Not at hx; simp [f, (hf_eval x).2 hx]
        have hae_fin0 : (fun x ↦ ENNReal.ofReal |f x| ^ (q x).toReal) =ᵐ[
            volume.restrict (domFinSet q E)] fun _ ↦ (0 : ℝ≥0∞) := by
          filter_upwards [hq.out.1.ae_eq_mk.filter_mono
            (ae_mono (Measure.restrict_mono domFinSet_subset le_rfl)),
            hq.out.2.filter_mono (ae_mono (Measure.restrict_mono domFinSet_subset le_rfl)),
            ae_lt_top_domFinSet hq.out.1] with x hqeq hqx1 hqx_fin
          simp [f, (hf_eval x).2 fun k hxC ↦ hqx_fin.ne (hqeq.trans ((hC_spec k).1 hxC)),
            ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le
              (by simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hqx_fin.ne).mpr hqx1))]
        refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
        rw [domModular_def, domModularENNReal_def, lintegral_congr_ae hae_fin0, lintegral_const,
          zero_mul, zero_add]
        exact essSup_le_of_ae_le _ (ae_of_all _ fun x ↦ ENNReal.ofReal_le_one.mpr (hf_abs x))
      · intro k; refine ⟨(measurable_const.indicator (hC_meas k)).aestronglyMeasurable, ?_⟩
        have hae_r1 : ∀ᵐ x ∂(volume.restrict E), x ∈ C k → r x = 1 :=
          (hqr.and hq.out.1.ae_eq_mk).mono fun x ⟨hrx, hqeq⟩ hxC ↦ by
            rw [hrx, Function.comp_apply, hqeq, (hC_spec k).1 hxC, ennConj_top]
        refine (domModular_indicator_le hr.out _
          (hae_r1.mono fun _ h hxC ↦ h hxC ▸ ENNReal.one_lt_top)).trans ?_
        have hae_one :
            (fun x ↦ (C k).indicator (fun x ↦ ENNReal.ofReal |(μk k)⁻¹| ^ (r x).toReal) x)
              =ᵐ[volume.restrict E] (C k).indicator fun _ ↦ ENNReal.ofReal (μk k)⁻¹ :=
          hae_r1.mono fun x h ↦ by
            by_cases hxC : x ∈ C k <;> simp [hxC, h, abs_of_pos (inv_pos.mpr (hμk_pos k))]
        rw [lintegral_congr_ae hae_one, lintegral_indicator_const (hC_meas k),
          ← ENNReal.ofReal_toReal (hC_spec k).2.2.ne,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr (hμk_pos k).le),
          inv_mul_cancel₀ (hμk_pos k).ne', ENNReal.ofReal_one]
      · intro k
        rw [show (fun x ↦ (C k).indicator (fun _ ↦ (1 / 2 : ℝ)) x * v k x) =
            (C k).indicator (fun _ ↦ (1 / 2 : ℝ) * (μk k)⁻¹) from
          funext fun x ↦ by by_cases hxC : x ∈ C k <;> simp [v, hxC],
          integral_indicator_const _ (hC_meas k),
          show Measure.real (volume.restrict E) (C k) = μk k from rfl, smul_eq_mul]
        field_simp [(hμk_pos k).ne']
    · push Not at h_inf_nz
      have hInf_zero : volume.restrict (domInfSet q E) = 0 := by
        rw [← Measure.measure_univ_eq_zero, ← union_compl_self S_inf]
        exact measure_union_null (nonpos_iff_eq_zero.mp
          (((Measure.restrict_mono domInfSet_subset le_rfl) S_inf).trans_eq h_inf_nz))
          ((ae_iff (p := fun x ↦ x ∈ S_inf)).mp
            ((ae_domInfSet_eq_top hq.out.1).mono fun _ hx ↦ hx.2))
      have hmeas_eq : volume.restrict E = volume.restrict (domFinSet q E) := by
        rw [← restrict_domFinSet_add_restrict_domInfSet hq.out.1, hInf_zero, add_zero]
      have hsupF : ¬ domEssSup q (domFinSet q E) < ⊤ := fun hlt ↦
        hsup (by rwa [domEssSup_def, hmeas_eq, ← domEssSup_def])
      obtain ⟨m, C, s, _, hm_ge, hC_meas, hC_disj, _, hC_mem, hC_inf, hs_pos, hs_int, hs_boch⟩ :=
        exists_disjoint_fin_level_sets hq.out hsupF (fun k ↦ k + 2)
          (target := fun _ ↦ 1) (fun _ ↦ one_pos)
      let d (k : ℕ) : ℝ := s k / 2; have hd_pos : ∀ k, 0 < d k := fun k ↦ half_pos (hs_pos k)
      let v (k : ℕ) : Euc n → ℝ := (C k).indicator fun x ↦ s k ^ ((hq.out.1.mk q x).toReal - 1)
      have h_mod_c : ∀ c : ℕ → ℝ, (∀ k, 0 ≤ c k ∧ c k ≤ d k) →
          AEStronglyMeasurable (fun x ↦ ∑' k, (C k).indicator (fun _ ↦ c k) x)
            (volume.restrict E) ∧
          domModular q E (fun x ↦ ∑' k, (C k).indicator (fun _ ↦ c k) x) ≤ 1 := fun c hc ↦ by
        obtain ⟨hf_meas, hf_mod⟩ :=
          domModular_tsum_disjoint_indicator hq.out hC_meas hC_disj hC_inf c fun k ↦ (hc k).1
        refine ⟨hf_meas, ?_⟩; rw [hf_mod]
        have hk_le : ∀ k, (∫⁻ x in domFinSet q E,
            (C k).indicator (fun x ↦ ENNReal.ofReal (c k) ^ (q x).toReal) x) ≤
              (2⁻¹ : ℝ≥0∞) ^ (k + 0 + 1) := fun k ↦
          lintegral_indicator_rpow_le_two_inv_pow hq.out (hC_mem k) (hs_pos k) (hc k).1
            one_le_two (hc k).2 (hs_int k) (by
              rw [one_mul]; exact pow_le_pow_right₀ one_le_two
                ((Nat.le_succ (k + 1)).trans ((le_max_right 2 _).trans (hm_ge k))))
        exact (tsum_le_tsum hk_le).trans_eq (by simpa using tsum_two_inv_pow_add 0)
      have hv_meas : ∀ k, Measurable (v k) := fun k ↦ by
        refine Measurable.indicator ?_ (hC_meas k)
        rw [show (fun x ↦ s k ^ ((hq.out.1.mk q x).toReal - 1)) =
            fun x ↦ Real.exp (Real.log (s k) * ((hq.out.1.mk q x).toReal - 1)) from
          funext fun _ ↦ Real.rpow_def_of_pos (hs_pos k) _]
        exact Real.continuous_exp.measurable.comp
          (measurable_const.mul (hq.out.1.measurable_mk.ennreal_toReal.sub measurable_const))
      have h_v : ∀ k, AEStronglyMeasurable (v k) (volume.restrict E) ∧
          domModular r E (v k) ≤ 1 := fun k ↦ by
        have hae_lt : ∀ᵐ x ∂(volume.restrict E), x ∈ C k → r x < ⊤ :=
          (hqr.and hq.out.1.ae_eq_mk).mono fun x ⟨hrx, hqeq⟩ hxC ↦ hrx.trans_lt <|
            ennConj_lt_top_iff.mpr <| by
              rw [hqeq]; exact (by norm_num : (1 : ℝ≥0∞) < 2).trans_le
                ((by exact_mod_cast (le_max_left 2 _).trans (hm_ge k) : (2 : ℝ≥0∞) ≤ m k).trans
                  (hC_mem k x hxC).1)
        refine ⟨(hv_meas k).aestronglyMeasurable,
          (domModular_indicator_le hr.out _ hae_lt).trans ?_⟩
        have hae_eq : (fun x ↦ (C k).indicator (fun x ↦ ENNReal.ofReal
            |s k ^ ((hq.out.1.mk q x).toReal - 1)| ^ (r x).toReal) x) =ᵐ[volume.restrict E]
            fun x ↦ (C k).indicator (fun x ↦ ENNReal.ofReal (s k) ^ (q x).toReal) x :=
          (hqr.and hq.out.1.ae_eq_mk).mono fun x ⟨hrx, hqeq⟩ ↦ by
            by_cases hxC : x ∈ C k
            · obtain ⟨hlo, hhi⟩ := hC_mem k x hxC
              have hqx_gt1 : 1 < q x := by
                rw [hqeq]; exact (by norm_num : (1 : ℝ≥0∞) < 2).trans_le
                  ((by exact_mod_cast (le_max_left 2 _).trans (hm_ge k) : (2 : ℝ≥0∞) ≤ m k).trans
                    hlo)
              have hqx_lt_top : q x < ⊤ := hqeq ▸ hhi.trans_le le_top
              have hqr_gt1 : 1 < (q x).toReal := by
                simpa using ENNReal.toReal_strict_mono hqx_lt_top.ne hqx_gt1
              have hprod : ((q x).toReal - 1) * (r x).toReal = (q x).toReal := by
                rw [hrx, Function.comp_apply, toReal_ennConj hqx_gt1 hqx_lt_top,
                  mul_div_cancel₀ _ (by linarith)]
              simp only [indicator_of_mem hxC, ← hqeq,
                abs_of_pos (Real.rpow_pos_of_pos (hs_pos k) _),
                ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hs_pos k).le _)
                  ENNReal.toReal_nonneg,
                ENNReal.ofReal_rpow_of_nonneg (hs_pos k).le ENNReal.toReal_nonneg,
                ← Real.rpow_mul (hs_pos k).le, hprod]
            · simp [hxC]
        rw [lintegral_congr_ae hae_eq, hmeas_eq, hs_int k, ENNReal.ofReal_one]
      refine ⟨C, d, v, hC_meas, hC_disj, hd_pos, h_mod_c, h_v,
        fun k x hx ↦ indicator_of_notMem hx _, fun k ↦ ?_⟩
      have hpt : (fun x ↦ (C k).indicator (fun _ ↦ d k) x * v k x) =
          fun x ↦ (1 / 2 : ℝ) * (C k).indicator (fun x ↦ s k ^ (hq.out.1.mk q x).toReal) x :=
        funext fun x ↦ by
          by_cases hxC : x ∈ C k
          · simp only [indicator_of_mem hxC, d, v]
            rw [show s k / 2 * s k ^ ((hq.out.1.mk q x).toReal - 1) =
              (1 / 2) * (s k ^ (1 : ℝ) * s k ^ ((hq.out.1.mk q x).toReal - 1)) by
                rw [Real.rpow_one]; ring, ← Real.rpow_add (hs_pos k), add_sub_cancel]
          · simp [hxC]
      rw [hpt, integral_const_mul, hs_boch k, mul_one]
  obtain ⟨C, d, v, hC_meas, hC_disj, hd_pos, h_mod_c, h_v, hv_supp, h_int_eq⟩ := hraw
  let fSet (A : Set ℕ) (x : Euc n) : ℝ :=
    ∑' j, (C j).indicator (fun _ ↦ if j ∈ A then d j else 0) x
  have hf_norm : ∀ A, AEStronglyMeasurable (fSet A) (volume.restrict E) ∧
      domLpNorm q E (fSet A) ≤ 1 := fun A ↦ by
    obtain ⟨hmA, hmodA⟩ := h_mod_c (fun j ↦ if j ∈ A then d j else 0) fun j ↦ by
      split_ifs <;> exact ⟨by linarith [hd_pos j], by linarith [hd_pos j]⟩
    exact ⟨hmA, (domLpNorm_le_one_iff_domModular_le_one hq.out hmA).mpr hmodA⟩
  have hf_mem : ∀ A, MemDomVarLp q E (fSet A) :=
    fun A ↦ ⟨(hf_norm A).1, (hf_norm A).2.trans_lt ENNReal.one_lt_top⟩
  let U (A : Set ℕ) : VarLp q E := VarLp.ofFun (fSet A) (hf_mem A)
  have hv_norm : ∀ k, domLpNorm r E (v k) ≤ 1 :=
    fun k ↦ (domLpNorm_le_one_iff_domModular_le_one hr.out (h_v k).1).mpr (h_v k).2
  have hv_mem : ∀ k, MemDomVarLp r E (v k) :=
    fun k ↦ ⟨(h_v k).1, (hv_norm k).trans_lt ENNReal.one_lt_top⟩
  let V (k : ℕ) : VarLp r E := VarLp.ofFun (v k) (hv_mem k)
  have hfv_eq : ∀ A k x, fSet A x * v k x =
      if k ∈ A then (C k).indicator (fun _ ↦ d k) x * v k x else 0 := fun A k x ↦ by
    by_cases hxC : x ∈ C k
    · have hfAx : fSet A x = if k ∈ A then d k else 0 := by
        dsimp only [fSet]; rw [tsum_eq_single k fun j hj ↦
          indicator_of_notMem (disjoint_left.mp (hC_disj hj.symm) hxC) _, indicator_of_mem hxC]
      rw [hfAx]; split_ifs <;> simp [hxC]
    · rw [hv_supp k x hxC]; split_ifs <;> simp
  have hint_UV : ∀ A k, ∫ x in E, (U A : VarLp q E) x * (V k : VarLp r E) x =
      if k ∈ A then 1 / 2 else 0 := fun A k ↦ by
    have hae : (fun x ↦ (U A : VarLp q E) x * (V k : VarLp r E) x) =ᵐ[volume.restrict E]
        fun x ↦ fSet A x * v k x :=
      ((VarLp.coeFn_ofFun (fSet A) (hf_mem A)).and (VarLp.coeFn_ofFun (v k) (hv_mem k))).mono
        fun x ⟨hxU, hxV⟩ ↦ by dsimp only [U, V]; rw [hxU, hxV]
    rw [integral_congr_ae hae]; simp_rw [hfv_eq A k]; split_ifs <;> simp [h_int_eq k]
  refine ⟨U, V, fun A ↦ ?_, fun k ↦ ?_, fun A k ↦
    ⟨fun hkA ↦ by rw [hint_UV A k, ite_eq_left hkA],
     fun hkA ↦ by rw [hint_UV A k, ite_eq_right hkA]⟩⟩
  · rw [VarLp.norm_ofFun]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top (hf_norm A).2).trans_eq ENNReal.toReal_one
  · rw [VarLp.norm_ofFun]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top (hv_norm k)).trans_eq ENNReal.toReal_one

/-- **Theorem `\ref{Lpp-BSR}` (separability equivalence, `main.tex:587–591`)**:
`VarLp p E` is separable if and only if `domEssSup p E < ⊤`. -/
theorem separableSpace_varLp_iff {n : ℕ} [NeZero n]
    {p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {E : Set (EuclideanSpace ℝ (Fin n))}
    [hp : Fact (IsDomExponent E p)] :
    TopologicalSpace.SeparableSpace (VarLp p E) ↔ domEssSup p E < ⊤ := by
  refine ⟨fun hsep ↦ ?_, separableSpace_varLp⟩; by_contra hsup
  obtain ⟨U, V, _, hV_norm, hUV⟩ :=
    exists_biorthogonal_varLp (q := p) (r := ennConj ∘ p) EventuallyEq.rfl hsup
  have hdist : ∀ A B, A ≠ B → (1 / 8 : ℝ) ≤ dist (U A) (U B) := fun A B hAB ↦ by
    have ⟨k, hk⟩ : ∃ k, ¬ (k ∈ A ↔ k ∈ B) := by by_contra! h; exact hAB (Set.ext h)
    have hlb : (1 / 2 : ℝ) ≤ |varLpDualPairing p E (V k) (U A - U B)| := by
      rw [map_sub, varLpDualPairing_apply, varLpDualPairing_apply]
      by_cases hkA : k ∈ A
      · rw [(hUV A k).1 hkA, (hUV B k).2 fun h ↦ hk ⟨fun _ ↦ h, fun _ ↦ hkA⟩]; norm_num
      · have hkB : k ∈ B := by_contra fun h ↦ hk ⟨fun hA ↦ absurd hA hkA, fun hB ↦ absurd hB h⟩
        rw [(hUV A k).2 hkA, (hUV B k).1 hkB]; norm_num
    have hub : |varLpDualPairing p E (V k) (U A - U B)| ≤ 4 * dist (U A) (U B) := by
      rw [dist_eq_norm]; exact ((varLpDualPairing p E (V k)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right
          ((norm_varLpDualPairing_le (V k)).trans (by linarith [hV_norm k])) (norm_nonneg _))
    linarith
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense (VarLp p E)
  choose g hg_mem hg_dist using
    fun A : Set ℕ ↦ Metric.mem_closure_iff.mp (hD_dense (U A)) (1 / 17) (by norm_num)
  have hg_inj : Function.Injective (fun A : Set ℕ ↦ (⟨g A, hg_mem A⟩ : D)) := fun A B hAB ↦ by
    by_contra hne
    have htri : dist (U A) (U B) ≤ dist (U A) (g A) + dist (U B) (g B) := by
      simpa [show g A = g B from congrArg Subtype.val hAB, dist_comm (g B)] using
        dist_triangle (U A) (g A) (U B)
    linarith [hdist A B hne, hg_dist A, hg_dist B]
  have : Countable D := hD_cnt.to_subtype
  obtain ⟨f, hf⟩ := countable_iff_exists_surjective.mp hg_inj.countable
  exact Function.cantor_surjective f hf

/-- **Theorem `\ref{Lpp-BSR}` (reflexivity equivalence, `main.tex:587–591`)**:
for `volume E ≠ 0`, `VarLp p E` is reflexive iff `1 < domEssInf p E ∧ domEssSup p E < ⊤`. -/
theorem surjective_inclusionInDoubleDual_varLp_iff {n : ℕ} [NeZero n]
    {p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {E : Set (EuclideanSpace ℝ (Fin n))}
    [hp : Fact (IsDomExponent E p)] (hE : volume E ≠ 0) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (VarLp p E)) ↔
      1 < domEssInf p E ∧ domEssSup p E < ⊤ := by
  refine ⟨fun hrefl ↦ ?_, fun ⟨hinf, hsup⟩ ↦ surjective_inclusionInDoubleDual_varLp hinf hsup⟩
  have hsup : domEssSup p E < ⊤ := by
    by_contra hnsup
    obtain ⟨U, V, hU_norm, hV_norm, hUV⟩ :=
      exists_biorthogonal_varLp (q := p) (r := ennConj ∘ p) EventuallyEq.rfl hnsup
    exact TauCeti.not_surjective_inclusionInDoubleDual_of_exists_seq_dual_triangular
      (θ := (1 / 2 : ℝ)) (by norm_num) (x := fun j ↦ U (Iic j))
      (f := fun i ↦ varLpDualPairing p E (V i)) ⟨1, fun j ↦ hU_norm _⟩
      ⟨4, fun i ↦ (norm_varLpDualPairing_le (V i)).trans (by linarith [hV_norm i])⟩
      (fun i j hij ↦ by rw [varLpDualPairing_apply]; exact (hUV (Iic j) i).1 (mem_Iic.mpr hij))
      (fun i j hij ↦ by rw [varLpDualPairing_apply]; exact (hUV (Iic j) i).2 (not_le_of_gt hij))
      hrefl
  refine ⟨?_, hsup⟩; by_contra hninf
  have hnsup' : ¬ domEssSup (ennConj ∘ p) E < ⊤ := fun hlt ↦
    hninf (ennConj_lt_top_iff.mp ((domEssSup_ennConj p hE).symm.trans_lt hlt))
  obtain ⟨U, V, hU_norm, hV_norm, hUV⟩ := exists_biorthogonal_varLp
    (q := ennConj ∘ p) (r := p) (hp.out.2.mono fun _ hx ↦ (ennConj_ennConj hx).symm) hnsup'
  exact TauCeti.not_surjective_inclusionInDoubleDual_of_exists_seq_dual_triangular
    (θ := (1 / 2 : ℝ)) (by norm_num) (x := fun j ↦ varLpDualPairing p E (U (Iic j)))
    (f := fun i ↦ NormedSpace.inclusionInDoubleDual ℝ (VarLp p E) (V i))
    ⟨4, fun j ↦ (norm_varLpDualPairing_le _).trans (by linarith [hU_norm (Iic j)])⟩
    ⟨1, fun i ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ ↦ by
      change ‖φ (V i)‖ ≤ 1 * ‖φ‖; rw [one_mul]
      exact (φ.le_opNorm (V i)).trans
        (by rw [mul_comm]; exact mul_le_of_le_one_left (norm_nonneg φ) (hV_norm i))⟩
    (fun i j hij ↦ by
      change ∫ x in E, (V i : VarLp p E) x * (U (Iic j) : VarLp (ennConj ∘ p) E) x = 1 / 2
      simpa [mul_comm] using (hUV (Iic j) i).1 (mem_Iic.mpr hij))
    (fun i j hij ↦ by
      change ∫ x in E, (V i : VarLp p E) x * (U (Iic j) : VarLp (ennConj ∘ p) E) x = 0
      simpa [mul_comm] using (hUV (Iic j) i).2 (not_le_of_gt hij))
    (TauCeti.surjective_inclusionInDoubleDual_strongDual hrefl)

/-- **Theorem `\ref{Lpp-BSR}`** (`main.tex:587–591`): `VarLp p E` is a Banach space, separable iff
`domEssSup p E < ⊤`, and reflexive (for `volume E ≠ 0`) iff
`1 < domEssInf p E ∧ domEssSup p E < ⊤`. -/
theorem varLp_banach_separable_reflexive {n : ℕ} [NeZero n]
    {p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {E : Set (EuclideanSpace ℝ (Fin n))}
    [hp : Fact (IsDomExponent E p)] (hE : volume E ≠ 0) :
    CompleteSpace (VarLp p E) ∧
      (TopologicalSpace.SeparableSpace (VarLp p E) ↔ domEssSup p E < ⊤) ∧
      (Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (VarLp p E)) ↔
        1 < domEssInf p E ∧ domEssSup p E < ⊤) :=
  ⟨completeSpace_varLp, separableSpace_varLp_iff, surjective_inclusionInDoubleDual_varLp_iff hE⟩

private noncomputable def coord1Equiv : ℝ ≃ᵐ Euc 1 :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))

private lemma volume_coord1_preimage {S : Set ℝ} (hS : MeasurableSet S) :
    volume {x : Euc 1 | x 0 ∈ S} = volume S := by
  have hmp : MeasurePreserving coord1Equiv volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).symm.comp
      ((volume_preserving_funUnique (Fin 1) ℝ).symm _)
  have hmeas : MeasurableSet {x : Euc 1 | x 0 ∈ S} :=
    hS.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  rw [← hmp.measure_preimage hmeas.nullMeasurableSet]; congr 1

private lemma domEssInf_lt_top_and_toReal_le {n : ℕ} {p : Euc n → ℝ≥0∞} {E : Set (Euc n)}
    [NeZero (volume.restrict E)] (hsup : domEssSup p E < ⊤) :
    domEssInf p E < ⊤ ∧ (domEssInf p E).toReal ≤ (domEssSup p E).toReal := by
  obtain ⟨_, h1, h2⟩ :=
    ((ae_essInf_le (μ := volume.restrict E) (f := p)).and (ENNReal.ae_le_essSup p)).exists
  exact ⟨(h1.trans h2).trans_lt hsup,
    (ENNReal.toReal_le_toReal ((h1.trans h2).trans_lt hsup).ne hsup.ne).mpr (h1.trans h2)⟩

/-- **Counterexample to Proposition `\ref{mod-norm:ineq}` under `|E_∞| = 0` alone**
(`main.tex:632–640`): on `E = (0, 1) ⊆ ℝ¹` with `p(x) = 1 / x₀` (`|E_∞| = 0`, `p_- = 1`,
`p_+ = ∞`) and smooth `g(x) = 1 - x₀`, `‖g‖_{L^{p(·)}(E)} = 1` yet
`ρ_{p(·), E}(g) ≤ 3 / 4 < 1 = ‖g‖_{L^{p(·)}(E)}^{p_-}`. -/
theorem mod_norm_ineq_false_of_measure_domInfSet_eq_zero :
    let E : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Ioo (0 : ℝ) 1}
    let p : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((x 0)⁻¹)
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 1 - x 0
    IsOpen E ∧ Bornology.IsBounded E ∧ IsConnected E ∧ volume E ≠ 0 ∧
      IsDomExponent E p ∧ volume (domInfSet p E) = 0 ∧ (domEssInf p E).toReal = 1 ∧
      ContDiff ℝ (⊤ : ℕ∞) g ∧ MemDomVarLp p E g ∧ (domLpNorm p E g).toReal = 1 ∧
      (domModular p E g).toReal < (domLpNorm p E g).toReal ^ (domEssInf p E).toReal := by
  dsimp only
  set E : Set (Euc 1) := {x | x 0 ∈ Ioo (0 : ℝ) 1}
  set p : Euc 1 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((x 0)⁻¹)
  set g : Euc 1 → ℝ := fun x ↦ 1 - x 0
  have hcoord_cont : Continuous fun x : Euc 1 ↦ x 0 :=
    PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hE_open : IsOpen E := isOpen_Ioo.preimage hcoord_cont
  have hE_bdd : Bornology.IsBounded E :=
    (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1, fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
        sq_abs, Real.sqrt_sq_eq_abs]
      exact (abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩).le⟩
  have hE_conn : IsConnected E := by
    have himg : E = coord1Equiv '' Ioo (0 : ℝ) 1 := Set.ext fun x ↦
      ⟨fun hx ↦ ⟨x 0, hx, by ext i; fin_cases i; rfl⟩, by rintro ⟨t, ht, rfl⟩; exact ht⟩
    exact himg ▸ (isConnected_Ioo zero_lt_one).image coord1Equiv
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.continuous.comp
        (continuous_pi fun _ ↦ continuous_id)).continuousOn
  have hE_vol : volume E = 1 := by
    rw [volume_coord1_preimage measurableSet_Ioo, Real.volume_Ioo]; norm_num
  have hp_dom : IsDomExponent E p :=
    ⟨(ENNReal.measurable_ofReal.comp hcoord_cont.measurable.inv).aemeasurable,
      (ae_restrict_mem hE_open.measurableSet).mono fun _ hx ↦
        ENNReal.one_le_ofReal.mpr ((one_le_inv₀ hx.1).mpr hx.2.le)⟩
  have hInf_empty : domInfSet p E = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ ⟨_, htop⟩ ↦ ENNReal.ofReal_ne_top htop
  have hEssInf_eq1 : domEssInf p E = 1 := by
    refine le_antisymm ?_ (le_essInf_of_ae_le _ hp_dom.2); by_contra! hgt
    set q₀ : ℝ≥0∞ := min 2 (domEssInf p E)
    have hq₀_ne : q₀ ≠ ⊤ := ((min_le_left 2 _).trans_lt (by norm_num)).ne
    have hq₀_r : 1 < q₀.toReal := by
      simpa using ENNReal.toReal_strict_mono hq₀_ne (lt_min (by norm_num) hgt)
    set r : ℝ := (1 + q₀.toReal) / 2; have hr1 : 1 < r := by dsimp [r]; linarith
    have hr_lt : ENNReal.ofReal r < domEssInf p E :=
      (((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        (by dsimp [r]; linarith : r < q₀.toReal)).trans_eq
        (ENNReal.ofReal_toReal hq₀_ne)).trans_le (min_le_right 2 _)
    set a : ℝ := r⁻¹; have ha0 : 0 < a := inv_pos.mpr (zero_lt_one.trans hr1)
    let J : Set (Euc 1) := {x | x 0 ∈ Ioo a 1}
    have hJ_meas : MeasurableSet J := measurableSet_Ioo.preimage hcoord_cont.measurable
    have hJ_pos : 0 < (volume.restrict E) J := by
      rw [Measure.restrict_apply hJ_meas,
        inter_eq_self_of_subset_left (show J ⊆ E from fun _ hx ↦ ⟨ha0.trans hx.1, hx.2⟩)]
      dsimp only [J]; rw [volume_coord1_preimage measurableSet_Ioo, Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ hr1))
    have hae_ge : ∀ᵐ x ∂(volume.restrict E), ENNReal.ofReal r < p x :=
      (ae_essInf_le (μ := volume.restrict E) (f := p)).mono fun _ hx ↦ lt_of_lt_of_le hr_lt hx
    exact hJ_pos.ne' (measure_mono_null (t := {x | ¬ ENNReal.ofReal r < p x}) (fun x hxJ hlt ↦
      not_le_of_gt hlt <| ENNReal.ofReal_le_ofReal
        ((inv_le_comm₀ (ha0.trans hxJ.1) (zero_lt_one.trans hr1)).mpr hxJ.1.le))
      (ae_iff.mp hae_ge))
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g :=
    contDiff_const.sub (EuclideanSpace.proj (0 : Fin 1) : Euc 1 →L[ℝ] ℝ).contDiff
  have hmod_le : domModular p E g ≤ ENNReal.ofReal (3 / 4) := by
    have hFin_eq_E : domFinSet p E = E :=
      Set.ext fun x ↦ ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, ENNReal.ofReal_ne_top⟩⟩
    rw [domModular_def, domModularENNReal_def, hInf_empty, Measure.restrict_empty,
      essSup_measure_zero, bot_eq_zero, add_zero, hFin_eq_E]
    let E₁ : Set (Euc 1) := {x | x 0 ∈ Ioo (0 : ℝ) (1 / 2)}
    let E₂ : Set (Euc 1) := {x | x 0 ∈ Ico (1 / 2 : ℝ) 1}
    have hE₁_meas : MeasurableSet E₁ := measurableSet_Ioo.preimage hcoord_cont.measurable
    have hE₂_meas : MeasurableSet E₂ := measurableSet_Ico.preimage hcoord_cont.measurable
    refine (lintegral_mono_set (show E ⊆ E₁ ∪ E₂ from fun x hx ↦
      (lt_or_ge (x 0) (1 / 2)).imp (fun h ↦ ⟨hx.1, h⟩) (fun h ↦ ⟨h, hx.2⟩))).trans
      ((lintegral_union_le _ E₁ E₂).trans ?_)
    have h1 : (∫⁻ x in E₁, ENNReal.ofReal |g x| ^ (p x).toReal) ≤ ENNReal.ofReal (1 / 2) := by
      refine (lintegral_mono_ae (g := fun _ ↦ (1 : ℝ≥0∞))
        ((ae_restrict_mem hE₁_meas).mono fun x hx ↦ ?_)).trans_eq ?_
      · rw [abs_of_nonneg (by dsimp [g]; linarith [hx.2])]
        exact ENNReal.rpow_le_one (ENNReal.ofReal_le_one.mpr (by dsimp [g]; linarith [hx.1]))
          ENNReal.toReal_nonneg
      · dsimp only [E₁]; rw [lintegral_const, one_mul, Measure.restrict_apply_univ,
          volume_coord1_preimage measurableSet_Ioo, Real.volume_Ioo]; norm_num
    have h2 : (∫⁻ x in E₂, ENNReal.ofReal |g x| ^ (p x).toReal) ≤ ENNReal.ofReal (1 / 4) := by
      refine (lintegral_mono_ae (g := fun _ ↦ ENNReal.ofReal (1 / 2))
        ((ae_restrict_mem hE₂_meas).mono fun x hx ↦ ?_)).trans_eq ?_
      · have hx0 : 0 < x 0 := by linarith [hx.1]
        have hp1 : 1 ≤ (p x).toReal := by
          dsimp [p]; rw [ENNReal.toReal_ofReal (inv_nonneg.mpr hx0.le)]
          exact (one_le_inv₀ hx0).mpr hx.2.le
        rw [abs_of_nonneg (by dsimp [g]; linarith [hx.2])]
        exact (ENNReal.rpow_le_self_of_le_one
          (ENNReal.ofReal_le_one.mpr (by dsimp [g]; linarith [hx.1])) hp1).trans
          (ENNReal.ofReal_le_ofReal (by dsimp [g]; linarith [hx.1]))
      · dsimp only [E₂]; rw [lintegral_const, Measure.restrict_apply_univ,
          volume_coord1_preimage measurableSet_Ico, Real.volume_Ico,
          ← ENNReal.ofReal_mul (by positivity)]; congr 1; norm_num
    exact (add_le_add h1 h2).trans_eq
      (by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; norm_num)
  have hnorm_le1 : domLpNorm p E g ≤ 1 :=
    (domLpNorm_le_one_iff_domModular_le_one hp_dom hg_smooth.continuous.aestronglyMeasurable).mpr
      (hmod_le.trans (ENNReal.ofReal_le_one.mpr (by norm_num)))
  have h1_le_norm : 1 ≤ domLpNorm p E g := by
    refine le_sInf fun η ⟨hη0, hη_top, hmod_η⟩ ↦ ?_; by_contra! hlt1; set μ : ℝ := η.toReal
    have hμ0 : 0 < μ := ENNReal.toReal_pos hη0.ne' hη_top.ne
    have hμ1 : μ < 1 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp
      (by rwa [ENNReal.ofReal_toReal hη_top.ne, ENNReal.ofReal_one])
    set δ : ℝ := (1 - μ) / 2; have hδ0 : 0 < δ := by dsimp [δ]; linarith
    set c : ℝ := (1 - μ) / (2 * μ); have hc0 : 0 < c := div_pos (by linarith) (by positivity)
    obtain ⟨K, hK⟩ := exists_nat_gt (max 1 (max (1 / (2 * δ)) (4 / c ^ 2)))
    have hK0 : (0 : ℝ) < K := (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)).trans hK
    have hK_δ : 1 / (2 * (K : ℝ)) ≤ δ := (div_le_iff₀ (by positivity)).mpr
      (((div_lt_iff₀ (by positivity)).mp
        (((le_max_left _ _).trans (le_max_right 1 _)).trans_lt hK)).le.trans_eq (by ring))
    have hK_c : 4 ≤ (K : ℝ) * c ^ 2 := ((div_lt_iff₀ (by positivity)).mp
      (((le_max_right _ _).trans (le_max_right 1 _)).trans_lt hK)).le
    let J : Set (Euc 1) := {x | x 0 ∈ Ioo (0 : ℝ) (1 / (2 * (K : ℝ)))}
    have hJE : J ⊆ domFinSet p E := fun x hx ↦
      ⟨⟨hx.1, hx.2.trans_le (hK_δ.trans (by dsimp [δ]; linarith))⟩, ENNReal.ofReal_ne_top⟩
    have hpow_ge : ((K : ℝ) * c) ^ 2 ≤ (1 + c) ^ (2 * K) := by
      rw [mul_comm 2 K, pow_mul]; exact pow_le_pow_left₀ (by positivity)
        ((le_add_of_nonneg_left zero_le_one).trans (one_add_mul_le_pow (by linarith) K)) 2
    have hJ_lb : (2 : ℝ≥0∞) ≤ ∫⁻ x in J, (ENNReal.ofReal |g x| / η) ^ (p x).toReal := by
      refine (?_ : (2 : ℝ≥0∞) ≤ ∫⁻ x in J, ENNReal.ofReal (((K : ℝ) * c) ^ 2)).trans
        (lintegral_mono_ae
          ((ae_restrict_mem (measurableSet_Ioo.preimage hcoord_cont.measurable)).mono
            fun x hx ↦ ?_))
      · dsimp only [J]; rw [lintegral_const, Measure.restrict_apply_univ,
          volume_coord1_preimage measurableSet_Ioo, Real.volume_Ioo, sub_zero,
          ← ENNReal.ofReal_mul (by positivity)]
        have hsimp : ((K : ℝ) * c) ^ 2 * (1 / (2 * (K : ℝ))) = (K : ℝ) * c ^ 2 / 2 := by
          field_simp [hK0.ne']
        exact (by norm_num : (2 : ℝ≥0∞) = ENNReal.ofReal 2).trans_le
          (ENNReal.ofReal_le_ofReal (by linarith))
      · have hgx_ge : 1 + c ≤ g x / μ := by
          have hxδ : x 0 ≤ δ := hx.2.le.trans hK_δ
          have heq : μ * (1 + c) = 1 - δ := by dsimp [c, δ]; field_simp [hμ0.ne']; ring
          exact (le_div_iff₀ hμ0).mpr (by dsimp [g]; linarith)
        have hp_ge : (2 * K : ℝ) ≤ (p x).toReal := by
          dsimp [p]; rw [ENNReal.toReal_ofReal (inv_nonneg.mpr hx.1.le)]
          exact (le_inv_comm₀ (by positivity) hx.1).mpr (by simpa [one_div] using hx.2.le)
        have hg0 : 0 ≤ g x :=
          (mul_nonneg (by positivity) hμ0.le).trans ((le_div_iff₀ hμ0).mp hgx_ge)
        rw [abs_of_nonneg hg0, ← ENNReal.ofReal_toReal hη_top.ne, ← ENNReal.ofReal_div_of_pos hμ0,
          ENNReal.ofReal_rpow_of_nonneg (div_nonneg hg0 hμ0.le) ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_le_ofReal (hpow_ge.trans
          (((Real.rpow_natCast (1 + c) (2 * K)).symm.trans_le
            (Real.rpow_le_rpow_of_exponent_le (by linarith) (by exact_mod_cast hp_ge))).trans
            (Real.rpow_le_rpow (by positivity) hgx_ge ENNReal.toReal_nonneg)))
    exact not_lt_of_ge ((hJ_lb.trans ((lintegral_mono_set hJE).trans le_self_add)).trans hmod_η)
      (by norm_num)
  have hnorm_eq1 : domLpNorm p E g = 1 := le_antisymm hnorm_le1 h1_le_norm
  refine ⟨hE_open, hE_bdd, hE_conn, by simp [hE_vol], hp_dom, by simp [hInf_empty],
    by rw [hEssInf_eq1, ENNReal.toReal_one], hg_smooth,
    ⟨hg_smooth.continuous.aestronglyMeasurable, hnorm_eq1.trans_lt ENNReal.one_lt_top⟩,
    by rw [hnorm_eq1, ENNReal.toReal_one], ?_⟩
  rw [hnorm_eq1, hEssInf_eq1, ENNReal.toReal_one, Real.one_rpow]
  exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hmod_le).trans_eq
    (ENNReal.toReal_ofReal (by positivity))).trans_lt (by norm_num)

/-- **Proposition `\ref{mod-norm:ineq}` (sharp repair under `domEssSup p E < ⊤`)**
(`main.tex:632–640`): modular–norm power inequalities on `VarLp p E`. -/
theorem varLp_modular_norm_ineq {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {E : Set (EuclideanSpace ℝ (Fin n))} [hp : Fact (IsDomExponent E p)]
    [NeZero (volume.restrict E)] (hsup : domEssSup p E < ⊤) (f : VarLp p E) :
    (1 ≤ ‖f‖ → ‖f‖ ^ (domEssInf p E).toReal ≤ (domModular p E f).toReal ∧
      (domModular p E f).toReal ≤ ‖f‖ ^ (domEssSup p E).toReal) ∧
    (‖f‖ < 1 → ‖f‖ ^ (domEssSup p E).toReal ≤ (domModular p E f).toReal ∧
      (domModular p E f).toReal ≤ ‖f‖ ^ (domEssInf p E).toReal) := by
  obtain ⟨hinf_lt, hp_le⟩ := domEssInf_lt_top_and_toReal_le hsup
  have hp_min1 : 1 ≤ (domEssInf p E).toReal := by
    simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hinf_lt.ne).mpr
      (le_essInf_of_ae_le _ hp.out.2)
  have hinf_le := (ENNReal.ofReal_toReal hinf_lt.ne).le
  have hsup_le := (ENNReal.ofReal_toReal hsup.ne).ge
  have hsand : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → ENNReal.ofReal a ≤ domModular p E f →
      domModular p E f ≤ ENNReal.ofReal b →
      a ≤ (domModular p E f).toReal ∧ (domModular p E f).toReal ≤ b := fun ha hb hlo hhi ↦
    ⟨(ENNReal.toReal_ofReal ha).symm.trans_le
      (ENNReal.toReal_mono (hhi.trans_lt ENNReal.ofReal_lt_top).ne hlo),
     (ENNReal.toReal_mono ENNReal.ofReal_ne_top hhi).trans_eq (ENNReal.toReal_ofReal hb)⟩
  refine ⟨fun hge1 ↦ ?_, fun hlt1 ↦ ?_⟩
  · have hone_le : 1 ≤ domLpNorm p E f :=
      f.domLpNorm_eq_ofReal_norm ▸ ENNReal.one_le_ofReal.mpr hge1
    exact hsand (Real.rpow_nonneg (norm_nonneg f) _) (Real.rpow_nonneg (norm_nonneg f) _)
      (VarLp.norm_def f ▸ domLpNorm_rpow_le_domModular_of_one_le hp.out hsup hp_min1 hinf_le
        hsup_le f.aestronglyMeasurable hone_le f.domLpNorm_lt_top)
      (VarLp.norm_def f ▸ domModular_le_domLpNorm_rpow_of_one_le hp.out hsup hp_min1 hinf_le
        hsup_le f.aestronglyMeasurable hone_le f.domLpNorm_lt_top)
  · have hle1 : domLpNorm p E f ≤ 1 :=
      f.domLpNorm_eq_ofReal_norm ▸ ENNReal.ofReal_le_one.mpr hlt1.le
    exact hsand (Real.rpow_nonneg (norm_nonneg f) _) (Real.rpow_nonneg (norm_nonneg f) _)
      (VarLp.norm_def f ▸ domLpNorm_rpow_le_domModular_of_le_one hp.out hsup hp_min1 hp_le hinf_le
        hsup_le f.aestronglyMeasurable hle1)
      (VarLp.norm_def f ▸ domModular_le_domLpNorm_rpow_of_le_one hp.out hsup hp_min1 hinf_le
        hsup_le f.aestronglyMeasurable hle1)

/-- **Theorem `\ref{Holder}`** (`main.tex:623–627`): variable-exponent Hölder's inequality on
`VarLp p E`. -/
theorem varLp_holder_ineq {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {E : Set (EuclideanSpace ℝ (Fin n))} [hp : Fact (IsDomExponent E p)]
    (f : VarLp p E) (g : VarLp (ennConj ∘ p) E) :
    Integrable (fun x ↦ f x * g x) (volume.restrict E) ∧
      (∫ x in E, |f x * g x|) ≤ 4 * ‖f‖ * ‖g‖ := by
  refine ⟨integrable_mul_of_memDomVarLp hp.out ⟨f.aestronglyMeasurable, f.domLpNorm_lt_top⟩
    ⟨g.aestronglyMeasurable, g.domLpNorm_lt_top⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
    ((f.aestronglyMeasurable.mul g.aestronglyMeasurable).norm.congr
      (ae_of_all _ fun x ↦ Real.norm_eq_abs (f x * g x)))]
  have hle : (∫⁻ x in E, ENNReal.ofReal |f x * g x|) ≤ ENNReal.ofReal (4 * ‖f‖ * ‖g‖) := by
    refine (lintegral_mul_le_domLpNorm hp.out
      f.aestronglyMeasurable g.aestronglyMeasurable).trans_eq ?_
    rw [f.domLpNorm_eq_ofReal_norm, g.domLpNorm_eq_ofReal_norm,
      ENNReal.ofReal_mul (mul_nonneg zero_le_four (norm_nonneg f)),
      ENNReal.ofReal_mul zero_le_four, show ENNReal.ofReal 4 = 4 by norm_num]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- **Theorem `\ref{norm-ineq}`** (`main.tex:651–664`): conjugate power membership and two-sided
norm bounds for `|f|^{p(·) - 1}`. -/
theorem norm_rpow_sub_one_equiv {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {E : Set (EuclideanSpace ℝ (Fin n))} [hp : Fact (IsDomExponent E p)]
    [NeZero (volume.restrict E)] (hinf : 1 < domEssInf p E) (hsup : domEssSup p E < ⊤)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : AEStronglyMeasurable f (volume.restrict E)) :
    (MemDomVarLp (ennConj ∘ p) E (fun x ↦ |f x| ^ ((p x).toReal - 1)) ↔ MemDomVarLp p E f) ∧
    (MemDomVarLp p E f →
      (domLpNorm p E f).toReal ^
          ((if domLpNorm p E f < 1 then (domEssSup p E).toReal
            else (domEssInf p E).toReal) - 1) ≤
        (domLpNorm (ennConj ∘ p) E (fun x ↦ |f x| ^ ((p x).toReal - 1))).toReal ∧
      (domLpNorm (ennConj ∘ p) E (fun x ↦ |f x| ^ ((p x).toReal - 1))).toReal ≤
        (domLpNorm p E f).toReal ^
          ((if domLpNorm p E f < 1 then (domEssInf p E).toReal
            else (domEssSup p E).toReal) - 1)) := by
  obtain ⟨hinf_lt, hp_le⟩ := domEssInf_lt_top_and_toReal_le hsup
  have hp_min1 : 1 < (domEssInf p E).toReal := by
    simpa using ENNReal.toReal_strict_mono hinf_lt.ne hinf
  exact ⟨memDomVarLp_rpow_sub_one_iff hp.out hinf hsup hf, fun hf_mem ↦
    ⟨le_domLpNorm_rpow_sub_one hp.out hp_min1 hp_le (ENNReal.ofReal_toReal hinf_lt.ne).le
      (ENNReal.ofReal_toReal hsup.ne).ge hf hf_mem.2,
     domLpNorm_rpow_sub_one_le hp.out hp_min1 (ENNReal.ofReal_toReal hinf_lt.ne).le
      (ENNReal.ofReal_toReal hsup.ne).ge hf hf_mem.2⟩⟩

/-- **Equation `\eqref{fin-norm:equiv}`** (`main.tex:775–779`): explicit finite-dimensional
`ℓ¹`–`ℓ²`–`ℓ^∞` norm equivalences on `ℝ^n`. -/
theorem euclidean_lp_norm_equiv {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ≤ ∑ j : Fin n, |x j| ∧
      (∑ j : Fin n, |x j|) ≤ Real.sqrt n * ‖x‖ ∧
      ‖WithLp.ofLp x‖ ≤ ‖x‖ ∧
      ‖x‖ ≤ Real.sqrt n * ‖WithLp.ofLp x‖ ∧
      ‖WithLp.ofLp x‖ ≤ ∑ j : Fin n, |x j| ∧
      (∑ j : Fin n, |x j|) ≤ n * ‖WithLp.ofLp x‖ := by
  have hsq_norm : ‖x‖ ^ 2 = ∑ j : Fin n, |x j| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
  have hsum_nn : 0 ≤ ∑ j : Fin n, |x j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h_sup_le : ∀ j : Fin n, |x j| ≤ ‖WithLp.ofLp x‖ :=
    fun j ↦ norm_le_pi_norm (WithLp.ofLp x) j
  refine ⟨(sq_le_sq₀ (norm_nonneg x) hsum_nn).mp
      (hsq_norm.trans_le (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _)),
    (sq_le_sq₀ hsum_nn (by positivity)).mp ?_,
    (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun j ↦ ?_,
    (sq_le_sq₀ (norm_nonneg x) (by positivity)).mp ?_,
    (pi_norm_le_iff_of_nonneg hsum_nn).mpr fun j ↦ by
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (fun i _ ↦ abs_nonneg (x i)) (Finset.mem_univ j),
    by simpa using (Finset.sum_le_card_nsmul Finset.univ (fun j ↦ |x j|) ‖WithLp.ofLp x‖
      fun j _ ↦ h_sup_le j)⟩
  · calc (∑ j : Fin n, |x j|) ^ 2 = (∑ j : Fin n, 1 * |x j|) ^ 2 := by simp
      _ ≤ (∑ _ : Fin n, (1 : ℝ) ^ 2) * ∑ j : Fin n, |x j| ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (Real.sqrt n * ‖x‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), hsq_norm]; simp
  · rw [Real.norm_eq_abs]; exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg x)).mp
      ((Finset.single_le_sum (fun i _ ↦ sq_nonneg |x i|) (Finset.mem_univ j)).trans_eq
        hsq_norm.symm)
  · calc ‖x‖ ^ 2 = ∑ j : Fin n, |x j| ^ 2 := hsq_norm
      _ ≤ ∑ _ : Fin n, ‖WithLp.ofLp x‖ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (abs_nonneg _) (h_sup_le j) 2
      _ = (Real.sqrt n * ‖WithLp.ofLp x‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; simp

/-- **Lemma `\ref{diagonalize}` and Remark `\ref{evector-mble}`** (`main.tex:796–823`):
measurable orthogonal diagonalization of measurable self-adjoint matrix fields on `E`. -/
theorem exists_measurable_orthogonal_diagonalization {n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin n))} (Q : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (hQ_meas : AEMeasurable Q (volume.restrict E)) (hQ_symm : ∀ x ∈ E, (Q x).IsHermitian) :
    ∃ (U : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
      (d : EuclideanSpace ℝ (Fin n) → Fin n → ℝ),
      AEMeasurable U (volume.restrict E) ∧
      (∀ j : Fin n, AEMeasurable (fun x ↦ d x j) (volume.restrict E)) ∧
      (∀ x ∈ E, (U x)ᵀ * U x = 1 ∧ U x * (U x)ᵀ = 1 ∧
        (U x)ᵀ * Q x * U x = Matrix.diagonal (d x)) :=
  ⟨fun x ↦ Matrix.measurableEigenvectorMatrix (Q x),
   fun x j ↦ Matrix.measurableEigenvalues (Q x) j,
   Matrix.measurable_measurableEigenvectorMatrix.comp_aemeasurable hQ_meas,
   fun j ↦ (Matrix.measurable_measurableEigenvalues j).comp_aemeasurable hQ_meas,
   fun x hx ↦ ⟨Matrix.measurableEigenvectorMatrix_transpose_mul_self (hQ_symm x hx),
     Matrix.measurableEigenvectorMatrix_mul_transpose_self (hQ_symm x hx),
     Matrix.transpose_mul_measurableEigenvectorMatrix_mul (hQ_symm x hx)⟩⟩

end Papers.arxiv_2108_09514
