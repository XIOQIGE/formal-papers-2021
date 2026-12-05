module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsin-Lun Li, "Probability of Consensus of
   Hegselmann-Krause Dynamics", arXiv:2103.02756, https://arxiv.org/abs/2103.02756. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_02756.OneDimOrder
public import Papers.arxiv_2103_02756.MeasureBounds
public import TauCeti.Probability.Distributions.OrderStatistic.Joint

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# One-Dimensional Consensus Probabilities for Uniform Initial Opinions

Formalizes integration helpers, ordered-simplex volumes, the `n = 2`, `n = 3`, and general
`n ≥ 1` parts of Corollary `pCo2`, and the `EuclideanSpace ℝ (Fin 1)` coordinate bridge from
Hsin-Lun Li, "Probability of Consensus of Hegselmann-Krause Dynamics" (`arXiv:2103.02756`), under
standard Lean axioms. The three-branch `n = 4` evaluation is in
`Papers.arxiv_2103_02756.UniformOneDimFour`.

## Main declarations

- `Papers.arxiv_2103_02756.orderedCube`, `volume_strictMono_mem_Ioo`: open ordered unit cube
  and simplex volume formulas.
- `Papers.arxiv_2103_02756.chainSlice`, `chainVol`, `chainVol_succ`,
  `probReal_consensus_eq_integral_chainVol`: iterated integral representation of consensus for
  `1 ≤ n ≤ 4` under i.i.d. `uniformMeasure 0 1`.
- `Papers.arxiv_2103_02756.probReal_consensus_uniform_fin_two`,
  `probReal_consensus_uniform_fin_three`: Corollary `pCo2` for `n = 2, 3` (`uniformMeasure 0 1`).
- `Papers.arxiv_2103_02756.probReal_isEpsTrivial_uniform`, `probReal_ball_uniform`,
  `probReal_consensus_uniform_ge`: Corollary `pCo2` general-`n` formulas and lower bound.
- `Papers.arxiv_2103_02756.probReal_consensus_uniformBox_fin_two`,
  `probReal_consensus_uniformBox_fin_three`, `probReal_isEpsTrivial_uniformBox`,
  `probReal_ball_uniformBox`, `probReal_consensus_uniformBox_ge`: `EuclideanSpace ℝ (Fin 1)`
  (`uniformBoxMeasure 1`) counterparts.

## Source correspondence

- `main.tex`, Section 2 (`pCo2`, L99–110, L117–123) and
  Section 4 (L402–449, L542–562).

## Formalization notes

None in `pCo2`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset Filter
open scoped ENNReal Pointwise

namespace Papers.arxiv_2103_02756

section IntegrationAndSimplexHelpers

private theorem intervalIntegral_sub_left_pow (a b c : ℝ) (k : ℕ) :
    ∫ t in a..b, (c - t) ^ k = ((c - a) ^ (k + 1) - (c - b) ^ (k + 1)) / ((k : ℝ) + 1) := by
  rw [intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ k) c, integral_pow]

private theorem intervalIntegral_add_right_pow (a b c : ℝ) (k : ℕ) :
    ∫ t in a..b, (t + c) ^ k = ((b + c) ^ (k + 1) - (a + c) ^ (k + 1)) / ((k : ℝ) + 1) := by
  rw [intervalIntegral.integral_comp_add_right (fun u ↦ u ^ k) c, integral_pow]

private theorem intervalIntegral_sub_left_linear (a b c : ℝ) :
    ∫ t in a..b, (c - t) = ((c - a) ^ 2 - (c - b) ^ 2) / 2 := by
  have h := intervalIntegral_sub_left_pow a b c 1
  simp only [pow_one] at h; rw [h]; norm_num

/-- Strictly increasing tuples inside the open unit cube `(0, 1)^n`. -/
def orderedCube (n : ℕ) : Set (Fin n → ℝ) :=
  {y | StrictMono y ∧ ∀ i, y i ∈ Set.Ioo (0 : ℝ) 1}

/-- Definitional unfolding of `orderedCube`. -/
theorem orderedCube_def (n : ℕ) :
    orderedCube n = {y | StrictMono y ∧ ∀ i, y i ∈ Set.Ioo (0 : ℝ) 1} := by unfold orderedCube; rfl

/-- Membership characterization for `orderedCube`. -/
@[simp]
theorem mem_orderedCube_iff (n : ℕ) (y : Fin n → ℝ) :
    y ∈ orderedCube n ↔ StrictMono y ∧ ∀ i, y i ∈ Set.Ioo (0 : ℝ) 1 := by unfold orderedCube; rfl

private theorem isProbabilityMeasure_of_hasLaw {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} {μ : Measure α} [IsProbabilityMeasure μ]
    {X : Ω → α} (hX : HasLaw X μ P) : IsProbabilityMeasure P := by
  refine ⟨?_⟩
  have h1 := (Measure.map_apply_of_aemeasurable hX.aemeasurable MeasurableSet.univ).symm
  rw [Set.preimage_univ, hX.map_eq, measure_univ (μ := μ)] at h1; exact h1

/-- Lebesgue volume of `{z : Fin m → ℝ | StrictMono z ∧ ∀ j, z j ∈ Ioo a b}` for `a ≤ b`. -/
theorem volume_strictMono_mem_Ioo (m : ℕ) {a b : ℝ} (hab : a ≤ b) :
    volume {z : Fin m → ℝ | StrictMono z ∧ ∀ j, z j ∈ Set.Ioo a b} =
      (ENNReal.ofReal (b - a)) ^ m / (m.factorial : ℝ≥0∞) := by
  rcases hab.eq_or_lt with rfl | hlt
  · rcases m with _ | m
    · have hu : {z : Fin 0 → ℝ | StrictMono z ∧ ∀ j, z j ∈ Set.Ioo a a} = Set.univ := by
        ext z; simp [StrictMono]
      have hpi : (volume : Measure (Fin 0 → ℝ)) = Measure.pi fun _ : Fin 0 ↦ volume := rfl
      rw [hu, sub_self, ENNReal.ofReal_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
        div_one, hpi, Measure.pi_univ]; simp
    · rw [show {z : Fin (m + 1) → ℝ | StrictMono z ∧ ∀ j, z j ∈ Set.Ioo a a} = ∅ from by
        ext z; simp, measure_empty, sub_self, ENNReal.ofReal_zero, zero_pow (Nat.succ_ne_zero m),
        ENNReal.zero_div]
  · have h01 : volume (orderedCube m) = (m.factorial : ℝ≥0∞)⁻¹ := by
      have hm := congrFun (congrArg DFunLike.coe
        (TauCeti.Probability.map_orderStatistics_pi_uniformMeasure m)) Set.univ
      rw [Measure.map_apply (by fun_prop : Measurable fun x : Fin m → ℝ ↦ fun i ↦
            TauCeti.orderStatistic i x) MeasurableSet.univ, Set.preimage_univ, measure_univ,
        withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        lintegral_indicator (TauCeti.measurableSet_strictMono_mem_Ioo m 0 1),
        setLIntegral_const] at hm
      have hmul : (m.factorial : ℝ≥0∞) * volume (orderedCube m) = 1 := by
        simpa [orderedCube_def] using hm.symm
      rw [← mul_one ((m.factorial : ℝ≥0∞)⁻¹), ← hmul, ← mul_assoc,
        ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne')
          (ENNReal.natCast_ne_top m.factorial), one_mul]
    let r : ℝ := b - a; have hr : 0 < r := sub_pos.mpr hlt
    have himg : {z : Fin m → ℝ | StrictMono z ∧ ∀ j, z j ∈ Set.Ioo a b} =
        (fun _ : Fin m ↦ a) +ᵥ (r • orderedCube m) := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_vadd_set, Set.mem_smul_set,
        mem_orderedCube_iff, Set.mem_Ioo]
      refine ⟨fun ⟨hy, hyb⟩ ↦ ⟨r • (fun j ↦ (y j - a) / r), ⟨fun j ↦ (y j - a) / r,
          ⟨fun i j hij ↦ div_lt_div_of_pos_right (sub_lt_sub_right (hy hij) a) hr,
            fun j ↦ ⟨div_pos (sub_pos.mpr (hyb j).1) hr, (div_lt_one hr).mpr
              (sub_lt_iff_lt_add'.mpr (by simpa [r] using (hyb j).2))⟩⟩, rfl⟩,
          by ext j; dsimp [r]; field_simp; ring⟩, ?_⟩
      rintro ⟨_, ⟨z, ⟨hz, hzb⟩, rfl⟩, rfl⟩
      exact ⟨fun i j hij ↦ by
          simp only [vadd_eq_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          linarith [mul_lt_mul_of_pos_left (hz hij) hr],
        fun j ↦ by
          simp only [vadd_eq_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, r]
          exact ⟨by nlinarith [(hzb j).1], by nlinarith [(hzb j).2]⟩⟩
    rw [himg, measure_vadd, Measure.addHaar_smul_of_nonneg (volume : Measure (Fin m → ℝ)) hr.le,
      Module.finrank_fin_fun ℝ, h01, ← ENNReal.ofReal_pow hr.le, div_eq_mul_inv]

private theorem probReal_orderStatistic_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {X₀ : Fin n → Ω → ℝ} (h_indep : iIndepFun X₀ P)
    (h_law : ∀ i, HasLaw (X₀ i) (TauCeti.Probability.uniformMeasure 0 1) P)
    {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) {E : Set Ω}
    (hE : E = (fun ω i ↦ TauCeti.orderStatistic i (fun j ↦ X₀ j ω)) ⁻¹' A) :
    P.real E = (n.factorial : ℝ) * volume.real (A ∩ orderedCube n) := by
  have hY := TauCeti.Probability.hasLaw_orderStatistics_iid_uniformMeasure h_indep h_law
  have hmap := (Measure.map_apply_of_aemeasurable hY.aemeasurable hA).symm
  rw [hY.map_eq, withDensity_apply _ hA, ← lintegral_indicator hA] at hmap
  have hite : A.indicator (({y : Fin n → ℝ | StrictMono y ∧ ∀ i, y i ∈ Set.Ioo 0 1}).indicator
        fun _ ↦ (n.factorial : ℝ≥0∞)) =
      (A ∩ orderedCube n).indicator (fun _ ↦ (n.factorial : ℝ≥0∞)) := by
    ext y; rw [← orderedCube_def n]
    by_cases h1 : y ∈ A <;> by_cases h2 : y ∈ orderedCube n <;> simp [h1, h2]
  rw [hite, lintegral_indicator (hA.inter (by
    rw [orderedCube_def]
    exact TauCeti.measurableSet_strictMono_mem_Ioo n 0 1)), setLIntegral_const] at hmap
  rw [Measure.real, Measure.real, hE, hmap, ENNReal.toReal_mul, ENNReal.toReal_natCast]

private theorem volume_split_Ioo_ae {m : ℕ} (idx : Fin (m + 1)) {S : Set (Fin (m + 1) → ℝ)}
    (hS : MeasurableSet S) (slice : ℝ → Set (Fin m → ℝ)) {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h_in : ∀ᵐ x ∂volume, x ∈ Set.Ioo a b → {y' : Fin m → ℝ | idx.insertNth x y' ∈ S} = slice x)
    (h_out : ∀ᵐ x ∂volume, x ∉ Set.Ioo a b → {y' : Fin m → ℝ | idx.insertNth x y' ∈ S} = ∅)
    (hslice : ∀ x ∈ Set.Ioo a b, volume (slice x) = ENNReal.ofReal (g x))
    (hg_int : IntegrableOn g (Set.Ioc a b) volume) (hg_nn : ∀ x ∈ Set.Ioc a b, 0 ≤ g x) :
    volume S = ENNReal.ofReal (∫ x in a..b, g x) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) idx
  have he_mp : MeasurePreserving e (volume : Measure (Fin (m + 1) → ℝ))
      ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) := by
    change MeasurePreserving e (Measure.pi fun _ : Fin (m + 1) ↦ volume)
      (volume.prod (Measure.pi fun _ : Fin m ↦ volume))
    exact measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)) idx
  let T : Set (ℝ × (Fin m → ℝ)) := e.symm ⁻¹' S
  have hT_meas : MeasurableSet T := hS.preimage e.symm.measurable
  calc volume S = (volume.prod volume) T := by
        rw [show S = e ⁻¹' T from by ext y; simp [T],
          he_mp.measure_preimage hT_meas.nullMeasurableSet]
    _ = ∫⁻ x, volume (Prod.mk x ⁻¹' T) := Measure.prod_apply hT_meas
    _ = ∫⁻ x, (Set.Ioo a b).indicator (fun x ↦ ENNReal.ofReal (g x)) x := by
        refine lintegral_congr_ae ?_; filter_upwards [h_in, h_out] with x hxin hxout
        rw [show Prod.mk x ⁻¹' T = {y' : Fin m → ℝ | idx.insertNth x y' ∈ S} from by
          ext y'; simp [T, e, MeasurableEquiv.piFinSuccAbove_symm_apply]]
        by_cases hx : x ∈ Set.Ioo a b
        · rw [Set.indicator_of_mem hx, hxin hx, hslice x hx]
        · rw [Set.indicator_of_notMem hx, hxout hx, measure_empty]
    _ = ENNReal.ofReal (∫ x in a..b, g x) := by
        rw [lintegral_indicator measurableSet_Ioo, restrict_Ioo_eq_restrict_Ioc,
          intervalIntegral.integral_of_le hab, ofReal_integral_eq_lintegral_ofReal hg_int
            (ae_restrict_of_forall_mem measurableSet_Ioc hg_nn)]

private theorem insertNth_zero_eq_cons {m : ℕ} (x : ℝ) (y' : Fin m → ℝ) :
    (0 : Fin (m + 1)).insertNth x y' = (Fin.cons x y' : Fin (m + 1) → ℝ) := by
  ext i; cases i using Fin.cases with | zero => simp | succ j => simp

private theorem volume_inter_orderedCube_split_zero {m : ℕ} {A : Set (Fin (m + 1) → ℝ)}
    (hA : MeasurableSet A) (slice : ℝ → Set (Fin m → ℝ)) {g : ℝ → ℝ}
    (hcons : ∀ (x : ℝ) (y' : Fin m → ℝ),
      Fin.cons x y' ∈ A ∩ orderedCube (m + 1) ↔ x ∈ Set.Ioo (0 : ℝ) 1 ∧ y' ∈ slice x)
    (hslice : ∀ x ∈ Set.Ioo (0 : ℝ) 1, volume (slice x) = ENNReal.ofReal (g x))
    (hg_int : IntegrableOn g (Set.Ioc 0 1) volume) (hg_nn : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g x) :
    volume (A ∩ orderedCube (m + 1)) = ENNReal.ofReal (∫ x in (0 : ℝ)..1, g x) := by
  refine volume_split_Ioo_ae (0 : Fin (m + 1))
    (hA.inter (TauCeti.measurableSet_strictMono_mem_Ioo (m + 1) 0 1)) slice zero_le_one
    ?_ ?_ hslice hg_int hg_nn
  · filter_upwards with x hx; ext y'
    change (0 : Fin (m + 1)).insertNth x y' ∈ A ∩ orderedCube (m + 1) ↔ y' ∈ slice x
    rw [insertNth_zero_eq_cons, hcons x y', and_iff_right hx]
  · filter_upwards with x hx; ext y'
    change (0 : Fin (m + 1)).insertNth x y' ∈ A ∩ orderedCube (m + 1) ↔ y' ∈ (∅ : Set _)
    rw [insertNth_zero_eq_cons, hcons x y', Set.mem_empty_iff_false, iff_false]
    exact fun h ↦ hx h.1

private theorem strictMono_finCons_Ioo_iff {m : ℕ} {a b x : ℝ} {y' : Fin m → ℝ} :
    (StrictMono (Fin.cons x y' : Fin (m + 1) → ℝ) ∧
        ∀ j, (Fin.cons x y' : Fin (m + 1) → ℝ) j ∈ Set.Ioo a b) ↔
      x ∈ Set.Ioo a b ∧ StrictMono y' ∧ ∀ j, y' j ∈ Set.Ioo x b := by
  refine ⟨fun ⟨hsm, hIoo⟩ ↦ ⟨hIoo 0,
      fun i j hij ↦ by simpa using hsm (Fin.succ_lt_succ_iff.mpr hij),
      fun j ↦ ⟨by simpa using hsm (Fin.succ_pos j), by simpa using (hIoo j.succ).2⟩⟩, ?_⟩
  rintro ⟨⟨hax, hxb⟩, hsm, hIoo⟩; refine ⟨fun i j hij ↦ ?_, fun j ↦ ?_⟩
  · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exact (lt_irrefl _ hij).elim
      · simpa using (hIoo j').1
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exact absurd hij (not_lt_of_ge (Fin.zero_le _))
      · simpa using hsm (Fin.succ_lt_succ_iff.mp hij)
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · exact ⟨hax, hxb⟩
    · exact ⟨hax.trans (hIoo j').1, (hIoo j').2⟩

private theorem finCons_gap_iff {m : ℕ} {ε x : ℝ} {y' : Fin m → ℝ} :
    (∀ k : ℕ, (hk : k + 1 < m + 1) → (Fin.cons x y' : Fin (m + 1) → ℝ) ⟨k + 1, hk⟩ -
        (Fin.cons x y' : Fin (m + 1) → ℝ) ⟨k, by omega⟩ ≤ ε) ↔
      (∀ hm : 0 < m, y' ⟨0, hm⟩ ≤ x + ε) ∧
        (∀ k : ℕ, (hk : k + 1 < m) → y' ⟨k + 1, hk⟩ - y' ⟨k, by omega⟩ ≤ ε) := by
  refine ⟨fun h ↦ ⟨fun hm ↦ ?_, fun k hk ↦ ?_⟩, fun ⟨h0, hk⟩ k hlt ↦ ?_⟩
  · have h0 := h 0 (Nat.succ_lt_succ hm)
    rw [← Fin.succ_mk m 0 hm, show (⟨0, by omega⟩ : Fin (m + 1)) = 0 from rfl,
      Fin.cons_succ, Fin.cons_zero] at h0; linarith
  · have hk' := h (k + 1) (Nat.succ_lt_succ hk)
    rw [← Fin.succ_mk m (k + 1) hk, ← Fin.succ_mk m k (by omega : k < m),
      Fin.cons_succ, Fin.cons_succ] at hk'; exact hk'
  · rcases k with _ | k'
    · have hm : 0 < m := by omega
      rw [← Fin.succ_mk m 0 hm, show (⟨0, by omega⟩ : Fin (m + 1)) = 0 from rfl,
        Fin.cons_succ, Fin.cons_zero]; linarith [h0 hm]
    · rw [← Fin.succ_mk m (k' + 1) (by omega : k' + 1 < m),
        ← Fin.succ_mk m k' (by omega : k' < m), Fin.cons_succ, Fin.cons_succ]
      exact hk k' (by omega)

/-- Ordered suffix slice in `(0, 1)^m` with entries in `(x, 1)`, initial gap `y 0 ≤ x + ε`,
and adjacent gaps at most `ε`. -/
def chainSlice (m : ℕ) (ε x : ℝ) : Set (Fin m → ℝ) :=
  {y | StrictMono y ∧ (∀ j, y j ∈ Set.Ioo x 1) ∧ (∀ hm : 0 < m, y ⟨0, hm⟩ ≤ x + ε) ∧
    (∀ k : ℕ, (hk : k + 1 < m) → y ⟨k + 1, hk⟩ - y ⟨k, by omega⟩ ≤ ε)}

/-- Definitional unfolding of `chainSlice`. -/
theorem chainSlice_def (m : ℕ) (ε x : ℝ) :
    chainSlice m ε x = {y | StrictMono y ∧ (∀ j, y j ∈ Set.Ioo x 1) ∧
      (∀ hm : 0 < m, y ⟨0, hm⟩ ≤ x + ε) ∧
      (∀ k : ℕ, (hk : k + 1 < m) → y ⟨k + 1, hk⟩ - y ⟨k, by omega⟩ ≤ ε)} := by
  unfold chainSlice; rfl

/-- Membership characterization for `chainSlice`. -/
@[simp]
theorem mem_chainSlice_iff (m : ℕ) (ε x : ℝ) (y : Fin m → ℝ) :
    y ∈ chainSlice m ε x ↔ StrictMono y ∧ (∀ j, y j ∈ Set.Ioo x 1) ∧
      (∀ hm : 0 < m, y ⟨0, hm⟩ ≤ x + ε) ∧
      (∀ k : ℕ, (hk : k + 1 < m) → y ⟨k + 1, hk⟩ - y ⟨k, by omega⟩ ≤ ε) := by
  unfold chainSlice; rfl

/-- Real Lebesgue volume of `chainSlice m ε x`. -/
def chainVol (m : ℕ) (ε x : ℝ) : ℝ := volume.real (chainSlice m ε x)

/-- Definitional unfolding of `chainVol`. -/
theorem chainVol_def (m : ℕ) (ε x : ℝ) :
    chainVol m ε x = volume.real (chainSlice m ε x) := by unfold chainVol; rfl

private theorem measurableSet_chainSlice_prod (m : ℕ) (ε : ℝ) :
    MeasurableSet {p : ℝ × (Fin m → ℝ) | p.2 ∈ chainSlice m ε p.1} := by
  have heq : {p : ℝ × (Fin m → ℝ) | p.2 ∈ chainSlice m ε p.1} =
      (Prod.snd ⁻¹' {y : Fin m → ℝ | StrictMono y}) ∩
      (⋂ j : Fin m, {p : ℝ × (Fin m → ℝ) | p.1 < p.2 j} ∩ {p | p.2 j < 1}) ∩
      (⋂ hm : 0 < m, {p : ℝ × (Fin m → ℝ) | p.2 ⟨0, hm⟩ ≤ p.1 + ε}) ∩
      (⋂ k : ℕ, ⋂ hk : k + 1 < m,
        {p : ℝ × (Fin m → ℝ) | p.2 ⟨k + 1, hk⟩ - p.2 ⟨k, by omega⟩ ≤ ε}) := by
    ext ⟨x, y⟩; simp only [Set.mem_ofPred_eq, mem_chainSlice_iff, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_iInter, Set.mem_Ioo]
    exact ⟨fun ⟨a, b, c, d⟩ ↦ ⟨⟨⟨a, b⟩, c⟩, d⟩, fun ⟨⟨⟨a, b⟩, c⟩, d⟩ ↦ ⟨a, b, c, d⟩⟩
  rw [heq]; exact (((TauCeti.measurableSet_setOf_strictMono.preimage measurable_snd).inter
    (MeasurableSet.iInter fun j ↦ (measurableSet_lt (by fun_prop) (by fun_prop)).inter
      (measurableSet_lt (by fun_prop) measurable_const))).inter
    (MeasurableSet.iInter fun hm ↦ measurableSet_le (by fun_prop) (by fun_prop))).inter
    (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun hk ↦
      measurableSet_le (by fun_prop) measurable_const)

/-- `chainSlice m ε x` is Borel measurable. -/
theorem measurableSet_chainSlice (m : ℕ) (ε x : ℝ) : MeasurableSet (chainSlice m ε x) :=
  (measurableSet_chainSlice_prod m ε).preimage (measurable_prodMk_left (x := x))

/-- `chainVol m ε` is Borel measurable. -/
theorem measurable_chainVol (m : ℕ) (ε : ℝ) : Measurable (chainVol m ε) := by
  rw [show chainVol m ε = fun x ↦ (volume (Prod.mk x ⁻¹'
      {p : ℝ × (Fin m → ℝ) | p.2 ∈ chainSlice m ε p.1})).toReal from by
    funext x; rw [chainVol_def, Measure.real]; rfl]
  exact (measurable_measure_prodMk_left (measurableSet_chainSlice_prod m ε)).ennreal_toReal

/-- Nonnegativity of `chainVol`. -/
theorem chainVol_nonneg (m : ℕ) (ε x : ℝ) : 0 ≤ chainVol m ε x := measureReal_nonneg

private theorem volume_chainSlice_le_one {m : ℕ} {ε x : ℝ} (hx : 0 ≤ x) :
    volume (chainSlice m ε x) ≤ 1 := by
  have hsub : chainSlice m ε x ⊆ Set.univ.pi fun _ : Fin m ↦ Set.Ioo (0 : ℝ) 1 :=
    fun y hy j _ ↦
      ⟨hx.trans_lt (((mem_chainSlice_iff _ _ _ _).mp hy).2.1 j).1,
        (((mem_chainSlice_iff _ _ _ _).mp hy).2.1 j).2⟩
  refine (measure_mono hsub).trans ?_
  have hvol : (volume : Measure (Fin m → ℝ)) = Measure.pi fun _ : Fin m ↦ volume := rfl
  rw [hvol, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, one_pow]

/-- Upper bound `chainVol m ε x ≤ 1` for `0 ≤ x`. -/
theorem chainVol_le_one {m : ℕ} {ε x : ℝ} (hx : 0 ≤ x) : chainVol m ε x ≤ 1 := by
  rw [chainVol_def, Measure.real]
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (volume_chainSlice_le_one hx)

/-- Interval integrability of `chainVol m ε` on `[a, b]` whenever `0 ≤ a` and `a ≤ b`. -/
theorem intervalIntegrable_chainVol (m : ℕ) (ε : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (chainVol m ε) volume a b := by
  refine IntervalIntegrable.mono_fun (intervalIntegrable_const (c := (1 : ℝ)))
    (measurable_chainVol m ε).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  rw [Set.uIoc_of_le hab] at hx
  rw [Real.norm_of_nonneg (chainVol_nonneg m ε x), Real.norm_of_nonneg zero_le_one]
  exact chainVol_le_one (ha.trans hx.1.le)

/-- Base case: `chainVol 0 ε x = 1`. -/
@[simp]
theorem chainVol_zero (ε x : ℝ) : chainVol 0 ε x = 1 := by
  have huniv : chainSlice 0 ε x = Set.univ := by
    ext y; simp only [mem_chainSlice_iff, Set.mem_univ, iff_true]
    exact ⟨fun _ _ h ↦ Fin.elim0 (by assumption), fun j ↦ j.elim0,
      fun h ↦ False.elim (Nat.not_lt_zero 0 h), fun _ hk ↦ False.elim (Nat.not_lt_zero _ hk)⟩
  have hpi : (volume : Measure (Fin 0 → ℝ)) = Measure.pi fun _ : Fin 0 ↦ volume := rfl
  rw [chainVol_def, huniv, Measure.real, hpi, Measure.pi_univ]; simp

private theorem finCons_mem_chainSlice_iff {m : ℕ} {ε x t : ℝ} {y' : Fin m → ℝ} :
    Fin.cons t y' ∈ chainSlice (m + 1) ε x ↔
      (x < t ∧ t < 1 ∧ t ≤ x + ε) ∧ y' ∈ chainSlice m ε t := by
  simp only [mem_chainSlice_iff]
  have h1 := strictMono_finCons_Ioo_iff (m := m) (a := x) (b := 1) (x := t) (y' := y')
  have h2 := finCons_gap_iff (m := m) (ε := ε) (x := t) (y' := y')
  refine ⟨fun ⟨hsm, hIoo, h0, hgap⟩ ↦ ?_, fun ⟨⟨hxt, ht1, hte⟩, hsm', hIoo', hy0, hgap'⟩ ↦ ?_⟩
  · obtain ⟨⟨hxt, ht1⟩, hsm', hIoo'⟩ := h1.mp ⟨hsm, hIoo⟩; obtain ⟨hy0, hgap'⟩ := h2.mp hgap
    exact ⟨⟨hxt, ht1, by simpa using h0 (Nat.succ_pos m)⟩, hsm', hIoo', hy0, hgap'⟩
  · obtain ⟨hsm, hIoo⟩ := h1.mpr ⟨⟨hxt, ht1⟩, hsm', hIoo'⟩
    exact ⟨hsm, hIoo, fun _ ↦ by simpa using hte, h2.mpr ⟨hy0, hgap'⟩⟩

/-- Integral recurrence for `chainVol` (`0 ≤ ε`, `x ∈ [0, 1]`). -/
theorem chainVol_succ (m : ℕ) {ε x : ℝ} (hε : 0 ≤ ε) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    chainVol (m + 1) ε x = ∫ t in x..(min (x + ε) 1), chainVol m ε t := by
  have hle : x ≤ min (x + ε) 1 := le_min (by linarith) hx1
  have hvol : volume (chainSlice (m + 1) ε x) =
      ENNReal.ofReal (∫ t in x..(min (x + ε) 1), chainVol m ε t) := by
    refine volume_split_Ioo_ae (0 : Fin (m + 1)) (measurableSet_chainSlice (m + 1) ε x)
      (chainSlice m ε) hle ?_ ?_ (fun t ht ↦ ?_)
      (intervalIntegrable_chainVol m ε hx0 hle).1 (fun t _ ↦ chainVol_nonneg m ε t)
    · filter_upwards with t ht; ext y'
      simp only [Set.mem_ofPred_eq, insertNth_zero_eq_cons, finCons_mem_chainSlice_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _),
        ht.2.le.trans (min_le_left _ _)⟩, h⟩⟩
    · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (min (x + ε) 1))] with t hne hnot
      ext y'; simp only [Set.mem_ofPred_eq, insertNth_zero_eq_cons, finCons_mem_chainSlice_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro ⟨hxt, ht1, hte⟩ _; exact hnot ⟨hxt, lt_of_le_of_ne (le_min hte ht1.le) hne⟩
    · rw [chainVol_def, Measure.real, ENNReal.ofReal_toReal
        ((volume_chainSlice_le_one (hx0.trans_lt ht.1).le).trans_lt ENNReal.one_lt_top).ne]
  rw [chainVol_def, Measure.real, hvol,
    ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg hle fun t _ ↦ chainVol_nonneg m ε t)]

/-- Closed form for `chainVol 1`: `chainVol 1 ε x = min (x + ε) 1 - x` on `[0, 1]`. -/
theorem chainVol_one {ε x : ℝ} (hε : 0 ≤ ε) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    chainVol 1 ε x = min (x + ε) 1 - x := by rw [chainVol_succ 0 hε hx0 hx1]; simp

/-- Formula for `chainVol 2` on `[0, 1 - 2 * ε]`. -/
theorem chainVol_two_of_le_one_sub_two_mul {ε x : ℝ} (hε : 0 ≤ ε) (hx0 : 0 ≤ x)
    (hx : x ≤ 1 - 2 * ε) : chainVol 2 ε x = ε ^ 2 := by
  rw [chainVol_succ 1 hε hx0 (by linarith), min_eq_left (by linarith),
    intervalIntegral.integral_congr (g := fun _ ↦ ε) fun t ht ↦ by
      rw [Set.uIcc_of_le (by linarith)] at ht
      rw [chainVol_one hε (hx0.trans ht.1) (by linarith [ht.2]),
        min_eq_left (by linarith [ht.2])]
      ring,
    intervalIntegral.integral_const, smul_eq_mul]; ring

/-- Formula for `chainVol 2` on `[max 0 (1 - 2 * ε), 1 - ε]`. -/
theorem chainVol_two_of_mid {ε x : ℝ} (hε : 0 ≤ ε) (hx0 : 0 ≤ x)
    (hx1 : 1 - 2 * ε ≤ x) (hx2 : x ≤ 1 - ε) :
    chainVol 2 ε x = ε * (1 - ε - x) + (ε ^ 2 - (1 - ε - x) ^ 2) / 2 := by
  have hI1 : ∫ t in x..(1 - ε), chainVol 1 ε t = ε * (1 - ε - x) := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ ε) fun t ht ↦ by
        rw [Set.uIcc_of_le hx2] at ht
        rw [chainVol_one hε (hx0.trans ht.1) (by linarith [ht.2]),
          min_eq_left (by linarith [ht.2])]
        ring,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hI2 : ∫ t in (1 - ε)..(x + ε), chainVol 1 ε t = (ε ^ 2 - (1 - ε - x) ^ 2) / 2 := by
    rw [intervalIntegral.integral_congr (g := fun t ↦ 1 - t) fun t ht ↦ by
        rw [Set.uIcc_of_le (by linarith)] at ht
        rw [chainVol_one hε (by linarith [ht.1]) (by linarith [ht.2]),
          min_eq_right (by linarith [ht.1])],
      intervalIntegral_sub_left_linear]
    ring
  rw [chainVol_succ 1 hε hx0 (by linarith), min_eq_left (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_chainVol 1 ε hx0 hx2)
      (intervalIntegrable_chainVol 1 ε (by linarith) (by linarith)), hI1, hI2]

/-- Formula for `chainVol 2` on `[1 - ε, 1]`. -/
theorem chainVol_two_of_one_sub_le {ε x : ℝ} (hε : 0 ≤ ε) (hx1 : 1 - ε ≤ x) (hx2 : x ≤ 1)
    (hε1 : ε ≤ 1) : chainVol 2 ε x = (1 - x) ^ 2 / 2 := by
  have hx0 : 0 ≤ x := by linarith
  rw [chainVol_succ 1 hε hx0 hx2, min_eq_right (by linarith),
    intervalIntegral.integral_congr (g := fun t ↦ 1 - t) fun t ht ↦ by
      rw [Set.uIcc_of_le hx2] at ht
      rw [chainVol_one hε (hx0.trans ht.1) ht.2, min_eq_right (by linarith [ht.1])],
    intervalIntegral_sub_left_linear]; ring

/-- Closed-form integral of the middle branch polynomial of `chainVol 2` on `a..b`. -/
theorem intervalIntegral_chainVol_two_mid (a b ε : ℝ) :
    ∫ x in a..b, (ε * (1 - ε - x) + (ε ^ 2 - (1 - ε - x) ^ 2) / 2) =
      ε * ((1 - ε - a) ^ 2 - (1 - ε - b) ^ 2) / 2 + ε ^ 2 * (b - a) / 2 -
        ((1 - ε - a) ^ 3 - (1 - ε - b) ^ 3) / 6 := by
  have h1 : ∫ x in a..b, ε * (1 - ε - x) = ε * (((1 - ε - a) ^ 2 - (1 - ε - b) ^ 2) / 2) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral_sub_left_linear]
  have h2 : ∫ x in a..b, (ε ^ 2 - (1 - ε - x) ^ 2) / 2 =
      ε ^ 2 * (b - a) / 2 - ((1 - ε - a) ^ 3 - (1 - ε - b) ^ 3) / 6 := by
    simp_rw [sub_div]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) a b), intervalIntegral.integral_const,
      smul_eq_mul, intervalIntegral.integral_div, intervalIntegral_sub_left_pow]; norm_num; ring
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) a b)
    (Continuous.intervalIntegrable (by fun_prop) a b), h1, h2]; ring

/-- Consensus probability for `1 ≤ m + 1 ≤ 4` i.i.d. `uniformMeasure 0 1` opinions in `ℝ`
expressed via `∫ x in 0..1, chainVol m ε x`. -/
theorem probReal_consensus_eq_integral_chainVol {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (hm : m ≤ 3) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {X₀ : Fin (m + 1) → Ω → ℝ} (h_indep : iIndepFun X₀ P)
    (h_law : ∀ i, HasLaw (X₀ i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    P.real (consensusEvent ε X₀) =
      ((m + 1).factorial : ℝ) * ∫ x in (0 : ℝ)..1, chainVol m ε x := by
  let Y : Ω → Fin (m + 1) → ℝ := fun ω i ↦ TauCeti.orderStatistic i (fun j ↦ X₀ j ω)
  let Agap : Set (Fin (m + 1) → ℝ) :=
    {y | ∀ k : ℕ, (hk : k + 1 < m + 1) → y ⟨k + 1, hk⟩ - y ⟨k, by omega⟩ ≤ ε}
  have hAgap_meas : MeasurableSet Agap := by
    rw [show Agap = ⋂ k : ℕ, ⋂ hk : k + 1 < m + 1,
      {y : Fin (m + 1) → ℝ | y ⟨k + 1, hk⟩ - y ⟨k, by omega⟩ ≤ ε} from by ext y; simp [Agap]]
    exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun hk ↦
      measurableSet_le (by fun_prop) measurable_const
  have hpre : consensusEvent ε X₀ = Y ⁻¹' Agap := by
    ext ω; simp only [mem_consensusEvent_iff, Set.mem_preimage]
    rw [isConsensus_iff_connected_of_le_four_oneDim (Nat.succ_pos m) (by omega) hε.1.le]
    have hsort : Y ω = (fun j ↦ X₀ j ω) ∘ Tuple.sort (fun j ↦ X₀ j ω) := by
      funext i; exact TauCeti.orderStatistic_def i _
    rw [← connected_hkGraph_comp_perm ε (fun j ↦ X₀ j ω) (Tuple.sort (fun j ↦ X₀ j ω)), ← hsort,
      connected_hkGraph_iff_succ_le_eps_of_monotone (by rw [hsort]; exact Tuple.monotone_sort _)]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨Nat.succ_pos m, h⟩⟩
  rw [probReal_orderStatistic_eq h_indep h_law hAgap_meas hpre]
  have hcons : ∀ (x : ℝ) (y' : Fin m → ℝ),
      Fin.cons x y' ∈ Agap ∩ orderedCube (m + 1) ↔ x ∈ Set.Ioo (0 : ℝ) 1 ∧ y' ∈ chainSlice m ε x :=
    fun x y' ↦ by simp only [Set.mem_inter_iff, Agap, Set.mem_ofPred_eq, mem_orderedCube_iff,
      mem_chainSlice_iff, strictMono_finCons_Ioo_iff, finCons_gap_iff]; tauto
  have hvol := volume_inter_orderedCube_split_zero hAgap_meas (chainSlice m ε) hcons
    (fun x hx ↦ by rw [chainVol_def, Measure.real, ENNReal.ofReal_toReal
      ((volume_chainSlice_le_one hx.1.le).trans_lt ENNReal.one_lt_top).ne])
    (intervalIntegrable_chainVol m ε le_rfl zero_le_one).1 (fun x _ ↦ chainVol_nonneg m ε x)
  rw [Measure.real, hvol, ENNReal.toReal_ofReal
    (intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ chainVol_nonneg m ε x)]

end IntegrationAndSimplexHelpers

section OneDimUniformReal

/-- Corollary `pCo2` (`n = 2`, `uniformMeasure 0 1`): `P(C) = ε * (2 - ε)`. -/
theorem probReal_consensus_uniform_fin_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {X₀ : Fin 2 → Ω → ℝ} (h_indep : iIndepFun X₀ P)
    (h_law : ∀ i, HasLaw (X₀ i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    P.real (consensusEvent ε X₀) = ε * (2 - ε) := by
  have hI1 : ∫ x in (0 : ℝ)..(1 - ε), chainVol 1 ε x = ε * (1 - ε) := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ ε) fun x hx ↦ by
        rw [Set.uIcc_of_le (sub_nonneg.mpr hε.2.le)] at hx
        rw [chainVol_one hε.1.le hx.1 (by linarith [hx.2, hε.1]),
          min_eq_left (by linarith [hx.2])]
        ring,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hI2 : ∫ x in (1 - ε)..1, chainVol 1 ε x = ε ^ 2 / 2 := by
    rw [intervalIntegral.integral_congr (g := fun x ↦ 1 - x) fun x hx ↦ by
        rw [Set.uIcc_of_le (by linarith [hε.1])] at hx
        rw [chainVol_one hε.1.le (by linarith [hx.1, hε.2]) hx.2,
          min_eq_right (by linarith [hx.1])],
      intervalIntegral_sub_left_linear]
    ring
  rw [probReal_consensus_eq_integral_chainVol (m := 1) (by omega) hε h_indep h_law,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_chainVol 1 ε le_rfl (sub_nonneg.mpr hε.2.le))
      (intervalIntegrable_chainVol 1 ε (sub_nonneg.mpr hε.2.le) (by linarith [hε.1])),
    hI1, hI2]
  norm_num [Nat.factorial]; ring

/-- Corollary `pCo2` (`n = 3`, `ε < 1 / 2`, `uniformMeasure 0 1`): `P(C) = 6 * ε ^ 2 * (1 - ε)`. -/
theorem probReal_consensus_uniform_fin_three_lt_half {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2) {X₀ : Fin 3 → Ω → ℝ}
    (h_indep : iIndepFun X₀ P)
    (h_law : ∀ i, HasLaw (X₀ i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    P.real (consensusEvent ε X₀) = 6 * ε ^ 2 * (1 - ε) := by
  have hε : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε0, by linarith⟩
  have h01 : 0 ≤ 1 - 2 * ε := by linarith
  have h12 : 1 - 2 * ε ≤ 1 - ε := by linarith
  have hA := intervalIntegrable_chainVol 2 ε le_rfl h01
  have hB := intervalIntegrable_chainVol 2 ε h01 h12
  have hI1 : ∫ x in (0 : ℝ)..(1 - 2 * ε), chainVol 2 ε x = ε ^ 2 * (1 - 2 * ε) := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ ε ^ 2) fun x hx ↦ by
        rw [Set.uIcc_of_le h01] at hx
        exact chainVol_two_of_le_one_sub_two_mul hε0.le hx.1 hx.2,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hI2 : ∫ x in (1 - 2 * ε)..(1 - ε), chainVol 2 ε x =
      ε * (ε ^ 2 - 0 ^ 2) / 2 + ε ^ 2 * ((1 - ε) - (1 - 2 * ε)) / 2 -
        (ε ^ 3 - 0 ^ 3) / 6 := by
    rw [intervalIntegral.integral_congr
        (g := fun x ↦ ε * (1 - ε - x) + (ε ^ 2 - (1 - ε - x) ^ 2) / 2) fun x hx ↦ by
          rw [Set.uIcc_of_le h12] at hx
          exact chainVol_two_of_mid hε0.le (h01.trans hx.1) hx.1 hx.2,
      intervalIntegral_chainVol_two_mid]
    ring_nf
  have hI3 : ∫ x in (1 - ε)..1, chainVol 2 ε x = ε ^ 3 / 6 := by
    rw [intervalIntegral.integral_congr (g := fun x ↦ (1 - x) ^ 2 / 2) fun x hx ↦ by
        rw [Set.uIcc_of_le (by linarith : 1 - ε ≤ 1)] at hx
        exact chainVol_two_of_one_sub_le hε0.le hx.1 hx.2 hε.2.le,
      intervalIntegral.integral_div, intervalIntegral_sub_left_pow]
    norm_num; ring
  rw [probReal_consensus_eq_integral_chainVol (m := 2) (by omega) hε h_indep h_law,
    ← intervalIntegral.integral_add_adjacent_intervals (hA.trans hB)
      (intervalIntegrable_chainVol 2 ε (by linarith) (by linarith)),
    ← intervalIntegral.integral_add_adjacent_intervals hA hB, hI1, hI2, hI3]
  norm_num [Nat.factorial]; ring

/-- Corollary `pCo2` (`n = 3`, `1 / 2 ≤ ε`, `uniformMeasure 0 1`):
`P(C) = 1 - 2 * (1 - ε) ^ 3`. -/
theorem probReal_consensus_uniform_fin_three_ge_half {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ε : ℝ} (hε_half : 1 / 2 ≤ ε) (hε1 : ε < 1) {X₀ : Fin 3 → Ω → ℝ}
    (h_indep : iIndepFun X₀ P)
    (h_law : ∀ i, HasLaw (X₀ i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    P.real (consensusEvent ε X₀) = 1 - 2 * (1 - ε) ^ 3 := by
  have hε0 : 0 < ε := by linarith
  have h01 : 0 ≤ 1 - ε := by linarith
  have hI1 : ∫ x in (0 : ℝ)..(1 - ε), chainVol 2 ε x =
      ε * (1 - ε) ^ 2 / 2 + ε ^ 2 * (1 - ε) / 2 - (1 - ε) ^ 3 / 6 := by
    rw [intervalIntegral.integral_congr
        (g := fun x ↦ ε * (1 - ε - x) + (ε ^ 2 - (1 - ε - x) ^ 2) / 2) fun x hx ↦ by
          rw [Set.uIcc_of_le h01] at hx
          exact chainVol_two_of_mid hε0.le hx.1 (by linarith [hx.1]) hx.2,
      intervalIntegral_chainVol_two_mid]
    ring
  have hI2 : ∫ x in (1 - ε)..1, chainVol 2 ε x = ε ^ 3 / 6 := by
    rw [intervalIntegral.integral_congr (g := fun x ↦ (1 - x) ^ 2 / 2) fun x hx ↦ by
        rw [Set.uIcc_of_le (by linarith : 1 - ε ≤ 1)] at hx
        exact chainVol_two_of_one_sub_le hε0.le hx.1 hx.2 hε1.le,
      intervalIntegral.integral_div, intervalIntegral_sub_left_pow]
    norm_num; ring
  rw [probReal_consensus_eq_integral_chainVol (m := 2) (by omega) ⟨hε0, hε1⟩ h_indep h_law,
    ← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_chainVol 2 ε le_rfl h01)
      (intervalIntegrable_chainVol 2 ε h01 (by linarith)), hI1, hI2]
  norm_num [Nat.factorial]; ring

/-- Corollary `pCo2` (`n = 3`, piecewise form, `uniformMeasure 0 1`). -/
theorem probReal_consensus_uniform_fin_three {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {X₀ : Fin 3 → Ω → ℝ} (h_indep : iIndepFun X₀ P)
    (h_law : ∀ i, HasLaw (X₀ i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    P.real (consensusEvent ε X₀) =
      if ε < 1 / 2 then 6 * ε ^ 2 * (1 - ε) else 1 - 2 * (1 - ε) ^ 3 := by
  split_ifs with h
  · exact probReal_consensus_uniform_fin_three_lt_half hε.1 h h_indep h_law
  · exact probReal_consensus_uniform_fin_three_ge_half (not_lt.mp h) hε.2 h_indep h_law

private theorem volume_ordered_last_le (m : ℕ) {x0 u : ℝ} (hx0 : x0 ≤ u) (hu1 : u ≤ 1) :
    volume {y' : Fin (m + 1) → ℝ |
        StrictMono y' ∧ (∀ i, y' i ∈ Set.Ioo x0 1) ∧ y' (Fin.last m) ≤ u} =
      ENNReal.ofReal ((u - x0) ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
  let S : Set (Fin (m + 1) → ℝ) :=
    {y' | StrictMono y' ∧ (∀ i, y' i ∈ Set.Ioo x0 1) ∧ y' (Fin.last m) ≤ u}
  have hsm : MeasurableSet S := by
    rw [show S = {y' : Fin (m + 1) → ℝ | StrictMono y'} ∩
      (⋂ i : Fin (m + 1), {y' | x0 < y' i} ∩ {y' | y' i < 1}) ∩
      {y' | y' (Fin.last m) ≤ u} from by ext y'; simp [S, Set.mem_Ioo]; tauto]
    exact (TauCeti.measurableSet_setOf_strictMono.inter (MeasurableSet.iInter fun i ↦
      (measurableSet_lt measurable_const (measurable_pi_apply i)).inter
        (measurableSet_lt (measurable_pi_apply i) measurable_const))).inter
      (measurableSet_le (measurable_pi_apply (Fin.last m)) measurable_const)
  have hcast : ∀ (xn : ℝ) (z : Fin m → ℝ) (a : Fin m),
      ((Fin.last m).insertNth xn z : Fin (m + 1) → ℝ) a.castSucc = z a := fun xn z a ↦ by
    rw [← congrFun Fin.succAbove_last a]
    exact (Fin.last m).insertNth_apply_succAbove (α := fun _ ↦ ℝ) xn z a
  have hins : ∀ (xn : ℝ) (z : Fin m → ℝ), (Fin.last m).insertNth xn z ∈ S ↔
      (x0 < xn ∧ xn < 1 ∧ xn ≤ u) ∧ (StrictMono z ∧ ∀ j, z j ∈ Set.Ioo x0 xn) := by
    intro xn z; simp only [S, Set.mem_ofPred_eq, Set.mem_Ioo]; constructor
    · rintro ⟨hsm', hIoo', hgap'⟩
      have hL := hIoo' (Fin.last m); rw [Fin.insertNth_apply_same] at hL hgap'
      refine ⟨⟨hL.1, hL.2, hgap'⟩, fun i j hij ↦ by
        simpa [hcast] using hsm' (Fin.castSucc_lt_castSucc_iff.mpr hij), fun j ↦ ?_⟩
      have h1 := (hIoo' j.castSucc).1; have h2 := hsm' (Fin.castSucc_lt_last j)
      rw [hcast] at h1 h2; rw [Fin.insertNth_apply_same] at h2; exact ⟨h1, h2⟩
    · rintro ⟨⟨hxnx0, hxn1, hgap⟩, hz_sm, hz_Ioo⟩
      refine ⟨fun a b hab ↦ ?_, fun i ↦ ?_, by simpa using hgap⟩
      · rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl
        · rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
          · simpa [hcast] using hz_sm (Fin.castSucc_lt_castSucc_iff.mp hab)
          · rw [hcast, Fin.insertNth_apply_same]; exact (hz_Ioo a').2
        · exact absurd hab (not_lt_of_ge (Fin.le_last b))
      · rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
        · rw [hcast]; exact ⟨(hz_Ioo j).1, (hz_Ioo j).2.trans hxn1⟩
        · rw [Fin.insertNth_apply_same]; exact ⟨hxnx0, hxn1⟩
  let g : ℝ → ℝ := fun xn ↦ (xn - x0) ^ m / (m.factorial : ℝ)
  rw [volume_split_Ioo_ae (Fin.last m) hsm
    (fun xn ↦ {z : Fin m → ℝ | StrictMono z ∧ ∀ j, z j ∈ Set.Ioo x0 xn}) (g := g) hx0
    ?_ ?_ (fun xn hxn ↦ ?_) (Continuous.intervalIntegrable (by fun_prop) x0 u).1
    (fun xn hxn ↦ div_nonneg (pow_nonneg (sub_nonneg.mpr hxn.1.le) m) (Nat.cast_nonneg _))]
  · congr 1; have hpow := intervalIntegral_add_right_pow x0 u (-x0) m
    simp_rw [← sub_eq_add_neg, sub_self, zero_pow (Nat.succ_ne_zero m), sub_zero] at hpow
    dsimp [g]; rw [intervalIntegral.integral_div, hpow, div_div, Nat.factorial_succ, Nat.cast_mul]
    push_cast; ring
  · filter_upwards with xn hxn; ext z; rw [Set.mem_ofPred_eq, hins xn z]
    exact and_iff_right ⟨hxn.1, hxn.2.trans_le hu1, hxn.2.le⟩
  · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton u)] with xn hne hnot
    ext z; simp only [Set.mem_ofPred_eq, hins, Set.mem_empty_iff_false, iff_false]
    exact fun ⟨⟨h1, _, h3⟩, _⟩ ↦ hnot ⟨h1, lt_of_le_of_ne h3 hne⟩
  · rw [volume_strictMono_mem_Ioo m hxn.1.le, ← ENNReal.ofReal_natCast m.factorial,
      ← ENNReal.ofReal_pow (sub_nonneg.mpr hxn.1.le),
      ← ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos m))]

/-- Corollary `pCo2` (general `1 ≤ n`, `uniformMeasure 0 1`): exact probability of initial
`ε`-triviality, `P(G(0) is ε-trivial) = ε ^ (n - 1) * (n - (n - 1) * ε)`. -/
theorem probReal_isEpsTrivial_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {X₀ : Fin n → Ω → ℝ}
    (h_indep : iIndepFun X₀ P)
    (h_law : ∀ i, HasLaw (X₀ i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    P.real {ω | IsEpsTrivial ε (fun i ↦ X₀ i ω)} =
      ε ^ (n - 1) * ((n : ℝ) - ((n : ℝ) - 1) * ε) := by
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw (h_law ⟨0, hn⟩)
  rcases Nat.lt_or_eq_of_le hn with hn2 | rfl
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    let E : Set (Fin (m + 2) → ℝ) := {y | y ⟨m + 1, by omega⟩ - y ⟨0, by omega⟩ ≤ ε}
    have hE_meas : MeasurableSet E := measurableSet_le (by fun_prop) measurable_const
    have hpre : {ω | IsEpsTrivial ε (fun i ↦ X₀ i ω)} =
        (fun ω i ↦ TauCeti.orderStatistic i (fun j ↦ X₀ j ω)) ⁻¹' E := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, E]
      exact isEpsTrivial_iff_orderStatistic hn
    rw [probReal_orderStatistic_eq h_indep h_law hE_meas hpre]
    let slice : ℝ → Set (Fin (m + 1) → ℝ) := fun x0 ↦
      {y' | StrictMono y' ∧ (∀ i, y' i ∈ Set.Ioo x0 1) ∧ y' (Fin.last m) ≤ x0 + ε}
    let g : ℝ → ℝ := fun x0 ↦ (min (x0 + ε) 1 - x0) ^ (m + 1) / ((m + 1).factorial : ℝ)
    have hcons : ∀ (x0 : ℝ) (y' : Fin (m + 1) → ℝ),
        Fin.cons x0 y' ∈ E ∩ orderedCube (m + 2) ↔ x0 ∈ Set.Ioo (0 : ℝ) 1 ∧ y' ∈ slice x0 := by
      intro x0 y'; simp only [Set.mem_inter_iff, E, Set.mem_ofPred_eq, mem_orderedCube_iff, slice]
      have h1 := strictMono_finCons_Ioo_iff (m := m + 1) (a := (0 : ℝ)) (b := 1)
        (x := x0) (y' := y')
      rw [show (⟨m + 1, by omega⟩ : Fin (m + 2)) = Fin.succ (Fin.last m) from rfl,
        show (⟨0, by omega⟩ : Fin (m + 2)) = 0 from rfl, Fin.cons_succ, Fin.cons_zero]
      exact ⟨fun ⟨hgap, hsm, hIoo⟩ ↦ let ⟨hx0, hsm', hIoo'⟩ := h1.mp ⟨hsm, hIoo⟩
        ⟨hx0, hsm', hIoo', by linarith⟩,
        fun ⟨hx0, hsm', hIoo', hgap⟩ ↦ let ⟨hsm, hIoo⟩ := h1.mpr ⟨hx0, hsm', hIoo'⟩
        ⟨by linarith, hsm, hIoo⟩⟩
    have hvol := volume_inter_orderedCube_split_zero hE_meas slice hcons
      (fun x0 hx0 ↦ by
        rw [show slice x0 = {y' : Fin (m + 1) → ℝ | StrictMono y' ∧
          (∀ i, y' i ∈ Set.Ioo x0 1) ∧ y' (Fin.last m) ≤ min (x0 + ε) 1} from by
            ext y'; simp only [slice, Set.mem_ofPred_eq, le_min_iff]
            exact ⟨fun ⟨a, b, c⟩ ↦ ⟨a, b, c, (b (Fin.last m)).2.le⟩, fun ⟨a, b, c, _⟩ ↦ ⟨a, b, c⟩⟩]
        exact volume_ordered_last_le m (le_min (by linarith [hε.1]) hx0.2.le) (min_le_right _ _))
      (Continuous.intervalIntegrable (by fun_prop) 0 1).1 (fun x0 hx0 ↦ div_nonneg (pow_nonneg
        (sub_nonneg.mpr (le_min (by linarith [hε.1]) hx0.2)) _) (Nat.cast_nonneg _))
    have hI1 : ∫ x0 in (0 : ℝ)..(1 - ε), g x0 =
        (1 - ε) * (ε ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ ε ^ (m + 1) / ((m + 1).factorial : ℝ))
        fun x0 hx0 ↦ by rw [Set.uIcc_of_le (sub_nonneg.mpr hε.2.le)] at hx0; dsimp [g]
                        rw [min_eq_left (by linarith [hx0.2])]; ring_nf,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have hI2 : ∫ x0 in (1 - ε)..1, g x0 =
        ε ^ (m + 2) / ((m + 2 : ℝ) * ((m + 1).factorial : ℝ)) := by
      rw [intervalIntegral.integral_congr
          (g := fun x0 ↦ (1 - x0) ^ (m + 1) / ((m + 1).factorial : ℝ))
          fun x0 hx0 ↦ by rw [Set.uIcc_of_le (by linarith [hε.1] : 1 - ε ≤ 1)] at hx0
                          dsimp [g]; rw [min_eq_right (by linarith [hx0.1])],
        intervalIntegral.integral_div, intervalIntegral_sub_left_pow,
        show (1 : ℝ) - (1 - ε) = ε from by ring, sub_self, zero_pow (Nat.succ_ne_zero _),
        sub_zero, div_div]; push_cast; ring
    have hfac_ne : ((m + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_pos (m + 1)).ne'
    have hm2_ne : (m : ℝ) + 2 ≠ 0 := by positivity
    rw [Measure.real, hvol, ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg zero_le_one
        fun x0 hx0 ↦ div_nonneg (pow_nonneg (sub_nonneg.mpr
          (le_min (by linarith [hε.1]) hx0.2)) _) (Nat.cast_nonneg _)),
      ← intervalIntegral.integral_add_adjacent_intervals
        ((by fun_prop : Continuous g).intervalIntegrable 0 (1 - ε))
        ((by fun_prop : Continuous g).intervalIntegrable (1 - ε) 1), hI1, hI2,
      show ((m + 2).factorial : ℝ) = ((m : ℝ) + 2) * ((m + 1).factorial : ℝ) from by
        rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring, show m + 2 - 1 = m + 1 by omega]
    push_cast; field_simp; ring
  · rw [show {ω | IsEpsTrivial ε (fun i ↦ X₀ i ω)} = Set.univ from by
      ext ω; simp only [Set.mem_ofPred_eq, isEpsTrivial_iff, Set.mem_univ, iff_true]
      intro i j; rw [Fin.eq_zero i, Fin.eq_zero j, dist_self]; exact hε.1.le,
      Measure.real, measure_univ, ENNReal.toReal_one]; simp

/-- Corollary `pCo2` (general `1 ≤ n`, `uniformMeasure 0 1`): exact probability of ball
confinement `∀ i, x_i(0) ∈ B(x_0(0), ε / 2)`. -/
theorem probReal_ball_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {X₀ : Fin n → Ω → ℝ}
    (h_indep : iIndepFun X₀ P)
    (h_law : ∀ i, HasLaw (X₀ i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    P.real {ω | ∀ i : Fin n, X₀ i ω ∈ Metric.ball (X₀ ⟨0, hn⟩ ω) (ε / 2)} =
      (2 / (n : ℝ)) * ε ^ n * (1 - (1 / 2 : ℝ) ^ n) + ε ^ (n - 1) * (1 - ε) := by
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw (h_law ⟨0, hn⟩)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let μ := TauCeti.Probability.uniformMeasure (0 : ℝ) 1
  let S : Set (Fin (m + 1) → ℝ) := {x | ∀ i, x i ∈ Metric.ball (x 0) (ε / 2)}
  have hS_meas : MeasurableSet S := by
    rw [show S = ⋂ i : Fin (m + 1), {x : Fin (m + 1) → ℝ | dist (x i) (x 0) < ε / 2} from by
      ext x; simp [S, Metric.mem_ball]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt (by fun_prop) measurable_const
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
  let T : Set (ℝ × (Fin m → ℝ)) := {p | ∀ j : Fin m, p.2 j ∈ Metric.ball p.1 (ε / 2)}
  have hT_meas : MeasurableSet T := by
    rw [show T = ⋂ j : Fin m, {p : ℝ × (Fin m → ℝ) | dist (p.2 j) p.1 < ε / 2} from by
      ext p; simp [T, Metric.mem_ball]]
    exact MeasurableSet.iInter fun j ↦ measurableSet_lt (by fun_prop) measurable_const
  have hpre : S = e ⁻¹' T := by
    ext x; simp only [S, T, Set.mem_preimage, Set.mem_ofPred_eq]; rw [Fin.forall_fin_succ]
    simp only [e, MeasurableEquiv.piFinSuccAbove_apply, Metric.mem_ball_self (half_pos hε.1),
      true_and]; rfl
  let g : ℝ → ℝ := fun x1 ↦ (min 1 (x1 + ε / 2) - max 0 (x1 - ε / 2)) ^ m
  have hg_nn : ∀ x1 ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g x1 := fun x1 hx1 ↦ pow_nonneg
    (sub_nonneg.mpr (max_le (le_min zero_le_one (by linarith [hx1.1, hε.1]))
      (le_min (by linarith [hx1.2, hε.1]) (by linarith [hε.1])))) m
  have hmeas : P {ω | ∀ i : Fin (m + 1), X₀ i ω ∈ Metric.ball (X₀ ⟨0, hn⟩ ω) (ε / 2)} =
      ENNReal.ofReal (∫ x1 in (0 : ℝ)..1, g x1) := calc
    P {ω | ∀ i : Fin (m + 1), X₀ i ω ∈ Metric.ball (X₀ ⟨0, hn⟩ ω) (ε / 2)}
      = (Measure.pi fun _ : Fin (m + 1) ↦ μ) S :=
        (h_indep.hasLaw_pi h_law).measure_eq hS_meas
    _ = (μ.prod (Measure.pi fun _ : Fin m ↦ μ)) T := by
        rw [hpre, (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) 0).measure_preimage
          hT_meas.nullMeasurableSet]
    _ = ∫⁻ x1, (μ (Metric.ball x1 (ε / 2))) ^ m ∂μ := by
        rw [Measure.prod_apply hT_meas]; refine lintegral_congr fun x1 ↦ ?_
        rw [show Prod.mk x1 ⁻¹' T = Set.univ.pi (fun _ : Fin m ↦ Metric.ball x1 (ε / 2)) from by
          ext y; simp [T], Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = ∫⁻ x1 in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (g x1) := by
        rw [show μ = volume.restrict (Set.Ioc (0 : ℝ) 1) from by
          dsimp [μ]; rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one,
            inv_one, one_smul]]
        refine setLIntegral_congr_fun measurableSet_Ioc fun x1 hx1 ↦ ?_
        rw [← restrict_Ioo_eq_restrict_Ioc, Measure.restrict_apply' measurableSet_Ioo,
          Real.ball_eq_Ioo, Set.Ioo_inter_Ioo, Real.volume_Ioo]
        have hnn : 0 ≤ min 1 (x1 + ε / 2) - max 0 (x1 - ε / 2) := sub_nonneg.mpr
          (max_le (le_min zero_le_one (by linarith [hx1.1, hε.1]))
            (le_min (by linarith [hx1.2, hε.1]) (by linarith [hε.1])))
        change (ENNReal.ofReal ((x1 + ε / 2) ⊓ 1 - (x1 - ε / 2) ⊔ 0)) ^ m = _
        rw [show ENNReal.ofReal ((x1 + ε / 2) ⊓ 1 - (x1 - ε / 2) ⊔ 0) =
          ENNReal.ofReal (min 1 (x1 + ε / 2) - max 0 (x1 - ε / 2)) from by
            simp [max_comm, min_comm], ← ENNReal.ofReal_pow hnn]
    _ = ENNReal.ofReal (∫ x1 in (0 : ℝ)..1, g x1) := by
        rw [intervalIntegral.integral_of_le zero_le_one, ofReal_integral_eq_lintegral_ofReal
          (Continuous.intervalIntegrable (by fun_prop) 0 1).1
          (ae_restrict_of_forall_mem measurableSet_Ioc fun x1 hx1 ↦ hg_nn x1 ⟨hx1.1.le, hx1.2⟩)]
  have hI1 : ∫ x1 in (0 : ℝ)..(ε / 2), g x1 =
      (ε ^ (m + 1) - (ε / 2) ^ (m + 1)) / ((m : ℝ) + 1) := by
    rw [intervalIntegral.integral_congr (g := fun x1 ↦ (x1 + ε / 2) ^ m) fun x1 hx1 ↦ by
        rw [Set.uIcc_of_le (by linarith [hε.1])] at hx1; dsimp [g]
        rw [min_eq_right (by linarith [hx1.2, hε.2]), max_eq_left (by linarith [hx1.2])]; ring_nf,
      intervalIntegral_add_right_pow]; ring_nf
  have hI2 : ∫ x1 in (ε / 2)..(1 - ε / 2), g x1 = ε ^ m * (1 - ε) := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ ε ^ m) fun x1 hx1 ↦ by
        rw [Set.uIcc_of_le (by linarith [hε.2])] at hx1; dsimp [g]
        rw [min_eq_right (by linarith [hx1.2]), max_eq_right (by linarith [hx1.1])]; ring_nf,
      intervalIntegral.integral_const, smul_eq_mul]; ring
  have hI3 : ∫ x1 in (1 - ε / 2)..1, g x1 =
      (ε ^ (m + 1) - (ε / 2) ^ (m + 1)) / ((m : ℝ) + 1) := by
    rw [intervalIntegral.integral_congr (g := fun x1 ↦ (1 + ε / 2 - x1) ^ m) fun x1 hx1 ↦ by
        rw [Set.uIcc_of_le (by linarith [hε.1])] at hx1; dsimp [g]
        rw [min_eq_left (by linarith [hx1.1]), max_eq_right (by linarith [hx1.1, hε.2])]; ring_nf,
      intervalIntegral_sub_left_pow]; ring_nf
  rw [Measure.real, hmeas,
    ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg zero_le_one hg_nn),
    ← intervalIntegral.integral_add_adjacent_intervals
      (((by fun_prop : Continuous g).intervalIntegrable 0 (ε / 2)).trans
        ((by fun_prop : Continuous g).intervalIntegrable (ε / 2) (1 - ε / 2)))
      ((by fun_prop : Continuous g).intervalIntegrable (1 - ε / 2) 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      ((by fun_prop : Continuous g).intervalIntegrable 0 (ε / 2))
      ((by fun_prop : Continuous g).intervalIntegrable (ε / 2) (1 - ε / 2)),
    hI1, hI2, hI3, show (ε / 2) ^ (m + 1) = ε ^ (m + 1) * (1 / 2 : ℝ) ^ (m + 1) from by
      rw [div_eq_mul_inv, one_div, mul_pow], show m + 1 - 1 = m by omega]
  push_cast; field_simp; ring

/-- Corollary `pCo2` (general `1 ≤ n`, `uniformMeasure 0 1`):
`ε ^ (n - 1) * (n - (n - 1) * ε) ≤ P(C)`. -/
theorem probReal_consensus_uniform_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {X₀ : Fin n → Ω → ℝ}
    (h_indep : iIndepFun X₀ P)
    (h_law : ∀ i, HasLaw (X₀ i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    ε ^ (n - 1) * ((n : ℝ) - ((n : ℝ) - 1) * ε) ≤ P.real (consensusEvent ε X₀) := by
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw (h_law ⟨0, hn⟩)
  rw [← probReal_isEpsTrivial_uniform hn hε h_indep h_law]
  exact measureReal_mono (fun ω hω ↦ (mem_consensusEvent_iff ε X₀ ω).mpr
    (isConsensus_of_isEpsTrivial hε.1.le hω)) (measure_ne_top P _)

end OneDimUniformReal

section EuclideanOneBridge

private def coordZero (v : EuclideanSpace ℝ (Fin 1)) : ℝ := v 0

private theorem measurable_coordZero : Measurable coordZero :=
  (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable

private theorem dist_coordZero (u v : EuclideanSpace ℝ (Fin 1)) :
    dist (coordZero u) (coordZero v) = dist u v := by
  rw [Real.dist_eq, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
  change |u 0 - v 0| = √(‖(u - v) 0‖ ^ 2)
  rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private theorem hkStep_coordZero {n : ℕ} (ε : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin 1))
    (i : Fin n) : hkStep ε (fun j ↦ coordZero (x j)) i = coordZero (hkStep ε x i) := by
  have hnb : hkNeighbors ε (fun j ↦ coordZero (x j)) i = hkNeighbors ε x i := by
    ext j; simp [mem_hkNeighbors_iff, dist_coordZero]
  rw [hkStep_apply, hkStep_apply, hnb]; simp only [coordZero, smul_eq_mul, PiLp.smul_apply]; congr 1
  induction (hkNeighbors ε x i) using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]

private theorem hkTrajectory_coordZero {n : ℕ} (ε : ℝ) (x₀ : Fin n → EuclideanSpace ℝ (Fin 1))
    (t : ℕ) (i : Fin n) :
    hkTrajectory ε (fun j ↦ coordZero (x₀ j)) t i = coordZero (hkTrajectory ε x₀ t i) := by
  induction t generalizing i with
  | zero => rw [hkTrajectory_zero, hkTrajectory_zero]
  | succ t ih => rw [hkTrajectory_succ, hkTrajectory_succ, show hkTrajectory ε
      (fun j ↦ coordZero (x₀ j)) t = fun j ↦ coordZero (hkTrajectory ε x₀ t j) from funext ih,
      hkStep_coordZero]

/-- Equivalence between `consensusEvent` in `EuclideanSpace ℝ (Fin 1)` and its `0`-th
coordinate in `ℝ`. -/
theorem consensusEvent_coordZero_eq {Ω : Type*} {n : ℕ} (ε : ℝ)
    (X₀ : Fin n → Ω → EuclideanSpace ℝ (Fin 1)) :
    consensusEvent ε (fun i ω ↦ X₀ i ω 0) = consensusEvent ε X₀ := by
  ext ω; simp only [mem_consensusEvent_iff, isConsensus_iff]
  change Filter.Tendsto (fun t ↦ hkDiameter (hkTrajectory ε (fun i ↦ coordZero (X₀ i ω)) t))
      Filter.atTop (nhds 0) ↔ _
  simp_rw [fun t : ℕ ↦ show hkDiameter (hkTrajectory ε (fun i ↦ coordZero (X₀ i ω)) t) =
      hkDiameter (hkTrajectory ε (fun i ↦ X₀ i ω) t) from by
    rw [show hkTrajectory ε (fun i ↦ coordZero (X₀ i ω)) t =
        fun i ↦ coordZero (hkTrajectory ε (fun i ↦ X₀ i ω) t i) from
      funext (hkTrajectory_coordZero ε _ t)]
    by_cases hn : 0 < n
    · rw [hkDiameter_def hn, hkDiameter_def hn]; congr 1; ext ⟨i, j⟩; exact dist_coordZero _ _
    · exact le_antisymm (hkDiameter_le (hkDiameter_nonneg _) fun i _ ↦ (hn i.pos).elim)
        (hkDiameter_le (hkDiameter_nonneg _) fun i _ ↦ (hn i.pos).elim)]

/-- Equivalence between `IsEpsTrivial` in `EuclideanSpace ℝ (Fin 1)` and its `0`-th
coordinate in `ℝ`. -/
theorem isEpsTrivial_coordZero_iff {n : ℕ} (δ : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin 1)) :
    IsEpsTrivial δ (fun i ↦ x i 0) ↔ IsEpsTrivial δ x := by
  simp only [isEpsTrivial_iff]; refine forall₂_congr fun i j ↦ ?_
  change dist (coordZero (x i)) (coordZero (x j)) ≤ δ ↔ _; rw [dist_coordZero]

/-- Membership in a ball in `EuclideanSpace ℝ (Fin 1)` via the `0`-th coordinate. -/
theorem mem_ball_coordZero_iff (x y : EuclideanSpace ℝ (Fin 1)) (r : ℝ) :
    x 0 ∈ Metric.ball (y 0) r ↔ x ∈ Metric.ball y r := by
  simp only [Metric.mem_ball]; change dist (coordZero x) (coordZero y) < r ↔ _; rw [dist_coordZero]

/-- Transport `HasLaw X (uniformBoxMeasure 1) P` to
`HasLaw (fun ω ↦ X ω 0) (uniformMeasure 0 1) P`. -/
theorem hasLaw_coordZero_uniformBox {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin 1)} (hX : HasLaw X (uniformBoxMeasure 1) P) :
    HasLaw (fun ω ↦ X ω 0) (TauCeti.Probability.uniformMeasure 0 1) P := by
  let μ := TauCeti.Probability.uniformMeasure (0 : ℝ) 1
  have hmap : (uniformBoxMeasure 1).map coordZero = μ := by
    rw [uniformBoxMeasure_def, Measure.map_map measurable_coordZero
      (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurable]
    exact (measurePreserving_eval (fun _ : Fin 1 ↦ μ) 0).map_eq
  exact ⟨measurable_coordZero.aemeasurable.comp_aemeasurable hX.aemeasurable, by
    change P.map (coordZero ∘ X) = μ
    rw [← AEMeasurable.map_map_of_aemeasurable measurable_coordZero.aemeasurable hX.aemeasurable,
      hX.map_eq, hmap]⟩

/-- Independence of `X₀ : Fin n → Ω → EuclideanSpace ℝ (Fin 1)` implies independence of the
projected `0`-th coordinates. -/
theorem iIndepFun_coordZero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X₀ : Fin n → Ω → EuclideanSpace ℝ (Fin 1)} (h_indep : iIndepFun X₀ P) :
    iIndepFun (fun i ω ↦ X₀ i ω 0) P :=
  h_indep.comp (fun _ ↦ coordZero) (fun _ ↦ measurable_coordZero)

/-- Corollary `pCo2` (`n = 2`, `uniformBoxMeasure 1`): `P(C) = ε * (2 - ε)`. -/
theorem probReal_consensus_uniformBox_fin_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {X₀ : Fin 2 → Ω → EuclideanSpace ℝ (Fin 1)}
    (h_indep : iIndepFun X₀ P) (h_law : ∀ i, HasLaw (X₀ i) (uniformBoxMeasure 1) P) :
    P.real (consensusEvent ε X₀) = ε * (2 - ε) := by
  rw [← consensusEvent_coordZero_eq ε X₀]
  exact probReal_consensus_uniform_fin_two hε (iIndepFun_coordZero h_indep)
    fun i ↦ hasLaw_coordZero_uniformBox (h_law i)

/-- Corollary `pCo2` (`n = 3`, `ε < 1 / 2`, `uniformBoxMeasure 1`):
`P(C) = 6 * ε ^ 2 * (1 - ε)`. -/
theorem probReal_consensus_uniformBox_fin_three_lt_half {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2)
    {X₀ : Fin 3 → Ω → EuclideanSpace ℝ (Fin 1)} (h_indep : iIndepFun X₀ P)
    (h_law : ∀ i, HasLaw (X₀ i) (uniformBoxMeasure 1) P) :
    P.real (consensusEvent ε X₀) = 6 * ε ^ 2 * (1 - ε) := by
  rw [← consensusEvent_coordZero_eq ε X₀]
  exact probReal_consensus_uniform_fin_three_lt_half hε0 hε_half (iIndepFun_coordZero h_indep)
    fun i ↦ hasLaw_coordZero_uniformBox (h_law i)

/-- Corollary `pCo2` (`n = 3`, `1 / 2 ≤ ε`, `uniformBoxMeasure 1`):
`P(C) = 1 - 2 * (1 - ε) ^ 3`. -/
theorem probReal_consensus_uniformBox_fin_three_ge_half {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ε : ℝ} (hε_half : 1 / 2 ≤ ε) (hε1 : ε < 1)
    {X₀ : Fin 3 → Ω → EuclideanSpace ℝ (Fin 1)} (h_indep : iIndepFun X₀ P)
    (h_law : ∀ i, HasLaw (X₀ i) (uniformBoxMeasure 1) P) :
    P.real (consensusEvent ε X₀) = 1 - 2 * (1 - ε) ^ 3 := by
  rw [← consensusEvent_coordZero_eq ε X₀]
  exact probReal_consensus_uniform_fin_three_ge_half hε_half hε1 (iIndepFun_coordZero h_indep)
    fun i ↦ hasLaw_coordZero_uniformBox (h_law i)

/-- Corollary `pCo2` (`n = 3`, piecewise form, `uniformBoxMeasure 1`). -/
theorem probReal_consensus_uniformBox_fin_three {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {X₀ : Fin 3 → Ω → EuclideanSpace ℝ (Fin 1)}
    (h_indep : iIndepFun X₀ P) (h_law : ∀ i, HasLaw (X₀ i) (uniformBoxMeasure 1) P) :
    P.real (consensusEvent ε X₀) =
      if ε < 1 / 2 then 6 * ε ^ 2 * (1 - ε) else 1 - 2 * (1 - ε) ^ 3 := by
  rw [← consensusEvent_coordZero_eq ε X₀]
  exact probReal_consensus_uniform_fin_three hε (iIndepFun_coordZero h_indep)
    fun i ↦ hasLaw_coordZero_uniformBox (h_law i)

/-- Corollary `pCo2` (general `1 ≤ n`, `uniformBoxMeasure 1`): exact probability of initial
`ε`-triviality. -/
theorem probReal_isEpsTrivial_uniformBox {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {X₀ : Fin n → Ω → EuclideanSpace ℝ (Fin 1)} (h_indep : iIndepFun X₀ P)
    (h_law : ∀ i, HasLaw (X₀ i) (uniformBoxMeasure 1) P) :
    P.real {ω | IsEpsTrivial ε (fun i ↦ X₀ i ω)} =
      ε ^ (n - 1) * ((n : ℝ) - ((n : ℝ) - 1) * ε) := by
  rw [show {ω | IsEpsTrivial ε (fun i ↦ X₀ i ω)} =
      {ω | IsEpsTrivial ε (fun i ↦ X₀ i ω 0)} from by
    ext ω; exact (isEpsTrivial_coordZero_iff ε (fun i ↦ X₀ i ω)).symm]
  exact probReal_isEpsTrivial_uniform hn hε (iIndepFun_coordZero h_indep)
    fun i ↦ hasLaw_coordZero_uniformBox (h_law i)

/-- Corollary `pCo2` (general `1 ≤ n`, `uniformBoxMeasure 1`): exact probability of ball
confinement `∀ i, X₀ i ∈ B(X₀ 0, ε / 2)`. -/
theorem probReal_ball_uniformBox {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {X₀ : Fin n → Ω → EuclideanSpace ℝ (Fin 1)} (h_indep : iIndepFun X₀ P)
    (h_law : ∀ i, HasLaw (X₀ i) (uniformBoxMeasure 1) P) :
    P.real {ω | ∀ i : Fin n, X₀ i ω ∈ Metric.ball (X₀ ⟨0, hn⟩ ω) (ε / 2)} =
      (2 / (n : ℝ)) * ε ^ n * (1 - (1 / 2 : ℝ) ^ n) + ε ^ (n - 1) * (1 - ε) := by
  rw [show {ω | ∀ i : Fin n, X₀ i ω ∈ Metric.ball (X₀ ⟨0, hn⟩ ω) (ε / 2)} =
      {ω | ∀ i : Fin n, X₀ i ω 0 ∈ Metric.ball (X₀ ⟨0, hn⟩ ω 0) (ε / 2)} from by
    ext ω; simp only [Set.mem_ofPred_eq]
    exact forall_congr' fun i ↦ (mem_ball_coordZero_iff (X₀ i ω) (X₀ ⟨0, hn⟩ ω) (ε / 2)).symm]
  exact probReal_ball_uniform hn hε (iIndepFun_coordZero h_indep)
    fun i ↦ hasLaw_coordZero_uniformBox (h_law i)

/-- Corollary `pCo2` (general `1 ≤ n`, `uniformBoxMeasure 1`):
`ε ^ (n - 1) * (n - (n - 1) * ε) ≤ P(C)`. -/
theorem probReal_consensus_uniformBox_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {X₀ : Fin n → Ω → EuclideanSpace ℝ (Fin 1)} (h_indep : iIndepFun X₀ P)
    (h_law : ∀ i, HasLaw (X₀ i) (uniformBoxMeasure 1) P) :
    ε ^ (n - 1) * ((n : ℝ) - ((n : ℝ) - 1) * ε) ≤ P.real (consensusEvent ε X₀) := by
  rw [← consensusEvent_coordZero_eq ε X₀]
  exact probReal_consensus_uniform_ge hn hε (iIndepFun_coordZero h_indep)
    fun i ↦ hasLaw_coordZero_uniformBox (h_law i)

end EuclideanOneBridge

end Papers.arxiv_2103_02756
