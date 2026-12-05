module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guang Lin, Yating Wang, Zecheng Zhang,
   "Multi-variance replica exchange stochastic gradient MCMC for inverse and forward Bayesian
   physics-informed neural network", arXiv:2107.06330v1, https://arxiv.org/abs/2107.06330v1.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_06330.Defs
public import Papers.arxiv_2107_06330.ReLDSpace
public import Papers.arxiv_2107_06330.ContinuousSwitching
public import Papers.arxiv_2107_06330.ContinuousIBP
public import Papers.arxiv_2107_06330.IbpMoments
public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace

import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.MeasurableSpace.Sup
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.Process.TimeIntegral

/-!
# Full-Clock Filtration, Brownian Shift Independence, and Slice Measurability (Subsection 4.1)

Constructs the full-clock filtration `reLDFullClockFiltration`, post-`s` Brownian coordinate
shift $\sigma$-algebras `multiWienerShiftSigma` and `reLDShiftSigma`, independence against
`reLDFullClockFiltration`, and fixed-clock slice measurability of `switchJumpState` and
`ouPathSeq` for Subsection 4.1 of Lin–Wang–Zhang (`arXiv:2107.06330`), proved under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2107.06330».reLDFullClockFiltration`,
  `Papers.«arxiv-2107.06330».reLDFullClockFiltration_apply`,
  `Papers.«arxiv-2107.06330».reLDFiltration_le_reLDFullClockFiltration`,
  `Papers.«arxiv-2107.06330».reLDGridFiltration_le_reLDFullClockFiltration`.
* `Papers.«arxiv-2107.06330».multiWienerShiftSigma`,
  `Papers.«arxiv-2107.06330».multiWienerShiftSigma_def`,
  `Papers.«arxiv-2107.06330».multiWienerShiftSigma_le`,
  `Papers.«arxiv-2107.06330».indep_multiWienerShiftSigma`,
  `Papers.«arxiv-2107.06330».reLDShiftSigma`,
  `Papers.«arxiv-2107.06330».reLDShiftSigma_def`,
  `Papers.«arxiv-2107.06330».indep_reLDShiftSigma_reLDFullClock`.
* `Papers.«arxiv-2107.06330».isStronglyProgressive_ibpPrimW`,
  `Papers.«arxiv-2107.06330».measurable_ibpPrimW_of_le`,
  `Papers.«arxiv-2107.06330».measurable_ibpPrimW_sub_shiftSigma`,
  `Papers.«arxiv-2107.06330».measurable_ibpPrim_sub_shiftSigma`.
* `Papers.«arxiv-2107.06330».reLDArrival_pair_eq`,
  `Papers.«arxiv-2107.06330».measurable_switchJumpState_of_le`,
  `Papers.«arxiv-2107.06330».measurable_ouPathSeq_of_le`.

## Source correspondence

* `main26.tex`:
  Subsection 4.1 (`\label{strong_form}`, lines 337–354).
-/

namespace Papers.arxiv_2107_06330

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

section ShiftIndependence

/-- Full-clock filtration on `ReLDSpace d`, joining the product Wiener filtration at time `t`
with the entire ambient clock-and-mark $\sigma$-algebra on `ClockMarkSpace`. -/
def reLDFullClockFiltration (d : ℕ) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (ReLDSpace d)) where
  seq t := (multiWienerFiltration (Fin 2 × Fin d) t).comap Prod.fst ⊔
    (inferInstance : MeasurableSpace ClockMarkSpace).comap Prod.snd
  mono' _ _ hst := sup_le_sup_right
    (MeasurableSpace.comap_mono ((multiWienerFiltration (Fin 2 × Fin d)).mono hst)) _
  le' t := sup_le
    ((MeasurableSpace.comap_mono ((multiWienerFiltration (Fin 2 × Fin d)).le t)).trans
      measurable_fst.comap_le)
    measurable_snd.comap_le

/-- Definitional characterization of `reLDFullClockFiltration`. -/
theorem reLDFullClockFiltration_apply (d : ℕ) (t : ℝ≥0) :
    reLDFullClockFiltration d t =
      (multiWienerFiltration (Fin 2 × Fin d) t).comap Prod.fst ⊔
        (inferInstance : MeasurableSpace ClockMarkSpace).comap Prod.snd := by rfl

/-- `reLDFiltration d r` is a subfiltration of `reLDFullClockFiltration d`. -/
theorem reLDFiltration_le_reLDFullClockFiltration (d : ℕ) (r : ℝ) :
    reLDFiltration d r ≤ reLDFullClockFiltration d := fun t ↦ by
  rw [reLDFiltration_apply, reLDFullClockFiltration_apply]
  exact sup_le_sup_left (MeasurableSpace.comap_mono ((clockFiltration r).le t)) _

/-- `reLDGridFiltration d r η` is a subfiltration of `reLDFullClockFiltration d`. -/
theorem reLDGridFiltration_le_reLDFullClockFiltration (d : ℕ) (r η : ℝ) :
    reLDGridFiltration d r η ≤ reLDFullClockFiltration d := fun t ↦ by
  rw [reLDGridFiltration_apply, reLDFullClockFiltration_apply]
  exact sup_le_sup_left (MeasurableSpace.comap_mono
    (sup_le ((clockFiltration r).le t) ((resMarkFiltration η).le t))) _

/-- Post-`s` Brownian increment $\sigma$-algebra generated by
`u ↦ multiWienerCoord k₀ (s + u) ω₁ - multiWienerCoord k₀ s ω₁`. -/
@[instance_reducible]
def multiWienerShiftSigma (κ : Type*) (k₀ : κ) (s : ℝ≥0) :
    MeasurableSpace (MultiWienerSpace κ) :=
  MeasurableSpace.comap
    (fun ω₁ (u : ℝ≥0) ↦ multiWienerCoord k₀ (s + u) ω₁ - multiWienerCoord k₀ s ω₁)
    inferInstance

/-- Definitional characterization of `multiWienerShiftSigma`. -/
theorem multiWienerShiftSigma_def (κ : Type*) (k₀ : κ) (s : ℝ≥0) :
    multiWienerShiftSigma κ k₀ s =
      MeasurableSpace.comap
        (fun ω₁ (u : ℝ≥0) ↦ multiWienerCoord k₀ (s + u) ω₁ - multiWienerCoord k₀ s ω₁)
        inferInstance := by rfl

private lemma measurable_shift_glued (s : ℝ≥0) :
    Measurable (fun x : SingleWienerSpace ↦
      fun u : ℝ≥0 ↦ gluedWienerProcess (s + u) x - gluedWienerProcess s x) :=
  measurable_pi_iff.mpr fun u ↦
    (measurable_gluedWienerProcess (s + u)).sub (measurable_gluedWienerProcess s)

/-- `multiWienerShiftSigma κ k₀ s` is a sub-$\sigma$-algebra of the ambient
`MultiWienerSpace` $\sigma$-algebra. -/
theorem multiWienerShiftSigma_le (κ : Type*) (k₀ : κ) (s : ℝ≥0) :
    multiWienerShiftSigma κ k₀ s ≤ (inferInstance : MeasurableSpace (MultiWienerSpace κ)) := by
  rw [multiWienerShiftSigma_def]
  exact ((measurable_shift_glued s).comp (measurable_pi_apply k₀)).comap_le

/-- The post-`s` shifted increments of coordinate `k₀` are independent of
`multiWienerFiltration κ s` joined with the entire trajectories of all other coordinates
`j ≠ k₀`. -/
theorem indep_multiWienerShiftSigma {κ : Type*} [Fintype κ] (k₀ : κ) (s : ℝ≥0) :
    Indep (multiWienerShiftSigma κ k₀ s)
      (multiWienerFiltration κ s ⊔
        ⨆ (j : κ) (_ : j ≠ k₀),
          MeasurableSpace.comap (fun ω₁ : MultiWienerSpace κ ↦ ω₁ j) inferInstance)
      (multiWienerMeasure κ) := by
  classical
  let m₁ (j : κ) : MeasurableSpace SingleWienerSpace :=
    if j = k₀ then
      MeasurableSpace.comap
        (fun x (u : ℝ≥0) ↦ gluedWienerProcess (s + u) x - gluedWienerProcess s x) inferInstance
    else ⊥
  let m₂ (j : κ) : MeasurableSpace SingleWienerSpace :=
    if j = k₀ then singleWienerFiltration s else inferInstance
  have hmaster := indep_iSup_comap_multiWienerMeasure (κ := κ) m₁ m₂
    (fun j ↦ by
      dsimp only [m₁]; split_ifs
      · exact (measurable_shift_glued s).comap_le
      · exact bot_le)
    (fun j ↦ by
      dsimp only [m₂]; split_ifs
      · exact singleWienerFiltration.le s
      · exact le_rfl)
    (fun j ↦ by
      dsimp only [m₁, m₂]; split_ifs
      · rw [singleWienerFiltration_def, Filtration.natural_eq_comap]
        exact (IndepFun_iff_Indep _ _ _).mp (isPreBrownianReal_gluedWienerProcess.indepFun_shift s)
      · exact indep_bot_left _)
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right hmaster ?_) ?_
  · refine sup_le ?_ ?_
    · rw [multiWienerFiltration_apply]
      refine iSup_le fun j ↦ (MeasurableSpace.comap_mono ?_).trans
        (le_iSup (fun j' : κ ↦ (m₂ j').comap (fun ω : MultiWienerSpace κ ↦ ω j')) j)
      dsimp only [m₂]; split_ifs
      · exact le_rfl
      · exact singleWienerFiltration.le s
    · refine iSup₂_le fun j hj ↦ ?_
      have hm₂ : m₂ j = (inferInstance : MeasurableSpace SingleWienerSpace) := by simp [m₂, hj]
      rw [← hm₂]
      exact le_iSup (fun j' : κ ↦ (m₂ j').comap (fun ω : MultiWienerSpace κ ↦ ω j')) j
  · have heq : multiWienerShiftSigma κ k₀ s =
        (m₁ k₀).comap (fun ω : MultiWienerSpace κ ↦ ω k₀) := by
      simp only [m₁, ↓reduceIte, multiWienerShiftSigma_def, MeasurableSpace.comap_comp]; rfl
    rw [heq]
    exact le_iSup (fun j' : κ ↦ (m₁ j').comap (fun ω : MultiWienerSpace κ ↦ ω j')) k₀

/-- Post-`s` Brownian coordinate-shift $\sigma$-algebra on `ReLDSpace d`. -/
@[instance_reducible]
def reLDShiftSigma (d : ℕ) (k₀ : Fin 2 × Fin d) (s : ℝ≥0) : MeasurableSpace (ReLDSpace d) :=
  (multiWienerShiftSigma (Fin 2 × Fin d) k₀ s).comap Prod.fst

/-- Definitional characterization of `reLDShiftSigma`. -/
theorem reLDShiftSigma_def (d : ℕ) (k₀ : Fin 2 × Fin d) (s : ℝ≥0) :
    reLDShiftSigma d k₀ s = (multiWienerShiftSigma (Fin 2 × Fin d) k₀ s).comap Prod.fst := by rfl

/-- `reLDShiftSigma d k₀ s` is independent of `reLDFullClockFiltration d s` under
`reLDMeasure d`. -/
theorem indep_reLDShiftSigma_reLDFullClock (d : ℕ) (k₀ : Fin 2 × Fin d) (s : ℝ≥0) :
    Indep (reLDShiftSigma d k₀ s) (reLDFullClockFiltration d s) (reLDMeasure d) := by
  have hm₁ : reLDShiftSigma d k₀ s ≤ (inferInstance : MeasurableSpace (ReLDSpace d)) :=
    (MeasurableSpace.comap_mono (multiWienerShiftSigma_le _ k₀ s)).trans measurable_fst.comap_le
  have hindW : Indep (multiWienerShiftSigma (Fin 2 × Fin d) k₀ s)
      (multiWienerFiltration (Fin 2 × Fin d) s) (multiWienerMeasure (Fin 2 × Fin d)) :=
    indep_of_indep_of_le_right (indep_multiWienerShiftSigma k₀ s) le_sup_left
  refine IndepSets.indep hm₁ ((reLDFullClockFiltration d).le s)
    (@MeasurableSpace.isPiSystem_measurableSet _ (reLDShiftSigma d k₀ s))
    (MeasurableSpace.isPiSystem_inter_measurableSet _ _)
    (@MeasurableSpace.generateFrom_measurableSet _ (reLDShiftSigma d k₀ s)).symm
    (MeasurableSpace.sup_eq_generateFrom_inter_measurableSet _ _) ?_
  rw [IndepSets_iff]
  rintro E₁ _ ⟨A₁, hA₁, rfl⟩ ⟨E₂, E₃, ⟨A₂, hA₂, rfl⟩, ⟨B, _, rfl⟩, rfl⟩
  have hind_W : multiWienerMeasure (Fin 2 × Fin d) (A₁ ∩ A₂) =
      multiWienerMeasure (Fin 2 × Fin d) A₁ * multiWienerMeasure (Fin 2 × Fin d) A₂ :=
    (Indep_iff _ _ _).mp hindW A₁ A₂ hA₁ hA₂
  have hs1 : Prod.fst ⁻¹' A₁ ∩ (Prod.fst ⁻¹' A₂ ∩ Prod.snd ⁻¹' B) = (A₁ ∩ A₂) ×ˢ B := by
    ext ω; simp [Set.mem_prod, and_assoc]
  have hs2 : Prod.fst ⁻¹' A₁ = A₁ ×ˢ (Set.univ : Set ClockMarkSpace) := by ext ω; simp
  have hs3 : Prod.fst ⁻¹' A₂ ∩ Prod.snd ⁻¹' B = A₂ ×ˢ B := by ext ω; simp
  rw [hs1, hs2, hs3, reLDMeasure_def, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    measure_univ, mul_one, hind_W, mul_assoc]

/-- `ibpPrimW j` is strongly progressive relative to `multiWienerFiltration (Fin 2 × Fin d)`. -/
theorem isStronglyProgressive_ibpPrimW {d : ℕ} (j : Fin 2 × Fin d) :
    IsStronglyProgressive (multiWienerFiltration (Fin 2 × Fin d)) (ibpPrimW j) := by
  have had : StronglyAdapted (multiWienerFiltration (Fin 2 × Fin d))
      (fun t ω₁ ↦ Real.exp (t : ℝ) * multiWienerCoord j t ω₁) := fun t ↦
    ((adapted_multiWienerCoord j t).stronglyMeasurable).const_mul _
  have hprog1 : IsStronglyProgressive (multiWienerFiltration (Fin 2 × Fin d))
      (fun t ω₁ ↦ Real.exp (t : ℝ) * multiWienerCoord j t ω₁) :=
    had.isStronglyProgressive_of_continuous fun ω₁ ↦
      (Real.continuous_exp.comp NNReal.continuous_coe).mul (continuous_multiWienerCoord j ω₁)
  intro t
  rw [show (fun p : Set.Iic t × MultiWienerSpace (Fin 2 × Fin d) ↦ ibpPrimW j (↑p.1) p.2) =
      fun p ↦ Real.exp (p.1 : ℝ) * multiWienerCoord j p.1 p.2 -
        ∫ s in Set.Ioc 0 (p.1 : ℝ≥0), Real.exp (s : ℝ) * multiWienerCoord j s p.2 ∂nnvolume
      from funext fun p ↦ ibpPrimW_def j p.1 p.2]
  exact (hprog1 t).sub (hprog1.integral_Ioc nnvolume 0 t)

/-- If `u ≤ T`, `ibpPrimW j u` is `multiWienerFiltration (Fin 2 × Fin d) T`-measurable. -/
theorem measurable_ibpPrimW_of_le {d : ℕ} (j : Fin 2 × Fin d) {u T : ℝ≥0} (hu : u ≤ T) :
    Measurable[multiWienerFiltration (Fin 2 × Fin d) T] (ibpPrimW j u) := by
  let _ : MeasurableSpace (MultiWienerSpace (Fin 2 × Fin d)) :=
    multiWienerFiltration (Fin 2 × Fin d) T
  have hm : Measurable (fun ω₁ : MultiWienerSpace (Fin 2 × Fin d) ↦ ((⟨u, hu⟩ : Set.Iic T), ω₁)) :=
    measurable_const.prodMk measurable_id
  exact ((isStronglyProgressive_ibpPrimW j T).comp_measurable hm).measurable

/-- Increment `ibpPrimW j t - ibpPrimW j s` is measurable with respect to the post-`s` shifted
$\sigma$-algebra `multiWienerShiftSigma (Fin 2 × Fin d) j s`. -/
theorem measurable_ibpPrimW_sub_shiftSigma {d : ℕ} (j : Fin 2 × Fin d) {s t : ℝ≥0}
    (hst : s ≤ t) :
    Measurable[multiWienerShiftSigma (Fin 2 × Fin d) j s]
      (fun ω₁ ↦ ibpPrimW j t ω₁ - ibpPrimW j s ω₁) := by
  let _ : MeasurableSpace (MultiWienerSpace (Fin 2 × Fin d)) :=
    multiWienerShiftSigma (Fin 2 × Fin d) j s
  let Φ : MultiWienerSpace (Fin 2 × Fin d) → ℝ≥0 → ℝ :=
    fun ω₁ u ↦ multiWienerCoord j (s + u) ω₁ - multiWienerCoord j s ω₁
  have hΦ_meas (u : ℝ≥0) : Measurable (fun ω₁ ↦ Φ ω₁ u) :=
    (measurable_pi_apply u).comp (comap_measurable Φ)
  let R (n : ℕ) (ω₁ : MultiWienerSpace (Fin 2 × Fin d)) : ℝ :=
    Real.exp (t : ℝ) * Φ ω₁ (t - s) -
      ∑ k ∈ Finset.range (n + 1),
        (((t : ℝ) - (s : ℝ)) / ((n : ℝ) + 1)) *
          (Real.exp ((s : ℝ) + ((k : ℝ) + 1) * (((t : ℝ) - (s : ℝ)) / ((n : ℝ) + 1))) *
            Φ ω₁ (((k + 1 : ℕ) : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0) * (t - s)))
  have hR_meas (n : ℕ) : Measurable (R n) :=
    (measurable_const.mul (hΦ_meas (t - s))).sub (Finset.measurable_fun_sum _ fun k _ ↦
      measurable_const.mul (measurable_const.mul
        (hΦ_meas (((k + 1 : ℕ) : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0) * (t - s)))))
  refine measurable_of_tendsto_metrizable hR_meas (tendsto_pi_nhds.mpr fun ω₁ ↦ ?_)
  rw [ibpPrimW_sub_eq_increment_integral j hst ω₁]
  let g : ℝ → ℝ := fun x ↦ Real.exp x * (multiWienerCoord j x.toNNReal ω₁ - multiWienerCoord j s ω₁)
  have hg_cont : Continuous g :=
    Real.continuous_exp.mul
      (((continuous_multiWienerCoord j ω₁).comp continuous_real_toNNReal).sub continuous_const)
  have hR_eq (n : ℕ) : R n ω₁ = Real.exp (t : ℝ) * Φ ω₁ (t - s) -
      ∑ k ∈ Finset.range (n + 1), (((t : ℝ) - (s : ℝ)) / ((n : ℝ) + 1)) *
        g ((s : ℝ) + ((k : ℝ) + 1) * (((t : ℝ) - (s : ℝ)) / ((n : ℝ) + 1))) := by
    dsimp [R, g, Φ]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hnn : 0 ≤ (s : ℝ) + ((k : ℝ) + 1) * (((t : ℝ) - (s : ℝ)) / ((n : ℝ) + 1)) := by
      have : (0 : ℝ) ≤ (t : ℝ) - (s : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
      positivity
    have hcoe : (((s + ((k + 1 : ℕ) : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0) * (t - s)) : ℝ≥0) : ℝ) =
        (s : ℝ) + ((k : ℝ) + 1) * (((t : ℝ) - (s : ℝ)) / ((n : ℝ) + 1)) := by
      push_cast [NNReal.coe_sub hst]; ring
    rw [show ((s : ℝ) + ((k : ℝ) + 1) * (((t : ℝ) - (s : ℝ)) / ((n : ℝ) + 1))).toNNReal =
        s + ((k + 1 : ℕ) : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0) * (t - s) by
      rw [← NNReal.coe_inj, Real.coe_toNNReal _ hnn, hcoe]]
  simp_rw [hR_eq, show Φ ω₁ (t - s) = multiWienerCoord j t ω₁ - multiWienerCoord j s ω₁ by
    simp [Φ, add_tsub_cancel_of_le hst]]
  rw [show (∫ u in Set.Ioc s t,
      Real.exp (u : ℝ) * (multiWienerCoord j u ω₁ - multiWienerCoord j s ω₁) ∂nnvolume) =
      ∫ u in Set.Ioc s t, g (u : ℝ) ∂nnvolume from
    setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by simp [g]]
  exact tendsto_const_nhds.sub (riemannSum_tendsto_integral_Ioc_nnvolume hst hg_cont)

/-- Increment `ibpPrim j t - ibpPrim j s` on `ReLDSpace d` is measurable with respect to the
post-`s` shifted $\sigma$-algebra `reLDShiftSigma d j s`. -/
theorem measurable_ibpPrim_sub_shiftSigma {d : ℕ} (j : Fin 2 × Fin d) {s t : ℝ≥0}
    (hst : s ≤ t) :
    Measurable[reLDShiftSigma d j s] (fun ω ↦ ibpPrim j t ω - ibpPrim j s ω) := by
  rw [show (fun ω : ReLDSpace d ↦ ibpPrim j t ω - ibpPrim j s ω) =
      (fun ω₁ ↦ ibpPrimW j t ω₁ - ibpPrimW j s ω₁) ∘ Prod.fst by
    ext ω; simp [ibpPrim_eq_ibpPrimW]]
  exact (measurable_ibpPrimW_sub_shiftSigma j hst).comp (comap_measurable Prod.fst)

/-- `reLDArrival r k (ω₁, ω₂)` does not depend on the Brownian component `ω₁`. -/
theorem reLDArrival_pair_eq {d : ℕ} (r : ℝ) (k : ℕ)
    (ω₁ ω₁' : MultiWienerSpace (Fin 2 × Fin d)) (ω₂ : ClockMarkSpace) :
    reLDArrival r k (ω₁, ω₂) = reLDArrival r k (ω₁', ω₂) := by
  simp only [reLDArrival_def, arrival_def]

private lemma continuous_clippedSwapRate_twoChain {d : ℕ} (τ₁ τ₂ : ℝ) :
    Continuous (fun β : EuclideanSpace ℝ (Fin 2 × Fin d) ↦
      clippedSwapRate (harmonicEnergy d) τ₁ τ₂ (twoChainSplit₀ β) (twoChainSplit₁ β)) := by
  have h0 : Continuous (twoChainSplit₀ (d := d)) := by
    rw [show (twoChainSplit₀ (d := d)) = fun β ↦ WithLp.toLp 2 fun j ↦ β.ofLp (0, j) by
      funext β; exact twoChainSplit₀_def β]
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun j ↦ (continuous_apply (0, j)).comp (PiLp.continuous_ofLp 2 _))
  have h1 : Continuous (twoChainSplit₁ (d := d)) := by
    rw [show (twoChainSplit₁ (d := d)) = fun β ↦ WithLp.toLp 2 fun j ↦ β.ofLp (1, j) by
      funext β; exact twoChainSplit₁_def β]
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun j ↦ (continuous_apply (1, j)).comp (PiLp.continuous_ofLp 2 _))
  have hU : Continuous (harmonicEnergy d) := by
    rw [show harmonicEnergy d = fun x : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 by
      funext x; rw [harmonicEnergy_def]]
    exact continuous_const.mul (continuous_norm.pow 2)
  simp_rw [clippedSwapRate_def, swapRate_def]
  exact continuous_const.min (Real.continuous_exp.comp
    (continuous_const.mul ((hU.comp h0).sub (hU.comp h1))))

private lemma measurable_ouPathSeq_of_switchJumpState {d : ℕ} (τ₁ τ₂ r : ℝ)
    (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) (T : ℝ≥0) (ω₂ : ClockMarkSpace) (k : ℕ)
    (hsw : ∀ m ≤ k, ∀ ω₁₀ : MultiWienerSpace (Fin 2 × Fin d),
      reLDArrival r m (ω₁₀, ω₂) ≤ T →
      Measurable[multiWienerFiltration (Fin 2 × Fin d) T]
        (fun ω₁ ↦ switchJumpState τ₁ τ₂ r β₀ m (ω₁, ω₂)))
    {t : ℝ≥0} (ht : t ≤ T) :
    Measurable[multiWienerFiltration (Fin 2 × Fin d) T]
      (fun ω₁ ↦ ouPathSeq τ₁ τ₂ r β₀ k t (ω₁, ω₂)) := by
  let _ : MeasurableSpace (MultiWienerSpace (Fin 2 × Fin d)) :=
    multiWienerFiltration (Fin 2 × Fin d) T
  simp_rw [ouPathSeq_def, ouPathFromState_def]
  refine (measurable_const (a := Real.exp (-(t : ℝ)))).smul
    ((Finset.measurable_fun_sum _ fun m hm ↦ ?_).const_add β₀)
  let ω₀ : MultiWienerSpace (Fin 2 × Fin d) := 0
  have hm_le : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  by_cases hmt : reLDArrival r m (ω₀, ω₂) ≤ t
  · have hm_sw := hsw m hm_le ω₀ (hmt.trans ht)
    have ha_le : min t (reLDArrival r m (ω₀, ω₂)) ≤ T := (min_le_left _ _).trans ht
    have hb_le : (if m < k then min t (reLDArrival r (m + 1) (ω₀, ω₂)) else t) ≤ T := by
      split_ifs <;> [exact (min_le_left _ _).trans ht; exact ht]
    have heq_sum : (fun ω₁ : MultiWienerSpace (Fin 2 × Fin d) ↦ ∑ j : Fin 2 × Fin d,
          (ibpPrim j (if m < k then min t (reLDArrival r (m + 1) (ω₁, ω₂)) else t) (ω₁, ω₂) -
            ibpPrim j (min t (reLDArrival r m (ω₁, ω₂))) (ω₁, ω₂)) •
              twoChainDiffCol d τ₁ τ₂ (switchJumpState τ₁ τ₂ r β₀ m (ω₁, ω₂)) j) =
        fun ω₁ ↦ ∑ j : Fin 2 × Fin d,
          (ibpPrimW j (if m < k then min t (reLDArrival r (m + 1) (ω₀, ω₂)) else t) ω₁ -
            ibpPrimW j (min t (reLDArrival r m (ω₀, ω₂))) ω₁) •
              twoChainDiffCol d τ₁ τ₂ (switchJumpState τ₁ τ₂ r β₀ m (ω₁, ω₂)) j := by
      funext ω₁; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [ibpPrim_eq_ibpPrimW, reLDArrival_pair_eq r m ω₁ ω₀ ω₂,
        reLDArrival_pair_eq r (m + 1) ω₁ ω₀ ω₂]
    rw [heq_sum]
    exact Finset.measurable_fun_sum _ fun j _ ↦
      ((measurable_ibpPrimW_of_le j hb_le).sub (measurable_ibpPrimW_of_le j ha_le)).smul
        ((measurable_of_countable (f := fun z : Fin 2 ↦ twoChainDiffCol d τ₁ τ₂ z j)).comp hm_sw)
  · push Not at hmt
    have hzero : (fun ω₁ : MultiWienerSpace (Fin 2 × Fin d) ↦ ∑ j : Fin 2 × Fin d,
          (ibpPrim j (if m < k then min t (reLDArrival r (m + 1) (ω₁, ω₂)) else t) (ω₁, ω₂) -
            ibpPrim j (min t (reLDArrival r m (ω₁, ω₂))) (ω₁, ω₂)) •
              twoChainDiffCol d τ₁ τ₂ (switchJumpState τ₁ τ₂ r β₀ m (ω₁, ω₂)) j) =
        fun _ ↦ 0 := by
      funext ω₁
      have hlt1 : t < reLDArrival r m (ω₁, ω₂) := by rwa [reLDArrival_pair_eq r m ω₁ ω₀ ω₂]
      have hlt2 : t < reLDArrival r (m + 1) (ω₁, ω₂) :=
        hlt1.trans_le (monotone_reLDArrival r (ω₁, ω₂) (Nat.le_succ m))
      have hb : (if m < k then min t (reLDArrival r (m + 1) (ω₁, ω₂)) else t) = t := by
        split_ifs <;> [exact min_eq_left hlt2.le; rfl]
      simp [min_eq_left hlt1.le, hb]
    rw [hzero]; exact measurable_const

private lemma measurable_switchJumpState_and_ouPathSeq_aux {d : ℕ} (τ₁ τ₂ r : ℝ)
    (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) (T : ℝ≥0) (ω₂ : ClockMarkSpace) :
    ∀ k : ℕ,
      (∀ ω₁₀ : MultiWienerSpace (Fin 2 × Fin d), reLDArrival r k (ω₁₀, ω₂) ≤ T →
        Measurable[multiWienerFiltration (Fin 2 × Fin d) T]
          (fun ω₁ ↦ switchJumpState τ₁ τ₂ r β₀ k (ω₁, ω₂))) ∧
      (∀ t ≤ T, Measurable[multiWienerFiltration (Fin 2 × Fin d) T]
        (fun ω₁ ↦ ouPathSeq τ₁ τ₂ r β₀ k t (ω₁, ω₂))) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hsw : ∀ ω₁₀ : MultiWienerSpace (Fin 2 × Fin d), reLDArrival r k (ω₁₀, ω₂) ≤ T →
        Measurable[multiWienerFiltration (Fin 2 × Fin d) T]
          (fun ω₁ ↦ switchJumpState τ₁ τ₂ r β₀ k (ω₁, ω₂)) := by
      cases k with
      | zero => intro _ _; simp only [switchJumpState_zero]; exact measurable_const
      | succ k' =>
        intro ω₁₀ harr
        let _ : MeasurableSpace (MultiWienerSpace (Fin 2 × Fin d)) :=
          multiWienerFiltration (Fin 2 × Fin d) T
        let S_k1 : ℝ≥0 := reLDArrival r (k' + 1) (ω₁₀, ω₂)
        have hprev := (ih k' (Nat.lt_succ_self k')).1 ω₁₀
          ((monotone_reLDArrival r (ω₁₀, ω₂) (Nat.le_succ k')).trans harr)
        have hβ := (ih k' (Nat.lt_succ_self k')).2 S_k1 harr
        have heq_fn : (fun ω₁ : MultiWienerSpace (Fin 2 × Fin d) ↦
              switchJumpState τ₁ τ₂ r β₀ (k' + 1) (ω₁, ω₂)) =
            fun ω₁ ↦ if reLDMark k' (ω₁₀, ω₂) ≤
                clippedSwapRate (harmonicEnergy d) τ₁ τ₂
                  (twoChainSplit₀ (ouPathSeq τ₁ τ₂ r β₀ k' S_k1 (ω₁, ω₂)))
                  (twoChainSplit₁ (ouPathSeq τ₁ τ₂ r β₀ k' S_k1 (ω₁, ω₂)))
              then 1 - switchJumpState τ₁ τ₂ r β₀ k' (ω₁, ω₂)
              else switchJumpState τ₁ τ₂ r β₀ k' (ω₁, ω₂) := by
          funext ω₁
          simp only [switchJumpState_succ, reLDArrival_pair_eq r (k' + 1) ω₁ ω₁₀ ω₂, S_k1,
            reLDMark_apply]
        rw [heq_fn]
        exact Measurable.ite (measurableSet_le measurable_const
          ((continuous_clippedSwapRate_twoChain (d := d) τ₁ τ₂).measurable.comp hβ))
          (measurable_const.sub hprev) hprev
    refine ⟨hsw, fun t ht ↦ measurable_ouPathSeq_of_switchJumpState τ₁ τ₂ r β₀ T ω₂ k
      (fun m hm ↦ ?_) ht⟩
    rcases lt_or_eq_of_le hm with hlt | rfl
    · exact (ih m hlt).1
    · exact hsw

/-- For fixed `ω₂ : ClockMarkSpace` and `reLDArrival r k (ω₁₀, ω₂) ≤ T`, the jump state
`ω₁ ↦ switchJumpState τ₁ τ₂ r β₀ k (ω₁, ω₂)` is
`multiWienerFiltration (Fin 2 × Fin d) T`-measurable. -/
theorem measurable_switchJumpState_of_le {d : ℕ} (τ₁ τ₂ r : ℝ)
    (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) (k : ℕ) {T : ℝ≥0}
    (ω₁₀ : MultiWienerSpace (Fin 2 × Fin d)) (ω₂ : ClockMarkSpace)
    (harr : reLDArrival r k (ω₁₀, ω₂) ≤ T) :
    Measurable[multiWienerFiltration (Fin 2 × Fin d) T]
      (fun ω₁ : MultiWienerSpace (Fin 2 × Fin d) ↦
        switchJumpState τ₁ τ₂ r β₀ k (ω₁, ω₂)) :=
  (measurable_switchJumpState_and_ouPathSeq_aux τ₁ τ₂ r β₀ T ω₂ k).1 ω₁₀ harr

/-- For fixed `ω₂ : ClockMarkSpace` and `t ≤ T`, the pathwise OU trajectory
`ω₁ ↦ ouPathSeq τ₁ τ₂ r β₀ m t (ω₁, ω₂)` is `multiWienerFiltration (Fin 2 × Fin d) T`-measurable. -/
theorem measurable_ouPathSeq_of_le {d : ℕ} (τ₁ τ₂ r : ℝ)
    (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) (m : ℕ) {t T : ℝ≥0} (ht : t ≤ T)
    (ω₂ : ClockMarkSpace) :
    Measurable[multiWienerFiltration (Fin 2 × Fin d) T]
      (fun ω₁ : MultiWienerSpace (Fin 2 × Fin d) ↦
        ouPathSeq τ₁ τ₂ r β₀ m t (ω₁, ω₂)) :=
  (measurable_switchJumpState_and_ouPathSeq_aux τ₁ τ₂ r β₀ T ω₂ m).2 t ht

end ShiftIndependence

end

end

end Papers.arxiv_2107_06330
