module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Bridged Hamiltonian
   Cycles in Sub-critical Random Geometric Graphs", arXiv:2112.05641,
   https://arxiv.org/abs/2112.05641. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import PaperLib.Probability.StochasticGeometry.UnitSquareGeometry

/-!
# Definitions for Bridged Hamiltonian Cycles in Sub-critical RGGs

This module formalizes the standing probabilistic setup, the strict random geometric graph
`strictRGG`, bridged Hamiltonian cycles (Definition 1 of Ganesan, `arXiv:2112.05641`), and the
$N \times N$ square-cell partition of $[-1/2, 1/2]^2$.
-/

public section

namespace Papers.arxiv_2112_05641

open MeasureTheory ProbabilityTheory Set

private theorem volume_box_eq (a₀ b₀ a₁ b₁ : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc a₀ b₀ ∧ p 1 ∈ Icc a₁ b₁} =
      ENNReal.ofReal (b₀ - a₀) * ENNReal.ofReal (b₁ - a₁) := by
  let rect : Set (Fin 2 → ℝ) := univ.pi fun i ↦ if i = 0 then Icc a₀ b₀ else Icc a₁ b₁
  have hpre : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' rect =
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc a₀ b₀ ∧ p 1 ∈ Icc a₁ b₁} := by
    ext p; simp [rect, Fin.forall_fin_two]
  have hm : MeasurableSet rect :=
    MeasurableSet.univ_pi fun i ↦ by split_ifs <;> exact measurableSet_Icc
  rw [← hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
    hm.nullMeasurableSet]
  change (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) rect = _
  rw [Measure.pi_pi]; simp [Fin.prod_univ_two, Real.volume_Icc]

/-- Probability measure on `EuclideanSpace ℝ (Fin 2)` with density `f` relative to Lebesgue
measure restricted to `centeredUnitSquare = [-1/2, 1/2]^2`. -/
noncomputable def nodeMeasure (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  (uniformSquareMeasure 1).withDensity (fun x ↦ ENNReal.ofReal (f x))

theorem nodeMeasure_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    nodeMeasure f = (uniformSquareMeasure 1).withDensity (fun x ↦ ENNReal.ofReal (f x)) := by rfl

theorem isProbabilityMeasure_nodeMeasure {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ : ℝ}
    (hf_meas : Measurable f) (hε₁ : 0 < ε₁)
    (hf_bounds : ∀ x ∈ centeredUnitSquare, ε₁ ≤ f x ∧ f x ≤ ε₂)
    (hf_int : ∫ x in centeredUnitSquare, f x = 1) :
    IsProbabilityMeasure (nodeMeasure f) := by
  refine ⟨?_⟩
  rw [nodeMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    uniformSquareMeasure_one_eq_restrict]
  have hfin_sq : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict
      centeredUnitSquare) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_centeredUnitSquare]; exact ENNReal.one_lt_top⟩
  let _ : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict
      centeredUnitSquare) := hfin_sq
  have hnonneg : 0 ≤ᶠ[ae (volume.restrict centeredUnitSquare)] f :=
    ae_restrict_of_forall_mem measurableSet_centeredUnitSquare fun x hx ↦
      le_trans (le_of_lt hε₁) (hf_bounds x hx).1
  have hint : IntegrableOn f centeredUnitSquare volume := by
    refine IntegrableOn.mono_set ?_ Subset.rfl
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    exact HasFiniteIntegral.of_mem_Icc 0 ε₂ (by
      filter_upwards [ae_restrict_mem measurableSet_centeredUnitSquare] with x hx
      exact ⟨le_trans (le_of_lt hε₁) (hf_bounds x hx).1, (hf_bounds x hx).2⟩)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg, hf_int, ENNReal.ofReal_one]

/-- Joint i.i.d. law of $n$ points sampled from `nodeMeasure f`. -/
noncomputable def sampleMeasure (n : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    Measure (Fin n → EuclideanSpace ℝ (Fin 2)) :=
  uniformSampleMeasure (Fin n) (nodeMeasure f)

theorem sampleMeasure_def (n : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    sampleMeasure n f = uniformSampleMeasure (Fin n) (nodeMeasure f) := by rfl

theorem isProbabilityMeasure_sampleMeasure (n : ℕ) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {ε₁ ε₂ : ℝ} (hf_meas : Measurable f) (hε₁ : 0 < ε₁)
    (hf_bounds : ∀ x ∈ centeredUnitSquare, ε₁ ≤ f x ∧ f x ≤ ε₂)
    (hf_int : ∫ x in centeredUnitSquare, f x = 1) :
    IsProbabilityMeasure (sampleMeasure n f) :=
  @isProbabilityMeasure_uniformSampleMeasure (Fin n) _ _ _ (nodeMeasure f)
    (isProbabilityMeasure_nodeMeasure hf_meas hε₁ hf_bounds hf_int)

theorem nodeMeasure_real_apply {f : EuclideanSpace ℝ (Fin 2) → ℝ} {ε₁ ε₂ : ℝ}
    (hf_meas : Measurable f) (hε₁ : 0 < ε₁)
    (hf_bounds : ∀ x ∈ centeredUnitSquare, ε₁ ≤ f x ∧ f x ≤ ε₂)
    (s : Set (EuclideanSpace ℝ (Fin 2))) (hs : MeasurableSet s) :
    ε₁ * (uniformSquareMeasure 1).real s ≤ (nodeMeasure f).real s ∧
      (nodeMeasure f).real s ≤ ε₂ * (uniformSquareMeasure 1).real s := by
  let _ : IsProbabilityMeasure (uniformSquareMeasure 1) :=
    isProbabilityMeasure_uniformSquareMeasure one_pos
  have hε₂_nn : 0 ≤ ε₂ := by
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ centeredUnitSquare := by
      simp only [mem_centeredUnitSquare_iff, PiLp.zero_apply, mem_Icc]
      constructor <;> norm_num
    exact le_trans (le_of_lt hε₁) (le_trans (hf_bounds 0 h0).1 (hf_bounds 0 h0).2)
  rw [nodeMeasure_def, measureReal_def, measureReal_def]
  change ε₁ * ((uniformSquareMeasure 1) s).toReal ≤
      (((uniformSquareMeasure 1).withDensity fun x ↦ ENNReal.ofReal (f x)) s).toReal ∧
    (((uniformSquareMeasure 1).withDensity fun x ↦ ENNReal.ofReal (f x)) s).toReal ≤
      ε₂ * ((uniformSquareMeasure 1) s).toReal
  rw [withDensity_apply _ hs]
  have h1 : ENNReal.ofReal ε₁ * uniformSquareMeasure 1 s ≤
      ∫⁻ x in s, ENNReal.ofReal (f x) ∂(uniformSquareMeasure 1) := by
    calc ENNReal.ofReal ε₁ * uniformSquareMeasure 1 s
        = ∫⁻ _ in s, ENNReal.ofReal ε₁ ∂(uniformSquareMeasure 1) := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ x in s, ENNReal.ofReal (f x) ∂(uniformSquareMeasure 1) := by
          refine setLIntegral_mono_ae (hf_meas.ennreal_ofReal.aemeasurable) ?_
          filter_upwards [uniformSquareMeasure_ae_mem_square 1] with x hx _
          have hxm : x ∈ centeredUnitSquare := by
            rw [mem_centeredUnitSquare_iff]; norm_num at hx ⊢; exact hx
          exact ENNReal.ofReal_le_ofReal (hf_bounds x hxm).1
  have h2 : ∫⁻ x in s, ENNReal.ofReal (f x) ∂(uniformSquareMeasure 1) ≤
      ENNReal.ofReal ε₂ * uniformSquareMeasure 1 s := by
    calc ∫⁻ x in s, ENNReal.ofReal (f x) ∂(uniformSquareMeasure 1)
        ≤ ∫⁻ _ in s, ENNReal.ofReal ε₂ ∂(uniformSquareMeasure 1) := by
          refine setLIntegral_mono_ae measurable_const.aemeasurable ?_
          filter_upwards [uniformSquareMeasure_ae_mem_square 1] with x hx _
          have hxm : x ∈ centeredUnitSquare := by
            rw [mem_centeredUnitSquare_iff]; norm_num at hx ⊢; exact hx
          exact ENNReal.ofReal_le_ofReal (hf_bounds x hxm).2
      _ = ENNReal.ofReal ε₂ * uniformSquareMeasure 1 s := by
          rw [setLIntegral_const, mul_comm]
  have hfin : uniformSquareMeasure 1 s ≠ ⊤ := measure_ne_top (uniformSquareMeasure 1) s
  have hfin2 : (∫⁻ x in s, ENNReal.ofReal (f x) ∂(uniformSquareMeasure 1)) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h2
  refine ⟨?_, ?_⟩
  · have h := ENNReal.toReal_mono hfin2 h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_of_lt hε₁)] at h
    exact h
  · have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h2
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε₂_nn] at h
    exact h

theorem ae_mem_centeredUnitSquare_sampleMeasure (n : ℕ) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {ε₁ ε₂ : ℝ} (hf_meas : Measurable f) (hε₁ : 0 < ε₁)
    (hf_bounds : ∀ x ∈ centeredUnitSquare, ε₁ ≤ f x ∧ f x ≤ ε₂)
    (hf_int : ∫ x in centeredUnitSquare, f x = 1) :
    ∀ᵐ ω ∂(sampleMeasure n f), ∀ i : Fin n, ω i ∈ centeredUnitSquare := by
  have hprob : IsProbabilityMeasure (nodeMeasure f) :=
    isProbabilityMeasure_nodeMeasure hf_meas hε₁ hf_bounds hf_int
  rw [ae_all_iff]
  intro i
  have hmp := @measurePreserving_eval_uniformSampleMeasure (Fin n) _ _ _ (nodeMeasure f) hprob i
  have h1 : ∀ᵐ x ∂(nodeMeasure f), x ∈ centeredUnitSquare := by
    rw [ae_iff, nodeMeasure_def]
    change ((uniformSquareMeasure 1).withDensity fun x ↦ ENNReal.ofReal (f x))
      centeredUnitSquareᶜ = 0
    rw [withDensity_apply _ measurableSet_centeredUnitSquare.compl]
    have h0 : uniformSquareMeasure 1 centeredUnitSquareᶜ = 0 := by
      change uniformSquareMeasure 1 {x | ¬ x ∈ centeredUnitSquare} = 0
      rw [← ae_iff]
      filter_upwards [uniformSquareMeasure_ae_mem_square 1] with x hx
      rw [mem_centeredUnitSquare_iff]; norm_num at hx ⊢; exact hx
    exact Measure.restrict_eq_zero.mpr h0 ▸ lintegral_zero_measure _
  exact hmp.quasiMeasurePreserving.ae h1

/-- The strict random geometric graph on vertex positions `ω : V → X` with threshold `r`:
two distinct vertices `u ≠ v` are adjacent iff `dist (ω u) (ω v) < r`. -/
def strictRGG {V X : Type*} [PseudoMetricSpace X] (ω : V → X) (r : ℝ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ dist (ω u) (ω v) < r
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [dist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem strictRGG_def {V X : Type*} [PseudoMetricSpace X] (ω : V → X) (r : ℝ) :
    strictRGG ω r = { Adj := fun u v ↦ u ≠ v ∧ dist (ω u) (ω v) < r
                      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [dist_comm]; exact h.2⟩⟩
                      loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

@[simp] theorem strictRGG_adj {V X : Type*} [PseudoMetricSpace X] (ω : V → X) (r : ℝ) (u v : V) :
    (strictRGG ω r).Adj u v ↔ u ≠ v ∧ dist (ω u) (ω v) < r := by rfl

theorem strictRGG_mono {V X : Type*} [PseudoMetricSpace X] (ω : V → X) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    strictRGG ω r₁ ≤ strictRGG ω r₂ :=
  fun _ _ h ↦ ⟨h.1, lt_of_lt_of_le h.2 hr⟩

/-- Euclidean edge length of an unordered edge `e : Sym2 V` under embedding `ω`. -/
noncomputable def edgeDist {V X : Type*} [PseudoMetricSpace X] (ω : V → X) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v ↦ dist (ω u) (ω v), fun u v ↦ dist_comm (ω u) (ω v)⟩ e

theorem edgeDist_def {V X : Type*} [PseudoMetricSpace X] (ω : V → X) (e : Sym2 V) :
    edgeDist ω e = Sym2.lift ⟨fun u v ↦ dist (ω u) (ω v), fun u v ↦ dist_comm (ω u) (ω v)⟩ e := by
  rfl

@[simp] theorem edgeDist_mk {V X : Type*} [PseudoMetricSpace X] (ω : V → X) (u v : V) :
    edgeDist ω s(u, v) = dist (ω u) (ω v) := by rfl

/-- Definition 1 (`def_one`): a Hamiltonian cycle `c` in `K_n` is a `(w, γ)`-bridged Hamiltonian
cycle wrt `G(r)` if every edge of `c` has length `< w` and the fraction of bridge edges (length
`≥ r`) in `c` is at most `γ`. -/
def IsBridgedHamiltonianCycle {n : ℕ} (ω : Fin n → EuclideanSpace ℝ (Fin 2)) (r w γ : ℝ)
    {v₀ : Fin n} (c : (⊤ : SimpleGraph (Fin n)).Walk v₀ v₀) : Prop :=
  c.IsHamiltonianCycle ∧
    (∀ e ∈ c.edgeSet, edgeDist ω e < w) ∧
    (({e ∈ c.edgeSet | r ≤ edgeDist ω e}.ncard : ℝ) / (n : ℝ)) ≤ γ

theorem isBridgedHamiltonianCycle_def {n : ℕ} (ω : Fin n → EuclideanSpace ℝ (Fin 2)) (r w γ : ℝ)
    {v₀ : Fin n} (c : (⊤ : SimpleGraph (Fin n)).Walk v₀ v₀) :
    IsBridgedHamiltonianCycle ω r w γ c =
      (c.IsHamiltonianCycle ∧
        (∀ e ∈ c.edgeSet, edgeDist ω e < w) ∧
        (({e ∈ c.edgeSet | r ≤ edgeDist ω e}.ncard : ℝ) / (n : ℝ)) ≤ γ) := by rfl

theorem isBridgedHamiltonianCycle_iff {n : ℕ} (ω : Fin n → EuclideanSpace ℝ (Fin 2)) (r w γ : ℝ)
    {v₀ : Fin n} (c : (⊤ : SimpleGraph (Fin n)).Walk v₀ v₀) :
    IsBridgedHamiltonianCycle ω r w γ c ↔
      c.IsHamiltonianCycle ∧
        (∀ e ∈ c.edgeSet, edgeDist ω e < w) ∧
        (({e ∈ c.edgeSet | r ≤ edgeDist ω e}.ncard : ℝ) / (n : ℝ)) ≤ γ := by rfl

theorem IsBridgedHamiltonianCycle.mono {n : ℕ} {ω : Fin n → EuclideanSpace ℝ (Fin 2)}
    {r₁ r₂ w₁ w₂ γ₁ γ₂ : ℝ} (hr : r₁ ≤ r₂) (hw : w₁ ≤ w₂) (hγ : γ₁ ≤ γ₂)
    {v₀ : Fin n} {c : (⊤ : SimpleGraph (Fin n)).Walk v₀ v₀}
    (hc : IsBridgedHamiltonianCycle ω r₁ w₁ γ₁ c) :
    IsBridgedHamiltonianCycle ω r₂ w₂ γ₂ c := by
  refine ⟨hc.1, fun e he ↦ lt_of_lt_of_le (hc.2.1 e he) hw, ?_⟩
  have hsub : {e ∈ c.edgeSet | r₂ ≤ edgeDist ω e} ⊆ {e ∈ c.edgeSet | r₁ ≤ edgeDist ω e} :=
    fun e ⟨he, h2⟩ ↦ ⟨he, le_trans hr h2⟩
  have hfin : {e ∈ c.edgeSet | r₁ ≤ edgeDist ω e}.Finite :=
    c.edges.finite_toSet.subset fun _ h ↦ h.1
  have hnc := Set.ncard_le_ncard hsub hfin
  exact le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hnc) (Nat.cast_nonneg n))
    (le_trans hc.2.2 hγ)

/-- Event `E(w, γ)` (wrt connectivity radius `r`) that there exists a `(w, γ)`-bridged Hamiltonian
cycle in `K_n`. -/
def bridgedHCEvent (n : ℕ) (r w γ : ℝ) : Set (Fin n → EuclideanSpace ℝ (Fin 2)) :=
  {ω | ∃ (v₀ : Fin n) (c : (⊤ : SimpleGraph (Fin n)).Walk v₀ v₀),
    IsBridgedHamiltonianCycle ω r w γ c}

theorem bridgedHCEvent_def (n : ℕ) (r w γ : ℝ) :
    bridgedHCEvent n r w γ =
      {ω | ∃ (v₀ : Fin n) (c : (⊤ : SimpleGraph (Fin n)).Walk v₀ v₀),
        IsBridgedHamiltonianCycle ω r w γ c} := by rfl

@[simp] theorem mem_bridgedHCEvent {n : ℕ} {r w γ : ℝ}
    {ω : Fin n → EuclideanSpace ℝ (Fin 2)} :
    ω ∈ bridgedHCEvent n r w γ ↔
      ∃ (v₀ : Fin n) (c : (⊤ : SimpleGraph (Fin n)).Walk v₀ v₀),
        IsBridgedHamiltonianCycle ω r w γ c := by rfl

theorem bridgedHCEvent_mono {n : ℕ} {r₁ r₂ w₁ w₂ γ₁ γ₂ : ℝ}
    (hr : r₁ ≤ r₂) (hw : w₁ ≤ w₂) (hγ : γ₁ ≤ γ₂) :
    bridgedHCEvent n r₁ w₁ γ₁ ⊆ bridgedHCEvent n r₂ w₂ γ₂ :=
  fun _ ⟨v₀, c, hc⟩ ↦ ⟨v₀, c, hc.mono hr hw hγ⟩

/-- Measurability of `bridgedHCEvent n r w γ` via finite decomposition over edge subsets. -/
theorem measurableSet_bridgedHCEvent (n : ℕ) (r w γ : ℝ) :
    MeasurableSet (bridgedHCEvent n r w γ) := by
  have hset : bridgedHCEvent n r w γ =
      ⋃ (E : Finset (Sym2 (Fin n))) (B : Finset (Sym2 (Fin n)))
        (_ : B ⊆ E) (_ : ((B.card : ℝ) / (n : ℝ)) ≤ γ)
        (_ : ∃ (v₀ : Fin n) (c : (⊤ : SimpleGraph (Fin n)).Walk v₀ v₀),
          c.IsHamiltonianCycle ∧ c.edges.toFinset = E),
        ((⋂ e ∈ E, {ω : Fin n → EuclideanSpace ℝ (Fin 2) | edgeDist ω e < w}) ∩
          (⋂ e ∈ E \ B, {ω : Fin n → EuclideanSpace ℝ (Fin 2) | edgeDist ω e < r})) := by
    ext ω
    simp only [mem_bridgedHCEvent, mem_iUnion, mem_inter_iff, mem_iInter, exists_prop]
    constructor
    · rintro ⟨v₀, c, hc, hw, hbr⟩
      let E := c.edges.toFinset
      have hsub_fin : {e ∈ c.edgeSet | r ≤ edgeDist ω e}.Finite :=
        c.edges.finite_toSet.subset fun _ h ↦ h.1
      let B := hsub_fin.toFinset
      have hBE : B ⊆ E := by
        intro e he
        rw [Set.Finite.mem_toFinset] at he
        exact List.mem_toFinset.mpr he.1
      have hnc : {e ∈ c.edgeSet | r ≤ edgeDist ω e}.ncard = B.card := by
        rw [← Set.ncard_coe_finset]
        congr 1; ext e
        simp [B]
      refine ⟨E, B, hBE, by rwa [← hnc], ⟨v₀, c, hc, rfl⟩, fun e he ↦ ?_, fun e he ↦ ?_⟩
      · exact hw e (List.mem_toFinset.mp he)
      · rw [Finset.mem_sdiff, Set.Finite.mem_toFinset] at he
        exact lt_of_not_ge fun hr_le ↦ he.2 ⟨List.mem_toFinset.mp he.1, hr_le⟩
    · rintro ⟨E, B, hBE, hγ_bd, ⟨v₀, c, hc, rfl⟩, hw_all, hr_nonbr⟩
      refine ⟨v₀, c, hc, fun e he ↦ hw_all e (List.mem_toFinset.mpr he), ?_⟩
      have hsub : {e ∈ c.edgeSet | r ≤ edgeDist ω e} ⊆ (B : Set (Sym2 (Fin n))) := by
        intro e ⟨he, hr_le⟩
        by_contra heB
        have he_diff : e ∈ c.edges.toFinset \ B :=
          Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr he, heB⟩
        exact absurd hr_le (not_le_of_gt (hr_nonbr e he_diff))
      have hnc : {e ∈ c.edgeSet | r ≤ edgeDist ω e}.ncard ≤ B.card := by
        simpa [Set.ncard_coe_finset] using Set.ncard_le_ncard hsub B.finite_toSet
      exact le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hnc) (Nat.cast_nonneg n)) hγ_bd
  rw [hset]
  refine MeasurableSet.iUnion fun E ↦ MeasurableSet.iUnion fun B ↦
    MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ ?_
  refine (Finset.measurableSet_biInter E fun e _ ↦ ?_).inter
    (Finset.measurableSet_biInter (E \ B) fun e _ ↦ ?_)
  · induction e using Sym2.ind with | _ u v =>
    simp only [edgeDist_mk]
    exact measurableSet_lt
      ((continuous_apply u).dist (continuous_apply v)).measurable measurable_const
  · induction e using Sym2.ind with | _ u v =>
    simp only [edgeDist_mk]
    exact measurableSet_lt
      ((continuous_apply u).dist (continuous_apply v)).measurable measurable_const

/-- One-dimensional half-open/closed cell interval partitioning `[-1/2, 1/2]` into `N` strips
of width `1 / N`. -/
noncomputable def cellInterval (N : ℕ) (i : Fin N) : Set ℝ :=
  if i.1 + 1 < N then
    Ico (-(1 / 2 : ℝ) + (i.1 : ℝ) / (N : ℝ)) (-(1 / 2 : ℝ) + ((i.1 : ℝ) + 1) / (N : ℝ))
  else
    Icc (-(1 / 2 : ℝ) + (i.1 : ℝ) / (N : ℝ)) (1 / 2 : ℝ)

theorem cellInterval_def (N : ℕ) (i : Fin N) :
    cellInterval N i =
      if i.1 + 1 < N then
        Ico (-(1 / 2 : ℝ) + (i.1 : ℝ) / (N : ℝ)) (-(1 / 2 : ℝ) + ((i.1 : ℝ) + 1) / (N : ℝ))
      else
        Icc (-(1 / 2 : ℝ) + (i.1 : ℝ) / (N : ℝ)) (1 / 2 : ℝ) := by rfl

theorem measurableSet_cellInterval (N : ℕ) (i : Fin N) : MeasurableSet (cellInterval N i) := by
  rw [cellInterval_def]; split_ifs <;> [exact measurableSet_Ico; exact measurableSet_Icc]

theorem cellInterval_subset_Icc (N : ℕ) (i : Fin N) :
    cellInterval N i ⊆ Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Fin.pos i)
  have hi_le : ((i.1 : ℝ) + 1) / (N : ℝ) ≤ 1 := by
    rw [div_le_one hN]; exact_mod_cast i.isLt
  have hi_nn : (0 : ℝ) ≤ (i.1 : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt hN)
  rw [cellInterval_def]
  split_ifs with h
  · intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x hx; exact ⟨by linarith [hx.1], hx.2⟩

theorem pairwiseDisjoint_cellInterval (N : ℕ) :
    Pairwise (fun i j : Fin N ↦ Disjoint (cellInterval N i) (cellInterval N j)) := by
  have hlt_disj : ∀ {a b : Fin N}, a < b → Disjoint (cellInterval N a) (cellInterval N b) := by
    intro a b hab
    have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Fin.pos b)
    have ha_lt : a.1 + 1 < N := lt_of_le_of_lt hab b.isLt
    have hab_le : ((a.1 : ℝ) + 1) / (N : ℝ) ≤ (b.1 : ℝ) / (N : ℝ) := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hN)
      exact_mod_cast hab
    rw [Set.disjoint_left]
    intro x hxa hxb
    have hx1 : x < -(1 / 2 : ℝ) + ((a.1 : ℝ) + 1) / (N : ℝ) := by
      rw [cellInterval_def, ite_eq_left_iff.mpr (fun h ↦ absurd ha_lt h)] at hxa
      exact hxa.2
    have hx2 : -(1 / 2 : ℝ) + (b.1 : ℝ) / (N : ℝ) ≤ x := by
      rw [cellInterval_def] at hxb; split_ifs at hxb <;> exact hxb.1
    linarith
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt_disj h
  · exact (hlt_disj h).symm

theorem iUnion_cellInterval {N : ℕ} (hN : 0 < N) :
    (⋃ i : Fin N, cellInterval N i) = Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ) := by
  refine Subset.antisymm (iUnion_subset fun i ↦ cellInterval_subset_Icc N i) ?_
  intro x hx
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  by_cases hx1 : x = 1 / 2
  · subst hx1
    refine mem_iUnion.mpr ⟨⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩, ?_⟩
    rw [cellInterval_def, ite_eq_right_iff.mpr (fun h ↦ by simp [Nat.sub_add_cancel hN] at h)]
    refine ⟨?_, le_rfl⟩
    have : ((N - 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 := by
      rw [div_le_one hNpos]; exact_mod_cast Nat.sub_le N 1
    linarith
  · have hlt : x < 1 / 2 := lt_of_le_of_ne hx.2 hx1
    have hk_nn : 0 ≤ (x + 1 / 2) * N := mul_nonneg (by linarith [hx.1]) (le_of_lt hNpos)
    have hk_lt : (x + 1 / 2) * N < N := by nlinarith
    let k : ℕ := Nat.floor ((x + 1 / 2) * N)
    have hkN : k < N := by exact_mod_cast (Nat.floor_le hk_nn).trans_lt hk_lt
    refine mem_iUnion.mpr ⟨⟨k, hkN⟩, ?_⟩
    have hlo : (k : ℝ) ≤ (x + 1 / 2) * N := Nat.floor_le hk_nn
    have hhi : (x + 1 / 2) * N < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlo' : -(1 / 2 : ℝ) + (k : ℝ) / (N : ℝ) ≤ x := by
      have := (div_le_iff₀ hNpos).mpr hlo; linarith
    have hhi' : x < -(1 / 2 : ℝ) + ((k : ℝ) + 1) / (N : ℝ) := by
      have := (lt_div_iff₀ hNpos).mpr hhi; linarith
    rw [cellInterval_def]
    split_ifs
    · exact ⟨hlo', hhi'⟩
    · exact ⟨hlo', hx.2⟩

/-- Measurable $t \times t$ square cell ($t = 1/N$) indexed by `(i, j) : Fin N × Fin N` tiling
`centeredUnitSquare`. -/
def squareCell (N : ℕ) (ij : Fin N × Fin N) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ cellInterval N ij.1 ∧ p 1 ∈ cellInterval N ij.2}

theorem squareCell_def (N : ℕ) (ij : Fin N × Fin N) :
    squareCell N ij = {p | p 0 ∈ cellInterval N ij.1 ∧ p 1 ∈ cellInterval N ij.2} := by rfl

theorem measurableSet_squareCell (N : ℕ) (ij : Fin N × Fin N) :
    MeasurableSet (squareCell N ij) :=
  ((measurableSet_cellInterval N ij.1).preimage
    (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable).inter
    ((measurableSet_cellInterval N ij.2).preimage
      (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable)

theorem squareCell_subset_centeredUnitSquare (N : ℕ) (ij : Fin N × Fin N) :
    squareCell N ij ⊆ centeredUnitSquare := fun p ⟨hp0, hp1⟩ ↦
  (mem_centeredUnitSquare_iff p).mpr
    ⟨cellInterval_subset_Icc N ij.1 hp0, cellInterval_subset_Icc N ij.2 hp1⟩

theorem pairwiseDisjoint_squareCell (N : ℕ) :
    Pairwise (fun u v : Fin N × Fin N ↦ Disjoint (squareCell N u) (squareCell N v)) := by
  intro u v huv
  rw [Set.disjoint_left]
  intro p hpu hpv
  by_cases h1 : u.1 = v.1
  · have h2 : u.2 ≠ v.2 := fun h ↦ huv (Prod.ext h1 h)
    exact Set.disjoint_left.mp (pairwiseDisjoint_cellInterval N h2) hpu.2 hpv.2
  · exact Set.disjoint_left.mp (pairwiseDisjoint_cellInterval N h1) hpu.1 hpv.1

theorem iUnion_squareCell {N : ℕ} (hN : 0 < N) :
    (⋃ ij : Fin N × Fin N, squareCell N ij) = centeredUnitSquare := by
  refine Subset.antisymm (iUnion_subset fun ij ↦ squareCell_subset_centeredUnitSquare N ij) ?_
  intro p hp
  rw [mem_centeredUnitSquare_iff] at hp
  have h0 := hp.1; rw [← iUnion_cellInterval hN, mem_iUnion] at h0
  have h1 := hp.2; rw [← iUnion_cellInterval hN, mem_iUnion] at h1
  obtain ⟨i, hi⟩ := h0; obtain ⟨j, hj⟩ := h1
  exact mem_iUnion.mpr ⟨(i, j), hi, hj⟩

theorem volume_squareCell (N : ℕ) (ij : Fin N × Fin N) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) (squareCell N ij) =
      ENNReal.ofReal ((1 / (N : ℝ)) ^ 2) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Fin.pos ij.1)
  have hclose_iv : ∀ i : Fin N,
      Ioo (-(1 / 2 : ℝ) + (i.1 : ℝ) / (N : ℝ)) (-(1 / 2 : ℝ) + ((i.1 : ℝ) + 1) / (N : ℝ)) ⊆
        cellInterval N i ∧
      cellInterval N i ⊆
        Icc (-(1 / 2 : ℝ) + (i.1 : ℝ) / (N : ℝ)) (-(1 / 2 : ℝ) + ((i.1 : ℝ) + 1) / (N : ℝ)) := by
    intro i
    rw [cellInterval_def]
    split_ifs with h
    · exact ⟨Ioo_subset_Ico_self, Ico_subset_Icc_self⟩
    · have hi1 : i.1 + 1 = N := by omega
      have hhi : -(1 / 2 : ℝ) + ((i.1 : ℝ) + 1) / (N : ℝ) = 1 / 2 := by
        have : ((i.1 : ℝ) + 1) / (N : ℝ) = 1 := by
          rw [div_eq_one_iff_eq (ne_of_gt hN)]; exact_mod_cast hi1
        linarith
      rw [hhi]; exact ⟨Ioo_subset_Icc_self, Subset.rfl⟩
  have hsub_in : {p : EuclideanSpace ℝ (Fin 2) |
      p 0 ∈ Ioo (-(1 / 2 : ℝ) + (ij.1.1 : ℝ) / (N : ℝ))
        (-(1 / 2 : ℝ) + ((ij.1.1 : ℝ) + 1) / (N : ℝ)) ∧
      p 1 ∈ Ioo (-(1 / 2 : ℝ) + (ij.2.1 : ℝ) / (N : ℝ))
        (-(1 / 2 : ℝ) + ((ij.2.1 : ℝ) + 1) / (N : ℝ))} ⊆ squareCell N ij :=
    fun p ⟨h0, h1⟩ ↦ ⟨(hclose_iv ij.1).1 h0, (hclose_iv ij.2).1 h1⟩
  have hsub_out : squareCell N ij ⊆ {p : EuclideanSpace ℝ (Fin 2) |
      p 0 ∈ Icc (-(1 / 2 : ℝ) + (ij.1.1 : ℝ) / (N : ℝ))
        (-(1 / 2 : ℝ) + ((ij.1.1 : ℝ) + 1) / (N : ℝ)) ∧
      p 1 ∈ Icc (-(1 / 2 : ℝ) + (ij.2.1 : ℝ) / (N : ℝ))
        (-(1 / 2 : ℝ) + ((ij.2.1 : ℝ) + 1) / (N : ℝ))} :=
    fun p ⟨h0, h1⟩ ↦ ⟨(hclose_iv ij.1).2 h0, (hclose_iv ij.2).2 h1⟩
  have hvol_out : (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      {p : EuclideanSpace ℝ (Fin 2) |
        p 0 ∈ Icc (-(1 / 2 : ℝ) + (ij.1.1 : ℝ) / (N : ℝ))
          (-(1 / 2 : ℝ) + ((ij.1.1 : ℝ) + 1) / (N : ℝ)) ∧
        p 1 ∈ Icc (-(1 / 2 : ℝ) + (ij.2.1 : ℝ) / (N : ℝ))
          (-(1 / 2 : ℝ) + ((ij.2.1 : ℝ) + 1) / (N : ℝ))} =
      ENNReal.ofReal ((1 / (N : ℝ)) ^ 2) := by
    rw [volume_box_eq]
    have hdiff : ∀ k : ℕ, (-(1 / 2 : ℝ) + ((k : ℝ) + 1) / (N : ℝ)) -
        (-(1 / 2 : ℝ) + (k : ℝ) / (N : ℝ)) = 1 / (N : ℝ) := fun k ↦ by ring
    rw [hdiff ij.1.1, hdiff ij.2.1, ← ENNReal.ofReal_mul (by positivity), sq]
  have hvol_in : (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      {p : EuclideanSpace ℝ (Fin 2) |
        p 0 ∈ Ioo (-(1 / 2 : ℝ) + (ij.1.1 : ℝ) / (N : ℝ))
          (-(1 / 2 : ℝ) + ((ij.1.1 : ℝ) + 1) / (N : ℝ)) ∧
        p 1 ∈ Ioo (-(1 / 2 : ℝ) + (ij.2.1 : ℝ) / (N : ℝ))
          (-(1 / 2 : ℝ) + ((ij.2.1 : ℝ) + 1) / (N : ℝ))} =
      ENNReal.ofReal ((1 / (N : ℝ)) ^ 2) := by
    let rect : Set (Fin 2 → ℝ) := univ.pi fun k ↦
      if k = 0 then
        Ioo (-(1 / 2 : ℝ) + (ij.1.1 : ℝ) / (N : ℝ)) (-(1 / 2 : ℝ) + ((ij.1.1 : ℝ) + 1) / (N : ℝ))
      else
        Ioo (-(1 / 2 : ℝ) + (ij.2.1 : ℝ) / (N : ℝ)) (-(1 / 2 : ℝ) + ((ij.2.1 : ℝ) + 1) / (N : ℝ))
    have hpre : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' rect =
        {p : EuclideanSpace ℝ (Fin 2) |
          p 0 ∈ Ioo (-(1 / 2 : ℝ) + (ij.1.1 : ℝ) / (N : ℝ))
            (-(1 / 2 : ℝ) + ((ij.1.1 : ℝ) + 1) / (N : ℝ)) ∧
          p 1 ∈ Ioo (-(1 / 2 : ℝ) + (ij.2.1 : ℝ) / (N : ℝ))
            (-(1 / 2 : ℝ) + ((ij.2.1 : ℝ) + 1) / (N : ℝ))} := by
      ext p; simp [rect, Fin.forall_fin_two]
    have hm : MeasurableSet rect :=
      MeasurableSet.univ_pi fun i ↦ by split_ifs <;> exact measurableSet_Ioo
    rw [← hpre,
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
        hm.nullMeasurableSet]
    change (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) rect = _
    rw [Measure.pi_pi]
    simp only [Fin.prod_univ_two, ↓reduceIte, Fin.isValue, one_ne_zero, Real.volume_Ioo]
    have hdiff : ∀ k : ℕ, (-(1 / 2 : ℝ) + ((k : ℝ) + 1) / (N : ℝ)) -
        (-(1 / 2 : ℝ) + (k : ℝ) / (N : ℝ)) = 1 / (N : ℝ) := fun k ↦ by ring
    rw [hdiff ij.1.1, hdiff ij.2.1, ← ENNReal.ofReal_mul (by positivity), sq]
  exact le_antisymm ((measure_mono hsub_out).trans (le_of_eq hvol_out))
    ((le_of_eq hvol_in.symm).trans (measure_mono hsub_in))

theorem uniformSquareMeasure_real_squareCell (N : ℕ) (ij : Fin N × Fin N) :
    (uniformSquareMeasure 1).real (squareCell N ij) = (1 / (N : ℝ)) ^ 2 := by
  rw [measureReal_def, uniformSquareMeasure_one_eq_restrict,
    Measure.restrict_apply (measurableSet_squareCell N ij),
    inter_eq_left.mpr (squareCell_subset_centeredUnitSquare N ij), volume_squareCell,
    ENNReal.toReal_ofReal (sq_nonneg _)]

theorem dist_le_of_mem_squareCell {N : ℕ} {ij : Fin N × Fin N}
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ squareCell N ij) (hy : y ∈ squareCell N ij) :
    dist x y ≤ Real.sqrt 2 * (1 / (N : ℝ)) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Fin.pos ij.1)
  have hcoord : ∀ (i : Fin N) (a b : ℝ),
      a ∈ cellInterval N i → b ∈ cellInterval N i → |a - b| ≤ 1 / (N : ℝ) := by
    intro i a b ha hb
    have hsub : ∀ z ∈ cellInterval N i,
        z ∈ Icc (-(1 / 2 : ℝ) + (i.1 : ℝ) / (N : ℝ))
          (-(1 / 2 : ℝ) + ((i.1 : ℝ) + 1) / (N : ℝ)) := by
      intro z hz
      rw [cellInterval_def] at hz
      split_ifs at hz with h
      · exact Ico_subset_Icc_self hz
      · have hi1 : i.1 + 1 = N := by omega
        have hhi : -(1 / 2 : ℝ) + ((i.1 : ℝ) + 1) / (N : ℝ) = 1 / 2 := by
          have : ((i.1 : ℝ) + 1) / (N : ℝ) = 1 := by
            rw [div_eq_one_iff_eq (ne_of_gt hN)]; exact_mod_cast hi1
          linarith
        rw [hhi]; exact hz
    obtain ⟨ha1, ha2⟩ := hsub a ha
    obtain ⟨hb1, hb2⟩ := hsub b hb
    rw [abs_le]
    have hdiff : ((i.1 : ℝ) + 1) / (N : ℝ) - (i.1 : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by ring
    constructor <;> linarith
  have h0 := hcoord ij.1 (x 0) (y 0) hx.1 hy.1
  have h1 := hcoord ij.2 (x 1) (y 1) hx.2 hy.2
  rw [EuclideanSpace.dist_eq]
  have hsq : Real.sqrt (dist (x 0) (y 0) ^ 2 + dist (x 1) (y 1) ^ 2) ≤
      Real.sqrt (2 * (1 / (N : ℝ)) ^ 2) := by
    refine Real.sqrt_le_sqrt ?_
    simp only [Real.dist_eq, sq_abs]
    have hs0 : (x 0 - y 0) ^ 2 ≤ (1 / (N : ℝ)) ^ 2 := by
      rw [← sq_abs (x 0 - y 0)]
      exact pow_le_pow_left₀ (abs_nonneg _) h0 2
    have hs1 : (x 1 - y 1) ^ 2 ≤ (1 / (N : ℝ)) ^ 2 := by
      rw [← sq_abs (x 1 - y 1)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    linarith
  simp only [Fin.sum_univ_two]
  refine hsq.trans_eq ?_
  rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (by positivity)]

theorem dist_le_of_adj_squareCell {N : ℕ} {u v : Fin N × Fin N}
    (hadj : |(u.1 : ℤ) - (v.1 : ℤ)| ≤ 1 ∧ |(u.2 : ℤ) - (v.2 : ℤ)| ≤ 1)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ squareCell N u) (hy : y ∈ squareCell N v) :
    dist x y ≤ 2 * Real.sqrt 2 * (1 / (N : ℝ)) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Fin.pos u.1)
  have hcoord : ∀ (i j : Fin N) (a b : ℝ), |(i : ℤ) - (j : ℤ)| ≤ 1 →
      a ∈ cellInterval N i → b ∈ cellInterval N j → |a - b| ≤ 2 / (N : ℝ) := by
    intro i j a b hij ha hb
    have hsub : ∀ (k : Fin N) z, z ∈ cellInterval N k →
        -(1 / 2 : ℝ) + (k.1 : ℝ) / (N : ℝ) ≤ z ∧
          z ≤ -(1 / 2 : ℝ) + ((k.1 : ℝ) + 1) / (N : ℝ) := by
      intro k z hz
      rw [cellInterval_def] at hz
      split_ifs at hz with h
      · exact Ico_subset_Icc_self hz
      · have hk1 : k.1 + 1 = N := by omega
        have hhi : -(1 / 2 : ℝ) + ((k.1 : ℝ) + 1) / (N : ℝ) = 1 / 2 := by
          have : ((k.1 : ℝ) + 1) / (N : ℝ) = 1 := by
            rw [div_eq_one_iff_eq (ne_of_gt hN)]; exact_mod_cast hk1
          linarith
        rw [hhi]; exact hz
    obtain ⟨ha1, ha2⟩ := hsub i a ha
    obtain ⟨hb1, hb2⟩ := hsub j b hb
    have hij_r : |(i.1 : ℝ) - (j.1 : ℝ)| ≤ 1 := by exact_mod_cast hij
    obtain ⟨h1, h2⟩ := abs_le.mp hij_r
    rw [abs_le]
    have hdiv1 : ((i.1 : ℝ) + 1 - (j.1 : ℝ)) / (N : ℝ) ≤ 2 / (N : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hN)
    have hdiv2 : ((j.1 : ℝ) + 1 - (i.1 : ℝ)) / (N : ℝ) ≤ 2 / (N : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hN)
    constructor <;> linarith [show ((i.1 : ℝ) + 1) / (N : ℝ) - (j.1 : ℝ) / (N : ℝ) =
      ((i.1 : ℝ) + 1 - (j.1 : ℝ)) / (N : ℝ) from by ring,
      show ((j.1 : ℝ) + 1) / (N : ℝ) - (i.1 : ℝ) / (N : ℝ) =
      ((j.1 : ℝ) + 1 - (i.1 : ℝ)) / (N : ℝ) from by ring]
  have h0 := hcoord u.1 v.1 (x 0) (y 0) hadj.1 hx.1 hy.1
  have h1 := hcoord u.2 v.2 (x 1) (y 1) hadj.2 hx.2 hy.2
  rw [EuclideanSpace.dist_eq]
  have hsq : Real.sqrt (dist (x 0) (y 0) ^ 2 + dist (x 1) (y 1) ^ 2) ≤
      Real.sqrt (2 * (2 / (N : ℝ)) ^ 2) := by
    refine Real.sqrt_le_sqrt ?_
    simp only [Real.dist_eq, sq_abs]
    have hs0 : (x 0 - y 0) ^ 2 ≤ (2 / (N : ℝ)) ^ 2 := by
      rw [← sq_abs (x 0 - y 0)]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
    have hs1 : (x 1 - y 1) ^ 2 ≤ (2 / (N : ℝ)) ^ 2 := by
      rw [← sq_abs (x 1 - y 1)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    linarith
  simp only [Fin.sum_univ_two]
  refine hsq.trans_eq ?_
  rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (by positivity)]
  ring

/-- Number of nodes of configuration `ω` landing in cell `ij`. -/
noncomputable def cellNodeCount {n N : ℕ} (ω : Fin n → EuclideanSpace ℝ (Fin 2))
    (ij : Fin N × Fin N) : ℕ :=
  Set.ncard {i : Fin n | ω i ∈ squareCell N ij}

theorem cellNodeCount_def {n N : ℕ} (ω : Fin n → EuclideanSpace ℝ (Fin 2))
    (ij : Fin N × Fin N) :
    cellNodeCount ω ij = Set.ncard {i : Fin n | ω i ∈ squareCell N ij} := by rfl

theorem cellNodeCount_eq_card_filter {n N : ℕ} (ω : Fin n → EuclideanSpace ℝ (Fin 2))
    (ij : Fin N × Fin N) [DecidablePred (· ∈ squareCell N ij)] :
    cellNodeCount ω ij = (Finset.univ.filter (fun i : Fin n ↦ ω i ∈ squareCell N ij)).card := by
  rw [cellNodeCount_def, ← Set.ncard_coe_finset]
  congr 1; ext i; simp

/-- Boolean indicator of whether cell `ij` is dense (`≥ L` nodes). -/
noncomputable def isDenseCell {n N : ℕ} (L : ℕ) (ω : Fin n → EuclideanSpace ℝ (Fin 2))
    (ij : Fin N × Fin N) : Bool :=
  decide (L ≤ cellNodeCount ω ij)

theorem isDenseCell_def {n N : ℕ} (L : ℕ) (ω : Fin n → EuclideanSpace ℝ (Fin 2))
    (ij : Fin N × Fin N) :
    isDenseCell L ω ij = decide (L ≤ cellNodeCount ω ij) := by rfl

/-- Sparse cell event `E(ij)` that cell `ij` contains strictly fewer than `L` nodes. -/
def sparseCellEvent (n N L : ℕ) (ij : Fin N × Fin N) :
    Set (Fin n → EuclideanSpace ℝ (Fin 2)) :=
  {ω | cellNodeCount ω ij < L}

theorem sparseCellEvent_def (n N L : ℕ) (ij : Fin N × Fin N) :
    sparseCellEvent n N L ij = {ω | cellNodeCount ω ij < L} := by rfl

@[simp] theorem mem_sparseCellEvent {n N L : ℕ} {ij : Fin N × Fin N}
    {ω : Fin n → EuclideanSpace ℝ (Fin 2)} :
    ω ∈ sparseCellEvent n N L ij ↔ cellNodeCount ω ij < L := by rfl

theorem isDenseCell_eq_false_iff {n N L : ℕ} (ω : Fin n → EuclideanSpace ℝ (Fin 2))
    (ij : Fin N × Fin N) :
    isDenseCell L ω ij = false ↔ ω ∈ sparseCellEvent n N L ij := by
  rw [isDenseCell_def, decide_eq_false_iff_not, not_le, mem_sparseCellEvent]

theorem isDenseCell_eq_true_iff {n N L : ℕ} (ω : Fin n → EuclideanSpace ℝ (Fin 2))
    (ij : Fin N × Fin N) :
    isDenseCell L ω ij = true ↔ L ≤ cellNodeCount ω ij := by
  rw [isDenseCell_def, decide_eq_true_iff]

theorem measurable_cellNodeCount (n N : ℕ) (ij : Fin N × Fin N) :
    Measurable (fun ω : Fin n → EuclideanSpace ℝ (Fin 2) ↦ cellNodeCount ω ij) := by
  have heq : (fun ω : Fin n → EuclideanSpace ℝ (Fin 2) ↦ cellNodeCount ω ij) =
      fun ω ↦ ∑ i : Fin n, (squareCell N ij).indicator (fun _ ↦ (1 : ℕ)) (ω i) := by
    ext ω
    classical
    rw [cellNodeCount_eq_card_filter, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Set.indicator_apply]
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  exact (measurable_const.indicator (measurableSet_squareCell N ij)).comp (measurable_pi_apply i)

theorem measurableSet_sparseCellEvent (n N L : ℕ) (ij : Fin N × Fin N) :
    MeasurableSet (sparseCellEvent n N L ij) :=
  measurableSet_lt (measurable_cellNodeCount n N ij) measurable_const

/-- Sequence `θ_n := (1 / ε₁) * (log n + α * log (log n) + ω_n)` from (3.1) / Appendix. -/
noncomputable def thetaSeq (ε₁ α : ℝ) (ω : ℕ → ℝ) (n : ℕ) : ℝ :=
  (Real.log n + α * Real.log (Real.log n) + ω n) / ε₁

theorem thetaSeq_def (ε₁ α : ℝ) (ω : ℕ → ℝ) (n : ℕ) :
    thetaSeq ε₁ α ω n = (Real.log n + α * Real.log (Real.log n) + ω n) / ε₁ := by rfl

end Papers.arxiv_2112_05641
