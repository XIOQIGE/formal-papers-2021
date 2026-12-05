module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdolreza Tahmasebi Birgani, Mohammad
   Sadegh Asgari, "(p, q)-Frame measures on LCA groups: Perturbations and construction",
   arXiv:2103.14993, https://arxiv.org/abs/2103.14993, DOI:
   https://doi.org/10.1016/j.jmaa.2021.125183. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_14993.Defs
public import Papers.arxiv_2103_14993.SupportAndLp

import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Characterization, Construction, and Measure Transformations for `(p, q)`-Frame Measures

This module formalizes Section 3.1 (`pro3.1` through `pro3.12`) of `arXiv:2103.14993`:

* Proposition 3.1 (`pro3.1`): local finiteness on compacts and `σ`-finiteness (metrizable or
  connected-dual) for `(p, q)`-Bessel measures of a nonzero finite regular Borel measure.
* Proposition 3.2 (`pro3.2`): finite Borel measures on `G` and `Ĝ` form a `(p, q)`-Bessel pair.
* Theorems 3.3, 3.4, 3.6 and Corollary 3.5 (`thm3.3`, `thm3.4`, `cor3.5`, `thm3.6`): invariance
  under Dirac convolution on `G` and `Ĝ` and stability under convolution on `Ĝ`.
* Theorems 3.7, 3.8 and Corollary 3.9 (`thm3.7`, `thm3.8`, `cor3.9`): stability under bounded
  positive Radon-Nikodym weights on `G` and `Ĝ` with quantitative frame-bound estimates.
* Theorem 3.10 (`thm3.10`) and Proposition 3.12 (`pro3.12`): preservation under disjoint-support
  decomposition `μ + lam` and measure restriction `μ.restrict E`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Pointwise

namespace Papers.arxiv_2103_14993

/-! ### Private `L^p`, measurability, and density helpers -/

section PrivateHelpers

private theorem cont_aesm {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {ν : Measure X} {F : X → ℂ} (hF : Continuous F) :
    AEStronglyMeasurable F ν :=
  hF.stronglyMeasurable.aestronglyMeasurable

private theorem eLpNorm_rpow_eq_lintegral_rpow {X : Type*} [MeasurableSpace X] {m : Measure X}
    {p q : ℝ} (hp : 1 < p) {f : X → ℂ} (hf : AEStronglyMeasurable f m) :
    eLpNorm f (ENNReal.ofReal p) m ^ q = (∫⁻ x, ‖f x‖ₑ ^ p ∂m) ^ (q / p) := by
  have hp0 : (0 : ℝ) < p := by linarith
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_ne_zero_iff.2 hp0)
    ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul,
    one_div_mul_eq_div]

private theorem aesm_of_comp_inv {α : Type*} [MeasurableSpace α] {μ : Measure α} {m n : α → α}
    (hm : Measurable m) (hn : Measurable n) (hnm : ∀ x, n (m x) = x) (hmn : ∀ x, m (n x) = x)
    {g : α → ℂ} (hg : AEStronglyMeasurable (g ∘ m) μ) : AEStronglyMeasurable g (μ.map m) := by
  have hqmp : QuasiMeasurePreserving n (μ.map m) μ :=
    ⟨hn.aemeasurable, by rw [Measure.map_map hn hm, show n ∘ m = id from funext hnm,
      Measure.map_id]⟩
  simpa [Function.comp_def, hmn] using hg.comp_quasiMeasurePreserving hqmp

private theorem memLp_map_iff {α : Type*} [MeasurableSpace α] {μ : Measure α} {m n : α → α}
    (hm : Measurable m) (hn : Measurable n) (hnm : ∀ x, n (m x) = x) (hmn : ∀ x, m (n x) = x)
    {p : ℝ≥0∞} {g : α → ℂ} :
    MemLp g p (μ.map m) ↔ MemLp (g ∘ m) p μ := by
  simp only [memLp_iff]
  refine ⟨fun hg ↦ ?_, fun hf ↦ ?_⟩
  · rwa [← eLpNorm_map_measure (memLp_iff.2 hg).aestronglyMeasurable hm.aemeasurable]
  · have hga := aesm_of_comp_inv hm hn hnm hmn (memLp_iff.2 hf).aestronglyMeasurable
    rwa [eLpNorm_map_measure hga hm.aemeasurable]

private theorem eLpNorm_mul_unitary {α : Type*} [MeasurableSpace α] {m : Measure α}
    {p : ℝ≥0∞} {u : α → ℂ} (hu : AEStronglyMeasurable u m) (hnorm : ∀ x, ‖u x‖ = 1)
    (f : α → ℂ) :
    (MemLp (fun x ↦ u x * f x) p m ↔ MemLp f p m) ∧
      eLpNorm (fun x ↦ u x * f x) p m = eLpNorm f p m := by
  have haesm : AEStronglyMeasurable (fun x ↦ u x * f x) m ↔ AEStronglyMeasurable f m := by
    refine ⟨fun h ↦ (hu.star.mul h).congr (.of_forall fun x ↦ ?_), fun h ↦ hu.mul h⟩
    have hux : star (u x) * u x = 1 := by
      have h2 := Complex.conj_mul' (u x)
      rw [hnorm] at h2
      simpa [RCLike.star_def] using h2
    dsimp only [Pi.mul_apply, Pi.star_apply]
    rw [← mul_assoc, hux, one_mul]
  have heq : eLpNorm (fun x ↦ u x * f x) p m = eLpNorm f p m := by
    by_cases hf : AEStronglyMeasurable f m
    · exact eLpNorm_congr_norm_ae (hu.mul hf) hf
        (.of_forall fun x ↦ by rw [norm_mul, hnorm, one_mul])
    · have h1 : eLpNorm (fun x ↦ u x * f x) p m = ⊤ := by
        by_contra hlt
        exact hf (haesm.1 (memLp_iff.2 (lt_top_iff_ne_top.2 hlt)).aestronglyMeasurable)
      have h2 : eLpNorm f p m = ⊤ := by
        by_contra hlt
        exact hf (memLp_iff.2 (lt_top_iff_ne_top.2 hlt)).aestronglyMeasurable
      rw [h1, h2]
  exact ⟨by simp only [memLp_iff, heq], heq⟩

private theorem memLp_iff_of_eLpNorm_bounds {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {m₁ : Measure α} {m₂ : Measure β} {p₁ p₂ : ℝ≥0∞} {q c C : ℝ}
    (hq0 : 0 < q) (hc : 0 < c) {f : α → ℂ} {g : β → ℂ}
    (haesm : AEStronglyMeasurable f m₁ ↔ AEStronglyMeasurable g m₂)
    (hbounds : AEStronglyMeasurable f m₁ →
      ENNReal.ofReal c * eLpNorm f p₁ m₁ ^ q ≤ eLpNorm g p₂ m₂ ^ q ∧
      eLpNorm g p₂ m₂ ^ q ≤ ENNReal.ofReal C * eLpNorm f p₁ m₁ ^ q) :
    MemLp f p₁ m₁ ↔ MemLp g p₂ m₂ := by
  simp only [memLp_iff]
  refine ⟨fun hf ↦ (ENNReal.rpow_lt_top_iff_of_pos hq0).1 ?_, fun hg ↦ ?_⟩
  · exact (hbounds (memLp_iff.2 hf).aestronglyMeasurable).2.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.rpow_lt_top_of_nonneg hq0.le hf.ne))
  · have hlow := (hbounds (haesm.2 (memLp_iff.2 hg).aestronglyMeasurable)).1
    refine (ENNReal.rpow_lt_top_iff_of_pos hq0).1 (lt_of_not_ge fun htop ↦ ?_)
    rw [top_le_iff.1 htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne'] at hlow
    exact absurd hlow (not_le_of_gt (ENNReal.rpow_lt_top_of_nonneg hq0.le hg.ne))

private theorem sigmaCompactSpace_of_connected_locallyCompact {H : Type*} [CommGroup H]
    [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [ConnectedSpace H] :
    SigmaCompactSpace H := by
  obtain ⟨K, hKc, hK1⟩ := exists_compact_mem_nhds (1 : H)
  let U : Set H := interior K ∩ (interior K)⁻¹
  have hU_open : IsOpen U := isOpen_interior.inter isOpen_interior.inv
  have h1U : (1 : H) ∈ U := ⟨mem_interior_iff_mem_nhds.2 hK1, by
    simpa using mem_interior_iff_mem_nhds.2 hK1⟩
  let G₀ : Subgroup H := Subgroup.closure U
  have hG₀_open : IsOpen (G₀ : Set H) := isOpen_iff_forall_mem_open.2 fun x hx ↦
    ⟨(fun y : H ↦ x⁻¹ * y) ⁻¹' U, fun y hy ↦ by
      simpa using G₀.mul_mem hx (Subgroup.subset_closure hy),
      hU_open.preimage (continuous_const_mul x⁻¹), by simpa using h1U⟩
  have hG₀_univ : (G₀ : Set H) = Set.univ :=
    IsClopen.eq_univ ⟨G₀.isClosed_of_isOpen hG₀_open, hG₀_open⟩ ⟨1, G₀.one_mem⟩
  let K₀ : Set H := K ∪ K⁻¹
  have hK₀_comp : IsCompact K₀ := hKc.union hKc.inv
  have hK₀_inv : ∀ k ∈ K₀, k⁻¹ ∈ K₀ := by
    rintro k (hk | hk) <;> [exact Or.inr (by simpa using hk); exact Or.inl (by simpa using hk)]
  let P : ℕ → Set H := Nat.rec {1} (fun _ S ↦ S * K₀)
  have hP_comp : ∀ n : ℕ, IsCompact (P n) := fun n ↦ by
    induction n with
    | zero => exact isCompact_singleton
    | succ _ ih => exact ih.mul hK₀_comp
  have hP_mul : ∀ n m : ℕ, ∀ x ∈ P m, ∀ y ∈ P n, x * y ∈ P (m + n) := by
    intro n; induction n with
    | zero => intro m x hx y hy; rwa [mem_singleton_iff.1 hy, mul_one, add_zero]
    | succ n ih =>
      rintro m x hx y ⟨y', hy', k, hk, rfl⟩
      rw [← mul_assoc, Nat.add_succ]; exact ⟨x * y', ih m x hx y' hy', k, hk, rfl⟩
  have hP_inv : ∀ n : ℕ, ∀ x ∈ P n, x⁻¹ ∈ P n := fun n ↦ by
    induction n with
    | zero => intro x hx; rw [mem_singleton_iff.1 hx, inv_one]; rfl
    | succ n ih =>
      rintro x ⟨y, hy, k, hk, rfl⟩; rw [mul_inv_rev, mul_comm]
      exact ⟨y⁻¹, ih y hy, k⁻¹, hK₀_inv k hk, rfl⟩
  have h_sub : (G₀ : Set H) ⊆ ⋃ n : ℕ, P n := fun x hx ↦ by
    change x ∈ Subgroup.closure U at hx
    induction hx using Subgroup.closure_induction with
    | mem u hu => exact mem_iUnion.2 ⟨1, ⟨1, rfl, u, Or.inl (interior_subset hu.1), one_mul u⟩⟩
    | one => exact mem_iUnion.2 ⟨0, rfl⟩
    | mul _ _ _ _ ihx ihy =>
      rcases mem_iUnion.1 ihx with ⟨m, hm⟩; rcases mem_iUnion.1 ihy with ⟨n, hn⟩
      exact mem_iUnion.2 ⟨m + n, hP_mul n m _ hm _ hn⟩
    | inv _ _ ihx =>
      rcases mem_iUnion.1 ihx with ⟨n, hn⟩; exact mem_iUnion.2 ⟨n, hP_inv n _ hn⟩
  exact ⟨⟨P, hP_comp, eq_univ_of_univ_subset (hG₀_univ ▸ h_sub)⟩⟩

end PrivateHelpers

section GroupScope

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G]
  [MeasurableSpace (PontryaginDual (Multiplicative G))]

/-! ### Proposition 3.1: Local finiteness and `σ`-finiteness of `(p, q)`-Bessel measures -/

section Proposition3_1

/-- **Proposition 3.1 (`pro3.1`, compact upper bound)**: if `ν` is a `(p, q)`-Bessel measure
for a nonzero finite regular Borel measure `μ` on `G`, then `ν(K)` is bounded by a finite real
constant on every compact subset `K ⊆ Ĝ`. -/
theorem exists_bound_of_isCompact_of_isPQBesselMeasureWith [T2Space G]
    [BorelSpace G] [BorelSpace (PontryaginDual (Multiplicative G))] {p q B : ℝ} {μ : Measure G}
    [IsFiniteMeasure μ] [μ.Regular] (hμ : μ ≠ 0)
    {ν : Measure (PontryaginDual (Multiplicative G))} (hν : IsPQBesselMeasureWith p q B μ ν)
    (K : Set (PontryaginDual (Multiplicative G))) (hK : IsCompact K) :
    ∃ C_K : ℝ, ν K ≤ ENNReal.ofReal C_K := by
  rcases isPQBesselMeasureWith_iff.1 hν with ⟨hp, hq, hB, hbound⟩
  have hq0 : (0 : ℝ) < q := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  have hμ_pos : 0 < (μ Set.univ).toReal :=
    ENNReal.toReal_pos (Measure.measure_univ_pos.2 hμ).ne' (measure_lt_top μ Set.univ).ne
  let δ : ℝ := (μ Set.univ).toReal / 2
  have hδ : 0 < δ := half_pos hμ_pos
  have hfs_one : fourierStieltjes μ 1 = ((μ Set.univ).toReal : ℂ) := by
    rw [fourierStieltjes_def]
    simp only [charPairing_one, star_one, integral_const, mul_one, Measure.real_def,
      Complex.real_smul]
  have hfs_cont : Continuous (fourierStieltjes μ) := by
    rw [show fourierStieltjes μ = fourierTransform μ (fun _ ↦ (1 : ℂ)) from
      funext fun γ ↦ (fourierTransform_one_eq_fourierStieltjes μ γ).symm]
    exact continuous_fourierTransform (integrable_const (1 : ℂ))
  let V : Set (PontryaginDual (Multiplicative G)) := {γ | δ < ‖fourierStieltjes μ γ‖}
  have hV_open : IsOpen V := isOpen_lt continuous_const hfs_cont.norm
  have h1V : (1 : PontryaginDual (Multiplicative G)) ∈ V := by
    change δ < ‖fourierStieltjes μ 1‖
    rw [hfs_one, Complex.norm_real, Real.norm_of_nonneg hμ_pos.le]
    dsimp only [δ]; linarith
  let M : ℝ := B * (μ Set.univ).toReal ^ (q / p) / δ ^ q
  have h_nbhd : ∀ ξ : PontryaginDual (Multiplicative G),
      ν ((fun γ ↦ ξ⁻¹ * γ) ⁻¹' V) ≤ ENNReal.ofReal M := fun ξ ↦ by
    let fξ : G → ℂ := fun y ↦ charPairing y ξ
    have hfξ_unit := eLpNorm_mul_unitary (p := ENNReal.ofReal p) (m := μ)
      (continuous_charPairing_left ξ).aestronglyMeasurable
      (fun y ↦ norm_charPairing y ξ) (fun _ ↦ 1)
    have hfξ_mem : MemLp fξ (ENNReal.ofReal p) μ := by
      simpa [fξ] using hfξ_unit.1.2 (memLp_const (1 : ℂ))
    obtain ⟨hhat_mem, hhat_le⟩ := hbound fξ hfξ_mem
    have hhat_eq : ∀ γ, fourierTransform μ fξ γ = fourierStieltjes μ (ξ⁻¹ * γ) := fun γ ↦ by
      rw [fourierTransform_def, fourierStieltjes_def]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only [fξ]; rw [charPairing_mul, charPairing_inv, star_mul', star_star, mul_comm]
    have hfp : eLpNorm fξ (ENNReal.ofReal p) μ ^ q = (μ Set.univ) ^ (q / p) := by
      have h1 : eLpNorm fξ (ENNReal.ofReal p) μ = μ Set.univ ^ (1 / p) := by
        simpa [fξ, ENNReal.toReal_ofReal hp0.le] using hfξ_unit.2.trans
          (eLpNorm_const (1 : ℂ) (ENNReal.ofReal_ne_zero_iff.2 hp0) hμ)
      rw [h1, ← ENNReal.rpow_mul, one_div_mul_eq_div]
    let Uξ : Set (PontryaginDual (Multiplicative G)) := (fun γ ↦ ξ⁻¹ * γ) ⁻¹' V
    have hUξ_meas : MeasurableSet Uξ :=
      (hV_open.preimage (continuous_const_mul ξ⁻¹)).measurableSet
    have h_low : ENNReal.ofReal (δ ^ q) * ν Uξ ≤
        eLpNorm (fourierTransform μ fξ) (ENNReal.ofReal q) ν ^ q := by
      rw [eLpNorm_ofReal_rpow_eq_lintegral hq hhat_mem.aestronglyMeasurable]
      calc ENNReal.ofReal (δ ^ q) * ν Uξ
        _ = ∫⁻ _ in Uξ, ENNReal.ofReal (δ ^ q) ∂ν := (setLIntegral_const Uξ _).symm
        _ ≤ ∫⁻ γ in Uξ, ‖fourierTransform μ fξ γ‖ₑ ^ q ∂ν :=
            setLIntegral_mono' hUξ_meas fun γ hγ ↦ by
              rw [hhat_eq γ, ← ENNReal.ofReal_rpow_of_pos hδ]
              exact ENNReal.rpow_le_rpow
                (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hγ.le) hq0.le
        _ ≤ ∫⁻ γ, ‖fourierTransform μ fξ γ‖ₑ ^ q ∂ν := setLIntegral_le_lintegral Uξ _
    have hδq_pos : 0 < δ ^ q := Real.rpow_pos_of_pos hδ q
    rw [ENNReal.ofReal_div_of_pos hδq_pos, ENNReal.le_div_iff_mul_le
      (.inl (ENNReal.ofReal_pos.2 hδq_pos).ne') (.inl ENNReal.ofReal_ne_top), mul_comm]
    refine h_low.trans (hhat_le.trans_eq ?_)
    rw [hfp]; nth_rw 1 [← ENNReal.ofReal_toReal (measure_lt_top μ Set.univ).ne]
    rw [ENNReal.ofReal_rpow_of_pos hμ_pos, ← ENNReal.ofReal_mul hB.le]
  obtain ⟨s, _, hs_fin, hs_cov⟩ := hK.elim_finite_subcover_image
    (fun ξ _ ↦ hV_open.preimage (continuous_const_mul ξ⁻¹))
    (fun ξ hξ ↦ mem_biUnion hξ (by simpa using h1V))
  let t := hs_fin.toFinset
  refine ⟨(t.card : ℝ) * M, ?_⟩
  calc ν K
    _ ≤ ν (⋃ ξ ∈ t, (fun γ ↦ ξ⁻¹ * γ) ⁻¹' V) := measure_mono <|
        hs_cov.trans (iUnion₂_mono' fun ξ hξ ↦ ⟨ξ, hs_fin.mem_toFinset.2 hξ, Subset.rfl⟩)
    _ ≤ ∑ ξ ∈ t, ν ((fun γ ↦ ξ⁻¹ * γ) ⁻¹' V) := measure_biUnion_finset_le t _
    _ ≤ ∑ _ξ ∈ t, ENNReal.ofReal M := Finset.sum_le_sum fun ξ _ ↦ h_nbhd ξ
    _ = ENNReal.ofReal ((t.card : ℝ) * M) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

/-- **Proposition 3.1 (`pro3.1`, local finiteness)**: any `(p, q)`-Bessel measure `ν` for a
nonzero finite regular Borel measure `μ` is finite on compact sets. -/
theorem isFiniteMeasureOnCompacts_of_isPQBesselMeasureWith [T2Space G]
    [BorelSpace G] [BorelSpace (PontryaginDual (Multiplicative G))] {p q B : ℝ} {μ : Measure G}
    [IsFiniteMeasure μ] [μ.Regular] (hμ : μ ≠ 0)
    {ν : Measure (PontryaginDual (Multiplicative G))} (hν : IsPQBesselMeasureWith p q B μ ν) :
    IsFiniteMeasureOnCompacts ν where
  lt_top_of_isCompact K hK :=
    let ⟨_, hCK⟩ := exists_bound_of_isCompact_of_isPQBesselMeasureWith hμ hν K hK
    hCK.trans_lt ENNReal.ofReal_lt_top

/-- **Proposition 3.1 (`pro3.1`, `σ`-finiteness on metrizable LCA groups)**: any `(p, q)`-Bessel
measure `ν` for a nonzero finite Borel measure `μ` on a `σ`-compact metrizable LCA group `G` is
`σ`-finite. -/
theorem sigmaFinite_of_isPQBesselMeasureWith [IsTopologicalAddGroup G] [T2Space G]
    [SigmaCompactSpace G] [TopologicalSpace.MetrizableSpace G]
    [BorelSpace G] [BorelSpace (PontryaginDual (Multiplicative G))] {p q B : ℝ} {μ : Measure G}
    [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {ν : Measure (PontryaginDual (Multiplicative G))} (hν : IsPQBesselMeasureWith p q B μ ν) :
    SigmaFinite ν := by
  have : IsFiniteMeasureOnCompacts ν := isFiniteMeasureOnCompacts_of_isPQBesselMeasureWith hμ hν
  have : SigmaCompactSpace (PontryaginDual (Multiplicative G)) :=
    sigmaCompactSpace_pontryaginDual G
  infer_instance

/-- **Proposition 3.1 (`pro3.1`, connected dual)**: if `Ĝ` is connected (without assuming
metrizability of `G`), any `(p, q)`-Bessel measure `ν` for a nonzero finite regular Borel
measure `μ` is `σ`-finite. -/
theorem sigmaFinite_of_isPQBesselMeasureWith_of_connectedSpace [IsTopologicalAddGroup G]
    [T2Space G] [LocallyCompactSpace G] [BorelSpace G]
    [BorelSpace (PontryaginDual (Multiplicative G))]
    [ConnectedSpace (PontryaginDual (Multiplicative G))] {p q B : ℝ} {μ : Measure G}
    [IsFiniteMeasure μ] [μ.Regular] (hμ : μ ≠ 0)
    {ν : Measure (PontryaginDual (Multiplicative G))} (hν : IsPQBesselMeasureWith p q B μ ν) :
    SigmaFinite ν := by
  have : IsFiniteMeasureOnCompacts ν := isFiniteMeasureOnCompacts_of_isPQBesselMeasureWith hμ hν
  have : LocallyCompactSpace (Multiplicative G) :=
    (multiplicativeHomeomorph G).symm.isClosedEmbedding.locallyCompactSpace
  have : SigmaCompactSpace (PontryaginDual (Multiplicative G)) :=
    sigmaCompactSpace_of_connected_locallyCompact
  infer_instance

/-- Existence-quantified form of Proposition 3.1 (`pro3.1`). -/
theorem isFiniteMeasureOnCompacts_of_isPQBesselMeasure [T2Space G]
    [BorelSpace G] [BorelSpace (PontryaginDual (Multiplicative G))] {p q : ℝ} {μ : Measure G}
    [IsFiniteMeasure μ] [μ.Regular] (hμ : μ ≠ 0)
    {ν : Measure (PontryaginDual (Multiplicative G))} (hν : IsPQBesselMeasure p q μ ν) :
    IsFiniteMeasureOnCompacts ν :=
  let ⟨_, hB⟩ := isPQBesselMeasure_iff.1 hν
  isFiniteMeasureOnCompacts_of_isPQBesselMeasureWith hμ hB

/-- `σ`-finiteness form of Proposition 3.1 (`pro3.1`) for `IsPQBesselMeasure`. -/
theorem sigmaFinite_of_isPQBesselMeasure [IsTopologicalAddGroup G] [T2Space G]
    [SigmaCompactSpace G] [TopologicalSpace.MetrizableSpace G]
    [BorelSpace G] [BorelSpace (PontryaginDual (Multiplicative G))] {p q : ℝ} {μ : Measure G}
    [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {ν : Measure (PontryaginDual (Multiplicative G))} (hν : IsPQBesselMeasure p q μ ν) :
    SigmaFinite ν :=
  let ⟨_, hB⟩ := isPQBesselMeasure_iff.1 hν
  sigmaFinite_of_isPQBesselMeasureWith hμ hB

end Proposition3_1

/-! ### Proposition 3.2: Finite Borel measures form `(p, q)`-Bessel pairs -/

section Proposition3_2

/-- **Proposition 3.2 (`pro3.2`, explicit Bessel bound)**: a finite regular Borel measure `μ` on
`G` and a finite Borel measure `ν` on `Ĝ` form a `(p, q)`-Bessel pair. -/
theorem isPQBesselMeasureWith_of_isFiniteMeasure [T2Space G]
    [BorelSpace G] [BorelSpace (PontryaginDual (Multiplicative G))] {p q : ℝ} (hp : 1 < p)
    (hq : 1 < q) (μ : Measure G) [IsFiniteMeasure μ] [μ.Regular]
    (ν : Measure (PontryaginDual (Multiplicative G))) [IsFiniteMeasure ν] :
    IsPQBesselMeasureWith p q
      (max 1 ((ν Set.univ).toReal * (μ Set.univ).toReal ^ (q / p.conjExponent))) μ ν := by
  let p' : ℝ := p.conjExponent
  let B : ℝ := max 1 ((ν Set.univ).toReal * (μ Set.univ).toReal ^ (q / p'))
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hpq : p.HolderConjugate p' := Real.HolderConjugate.conjExponent hp
  have hq0 : 0 ≤ q := by linarith
  refine isPQBesselMeasureWith_of_lintegral hp hq hB
    (fun f hf ↦ cont_aesm (continuous_fourierTransform (integrable_of_memLp_of_one_lt hp hf)))
    fun f hf ↦ ?_
  have hf_int : Integrable f μ := integrable_of_memLp_of_one_lt hp hf
  have hpt : ∀ γ, ‖fourierTransform μ f γ‖ₑ ≤ ∫⁻ x, ‖f x‖ₑ ∂μ := fun γ ↦ by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hf_int, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_fourierTransform_le μ f γ)
  have hholder : ∫⁻ x, ‖f x‖ₑ ∂μ ≤
      (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p) * (μ Set.univ) ^ (1 / p') := by
    simpa using ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hf.aestronglyMeasurable.eNorm
      (aemeasurable_const (b := (1 : ℝ≥0∞)))
  have hpow : ∀ γ, ‖fourierTransform μ f γ‖ₑ ^ q ≤
      (μ Set.univ) ^ (q / p') * (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (q / p) := fun γ ↦ by
    calc ‖fourierTransform μ f γ‖ₑ ^ q
      _ ≤ ((∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p) * (μ Set.univ) ^ (1 / p')) ^ q :=
          ENNReal.rpow_le_rpow ((hpt γ).trans hholder) hq0
      _ = (μ Set.univ) ^ (q / p') * (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (q / p) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq0, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            one_div_mul_eq_div, one_div_mul_eq_div, mul_comm]
  calc ∫⁻ γ, ‖fourierTransform μ f γ‖ₑ ^ q ∂ν
    _ ≤ ∫⁻ _γ, (μ Set.univ) ^ (q / p') * (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (q / p) ∂ν :=
        lintegral_mono hpow
    _ = (ν Set.univ * (μ Set.univ) ^ (q / p')) * (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (q / p) := by
        rw [lintegral_const, mul_comm _ (ν Set.univ), mul_assoc]
    _ ≤ ENNReal.ofReal B * (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (q / p) := by
        gcongr
        rw [← ENNReal.ofReal_toReal (measure_lt_top ν Set.univ).ne,
          ← ENNReal.ofReal_toReal (measure_lt_top μ Set.univ).ne,
          ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
            (div_nonneg hq0 hpq.symm.pos.le), ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_le_ofReal (le_max_right _ _)

/-- **Proposition 3.2 (`pro3.2`)**: any two finite Borel measures `μ` on `G` and `ν` on `Ĝ`
satisfy `IsPQBesselMeasure p q μ ν` for all `1 < p, q`. -/
theorem isPQBesselMeasure_of_isFiniteMeasure [T2Space G]
    [SigmaCompactSpace G] [TopologicalSpace.MetrizableSpace G]
    [BorelSpace G] [BorelSpace (PontryaginDual (Multiplicative G))] {p q : ℝ} (hp : 1 < p)
    (hq : 1 < q) (μ : Measure G) [IsFiniteMeasure μ]
    (ν : Measure (PontryaginDual (Multiplicative G))) [IsFiniteMeasure ν] :
    IsPQBesselMeasure p q μ ν :=
  (isPQBesselMeasure_iff).2 ⟨_, isPQBesselMeasureWith_of_isFiniteMeasure hp hq μ ν⟩

end Proposition3_2

/-! ### Theorems 3.3, 3.4, 3.6 and Corollary 3.5: Convolutions with Dirac and finite measures -/

section ConvolutionTransformations

private theorem isPQFrameMeasureWith_dirac_conv [IsTopologicalAddGroup G]
    [SecondCountableTopology G] [BorelSpace G] [BorelSpace (PontryaginDual (Multiplicative G))]
    {p q A B : ℝ} {μ : Measure G} [SFinite μ] {ν : Measure (PontryaginDual (Multiplicative G))}
    (x : G) (h : IsPQFrameMeasureWith p q A B μ ν) :
    IsPQFrameMeasureWith p q A B (Measure.dirac x ∗ μ) ν := by
  rcases isPQFrameMeasureWith_iff.1 h with ⟨hp, hq, hA, hAB, hframe⟩
  have hm : Measurable (fun y : G ↦ x + y) := measurable_const_add x
  have hn : Measurable (fun y : G ↦ y - x) := measurable_sub_const x
  have hconv : Measure.dirac x ∗ μ = μ.map (fun y ↦ x + y) := Measure.dirac_conv x μ
  refine isPQFrameMeasureWith_iff.2 ⟨hp, hq, hA, hAB, fun g hg ↦ ?_⟩
  let f : G → ℂ := fun y ↦ g (x + y)
  have hf : MemLp f (ENNReal.ofReal p) μ :=
    (memLp_map_iff hm hn (add_sub_cancel_left x) (add_sub_cancel x)).1 (hconv ▸ hg)
  have hnorm_g : eLpNorm g (ENNReal.ofReal p) (Measure.dirac x ∗ μ) =
      eLpNorm f (ENNReal.ofReal p) μ :=
    hconv ▸ eLpNorm_map_measure (hconv ▸ hg.aestronglyMeasurable) hm.aemeasurable
  have hft : fourierTransform (Measure.dirac x ∗ μ) g =
      fun γ ↦ star (charPairing x γ) * fourierTransform μ f γ := funext fun γ ↦ by
    rw [fourierTransform_def, hconv, integral_map hm.aemeasurable ((hconv ▸
      hg.aestronglyMeasurable).mul (continuous_charPairing_left γ).star.aestronglyMeasurable)]
    simp only [charPairing_add, star_mul']
    rw [show (fun y ↦ g (x + y) * (star (charPairing x γ) * star (charPairing y γ))) =
      fun y ↦ star (charPairing x γ) * (f y * star (charPairing y γ)) from funext fun _ ↦ by ring,
      integral_const_mul, ← fourierTransform_def]
  have hunit := eLpNorm_mul_unitary (p := ENNReal.ofReal q) (m := ν)
    (u := fun γ ↦ star (charPairing x γ))
    (continuous_charPairing_right x).star.aestronglyMeasurable
    (fun γ ↦ by rw [norm_star, norm_charPairing]) (fourierTransform μ f)
  obtain ⟨hmem, hA_le, hB_le⟩ := hframe f hf
  rw [hft, hnorm_g]
  exact ⟨hunit.1.2 hmem, by rwa [hunit.2], by rwa [hunit.2]⟩

/-- **Theorem 3.3 (`thm3.3`)**: `(p, q)`-frame bounds are preserved under convolution with a
Dirac measure on `G`. -/
theorem isPQFrameMeasureWith_dirac_conv_iff [IsTopologicalAddGroup G] [SecondCountableTopology G]
    [BorelSpace G] [BorelSpace (PontryaginDual (Multiplicative G))] {p q A B : ℝ} {μ : Measure G}
    [SFinite μ] {ν : Measure (PontryaginDual (Multiplicative G))} (x : G) :
    IsPQFrameMeasureWith p q A B μ ν ↔ IsPQFrameMeasureWith p q A B (Measure.dirac x ∗ μ) ν := by
  refine ⟨isPQFrameMeasureWith_dirac_conv x, fun h ↦ ?_⟩
  have : SFinite (Measure.dirac x ∗ μ) := by rw [Measure.dirac_conv]; infer_instance
  have h' := isPQFrameMeasureWith_dirac_conv (-x) h
  rwa [← Measure.conv_assoc, Measure.dirac_conv_dirac, neg_add_cancel,
    Measure.dirac_zero_conv] at h'

/-- Existence-quantified form of Theorem 3.3 (`thm3.3`). -/
theorem isPQFrameMeasure_dirac_conv_iff [IsTopologicalAddGroup G] [SecondCountableTopology G]
    [BorelSpace G] [BorelSpace (PontryaginDual (Multiplicative G))] {p q : ℝ} {μ : Measure G}
    [SFinite μ] {ν : Measure (PontryaginDual (Multiplicative G))} (x : G) :
    IsPQFrameMeasure p q μ ν ↔ IsPQFrameMeasure p q (Measure.dirac x ∗ μ) ν := by
  simp only [isPQFrameMeasure_iff, isPQFrameMeasureWith_dirac_conv_iff x]

private theorem isPQFrameMeasureWith_dirac_mconv [LocallyCompactSpace G]
    [SigmaCompactSpace G] [TopologicalSpace.MetrizableSpace G] [BorelSpace G]
    [BorelSpace (PontryaginDual (Multiplicative G))] {p q A B : ℝ} {μ : Measure G}
    {ν : Measure (PontryaginDual (Multiplicative G))} [SFinite ν]
    (ω : PontryaginDual (Multiplicative G)) (h : IsPQFrameMeasureWith p q A B μ ν) :
    IsPQFrameMeasureWith p q A B μ (Measure.dirac ω ∗ₘ ν) := by
  have : PolishSpace (PontryaginDual (Multiplicative G)) := polishSpace_pontryaginDual G
  rcases isPQFrameMeasureWith_iff.1 h with ⟨hp, hq, hA, hAB, hframe⟩
  have hm : Measurable (fun γ : PontryaginDual (Multiplicative G) ↦ ω * γ) :=
    measurable_const_mul ω
  have hn : Measurable (fun γ : PontryaginDual (Multiplicative G) ↦ ω⁻¹ * γ) :=
    measurable_const_mul ω⁻¹
  have hconv : Measure.dirac ω ∗ₘ ν = ν.map (fun γ ↦ ω * γ) := Measure.dirac_mconv ω ν
  refine isPQFrameMeasureWith_iff.2 ⟨hp, hq, hA, hAB, fun f hf ↦ ?_⟩
  let g : G → ℂ := fun x ↦ star (charPairing x ω) * f x
  have hunit := eLpNorm_mul_unitary (p := ENNReal.ofReal p) (m := μ)
    (u := fun x ↦ star (charPairing x ω))
    (continuous_charPairing_left ω).star.aestronglyMeasurable
    (fun x ↦ by rw [norm_star, norm_charPairing]) f
  obtain ⟨hres_mem, hA_le, hB_le⟩ := hframe g (hunit.1.2 hf)
  have hcomp : fourierTransform μ f ∘ (fun γ ↦ ω * γ) = fourierTransform μ g :=
    funext fun γ ↦ (fourierTransform_mul_inv_char μ f ω γ).symm
  have hmem : MemLp (fourierTransform μ f) (ENNReal.ofReal q) (Measure.dirac ω ∗ₘ ν) := by
    rw [hconv, memLp_map_iff hm hn (inv_mul_cancel_left ω) (mul_inv_cancel_left ω), hcomp]
    exact hres_mem
  have hel : eLpNorm (fourierTransform μ f) (ENNReal.ofReal q) (Measure.dirac ω ∗ₘ ν) =
      eLpNorm (fourierTransform μ g) (ENNReal.ofReal q) ν := by
    rw [hconv, eLpNorm_map_measure (hconv ▸ hmem.aestronglyMeasurable) hm.aemeasurable, hcomp]
  dsimp only [g] at hA_le hB_le
  exact ⟨hmem, by rw [hel, ← hunit.2]; exact hA_le, by rw [hel, ← hunit.2]; exact hB_le⟩

private theorem isPQFrameMeasureWith_zero_measure {p q A B : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hA : 0 < A) (hAB : A ≤ B) (ρ : Measure (PontryaginDual (Multiplicative G))) :
    IsPQFrameMeasureWith p q A B (0 : Measure G) ρ := by
  refine isPQFrameMeasureWith_iff.2 ⟨hp, hq, hA, hAB, fun f _ ↦ ?_⟩
  have hft : fourierTransform (0 : Measure G) f = 0 := funext fun γ ↦ by
    rw [fourierTransform_def, integral_zero_measure]; rfl
  have hmem : MemLp (fourierTransform (0 : Measure G) f) (ENNReal.ofReal q) ρ := by
    rw [hft, memLp_iff, eLpNorm_zero]; exact ENNReal.zero_lt_top
  have hq0 : 0 < q := by linarith
  refine ⟨hmem, ?_, ?_⟩
  · rw [eLpNorm_measure_zero, ENNReal.zero_rpow_of_pos hq0, mul_zero]; exact zero_le
  · rw [hft, eLpNorm_zero, ENNReal.zero_rpow_of_pos hq0, eLpNorm_measure_zero,
      ENNReal.zero_rpow_of_pos hq0, mul_zero]

private theorem sfinite_of_isPQFrameMeasureWith_dirac_mconv {p q A B : ℝ} {μ : Measure G}
    [IsFiniteMeasure μ] (hμ : μ ≠ 0) {ν : Measure (PontryaginDual (Multiplicative G))}
    (ω : PontryaginDual (Multiplicative G))
    (h : IsPQFrameMeasureWith p q A B μ (Measure.dirac ω ∗ₘ ν)) : SFinite ν := by
  by_contra hns
  have hzero : Measure.dirac ω ∗ₘ ν = 0 := by
    change Measure.map (fun p : _ × _ ↦ p.1 * p.2) ((Measure.dirac ω).prod ν) = 0
    rw [Measure.prod_eq_zero_of_not_sfinite hns, Measure.map_zero]
  rcases isPQFrameMeasureWith_iff.1 h with ⟨hp, hq, hA, _, hframe⟩
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  obtain ⟨_, hlow, _⟩ := hframe (fun _ ↦ (1 : ℂ)) (memLp_const 1)
  rw [hzero, eLpNorm_measure_zero, ENNReal.zero_rpow_of_pos hq0, nonpos_iff_eq_zero,
    mul_eq_zero] at hlow
  rcases hlow with hA0 | hf0
  · exact (ENNReal.ofReal_pos.2 hA).ne' hA0
  · rw [ENNReal.rpow_eq_zero_iff] at hf0
    rcases hf0 with ⟨hf0', _⟩ | ⟨_, hneg⟩
    · rw [eLpNorm_const (1 : ℂ) (ENNReal.ofReal_pos.2 hp0).ne' hμ, eNorm_one, one_mul,
        ENNReal.rpow_eq_zero_iff] at hf0'
      rcases hf0' with ⟨hμ0, _⟩ | ⟨_, hneg2⟩
      · exact hμ (Measure.measure_univ_eq_zero.1 hμ0)
      · exact absurd hneg2 (not_lt_of_gt (one_div_pos.2 (ENNReal.toReal_pos
          (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top)))
    · linarith

/-- **Theorem 3.4 (`thm3.4`)**: `(p, q)`-frame bounds are preserved under convolution with a
Dirac measure on `Ĝ`. -/
theorem isPQFrameMeasureWith_dirac_mconv_iff [IsTopologicalAddGroup G] [T2Space G]
    [LocallyCompactSpace G] [SigmaCompactSpace G] [TopologicalSpace.MetrizableSpace G]
    [BorelSpace G] [BorelSpace (PontryaginDual (Multiplicative G))] {p q A B : ℝ} {μ : Measure G}
    [IsFiniteMeasure μ] {ν : Measure (PontryaginDual (Multiplicative G))}
    (ω : PontryaginDual (Multiplicative G)) :
    IsPQFrameMeasureWith p q A B μ ν ↔ IsPQFrameMeasureWith p q A B μ (Measure.dirac ω ∗ₘ ν) := by
  have : PolishSpace (PontryaginDual (Multiplicative G)) := polishSpace_pontryaginDual G
  by_cases hμ : μ = 0
  · subst hμ
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    · have h' := isPQFrameMeasureWith_iff.1 h
      exact isPQFrameMeasureWith_zero_measure h'.1 h'.2.1 h'.2.2.1 h'.2.2.2.1 _
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have : SigmaFinite ν := sigmaFinite_of_isPQBesselMeasureWith hμ h.toBessel
      exact isPQFrameMeasureWith_dirac_mconv ω h
    · have : SFinite ν := sfinite_of_isPQFrameMeasureWith_dirac_mconv hμ ω h
      have : SFinite (Measure.dirac ω ∗ₘ ν) := by rw [Measure.dirac_mconv]; infer_instance
      have h' := isPQFrameMeasureWith_dirac_mconv ω⁻¹ h
      rwa [← Measure.mconv_assoc, Measure.dirac_mconv_dirac, inv_mul_cancel,
        Measure.dirac_one_mconv] at h'

/-- Existence-quantified form of Theorem 3.4 (`thm3.4`). -/
theorem isPQFrameMeasure_dirac_mconv_iff [IsTopologicalAddGroup G] [T2Space G]
    [LocallyCompactSpace G] [SigmaCompactSpace G] [TopologicalSpace.MetrizableSpace G]
    [BorelSpace G] [BorelSpace (PontryaginDual (Multiplicative G))] {p q : ℝ} {μ : Measure G}
    [IsFiniteMeasure μ] {ν : Measure (PontryaginDual (Multiplicative G))}
    (ω : PontryaginDual (Multiplicative G)) :
    IsPQFrameMeasure p q μ ν ↔ IsPQFrameMeasure p q μ (Measure.dirac ω ∗ₘ ν) := by
  rw [isPQFrameMeasure_iff, isPQFrameMeasure_iff]
  exact exists₂_congr fun _ _ ↦ isPQFrameMeasureWith_dirac_mconv_iff ω

/-- **Corollary 3.5 (`cor3.5`)**: `(p, q)`-frame bounds are preserved under simultaneous Dirac
convolutions on `G` and `Ĝ`. -/
theorem isPQFrameMeasureWith_dirac_conv_mconv_iff [IsTopologicalAddGroup G] [T2Space G]
    [LocallyCompactSpace G] [SigmaCompactSpace G] [TopologicalSpace.MetrizableSpace G]
    [BorelSpace G] [BorelSpace (PontryaginDual (Multiplicative G))] {p q A B : ℝ} {μ : Measure G}
    [IsFiniteMeasure μ] {ν : Measure (PontryaginDual (Multiplicative G))} (x : G)
    (ω : PontryaginDual (Multiplicative G)) :
    IsPQFrameMeasureWith p q A B μ ν ↔
      IsPQFrameMeasureWith p q A B (Measure.dirac x ∗ μ) (Measure.dirac ω ∗ₘ ν) := by
  have : IsFiniteMeasure (Measure.dirac x ∗ μ) := by rw [Measure.dirac_conv]; infer_instance
  exact (isPQFrameMeasureWith_dirac_conv_iff x).trans (isPQFrameMeasureWith_dirac_mconv_iff ω)

/-- Existence-quantified form of Corollary 3.5 (`cor3.5`). -/
theorem isPQFrameMeasure_dirac_conv_mconv_iff [IsTopologicalAddGroup G] [T2Space G]
    [LocallyCompactSpace G] [SigmaCompactSpace G] [TopologicalSpace.MetrizableSpace G]
    [BorelSpace G] [BorelSpace (PontryaginDual (Multiplicative G))] {p q : ℝ} {μ : Measure G}
    [IsFiniteMeasure μ] {ν : Measure (PontryaginDual (Multiplicative G))} (x : G)
    (ω : PontryaginDual (Multiplicative G)) :
    IsPQFrameMeasure p q μ ν ↔
      IsPQFrameMeasure p q (Measure.dirac x ∗ μ) (Measure.dirac ω ∗ₘ ν) := by
  have : IsFiniteMeasure (Measure.dirac x ∗ μ) := by rw [Measure.dirac_conv]; infer_instance
  exact (isPQFrameMeasure_dirac_conv_iff x).trans (isPQFrameMeasure_dirac_mconv_iff ω)

/-- **Theorem 3.6 (`thm3.6`)**: convolution on `Ĝ` with a nonzero finite Borel measure `ρ`
preserves `(p, q)`-frame measures with bounds `A * (ρ univ).toReal` and `B * (ρ univ).toReal`. -/
theorem isPQFrameMeasureWith_mconv [IsTopologicalAddGroup G] [T2Space G] [LocallyCompactSpace G]
    [SigmaCompactSpace G] [TopologicalSpace.MetrizableSpace G] [BorelSpace G]
    [BorelSpace (PontryaginDual (Multiplicative G))] {p q A B : ℝ} {μ : Measure G}
    [IsFiniteMeasure μ] {ν ρ : Measure (PontryaginDual (Multiplicative G))}
    [IsFiniteMeasure ρ] (hρ : ρ ≠ 0) (hν : IsPQFrameMeasureWith p q A B μ ν) :
    IsPQFrameMeasureWith p q (A * (ρ Set.univ).toReal) (B * (ρ Set.univ).toReal) μ (ν ∗ₘ ρ) := by
  rcases isPQFrameMeasureWith_iff.1 hν with ⟨hp, hq, hA, hAB, _⟩
  have hρ_pos : 0 < (ρ Set.univ).toReal :=
    ENNReal.toReal_pos (Measure.measure_univ_pos.2 hρ).ne' (measure_lt_top ρ Set.univ).ne
  by_cases hμ : μ = 0
  · rw [hμ]
    refine isPQFrameMeasureWith_iff.2 ⟨hp, hq, mul_pos hA hρ_pos,
      mul_le_mul_of_nonneg_right hAB hρ_pos.le, fun f _ ↦ ?_⟩
    have hft : fourierTransform (0 : Measure G) f = 0 := funext fun γ ↦ by
      rw [fourierTransform_def, integral_zero_measure]; rfl
    have hmem : MemLp (fourierTransform (0 : Measure G) f) (ENNReal.ofReal q) (ν ∗ₘ ρ) := by
      rw [hft, memLp_iff, eLpNorm_zero]
      exact ENNReal.zero_lt_top
    have hq0 : 0 < q := by linarith
    refine ⟨hmem, ?_, ?_⟩
    · rw [eLpNorm_measure_zero, ENNReal.zero_rpow_of_pos hq0, mul_zero]
      exact zero_le
    · rw [hft, eLpNorm_zero, ENNReal.zero_rpow_of_pos hq0, eLpNorm_measure_zero,
        ENNReal.zero_rpow_of_pos hq0, mul_zero]
  · have : SigmaFinite ν := sigmaFinite_of_isPQBesselMeasureWith hμ hν.toBessel
    have : PolishSpace (PontryaginDual (Multiplicative G)) := polishSpace_pontryaginDual G
    have haesm : ∀ (m : Measure (PontryaginDual (Multiplicative G))) (g : G → ℂ),
        MemLp g (ENNReal.ofReal p) μ → AEStronglyMeasurable (fourierTransform μ g) m :=
      fun _ g hg ↦ cont_aesm (continuous_fourierTransform (integrable_of_memLp_of_one_lt hp hg))
    rw [isPQFrameMeasureWith_iff_lintegral hp hq (mul_pos hA hρ_pos)
      (mul_le_mul_of_nonneg_right hAB hρ_pos.le) (haesm (ν ∗ₘ ρ))]
    intro f hf
    have hmeas_F : Measurable (fun γ ↦ ‖fourierTransform μ f γ‖ₑ ^ q) :=
      ((continuous_eNorm.comp (continuous_fourierTransform
        (integrable_of_memLp_of_one_lt hp hf))).measurable).pow_const q
    have hint_mconv : ∫⁻ z, ‖fourierTransform μ f z‖ₑ ^ q ∂(ν ∗ₘ ρ) =
        ∫⁻ ω, ∫⁻ γ, ‖fourierTransform μ f (ω * γ)‖ₑ ^ q ∂ν ∂ρ := by
      rw [Measure.mconv_comm ν ρ, Measure.lintegral_mconv hmeas_F]
    have hω_bound : ∀ ω : PontryaginDual (Multiplicative G),
        ENNReal.ofReal A * (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (q / p) ≤
          ∫⁻ γ, ‖fourierTransform μ f (ω * γ)‖ₑ ^ q ∂ν ∧
        ∫⁻ γ, ‖fourierTransform μ f (ω * γ)‖ₑ ^ q ∂ν ≤
          ENNReal.ofReal B * (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (q / p) := fun ω ↦ by
      let fω : G → ℂ := fun x ↦ star (charPairing x ω) * f x
      have hunit := eLpNorm_mul_unitary (p := ENNReal.ofReal p) (m := μ)
        (continuous_charPairing_left ω).star.aestronglyMeasurable
        (fun x ↦ by rw [Pi.star_apply, norm_star, norm_charPairing]) f
      have hnorm_ω : ∫⁻ x, ‖fω x‖ₑ ^ p ∂μ = ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := lintegral_congr fun x ↦ by
        dsimp only [fω]
        rw [eNorm_mul, ← ofReal_norm, norm_star, norm_charPairing, ENNReal.ofReal_one, one_mul]
      have hft : ∀ γ, fourierTransform μ f (ω * γ) = fourierTransform μ fω γ :=
        fun γ ↦ (fourierTransform_mul_inv_char μ f ω γ).symm
      simp_rw [hft]
      simpa [hnorm_ω] using (isPQFrameMeasureWith_iff_lintegral hp hq hA hAB (haesm ν)).1 hν
        fω (hunit.1.2 hf)
    have hρ_eq : ρ Set.univ = ENNReal.ofReal (ρ Set.univ).toReal :=
      (ENNReal.ofReal_toReal (measure_lt_top ρ Set.univ).ne).symm
    rw [hint_mconv]
    refine ⟨?_, ?_⟩
    · calc ENNReal.ofReal (A * (ρ Set.univ).toReal) * (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (q / p)
        _ = ∫⁻ _ω, ENNReal.ofReal A * (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (q / p) ∂ρ := by
            rw [lintegral_const, ENNReal.ofReal_mul hA.le, ← hρ_eq]; ring
        _ ≤ ∫⁻ ω, ∫⁻ γ, ‖fourierTransform μ f (ω * γ)‖ₑ ^ q ∂ν ∂ρ :=
            lintegral_mono fun ω ↦ (hω_bound ω).1
    · calc ∫⁻ ω, ∫⁻ γ, ‖fourierTransform μ f (ω * γ)‖ₑ ^ q ∂ν ∂ρ
        _ ≤ ∫⁻ _ω, ENNReal.ofReal B * (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (q / p) ∂ρ :=
            lintegral_mono fun ω ↦ (hω_bound ω).2
        _ = ENNReal.ofReal (B * (ρ Set.univ).toReal) * (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (q / p) := by
            rw [lintegral_const, ENNReal.ofReal_mul (hA.le.trans hAB), ← hρ_eq]; ring

/-- Existence-quantified form of Theorem 3.6 (`thm3.6`). -/
theorem isPQFrameMeasure_mconv [IsTopologicalAddGroup G] [T2Space G] [LocallyCompactSpace G]
    [SigmaCompactSpace G] [TopologicalSpace.MetrizableSpace G] [BorelSpace G]
    [BorelSpace (PontryaginDual (Multiplicative G))] {p q : ℝ} {μ : Measure G}
    [IsFiniteMeasure μ] {ν ρ : Measure (PontryaginDual (Multiplicative G))}
    [IsFiniteMeasure ρ] (hρ : ρ ≠ 0) (hν : IsPQFrameMeasure p q μ ν) :
    IsPQFrameMeasure p q μ (ν ∗ₘ ρ) :=
  let ⟨_, _, hAB⟩ := isPQFrameMeasure_iff.1 hν
  (isPQFrameMeasure_iff).2 ⟨_, _, isPQFrameMeasureWith_mconv hρ hAB⟩

end ConvolutionTransformations

/-! ### Theorems 3.7, 3.8 and Corollary 3.9: Bounded Radon-Nikodym weights -/

section RadonNikodymWeights

/-- On a second-countable space, a property holds `μ`-a.e. on `μ.support` if and only if it holds
`μ`-a.e. everywhere. -/
theorem ae_restrict_support_iff {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {P : X → Prop} :
    (∀ᵐ x ∂μ.restrict μ.support, P x) ↔ ∀ᵐ x ∂μ, P x := by
  rw [ae_restrict_iff' Measure.isClosed_support.measurableSet]
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono fun _ hx _ ↦ hx⟩
  filter_upwards [h, Measure.support_mem_ae (μ := μ)] with x hx hsupp using hx hsupp

/-- A finite measure weighted by a `μ`-a.e. bounded real density `φ` remains finite. -/
theorem isFiniteMeasure_withDensity_ofReal_of_ae_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {φ : X → ℝ} {B₁ : ℝ} (hbound : ∀ᵐ x ∂μ, φ x ≤ B₁) :
    IsFiniteMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (φ x))) := by
  have hle : ∫⁻ x, ENNReal.ofReal (φ x) ∂μ ≤ ENNReal.ofReal B₁ * μ Set.univ := by
    calc ∫⁻ x, ENNReal.ofReal (φ x) ∂μ
      _ ≤ ∫⁻ _x, ENNReal.ofReal B₁ ∂μ :=
          lintegral_mono_ae (hbound.mono fun _ hx ↦ ENNReal.ofReal_le_ofReal hx)
      _ = ENNReal.ofReal B₁ * μ Set.univ := by rw [lintegral_const, mul_comm]
  exact isFiniteMeasure_withDensity (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_lt_top μ Set.univ).ne) hle)

private theorem withDensity_ofReal_ae_iff {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w : X → ℝ} (hw : AEMeasurable w μ) {A₁ : ℝ} (hA₁ : 0 < A₁)
    (hpos : ∀ᵐ x ∂μ, A₁ ≤ w x) {P : X → Prop} :
    (∀ᵐ x ∂μ.withDensity (fun x ↦ ENNReal.ofReal (w x)), P x) ↔ ∀ᵐ x ∂μ, P x := by
  rw [ae_withDensity_iff' hw.ennreal_ofReal]
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono fun _ hx _ ↦ hx⟩
  filter_upwards [h, hpos] with x hx hAx using hx (ENNReal.ofReal_pos.2 (hA₁.trans_le hAx)).ne'

private theorem ac_withDensity_ofReal {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w : X → ℝ} (hw : AEMeasurable w μ) {A₁ : ℝ} (hA₁ : 0 < A₁) (hpos : ∀ᵐ x ∂μ, A₁ ≤ w x) :
    μ ≪ μ.withDensity (fun x ↦ ENNReal.ofReal (w x)) := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hzero ↦ ?_
  rw [withDensity_apply_eq_zero' hw.ennreal_ofReal] at hzero
  have hzero' : ∀ᵐ x ∂μ, ¬ (0 < w x ∧ x ∈ s) := by
    rw [ae_iff]; convert hzero using 2; ext x; simp
  have hnot : ∀ᵐ x ∂μ, x ∉ s := by
    filter_upwards [hzero', hpos] with x hnx hAx hxs using hnx ⟨hA₁.trans_le hAx, hxs⟩
  simpa using ae_iff.1 hnot

omit [MeasurableSpace (PontryaginDual (Multiplicative G))] in
private theorem withDensity_left_lp_and_fourier {p q A₁ B₁ : ℝ} (hp : 1 < p)
    (hq : 1 < q) (hA₁ : 0 < A₁) (hAB₁ : A₁ ≤ B₁) {μ : Measure G}
    {φ : G → ℝ} (hφ : AEMeasurable φ μ) (hbound : ∀ᵐ x ∂μ, A₁ ≤ φ x ∧ φ x ≤ B₁) (f : G → ℂ) :
    let μφ := μ.withDensity (fun x ↦ ENNReal.ofReal (φ x))
    (MemLp f (ENNReal.ofReal p) μφ ↔ MemLp (fun x ↦ (φ x : ℂ) * f x) (ENNReal.ofReal p) μ) ∧
    (AEStronglyMeasurable f μφ →
      ENNReal.ofReal (A₁ ^ (q * (1 - 1 / p))) * eLpNorm f (ENNReal.ofReal p) μφ ^ q ≤
        eLpNorm (fun x ↦ (φ x : ℂ) * f x) (ENNReal.ofReal p) μ ^ q ∧
      eLpNorm (fun x ↦ (φ x : ℂ) * f x) (ENNReal.ofReal p) μ ^ q ≤
        ENNReal.ofReal (B₁ ^ (q * (1 - 1 / p))) * eLpNorm f (ENNReal.ofReal p) μφ ^ q ∧
      fourierTransform μφ f = fourierTransform μ (fun x ↦ (φ x : ℂ) * f x)) := by
  intro μφ
  have hB₁ : 0 < B₁ := hA₁.trans_le hAB₁
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hpos : ∀ᵐ x ∂μ, A₁ ≤ φ x := hbound.mono fun _ h ↦ h.1
  have hμ_ac : μ ≪ μφ := ac_withDensity_ofReal hφ hA₁ hpos
  have hμφ_ac : μφ ≪ μ := withDensity_absolutelyContinuous μ _
  have hφ_c : AEStronglyMeasurable (fun x ↦ (φ x : ℂ)) μ :=
    (Complex.continuous_ofReal.measurable.comp_aemeasurable hφ).aestronglyMeasurable
  have hinv_c : AEStronglyMeasurable (fun x ↦ ((φ x : ℂ))⁻¹) μ :=
    (Complex.continuous_ofReal.measurable.comp_aemeasurable hφ.inv).aestronglyMeasurable.congr
      (.of_forall fun x ↦ by simp)
  have haesm_iff : AEStronglyMeasurable f μφ ↔
      AEStronglyMeasurable (fun x ↦ (φ x : ℂ) * f x) μ := by
    refine ⟨fun hf ↦ hφ_c.mul (hf.mono_ac hμ_ac), fun hmf ↦
      ((hinv_c.mono_ac hμφ_ac).mul (hmf.mono_ac hμφ_ac)).congr ?_⟩
    change ∀ᵐ x ∂μφ, ((φ x : ℂ))⁻¹ * ((φ x : ℂ) * f x) = f x
    rw [withDensity_ofReal_ae_iff hφ hA₁ hpos]
    filter_upwards [hpos] with x hAx
    rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (hA₁.trans_le hAx).ne'), one_mul]
  have hrpow_bounds : AEStronglyMeasurable f μφ →
      ENNReal.ofReal (A₁ ^ (q * (1 - 1 / p))) * eLpNorm f (ENNReal.ofReal p) μφ ^ q ≤
        eLpNorm (fun x ↦ (φ x : ℂ) * f x) (ENNReal.ofReal p) μ ^ q ∧
      eLpNorm (fun x ↦ (φ x : ℂ) * f x) (ENNReal.ofReal p) μ ^ q ≤
        ENNReal.ofReal (B₁ ^ (q * (1 - 1 / p))) * eLpNorm f (ENNReal.ofReal p) μφ ^ q := by
    intro hf
    have hlin_eq : ∫⁻ x, ‖f x‖ₑ ^ p ∂μφ = ∫⁻ x, ENNReal.ofReal (φ x) * ‖f x‖ₑ ^ p ∂μ := by
      rw [lintegral_withDensity_eq_lintegral_mul₀' hφ.ennreal_ofReal (hf.eNorm.pow_const p)]
      simp only [Pi.mul_apply]
    have hpt_ae : ∀ᵐ x ∂μ,
        ENNReal.ofReal (A₁ ^ (p - 1)) * (ENNReal.ofReal (φ x) * ‖f x‖ₑ ^ p) ≤
          ‖(φ x : ℂ) * f x‖ₑ ^ p ∧
        ‖(φ x : ℂ) * f x‖ₑ ^ p ≤
          ENNReal.ofReal (B₁ ^ (p - 1)) * (ENNReal.ofReal (φ x) * ‖f x‖ₑ ^ p) := by
      filter_upwards [hbound] with x hx
      have hφ_pos : 0 < φ x := hA₁.trans_le hx.1
      have hpow_add : ENNReal.ofReal (φ x) ^ (p - 1) * ENNReal.ofReal (φ x) =
          ENNReal.ofReal (φ x) ^ p := by
        conv_lhs => rhs; rw [← ENNReal.rpow_one (ENNReal.ofReal (φ x))]
        rw [← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.2 hφ_pos).ne' ENNReal.ofReal_ne_top,
          sub_add_cancel]
      have h_eq : ‖(φ x : ℂ) * f x‖ₑ ^ p =
          ENNReal.ofReal (φ x) ^ (p - 1) * (ENNReal.ofReal (φ x) * ‖f x‖ₑ ^ p) := by
        rw [eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hφ_pos.le,
          ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← mul_assoc, hpow_add]
      rw [h_eq]
      refine ⟨?_, ?_⟩
      · gcongr
        rw [← ENNReal.ofReal_rpow_of_pos hA₁]
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hx.1) hp1.le
      · gcongr
        rw [← ENNReal.ofReal_rpow_of_pos hB₁]
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hx.2) hp1.le
    have hlow_l : ENNReal.ofReal (A₁ ^ (p - 1)) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μφ ≤
        ∫⁻ x, ‖(φ x : ℂ) * f x‖ₑ ^ p ∂μ := by
      rw [hlin_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono_ae (hpt_ae.mono fun _ h ↦ h.1)
    have hup_l : ∫⁻ x, ‖(φ x : ℂ) * f x‖ₑ ^ p ∂μ ≤
        ENNReal.ofReal (B₁ ^ (p - 1)) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μφ := by
      rw [hlin_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono_ae (hpt_ae.mono fun _ h ↦ h.2)
    have hqdiv : 0 ≤ q / p := div_nonneg hq0.le hp0.le
    have hexp : (p - 1) * (q / p) = q * (1 - 1 / p) := by field_simp
    rw [eLpNorm_rpow_eq_lintegral_rpow hp hf, eLpNorm_rpow_eq_lintegral_rpow hp (haesm_iff.1 hf)]
    refine ⟨?_, ?_⟩
    · have hr := ENNReal.rpow_le_rpow hlow_l hqdiv
      rwa [ENNReal.mul_rpow_of_nonneg _ _ hqdiv,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hA₁ _), ← Real.rpow_mul hA₁.le,
        hexp] at hr
    · have hr := ENNReal.rpow_le_rpow hup_l hqdiv
      rwa [ENNReal.mul_rpow_of_nonneg _ _ hqdiv,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hB₁ _), ← Real.rpow_mul hB₁.le,
        hexp] at hr
  refine ⟨memLp_iff_of_eLpNorm_bounds hq0 (Real.rpow_pos_of_pos hA₁ _) haesm_iff hrpow_bounds,
    fun hf ↦ ⟨(hrpow_bounds hf).1, (hrpow_bounds hf).2, funext fun γ ↦ ?_⟩⟩
  rw [fourierTransform_def, fourierTransform_def, integral_withDensity_eq_integral_toReal_smul₀
    hφ.ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hbound] with x hx
  rw [ENNReal.toReal_ofReal (hA₁.trans_le hx.1).le, Complex.real_smul]; ring

/-- **Theorem 3.7 (`thm3.7`, forward quantitative bound)**: if `0 < A₁ ≤ φ ≤ B₁` `μ`-a.e.,
then a `(p, q)`-frame measure `ν` for `μ` with bounds `C, D` is a `(p, q)`-frame measure for
`φ dμ` with bounds `C * A₁ ^ (q * (1 - 1 / p))` and `D * B₁ ^ (q * (1 - 1 / p))`. -/
theorem isPQFrameMeasureWith_withDensity_left {p q C D A₁ B₁ : ℝ} {μ : Measure G}
    {ν : Measure (PontryaginDual (Multiplicative G))} {φ : G → ℝ}
    (hφ : AEMeasurable φ μ) (hA₁ : 0 < A₁) (hAB₁ : A₁ ≤ B₁)
    (hbound : ∀ᵐ x ∂μ, A₁ ≤ φ x ∧ φ x ≤ B₁) (hν : IsPQFrameMeasureWith p q C D μ ν) :
    IsPQFrameMeasureWith p q (C * A₁ ^ (q * (1 - 1 / p))) (D * B₁ ^ (q * (1 - 1 / p)))
      (μ.withDensity (fun x ↦ ENNReal.ofReal (φ x))) ν := by
  rcases isPQFrameMeasureWith_iff.1 hν with ⟨hp, hq, hC, hCD, hframe⟩
  have hexp_pos : 0 < q * (1 - 1 / p) :=
    mul_pos (by linarith) (sub_pos.2 ((div_lt_one (by linarith)).2 hp))
  have hA_pow_pos : 0 < A₁ ^ (q * (1 - 1 / p)) := Real.rpow_pos_of_pos hA₁ _
  refine isPQFrameMeasureWith_iff.2 ⟨hp, hq, mul_pos hC hA_pow_pos, mul_le_mul hCD
    (Real.rpow_le_rpow hA₁.le hAB₁ hexp_pos.le) hA_pow_pos.le (hC.le.trans hCD), fun f hf ↦ ?_⟩
  have hpair := withDensity_left_lp_and_fourier hp hq hA₁ hAB₁ hφ hbound f
  obtain ⟨hlow, hup, hft⟩ := hpair.2 hf.aestronglyMeasurable
  obtain ⟨hmem, hCbound, hDbound⟩ := hframe (fun x ↦ (φ x : ℂ) * f x) (hpair.1.1 hf)
  rw [hft]
  refine ⟨hmem, ?_, ?_⟩
  · refine le_trans ?_ hCbound
    rw [ENNReal.ofReal_mul hC.le, mul_assoc]; gcongr
  · refine hDbound.trans ?_
    rw [ENNReal.ofReal_mul (hC.le.trans hCD), mul_assoc]; gcongr

/-- **Theorem 3.7 (`thm3.7`, converse quantitative bound)**: if `ν` is a `(p, q)`-frame measure
for `φ dμ` with bounds `C, D` and `0 < A₁ ≤ φ ≤ B₁` `μ`-a.e., then `ν` is a `(p, q)`-frame
measure for `μ` with bounds `C * B₁ ^ (-q * (1 - 1 / p))` and `D * A₁ ^ (-q * (1 - 1 / p))`. -/
theorem isPQFrameMeasureWith_of_withDensity_left {p q C D A₁ B₁ : ℝ} {μ : Measure G}
    {ν : Measure (PontryaginDual (Multiplicative G))} {φ : G → ℝ}
    (hφ : AEMeasurable φ μ) (hA₁ : 0 < A₁) (hAB₁ : A₁ ≤ B₁)
    (hbound : ∀ᵐ x ∂μ, A₁ ≤ φ x ∧ φ x ≤ B₁)
    (hν : IsPQFrameMeasureWith p q C D (μ.withDensity (fun x ↦ ENNReal.ofReal (φ x))) ν) :
    IsPQFrameMeasureWith p q (C * B₁ ^ (-q * (1 - 1 / p))) (D * A₁ ^ (-q * (1 - 1 / p))) μ ν := by
  let μφ := μ.withDensity (fun x ↦ ENNReal.ofReal (φ x))
  have hB₁ : 0 < B₁ := hA₁.trans_le hAB₁
  have hinv_bound : ∀ᵐ x ∂μφ, B₁⁻¹ ≤ (φ x)⁻¹ ∧ (φ x)⁻¹ ≤ A₁⁻¹ :=
    (withDensity_absolutelyContinuous μ _).ae_le (hbound.mono fun _ hx ↦
      ⟨inv_anti₀ (hA₁.trans_le hx.1) hx.2, inv_anti₀ hA₁ hx.1⟩)
  have hφ_inv : AEMeasurable (fun x ↦ (φ x)⁻¹) μ := hφ.inv
  have hback : μφ.withDensity (fun x ↦ ENNReal.ofReal (φ x)⁻¹) = μ := by
    dsimp only [μφ]
    rw [← withDensity_mul₀ hφ.ennreal_ofReal hφ_inv.ennreal_ofReal]
    refine (withDensity_congr_ae ?_).trans withDensity_one
    filter_upwards [hbound] with x hx
    have hx0 : 0 < φ x := hA₁.trans_le hx.1
    change ENNReal.ofReal (φ x) * ENNReal.ofReal (φ x)⁻¹ = 1
    rw [← ENNReal.ofReal_mul hx0.le, mul_inv_cancel₀ hx0.ne', ENNReal.ofReal_one]
  have hres := isPQFrameMeasureWith_withDensity_left (φ := fun x ↦ (φ x)⁻¹)
    (hφ_inv.mono_ac (withDensity_absolutelyContinuous μ _)) (inv_pos.2 hB₁)
    (inv_anti₀ hA₁ hAB₁) hinv_bound hν
  rwa [hback, Real.inv_rpow hB₁.le, Real.inv_rpow hA₁.le, ← Real.rpow_neg hB₁.le,
    ← Real.rpow_neg hA₁.le, ← neg_mul] at hres

/-- **Theorem 3.7 (`thm3.7`)**: `ν` is a `(p, q)`-frame measure for `μ` if and only if `ν` is a
`(p, q)`-frame measure for `φ dμ`. -/
theorem isPQFrameMeasure_withDensity_left_iff {p q A₁ B₁ : ℝ} {μ : Measure G}
    {ν : Measure (PontryaginDual (Multiplicative G))} {φ : G → ℝ}
    (hφ : AEMeasurable φ μ) (hA₁ : 0 < A₁) (hAB₁ : A₁ ≤ B₁)
    (hbound : ∀ᵐ x ∂μ, A₁ ≤ φ x ∧ φ x ≤ B₁) :
    IsPQFrameMeasure p q μ ν ↔
      IsPQFrameMeasure p q (μ.withDensity (fun x ↦ ENNReal.ofReal (φ x))) ν := by
  simp only [isPQFrameMeasure_iff]
  exact ⟨fun ⟨_, _, h⟩ ↦ ⟨_, _, isPQFrameMeasureWith_withDensity_left hφ hA₁ hAB₁ hbound h⟩,
    fun ⟨_, _, h⟩ ↦ ⟨_, _, isPQFrameMeasureWith_of_withDensity_left hφ hA₁ hAB₁ hbound h⟩⟩

/-- Support-restricted form of Theorem 3.7 (`thm3.7`). -/
theorem isPQFrameMeasure_withDensity_left_iff_ae_support [SecondCountableTopology G]
    [BorelSpace G] {p q A₁ B₁ : ℝ} {μ : Measure G}
    {ν : Measure (PontryaginDual (Multiplicative G))} {φ : G → ℝ} (hφ : AEMeasurable φ μ)
    (hA₁ : 0 < A₁) (hAB₁ : A₁ ≤ B₁)
    (hbound : ∀ᵐ x ∂μ.restrict μ.support, A₁ ≤ φ x ∧ φ x ≤ B₁) :
    IsPQFrameMeasure p q μ ν ↔
      IsPQFrameMeasure p q (μ.withDensity (fun x ↦ ENNReal.ofReal (φ x))) ν :=
  isPQFrameMeasure_withDensity_left_iff hφ hA₁ hAB₁ (ae_restrict_support_iff.1 hbound)

private theorem withDensity_right_rpow_bounds {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {ψ : X → ℝ} (hψ : AEMeasurable ψ ν) {q C₁ D₁ : ℝ} (hq : 1 < q) (hC₁ : 0 < C₁)
    (hbound : ∀ᵐ γ ∂ν, C₁ ≤ ψ γ ∧ ψ γ ≤ D₁) (F : X → ℂ) :
    let νψ := ν.withDensity (fun γ ↦ ENNReal.ofReal (ψ γ))
    (MemLp F (ENNReal.ofReal q) νψ ↔ MemLp F (ENNReal.ofReal q) ν) ∧
    (MemLp F (ENNReal.ofReal q) ν →
      ENNReal.ofReal C₁ * eLpNorm F (ENNReal.ofReal q) ν ^ q ≤
        eLpNorm F (ENNReal.ofReal q) νψ ^ q ∧
      eLpNorm F (ENNReal.ofReal q) νψ ^ q ≤
        ENNReal.ofReal D₁ * eLpNorm F (ENNReal.ofReal q) ν ^ q) := by
  intro νψ
  have hq0 : 0 < q := by linarith
  have hν_ac : ν ≪ νψ := ac_withDensity_ofReal hψ hC₁ (hbound.mono fun _ h ↦ h.1)
  have hνψ_ac : νψ ≪ ν := withDensity_absolutelyContinuous ν _
  have hlin : ∀ hF : AEStronglyMeasurable F ν,
      ENNReal.ofReal C₁ * eLpNorm F (ENNReal.ofReal q) ν ^ q ≤
        eLpNorm F (ENNReal.ofReal q) νψ ^ q ∧
      eLpNorm F (ENNReal.ofReal q) νψ ^ q ≤
        ENNReal.ofReal D₁ * eLpNorm F (ENNReal.ofReal q) ν ^ q := fun hF ↦ by
    have h1 : eLpNorm F (ENNReal.ofReal q) νψ ^ q =
        ∫⁻ γ, ENNReal.ofReal (ψ γ) * ‖F γ‖ₑ ^ q ∂ν := by
      rw [eLpNorm_ofReal_rpow_eq_lintegral hq (hF.mono_ac hνψ_ac),
        lintegral_withDensity_eq_lintegral_mul₀' hψ.ennreal_ofReal
          ((hF.mono_ac hνψ_ac).eNorm.pow_const q)]
      simp only [Pi.mul_apply]
    rw [h1, eLpNorm_ofReal_rpow_eq_lintegral hq hF,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ⟨lintegral_mono_ae (hbound.mono fun _ hγ ↦ by gcongr; exact hγ.1),
      lintegral_mono_ae (hbound.mono fun _ hγ ↦ by gcongr; exact hγ.2)⟩
  have hmem := (memLp_iff_of_eLpNorm_bounds hq0 hC₁
    ⟨AEStronglyMeasurable.mono_ac hνψ_ac, AEStronglyMeasurable.mono_ac hν_ac⟩ hlin).symm
  exact ⟨hmem, fun hm ↦ hlin hm.aestronglyMeasurable⟩

/-- **Theorem 3.8 (`thm3.8`, forward quantitative bound)**: weighting `ν` by a bounded positive
density `C₁ ≤ ψ ≤ D₁` preserves `(p, q)`-frame bounds scaled by `C₁` and `D₁`. -/
theorem isPQFrameMeasureWith_withDensity_right {p q A B C₁ D₁ : ℝ} {μ : Measure G}
    {ν : Measure (PontryaginDual (Multiplicative G))} {ψ : PontryaginDual (Multiplicative G) → ℝ}
    (hψ : AEMeasurable ψ ν) (hC₁ : 0 < C₁) (hCD₁ : C₁ ≤ D₁)
    (hbound : ∀ᵐ γ ∂ν, C₁ ≤ ψ γ ∧ ψ γ ≤ D₁) (hν : IsPQFrameMeasureWith p q A B μ ν) :
    IsPQFrameMeasureWith p q (A * C₁) (B * D₁) μ
      (ν.withDensity (fun γ ↦ ENNReal.ofReal (ψ γ))) := by
  rcases isPQFrameMeasureWith_iff.1 hν with ⟨hp, hq, hA, hAB, hframe⟩
  refine isPQFrameMeasureWith_iff.2 ⟨hp, hq, mul_pos hA hC₁,
    mul_le_mul hAB hCD₁ hC₁.le (hA.le.trans hAB), fun f hf ↦ ?_⟩
  obtain ⟨hmem, hAbound, hBbound⟩ := hframe f hf
  have hr := withDensity_right_rpow_bounds hψ hq hC₁ hbound (fourierTransform μ f)
  obtain ⟨hlow, hup⟩ := hr.2 hmem
  refine ⟨hr.1.2 hmem, ?_, ?_⟩
  · refine le_trans ?_ hlow
    rw [ENNReal.ofReal_mul hA.le, mul_comm (ENNReal.ofReal A), mul_assoc]; gcongr
  · refine hup.trans ?_
    rw [ENNReal.ofReal_mul (hA.le.trans hAB), mul_comm (ENNReal.ofReal B), mul_assoc]; gcongr

/-- **Theorem 3.8 (`thm3.8`, converse quantitative bound)**: if `ψ dν` is a `(p, q)`-frame measure
for `μ` with bounds `A, B` and `0 < C₁ ≤ ψ ≤ D₁` `ν`-a.e., then `ν` is a `(p, q)`-frame measure
for `μ` with bounds `A * D₁⁻¹` and `B * C₁⁻¹`. -/
theorem isPQFrameMeasureWith_of_withDensity_right {p q A B C₁ D₁ : ℝ} {μ : Measure G}
    {ν : Measure (PontryaginDual (Multiplicative G))} {ψ : PontryaginDual (Multiplicative G) → ℝ}
    (hψ : AEMeasurable ψ ν) (hC₁ : 0 < C₁) (hCD₁ : C₁ ≤ D₁)
    (hbound : ∀ᵐ γ ∂ν, C₁ ≤ ψ γ ∧ ψ γ ≤ D₁)
    (hν : IsPQFrameMeasureWith p q A B μ (ν.withDensity (fun γ ↦ ENNReal.ofReal (ψ γ)))) :
    IsPQFrameMeasureWith p q (A * D₁⁻¹) (B * C₁⁻¹) μ ν := by
  let νψ := ν.withDensity (fun γ ↦ ENNReal.ofReal (ψ γ))
  have hD₁ : 0 < D₁ := hC₁.trans_le hCD₁
  have hinv_bound : ∀ᵐ γ ∂νψ, D₁⁻¹ ≤ (ψ γ)⁻¹ ∧ (ψ γ)⁻¹ ≤ C₁⁻¹ :=
    (withDensity_absolutelyContinuous ν _).ae_le (hbound.mono fun _ hγ ↦
      ⟨inv_anti₀ (hC₁.trans_le hγ.1) hγ.2, inv_anti₀ hC₁ hγ.1⟩)
  have hψ_inv : AEMeasurable (fun γ ↦ (ψ γ)⁻¹) ν := hψ.inv
  have hback : νψ.withDensity (fun γ ↦ ENNReal.ofReal (ψ γ)⁻¹) = ν := by
    dsimp only [νψ]
    rw [← withDensity_mul₀ hψ.ennreal_ofReal hψ_inv.ennreal_ofReal]
    refine (withDensity_congr_ae ?_).trans withDensity_one
    filter_upwards [hbound] with γ hγ
    have hγ0 : 0 < ψ γ := hC₁.trans_le hγ.1
    change ENNReal.ofReal (ψ γ) * ENNReal.ofReal (ψ γ)⁻¹ = 1
    rw [← ENNReal.ofReal_mul hγ0.le, mul_inv_cancel₀ hγ0.ne', ENNReal.ofReal_one]
  exact hback ▸ isPQFrameMeasureWith_withDensity_right (ψ := fun γ ↦ (ψ γ)⁻¹)
    (hψ_inv.mono_ac (withDensity_absolutelyContinuous ν _)) (inv_pos.2 hD₁)
    (inv_anti₀ hC₁ hCD₁) hinv_bound hν

/-- **Theorem 3.8 (`thm3.8`)**: `ν` is a `(p, q)`-frame measure for `μ` if and only if `ψ dν` is a
`(p, q)`-frame measure for `μ`. -/
theorem isPQFrameMeasure_withDensity_right_iff {p q C₁ D₁ : ℝ} {μ : Measure G}
    {ν : Measure (PontryaginDual (Multiplicative G))} {ψ : PontryaginDual (Multiplicative G) → ℝ}
    (hψ : AEMeasurable ψ ν) (hC₁ : 0 < C₁) (hCD₁ : C₁ ≤ D₁)
    (hbound : ∀ᵐ γ ∂ν, C₁ ≤ ψ γ ∧ ψ γ ≤ D₁) :
    IsPQFrameMeasure p q μ ν ↔
      IsPQFrameMeasure p q μ (ν.withDensity (fun γ ↦ ENNReal.ofReal (ψ γ))) := by
  simp only [isPQFrameMeasure_iff]
  exact ⟨fun ⟨_, _, h⟩ ↦ ⟨_, _, isPQFrameMeasureWith_withDensity_right hψ hC₁ hCD₁ hbound h⟩,
    fun ⟨_, _, h⟩ ↦ ⟨_, _, isPQFrameMeasureWith_of_withDensity_right hψ hC₁ hCD₁ hbound h⟩⟩

/-- Support-restricted form of Theorem 3.8 (`thm3.8`). -/
theorem isPQFrameMeasure_withDensity_right_iff_ae_support [LocallyCompactSpace G]
    [SigmaCompactSpace G] [TopologicalSpace.MetrizableSpace G]
    [BorelSpace (PontryaginDual (Multiplicative G))] {p q C₁ D₁ : ℝ} {μ : Measure G}
    {ν : Measure (PontryaginDual (Multiplicative G))}
    {ψ : PontryaginDual (Multiplicative G) → ℝ} (hψ : AEMeasurable ψ ν) (hC₁ : 0 < C₁)
    (hCD₁ : C₁ ≤ D₁) (hbound : ∀ᵐ γ ∂ν.restrict ν.support, C₁ ≤ ψ γ ∧ ψ γ ≤ D₁) :
    IsPQFrameMeasure p q μ ν ↔
      IsPQFrameMeasure p q μ (ν.withDensity (fun γ ↦ ENNReal.ofReal (ψ γ))) := by
  have : PolishSpace (PontryaginDual (Multiplicative G)) := polishSpace_pontryaginDual G
  exact isPQFrameMeasure_withDensity_right_iff hψ hC₁ hCD₁ (ae_restrict_support_iff.1 hbound)

/-- **Corollary 3.9 (`cor3.9`, forward quantitative bound)**: simultaneous bounded positive
Radon-Nikodym weights on `G` and `Ĝ` preserve `(p, q)`-frame bounds. -/
theorem isPQFrameMeasureWith_withDensity {p q E F A₁ B₁ C₁ D₁ : ℝ}
    {μ : Measure G} {ν : Measure (PontryaginDual (Multiplicative G))}
    {φ : G → ℝ} {ψ : PontryaginDual (Multiplicative G) → ℝ} (hφ : AEMeasurable φ μ)
    (hψ : AEMeasurable ψ ν) (hA₁ : 0 < A₁) (hAB₁ : A₁ ≤ B₁)
    (hboundφ : ∀ᵐ x ∂μ, A₁ ≤ φ x ∧ φ x ≤ B₁) (hC₁ : 0 < C₁) (hCD₁ : C₁ ≤ D₁)
    (hboundψ : ∀ᵐ γ ∂ν, C₁ ≤ ψ γ ∧ ψ γ ≤ D₁) (hν : IsPQFrameMeasureWith p q E F μ ν) :
    IsPQFrameMeasureWith p q (E * A₁ ^ (q * (1 - 1 / p)) * C₁)
      (F * B₁ ^ (q * (1 - 1 / p)) * D₁)
      (μ.withDensity (fun x ↦ ENNReal.ofReal (φ x)))
      (ν.withDensity (fun γ ↦ ENNReal.ofReal (ψ γ))) :=
  isPQFrameMeasureWith_withDensity_right hψ hC₁ hCD₁ hboundψ
    (isPQFrameMeasureWith_withDensity_left hφ hA₁ hAB₁ hboundφ hν)

/-- **Corollary 3.9 (`cor3.9`)**: `ν` is a `(p, q)`-frame measure for `μ` if and only if `ψ dν`
is a `(p, q)`-frame measure for `φ dμ`. -/
theorem isPQFrameMeasure_withDensity_iff {p q A₁ B₁ C₁ D₁ : ℝ} {μ : Measure G}
    {ν : Measure (PontryaginDual (Multiplicative G))} {φ : G → ℝ}
    {ψ : PontryaginDual (Multiplicative G) → ℝ} (hφ : AEMeasurable φ μ)
    (hψ : AEMeasurable ψ ν) (hA₁ : 0 < A₁) (hAB₁ : A₁ ≤ B₁)
    (hboundφ : ∀ᵐ x ∂μ, A₁ ≤ φ x ∧ φ x ≤ B₁) (hC₁ : 0 < C₁) (hCD₁ : C₁ ≤ D₁)
    (hboundψ : ∀ᵐ γ ∂ν, C₁ ≤ ψ γ ∧ ψ γ ≤ D₁) :
    IsPQFrameMeasure p q μ ν ↔
      IsPQFrameMeasure p q (μ.withDensity (fun x ↦ ENNReal.ofReal (φ x)))
        (ν.withDensity (fun γ ↦ ENNReal.ofReal (ψ γ))) :=
  (isPQFrameMeasure_withDensity_left_iff hφ hA₁ hAB₁ hboundφ).trans
    (isPQFrameMeasure_withDensity_right_iff hψ hC₁ hCD₁ hboundψ)

end RadonNikodymWeights

/-! ### Theorem 3.10 and Proposition 3.12: Additive decomposition and measure restriction -/

section DecompositionAndRestriction

private theorem isPQFrameMeasureWith_left_of_add [OpensMeasurableSpace G] {p q A B : ℝ}
    {μ₁ μ₂ : Measure G} [IsFiniteMeasure μ₁]
    {ν : Measure (PontryaginDual (Multiplicative G))} {S : Set G} (hS₁ : μ₁ Sᶜ = 0)
    (hS₂ : μ₂ S = 0) (h : IsPQFrameMeasureWith p q A B (μ₁ + μ₂) ν) :
    IsPQFrameMeasureWith p q A B μ₁ ν := by
  rcases isPQFrameMeasureWith_iff.1 h with ⟨hp, hq, hA, hAB, hframe⟩
  have hp0 : 0 < p := by linarith
  refine isPQFrameMeasureWith_iff.2 ⟨hp, hq, hA, hAB, fun f hf ↦ ?_⟩
  let g : G → ℂ := S.indicator f
  have hg_ae1 : g =ᵐ[μ₁] f := (ae_iff.2 hS₁).mono fun _ hx ↦ Set.indicator_of_mem hx f
  have hg_ae2 : g =ᵐ[μ₂] (0 : G → ℂ) :=
    (ae_iff.2 (by simpa using hS₂)).mono fun _ hx ↦ Set.indicator_of_notMem hx f
  have hg_aesm1 : AEStronglyMeasurable g μ₁ := hf.aestronglyMeasurable.congr hg_ae1.symm
  have hg_aesm2 : AEStronglyMeasurable g μ₂ := aestronglyMeasurable_zero.congr hg_ae2.symm
  have hel_sum : eLpNorm g (ENNReal.ofReal p) (μ₁ + μ₂) = eLpNorm f (ENNReal.ofReal p) μ₁ := by
    apply ENNReal.rpow_left_injective hp0.ne'
    dsimp only
    have hg_a : AEStronglyMeasurable g (μ₁ + μ₂) :=
      aestronglyMeasurable_add_measure_iff.2 ⟨hg_aesm1, hg_aesm2⟩
    rw [eLpNorm_ofReal_rpow_eq_lintegral hp hg_a, lintegral_add_measure,
      ← eLpNorm_ofReal_rpow_eq_lintegral hp hg_aesm1,
      ← eLpNorm_ofReal_rpow_eq_lintegral hp hg_aesm2, eLpNorm_congr_ae hg_ae1,
      eLpNorm_congr_ae hg_ae2, eLpNorm_zero, ENNReal.zero_rpow_of_pos hp0, add_zero,
      eLpNorm_ofReal_rpow_eq_lintegral hp hf.aestronglyMeasurable]
  have hg_mem : MemLp g (ENNReal.ofReal p) (μ₁ + μ₂) := memLp_iff.2 (hel_sum ▸ hf.eLpNorm_lt_top)
  have hft_eq : fourierTransform (μ₁ + μ₂) g = fourierTransform μ₁ f := by
    ext γ
    have hc := (continuous_charPairing_left γ).star.stronglyMeasurable
    have hi1 : Integrable (fun x ↦ g x * star (charPairing x γ)) μ₁ :=
      ((integrable_of_memLp_of_one_lt hp hf).congr hg_ae1.symm).norm.mono'
        (hg_aesm1.mul hc.aestronglyMeasurable) (.of_forall fun x ↦ by simp)
    have hi2 : Integrable (fun x ↦ g x * star (charPairing x γ)) μ₂ :=
      ((integrable_zero G ℂ μ₂).congr hg_ae2.symm).norm.mono'
        (hg_aesm2.mul hc.aestronglyMeasurable) (.of_forall fun x ↦ by simp)
    rw [fourierTransform_def, integral_add_measure hi1 hi2, ← fourierTransform_def,
      ← fourierTransform_def, fourierTransform_congr_ae hg_ae1 γ,
      fourierTransform_congr_ae hg_ae2 γ, fourierTransform_zero, add_zero]
  have hres := hframe g hg_mem
  rwa [hft_eq, hel_sum] at hres

/-- **Theorem 3.10 (`thm3.10`)**: if `μ` and `lam` are finite Borel measures on `G` with
`μ lam.support = 0` and `ν` is a `(p, q)`-frame measure for `μ + lam` with bounds `A, B`, then `ν`
is a `(p, q)`-frame measure for both `μ` and `lam` with the same bounds `A, B`. -/
theorem isPQFrameMeasureWith_of_add_of_measure_support_eq_zero [SecondCountableTopology G]
    [OpensMeasurableSpace G] {p q A B : ℝ} {μ lam : Measure G} [IsFiniteMeasure μ]
    [IsFiniteMeasure lam] {ν : Measure (PontryaginDual (Multiplicative G))}
    (hzero : μ lam.support = 0) (h : IsPQFrameMeasureWith p q A B (μ + lam) ν) :
    IsPQFrameMeasureWith p q A B μ ν ∧ IsPQFrameMeasureWith p q A B lam ν := by
  have hlam : IsPQFrameMeasureWith p q A B lam ν :=
    isPQFrameMeasureWith_left_of_add (Measure.measure_compl_support (μ := lam)) hzero
      (add_comm μ lam ▸ h)
  have hμ_compl : μ (μ.support \ lam.support)ᶜ = 0 := by
    have hsub : (μ.support \ lam.support)ᶜ ⊆ (μ.support)ᶜ ∪ lam.support := by
      intro x hx; by_cases h1 : x ∈ μ.support
      · exact Or.inr (by_contra fun h2 ↦ hx ⟨h1, h2⟩)
      · exact Or.inl h1
    exact measure_mono_null hsub
      (measure_union_null (Measure.measure_compl_support (μ := μ)) hzero)
  have hlam_diff : lam (μ.support \ lam.support) = 0 :=
    measure_mono_null (Set.sdiff_subset_compl _ _) (Measure.measure_compl_support (μ := lam))
  exact ⟨isPQFrameMeasureWith_left_of_add hμ_compl hlam_diff h, hlam⟩

/-- **Proposition 3.12 (`pro3.12`)**: restriction of `μ` to a measurable set `E` preserves
`(p, q)`-frame bounds `A, B`. -/
theorem isPQFrameMeasureWith_restrict {p q A B : ℝ} {μ : Measure G}
    {ν : Measure (PontryaginDual (Multiplicative G))} {E : Set G} (hE : MeasurableSet E)
    (h : IsPQFrameMeasureWith p q A B μ ν) :
    IsPQFrameMeasureWith p q A B (μ.restrict E) ν := by
  rcases isPQFrameMeasureWith_iff.1 h with ⟨hp, hq, hA, hAB, hframe⟩
  refine isPQFrameMeasureWith_iff.2 ⟨hp, hq, hA, hAB, fun f hf ↦ ?_⟩
  let g : G → ℂ := E.indicator f
  have hel : eLpNorm g (ENNReal.ofReal p) μ = eLpNorm f (ENNReal.ofReal p) (μ.restrict E) :=
    eLpNorm_indicator_eq_eLpNorm_restrict hE.nullMeasurableSet
  have hft : fourierTransform μ g = fourierTransform (μ.restrict E) f := by
    ext γ
    rw [fourierTransform_def, fourierTransform_def]
    have hind : (fun x ↦ g x * star (charPairing x γ)) =
        E.indicator (fun x ↦ f x * star (charPairing x γ)) := by
      ext x; by_cases hx : x ∈ E <;> simp [g, hx]
    rw [hind, integral_indicator hE]
  have hres := hframe g (memLp_iff.2 (hel ▸ hf.eLpNorm_lt_top))
  rwa [hft, hel] at hres

/-- **Proposition 3.12 (`pro3.12`, positive measure version)**: if `0 < μ E` for measurable `E`,
then `μ.restrict E` is nonzero and preserves the `(p, q)`-frame bounds `A, B`. -/
theorem isPQFrameMeasureWith_restrict_of_pos {p q A B : ℝ} {μ : Measure G}
    {ν : Measure (PontryaginDual (Multiplicative G))} {E : Set G} (hE : MeasurableSet E)
    (hEpos : 0 < μ E) (h : IsPQFrameMeasureWith p q A B μ ν) :
    μ.restrict E ≠ 0 ∧ IsPQFrameMeasureWith p q A B (μ.restrict E) ν :=
  ⟨fun h0 ↦ hEpos.ne' (by
    have h1 : (μ.restrict E) Set.univ = 0 := by rw [h0]; rfl
    rwa [Measure.restrict_apply_univ] at h1), isPQFrameMeasureWith_restrict hE h⟩

end DecompositionAndRestriction

end GroupScope

end Papers.arxiv_2103_14993
