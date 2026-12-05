module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lin Zhao, "Cocompact imbedding theorem for
   functions of bounded variation into Lorentz spaces", arXiv:2112.02327,
   https://arxiv.org/abs/2112.02327. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_02327.Prelims

/-!
# Lattice Localization for Cocompact Embedding of $\dot{BV}(\mathbb{R}^N)$

This module formalizes Step 1 of the proof of Theorem 2.1 in Lin Zhao,
*Cocompact imbedding theorem for functions of bounded variation into Lorentz spaces*
(`arXiv:2112.02327v1`, `BV.tex` lines 153–185): every $\mathcal{D}$-vanishing sequence in
$\dot{BV}(\mathbb{R}^N)$ (`N ≥ 2`) that is uniformly bounded in both $L^\infty(\mathbb{R}^N)$ and
$L^1(\mathbb{R}^N)$ converges to `0` in $L^{1^\ast, q}(\mathbb{R}^N)$ for every
$1 < q \le 1^\ast = \frac{N}{N - 1}$.

## Main declarations

* `Papers.arxiv_2112_02327.cocompact_of_bdd_LInf_L1`: lattice localization estimate of `BV.tex`
  (Theorem 2.1, Step 1), establishing $L^{1^\ast, q}(\mathbb{R}^N)$ convergence to `0` for
  $\mathcal{D}$-vanishing sequences uniformly bounded in $L^\infty(\mathbb{R}^N)$ and
  $L^1(\mathbb{R}^N)$.
-/

public noncomputable section

namespace Papers.arxiv_2112_02327

open Filter MeasureTheory Metric Set TopologicalSpace Topology TauCeti BoundedVariation
open scoped ENNReal NNReal Topology

section UnitCubeTiling

private def intLatticePoint (N : ℕ) (y : Fin N → ℤ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i ↦ (y i : ℝ)

private def unitCube (N : ℕ) (y : Fin N → ℤ) : Opens (EuclideanSpace ℝ (Fin N)) :=
  openCube (fun i ↦ (y i : ℝ) + 1 / 2) (1 / 2)

private lemma mem_unitCube_iff {N : ℕ} {y : Fin N → ℤ} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ (unitCube N y : Set (EuclideanSpace ℝ (Fin N))) ↔
      ∀ i : Fin N, (y i : ℝ) < x.ofLp i ∧ x.ofLp i < (y i : ℝ) + 1 := by
  rw [unitCube, mem_openCube_iff_forall (by norm_num : (0 : ℝ) < 1 / 2)]
  refine forall_congr' fun i ↦ ?_
  rw [abs_lt]
  constructor <;> intro h <;> constructor <;> linarith

private lemma volume_unitCube (N : ℕ) (y : Fin N → ℤ) :
    (volume : Measure (EuclideanSpace ℝ (Fin N)))
      (unitCube N y : Set (EuclideanSpace ℝ (Fin N))) = 1 := by
  rw [unitCube, volume_openCube _ (by norm_num : (0 : ℝ) < 1 / 2)]
  norm_num

private lemma pairwise_disjoint_unitCube (N : ℕ) :
    Pairwise fun y₁ y₂ : Fin N → ℤ ↦
      Disjoint (unitCube N y₁ : Set (EuclideanSpace ℝ (Fin N)))
        (unitCube N y₂ : Set (EuclideanSpace ℝ (Fin N))) := by
  intro y₁ y₂ hne
  rw [disjoint_left]
  intro x hx₁ hx₂
  rw [mem_unitCube_iff] at hx₁ hx₂
  apply hne
  ext i
  have hlt1 : (y₁ i : ℝ) < (y₂ i : ℝ) + 1 := (hx₁ i).1.trans (hx₂ i).2
  have hlt2 : (y₂ i : ℝ) < (y₁ i : ℝ) + 1 := (hx₂ i).1.trans (hx₁ i).2
  have h1 : y₁ i < y₂ i + 1 := by exact_mod_cast hlt1
  have h2 : y₂ i < y₁ i + 1 := by exact_mod_cast hlt2
  omega

private lemma volume_hyperplane_coord_eq_zero (N : ℕ) (i : Fin N) (c : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin N)))
      {x : EuclideanSpace ℝ (Fin N) | x.ofLp i = c} = 0 := by
  classical
  let K : Submodule ℝ (Fin N → ℝ) := LinearMap.ker (LinearMap.proj i)
  have hK : K ≠ ⊤ := by
    intro htop
    have hmem : Pi.single i (1 : ℝ) ∈ K := htop ▸ Submodule.mem_top
    simp [K] at hmem
  have hK0 : (volume : Measure (Fin N → ℝ)) (K : Set (Fin N → ℝ)) = 0 :=
    Measure.addHaar_submodule volume K hK
  have hpre : {x : EuclideanSpace ℝ (Fin N) | x.ofLp i = c} =
      WithLp.ofLp ⁻¹' ((fun v : Fin N → ℝ ↦ v + (-Pi.single i c)) ⁻¹' (K : Set (Fin N → ℝ))) := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, SetLike.mem_coe, LinearMap.mem_ker,
      LinearMap.proj_apply, Pi.add_apply, Pi.neg_apply, Pi.single_eq_same, K]
    exact ⟨fun h ↦ by simp [h], fun h ↦ by linarith⟩
  have hmeas_pre : MeasurableSet
      ((fun v : Fin N → ℝ ↦ v + (-Pi.single i c)) ⁻¹' (K : Set (Fin N → ℝ))) :=
    K.isClosed_of_finiteDimensional.measurableSet.preimage (by fun_prop)
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin N)).measure_preimage hmeas_pre.nullMeasurableSet,
    measure_preimage_add_right, hK0]

private lemma volume_compl_iUnion_unitCube (N : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin N)))
      (⋃ y : Fin N → ℤ, (unitCube N y : Set (EuclideanSpace ℝ (Fin N))))ᶜ = 0 := by
  have hsub : (⋃ y : Fin N → ℤ, (unitCube N y : Set (EuclideanSpace ℝ (Fin N))))ᶜ ⊆
      ⋃ (i : Fin N) (m : ℤ), {x : EuclideanSpace ℝ (Fin N) | x.ofLp i = (m : ℝ)} := by
    intro x hx
    simp only [mem_compl_iff, mem_iUnion, mem_unitCube_iff] at hx
    by_contra hnot
    simp only [mem_iUnion, mem_ofPred_eq, not_exists] at hnot
    apply hx
    have hcoord : ∀ i : Fin N, ∃ m : ℤ, (m : ℝ) < x.ofLp i ∧ x.ofLp i < (m : ℝ) + 1 := by
      intro i
      refine ⟨⌊x.ofLp i⌋, ?_, Int.lt_floor_add_one (x.ofLp i)⟩
      exact lt_of_le_of_ne (Int.floor_le (x.ofLp i)) (Ne.symm (hnot i ⌊x.ofLp i⌋))
    choose y hy using hcoord
    exact ⟨y, hy⟩
  refine measure_mono_null hsub ?_
  refine measure_iUnion_null fun i ↦ measure_iUnion_null fun m ↦ ?_
  exact volume_hyperplane_coord_eq_zero N i (m : ℝ)

private lemma tsum_eLpNorm_one_unitCube_le {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : AEStronglyMeasurable f volume) :
    ∑' y : Fin N → ℤ, eLpNorm f 1 (volume.restrict (unitCube N y : Set _)) ≤
      eLpNorm f 1 volume := by
  have hmeas : ∀ y : Fin N → ℤ, MeasurableSet (unitCube N y : Set (EuclideanSpace ℝ (Fin N))) :=
    fun y ↦ (unitCube N y).isOpen.measurableSet
  simp_rw [eLpNorm_one_eq_lintegral_eNorm hf.restrict, eLpNorm_one_eq_lintegral_eNorm hf]
  rw [← lintegral_iUnion hmeas (pairwise_disjoint_unitCube N)]
  exact setLIntegral_le_lintegral _ _

private lemma tsum_totalVariationOn_unitCube_le {N : ℕ} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf : LocallyIntegrable f volume) :
    ∑' y : Fin N → ℤ, totalVariationOn volume (unitCube N y) f ≤ totalVariationOn volume ⊤ f := by
  classical
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  have hsum_eq : ∀ t : Finset (Fin N → ℤ),
      ∑ y ∈ t, totalVariationOn volume (unitCube N y) f =
        totalVariationOn volume (t.sup (unitCube N)) f := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Finset.sup_empty (f := unitCube N)]
      refine ((totalVariationOn_le_iff (E := EuclideanSpace ℝ (Fin N)).mpr fun φ _ ↦ ?_).antisymm
        zero_le).symm
      have hφ0 : φ = 0 := by
        ext1 x
        exact image_eq_zero_of_notMem_tsupport fun hx ↦ φ.tsupport_subset hx
      subst hφ0
      simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sup_insert, ih]
      have hdisj : Disjoint (unitCube N a) (t.sup (unitCube N)) := by
        rw [Finset.disjoint_sup_right]
        intro b hb
        exact Opens.coe_disjoint.mp
          (pairwise_disjoint_unitCube N (ne_of_mem_of_not_mem hb ha).symm)
      exact (totalVariationOn_sup_of_disjoint (hf.locallyIntegrableOn _) hdisj).symm
  rw [hsum_eq s]
  exact totalVariationOn_mono le_top

end UnitCubeTiling

section LocalCubeEstimate

private lemma dotBVSobolevExp_lt_three {N : ℕ} (hN : 2 ≤ N) : dotBVSobolevExp N < 3 := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [dotBVSobolevExp_def, show (3 : ℝ≥0∞) = ENNReal.ofReal 3 from by norm_num,
    ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  rw [div_lt_iff₀ (by linarith)]
  linarith

private lemma eLpNorm_three_rpow_unitCube_le {N : ℕ} (y : Fin N → ℤ)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    {M : ℝ} (hf_LInf : eLpNorm f ∞ volume ≤ ENNReal.ofReal M) :
    eLpNorm f 3 (volume.restrict (unitCube N y : Set _)) ^ (3 : ℝ) ≤
      ENNReal.ofReal M ^ (2 : ℝ) * eLpNorm f 1 (volume.restrict (unitCube N y : Set _)) := by
  set ν : Measure (EuclideanSpace ℝ (Fin N)) := volume.restrict (unitCube N y : Set _)
  have hae : ∀ᵐ x ∂ν, ‖f x‖ₑ ≤ ENNReal.ofReal M :=
    ae_restrict_of_ae (ae_le_eLpNormEssSup.mono fun _ hx ↦
      (eLpNorm_exponent_top hf_meas ▸ hx).trans hf_LInf)
  have h3 : eLpNorm f 3 ν ^ (3 : ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (3 : ℝ) ∂ν := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf_meas.restrict,
      ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num),
      ENNReal.rpow_one]
  rw [h3, eLpNorm_one_eq_lintegral_eNorm hf_meas.restrict,
    ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)]
  refine lintegral_mono_ae (hae.mono fun x hx ↦ ?_)
  have hsplit : ‖f x‖ₑ ^ (3 : ℝ) = ‖f x‖ₑ ^ (2 : ℝ) * ‖f x‖ₑ := by
    have h3eq : (3 : ℝ) = 2 + 1 := by norm_num
    rw [h3eq, ENNReal.rpow_add_of_nonneg (x := ‖f x‖ₑ) (2 : ℝ) (1 : ℝ) (by norm_num) zero_le_one,
      ENNReal.rpow_one]
  rw [hsplit]
  gcongr

private lemma eLorentzNorm_rpow_unitCube_le {N : ℕ} (hN : 2 ≤ N) {q : ℝ≥0∞}
    (hq1 : 1 < q) (hqstar : q ≤ dotBVSobolevExp N)
    {C₁ : ℝ≥0∞}
    (hC₁ : ∀ (y : EuclideanSpace ℝ (Fin N)) (u : EuclideanSpace ℝ (Fin N) → ℝ),
      LocallyIntegrable u volume →
      eLorentzNorm u (dotBVSobolevExp N) q
          (volume.restrict (openCube (fun i ↦ y.ofLp i + 1 / 2) (1 / 2) :
            Set (EuclideanSpace ℝ (Fin N)))) ≤
        C₁ * (eLpNorm u 1
            (volume.restrict (openCube (fun i ↦ y.ofLp i + 1 / 2) (1 / 2) :
              Set (EuclideanSpace ℝ (Fin N)))) +
          totalVariationOn volume (openCube (fun i ↦ y.ofLp i + 1 / 2) (1 / 2)) u))
    {M : ℝ} (y : Fin N → ℤ) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_loc : LocallyIntegrable f volume) (hf_LInf : eLpNorm f ∞ volume ≤ ENNReal.ofReal M) :
    let α := (q.toReal - 1) / 3
    let C₂ := garlingEmbeddingConst (dotBVSobolevExp N) 3 q 3 1
    eLorentzNorm f (dotBVSobolevExp N) q (volume.restrict (unitCube N y : Set _)) ^ q.toReal ≤
      (C₁ * (C₂ ^ (q.toReal - 1) * ENNReal.ofReal M ^ (2 * α))) *
        (eLpNorm f 1 (volume.restrict (unitCube N y : Set _)) +
          totalVariationOn volume (unitCube N y) f) *
        (⨆ z : Fin N → ℤ, eLpNorm f 1 (volume.restrict (unitCube N z : Set _))) ^ α := by
  intro α C₂
  set p₁ := dotBVSobolevExp N
  set ν : Measure (EuclideanSpace ℝ (Fin N)) := volume.restrict (unitCube N y : Set _)
  have hp₁0 : p₁ ≠ 0 := dotBVSobolevExp_ne_zero hN
  have hp₁top : p₁ ≠ ∞ := dotBVSobolevExp_ne_top N
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  have hqtop : q ≠ ∞ := ne_top_of_le_ne_top hp₁top hqstar
  have hq_gt1 : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hqtop hq1
  have hq_sub_pos : 0 < q.toReal - 1 := sub_pos.2 hq_gt1
  have hα_pos : 0 < α := div_pos hq_sub_pos (by norm_num)
  have hν_univ : ν univ = 1 := by rw [Measure.restrict_apply_univ, volume_unitCube]
  have hb1 : eLorentzNorm f p₁ q ν ≤
      C₁ * (eLpNorm f 1 ν + totalVariationOn volume (unitCube N y) f) := by
    have hcube : openCube (fun i ↦ (intLatticePoint N y).ofLp i + 1 / 2) (1 / 2) =
        unitCube N y := by
      ext x; simp [intLatticePoint, unitCube]
    simpa only [hcube] using hC₁ (intLatticePoint N y) f hf_loc
  have hb2 : eLorentzNorm f p₁ q ν ≤ C₂ * eLpNorm f 3 ν := by
    have hg := eLorentzNorm_le_of_primary_lt f hp₁0 (dotBVSobolevExp_lt_three hN)
      hq0 (by norm_num : (3 : ℝ≥0∞) ≠ 0) (hν_univ ▸ ENNReal.one_ne_top)
    rw [hν_univ, eLorentzNorm_same_eq_eLpNorm hf_loc.aestronglyMeasurable.restrict 3] at hg
    exact hg
  have hb3 : eLorentzNorm f p₁ q ν ^ (q.toReal - 1) ≤
      (C₂ ^ (q.toReal - 1) * ENNReal.ofReal M ^ (2 * α)) *
        (⨆ z : Fin N → ℤ, eLpNorm f 1 (volume.restrict (unitCube N z : Set _))) ^ α := by
    have hsup_le : eLpNorm f 1 ν ≤
        ⨆ z : Fin N → ℤ, eLpNorm f 1 (volume.restrict (unitCube N z : Set _)) :=
      le_iSup (fun z : Fin N → ℤ ↦ eLpNorm f 1 (volume.restrict (unitCube N z : Set _))) y
    have h3_le := eLpNorm_three_rpow_unitCube_le y hf_loc.aestronglyMeasurable hf_LInf
    calc eLorentzNorm f p₁ q ν ^ (q.toReal - 1)
        ≤ (C₂ * eLpNorm f 3 ν) ^ (q.toReal - 1) :=
          ENNReal.rpow_le_rpow hb2 hq_sub_pos.le
      _ = C₂ ^ (q.toReal - 1) * (eLpNorm f 3 ν ^ (3 : ℝ)) ^ α := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq_sub_pos.le, ← ENNReal.rpow_mul]
          congr 2; dsimp only [α]; ring
      _ ≤ C₂ ^ (q.toReal - 1) * (ENNReal.ofReal M ^ (2 : ℝ) * eLpNorm f 1 ν) ^ α := by
          gcongr
      _ = (C₂ ^ (q.toReal - 1) * ENNReal.ofReal M ^ (2 * α)) * eLpNorm f 1 ν ^ α := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hα_pos.le, ← ENNReal.rpow_mul, mul_assoc]
      _ ≤ (C₂ ^ (q.toReal - 1) * ENNReal.ofReal M ^ (2 * α)) *
            (⨆ z : Fin N → ℤ, eLpNorm f 1 (volume.restrict (unitCube N z : Set _))) ^ α := by
          gcongr
  have hsplit_q : eLorentzNorm f p₁ q ν ^ q.toReal =
      eLorentzNorm f p₁ q ν * eLorentzNorm f p₁ q ν ^ (q.toReal - 1) := by
    have hq_eq : q.toReal = 1 + (q.toReal - 1) := by ring
    conv_lhs =>
      rw [hq_eq, ENNReal.rpow_add_of_nonneg _ _ zero_le_one hq_sub_pos.le, ENNReal.rpow_one]
  calc eLorentzNorm f p₁ q ν ^ q.toReal
      = eLorentzNorm f p₁ q ν * eLorentzNorm f p₁ q ν ^ (q.toReal - 1) := hsplit_q
    _ ≤ (C₁ * (eLpNorm f 1 ν + totalVariationOn volume (unitCube N y) f)) *
          ((C₂ ^ (q.toReal - 1) * ENNReal.ofReal M ^ (2 * α)) *
            (⨆ z : Fin N → ℤ, eLpNorm f 1 (volume.restrict (unitCube N z : Set _))) ^ α) :=
        mul_le_mul' hb1 hb3
    _ = (C₁ * (C₂ ^ (q.toReal - 1) * ENNReal.ofReal M ^ (2 * α))) *
          (eLpNorm f 1 ν + totalVariationOn volume (unitCube N y) f) *
          (⨆ z : Fin N → ℤ, eLpNorm f 1 (volume.restrict (unitCube N z : Set _))) ^ α := by
        ring

private lemma eLorentzNorm_rpow_le_tsum_unitCube {N : ℕ} (hN : 2 ≤ N) {q : ℝ≥0∞}
    (hq1 : 1 < q) (hqstar : q ≤ dotBVSobolevExp N)
    {C₁ : ℝ≥0∞}
    (hC₁ : ∀ (y : EuclideanSpace ℝ (Fin N)) (u : EuclideanSpace ℝ (Fin N) → ℝ),
      LocallyIntegrable u volume →
      eLorentzNorm u (dotBVSobolevExp N) q
          (volume.restrict (openCube (fun i ↦ y.ofLp i + 1 / 2) (1 / 2) :
            Set (EuclideanSpace ℝ (Fin N)))) ≤
        C₁ * (eLpNorm u 1
            (volume.restrict (openCube (fun i ↦ y.ofLp i + 1 / 2) (1 / 2) :
              Set (EuclideanSpace ℝ (Fin N)))) +
          totalVariationOn volume (openCube (fun i ↦ y.ofLp i + 1 / 2) (1 / 2)) u))
    {M : ℝ} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_loc : LocallyIntegrable f volume) (hf_LInf : eLpNorm f ∞ volume ≤ ENNReal.ofReal M) :
    let α := (q.toReal - 1) / 3
    let C₂ := garlingEmbeddingConst (dotBVSobolevExp N) 3 q 3 1
    eLorentzNorm f (dotBVSobolevExp N) q volume ^ q.toReal ≤
      (C₁ * (C₂ ^ (q.toReal - 1) * ENNReal.ofReal M ^ (2 * α))) *
        (eLpNorm f 1 volume + totalVariationOn volume ⊤ f) *
        (⨆ z : Fin N → ℤ, eLpNorm f 1 (volume.restrict (unitCube N z : Set _))) ^ α := by
  intro α C₂
  have hp₁top : dotBVSobolevExp N ≠ ∞ := dotBVSobolevExp_ne_top N
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  have hqtop : q ≠ ∞ := ne_top_of_le_ne_top hp₁top hqstar
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  have hqp : q.toReal ≤ (dotBVSobolevExp N).toReal := ENNReal.toReal_mono hp₁top hqstar
  have hpart := eLorentzNorm_rpow_le_tsum_restrict f (volume : Measure (EuclideanSpace ℝ (Fin N)))
    (fun y : Fin N → ℤ ↦ (unitCube N y).isOpen.measurableSet)
    (pairwise_disjoint_unitCube N) (volume_compl_iUnion_unitCube N) hq_pos hqp
  rw [ENNReal.ofReal_toReal hp₁top, ENNReal.ofReal_toReal hqtop] at hpart
  set K₀ := C₁ * (C₂ ^ (q.toReal - 1) * ENNReal.ofReal M ^ (2 * α))
  set S₀ := (⨆ z : Fin N → ℤ, eLpNorm f 1 (volume.restrict (unitCube N z : Set _))) ^ α
  have hL1_sum := tsum_eLpNorm_one_unitCube_le hf_loc.aestronglyMeasurable
  have htv_sum := tsum_totalVariationOn_unitCube_le hf_loc
  calc eLorentzNorm f (dotBVSobolevExp N) q volume ^ q.toReal
      ≤ ∑' y : Fin N → ℤ,
          eLorentzNorm f (dotBVSobolevExp N) q
            (volume.restrict (unitCube N y : Set _)) ^ q.toReal :=
        hpart
    _ ≤ ∑' y : Fin N → ℤ,
          K₀ * ((eLpNorm f 1 (volume.restrict (unitCube N y : Set _)) +
            totalVariationOn volume (unitCube N y) f) * S₀) :=
        tsum_le_tsum fun y ↦ by
          simpa only [K₀, S₀, mul_assoc] using
            eLorentzNorm_rpow_unitCube_le hN hq1 hqstar hC₁ y hf_loc hf_LInf
    _ = K₀ * ((∑' y : Fin N → ℤ, eLpNorm f 1 (volume.restrict (unitCube N y : Set _)) +
          ∑' y : Fin N → ℤ, totalVariationOn volume (unitCube N y) f) * S₀) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, tsum_add]
    _ ≤ K₀ * ((eLpNorm f 1 volume + totalVariationOn volume ⊤ f) * S₀) := by gcongr
    _ = K₀ * (eLpNorm f 1 volume + totalVariationOn volume ⊤ f) * S₀ := by ring

end LocalCubeEstimate

section Step1Proof

private lemma eLpNorm_unitCube_eq_scaleShift_zero {N : ℕ} [NeZero N] (y : Fin N → ℤ)
    (w : DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))) :
    eLpNorm (w : EuclideanSpace ℝ (Fin N) → ℝ) 1 (volume.restrict (unitCube N y : Set _)) =
      eLpNorm (DotBV.scaleShift 0 (-intLatticePoint N y) w : EuclideanSpace ℝ (Fin N) → ℝ) 1
        (volume.restrict (unitCube N 0 : Set _)) := by
  let z := intLatticePoint N y
  have hpre : (· + z) ⁻¹' (unitCube N y : Set (EuclideanSpace ℝ (Fin N))) =
      (unitCube N 0 : Set _) := by
    ext x
    simp only [mem_preimage, mem_unitCube_iff, PiLp.add_apply, Pi.zero_apply, Int.cast_zero,
      zero_add]
    refine forall_congr' fun i ↦ ?_
    have hzi : z.ofLp i = (y i : ℝ) := rfl
    rw [hzi]
    constructor <;> intro h <;> constructor <;> linarith
  have hmp : MeasurePreserving (· + z) (volume.restrict (unitCube N 0 : Set _))
      (volume.restrict (unitCube N y : Set _)) := by
    have h := (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin N))) z
      ).restrict_preimage_emb (measurableEmbedding_addRight z) (unitCube N y : Set _)
    rwa [hpre] at h
  have heq := hmp.equimeasurableENorm_comp w.locallyIntegrable.aestronglyMeasurable.restrict
  have hshift_ae :
      ((w : EuclideanSpace ℝ (Fin N) → ℝ) ∘ (· + z)) =ᵐ[volume.restrict (unitCube N 0 : Set _)]
        (DotBV.scaleShift 0 (-z) w : EuclideanSpace ℝ (Fin N) → ℝ) := by
    refine ae_restrict_of_ae ?_
    filter_upwards [DotBV.scaleShift_apply_ae (μ := (volume : Measure (EuclideanSpace ℝ (Fin N))))
      0 (-z) w] with x hx
    simp only [Function.comp_apply, hx, dotBVScaleShiftFun_apply, mul_zero, zpow_zero, one_mul,
      one_smul, sub_neg_eq_add]
  rw [← heq.eLpNorm_eq
    (w.locallyIntegrable.aestronglyMeasurable.restrict.comp_quasiMeasurePreserving
      hmp.quasiMeasurePreserving)
    w.locallyIntegrable.aestronglyMeasurable.restrict 1]
  exact eLpNorm_congr_ae hshift_ae

private lemma tendsto_iSup_eLpNorm_unitCube_zero {N : ℕ} [NeZero N]
    {u : ℕ → DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))}
    (hu : IsScaleShiftVanishing N u) :
    Tendsto
      (fun k ↦ ⨆ y : Fin N → ℤ,
        eLpNorm (u k : EuclideanSpace ℝ (Fin N) → ℝ) 1 (volume.restrict (unitCube N y : Set _)))
      atTop (𝓝 0) := by
  classical
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_contra hnot
  have hfreq : Filter.Frequently
      (fun k ↦ ¬ ⨆ y : Fin N → ℤ,
        eLpNorm (u k : EuclideanSpace ℝ (Fin N) → ℝ) 1 (volume.restrict (unitCube N y : Set _)) ≤
          ε)
      atTop :=
    Filter.not_eventually.1 hnot
  obtain ⟨φ, hφ_mono, hφ_gt⟩ := extraction_of_frequently_atTop hfreq
  have hex_y : ∀ m : ℕ, ∃ y : Fin N → ℤ,
      ε < eLpNorm (u (φ m) : EuclideanSpace ℝ (Fin N) → ℝ) 1
        (volume.restrict (unitCube N y : Set _)) := fun m ↦
    lt_iSup_iff.1 (not_le.1 (hφ_gt m))
  choose y hy using hex_y
  let Y : ℕ → EuclideanSpace ℝ (Fin N) := fun k ↦
    if hk : ∃ m : ℕ, φ m = k then -intLatticePoint N (y (Classical.choose hk)) else 0
  have hY_spec : ∀ m : ℕ, Y (φ m) = -intLatticePoint N (y m) := by
    intro m
    have hex : ∃ m' : ℕ, φ m' = φ m := ⟨m, rfl⟩
    simp only [Y, dite_eq_left hex]
    rw [hφ_mono.injective (Classical.choose_spec hex)]
  have hw := ((isScaleShiftVanishing_iff N u).1 hu (fun _ ↦ 0) Y).comp hφ_mono.tendsto_atTop
  let K : Set (EuclideanSpace ℝ (Fin N)) := closure (unitCube N 0 : Set _)
  have hK : IsCompact K := (isBounded_openCube _ _).isCompact_closure
  have hlim := hw.tendsto_setLIntegral K hK
  have hlower : ∀ m : ℕ, ε ≤
      ∫⁻ x in K,
        ‖(DotBV.scaleShift (0 : ℤ) (Y (φ m)) (u (φ m)) : EuclideanSpace ℝ (Fin N) → ℝ) x -
          (0 : DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))) x‖ₑ ∂volume := by
    intro m
    have hae : (fun x ↦
        ‖(DotBV.scaleShift (0 : ℤ) (Y (φ m)) (u (φ m)) : EuclideanSpace ℝ (Fin N) → ℝ) x -
          (0 : DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))) x‖ₑ) =ᵐ[volume.restrict K]
        fun x ↦
          ‖(DotBV.scaleShift (0 : ℤ) (-intLatticePoint N (y m)) (u (φ m)) :
            EuclideanSpace ℝ (Fin N) → ℝ) x‖ₑ := by
      refine ae_restrict_of_ae ?_
      filter_upwards [DotBV.coeFn_zero (μ := (volume : Measure (EuclideanSpace ℝ (Fin N))))]
        with x hx0
      rw [hY_spec m, hx0, Pi.zero_apply, sub_zero]
    rw [lintegral_congr_ae hae]
    have hmeas_m : AEStronglyMeasurable
        (DotBV.scaleShift (0 : ℤ) (-intLatticePoint N (y m)) (u (φ m)) :
          EuclideanSpace ℝ (Fin N) → ℝ) volume :=
      (DotBV.scaleShift (0 : ℤ) (-intLatticePoint N (y m))
        (u (φ m))).locallyIntegrable.aestronglyMeasurable
    calc ε ≤ eLpNorm (u (φ m) : EuclideanSpace ℝ (Fin N) → ℝ) 1
              (volume.restrict (unitCube N (y m) : Set _)) := (hy m).le
      _ = eLpNorm (DotBV.scaleShift (0 : ℤ) (-intLatticePoint N (y m)) (u (φ m)) :
            EuclideanSpace ℝ (Fin N) → ℝ) 1 (volume.restrict (unitCube N 0 : Set _)) :=
          eLpNorm_unitCube_eq_scaleShift_zero (y m) (u (φ m))
      _ = ∫⁻ x in (unitCube N 0 : Set _),
            ‖(DotBV.scaleShift (0 : ℤ) (-intLatticePoint N (y m)) (u (φ m)) :
              EuclideanSpace ℝ (Fin N) → ℝ) x‖ₑ ∂volume :=
          eLpNorm_one_eq_lintegral_eNorm hmeas_m.restrict
      _ ≤ ∫⁻ x in K,
            ‖(DotBV.scaleShift (0 : ℤ) (-intLatticePoint N (y m)) (u (φ m)) :
              EuclideanSpace ℝ (Fin N) → ℝ) x‖ₑ ∂volume :=
          lintegral_mono_set subset_closure
  have hlim_ge : ε ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim (.of_forall hlower)
  exact (not_lt_of_ge hlim_ge) hε

/-- **Step 1 of Theorem 2.1 (`BV.tex`, lines 153–185).** For `N ≥ 2` and
`1 < q ≤ 1* = dotBVSobolevExp N`, any $\mathcal{D}$-vanishing sequence in $\dot{BV}(\mathbb{R}^N)$
that is uniformly bounded in both $L^\infty(\mathbb{R}^N)$ and $L^1(\mathbb{R}^N)$ converges to `0`
in $L^{1^\ast, q}(\mathbb{R}^N)$. -/
theorem cocompact_of_bdd_LInf_L1 {N : ℕ} [NeZero N] (hN : 2 ≤ N) {q : ℝ≥0∞}
    (hq1 : 1 < q) (hqstar : q ≤ dotBVSobolevExp N)
    {u : ℕ → DotBV (volume : Measure (EuclideanSpace ℝ (Fin N)))}
    (hu : IsScaleShiftVanishing N u) {M M₁ : ℝ}
    (hLInf : ∀ k, eLpNorm (u k : EuclideanSpace ℝ (Fin N) → ℝ) ∞ volume ≤ ENNReal.ofReal M)
    (hL1 : ∀ k, eLpNorm (u k : EuclideanSpace ℝ (Fin N) → ℝ) 1 volume ≤ ENNReal.ofReal M₁) :
    Tendsto
      (fun k ↦ eLorentzNorm (u k : EuclideanSpace ℝ (Fin N) → ℝ) (dotBVSobolevExp N) q volume)
      atTop (𝓝 0) := by
  have hp₁top : dotBVSobolevExp N ≠ ∞ := dotBVSobolevExp_ne_top N
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  have hqtop : q ≠ ∞ := ne_top_of_le_ne_top hp₁top hqstar
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  have hq_gt1 : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hqtop hq1
  have hα_pos : 0 < (q.toReal - 1) / 3 := div_pos (sub_pos.2 hq_gt1) (by norm_num)
  obtain ⟨C₁, hC₁top, hC₁⟩ := exists_eLorentzNorm_oneStar_q_le_bv_unitOpenCube_translate hN
  obtain ⟨C_bv, hC_bv⟩ := hu.bddAbove_norm
  set C₂ := garlingEmbeddingConst (dotBVSobolevExp N) 3 q 3 1
  set α := (q.toReal - 1) / 3
  set K₀ := C₁ * (C₂ ^ (q.toReal - 1) * ENNReal.ofReal M ^ (2 * α))
  set B₀ := ENNReal.ofReal M₁ + ENNReal.ofReal (max C_bv 0)
  have hC₂top : C₂ < ∞ :=
    garlingEmbeddingConst_lt_top (dotBVSobolevExp_ne_zero hN) (dotBVSobolevExp_lt_three hN)
      ENNReal.one_ne_top
  have hK₀top : K₀ < ∞ :=
    ENNReal.mul_lt_top hC₁top (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (sub_pos.2 hq_gt1).le hC₂top.ne)
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top))
  have hB₀top : B₀ < ∞ := ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩
  let supL1 : ℕ → ℝ≥0∞ := fun k ↦
    ⨆ z : Fin N → ℤ,
      eLpNorm (u k : EuclideanSpace ℝ (Fin N) → ℝ) 1 (volume.restrict (unitCube N z : Set _))
  have hsup_lim : Tendsto supL1 atTop (𝓝 0) := tendsto_iSup_eLpNorm_unitCube_zero hu
  have hrpow_lim : Tendsto (fun k ↦ K₀ * B₀ * supL1 k ^ α) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ supL1 k ^ α) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos hα_pos] using
        (ENNReal.continuous_rpow_const (y := α)).tendsto 0 |>.comp hsup_lim
    have h2 := ENNReal.Tendsto.const_mul (a := K₀ * B₀) h1
      (Or.inr (ENNReal.mul_lt_top hK₀top hB₀top).ne)
    simpa only [mul_zero] using h2
  have hbound_rpow : Tendsto
      (fun k ↦
        eLorentzNorm (u k : EuclideanSpace ℝ (Fin N) → ℝ) (dotBVSobolevExp N) q volume ^ q.toReal)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrpow_lim
      (fun _ ↦ zero_le) fun k ↦ ?_
    have hcube_k := eLorentzNorm_rpow_le_tsum_unitCube hN hq1 hqstar (hC₁ q hq1.le)
      (u k).locallyIntegrable (hLInf k)
    have hsum_k : eLpNorm (u k : EuclideanSpace ℝ (Fin N) → ℝ) 1 volume +
        totalVariationOn volume ⊤ (u k : EuclideanSpace ℝ (Fin N) → ℝ) ≤ B₀ := by
      rw [← DotBV.ofReal_norm (u k)]
      exact add_le_add (hL1 k) (ENNReal.ofReal_le_ofReal ((hC_bv ⟨k, rfl⟩).trans (le_max_left _ _)))
    refine hcube_k.trans ?_
    change K₀ * (eLpNorm (u k : EuclideanSpace ℝ (Fin N) → ℝ) 1 volume +
        totalVariationOn volume ⊤ (u k : EuclideanSpace ℝ (Fin N) → ℝ)) * supL1 k ^ α ≤
      K₀ * B₀ * supL1 k ^ α
    gcongr
  have hfinal : Tendsto
      (fun k ↦
        (eLorentzNorm (u k : EuclideanSpace ℝ (Fin N) → ℝ) (dotBVSobolevExp N) q volume ^
          q.toReal) ^ q.toReal⁻¹)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (inv_pos.2 hq_pos)] using
      (ENNReal.continuous_rpow_const (y := q.toReal⁻¹)).tendsto 0 |>.comp hbound_rpow
  refine hfinal.congr fun k ↦ ?_
  rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hq_pos.ne', ENNReal.rpow_one]

end Step1Proof

end Papers.arxiv_2112_02327
