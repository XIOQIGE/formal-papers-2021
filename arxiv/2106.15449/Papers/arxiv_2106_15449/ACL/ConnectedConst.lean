module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Creutz, Nikita Evseev, "An approach to
   metric space valued Sobolev maps via weak* derivatives", arXiv:2106.15449v1,
   https://arxiv.org/abs/2106.15449v1, DOI: https://doi.org/10.1515/agms-2023-0107. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_15449.ACL.CoordLines

import Mathlib.Topology.Connected.LocallyConnected
import TauCeti.MeasureTheory.Function.LocallyAEConst

/-!
# Constancy Along Coordinate Lines on Connected Domains

Proves that a function agreeing a.e. on an open preconnected domain
`Ω ⊆ EuclideanSpace ℝ (Fin n)` with coordinate-line constant representatives along every
coordinate direction is a.e. constant on `Ω`.

## Main declarations

- `Papers.arxiv_2106_15449.exists_ae_eq_const_of_ae_const_coordLine`.

## Source correspondence

Infrastructure supporting Section 4.2 (Theorem 1.2) of
`main.tex` (`arXiv:2106.15449v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2106_15449

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

/-! ### Constancy on connected domains -/

section ConnectedConst

private def replaceBefore {n : ℕ} (k : ℕ) (a x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if (i : ℕ) < k then x i else a i

private lemma ae_replaceBefore_not_mem {n : ℕ} (k : ℕ)
    {A : Set (Fin n → ℝ)} (hAm : MeasurableSet A) (hA0 : volume A = 0)
    (Bpi : Set (Fin n → ℝ)) :
    ∀ᵐ a : Fin n → ℝ ∂volume, volume {x ∈ Bpi | replaceBefore k a x ∈ A} = 0 := by
  let p : Fin n → Prop := fun i ↦ (i : ℕ) < k
  let e : (Fin n → ℝ) ≃ᵐ ({i : Fin n // p i} → ℝ) × ({i : Fin n // ¬ p i} → ℝ) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ) p
  have he : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piEquivPiSubtypeProd (fun _ ↦ ℝ) p
  have he_symm_apply (a x : Fin n → ℝ) :
      e.symm ((e x).1, (e a).2) = replaceBefore k a x := by
    funext i
    simp [e, p, replaceBefore]
  have hA_prod : (volume.prod volume) (e.symm ⁻¹' A) = 0 := by
    rw [he.symm.measure_preimage hAm.nullMeasurableSet, hA0]
  have hA_slice : ∀ᵐ r : ({i : Fin n // ¬ p i} → ℝ) ∂volume,
      volume {l : ({i : Fin n // p i} → ℝ) | (l, r) ∈ e.symm ⁻¹' A} = 0 := by
    have hmeas : MeasurableSet (e.symm ⁻¹' A) := hAm.preimage e.symm.measurable
    rw [Measure.prod_apply_symm hmeas] at hA_prod
    exact (lintegral_eq_zero_iff' (measurable_measure_prodMk_right hmeas).aemeasurable).1 hA_prod
  let BadR : Set ({i : Fin n // ¬ p i} → ℝ) :=
    {r | volume {l : ({i : Fin n // p i} → ℝ) | (l, r) ∈ e.symm ⁻¹' A} ≠ 0}
  have hBadR_null : volume BadR = 0 := by
    simpa only [BadR, ae_iff, not_not] using hA_slice
  have hBadA_null : volume (e ⁻¹' (univ ×ˢ BadR)) = 0 := by
    have heq : volume (e ⁻¹' (univ ×ˢ BadR)) = (volume.prod volume) (univ ×ˢ BadR) :=
      he.measure_preimage ((MeasurableSet.univ.prod
        ((measurable_measure_prodMk_right (hAm.preimage e.symm.measurable))
          (measurableSet_singleton 0).compl)).nullMeasurableSet)
    rw [heq, Measure.prod_prod, hBadR_null, mul_zero]
  rw [ae_iff]
  refine measure_mono_null (fun a ha ↦ ?_) hBadA_null
  change e a ∈ univ ×ˢ BadR
  refine ⟨mem_univ _, fun hzero ↦ ha ?_⟩
  refine measure_mono_null (t := e ⁻¹' ({l : ({i : Fin n // p i} → ℝ) |
      (l, (e a).2) ∈ e.symm ⁻¹' A} ×ˢ univ)) (fun x hx ↦ ⟨?_, mem_univ _⟩) ?_
  · simpa only [mem_preimage, mem_ofPred, ← he_symm_apply a x] using hx.2
  · have hmeas_l : MeasurableSet {l : ({i : Fin n // p i} → ℝ) | (l, (e a).2) ∈ e.symm ⁻¹' A} :=
      (hAm.preimage e.symm.measurable).preimage (measurable_id.prodMk measurable_const)
    have hpre := he.measure_preimage (hmeas_l.prod MeasurableSet.univ).nullMeasurableSet
    rw [hpre, Measure.prod_prod, hzero, zero_mul]

private lemma exists_ae_eq_const_on_box {n : ℕ} {β : Type*}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → β}
    (hf : ∀ j : Fin n, ∃ fRep : EuclideanSpace ℝ (Fin n) → β,
      fRep =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] f ∧
      ∀ᵐ y : (ℝ ∙ coordUnit j)ᗮ ∂volume, ∀ a b : ℝ, a ≤ b →
        (∀ t ∈ Icc a b, coordLine j y t ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
        ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, fRep (coordLine j y s) = fRep (coordLine j y t))
    {c d : Fin n → ℝ} (hcd : ∀ i, c i < d i)
    (hBsub : {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Ioo (c i) (d i)} ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ val : β, ∀ᵐ x ∂volume.restrict {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Ioo (c i) (d i)},
      f x = val := by
  classical
  choose fRep hfRep_ae hfRep_const using hf
  have hM_ex (j : Fin n) : ∃ M : Set (EuclideanSpace ℝ (Fin n)),
      {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) | fRep j x ≠ f x} ⊆ M ∧
        MeasurableSet M ∧ volume M = 0 := by
    refine exists_measurable_superset_of_null ?_
    have h' := (ae_restrict_iff' Ω.isOpen.measurableSet).1 (hfRep_ae j)
    simpa only [ae_iff, Classical.not_imp] using h'
  choose M hM_sub hM_meas hM_null using hM_ex
  have hBL_ex (j : Fin n) : ∃ BadL : Set (ℝ ∙ coordUnit j)ᗮ,
      {y : (ℝ ∙ coordUnit j)ᗮ | ¬ (∀ a b : ℝ, a ≤ b →
        (∀ t ∈ Icc a b, coordLine j y t ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
        ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, fRep j (coordLine j y s) = fRep j (coordLine j y t))} ⊆
        BadL ∧ MeasurableSet BadL ∧ volume BadL = 0 :=
    exists_measurable_superset_of_null (ae_iff.1 (hfRep_const j))
  choose BadL hBL_sub hBL_meas hBL_null using hBL_ex
  let Φ (j : Fin n) := TauCeti.orthogonalLineEquiv (coordUnit j) (norm_coordUnit j)
  let BadLE (j : Fin n) : Set (EuclideanSpace ℝ (Fin n)) := (Φ j).symm ⁻¹' (BadL j ×ˢ univ)
  have hBLE_meas (j : Fin n) : MeasurableSet (BadLE j) :=
    ((hBL_meas j).prod MeasurableSet.univ).preimage (Φ j).symm.continuous.measurable
  have hBLE_null (j : Fin n) : volume (BadLE j) = 0 := by
    have hΦj := TauCeti.measurePreserving_orthogonalLineEquiv (coordUnit j) (norm_coordUnit j)
    have hpre : (Φ j) ⁻¹' BadLE j = BadL j ×ˢ univ := by
      ext p
      simp [BadLE]
    rw [← hΦj.measure_preimage (hBLE_meas j).nullMeasurableSet, hpre, Measure.prod_prod,
      hBL_null j, zero_mul]
  let N : Set (EuclideanSpace ℝ (Fin n)) := (⋃ j : Fin n, M j) ∪ (⋃ j : Fin n, BadLE j)
  have hN_meas : MeasurableSet N :=
    (MeasurableSet.iUnion hM_meas).union (MeasurableSet.iUnion hBLE_meas)
  have hN_null : volume N = 0 :=
    measure_union_null (measure_iUnion_null hM_null) (measure_iUnion_null hBLE_null)
  let Api : Set (Fin n → ℝ) := WithLp.toLp 2 ⁻¹' N
  have hApi_meas : MeasurableSet Api := hN_meas.preimage (WithLp.measurable_toLp 2 (Fin n → ℝ))
  have hApi_null : volume Api = 0 := by
    rw [(PiLp.volume_preserving_toLp (Fin n)).measure_preimage hN_meas.nullMeasurableSet, hN_null]
  let Bpi : Set (Fin n → ℝ) := Set.univ.pi fun i ↦ Ioo (c i) (d i)
  have hBpi_open : IsOpen Bpi := isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo
  have hBpi_ne : Bpi.Nonempty :=
    ⟨fun i ↦ (c i + d i) / 2, fun i _ ↦ ⟨by linarith [hcd i], by linarith [hcd i]⟩⟩
  have hBpi_pos : 0 < volume Bpi := hBpi_open.measure_pos volume hBpi_ne
  have hall_a : ∀ᵐ a : Fin n → ℝ ∂volume,
      ∀ k : Fin (n + 1), volume {x ∈ Bpi | replaceBefore k.1 a x ∈ Api} = 0 :=
    ae_all_iff.2 fun k ↦ ae_replaceBefore_not_mem k.1 hApi_meas hApi_null Bpi
  obtain ⟨a, haBpi, ha_good⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hBpi_pos.ne' (ae_restrict_of_ae hall_a)
  have hBadX_meas (k : Fin (n + 1)) : MeasurableSet {x ∈ Bpi | replaceBefore k.1 a x ∈ Api} := by
    refine hBpi_open.measurableSet.inter (hApi_meas.preimage ?_)
    exact Measurable.of_eval fun i ↦ by
      by_cases hi : (i : ℕ) < k.1
      · simp only [replaceBefore, hi, ↓reduceIte]
        exact measurable_pi_apply i
      · simp [replaceBefore, hi]
  let BadX : Set (Fin n → ℝ) := ⋃ k : Fin (n + 1), {x ∈ Bpi | replaceBefore k.1 a x ∈ Api}
  have hBadX_meas' : MeasurableSet BadX := MeasurableSet.iUnion hBadX_meas
  have hBadX_null : volume BadX = 0 := measure_iUnion_null ha_good
  let B : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, x i ∈ Ioo (c i) (d i)}
  have hB_meas : MeasurableSet B := by
    have heq : B = WithLp.ofLp ⁻¹' Bpi := by ext x; simp [B, Bpi]
    exact heq ▸ hBpi_open.measurableSet.preimage (WithLp.measurable_ofLp 2 (Fin n → ℝ))
  let BadE : Set (EuclideanSpace ℝ (Fin n)) := WithLp.ofLp ⁻¹' BadX
  have hBadE_meas : MeasurableSet BadE :=
    hBadX_meas'.preimage (WithLp.measurable_ofLp 2 (Fin n → ℝ))
  have hBadE_null : volume BadE = 0 := by
    have hpre : WithLp.toLp 2 ⁻¹' BadE = BadX := rfl
    rw [← (PiLp.volume_preserving_toLp (Fin n)).measure_preimage hBadE_meas.nullMeasurableSet,
      hpre, hBadX_null]
  refine ⟨f (WithLp.toLp 2 a), ?_⟩
  rw [ae_restrict_iff' hB_meas]
  refine measure_mono_null (fun x hx ↦ ?_) hBadE_null
  obtain ⟨hxB, hxne⟩ := not_imp.1 hx
  by_contra hxBad
  have hxBpi : WithLp.ofLp x ∈ Bpi := fun i _ ↦ hxB i
  have hxnotBadX : WithLp.ofLp x ∉ BadX := hxBad
  have hstep : ∀ k : ℕ, k ≤ n →
      f (WithLp.toLp 2 (replaceBefore 0 a (WithLp.ofLp x))) =
        f (WithLp.toLp 2 (replaceBefore k a (WithLp.ofLp x))) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk_lt : k < n := hk
      have hk_le : k ≤ n := hk_lt.le
      rw [ih hk_le]
      let j : Fin n := ⟨k, hk_lt⟩
      let z₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (replaceBefore k a (WithLp.ofLp x))
      let z₁ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (replaceBefore (k + 1) a (WithLp.ofLp x))
      have hz₀B : z₀ ∈ B := fun i ↦ by
        dsimp [z₀, replaceBefore]
        split_ifs
        · exact hxB i
        · exact haBpi i (mem_univ i)
      have hz₁B : z₁ ∈ B := fun i ↦ by
        dsimp [z₁, replaceBefore]
        split_ifs
        · exact hxB i
        · exact haBpi i (mem_univ i)
      have hz₀N : z₀ ∉ N := fun hmem ↦ hxnotBadX <| mem_iUnion.2
        ⟨⟨k, Nat.lt_succ_of_le hk_le⟩, hxBpi, hmem⟩
      have hz₁N : z₁ ∉ N := fun hmem ↦ hxnotBadX <| mem_iUnion.2
        ⟨⟨k + 1, Nat.lt_succ_of_le hk⟩, hxBpi, hmem⟩
      have hz₀M : z₀ ∉ M j := fun hmem ↦ hz₀N (Or.inl (mem_iUnion.2 ⟨j, hmem⟩))
      have hz₁M : z₁ ∉ M j := fun hmem ↦ hz₁N (Or.inl (mem_iUnion.2 ⟨j, hmem⟩))
      have hz₀BL : z₀ ∉ BadLE j := fun hmem ↦ hz₀N (Or.inr (mem_iUnion.2 ⟨j, hmem⟩))
      have hf₀ : f z₀ = fRep j z₀ := by
        by_contra hne
        exact hz₀M (hM_sub j ⟨hBsub hz₀B, Ne.symm hne⟩)
      have hf₁ : f z₁ = fRep j z₁ := by
        by_contra hne
        exact hz₁M (hM_sub j ⟨hBsub hz₁B, Ne.symm hne⟩)
      let y := ((Φ j).symm z₀).1
      have hy_good : y ∉ BadL j := fun hmem ↦ hz₀BL ⟨hmem, trivial⟩
      have hy_const := not_not.1 fun hneg ↦ hy_good (hBL_sub j hneg)
      have hz₀_snd : ((Φ j).symm z₀).2 = a j := by
        rw [TauCeti.orthogonalLineEquiv_symm_snd]
        simp [z₀, replaceBefore, j]
      have hz₀_line : z₀ = coordLine j y (a j) := by
        simpa only [y, Φ, hz₀_snd] using (coordLine_orthogonalLineEquiv_symm j z₀).symm
      have hz₁_eq : z₁ = z₀ + (x j - a j) • coordUnit j := by
        ext i
        by_cases hij : i = j
        · subst hij
          simp [z₁, z₀, replaceBefore, j]
        · have hne : (i : ℕ) ≠ k := fun heq ↦ hij (Fin.ext heq)
          have hlt_iff : (i : ℕ) < k + 1 ↔ (i : ℕ) < k := by
            omega
          simp [z₁, z₀, replaceBefore, hlt_iff, hij]
      have hz₁_line : z₁ = coordLine j y (x j) := by
        rw [hz₁_eq, hz₀_line, ← coordLine_add, add_sub_cancel]
      have hseg_sub : ∀ t ∈ Icc (min (a j) (x j)) (max (a j) (x j)),
          coordLine j y t ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
        intro t ht
        refine hBsub fun i ↦ ?_
        by_cases hij : i = j
        · subst hij
          rw [coordLine_apply_self]
          have ha_mem := haBpi j (mem_univ j)
          have hx_mem := hxB j
          exact ⟨lt_of_lt_of_le (lt_min ha_mem.1 hx_mem.1) ht.1,
            lt_of_le_of_lt ht.2 (max_lt ha_mem.2 hx_mem.2)⟩
        · have hcoord : coordLine j y t i = z₀ i := by
            rw [hz₀_line, coordLine_apply_of_ne j y t hij, coordLine_apply_of_ne j y (a j) hij]
          rw [hcoord]
          exact hz₀B i
      have hrep_eq : fRep j z₀ = fRep j z₁ := by
        rw [hz₀_line, hz₁_line]
        exact hy_const (min (a j) (x j)) (max (a j) (x j)) min_le_max hseg_sub
          (a j) ⟨min_le_left _ _, le_max_left _ _⟩
          (x j) ⟨min_le_right _ _, le_max_right _ _⟩
      exact hf₀.trans (hrep_eq.trans hf₁.symm)
  have hfinal := hstep n le_rfl
  have h0 : replaceBefore 0 a (WithLp.ofLp x) = a := by
    ext i
    simp [replaceBefore]
  have hn : replaceBefore n a (WithLp.ofLp x) = WithLp.ofLp x := by
    ext i
    simp [replaceBefore, i.isLt]
  rw [h0, hn] at hfinal
  exact hxne hfinal.symm

/-- **A function constant along a.e. coordinate line on a connected domain is a.e. constant.**
If `Ω ⊆ EuclideanSpace ℝ (Fin n)` is open and preconnected, `β` is any nonempty type, and for
each coordinate direction `j : Fin n`, `f` agrees a.e. on `Ω` with a representative `fRep` that is
constant on every compact segment of almost every line parallel to `coordUnit j`, then `f` is
almost everywhere equal to a single constant on `Ω`. -/
theorem exists_ae_eq_const_of_ae_const_coordLine {n : ℕ} {β : Type*} [Nonempty β]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {f : EuclideanSpace ℝ (Fin n) → β}
    (hf : ∀ j : Fin n, ∃ fRep : EuclideanSpace ℝ (Fin n) → β,
      fRep =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] f ∧
      ∀ᵐ y : (ℝ ∙ coordUnit j)ᗮ ∂volume, ∀ a b : ℝ, a ≤ b →
        (∀ t ∈ Icc a b, coordLine j y t ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
        ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, fRep (coordLine j y s) = fRep (coordLine j y t)) :
    ∃ c : β, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), f x = c := by
  refine hΩ.exists_ae_eq_const_of_forall_nhds
    (HereditarilyLindelofSpace.isLindelof _) fun x₀ hx₀ ↦ ?_
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Ω.isOpen x₀ hx₀
  let δ : ℝ := r / ((n : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  let c : Fin n → ℝ := fun i ↦ x₀ i - δ
  let d : Fin n → ℝ := fun i ↦ x₀ i + δ
  have hcd : ∀ i, c i < d i := fun i ↦ by dsimp [c, d]; linarith
  let B : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, x i ∈ Ioo (c i) (d i)}
  have hBopen : IsOpen B := by
    have heq : B = WithLp.ofLp ⁻¹' (Set.univ.pi fun i ↦ Ioo (c i) (d i)) := by
      ext x
      simp [B]
    rw [heq]
    exact (isOpen_set_pi finite_univ fun i _ ↦ isOpen_Ioo).preimage
      (PiLp.continuous_ofLp 2 fun _ : Fin n ↦ ℝ)
  have hx₀B : x₀ ∈ B := fun i ↦ ⟨by dsimp [c]; linarith, by dsimp [d]; linarith⟩
  have hBsub : B ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    intro x hx
    refine hball ?_
    rw [Metric.mem_ball]
    have hsq : dist x x₀ ^ 2 < r ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq]
      have hterm (i : Fin n) : dist (x i) (x₀ i) ^ 2 ≤ δ ^ 2 := by
        rw [Real.dist_eq]
        have hx1 : c i < x i := (hx i).1
        have hx2 : x i < d i := (hx i).2
        dsimp [c, d] at hx1 hx2
        have hlt : |x i - x₀ i| ≤ δ := abs_le.2 ⟨by linarith, by linarith⟩
        exact sq_le_sq' (by linarith [abs_nonneg (x i - x₀ i)]) hlt
      calc ∑ i : Fin n, dist (x i) (x₀ i) ^ 2 ≤ ∑ _ : Fin n, δ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (n : ℝ) * (r / ((n : ℝ) + 1)) ^ 2 := by simp [δ]
        _ < ((n : ℝ) + 1) ^ 2 * (r / ((n : ℝ) + 1)) ^ 2 := by
            refine mul_lt_mul_of_pos_right ?_ (by positivity)
            nlinarith
        _ = r ^ 2 := by field_simp
    exact lt_of_pow_lt_pow_left₀ 2 hr.le hsq
  obtain ⟨val, hval⟩ := exists_ae_eq_const_on_box hf hcd hBsub
  exact ⟨val, B, hBopen.mem_nhds hx₀B, hval⟩

end ConnectedConst


end Papers.arxiv_2106_15449
