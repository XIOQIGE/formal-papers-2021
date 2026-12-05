module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lancelot F. James, Juho Lee, and Abhinav Pandey, "Posterior distributions for Hierarchical Spike
and Slab Indian Buffet processes", arXiv:2103.11407 (v1), https://arxiv.org/abs/2103.11407.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2103_11407.MultiGroupECPF

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Covariance
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Mecke
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# Multi-Group ECPF Partition Bridge for Lemma 2.1 Locations

Completes the Corollary 3.2(i)+(ii) (`propMulti1`, Equation `(3.13)` ``)
bridge by relating the Lemma 2.1 location-and-count process `lemma21LocLaw` evaluated on
`clusterPartitionEvent c A` directly to `multiGroupECPF_mecke_eq` and the ordered-cluster law under
standard Lean axioms.

## Main declarations

- `clusterPartitionEvent`, `clusterPartitionEvent_def`, `measurableSet_clusterPartitionEvent`.
- `lemma21LocLaw_partition_eq_multiGroupECPF`, `lemma21LocLaw_partition_eq_mul_ordered_cluster`.

## Source correspondence

Formalizes Section 3.2.2 Corollary 3.2 (``, Equation `(3.13)`
``) from the Lemma 2.1 location-and-count process
(``, Equation `(2.25)`) of `arXiv:2103.11407v1`
(`HIBPslabposteriorSubmit.tex`) under standard Lean axioms.
-/

public section
noncomputable section
open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology
namespace Papers.arxiv_2103_11407

private lemma one_sub_exp_neg_le_nat_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (m : ℕ) :
    1 - u ^ m ≤ (m : ℝ) * (1 - u) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : 1 - u ^ (m + 1) = (1 - u) + u * (1 - u ^ m) := by ring
    have h2 : 0 ≤ 1 - u ^ m := sub_nonneg.mpr (pow_le_one₀ hu0 hu1)
    have h3 : u * (1 - u ^ m) ≤ 1 * ((m : ℝ) * (1 - u)) := mul_le_mul hu1 ih h2 zero_le_one
    rw [hstep, Nat.cast_succ]; linarith

private lemma lintegral_one_sub_expNeg_lt_top_of_integrableOn {τ : ℝ → ℝ} (hτ_m : Measurable τ)
    (hτ_nn : ∀ x > 0, 0 ≤ τ x) {κ : ℝ} (hκ : 0 < κ)
    (hint : IntegrableOn (fun x ↦ (1 - Real.exp (-x * κ)) * τ x) (Ioi 0)) :
    ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞))
        ∂((volume.withDensity fun x ↦ ENNReal.ofReal (if 0 < x then τ x else 0)).map
          Real.toNNReal) < ∞ := by
  let τ' : ℝ → ℝ := fun x ↦ if 0 < x then τ x else 0
  have hτ'_m : Measurable τ' := Measurable.ite measurableSet_Ioi hτ_m measurable_const
  let μ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (τ' x)
  have hae_pos : ∀ᵐ x ∂μ, x ∈ Ioi (0 : ℝ) := by
    rw [ae_iff, show {x : ℝ | ¬x ∈ Ioi 0} = Iic 0 by ext; simp,
      withDensity_apply _ measurableSet_Iic]
    exact setLIntegral_eq_zero measurableSet_Iic fun x hx ↦ by simp [τ', not_lt.mpr hx]
  have hm_f : Measurable fun s : ℝ≥0 ↦ (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) :=
    measurable_const.sub (measurable_coe_nnreal_ennreal.comp
      (ENNReal.measurable_expNeg.comp measurable_coe_nnreal_ennreal))
  rw [lintegral_map hm_f measurable_real_toNNReal]
  change ∫⁻ x, _ ∂μ < ∞
  rw [← Measure.restrict_eq_self_of_ae_mem hae_pos,
    setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      have hx0 : (0 : ℝ) < x := hx
      rw [show (ENNReal.expNeg ((x.toNNReal : ℝ≥0) : ℝ≥0∞) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-x))
          by rw [ENNReal.expNeg_coe, ENNReal.ofNNReal_toNNReal, Real.coe_toNNReal x hx0.le],
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (Real.exp_nonneg (-x))]]
  dsimp only [μ]
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hτ'_m.ennreal_ofReal (by fun_prop)
      measurableSet_Ioi]
  simp_rw [Pi.mul_apply, mul_comm (ENNReal.ofReal (τ' _))]
  set m : ℕ := Nat.ceil κ⁻¹
  have hmκ : 1 ≤ (m : ℝ) * κ := by
    have h1 : κ⁻¹ ≤ (m : ℝ) := Nat.le_ceil κ⁻¹
    have h2 : κ⁻¹ * κ ≤ (m : ℝ) * κ := mul_le_mul_of_nonneg_right h1 hκ.le
    simpa [inv_mul_cancel₀ hκ.ne'] using h2
  have hbound : ∫⁻ x in Ioi (0 : ℝ),
        ENNReal.ofReal (1 - Real.exp (-x)) * ENNReal.ofReal (τ' x) ≤
      ENNReal.ofReal (m : ℝ) *
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-x * κ)) * τ x) := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : (0 : ℝ) < x := hx
    rw [← ENNReal.ofReal_mul (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp_le : (Real.exp (-x * κ)) ^ m ≤ Real.exp (-x) := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have hmxk : x ≤ (m : ℝ) * κ * x := le_mul_of_one_le_left hx0.le hmκ
      rw [show (m : ℝ) * (-x * κ) = -((m : ℝ) * κ * x) by ring]
      linarith
    have hexp_le1 : Real.exp (-x * κ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h1_le : 1 - Real.exp (-x) ≤ (m : ℝ) * (1 - Real.exp (-x * κ)) :=
      le_trans (sub_le_sub_left hexp_le 1)
        (one_sub_exp_neg_le_nat_mul (Real.exp_nonneg _) hexp_le1 m)
    have hτ'x : τ' x = τ x := ite_eq_left hx0
    rw [hτ'x]
    calc (1 - Real.exp (-x)) * τ x
        ≤ ((m : ℝ) * (1 - Real.exp (-x * κ))) * τ x :=
          mul_le_mul_of_nonneg_right h1_le (hτ_nn x hx0)
      _ = (m : ℝ) * ((1 - Real.exp (-x * κ)) * τ x) := by ring
  have hint_fin : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-x * κ)) * τ x) < ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_iff' measurableSet_Ioi).mpr
      (ae_of_all _ fun x hx ↦ mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (by nlinarith [hx.out]))) (hτ_nn x hx)))]
    exact ENNReal.ofReal_lt_top
  exact lt_of_le_of_lt hbound (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint_fin)

/-- Cluster-partition event for Lemma 2.1 location variables `(ω j ℓ)`: under cluster map
`c : (Σ j : Fin J, Fin (d j)) → Fin r` and disjoint cluster regions `A : Fin r → Set X`, every
cluster `k` hits a common location `y ∈ A k` shared by all `(j, ℓ)` with `c ⟨j, ℓ⟩ = k`. -/
def clusterPartitionEvent {X : Type*} {J r : ℕ} {d : Fin J → ℕ}
    (c : (Σ j : Fin J, Fin (d j)) → Fin r) (A : Fin r → Set X) :
    Set (∀ j : Fin J, Fin (d j) → X) :=
  {ω | ∀ k : Fin r, ∃ y ∈ A k, ∀ j : Fin J, ∀ ℓ : Fin (d j), c ⟨j, ℓ⟩ = k → ω j ℓ = y}

/-- Defining equation for `Papers.arxiv_2103_11407.clusterPartitionEvent`. -/
theorem clusterPartitionEvent_def {X : Type*} {J r : ℕ} {d : Fin J → ℕ}
    (c : (Σ j : Fin J, Fin (d j)) → Fin r) (A : Fin r → Set X) :
    clusterPartitionEvent c A =
      {ω | ∀ k : Fin r, ∃ y ∈ A k, ∀ j : Fin J, ∀ ℓ : Fin (d j), c ⟨j, ℓ⟩ = k → ω j ℓ = y} :=
  (rfl)

/-- `clusterPartitionEvent c A` is measurable when `[MeasurableEq X]`, every cluster `k` is
nonempty, and each `A k` is measurable. -/
theorem measurableSet_clusterPartitionEvent {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    {J r : ℕ} {d : Fin J → ℕ} (c : (Σ j : Fin J, Fin (d j)) → Fin r)
    (hc : ∀ k : Fin r, 1 ≤ (Finset.univ.filter fun p ↦ c p = k).card)
    {A : Fin r → Set X} (hA : ∀ k, MeasurableSet (A k)) :
    MeasurableSet (clusterPartitionEvent c A) := by
  have hne (k : Fin r) : ∃ p, c p = k := by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (hc k)
    exact ⟨p, (Finset.mem_filter.mp hp).2⟩
  choose p₀ hp₀ using hne
  have heq : clusterPartitionEvent c A =
      ⋂ k : Fin r, {ω : ∀ j : Fin J, Fin (d j) → X | ω (p₀ k).1 (p₀ k).2 ∈ A k} ∩
        ⋂ j : Fin J, ⋂ ℓ : Fin (d j), if c ⟨j, ℓ⟩ = k then
          {ω | ω j ℓ = ω (p₀ k).1 (p₀ k).2} else Set.univ := by
    ext ω
    simp only [clusterPartitionEvent_def, mem_ofPred_eq, mem_iInter, mem_inter_iff]
    refine forall_congr' fun k ↦ ⟨fun ⟨y, hy, hally⟩ ↦ ?_, fun ⟨hm, hEq⟩ ↦ ⟨ω (p₀ k).1 (p₀ k).2,
      hm, fun j ℓ hjl ↦ by simpa only [hjl, ↓reduceIte, mem_ofPred_eq] using hEq j ℓ⟩⟩
    refine ⟨(hally (p₀ k).1 (p₀ k).2 (hp₀ k)).symm ▸ hy, fun j ℓ ↦ ?_⟩
    split_ifs with hjl
    · exact (hally j ℓ hjl).trans (hally (p₀ k).1 (p₀ k).2 (hp₀ k)).symm
    · exact mem_univ ω
  rw [heq]
  refine MeasurableSet.iInter fun k ↦ MeasurableSet.inter ?_ ?_
  · exact (hA k).preimage ((measurable_pi_apply (p₀ k).2).comp (measurable_pi_apply (p₀ k).1))
  · refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun ℓ ↦ ?_
    split_ifs
    · exact measurableSet_eq_fun ((measurable_pi_apply ℓ).comp (measurable_pi_apply j))
        ((measurable_pi_apply (p₀ k).2).comp (measurable_pi_apply (p₀ k).1))
    · exact MeasurableSet.univ

private lemma card_filter_eq_sum_card_filter {J r : ℕ} {d : Fin J → ℕ}
    (c : (Σ j : Fin J, Fin (d j)) → Fin r) (k : Fin r) :
    (Finset.univ.filter fun p ↦ c p = k).card =
      ∑ j : Fin J, (Finset.univ.filter fun ℓ : Fin (d j) ↦ c ⟨j, ℓ⟩ = k).card := by
  let e : {p : Σ j : Fin J, Fin (d j) // c p = k} ≃
      Σ j : Fin J, {ℓ : Fin (d j) // c ⟨j, ℓ⟩ = k} :=
    { toFun := fun p ↦ ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
      invFun := fun q ↦ ⟨⟨q.1, q.2.1⟩, q.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  simpa only [Fintype.card_subtype] using (Fintype.card_congr e).trans Fintype.card_sigma

private lemma sum_card_filter_eq {J r : ℕ} {d : Fin J → ℕ}
    (c : (Σ j : Fin J, Fin (d j)) → Fin r) (j : Fin J) :
    ∑ k : Fin r, (Finset.univ.filter fun ℓ : Fin (d j) ↦ c ⟨j, ℓ⟩ = k).card = d j := by
  simpa only [Finset.card_univ, Fintype.card_fin] using
    (Finset.card_eq_sum_card_fiberwise (f := fun ℓ : Fin (d j) ↦ c ⟨j, ℓ⟩)
      (s := Finset.univ) (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _).symm

private lemma pi_pi_clusterPartitionEvent {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    (B₀ : Measure X) [IsFiniteMeasure B₀] {J r : ℕ} {d : Fin J → ℕ}
    (c : (Σ j : Fin J, Fin (d j)) → Fin r)
    (hc : ∀ k : Fin r, 1 ≤ (Finset.univ.filter fun p ↦ c p = k).card)
    {A : Fin r → Set X} (hA : ∀ k, MeasurableSet (A k)) :
    (Measure.pi fun j : Fin J ↦ Measure.pi fun _ : Fin (d j) ↦ B₀)
        (clusterPartitionEvent c A) =
      ∏ k : Fin r, ∫⁻ y in A k,
        (B₀ {y}) ^ ((Finset.univ.filter fun p ↦ c p = k).card - 1) ∂B₀ := by
  let ι := Σ j : Fin J, Fin (d j)
  let F (k : Fin r) := {p : ι // c p = k}
  let eCurry1 : (ι → X) ≃ᵐ (∀ j : Fin J, Fin (d j) → X) :=
    MeasurableEquiv.piCurry (fun _ _ ↦ X)
  let eFib : (Σ k : Fin r, F k) ≃ ι := Equiv.sigmaFiberEquiv c
  let eCongr : ((Σ k : Fin r, F k) → X) ≃ᵐ (ι → X) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ X) eFib
  let eCurry2 : ((Σ k : Fin r, F k) → X) ≃ᵐ (∀ k : Fin r, F k → X) :=
    MeasurableEquiv.piCurry (fun _ _ ↦ X)
  have hmp1 := TauCeti.measurePreserving_piCurry (fun (j : Fin J) (_ : Fin (d j)) ↦ B₀)
  have hmp2 := MeasureTheory.measurePreserving_piCongrLeft (fun _ : ι ↦ B₀) eFib
  have hmp3 := TauCeti.measurePreserving_piCurry (fun (k : Fin r) (_ : F k) ↦ B₀)
  let R (k : Fin r) : Set (F k → X) := {f | ∃ y ∈ A k, ∀ q : F k, f q = y}
  have hR_meas (k : Fin r) : MeasurableSet (R k) := by
    obtain ⟨q₀, hq₀⟩ := Finset.card_pos.mp (hc k)
    let p₀ : F k := ⟨q₀, (Finset.mem_filter.mp hq₀).2⟩
    have hReq : R k = {f : F k → X | f p₀ ∈ A k} ∩ ⋂ q : F k, {f | f q = f p₀} := by
      ext f; simp only [R, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      exact ⟨fun ⟨y, hy, hfq⟩ ↦ ⟨(hfq p₀).symm ▸ hy, fun q ↦ (hfq q).trans (hfq p₀).symm⟩,
        fun ⟨hf0, hfq⟩ ↦ ⟨f p₀, hf0, hfq⟩⟩
    rw [hReq]
    refine MeasurableSet.inter ((hA k).preimage (measurable_pi_apply p₀))
      (MeasurableSet.iInter fun q ↦ ?_)
    exact measurableSet_eq_fun (measurable_pi_apply q) (measurable_pi_apply p₀)
  have heval (k : Fin r) (q : F k) (h : ∀ k, F k → X) :
      (eCurry1 (eCongr (eCurry2.symm h))) q.1.1 q.1.2 = h k q :=
    MeasurableEquiv.piCongrLeft_apply_apply eFib (β := fun _ ↦ X) (eCurry2.symm h) ⟨k, q⟩
  have hpre : (⇑eCurry1 ∘ ⇑eCongr) ∘ ⇑eCurry2.symm ⁻¹' clusterPartitionEvent c A =
      Set.univ.pi R := by
    ext h
    simp only [mem_preimage, Function.comp_apply,
      clusterPartitionEvent_def, mem_ofPred_eq, mem_univ_pi, R]
    refine forall_congr' fun k ↦ exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
    exact ⟨fun H q ↦ (heval k q h).symm.trans (H q.1.1 q.1.2 q.2),
      fun H j ℓ hjl ↦ (heval k ⟨⟨j, ℓ⟩, hjl⟩ h).trans (H ⟨⟨j, ℓ⟩, hjl⟩)⟩
  have hmp_comp := (hmp1.comp hmp2).comp hmp3.symm
  rw [← hmp_comp.measure_preimage (measurableSet_clusterPartitionEvent c hc hA).nullMeasurableSet,
    hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  set m : ℕ := Fintype.card (F k) - 1
  have hcard : Fintype.card (F k) = m + 1 := by
    have hk : 1 ≤ Fintype.card (F k) := by simpa only [F, Fintype.card_subtype] using hc k
    omega
  let eFin : Fin (m + 1) ≃ F k := (Fintype.equivFinOfCardEq hcard).symm
  let eLeft : (Fin (m + 1) → X) ≃ᵐ (F k → X) := MeasurableEquiv.piCongrLeft (fun _ ↦ X) eFin
  let eSucc := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ X) 0
  have hmp_left := MeasureTheory.measurePreserving_piCongrLeft (fun _ : F k ↦ B₀) eFin
  have hmp_succ := (MeasureTheory.measurePreserving_piFinSuccAbove
    (fun _ : Fin (m + 1) ↦ B₀) 0).symm
  let Rfin : Set (Fin (m + 1) → X) := {g | ∃ y ∈ A k, ∀ i : Fin (m + 1), g i = y}
  let Rprod : Set (X × (Fin m → X)) := {p | p.1 ∈ A k ∧ ∀ j : Fin m, p.2 j = p.1}
  have hpre_left : eLeft ⁻¹' R k = Rfin := by
    ext g; simp only [mem_preimage, R, Rfin, mem_ofPred_eq, eLeft]
    refine exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
    refine ⟨fun H i ↦ ?_, fun H q ↦ ?_⟩
    · exact (MeasurableEquiv.piCongrLeft_apply_apply eFin (β := fun _ ↦ X) g i).symm.trans
        (H (eFin i))
    · have hq := MeasurableEquiv.piCongrLeft_apply_apply eFin (β := fun _ ↦ X) g (eFin.symm q)
      rw [eFin.apply_symm_apply] at hq
      exact hq.trans (H (eFin.symm q))
  have hRfin_meas : MeasurableSet Rfin := by
    rw [← hpre_left]; exact (hR_meas k).preimage eLeft.measurable
  have hpre_succ : eSucc.symm ⁻¹' Rfin = Rprod := by
    ext ⟨y, w⟩; simp only [mem_preimage, Rfin, Rprod, mem_ofPred_eq, eSucc]
    refine ⟨fun ⟨y', hy', hg⟩ ↦ ?_, fun ⟨hy, hw⟩ ↦ ⟨y, hy, fun i ↦ ?_⟩⟩
    · have hy0 : y = y' := by simpa using hg 0
      refine ⟨hy0 ▸ hy', fun j ↦ ?_⟩
      have hsucc := hg (Fin.succ j)
      simpa [Fin.succAbove_zero] using hsucc.trans hy0.symm
    · refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp
      · simpa [Fin.succAbove_zero] using hw j
  have hRprod_meas : MeasurableSet Rprod := by
    rw [← hpre_succ]; exact hRfin_meas.preimage eSucc.symm.measurable
  rw [← hmp_left.measure_preimage (hR_meas k).nullMeasurableSet, hpre_left,
    ← hmp_succ.measure_preimage hRfin_meas.nullMeasurableSet, hpre_succ,
    Measure.prod_apply hRprod_meas]
  have hpt : (fun y : X ↦ (Measure.pi fun _ : Fin m ↦ B₀) (Prod.mk y ⁻¹' Rprod)) =
      (A k).indicator (fun y ↦ (B₀ {y}) ^ m) := by
    ext y
    by_cases hy : y ∈ A k
    · have hpre_y : Prod.mk y ⁻¹' Rprod = Set.univ.pi (fun _ : Fin m ↦ {y}) := by
        ext w; simp [Rprod, hy]
      rw [indicator_of_mem hy, hpre_y, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    · have hpre_y : Prod.mk y ⁻¹' Rprod = ∅ := by ext w; simp [Rprod, hy]
      rw [indicator_of_notMem hy, hpre_y, measure_empty]
  rw [hpt, lintegral_indicator (hA k)]
  simp only [m, F, Fintype.card_subtype]
  rfl

private lemma sum_dirac_apply_set {X : Type*} [MeasurableSpace X]
    (z : ℕ → Option (X × ℝ≥0)) {S : Set (X × ℝ≥0)} [DecidablePred (· ∈ S)]
    (hS : MeasurableSet S) :
    (Measure.sum fun i ↦ (z i).elim 0 Measure.dirac) S =
      ∑' i : ℕ, (z i).elim 0 (fun p ↦ if p ∈ S then (1 : ℝ≥0∞) else 0) := by
  rw [Measure.sum_apply _ hS]
  refine tsum_congr fun i ↦ ?_
  cases hz : z i with
  | none => simp
  | some p => by_cases hp : p ∈ S <;> simp [Measure.dirac_apply' _ hS, hp]

private lemma sum_dirac_double_eq_fst {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    [DecidableEq X] (z : ℕ → Option (X × ℝ≥0)) {S : Set (X × ℝ≥0)} [DecidablePred (· ∈ S)]
    (hS : MeasurableSet S) :
    (∫⁻ p in S, ∫⁻ q in S, (if p.1 = q.1 then (1 : ℝ≥0∞) else 0)
        ∂(Measure.sum fun i ↦ (z i).elim 0 Measure.dirac)
        ∂(Measure.sum fun i ↦ (z i).elim 0 Measure.dirac)) =
      ∑' i : ℕ, ∑' j : ℕ, match z i, z j with
        | some p, some q => if p ∈ S ∧ q ∈ S ∧ p.1 = q.1 then (1 : ℝ≥0∞) else 0
        | _, _ => 0 := by
  rw [← lintegral_indicator hS, lintegral_sum_measure]
  refine tsum_congr fun i ↦ ?_
  cases hi : z i with
  | none => simp
  | some p =>
    simp only [Option.elim_some, lintegral_dirac]
    by_cases hp : p ∈ S
    · rw [indicator_of_mem hp, ← lintegral_indicator hS, lintegral_sum_measure]
      refine tsum_congr fun j ↦ ?_
      cases hj : z j with
      | none => simp
      | some q => by_cases hq : q ∈ S <;> simp [hp, hq]
    · rw [indicator_of_notMem hp]
      symm
      exact tsum_eq_zero_iff.mpr fun j ↦ by cases hj : z j <;> simp [hp]

private lemma ae_exists_sum_dirac_inj_fst {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (G₀ : Measure X) [IsFiniteMeasure G₀] [NullSingletonClass G₀]
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀] :
    ∀ᵐ N ∂(G₀.prod τ₀).poissonLaw,
      ∃ z : ℕ → Option (X × ℝ≥0),
        N = Measure.sum (fun i ↦ (z i).elim 0 Measure.dirac) ∧
          ∀ i j p q, i ≠ j → z i = some p → z j = some q → p.1 ≠ q.1 := by
  classical
  let Λ : Measure (X × ℝ≥0) := G₀.prod τ₀
  let P : Measure (Measure (X × ℝ≥0)) := Λ.poissonLaw
  let S (m : ℕ) : Set (X × ℝ≥0) := ⋃ i ≤ m, spanningSets Λ i
  have hS_meas (m : ℕ) : MeasurableSet (S m) :=
    MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_spanningSets Λ i
  have hS_lt (m : ℕ) : Λ (S m) < ∞ := by
    have hsub : S m ⊆ ⋃ i ∈ Finset.range (m + 1), spanningSets Λ i := by
      intro p hp
      simp only [S, mem_iUnion, exists_prop] at hp
      rcases hp with ⟨i, him, hpi⟩
      exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le him), hpi⟩⟩
    exact lt_of_le_of_lt (measure_mono hsub) (measure_biUnion_lt_top (Finset.finite_toSet _)
      fun i _ ↦ measure_spanningSets_lt_top Λ i)
  have hS_cov : ⋃ m, S m = Set.univ := by
    rw [eq_univ_iff_forall]
    intro p
    have hp : p ∈ ⋃ i, spanningSets Λ i := by rw [iUnion_spanningSets]; exact mem_univ p
    rcases mem_iUnion.mp hp with ⟨i, hi⟩
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨le_rfl, hi⟩⟩⟩
  have hInt_N (m : ℕ) : (∫⁻ N, N (S m) ∂P) = Λ (S m) := by
    have hf : Measurable fun q : (X × ℝ≥0) × Measure (X × ℝ≥0) ↦
        (S m).indicator (1 : X × ℝ≥0 → ℝ≥0∞) q.1 :=
      ((measurable_const (a := (1 : ℝ≥0∞))).indicator (hS_meas m)).comp measurable_fst
    have hme := (isPoissonRandomMeasure_poissonLaw Λ).lintegral_mecke hf
    simp only [id_eq] at hme
    have hlhs : (∫⁻ N, N (S m) ∂P) =
        ∫⁻ N, ∫⁻ p, (S m).indicator (1 : X × ℝ≥0 → ℝ≥0∞) p ∂N ∂P :=
      lintegral_congr fun N ↦ by
        rw [show (1 : X × ℝ≥0 → ℝ≥0∞) = fun _ ↦ 1 from rfl,
          lintegral_indicator_const (hS_meas m), one_mul]
    rw [hlhs, hme]
    simp_rw [lintegral_const, measure_univ, mul_one]
    rw [show (1 : X × ℝ≥0 → ℝ≥0∞) = fun _ ↦ 1 from rfl,
      lintegral_indicator_const (hS_meas m), one_mul]
  have hae_fin (m : ℕ) : ∀ᵐ N ∂P, N (S m) < ∞ :=
    ae_lt_top (Measure.measurable_coe (hS_meas m)) (by rw [hInt_N m]; exact (hS_lt m).ne)
  have hae_inj_m (m : ℕ) : ∀ᵐ N ∂P, N (S m) =
      ∫⁻ p in S m, ∫⁻ q in S m, (if p.1 = q.1 then (1 : ℝ≥0∞) else 0) ∂N ∂N := by
    let h : (X × ℝ≥0) × (X × ℝ≥0) × Measure (X × ℝ≥0) → ℝ≥0∞ := fun t ↦
      if t.1 ∈ S m ∧ t.2.1 ∈ S m ∧ t.1.1 = t.2.1.1 then 1 else 0
    have hh : Measurable h := by
      have h1 : MeasurableSet
          ((fun t : (X × ℝ≥0) × (X × ℝ≥0) × Measure (X × ℝ≥0) ↦ t.1) ⁻¹' S m) :=
        (hS_meas m).preimage measurable_fst
      have h2 : MeasurableSet
          ((fun t : (X × ℝ≥0) × (X × ℝ≥0) × Measure (X × ℝ≥0) ↦ t.2.1) ⁻¹' S m) :=
        (hS_meas m).preimage (measurable_fst.comp measurable_snd)
      have h3 : MeasurableSet
          {t : (X × ℝ≥0) × (X × ℝ≥0) × Measure (X × ℝ≥0) | t.1.1 = t.2.1.1} :=
        measurableSet_eq_fun (measurable_fst.comp measurable_fst)
          (measurable_fst.comp (measurable_fst.comp measurable_snd))
      exact Measurable.ite (h1.inter (h2.inter h3)) measurable_const measurable_const
    let g (N : Measure (X × ℝ≥0)) : ℝ≥0∞ :=
      ∫⁻ p in S m, ∫⁻ q in S m, (if p.1 = q.1 then (1 : ℝ≥0∞) else 0) ∂N ∂N
    have hg_eq (N : Measure (X × ℝ≥0)) : g N = ∫⁻ p, ∫⁻ q, h (p, q, N) ∂N ∂N := by
      dsimp only [g]
      rw [← lintegral_indicator (hS_meas m)]
      refine lintegral_congr fun p ↦ ?_
      by_cases hp : p ∈ S m
      · rw [indicator_of_mem hp, ← lintegral_indicator (hS_meas m)]
        refine lintegral_congr fun q ↦ ?_
        by_cases hq : q ∈ S m <;> simp [h, hp, hq]
      · rw [indicator_of_notMem hp]; symm
        rw [show (fun q ↦ h (p, q, N)) = fun _ ↦ 0 from funext fun q ↦ by simp [h, hp],
          lintegral_zero]
    have hg_aem : AEMeasurable g P := by
      let Efin : Set (Measure (X × ℝ≥0)) := {N | N (S m) < ∞}
      have hEfin : MeasurableSet Efin := (Measure.measurable_coe (hS_meas m)) measurableSet_Iio
      let gD (D : Set ((X × ℝ≥0) × (X × ℝ≥0))) (N : Measure (X × ℝ≥0)) : ℝ≥0∞ :=
        if N ∈ Efin then ((N.restrict (S m)).prod (N.restrict (S m))) D else 0
      have hgD_meas : ∀ (D : Set ((X × ℝ≥0) × (X × ℝ≥0))), MeasurableSet D →
          Measurable (gD D) := by
        refine MeasurableSpace.induction_on_inter
          (C := fun D _ ↦ Measurable (gD D)) generateFrom_prod.symm isPiSystem_prod ?_ ?_ ?_ ?_
        · simp [gD]
        · rintro _ ⟨U, hU, V, hV, rfl⟩
          have heq_rect : gD (U ×ˢ V) =
              fun N ↦ if N ∈ Efin then N (U ∩ S m) * N (V ∩ S m) else 0 := by
            funext N; dsimp only [gD]; split_ifs with hN
            · have _ : IsFiniteMeasure (N.restrict (S m)) :=
                ⟨by rw [Measure.restrict_apply_univ]; exact hN⟩
              rw [Measure.prod_prod, Measure.restrict_apply hU, Measure.restrict_apply hV]
            · rfl
          rw [heq_rect]
          exact Measurable.ite hEfin ((Measure.measurable_coe (hU.inter (hS_meas m))).mul
            (Measure.measurable_coe (hV.inter (hS_meas m)))) measurable_const
        · intro D hD ih
          have heq_c : gD Dᶜ =
              fun N ↦ if N ∈ Efin then N (S m) * N (S m) - gD D N else 0 := by
            funext N; dsimp only [gD]; split_ifs with hN
            · have _ : IsFiniteMeasure (N.restrict (S m)) :=
                ⟨by rw [Measure.restrict_apply_univ]; exact hN⟩
              rw [measure_compl hD (measure_ne_top _ _), ← Set.univ_prod_univ,
                Measure.prod_prod, Measure.restrict_apply_univ]
            · rfl
          rw [heq_c]
          exact Measurable.ite hEfin (((Measure.measurable_coe (hS_meas m)).mul
            (Measure.measurable_coe (hS_meas m))).sub ih) measurable_const
        · intro f hdisj hf ih
          have heq_u : gD (⋃ n, f n) = fun N ↦ ∑' n, gD (f n) N := by
            funext N; dsimp only [gD]; split_ifs with hN
            · exact measure_iUnion hdisj hf
            · simp
          rw [heq_u]; exact Measurable.tsum ih
      let D : Set ((X × ℝ≥0) × (X × ℝ≥0)) := {q | q.1.1 = q.2.1}
      have hD : MeasurableSet D :=
        measurableSet_eq_fun (measurable_fst.comp measurable_fst)
          (measurable_fst.comp measurable_snd)
      have hae_eq : gD D =ᵐ[P] g := by
        filter_upwards [hae_fin m] with N hN
        have hNE : N ∈ Efin := hN
        have _ : IsFiniteMeasure (N.restrict (S m)) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact hN⟩
        dsimp only [gD, g]; rw [ite_eq_left hNE, Measure.prod_apply hD]
        refine lintegral_congr fun p ↦ ?_
        have hpre : Prod.mk p ⁻¹' D = {q : X × ℝ≥0 | p.1 = q.1} := rfl
        have hms : MeasurableSet {q : X × ℝ≥0 | p.1 = q.1} :=
          measurableSet_eq_fun measurable_const measurable_fst
        rw [hpre, Measure.restrict_apply hms,
          show N ({q : X × ℝ≥0 | p.1 = q.1} ∩ S m) =
              ∫⁻ q in S m, (if p.1 = q.1 then (1 : ℝ≥0∞) else 0) ∂N by
            rw [← lintegral_indicator (hS_meas m)]
            have hpt : (S m).indicator (fun q : X × ℝ≥0 ↦ if p.1 = q.1 then (1 : ℝ≥0∞) else 0) =
                ({q : X × ℝ≥0 | p.1 = q.1} ∩ S m).indicator (1 : X × ℝ≥0 → ℝ≥0∞) := by
              ext q
              by_cases hq : q ∈ S m <;> by_cases hpq : p.1 = q.1 <;> simp [hq, hpq]
            rw [hpt, show (1 : X × ℝ≥0 → ℝ≥0∞) = fun _ ↦ 1 from rfl,
              lintegral_indicator_const (hms.inter (hS_meas m)), one_mul]]
      exact (hgD_meas D hD).aemeasurable.congr hae_eq
    have hme2 := (isPoissonRandomMeasure_poissonLaw Λ).lintegral_lintegral_mecke hh
    simp only [id_eq] at hme2
    have hcross : (∫⁻ p, ∫⁻ q, ∫⁻ N, h (p, q, N + Measure.dirac p + Measure.dirac q) ∂P
        ∂Λ ∂Λ) = 0 := by
      refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun p ↦ ?_)
      have hq_le : (∫⁻ q, ∫⁻ N, h (p, q, N + Measure.dirac p + Measure.dirac q) ∂P ∂Λ) ≤
          Λ ({p.1} ×ˢ Set.univ) := by
        calc ∫⁻ q, ∫⁻ N, h (p, q, N + Measure.dirac p + Measure.dirac q) ∂P ∂Λ
            = ∫⁻ q, h (p, q, 0) ∂Λ := lintegral_congr fun q ↦ by
                by_cases hcond : p ∈ S m ∧ q ∈ S m ∧ p.1 = q.1 <;> simp [h, hcond, P]
          _ ≤ ∫⁻ q, ({p.1} ×ˢ Set.univ : Set (X × ℝ≥0)).indicator (1 : X × ℝ≥0 → ℝ≥0∞) q ∂Λ := by
              refine lintegral_mono fun q ↦ ?_
              by_cases hq : q.1 = p.1
              · simp [h, hq]; split_ifs <;> simp
              · simp [h, Ne.symm hq]
          _ = Λ ({p.1} ×ˢ Set.univ) := by
              rw [show (1 : X × ℝ≥0 → ℝ≥0∞) = fun _ ↦ 1 from rfl,
                lintegral_indicator_const ((measurableSet_singleton p.1).prod MeasurableSet.univ),
                one_mul]
      have hΛ0 : Λ ({p.1} ×ˢ Set.univ) = 0 := by
        simp [Λ, Measure.prod_prod, measure_singleton]
      rw [hΛ0] at hq_le; exact le_antisymm hq_le bot_le
    have hdiag : (∫⁻ p, ∫⁻ N, h (p, p, N + Measure.dirac p) ∂P ∂Λ) = Λ (S m) := by
      have hpt : (fun p : X × ℝ≥0 ↦ ∫⁻ N, h (p, p, N + Measure.dirac p) ∂P) =
          (S m).indicator 1 := by
        ext p; by_cases hp : p ∈ S m <;> simp [h, hp]
      rw [hpt, show (1 : X × ℝ≥0 → ℝ≥0∞) = fun _ ↦ 1 from rfl,
        lintegral_indicator_const (hS_meas m), one_mul]
    have hInt_eq : ∫⁻ N, g N ∂P = ∫⁻ N, N (S m) ∂P := by
      rw [hInt_N m, ← hdiag, ← zero_add (∫⁻ p, ∫⁻ N, h (p, p, N + Measure.dirac p) ∂P ∂Λ),
        ← hcross, ← hme2]
      exact lintegral_congr hg_eq
    have hle_ae : (fun N : Measure (X × ℝ≥0) ↦ N (S m)) ≤ᵐ[P] g := by
      have hae_iv := (isPoissonRandomMeasure_poissonLaw Λ).ae_isIntegerValued
      have hae_sf := (isPoissonRandomMeasure_poissonLaw Λ).ae_sigmaFinite
      filter_upwards [hae_iv, hae_sf] with N hN_iv hN_sf
      obtain ⟨z, rfl⟩ := hN_iv.exists_eq_sum_dirac
      let r0 (a b : ℕ) : ℝ≥0∞ := match z a, z b with
        | some x, some y => if x ∈ S m ∧ y ∈ S m ∧ x.1 = y.1 then 1 else 0
        | _, _ => 0
      rw [sum_dirac_apply_set z (hS_meas m), show g _ = ∑' a, ∑' b, r0 a b from
        sum_dirac_double_eq_fst z (hS_meas m)]
      refine tsum_le_tsum fun i ↦ ?_
      cases hi : z i with
      | none => simp
      | some p =>
        by_cases hp : p ∈ S m
        · simp only [Option.elim_some, hp, ↓reduceIte]
          have hdiag_term : (1 : ℝ≥0∞) = r0 i i := by simp [r0, hi, hp]
          rw [hdiag_term]
          exact le_tsum (r0 i) i
        · simp [hp]
    have hsub0 : ∫⁻ N, (g N - N (S m)) ∂P = 0 := by
      rw [lintegral_sub (Measure.measurable_coe (hS_meas m))
        (by rw [hInt_N m]; exact (hS_lt m).ne) hle_ae, hInt_eq, tsub_self]
    have hae_sub0 : ∀ᵐ N ∂P, g N - N (S m) = 0 :=
      (lintegral_eq_zero_iff' (hg_aem.sub (Measure.measurable_coe (hS_meas m)).aemeasurable)).mp
        hsub0
    filter_upwards [hle_ae, hae_sub0] with N hle hsub
    exact le_antisymm hle (tsub_eq_zero_iff_le.mp hsub)
  have hae_iv := (isPoissonRandomMeasure_poissonLaw Λ).ae_isIntegerValued
  have hae_sf := (isPoissonRandomMeasure_poissonLaw Λ).ae_sigmaFinite
  have hae_fin_all : ∀ᵐ N ∂P, ∀ m, N (S m) < ∞ := ae_all_iff.mpr hae_fin
  have hae_inj_all : ∀ᵐ N ∂P, ∀ m, N (S m) =
      ∫⁻ p in S m, ∫⁻ q in S m, (if p.1 = q.1 then (1 : ℝ≥0∞) else 0) ∂N ∂N :=
    ae_all_iff.mpr hae_inj_m
  filter_upwards [hae_iv, hae_sf, hae_fin_all, hae_inj_all] with N hN_iv hN_sf hN_fin hN_eq
  obtain ⟨z, hz⟩ := hN_iv.exists_eq_sum_dirac
  dsimp only [id_eq] at hz
  refine ⟨z, hz, fun i j p q hij hzi hzj hpq ↦ ?_⟩
  have hp_mem : p ∈ ⋃ m, S m := by rw [hS_cov]; exact mem_univ p
  have hq_mem : q ∈ ⋃ m, S m := by rw [hS_cov]; exact mem_univ q
  rcases mem_iUnion.mp hp_mem with ⟨m₁, hm₁⟩
  rcases mem_iUnion.mp hq_mem with ⟨m₂, hm₂⟩
  set m := max m₁ m₂
  have hSm_mono {a b : ℕ} (hab : a ≤ b) : S a ⊆ S b := fun x hx ↦ by
    simp only [S, mem_iUnion, exists_prop] at hx ⊢
    rcases hx with ⟨k, hka, hxk⟩
    exact ⟨k, hka.trans hab, hxk⟩
  have hp_m : p ∈ S m := hSm_mono (le_max_left m₁ m₂) hm₁
  have hq_m : q ∈ S m := hSm_mono (le_max_right m₁ m₂) hm₂
  have hlt := hN_fin m
  have heq := hN_eq m
  rw [hz] at hlt heq
  let row (a b : ℕ) : ℝ≥0∞ := match z a, z b with
    | some x, some y => if x ∈ S m ∧ y ∈ S m ∧ x.1 = y.1 then 1 else 0
    | _, _ => 0
  have hf_le (a : ℕ) : (z a).elim 0 (fun r ↦ if r ∈ S m then (1 : ℝ≥0∞) else 0) ≤
      ∑' b : ℕ, row a b := by
    cases hza : z a with
    | none => simp
    | some x =>
      by_cases hx : x ∈ S m
      · simp only [Option.elim_some, hx, ↓reduceIte]
        have h1 : (1 : ℝ≥0∞) = row a a := by simp [row, hza, hx]
        rw [h1]; exact le_tsum (row a) a
      · simp [hx]
  have hi_ge : (z i).elim 0 (fun r ↦ if r ∈ S m then (1 : ℝ≥0∞) else 0) + 1 ≤
      ∑' b : ℕ, row i b := by
    have hpair : ∑ b ∈ ({i, j} : Finset ℕ), row i b ≤ ∑' b : ℕ, row i b := sum_le_tsum {i, j}
    rw [Finset.sum_pair hij] at hpair
    simpa [row, hzi, hzj, hp_m, hq_m, hpq] using hpair
  have hstrict : (Measure.sum fun i ↦ (z i).elim 0 Measure.dirac) (S m) + 1 ≤
      (∫⁻ x in S m, ∫⁻ y in S m, (if x.1 = y.1 then (1 : ℝ≥0∞) else 0)
        ∂(Measure.sum fun i ↦ (z i).elim 0 Measure.dirac)
        ∂(Measure.sum fun i ↦ (z i).elim 0 Measure.dirac)) := by
    rw [sum_dirac_apply_set z (hS_meas m), sum_dirac_double_eq_fst z (hS_meas m),
      tsum_eq_add_tsum_ite
        (f := fun a ↦ (z a).elim 0 (fun r ↦ if r ∈ S m then (1 : ℝ≥0∞) else 0)) i,
      tsum_eq_add_tsum_ite (f := fun a ↦ ∑' b : ℕ, row a b) i]
    have htail : (∑' a : ℕ, if a = i then (0 : ℝ≥0∞) else
          (z a).elim 0 (fun r ↦ if r ∈ S m then 1 else 0)) ≤
        ∑' a : ℕ, if a = i then (0 : ℝ≥0∞) else ∑' b : ℕ, row a b :=
      tsum_le_tsum fun a ↦ by split_ifs <;> [exact le_rfl; exact hf_le a]
    rw [add_right_comm _ _ 1]
    convert add_le_add hi_ge htail using 2 <;> congr!
  rw [← heq] at hstrict
  have hlt1 : (Measure.sum fun i ↦ (z i).elim 0 Measure.dirac) (S m) <
      (Measure.sum fun i ↦ (z i).elim 0 Measure.dirac) (S m) + 1 :=
    ENNReal.lt_add_right hlt.ne one_ne_zero
  exact not_le_of_gt hlt1 hstrict

private lemma ae_levyItoJumpMeasure_cluster_integral_eq {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] (G₀ : Measure X) [IsFiniteMeasure G₀] [NullSingletonClass G₀]
    (τ₀ : Measure ℝ≥0) [SigmaFinite τ₀] {r : ℕ} (A : Fin r → Set X)
    (hA : ∀ k, MeasurableSet (A k)) (counts : Fin r → ℕ) (hcounts : ∀ k, 1 ≤ counts k) :
    ∀ᵐ N ∂(G₀.prod τ₀).poissonLaw,
      let B₀ := Measure.levyItoJumpMeasure 0 N
      ∀ k : Fin r, ∫⁻ y in A k, (B₀ {y}) ^ (counts k - 1) ∂B₀ =
        ∫⁻ p in A k ×ˢ Set.univ, (p.2 : ℝ≥0∞) ^ counts k ∂N := by
  filter_upwards [ae_exists_sum_dirac_inj_fst G₀ τ₀] with N ⟨z, hz, hinj⟩
  intro B₀ k
  have hB₀_eq : B₀ = Measure.sum (fun i : ℕ ↦ (z i).elim 0
      fun p ↦ (p.2 : ℝ≥0∞) • Measure.dirac p.1) := by
    ext U hU
    rw [show B₀ = Measure.levyItoJumpMeasure 0 N from rfl, hz,
      Measure.levyItoJumpMeasure_apply 0 _ hU, zero_apply, zero_add,
      ← lintegral_indicator (hU.prod MeasurableSet.univ), lintegral_sum_measure,
      Measure.sum_apply _ hU]
    refine tsum_congr fun i ↦ ?_
    cases hzi : z i with
    | none => simp
    | some p =>
      by_cases hp : p.1 ∈ U <;> simp [hp, Measure.dirac_apply' _ hU]
  have hB₀_sing {i : ℕ} {x : X} {s : ℝ≥0} (hzi : z i = some (x, s)) :
      B₀ {x} = (s : ℝ≥0∞) := by
    rw [hB₀_eq, Measure.sum_apply _ (measurableSet_singleton x), tsum_eq_single i]
    · simp [hzi]
    · intro j hji
      cases hzj : z j with
      | none => simp
      | some q =>
        have hne : q.1 ≠ x := hinj j i q (x, s) hji hzj hzi
        simp [Measure.dirac_apply' _ (measurableSet_singleton x), hne]
  rw [show N = Measure.sum fun i ↦ (z i).elim 0 Measure.dirac from hz,
    hB₀_eq, ← lintegral_indicator (hA k), lintegral_sum_measure,
    ← lintegral_indicator ((hA k).prod MeasurableSet.univ), lintegral_sum_measure]
  refine tsum_congr fun i ↦ ?_
  cases hzi : z i with
  | none => simp
  | some p =>
    rcases p with ⟨x, s⟩
    simp only [Option.elim_some, lintegral_smul_measure, lintegral_dirac]
    by_cases hx : x ∈ A k
    · rw [indicator_of_mem hx, indicator_of_mem (mem_prod.mpr ⟨hx, mem_univ s⟩),
        ← hB₀_eq, hB₀_sing hzi, smul_eq_mul, ← pow_succ']
      congr 1; exact Nat.sub_add_cancel (hcounts k)
    · rw [indicator_of_notMem hx, indicator_of_notMem (fun hm ↦ hx (mem_prod.mp hm).1),
        smul_zero]

private lemma prod_expNeg_coe {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    (∏ i ∈ s, (ENNReal.expNeg (f i) : ℝ≥0∞)) = (ENNReal.expNeg (∑ i ∈ s, f i) : ℝ≥0∞) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.expNeg_zero]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, ih, Finset.sum_insert hi, ENNReal.expNeg_add, ENNReal.coe_mul]

/-- **Corollary 3.2(i) (``, Equation `(3.13)` ``)**:
pushing the Lemma 2.1 location-and-count process `((\tilde{ω}_{j,\ell}, ξ_j), j ∈ [J])` under
`lemma21LocLaw x₀ G₀ τ₀ ψ` (with `B₀ ~ CRM(τ₀, G₀)`) restricted to `{q | ∀ j, (q j).1 = d j}`
and evaluated on `clusterPartitionEvent c A` (for pairwise-disjoint measurable `A : Fin r → Set X`
and surjective cluster assignment `c : (Σ j, Fin (d j)) → Fin r`) gives the exact multi-group
ECPF measure evaluated on `Set.univ.pi A`. -/
theorem lemma21LocLaw_partition_eq_multiGroupECPF {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {J r : ℕ} (x₀ : X) (G₀ : Measure X) [IsFiniteMeasure G₀]
    [NullSingletonClass G₀] (hG₀ : G₀ Set.univ ≠ 0) {d : Fin J → ℕ}
    (c : (Σ j : Fin J, Fin (d j)) → Fin r)
    (hc : ∀ k : Fin r, 1 ≤ (Finset.univ.filter fun p ↦ c p = k).card)
    {τ : ℝ → ℝ} (hτ_m : Measurable τ) (hτ_nn : ∀ x > 0, 0 ≤ τ x)
    (ψ : Fin J → ℝ≥0) (hψ : ∑ j, ψ j ≠ 0)
    (hint_mom : ∀ k : Fin r, IntegrableOn (fun x ↦
      x ^ (Finset.univ.filter fun p ↦ c p = k).card *
        Real.exp (-x * ∑ j, (ψ j : ℝ)) * τ x) (Ioi 0))
    (hpos : 0 < ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * ∑ j, (ψ j : ℝ))) * τ x)
    (A : Fin r → Set X) (hA_meas : ∀ k, MeasurableSet (A k))
    (hA_disj : Pairwise (Disjoint on A)) :
    let n : Fin J → Fin r → ℕ :=
      fun j k ↦ (Finset.univ.filter fun ℓ : Fin (d j) ↦ c ⟨j, ℓ⟩ = k).card
    let κ : ℝ := ∑ j, (ψ j : ℝ)
    let γ₀ : ℝ := (G₀ Set.univ).toReal
    let G0_bar : Measure X := (G₀ Set.univ)⁻¹ • G₀
    let hκ_pos : 0 < κ := by dsimp [κ]; exact_mod_cast (pos_iff_ne_zero.mpr hψ)
    let hint_pos : IntegrableOn (fun x ↦ (1 - Real.exp (-x * κ)) * τ x) (Ioi 0) := by
      by_contra hnot; rw [integral_undef hnot] at hpos; exact lt_irrefl 0 hpos
    let τ₀ : Measure ℝ≥0 :=
      (volume.withDensity fun x ↦ ENNReal.ofReal (if 0 < x then τ x else 0)).map Real.toNNReal
    let _ : SigmaFinite τ₀ := sigmaFinite_realLevyMeasure hτ_m hτ_nn hκ_pos hint_pos
    ((lemma21LocLaw x₀ G₀ τ₀ ψ).restrict {q | ∀ j, (q j).1 = d j}).map
        (fun q j (ℓ : Fin (d j)) ↦ (q j).2 ℓ) (clusterPartitionEvent c A) =
      ((ENNReal.ofReal ((((∑ j, d j).factorial : ℝ) *
          ∏ j : Fin J, (((ψ j : ℝ) / κ) ^ d j / ((d j).factorial : ℝ))) *
          ecpf (fun k ↦ ∑ j, n j k) γ₀ τ κ)) • Measure.pi (fun _ : Fin r ↦ G0_bar))
        (Set.univ.pi A) := by
  intro n κ γ₀ G0_bar hκ_pos hint_pos τ₀ _
  have hτ₀ : ∫⁻ s, (1 - (ENNReal.expNeg (s : ℝ≥0∞) : ℝ≥0∞)) ∂τ₀ < ∞ :=
    lintegral_one_sub_expNeg_lt_top_of_integrableOn hτ_m hτ_nn hκ_pos hint_pos
  have hn_sum_j (k : Fin r) :
      ∑ j : Fin J, n j k = (Finset.univ.filter fun p ↦ c p = k).card :=
    (card_filter_eq_sum_card_filter c k).symm
  have hd_eq (j : Fin J) : ∑ k : Fin r, n j k = d j := sum_card_filter_eq c j
  have hmom_n (k : Fin r) : IntegrableOn
      (fun x ↦ x ^ (∑ j, n j k) * Real.exp (-x * ∑ j, (ψ j : ℝ)) * τ x) (Ioi 0) := by
    simpa only [hn_sum_j k] using hint_mom k
  have hE_part : MeasurableSet (clusterPartitionEvent c A) :=
    measurableSet_clusterPartitionEvent c hc hA_meas
  let E : Set (Fin J → ℕ × (ℕ → X)) := {q | ∀ j, (q j).1 = d j}
  let proj : (Fin J → ℕ × (ℕ → X)) → (∀ j : Fin J, Fin (d j) → X) := fun q j ℓ ↦ (q j).2 ℓ
  have hE : MeasurableSet E := by
    rw [show E = Set.univ.pi (fun j : Fin J ↦ {p : ℕ × (ℕ → X) | p.1 = d j}) by ext; simp [E]]
    exact MeasurableSet.univ_pi fun j ↦ measurable_fst (measurableSet_singleton (d j))
  have hproj : Measurable proj := measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun ℓ ↦
    (measurable_pi_apply (ℓ : ℕ)).comp (measurable_snd.comp (measurable_pi_apply j))
  have hm_G : Measurable fun B₀ : Measure X ↦ lemma21LocKernel x₀ ψ B₀ (proj ⁻¹'
      clusterPartitionEvent c A ∩ E) :=
    (Measure.measurable_coe ((hproj hE_part).inter hE)).comp (lemma21LocKernel x₀ ψ).measurable
  have hLHS_bind : ((lemma21LocLaw x₀ G₀ τ₀ ψ).restrict E).map proj (clusterPartitionEvent c A) =
      ∫⁻ N : Measure (X × ℝ≥0), lemma21LocKernel x₀ ψ (Measure.levyItoJumpMeasure 0 N)
        (proj ⁻¹' clusterPartitionEvent c A ∩ E) ∂(G₀.prod τ₀).poissonLaw := by
    rw [Measure.map_apply hproj hE_part, Measure.restrict_apply (hproj hE_part), lemma21LocLaw_def,
      Measure.bind_apply ((hproj hE_part).inter hE) (lemma21LocKernel x₀ ψ).measurable.aemeasurable,
      crmLaw_def, lintegral_map hm_G (Measure.measurable_levyItoJumpMeasure 0)]
  have hae_fin_N : ∀ᵐ N ∂(G₀.prod τ₀).poissonLaw,
      IsFiniteMeasure (Measure.levyItoJumpMeasure 0 N) :=
    ae_iff.mpr (by
      have hc0 := ae_iff.mp (ae_isFiniteMeasure_crmLaw τ₀ G₀ hτ₀)
      rw [crmLaw_def] at hc0
      have hc1 : ((G₀.prod τ₀).poissonLaw.map (Measure.levyItoJumpMeasure 0))
          {μ : Measure X | IsFiniteMeasure μ}ᶜ = 0 := hc0
      rw [Measure.map_apply (Measure.measurable_levyItoJumpMeasure 0)
        FiniteMeasure.measurableSet_isFiniteMeasure.compl] at hc1
      exact hc1)
  have hae_clust := ae_levyItoJumpMeasure_cluster_integral_eq G₀ τ₀ A hA_meas
    (fun k ↦ ∑ j, n j k) (fun k ↦ by simpa only [hn_sum_j k] using hc k)
  have hme_eq : (∫⁻ N : Measure (X × ℝ≥0), lemma21LocKernel x₀ ψ (Measure.levyItoJumpMeasure 0 N)
        (proj ⁻¹' clusterPartitionEvent c A ∩ E) ∂(G₀.prod τ₀).poissonLaw) =
      ENNReal.ofReal (∏ j : Fin J, (ψ j : ℝ) ^ (∑ k, n j k) / ((∑ k, n j k).factorial : ℝ)) *
        ∫⁻ N : Measure (X × ℝ≥0),
          (ENNReal.expNeg (((∑ j, ψ j : ℝ≥0) : ℝ≥0∞) *
              (Measure.levyItoJumpMeasure 0 N) Set.univ) : ℝ≥0∞) *
            (∏ k : Fin r, ∫⁻ p in A k ×ˢ Set.univ, (p.2 : ℝ≥0∞) ^ (∑ j, n j k) ∂N)
          ∂(G₀.prod τ₀).poissonLaw := by
    rw [← lintegral_const_mul _ (by
      refine (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
        (measurable_const.mul ((Measure.measurable_coe MeasurableSet.univ).comp
          (Measure.measurable_levyItoJumpMeasure 0))))).mul
        (Finset.measurable_prod Finset.univ fun k _ ↦ ?_)
      simp_rw [← lintegral_indicator ((hA_meas k).prod MeasurableSet.univ)]
      exact Measure.measurable_lintegral
        (((measurable_coe_nnreal_ennreal.comp measurable_snd).pow_const _).indicator
          ((hA_meas k).prod MeasurableSet.univ)))]
    refine lintegral_congr_ae ?_
    filter_upwards [hae_fin_N, hae_clust] with N hB₀ hcl
    set B₀ : Measure X := Measure.levyItoJumpMeasure 0 N
    have hslice := congrFun (congrArg DFunLike.coe
      (lemma21LocKernel_slice_eq x₀ ψ d B₀)) (clusterPartitionEvent c A)
    rw [Measure.map_apply hproj hE_part, Measure.restrict_apply (hproj hE_part)] at hslice
    change lemma21LocKernel x₀ ψ B₀ (proj ⁻¹' clusterPartitionEvent c A ∩ E) = _ at hslice
    rw [hslice, smul_apply, smul_eq_mul, pi_pi_clusterPartitionEvent B₀ c hc hA_meas]
    have hprod_exp : (∏ j : Fin J, (ENNReal.expNeg ((ψ j : ℝ≥0∞) * B₀ Set.univ) : ℝ≥0∞) *
          ((ψ j : ℝ≥0∞) ^ d j / ((d j).factorial : ℝ≥0∞))) =
        ENNReal.ofReal (∏ j : Fin J, (ψ j : ℝ) ^ (∑ k, n j k) / ((∑ k, n j k).factorial : ℝ)) *
          (ENNReal.expNeg (((∑ j, ψ j : ℝ≥0) : ℝ≥0∞) * B₀ Set.univ) : ℝ≥0∞) := by
      rw [Finset.prod_mul_distrib, mul_comm (∏ j : Fin J, (ENNReal.expNeg _ : ℝ≥0∞))]
      congr 1
      · simp_rw [← hd_eq]
        symm
        rw [ENNReal.ofReal_prod_of_nonneg (s := Finset.univ) fun _ _ ↦ by positivity]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (NNReal.coe_nonneg _),
          ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast]
      · rw [prod_expNeg_coe, ← Finset.sum_mul,
          show (∑ j : Fin J, (ψ j : ℝ≥0∞)) = ((∑ j : Fin J, ψ j : ℝ≥0) : ℝ≥0∞) by push_cast; rfl]
    have hprod_clust : (∏ k : Fin r, ∫⁻ y in A k,
          (B₀ {y}) ^ ((Finset.univ.filter fun p ↦ c p = k).card - 1) ∂B₀) =
        ∏ k : Fin r, ∫⁻ p in A k ×ˢ Set.univ, (p.2 : ℝ≥0∞) ^ (∑ j, n j k) ∂N := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      simpa only [hn_sum_j k] using hcl k
    rw [hprod_exp, hprod_clust, mul_assoc]
  rw [hLHS_bind, hme_eq, multiGroupECPF_mecke_eq G₀ hG₀ n hτ_m hτ_nn ψ hψ hmom_n hpos A
    hA_meas hA_disj]
  simp_rw [hd_eq]
  have hsum_d : ∑ k : Fin r, ∑ j : Fin J, n j k = ∑ j : Fin J, d j := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ hd_eq j
  rw [hsum_d]

/-- **Corollary 3.2(i)+(ii) end-to-end equivalence**: the Lemma 2.1 location-partition
distribution on `clusterPartitionEvent c A` equals `((r! * ∏ k, ∏ j, n_{j,k}!) / ∏ j, d_j!)`
times the ordered cluster distribution evaluated on `Set.univ.pi A`. -/
theorem lemma21LocLaw_partition_eq_mul_ordered_cluster {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {J r : ℕ} (x₀ : X) (G₀ : Measure X) [IsFiniteMeasure G₀]
    [NullSingletonClass G₀] (hG₀ : G₀ Set.univ ≠ 0) {d : Fin J → ℕ}
    (c : (Σ j : Fin J, Fin (d j)) → Fin r)
    (hc : ∀ k : Fin r, 1 ≤ (Finset.univ.filter fun p ↦ c p = k).card)
    {τ : ℝ → ℝ} (hτ_m : Measurable τ) (hτ_nn : ∀ x > 0, 0 ≤ τ x)
    (ψ : Fin J → ℝ≥0) (hψ : ∑ j, ψ j ≠ 0)
    (hint_mom : ∀ k : Fin r, IntegrableOn (fun x ↦
      x ^ (Finset.univ.filter fun p ↦ c p = k).card *
        Real.exp (-x * ∑ j, (ψ j : ℝ)) * τ x) (Ioi 0))
    (hpos : 0 < ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * ∑ j, (ψ j : ℝ))) * τ x)
    (A : Fin r → Set X) (hA_meas : ∀ k, MeasurableSet (A k))
    (hA_disj : Pairwise (Disjoint on A)) :
    let n : Fin J → Fin r → ℕ :=
      fun j k ↦ (Finset.univ.filter fun ℓ : Fin (d j) ↦ c ⟨j, ℓ⟩ = k).card
    let κ : ℝ := ∑ j, (ψ j : ℝ)
    let γ₀ : ℝ := (G₀ Set.univ).toReal
    let G0_bar : Measure X := (G₀ Set.univ)⁻¹ • G₀
    let rate : ℝ≥0 := (γ₀ * ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-x * κ)) * τ x).toNNReal
    let hκ_pos : 0 < κ := by dsimp [κ]; exact_mod_cast (pos_iff_ne_zero.mpr hψ)
    let hint_pos : IntegrableOn (fun x ↦ (1 - Real.exp (-x * κ)) * τ x) (Ioi 0) := by
      by_contra hnot; rw [integral_undef hnot] at hpos; exact lt_irrefl 0 hpos
    let τ₀ : Measure ℝ≥0 :=
      (volume.withDensity fun x ↦ ENNReal.ofReal (if 0 < x then τ x else 0)).map Real.toNNReal
    let _ : SigmaFinite τ₀ := sigmaFinite_realLevyMeasure hτ_m hτ_nn hκ_pos hint_pos
    ((lemma21LocLaw x₀ G₀ τ₀ ψ).restrict {q | ∀ j, (q j).1 = d j}).map
        (fun q j (ℓ : Fin (d j)) ↦ (q j).2 ℓ) (clusterPartitionEvent c A) =
      (ENNReal.ofReal (((r.factorial : ℝ) * ∏ k : Fin r, ∏ j : Fin J, ((n j k).factorial : ℝ)) /
          ∏ j : Fin J, ((d j).factorial : ℝ)) •
        ((poissonMeasure rate {r} *
          ∏ k : Fin r, mtpMultivariateMeasure τ ψ (normalizedSimplex ψ hψ) {fun j ↦ n j k}) •
          Measure.pi (fun _ : Fin r ↦ G0_bar))) (Set.univ.pi A) := by
  intro n κ γ₀ G0_bar rate hκ_pos hint_pos τ₀ _
  have hn_sum_j (k : Fin r) :
      ∑ j : Fin J, n j k = (Finset.univ.filter fun p ↦ c p = k).card :=
    (card_filter_eq_sum_card_filter c k).symm
  have hd_eq (j : Fin J) : ∑ k : Fin r, n j k = d j := sum_card_filter_eq c j
  have hmom_n (k : Fin r) : IntegrableOn
      (fun x ↦ x ^ (∑ j, n j k) * Real.exp (-x * ∑ j, (ψ j : ℝ)) * τ x) (Ioi 0) := by
    simpa only [hn_sum_j k] using hint_mom k
  have hcounts : ∀ k, 1 ≤ ∑ j, n j k := fun k ↦ by simpa only [hn_sum_j k] using hc k
  rw [lemma21LocLaw_partition_eq_multiGroupECPF x₀ G₀ hG₀ c hc hτ_m hτ_nn ψ hψ hint_mom hpos A
    hA_meas hA_disj]
  have hsum_d : ∑ k : Fin r, ∑ j : Fin J, n j k = ∑ j : Fin J, d j := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ hd_eq j
  have hm := congrFun (congrArg DFunLike.coe (multiGroupECPF_eq_mul_ordered_cluster G₀ hG₀ n hcounts
    hτ_m hτ_nn ψ hψ hmom_n hpos)) (Set.univ.pi A)
  simpa only [hd_eq, hsum_d] using hm

end Papers.arxiv_2103_11407
