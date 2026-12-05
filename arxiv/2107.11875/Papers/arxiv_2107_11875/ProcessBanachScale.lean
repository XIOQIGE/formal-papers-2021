module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgy Chargaziya, Alexei Daletskii,
   "Stochastic differential equations in a scale of Hilbert spaces 2. Global solutions",
   arXiv:2107.11875, https://arxiv.org/abs/2107.11875. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.NormedSpace.BanachScale
public import Papers.arxiv_2107_11875.PicardEstimates
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Analysis.Normed.Group.SeparationQuotient
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# The Process Banach Scale $\mathfrak{Z}_T^p$ and Theorem 8 ($\mathcal{T} \in \mathcal{GL}_q$)

This file constructs the Banach scale $\mathfrak{Z}_T^p$ (`1 ≤ p`) of strongly progressive
$L^p$-bounded stochastic processes modulo modifications (`∀ t ≤ T, u t =ᵐ[P] v t`) via
`SeparationQuotient`, lifts the Picard integral operator $\mathcal{T}$ to a scale-compatible
family on $\mathfrak{Z}_T^p$, and formalizes Section 3 Theorem 8 of `arXiv:2107.11875`
($\mathcal{T} \in \mathcal{GL}_q(\mathfrak{Z}_T^p)$ for `2 ≤ p`).

## Main declarations

- `Papers.arxiv_2107_11875.ProcessSpace`: the real seminormed vector space of strongly
  progressive $L^p$-bounded processes on `[0, T]`.
- `Papers.arxiv_2107_11875.ProcessBanachSpace`: the complete real Banach space $Z_{\alpha, T}^p$
  defined as `SeparationQuotient (ProcessSpace ℱ P T p hp E)` (`1 ≤ p`).
- `Papers.arxiv_2107_11875.processBanachScale`: the Banach scale $\mathfrak{Z}_T^p$ on `[a, b]`
  associated to a Hilbert scale `X : NormedSpace.HilbertScale a b` (`1 ≤ p`).
- `Papers.arxiv_2107_11875.picardBanachMap`: the Picard integral operator $\mathcal{T}$ lifted to
  `processBanachScale`.
- `Papers.arxiv_2107_11875.picardBanachMap_isScaleCompatible`: scale compatibility of
  `picardBanachMap` on $\mathfrak{Z}_T^p$.
- `Papers.arxiv_2107_11875.picardBanachMap_hasGeneralizedLipschitzConst`,
  `Papers.arxiv_2107_11875.picardBanachMap_isGeneralizedLipschitz`: **Theorem 8** of Section 3,
  proving $\mathcal{T} \in \mathcal{GL}_q(\mathfrak{Z}_T^p)$ for `2 ≤ p`
  (including the sharp boundary case $T = 0$ via positive constant `max ...`).

## Source correspondence

- Section 2.3: `ProcessSpace`, `ProcessBanachSpace`, `processBanachScale`.
- Section 3, Theorem 8, Eq. (11): `picardBanachMap`,
  `picardBanachMap_isScaleCompatible`, `picardBanachMap_hasGeneralizedLipschitzConst`,
  `picardBanachMap_isGeneralizedLipschitz`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2107_11875

/-! ### 1. The Seminormed Space `ProcessSpace` and Banach Space `ProcessBanachSpace` -/

section ProcessBanachSpace

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The type of strongly progressive $L^p$-bounded `E`-valued stochastic processes on `[0, T]`,
prior to quotienting by `P`-almost-everywhere equality at each `t ≤ T`. -/
structure ProcessSpace (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    [IsProbabilityMeasure P] (T : ℝ≥0) (p : ℝ) (hp : 1 ≤ p) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] : Type _ where
  /-- The underlying stochastic process `ℝ≥0 → Ω → E`. -/
  toFun : ℝ≥0 → Ω → E
  /-- Membership proof in `IsInProcessSpace ℱ P T p E`. -/
  isInProcessSpace : IsInProcessSpace ℱ P T p E toFun

namespace ProcessSpace

variable {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℝ≥0} {p : ℝ} {hp : 1 ≤ p} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[ext]
theorem ext {u v : ProcessSpace ℱ P T p hp E} (h : u.1 = v.1) : u = v := by
  cases u; cases v; congr

section Algebra

noncomputable instance instSeminormedAddCommGroup :
    SeminormedAddCommGroup (ProcessSpace ℱ P T p hp E) where
  zero := ⟨0, IsInProcessSpace.zero ℱ P T (lt_of_lt_of_le zero_lt_one hp)⟩
  add u v := ⟨u.1 + v.1, u.2.add hp v.2⟩
  neg u := ⟨-u.1, u.2.neg⟩
  sub u v := ⟨u.1 - v.1, u.2.sub hp v.2⟩
  nsmul n u :=
    ⟨(n : ℝ) • u.1, u.2.smul (lt_of_lt_of_le zero_lt_one hp) (n : ℝ)⟩
  zsmul n u :=
    ⟨(n : ℝ) • u.1, u.2.smul (lt_of_lt_of_le zero_lt_one hp) (n : ℝ)⟩
  add_assoc u v w := ext (add_assoc u.1 v.1 w.1)
  zero_add u := ext (zero_add u.1)
  add_zero u := ext (add_zero u.1)
  nsmul_zero u := ext <| by
    change ((0 : ℕ) : ℝ) • u.1 = 0
    simp
  nsmul_succ n u := ext <| by
    change ((n + 1 : ℕ) : ℝ) • u.1 = (n : ℝ) • u.1 + u.1
    rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
  zsmul_zero' u := ext <| by
    change ((0 : ℤ) : ℝ) • u.1 = 0
    simp
  zsmul_succ' n u := ext <| by
    change ((Int.ofNat n.succ : ℤ) : ℝ) • u.1 = ((Int.ofNat n : ℤ) : ℝ) • u.1 + u.1
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
    rw [Nat.cast_succ, add_smul, one_smul]
  zsmul_neg' n u := ext <| by
    change ((Int.negSucc n : ℤ) : ℝ) • u.1 = -(((n.succ : ℕ) : ℝ) • u.1)
    simp only [Int.negSucc_eq, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
      Nat.cast_succ, neg_smul]
  neg_add_cancel u := ext (neg_add_cancel u.1)
  sub_eq_add_neg u v := ext (sub_eq_add_neg u.1 v.1)
  add_comm u v := ext (add_comm u.1 v.1)
  norm u := processNorm P T p u.1
  dist u v := processNorm P T p (-u.1 + v.1)
  dist_self u := by
    rw [neg_add_cancel]
    exact processNorm_zero P T (lt_of_lt_of_le zero_lt_one hp)
  dist_comm u v := by
    have hneg : (-u.1 + v.1) = fun t ω ↦ -((-v.1 + u.1) t ω) := by
      ext t ω; simp [Pi.add_apply, add_comm]
    rw [hneg, processNorm_neg]
  dist_triangle u v w := by
    have hsplit : (-u.1 + w.1) = fun t ω ↦ (-u.1 + v.1) t ω + (-v.1 + w.1) t ω := by
      ext t ω; simp [Pi.add_apply]
    rw [hsplit]
    exact processNorm_add_le hp (u.2.neg.add hp v.2) (v.2.neg.add hp w.2)
  dist_eq _ _ := rfl

noncomputable instance instNormedSpace : NormedSpace ℝ (ProcessSpace ℱ P T p hp E) where
  smul c u := ⟨c • u.1, u.2.smul (lt_of_lt_of_le zero_lt_one hp) c⟩
  one_smul u := ext (one_smul ℝ u.1)
  mul_smul a b u := ext (mul_smul a b u.1)
  smul_zero a := ext (smul_zero a)
  smul_add a u v := ext (smul_add a u.1 v.1)
  add_smul a b u := ext (add_smul a b u.1)
  zero_smul u := ext (zero_smul ℝ u.1)
  norm_smul_le c u := by
    change processNorm P T p (c • u.1) ≤ ‖c‖ * processNorm P T p u.1
    rw [Real.norm_eq_abs]
    exact (processNorm_smul (lt_of_lt_of_le zero_lt_one hp) c u.2).le

@[simp]
theorem val_zero : (0 : ProcessSpace ℱ P T p hp E).1 = 0 := by rfl

@[simp]
theorem val_add (u v : ProcessSpace ℱ P T p hp E) :
    (u + v : ProcessSpace ℱ P T p hp E).1 = u.1 + v.1 := by rfl

@[simp]
theorem val_neg (u : ProcessSpace ℱ P T p hp E) :
    (-u : ProcessSpace ℱ P T p hp E).1 = -u.1 := by rfl

@[simp]
theorem val_sub (u v : ProcessSpace ℱ P T p hp E) :
    (u - v : ProcessSpace ℱ P T p hp E).1 = u.1 - v.1 := by rfl

@[simp]
theorem val_smul (c : ℝ) (u : ProcessSpace ℱ P T p hp E) :
    (c • u : ProcessSpace ℱ P T p hp E).1 = c • u.1 := by rfl

@[simp]
theorem norm_def (u : ProcessSpace ℱ P T p hp E) : ‖u‖ = processNorm P T p u.1 := by rfl

theorem dist_eq_processNorm_sub (u v : ProcessSpace ℱ P T p hp E) :
    dist u v = processNorm P T p (fun t ω ↦ u.1 t ω - v.1 t ω) := by
  rw [dist_eq_norm, norm_def]
  rfl

theorem norm_sub_eq_zero_iff (u v : ProcessSpace ℱ P T p hp E) :
    ‖u - v‖ = 0 ↔ ∀ t ≤ T, u.1 t =ᵐ[P] v.1 t :=
  processNorm_sub_eq_zero_iff hp u.2 v.2

end Algebra

end ProcessSpace

/-- The Banach space $Z_{\alpha, T}^p$ of strongly progressive $L^p$-bounded processes on `[0, T]`
modulo `P`-modifications (`∀ t ≤ T, u t =ᵐ[P] v t`), realized as
`SeparationQuotient (ProcessSpace ℱ P T p hp E)`. -/
abbrev ProcessBanachSpace (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    [IsProbabilityMeasure P] (T : ℝ≥0) (p : ℝ) (hp : 1 ≤ p)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Type _ :=
  SeparationQuotient (ProcessSpace ℱ P T p hp E)

namespace ProcessBanachSpace

variable {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℝ≥0} {p : ℝ} {hp : 1 ≤ p} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem mk_eq_mk_iff (u v : ProcessSpace ℱ P T p hp E) :
    (SeparationQuotient.mk u : ProcessBanachSpace ℱ P T p hp E) = SeparationQuotient.mk v ↔
      ∀ t ≤ T, u.1 t =ᵐ[P] v.1 t := by
  rw [SeparationQuotient.mk_eq_mk, Metric.inseparable_iff, dist_eq_norm,
    ProcessSpace.norm_sub_eq_zero_iff]

theorem norm_mk (u : ProcessSpace ℱ P T p hp E) :
    ‖(SeparationQuotient.mk u : ProcessBanachSpace ℱ P T p hp E)‖ =
      processNorm P T p u.1 := by
  rw [SeparationQuotient.norm_mk u, ProcessSpace.norm_def]

instance instCompleteSpace [CompleteSpace E] :
    CompleteSpace (ProcessBanachSpace ℱ P T p hp E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun x hx ↦ ?_
  have hsurj : ∀ n, ∃ u : ProcessSpace ℱ P T p hp E, SeparationQuotient.mk u = x n :=
    fun n ↦ SeparationQuotient.surjective_mk (x n)
  choose u hu using hsurj
  have hcauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      processNorm P T p (fun t ω ↦ (u m).1 t ω - (u n).1 t ω) < ε := by
    rw [Metric.cauchySeq_iff] at hx
    intro ε hε
    obtain ⟨N, hN⟩ := hx ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hd := hN m hm n hn
    rwa [← hu m, ← hu n, SeparationQuotient.dist_mk, ProcessSpace.dist_eq_processNorm_sub] at hd
  obtain ⟨u_lim, hu_lim, hconv⟩ :=
    exists_tendsto_processNorm_of_cauchy hp (fun n ↦ (u n).2) hcauchy
  let x_lim : ProcessBanachSpace ℱ P T p hp E := SeparationQuotient.mk ⟨u_lim, hu_lim⟩
  refine ⟨x_lim, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  refine hconv.congr' (Eventually.of_forall fun n ↦ ?_)
  dsimp only [x_lim]
  rw [← hu n, SeparationQuotient.dist_mk, ProcessSpace.dist_eq_processNorm_sub]

end ProcessBanachSpace

end ProcessBanachSpace

/-! ### 2. The Process Banach Scale $\mathfrak{Z}_T^p$ -/

section ProcessBanachScale

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {a b : ℝ}

/-- Composition with a contractive continuous linear map preserves `IsInProcessSpace`. -/
theorem isInProcessSpace_comp_contraction
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {p : ℝ} (hp : 0 < p)
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (L : E₁ →L[ℝ] E₂) (hL : ∀ x, ‖L x‖ ≤ ‖x‖)
    {u : ℝ≥0 → Ω → E₁} (hu : IsInProcessSpace ℱ P T p E₁ u) :
    IsInProcessSpace ℱ P T p E₂ (fun t ω ↦ L (u t ω)) := by
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hu' := hu; rw [isInProcessSpace_def] at hu'
  refine (isInProcessSpace_def _ _ _ _ _).mpr
    ⟨hu'.1.comp_continuous L.continuous, fun t ht ↦ ?_, ⟨processNorm P T p u, ?_⟩⟩
  · have hsm := L.continuous.comp_aestronglyMeasurable (hu'.2.1 t ht).aestronglyMeasurable
    have hint_u : Integrable (fun ω ↦ ‖u t ω‖ ^ p) P := by
      have h := (hu'.2.1 t ht).integrable_norm_rpow hp_ne0 ENNReal.ofReal_ne_top
      simpa only [ENNReal.toReal_ofReal hp.le] using h
    refine (integrable_norm_rpow_iff hsm hp_ne0 ENNReal.ofReal_ne_top).mp ?_
    rw [ENNReal.toReal_ofReal hp.le]
    exact hint_u.mono'
      (((continuous_norm.rpow_const fun _ ↦ Or.inr hp.le).comp
        L.continuous).comp_aestronglyMeasurable (hu'.2.1 t ht).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
        exact Real.rpow_le_rpow (norm_nonneg _) (hL (u t ω)) hp.le)
  · rintro _ ⟨t, ht, rfl⟩
    have hint_int : Integrable (fun ω ↦ ‖u t ω‖ ^ p) P := by
      have h := (hu'.2.1 t ht).integrable_norm_rpow hp_ne0 ENNReal.ofReal_ne_top
      simpa only [ENNReal.toReal_ofReal hp.le] using h
    have hint_le : ∫ ω, ‖L (u t ω)‖ ^ p ∂P ≤ ∫ ω, ‖u t ω‖ ^ p ∂P := by
      refine integral_mono ?_ hint_int fun ω ↦ ?_
      · exact hint_int.mono'
          (((continuous_norm.rpow_const fun _ ↦ Or.inr hp.le).comp
            L.continuous).comp_aestronglyMeasurable (hu'.2.1 t ht).aestronglyMeasurable)
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
            exact Real.rpow_le_rpow (norm_nonneg _) (hL (u t ω)) hp.le)
      · exact Real.rpow_le_rpow (norm_nonneg _) (hL (u t ω)) hp.le
    calc (∫ ω, ‖L (u t ω)‖ ^ p ∂P) ^ (1 / p)
        ≤ (∫ ω, ‖u t ω‖ ^ p ∂P) ^ (1 / p) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
            hint_le (one_div_nonneg.mpr hp.le)
      _ ≤ processNorm P T p u := rpow_integral_norm_rpow_le_processNorm hu ht

private lemma processNorm_comp_contraction_le
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {p : ℝ} (hp : 0 < p)
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (L : E₁ →L[ℝ] E₂) (hL : ∀ x, ‖L x‖ ≤ ‖x‖)
    {u : ℝ≥0 → Ω → E₁} (hu : IsInProcessSpace ℱ P T p E₁ u) :
    processNorm P T p (fun t ω ↦ L (u t ω)) ≤ processNorm P T p u := by
  have hu' := hu; rw [isInProcessSpace_def] at hu'
  refine processNorm_le_of_forall_integral_le P T hp (processNorm_nonneg P T p u) fun t ht ↦ ?_
  have hint_int : Integrable (fun ω ↦ ‖u t ω‖ ^ p) P := by
    have h := (hu'.2.1 t ht).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_ofReal hp.le] using h
  have hint_le : ∫ ω, ‖L (u t ω)‖ ^ p ∂P ≤ ∫ ω, ‖u t ω‖ ^ p ∂P := by
    refine integral_mono ?_ hint_int fun ω ↦ ?_
    · exact hint_int.mono'
        (((continuous_norm.rpow_const fun _ ↦ Or.inr hp.le).comp
          L.continuous).comp_aestronglyMeasurable (hu'.2.1 t ht).aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
          exact Real.rpow_le_rpow (norm_nonneg _) (hL (u t ω)) hp.le)
    · exact Real.rpow_le_rpow (norm_nonneg _) (hL (u t ω)) hp.le
  exact hint_le.trans (integral_norm_rpow_le_processNorm_rpow hp hu ht)

/-- Continuous linear map lifting a contractive continuous linear map `L : E₁ →L[ℝ] E₂` to
`ProcessSpace`. -/
private noncomputable def embedProcessSpaceCLM
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsProbabilityMeasure P]
    (T : ℝ≥0) (p : ℝ) (hp : 1 ≤ p)
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (L : E₁ →L[ℝ] E₂) (hL : ∀ x, ‖L x‖ ≤ ‖x‖) :
    ProcessSpace ℱ P T p hp E₁ →L[ℝ] ProcessSpace ℱ P T p hp E₂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun t ω ↦ L (u.1 t ω),
        isInProcessSpace_comp_contraction (lt_of_lt_of_le zero_lt_one hp) L hL u.2⟩
      map_add' := fun u v ↦ ProcessSpace.ext <| by
        ext t ω; exact L.map_add (u.1 t ω) (v.1 t ω)
      map_smul' := fun c u ↦ ProcessSpace.ext <| by
        ext t ω; exact L.map_smul c (u.1 t ω) }
    1
    (fun u ↦ by
      rw [one_mul, ProcessSpace.norm_def, ProcessSpace.norm_def]
      exact processNorm_comp_contraction_le (lt_of_lt_of_le zero_lt_one hp) L hL u.2)

/-- Continuous linear embedding on `ProcessBanachSpace` induced by a contractive continuous
linear map `L : E₁ →L[ℝ] E₂`. -/
noncomputable def embedProcessBanachCLM
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsProbabilityMeasure P]
    (T : ℝ≥0) (p : ℝ) (hp : 1 ≤ p)
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (L : E₁ →L[ℝ] E₂) (hL : ∀ x, ‖L x‖ ≤ ‖x‖) :
    ProcessBanachSpace ℱ P T p hp E₁ →L[ℝ] ProcessBanachSpace ℱ P T p hp E₂ :=
  SeparationQuotient.liftCLM
    ((SeparationQuotient.mkCLM ℝ (ProcessSpace ℱ P T p hp E₂)).comp
      (embedProcessSpaceCLM ℱ P T p hp L hL))
    (fun u v huv ↦ by
      change SeparationQuotient.mk (embedProcessSpaceCLM ℱ P T p hp L hL u) =
        SeparationQuotient.mk (embedProcessSpaceCLM ℱ P T p hp L hL v)
      rw [SeparationQuotient.mk_eq_mk]
      exact huv.map (embedProcessSpaceCLM ℱ P T p hp L hL).continuous)

@[simp]
theorem embedProcessBanachCLM_mk
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsProbabilityMeasure P]
    (T : ℝ≥0) (p : ℝ) (hp : 1 ≤ p)
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (L : E₁ →L[ℝ] E₂) (hL : ∀ x, ‖L x‖ ≤ ‖x‖)
    (u : ProcessSpace ℱ P T p hp E₁) :
    embedProcessBanachCLM ℱ P T p hp L hL (SeparationQuotient.mk u) =
      SeparationQuotient.mk ⟨fun t ω ↦ L (u.1 t ω),
        isInProcessSpace_comp_contraction (lt_of_lt_of_le zero_lt_one hp) L hL u.2⟩ := by
  unfold embedProcessBanachCLM
  rfl

/-- The **process Banach scale** $\mathfrak{Z}_T^p$ (`1 ≤ p`) associated to a Hilbert scale
`X : NormedSpace.HilbertScale a b` on `[a, b]`. -/
@[expose] noncomputable def processBanachScale
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsProbabilityMeasure P]
    (T : ℝ≥0) (p : ℝ) (hp : 1 ≤ p)
    (X : NormedSpace.HilbertScale a b) : NormedSpace.BanachScale a b where
  space α := ProcessBanachSpace ℱ P T p hp (X.space α)
  normedAddCommGroup _ := inferInstance
  normedSpace _ := inferInstance
  completeSpace _ := inferInstance
  embed hαβ := embedProcessBanachCLM ℱ P T p hp (X.embed hαβ) (X.norm_embed_le hαβ)
  embed_refl α := by
    ext x
    obtain ⟨u, rfl⟩ := SeparationQuotient.surjective_mk x
    change (embedProcessBanachCLM ℱ P T p hp (X.embed le_rfl) (X.norm_embed_le le_rfl))
        (SeparationQuotient.mk u) = SeparationQuotient.mk u
    rw [embedProcessBanachCLM_mk]
    congr 1
    apply ProcessSpace.ext
    ext t ω
    dsimp only
    rw [X.embed_refl, ContinuousLinearMap.id_apply]
  embed_comp {α β γ} h₁ h₂ := by
    ext x
    obtain ⟨u, rfl⟩ := SeparationQuotient.surjective_mk x
    change (embedProcessBanachCLM ℱ P T p hp (X.embed h₂) (X.norm_embed_le h₂))
        ((embedProcessBanachCLM ℱ P T p hp (X.embed h₁) (X.norm_embed_le h₁))
          (SeparationQuotient.mk u)) =
      (embedProcessBanachCLM ℱ P T p hp (X.embed (h₁.trans h₂))
        (X.norm_embed_le (h₁.trans h₂))) (SeparationQuotient.mk u)
    rw [embedProcessBanachCLM_mk, embedProcessBanachCLM_mk, embedProcessBanachCLM_mk]
    congr 1
    apply ProcessSpace.ext
    ext t ω
    dsimp only
    rw [← ContinuousLinearMap.comp_apply, X.embed_comp]
  embed_injective {α β} hαβ x y hxy := by
    obtain ⟨u, rfl⟩ := SeparationQuotient.surjective_mk x
    obtain ⟨v, rfl⟩ := SeparationQuotient.surjective_mk y
    change (embedProcessBanachCLM ℱ P T p hp (X.embed hαβ) (X.norm_embed_le hαβ))
        (SeparationQuotient.mk u) =
      (embedProcessBanachCLM ℱ P T p hp (X.embed hαβ) (X.norm_embed_le hαβ))
        (SeparationQuotient.mk v) at hxy
    rw [embedProcessBanachCLM_mk, embedProcessBanachCLM_mk,
      ProcessBanachSpace.mk_eq_mk_iff] at hxy
    rw [ProcessBanachSpace.mk_eq_mk_iff]
    intro t ht
    filter_upwards [hxy t ht] with ω hω
    exact X.embed_injective hαβ hω
  norm_embed_le {α β} hαβ x := by
    obtain ⟨u, rfl⟩ := SeparationQuotient.surjective_mk x
    change ‖(embedProcessBanachCLM ℱ P T p hp (X.embed hαβ) (X.norm_embed_le hαβ))
        (SeparationQuotient.mk u)‖ ≤ ‖SeparationQuotient.mk u‖
    rw [embedProcessBanachCLM_mk, ProcessBanachSpace.norm_mk, ProcessBanachSpace.norm_mk]
    exact processNorm_comp_contraction_le
      (lt_of_lt_of_le zero_lt_one hp) (X.embed hαβ) (X.norm_embed_le hαβ) u.2

@[simp]
theorem processBanachScale_space
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsProbabilityMeasure P]
    (T : ℝ≥0) (p : ℝ) (hp : 1 ≤ p)
    (X : NormedSpace.HilbertScale a b) (α : Set.Icc a b) :
    (processBanachScale ℱ P T p hp X).space α = ProcessBanachSpace ℱ P T p hp (X.space α) := by
  unfold processBanachScale
  rfl

@[simp]
theorem processBanachScale_embed
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) [IsProbabilityMeasure P]
    (T : ℝ≥0) (p : ℝ) (hp : 1 ≤ p)
    (X : NormedSpace.HilbertScale a b) {α β : Set.Icc a b} (hαβ : α ≤ β) :
    (processBanachScale ℱ P T p hp X).embed hαβ =
      embedProcessBanachCLM ℱ P T p hp (X.embed hαβ) (X.norm_embed_le hαβ) := by
  unfold processBanachScale
  rfl

end ProcessBanachScale

/-! ### 3. Quotient Lift of the Picard Operator and Generalized Lipschitz Property -/

section PicardBanachMap

variable {Ω κ ℋ : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
  [TopologicalSpace.SeparableSpace ℋ]
  {a b : ℝ} {X : NormedSpace.HilbertScale a b}
  [∀ α, TopologicalSpace.SeparableSpace (X.space α)]

/-- Lift of the Picard integral operator $\mathcal{T}$ from `ProcessBanachSpace` at level `α` to
`ProcessBanachSpace` at level `β` (`α₀ ≤ β`, `α < β`, `2 ≤ p`). -/
noncomputable def picardBanachMap
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : κ → ℝ≥0 → Ω → ℝ}
    (hW : IsNormalCylindricalBrownian ℱ W P)
    (e : HilbertBasis κ ℝ ℋ) (T : ℝ≥0) {p q Lf LB : ℝ} (hp : 2 ≤ p)
    [IsProbabilityMeasure P]
    {f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β}
    {B : ∀ {α β : Set.Icc a b}, α < β → X.space α →
      NormedSpace.HilbertSchmidtOperator ℋ (X.space β)}
    (hf : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale X.toBanachScale q Lf f)
    (hB : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale (X.hsScale ℋ) q LB B)
    {α₀ : Set.Icc a b} (u₀ : X.space α₀)
    {α β : Set.Icc a b} (hα₀ : α₀ ≤ β) (hαβ : α < β) :
    ProcessBanachSpace ℱ P T p (one_le_two.trans hp) (X.space α) →
      ProcessBanachSpace ℱ P T p (one_le_two.trans hp) (X.space β) :=
  SeparationQuotient.lift
    (fun u : ProcessSpace ℱ P T p (one_le_two.trans hp) (X.space α) ↦
      SeparationQuotient.mk
        ⟨picardMap ℱ P W e T f B u₀ hα₀ hαβ u.1,
          picardMap_mem_processSpace hW e T hp hf hB u₀ hα₀ hαβ u.2⟩)
    (fun u₁ u₂ huv ↦ by
      rw [SeparationQuotient.mk_eq_mk, Metric.inseparable_iff, ProcessSpace.dist_eq_processNorm_sub]
      rw [Metric.inseparable_iff, ProcessSpace.dist_eq_processNorm_sub] at huv
      refine le_antisymm ?_ (processNorm_nonneg P T p _)
      calc processNorm P T p (fun t ω ↦
              picardMap ℱ P W e T f B u₀ hα₀ hαβ u₁.1 t ω -
                picardMap ℱ P W e T f B u₀ hα₀ hαβ u₂.1 t ω)
          ≤ (picardLipConst p (max Lf LB) T * T) ^ (1 / p) / ((β : ℝ) - (α : ℝ)) ^ (1 / q) *
              processNorm P T p (fun t ω ↦ u₁.1 t ω - u₂.1 t ω) :=
            picardMap_norm_sub_le hW e T hp hf hB u₀ hα₀ hαβ u₁.2 u₂.2
        _ = 0 := by rw [huv, mul_zero])

@[simp]
theorem picardBanachMap_mk
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : κ → ℝ≥0 → Ω → ℝ}
    (hW : IsNormalCylindricalBrownian ℱ W P)
    (e : HilbertBasis κ ℝ ℋ) (T : ℝ≥0) {p q Lf LB : ℝ} (hp : 2 ≤ p)
    [IsProbabilityMeasure P]
    {f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β}
    {B : ∀ {α β : Set.Icc a b}, α < β → X.space α →
      NormedSpace.HilbertSchmidtOperator ℋ (X.space β)}
    (hf : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale X.toBanachScale q Lf f)
    (hB : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale (X.hsScale ℋ) q LB B)
    {α₀ : Set.Icc a b} (u₀ : X.space α₀)
    {α β : Set.Icc a b} (hα₀ : α₀ ≤ β) (hαβ : α < β)
    (u : ProcessSpace ℱ P T p (one_le_two.trans hp) (X.space α)) :
    picardBanachMap hW e T hp hf hB u₀ hα₀ hαβ (SeparationQuotient.mk u) =
      SeparationQuotient.mk
        ⟨picardMap ℱ P W e T f B u₀ hα₀ hαβ u.1,
          picardMap_mem_processSpace hW e T hp hf hB u₀ hα₀ hαβ u.2⟩ := by
  unfold picardBanachMap
  rfl

/-- Norm contraction bound for `picardBanachMap` at any `T : ℝ≥0` (including `T = 0`, where the
constant vanishes). -/
theorem picardBanachMap_norm_sub_le
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : κ → ℝ≥0 → Ω → ℝ}
    (hW : IsNormalCylindricalBrownian ℱ W P)
    (e : HilbertBasis κ ℝ ℋ) (T : ℝ≥0) {p q Lf LB : ℝ} (hp : 2 ≤ p)
    [IsProbabilityMeasure P]
    {f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β}
    {B : ∀ {α β : Set.Icc a b}, α < β → X.space α →
      NormedSpace.HilbertSchmidtOperator ℋ (X.space β)}
    (hf : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale X.toBanachScale q Lf f)
    (hB : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale (X.hsScale ℋ) q LB B)
    {α₀ : Set.Icc a b} (u₀ : X.space α₀)
    {α β : Set.Icc a b} (hα₀ : α₀ ≤ β) (hαβ : α < β)
    (x₁ x₂ : ProcessBanachSpace ℱ P T p (one_le_two.trans hp) (X.space α)) :
    ‖picardBanachMap hW e T hp hf hB u₀ hα₀ hαβ x₁ -
        picardBanachMap hW e T hp hf hB u₀ hα₀ hαβ x₂‖ ≤
      (picardLipConst p (max Lf LB) T * T) ^ (1 / p) / ((β : ℝ) - (α : ℝ)) ^ (1 / q) *
        ‖x₁ - x₂‖ := by
  obtain ⟨u₁, rfl⟩ := SeparationQuotient.surjective_mk x₁
  obtain ⟨u₂, rfl⟩ := SeparationQuotient.surjective_mk x₂
  rw [picardBanachMap_mk, picardBanachMap_mk, ← SeparationQuotient.mk_sub,
    ← SeparationQuotient.mk_sub, ProcessBanachSpace.norm_mk, ProcessBanachSpace.norm_mk]
  exact picardMap_norm_sub_le hW e T hp hf hB u₀ hα₀ hαβ u₁.2 u₂.2

/-- Scale compatibility of the lifted Picard operator on `processBanachScale` when `u₀` lies at
the bottom scale index `⟨a, ...⟩` (`hab : a ≤ b`). -/
theorem picardBanachMap_isScaleCompatible
    (hab : a ≤ b)
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : κ → ℝ≥0 → Ω → ℝ}
    (hW : IsNormalCylindricalBrownian ℱ W P)
    (e : HilbertBasis κ ℝ ℋ) (T : ℝ≥0) {p q Lf LB : ℝ} (hp : 2 ≤ p)
    [IsProbabilityMeasure P]
    {f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β}
    {B : ∀ {α β : Set.Icc a b}, α < β → X.space α →
      NormedSpace.HilbertSchmidtOperator ℋ (X.space β)}
    (hf : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale X.toBanachScale q Lf f)
    (hB : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale (X.hsScale ℋ) q LB B)
    (u₀ : X.space ⟨a, le_rfl, hab⟩) :
    NormedSpace.IsScaleCompatible
      (processBanachScale ℱ P T p (one_le_two.trans hp) X)
      (processBanachScale ℱ P T p (one_le_two.trans hp) X)
      (fun {_ β} hαβ ↦
        picardBanachMap hW e T hp hf hB u₀
          (show (⟨a, le_rfl, hab⟩ : Set.Icc a b) ≤ β from β.2.1) hαβ) := by
  intro α α' β β' hα hβ h₁ h₂ x
  obtain ⟨u, rfl⟩ := SeparationQuotient.surjective_mk x
  let α₀ : Set.Icc a b := ⟨a, le_rfl, hab⟩
  have hα₀_β : α₀ ≤ β := β.2.1
  have hα₀_β' : α₀ ≤ β' := β'.2.1
  change embedProcessBanachCLM ℱ P T p (one_le_two.trans hp) (X.embed hβ) (X.norm_embed_le hβ)
      (picardBanachMap hW e T hp hf hB u₀ hα₀_β h₁ (SeparationQuotient.mk u)) =
    picardBanachMap hW e T hp hf hB u₀ hα₀_β' h₂
      (embedProcessBanachCLM ℱ P T p (one_le_two.trans hp) (X.embed hα) (X.norm_embed_le hα)
        (SeparationQuotient.mk u))
  rw [picardBanachMap_mk, embedProcessBanachCLM_mk, embedProcessBanachCLM_mk, picardBanachMap_mk,
    ProcessBanachSpace.mk_eq_mk_iff]
  intro t ht
  have hcod : ∀ᵐ ω ∂P,
      X.embed hβ (picardMap ℱ P W e T f B u₀ hα₀_β h₁ u.1 t ω) =
        picardMap ℱ P W e T f B u₀ hα₀_β' (lt_of_lt_of_le h₁ hβ) u.1 t ω :=
    (embedProcess_picardMap_ae hW e T hp hf hB u₀ hα₀_β h₁ hβ u.2).mono fun ω hω ↦ hω t ht
  have hdom : ∀ᵐ ω ∂P,
      picardMap ℱ P W e T f B u₀ hα₀_β' (lt_of_le_of_lt hα h₂) u.1 t ω =
        picardMap ℱ P W e T f B u₀ hα₀_β' h₂ (fun s ω' ↦ X.embed hα (u.1 s ω')) t ω :=
    picardMap_embed_ae hW e T hp hf hB u₀ hα₀_β' hα h₂ u.2
      (u.2.embed_hilbert hα (lt_of_lt_of_le zero_lt_one (one_le_two.trans hp)))
      (fun _ _ ↦ Eventually.of_forall fun _ ↦ rfl) ht
  filter_upwards [hcod, hdom] with ω hω1 hω2
  exact hω1.trans hω2

/-- Quantitative generalized Lipschitz estimate (`0 < T`): for `2 ≤ p` and `0 < T`, the Picard
integral operator $\mathcal{T}$ on $\mathfrak{Z}_T^p$ satisfies `HasGeneralizedLipschitzConst`
with exponent `q` and constant `(picardLipConst p (max Lf LB) T * T) ^ (1 / p)`. -/
theorem picardBanachMap_hasGeneralizedLipschitzConst
    (hab : a ≤ b)
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : κ → ℝ≥0 → Ω → ℝ}
    (hW : IsNormalCylindricalBrownian ℱ W P)
    (e : HilbertBasis κ ℝ ℋ) (T : ℝ≥0) (hT : 0 < T) {p q Lf LB : ℝ} (hp : 2 ≤ p)
    [IsProbabilityMeasure P]
    {f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β}
    {B : ∀ {α β : Set.Icc a b}, α < β → X.space α →
      NormedSpace.HilbertSchmidtOperator ℋ (X.space β)}
    (hf : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale X.toBanachScale q Lf f)
    (hB : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale (X.hsScale ℋ) q LB B)
    (u₀ : X.space ⟨a, le_rfl, hab⟩) :
    NormedSpace.HasGeneralizedLipschitzConst
      (processBanachScale ℱ P T p (one_le_two.trans hp) X)
      (processBanachScale ℱ P T p (one_le_two.trans hp) X) q
      ((picardLipConst p (max Lf LB) T * T) ^ (1 / p))
      (fun {_ β} hαβ ↦
        picardBanachMap hW e T hp hf hB u₀
          (show (⟨a, le_rfl, hab⟩ : Set.Icc a b) ≤ β from β.2.1) hαβ) := by
  have hp0 : 0 < p := by linarith
  have hT_pos : 0 < (T : ℝ) := NNReal.coe_pos.mpr hT
  have hL_pos : 0 < max Lf LB := lt_of_lt_of_le hf.L_pos (le_max_left _ _)
  have hC_pos : 0 < picardLipConst p (max Lf LB) T := by
    rw [picardLipConst_def]
    have h1 : 0 < (T : ℝ) ^ (p - 1) := Real.rpow_pos_of_pos hT_pos _
    have h2 : 0 ≤ (p * (p - 1) / 2) ^ p * (T : ℝ) ^ (p / 2 - 1) := by
      have : 0 ≤ p * (p - 1) / 2 := by nlinarith
      positivity
    positivity
  refine ⟨hf.q_pos, Real.rpow_pos_of_pos (mul_pos hC_pos hT_pos) _,
    picardBanachMap_isScaleCompatible hab hW e T hp hf hB u₀, fun {α β} hαβ x₁ x₂ ↦ ?_⟩
  exact picardBanachMap_norm_sub_le hW e T hp hf hB u₀ β.2.1 hαβ x₁ x₂

/-- Generalized Lipschitz membership $\mathcal{T} \in \mathcal{GL}_q(\mathfrak{Z}_T^p)$: if
$f \in \mathcal{GL}_q(\mathfrak{X})$ and $B \in \mathcal{GL}_q(\mathfrak{X}, \mathfrak{H})$, then
$\mathcal{T} \in \mathcal{GL}_q(\mathfrak{Z}_T^p)$ for every `2 ≤ p` and every `T : ℝ≥0`. -/
theorem picardBanachMap_isGeneralizedLipschitz
    (hab : a ≤ b)
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : κ → ℝ≥0 → Ω → ℝ}
    (hW : IsNormalCylindricalBrownian ℱ W P)
    (e : HilbertBasis κ ℝ ℋ) (T : ℝ≥0) {p q Lf LB : ℝ} (hp : 2 ≤ p)
    [IsProbabilityMeasure P]
    {f : ∀ {α β : Set.Icc a b}, α < β → X.space α → X.space β}
    {B : ∀ {α β : Set.Icc a b}, α < β → X.space α →
      NormedSpace.HilbertSchmidtOperator ℋ (X.space β)}
    (hf : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale X.toBanachScale q Lf f)
    (hB : NormedSpace.HasGeneralizedLipschitzConst X.toBanachScale (X.hsScale ℋ) q LB B)
    (u₀ : X.space ⟨a, le_rfl, hab⟩) :
    NormedSpace.IsGeneralizedLipschitz
      (processBanachScale ℱ P T p (one_le_two.trans hp) X)
      (processBanachScale ℱ P T p (one_le_two.trans hp) X) q
      (fun {_ β} hαβ ↦
        picardBanachMap hW e T hp hf hB u₀
          (show (⟨a, le_rfl, hab⟩ : Set.Icc a b) ≤ β from β.2.1) hαβ) := by
  rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ T) with hT0 | hT
  · rw [← hT0]
    refine ⟨1, hf.q_pos, zero_lt_one,
      picardBanachMap_isScaleCompatible hab hW e 0 hp hf hB u₀, fun {α β} hαβ x₁ x₂ ↦ ?_⟩
    have h0 := picardBanachMap_norm_sub_le hW e 0 hp hf hB u₀ β.2.1 hαβ x₁ x₂
    have hp0 : p ≠ 0 := by linarith
    have hzero : (picardLipConst p (max Lf LB) (0 : ℝ≥0) * ((0 : ℝ≥0) : ℝ)) ^ (1 / p) = 0 := by
      rw [NNReal.coe_zero, mul_zero, Real.zero_rpow (one_div_ne_zero hp0)]
    rw [hzero, zero_div, zero_mul] at h0
    have hβα : 0 < (β : ℝ) - (α : ℝ) := sub_pos.mpr hαβ
    have hnonneg : 0 ≤ (1 / ((β : ℝ) - (α : ℝ)) ^ (1 / q)) * ‖x₁ - x₂‖ := by positivity
    exact h0.trans hnonneg
  · exact (picardBanachMap_hasGeneralizedLipschitzConst hab hW e T hT hp hf hB u₀
      ).isGeneralizedLipschitz

end PicardBanachMap

end Papers.arxiv_2107_11875

end
