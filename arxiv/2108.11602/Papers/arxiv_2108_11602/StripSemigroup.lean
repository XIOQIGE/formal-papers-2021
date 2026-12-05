module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augusto Del Zotto, "Enhanced Dissipation
   and Transition Threshold for the Poiseuille Flow in a Periodic Strip", arXiv:2108.11602,
   https://arxiv.org/abs/2108.11602, DOI: https://doi.org/10.1137/21m1444011. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11602.ModeHypocoercivity
public import Papers.arxiv_2108_11602.StripSobolev

/-!
# Strip Poiseuille Contraction $C_0$-Semigroup

Synthesis of the modewise Lumer–Phillips contraction semigroups `modePoiseuilleSemigroup` into the
real strip $C_0$-contraction semigroup `poiseuilleSemigroup` on `StripL2`, mode and projection
commutation, $L^2$ contraction and monotonicity, and single-band horizontal heat decay under
standard Lean axioms (`arXiv:2108.11602`).

## Main declarations

- Strip contraction $C_0$-semigroup and symmetries:
  `poiseuilleSemigroupOp`, `poiseuilleSemigroupOp_apply`, `stripModeCLM_poiseuilleSemigroupOp`,
  `norm_poiseuilleSemigroupOp_le`, `poiseuilleSemigroupOp_zero`, `poiseuilleSemigroupOp_add`,
  `poiseuilleSemigroup`, `poiseuilleSemigroup_apply`, `poiseuilleSemigroup_realOperator_eq`,
  `stripModeCLM_poiseuilleSemigroup`, `poiseuilleSemigroup_projZeroL2`,
  `poiseuilleSemigroup_projNonzeroL2`, `poiseuilleSemigroup_projModeL2`,
  `norm_poiseuilleSemigroup_le`, `norm_poiseuilleSemigroup_anti`,
  `norm_poiseuilleSemigroup_projModeL2_le_exp`

## Source correspondence

- Linearized Poiseuille evolution $e^{\mathcal{L}_\nu t}$ `\eqref{IVP linearized}` (ll. 176–185):
  `poiseuilleSemigroup`, `stripModeCLM_poiseuilleSemigroup`
- Horizontal heat decay `(375)` (ll. 371–378):
  `norm_poiseuilleSemigroup_projModeL2_le_exp`

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2108_11602

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace

/-! ### 1. Strip Contraction $C_0$-Semigroup `poiseuilleSemigroup` -/

private lemma isConjSymmModes_poiseuilleSemigroup (ν : ℝ) (hν : 0 < ν) (t : ℝ) (f : StripL2) :
    IsConjSymmModes (fun j : ℤ ↦
      (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t
        (stripModeCLM j f)) := by
  refine ⟨fun j ↦ ?_, (summable_norm_stripModeCLM_sq f).of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    fun j ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_modePoiseuilleSemigroup_le ν hν j t _) 2⟩
  dsimp only
  rw [stripModeCLM_neg_eq_modeConj, modePoiseuilleSemigroup_modeConj]
  exact coeFn_modeConj _

/-- Real bounded operator $e^{\mathcal{L}_\nu t}$ on `StripL2` synthesized mode-by-mode from
`modePoiseuilleSemigroup`. -/
def poiseuilleSemigroupOp (ν : ℝ) (hν : 0 < ν) (t : ℝ) : StripL2 →L[ℝ] StripL2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ stripOfModes (fun j : ℤ ↦
        (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t
          (stripModeCLM j f))
      map_add' := fun f g ↦ stripL2_ext_modes fun j ↦ by
        rw [map_add, stripModeCLM_stripOfModes (isConjSymmModes_poiseuilleSemigroup ν hν t _),
          stripModeCLM_stripOfModes (isConjSymmModes_poiseuilleSemigroup ν hν t f),
          stripModeCLM_stripOfModes (isConjSymmModes_poiseuilleSemigroup ν hν t g), map_add,
          map_add]
      map_smul' := fun r f ↦ stripL2_ext_modes fun j ↦ by
        rw [RingHom.id_apply, map_smul,
          stripModeCLM_stripOfModes (isConjSymmModes_poiseuilleSemigroup ν hν t _),
          stripModeCLM_stripOfModes (isConjSymmModes_poiseuilleSemigroup ν hν t f), map_smul,
          map_smul] }
    1 fun f ↦ by
      rw [one_mul]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      change ‖stripOfModes _‖ ^ 2 ≤ ‖f‖ ^ 2
      rw [norm_stripOfModes_sq (isConjSymmModes_poiseuilleSemigroup ν hν t f),
        norm_stripL2_sq_eq_tsum f]
      refine mul_le_mul_of_nonneg_left
        ((isConjSymmModes_poiseuilleSemigroup ν hν t f).2.tsum_le_tsum
          (fun j ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_modePoiseuilleSemigroup_le ν hν j t _) 2)
          (summable_norm_stripModeCLM_sq f))
        Real.two_pi_pos.le

/-- Pointwise evaluation formula for `poiseuilleSemigroupOp`. -/
theorem poiseuilleSemigroupOp_apply (ν : ℝ) (hν : 0 < ν) (t : ℝ) (f : StripL2) :
    poiseuilleSemigroupOp ν hν t f = stripOfModes (fun j : ℤ ↦
      (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t
        (stripModeCLM j f)) := by rfl

/-- Mode extraction commutes with `poiseuilleSemigroupOp`. -/
@[simp, grind =] theorem stripModeCLM_poiseuilleSemigroupOp (ν : ℝ) (hν : 0 < ν) (t : ℝ)
    (j : ℤ) (f : StripL2) :
    stripModeCLM j (poiseuilleSemigroupOp ν hν t f) =
      (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t
        (stripModeCLM j f) := by
  rw [poiseuilleSemigroupOp_apply]
  exact stripModeCLM_stripOfModes (isConjSymmModes_poiseuilleSemigroup ν hν t f) j

/-- Operator-norm contraction bound `‖poiseuilleSemigroupOp ν hν t‖ ≤ 1`. -/
theorem norm_poiseuilleSemigroupOp_le (ν : ℝ) (hν : 0 < ν) (t : ℝ) :
    ‖poiseuilleSemigroupOp ν hν t‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- At time `t = 0`, `poiseuilleSemigroupOp` is the identity operator. -/
@[simp, grind =] theorem poiseuilleSemigroupOp_zero (ν : ℝ) (hν : 0 < ν) :
    poiseuilleSemigroupOp ν hν 0 = ContinuousLinearMap.id ℝ StripL2 :=
  ContinuousLinearMap.ext fun f ↦ stripL2_ext_modes fun j ↦ by
    rw [stripModeCLM_poiseuilleSemigroupOp, ContinuousLinearMap.id_apply,
      TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_zero_apply]

/-- Semigroup law for `poiseuilleSemigroupOp` at nonnegative times. -/
theorem poiseuilleSemigroupOp_add (ν : ℝ) (hν : 0 < ν) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    poiseuilleSemigroupOp ν hν (s + t) =
      (poiseuilleSemigroupOp ν hν s).comp (poiseuilleSemigroupOp ν hν t) :=
  ContinuousLinearMap.ext fun f ↦ stripL2_ext_modes fun j ↦ by
    rw [ContinuousLinearMap.comp_apply, stripModeCLM_poiseuilleSemigroupOp,
      stripModeCLM_poiseuilleSemigroupOp, stripModeCLM_poiseuilleSemigroupOp,
      TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_add_apply _ s t hs ht]

private lemma tsum_eq_finset_sum_add_compl {g : ℤ → ℝ} (hg : Summable g) (F : Finset ℤ) :
    ∑' j : ℤ, g j = (∑ j ∈ F, g j) + ∑' j : ℤ, if j ∈ F then 0 else g j := by
  have h1 : Summable (fun j : ℤ ↦ if j ∈ F then g j else 0) :=
    summable_of_ne_finset_zero (s := F) fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj
  have h2 : Summable (fun j : ℤ ↦ if j ∈ F then 0 else g j) :=
    (hg.sub h1).congr fun j ↦ by split_ifs <;> ring
  have hsplit : g = fun j ↦ (if j ∈ F then g j else 0) + (if j ∈ F then 0 else g j) := by
    ext j; split_ifs <;> ring
  have htsum1 : (∑' j : ℤ, if j ∈ F then g j else 0) = ∑ j ∈ F, g j := by
    rw [tsum_eq_sum (s := F) fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj]
    exact Finset.sum_congr rfl fun j hj ↦ ite_eq_left_iff.mpr fun h ↦ absurd hj h
  conv_lhs => rw [hsplit]
  rw [h1.tsum_add h2, htsum1]

private lemma continuousAt_zero_poiseuilleSemigroupOp (ν : ℝ) (hν : 0 < ν) (f : StripL2) :
    ContinuousAt (fun t : ℝ≥0 ↦ poiseuilleSemigroupOp ν hν (t : ℝ) f) 0 := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hsum : Summable (fun j : ℤ ↦ ‖stripModeCLM j f‖ ^ 2) := summable_norm_stripModeCLM_sq f
  have htail_eps : 0 < ε ^ 2 / (16 * Real.pi) := by positivity
  obtain ⟨F, hF⟩ := Metric.tendsto_atTop.mp hsum.hasSum (ε ^ 2 / (16 * Real.pi)) htail_eps
  set tailOrig : ℝ := ∑' j : ℤ, (if j ∈ F then (0 : ℝ) else ‖stripModeCLM j f‖ ^ 2)
  have htail_bound : tailOrig < ε ^ 2 / (16 * Real.pi) := by
    have hF0 := hF F Subset.rfl
    rw [Real.dist_eq, abs_lt] at hF0
    linarith [tsum_eq_finset_sum_add_compl hsum F]
  have hfin_cont : ContinuousAt
      (fun t : ℝ≥0 ↦ ∑ j ∈ F,
        ‖(modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator (t : ℝ)
            (stripModeCLM j f) - stripModeCLM j f‖ ^ 2) 0 := by
    clear hF tailOrig htail_bound
    induction F using Finset.induction_on with
    | empty => simpa using continuousAt_const
    | insert j s hjs ih =>
      simp only [Finset.sum_insert hjs]
      refine ContinuousAt.add ?_ ih
      have hc := (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.continuousAt_zero
        (stripModeCLM j f)
      have hfun : (fun t : ℝ≥0 ↦
          (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator (t : ℝ)
            (stripModeCLM j f)) =
          fun t : ℝ≥0 ↦ (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup t
            (stripModeCLM j f) := by
        ext t; rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_coe]
      have hpow : ContinuousAt
          (fun t : ℝ≥0 ↦ ‖(modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup t
            (stripModeCLM j f) - stripModeCLM j f‖ ^ 2) 0 :=
        (hc.sub continuousAt_const).norm.pow 2
      simpa [hfun] using hpow
  have hfin_zero : ∑ j ∈ F,
      ‖(modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator ((0 : ℝ≥0) : ℝ)
          (stripModeCLM j f) - stripModeCLM j f‖ ^ 2 = 0 := by
    simp
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.continuousAt_iff.mp hfin_cont (ε ^ 2 / (4 * Real.pi))
    (by positivity)
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  rw [NNReal.coe_zero, poiseuilleSemigroupOp_zero, ContinuousLinearMap.id_apply, dist_eq_norm]
  refine (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ?_
  rw [norm_stripL2_sq_eq_tsum (poiseuilleSemigroupOp ν hν (t : ℝ) f - f)]
  have hsum_diff :
      Summable (fun j : ℤ ↦ ‖stripModeCLM j (poiseuilleSemigroupOp ν hν (t : ℝ) f - f)‖ ^ 2) :=
    summable_norm_stripModeCLM_sq _
  have hterm_eq : (fun j : ℤ ↦ ‖stripModeCLM j (poiseuilleSemigroupOp ν hν (t : ℝ) f - f)‖ ^ 2) =
      fun j : ℤ ↦
        ‖(modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator (t : ℝ)
            (stripModeCLM j f) - stripModeCLM j f‖ ^ 2 := by
    ext j; rw [map_sub, stripModeCLM_poiseuilleSemigroupOp]
  rw [hterm_eq] at hsum_diff ⊢
  rw [tsum_eq_finset_sum_add_compl hsum_diff F]
  set finSum : ℝ := ∑ j ∈ F,
    ‖(modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator (t : ℝ)
        (stripModeCLM j f) - stripModeCLM j f‖ ^ 2
  set tailDiff : ℝ := ∑' j : ℤ, if j ∈ F then (0 : ℝ) else
    ‖(modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator (t : ℝ)
        (stripModeCLM j f) - stripModeCLM j f‖ ^ 2
  have hfin_lt : finSum < ε ^ 2 / (4 * Real.pi) := by
    have h1 := hδ_bound ht
    rw [hfin_zero, Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      at h1
    exact h1
  have htail_le : tailDiff ≤ 4 * tailOrig := by
    dsimp only [tailDiff, tailOrig]
    rw [← tsum_mul_left]
    have h1 : Summable (fun j : ℤ ↦ if j ∈ F then (0 : ℝ) else ‖stripModeCLM j f‖ ^ 2) :=
      hsum.of_nonneg_of_le (fun j ↦ by split_ifs <;> positivity) fun j ↦ by
        split_ifs <;> [exact sq_nonneg _; exact le_rfl]
    have h2 : Summable (fun j : ℤ ↦ if j ∈ F then (0 : ℝ) else
        ‖(modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator (t : ℝ)
            (stripModeCLM j f) - stripModeCLM j f‖ ^ 2) :=
      hsum_diff.of_nonneg_of_le (fun j ↦ by split_ifs <;> positivity) fun j ↦ by
        split_ifs <;> [exact sq_nonneg _; exact le_rfl]
    refine h2.tsum_le_tsum (fun j ↦ ?_) (h1.mul_left 4)
    split_ifs
    · simp
    · set a := stripModeCLM j f
      set b := (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator (t : ℝ) a
      have hle : ‖b - a‖ ≤ 2 * ‖a‖ := by
        calc ‖b - a‖ ≤ ‖b‖ + ‖a‖ := norm_sub_le b a
          _ ≤ ‖a‖ + ‖a‖ := add_le_add (norm_modePoiseuilleSemigroup_le ν hν j (t : ℝ) a) le_rfl
          _ = 2 * ‖a‖ := by ring
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
      nlinarith
  have hcomb : finSum + tailDiff < ε ^ 2 / (2 * Real.pi) := by
    have h4 : tailDiff < ε ^ 2 / (4 * Real.pi) := by
      calc tailDiff ≤ 4 * tailOrig := htail_le
        _ < 4 * (ε ^ 2 / (16 * Real.pi)) := mul_lt_mul_of_pos_left htail_bound (by positivity)
        _ = ε ^ 2 / (4 * Real.pi) := by ring
    have hsum_eq : ε ^ 2 / (4 * Real.pi) + ε ^ 2 / (4 * Real.pi) = ε ^ 2 / (2 * Real.pi) := by
      ring
    linarith
  calc 2 * Real.pi * (finSum + tailDiff) < 2 * Real.pi * (ε ^ 2 / (2 * Real.pi)) :=
        mul_lt_mul_of_pos_left hcomb Real.two_pi_pos
    _ = ε ^ 2 := by field_simp [Real.pi_ne_zero]

/-- The real linearized Poiseuille $C_0$-contraction semigroup $e^{\mathcal{L}_\nu t}$ on
`StripL2` for $\nu > 0$. -/
def poiseuilleSemigroup (ν : ℝ) (hν : 0 < ν) :
    TauCeti.Semigroups.ContractionSemigroup StripL2 where
  toFun t := poiseuilleSemigroupOp ν hν (t : ℝ)
  map_zero' := poiseuilleSemigroupOp_zero ν hν
  map_add' s t := poiseuilleSemigroupOp_add ν hν s.2 t.2
  continuousAt_zero' := continuousAt_zero_poiseuilleSemigroupOp ν hν
  contracting t := norm_poiseuilleSemigroupOp_le ν hν (t : ℝ)

/-- Evaluation of `poiseuilleSemigroup` at `t : ℝ≥0`. -/
@[simp, grind =] theorem poiseuilleSemigroup_apply (ν : ℝ) (hν : 0 < ν) (t : ℝ≥0) :
    poiseuilleSemigroup ν hν t = poiseuilleSemigroupOp ν hν (t : ℝ) := by rfl

/-- Evaluation of `(poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t`. -/
theorem poiseuilleSemigroup_realOperator_eq (ν : ℝ) (hν : 0 < ν) (t : ℝ) :
    (poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t =
      poiseuilleSemigroupOp ν hν (t.toNNReal : ℝ) := by
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
  rfl

/-- Mode extraction commutes with `poiseuilleSemigroup` at every real time $t \in \mathbb{R}$. -/
@[simp, grind =] theorem stripModeCLM_poiseuilleSemigroup (ν : ℝ) (hν : 0 < ν) (t : ℝ)
    (j : ℤ) (f : StripL2) :
    stripModeCLM j
        ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t f) =
      (modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t
        (stripModeCLM j f) := by
  rw [poiseuilleSemigroup_realOperator_eq, stripModeCLM_poiseuilleSemigroupOp,
    TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_coe,
    TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]

/-- `poiseuilleSemigroup` commutes with the shear projection `projZeroL2`. -/
theorem poiseuilleSemigroup_projZeroL2 (ν : ℝ) (hν : 0 < ν) (t : ℝ) (f : StripL2) :
    (poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t (projZeroL2 f) =
      projZeroL2 ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t f) :=
  stripL2_ext_modes fun j ↦ by
    rw [stripModeCLM_poiseuilleSemigroup, stripModeCLM_projZeroL2, stripModeCLM_projZeroL2,
      stripModeCLM_poiseuilleSemigroup]
    split_ifs with h
    · subst h; rfl
    · simp

/-- `poiseuilleSemigroup` commutes with the non-shear projection `projNonzeroL2`. -/
theorem poiseuilleSemigroup_projNonzeroL2 (ν : ℝ) (hν : 0 < ν) (t : ℝ) (f : StripL2) :
    (poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t (projNonzeroL2 f) =
      projNonzeroL2
        ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t f) :=
  stripL2_ext_modes fun j ↦ by
    rw [stripModeCLM_poiseuilleSemigroup, stripModeCLM_projNonzeroL2, stripModeCLM_projNonzeroL2,
      stripModeCLM_poiseuilleSemigroup]
    split_ifs
    · simp
    · rfl

/-- `poiseuilleSemigroup` commutes with every single-band projection `projModeL2 k`. -/
theorem poiseuilleSemigroup_projModeL2 (ν : ℝ) (hν : 0 < ν) (t : ℝ) (k : ℕ) (f : StripL2) :
    (poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t (projModeL2 k f) =
      projModeL2 k ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t f) :=
  stripL2_ext_modes fun j ↦ by
    rw [stripModeCLM_poiseuilleSemigroup, stripModeCLM_projModeL2, stripModeCLM_projModeL2,
      stripModeCLM_poiseuilleSemigroup]
    split_ifs
    · rfl
    · simp

/-- $L^2$-contraction bound for `poiseuilleSemigroup` on `StripL2`. -/
theorem norm_poiseuilleSemigroup_le (ν : ℝ) (hν : 0 < ν) (t : ℝ) (f : StripL2) :
    ‖(poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t f‖ ≤ ‖f‖ :=
  (((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t).le_opNorm f).trans
    (mul_le_of_le_one_left (norm_nonneg f) ((poiseuilleSemigroup ν hν).contracting_real t))

/-- Monotonicity of the $L^2$ norm along `poiseuilleSemigroup` for $0 \le t_1 \le t_2$. -/
theorem norm_poiseuilleSemigroup_anti (ν : ℝ) (hν : 0 < ν) {t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂) (f : StripL2) :
    ‖(poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t₂ f‖ ≤
      ‖(poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t₁ f‖ := by
  let S := (poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup
  have hsub : 0 ≤ t₂ - t₁ := sub_nonneg.mpr ht
  have hsplit : S.realOperator t₂ f = S.realOperator (t₂ - t₁) (S.realOperator t₁ f) := by
    have h := S.realOperator_add_apply (t₂ - t₁) t₁ hsub ht₁ f
    rwa [sub_add_cancel] at h
  change ‖S.realOperator t₂ f‖ ≤ ‖S.realOperator t₁ f‖
  rw [hsplit]
  exact norm_poiseuilleSemigroup_le ν hν (t₂ - t₁) (S.realOperator t₁ f)

/-- Single-band horizontal heat decay for `poiseuilleSemigroup`:
$\|e^{\mathcal{L}_\nu t} \mathbb{P}_k g\|_{L^2} \le e^{-\nu k^2 t} \|\mathbb{P}_k g\|_{L^2}$
for $t \ge 0$. -/
theorem norm_poiseuilleSemigroup_projModeL2_le_exp (ν : ℝ) (hν : 0 < ν) (k : ℕ)
    {t : ℝ} (ht : 0 ≤ t) (g : StripL2) :
    ‖(poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t (projModeL2 k g)‖ ≤
      Real.exp (-ν * (k : ℝ) ^ 2 * t) * ‖projModeL2 k g‖ := by
  rcases eq_or_ne k 0 with rfl | hk
  · simpa using norm_poiseuilleSemigroup_le ν hν t (projModeL2 0 g)
  · refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [poiseuilleSemigroup_projModeL2, norm_projModeL2_sq hk, mul_pow, norm_projModeL2_sq hk,
      stripModeCLM_poiseuilleSemigroup]
    have hmode := pow_le_pow_left₀ (norm_nonneg _)
      (norm_modePoiseuilleSemigroup_le_exp ν hν (k : ℤ) ht (stripModeCLM (k : ℤ) g)) 2
    rw [Int.cast_natCast, mul_pow] at hmode
    calc 4 * Real.pi *
          ‖(modePoiseuilleSemigroup ν hν (k : ℤ)).toStronglyContinuousSemigroup.realOperator t
              (stripModeCLM (k : ℤ) g)‖ ^ 2
        ≤ 4 * Real.pi * (Real.exp (-ν * (k : ℝ) ^ 2 * t) ^ 2 * ‖stripModeCLM (k : ℤ) g‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hmode (by positivity)
      _ = Real.exp (-ν * (k : ℝ) ^ 2 * t) ^ 2 * (4 * Real.pi * ‖stripModeCLM (k : ℤ) g‖ ^ 2) := by
          ring

end Papers.arxiv_2108_11602
