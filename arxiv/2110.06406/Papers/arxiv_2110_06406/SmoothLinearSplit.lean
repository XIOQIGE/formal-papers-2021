module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Semion Gutman, Junhong Ha, Sudeok Shon,
   "Variational setting for cracked beams and shallow arches", arXiv:2110.06406 (v1),
   https://arxiv.org/abs/2110.06406, DOI: https://doi.org/10.1007/s00419-022-02174-6. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_06406.FourthOrderModes
public import Papers.arxiv_2110_06406.HilbertEmbeddings
public import TauCeti.Analysis.Sobolev.Wkp.Restriction

import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Piecewise-Linear Tent Basis, Smooth Intersection Subspace, and Shifrin Decomposition

Formalizes the piecewise-linear crack-kink subspace `V_l`, its orthonormal tent basis `{w_j}` of
dimension `m`, the genuine Sobolev intersection subspace `H₀¹(0, π) ∩ H²(0, π)`, the uniform
crack-free arch specialization, and the unique orthogonal Modified Shifrin decomposition
`u = u_s + u_l` from Sections 4–5 of S. Gutman, J. Ha, and S. Shon, *Variational setting for
cracked beams and shallow arches* (arXiv:2110.06406v1).

## Main declarations

* `Papers.arxiv_2110_06406.piecewiseLinearSubmodule`, `mem_piecewiseLinearSubmodule_iff`,
  `mem_piecewiseLinearSubmodule_iff_affine`: piecewise-linear subspace `V_l ⊂ V` and its subinterval
  affine characterization.
* `Papers.arxiv_2110_06406.tent_mem_piecewiseLinearSubmodule`, `VSpace.orthonormal_tent`,
  `orthonormal_tent`, `eq_sum_jumpDeriv1_smul_tent`, `evalVal_eq_sum_jumpDeriv1_mul_tentFun`,
  `tentBasis`, `finrank_piecewiseLinearSubmodule`: orthonormality, jump-coordinate expansion,
  `Module.Basis`, and dimension `m` of `V_l`.
* `Papers.arxiv_2110_06406.h2InterH10Submodule`, `H2InterH10`, `smoothSubmodule`,
  `smoothSubmoduleEquivH2InterH10`, `smoothSubmoduleCLE`: genuine `H₀¹(0, π) ∩ H²(0, π)`
  intersection subspace and its equivalence with the zero-jump subspace of `VSpace P`.
* `Papers.arxiv_2110_06406.smoothSubmodule_uniformPartition`,
  `piecewiseLinearSubmodule_uniformPartition`, `uniformVSpaceEquiv`, `uniformVSpaceCLE`,
  `uniformPartition_inner_eq`: uniform crack-free arch specialization `V ≃ₗ[ℝ] H²(0, π) ∩ H₀¹(0, π)`
  with `⟪u, v⟫_V = ⟪u'', v''⟫_H`.
* `Papers.arxiv_2110_06406.VSpace.linearPart`, `VSpace.smoothPart`, `VSpace.smoothPartH2`,
  `VSpace.inner_smoothPart_linearPart`, `VSpace.norm_sq_eq_smoothPart_add_linearPart`,
  `isCompl_smoothSubmodule_piecewiseLinearSubmodule`, `orthogonal_smoothSubmodule`,
  `orthogonal_piecewiseLinearSubmodule`, `existsUnique_smooth_add_piecewiseLinear`,
  `existsUnique_h2InterH10_add_piecewiseLinear`, `VSpace.evalVal_smoothPart_eq_double_integral`:
  unique orthogonal Shifrin decomposition `u = u_s + u_l` and double-integral representation.

## Source correspondence

* `g37ar.tex` (`arXiv:2110.06406v1`):
  * Section 4, Remark (`\label{var:eq70}`, lines 475–480): `h2InterH10Submodule`, `H2InterH10`,
    `smoothSubmodule_uniformPartition`, `uniformVSpaceEquiv`, `uniformPartition_inner_eq`.
  * Section 5 (`\label{section:eig}`, line 521): `piecewiseLinearSubmodule`,
    `mem_piecewiseLinearSubmodule_iff_affine`, `finrank_piecewiseLinearSubmodule`.
  * Section 5, Lemma 5.1 (`\label{eig:lemma2}`, lines 524–541):
    `VSpace.linearPart`, `VSpace.smoothPart`, `isCompl_smoothSubmodule_piecewiseLinearSubmodule`,
    `existsUnique_smooth_add_piecewiseLinear`, `existsUnique_h2InterH10_add_piecewiseLinear`,
    `VSpace.evalVal_smoothPart_eq_double_integral`.
  * Section 5 (`\label{eig:eq26}`, lines 559–572):
    `tent_mem_piecewiseLinearSubmodule`, `orthonormal_tent`, `tentBasis`,
    `eq_sum_jumpDeriv1_smul_tent`, `evalVal_eq_sum_jumpDeriv1_mul_tentFun`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval Real Topology

namespace Papers.arxiv_2110_06406

open TauCeti

private local instance instFactOneLeTwoSplit : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩

/-! ### Section 1: Piecewise-Linear Subspace `V_l` and Tent Basis -/

namespace VSpace

section ProjectionsAndSums

variable {m : ℕ} (P : CrackPartition m)

/-- Continuous linear map sending `u : VSpace P` to its second-derivative family `u.deriv2H`. -/
@[expose] def deriv2HCLM : VSpace P →L[ℝ] HSpace P :=
  (Papers.arxiv_2110_06406.deriv2H P).comp
    ((vSubmodule P).subtypeL.comp (VSpace.toSubmoduleCLE P).toContinuousLinearMap)

theorem deriv2HCLM_def :
    deriv2HCLM P =
      (Papers.arxiv_2110_06406.deriv2H P).comp
        ((vSubmodule P).subtypeL.comp (VSpace.toSubmoduleCLE P).toContinuousLinearMap) := rfl

@[simp] theorem deriv2HCLM_apply (u : VSpace P) : deriv2HCLM P u = u.deriv2H := rfl

/-- Continuous linear map sending `u : VSpace P` to its interior slope-jump vector
`fun j ↦ u.jumpDeriv1 j`. -/
@[expose] def jumpDeriv1CLM : VSpace P →L[ℝ] (Fin m → ℝ) :=
  (ContinuousLinearMap.pi (jumpDeriv1L P)).comp
    ((vSubmodule P).subtypeL.comp (VSpace.toSubmoduleCLE P).toContinuousLinearMap)

theorem jumpDeriv1CLM_def :
    jumpDeriv1CLM P =
      (ContinuousLinearMap.pi (jumpDeriv1L P)).comp
        ((vSubmodule P).subtypeL.comp (VSpace.toSubmoduleCLE P).toContinuousLinearMap) := rfl

@[simp] theorem jumpDeriv1CLM_apply (u : VSpace P) (j : Fin m) :
    jumpDeriv1CLM P u j = u.jumpDeriv1 j := rfl

end ProjectionsAndSums

section FiniteSumLemmas

variable {m : ℕ} {P : CrackPartition m} {ι : Type*}

@[simp] theorem deriv2H_sum (s : Finset ι) (f : ι → VSpace P) :
    (∑ a ∈ s, f a).deriv2H = ∑ a ∈ s, (f a).deriv2H :=
  map_sum (deriv2HCLM P) f s

@[simp] theorem jumpDeriv1_sum (s : Finset ι) (f : ι → VSpace P) (j : Fin m) :
    (∑ a ∈ s, f a).jumpDeriv1 j = ∑ a ∈ s, (f a).jumpDeriv1 j := by
  change jumpDeriv1CLM P (∑ a ∈ s, f a) j = _
  rw [map_sum, Finset.sum_apply]; rfl

@[simp] theorem evalVal_sum (s : Finset ι) (f : ι → VSpace P) (x : ℝ) :
    (∑ a ∈ s, f a).evalVal x = ∑ a ∈ s, (f a).evalVal x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Inner product of two tent functions in `VSpace P`: `⟪wⱼ, wₖ⟫_V = δ_{j,k}`. -/
@[simp] theorem inner_tent (P : CrackPartition m) (j k : Fin m) :
    ⟪tent P j, tent P k⟫_ℝ = if j = k then 1 else 0 := by
  rw [VSpace.inner_def]
  change ⟪(tent P j).deriv2H, (tent P k).deriv2H⟫_ℝ +
    ∑ r : Fin m, (tent P j).jumpDeriv1 r * (tent P k).jumpDeriv1 r = _
  simp only [deriv2H_tent, inner_zero_left, zero_add, jumpDeriv1_tent, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases h : j = k <;> simp [h, eq_comm]

/-- The cracked tent functions `VSpace.tent P` form an orthonormal family in `VSpace P`. -/
theorem orthonormal_tent (P : CrackPartition m) : Orthonormal ℝ (tent P) := by
  rw [orthonormal_iff_ite]
  intro j k
  exact inner_tent P j k

end FiniteSumLemmas

end VSpace

section PiecewiseLinearSubspace

variable {m : ℕ} (P : CrackPartition m)

/-- Piecewise-linear subspace `V_l = {u ∈ V : u'' = 0}` consisting of continuous functions in
`VSpace P` whose weak second derivative vanishes on every subinterval `lᵢ`. -/
@[expose] def piecewiseLinearSubmodule : Submodule ℝ (VSpace P) :=
  LinearMap.ker (VSpace.deriv2HCLM P).toLinearMap

theorem piecewiseLinearSubmodule_def :
    piecewiseLinearSubmodule P = LinearMap.ker (VSpace.deriv2HCLM P).toLinearMap := rfl

@[simp, grind =] theorem mem_piecewiseLinearSubmodule_iff {u : VSpace P} :
    u ∈ piecewiseLinearSubmodule P ↔ u.deriv2H = 0 := Iff.rfl

/-- `piecewiseLinearSubmodule P` is a closed subspace of `VSpace P`. -/
theorem isClosed_piecewiseLinearSubmodule :
    IsClosed (piecewiseLinearSubmodule P : Set (VSpace P)) :=
  isClosed_singleton.preimage (VSpace.deriv2HCLM P).continuous

private lemma not_crackPoint_between_nodes (i : Fin (m + 1)) (j : Fin m) :
    ¬ (P.node i.castSucc < P.crackPoint j ∧ P.crackPoint j < P.node i.succ) := by
  rintro ⟨h1, h2⟩
  rw [P.crackPoint_def] at h1 h2
  have hlt1 := P.strictMono_node.lt_iff_lt.1 h1
  have hlt2 := P.strictMono_node.lt_iff_lt.1 h2
  simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hlt1 hlt2
  omega

private lemma evalDeriv1_eq_left_of_deriv2H_eq_zero {u : VSpace P} (hu : u.deriv2H = 0)
    (i : Fin (m + 1)) {t : ℝ} (ht : t ∈ Set.Ico (P.node i.castSucc) (P.node i.succ)) :
    u.evalDeriv1 t = u.evalDeriv1 (P.node i.castSucc) := by
  have hftc := u.integral_deriv2_eq_evalDeriv1_sub_sum_jump (P.node_nonneg i.castSucc) ht.1
    (ht.2.le.trans (P.node_le_pi i.succ))
  have hsum :
      ∑ j ∈ Finset.univ.filter
          (fun j : Fin m ↦ P.node i.castSucc < P.crackPoint j ∧ P.crackPoint j ≤ t),
        u.jumpDeriv1 j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ False.elim <| not_crackPoint_between_nodes P i j
      ⟨(Finset.mem_filter.1 hj).2.1, (Finset.mem_filter.1 hj).2.2.trans_lt ht.2⟩
  have hint : ∫ x in P.node i.castSucc..t,
      ((l2IntervalEquiv P).symm u.deriv2H : ℝ → ℝ) x = 0 := by
    rw [hu, map_zero]
    refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1
      (Lp.coeFn_zero ℝ 2 (volume.restrict (Set.Ioo 0 Real.pi))), volume.ae_ne t] with x hx hne hxu
    rw [Set.uIoc_of_le ht.1] at hxu
    exact hx ⟨(P.node_nonneg i.castSucc).trans_lt hxu.1,
      (lt_of_le_of_ne hxu.2 hne).trans_le (ht.2.le.trans (P.node_le_pi i.succ))⟩
  linarith

private lemma deriv2_eq_zero_of_affine_on_subinterval {u : VSpace P} (i : Fin (m + 1))
    {a b : ℝ} (hab : ∀ x ∈ P.closedSubinterval i, u.evalVal x = a + b * x) :
    u.deriv2H i = 0 := by
  let g : ℝ → ℝ := fun x ↦ a + b * x
  have hg_cd : ContDiff ℝ 2 g := contDiff_const.add (contDiff_const.mul contDiff_id)
  have hdg : deriv g = fun _ ↦ b := by ext x; simp [g]
  have hd2g : iteratedDeriv 2 g = fun _ ↦ 0 := by
    ext x; rw [iteratedDeriv_succ, iteratedDeriv_one, hdg, deriv_const]
  have hg_cont : ContinuousOn g (P.closedSubinterval i) := hg_cd.continuous.continuousOn
  have h0 : MemLp g 2 (volume.restrict (P.subinterval i)) :=
    hg_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      (P.subinterval_subset_closedSubinterval i) 2
  have h1 : MemLp (deriv g) 2 (volume.restrict (P.subinterval i)) := by
    rw [hdg]
    exact (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ b) (P.closedSubinterval i))
      |>.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
        (P.subinterval_subset_closedSubinterval i) 2
  have h2 : MemLp (iteratedDeriv 2 g) 2 (volume.restrict (P.subinterval i)) := by
    rw [hd2g]
    exact (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (P.closedSubinterval i))
      |>.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
        (P.subinterval_subset_closedSubinterval i) 2
  obtain ⟨w, hw0, -, hw2⟩ := TauCeti.Wkp.exists_two_of_contDiffOn (p := 2)
    (a := P.node i.castSucc) (b := P.node i.succ) hg_cd.contDiffOn h0 h1 h2
  have hwkp_eq : (u.toPiecewiseH2 i).wkp = w := by
    apply TauCeti.Wkp.ext 2; apply Lp.ext
    have hu_ae : (TauCeti.Wkp.value 2 (u.toPiecewiseH2 i).wkp : ℝ → ℝ) =ᵐ[
        volume.restrict (P.subinterval i)] g := by
      rw [← SubintervalH2.val_def, ← valH_apply, ← VSpace.valH_def]
      filter_upwards [(u.valL2_ae_eq_subinterval i).symm,
        ae_restrict_of_ae_restrict_of_subset (P.subinterval_subset_Ioo i) u.valL2_ae_eq_evalVal,
        ae_restrict_mem measurableSet_Ioo] with x hx1 hx2 hxi
      exact hx1.trans (hx2.trans (hab x (P.subinterval_subset_closedSubinterval i hxi)))
    exact hu_ae.trans hw0.symm
  rw [VSpace.deriv2H_def, deriv2H_apply, SubintervalH2.deriv2_def, hwkp_eq]
  apply Lp.ext
  filter_upwards [SubintervalH2.evalOneCLM.coeFn_compLpL (μ := volume.restrict (P.subinterval i))
    (p := 2) (TauCeti.Wkp.iteratedGradient 1 w), hw2,
    Lp.coeFn_zero ℝ 2 (volume.restrict (P.subinterval i))] with x hx1 hx2 hz
  have hx2' : SubintervalH2.evalOneCLM (TauCeti.Wkp.iteratedGradient 1 w x) = 0 := by
    change (TauCeti.Wkp.iteratedGradient 1 w x) 1 = 0
    simpa only [hd2g] using hx2
  exact hx1.trans (hx2'.trans hz.symm)

/-- **Geometric characterization of `piecewiseLinearSubmodule P`**: `u ∈ V_l` if and only if on
every closed subinterval `[xᵢ, x_{i+1}]`, the continuous representative `u.evalVal` is an affine
function `x ↦ a + b * x`. -/
theorem mem_piecewiseLinearSubmodule_iff_affine {u : VSpace P} :
    u ∈ piecewiseLinearSubmodule P ↔
      ∀ i : Fin (m + 1), ∃ a b : ℝ, ∀ x ∈ P.closedSubinterval i, u.evalVal x = a + b * x := by
  rw [mem_piecewiseLinearSubmodule_iff]
  constructor
  · intro hu i
    let b : ℝ := u.evalDeriv1 (P.node i.castSucc)
    let a : ℝ := u.evalVal (P.node i.castSucc) - b * P.node i.castSucc
    refine ⟨a, b, fun x hx ↦ ?_⟩
    have hftc := u.integral_deriv1_eq_evalVal_sub (P.node_nonneg i.castSucc) hx.1
      (hx.2.trans (P.node_le_pi i.succ))
    have hae : ∀ᵐ t ∂volume, t ∈ Ι (P.node i.castSucc) x →
        ((l2IntervalEquiv P).symm u.deriv1H : ℝ → ℝ) t = b := by
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 u.deriv1L2_ae_eq_evalDeriv1,
        volume.ae_ne x] with t ht hne htu
      rw [Set.uIoc_of_le hx.1] at htu
      have ht_lt : t < x := lt_of_le_of_ne htu.2 hne
      have ht_Ioo : t ∈ Set.Ioo 0 Real.pi :=
        ⟨(P.node_nonneg i.castSucc).trans_lt htu.1,
          ht_lt.trans_le (hx.2.trans (P.node_le_pi i.succ))⟩
      rw [← VSpace.deriv1L2_def]
      exact (ht ht_Ioo).trans
        (evalDeriv1_eq_left_of_deriv2H_eq_zero P hu i ⟨htu.1.le, ht_lt.trans_le hx.2⟩)
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const,
      smul_eq_mul] at hftc
    dsimp only [a, b]
    linarith
  · intro h
    ext1 i
    obtain ⟨a, b, hab⟩ := h i
    rw [PiLp.zero_apply]
    exact deriv2_eq_zero_of_affine_on_subinterval P i hab

/-- Every cracked tent function `VSpace.tent P j` belongs to `piecewiseLinearSubmodule P`. -/
theorem tent_mem_piecewiseLinearSubmodule (j : Fin m) :
    VSpace.tent P j ∈ piecewiseLinearSubmodule P := by
  rw [mem_piecewiseLinearSubmodule_iff]
  exact VSpace.deriv2H_tent P j

/-- The tent family `j ↦ ⟨VSpace.tent P j, ...⟩` is orthonormal in `piecewiseLinearSubmodule P`. -/
theorem orthonormal_tent :
    Orthonormal ℝ
      (fun j : Fin m ↦ (⟨VSpace.tent P j, tent_mem_piecewiseLinearSubmodule P j⟩ :
        piecewiseLinearSubmodule P)) := by
  rw [orthonormal_iff_ite]
  intro j k
  change ⟪VSpace.tent P j, VSpace.tent P k⟫_ℝ = if j = k then 1 else 0
  exact VSpace.inner_tent P j k

/-- **Jump-coordinate expansion in `V_l`**: every `u ∈ piecewiseLinearSubmodule P` expands
uniquely as `u = ∑ j, J[u'](xⱼ) • wⱼ`. -/
theorem eq_sum_jumpDeriv1_smul_tent {u : VSpace P} (hu : u ∈ piecewiseLinearSubmodule P) :
    u = ∑ j : Fin m, u.jumpDeriv1 j • VSpace.tent P j := by
  rw [mem_piecewiseLinearSubmodule_iff] at hu
  refine sub_eq_zero.1 (VSpace.eq_zero_of_deriv2H_eq_zero_of_jumpDeriv1_eq_zero _ ?_ fun k ↦ ?_)
  · rw [← VSpace.deriv2H_def, VSpace.deriv2H_sub, hu, VSpace.deriv2H_sum]
    simp
  · rw [← VSpace.jumpDeriv1_def, VSpace.jumpDeriv1_sub, VSpace.jumpDeriv1_sum]
    simp

/-- **Pointwise tent expansion on `[0, π]`**: for `u ∈ piecewiseLinearSubmodule P` and
`x ∈ [0, π]`, `u(x) = ∑ j, J[u'](xⱼ) * wⱼ(x)`. -/
theorem evalVal_eq_sum_jumpDeriv1_mul_tentFun {u : VSpace P}
    (hu : u ∈ piecewiseLinearSubmodule P) {x : ℝ} (hx : x ∈ Set.Icc 0 Real.pi) :
    u.evalVal x = ∑ j : Fin m, u.jumpDeriv1 j * tentFun P j x := by
  conv_lhs => rw [eq_sum_jumpDeriv1_smul_tent P hu]
  rw [VSpace.evalVal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [VSpace.evalVal_smul, ← tentFun_eq_tent_evalVal P j x hx]

/-- Basis `{w₁, ..., wₘ}` of `piecewiseLinearSubmodule P` indexed by `Fin m`. -/
def tentBasis : Module.Basis (Fin m) ℝ (piecewiseLinearSubmodule P) :=
  Module.Basis.mk (orthonormal_tent P).linearIndependent fun u _ ↦ by
    have hexp : u = ∑ j : Fin m, u.1.jumpDeriv1 j •
        (⟨VSpace.tent P j, tent_mem_piecewiseLinearSubmodule P j⟩ :
          piecewiseLinearSubmodule P) := by
      apply Subtype.ext
      rw [show (↑(∑ j : Fin m, u.1.jumpDeriv1 j •
            (⟨VSpace.tent P j, tent_mem_piecewiseLinearSubmodule P j⟩ :
              piecewiseLinearSubmodule P)) : VSpace P) =
          ∑ j : Fin m, u.1.jumpDeriv1 j • VSpace.tent P j from
        map_sum (piecewiseLinearSubmodule P).subtype _ _]
      exact eq_sum_jumpDeriv1_smul_tent P u.2
    rw [hexp]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

@[simp] theorem tentBasis_apply (j : Fin m) :
    tentBasis P j = ⟨VSpace.tent P j, tent_mem_piecewiseLinearSubmodule P j⟩ :=
  Module.Basis.mk_apply _ _ j

/-- Coercing `tentBasis P j` to `VSpace P` recovers `VSpace.tent P j`. -/
theorem coe_tentBasis_apply (j : Fin m) :
    (tentBasis P j : VSpace P) = VSpace.tent P j := by
  rw [tentBasis_apply]

@[simp] theorem tentBasis_repr_apply (u : piecewiseLinearSubmodule P) (j : Fin m) :
    (tentBasis P).repr u j = u.1.jumpDeriv1 j := by
  have hsum : (piecewiseLinearSubmodule P).subtype
      (∑ k : Fin m, (tentBasis P).repr u k • tentBasis P k) = u.1 :=
    congrArg Subtype.val ((tentBasis P).sum_repr u)
  rw [map_sum] at hsum
  have hj := congrArg (fun v : VSpace P ↦ v.jumpDeriv1 j) hsum
  simpa only [Submodule.coe_subtype, SetLike.val_smul, VSpace.jumpDeriv1_sum, coe_tentBasis_apply,
    VSpace.jumpDeriv1_smul, VSpace.jumpDeriv1_tent, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte] using hj

/-- `piecewiseLinearSubmodule P` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalPiecewiseLinearSubmodule :
    FiniteDimensional ℝ (piecewiseLinearSubmodule P) :=
  Module.Finite.of_basis (tentBasis P)

/-- **Dimension of `V_l`**: the piecewise-linear subspace `piecewiseLinearSubmodule P` has
dimension `m`. -/
theorem finrank_piecewiseLinearSubmodule :
    Module.finrank ℝ (piecewiseLinearSubmodule P) = m := by
  rw [Module.finrank_eq_card_basis (tentBasis P), Fintype.card_fin]

/-- When `m ≥ 1`, `piecewiseLinearSubmodule P` is nontrivial. -/
instance instNontrivialPiecewiseLinearSubmodule [NeZero m] :
    Nontrivial (piecewiseLinearSubmodule P) := by
  let j₀ : Fin m := ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
  refine ⟨⟨tentBasis P j₀, 0, fun h ↦ VSpace.tent_ne_zero P j₀ ?_⟩⟩
  simpa only [coe_tentBasis_apply, ZeroMemClass.coe_zero] using congrArg Subtype.val h

end PiecewiseLinearSubspace

/-! ### Section 2: Smooth Subspace `H₀¹(0, π) ∩ H²(0, π)` and Uniform Arch Case -/

section SmoothSubspace

/-- Genuine Sobolev intersection submodule `H₀¹(0, π) ∩ H²(0, π)` inside `W^{2,2}(0, π)`,
consisting of `w ∈ W^{2,2}(0, π)` whose first-order part `TauCeti.Wkp.lowerOrder 1 w` lies in
`W₀^{1,2}(0, π)`. -/
@[expose] def h2InterH10Submodule : Submodule ℝ (TauCeti.Wkp volume IntervalOpen0Pi 2 2) :=
  (TauCeti.w1p0Submodule volume IntervalOpen0Pi 2).toSubmodule.comap
    (TauCeti.Wkp.firstOrderL 1).toLinearMap

theorem h2InterH10Submodule_def :
    h2InterH10Submodule =
      (TauCeti.w1p0Submodule volume IntervalOpen0Pi 2).toSubmodule.comap
        (TauCeti.Wkp.firstOrderL 1).toLinearMap := rfl

/-- Carrier type `H₀¹(0, π) ∩ H²(0, π)` of the Sobolev intersection submodule. -/
abbrev H2InterH10 : Type := ↥h2InterH10Submodule

/-- Membership in `h2InterH10Submodule` holds iff `TauCeti.Wkp.lowerOrder 1 w` lies in
`W₀^{1,2}(0, π)`. -/
@[grind =] theorem mem_h2InterH10Submodule_iff
    {w : TauCeti.Wkp volume IntervalOpen0Pi 2 2} :
    w ∈ h2InterH10Submodule ↔
      TauCeti.Wkp.lowerOrder 1 w ∈ TauCeti.w1p0Submodule volume IntervalOpen0Pi 2 := by
  rw [h2InterH10Submodule_def, Submodule.mem_comap]
  change TauCeti.Wkp.firstOrderL 1 w ∈ TauCeti.w1p0Submodule volume IntervalOpen0Pi 2 ↔ _
  rw [TauCeti.Wkp.firstOrderL_apply, TauCeti.Wkp.firstOrder_one]; rfl

/-- Characterization of `h2InterH10Submodule` by vanishing endpoint traces `w(0) = w(π) = 0`. -/
theorem mem_h2InterH10Submodule_iff_intervalTraceL_eq_zero
    {w : TauCeti.Wkp volume IntervalOpen0Pi 2 2} :
    w ∈ h2InterH10Submodule ↔
      TauCeti.W1p.intervalTraceL Real.pi_pos (TauCeti.Wkp.lowerOrder 1 w) = 0 := by
  rw [h2InterH10Submodule_def, Submodule.mem_comap]
  change TauCeti.Wkp.firstOrderL 1 w ∈ TauCeti.w1p0Submodule volume IntervalOpen0Pi 2 ↔ _
  rw [TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) Real.pi_pos,
    TauCeti.Wkp.firstOrderL_apply, TauCeti.Wkp.firstOrder_one]

/-- `h2InterH10Submodule` is a closed subspace of `W^{2,2}(0, π)`. -/
theorem isClosed_h2InterH10Submodule :
    IsClosed (h2InterH10Submodule : Set (TauCeti.Wkp volume IntervalOpen0Pi 2 2)) :=
  (TauCeti.w1p0Submodule volume IntervalOpen0Pi 2).isClosed.preimage
    (TauCeti.Wkp.firstOrderL 1).continuous

/-- `H2InterH10` is a complete Banach space under the ambient `W^{2,2}(0, π)` norm. -/
instance instCompleteSpaceH2InterH10 : CompleteSpace H2InterH10 :=
  isClosed_h2InterH10Submodule.completeSpace_coe

variable {m : ℕ} (P : CrackPartition m)

/-- Smooth crack-free submodule `V_s = {u ∈ V : ∀ j, J[u'](xⱼ) = 0}` inside `VSpace P`. -/
@[expose] def smoothSubmodule : Submodule ℝ (VSpace P) :=
  LinearMap.ker (VSpace.jumpDeriv1CLM P).toLinearMap

theorem smoothSubmodule_def :
    smoothSubmodule P = LinearMap.ker (VSpace.jumpDeriv1CLM P).toLinearMap := rfl

@[simp, grind =] theorem mem_smoothSubmodule_iff {u : VSpace P} :
    u ∈ smoothSubmodule P ↔ ∀ j : Fin m, u.jumpDeriv1 j = 0 := by
  rw [smoothSubmodule_def, LinearMap.mem_ker, funext_iff]
  rfl

/-- `smoothSubmodule P` is a closed subspace of `VSpace P`. -/
theorem isClosed_smoothSubmodule : IsClosed (smoothSubmodule P : Set (VSpace P)) :=
  isClosed_singleton.preimage (VSpace.jumpDeriv1CLM P).continuous

/-- Every `C²` function on `[0, π]` vanishing at `0` and `π` lifts into `smoothSubmodule P`. -/
theorem VSpace.ofContDiffOn_mem_smoothSubmodule {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc 0 Real.pi)) (h0 : f 0 = 0) (hpi : f Real.pi = 0) :
    VSpace.ofContDiffOn P hf h0 hpi ∈ smoothSubmodule P :=
  (mem_smoothSubmodule_iff P).2 (VSpace.jumpDeriv1_ofContDiffOn P hf h0 hpi)

/-- `VSpace.sin P` belongs to `smoothSubmodule P` for every crack partition `P`. -/
theorem VSpace.sin_mem_smoothSubmodule : VSpace.sin P ∈ smoothSubmodule P := by
  let v := VSpace.ofContDiffOn P (Real.contDiff_sin (n := 2)).contDiffOn Real.sin_zero Real.sin_pi
  have hv_eq : VSpace.sin P = v := by
    apply embedH_injective P
    rw [embedH_apply, embedH_apply]
    apply (l2IntervalEquiv P).symm.injective
    rw [← VSpace.valL2_def, ← VSpace.valL2_def]
    apply Lp.ext
    filter_upwards [(VSpace.sin P).valL2_ae_eq_evalVal, v.valL2_ae_eq_evalVal,
      ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Set.Ioo 0 Real.pi))] with x hx1 hx2 hxi
    have hxIcc := Set.Ioo_subset_Icc_self hxi
    rw [hx1, hx2, VSpace.evalVal_sin P hxIcc,
      VSpace.evalVal_ofContDiffOn P _ Real.sin_zero Real.sin_pi hxIcc]
  rw [hv_eq]
  exact VSpace.ofContDiffOn_mem_smoothSubmodule P (Real.contDiff_sin (n := 2)).contDiffOn
    Real.sin_zero Real.sin_pi

/-- `smoothSubmodule P` is nontrivial for every crack partition `P`. -/
instance instNontrivialSmoothSubmodule : Nontrivial (smoothSubmodule P) :=
  ⟨⟨⟨VSpace.sin P, VSpace.sin_mem_smoothSubmodule P⟩, 0,
    fun h ↦ VSpace.sin_ne_zero P (congrArg Subtype.val h)⟩⟩

/-- When `u ∈ smoothSubmodule P`, the `VSpace P` inner product reduces to `⟪u'', v''⟫_H`. -/
theorem inner_eq_deriv2H_of_mem_smoothSubmodule {u : VSpace P} (hu : u ∈ smoothSubmodule P)
    (v : VSpace P) : ⟪u, v⟫_ℝ = ⟪u.deriv2H, v.deriv2H⟫_ℝ := by
  rw [VSpace.inner_def, ← VSpace.deriv2H_def, ← VSpace.deriv2H_def]
  have hsum : ∑ j : Fin m, jumpDeriv1L P j u.toPiecewiseH2 * jumpDeriv1L P j v.toPiecewiseH2 = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [← VSpace.jumpDeriv1_def, (mem_smoothSubmodule_iff P).1 hu j, zero_mul]
  rw [hsum, add_zero]

/-- When `u ∈ smoothSubmodule P`, `‖u‖_V = ‖u''‖_H`. -/
theorem norm_eq_deriv2H_of_mem_smoothSubmodule {u : VSpace P} (hu : u ∈ smoothSubmodule P) :
    ‖u‖ = ‖u.deriv2H‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    rw [← real_inner_self_eq_norm_sq, inner_eq_deriv2H_of_mem_smoothSubmodule P hu u,
      real_inner_self_eq_norm_sq]

/-- When `u ∈ smoothSubmodule P`, `‖u‖_V² = ‖u''‖_H²`. -/
theorem norm_sq_eq_deriv2H_of_mem_smoothSubmodule {u : VSpace P} (hu : u ∈ smoothSubmodule P) :
    ‖u‖ ^ 2 = ‖u.deriv2H‖ ^ 2 := by
  rw [norm_eq_deriv2H_of_mem_smoothSubmodule P hu]

private lemma hasWeakLineDerivOn_deriv1L2_of_mem_smoothSubmodule {u : VSpace P}
    (hu : u ∈ smoothSubmodule P) :
    HasWeakLineDerivOn volume IntervalOpen0Pi u.deriv1L2 u.deriv2L2 1 := by
  have hint : IntegrableOn (u.deriv2L2 : ℝ → ℝ) (Set.Ioo 0 Real.pi) volume :=
    (Lp.memLp u.deriv2L2).integrable one_le_two
  have hae : (u.deriv1L2 : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 Real.pi)]
      fun t ↦ u.evalDeriv1 0 + ∫ s in (0 : ℝ)..t, (u.deriv2L2 : ℝ → ℝ) s := by
    filter_upwards [u.deriv1L2_ae_eq_evalDeriv1,
      ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Set.Ioo 0 Real.pi))] with t ht htm
    rw [ht]
    have hftc := u.integral_deriv2_eq_evalDeriv1_sub_sum_jump le_rfl htm.1.le htm.2.le
    have hsum : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ 0 < P.crackPoint j ∧ P.crackPoint j ≤ t),
        u.jumpDeriv1 j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ (mem_smoothSubmodule_iff P).1 hu j
    rw [hsum, sub_zero, ← VSpace.deriv2L2_def] at hftc
    linarith
  have h0 := (TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := IntervalOpen0Pi) (v := (1 : ℝ))
    (u.evalDeriv1 0)).add (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hint)
  exact (h0.congr_ae hae.symm).congr_ae_deriv (EventuallyEq.of_eq (zero_add _))

private lemma exists_h2_of_mem_smoothSubmodule (u : smoothSubmodule P) :
    ∃ w : TauCeti.Wkp volume IntervalOpen0Pi 2 2,
      TauCeti.Wkp.value 2 w =ᵐ[volume.restrict (Set.Ioo 0 Real.pi)] (u.1.valL2 : ℝ → ℝ) ∧
      (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w) : ℝ → ℝ) =ᵐ[
        volume.restrict (Set.Ioo 0 Real.pi)] (u.1.deriv1L2 : ℝ → ℝ) ∧
      (fun x ↦ TauCeti.Wkp.iteratedGradient 1 w x 1) =ᵐ[
        volume.restrict (Set.Ioo 0 Real.pi)] (u.1.deriv2L2 : ℝ → ℝ) := by
  have hd₁ : HasWeakLineDerivOn volume IntervalOpen0Pi u.1.valL2 u.1.deriv1L2 1 := by
    have hw := (TauCeti.W1p.hasWeakFDerivOn (embedW1p0 P u.1).1).hasWeakLineDerivOn (1 : ℝ)
    rw [value_embedW1p0, ← VSpace.valL2_def, gradient_embedW1p0, ← VSpace.deriv1L2_def] at hw
    simpa using hw
  exact TauCeti.Wkp.exists_two_of_hasWeakLineDerivOn (p := 2) (a := 0) (b := Real.pi)
    (Lp.memLp u.1.valL2) (Lp.memLp u.1.deriv1L2) (Lp.memLp u.1.deriv2L2) hd₁
    (hasWeakLineDerivOn_deriv1L2_of_mem_smoothSubmodule P u.2)

private lemma firstOrder_choose_eq (u : smoothSubmodule P) :
    TauCeti.Wkp.firstOrder 1 (exists_h2_of_mem_smoothSubmodule P u).choose =
      (embedW1p0 P u.1).1 := by
  apply TauCeti.W1p.ext_value
  rw [TauCeti.Wkp.value_firstOrder, value_embedW1p0, ← VSpace.valL2_def]
  exact Lp.ext (exists_h2_of_mem_smoothSubmodule P u).choose_spec.1

private def smoothToH2Fun (u : smoothSubmodule P) : H2InterH10 :=
  ⟨(exists_h2_of_mem_smoothSubmodule P u).choose, by
    rw [h2InterH10Submodule_def, Submodule.mem_comap]
    change TauCeti.Wkp.firstOrderL 1 _ ∈ TauCeti.w1p0Submodule volume IntervalOpen0Pi 2
    rw [TauCeti.Wkp.firstOrderL_apply, firstOrder_choose_eq]
    exact (embedW1p0 P u.1).2⟩

private theorem lowerOrder_smoothToH2Fun (u : smoothSubmodule P) :
    TauCeti.Wkp.lowerOrder 1 (smoothToH2Fun P u).1 = (embedW1p0 P u.1).1 := by
  rw [← TauCeti.Wkp.firstOrder_one]
  exact firstOrder_choose_eq P u

private theorem value_smoothToH2Fun (u : smoothSubmodule P) :
    TauCeti.Wkp.value 2 (smoothToH2Fun P u).1 = (l2IntervalEquiv P).symm u.1.valH := by
  rw [← TauCeti.Wkp.value_lowerOrder_one, lowerOrder_smoothToH2Fun, value_embedW1p0]

private theorem deriv2_smoothToH2Fun_ae (u : smoothSubmodule P) :
    ((l2IntervalEquiv P).symm u.1.deriv2H : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 Real.pi)]
      fun x ↦ SubintervalH2.evalOneCLM
        (TauCeti.Wkp.iteratedGradient 1 (smoothToH2Fun P u).1 x) := by
  rw [← VSpace.deriv2L2_def]
  exact (exists_h2_of_mem_smoothSubmodule P u).choose_spec.2.2.symm

private def h2ToPiecewiseH2 (w : TauCeti.Wkp volume IntervalOpen0Pi 2 2) : PiecewiseH2 P :=
  WithLp.toLp 2 fun i ↦ ⟨TauCeti.Wkp.restrictL (P.subinterval_subset_Ioo i) 2 w⟩

private lemma repValL_h2ToPiecewiseH2 (w : TauCeti.Wkp volume IntervalOpen0Pi 2 2)
    (i : Fin (m + 1)) (t : P.closedSubinterval i) :
    repValL P i (h2ToPiecewiseH2 P w) t =
      TauCeti.W1p.intervalRepresentativeL Real.pi_pos (TauCeti.Wkp.lowerOrder 1 w)
        ⟨t.1, P.closedSubinterval_subset_Icc i t.2⟩ := by
  let hi : P.subintervalOpens i ≤ IntervalOpen0Pi := P.subinterval_subset_Ioo i
  let F := TauCeti.W1p.intervalRepresentativeL Real.pi_pos (TauCeti.Wkp.lowerOrder 1 w)
  let Fi : C(P.closedSubinterval i, ℝ) :=
    ⟨fun s ↦ F ⟨s.1, P.closedSubinterval_subset_Icc i s.2⟩,
      F.continuous.comp (continuous_subtype_val.subtype_mk fun s ↦
        P.closedSubinterval_subset_Icc i s.2)⟩
  suffices h : repValL P i (h2ToPiecewiseH2 P w) = Fi from congrArg (fun φ ↦ φ t) h
  have hae1 := repValL_ae_eq P i (h2ToPiecewiseH2 P w)
  rw [valH_apply, SubintervalH2.val_def] at hae1
  have hae2 : (TauCeti.Wkp.value 2 (TauCeti.Wkp.restrictL hi 2 w) : ℝ → ℝ) =ᵐ[
      volume.restrict (P.subinterval i)]
      fun s ↦ Fi (projIcc (P.node i.castSucc) (P.node i.succ) (P.node_lt_succ i).le s) := by
    have hr : (TauCeti.Wkp.value 2 (TauCeti.Wkp.restrictL hi 2 w) : ℝ → ℝ) =ᵐ[
        volume.restrict (P.subinterval i)] TauCeti.Wkp.value 2 w :=
      TauCeti.Wkp.value_restrictL_ae hi 2 w
    have hg := ae_restrict_of_ae_restrict_of_subset (P.subinterval_subset_Ioo i)
      (TauCeti.W1p.value_ae_eq_intervalRepresentativeL Real.pi_pos (TauCeti.Wkp.lowerOrder 1 w))
    rw [TauCeti.Wkp.value_lowerOrder_one] at hg
    filter_upwards [hr, hg, ae_restrict_mem measurableSet_Ioo] with s hs1 hs2 hsi
    have hsi_Icc := P.subinterval_subset_closedSubinterval i hsi
    rw [hs1, hs2, projIcc_of_mem Real.pi_pos.le (P.closedSubinterval_subset_Icc i hsi_Icc),
      projIcc_of_mem (P.node_lt_succ i).le hsi_Icc]
    rfl
  have hae : (fun s ↦ repValL P i (h2ToPiecewiseH2 P w)
        (projIcc (P.node i.castSucc) (P.node i.succ) (P.node_lt_succ i).le s)) =ᵐ[
      volume.restrict (P.closedSubinterval i)]
      fun s ↦ Fi (projIcc (P.node i.castSucc) (P.node i.succ) (P.node_lt_succ i).le s) := by
    rw [← restrict_Ioo_eq_restrict_Icc]; exact hae1.symm.trans hae2
  have heq := Measure.eqOn_Icc_of_ae_eq volume (P.node_lt_succ i).ne hae
    ((repValL P i (h2ToPiecewiseH2 P w)).continuous.comp continuous_projIcc).continuousOn
    (Fi.continuous.comp continuous_projIcc).continuousOn
  ext s
  simpa only [Function.comp_apply, projIcc_of_mem (P.node_lt_succ i).le s.2] using heq s.2

private lemma repDeriv1L_h2ToPiecewiseH2 (w : TauCeti.Wkp volume IntervalOpen0Pi 2 2)
    (i : Fin (m + 1)) (t : P.closedSubinterval i) :
    repDeriv1L P i (h2ToPiecewiseH2 P w) t =
      TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos w
        ⟨t.1, P.closedSubinterval_subset_Icc i t.2⟩ := by
  let hi : P.subintervalOpens i ≤ IntervalOpen0Pi := P.subinterval_subset_Ioo i
  let G := TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos w
  let Gi : C(P.closedSubinterval i, ℝ) :=
    ⟨fun s ↦ G ⟨s.1, P.closedSubinterval_subset_Icc i s.2⟩,
      G.continuous.comp (continuous_subtype_val.subtype_mk fun s ↦
        P.closedSubinterval_subset_Icc i s.2)⟩
  suffices h : repDeriv1L P i (h2ToPiecewiseH2 P w) = Gi from congrArg (fun φ ↦ φ t) h
  have hae1 := repDeriv1L_ae_eq P i (h2ToPiecewiseH2 P w)
  rw [deriv1H_apply, SubintervalH2.deriv1_def] at hae1
  have hlo : TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.restrictL hi 2 w) =
      TauCeti.W1p.restrictL hi (TauCeti.Wkp.lowerOrder 1 w) := by
    rw [TauCeti.Wkp.lowerOrder_restrictL, TauCeti.Wkp.restrictL_one]; rfl
  have hae2 : (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (TauCeti.Wkp.restrictL hi 2 w)) :
      ℝ → ℝ) =ᵐ[volume.restrict (P.subinterval i)]
      fun s ↦ Gi (projIcc (P.node i.castSucc) (P.node i.succ) (P.node_lt_succ i).le s) := by
    rw [hlo]
    have hr : (TauCeti.W1p.gradient (TauCeti.W1p.restrictL hi (TauCeti.Wkp.lowerOrder 1 w)) :
        ℝ → ℝ) =ᵐ[volume.restrict (P.subinterval i)]
        TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w) :=
      TauCeti.W1p.gradient_restrictL_ae hi (TauCeti.Wkp.lowerOrder 1 w)
    have hg := ae_restrict_of_ae_restrict_of_subset (P.subinterval_subset_Ioo i)
      (TauCeti.Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL Real.pi_pos w)
    filter_upwards [hr, hg, ae_restrict_mem measurableSet_Ioo] with s hs1 hs2 hsi
    have hsi_Icc := P.subinterval_subset_closedSubinterval i hsi
    rw [hs1, hs2, projIcc_of_mem Real.pi_pos.le (P.closedSubinterval_subset_Icc i hsi_Icc),
      projIcc_of_mem (P.node_lt_succ i).le hsi_Icc]
    rfl
  have hae : (fun s ↦ repDeriv1L P i (h2ToPiecewiseH2 P w)
        (projIcc (P.node i.castSucc) (P.node i.succ) (P.node_lt_succ i).le s)) =ᵐ[
      volume.restrict (P.closedSubinterval i)]
      fun s ↦ Gi (projIcc (P.node i.castSucc) (P.node i.succ) (P.node_lt_succ i).le s) := by
    rw [← restrict_Ioo_eq_restrict_Icc]; exact hae1.symm.trans hae2
  have heq := Measure.eqOn_Icc_of_ae_eq volume (P.node_lt_succ i).ne hae
    ((repDeriv1L P i (h2ToPiecewiseH2 P w)).continuous.comp continuous_projIcc).continuousOn
    (Gi.continuous.comp continuous_projIcc).continuousOn
  ext s
  simpa only [Function.comp_apply, projIcc_of_mem (P.node_lt_succ i).le s.2] using heq s.2

/-- For `w : H2InterH10`, its first-order part `TauCeti.Wkp.firstOrder 1 w.1` belongs to
`W₀^{1,2}(0, π)`. -/
theorem firstOrder_mem_w1p0 (w : H2InterH10) :
    TauCeti.Wkp.firstOrder 1 w.1 ∈ TauCeti.w1p0Submodule volume IntervalOpen0Pi 2 := by
  have h : TauCeti.Wkp.firstOrderL 1 w.1 ∈ TauCeti.w1p0Submodule volume IntervalOpen0Pi 2 := w.2
  rwa [TauCeti.Wkp.firstOrderL_apply] at h

private lemma intervalTrace_firstOrder_eq_zero (w : H2InterH10) :
    TauCeti.W1p.intervalRepresentativeL Real.pi_pos (TauCeti.Wkp.lowerOrder 1 w.1)
        ⟨0, Set.left_mem_Icc.2 Real.pi_pos.le⟩ = 0 ∧
      TauCeti.W1p.intervalRepresentativeL Real.pi_pos (TauCeti.Wkp.lowerOrder 1 w.1)
        ⟨Real.pi, Set.right_mem_Icc.2 Real.pi_pos.le⟩ = 0 := by
  have htr := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule Real.pi_pos
    (firstOrder_mem_w1p0 w)
  rw [TauCeti.W1p.intervalTraceL_apply, TauCeti.Wkp.firstOrder_one] at htr
  exact ⟨congrArg Prod.fst htr, congrArg Prod.snd htr⟩

private def h2ToSmoothFun (w : H2InterH10) : smoothSubmodule P := by
  let uX := h2ToPiecewiseH2 P w.1
  obtain ⟨htr0, htrPi⟩ := intervalTrace_firstOrder_eq_zero w
  have huV : uX ∈ vSubmodule P := by
    rw [mem_vSubmodule_iff]
    refine ⟨?_, ?_, fun j ↦ ?_⟩
    · rw [leftZeroValL_apply, repValL_h2ToPiecewiseH2]; exact htr0
    · rw [rightPiValL_apply, repValL_h2ToPiecewiseH2]; exact htrPi
    · rw [jumpValL_apply, repValL_h2ToPiecewiseH2, repValL_h2ToPiecewiseH2, sub_self]
  refine ⟨⟨⟨uX, huV⟩⟩, (mem_smoothSubmodule_iff P).2 fun j ↦ ?_⟩
  rw [VSpace.jumpDeriv1_def, VSpace.toPiecewiseH2_def, jumpDeriv1L_apply]
  dsimp only
  rw [repDeriv1L_h2ToPiecewiseH2, repDeriv1L_h2ToPiecewiseH2, sub_self]

private theorem valH_h2ToSmoothFun (w : H2InterH10) :
    (h2ToSmoothFun P w).1.valH = l2IntervalEquiv P (TauCeti.Wkp.value 2 w.1) := by
  ext1 i; apply Lp.ext
  rw [VSpace.valH_def, valH_apply, SubintervalH2.val_def]
  have hr : (TauCeti.Wkp.value 2
      (TauCeti.Wkp.restrictL (U := P.subintervalOpens i) (P.subinterval_subset_Ioo i) 2 w.1) :
      ℝ → ℝ) =ᵐ[volume.restrict (P.subinterval i)] TauCeti.Wkp.value 2 w.1 :=
    TauCeti.Wkp.value_restrictL_ae (U := P.subintervalOpens i) (P.subinterval_subset_Ioo i) 2 w.1
  exact hr.trans (l2IntervalEquiv_apply_ae P (TauCeti.Wkp.value 2 w.1) i).symm

/-- **Canonical linear equivalence `smoothSubmodule P ≃ₗ[ℝ] H2InterH10`** identifying the
zero-slope-jump subspace of `VSpace P` with the Sobolev intersection `H₀¹(0, π) ∩ H²(0, π)`. -/
def smoothSubmoduleEquivH2InterH10 : smoothSubmodule P ≃ₗ[ℝ] H2InterH10 where
  toFun := smoothToH2Fun P
  invFun := h2ToSmoothFun P
  map_add' u v := by
    apply Subtype.ext; apply TauCeti.Wkp.ext 2
    rw [Submodule.coe_add, TauCeti.Wkp.value_add, value_smoothToH2Fun, value_smoothToH2Fun,
      value_smoothToH2Fun, Submodule.coe_add, VSpace.valH_add, map_add]
  map_smul' c u := by
    apply Subtype.ext; apply TauCeti.Wkp.ext 2
    rw [RingHom.id_apply, SetLike.val_smul, TauCeti.Wkp.value_smul, value_smoothToH2Fun,
      value_smoothToH2Fun, SetLike.val_smul, VSpace.valH_smul, map_smul]
  left_inv u := by
    apply Subtype.ext; apply embedH_injective P
    rw [embedH_apply, embedH_apply, valH_h2ToSmoothFun, value_smoothToH2Fun,
      (l2IntervalEquiv P).apply_symm_apply]
  right_inv w := by
    apply Subtype.ext; apply TauCeti.Wkp.ext 2
    rw [value_smoothToH2Fun, valH_h2ToSmoothFun, (l2IntervalEquiv P).symm_apply_apply]

/-- `H2InterH10` is nontrivial. -/
instance instNontrivialH2InterH10 : Nontrivial H2InterH10 :=
  (smoothSubmoduleEquivH2InterH10 CrackPartition.uniformPartition).symm.toEquiv.nontrivial

/-- `L²(0, π)` value compatibility for `smoothSubmoduleEquivH2InterH10 P`. -/
theorem value_smoothSubmoduleEquivH2InterH10 (u : smoothSubmodule P) :
    TauCeti.Wkp.value 2 (smoothSubmoduleEquivH2InterH10 P u).1 =
      (l2IntervalEquiv P).symm u.1.valH :=
  value_smoothToH2Fun P u

/-- First-order `W¹'²(0, π)` compatibility for `smoothSubmoduleEquivH2InterH10 P`. -/
theorem lowerOrder_smoothSubmoduleEquivH2InterH10 (u : smoothSubmodule P) :
    TauCeti.Wkp.lowerOrder 1 (smoothSubmoduleEquivH2InterH10 P u).1 = (embedW1p0 P u.1).1 :=
  lowerOrder_smoothToH2Fun P u

/-- Almost-everywhere compatibility of the weak second derivative under
`smoothSubmoduleEquivH2InterH10 P`. -/
theorem deriv2_smoothSubmoduleEquivH2InterH10_ae (u : smoothSubmodule P) :
    ((l2IntervalEquiv P).symm u.1.deriv2H : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 Real.pi)]
      fun x ↦ SubintervalH2.evalOneCLM
        (TauCeti.Wkp.iteratedGradient 1 (smoothSubmoduleEquivH2InterH10 P u).1 x) :=
  deriv2_smoothToH2Fun_ae P u

@[simp] theorem evalOneCLM_iteratedGradient_smoothSubmoduleEquivH2InterH10
    (u : smoothSubmodule P) :
    SubintervalH2.evalOneCLM.compLpL 2 (volume.restrict (Set.Ioo 0 Real.pi))
      (TauCeti.Wkp.iteratedGradient 1 (smoothSubmoduleEquivH2InterH10 P u).1) =
      (l2IntervalEquiv P).symm u.1.deriv2H := by
  apply Lp.ext
  exact (SubintervalH2.evalOneCLM.coeFn_compLpL (μ := volume.restrict (Set.Ioo 0 Real.pi))
    (p := 2) (TauCeti.Wkp.iteratedGradient 1 (smoothSubmoduleEquivH2InterH10 P u).1)).trans
    (deriv2_smoothSubmoduleEquivH2InterH10_ae P u).symm

/-- `HSpace P` value compatibility for `(smoothSubmoduleEquivH2InterH10 P).symm`. -/
theorem valH_smoothSubmoduleEquivH2InterH10_symm (w : H2InterH10) :
    ((smoothSubmoduleEquivH2InterH10 P).symm w : VSpace P).valH =
      l2IntervalEquiv P (TauCeti.Wkp.value 2 w.1) :=
  valH_h2ToSmoothFun P w

/-- `W₀¹'²(0, π)` embedding compatibility for `(smoothSubmoduleEquivH2InterH10 P).symm`. -/
theorem embedW1p0_smoothSubmoduleEquivH2InterH10_symm (w : H2InterH10) :
    embedW1p0 P ((smoothSubmoduleEquivH2InterH10 P).symm w : VSpace P) =
      ⟨TauCeti.Wkp.firstOrder 1 w.1, firstOrder_mem_w1p0 w⟩ := by
  apply Subtype.ext
  have h := lowerOrder_smoothSubmoduleEquivH2InterH10 P ((smoothSubmoduleEquivH2InterH10 P).symm w)
  rw [(smoothSubmoduleEquivH2InterH10 P).apply_symm_apply, ← TauCeti.Wkp.firstOrder_one] at h
  exact h.symm

/-- `HSpace P` second-derivative compatibility for `(smoothSubmoduleEquivH2InterH10 P).symm`. -/
theorem deriv2H_smoothSubmoduleEquivH2InterH10_symm (w : H2InterH10) :
    ((smoothSubmoduleEquivH2InterH10 P).symm w : VSpace P).deriv2H =
      l2IntervalEquiv P (SubintervalH2.evalOneCLM.compLpL 2 (volume.restrict (Set.Ioo 0 Real.pi))
        (TauCeti.Wkp.iteratedGradient 1 w.1)) := by
  have h := evalOneCLM_iteratedGradient_smoothSubmoduleEquivH2InterH10 P
    ((smoothSubmoduleEquivH2InterH10 P).symm w)
  rw [(smoothSubmoduleEquivH2InterH10 P).apply_symm_apply] at h
  exact (l2IntervalEquiv P).symm.injective
    (by rw [h, (l2IntervalEquiv P).symm_apply_apply])

/-- Pointwise compatibility of `evalVal` on `[0, π]` for
`(smoothSubmoduleEquivH2InterH10 P).symm`. -/
theorem evalVal_smoothSubmoduleEquivH2InterH10_symm (w : H2InterH10) {x : ℝ}
    (hx : x ∈ Set.Icc 0 Real.pi) :
    ((smoothSubmoduleEquivH2InterH10 P).symm w : VSpace P).evalVal x =
      TauCeti.W1p.intervalRepresentativeL Real.pi_pos (TauCeti.Wkp.lowerOrder 1 w.1) ⟨x, hx⟩ := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · rw [VSpace.evalVal_pi]
    exact (intervalTrace_firstOrder_eq_zero w).2.symm
  · obtain ⟨i, hi, -⟩ := P.existsUnique_Ico_subinterval ⟨hx.1, hlt⟩
    change (h2ToSmoothFun P w).1.evalVal x = _
    rw [VSpace.evalVal_def, piecewiseEvalVal_eq_of_mem_Ico P _ hi, VSpace.toPiecewiseH2_def]
    dsimp only [h2ToSmoothFun]
    exact (repValL_h2ToPiecewiseH2 P w.1 i ⟨x, Set.Ico_subset_Icc_self hi⟩).trans rfl

/-- Pointwise compatibility of `evalDeriv1` on `[0, π]` for
`(smoothSubmoduleEquivH2InterH10 P).symm`. -/
theorem evalDeriv1_smoothSubmoduleEquivH2InterH10_symm (w : H2InterH10) {x : ℝ}
    (hx : x ∈ Set.Icc 0 Real.pi) :
    ((smoothSubmoduleEquivH2InterH10 P).symm w : VSpace P).evalDeriv1 x =
      TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos w.1 ⟨x, hx⟩ := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · change (h2ToSmoothFun P w).1.evalDeriv1 Real.pi = _
    rw [VSpace.evalDeriv1_def, piecewiseEvalDeriv1_pi, VSpace.toPiecewiseH2_def]
    dsimp only [h2ToSmoothFun]
    exact (repDeriv1L_h2ToPiecewiseH2 P w.1 (Fin.last m)
      ⟨Real.pi, P.pi_mem_closedSubinterval_last⟩).trans rfl
  · obtain ⟨i, hi, -⟩ := P.existsUnique_Ico_subinterval ⟨hx.1, hlt⟩
    change (h2ToSmoothFun P w).1.evalDeriv1 x = _
    rw [VSpace.evalDeriv1_def, piecewiseEvalDeriv1_eq_of_mem_Ico P _ hi, VSpace.toPiecewiseH2_def]
    dsimp only [h2ToSmoothFun]
    exact (repDeriv1L_h2ToPiecewiseH2 P w.1 i ⟨x, Set.Ico_subset_Icc_self hi⟩).trans rfl

/-- Pointwise compatibility of `evalVal` on `[0, π]` for `smoothSubmoduleEquivH2InterH10 P`. -/
theorem evalVal_eq_intervalRepresentativeL_smoothSubmoduleEquivH2InterH10
    (u : smoothSubmodule P) {x : ℝ} (hx : x ∈ Set.Icc 0 Real.pi) :
    u.1.evalVal x =
      TauCeti.W1p.intervalRepresentativeL Real.pi_pos
        (TauCeti.Wkp.lowerOrder 1 (smoothSubmoduleEquivH2InterH10 P u).1) ⟨x, hx⟩ := by
  have hu : ((smoothSubmoduleEquivH2InterH10 P).symm
      (smoothSubmoduleEquivH2InterH10 P u) : VSpace P) = u.1 :=
    congrArg Subtype.val ((smoothSubmoduleEquivH2InterH10 P).symm_apply_apply u)
  rw [← evalVal_smoothSubmoduleEquivH2InterH10_symm P (smoothSubmoduleEquivH2InterH10 P u) hx, hu]

/-- Pointwise compatibility of `evalDeriv1` on `[0, π]` for `smoothSubmoduleEquivH2InterH10 P`. -/
theorem evalDeriv1_eq_derivIntervalRepresentativeL_smoothSubmoduleEquivH2InterH10
    (u : smoothSubmodule P) {x : ℝ} (hx : x ∈ Set.Icc 0 Real.pi) :
    u.1.evalDeriv1 x =
      TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos
        (smoothSubmoduleEquivH2InterH10 P u).1 ⟨x, hx⟩ := by
  have hu : ((smoothSubmoduleEquivH2InterH10 P).symm
      (smoothSubmoduleEquivH2InterH10 P u) : VSpace P) = u.1 :=
    congrArg Subtype.val ((smoothSubmoduleEquivH2InterH10 P).symm_apply_apply u)
  rw [← evalDeriv1_smoothSubmoduleEquivH2InterH10_symm P
    (smoothSubmoduleEquivH2InterH10 P u) hx, hu]

/-- Subinterval `W²'²` restriction compatibility for `smoothSubmoduleEquivH2InterH10 P`. -/
theorem restrictL_smoothSubmoduleEquivH2InterH10 (u : smoothSubmodule P)
    (i : Fin (m + 1)) :
    TauCeti.Wkp.restrictL (P.subinterval_subset_Ioo i) 2
      (smoothSubmoduleEquivH2InterH10 P u).1 = (u.1.toPiecewiseH2 i).wkp := by
  let w := smoothSubmoduleEquivH2InterH10 P u
  have hw : TauCeti.Wkp.restrictL (P.subinterval_subset_Ioo i) 2 w.1 =
      (((smoothSubmoduleEquivH2InterH10 P).symm w : VSpace P).toPiecewiseH2 i).wkp := rfl
  have hu : ((smoothSubmoduleEquivH2InterH10 P).symm w : VSpace P) = u.1 :=
    congrArg Subtype.val ((smoothSubmoduleEquivH2InterH10 P).symm_apply_apply u)
  exact hw.trans (congrArg (fun v : VSpace P ↦ (v.toPiecewiseH2 i).wkp) hu)

private lemma norm_evalOneCLM_compLpL_eq
    (G : Lp (TauCeti.IteratedGradient ℝ 1) 2 (volume.restrict (Set.Ioo 0 Real.pi))) :
    ‖SubintervalH2.evalOneCLM.compLpL 2 (volume.restrict (Set.Ioo 0 Real.pi)) G‖ = ‖G‖ := by
  have hpt : ∀ L : TauCeti.IteratedGradient ℝ 1, ‖SubintervalH2.evalOneCLM L‖ = ‖L‖ := fun L ↦ by
    refine le_antisymm ((L.le_opNorm (1 : ℝ)).trans_eq (by simp))
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_)
    have hx : L x = x • L 1 := by simpa only [smul_eq_mul, mul_one] using L.map_smul x (1 : ℝ)
    rw [hx, smul_eq_mul, norm_mul, mul_comm]; rfl
  rw [Lp.norm_def, Lp.norm_def]; congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [SubintervalH2.evalOneCLM.coeFn_compLpL
    (μ := volume.restrict (Set.Ioo 0 Real.pi)) (p := 2) G] with x hx
  rw [hx, hpt]

/-- Continuous linear equivalence `smoothSubmodule P ≃L[ℝ] H2InterH10`. -/
def smoothSubmoduleCLE : smoothSubmodule P ≃L[ℝ] H2InterH10 :=
  (smoothSubmoduleEquivH2InterH10 P).toContinuousLinearEquivOfBounds
    (‖embedW1p0 P‖ + 1) 1
    (fun u ↦ by
      rw [← Submodule.norm_coe]
      have hlo : ‖TauCeti.Wkp.lowerOrder 1 (smoothSubmoduleEquivH2InterH10 P u).1‖ ≤
          ‖embedW1p0 P‖ * ‖u‖ := by
        rw [lowerOrder_smoothSubmoduleEquivH2InterH10]
        exact (embedW1p0 P).le_opNorm u.1
      have hig : ‖TauCeti.Wkp.iteratedGradient 1 (smoothSubmoduleEquivH2InterH10 P u).1‖ ≤ ‖u‖ := by
        rw [← norm_evalOneCLM_compLpL_eq
            (TauCeti.Wkp.iteratedGradient 1 (smoothSubmoduleEquivH2InterH10 P u).1),
          evalOneCLM_iteratedGradient_smoothSubmoduleEquivH2InterH10,
          (l2IntervalEquiv P).symm.norm_map]
        exact u.1.norm_deriv2H_le
      calc ‖(smoothSubmoduleEquivH2InterH10 P u).1‖
          ≤ ‖TauCeti.Wkp.lowerOrder 1 (smoothSubmoduleEquivH2InterH10 P u).1‖ +
              ‖TauCeti.Wkp.iteratedGradient 1 (smoothSubmoduleEquivH2InterH10 P u).1‖ :=
            TauCeti.Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 _
        _ ≤ ‖embedW1p0 P‖ * ‖u‖ + ‖u‖ := add_le_add hlo hig
        _ = (‖embedW1p0 P‖ + 1) * ‖u‖ := by ring)
    (fun w ↦ by
      rw [one_mul, ← Submodule.norm_coe,
        norm_eq_deriv2H_of_mem_smoothSubmodule P ((smoothSubmoduleEquivH2InterH10 P).symm w).2,
        deriv2H_smoothSubmoduleEquivH2InterH10_symm, (l2IntervalEquiv P).norm_map,
        norm_evalOneCLM_compLpL_eq (TauCeti.Wkp.iteratedGradient 1 w.1)]
      exact TauCeti.Wkp.norm_iteratedGradient_le 1 w.1)

/-- `smoothSubmoduleCLE P` agrees with `smoothSubmoduleEquivH2InterH10 P`. -/
theorem smoothSubmoduleCLE_apply (u : smoothSubmodule P) :
    smoothSubmoduleCLE P u = smoothSubmoduleEquivH2InterH10 P u := by
  rw [smoothSubmoduleCLE]; rfl

/-- `(smoothSubmoduleCLE P).symm` agrees with `(smoothSubmoduleEquivH2InterH10 P).symm`. -/
theorem smoothSubmoduleCLE_symm_apply (w : H2InterH10) :
    (smoothSubmoduleCLE P).symm w = (smoothSubmoduleEquivH2InterH10 P).symm w := by
  rw [smoothSubmoduleCLE]; rfl

/-- Every `u ∈ smoothSubmodule P` has a continuous first-derivative representative on `[0, π]`. -/
theorem continuousOn_evalDeriv1_of_mem_smoothSubmodule {u : VSpace P}
    (hu : u ∈ smoothSubmodule P) : ContinuousOn u.evalDeriv1 (Set.Icc 0 Real.pi) := by
  let w : H2InterH10 := smoothSubmoduleEquivH2InterH10 P ⟨u, hu⟩
  have hcont : ContinuousOn
      (fun x ↦ TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos w.1
        (projIcc 0 Real.pi Real.pi_pos.le x)) (Set.Icc 0 Real.pi) :=
    ((TauCeti.Wkp.derivIntervalRepresentativeL Real.pi_pos w.1).continuous.comp
      continuous_projIcc).continuousOn
  refine hcont.congr fun x hx ↦ ?_
  dsimp only
  rw [evalDeriv1_eq_derivIntervalRepresentativeL_smoothSubmoduleEquivH2InterH10 P ⟨u, hu⟩ hx,
    projIcc_of_mem Real.pi_pos.le hx]

end SmoothSubspace

section UniformArchSpecialization

/-- For the crack-free uniform partition (`m = 0`), every function in `VSpace` is smooth:
`smoothSubmodule CrackPartition.uniformPartition = ⊤`. -/
@[simp] theorem smoothSubmodule_uniformPartition :
    smoothSubmodule CrackPartition.uniformPartition = ⊤ :=
  Submodule.eq_top_iff'.2 fun _ ↦ (mem_smoothSubmodule_iff _).2 fun j ↦ j.elim0

/-- For the crack-free uniform partition (`m = 0`), the piecewise-linear subspace is trivial:
`piecewiseLinearSubmodule CrackPartition.uniformPartition = ⊥`. -/
@[simp] theorem piecewiseLinearSubmodule_uniformPartition :
    piecewiseLinearSubmodule CrackPartition.uniformPartition = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  rw [Submodule.mem_bot, eq_sum_jumpDeriv1_smul_tent CrackPartition.uniformPartition hu]
  simp

/-- **Uniform arch specialization**: for a uniform arch without cracks (`m = 0`),
`VSpace CrackPartition.uniformPartition` is canonically linearly equivalent to
`H2InterH10 = H₀¹(0, π) ∩ H²(0, π)`. -/
def uniformVSpaceEquiv : VSpace CrackPartition.uniformPartition ≃ₗ[ℝ] H2InterH10 :=
  ((LinearEquiv.ofTop (smoothSubmodule CrackPartition.uniformPartition)
    smoothSubmodule_uniformPartition).symm).trans
    (smoothSubmoduleEquivH2InterH10 CrackPartition.uniformPartition)

theorem uniformVSpaceEquiv_apply (u : VSpace CrackPartition.uniformPartition) :
    uniformVSpaceEquiv u =
      smoothSubmoduleEquivH2InterH10 CrackPartition.uniformPartition
        ⟨u, (mem_smoothSubmodule_iff _).2 fun j ↦ j.elim0⟩ := by
  rw [uniformVSpaceEquiv]; rfl

theorem uniformVSpaceEquiv_symm_apply (w : H2InterH10) :
    uniformVSpaceEquiv.symm w =
      ((smoothSubmoduleEquivH2InterH10 CrackPartition.uniformPartition).symm w :
        VSpace CrackPartition.uniformPartition) := by
  apply uniformVSpaceEquiv.injective
  rw [uniformVSpaceEquiv.apply_symm_apply, uniformVSpaceEquiv_apply]
  exact ((smoothSubmoduleEquivH2InterH10 CrackPartition.uniformPartition).apply_symm_apply w).symm

private def uniformTopCLE :
    VSpace CrackPartition.uniformPartition ≃L[ℝ]
      smoothSubmodule CrackPartition.uniformPartition :=
  ((LinearEquiv.ofTop (smoothSubmodule CrackPartition.uniformPartition)
    smoothSubmodule_uniformPartition).symm).toContinuousLinearEquivOfBounds 1 1
    (fun u ↦ by rw [one_mul]; exact le_rfl)
    (fun v ↦ by rw [one_mul]; exact le_rfl)

/-- Continuous linear equivalence form of `uniformVSpaceEquiv` for a crack-free uniform arch. -/
def uniformVSpaceCLE : VSpace CrackPartition.uniformPartition ≃L[ℝ] H2InterH10 :=
  uniformTopCLE.trans (smoothSubmoduleCLE CrackPartition.uniformPartition)

/-- `uniformVSpaceCLE` agrees with `uniformVSpaceEquiv`. -/
theorem uniformVSpaceCLE_apply (u : VSpace CrackPartition.uniformPartition) :
    uniformVSpaceCLE u = uniformVSpaceEquiv u := by
  rw [uniformVSpaceCLE, uniformVSpaceEquiv_apply]; rfl

/-- `uniformVSpaceCLE.symm` agrees with `uniformVSpaceEquiv.symm`. -/
theorem uniformVSpaceCLE_symm_apply (w : H2InterH10) :
    uniformVSpaceCLE.symm w = uniformVSpaceEquiv.symm w := by
  rw [uniformVSpaceCLE, uniformVSpaceEquiv_symm_apply]; rfl

/-- `L²(0, π)` value compatibility for `uniformVSpaceEquiv`. -/
theorem value_uniformVSpaceEquiv (u : VSpace CrackPartition.uniformPartition) :
    TauCeti.Wkp.value 2 (uniformVSpaceEquiv u).1 =
      (l2IntervalEquiv CrackPartition.uniformPartition).symm u.valH := by
  rw [uniformVSpaceEquiv_apply, value_smoothSubmoduleEquivH2InterH10]

/-- First-order `W¹'²(0, π)` compatibility for `uniformVSpaceEquiv`. -/
theorem lowerOrder_uniformVSpaceEquiv (u : VSpace CrackPartition.uniformPartition) :
    TauCeti.Wkp.lowerOrder 1 (uniformVSpaceEquiv u).1 =
      (embedW1p0 CrackPartition.uniformPartition u).1 := by
  rw [uniformVSpaceEquiv_apply, lowerOrder_smoothSubmoduleEquivH2InterH10]

/-- Almost-everywhere compatibility of `u''` under `uniformVSpaceEquiv`. -/
theorem deriv2_uniformVSpaceEquiv_ae (u : VSpace CrackPartition.uniformPartition) :
    ((l2IntervalEquiv CrackPartition.uniformPartition).symm u.deriv2H : ℝ → ℝ) =ᵐ[
        volume.restrict (Set.Ioo 0 Real.pi)]
      fun x ↦ SubintervalH2.evalOneCLM
        (TauCeti.Wkp.iteratedGradient 1 (uniformVSpaceEquiv u).1 x) := by
  refine (deriv2_smoothSubmoduleEquivH2InterH10_ae CrackPartition.uniformPartition
    ⟨u, (mem_smoothSubmodule_iff _).2 fun j ↦ j.elim0⟩).mono fun x hx ↦ ?_
  dsimp only at hx ⊢
  rwa [uniformVSpaceEquiv_apply]

/-- `HSpace` value compatibility for `uniformVSpaceEquiv.symm`. -/
theorem valH_uniformVSpaceEquiv_symm (w : H2InterH10) :
    (uniformVSpaceEquiv.symm w).valH =
      l2IntervalEquiv CrackPartition.uniformPartition (TauCeti.Wkp.value 2 w.1) := by
  rw [uniformVSpaceEquiv_symm_apply]
  exact valH_smoothSubmoduleEquivH2InterH10_symm CrackPartition.uniformPartition w

/-- **Uniform arch inner product**: when `m = 0`, `⟪u, v⟫_V = ⟪u'', v''⟫_H` for all
`u, v ∈ VSpace CrackPartition.uniformPartition`. -/
theorem uniformPartition_inner_eq (u v : VSpace CrackPartition.uniformPartition) :
    ⟪u, v⟫_ℝ = ⟪u.deriv2H, v.deriv2H⟫_ℝ :=
  inner_eq_deriv2H_of_mem_smoothSubmodule CrackPartition.uniformPartition
    ((mem_smoothSubmodule_iff _).2 fun j ↦ j.elim0) v

/-- **Uniform arch `L²(0, π)` inner product**: when `m = 0`, `⟪u, v⟫_V = ⟪u.deriv2L2, v.deriv2L2⟫`
in `L²(0, π)`. -/
theorem uniformPartition_inner_eq_deriv2L2 (u v : VSpace CrackPartition.uniformPartition) :
    ⟪u, v⟫_ℝ = ⟪u.deriv2L2, v.deriv2L2⟫_ℝ := by
  rw [uniformPartition_inner_eq, VSpace.deriv2L2_def, VSpace.deriv2L2_def,
    (l2IntervalEquiv CrackPartition.uniformPartition).symm.inner_map_map]

/-- When `m = 0`, `‖u‖_V = ‖u''‖_H`. -/
theorem uniformPartition_norm_eq (u : VSpace CrackPartition.uniformPartition) :
    ‖u‖ = ‖u.deriv2H‖ :=
  norm_eq_deriv2H_of_mem_smoothSubmodule CrackPartition.uniformPartition
    ((mem_smoothSubmodule_iff _).2 fun j ↦ j.elim0)

/-- When `m = 0`, `‖u‖_V² = ‖u''‖_H²`. -/
theorem uniformPartition_norm_sq_eq (u : VSpace CrackPartition.uniformPartition) :
    ‖u‖ ^ 2 = ‖u.deriv2H‖ ^ 2 := by
  rw [uniformPartition_norm_eq]

end UniformArchSpecialization

/-! ### Section 3: Unique Orthogonal Shifrin Decomposition `u = u_s + u_l` -/

namespace VSpace

section ShifrinParts

variable {m : ℕ} {P : CrackPartition m}

/-- Piecewise-linear component `u_l = ∑ j, J[u'](xⱼ) • wⱼ` of `u ∈ VSpace P`, absorbing all
interior slope jumps across the crack locations. -/
@[expose] def linearPart (u : VSpace P) : VSpace P :=
  ∑ j : Fin m, u.jumpDeriv1 j • VSpace.tent P j

/-- Smooth component `u_s = u - u_l` of `u ∈ VSpace P`, having zero derivative jump at every
interior crack location. -/
@[expose] def smoothPart (u : VSpace P) : VSpace P :=
  u - u.linearPart

theorem linearPart_def (u : VSpace P) :
    u.linearPart = ∑ j : Fin m, u.jumpDeriv1 j • VSpace.tent P j := rfl

theorem smoothPart_def (u : VSpace P) : u.smoothPart = u - u.linearPart := rfl

@[simp] theorem linearPart_zero : (0 : VSpace P).linearPart = 0 := by simp [linearPart_def]

@[simp] theorem linearPart_add (u v : VSpace P) :
    (u + v).linearPart = u.linearPart + v.linearPart := by
  simp only [linearPart_def, jumpDeriv1_add, add_smul, Finset.sum_add_distrib]

@[simp] theorem linearPart_neg (u : VSpace P) : (-u).linearPart = -u.linearPart := by
  simp only [linearPart_def, jumpDeriv1_neg, neg_smul, Finset.sum_neg_distrib]

@[simp] theorem linearPart_sub (u v : VSpace P) :
    (u - v).linearPart = u.linearPart - v.linearPart := by
  simp only [sub_eq_add_neg, linearPart_add, linearPart_neg]

@[simp] theorem linearPart_smul (c : ℝ) (u : VSpace P) :
    (c • u).linearPart = c • u.linearPart := by
  simp only [linearPart_def, jumpDeriv1_smul, mul_smul, Finset.smul_sum]

@[simp] theorem smoothPart_zero : (0 : VSpace P).smoothPart = 0 := by simp [smoothPart_def]

@[simp] theorem smoothPart_add (u v : VSpace P) :
    (u + v).smoothPart = u.smoothPart + v.smoothPart := by
  rw [smoothPart_def, smoothPart_def, smoothPart_def, linearPart_add]; abel

@[simp] theorem smoothPart_neg (u : VSpace P) : (-u).smoothPart = -u.smoothPart := by
  rw [smoothPart_def, smoothPart_def, linearPart_neg]; abel

@[simp] theorem smoothPart_sub (u v : VSpace P) :
    (u - v).smoothPart = u.smoothPart - v.smoothPart := by
  simp only [sub_eq_add_neg, smoothPart_add, smoothPart_neg]

@[simp] theorem smoothPart_smul (c : ℝ) (u : VSpace P) :
    (c • u).smoothPart = c • u.smoothPart := by
  rw [smoothPart_def, smoothPart_def, linearPart_smul, smul_sub]

@[simp] theorem smoothPart_add_linearPart (u : VSpace P) : u.smoothPart + u.linearPart = u :=
  sub_add_cancel u u.linearPart

@[simp] theorem linearPart_add_smoothPart (u : VSpace P) : u.linearPart + u.smoothPart = u :=
  add_sub_cancel u.linearPart u

@[simp] theorem deriv2H_linearPart (u : VSpace P) : u.linearPart.deriv2H = 0 := by
  simp [linearPart_def]

@[simp] theorem deriv2H_smoothPart (u : VSpace P) : u.smoothPart.deriv2H = u.deriv2H := by
  rw [smoothPart_def, deriv2H_sub, deriv2H_linearPart, sub_zero]

@[simp] theorem jumpDeriv1_linearPart (u : VSpace P) (j : Fin m) :
    u.linearPart.jumpDeriv1 j = u.jumpDeriv1 j := by
  simp [linearPart_def]

@[simp] theorem jumpDeriv1_smoothPart (u : VSpace P) (j : Fin m) :
    u.smoothPart.jumpDeriv1 j = 0 := by
  rw [smoothPart_def, jumpDeriv1_sub, jumpDeriv1_linearPart, sub_self]

/-- The piecewise-linear part `u.linearPart` belongs to `piecewiseLinearSubmodule P`. -/
theorem linearPart_mem (u : VSpace P) : u.linearPart ∈ piecewiseLinearSubmodule P := by
  rw [mem_piecewiseLinearSubmodule_iff, deriv2H_linearPart]

/-- The smooth part `u.smoothPart` belongs to `smoothSubmodule P`. -/
theorem smoothPart_mem (u : VSpace P) : u.smoothPart ∈ smoothSubmodule P :=
  (mem_smoothSubmodule_iff P).2 u.jumpDeriv1_smoothPart

/-- Pointwise evaluation of `u.linearPart` on `[0, π]` in terms of `tentFun P`. -/
theorem evalVal_linearPart (u : VSpace P) {x : ℝ} (hx : x ∈ Set.Icc 0 Real.pi) :
    u.linearPart.evalVal x = ∑ j : Fin m, u.jumpDeriv1 j * tentFun P j x := by
  simpa only [jumpDeriv1_linearPart] using
    evalVal_eq_sum_jumpDeriv1_mul_tentFun P u.linearPart_mem hx

/-- Canonical `H2InterH10` lift of the smooth component `u.smoothPart` of `u ∈ VSpace P`. -/
def smoothPartH2 (u : VSpace P) : H2InterH10 :=
  smoothSubmoduleEquivH2InterH10 P ⟨u.smoothPart, u.smoothPart_mem⟩

theorem smoothPartH2_def (u : VSpace P) :
    u.smoothPartH2 = smoothSubmoduleEquivH2InterH10 P ⟨u.smoothPart, u.smoothPart_mem⟩ := by
  dsimp [smoothPartH2]

/-- Applying `(smoothSubmoduleEquivH2InterH10 P).symm` to `u.smoothPartH2` recovers
`u.smoothPart`. -/
theorem symm_smoothPartH2 (u : VSpace P) :
    ((smoothSubmoduleEquivH2InterH10 P).symm u.smoothPartH2 : VSpace P) = u.smoothPart := by
  rw [smoothPartH2_def]
  exact congrArg Subtype.val ((smoothSubmoduleEquivH2InterH10 P).symm_apply_apply _)

/-- Restricting `u.smoothPartH2` to the `i`-th subinterval recovers
`(u.smoothPart.toPiecewiseH2 i).wkp`. -/
theorem restrictL_smoothPartH2 (u : VSpace P) (i : Fin (m + 1)) :
    TauCeti.Wkp.restrictL (P.subinterval_subset_Ioo i) 2 u.smoothPartH2.1 =
      (u.smoothPart.toPiecewiseH2 i).wkp := by
  rw [smoothPartH2_def]
  exact restrictL_smoothSubmoduleEquivH2InterH10 P ⟨u.smoothPart, u.smoothPart_mem⟩ i

@[simp] theorem linearPart_eq_self_iff {u : VSpace P} :
    u.linearPart = u ↔ u ∈ piecewiseLinearSubmodule P :=
  ⟨fun h ↦ h ▸ u.linearPart_mem, fun hu ↦ (eq_sum_jumpDeriv1_smul_tent P hu).symm⟩

@[simp] theorem smoothPart_eq_self_iff {u : VSpace P} :
    u.smoothPart = u ↔ u ∈ smoothSubmodule P := by
  rw [smoothPart_def, sub_eq_self, mem_smoothSubmodule_iff]
  refine ⟨fun h j ↦ by simpa using congrArg (fun v : VSpace P ↦ v.jumpDeriv1 j) h, fun h ↦ ?_⟩
  simp [linearPart_def, h]

@[simp] theorem linearPart_linearPart (u : VSpace P) : u.linearPart.linearPart = u.linearPart :=
  linearPart_eq_self_iff.2 u.linearPart_mem

@[simp] theorem smoothPart_smoothPart (u : VSpace P) : u.smoothPart.smoothPart = u.smoothPart :=
  smoothPart_eq_self_iff.2 u.smoothPart_mem

@[simp] theorem smoothPart_linearPart (u : VSpace P) : u.linearPart.smoothPart = 0 := by
  rw [smoothPart_def, linearPart_linearPart, sub_self]

@[simp] theorem linearPart_smoothPart (u : VSpace P) : u.smoothPart.linearPart = 0 := by
  simp [linearPart_def]

/-- Norm of the smooth component: `‖u.smoothPart‖_V = ‖u''‖_H`. -/
@[simp] theorem norm_smoothPart (u : VSpace P) : ‖u.smoothPart‖ = ‖u.deriv2H‖ := by
  rw [norm_eq_deriv2H_of_mem_smoothSubmodule P u.smoothPart_mem, deriv2H_smoothPart]

/-- Squared norm of the piecewise-linear component:
`‖u.linearPart‖_V² = ∑ j, (u.jumpDeriv1 j)²`. -/
theorem norm_sq_linearPart (u : VSpace P) :
    ‖u.linearPart‖ ^ 2 = ∑ j : Fin m, (u.jumpDeriv1 j) ^ 2 := by
  have hnorm := VSpace.norm_sq_eq u.linearPart
  change ‖u.linearPart‖ ^ 2 =
      ‖u.linearPart.deriv2H‖ ^ 2 + ∑ j : Fin m, (u.linearPart.jumpDeriv1 j) ^ 2 at hnorm
  simpa only [deriv2H_linearPart, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add, jumpDeriv1_linearPart] using hnorm

/-- Orthogonality of `u.smoothPart` and `u.linearPart` in `VSpace P`. -/
@[simp] theorem inner_smoothPart_linearPart (u : VSpace P) :
    ⟪u.smoothPart, u.linearPart⟫_ℝ = 0 := by
  rw [inner_eq_deriv2H_of_mem_smoothSubmodule P u.smoothPart_mem, deriv2H_linearPart,
    inner_zero_right]

@[simp] theorem inner_linearPart_smoothPart (u : VSpace P) :
    ⟪u.linearPart, u.smoothPart⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_smoothPart_linearPart]

/-- Pythagorean norm decomposition `‖u‖_V² = ‖u.smoothPart‖_V² + ‖u.linearPart‖_V²`. -/
theorem norm_sq_eq_smoothPart_add_linearPart (u : VSpace P) :
    ‖u‖ ^ 2 = ‖u.smoothPart‖ ^ 2 + ‖u.linearPart‖ ^ 2 := by
  conv_lhs => rw [← u.smoothPart_add_linearPart]
  rw [norm_add_sq_real, inner_smoothPart_linearPart, mul_zero, add_zero]

/-- Contractive norm bound `‖u.smoothPart‖ ≤ ‖u‖`. -/
theorem norm_smoothPart_le (u : VSpace P) : ‖u.smoothPart‖ ≤ ‖u‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    have h := u.norm_sq_eq_smoothPart_add_linearPart
    linarith [sq_nonneg ‖u.linearPart‖]

/-- Contractive norm bound `‖u.linearPart‖ ≤ ‖u‖`. -/
theorem norm_linearPart_le (u : VSpace P) : ‖u.linearPart‖ ≤ ‖u‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <| by
    have h := u.norm_sq_eq_smoothPart_add_linearPart
    linarith [sq_nonneg ‖u.smoothPart‖]

/-- Continuous linear orthogonal projection `u ↦ u.linearPart` onto `piecewiseLinearSubmodule P`. -/
def linearPartCLM (P : CrackPartition m) : VSpace P →L[ℝ] VSpace P :=
  LinearMap.mkContinuous
    { toFun := linearPart
      map_add' := linearPart_add
      map_smul' := linearPart_smul }
    1 fun u ↦ by
      change ‖u.linearPart‖ ≤ 1 * ‖u‖
      rw [one_mul]; exact u.norm_linearPart_le

@[simp] theorem linearPartCLM_apply (u : VSpace P) : linearPartCLM P u = u.linearPart := by
  dsimp [linearPartCLM]

/-- Continuous linear orthogonal projection `u ↦ u.smoothPart` onto `smoothSubmodule P`. -/
def smoothPartCLM (P : CrackPartition m) : VSpace P →L[ℝ] VSpace P :=
  LinearMap.mkContinuous
    { toFun := smoothPart
      map_add' := smoothPart_add
      map_smul' := smoothPart_smul }
    1 fun u ↦ by
      change ‖u.smoothPart‖ ≤ 1 * ‖u‖
      rw [one_mul]; exact u.norm_smoothPart_le

@[simp] theorem smoothPartCLM_apply (u : VSpace P) : smoothPartCLM P u = u.smoothPart := by
  dsimp [smoothPartCLM]

/-- **Explicit double-integral formula for `u.smoothPart` on `[0, π]`**:
putting `v(x) = ∫₀ˣ (∫₀^ξ u''(τ) dτ) dξ`, the smooth component satisfies
`u_s(x) = v(x) - v(π) * x / π` for every `x ∈ [0, π]`. -/
theorem evalVal_smoothPart_eq_double_integral (u : VSpace P) {x : ℝ}
    (hx : x ∈ Set.Icc 0 Real.pi) :
    u.smoothPart.evalVal x =
      (∫ ξ in (0 : ℝ)..x, ∫ τ in (0 : ℝ)..ξ, (u.deriv2L2 : ℝ → ℝ) τ) -
        (∫ ξ in (0 : ℝ)..Real.pi, ∫ τ in (0 : ℝ)..ξ, (u.deriv2L2 : ℝ → ℝ) τ) * x / Real.pi := by
  let prim1 : ℝ → ℝ := fun ξ ↦ ∫ τ in (0 : ℝ)..ξ, (u.deriv2L2 : ℝ → ℝ) τ
  have hd1_eq : ∀ ξ ∈ Set.Icc 0 Real.pi,
      u.smoothPart.evalDeriv1 ξ = u.smoothPart.evalDeriv1 0 + prim1 ξ := fun ξ hξ ↦ by
    have hftc := u.smoothPart.integral_deriv2_eq_evalDeriv1_sub_sum_jump le_rfl hξ.1 hξ.2
    have hsum : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ 0 < P.crackPoint j ∧ P.crackPoint j ≤ ξ),
        u.smoothPart.jumpDeriv1 j = 0 := by simp
    rw [hsum, sub_zero, deriv2H_smoothPart, ← deriv2L2_def] at hftc
    dsimp only [prim1]; linarith
  have hprim1_cont : ContinuousOn prim1 (Set.Icc 0 Real.pi) := by
    have hc : ContinuousOn (fun _ : ℝ ↦ u.smoothPart.evalDeriv1 0) (Set.Icc 0 Real.pi) :=
      continuousOn_const
    refine ((continuousOn_evalDeriv1_of_mem_smoothSubmodule P u.smoothPart_mem).sub hc).congr
      fun ξ hξ ↦ ?_
    dsimp only [Pi.sub_apply]; linarith [hd1_eq ξ hξ]
  have heval_eq : ∀ y ∈ Set.Icc 0 Real.pi,
      u.smoothPart.evalVal y = u.smoothPart.evalDeriv1 0 * y + ∫ ξ in (0 : ℝ)..y, prim1 ξ := by
    intro y hy
    have hftc := u.smoothPart.integral_deriv1_eq_evalVal_sub le_rfl hy.1 hy.2
    rw [evalVal_zero_point, sub_zero] at hftc
    have hae : ∀ᵐ ξ ∂volume, ξ ∈ Ι (0 : ℝ) y →
        ((l2IntervalEquiv P).symm u.smoothPart.deriv1H : ℝ → ℝ) ξ =
          u.smoothPart.evalDeriv1 0 + prim1 ξ := by
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 u.smoothPart.deriv1L2_ae_eq_evalDeriv1,
        volume.ae_ne y] with ξ h1 hne hξu
      rw [Set.uIoc_of_le hy.1] at hξu
      have hξ_Ioo : ξ ∈ Set.Ioo 0 Real.pi :=
        ⟨hξu.1, (lt_of_le_of_ne hξu.2 hne).trans_le hy.2⟩
      rw [← deriv1L2_def]
      exact (h1 hξ_Ioo).trans (hd1_eq ξ (Set.Ioo_subset_Icc_self hξ_Ioo))
    have hprim1_sub : ContinuousOn prim1 (Set.uIcc 0 y) :=
      hprim1_cont.mono (by rw [Set.uIcc_of_le hy.1]; exact Set.Icc_subset_Icc_right hy.2)
    rw [intervalIntegral.integral_congr_ae hae,
      intervalIntegral.integral_add intervalIntegrable_const hprim1_sub.intervalIntegrable,
      intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hftc
    linarith
  have hpi_eq := heval_eq Real.pi (Set.right_mem_Icc.2 Real.pi_pos.le)
  rw [evalVal_pi] at hpi_eq
  have hc0 : u.smoothPart.evalDeriv1 0 = -(∫ ξ in (0 : ℝ)..Real.pi, prim1 ξ) / Real.pi := by
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp; linarith
  rw [heval_eq x hx, hc0]
  dsimp only [prim1]; ring

end ShifrinParts

end VSpace

section DecompositionTheorems

variable {m : ℕ} (P : CrackPartition m)

/-- Every element of `smoothSubmodule P` is orthogonal to every element of
`piecewiseLinearSubmodule P` in `VSpace P`. -/
theorem inner_eq_zero_of_mem_smoothSubmodule_of_mem_piecewiseLinearSubmodule
    {u v : VSpace P} (hu : u ∈ smoothSubmodule P) (hv : v ∈ piecewiseLinearSubmodule P) :
    ⟪u, v⟫_ℝ = 0 := by
  rw [inner_eq_deriv2H_of_mem_smoothSubmodule P hu, (mem_piecewiseLinearSubmodule_iff P).1 hv,
    inner_zero_right]

/-- `smoothSubmodule P` and `piecewiseLinearSubmodule P` are complementary submodules of
`VSpace P`. -/
theorem isCompl_smoothSubmodule_piecewiseLinearSubmodule :
    IsCompl (smoothSubmodule P) (piecewiseLinearSubmodule P) where
  disjoint := Submodule.disjoint_def.2 fun u hus hul ↦
    VSpace.eq_zero_of_deriv2H_eq_zero_of_jumpDeriv1_eq_zero u
      ((mem_piecewiseLinearSubmodule_iff P).1 hul) ((mem_smoothSubmodule_iff P).1 hus)
  codisjoint := codisjoint_iff.2 <| eq_top_iff.2 fun u _ ↦ by
    rw [← u.smoothPart_add_linearPart]
    exact Submodule.add_mem_sup u.smoothPart_mem u.linearPart_mem

/-- The orthogonal complement of `smoothSubmodule P` in `VSpace P` is
`piecewiseLinearSubmodule P`. -/
theorem orthogonal_smoothSubmodule :
    (smoothSubmodule P)ᗮ = piecewiseLinearSubmodule P := by
  ext v
  rw [Submodule.mem_orthogonal, mem_piecewiseLinearSubmodule_iff]
  refine ⟨fun hv ↦ ?_, fun hv u hu ↦
    inner_eq_zero_of_mem_smoothSubmodule_of_mem_piecewiseLinearSubmodule P hu
      ((mem_piecewiseLinearSubmodule_iff P).2 hv)⟩
  have h0 := hv v.smoothPart v.smoothPart_mem
  rw [inner_eq_deriv2H_of_mem_smoothSubmodule P v.smoothPart_mem, VSpace.deriv2H_smoothPart,
    inner_self_eq_zero] at h0
  exact h0

/-- The orthogonal complement of `piecewiseLinearSubmodule P` in `VSpace P` is
`smoothSubmodule P`. -/
theorem orthogonal_piecewiseLinearSubmodule :
    (piecewiseLinearSubmodule P)ᗮ = smoothSubmodule P := by
  ext u
  rw [Submodule.mem_orthogonal, mem_smoothSubmodule_iff]
  refine ⟨fun hu j ↦ ?_, fun hu v hv ↦ ?_⟩
  · have h0 := hu (VSpace.tent P j) (tent_mem_piecewiseLinearSubmodule P j)
    rw [VSpace.inner_def, ← VSpace.deriv2H_def, ← VSpace.deriv2H_def] at h0
    simp_rw [← VSpace.jumpDeriv1_def] at h0
    simpa only [VSpace.deriv2H_tent, inner_zero_left, zero_add, VSpace.jumpDeriv1_tent, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using h0
  · rw [real_inner_comm]
    exact inner_eq_zero_of_mem_smoothSubmodule_of_mem_piecewiseLinearSubmodule P
      ((mem_smoothSubmodule_iff P).2 hu) hv

/-- Uniqueness of the smooth/piecewise-linear decomposition: if `u_s ∈ smoothSubmodule P`,
`u_l ∈ piecewiseLinearSubmodule P`, and `u = u_s + u_l`, then `u_s = u.smoothPart` and
`u_l = u.linearPart`. -/
theorem smoothPart_and_linearPart_eq_of_add_eq {u u_s u_l : VSpace P}
    (hs : u_s ∈ smoothSubmodule P) (hl : u_l ∈ piecewiseLinearSubmodule P)
    (hsum : u = u_s + u_l) : u_s = u.smoothPart ∧ u_l = u.linearPart := by
  have hlin : u_l = u.linearPart := by
    rw [eq_sum_jumpDeriv1_smul_tent P hl, VSpace.linearPart_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsum, VSpace.jumpDeriv1_add, (mem_smoothSubmodule_iff P).1 hs j, zero_add]
  refine ⟨?_, hlin⟩
  calc u_s = (u_s + u_l) - u_l := (add_sub_cancel_right u_s u_l).symm
    _ = u - u.linearPart := by rw [← hsum, ← hlin]
    _ = u.smoothPart := u.smoothPart_def.symm

/-- **Unique Shifrin decomposition in submodule form**: every `u ∈ VSpace P` decomposes uniquely as
`u = u_s + u_l` with `u_s ∈ smoothSubmodule P` and `u_l ∈ piecewiseLinearSubmodule P`. -/
theorem existsUnique_smooth_add_piecewiseLinear :
    ∀ u : VSpace P, ∃! p : VSpace P × VSpace P,
      p.1 ∈ smoothSubmodule P ∧ p.2 ∈ piecewiseLinearSubmodule P ∧ u = p.1 + p.2 := fun u ↦ by
  refine ⟨(u.smoothPart, u.linearPart),
    ⟨u.smoothPart_mem, u.linearPart_mem, u.smoothPart_add_linearPart.symm⟩, ?_⟩
  rintro ⟨u_s, u_l⟩ ⟨hs, hl, hsum⟩
  obtain ⟨rfl, rfl⟩ := smoothPart_and_linearPart_eq_of_add_eq P hs hl hsum
  rfl

/-- **Unique Shifrin decomposition in genuine `H₀¹(0, π) ∩ H²(0, π)` form**: every `u ∈ VSpace P`
decomposes uniquely as `u = u_s + u_l` with `u_s ∈ H₀¹(0, π) ∩ H²(0, π)` (embedded via
`(smoothSubmoduleEquivH2InterH10 P).symm`) and `u_l ∈ piecewiseLinearSubmodule P`. -/
theorem existsUnique_h2InterH10_add_piecewiseLinear :
    ∀ u : VSpace P, ∃! p : H2InterH10 × piecewiseLinearSubmodule P,
      u = ((smoothSubmoduleEquivH2InterH10 P).symm p.1 : VSpace P) + (p.2 : VSpace P) := fun u ↦ by
  refine ⟨(u.smoothPartH2, ⟨u.linearPart, u.linearPart_mem⟩), ?_, ?_⟩
  · dsimp only
    rw [VSpace.symm_smoothPartH2]
    exact u.smoothPart_add_linearPart.symm
  · rintro ⟨w, v⟩ hsum
    have hex := smoothPart_and_linearPart_eq_of_add_eq P
      ((smoothSubmoduleEquivH2InterH10 P).symm w).2 v.2 hsum
    refine Prod.ext ?_ (Subtype.ext hex.2)
    have hsub : (smoothSubmoduleEquivH2InterH10 P).symm w = ⟨u.smoothPart, u.smoothPart_mem⟩ :=
      Subtype.ext hex.1
    simpa only [VSpace.smoothPartH2_def, LinearEquiv.apply_symm_apply] using
      congrArg (smoothSubmoduleEquivH2InterH10 P) hsub

end DecompositionTheorems

end Papers.arxiv_2110_06406

end
