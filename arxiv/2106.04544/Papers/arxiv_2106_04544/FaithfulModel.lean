module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Barrett, Isaac Goldbring,
   "Everettian mechanics with hyperfinitely many worlds", arXiv:2106.04544 (v1),
   https://arxiv.org/abs/2106.04544. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04544.UnitaryEvolution

/-!
# Faithful Hyperfinite Models of Quantum Mechanics

Formalizes agreement of the nonstandard hull unitary group `e^{-it °B}` with the standard
Schrödinger unitary evolution `U_t = e^{-it H}` for hull extensions (`main.tex:386-399`),
infinitesimal closeness `V_t φ ≈ U_t φ`, the definition of a **faithful model**
(`main.tex:396-402`), and the two main faithfulness theorems (`main.tex:414-416` and
`main.tex:430-432`).
-/

@[expose] public section

open Filter Set Submodule TopologicalSpace MeasureTheory TauCeti
open scoped Topology ENNReal InnerProductSpace LinearPMap

namespace Papers.arxiv_2106_04544

universe u v

section FaithfulModel

variable {I : Type u} {U : Ultrafilter I}
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma norm_stageUnitaryExp_resolventSq_bound' {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {T : V →ₗ[ℂ] V} (hfd : FiniteDimensional ℂ V)
    (hsym : T.IsSymmetric) (h : ℝ) (w : V) :
    let z := (stageResolventNegI T ^ 2) w
    ‖stageUnitaryExp (-h) T z - z -
        (Complex.I * (h : ℂ)) • ((-Complex.I) • z - stageResolventNegI T w)‖ ≤
      h ^ 2 * ‖w‖ := by
  intro z
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
  dsimp only [z]
  rw [pow_two (stageResolventNegI T), mul_apply_eq_comp,
    stageUnitaryExp_apply_eigenvector hfd hsym]
  set b := hsym.eigenvectorBasis rfl
  set ev := hsym.eigenvalues rfl
  have hz_coord : ∀ k : Fin (Module.finrank ℂ V),
      b.repr (stageResolventNegI T (stageResolventNegI T w)) k =
        ((-Complex.I - (ev k : ℂ))⁻¹) ^ 2 * b.repr w k := by
    intro k
    rw [stageResolventNegI_apply_eigenvector' hfd hsym, map_sum]
    have hofLp : (∑ x : Fin (Module.finrank ℂ V),
        b.repr (((-Complex.I - (ev x : ℂ))⁻¹ *
          b.repr (stageResolventNegI T w) x) • b x)).ofLp k =
        ∑ x : Fin (Module.finrank ℂ V),
          (b.repr (((-Complex.I - (ev x : ℂ))⁻¹ *
            b.repr (stageResolventNegI T w) x) • b x)).ofLp k := by
      induction (Finset.univ : Finset (Fin (Module.finrank ℂ V))) using
        Finset.cons_induction with
      | empty => simp only [Finset.sum_empty, PiLp.zero_apply]
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]
    rw [hofLp]
    have hc : (∑ j : Fin (Module.finrank ℂ V),
        b.repr (((-Complex.I - (ev j : ℂ))⁻¹ *
          b.repr (stageResolventNegI T w) j) • b j) k) =
        (-Complex.I - (ev k : ℂ))⁻¹ * b.repr (stageResolventNegI T w) k := by
      rw [Finset.sum_eq_single k]
      · simp [map_smul, PiLp.smul_apply, smul_eq_mul, b.repr_apply_apply]
      · intro j _ hjk
        simp [map_smul, PiLp.smul_apply, smul_eq_mul, b.repr_apply_apply, Ne.symm hjk]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ k))
    rw [hc, stageResolventNegI_apply_eigenvector' hfd hsym, map_sum]
    have hofLp₂ : (∑ x : Fin (Module.finrank ℂ V),
        b.repr (((-Complex.I - (ev x : ℂ))⁻¹ * b.repr w x) • b x)).ofLp k =
        ∑ x : Fin (Module.finrank ℂ V),
          (b.repr (((-Complex.I - (ev x : ℂ))⁻¹ * b.repr w x) • b x)).ofLp k := by
      induction (Finset.univ : Finset (Fin (Module.finrank ℂ V))) using
        Finset.cons_induction with
      | empty => simp only [Finset.sum_empty, PiLp.zero_apply]
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]
    rw [hofLp₂]
    have hc₂ : (∑ j : Fin (Module.finrank ℂ V),
        b.repr (((-Complex.I - (ev j : ℂ))⁻¹ * b.repr w j) • b j) k) =
        (-Complex.I - (ev k : ℂ))⁻¹ * b.repr w k := by
      rw [Finset.sum_eq_single k]
      · simp [map_smul, PiLp.smul_apply, smul_eq_mul, b.repr_apply_apply]
      · intro j _ hjk
        simp [map_smul, PiLp.smul_apply, smul_eq_mul, b.repr_apply_apply, Ne.symm hjk]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ k))
    rw [hc₂, ← mul_assoc, sq]
  have hz_sum : stageResolventNegI T (stageResolventNegI T w) =
      ∑ k : Fin (Module.finrank ℂ V),
        (((-Complex.I - (ev k : ℂ))⁻¹) ^ 2 * b.repr w k) • b k := by
    conv_lhs => rw [← b.sum_repr (stageResolventNegI T (stageResolventNegI T w))]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [hz_coord]
  have hvec_eq :
      (∑ k : Fin (Module.finrank ℂ V),
        (Complex.exp (-Complex.I * ((-h : ℝ) : ℂ) * (ev k : ℂ)) *
          b.repr (stageResolventNegI T (stageResolventNegI T w)) k) • b k) -
      stageResolventNegI T (stageResolventNegI T w) -
      (Complex.I * (h : ℂ)) •
        ((-Complex.I) • stageResolventNegI T (stageResolventNegI T w) -
          stageResolventNegI T w) =
      ∑ k : Fin (Module.finrank ℂ V),
        ((Complex.exp (Complex.I * ((h * ev k : ℝ) : ℂ)) - 1 -
          Complex.I * ((h * ev k : ℝ) : ℂ)) *
          (((-Complex.I - (ev k : ℂ))⁻¹) ^ 2 * b.repr w k)) • b k := by
    have h1 : (∑ k : Fin (Module.finrank ℂ V),
        (Complex.exp (-Complex.I * ((-h : ℝ) : ℂ) * (ev k : ℂ)) *
          b.repr (stageResolventNegI T (stageResolventNegI T w)) k) • b k) =
        ∑ k : Fin (Module.finrank ℂ V),
          (Complex.exp (Complex.I * ((h * ev k : ℝ) : ℂ)) *
            (((-Complex.I - (ev k : ℂ))⁻¹) ^ 2 * b.repr w k)) • b k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hz_coord]
      congr 3
      push_cast
      ring
    have hresw : stageResolventNegI T w =
        ∑ j : Fin (Module.finrank ℂ V),
          ((-Complex.I - (ev j : ℂ))⁻¹ * b.repr w j) • b j :=
      stageResolventNegI_apply_eigenvector' hfd hsym w
    rw [h1, hz_sum, hresw]
    simp only [Finset.smul_sum, ← Finset.sum_sub_distrib, smul_smul, ← sub_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    have hne : -Complex.I - (ev k : ℂ) ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp at him
    have halg : (-Complex.I) * ((-Complex.I - (ev k : ℂ))⁻¹) ^ 2 - (-Complex.I - (ev k : ℂ))⁻¹ =
        (ev k : ℂ) * ((-Complex.I - (ev k : ℂ))⁻¹) ^ 2 := by
      field_simp [hne]
      ring
    calc
      Complex.exp (Complex.I * ((h * ev k : ℝ) : ℂ)) *
            (((-Complex.I - (ev k : ℂ))⁻¹) ^ 2 * b.repr w k) -
          ((-Complex.I - (ev k : ℂ))⁻¹) ^ 2 * b.repr w k -
          Complex.I * (h : ℂ) *
            ((-Complex.I) * (((-Complex.I - (ev k : ℂ))⁻¹) ^ 2 * b.repr w k) -
              (-Complex.I - (ev k : ℂ))⁻¹ * b.repr w k)
        = (Complex.exp (Complex.I * ((h * ev k : ℝ) : ℂ)) - 1) *
            (((-Complex.I - (ev k : ℂ))⁻¹) ^ 2 * b.repr w k) -
          Complex.I * (h : ℂ) *
            (((-Complex.I) * ((-Complex.I - (ev k : ℂ))⁻¹) ^ 2 - (-Complex.I - (ev k : ℂ))⁻¹) *
              b.repr w k) := by ring
      _ = (Complex.exp (Complex.I * ((h * ev k : ℝ) : ℂ)) - 1) *
            (((-Complex.I - (ev k : ℂ))⁻¹) ^ 2 * b.repr w k) -
          Complex.I * (h : ℂ) *
            ((ev k : ℂ) * ((-Complex.I - (ev k : ℂ))⁻¹) ^ 2 * b.repr w k) := by rw [halg]
      _ = (Complex.exp (Complex.I * ((h * ev k : ℝ) : ℂ)) - 1 -
            Complex.I * ((h * ev k : ℝ) : ℂ)) *
            (((-Complex.I - (ev k : ℂ))⁻¹) ^ 2 * b.repr w k) := by
          push_cast
          ring
  rw [hvec_eq, orthonormalBasis_norm_sum_sq, mul_pow]
  have hw_sq : ∑ k : Fin (Module.finrank ℂ V), ‖b.repr w k‖ ^ 2 = ‖w‖ ^ 2 := by
    have hsum := orthonormalBasis_norm_sum_sq b (fun k ↦ b.repr w k)
    rw [b.sum_repr w] at hsum
    exact hsum.symm
  rw [← hw_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [norm_mul, norm_mul, mul_pow, mul_pow, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hres_sq : ‖((-Complex.I - (ev k : ℂ))⁻¹) ^ 2‖ ^ 2 = ((1 + ev k ^ 2) ^ 2)⁻¹ := by
    rw [norm_pow, _root_.norm_inv, inv_pow, Complex.sq_norm, Complex.normSq_apply]
    simp
    ring_nf
  rw [hres_sq]
  calc
    ‖Complex.exp (Complex.I * ((h * ev k : ℝ) : ℂ)) - 1 -
          Complex.I * ((h * ev k : ℝ) : ℂ)‖ ^ 2 *
        ((1 + ev k ^ 2) ^ 2)⁻¹
      ≤ ((h * ev k) ^ 2) ^ 2 * ((1 + ev k ^ 2) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (norm_exp_I_sub_one_sub_I_mul_le _) 2) (by positivity)
    _ = (h ^ 2) ^ 2 * ((ev k ^ 2) ^ 2 * ((1 + ev k ^ 2) ^ 2)⁻¹) := by ring
    _ ≤ (h ^ 2) ^ 2 * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [mul_inv_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg (ev k)]
    _ = (h ^ 2) ^ 2 := mul_one _

private lemma norm_hullUnitary_resolventSq_bound {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) (h : ℝ) (w : NonstandardHull H_hyp) :
    let z := (B.hullResolventNegI ^ 2) w
    ‖B.hullUnitary (-h) z - z -
        (Complex.I * (h : ℂ)) • ((-Complex.I) • z - B.hullResolventNegI w)‖ ≤
      h ^ 2 * ‖w‖ := by
  intro z
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (monSubmodule H_hyp) w
  let rx : finSubmodule H_hyp := stageResolventFin B x
  let r2x : finSubmodule H_hyp := stageResolventFin B rx
  have hz_eq : z = toHull H_hyp r2x := by
    change B.hullResolventNegI (B.hullResolventNegI (toHull H_hyp x)) = toHull H_hyp r2x
    rw [B.hullResolventNegI_toHull, B.hullResolventNegI_toHull]
  have hres₁ : ∀ᶠ i in U.toFilter,
      ∃ hxi : finRep x i ∈ H_hyp.stage i,
        finRep rx i = (stageResolventNegI (B.op i) ⟨finRep x i, hxi⟩ : H) := by
    have hr1 : ∀ᶠ i in U.toFilter, finRep rx i = stageResolventFun B x i :=
      Germ.coe_eq.mp (finRep_coe rx)
    filter_upwards [finRep_mem x, hr1] with i hxi h1
    refine ⟨hxi, ?_⟩
    rw [stageResolventFun_def] at h1
    dsimp only at h1
    split_ifs at h1
    exact h1
  have hres₂ : ∀ᶠ i in U.toFilter,
      ∃ hxi : finRep x i ∈ H_hyp.stage i,
        finRep r2x i = ((stageResolventNegI (B.op i) ^ 2) ⟨finRep x i, hxi⟩ : H) := by
    have hr2 : ∀ᶠ i in U.toFilter, finRep r2x i = stageResolventFun B rx i :=
      Germ.coe_eq.mp (finRep_coe r2x)
    filter_upwards [hres₁, finRep_mem rx, hr2] with i ⟨hxi, h1⟩ hrxi h2
    refine ⟨hxi, ?_⟩
    rw [stageResolventFun_def] at h2
    dsimp only at h2
    split_ifs at h2
    rw [h2, pow_two, mul_apply_eq_comp]
    congr 2
    exact Subtype.ext h1
  let lhs : finSubmodule H_hyp :=
    B.internalUnitaryFin (-h) r2x - r2x -
      (Complex.I * (h : ℂ)) • ((-Complex.I) • r2x - rx)
  have hlhs_hull : toHull H_hyp lhs =
      B.hullUnitary (-h) z - z -
        (Complex.I * (h : ℂ)) • ((-Complex.I) • z - B.hullResolventNegI (toHull H_hyp x)) := by
    rw [hz_eq, B.hullResolventNegI_toHull]
    dsimp only [lhs, rx]
    simp only [map_sub, map_smul, B.hullUnitary_toHull]
  change ‖B.hullUnitary (-h) z - z -
      (Complex.I * (h : ℂ)) • ((-Complex.I) • z - B.hullResolventNegI (toHull H_hyp x))‖ ≤
    h ^ 2 * ‖toHull H_hyp x‖
  rw [← hlhs_hull]
  have hlhs_rep : ∀ᶠ i in U.toFilter,
      ∃ hxi : finRep x i ∈ H_hyp.stage i,
        finRep lhs i =
          ((stageUnitaryExp (-h) (B.op i)
              ((stageResolventNegI (B.op i) ^ 2) ⟨finRep x i, hxi⟩) -
            (stageResolventNegI (B.op i) ^ 2) ⟨finRep x i, hxi⟩ -
            (Complex.I * (h : ℂ)) •
              ((-Complex.I) • (stageResolventNegI (B.op i) ^ 2) ⟨finRep x i, hxi⟩ -
                stageResolventNegI (B.op i) ⟨finRep x i, hxi⟩)) : H) := by
    have hdiff_rep : ∀ᶠ i in U.toFilter,
        finRep lhs i = finRep (B.internalUnitaryFin (-h) r2x) i - finRep r2x i -
          (Complex.I * (h : ℂ)) • ((-Complex.I) • finRep r2x i - finRep rx i) := by
      refine Germ.coe_eq.mp ?_
      rw [finRep_coe lhs]
      dsimp only [lhs]
      change (B.internalUnitaryFin (-h) r2x).1 - r2x.1 -
        (Complex.I * (h : ℂ)) • ((-Complex.I) • r2x.1 - rx.1) = _
      rw [← finRep_coe (B.internalUnitaryFin (-h) r2x), ← finRep_coe r2x, ← finRep_coe rx]
      rfl
    have huni_r2x : ∀ᶠ i in U.toFilter,
        finRep (B.internalUnitaryFin (-h) r2x) i =
          stageUnitaryVec (B.op i) (-h) (finRep r2x i) := by
      refine Germ.coe_eq.mp ?_
      rw [finRep_coe (B.internalUnitaryFin (-h) r2x), B.internalUnitaryFin_coe,
        ← finRep_coe r2x, B.internalUnitary_coe]
    filter_upwards [hdiff_rep, huni_r2x, finRep_mem r2x, hres₁, hres₂] with
      i hd hu hr2xi ⟨hxi, h1⟩ ⟨_, h2⟩
    refine ⟨hxi, ?_⟩
    have hsub : (⟨finRep r2x i, hr2xi⟩ : H_hyp.stage i) =
        (stageResolventNegI (B.op i) ^ 2) ⟨finRep x i, hxi⟩ :=
      Subtype.ext h2
    rw [hd, hu, stageUnitaryVec_of_mem _ _ hr2xi, hsub, h1, h2]
  have hxlhs : Tendsto (fun i ↦ ‖finRep lhs i‖) U.toFilter (𝓝 ‖toHull H_hyp lhs‖) :=
    tendsto_norm_toHull lhs
  have hx0 : Tendsto (fun i ↦ ‖finRep x i‖) U.toFilter (𝓝 ‖toHull H_hyp x‖) :=
    tendsto_norm_toHull x
  refine le_of_tendsto_of_tendsto hxlhs (hx0.const_mul (h ^ 2)) ?_
  filter_upwards [H_hyp.eventually_finiteDimensional, B.eventually_isSymmetric, hlhs_rep] with
    i hfd hsym h_ex
  obtain ⟨hxi, hli⟩ := h_ex
  rw [hli]
  exact norm_stageUnitaryExp_resolventSq_bound' hfd hsym h ⟨finRep x i, hxi⟩

private lemma tendsto_slope_hullUnitary_neg {H_hyp : HyperfiniteSubspace U H}
    (B : InternalSelfAdjointOp H_hyp) (w : NonstandardHull H_hyp) (s₀ : ℝ) :
    Tendsto
      (fun h : ℝ ↦
        h⁻¹ • (B.hullUnitary (-(s₀ + h)) ((B.hullResolventNegI ^ 2) w) -
          B.hullUnitary (-s₀) ((B.hullResolventNegI ^ 2) w)))
      (𝓝[≠] (0 : ℝ))
      (𝓝 (B.hullUnitary (-s₀)
        (Complex.I • ((-Complex.I) • (B.hullResolventNegI ^ 2) w - B.hullResolventNegI w)))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set z := (B.hullResolventNegI ^ 2) w
  let derivVec := Complex.I • ((-Complex.I) • z - B.hullResolventNegI w)
  have hbound : ∀ h : ℝ, h ≠ 0 →
      ‖h⁻¹ • (B.hullUnitary (-(s₀ + h)) z - B.hullUnitary (-s₀) z) -
        B.hullUnitary (-s₀) derivVec‖ ≤ |h| * ‖w‖ := by
    intro h hh
    have hsplit : B.hullUnitary (-(s₀ + h)) z - B.hullUnitary (-s₀) z =
        B.hullUnitary (-s₀) (B.hullUnitary (-h) z - z) := by
      have hneg : -(s₀ + h) = -s₀ + -h := by ring
      rw [hneg, B.hullUnitary_add, map_sub]
    rw [hsplit, ← IsScalarTower.algebraMap_smul ℂ h⁻¹, ← (B.hullUnitary (-s₀)).map_smul,
      ← (B.hullUnitary (-s₀)).map_sub, (B.hullUnitary (-s₀)).norm_map]
    have hsmul : (algebraMap ℝ ℂ h⁻¹) • (B.hullUnitary (-h) z - z) - derivVec =
        (h⁻¹ : ℂ) • (B.hullUnitary (-h) z - z - (Complex.I * (h : ℂ)) •
          ((-Complex.I) • z - B.hullResolventNegI w)) := by
      change ((h⁻¹ : ℝ) : ℂ) • (B.hullUnitary (-h) z - z) - derivVec = _
      push_cast
      change (h : ℂ)⁻¹ • (B.hullUnitary (-h) z - z) -
          Complex.I • ((-Complex.I) • z - B.hullResolventNegI w) =
        (h : ℂ)⁻¹ • (B.hullUnitary (-h) z - z - (Complex.I * (h : ℂ)) •
          ((-Complex.I) • z - B.hullResolventNegI w))
      simp only [smul_sub, smul_smul]
      have hcancel : (h : ℂ)⁻¹ * (Complex.I * (h : ℂ)) = Complex.I := by
        have hc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
        field_simp [hc]
      rw [← mul_assoc, hcancel]
    rw [hsmul, norm_smul, _root_.norm_inv, Complex.norm_real, Real.norm_eq_abs]
    calc
      |h|⁻¹ * ‖B.hullUnitary (-h) z - z -
          (Complex.I * (h : ℂ)) • ((-Complex.I) • z - B.hullResolventNegI w)‖
        ≤ |h|⁻¹ * (h ^ 2 * ‖w‖) :=
          mul_le_mul_of_nonneg_left (norm_hullUnitary_resolventSq_bound B h w) (by positivity)
      _ = |h| * ‖w‖ := by
          have habs : |h| ≠ 0 := abs_ne_zero.mpr hh
          have hsq : h ^ 2 = |h| * |h| := by rw [← sq_abs, sq]
          rw [hsq]
          field_simp [habs]
  have hlim0 : Tendsto (fun h : ℝ ↦ |h| * ‖w‖) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous fun h : ℝ ↦ |h| * ‖w‖ := continuous_abs.mul continuous_const
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim0
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact hbound h hh

private lemma norm_pvmUnitaryGroup_resolventSq_bound [CompleteSpace H]
    {H_op : H →ₗ.[ℂ] H} (hH : IsSelfAdjoint H_op) (s h : ℝ) (u : H) :
    let P := H_op.realSpectralPVM hH
    let u₁ := H_op.resolvent (-Complex.I) u
    let u₂ := (H_op.resolvent (-Complex.I) ^ 2) u
    ‖P.integral (ProjValMeasure.expISymbol (-(s + h))) u₂ -
        P.integral (ProjValMeasure.expISymbol (-s)) u₂ -
        ((-Complex.I) * (h : ℂ)) •
          P.integral (ProjValMeasure.expISymbol (-s)) ((-Complex.I) • u₂ - u₁)‖ ≤
      h ^ 2 * ‖u‖ := by
  intro P u₁ u₂
  have hneI : (-Complex.I).im ≠ 0 := by simp
  have hres : H_op.resolvent (-Complex.I) =
      P.integral (ProjValMeasure.resolventSymbol (-Complex.I) hneI) :=
    LinearPMap.resolvent_eq_integral_realSpectralPVM hH hneI
  let rNegI := ProjValMeasure.resolventSymbol (-Complex.I) hneI
  have hrNegI_apply : ∀ lam : ℝ, rNegI lam = (-Complex.I - (lam : ℂ))⁻¹ :=
    fun lam ↦ ProjValMeasure.resolventSymbol_apply (-Complex.I) hneI lam
  have hu₁ : u₁ = P.integral rNegI u := by
    dsimp only [u₁]
    rw [hres]
  have hu₂ : u₂ = P.integral (rNegI ^ 2) u := by
    dsimp only [u₂]
    rw [pow_two, mul_apply_eq_comp, hres, ← mul_apply_eq_comp, ← map_mul, ← pow_two]
  let sym : BoundedBorelFunction ℝ :=
    ProjValMeasure.expISymbol (-(s + h)) * (rNegI ^ 2) -
      ProjValMeasure.expISymbol (-s) * (rNegI ^ 2) -
      ((-Complex.I) * (h : ℂ)) •
        (ProjValMeasure.expISymbol (-s) * ((-Complex.I) • (rNegI ^ 2) - rNegI))
  have hlhs_eq : P.integral (ProjValMeasure.expISymbol (-(s + h))) u₂ -
      P.integral (ProjValMeasure.expISymbol (-s)) u₂ -
      ((-Complex.I) * (h : ℂ)) •
        P.integral (ProjValMeasure.expISymbol (-s)) ((-Complex.I) • u₂ - u₁) =
      P.integral sym u := by
    rw [hu₂, hu₁]
    dsimp only [sym]
    simp only [mul_sub, mul_smul_comm, map_sub, map_smul, sub_apply, smul_apply,
      ← mul_apply_eq_comp, ← map_mul]
  rw [hlhs_eq]
  have hnorm_sym : ‖P.integral sym‖ ≤ h ^ 2 := by
    refine P.norm_integral_le (sq_nonneg h) fun lam ↦ ?_
    have hr2_apply : (rNegI ^ 2) lam = (-Complex.I - (lam : ℂ))⁻¹ ^ 2 := by
      rw [pow_two, BoundedBorelFunction.mul_apply, hrNegI_apply, sq]
    have hval : sym lam =
        ProjValMeasure.expISymbol (-s) lam *
          (Complex.exp (Complex.I * ((-h * lam : ℝ) : ℂ)) - 1 -
            Complex.I * ((-h * lam : ℝ) : ℂ)) *
          (rNegI lam) ^ 2 := by
      dsimp only [sym]
      simp only [BoundedBorelFunction.sub_apply, BoundedBorelFunction.mul_apply,
        BoundedBorelFunction.smul_apply, ProjValMeasure.expISymbol_apply]
      rw [hr2_apply, hrNegI_apply]
      have hne : -Complex.I - (lam : ℂ) ≠ 0 := by
        intro h0
        have him := congrArg Complex.im h0
        simp at him
      have halg : (-Complex.I) * ((-Complex.I - (lam : ℂ))⁻¹) ^ 2 - (-Complex.I - (lam : ℂ))⁻¹ =
          (lam : ℂ) * ((-Complex.I - (lam : ℂ))⁻¹) ^ 2 := by
        field_simp [hne]
        ring
      have hexp_split : Complex.exp (Complex.I * ((-(s + h) : ℝ) : ℂ) * (lam : ℂ)) =
          Complex.exp (Complex.I * ((-s : ℝ) : ℂ) * (lam : ℂ)) *
            Complex.exp (Complex.I * ((-h * lam : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hexp_split]
      have hcast : Complex.I * ((-h * lam : ℝ) : ℂ) = -(Complex.I * (h : ℂ) * (lam : ℂ)) := by
        push_cast; ring
      calc
        Complex.exp (Complex.I * ((-s : ℝ) : ℂ) * (lam : ℂ)) *
              Complex.exp (Complex.I * ((-h * lam : ℝ) : ℂ)) *
              ((-Complex.I - (lam : ℂ))⁻¹) ^ 2 -
            Complex.exp (Complex.I * ((-s : ℝ) : ℂ) * (lam : ℂ)) *
              ((-Complex.I - (lam : ℂ))⁻¹) ^ 2 -
            (-Complex.I) * (h : ℂ) *
              (Complex.exp (Complex.I * ((-s : ℝ) : ℂ) * (lam : ℂ)) *
                ((-Complex.I) * ((-Complex.I - (lam : ℂ))⁻¹) ^ 2 - (-Complex.I - (lam : ℂ))⁻¹))
          = Complex.exp (Complex.I * ((-s : ℝ) : ℂ) * (lam : ℂ)) *
              (Complex.exp (Complex.I * ((-h * lam : ℝ) : ℂ)) - 1) *
              ((-Complex.I - (lam : ℂ))⁻¹) ^ 2 +
            Complex.I * (h : ℂ) * Complex.exp (Complex.I * ((-s : ℝ) : ℂ) * (lam : ℂ)) *
              ((-Complex.I) * ((-Complex.I - (lam : ℂ))⁻¹) ^ 2 - (-Complex.I - (lam : ℂ))⁻¹) := by
            ring
        _ = Complex.exp (Complex.I * ((-s : ℝ) : ℂ) * (lam : ℂ)) *
              (Complex.exp (Complex.I * ((-h * lam : ℝ) : ℂ)) - 1) *
              ((-Complex.I - (lam : ℂ))⁻¹) ^ 2 +
            Complex.I * (h : ℂ) * Complex.exp (Complex.I * ((-s : ℝ) : ℂ) * (lam : ℂ)) *
              ((lam : ℂ) * ((-Complex.I - (lam : ℂ))⁻¹) ^ 2) := by rw [halg]
        _ = Complex.exp (Complex.I * ((-s : ℝ) : ℂ) * (lam : ℂ)) *
              (Complex.exp (Complex.I * ((-h * lam : ℝ) : ℂ)) - 1 +
                Complex.I * (h : ℂ) * (lam : ℂ)) *
              ((-Complex.I - (lam : ℂ))⁻¹) ^ 2 := by ring
        _ = _ := by rw [hcast]; ring
    rw [hval, norm_mul, norm_mul]
    have hexp1 : ‖ProjValMeasure.expISymbol (-s) lam‖ = 1 := by
      rw [ProjValMeasure.expISymbol_apply, Complex.norm_exp]
      simp
    have hr2 : ‖(rNegI lam) ^ 2‖ = (1 + lam ^ 2)⁻¹ := by
      rw [norm_pow, hrNegI_apply, _root_.norm_inv, inv_pow,
        Complex.sq_norm, Complex.normSq_apply]
      simp
      ring_nf
    rw [hexp1, one_mul, hr2]
    calc
      ‖Complex.exp (Complex.I * ((-h * lam : ℝ) : ℂ)) - 1 - Complex.I * ((-h * lam : ℝ) : ℂ)‖ *
          (1 + lam ^ 2)⁻¹
        ≤ (-h * lam) ^ 2 * (1 + lam ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (norm_exp_I_sub_one_sub_I_mul_le _) (by positivity)
      _ = h ^ 2 * (lam ^ 2 * (1 + lam ^ 2)⁻¹) := by ring
      _ ≤ h ^ 2 * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg h)
          rw [mul_inv_le_iff₀ (by positivity)]
          linarith [sq_nonneg lam]
      _ = h ^ 2 := mul_one _
  exact (ContinuousLinearMap.le_opNorm (P.integral sym) u).trans
    (mul_le_mul_of_nonneg_right hnorm_sym (norm_nonneg u))

private lemma tendsto_slope_pvmUnitaryGroup_neg [CompleteSpace H]
    {H_op : H →ₗ.[ℂ] H} (hH : IsSelfAdjoint H_op) (u : H) (s₀ : ℝ) :
    let P := H_op.realSpectralPVM hH
    let u₁ := H_op.resolvent (-Complex.I) u
    let u₂ := (H_op.resolvent (-Complex.I) ^ 2) u
    Tendsto
      (fun h : ℝ ↦
        h⁻¹ • (P.integral (ProjValMeasure.expISymbol (-(s₀ + h))) u₂ -
          P.integral (ProjValMeasure.expISymbol (-s₀)) u₂))
      (𝓝[≠] (0 : ℝ))
      (𝓝 ((-Complex.I : ℂ) •
        P.integral (ProjValMeasure.expISymbol (-s₀)) ((-Complex.I) • u₂ - u₁))) := by
  intro P u₁ u₂
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let derivVec := (-Complex.I : ℂ) •
    P.integral (ProjValMeasure.expISymbol (-s₀)) ((-Complex.I) • u₂ - u₁)
  have hbound : ∀ h : ℝ, h ≠ 0 →
      ‖h⁻¹ • (P.integral (ProjValMeasure.expISymbol (-(s₀ + h))) u₂ -
          P.integral (ProjValMeasure.expISymbol (-s₀)) u₂) - derivVec‖ ≤ |h| * ‖u‖ := by
    intro h hh
    have hsmul : h⁻¹ • (P.integral (ProjValMeasure.expISymbol (-(s₀ + h))) u₂ -
          P.integral (ProjValMeasure.expISymbol (-s₀)) u₂) - derivVec =
        (h⁻¹ : ℂ) • (P.integral (ProjValMeasure.expISymbol (-(s₀ + h))) u₂ -
          P.integral (ProjValMeasure.expISymbol (-s₀)) u₂ -
          ((-Complex.I) * (h : ℂ)) •
            P.integral (ProjValMeasure.expISymbol (-s₀)) ((-Complex.I) • u₂ - u₁)) := by
      rw [← IsScalarTower.algebraMap_smul ℂ h⁻¹]
      push_cast
      change (h : ℂ)⁻¹ • (P.integral (ProjValMeasure.expISymbol (-(s₀ + h))) u₂ -
            P.integral (ProjValMeasure.expISymbol (-s₀)) u₂) -
          (-Complex.I : ℂ) • P.integral (ProjValMeasure.expISymbol (-s₀)) ((-Complex.I) • u₂ - u₁) =
        (h : ℂ)⁻¹ • (P.integral (ProjValMeasure.expISymbol (-(s₀ + h))) u₂ -
          P.integral (ProjValMeasure.expISymbol (-s₀)) u₂ -
          ((-Complex.I) * (h : ℂ)) •
            P.integral (ProjValMeasure.expISymbol (-s₀)) ((-Complex.I) • u₂ - u₁))
      simp only [smul_sub, smul_smul]
      have hcancel : (h : ℂ)⁻¹ * ((-Complex.I) * (h : ℂ)) = -Complex.I := by
        have hc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
        field_simp [hc]
      rw [hcancel]
    rw [hsmul, norm_smul, _root_.norm_inv, Complex.norm_real, Real.norm_eq_abs]
    calc
      |h|⁻¹ * ‖P.integral (ProjValMeasure.expISymbol (-(s₀ + h))) u₂ -
          P.integral (ProjValMeasure.expISymbol (-s₀)) u₂ -
          ((-Complex.I) * (h : ℂ)) •
            P.integral (ProjValMeasure.expISymbol (-s₀)) ((-Complex.I) • u₂ - u₁)‖
        ≤ |h|⁻¹ * (h ^ 2 * ‖u‖) :=
          mul_le_mul_of_nonneg_left (norm_pvmUnitaryGroup_resolventSq_bound hH s₀ h u)
            (by positivity)
      _ = |h| * ‖u‖ := by
          have habs : |h| ≠ 0 := abs_ne_zero.mpr hh
          have hsq : h ^ 2 = |h| * |h| := by rw [← sq_abs, sq]
          rw [hsq]
          field_simp [habs]
  have hlim0 : Tendsto (fun h : ℝ ↦ |h| * ‖u‖) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous fun h : ℝ ↦ |h| * ‖u‖ := continuous_abs.mul continuous_const
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim0
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact hbound h hh

/-- **Hull unitary agreement**: when `B` is a hull extension of `H_op`, the nonstandard hull
unitary group `e^{-it °B}` agrees on `H` with the standard Schrödinger unitary evolution
`U_t = e^{-it H_op}`. -/
theorem InternalSelfAdjointOp.hullUnitary_hullEmbed_eq [CompleteSpace H]
    {H_hyp : HyperfiniteSubspace U H} {B : InternalSelfAdjointOp H_hyp}
    {M : Submodule ℂ H} {hM_dense : Dense (M : Set H)} {hadapt : H_hyp.IsAdaptedTo M}
    {H_op : H →ₗ.[ℂ] H} (hH : IsSelfAdjoint H_op)
    (hExt : B.IsHullExtensionOf hM_dense hadapt H_op) (φ : H) (t : ℝ) :
    B.hullUnitary t (hullEmbed H_hyp hM_dense hadapt φ) =
      hullEmbed H_hyp hM_dense hadapt
        (ProjValMeasure.pvmUnitaryGroup (H_op.realSpectralPVM hH) (-t) φ) := by
  let emb := hullEmbed H_hyp hM_dense hadapt
  let P := H_op.realSpectralPVM hH
  have hres_comm : ∀ (s : ℝ) (v : H),
      H_op.resolvent (-Complex.I) (P.integral (ProjValMeasure.expISymbol (-s)) v) =
        P.integral (ProjValMeasure.expISymbol (-s)) (H_op.resolvent (-Complex.I) v) := by
    intro s v
    rw [LinearPMap.resolvent_eq_integral_realSpectralPVM hH (by simp),
      ← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp]
  have hsq_agree : ∀ u : H,
      B.hullUnitary t (emb (H_op.resolvent (-Complex.I) (H_op.resolvent (-Complex.I) u))) =
        emb (P.integral (ProjValMeasure.expISymbol (-t))
          (H_op.resolvent (-Complex.I) (H_op.resolvent (-Complex.I) u))) := by
    intro u
    let u₁ := H_op.resolvent (-Complex.I) u
    let u₂ := H_op.resolvent (-Complex.I) u₁
    let g : ℝ → NonstandardHull H_hyp :=
      fun s ↦ B.hullUnitary (t - s) (emb (P.integral (ProjValMeasure.expISymbol (-s)) u₂))
    have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := by
      intro s
      refine hasDerivAt_iff_tendsto_slope_zero.mpr ?_
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp only [sub_zero]
      set y_s := P.integral (ProjValMeasure.expISymbol (-s)) u₂
      set y₁_s := P.integral (ProjValMeasure.expISymbol (-s)) u₁
      set w_s := emb (P.integral (ProjValMeasure.expISymbol (-s)) u)
      have hy₁_s_eq : emb y₁_s = B.hullResolventNegI w_s := by
        dsimp only [y₁_s, w_s, u₁]
        rw [← hres_comm s u]
        simpa only [emb] using
          (B.hullResolventNegI_hullEmbed_eq hH hExt
            (P.integral (ProjValMeasure.expISymbol (-s)) u)).symm
      have hy_s_eq : emb y_s = (B.hullResolventNegI ^ 2) w_s := by
        calc
          emb y_s = emb (H_op.resolvent (-Complex.I) y₁_s) := by
            dsimp only [y_s, y₁_s, u₂, u₁]
            rw [hres_comm]
          _ = B.hullResolventNegI (emb y₁_s) := by
            simpa only [emb] using (B.hullResolventNegI_hullEmbed_eq hH hExt y₁_s).symm
          _ = B.hullResolventNegI (B.hullResolventNegI w_s) := by rw [hy₁_s_eq]
          _ = (B.hullResolventNegI ^ 2) w_s := by rw [pow_two, mul_apply_eq_comp]
      have h_emb_d₁_mem : ∃ v₀ : NonstandardHull H_hyp,
          emb ((-Complex.I : ℂ) • ((-Complex.I) • y_s - y₁_s)) = B.hullResolventNegI v₀ := by
        refine ⟨(-Complex.I) • ((-Complex.I) • B.hullResolventNegI w_s - w_s), ?_⟩
        rw [emb.map_smul, emb.map_sub, emb.map_smul, hy_s_eq, hy₁_s_eq, pow_two,
          mul_apply_eq_comp, map_smul, map_sub, map_smul]
      obtain ⟨v₀, hv₀⟩ := h_emb_d₁_mem
      have hstep : ∀ h : ℝ, h ≠ 0 →
          ‖h⁻¹ • (g (s + h) - g s)‖ ≤
            ‖h⁻¹ • (P.integral (ProjValMeasure.expISymbol (-(s + h))) u₂ - y_s) -
              (-Complex.I : ℂ) • ((-Complex.I) • y_s - y₁_s)‖ +
            ‖h⁻¹ • (B.hullUnitary (-h) ((B.hullResolventNegI ^ 2) w_s) -
                (B.hullResolventNegI ^ 2) w_s) -
              Complex.I • ((-Complex.I) • (B.hullResolventNegI ^ 2) w_s -
                B.hullResolventNegI w_s)‖ +
            ‖B.hullUnitary (-h) (B.hullResolventNegI v₀) - B.hullResolventNegI v₀‖ := by
        intro h hh
        set y_sh := P.integral (ProjValMeasure.expISymbol (-(s + h))) u₂
        have hg_split : g (s + h) - g s =
            B.hullUnitary (t - (s + h)) (emb (y_sh - y_s)) +
              B.hullUnitary (t - s) (B.hullUnitary (-h) (emb y_s) - emb y_s) := by
          dsimp only [g, y_sh, y_s]
          have hsub_eq : t - (s + h) = (t - s) + -h := by ring
          simp only [emb.map_sub, map_sub, hsub_eq, B.hullUnitary_add]
          abel
        have hg_rearr : h⁻¹ • (g (s + h) - g s) =
            B.hullUnitary (t - (s + h))
                (emb (h⁻¹ • (y_sh - y_s) -
                  (-Complex.I : ℂ) • ((-Complex.I) • y_s - y₁_s))) +
              B.hullUnitary (t - s)
                (h⁻¹ • (B.hullUnitary (-h) ((B.hullResolventNegI ^ 2) w_s) -
                    (B.hullResolventNegI ^ 2) w_s) -
                  Complex.I • ((-Complex.I) • (B.hullResolventNegI ^ 2) w_s -
                    B.hullResolventNegI w_s)) +
              B.hullUnitary (t - s)
                (B.hullUnitary (-h) (B.hullResolventNegI v₀) - B.hullResolventNegI v₀) := by
          have hsub_eq : t - (s + h) = (t - s) + -h := by ring
          have hsmul₁ : h⁻¹ • B.hullUnitary (t - (s + h)) (emb (y_sh - y_s)) =
              B.hullUnitary (t - (s + h)) (emb (h⁻¹ • (y_sh - y_s))) := by
            rw [← IsScalarTower.algebraMap_smul ℂ h⁻¹,
              ← (B.hullUnitary (t - (s + h))).map_smul, ← emb.map_smul,
              IsScalarTower.algebraMap_smul ℂ h⁻¹]
          have hsmul₂ : h⁻¹ • B.hullUnitary (t - s) (B.hullUnitary (-h) (emb y_s) - emb y_s) =
              B.hullUnitary (t - s) (h⁻¹ • (B.hullUnitary (-h) (emb y_s) - emb y_s)) := by
            rw [← IsScalarTower.algebraMap_smul ℂ h⁻¹, ← (B.hullUnitary (t - s)).map_smul,
              IsScalarTower.algebraMap_smul ℂ h⁻¹]
          have hemb_d : emb ((-Complex.I : ℂ) • ((-Complex.I) • y_s - y₁_s)) =
              (-Complex.I) • ((-Complex.I) • emb y_s - B.hullResolventNegI w_s) := by
            rw [emb.map_smul, emb.map_sub, emb.map_smul, hy₁_s_eq]
          have hI_term :
              Complex.I • ((-Complex.I) • (B.hullResolventNegI ^ 2) w_s -
                B.hullResolventNegI w_s) =
              -(B.hullResolventNegI v₀) := by
            rw [← hv₀, hemb_d, hy_s_eq, ← neg_smul]
            congr 1
            ring
          rw [hg_split, smul_add, hsmul₁, hsmul₂, emb.map_sub, hI_term, ← hy_s_eq, ← hv₀]
          simp only [map_sub, map_neg, hsub_eq, B.hullUnitary_add]
          dsimp only [y_sh, y_s]
          abel
        rw [hg_rearr]
        calc
          ‖B.hullUnitary (t - (s + h))
                (emb (h⁻¹ • (y_sh - y_s) -
                  (-Complex.I : ℂ) • ((-Complex.I) • y_s - y₁_s))) +
              B.hullUnitary (t - s)
                (h⁻¹ • (B.hullUnitary (-h) ((B.hullResolventNegI ^ 2) w_s) -
                    (B.hullResolventNegI ^ 2) w_s) -
                  Complex.I • ((-Complex.I) • (B.hullResolventNegI ^ 2) w_s -
                    B.hullResolventNegI w_s)) +
              B.hullUnitary (t - s)
                (B.hullUnitary (-h) (B.hullResolventNegI v₀) - B.hullResolventNegI v₀)‖
            ≤ ‖B.hullUnitary (t - (s + h))
                  (emb (h⁻¹ • (y_sh - y_s) -
                    (-Complex.I : ℂ) • ((-Complex.I) • y_s - y₁_s))) +
                B.hullUnitary (t - s)
                  (h⁻¹ • (B.hullUnitary (-h) ((B.hullResolventNegI ^ 2) w_s) -
                      (B.hullResolventNegI ^ 2) w_s) -
                    Complex.I • ((-Complex.I) • (B.hullResolventNegI ^ 2) w_s -
                      B.hullResolventNegI w_s))‖ +
              ‖B.hullUnitary (t - s)
                (B.hullUnitary (-h) (B.hullResolventNegI v₀) - B.hullResolventNegI v₀)‖ :=
              norm_add_le _ _
          _ ≤ ‖B.hullUnitary (t - (s + h))
                  (emb (h⁻¹ • (y_sh - y_s) -
                    (-Complex.I : ℂ) • ((-Complex.I) • y_s - y₁_s)))‖ +
                ‖B.hullUnitary (t - s)
                  (h⁻¹ • (B.hullUnitary (-h) ((B.hullResolventNegI ^ 2) w_s) -
                      (B.hullResolventNegI ^ 2) w_s) -
                    Complex.I • ((-Complex.I) • (B.hullResolventNegI ^ 2) w_s -
                      B.hullResolventNegI w_s))‖ +
                ‖B.hullUnitary (t - s)
                  (B.hullUnitary (-h) (B.hullResolventNegI v₀) - B.hullResolventNegI v₀)‖ :=
              add_le_add (norm_add_le _ _) le_rfl
          _ = ‖h⁻¹ • (y_sh - y_s) -
                  (-Complex.I : ℂ) • ((-Complex.I) • y_s - y₁_s)‖ +
                ‖h⁻¹ • (B.hullUnitary (-h) ((B.hullResolventNegI ^ 2) w_s) -
                    (B.hullResolventNegI ^ 2) w_s) -
                  Complex.I • ((-Complex.I) • (B.hullResolventNegI ^ 2) w_s -
                    B.hullResolventNegI w_s)‖ +
                ‖B.hullUnitary (-h) (B.hullResolventNegI v₀) - B.hullResolventNegI v₀‖ := by
              rw [(B.hullUnitary (t - (s + h))).norm_map, emb.norm_map,
                (B.hullUnitary (t - s)).norm_map, (B.hullUnitary (t - s)).norm_map]
      have hR_lip : ∀ h : ℝ,
          ‖B.hullUnitary (-h) (B.hullResolventNegI v₀) - B.hullResolventNegI v₀‖ ≤
            |h| * ‖v₀‖ := by
        intro h
        obtain ⟨xv, rfl⟩ := Submodule.mkQ_surjective (monSubmodule H_hyp) v₀
        let rxv := stageResolventFin B xv
        let diffv : finSubmodule H_hyp := B.internalUnitaryFin (-h) rxv - rxv
        have hdiffv : toHull H_hyp diffv =
            B.hullUnitary (-h) (B.hullResolventNegI (toHull H_hyp xv)) -
              B.hullResolventNegI (toHull H_hyp xv) := by
          rw [B.hullResolventNegI_toHull]
          dsimp only [diffv]
          rw [map_sub, B.hullUnitary_toHull]
        change ‖B.hullUnitary (-h) (B.hullResolventNegI (toHull H_hyp xv)) -
          B.hullResolventNegI (toHull H_hyp xv)‖ ≤ |h| * ‖toHull H_hyp xv‖
        rw [← hdiffv]
        have hdiffv_lim : Tendsto (fun i ↦ ‖finRep diffv i‖) U.toFilter (𝓝 ‖toHull H_hyp diffv‖) :=
          tendsto_norm_toHull diffv
        have hxv_lim : Tendsto (fun i ↦ ‖finRep xv i‖) U.toFilter (𝓝 ‖toHull H_hyp xv‖) :=
          tendsto_norm_toHull xv
        refine le_of_tendsto_of_tendsto hdiffv_lim (hxv_lim.const_mul |h|) ?_
        have hd_rep : ∀ᶠ i in U.toFilter,
            finRep diffv i = finRep (B.internalUnitaryFin (-h) rxv) i - finRep rxv i := by
          refine Germ.coe_eq.mp ?_
          rw [finRep_coe diffv]
          dsimp only [diffv]
          change (B.internalUnitaryFin (-h) rxv).1 - rxv.1 = _
          rw [← finRep_coe (B.internalUnitaryFin (-h) rxv), ← finRep_coe rxv]
          rfl
        have hu_rep : ∀ᶠ i in U.toFilter,
            finRep (B.internalUnitaryFin (-h) rxv) i =
              stageUnitaryVec (B.op i) (-h) (finRep rxv i) := by
          refine Germ.coe_eq.mp ?_
          rw [finRep_coe (B.internalUnitaryFin (-h) rxv), B.internalUnitaryFin_coe,
            ← finRep_coe rxv, B.internalUnitary_coe]
        have hr_rep : ∀ᶠ i in U.toFilter,
            finRep rxv i = stageResolventFun B xv i :=
          Germ.coe_eq.mp (finRep_coe rxv)
        filter_upwards [H_hyp.eventually_finiteDimensional, B.eventually_isSymmetric,
          finRep_mem xv, finRep_mem rxv, hd_rep, hu_rep, hr_rep] with
          i hfd hsym hxvi hrxi hdi hui hri
        rw [stageResolventFun_def] at hri
        dsimp only at hri
        rw [dite_eq_left_of_eq_true (eq_true hxvi)] at hri
        have hsub : (⟨finRep rxv i, hrxi⟩ : H_hyp.stage i) =
            stageResolventNegI (B.op i) ⟨finRep xv i, hxvi⟩ :=
          Subtype.ext hri
        rw [hdi, hui, stageUnitaryVec_of_mem _ _ hrxi, hsub, hri]
        change ‖((stageUnitaryExp (-h) (B.op i)
            (stageResolventNegI (B.op i) ⟨finRep xv i, hxvi⟩) -
          stageResolventNegI (B.op i) ⟨finRep xv i, hxvi⟩) : H_hyp.stage i)‖ ≤
          |h| * ‖finRep xv i‖
        rw [stageUnitaryExp_apply_eigenvector hfd hsym,
          stageResolventNegI_apply_eigenvector' hfd hsym]
        set b' := hsym.eigenvectorBasis rfl
        set ev' := hsym.eigenvalues rfl
        have hb_eq :
            (∑ k : Fin (Module.finrank ℂ (H_hyp.stage i)),
              (Complex.exp (-Complex.I * ((-h : ℝ) : ℂ) * (ev' k : ℂ)) *
                b'.repr (∑ j : Fin (Module.finrank ℂ (H_hyp.stage i)),
                  ((-Complex.I - (ev' j : ℂ))⁻¹ * b'.repr ⟨finRep xv i, hxvi⟩ j) • b' j) k) •
                b' k) -
            (∑ j : Fin (Module.finrank ℂ (H_hyp.stage i)),
              ((-Complex.I - (ev' j : ℂ))⁻¹ * b'.repr ⟨finRep xv i, hxvi⟩ j) • b' j) =
            ∑ k : Fin (Module.finrank ℂ (H_hyp.stage i)),
              ((Complex.exp (Complex.I * (h : ℂ) * (ev' k : ℂ)) - 1) *
                ((-Complex.I - (ev' k : ℂ))⁻¹ * b'.repr ⟨finRep xv i, hxvi⟩ k)) • b' k := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_sum]
          have hofLp : (∑ x : Fin (Module.finrank ℂ (H_hyp.stage i)),
              b'.repr (((-Complex.I - (ev' x : ℂ))⁻¹ *
                b'.repr ⟨finRep xv i, hxvi⟩ x) • b' x)).ofLp j =
              ∑ x : Fin (Module.finrank ℂ (H_hyp.stage i)),
                (b'.repr (((-Complex.I - (ev' x : ℂ))⁻¹ *
                  b'.repr ⟨finRep xv i, hxvi⟩ x) • b' x)).ofLp j := by
            induction (Finset.univ : Finset (Fin (Module.finrank ℂ (H_hyp.stage i)))) using
              Finset.cons_induction with
            | empty => simp only [Finset.sum_empty, PiLp.zero_apply]
            | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]
          rw [hofLp]
          have hc : (∑ k : Fin (Module.finrank ℂ (H_hyp.stage i)),
              b'.repr (((-Complex.I - (ev' k : ℂ))⁻¹ *
                b'.repr ⟨finRep xv i, hxvi⟩ k) • b' k) j) =
              (-Complex.I - (ev' j : ℂ))⁻¹ * b'.repr ⟨finRep xv i, hxvi⟩ j := by
            rw [Finset.sum_eq_single j]
            · simp [map_smul, PiLp.smul_apply, smul_eq_mul, b'.repr_apply_apply]
            · intro k _ hkj
              simp [map_smul, PiLp.smul_apply, smul_eq_mul, b'.repr_apply_apply, Ne.symm hkj]
            · intro hmem; exact False.elim (hmem (Finset.mem_univ j))
          rw [hc, ← sub_smul]
          congr 1
          have hcast : -Complex.I * ((-h : ℝ) : ℂ) * (ev' j : ℂ) =
              Complex.I * (h : ℂ) * (ev' j : ℂ) := by
            push_cast; ring
          rw [hcast]
          ring
        rw [hb_eq, ← sq_le_sq₀ (norm_nonneg _) (by positivity),
          orthonormalBasis_norm_sum_sq, mul_pow]
        have hw' : ∑ k : Fin (Module.finrank ℂ (H_hyp.stage i)),
            ‖b'.repr ⟨finRep xv i, hxvi⟩ k‖ ^ 2 =
            ‖(⟨finRep xv i, hxvi⟩ : H_hyp.stage i)‖ ^ 2 := by
          have hsum := orthonormalBasis_norm_sum_sq b'
            (fun k ↦ b'.repr ⟨finRep xv i, hxvi⟩ k)
          rw [b'.sum_repr] at hsum
          exact hsum.symm
        change _ ≤ |h| ^ 2 * ‖(⟨finRep xv i, hxvi⟩ : H_hyp.stage i)‖ ^ 2
        rw [← hw', Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [norm_mul, norm_mul, mul_pow, mul_pow, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hexp1 : ‖Complex.exp (Complex.I * (h : ℂ) * (ev' k : ℂ)) - 1‖ ≤
            |h| * |ev' k| := by
          have h1 := norm_exp_I_sub_one_le (h * ev' k)
          have hcast : Complex.I * ((h * ev' k : ℝ) : ℂ) =
              Complex.I * (h : ℂ) * (ev' k : ℂ) := by
            push_cast; ring
          rw [hcast, abs_mul] at h1
          exact h1
        have hres1 : ‖(-Complex.I - (ev' k : ℂ))⁻¹‖ ^ 2 = (1 + ev' k ^ 2)⁻¹ := by
          rw [_root_.norm_inv, inv_pow, Complex.sq_norm, Complex.normSq_apply]
          simp
          ring_nf
        rw [hres1]
        calc
          ‖Complex.exp (Complex.I * (h : ℂ) * (ev' k : ℂ)) - 1‖ ^ 2 * (1 + ev' k ^ 2)⁻¹
            ≤ (|h| * |ev' k|) ^ 2 * (1 + ev' k ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (norm_nonneg _) hexp1 2) (by positivity)
          _ = |h| ^ 2 * (ev' k ^ 2 * (1 + ev' k ^ 2)⁻¹) := by
              rw [mul_pow, sq_abs, sq_abs]
              ring
          _ ≤ |h| ^ 2 * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              rw [mul_inv_le_iff₀ (by positivity)]
              linarith [sq_nonneg (ev' k)]
          _ = |h| ^ 2 := mul_one _
      have hlim1 : Tendsto (fun h : ℝ ↦
          ‖h⁻¹ • (P.integral (ProjValMeasure.expISymbol (-(s + h))) u₂ - y_s) -
            (-Complex.I : ℂ) • ((-Complex.I) • y_s - y₁_s)‖)
          (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        have hd₁ := tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_slope_pvmUnitaryGroup_neg hH u s)
        have hu₂_eq : (H_op.resolvent (-Complex.I) ^ 2) u = u₂ := by
          dsimp only [u₂, u₁]
          rw [pow_two, mul_apply_eq_comp]
        rw [hu₂_eq] at hd₁
        have hcomm_y :
            (H_op.realSpectralPVM hH).integral (ProjValMeasure.expISymbol (-s))
              ((-Complex.I) • u₂ - H_op.resolvent (-Complex.I) u) =
            (-Complex.I) • y_s - y₁_s := by
          dsimp only [y_s, y₁_s, P]
          rw [map_sub, map_smul]
        have heq_fun :
            (fun h : ℝ ↦
              ‖h⁻¹ • (P.integral (ProjValMeasure.expISymbol (-(s + h))) u₂ - y_s) -
                (-Complex.I : ℂ) • ((-Complex.I) • y_s - y₁_s)‖) =
            (fun e : ℝ ↦
              ‖e⁻¹ •
                  (((H_op.realSpectralPVM hH).integral (ProjValMeasure.expISymbol (-(s + e)))) u₂ -
                    ((H_op.realSpectralPVM hH).integral (ProjValMeasure.expISymbol (-s))) u₂) -
                (-Complex.I : ℂ) •
                  ((H_op.realSpectralPVM hH).integral (ProjValMeasure.expISymbol (-s)))
                    (-Complex.I • u₂ - (H_op.resolvent (-Complex.I)) u)‖) := by
          funext e
          rw [hcomm_y]
        rw [heq_fun]
        exact hd₁
      have hlim2 : Tendsto (fun h : ℝ ↦
          ‖h⁻¹ • (B.hullUnitary (-h) ((B.hullResolventNegI ^ 2) w_s) -
              (B.hullResolventNegI ^ 2) w_s) -
            Complex.I • ((-Complex.I) • (B.hullResolventNegI ^ 2) w_s -
              B.hullResolventNegI w_s)‖)
          (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        have hd := tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_slope_hullUnitary_neg B w_s 0)
        simpa only [zero_add, neg_zero, sub_zero, B.hullUnitary_zero] using hd
      have hlim3 : Tendsto (fun h : ℝ ↦ |h| * ‖v₀‖) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        have hc : Continuous fun h : ℝ ↦ |h| * ‖v₀‖ := continuous_abs.mul continuous_const
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      have hlim_sum : Tendsto (fun h : ℝ ↦
          ‖h⁻¹ • (P.integral (ProjValMeasure.expISymbol (-(s + h))) u₂ - y_s) -
            (-Complex.I : ℂ) • ((-Complex.I) • y_s - y₁_s)‖ +
          ‖h⁻¹ • (B.hullUnitary (-h) ((B.hullResolventNegI ^ 2) w_s) -
              (B.hullResolventNegI ^ 2) w_s) -
            Complex.I • ((-Complex.I) • (B.hullResolventNegI ^ 2) w_s -
              B.hullResolventNegI w_s)‖ +
          |h| * ‖v₀‖) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        simpa only [add_zero] using (hlim1.add hlim2).add hlim3
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_sum
      filter_upwards [self_mem_nhdsWithin] with h hh
      exact (hstep h hh).trans (add_le_add le_rfl (hR_lip h))
    have hgt_norm : ‖g t - g 0‖ ≤ (0 : ℝ) * ‖t - 0‖ :=
      convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s _ ↦ (hg_deriv s).hasDerivWithinAt) (fun _ _ ↦ by simp)
        (Set.mem_univ 0) (Set.mem_univ t)
    have hgt : g t = g 0 := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hgt_norm))
    dsimp only [g] at hgt
    rw [sub_self, sub_zero, B.hullUnitary_zero] at hgt
    simpa [ProjValMeasure.expISymbol_zero, emb, u₂, u₁] using hgt.symm
  let R := H_op.resolvent (-Complex.I)
  have hdense₁ : Dense (Set.range R) := by
    rw [Metric.dense_iff]
    intro x ε hε
    obtain ⟨y, hyx, hyM⟩ := Metric.dense_iff.mp hH.dense_domain x ε hε
    have hyM' : y ∈ H_op.domain := hyM
    refine ⟨y, hyx, ?_⟩
    exact ⟨(-Complex.I) • y - H_op ⟨y, hyM'⟩,
      LinearPMap.resolvent_smul_sub_apply hH.neg_I_mem_resolventSet ⟨y, hyM'⟩⟩
  have hdense₂ : Dense (Set.range (fun u : H ↦ R (R u))) := by
    rw [Metric.dense_iff]
    intro x ε hε
    obtain ⟨w_im, hwx, hw_mem⟩ := Metric.dense_iff.mp hdense₁ x (ε / 2) (by positivity)
    obtain ⟨w, rfl⟩ := hw_mem
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp R.continuous w (ε / 2) (by positivity)
    obtain ⟨u_im, huw, hu_mem⟩ := Metric.dense_iff.mp hdense₁ w δ hδ_pos
    obtain ⟨u, rfl⟩ := hu_mem
    refine ⟨R (R u), ?_, ⟨u, rfl⟩⟩
    rw [Metric.mem_ball] at hwx huw ⊢
    calc
      dist (R (R u)) x ≤ dist (R (R u)) (R w) + dist (R w) x := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hδ (R u) huw) hwx
      _ = ε := add_halves ε
  let Φ₁ : H → NonstandardHull H_hyp := fun ψ ↦ B.hullUnitary t (emb ψ)
  let Φ₂ : H → NonstandardHull H_hyp :=
    fun ψ ↦ emb (ProjValMeasure.pvmUnitaryGroup (H_op.realSpectralPVM hH) (-t) ψ)
  have hΦ₁ : Continuous Φ₁ := (B.hullUnitary t).continuous.comp emb.continuous
  have hΦ₂ : Continuous Φ₂ :=
    emb.continuous.comp ((ProjValMeasure.pvmUnitaryGroup (H_op.realSpectralPVM hH) (-t)).continuous)
  have heq : Φ₁ = Φ₂ := by
    funext ψ
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuous_iff.mp hΦ₁ ψ (ε / 2) (by positivity)
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuous_iff.mp hΦ₂ ψ (ε / 2) (by positivity)
    obtain ⟨y, hyψ, u, rfl⟩ := Metric.dense_iff.mp hdense₂ ψ (min δ₁ δ₂) (lt_min hδ₁_pos hδ₂_pos)
    rw [Metric.mem_ball] at hyψ
    have h1 : dist (Φ₁ (R (R u))) (Φ₁ ψ) < ε / 2 :=
      hδ₁ (R (R u)) (lt_of_lt_of_le hyψ (min_le_left _ _))
    have h2 : dist (Φ₂ (R (R u))) (Φ₂ ψ) < ε / 2 :=
      hδ₂ (R (R u)) (lt_of_lt_of_le hyψ (min_le_right _ _))
    have h12 : Φ₁ (R (R u)) = Φ₂ (R (R u)) := by
      dsimp only [Φ₁, Φ₂, R]
      rw [ProjValMeasure.pvmUnitaryGroup_apply]
      exact hsq_agree u
    calc
      dist (Φ₁ ψ) (Φ₂ ψ)
        ≤ dist (Φ₁ ψ) (Φ₁ (R (R u))) + dist (Φ₁ (R (R u))) (Φ₂ ψ) := dist_triangle _ _ _
      _ = dist (Φ₁ (R (R u))) (Φ₁ ψ) + dist (Φ₂ (R (R u))) (Φ₂ ψ) := by
          rw [dist_comm (Φ₁ ψ), h12]
      _ ≤ ε / 2 + ε / 2 := add_le_add (le_of_lt h1) (le_of_lt h2)
      _ = ε := add_halves ε
  exact congrFun heq φ

/-- **Infinitesimal closeness of internal and standard unitary dynamics (`main.tex:399`)**:
for any hull extension `B` of `H_op`, `V_t φ ≈ U_t φ` for all `φ : H` and `t : ℝ`. -/
theorem InternalSelfAdjointOp.internalUnitary_infinitesimallyClose [CompleteSpace H]
    {H_hyp : HyperfiniteSubspace U H} {B : InternalSelfAdjointOp H_hyp}
    {M : Submodule ℂ H} {hM_dense : Dense (M : Set H)} {hadapt : H_hyp.IsAdaptedTo M}
    {H_op : H →ₗ.[ℂ] H} (hH : IsSelfAdjoint H_op)
    (hExt : B.IsHullExtensionOf hM_dense hadapt H_op) (φ : H) (t : ℝ) :
    U.InfinitesimallyClose
      (B.internalUnitary t (φ : Germ U.toFilter H))
      ((ProjValMeasure.pvmUnitaryGroup (H_op.realSpectralPVM hH) (-t) φ : H) :
        Germ U.toFilter H) := by
  let Uφ := ProjValMeasure.pvmUnitaryGroup (H_op.realSpectralPVM hH) (-t) φ
  let x_φ : finSubmodule H_hyp := projFin H_hyp φ
  let x_Uφ : finSubmodule H_hyp := projFin H_hyp Uφ
  let diff : finSubmodule H_hyp := B.internalUnitaryFin t x_φ - x_Uφ
  have hhull := B.hullUnitary_hullEmbed_eq hH hExt φ t
  rw [hullEmbed_apply, hullEmbed_apply, B.hullUnitary_toHull, toHull_eq_iff] at hhull
  have hhull_tendsto : Tendsto (fun i ↦ ‖finRep diff i‖) U.toFilter (𝓝 0) := by
    change IsInfinitesimalNorm U diff.1 at hhull
    rwa [← finRep_coe diff, isInfinitesimalNorm_coe] at hhull
  have hdiff_rep : ∀ᶠ i in U.toFilter,
      finRep diff i = stageUnitaryVec (B.op i) t φ - stageProj (H_hyp.stage i) Uφ := by
    have hdiff_eq : (diff : Germ U.toFilter H) = B.internalUnitary t x_φ.1 - x_Uφ.1 := by
      dsimp only [diff]; rfl
    have hproj_φ : ∀ᶠ i in U.toFilter, finRep x_φ i = stageProj (H_hyp.stage i) φ :=
      Germ.coe_eq.mp (finRep_coe x_φ)
    have hproj_Uφ : ∀ᶠ i in U.toFilter, finRep x_Uφ i = stageProj (H_hyp.stage i) Uφ :=
      Germ.coe_eq.mp (finRep_coe x_Uφ)
    refine Germ.coe_eq.mp ?_
    rw [finRep_coe diff, hdiff_eq, ← finRep_coe x_φ, ← finRep_coe x_Uφ, B.internalUnitary_coe]
    refine Germ.coe_eq.mpr ?_
    filter_upwards [H_hyp.eventually_finiteDimensional, hproj_φ, hproj_Uφ] with i hfd h1 h2
    rw [h1, h2, stageUnitaryVec_eq_stageProj hfd]
  have hclose_proj := H_hyp.proj_infinitesimallyClose hM_dense hadapt Uφ
  rw [U.infinitesimallyClose_iff]
  refine ⟨Uφ, ?_, U.const_mem_monadSet Uφ⟩
  change B.internalUnitary t ((fun _ : I ↦ φ) : Germ U.toFilter H) ∈ U.monadSet Uφ
  rw [B.internalUnitary_coe, U.coe_mem_monadSet_iff_tendsto_nhds,
    tendsto_iff_norm_sub_tendsto_zero]
  have hproj_tendsto : Tendsto (fun i ↦ ‖stageProj (H_hyp.stage i) Uφ - Uφ‖)
      U.toFilter (𝓝 0) := by
    rw [U.infinitesimallyClose_iff] at hclose_proj
    obtain ⟨g, hg1, hg2⟩ := hclose_proj
    have hg_eq : g = Uφ := U.eq_of_mem_monadSet hg2 (U.const_mem_monadSet Uφ)
    subst hg_eq
    change ((fun i ↦ stageProj (H_hyp.stage i) Uφ) : Germ U.toFilter H) ∈ U.monadSet Uφ at hg1
    rwa [U.coe_mem_monadSet_iff_tendsto_nhds, tendsto_iff_norm_sub_tendsto_zero] at hg1
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa only [add_zero] using hhull_tendsto.add hproj_tendsto)
  filter_upwards [hdiff_rep] with i hdi
  calc
    ‖stageUnitaryVec (B.op i) t φ - Uφ‖
      ≤ ‖stageUnitaryVec (B.op i) t φ - stageProj (H_hyp.stage i) Uφ‖ +
          ‖stageProj (H_hyp.stage i) Uφ - Uφ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖finRep diff i‖ + ‖stageProj (H_hyp.stage i) Uφ - Uφ‖ := by rw [hdi]

/-! ### Faithful hyperfinite models (`main.tex:396-432`) -/

/-- Definition (`main.tex:396-402`): a hyperfinite-dimensional system `(H_hyp, A_hyp, H_op_hyp)`
is a **faithful model** of the standard quantum system `(H, A, H_op)` if:
1. For every `φ ∈ D(H_op)` and `t ∈ ℝ`, `V_t φ ≈ U_t φ`;
2. For every nearstandard `x ∈ ns(H_hyp)` and Borel set `E ⊆ ℝ`,
   `μ_L^{A_hyp, x}(st⁻¹(E)) = μ^{A, st(x)}(E)`. -/
structure IsFaithfulModel [CompleteSpace H] (hU : U.toFilter.IsCountablyIncomplete)
    {H_hyp : HyperfiniteSubspace U H}
    (A_hyp H_op_hyp : InternalSelfAdjointOp H_hyp)
    {A H_op : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (hH : IsSelfAdjoint H_op) : Prop where
  unitary_close : ∀ (φ : H_op.domain) (t : ℝ),
    U.InfinitesimallyClose
      (H_op_hyp.internalUnitary t ((φ : H) : Germ U.toFilter H))
      ((ProjValMeasure.pvmUnitaryGroup (H_op.realSpectralPVM hH) (-t) (φ : H) : H) :
        Germ U.toFilter H)
  loeb_spectral_eq : ∀ {x : Germ U.toFilter H} (hx : IsNearstandard H_hyp x)
    {E : Set ℝ}, MeasurableSet E →
    loebSpectralMeasure hU A_hyp ⟨x, hx.1, hx.isFiniteNorm⟩ (stdPartPreimage U E) =
      (A.realSpectralPVM hA).diag (stdPart H_hyp hx) E

/-- Theorem (`main.tex:414-416`): if `A_hyp` and `H_op_hyp` are hull extensions of `A` and
`H_op` respectively, then `(H_hyp, A_hyp, H_op_hyp)` is a faithful model of `(H, A, H_op)`. -/
theorem isFaithfulModel_of_isHullExtensionOf [CompleteSpace H]
    (hU : U.toFilter.IsCountablyIncomplete)
    {H_hyp : HyperfiniteSubspace U H}
    {A_hyp H_op_hyp : InternalSelfAdjointOp H_hyp}
    {M : Submodule ℂ H} {hM_dense : Dense (M : Set H)} {hadapt : H_hyp.IsAdaptedTo M}
    {A H_op : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (hH : IsSelfAdjoint H_op)
    (hExtA : A_hyp.IsHullExtensionOf hM_dense hadapt A)
    (hExtH : H_op_hyp.IsHullExtensionOf hM_dense hadapt H_op) :
    IsFaithfulModel hU A_hyp H_op_hyp hA hH where
  unitary_close φ t := H_op_hyp.internalUnitary_infinitesimallyClose hH hExtH (φ : H) t
  loeb_spectral_eq := fun {_} hx {_} hE ↦
    loebSpectralMeasure_stdPartPreimage_eq_of_isNearstandard hU hA hExtA hx hE

/-- Theorem (`main.tex:430-432`): if `A` and `H_op` share a common core `M` and `H_hyp` is
adapted to `M`, then `(H_hyp, A_{H_hyp}, H_{H_hyp})` is a faithful model of `(H, A, H_op)`. -/
theorem isFaithfulModel_of_common_core [CompleteSpace H]
    (hU : U.toFilter.IsCountablyIncomplete)
    {H_hyp : HyperfiniteSubspace U H}
    {M : Submodule ℂ H} {hM_dense : Dense (M : Set H)} (hadapt : H_hyp.IsAdaptedTo M)
    {A H_op : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (hH : IsSelfAdjoint H_op)
    (hcoreA : A.HasCore M) (hcoreH : H_op.HasCore M) :
    IsFaithfulModel hU
      (H_hyp.naturalExtensionOp hadapt hA.isFormalAdjoint hcoreA.le_domain)
      (H_hyp.naturalExtensionOp hadapt hH.isFormalAdjoint hcoreH.le_domain)
      hA hH :=
  isFaithfulModel_of_isHullExtensionOf hU hA hH
    (H_hyp.naturalExtension_isHullExtensionOf hM_dense hadapt hA hcoreA)
    (H_hyp.naturalExtension_isHullExtensionOf hM_dense hadapt hH hcoreH)

end FaithfulModel
end Papers.arxiv_2106_04544
