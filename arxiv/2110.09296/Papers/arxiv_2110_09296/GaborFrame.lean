module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vasiliki Kouni and Holger Rauhut, "Spark Deficient Gabor Frames for Inverse Problems",
arXiv:2110.09296 (2021-10-13), https://arxiv.org/abs/2110.09296. Original paper copyright (c)
2021 the authors, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2110_09296.Defs

/-!
# Discrete Gabor Frames, Redundancy Bounds, and Analysis `l1` Optimization

Frame characterizations of discrete Gabor systems `(g, a, b)` on `EuclideanSpace ℂ (Fin L)`,
the tight-frame identity for the unit lattice `(a, b) = (1, 1)`, cardinality and redundancy bounds
(`a * b ≤ L`), an explicit frame counterexample at `a * b = L` to the paper's `ab < L` claim, and
feasibility, existence, and convexity results for the analysis Compressed Sensing (`\eqref{regl1}`)
and denoising (`\eqref{regl1d}`) `l1` minimization problems.

## Main declarations

- Frame characterizations (`Papers.arxiv_2110_09296`): `norm_discreteGaborAtom`,
  `isDiscreteGaborFrame_iff_injective_gaborAnalysisVecOp`,
  `isDiscreteGaborFrame_iff_injective_gaborAnalysisOp`,
  `isDiscreteGaborFrame_iff_isHilbertFrame`,
  `sum_norm_inner_discreteGaborAtom_one_one`, `isTightFrame_discreteGabor_one_one`,
  `isDiscreteGaborFrame_one_one_of_ne_zero`.
- Cardinality and redundancy (`Papers.arxiv_2110_09296`):
  `le_card_gaborIndex_of_isDiscreteGaborFrame`, `mul_le_of_isDiscreteGaborFrame`,
  `mul_lt_iff_card_gt_of_isDiscreteGaborFrame`, `exists_isDiscreteGaborFrame_mul_eq_dim`.
- Analysis `l1` optimization (`Papers.arxiv_2110_09296`): `convex_csFeasibleSet`,
  `isClosed_csFeasibleSet`, `convex_denoisingFeasibleSet`, `isClosed_denoisingFeasibleSet`,
  `isCompact_denoisingFeasibleSet`, `l1Norm_gaborAnalysisVecOp_eq`,
  `exists_isAnalysisDenoisingMinimizer`, `exists_isAnalysisCSMinimizer`,
  `exists_isAnalysisCSMinimizer_gabor`, `exists_isAnalysisDenoisingMinimizer_gabor`,
  `exists_realSignal_cs_minimizer_gabor`, `exists_realSignal_denoising_minimizer_gabor`,
  `convex_setOf_isAnalysisCSMinimizer`, `convex_setOf_isAnalysisDenoisingMinimizer`.

## Source correspondence

From `bare_conf_ICCHA.tex` (`arXiv:2110.09296`):

- Section 1 (`\eqref{regl1}`, `\eqref{regl1d}`): `convex_csFeasibleSet`, `isClosed_csFeasibleSet`,
  `convex_denoisingFeasibleSet`, `isClosed_denoisingFeasibleSet`, `isCompact_denoisingFeasibleSet`,
  `exists_isAnalysisDenoisingMinimizer`, `exists_isAnalysisCSMinimizer`,
  `exists_isAnalysisCSMinimizer_gabor`, `exists_isAnalysisDenoisingMinimizer_gabor`,
  `exists_realSignal_cs_minimizer_gabor`, `exists_realSignal_denoising_minimizer_gabor`,
  `convex_setOf_isAnalysisCSMinimizer`, `convex_setOf_isAnalysisDenoisingMinimizer`.
- Section 2 (`\eqref{gaborsystem}`): `norm_discreteGaborAtom`,
  `isDiscreteGaborFrame_iff_injective_gaborAnalysisVecOp`,
  `isDiscreteGaborFrame_iff_injective_gaborAnalysisOp`,
  `isDiscreteGaborFrame_iff_isHilbertFrame`,
  `sum_norm_inner_discreteGaborAtom_one_one`, `isTightFrame_discreteGabor_one_one`,
  `isDiscreteGaborFrame_one_one_of_ne_zero`, `le_card_gaborIndex_of_isDiscreteGaborFrame`,
  `mul_le_of_isDiscreteGaborFrame`, `mul_lt_iff_card_gt_of_isDiscreteGaborFrame`,
  `exists_isDiscreteGaborFrame_mul_eq_dim`.
- Section 2 (`\eqref{gabcoeff}`): `l1Norm_gaborAnalysisVecOp_eq`.

## Formalization Notes

- `bare_conf_ICCHA.tex:515` (`arXiv:2110.09296`) states that because
  `(g, a, b)` is a frame, `a * b < L`. Spanning `ℂ^L` requires
  `L ≤ (L / a) * (L / b) = L ^ 2 / (a * b)`, which is equivalent to `a * b ≤ L`
  (`mul_le_of_isDiscreteGaborFrame`). Strict inequality `a * b < L` characterizes overcomplete
  frames `L < (L / a) * (L / b)` (`mul_lt_iff_card_gt_of_isDiscreteGaborFrame`), while the boundary
  `a * b = L` admits frames (`exists_isDiscreteGaborFrame_mul_eq_dim` at `L = 3`, `a = 1`,
  `b = 3`).
-/

public section

open scoped InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2110_09296

/-! ### Frame characterizations -/

section FrameCharacterizations

private lemma norm_exp_gabor_phase (L m b l : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (b : ℂ) * (l : ℂ) / (L : ℂ))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (b : ℂ) * (l : ℂ) / (L : ℂ) =
      ((2 * Real.pi * (m : ℝ) * (b : ℝ) * (l : ℝ) / (L : ℝ) : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- Every discrete Gabor atom `discreteGaborAtom g a b n m` has the same Euclidean norm as the
window vector `g`. -/
@[simp]
theorem norm_discreteGaborAtom {L : ℕ} (g : EuclideanSpace ℂ (Fin L)) (a b : ℕ)
    (n : Fin (L / a)) (m : Fin (L / b)) :
    ‖discreteGaborAtom g a b n m‖ = ‖g‖ := by
  have hsq : ‖discreteGaborAtom g a b n m‖ ^ 2 = ‖g‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hterm (l : Fin L) :
        ‖discreteGaborAtom g a b n m l‖ ^ 2 = ‖g (shiftIdx l (n.1 * a))‖ ^ 2 := by
      rw [discreteGaborAtom_apply, norm_mul, norm_exp_gabor_phase, one_mul]
    simp_rw [hterm]
    exact Fintype.sum_bijective (fun l : Fin L ↦ shiftIdx l (n.1 * a))
      (shiftIdx_bijective L (n.1 * a)) _ _ fun _ ↦ rfl
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

private lemma ker_gaborAnalysisVecOp_eq_orthogonal_span {L : ℕ}
    (g : EuclideanSpace ℂ (Fin L)) (a b : ℕ) :
    LinearMap.ker (gaborAnalysisVecOp g a b) =
      (Submodule.span ℂ (Set.range fun p : Fin (L / a) × Fin (L / b) ↦
        discreteGaborAtom g a b p.1 p.2))ᗮ := by
  let v : Fin (L / a) × Fin (L / b) → EuclideanSpace ℂ (Fin L) :=
    fun p ↦ discreteGaborAtom g a b p.1 p.2
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_orthogonal]
  constructor
  · intro hx u hu
    have hpt : ∀ p : Fin (L / a) × Fin (L / b), ⟪v p, x⟫_ℂ = 0 := fun p ↦ by
      have hp := congrFun hx p
      rwa [Pi.zero_apply, gaborAnalysisVecOp_eq_tauCeti_analysisMap,
        TauCeti.analysisMap_apply] at hp
    refine Submodule.span_induction (p := fun u _ ↦ ⟪u, x⟫_ℂ = 0) ?_ ?_ ?_ ?_ hu
    · rintro y ⟨p, rfl⟩
      exact hpt p
    · exact inner_zero_left x
    · intro y z _ _ hy hz
      rw [inner_add_left, hy, hz, add_zero]
    · intro c y _ hy
      rw [inner_smul_left, hy, mul_zero]
  · intro hx
    ext p
    rw [Pi.zero_apply, gaborAnalysisVecOp_eq_tauCeti_analysisMap, TauCeti.analysisMap_apply]
    exact hx (v p) (Submodule.subset_span ⟨p, rfl⟩)

/-- A discrete Gabor system `(g, a, b)` is a frame if and only if `0 < L`, `a ∣ L`, `b ∣ L`, and
the flattened Gabor analysis operator `gaborAnalysisVecOp g a b` is injective. -/
theorem isDiscreteGaborFrame_iff_injective_gaborAnalysisVecOp {L : ℕ}
    {g : EuclideanSpace ℂ (Fin L)} {a b : ℕ} :
    IsDiscreteGaborFrame g a b ↔
      0 < L ∧ a ∣ L ∧ b ∣ L ∧ Function.Injective (gaborAnalysisVecOp g a b) := by
  rw [isDiscreteGaborFrame_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [← LinearMap.ker_eq_bot, ker_gaborAnalysisVecOp_eq_orthogonal_span]
  let S : Submodule ℂ (EuclideanSpace ℂ (Fin L)) :=
    Submodule.span ℂ (Set.range fun p : Fin (L / a) × Fin (L / b) ↦
      discreteGaborAtom g a b p.1 p.2)
  have hcompl : Sᗮ = ⊥ ↔ S = ⊤ := by
    constructor
    · intro hbot
      have hss : Sᗮᗮ = ⊤ := by rw [hbot, Submodule.bot_orthogonal_eq_top]
      have hcl : CompleteSpace S := (S.isClosed_of_finiteDimensional).isComplete.completeSpace_coe
      rwa [S.orthogonal_orthogonal] at hss
    · intro htop
      rw [htop, Submodule.top_orthogonal_eq_bot]
  exact hcompl.symm

/-- A discrete Gabor system `(g, a, b)` is a frame if and only if `0 < L`, `a ∣ L`, `b ∣ L`, and
the matrix Gabor analysis operator `gaborAnalysisOp g a b` is injective. -/
theorem isDiscreteGaborFrame_iff_injective_gaborAnalysisOp {L : ℕ}
    {g : EuclideanSpace ℂ (Fin L)} {a b : ℕ} :
    IsDiscreteGaborFrame g a b ↔
      0 < L ∧ a ∣ L ∧ b ∣ L ∧ Function.Injective (gaborAnalysisOp g a b) := by
  rw [isDiscreteGaborFrame_iff_injective_gaborAnalysisVecOp]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hinj x y hxy
    refine hinj ?_
    ext p
    rw [gaborAnalysisVecOp_apply, gaborAnalysisVecOp_apply, hxy]
  · intro hinj x y hxy
    refine hinj ?_
    ext m n
    simpa only [gaborAnalysisVecOp_apply] using congrFun hxy (n, m)

/-- A discrete Gabor system `(g, a, b)` is a frame if and only if `0 < L`, `a ∣ L`, `b ∣ L`, and
its atoms satisfy the Hilbert frame bounds `A * ‖x‖ ^ 2 ≤ ∑ p, ‖⟪atom p, x⟫‖ ^ 2 ≤ B * ‖x‖ ^ 2`
for some `0 < A ≤ B`. -/
theorem isDiscreteGaborFrame_iff_isHilbertFrame {L : ℕ}
    {g : EuclideanSpace ℂ (Fin L)} {a b : ℕ} :
    IsDiscreteGaborFrame g a b ↔ 0 < L ∧ a ∣ L ∧ b ∣ L ∧
      ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ
        (fun p : Fin (L / a) × Fin (L / b) ↦ discreteGaborAtom g a b p.1 p.2) A B := by
  let v : Fin (L / a) × Fin (L / b) → EuclideanSpace ℂ (Fin L) :=
    fun p ↦ discreteGaborAtom g a b p.1 p.2
  rw [isDiscreteGaborFrame_iff_injective_gaborAnalysisVecOp]
  refine and_congr_right fun hL ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hinj
    let f : EuclideanSpace ℂ (Fin L) → ℝ := fun x ↦ ∑ p, ‖⟪v p, x⟫_ℂ‖ ^ 2
    have hf_cont : Continuous f := by
      change Continuous fun x : EuclideanSpace ℂ (Fin L) ↦ ∑ p, ‖⟪v p, x⟫_ℂ‖ ^ 2
      fun_prop
    let S : Set (EuclideanSpace ℂ (Fin L)) := Metric.sphere 0 1
    have hS_comp : IsCompact S := isCompact_sphere 0 1
    have hS_ne : S.Nonempty := by
      refine ⟨WithLp.toLp 2 fun i : Fin L ↦ if i.1 = 0 then (1 : ℂ) else 0, ?_⟩
      simp only [S, Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
      have hsum : ∑ i : Fin L, ‖if i.1 = 0 then (1 : ℂ) else 0‖ ^ 2 = 1 := by
        have h0 : (⟨0, hL⟩ : Fin L) ∈ Finset.univ := Finset.mem_univ _
        rw [Finset.sum_eq_single ⟨0, hL⟩ (fun i _ hi ↦ by
          have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
          simp [hi0]) (fun h ↦ (h h0).elim)]
        simp
      simp [hsum]
    obtain ⟨uMin, huMin_mem, huMin⟩ := hS_comp.exists_isMinOn hS_ne hf_cont.continuousOn
    obtain ⟨uMax, huMax_mem, huMax⟩ := hS_comp.exists_isMaxOn hS_ne hf_cont.continuousOn
    have huMin_pos : 0 < f uMin := by
      have hne0 : uMin ≠ 0 := by
        intro h0
        simp only [S, Metric.mem_sphere, dist_zero_right, h0, norm_zero] at huMin_mem
        exact zero_ne_one huMin_mem
      have hve0 : gaborAnalysisVecOp g a b uMin ≠ 0 := by
        intro h0
        exact hne0 (hinj (h0.trans (map_zero (gaborAnalysisVecOp g a b)).symm))
      have hex : ∃ p, gaborAnalysisVecOp g a b uMin p ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hve0 (funext hall)
      obtain ⟨p, hp⟩ := hex
      rw [gaborAnalysisVecOp_eq_tauCeti_analysisMap, TauCeti.analysisMap_apply] at hp
      have hp_pos : 0 < ‖⟪v p, uMin⟫_ℂ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hp)
      change 0 < ∑ q, ‖⟪v q, uMin⟫_ℂ‖ ^ 2
      exact lt_of_lt_of_le hp_pos
        (Finset.single_le_sum (fun q _ ↦ sq_nonneg ‖⟪v q, uMin⟫_ℂ‖) (Finset.mem_univ p))
    have hf_smul (r : ℝ) (x : EuclideanSpace ℂ (Fin L)) : f (r • x) = r ^ 2 * f x := by
      change ∑ p, ‖⟪v p, r • x⟫_ℂ‖ ^ 2 = r ^ 2 * ∑ p, ‖⟪v p, x⟫_ℂ‖ ^ 2
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right, norm_mul, RCLike.norm_ofReal,
        mul_pow, sq_abs]
    refine ⟨f uMin, f uMax, InnerProductSpace.isHilbertFrame_iff.mpr ⟨huMin_pos, ?_, fun x ↦ ?_⟩⟩
    · exact huMax huMin_mem
    · refine ⟨Summable.of_finite, ?_⟩
      rw [tsum_fintype]
      by_cases hx : x = 0
      · subst hx
        simp [f]
      · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
        let u : EuclideanSpace ℂ (Fin L) := ‖x‖⁻¹ • x
        have hu_mem : u ∈ S := by
          simp only [S, Metric.mem_sphere, dist_zero_right, u, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']
        have hx_eq : x = ‖x‖ • u := by
          simp [u, smul_smul, mul_inv_cancel₀ hnorm_pos.ne']
        have hfx : ∑ p, ‖⟪v p, x⟫_ℂ‖ ^ 2 = ‖x‖ ^ 2 * f u := by
          change f x = ‖x‖ ^ 2 * f u
          conv_lhs => rw [hx_eq]
          rw [hf_smul]
        change f uMin * ‖x‖ ^ 2 ≤ ∑ p, ‖⟪v p, x⟫_ℂ‖ ^ 2 ∧
          ∑ p, ‖⟪v p, x⟫_ℂ‖ ^ 2 ≤ f uMax * ‖x‖ ^ 2
        rw [hfx]
        exact ⟨by
            rw [mul_comm (f uMin)]
            exact mul_le_mul_of_nonneg_left (huMin hu_mem) (sq_nonneg _),
          by
            rw [mul_comm (f uMax)]
            exact mul_le_mul_of_nonneg_left (huMax hu_mem) (sq_nonneg _)⟩
  · rintro ⟨A, B, hf⟩ x y hxy
    rw [← sub_eq_zero]
    refine hf.eq_zero_of_forall_inner_eq_zero fun p ↦ ?_
    rw [inner_sub_right, sub_eq_zero]
    have hp := congrFun hxy p
    simpa only [gaborAnalysisVecOp_eq_tauCeti_analysisMap, TauCeti.analysisMap_apply] using hp

private lemma sum_exp_phase_fin {L : ℕ} (hL : 0 < L) (l₁ l₂ : Fin L) :
    ∑ m : Fin L,
      Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * ((l₁.1 : ℂ) - (l₂.1 : ℂ)) / (L : ℂ)) =
      if l₁ = l₂ then (L : ℂ) else 0 := by
  let θ : ℂ := 2 * Real.pi * Complex.I * ((l₁.1 : ℂ) - (l₂.1 : ℂ)) / (L : ℂ)
  let z : ℂ := Complex.exp θ
  have hterm (m : Fin L) :
      Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) *
        ((l₁.1 : ℂ) - (l₂.1 : ℂ)) / (L : ℂ)) = z ^ m.1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (m.1 : ℂ) * ((l₁.1 : ℂ) - (l₂.1 : ℂ)) / (L : ℂ) =
        (m.1 : ℂ) * θ by simp only [θ]; ring, Complex.exp_nat_mul]
  simp_rw [hterm, Fin.sum_univ_eq_sum_range]
  by_cases hl : l₁ = l₂
  · subst hl
    simp [z, θ]
  · simp only [hl, ↓reduceIte]
    have hL_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
    have hzL : z ^ L = 1 := by
      rw [show z ^ L = Complex.exp ((L : ℂ) * θ) from (Complex.exp_nat_mul θ L).symm]
      have hmul :
          (L : ℂ) * θ = (((l₁.1 : ℤ) - (l₂.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [θ]
        field_simp [hL_ne]
        push_cast
        ring
      rw [hmul]
      exact Complex.exp_int_mul_two_pi_mul_I ((l₁.1 : ℤ) - (l₂.1 : ℤ))
    have hz_ne : z ≠ 1 := by
      intro hz1
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hz1
      have hmul : (L : ℂ) * θ = (L : ℂ) * (k * (2 * Real.pi * Complex.I)) :=
        congrArg (fun w : ℂ ↦ (L : ℂ) * w) hk
      have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have h2 : (((l₁.1 : ℤ) - (l₂.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) =
          (((k * (L : ℤ) : ℤ) : ℂ)) * (2 * Real.pi * Complex.I) := by
        calc (((l₁.1 : ℤ) - (l₂.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
            = (L : ℂ) * θ := by simp only [θ]; field_simp [hL_ne]; push_cast; ring
          _ = (L : ℂ) * (k * (2 * Real.pi * Complex.I)) := hmul
          _ = (((k * (L : ℤ) : ℤ) : ℂ)) * (2 * Real.pi * Complex.I) := by push_cast; ring
      have hz_eq : ((l₁.1 : ℤ) - (l₂.1 : ℤ) : ℤ) = k * (L : ℤ) :=
        Int.cast_injective (mul_right_cancel₀ hpi h2)
      have hl1 : (l₁.1 : ℤ) < L := Int.ofNat_lt.mpr l₁.2
      have hl2 : (l₂.1 : ℤ) < L := Int.ofNat_lt.mpr l₂.2
      have hk0 : k = 0 := by
        rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
        · have : k * (L : ℤ) ≤ -(L : ℤ) := by nlinarith
          omega
        · rfl
        · have : (L : ℤ) ≤ k * (L : ℤ) := by nlinarith
          omega
      rw [hk0, zero_mul, sub_eq_zero] at hz_eq
      exact hl (Fin.ext (Int.ofNat.inj hz_eq))
    have hgeom := geom_sum_mul z L
    rw [hzL, sub_self] at hgeom
    exact mul_eq_zero.mp hgeom |>.resolve_right (sub_ne_zero.mpr hz_ne)

private lemma shiftIdx_right_bijective {L : ℕ} (l : Fin L) :
    Function.Bijective (fun n : Fin L ↦ shiftIdx l n.1) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun n₁ n₂ h ↦ ?_, rfl⟩
  have : NeZero L := ⟨l.pos.ne'⟩
  have hz : ((shiftIdx l n₁.1).1 : ZMod L) = ((shiftIdx l n₂.1).1 : ZMod L) :=
    congrArg (fun k : Fin L ↦ (k.1 : ZMod L)) h
  rw [zmod_shiftIdx, zmod_shiftIdx, sub_right_inj] at hz
  ext
  have hval := congrArg ZMod.val hz
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt n₁.2, Nat.mod_eq_of_lt n₂.2] using hval

/-- Parseval-type identity for the unit-lattice `(1, 1)` discrete Gabor system:
`∑ p, ‖⟪g_{p.1, p.2}, x⟫‖ ^ 2 = L * ‖g‖ ^ 2 * ‖x‖ ^ 2`. -/
theorem sum_norm_inner_discreteGaborAtom_one_one {L : ℕ} (hL : 0 < L)
    (g x : EuclideanSpace ℂ (Fin L)) :
    ∑ p : Fin (L / 1) × Fin (L / 1), ‖⟪discreteGaborAtom g 1 1 p.1 p.2, x⟫_ℂ‖ ^ 2 =
      (L : ℝ) * ‖g‖ ^ 2 * ‖x‖ ^ 2 := by
  have hdiv : L / 1 = L := Nat.div_one L
  let e : Fin (L / 1) ≃ Fin L := finCongr hdiv
  have he_val (k : Fin (L / 1)) : (e k).1 = k.1 := rfl
  rw [Fintype.sum_prod_type]
  apply RCLike.ofReal_injective (K := ℂ)
  simp only [RCLike.ofReal_sum, RCLike.ofReal_mul, RCLike.ofReal_pow, RCLike.ofReal_natCast]
  have hterm (n m : Fin (L / 1)) :
      (RCLike.ofReal (K := ℂ) ‖⟪discreteGaborAtom g 1 1 n m, x⟫_ℂ‖) ^ 2 =
        ∑ l₁ : Fin L, ∑ l₂ : Fin L,
          Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) *
            ((l₁.1 : ℂ) - (l₂.1 : ℂ)) / (L : ℂ)) *
          (g (shiftIdx l₁ n.1) * star (g (shiftIdx l₂ n.1)) * (star (x l₁) * x l₂)) := by
    rw [← RCLike.conj_mul, inner_conj_symm]
    simp only [PiLp.inner_apply, RCLike.inner_apply, discreteGaborAtom_apply, Complex.star_def,
      map_mul, ← Complex.exp_conj, Nat.cast_one, mul_one]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ ?_
    have hconj : (starRingEnd ℂ) (2 * (Real.pi : ℂ) * Complex.I * (m.1 : ℂ) *
        (l₂.1 : ℂ) / (L : ℂ)) =
        -(2 * (Real.pi : ℂ) * Complex.I * (m.1 : ℂ) * (l₂.1 : ℂ) / (L : ℂ)) := by
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_natCast]
      ring
    rw [hconj]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * (l₁.1 : ℂ) / (L : ℂ)) *
        Complex.exp (-(2 * Real.pi * Complex.I * (m.1 : ℂ) * (l₂.1 : ℂ) / (L : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) *
          ((l₁.1 : ℂ) - (l₂.1 : ℂ)) / (L : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    calc (Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * (l₁.1 : ℂ) / (L : ℂ)) *
            g (shiftIdx l₁ n.1)) * (starRingEnd ℂ) (x l₁) *
          (x l₂ * (Complex.exp (-(2 * Real.pi * Complex.I * (m.1 : ℂ) * (l₂.1 : ℂ) / (L : ℂ))) *
            (starRingEnd ℂ) (g (shiftIdx l₂ n.1))))
        = (Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * (l₁.1 : ℂ) / (L : ℂ)) *
            Complex.exp (-(2 * Real.pi * Complex.I * (m.1 : ℂ) * (l₂.1 : ℂ) / (L : ℂ)))) *
            (g (shiftIdx l₁ n.1) * (starRingEnd ℂ) (g (shiftIdx l₂ n.1)) *
              ((starRingEnd ℂ) (x l₁) * x l₂)) := by ring
      _ = Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) *
            ((l₁.1 : ℂ) - (l₂.1 : ℂ)) / (L : ℂ)) *
            (g (shiftIdx l₁ n.1) * (starRingEnd ℂ) (g (shiftIdx l₂ n.1)) *
              ((starRingEnd ℂ) (x l₁) * x l₂)) := by rw [hexp]
  simp_rw [hterm]
  have hinner_m (n : Fin (L / 1)) :
      (∑ m : Fin (L / 1), ∑ l₁ : Fin L, ∑ l₂ : Fin L,
        Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * ((l₁.1 : ℂ) - (l₂.1 : ℂ)) / (L : ℂ)) *
        (g (shiftIdx l₁ n.1) * star (g (shiftIdx l₂ n.1)) * (star (x l₁) * x l₂))) =
      ∑ l : Fin L, (L : ℂ) *
        (g (shiftIdx l n.1) * star (g (shiftIdx l n.1)) * (star (x l) * x l)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
    rw [Finset.sum_comm]
    have hdiag : (∑ l₂ : Fin L, ∑ m : Fin (L / 1),
        Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * ((l₁.1 : ℂ) - (l₂.1 : ℂ)) / (L : ℂ)) *
        (g (shiftIdx l₁ n.1) * star (g (shiftIdx l₂ n.1)) * (star (x l₁) * x l₂))) =
        ∑ l₂ : Fin L, (if l₁ = l₂ then (L : ℂ) else 0) *
          (g (shiftIdx l₁ n.1) * star (g (shiftIdx l₂ n.1)) * (star (x l₁) * x l₂)) := by
      refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
      rw [← Finset.sum_mul]
      congr 1
      calc ∑ m : Fin (L / 1), Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) *
              ((l₁.1 : ℂ) - (l₂.1 : ℂ)) / (L : ℂ))
          = ∑ m : Fin L, Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) *
              ((l₁.1 : ℂ) - (l₂.1 : ℂ)) / (L : ℂ)) :=
            Fintype.sum_bijective e e.bijective _ _ fun m ↦ by simp [he_val]
        _ = if l₁ = l₂ then (L : ℂ) else 0 := sum_exp_phase_fin hL l₁ l₂
    rw [hdiag]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp_rw [hinner_m]
  rw [Finset.sum_comm]
  have hfinal : (∑ l : Fin L, ∑ n : Fin (L / 1), (L : ℂ) *
      (g (shiftIdx l n.1) * star (g (shiftIdx l n.1)) * (star (x l) * x l))) =
      (L : ℂ) * (∑ k : Fin L, g k * star (g k)) * (∑ l : Fin L, star (x l) * x l) := by
    have hrow (l : Fin L) :
        (∑ n : Fin (L / 1), (L : ℂ) *
          (g (shiftIdx l n.1) * star (g (shiftIdx l n.1)) * (star (x l) * x l))) =
        (L : ℂ) * (∑ k : Fin L, g k * star (g k)) * (star (x l) * x l) := by
      calc (∑ n : Fin (L / 1), (L : ℂ) *
              (g (shiftIdx l n.1) * star (g (shiftIdx l n.1)) * (star (x l) * x l)))
          = (L : ℂ) * (∑ n : Fin (L / 1), g (shiftIdx l n.1) * star (g (shiftIdx l n.1))) *
              (star (x l) * x l) := by
            rw [← Finset.mul_sum, ← Finset.sum_mul, ← mul_assoc]
        _ = (L : ℂ) * (∑ n : Fin L, g (shiftIdx l n.1) * star (g (shiftIdx l n.1))) *
              (star (x l) * x l) := by
            congr 2
            exact Fintype.sum_bijective e e.bijective _ _ fun n ↦ by simp [he_val]
        _ = (L : ℂ) * (∑ k : Fin L, g k * star (g k)) * (star (x l) * x l) := by
            congr 2
            exact Fintype.sum_bijective (fun n : Fin L ↦ shiftIdx l n.1)
              (shiftIdx_right_bijective l) _ _ fun _ ↦ rfl
    simp_rw [hrow, ← Finset.mul_sum]
  rw [hfinal]
  have hnorm_g : (∑ k : Fin L, g k * star (g k)) = (RCLike.ofReal (K := ℂ) ‖g‖) ^ 2 := by
    rw [← RCLike.ofReal_pow (K := ℂ), EuclideanSpace.norm_sq_eq, RCLike.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm, Complex.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
  have hnorm_x : (∑ l : Fin L, star (x l) * x l) = (RCLike.ofReal (K := ℂ) ‖x‖) ^ 2 := by
    rw [← RCLike.ofReal_pow (K := ℂ), EuclideanSpace.norm_sq_eq, RCLike.ofReal_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Complex.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
  rw [hnorm_g, hnorm_x]

/-- When `0 < L` and `g ≠ 0`, the unit-lattice `(1, 1)` discrete Gabor system is an
`(L * ‖g‖ ^ 2)`-tight frame on `EuclideanSpace ℂ (Fin L)`. -/
theorem isTightFrame_discreteGabor_one_one {L : ℕ} (hL : 0 < L)
    {g : EuclideanSpace ℂ (Fin L)} (hg : g ≠ 0) :
    InnerProductSpace.IsTightFrame ℂ
      (fun p : Fin (L / 1) × Fin (L / 1) ↦ discreteGaborAtom g 1 1 p.1 p.2)
      ((L : ℝ) * ‖g‖ ^ 2) := by
  rw [InnerProductSpace.isTightFrame_iff, InnerProductSpace.isHilbertFrame_iff]
  refine ⟨mul_pos (Nat.cast_pos.mpr hL) (sq_pos_of_pos (norm_pos_iff.mpr hg)), le_rfl, fun x ↦ ?_⟩
  refine ⟨Summable.of_finite, ?_⟩
  rw [tsum_fintype, sum_norm_inner_discreteGaborAtom_one_one hL g x]
  exact ⟨le_rfl, le_rfl⟩

/-- When `0 < L` and `g ≠ 0`, the unit-lattice `(1, 1)` discrete Gabor system `(g, 1, 1)` is a
discrete Gabor frame on `EuclideanSpace ℂ (Fin L)`. -/
theorem isDiscreteGaborFrame_one_one_of_ne_zero {L : ℕ} (hL : 0 < L)
    {g : EuclideanSpace ℂ (Fin L)} (hg : g ≠ 0) :
    IsDiscreteGaborFrame g 1 1 := by
  rw [isDiscreteGaborFrame_iff_isHilbertFrame]
  exact ⟨hL, one_dvd L, one_dvd L, (L : ℝ) * ‖g‖ ^ 2, (L : ℝ) * ‖g‖ ^ 2,
    InnerProductSpace.isTightFrame_iff.mp (isTightFrame_discreteGabor_one_one hL hg)⟩

end FrameCharacterizations

/-! ### Cardinality bounds and line 515 counterexample -/

section CardinalityBounds

/-- Every discrete Gabor frame `(g, a, b)` on `ℂ^L` has at least `L` atoms:
`L ≤ (L / a) * (L / b)`. -/
theorem le_card_gaborIndex_of_isDiscreteGaborFrame {L : ℕ} {g : EuclideanSpace ℂ (Fin L)}
    {a b : ℕ} (h : IsDiscreteGaborFrame g a b) :
    L ≤ Fintype.card (Fin (L / a) × Fin (L / b)) := by
  let v : Fin (L / a) × Fin (L / b) → EuclideanSpace ℂ (Fin L) :=
    fun p ↦ discreteGaborAtom g a b p.1 p.2
  have hsurj : Function.Surjective (TauCeti.synthesisMap ℂ v) :=
    LinearMap.range_eq_top.mp ((TauCeti.range_synthesisMap v).trans h.span_eq_top)
  have hle : Module.finrank ℂ (EuclideanSpace ℂ (Fin L)) ≤
      Module.finrank ℂ (EuclideanSpace ℂ (Fin (L / a) × Fin (L / b))) :=
    LinearMap.finrank_le_finrank_of_surjective hsurj
  simpa [finrank_euclideanSpace_fin, finrank_euclideanSpace] using hle

/-- Sharp redundancy inequality for discrete Gabor frames: every discrete Gabor frame `(g, a, b)`
on `ℂ^L` satisfies `a * b ≤ L`. -/
theorem mul_le_of_isDiscreteGaborFrame {L : ℕ} {g : EuclideanSpace ℂ (Fin L)}
    {a b : ℕ} (h : IsDiscreteGaborFrame g a b) :
    a * b ≤ L := by
  have hle := le_card_gaborIndex_of_isDiscreteGaborFrame h
  rw [card_gaborIndex_eq h.dvd_time h.dvd_freq] at hle
  have hab_pos : 0 < a * b := Nat.mul_pos h.pos_time h.pos_freq
  have hmul : L * (a * b) ≤ L ^ 2 := (Nat.le_div_iff_mul_le hab_pos).mp hle
  rw [sq] at hmul
  exact Nat.le_of_mul_le_mul_left hmul h.pos_dim

/-- For a discrete Gabor frame `(g, a, b)` on `ℂ^L`, strict inequality `a * b < L` holds if and
only if the Gabor system is strictly overcomplete (`L < (L / a) * (L / b)`). -/
theorem mul_lt_iff_card_gt_of_isDiscreteGaborFrame {L : ℕ} {g : EuclideanSpace ℂ (Fin L)}
    {a b : ℕ} (h : IsDiscreteGaborFrame g a b) :
    a * b < L ↔ L < Fintype.card (Fin (L / a) × Fin (L / b)) := by
  have hprod : Fintype.card (Fin (L / a) × Fin (L / b)) * (a * b) = L * L := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    calc (L / a) * (L / b) * (a * b)
        = (a * (L / a)) * (b * (L / b)) := by ring
      _ = L * L := by rw [Nat.mul_div_cancel' h.dvd_time, Nat.mul_div_cancel' h.dvd_freq]
  have hab_pos : 0 < a * b := Nat.mul_pos h.pos_time h.pos_freq
  constructor
  · intro hlt
    have hmul : L * (a * b) < L * L := Nat.mul_lt_mul_of_pos_left hlt h.pos_dim
    rw [← hprod] at hmul
    exact Nat.lt_of_mul_lt_mul_right hmul
  · intro hlt
    have hmul : L * (a * b) < Fintype.card (Fin (L / a) × Fin (L / b)) * (a * b) :=
      Nat.mul_lt_mul_of_pos_right hlt hab_pos
    rw [hprod] at hmul
    exact Nat.lt_of_mul_lt_mul_left hmul

/-- Counterexample to the strict inequality `a * b < L` for discrete Gabor frames:
for `L = 3`, `(a, b) = (1, 3)`, and `g = e₀`, the Gabor atoms form the standard basis of `ℂ^3`,
so `(g, 1, 3)` is a discrete Gabor frame with `1 * 3 = 3`. -/
theorem exists_isDiscreteGaborFrame_mul_eq_dim :
    ∃ g : EuclideanSpace ℂ (Fin 3), IsDiscreteGaborFrame g 1 3 ∧ 1 * 3 = 3 := by
  let g : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℂ)
  refine ⟨g, ?_, rfl⟩
  rw [isDiscreteGaborFrame_iff]
  refine ⟨by norm_num, one_dvd 3, dvd_refl 3, ?_⟩
  rw [eq_top_iff]
  intro x _
  have hatom (k : Fin 3) :
      discreteGaborAtom g 1 3 ⟨k.1, by omega⟩ ⟨0, by norm_num⟩ =
        EuclideanSpace.single k (1 : ℂ) := by
    ext l
    rw [discreteGaborAtom_apply]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, one_mul, g]
    fin_cases k <;> fin_cases l <;> simp [Fin.ext_iff]
  have hx : x = ∑ k : Fin 3, x k • discreteGaborAtom g 1 3 ⟨k.1, by omega⟩ ⟨0, by norm_num⟩ := by
    simp_rw [hatom]
    ext l
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hx]
  exact Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(⟨k.1, by omega⟩, ⟨0, by norm_num⟩), rfl⟩)

end CardinalityBounds

/-! ### Analysis `l1` optimization (`\eqref{regl1}` and `\eqref{regl1d}`) -/

section AnalysisOptimization

private lemma csFeasibleSet_eq_preimage_closedBall {L K : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : EuclideanSpace 𝕜 (Fin L) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin K))
    (y : EuclideanSpace 𝕜 (Fin K)) (η : ℝ) :
    csFeasibleSet A y η = A ⁻¹' Metric.closedBall y η := by
  ext x
  simp only [mem_csFeasibleSet_iff, Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm]

/-- The analysis Compressed Sensing feasible set `{x : ‖A x - y‖ ≤ η}` is `ℝ`-convex. -/
theorem convex_csFeasibleSet {L K : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : EuclideanSpace 𝕜 (Fin L) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin K))
    (y : EuclideanSpace 𝕜 (Fin K)) (η : ℝ) :
    Convex ℝ (csFeasibleSet A y η) := by
  rw [csFeasibleSet_eq_preimage_closedBall]
  exact (convex_closedBall y η).linear_preimage (A.restrictScalars ℝ)

/-- The analysis Compressed Sensing feasible set `{x : ‖A x - y‖ ≤ η}` is closed. -/
theorem isClosed_csFeasibleSet {L K : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : EuclideanSpace 𝕜 (Fin L) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin K))
    (y : EuclideanSpace 𝕜 (Fin K)) (η : ℝ) :
    IsClosed (csFeasibleSet A y η) := by
  rw [csFeasibleSet_eq_preimage_closedBall]
  exact Metric.isClosed_closedBall.preimage A.continuous_of_finiteDimensional

/-- The analysis denoising feasible set `{x : ‖x - y‖ ≤ η}` is `ℝ`-convex. -/
theorem convex_denoisingFeasibleSet {L : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (y : EuclideanSpace 𝕜 (Fin L)) (η : ℝ) :
    Convex ℝ (denoisingFeasibleSet y η) := by
  rw [denoisingFeasibleSet_eq_closedBall]
  exact convex_closedBall y η

/-- The analysis denoising feasible set `{x : ‖x - y‖ ≤ η}` is closed. -/
theorem isClosed_denoisingFeasibleSet {L : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (y : EuclideanSpace 𝕜 (Fin L)) (η : ℝ) :
    IsClosed (denoisingFeasibleSet y η) := by
  rw [denoisingFeasibleSet_eq_closedBall]
  exact Metric.isClosed_closedBall

/-- The analysis denoising feasible set `{x : ‖x - y‖ ≤ η}` is compact. -/
theorem isCompact_denoisingFeasibleSet {L : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (y : EuclideanSpace 𝕜 (Fin L)) (η : ℝ) :
    IsCompact (denoisingFeasibleSet y η) := by
  rw [denoisingFeasibleSet_eq_closedBall]
  exact isCompact_closedBall y η

/-- The `l1` norm of the flattened Gabor analysis vector `gaborAnalysisVecOp g a b x` equals the
double sum `∑ m, ∑ n, ‖gaborAnalysisOp g a b x m n‖` over the time-frequency lattice. -/
theorem l1Norm_gaborAnalysisVecOp_eq {L : ℕ} (g : EuclideanSpace ℂ (Fin L)) (a b : ℕ)
    (x : EuclideanSpace ℂ (Fin L)) :
    l1Norm (gaborAnalysisVecOp g a b x) =
      ∑ m : Fin (L / b), ∑ n : Fin (L / a), ‖gaborAnalysisOp g a b x m n‖ := by
  rw [l1Norm_def]
  simp only [gaborAnalysisVecOp_apply]
  rw [Fintype.sum_prod_type_right]

/-- For any finite-dimensional linear analysis operator `Φ` and noise bound `0 ≤ η`, the analysis
denoising problem attains a minimizer. -/
theorem exists_isAnalysisDenoisingMinimizer {L : ℕ} {P 𝕜 : Type*} [Fintype P] [RCLike 𝕜]
    (Φ : EuclideanSpace 𝕜 (Fin L) →ₗ[𝕜] (P → 𝕜))
    (y : EuclideanSpace 𝕜 (Fin L)) (η : ℝ) (hη : 0 ≤ η) :
    ∃ x₀, IsAnalysisDenoisingMinimizer Φ y η x₀ := by
  have hcomp : IsCompact (denoisingFeasibleSet y η) := isCompact_denoisingFeasibleSet y η
  have hne : (denoisingFeasibleSet y η).Nonempty := ⟨y, by simp [mem_denoisingFeasibleSet_iff, hη]⟩
  have hcont : Continuous (fun x : EuclideanSpace 𝕜 (Fin L) ↦ l1Norm (Φ x)) :=
    continuous_l1Norm.comp Φ.continuous_of_finiteDimensional
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  exact ⟨x₀, isAnalysisDenoisingMinimizer_iff.mpr ⟨hx₀_mem, hx₀_min⟩⟩

private lemma exists_coercive_l1Norm_bound {L : ℕ} {P 𝕜 𝕜' : Type*} [Fintype P] [RCLike 𝕜]
    [RCLike 𝕜'] {Φ : EuclideanSpace 𝕜 (Fin L) →ₗ[ℝ] (P → 𝕜')} (hΦ : Function.Injective Φ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : EuclideanSpace 𝕜 (Fin L), c * ‖x‖ ≤ l1Norm (Φ x) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    have hx0 : x = 0 := Subsingleton.elim x 0
    simp [hx0]
  have hcont : Continuous (fun x : EuclideanSpace 𝕜 (Fin L) ↦ l1Norm (Φ x)) :=
    continuous_l1Norm.comp Φ.continuous_of_finiteDimensional
  let S : Set (EuclideanSpace 𝕜 (Fin L)) := Metric.sphere 0 1
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  have hS_ne : S.Nonempty := by
    refine ⟨WithLp.toLp 2 fun i : Fin L ↦ if i.1 = 0 then (1 : 𝕜) else 0, ?_⟩
    simp only [S, Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin L, ‖if i.1 = 0 then (1 : 𝕜) else 0‖ ^ 2 = 1 := by
      have h0 : (⟨0, hL⟩ : Fin L) ∈ Finset.univ := Finset.mem_univ _
      rw [Finset.sum_eq_single ⟨0, hL⟩ (fun i _ hi ↦ by
        have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
        simp [hi0]) (fun h ↦ (h h0).elim)]
      simp
    simp [hsum]
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := hS_comp.exists_isMinOn hS_ne hcont.continuousOn
  have hu₀_pos : 0 < l1Norm (Φ u₀) := by
    have hne0 : u₀ ≠ 0 := by
      intro h0
      simp only [S, Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hu₀_mem
      exact zero_ne_one hu₀_mem
    have hΦ_ne0 : Φ u₀ ≠ 0 := fun h0 ↦ hne0 (hΦ (h0.trans (map_zero Φ).symm))
    exact lt_of_le_of_ne (l1Norm_nonneg (Φ u₀))
      (fun h0 ↦ hΦ_ne0 ((l1Norm_eq_zero_iff (Φ u₀)).mp h0.symm))
  refine ⟨l1Norm (Φ u₀), hu₀_pos, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx
    simp
  · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : EuclideanSpace 𝕜 (Fin L) := ‖x‖⁻¹ • x
    have hu_mem : u ∈ S := by
      simp only [S, Metric.mem_sphere, dist_zero_right, u, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']
    have hsmul : l1Norm (Φ (‖x‖ • u)) = ‖x‖ * l1Norm (Φ u) := by
      rw [Φ.map_smul, l1Norm_real_smul, abs_of_nonneg hnorm_pos.le]
    have hx_eq : x = ‖x‖ • u := by
      simp [u, smul_smul, mul_inv_cancel₀ hnorm_pos.ne']
    calc l1Norm (Φ u₀) * ‖x‖
        = ‖x‖ * l1Norm (Φ u₀) := mul_comm _ _
      _ ≤ ‖x‖ * l1Norm (Φ u) := mul_le_mul_of_nonneg_left (hu₀_min hu_mem) hnorm_pos.le
      _ = l1Norm (Φ x) := by rw [← hsmul, ← hx_eq]

private lemma exists_isMinOn_l1Norm_cs_realLinear {L K : ℕ} {P 𝕜 𝕜' : Type*} [Fintype P]
    [RCLike 𝕜] [RCLike 𝕜'] {Φ : EuclideanSpace 𝕜 (Fin L) →ₗ[ℝ] (P → 𝕜')}
    {A : EuclideanSpace 𝕜 (Fin L) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin K)}
    {y : EuclideanSpace 𝕜 (Fin K)} {η : ℝ}
    (hΦ : Function.Injective Φ) (hne : (csFeasibleSet A y η).Nonempty) :
    ∃ x₀ ∈ csFeasibleSet A y η,
      IsMinOn (fun x ↦ l1Norm (Φ x)) (csFeasibleSet A y η) x₀ := by
  obtain ⟨c, hc_pos, hc⟩ := exists_coercive_l1Norm_bound hΦ
  obtain ⟨x₁, hx₁⟩ := hne
  let R : ℝ := max ‖x₁‖ (l1Norm (Φ x₁) / c)
  let Kset : Set (EuclideanSpace 𝕜 (Fin L)) := csFeasibleSet A y η ∩ Metric.closedBall 0 R
  have hK_comp : IsCompact Kset :=
    (isCompact_closedBall 0 R).inter_left (isClosed_csFeasibleSet A y η)
  have hx₁_mem : x₁ ∈ Kset :=
    ⟨hx₁, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact le_max_left _ _)⟩
  have hcont : Continuous (fun x : EuclideanSpace 𝕜 (Fin L) ↦ l1Norm (Φ x)) :=
    continuous_l1Norm.comp Φ.continuous_of_finiteDimensional
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := hK_comp.exists_isMinOn ⟨x₁, hx₁_mem⟩ hcont.continuousOn
  refine ⟨x₀, hx₀_mem.1, fun x hx ↦ ?_⟩
  by_cases hball : x ∈ Metric.closedBall 0 R
  · exact hx₀_min ⟨hx, hball⟩
  · have hlt_R : R < ‖x‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hball
    have hdiv_lt : l1Norm (Φ x₁) / c < ‖x‖ := (le_max_right _ _).trans_lt hlt_R
    have hlt_l1 : l1Norm (Φ x₁) < l1Norm (Φ x) :=
      ((div_lt_iff₀' hc_pos).mp hdiv_lt).trans_le (hc x)
    exact (hx₀_min hx₁_mem).trans hlt_l1.le

/-- For any injective linear analysis operator `Φ`, every nonempty analysis Compressed Sensing
feasible set admits a minimizer. -/
theorem exists_isAnalysisCSMinimizer {L K : ℕ} {P 𝕜 : Type*} [Fintype P] [RCLike 𝕜]
    {Φ : EuclideanSpace 𝕜 (Fin L) →ₗ[𝕜] (P → 𝕜)}
    {A : EuclideanSpace 𝕜 (Fin L) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin K)}
    {y : EuclideanSpace 𝕜 (Fin K)} {η : ℝ}
    (hΦ : Function.Injective Φ) (hne : (csFeasibleSet A y η).Nonempty) :
    ∃ x₀, IsAnalysisCSMinimizer Φ A y η x₀ := by
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
    exists_isMinOn_l1Norm_cs_realLinear (Φ := Φ.restrictScalars ℝ) hΦ hne
  exact ⟨x₀, isAnalysisCSMinimizer_iff.mpr ⟨hx₀_mem, hx₀_min⟩⟩

/-- When `(g, a, b)` is a discrete Gabor frame and the Compressed Sensing feasible set is nonempty,
there exists an analysis `l1` minimizer for `gaborAnalysisVecOp g a b`. -/
theorem exists_isAnalysisCSMinimizer_gabor {L K : ℕ} {g : EuclideanSpace ℂ (Fin L)} {a b : ℕ}
    (hg : IsDiscreteGaborFrame g a b)
    {A : EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin K)}
    {y : EuclideanSpace ℂ (Fin K)} {η : ℝ}
    (hne : (csFeasibleSet A y η).Nonempty) :
    ∃ x₀, IsAnalysisCSMinimizer (gaborAnalysisVecOp g a b) A y η x₀ :=
  exists_isAnalysisCSMinimizer
    ((isDiscreteGaborFrame_iff_injective_gaborAnalysisVecOp.mp hg).2.2.2) hne

/-- For any discrete Gabor system `(g, a, b)` and noise bound `0 ≤ η`, there exists an analysis
denoising minimizer for `gaborAnalysisVecOp g a b` (no frame hypothesis is required because the
denoising feasible ball is already compact). -/
theorem exists_isAnalysisDenoisingMinimizer_gabor {L : ℕ} (g : EuclideanSpace ℂ (Fin L))
    (a b : ℕ) (y : EuclideanSpace ℂ (Fin L)) (η : ℝ) (hη : 0 ≤ η) :
    ∃ x₀, IsAnalysisDenoisingMinimizer (gaborAnalysisVecOp g a b) y η x₀ :=
  exists_isAnalysisDenoisingMinimizer (gaborAnalysisVecOp g a b) y η hη

/-- Real-signal analysis Compressed Sensing existence: when `(g, a, b)` is a discrete Gabor frame
and the real Compressed Sensing feasible set `{x ∈ ℝ^L : ‖A x - y‖₂ ≤ η}` is nonempty, there
exists a real signal `x₀` minimizing `‖Φ_g (realToComplexEuclidean x)‖₁`. -/
theorem exists_realSignal_cs_minimizer_gabor {L K : ℕ} {g : EuclideanSpace ℂ (Fin L)} {a b : ℕ}
    (hg : IsDiscreteGaborFrame g a b)
    {A : EuclideanSpace ℝ (Fin L) →ₗ[ℝ] EuclideanSpace ℝ (Fin K)}
    {y : EuclideanSpace ℝ (Fin K)} {η : ℝ}
    (hne : (csFeasibleSet A y η).Nonempty) :
    ∃ x₀ ∈ csFeasibleSet A y η,
      IsMinOn (fun x ↦ l1Norm (gaborAnalysisVecOp g a b (realToComplexEuclidean x)))
        (csFeasibleSet A y η) x₀ := by
  have hinj_g : Function.Injective (gaborAnalysisVecOp g a b) :=
    (isDiscreteGaborFrame_iff_injective_gaborAnalysisVecOp.mp hg).2.2.2
  have hinj : Function.Injective
      ((gaborAnalysisVecOp g a b).restrictScalars ℝ ∘ₗ realToComplexEuclidean) :=
    hinj_g.comp (realToComplexEuclidean_injective L)
  exact exists_isMinOn_l1Norm_cs_realLinear hinj hne

/-- Real-signal analysis denoising existence: for any discrete Gabor system `(g, a, b)`, real
observation `y ∈ ℝ^L`, and noise bound `0 ≤ η`, there exists a real signal `x₀` in
`denoisingFeasibleSet y η` minimizing `‖Φ_g (realToComplexEuclidean x)‖₁`. -/
theorem exists_realSignal_denoising_minimizer_gabor {L : ℕ} (g : EuclideanSpace ℂ (Fin L))
    (a b : ℕ) (y : EuclideanSpace ℝ (Fin L)) (η : ℝ) (hη : 0 ≤ η) :
    ∃ x₀ ∈ denoisingFeasibleSet y η,
      IsMinOn (fun x ↦ l1Norm (gaborAnalysisVecOp g a b (realToComplexEuclidean x)))
        (denoisingFeasibleSet y η) x₀ := by
  have hcomp : IsCompact (denoisingFeasibleSet y η) := isCompact_denoisingFeasibleSet y η
  have hne : (denoisingFeasibleSet y η).Nonempty := ⟨y, by simp [mem_denoisingFeasibleSet_iff, hη]⟩
  let Φ : EuclideanSpace ℝ (Fin L) →ₗ[ℝ] (Fin (L / a) × Fin (L / b) → ℂ) :=
    (gaborAnalysisVecOp g a b).restrictScalars ℝ ∘ₗ realToComplexEuclidean
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin L) ↦ l1Norm (Φ x)) :=
    continuous_l1Norm.comp Φ.continuous_of_finiteDimensional
  exact hcomp.exists_isMinOn hne hcont.continuousOn

private lemma convex_setOf_isMinOn_l1Norm {L : ℕ} {P 𝕜 : Type*} [Fintype P] [RCLike 𝕜]
    (Φ : EuclideanSpace 𝕜 (Fin L) →ₗ[𝕜] (P → 𝕜))
    {S : Set (EuclideanSpace 𝕜 (Fin L))} (hS : Convex ℝ S) :
    Convex ℝ {x₀ | x₀ ∈ S ∧ IsMinOn (fun x ↦ l1Norm (Φ x)) S x₀} := by
  intro x₁ ⟨hx₁S, hx₁min⟩ x₂ ⟨hx₂S, hx₂min⟩ a b ha hb hab
  refine ⟨hS hx₁S hx₂S ha hb hab, fun z hzS ↦ ?_⟩
  have hconv := convexOn_l1Norm (P := P) (𝕜 := 𝕜).2 (Set.mem_univ (Φ x₁)) (Set.mem_univ (Φ x₂))
    ha hb hab
  have hlin : Φ (a • x₁ + b • x₂) = a • Φ x₁ + b • Φ x₂ := by
    rw [map_add, Φ.map_smul_of_tower, Φ.map_smul_of_tower]
  calc l1Norm (Φ (a • x₁ + b • x₂))
      = l1Norm (a • Φ x₁ + b • Φ x₂) := by rw [hlin]
    _ ≤ a * l1Norm (Φ x₁) + b * l1Norm (Φ x₂) := hconv
    _ ≤ a * l1Norm (Φ z) + b * l1Norm (Φ z) :=
        add_le_add (mul_le_mul_of_nonneg_left (hx₁min hzS) ha)
          (mul_le_mul_of_nonneg_left (hx₂min hzS) hb)
    _ = l1Norm (Φ z) := by
        rw [← add_mul, hab, one_mul]

/-- The solution set `{x₀ | IsAnalysisCSMinimizer Φ A y η x₀}` of the analysis Compressed
Sensing problem is `ℝ`-convex. -/
theorem convex_setOf_isAnalysisCSMinimizer {L K : ℕ} {P 𝕜 : Type*} [Fintype P] [RCLike 𝕜]
    (Φ : EuclideanSpace 𝕜 (Fin L) →ₗ[𝕜] (P → 𝕜))
    (A : EuclideanSpace 𝕜 (Fin L) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin K))
    (y : EuclideanSpace 𝕜 (Fin K)) (η : ℝ) :
    Convex ℝ {x₀ | IsAnalysisCSMinimizer Φ A y η x₀} := by
  simpa only [isAnalysisCSMinimizer_iff] using
    convex_setOf_isMinOn_l1Norm Φ (convex_csFeasibleSet A y η)

/-- The solution set `{x₀ | IsAnalysisDenoisingMinimizer Φ y η x₀}` of the analysis denoising
problem is `ℝ`-convex. -/
theorem convex_setOf_isAnalysisDenoisingMinimizer {L : ℕ} {P 𝕜 : Type*} [Fintype P] [RCLike 𝕜]
    (Φ : EuclideanSpace 𝕜 (Fin L) →ₗ[𝕜] (P → 𝕜))
    (y : EuclideanSpace 𝕜 (Fin L)) (η : ℝ) :
    Convex ℝ {x₀ | IsAnalysisDenoisingMinimizer Φ y η x₀} := by
  simpa only [isAnalysisDenoisingMinimizer_iff] using
    convex_setOf_isMinOn_l1Norm Φ (convex_denoisingFeasibleSet y η)

end AnalysisOptimization

end Papers.arxiv_2110_09296
