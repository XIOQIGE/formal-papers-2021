module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Anil Kumar Karn,
"Absolute compatibility and poincaré sphere", arXiv:2110.13108 (v1),
https://arxiv.org/abs/2110.13108. Original paper copyright (c) 2021 Anil Kumar Karn,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13108.HalvingBlock

/-!
# Halving-Projection Block Decomposition of Strict Absolutely Compatible Pairs

This module proves the halving-projection $2 \times 2$ block decomposition theorem (Theorem 1.2) for
an arbitrary strict absolutely compatible pair $a, b \in [0, 1]_{\mathcal{M}}$ in a concrete
von Neumann algebra $\mathcal{M}$ acting on a Hilbert space $H$, expressed directly on the
canonical corner subspace `cornerSubspace p` and corner von Neumann algebra
`cornerVonNeumannAlgebra M hpM hp`.

## Main declarations

- `exists_halving_decomposition_of_isAbsolutelyCompatible`: halving projection
  $p = 1 - r(a \circ b)$, isometric equivalences `cornerSubspace p ≃ₗᵢ[ℂ] cornerSubspace (1 - p)`
  and `U : H ≃ₗᵢ[ℂ] Hn (cornerSubspace p) 2` satisfying
  `M.mapLinearIsometryEquiv U = (cornerVonNeumannAlgebra M hpM hp).matrixVNA 2`, together with
  commuting positive strict corner components $a_1, b_1 \in [0, p] \cap \mathcal{M}$ realizing
  the $2 \times 2$ block representations of $a$ and $b$.

## Source correspondence

* `main.tex` (`arXiv:2110.13108v1`):
  * Section 1, Theorem 1.2 (lines 94–101):
    `exists_halving_decomposition_of_isAbsolutelyCompatible`.

## Formalization notes

None.
-/

public section

open scoped InnerProductSpace ComplexOrder NNReal Papers.arxiv_2110_13108

namespace Papers.arxiv_2110_13108

open VonNeumannAlgebra CStarAlgebra ContinuousLinearMap

section TheoremTwo

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma apply_eq_zero_iff_inner_eq_zero {T : H →L[ℂ] H} (hpos : 0 ≤ T) {ξ : H} :
    T ξ = 0 ↔ ⟪T ξ, ξ⟫_ℂ = 0 := by
  refine ⟨fun h ↦ by rw [h, inner_zero_left], fun h ↦ ?_⟩
  have hsqrt_sa : IsSelfAdjoint (CFC.sqrt T) := (CFC.sqrt_nonneg T).isSelfAdjoint
  have hsq_ξ : (CFC.sqrt T * CFC.sqrt T) ξ = T ξ :=
    congrArg (fun S : H →L[ℂ] H ↦ S ξ) (CFC.sqrt_mul_sqrt_self T hpos)
  have hnorm : ‖CFC.sqrt T ξ‖ ^ 2 = 0 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, hsqrt_sa.star_eq]
    change RCLike.re ⟪(CFC.sqrt T * CFC.sqrt T) ξ, ξ⟫_ℂ = 0
    rw [hsq_ξ, h, map_zero]
  rw [← hsq_ξ]
  change CFC.sqrt T (CFC.sqrt T ξ) = 0
  rw [norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm), map_zero]

private lemma left_eq_zero_of_add_apply_eq_zero {S D : H →L[ℂ] H} (hS : 0 ≤ S) (hD : 0 ≤ D)
    {v : H} (h : (S + D) v = 0) : S v = 0 := by
  have h1 := (ContinuousLinearMap.nonneg_iff_isPositive.mp hS).inner_nonneg_left v
  have h2 := (ContinuousLinearMap.nonneg_iff_isPositive.mp hD).inner_nonneg_left v
  have hS_inner : ⟪S v, v⟫_ℂ = 0 := le_antisymm (calc
    ⟪S v, v⟫_ℂ ≤ ⟪S v, v⟫_ℂ + ⟪D v, v⟫_ℂ := le_add_of_nonneg_right h2
    _ = ⟪(S + D) v, v⟫_ℂ := by rw [add_apply, inner_add_left]
    _ = 0 := by rw [h, inner_zero_left]) h1
  exact (apply_eq_zero_iff_inner_eq_zero hS).mpr hS_inner

omit [CompleteSpace H] in
private lemma two_nsmul_cancel {x y : H →L[ℂ] H} (h : (2 : ℕ) • x = (2 : ℕ) • y) : x = y := by
  rw [← Nat.cast_smul_eq_nsmul ℝ 2 x, ← Nat.cast_smul_eq_nsmul ℝ 2 y, Nat.cast_ofNat] at h
  simpa only [smul_smul, one_div_mul_cancel (two_ne_zero : (2 : ℝ) ≠ 0), one_smul] using
    congrArg ((1 / 2 : ℝ) • ·) h

private lemma nonneg_conj_proj {x q : H →L[ℂ] H} (hx : 0 ≤ x) (hq : IsSelfAdjoint q) :
    0 ≤ q * x * q := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  have h' := (ContinuousLinearMap.nonneg_iff_isPositive.mp hx).conj_adjoint q
  rwa [← ContinuousLinearMap.star_eq_adjoint, hq.star_eq, ← ContinuousLinearMap.mul_def,
    ← ContinuousLinearMap.mul_def] at h'

private lemma le_proj_of_le_one {x q : H →L[ℂ] H} (hx : x ≤ 1) (hq_idem : q * q = q)
    (hq_sa : IsSelfAdjoint q) : q * x * q ≤ q := by
  rw [← sub_nonneg, show q - q * x * q = q * (1 - x) * q by noncomm_ring [hq_idem]]
  exact nonneg_conj_proj (sub_nonneg.mpr hx) hq_sa

private lemma posPart_negPart_props {z : H →L[ℂ] H} (hz : IsSelfAdjoint z) :
    0 ≤ z⁺ ∧ 0 ≤ z⁻ ∧ z⁺ - z⁻ = z ∧ z⁺ + z⁻ = CFC.abs z ∧ z⁺ * z⁻ = 0 ∧ z⁻ * z⁺ = 0 := by
  have hzp0 : 0 ≤ z⁺ := CFC.posPart_nonneg z
  have hzn0 : 0 ≤ z⁻ := CFC.negPart_nonneg z
  have hmul : z⁺ * z⁻ = 0 := by
    rw [CFC.posPart_def, CFC.negPart_def, ← cfcₙ_mul (hf0 := by simp) (hg0 := by simp),
      cfcₙ_eq_cfc]
    have h0 : cfc (fun x : ℝ ↦ x⁺ * x⁻) z = cfc (fun _ : ℝ ↦ (0 : ℝ)) z :=
      cfc_congr fun t _ ↦ by
        change max t 0 * max (-t) 0 = 0
        rcases le_total t 0 with ht | ht <;> [rw [max_eq_right ht, zero_mul];
          rw [max_eq_right (neg_nonpos.mpr ht), mul_zero]]
    rw [h0, cfc_const_zero (R := ℝ) z]
  have hmul' : z⁻ * z⁺ = 0 := by
    simpa only [star_mul, hzp0.isSelfAdjoint.star_eq, hzn0.isSelfAdjoint.star_eq, star_zero] using
      congrArg star hmul
  exact ⟨hzp0, hzn0, CFC.posPart_sub_negPart z hz, CFC.posPart_add_negPart z hz, hmul, hmul'⟩

private lemma ker_eq_ker_of_mul_proj {p x y : H →L[ℂ] H} (hp : IsStarProjection p)
    (hy : p * y * p = y) (hx_inj : ∀ v ∈ cornerSubspace p, x v = 0 → v = 0)
    (hy_inj : ∀ v ∈ cornerSubspace p, y v = 0 → v = 0) : (x * y).ker = p.ker := by
  have hyp : y * p = y := by rw [← hy, mul_assoc (p * y), hp.isIdempotentElem.eq]
  ext v; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hxy_pv : x (y (p v)) = 0 := by
      have h1 : (x * y * p) v = (x * y) v :=
        congrArg (fun S : H →L[ℂ] H ↦ S v) (by rw [mul_assoc, hyp])
      exact h1 ▸ h
    have hypv_mem : y (p v) ∈ cornerSubspace p := by
      rw [mem_cornerSubspace_iff]; change (p * y * p) v = (y * p) v; rw [hy, hyp]
    exact hy_inj (p v)
      (mem_cornerSubspace_iff.mpr (DFunLike.congr_fun hp.isIdempotentElem.eq v))
      (hx_inj (y (p v)) hypv_mem hxy_pv)
  · have h1 : (x * y) v = x (y (p v)) := calc
      (x * y) v = (x * (y * p)) v := by rw [hyp]
      _ = x (y (p v)) := rfl
    rw [h1, h, map_zero, map_zero]

private lemma ker_eq_of_star_mul_self {S A q : H →L[ℂ] H} (hA : star S * S = A)
    (hA_ker : A.ker = q.ker) : S.ker = q.ker := by
  rw [← hA_ker]; ext v; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  refine ⟨fun h ↦ ?_, fun h ↦ norm_eq_zero.mp <| sq_eq_zero_iff.mp ?_⟩
  · rw [← hA]; change star S (S v) = 0; rw [h, map_zero]
  · rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint]
    change RCLike.re ⟪(star S * S) v, v⟫_ℂ = 0
    rw [hA, h, inner_zero_left, map_zero]

private lemma polarFactor_init_fin_of_ker {T A B q r : H →L[ℂ] H}
    (hq : IsStarProjection q) (hr : IsStarProjection r) (hA : star T * T = A)
    (hB : T * star T = B) (hA_ker : A.ker = q.ker) (hB_ker : B.ker = r.ker) :
    star T.polarFactor * T.polarFactor = q ∧ T.polarFactor * star T.polarFactor = r := by
  have hT_ker : T.ker = q.ker := ker_eq_of_star_mul_self hA hA_ker
  have hsT_ker : (star T).ker = r.ker :=
    ker_eq_of_star_mul_self (by rw [star_star]; exact hB) hB_ker
  refine ⟨?_, ?_⟩
  · rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
      T.adjoint_polarFactor_comp_polarFactor, ← starProjection_cornerSubspace_eq hq]
    exact Submodule.starProjection_inj.mpr (by rw [hT_ker, ker_orthogonal_eq_cornerSubspace hq])
  · have hcl : T.range.topologicalClosure = r.kerᗮ := by
      have horth : T.range.topologicalClosureᗮ = r.ker := by
        rw [Submodule.orthogonal_closure, T.orthogonal_range,
          ← ContinuousLinearMap.star_eq_adjoint, hsT_ker]
      rw [← Submodule.orthogonal_orthogonal T.range.topologicalClosure, horth]
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
      T.polarFactor_comp_adjoint_polarFactor, ← starProjection_cornerSubspace_eq hr]
    exact Submodule.starProjection_inj.mpr (hcl.trans (ker_orthogonal_eq_cornerSubspace hr))

omit [CompleteSpace H] in
private lemma commute_corner_of_sum_diff {q x y s t : H →L[ℂ] H} (hq : q * q = q)
    (hsum : x + y = q * s * q) (hdiff : x - y = q * t * q)
    (hqs : Commute q s) (hst : Commute s t) : Commute x y := by
  have hcomm_sd : (x + y) * (x - y) = (x - y) * (x + y) := by
    rw [hsum, hdiff]
    have hL : (q * s * q) * (q * t * q) = q * (s * t) * q := by
      calc (q * s * q) * (q * t * q)
          = q * s * (q * q) * t * q := by simp only [mul_assoc]
        _ = q * (s * q) * t * q := by rw [hq]; simp only [mul_assoc]
        _ = (q * q) * (s * t) * q := by rw [← hqs.eq]; simp only [mul_assoc]
        _ = q * (s * t) * q := by rw [hq]
    have hR : (q * t * q) * (q * s * q) = q * (s * t) * q := by
      calc (q * t * q) * (q * s * q)
          = q * t * (q * q) * s * q := by simp only [mul_assoc]
        _ = q * t * (q * s) * q := by rw [hq]; simp only [mul_assoc]
        _ = q * t * (s * q) * q := by rw [hqs.eq]
        _ = q * (t * s) * (q * q) := by simp only [mul_assoc]
        _ = q * (s * t) * q := by rw [hq, hst.eq]
    exact hL.trans hR.symm
  have h0 : (2 : ℕ) • (x * y - y * x) = 0 := by
    have hsub : (x + y) * (x - y) - (x - y) * (x + y) = -((2 : ℕ) • (x * y - y * x)) := by
      rw [two_nsmul]; noncomm_ring
    exact neg_eq_zero.mp (hsub.symm.trans (sub_eq_zero.mpr hcomm_sd))
  exact sub_eq_zero.mp (two_nsmul_cancel (h0.trans (smul_zero 2).symm))

private lemma corner_offdiag_mul_star {q x y : H →L[ℂ] H}
    (hq_idem : q * q = q) (hq_sa : IsSelfAdjoint q) (hx_sa : IsSelfAdjoint x)
    (hy_sa : IsSelfAdjoint y) (hcomm : Commute (q * x * q) (q * y * q))
    (hqy1q : q * y * (1 - q) = -(q * x * (1 - q)))
    (hdef : q * (x * (1 - x) + y * (1 - y)) * q =
      (q * x * q) + (q * y * q) - (q * x * q + q * y * q) ^ 2) :
    (q * x * (1 - q)) * star (q * x * (1 - q)) = (q * x * q) * (q * y * q) := by
  set x₁ := q * x * q; set y₁ := q * y * q; set w := q * x * (1 - q)
  have hqx : q * x = x₁ + w := by dsimp only [x₁, w]; rw [← mul_add, add_sub_cancel, mul_one]
  have hxq : x * q = x₁ + star w := by
    simpa only [star_mul, hq_sa.star_eq, hx_sa.star_eq, add_comm, star_add,
      show star x₁ = x₁ by dsimp only [x₁]; simp [star_mul, hq_sa.star_eq, hx_sa.star_eq,
        mul_assoc]] using congrArg star hqx
  have hqy : q * y = y₁ - w := by
    rw [sub_eq_add_neg, ← hqy1q]; dsimp only [y₁]; noncomm_ring
  have hyq : y * q = y₁ - star w := by
    simpa only [star_mul, hq_sa.star_eq, hy_sa.star_eq, star_sub,
      show star y₁ = y₁ by dsimp only [y₁]; simp [star_mul, hq_sa.star_eq, hy_sa.star_eq,
        mul_assoc]] using congrArg star hqy
  have h1qq : (1 - q) * q = 0 := by rw [sub_mul, one_mul, hq_idem, sub_self]
  have hwp : w * q = 0 := by dsimp only [w]; rw [mul_assoc, h1qq, mul_zero]
  have hqsw : q * star w = 0 := by
    simpa only [star_mul, hq_sa.star_eq, star_zero] using congrArg star hwp
  have hx₁q : x₁ * q = x₁ := by dsimp only [x₁]; rw [mul_assoc, hq_idem]
  have hy₁q : y₁ * q = y₁ := by dsimp only [y₁]; rw [mul_assoc, hq_idem]
  have hwx₁ : w * x₁ = 0 := by
    dsimp only [w, x₁]; rw [← mul_assoc _ (q * x) q, ← mul_assoc _ q x,
      mul_assoc (q * x) (1 - q) q, h1qq, mul_zero, zero_mul, zero_mul]
  have hx₁sw : x₁ * star w = 0 := by
    dsimp only [x₁]; rw [mul_assoc (q * x) q (star w), hqsw, mul_zero]
  have hwy₁ : w * y₁ = 0 := by
    dsimp only [w, y₁]; rw [← mul_assoc _ (q * y) q, ← mul_assoc _ q y,
      mul_assoc (q * x) (1 - q) q, h1qq, mul_zero, zero_mul, zero_mul]
  have hy₁sw : y₁ * star w = 0 := by
    dsimp only [y₁]; rw [mul_assoc (q * y) q (star w), hqsw, mul_zero]
  have hL : q * (x * (1 - x) + y * (1 - y)) * q =
      x₁ + y₁ - x₁ ^ 2 - y₁ ^ 2 - (2 : ℕ) • (w * star w) := by
    calc q * (x * (1 - x) + y * (1 - y)) * q
        = (q * x) * q - (q * x) * (x * q) + (q * y) * q - (q * y) * (y * q) := by noncomm_ring
      _ = (x₁ + w) * q - (x₁ + w) * (x₁ + star w) + (y₁ - w) * q - (y₁ - w) * (y₁ - star w) := by
            rw [hqx, hxq, hqy, hyq]
      _ = x₁ + y₁ - x₁ ^ 2 - y₁ ^ 2 - (2 : ℕ) • (w * star w) := by
            rw [add_mul, sub_mul, hx₁q, hy₁q, hwp, add_zero, sub_zero, two_nsmul]
            simp only [sq]; noncomm_ring [hwx₁, hx₁sw, hwy₁, hy₁sw]
  have h2eq : (2 : ℕ) • (w * star w) = (2 : ℕ) • (x₁ * y₁) := by
    have heq := hL.symm.trans hdef
    have hsub : (x₁ + y₁ - x₁ ^ 2 - y₁ ^ 2) - (x₁ + y₁ - (x₁ + y₁) ^ 2) =
        (2 : ℕ) • (x₁ * y₁) := by
      rw [two_nsmul]; simp only [sq]; noncomm_ring [hcomm.eq]
    rw [← hsub, ← heq, two_nsmul]; abel
  exact two_nsmul_cancel h2eq

private lemma corner_inj_of_ker_eq_bot {q x : H →L[ℂ] H} (hq : IsStarProjection q)
    (hx0 : 0 ≤ x) (hx_ker : x.ker = ⊥) :
    ∀ v ∈ cornerSubspace q, (q * x * q) v = 0 → v = 0 := fun v hv h0 ↦ by
  have hqv : q v = v := mem_cornerSubspace_iff.mp hv
  have hin : ⟪x v, v⟫_ℂ = 0 := by
    calc ⟪x v, v⟫_ℂ = ⟪x (q v), q v⟫_ℂ := by rw [hqv]
      _ = ⟪(q * x * q) v, v⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
            hq.isSelfAdjoint.star_eq]; rfl
      _ = 0 := by rw [h0, inner_zero_left]
  exact (Submodule.eq_bot_iff _).mp hx_ker v ((apply_eq_zero_iff_inner_eq_zero hx0).mpr hin)

private lemma corner_sub_inj_of_sum_inj {p x y : H →L[ℂ] H} (hy0 : 0 ≤ y) (hsum_le : x + y ≤ p)
    (hsum_ker : ∀ v ∈ cornerSubspace p, (p - (x + y)) v = 0 → v = 0) :
    ∀ v ∈ cornerSubspace p, (p - x) v = 0 → v = 0 := fun v hv h0 ↦ by
  refine hsum_ker v hv ?_
  have hsplit : y + (p - (x + y)) = p - x := by abel
  have hyv := left_eq_zero_of_add_apply_eq_zero hy0 (sub_nonneg.mpr hsum_le) (hsplit.symm ▸ h0)
  have hrem_eq : (p - (x + y)) v = (p - x) v - y v :=
    congrArg (fun S : H →L[ℂ] H ↦ S v) (by abel : p - (x + y) = p - x - y)
  rw [hrem_eq, h0, hyv, sub_zero]

private lemma ker_sub_add_eq_zero_of_isAbsolutelyCompatible {M : VonNeumannAlgebra H}
    {a b p a₁ b₁ z : H →L[ℂ] H} (ha_strict : IsStrict M a) (hb_strict : IsStrict M b)
    (hab : IsAbsolutelyCompatible a b) (hz : z = a + b - 1)
    (hzp_sub_hzn : z⁺ - z⁻ = z) (hzp_add_hzn : z⁺ + z⁻ = CFC.abs z)
    (hzp_p : z⁺ * p = 0) (hsum1 : a₁ + b₁ = p - z⁻) :
    ∀ v ∈ cornerSubspace p, (p - (a₁ + b₁)) v = 0 → v = 0 := by
  let d : H →L[ℂ] H := a - b
  have ha0 : 0 ≤ a := hab.nonneg_left
  have ha1 : a ≤ 1 := hab.le_one_left
  have hb0 : 0 ≤ b := hab.nonneg_right
  have hz_sa : IsSelfAdjoint z := by
    rw [hz]; exact (ha0.isSelfAdjoint.add hb0.isSelfAdjoint).sub (.one _)
  have hd_sa : IsSelfAdjoint d := ha0.isSelfAdjoint.sub hb0.isSelfAdjoint
  have habs_d_eq : CFC.abs d = 1 - CFC.abs z := by
    have h1 := hab.abs_add_abs_eq_one
    change CFC.abs d + CFC.abs (1 - a - b) = 1 at h1
    rw [show 1 - a - b = -z by rw [hz]; abel, CFC.abs_neg] at h1
    exact eq_sub_of_add_eq h1
  intro v hv h0
  have hzn_v : z⁻ v = 0 := by rwa [show z⁻ = p - (a₁ + b₁) by rw [hsum1, sub_sub_cancel]]
  have hzp_v : z⁺ v = 0 := by
    rw [← mem_cornerSubspace_iff.mp hv]; exact congrArg (fun S : H →L[ℂ] H ↦ S v) hzp_p
  have habsz_v : CFC.abs z v = 0 := by rw [← hzp_add_hzn, add_apply, hzp_v, hzn_v, add_zero]
  have hz_v : z v = 0 := by rw [← hzp_sub_hzn, sub_apply, hzp_v, hzn_v, sub_zero]
  have hab_v : a v + b v = v := by
    have hz_def : z v = a v + b v - v := congrArg (fun S : H →L[ℂ] H ↦ S v) hz
    rw [hz_v] at hz_def; exact sub_eq_zero.mp hz_def.symm
  have ha_sub_sq_nonneg : 0 ≤ a - a * a := by
    have hmul := ((Commute.one_right a).sub_right (Commute.refl a)).mul_nonneg
      ha0 (sub_nonneg.mpr ha1)
    rwa [mul_sub, mul_one] at hmul
  have hdd : d * d = 1 - (2 : ℂ) • CFC.abs z + z * z := by
    have hsq : (1 - CFC.abs z) * (1 - CFC.abs z) =
        1 - (2 : ℂ) • CFC.abs z + CFC.abs z * CFC.abs z := by rw [two_smul]; noncomm_ring
    calc d * d = (1 - CFC.abs z) * (1 - CFC.abs z) := by
          rw [← habs_d_eq]; simpa only [hd_sa.star_eq] using (CFC.abs_mul_abs d).symm
      _ = 1 - (2 : ℂ) • CFC.abs z + z * z := by rw [hsq, CFC.abs_mul_abs z, hz_sa.star_eq]
  have hzd_sum : z + d = (2 : ℂ) • a - 1 := by rw [hz]; dsimp only [d]; module
  have h4a : (4 : ℂ) • (a - a * a) =
      (2 : ℂ) • CFC.abs z - (2 : ℂ) • (z * z) - z * d - d * z := by
    calc (4 : ℂ) • (a - a * a) = 1 - ((2 : ℂ) • a - 1) * ((2 : ℂ) • a - 1) := by
          rw [sub_mul, mul_sub, one_mul, mul_one, smul_mul_smul_comm]; norm_num; module
      _ = 1 - (z + d) * (z + d) := by rw [← hzd_sum]
      _ = 1 - (z * z + z * d + d * z + d * d) := by noncomm_ring
      _ = (2 : ℂ) • CFC.abs z - (2 : ℂ) • (z * z) - z * d - d * z := by rw [hdd]; module
  have h4av : ((4 : ℂ) • (a - a * a)) v = -z (d v) := by
    rw [h4a]; simp only [sub_apply, smul_apply, mul_apply_eq_comp, habsz_v, hz_v, map_zero,
      smul_zero, sub_zero, zero_sub]
  have hinner4 : ⟪((4 : ℂ) • (a - a * a)) v, v⟫_ℂ = 0 := by
    rw [h4av, inner_neg_left, ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint, hz_sa.star_eq, hz_v, inner_zero_right, neg_zero]
  have hinner_a : ⟪(a - a * a) v, v⟫_ℂ = 0 := by
    rw [smul_apply, inner_smul_left] at hinner4
    exact (mul_eq_zero.mp hinner4).resolve_left (by norm_num)
  have ha_sq_v : (a - a * a) v = 0 :=
    (apply_eq_zero_iff_inner_eq_zero ha_sub_sq_nonneg).mpr hinner_a
  obtain ⟨_, _, h1a_ker⟩ := (isStrict_iff_ker_eq_bot_of_nonneg ha_strict.mem ha0).mp ha_strict
  obtain ⟨_, _, h1b_ker⟩ := (isStrict_iff_ker_eq_bot_of_nonneg hb_strict.mem hb0).mp hb_strict
  have hav : a v = 0 := (Submodule.eq_bot_iff _).mp h1a_ker (a v) <| by
    change (1 - a) (a v) = 0; rw [sub_apply, one_apply_eq_self]; exact ha_sq_v
  have h1bv : (1 - b) v = 0 := by
    rw [sub_apply, one_apply_eq_self, sub_eq_zero]
    exact hab_v.symm.trans (by rw [hav, zero_add])
  exact (Submodule.eq_bot_iff _).mp h1b_ker v h1bv

private lemma intertwine_conj_polar {p u c x y a₁ b₁ : H →L[ℂ] H}
    (hp_l : p * x = x) (hx_r : x * p = x) (hpsu : p * star u = star u)
    (hu_init : star u * u = p) (hc_polar : c = CFC.sqrt (a₁ * b₁) * star u)
    (ha₁b₁_nn : 0 ≤ a₁ * b₁) (ha₁b₁_ker : (a₁ * b₁).ker = p.ker)
    (hcomm_sq : Commute x (CFC.sqrt (a₁ * b₁))) (hxc : x * c = c * y) :
    star u * y * u = x := by
  have h2 : CFC.sqrt (a₁ * b₁) * x = CFC.sqrt (a₁ * b₁) * (star u * y * u) := by
    calc CFC.sqrt (a₁ * b₁) * x
        = CFC.sqrt (a₁ * b₁) * (x * (star u * u)) := by rw [hu_init, hx_r]
      _ = (x * CFC.sqrt (a₁ * b₁) * star u) * u := by rw [hcomm_sq.eq]; simp only [mul_assoc]
      _ = (CFC.sqrt (a₁ * b₁) * star u * y) * u := by
            rw [mul_assoc x, ← hc_polar, hxc, hc_polar]
      _ = CFC.sqrt (a₁ * b₁) * (star u * y * u) := by simp only [mul_assoc]
  have h3 : (a₁ * b₁) * (x - star u * y * u) = 0 := by
    rw [← CFC.sqrt_mul_sqrt_self (a₁ * b₁) ha₁b₁_nn, mul_assoc (CFC.sqrt (a₁ * b₁)),
      mul_sub, h2, sub_self, mul_zero]
  ext v
  have hmem : (x - star u * y * u) v ∈ cornerSubspace p := by
    rw [mem_cornerSubspace_iff]; change (p * (x - star u * y * u)) v = (x - star u * y * u) v
    rw [mul_sub, hp_l, ← mul_assoc, ← mul_assoc, hpsu]
  have hker : (x - star u * y * u) v ∈ p.ker := by
    rw [← ha₁b₁_ker]; exact congrArg (fun S : H →L[ℂ] H ↦ S v) h3
  exact (sub_eq_zero.mp ((mem_cornerSubspace_iff.mp hmem).symm.trans hker)).symm

private lemma exists_halving_corner_data {M : VonNeumannAlgebra H}
    {a b p : H →L[ℂ] H} (ha_strict : IsStrict M a) (hb_strict : IsStrict M b)
    (hab : IsAbsolutelyCompatible a b) (hp_def : p = 1 - opRangeProj M (jordanProd a b)) :
    ∃ (a₁ b₁ u : H →L[ℂ] H) (hpM : p ∈ M) (hp : IsStarProjection p),
      u ∈ M ∧ star u * u = p ∧ u * star u = 1 - p ∧
      a₁ ∈ M ∧ b₁ ∈ M ∧ 0 ≤ a₁ ∧ a₁ ≤ p ∧ 0 ≤ b₁ ∧ b₁ ≤ p ∧
      Commute a₁ b₁ ∧ a₁ + b₁ ≤ p ∧
      IsStrict (cornerVonNeumannAlgebra M hpM hp) (compressOp p a₁) ∧
      IsStrict (cornerVonNeumannAlgebra M hpM hp) (compressOp p b₁) ∧
      IsStrict (cornerVonNeumannAlgebra M hpM hp) (compressOp p (a₁ + b₁)) ∧
      p * a * p = a₁ ∧ p * b * p = b₁ ∧
      p * (a * u) * p = CFC.sqrt (a₁ * b₁) ∧
      p * (star u * a) * p = CFC.sqrt (a₁ * b₁) ∧
      p * (star u * a * u) * p = p - a₁ ∧
      p * (b * u) * p = -CFC.sqrt (a₁ * b₁) ∧
      p * (star u * b) * p = -CFC.sqrt (a₁ * b₁) ∧
      p * (star u * b * u) * p = p - b₁ := by
  set z : H →L[ℂ] H := a + b - 1; set d : H →L[ℂ] H := a - b
  have ha0 : 0 ≤ a := hab.nonneg_left; have ha1 : a ≤ 1 := hab.le_one_left
  have hb0 : 0 ≤ b := hab.nonneg_right; have hb1 : b ≤ 1 := hab.le_one_right
  have ha_sa : IsSelfAdjoint a := ha0.isSelfAdjoint
  have hb_sa : IsSelfAdjoint b := hb0.isSelfAdjoint
  have hz_sa : IsSelfAdjoint z := (ha_sa.add hb_sa).sub (.one _)
  have hd_sa : IsSelfAdjoint d := ha_sa.sub hb_sa
  have hzM : z ∈ M := sub_mem (add_mem ha_strict.mem hb_strict.mem) (one_mem M)
  obtain ⟨hzp0, hzn0, hzp_sub_hzn, hzp_add_hzn, hzp_hzn, _⟩ := posPart_negPart_props hz_sa
  have hzpM : z⁺ ∈ M := by
    rw [CFC.posPart_def, cfcₙ_eq_cfc (hf0 := by simp)]
    exact M.cfc_mem (fun t : ℝ ↦ max t 0) hzM
  set q : H →L[ℂ] H := opRangeProj M z⁺
  have hp_q : p = 1 - q := hp_def.trans (by rw [hab.jordanProd_eq_posPart])
  have hq : IsStarProjection q := isStarProjection_opRangeProj M z⁺
  have hp : IsStarProjection p := hp_q ▸ hq.one_sub
  have hpM : p ∈ M := hp_q ▸ sub_mem (one_mem M) (opRangeProj_mem M z⁺)
  have hp_idem : p * p = p := hp.isIdempotentElem.eq
  have hp_sa : IsSelfAdjoint p := hp.isSelfAdjoint
  have h1p_idem : (1 - p) * (1 - p) = 1 - p := hp.one_sub.isIdempotentElem.eq
  have h1p_sa : IsSelfAdjoint (1 - p) := hp.one_sub.isSelfAdjoint
  have hq_ran : q = (z⁺).range.topologicalClosure.starProjection :=
    opRangeProj_eq_starProjection_range hzpM hzp0.isSelfAdjoint
  have hq_ker : q = (z⁺).kerᗮ.starProjection :=
    opRangeProj_eq_starProjection_ker_orthogonal hzpM hzp0.isSelfAdjoint
  have hq_zp : q * z⁺ = z⁺ := ContinuousLinearMap.ext fun v ↦ by
    rw [mul_apply_eq_comp, hq_ran]
    exact Submodule.starProjection_eq_self_iff.mpr
      ((z⁺).range.le_topologicalClosure (LinearMap.mem_range_self _ v))
  have hp_zp : p * z⁺ = 0 := by rw [hp_q, sub_mul, one_mul, hq_zp, sub_self]
  have hzp_p : z⁺ * p = 0 := by
    simpa only [star_mul, hzp0.isSelfAdjoint.star_eq, hp_sa.star_eq, star_zero] using
      congrArg star hp_zp
  have hp_zn : p * z⁻ = z⁻ := ContinuousLinearMap.ext fun v ↦ by
    have hzn_ker : z⁻ v ∈ (z⁺).ker := DFunLike.congr_fun hzp_hzn v
    have hq_zn : q (z⁻ v) = 0 := by
      rw [hq_ker, Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
      exact hzn_ker
    change p (z⁻ v) = z⁻ v
    rw [hp_q, sub_apply, one_apply_eq_self, hq_zn, sub_zero]
  have hzn_p : z⁻ * p = z⁻ := by
    simpa only [star_mul, hzn0.isSelfAdjoint.star_eq, hp_sa.star_eq] using congrArg star hp_zn
  have h1p_zn : (1 - p) * z⁻ = 0 := by rw [sub_mul, one_mul, hp_zn, sub_self]
  have hzn_1p : z⁻ * (1 - p) = 0 := by rw [mul_sub, mul_one, hzn_p, sub_self]
  have hp_z : p * z = -z⁻ := by
    nth_rw 1 [← hzp_sub_hzn]; rw [mul_sub, hp_zp, hp_zn, zero_sub]
  have hp_absz : p * CFC.abs z = z⁻ := by rw [← hzp_add_hzn, mul_add, hp_zp, hp_zn, zero_add]
  have habsz_p : CFC.abs z * p = z⁻ := by rw [← hzp_add_hzn, add_mul, hzp_p, hzn_p, zero_add]
  have hcomm_p_absz : Commute p (CFC.abs z) := hp_absz.trans habsz_p.symm
  have habs_d_eq : CFC.abs d = 1 - CFC.abs z := by
    have h1 := hab.abs_add_abs_eq_one
    change CFC.abs d + CFC.abs (1 - a - b) = 1 at h1
    rw [show 1 - a - b = -z by dsimp only [z]; abel, CFC.abs_neg] at h1
    exact eq_sub_of_add_eq h1
  have hcomm_p_absd : Commute p (CFC.abs d) := by
    rw [habs_d_eq]; exact (Commute.one_right p).sub_right hcomm_p_absz
  have hcomm_1p_absd : Commute (1 - p) (CFC.abs d) :=
    (Commute.one_left (CFC.abs d)).sub_left hcomm_p_absd
  have hp_absd : p * CFC.abs d = p - z⁻ := by rw [habs_d_eq, mul_sub, mul_one, hp_absz]
  have h1p_absd : (1 - p) * CFC.abs d = (1 - p) - z⁺ := by
    rw [habs_d_eq, mul_sub, mul_one, sub_mul, one_mul, hp_absz, ← hzp_add_hzn]; abel
  set a₁ : H →L[ℂ] H := p * a * p; set b₁ : H →L[ℂ] H := p * b * p
  set c : H →L[ℂ] H := p * a * (1 - p)
  set a2t : H →L[ℂ] H := (1 - p) * (1 - a) * (1 - p)
  set b2t : H →L[ℂ] H := (1 - p) * (1 - b) * (1 - p)
  have ha₁M : a₁ ∈ M := mul_mem (mul_mem hpM ha_strict.mem) hpM
  have hb₁M : b₁ ∈ M := mul_mem (mul_mem hpM hb_strict.mem) hpM
  have hcM : c ∈ M := mul_mem (mul_mem hpM ha_strict.mem) (sub_mem (one_mem M) hpM)
  have ha₁0 : 0 ≤ a₁ := nonneg_conj_proj ha0 hp_sa
  have hb₁0 : 0 ≤ b₁ := nonneg_conj_proj hb0 hp_sa
  have ha₁_le : a₁ ≤ p := le_proj_of_le_one ha1 hp_idem hp_sa
  have hb₁_le : b₁ ≤ p := le_proj_of_le_one hb1 hp_idem hp_sa
  have hsum1 : a₁ + b₁ = p - z⁻ := by
    have h1 : p * z * p = a₁ + b₁ - p := by dsimp only [a₁, b₁, z]; noncomm_ring [hp_idem]
    have h2 : p * z * p = -z⁻ := by rw [hp_z, neg_mul, hzn_p]
    calc a₁ + b₁ = (a₁ + b₁ - p) + p := by abel
      _ = p - z⁻ := by rw [← h1, h2]; abel
  have hsum1_le : a₁ + b₁ ≤ p := by rw [hsum1]; exact sub_le_self p hzn0
  have hsum1_d : a₁ + b₁ = p * CFC.abs d * p := by
    rw [hsum1, hp_absd]; noncomm_ring [hp_idem, hzn_p]
  have hdiff1 : a₁ - b₁ = p * d * p := by dsimp only [a₁, b₁, d]; noncomm_ring
  have hsum2 : a2t + b2t = (1 - p) - z⁺ := by
    have h1 : (1 - p) * z * (1 - p) = (1 - p) - (a2t + b2t) := by
      dsimp only [a2t, b2t, z]; noncomm_ring [hp_idem]
    have h2 : (1 - p) * z * (1 - p) = z⁺ := by
      calc (1 - p) * z * (1 - p)
          = (1 - p) * (z⁺ - z⁻) * (1 - p) := by nth_rw 1 [← hzp_sub_hzn]
        _ = z⁺ * (1 - p) := by
            rw [mul_sub (1 - p) z⁺ z⁻, sub_mul 1 p z⁺, one_mul, hp_zp, sub_zero, h1p_zn,
              sub_zero]
        _ = z⁺ := by rw [mul_sub, mul_one, hzp_p, sub_zero]
    calc a2t + b2t = (1 - p) - ((1 - p) - (a2t + b2t)) := (sub_sub_cancel _ _).symm
      _ = (1 - p) - z⁺ := by rw [← h1, h2]
  have hsum2_d : a2t + b2t = (1 - p) * CFC.abs d * (1 - p) := by
    rw [hsum2, h1p_absd]; noncomm_ring [hp_idem, hzp_p]
  have hdiff2 : a2t - b2t = (1 - p) * (-d) * (1 - p) := by
    dsimp only [a2t, b2t, d]; noncomm_ring
  have hpb1p : p * b * (1 - p) = -c := by
    have h0 : p * z * (1 - p) = 0 := by rw [hp_z, neg_mul, hzn_1p, neg_zero]
    have h1 : p * z * (1 - p) = c + p * b * (1 - p) := by
      dsimp only [c, z]; noncomm_ring [hp_idem]
    exact eq_neg_of_add_eq_zero_right (h1.symm.trans h0)
  have hcomm_d_absd : Commute (CFC.abs d) d := by
    have hcomm_sq : Commute (star d * d) d := by
      rw [hd_sa.star_eq]; exact (Commute.refl d).mul_left (Commute.refl d)
    rw [CFC.abs, CFC.sqrt]; exact hcomm_sq.cfcₙ_nnreal NNReal.sqrt
  have hcomm_a₁_b₁ : Commute a₁ b₁ :=
    commute_corner_of_sum_diff hp_idem hsum1_d hdiff1 hcomm_p_absd hcomm_d_absd
  have hcomm_a2t_b2t : Commute a2t b2t :=
    commute_corner_of_sum_diff h1p_idem hsum2_d hdiff2 hcomm_1p_absd hcomm_d_absd.neg_right
  have hdef : a * (1 - a) + b * (1 - b) = CFC.abs z * CFC.abs d := hab.add_mul_one_sub_eq
  have ha₁_r : a₁ * p = a₁ := by dsimp only [a₁]; rw [mul_assoc, hp_idem]
  have hb₁_r : b₁ * p = b₁ := by dsimp only [b₁]; rw [mul_assoc, hp_idem]
  have ha₁_l : p * a₁ = a₁ := by dsimp only [a₁]; rw [← mul_assoc, ← mul_assoc, hp_idem]
  have hb₁_l : p * b₁ = b₁ := by dsimp only [b₁]; rw [← mul_assoc, ← mul_assoc, hp_idem]
  have ha₁_p : p * a₁ * p = a₁ := by rw [ha₁_l, ha₁_r]
  have hb₁_p : p * b₁ * p = b₁ := by rw [hb₁_l, hb₁_r]
  have hc_star_c : c * star c = a₁ * b₁ := by
    refine corner_offdiag_mul_star hp_idem hp_sa ha_sa hb_sa hcomm_a₁_b₁ hpb1p ?_
    have hpn_eq : p - z⁻ = a₁ + b₁ := hsum1.symm
    have hzn_eq : z⁻ = p - (a₁ + b₁) := by rw [hsum1]; abel
    calc p * (a * (1 - a) + b * (1 - b)) * p
        = (p * CFC.abs z) * (CFC.abs d * p) := by rw [hdef]; simp only [mul_assoc]
      _ = z⁻ * (p - z⁻) := by rw [hp_absz, ← hcomm_p_absd.eq, hp_absd]
      _ = (p - (a₁ + b₁)) * (a₁ + b₁) := by rw [hpn_eq, hzn_eq]
      _ = a₁ + b₁ - (a₁ + b₁) ^ 2 := by rw [sub_mul, mul_add, ha₁_l, hb₁_l, sq]
  have hstar_c_c : star c * c = a2t * b2t := by
    have h1pa1pp : (1 - p) * (1 - a) * (1 - (1 - p)) = -star c := by
      rw [sub_sub_cancel]; dsimp only [c]
      simp only [star_mul, h1p_sa.star_eq, ha_sa.star_eq, hp_sa.star_eq]; noncomm_ring [hp_idem]
    have h1pb1pp :
        (1 - p) * (1 - b) * (1 - (1 - p)) = -((1 - p) * (1 - a) * (1 - (1 - p))) := by
      rw [sub_sub_cancel]
      have hs := congrArg star hpb1p
      simp only [star_mul, star_neg, h1p_sa.star_eq, hb_sa.star_eq, hp_sa.star_eq,
        mul_assoc] at hs
      have h1 : (1 - p) * (1 - b) * p = -((1 - p) * b * p) := by noncomm_ring [hp_idem]
      have h2 : (1 - p) * (1 - a) * p = -((1 - p) * a * p) := by noncomm_ring [hp_idem]
      have hsc : star c = (1 - p) * (a * p) := by
        dsimp only [c]
        simp only [star_mul, h1p_sa.star_eq, ha_sa.star_eq, hp_sa.star_eq, mul_assoc]
      simp only [mul_assoc] at h1 h2 ⊢; rw [h1, h2, hs, hsc]
    have hstar_eq : ((1 - p) * (1 - a) * (1 - (1 - p))) *
        star ((1 - p) * (1 - a) * (1 - (1 - p))) = star c * c := by
      rw [h1pa1pp, star_neg, star_star, neg_mul_neg]
    have hdef' : (1 - p) * ((1 - a) * (1 - (1 - a)) + (1 - b) * (1 - (1 - b))) * (1 - p) =
        a2t + b2t - (a2t + b2t) ^ 2 := by
      rw [sub_sub_cancel, sub_sub_cancel, show (1 - a) * a + (1 - b) * b =
          a * (1 - a) + b * (1 - b) by noncomm_ring, hdef]
      have h1p_absz : (1 - p) * CFC.abs z = z⁺ := by
        rw [← hzp_add_hzn, mul_add, h1p_zn, add_zero, sub_mul, one_mul, hp_zp, sub_zero]
      have ha2t_l : (1 - p) * a2t = a2t := by
        dsimp only [a2t]; rw [← mul_assoc, ← mul_assoc, h1p_idem]
      have hb2t_l : (1 - p) * b2t = b2t := by
        dsimp only [b2t]; rw [← mul_assoc, ← mul_assoc, h1p_idem]
      have h1pp_eq : (1 - p) - z⁺ = a2t + b2t := hsum2.symm
      have hzp_eq : z⁺ = (1 - p) - (a2t + b2t) := by rw [hsum2]; abel
      calc (1 - p) * (CFC.abs z * CFC.abs d) * (1 - p)
          = ((1 - p) * CFC.abs z) * (CFC.abs d * (1 - p)) := by simp only [mul_assoc]
        _ = z⁺ * ((1 - p) - z⁺) := by rw [h1p_absz, ← hcomm_1p_absd.eq, h1p_absd]
        _ = ((1 - p) - (a2t + b2t)) * (a2t + b2t) := by rw [h1pp_eq, hzp_eq]
        _ = a2t + b2t - (a2t + b2t) ^ 2 := by rw [sub_mul, mul_add, ha2t_l, hb2t_l, sq]
    rw [← hstar_eq]
    exact corner_offdiag_mul_star h1p_idem h1p_sa ((IsSelfAdjoint.one _).sub ha_sa)
      ((IsSelfAdjoint.one _).sub hb_sa) hcomm_a2t_b2t h1pb1pp
      (by simpa only [sub_sub_cancel] using hdef')
  have h2c : (2 : ℕ) • c = p * d * (1 - p) := by
    rw [two_nsmul]
    calc c + c = p * a * (1 - p) - p * b * (1 - p) := by rw [hpb1p, sub_neg_eq_add]
      _ = p * d * (1 - p) := by dsimp only [c, d]; noncomm_ring
  have h1_c_tilde : (a₁ + b₁) * c = c * (a2t + b2t) := by
    have hcomm1 : (p * CFC.abs d * p) * ((2 : ℕ) • c) =
        ((2 : ℕ) • c) * ((1 - p) * CFC.abs d * (1 - p)) := by
      rw [h2c]
      have hL1 : (p * CFC.abs d * p) * (p * d * (1 - p)) = p * (d * CFC.abs d) * (1 - p) := by
        calc (p * CFC.abs d * p) * (p * d * (1 - p))
            = p * CFC.abs d * (p * p) * d * (1 - p) := by simp only [mul_assoc]
          _ = p * (CFC.abs d * p) * d * (1 - p) := by rw [hp_idem]; simp only [mul_assoc]
          _ = (p * p) * (CFC.abs d * d) * (1 - p) := by
                rw [← hcomm_p_absd.eq]; simp only [mul_assoc]
          _ = p * (d * CFC.abs d) * (1 - p) := by rw [hp_idem, hcomm_d_absd.eq]
      have hR1 : (p * d * (1 - p)) * ((1 - p) * CFC.abs d * (1 - p)) =
          p * (d * CFC.abs d) * (1 - p) := by
        calc (p * d * (1 - p)) * ((1 - p) * CFC.abs d * (1 - p))
            = p * d * ((1 - p) * (1 - p)) * CFC.abs d * (1 - p) := by simp only [mul_assoc]
          _ = p * d * ((1 - p) * CFC.abs d) * (1 - p) := by
                rw [h1p_idem]; simp only [mul_assoc]
          _ = p * (d * CFC.abs d) * ((1 - p) * (1 - p)) := by
                rw [hcomm_1p_absd.eq]; simp only [mul_assoc]
          _ = p * (d * CFC.abs d) * (1 - p) := congrArg (p * (d * CFC.abs d) * ·) h1p_idem
      exact hL1.trans hR1.symm
    rw [← hsum1_d, ← hsum2_d, mul_smul_comm, smul_mul_assoc] at hcomm1
    exact two_nsmul_cancel hcomm1
  have h2_c_tilde : (a₁ - b₁) * c = c * (a2t - b2t) := by
    have hd2 : p * (d * d) * (1 - p) = 0 := by
      have hdd : d * d = CFC.abs d * CFC.abs d := by
        simpa only [hd_sa.star_eq] using (CFC.abs_mul_abs d).symm
      have hp1p : p * (CFC.abs d * (1 - p)) = 0 := by
        rw [← hcomm_1p_absd.eq, ← mul_assoc, mul_sub, mul_one, hp_idem, sub_self, zero_mul]
      rw [hdd, ← mul_assoc p (CFC.abs d) (CFC.abs d), hcomm_p_absd.eq,
        mul_assoc (CFC.abs d * p) (CFC.abs d) (1 - p),
        mul_assoc (CFC.abs d) p (CFC.abs d * (1 - p)), hp1p, mul_zero]
    have hdiff_calc : p * (d * d) * (1 - p) =
        (a₁ - b₁) * ((2 : ℕ) • c) - ((2 : ℕ) • c) * (a2t - b2t) := by
      rw [hdiff1, hdiff2, h2c]
      calc p * (d * d) * (1 - p)
          = p * d * (p + (1 - p)) * d * (1 - p) := by
              rw [add_sub_cancel, mul_one]; simp only [mul_assoc]
        _ = (p * d * (p * p)) * d * (1 - p) + p * d * ((1 - p) * (1 - p)) * d * (1 - p) := by
              rw [hp_idem, h1p_idem]; noncomm_ring
        _ = (p * d * p) * (p * d * (1 - p)) -
              (p * d * (1 - p)) * ((1 - p) * (-d) * (1 - p)) := by noncomm_ring
    have h2' := sub_eq_zero.mp (hdiff_calc.symm.trans hd2)
    rw [mul_smul_comm, smul_mul_assoc] at h2'
    exact two_nsmul_cancel h2'
  have ha₁_c : a₁ * c = c * a2t := two_nsmul_cancel <| by
    rw [two_nsmul, two_nsmul, show a₁ * c + a₁ * c = (a₁ + b₁) * c + (a₁ - b₁) * c by
      noncomm_ring, h1_c_tilde, h2_c_tilde]; noncomm_ring
  have hb₁_c : b₁ * c = c * b2t := two_nsmul_cancel <| by
    rw [two_nsmul, two_nsmul, show b₁ * c + b₁ * c = (a₁ + b₁) * c - (a₁ - b₁) * c by
      noncomm_ring, h1_c_tilde, h2_c_tilde]; noncomm_ring
  obtain ⟨_, hka, h1ka⟩ := (isStrict_iff_ker_eq_bot_of_nonneg ha_strict.mem ha0).mp ha_strict
  obtain ⟨_, hkb, h1kb⟩ := (isStrict_iff_ker_eq_bot_of_nonneg hb_strict.mem hb0).mp hb_strict
  have ha₁_ker := corner_inj_of_ker_eq_bot hp ha0 hka
  have hb₁_ker := corner_inj_of_ker_eq_bot hp hb0 hkb
  have ha2t_ker := corner_inj_of_ker_eq_bot hp.one_sub (sub_nonneg.mpr ha1) h1ka
  have hb2t_ker := corner_inj_of_ker_eq_bot hp.one_sub (sub_nonneg.mpr hb1) h1kb
  have hab₁_ker := ker_sub_add_eq_zero_of_isAbsolutelyCompatible ha_strict hb_strict hab rfl
    hzp_sub_hzn hzp_add_hzn hzp_p hsum1
  have ha₁_c_strict : IsStrict (cornerVonNeumannAlgebra M hpM hp) (compressOp p a₁) :=
    (isStrict_compressOp_iff_of_nonneg hpM hp ha₁M ha₁0 ha₁_p).mpr
      ⟨ha₁_le, ha₁_ker, corner_sub_inj_of_sum_inj hb₁0 hsum1_le hab₁_ker⟩
  have hb₁_c_strict : IsStrict (cornerVonNeumannAlgebra M hpM hp) (compressOp p b₁) :=
    (isStrict_compressOp_iff_of_nonneg hpM hp hb₁M hb₁0 hb₁_p).mpr
      ⟨hb₁_le, hb₁_ker, corner_sub_inj_of_sum_inj ha₁0 (add_comm a₁ b₁ ▸ hsum1_le)
        fun v hv h0 ↦ hab₁_ker v hv (add_comm b₁ a₁ ▸ h0)⟩
  have hab₁_c_strict : IsStrict (cornerVonNeumannAlgebra M hpM hp) (compressOp p (a₁ + b₁)) :=
    (isStrict_compressOp_iff_of_nonneg hpM hp (add_mem ha₁M hb₁M) (add_nonneg ha₁0 hb₁0)
      (by rw [mul_add, add_mul, ha₁_p, hb₁_p])).mpr
      ⟨hsum1_le, fun v hv h0 ↦
        ha₁_ker v hv (left_eq_zero_of_add_apply_eq_zero ha₁0 hb₁0 h0), hab₁_ker⟩
  set u : H →L[ℂ] H := (star c).polarFactor
  have huM : u ∈ M := M.polarFactor_mem (star_mem hcM)
  have ha₁b₁_ker : (a₁ * b₁).ker = p.ker := ker_eq_ker_of_mul_proj hp hb₁_p ha₁_ker hb₁_ker
  have ha2tb2t_ker : (a2t * b2t).ker = (1 - p).ker :=
    ker_eq_ker_of_mul_proj hp.one_sub (by dsimp only [b2t]; rw [← mul_assoc (1 - p),
      ← mul_assoc (1 - p), h1p_idem, mul_assoc, mul_assoc, h1p_idem]; simp only [mul_assoc])
      ha2t_ker hb2t_ker
  obtain ⟨hu_init, hu_fin⟩ := polarFactor_init_fin_of_ker (T := star c) hp hp.one_sub
    (by rw [star_star]; exact hc_star_c) (by rw [star_star]; exact hstar_c_c)
    ha₁b₁_ker ha2tb2t_ker
  have hc_polar : c = CFC.sqrt (a₁ * b₁) * star u := by
    have hsc : star c = u * CFC.sqrt (a₁ * b₁) := by
      have h1 : star c = u * (star c).modulus := by
        rw [ContinuousLinearMap.mul_def]; exact (star c).polarFactor_comp_modulus.symm
      have hmod : (star c).modulus = CFC.sqrt (a₁ * b₁) := by
        rw [(star c).modulus_eq_abs, CFC.abs, star_star, hc_star_c]
      rwa [hmod] at h1
    have hsqrt_sa : IsSelfAdjoint (CFC.sqrt (a₁ * b₁)) :=
      (CFC.sqrt_nonneg (a₁ * b₁)).isSelfAdjoint
    simpa only [star_star, star_mul, hsqrt_sa.star_eq] using congrArg star hsc
  have h1pu : (1 - p) * u = u := one_sub_proj_mul_of_mul_star_self_eq hp hu_fin
  have hsu1p : star u * (1 - p) = star u := by
    simpa only [star_mul, h1p_sa.star_eq] using congrArg star h1pu
  have hpsu : p * star u = star u := by
    simpa only [star_mul, hp_sa.star_eq] using
      congrArg star (mul_proj_of_star_mul_self_eq hp hu_init)
  have hcomm_a₁_sqrt : Commute a₁ (CFC.sqrt (a₁ * b₁)) := by
    rw [CFC.sqrt]; exact (((Commute.refl a₁).mul_right hcomm_a₁_b₁).symm.cfcₙ_nnreal
      NNReal.sqrt).symm
  have hcomm_b₁_sqrt : Commute b₁ (CFC.sqrt (a₁ * b₁)) := by
    rw [CFC.sqrt]; exact ((hcomm_a₁_b₁.symm.mul_right (Commute.refl b₁)).symm.cfcₙ_nnreal
      NNReal.sqrt).symm
  have ha₁b₁_nn : 0 ≤ a₁ * b₁ := hcomm_a₁_b₁.mul_nonneg ha₁0 hb₁0
  have hsu_a2t_u : star u * a2t * u = a₁ :=
    intertwine_conj_polar ha₁_l ha₁_r hpsu hu_init hc_polar ha₁b₁_nn ha₁b₁_ker hcomm_a₁_sqrt ha₁_c
  have hsu_b2t_u : star u * b2t * u = b₁ :=
    intertwine_conj_polar hb₁_l hb₁_r hpsu hu_init hc_polar ha₁b₁_nn ha₁b₁_ker hcomm_b₁_sqrt hb₁_c
  have hcomm_p_ab : Commute p (a₁ * b₁) := by
    change p * (a₁ * b₁) = (a₁ * b₁) * p
    rw [← mul_assoc p a₁ b₁, ha₁_l, mul_assoc a₁ b₁ p, hb₁_r]
  have hcomm_p_sqrt : Commute p (CFC.sqrt (a₁ * b₁)) := by
    rw [CFC.sqrt]; exact (hcomm_p_ab.symm.cfcₙ_nnreal NNReal.sqrt).symm
  have hsqrt_sa : IsSelfAdjoint (CFC.sqrt (a₁ * b₁)) :=
    (CFC.sqrt_nonneg (a₁ * b₁)).isSelfAdjoint
  have hsqrt_p : p * CFC.sqrt (a₁ * b₁) * p = CFC.sqrt (a₁ * b₁) := by
    refine (CFC.sqrt_unique ?_ (nonneg_conj_proj (CFC.sqrt_nonneg (a₁ * b₁)) hp_sa)).symm
    have hp_s : p * CFC.sqrt (a₁ * b₁) = CFC.sqrt (a₁ * b₁) * p := hcomm_p_sqrt.eq
    calc (p * CFC.sqrt (a₁ * b₁) * p) * (p * CFC.sqrt (a₁ * b₁) * p)
        = (CFC.sqrt (a₁ * b₁) * p) * (CFC.sqrt (a₁ * b₁) * p) := by
            rw [hp_s, mul_assoc _ p p, hp_idem]
      _ = CFC.sqrt (a₁ * b₁) * (p * CFC.sqrt (a₁ * b₁)) * p := by simp only [mul_assoc]
      _ = (CFC.sqrt (a₁ * b₁) * CFC.sqrt (a₁ * b₁)) * (p * p) := by
            rw [hp_s]; simp only [mul_assoc]
      _ = a₁ * b₁ := by
            rw [hp_idem, CFC.sqrt_mul_sqrt_self _ ha₁b₁_nn, mul_assoc, hb₁_r]
  have hsqrt_up : CFC.sqrt (a₁ * b₁) * (star u * u) * p = CFC.sqrt (a₁ * b₁) := by
    calc CFC.sqrt (a₁ * b₁) * (star u * u) * p = CFC.sqrt (a₁ * b₁) * p * p := by rw [hu_init]
      _ = p * CFC.sqrt (a₁ * b₁) * p := by rw [← hcomm_p_sqrt.eq]
      _ = CFC.sqrt (a₁ * b₁) := hsqrt_p
  have ha_au : p * (a * u) * p = CFC.sqrt (a₁ * b₁) := by
    calc p * (a * u) * p = c * u * p := by
          nth_rw 1 [← h1pu]; dsimp only [c]; simp only [mul_assoc]
      _ = CFC.sqrt (a₁ * b₁) := by rw [hc_polar]; simp only [mul_assoc]; exact hsqrt_up
  have ha_sua : p * (star u * a) * p = CFC.sqrt (a₁ * b₁) := by
    simpa only [star_mul, hp_sa.star_eq, ha_sa.star_eq, star_star, hsqrt_sa.star_eq,
      mul_assoc] using congrArg star ha_au
  have hdiag22 : ∀ {x x₁ x2t : H →L[ℂ] H}, x2t = (1 - p) * (1 - x) * (1 - p) →
      star u * x2t * u = x₁ → p * x₁ = x₁ → x₁ * p = x₁ → p * (star u * x * u) * p = p - x₁ :=
    fun {x x₁ x2t} hx2t hconj hpx hxp ↦ by
      have hpu0 : p * u = 0 := proj_mul_eq_zero_of_mul_star_self_eq hp hu_fin
      have h1px1p : (1 - p) * x * (1 - p) = 1 - p - x2t := by rw [hx2t]; noncomm_ring [hp_idem]
      have hsu_eq : star u * x * u = p - x₁ := calc
        star u * x * u = (star u * (1 - p)) * x * ((1 - p) * u) := by rw [hsu1p, h1pu]
        _ = star u * ((1 - p) * x * (1 - p)) * u := by simp only [mul_assoc]
        _ = star u * (1 - p - x2t) * u := by rw [h1px1p]
        _ = star u * u - star u * p * u - star u * x2t * u := by noncomm_ring
        _ = p - x₁ := by rw [hu_init, mul_assoc (star u) p u, hpu0, mul_zero, sub_zero, hconj]
      rw [hsu_eq, mul_sub, sub_mul, hpx, hxp, hp_idem, hp_idem]
  have ha_suau : p * (star u * a * u) * p = p - a₁ := hdiag22 rfl hsu_a2t_u ha₁_l ha₁_r
  have hb_bu : p * (b * u) * p = -CFC.sqrt (a₁ * b₁) := by
    calc p * (b * u) * p = (p * b * (1 - p)) * u * p := by
          nth_rw 1 [← h1pu]; simp only [mul_assoc]
      _ = -(CFC.sqrt (a₁ * b₁) * (star u * u) * p) := by rw [hpb1p, hc_polar]; noncomm_ring
      _ = -CFC.sqrt (a₁ * b₁) := by rw [hsqrt_up]
  have hb_sub : p * (star u * b) * p = -CFC.sqrt (a₁ * b₁) := by
    simpa only [star_mul, star_neg, hp_sa.star_eq, hb_sa.star_eq, star_star, hsqrt_sa.star_eq,
      mul_assoc] using congrArg star hb_bu
  have hb_subu : p * (star u * b * u) * p = p - b₁ := hdiag22 rfl hsu_b2t_u hb₁_l hb₁_r
  exact ⟨a₁, b₁, u, hpM, hp, huM, hu_init, hu_fin, ha₁M, hb₁M, ha₁0, ha₁_le, hb₁0, hb₁_le,
    hcomm_a₁_b₁, hsum1_le, ha₁_c_strict, hb₁_c_strict, hab₁_c_strict,
    rfl, rfl, ha_au, ha_sua, ha_suau, hb_bu, hb_sub, hb_subu⟩

/-- **Theorem 1.2.** Let $\mathcal{M}$ be a concrete von Neumann algebra on $H$, let
$a, b \in [0, 1]_{\mathcal{M}}$ be strict and absolutely compatible, and set
$p = 1 - r(a \circ b)$. Then $p$ is a halving projection in $\mathcal{M}$
(`cornerSubspace p ≃ₗᵢ[ℂ] cornerSubspace (1 - p)` and `U : H ≃ₗᵢ[ℂ] Hn (cornerSubspace p) 2`
with `M.mapLinearIsometryEquiv U = (cornerVonNeumannAlgebra M hpM hp).matrixVNA 2`), and there
exist commuting strict elements $a_1, b_1 \in [0, p] \cap \mathcal{M}$ with $a_1 + b_1 \le p$
and $a_1 + b_1$ strict in $p \mathcal{M} p$ realizing the $2 \times 2$ block forms of $a$ and
$b$. -/
theorem exists_halving_decomposition_of_isAbsolutelyCompatible {M : VonNeumannAlgebra H}
    {a b : H →L[ℂ] H} (ha_strict : IsStrict M a) (hb_strict : IsStrict M b)
    (hab : IsAbsolutelyCompatible a b) :
    let p := 1 - opRangeProj M (jordanProd a b)
    IsHalvingProjection M p ∧
    Nonempty (cornerSubspace p ≃ₗᵢ[ℂ] cornerSubspace (1 - p)) ∧
    ∃ (a₁ b₁ : H →L[ℂ] H) (hpM : p ∈ M) (hp : IsStarProjection p)
      (U : H ≃ₗᵢ[ℂ] Hn (cornerSubspace p) 2),
      M.mapLinearIsometryEquiv U = (cornerVonNeumannAlgebra M hpM hp).matrixVNA 2 ∧
      a₁ ∈ M ∧ b₁ ∈ M ∧ 0 ≤ a₁ ∧ a₁ ≤ p ∧ 0 ≤ b₁ ∧ b₁ ≤ p ∧
      Commute a₁ b₁ ∧ a₁ + b₁ ≤ p ∧
      IsStrict (cornerVonNeumannAlgebra M hpM hp) (compressOp p a₁) ∧
      IsStrict (cornerVonNeumannAlgebra M hpM hp) (compressOp p b₁) ∧
      IsStrict (cornerVonNeumannAlgebra M hpM hp) (compressOp p (a₁ + b₁)) ∧
      (U.conjStarAlgEquiv a =
        mkMatrixTwo (compressOp p a₁) (compressOp p (CFC.sqrt (a₁ * b₁)))
          (compressOp p (CFC.sqrt (a₁ * b₁))) (1 - compressOp p a₁)) ∧
      (U.conjStarAlgEquiv b =
        mkMatrixTwo (compressOp p b₁) (-compressOp p (CFC.sqrt (a₁ * b₁)))
          (-compressOp p (CFC.sqrt (a₁ * b₁))) (1 - compressOp p b₁)) := by
  dsimp only
  let p := 1 - opRangeProj M (jordanProd a b)
  obtain ⟨a₁, b₁, u, hpM, hp, huM, hu_init, hu_fin, ha₁M, hb₁M, ha₁0, ha₁_le, hb₁0, hb₁_le,
    hcomm_a₁_b₁, hsum1_le, ha₁_c_strict, hb₁_c_strict, hab₁_c_strict,
    ha₁_p, hb₁_p, ha_au, ha_sua, ha_suau, hb_bu, hb_sub, hb_subu⟩ :=
    exists_halving_corner_data ha_strict hb_strict hab (rfl : p = _)
  have hp_idem : p * p = p := hp.isIdempotentElem.eq
  have hcomp_congr :
      ∀ {x y : H →L[ℂ] H}, p * x * p = y → compressOp p x = compressOp p y := fun {x y} hxy ↦ by
    have hext : liftCornerOp p (compressOp p x) = liftCornerOp p (compressOp p y) := by
      rw [liftCornerOp_compressOp hp x, liftCornerOp_compressOp hp y, ← hxy,
        ← mul_assoc p (p * x) p, ← mul_assoc p p x, hp_idem, mul_assoc (p * x) p p, hp_idem]
    simpa only [compressOp_liftCornerOp] using congrArg (compressOp p) hext
  have hconj_a : (halvingPiLpEquiv hp hu_init hu_fin).symm.conjStarAlgEquiv a =
      mkMatrixTwo (compressOp p a₁) (compressOp p (CFC.sqrt (a₁ * b₁)))
        (compressOp p (CFC.sqrt (a₁ * b₁))) (1 - compressOp p a₁) := by
    rw [conj_halvingPiLpEquiv_symm hp hu_init hu_fin a, hcomp_congr ha₁_p, hcomp_congr ha_au,
      hcomp_congr ha_sua, hcomp_congr ha_suau, compressOp_sub, compressOp_self]
  have hconj_b : (halvingPiLpEquiv hp hu_init hu_fin).symm.conjStarAlgEquiv b =
      mkMatrixTwo (compressOp p b₁) (-compressOp p (CFC.sqrt (a₁ * b₁)))
        (-compressOp p (CFC.sqrt (a₁ * b₁))) (1 - compressOp p b₁) := by
    rw [conj_halvingPiLpEquiv_symm hp hu_init hu_fin b, hcomp_congr hb₁_p,
      hcomp_congr hb_bu, hcomp_congr hb_sub, hcomp_congr hb_subu,
      compressOp_neg, compressOp_sub, compressOp_self]
  refine ⟨isHalvingProjection_iff.mpr ⟨hpM, hp, u, huM, hu_init, hu_fin⟩,
    ⟨halvingRangeEquiv hp hu_init hu_fin⟩,
    a₁, b₁, hpM, hp, (halvingPiLpEquiv hp hu_init hu_fin).symm,
    mapLinearIsometryEquiv_halvingPiLpEquiv_symm hpM hp huM hu_init hu_fin,
    ha₁M, hb₁M, ha₁0, ha₁_le, hb₁0, hb₁_le, hcomm_a₁_b₁, hsum1_le,
    ha₁_c_strict, hb₁_c_strict, hab₁_c_strict, hconj_a, hconj_b⟩

end TheoremTwo

end Papers.arxiv_2110_13108
