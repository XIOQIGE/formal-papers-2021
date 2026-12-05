module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Csenge Lili Ködmön, Zsolt Lángi, "Extremal convex polygons inscribed in a given convex polygon",
arXiv:2101.03061, https://arxiv.org/abs/2101.03061. Original paper copyright (c) 2021 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2101_03061.PerimeterOrbits
public import PaperLib.Geometry.Polygon.Regular.Basic
public import PaperLib.Geometry.Polygon.Quadrilateral

/-!
# Regular Midpoint Polygons (Remark 5) and Regular Pentagon Area Counterexample

Formalizes Remark 5 (``): for any regular `n`-gon (`5 ≤ n`), its midpoint
polygon is minimum-perimeter inscribed. Also proves the explicit counterexample for `n = 5`
showing that the paper's "minimum area" wording in Remark 5 (line 307) is false for area while
true for perimeter.

## Main declarations

* `midpointPolygon_regularOfBasis`: the midpoint polygon of `regularOfBasis b n c r θ₀` is
  `regularOfBasis b n c (r * cos (π / n)) (θ₀ + π / n)`.
* `midpointPolygon_regularOfBasis_isMinPerimeterInscribed`: Remark 5 for any oriented orthonormal
  basis.
* `midpointPolygon_regular_isMinPerimeterInscribed`: Remark 5 on `EuclideanSpace ℝ (Fin 2)`.
* `midpointPolygon_regular_five_not_isMinAreaInscribed`: counterexample on `Polygon.regular 5 0 1 0`
  demonstrating that the midpoint pentagon is strictly not minimum-area inscribed.

## Source correspondence

* `arxiv_re_revised.tex` (``, lines 306–308).

## Formalization notes

* `` (line 307) states that the midpoint polygon `Q` of a regular `n`-gon `C`
  is a "minimum area convex polygon inscribed in `C`" before proving `Q ∈ F(C)` (minimum
  perimeter). For `C = Polygon.regular 5 0 1 0`, `C.midpointPolygon ℝ` is minimum-perimeter
  inscribed (`midpointPolygon_regular_isMinPerimeterInscribed`) but strictly not minimum-area
  inscribed (`midpointPolygon_regular_five_not_isMinAreaInscribed`).
-/

public section

open Module Set Polygon
open scoped Real RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_2101_03061

section RegularPolygons

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]
variable {o : Orientation ℝ E (Fin 2)}

private lemma finRotate_val_eq_reg {n : ℕ} [NeZero n] (x : Fin n) :
    (finRotate n x).val = (x.val + 1) % n := by
  by_cases h : x.val + 1 < n
  · rw [Fin.coe_finRotate_of_add_one_lt h, Nat.mod_eq_of_lt h]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    rw [show x = Fin.last m from Fin.ext (by have := x.isLt; simp; omega), finRotate_last]; simp

private lemma val_iterate_finRotate_reg {n : ℕ} [NeZero n] (t : ℕ) (i : Fin n) :
    ((finRotate n)^[t] i).val = (i.val + t) % n := by
  induction t with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ t ih =>
      rw [Function.iterate_succ_apply', finRotate_val_eq_reg, ih, Nat.mod_add_mod, add_assoc]

omit [Fact (finrank ℝ E = 2)] in
private lemma regularOfBasis_next_eq {b : OrthonormalBasis (Fin 2) ℝ E} {n : ℕ} (hn : 3 ≤ n)
    (c : E) (r θ₀ : ℝ) (k : Fin n) :
    regularOfBasis b n c r θ₀ (finRotate n k) =
      c + (r * Real.cos (θ₀ + 2 * Real.pi * (k : ℕ) / n + 2 * Real.pi / n)) • b 0 +
        (r * Real.sin (θ₀ + 2 * Real.pi * (k : ℕ) / n + 2 * Real.pi / n)) • b 1 := by
  have : NeZero n := ⟨by omega⟩
  rw [regularOfBasis_apply, vadd_eq_add]
  by_cases hlt : k.val + 1 < n
  · rw [Fin.coe_finRotate_of_add_one_lt hlt, Nat.cast_add, Nat.cast_one,
      show θ₀ + 2 * Real.pi * ((k.val : ℝ) + 1) / n =
        θ₀ + 2 * Real.pi * (k.val : ℝ) / n + 2 * Real.pi / n by ring]; abel
  · have hkn : k.val + 1 = n := by have := k.isLt; omega
    have hrot : finRotate n k = 0 := Fin.ext (by
      rw [finRotate_val_eq_reg, hkn, Nat.mod_self, Fin.val_zero])
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkn' : (n : ℝ) = (k.val : ℝ) + 1 := by exact_mod_cast hkn.symm
    rw [hrot, Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, add_zero,
      show θ₀ + 2 * Real.pi * (k.val : ℝ) / n + 2 * Real.pi / n = θ₀ + 2 * Real.pi by
        rw [hkn']; field_simp [hn0]; ring,
      Real.cos_add_two_pi, Real.sin_add_two_pi]; abel

omit [Fact (finrank ℝ E = 2)] in
/-- The midpoint polygon of a regular `n`-gon `regularOfBasis b n c r θ₀` (`3 ≤ n`) is the
concentric regular `n`-gon of radius `r * cos (π / n)` rotated by `π / n`. -/
theorem midpointPolygon_regularOfBasis (b : OrthonormalBasis (Fin 2) ℝ E) {n : ℕ} (hn : 3 ≤ n)
    (c : E) (r θ₀ : ℝ) :
    (regularOfBasis b n c r θ₀).midpointPolygon ℝ =
      regularOfBasis b n c (r * Real.cos (Real.pi / n)) (θ₀ + Real.pi / n) := by
  ext k
  rw [midpointPolygon_apply, midpoint_eq_smul_add, regularOfBasis_apply,
    regularOfBasis_next_eq hn c r θ₀ k, regularOfBasis_apply, vadd_eq_add, vadd_eq_add]
  set α := θ₀ + 2 * Real.pi * (k.val : ℝ) / n
  set δ := Real.pi / n
  have hcos : Real.cos α + Real.cos (α + 2 * δ) = 2 * Real.cos (α + δ) * Real.cos δ := by
    have h1 := Real.cos_sub (α + δ) δ
    have h2 := Real.cos_add (α + δ) δ
    rw [add_sub_cancel_right] at h1
    rw [show α + δ + δ = α + 2 * δ by ring] at h2; linarith
  have hsin : Real.sin α + Real.sin (α + 2 * δ) = 2 * Real.sin (α + δ) * Real.cos δ := by
    have h1 := Real.sin_sub (α + δ) δ
    have h2 := Real.sin_add (α + δ) δ
    rw [add_sub_cancel_right] at h1
    rw [show α + δ + δ = α + 2 * δ by ring] at h2; linarith
  have hang : θ₀ + δ + 2 * Real.pi * (k.val : ℝ) / n = α + δ := by dsimp only [α]; ring
  have h2d : 2 * δ = 2 * Real.pi / n := by dsimp only [δ]; ring
  rw [hang, ← h2d]
  have hsum : ((r * Real.cos α) • b 0 + (r * Real.sin α) • b 1 + c) +
      (c + (r * Real.cos (α + 2 * δ)) • b 0 + (r * Real.sin (α + 2 * δ)) • b 1) =
      (2 : ℝ) • ((r * Real.cos δ * Real.cos (α + δ)) • b 0 +
        (r * Real.cos δ * Real.sin (α + δ)) • b 1 + c) := by
    have h0 : r * Real.cos α + r * Real.cos (α + 2 * δ) =
        2 * (r * Real.cos δ * Real.cos (α + δ)) := by linarith [congrArg (r * ·) hcos]
    have h1 : r * Real.sin α + r * Real.sin (α + 2 * δ) =
        2 * (r * Real.cos δ * Real.sin (α + δ)) := by linarith [congrArg (r * ·) hsin]
    calc _ = (r * Real.cos α + r * Real.cos (α + 2 * δ)) • b 0 +
          (r * Real.sin α + r * Real.sin (α + 2 * δ)) • b 1 + (2 : ℝ) • c := by module
      _ = (2 * (r * Real.cos δ * Real.cos (α + δ))) • b 0 +
          (2 * (r * Real.cos δ * Real.sin (α + δ))) • b 1 + (2 : ℝ) • c := by rw [h0, h1]
      _ = _ := by module
  rw [hsum, invOf_eq_inv, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

omit [Fact (finrank ℝ E = 2)] in
private lemma lineReflect_comm (a b : E) : lineReflect a b = lineReflect b a := by
  ext x; rw [lineReflect_apply, lineReflect_apply]
  have hneg : b - a = -(a - b) := by abel
  have hlin : ∀ v : E, lineReflectLinear (b - a) v = lineReflectLinear (a - b) v := fun v ↦ by
    rw [lineReflectLinear_apply, lineReflectLinear_apply, hneg, inner_neg_right, norm_neg,
      neg_div, mul_neg, neg_smul, smul_neg, neg_neg]
  rw [hlin, show x - a = (x - b) + (b - a) by abel, map_add,
    show lineReflectLinear (a - b) (b - a) = b - a by
      rw [lineReflectLinear_apply, hneg, inner_neg_left, real_inner_self_eq_norm_sq, neg_div]
      by_cases h0 : ‖a - b‖ = 0
      · have heq : a - b = 0 := norm_eq_zero.mp h0; simp [heq]
      · rw [div_self (pow_ne_zero 2 h0)]; module]
  abel

omit [Fact (finrank ℝ E = 2)] in
private lemma isometry_comp_lineReflect (σ : E ≃ᵃⁱ[ℝ] E) (a b x : E) :
    σ (lineReflect a b x) = lineReflect (σ a) (σ b) (σ x) := by
  rw [lineReflect_apply, lineReflect_apply]
  have h1 := σ.map_vsub (a + lineReflectLinear (b - a) (x - a)) a
  rw [vsub_eq_sub, vsub_eq_sub, add_sub_cancel_left] at h1
  have h2 := σ.map_vsub b a; rw [vsub_eq_sub, vsub_eq_sub] at h2
  have h3 := σ.map_vsub x a; rw [vsub_eq_sub, vsub_eq_sub] at h3
  have hlin : σ.linearIsometryEquiv (lineReflectLinear (b - a) (x - a)) =
      lineReflectLinear (σ b - σ a) (σ x - σ a) := by
    rw [lineReflectLinear_apply, lineReflectLinear_apply, map_sub, map_smul, ← h2, ← h3,
      σ.linearIsometryEquiv.inner_map_map, σ.linearIsometryEquiv.norm_map]
  rw [hlin] at h1
  calc σ (a + lineReflectLinear (b - a) (x - a))
      = σ a + (σ (a + lineReflectLinear (b - a) (x - a)) - σ a) := by abel
    _ = _ := by rw [← h1]

/-- **Remark 5** (``): for any regular `n`-gon `C = regularOfBasis b n c r θ₀`
with `5 ≤ n` and `0 < r`, its midpoint polygon `C.midpointPolygon ℝ` is a minimum-perimeter convex
polygon inscribed in `C`. -/
theorem midpointPolygon_regularOfBasis_isMinPerimeterInscribed
    {b : OrthonormalBasis (Fin 2) ℝ E} (hb : b.toBasis.orientation = o)
    {n : ℕ} (hn : 5 ≤ n) (c : E) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    IsMinPerimeterInscribed o (regularOfBasis b n c r θ₀)
      ((regularOfBasis b n c r θ₀).midpointPolygon ℝ) := by
  have : NeZero n := ⟨by omega⟩
  set C := regularOfBasis b n c r θ₀
  set Q := C.midpointPolygon ℝ
  have hC : C.IsStrictlyPosConvex o := isStrictlyPosConvex_regularOfBasis hb (by omega) c hr θ₀
  set δ := Real.pi / n
  have hn5_real : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hδ_pos : 0 < δ := div_pos Real.pi_pos (by linarith)
  have hcos_pos : 0 < Real.cos δ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],
      (div_lt_div_iff₀ (by linarith) two_pos).mpr (by nlinarith [Real.pi_pos])⟩
  have hQ_eq : Q = regularOfBasis b n c (r * Real.cos δ) (θ₀ + δ) :=
    midpointPolygon_regularOfBasis b (by omega) c r θ₀
  have hQ_orbit : IsUnfoldedOrbit C (1 / 2 : ℝ) Q := by
    refine ⟨by norm_num, ?_, fun k ↦ ?_, fun k _ ↦ ?_⟩
    · rw [show Q 0 = midpoint ℝ (C 0) (C (finRotate n 0)) from midpointPolygon_apply C 0,
        startPoint_def]
      change midpoint ℝ (C 0) (C (finRotate n 0)) =
        AffineMap.lineMap (C 0) (C (finRotate n 0)) (1 / 2 : ℝ)
      rw [AffineMap.lineMap_apply_module, midpoint_eq_smul_add, invOf_eq_inv]; module
    · refine (mem_openEdgeSet_iff_mem_edgePath C k).mpr ⟨1 / 2, by norm_num, ?_⟩
      rw [show Q k = midpoint ℝ (C k) (C (finRotate n k)) from midpointPolygon_apply C k]
      change AffineMap.lineMap (C k) (C (finRotate n k)) (1 / 2 : ℝ) = _
      rw [AffineMap.lineMap_apply_module, midpoint_eq_smul_add, invOf_eq_inv]; module
    · have hrefl_eq : edgeReflection C k (Q (finRotate n k)) =
          (2 : ℝ) • Q k - Q ((finRotate n).symm k) := by
        set β := θ₀ + δ + 2 * Real.pi * (k.val : ℝ) / n
        set e_n := Real.cos β • b 0 + Real.sin β • b 1
        set e_t := (-Real.sin β) • b 0 + Real.cos β • b 1
        have hbn : ⟪e_n, e_t⟫ = 0 := by
          dsimp only [e_n, e_t]
          simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
            real_inner_self_eq_norm_sq, b.orthonormal.1,
            b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1),
            b.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0)]
          ring
        have het_norm : ‖e_t‖ = 1 := by
          have hsq : ‖e_t‖ ^ 2 = 1 := by
            rw [← real_inner_self_eq_norm_sq]; dsimp only [e_t]
            simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
            simp only [real_inner_self_eq_norm_sq, b.orthonormal.1,
              b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1),
              b.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0)]
            nlinarith [Real.sin_sq_add_cos_sq β]
          nlinarith [norm_nonneg e_t]
        have hC_ev : C.edgeVec k = (2 * r * Real.sin δ) • e_t := by
          rw [edgeVec_def, vsub_eq_sub, regularOfBasis_next_eq (by omega) c r θ₀ k,
            regularOfBasis_apply, vadd_eq_add]
          set α := θ₀ + 2 * Real.pi * (k.val : ℝ) / n
          have hα : α = β - δ := by dsimp only [α, β, δ]; ring
          have hc : Real.cos (β + δ) - Real.cos (β - δ) = -2 * Real.sin β * Real.sin δ := by
            rw [Real.cos_add, Real.cos_sub]; ring
          have hs : Real.sin (β + δ) - Real.sin (β - δ) = 2 * Real.cos β * Real.sin δ := by
            rw [Real.sin_add, Real.sin_sub]; ring
          rw [hα, show β - δ + 2 * Real.pi / n = β + δ by dsimp only [δ]; ring]
          dsimp only [e_t]
          calc c + (r * Real.cos (β + δ)) • b 0 + (r * Real.sin (β + δ)) • b 1 -
                ((r * Real.cos (β - δ)) • b 0 + (r * Real.sin (β - δ)) • b 1 + c)
              = (r * (Real.cos (β + δ) - Real.cos (β - δ))) • b 0 +
                  (r * (Real.sin (β + δ) - Real.sin (β - δ))) • b 1 := by module
            _ = (r * (-2 * Real.sin β * Real.sin δ)) • b 0 +
                  (r * (2 * Real.cos β * Real.sin δ)) • b 1 := by rw [hc, hs]
            _ = _ := by module
        have hsin_pos : 0 < Real.sin δ :=
          Real.sin_pos_of_pos_of_lt_pi hδ_pos
            ((div_lt_iff₀ (by linarith)).mpr (by nlinarith [Real.pi_pos]))
        have hqk : Q k - c = (r * Real.cos δ) • e_n := by
          rw [hQ_eq, regularOfBasis_apply, vadd_eq_add, add_sub_cancel_right]; dsimp only [e_n, β]
          module
        have hqnext : Q (finRotate n k) - c =
            (r * Real.cos δ * Real.cos (2 * δ)) • e_n +
              (r * Real.cos δ * Real.sin (2 * δ)) • e_t := by
          rw [hQ_eq, regularOfBasis_next_eq (by omega) c (r * Real.cos δ) (θ₀ + δ) k]
          have hang : θ₀ + δ + 2 * Real.pi * (k.val : ℝ) / n + 2 * Real.pi / n = β + 2 * δ := by
            dsimp only [β, δ]; ring
          rw [hang, Real.cos_add β (2 * δ), Real.sin_add β (2 * δ)]; dsimp only [e_n, e_t]; module
        have hqprev : Q ((finRotate n).symm k) - c =
            (r * Real.cos δ * Real.cos (2 * δ)) • e_n -
              (r * Real.cos δ * Real.sin (2 * δ)) • e_t := by
          have hβ_mod : ∃ m : ℤ,
              θ₀ + δ + 2 * Real.pi * (((finRotate n).symm k).val : ℝ) / n =
                (β - 2 * δ) + m * (2 * Real.pi) := by
            have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            by_cases hk0 : k.val = 0
            · have hk_eq : k = 0 := Fin.ext hk0
              have hs_eq : ((finRotate n).symm 0).val = n - 1 := by
                have h := congrArg Fin.val ((finRotate n).apply_symm_apply (0 : Fin n))
                rw [finRotate_val_eq_reg, Fin.val_zero] at h
                have hlt := ((finRotate n).symm 0).isLt
                by_cases h1 : ((finRotate n).symm 0).val + 1 < n
                · rw [Nat.mod_eq_of_lt h1] at h; omega
                · omega
              refine ⟨1, ?_⟩
              dsimp only [β, δ]
              rw [hk_eq, hs_eq, Fin.val_zero,
                show ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 by rw [Nat.cast_sub (by omega), Nat.cast_one]]
              push_cast; field_simp [hn0]; ring
            · have hs_eq : ((finRotate n).symm k).val = k.val - 1 := by
                have h := congrArg Fin.val ((finRotate n).apply_symm_apply k)
                rw [finRotate_val_eq_reg] at h
                have hlt := ((finRotate n).symm k).isLt
                by_cases h1 : ((finRotate n).symm k).val + 1 < n
                · rw [Nat.mod_eq_of_lt h1] at h; omega
                · rw [show ((finRotate n).symm k).val + 1 = n by omega, Nat.mod_self] at h; omega
              refine ⟨0, ?_⟩
              rw [hs_eq, show ((k.val - 1 : ℕ) : ℝ) = (k.val : ℝ) - 1 by
                rw [Nat.cast_sub (by omega), Nat.cast_one]]
              dsimp only [β, δ]; push_cast; field_simp [hn0]; ring
          obtain ⟨m, hm⟩ := hβ_mod
          rw [hQ_eq, regularOfBasis_apply, vadd_eq_add, add_sub_cancel_right, hm,
            Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
            Real.cos_sub β (2 * δ), Real.sin_sub β (2 * δ)]
          dsimp only [e_n, e_t]; module
        have hlin_refl : (edgeReflection C k).linear (Q (finRotate n k) - Q k) =
            Q k - Q ((finRotate n).symm k) := by
          have hC_ev' : C (finRotate n k) - C k = (2 * r * Real.sin δ) • e_t := hC_ev
          have hsc_pos : 0 < 2 * r * Real.sin δ := by positivity
          have hL_eq : ∀ v : E,
              (edgeReflection C k).linear v = lineReflectLinear e_t v := fun v ↦ by
            rw [edgeReflection_def, lineReflect_linear, hC_ev']
            change lineReflectLinear ((2 * r * Real.sin δ) • e_t) v = lineReflectLinear e_t v
            rw [lineReflectLinear_apply, lineReflectLinear_apply, real_inner_smul_right,
              norm_smul, Real.norm_eq_abs, abs_of_pos hsc_pos, mul_pow, het_norm]
            have : (2 * r * Real.sin δ) ≠ 0 := hsc_pos.ne'
            have hcoef : 2 * ((2 * r * Real.sin δ * ⟪v, e_t⟫) /
                ((2 * r * Real.sin δ) ^ 2 * 1 ^ 2)) * (2 * r * Real.sin δ) =
                2 * (⟪v, e_t⟫ / 1 ^ 2) := by field_simp [this]
            rw [smul_smul, hcoef]
          rw [hL_eq, show Q (finRotate n k) - Q k = (Q (finRotate n k) - c) - (Q k - c) by abel,
            show Q k - Q ((finRotate n).symm k) =
              (Q k - c) - (Q ((finRotate n).symm k) - c) by abel,
            hqk, hqnext, hqprev, lineReflectLinear_apply]
          have hin : ⟪(r * Real.cos δ * Real.cos (2 * δ)) • e_n +
              (r * Real.cos δ * Real.sin (2 * δ)) • e_t - (r * Real.cos δ) • e_n, e_t⟫ =
              r * Real.cos δ * Real.sin (2 * δ) := by
            rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
              real_inner_smul_left, hbn, real_inner_self_eq_norm_sq, het_norm]; ring
          rw [hin, het_norm]; norm_num; module
        have hfixk : edgeReflection C k (Q k) = Q k :=
          edgeReflection_apply_of_mem_edgeLine C k (by
            rw [show Q k = C.edgePath ℝ k (1 / 2) by
              rw [midpointPolygon_apply]
              change midpoint ℝ (C k) (C (finRotate n k)) =
                AffineMap.lineMap (C k) (C (finRotate n k)) (1 / 2 : ℝ)
              rw [AffineMap.lineMap_apply_module, midpoint_eq_smul_add, invOf_eq_inv]; module]
            exact edgePath_mem_edgeLine C k _)
        have hmap := (edgeReflection C k).map_vsub (Q (finRotate n k)) (Q k)
        rw [vsub_eq_sub, vsub_eq_sub, hfixk] at hmap
        change (edgeReflection C k).linear (Q (finRotate n k) - Q k) = _ at hmap
        rw [hlin_refl] at hmap
        calc edgeReflection C k (Q (finRotate n k))
            = Q k + (edgeReflection C k (Q (finRotate n k)) - Q k) := by abel
          _ = Q k + (Q k - Q ((finRotate n).symm k)) := by rw [← hmap]
          _ = (2 : ℝ) • Q k - Q ((finRotate n).symm k) := by module
      rw [hrefl_eq, openSegment_eq_image_lineMap]
      refine ⟨1 / 2, by norm_num, ?_⟩
      rw [AffineMap.lineMap_apply_module]; module
  -- Mirror reflection `σ` across the perpendicular bisector of edge `0`.
  set β₀ := θ₀ + δ
  set e_n0 := Real.cos β₀ • b 0 + Real.sin β₀ • b 1
  set σ : E ≃ᵃⁱ[ℝ] E := lineReflect c (c + e_n0)
  have hσ_inv : Function.Involutive σ := lineReflect_involutive c (c + e_n0)
  have hσ_vert : ∀ k : Fin n, σ (C k) = C (finRotate n (-k)) := fun k ↦ by
    have he0_norm : ‖e_n0‖ = 1 := by
      have hsq : ‖e_n0‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]; dsimp only [e_n0]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
        simp only [real_inner_self_eq_norm_sq, b.orthonormal.1,
          b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1),
          b.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0)]
        nlinarith [Real.sin_sq_add_cos_sq β₀]
      nlinarith [norm_nonneg e_n0]
    have hσ_ang : ∀ θ : ℝ, σ (c + (r * Real.cos θ) • b 0 + (r * Real.sin θ) • b 1) =
        c + (r * Real.cos (2 * β₀ - θ)) • b 0 + (r * Real.sin (2 * β₀ - θ)) • b 1 := fun θ ↦ by
      rw [lineReflect_apply, add_sub_cancel_left,
        show c + (r * Real.cos θ) • b 0 + (r * Real.sin θ) • b 1 - c =
          (r * Real.cos θ) • b 0 + (r * Real.sin θ) • b 1 by abel,
        lineReflectLinear_apply, he0_norm]
      have hin : ⟪(r * Real.cos θ) • b 0 + (r * Real.sin θ) • b 1, e_n0⟫ =
          r * Real.cos (β₀ - θ) := by
        dsimp only [e_n0]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
        simp only [real_inner_self_eq_norm_sq, b.orthonormal.1,
          b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1),
          b.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0)]
        rw [Real.cos_sub]; ring
      rw [hin]; norm_num; dsimp only [e_n0]
      have hcos : 2 * Real.cos (β₀ - θ) * Real.cos β₀ - Real.cos θ = Real.cos (2 * β₀ - θ) := by
        have h1 := Real.cos_add (β₀ - θ) β₀; have h2 := Real.cos_sub (β₀ - θ) β₀
        rw [show β₀ - θ + β₀ = 2 * β₀ - θ by ring] at h1
        rw [show β₀ - θ - β₀ = -θ by ring, Real.cos_neg] at h2; linarith
      have hsin : 2 * Real.cos (β₀ - θ) * Real.sin β₀ - Real.sin θ = Real.sin (2 * β₀ - θ) := by
        have h1 := Real.sin_add (β₀ - θ) β₀; have h2 := Real.sin_sub (β₀ - θ) β₀
        rw [show β₀ - θ + β₀ = 2 * β₀ - θ by ring] at h1
        rw [show β₀ - θ - β₀ = -θ by ring, Real.sin_neg] at h2; linarith
      calc c + ((2 * (r * Real.cos (β₀ - θ))) • (Real.cos β₀ • b 0 + Real.sin β₀ • b 1) -
            ((r * Real.cos θ) • b 0 + (r * Real.sin θ) • b 1))
          = c + (r * (2 * Real.cos (β₀ - θ) * Real.cos β₀ - Real.cos θ)) • b 0 +
              (r * (2 * Real.cos (β₀ - θ) * Real.sin β₀ - Real.sin θ)) • b 1 := by module
        _ = _ := by rw [hcos, hsin]
    rw [regularOfBasis_apply, regularOfBasis_apply, vadd_eq_add, vadd_eq_add,
      show (r * Real.cos (θ₀ + 2 * Real.pi * (k.val : ℝ) / n)) • b 0 +
        (r * Real.sin (θ₀ + 2 * Real.pi * (k.val : ℝ) / n)) • b 1 + c =
        c + (r * Real.cos (θ₀ + 2 * Real.pi * (k.val : ℝ) / n)) • b 0 +
        (r * Real.sin (θ₀ + 2 * Real.pi * (k.val : ℝ) / n)) • b 1 by abel, hσ_ang]
    have hang_mod : ∃ m : ℤ, 2 * β₀ - (θ₀ + 2 * Real.pi * (k.val : ℝ) / n) =
        (θ₀ + 2 * Real.pi * ((finRotate n (-k)).val : ℝ) / n) + m * (2 * Real.pi) := by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hval : ((finRotate n (-k)).val : ℝ) =
          if k.val ≤ 1 then (1 - k.val : ℝ) else (n + 1 - k.val : ℝ) := by
        rw [finRotate_val_eq_reg]
        by_cases hk0 : k.val = 0
        · have hk_eq : k = 0 := Fin.ext hk0
          simp [hk_eq, Nat.mod_eq_of_lt (by omega : 1 < n)]
        · have hk_ne : k ≠ 0 := fun h ↦ hk0 (congrArg Fin.val h)
          have hneg : (-k).val = n - k.val := by simp [Fin.val_neg, hk_ne]
          rw [hneg]
          by_cases hk1 : k.val = 1
          · rw [hk1, Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]; simp
          · have hlt : n - k.val + 1 < n := by omega
            have hnot1 : ¬k.val ≤ 1 := by omega
            simp only [Nat.mod_eq_of_lt hlt, hnot1, ↓reduceIte, Nat.cast_add,
              Nat.cast_sub k.isLt.le, Nat.cast_one]
            ring
      by_cases hk1 : k.val ≤ 1
      · refine ⟨0, ?_⟩
        rw [hval]; simp only [hk1, ↓reduceIte]; dsimp only [β₀, δ]; field_simp [hn0]; ring
      · refine ⟨-1, ?_⟩
        rw [hval]; simp only [hk1, ↓reduceIte]; dsimp only [β₀, δ]; field_simp [hn0]; ring
    obtain ⟨m, hm⟩ := hang_mod
    rw [hm, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]; abel
  have hσ_start : ∀ τ : ℝ, σ (startPoint C τ) = startPoint C (1 - τ) := fun τ ↦ by
    rw [startPoint_def, startPoint_def]
    change σ.toAffineMap (AffineMap.lineMap (C 0) (C (finRotate n 0)) τ) =
      AffineMap.lineMap (C 0) (C (finRotate n 0)) (1 - τ)
    have h0 := hσ_vert 0; simp only [neg_zero] at h0
    have h1 := hσ_vert (finRotate n 0)
    have hrot_neg : finRotate n (-finRotate n (0 : Fin n)) = 0 := by
      have hn1 : n ≠ 1 := by omega
      apply Fin.ext
      rw [finRotate_val_eq_reg, Fin.val_neg, finRotate_val_eq_reg, Fin.val_zero, zero_add,
        Nat.mod_eq_of_lt (by omega : 1 < n)]
      simp [hn1, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    rw [hrot_neg] at h1
    rw [AffineMap.apply_lineMap]
    change AffineMap.lineMap (σ (C 0)) (σ (C (finRotate n 0))) τ = _
    rw [h0, h1, AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]; module
  have hσ_edgeRefl : ∀ (j : Fin n) (x : E),
      σ (edgeReflection C j (σ x)) = edgeReflection C (-j) x := fun j x ↦ by
    rw [edgeReflection_def, edgeReflection_def, isometry_comp_lineReflect, hσ_inv, hσ_vert j,
      hσ_vert (finRotate n j)]
    have hrot_neg : finRotate n (-finRotate n j) = -j := Fin.ext (by
      rw [finRotate_val_eq_reg]
      by_cases h1 : j.val + 1 < n
      · have hne : finRotate n j ≠ 0 := fun h ↦ by
          have := congrArg Fin.val h
          rw [Fin.coe_finRotate_of_add_one_lt h1, Fin.val_zero] at this; omega
        simp only [Fin.val_neg, hne, ↓reduceIte, Fin.coe_finRotate_of_add_one_lt h1]
        by_cases hj0 : j = 0
        · subst hj0; simp [Nat.sub_add_cancel (by omega : 1 ≤ n)]
        · simp only [hj0, ↓reduceIte]
          have hj_pos : 0 < j.val := Nat.pos_of_ne_zero fun h ↦ hj0 (Fin.ext h)
          rw [show n - (j.val + 1) + 1 = n - j.val by omega, Nat.mod_eq_of_lt (by omega)]
      · have hjn : j.val + 1 = n := by have := j.isLt; omega
        have hj_ne : j ≠ 0 := fun h ↦ by
          have := congrArg Fin.val h; rw [Fin.val_zero] at this; omega
        have hrot : finRotate n j = 0 := Fin.ext (by
          rw [finRotate_val_eq_reg, hjn, Nat.mod_self, Fin.val_zero])
        simp only [hrot, neg_zero, Fin.val_zero, zero_add, Nat.mod_eq_of_lt (by omega : 1 < n),
          Fin.val_neg, hj_ne, ↓reduceIte]
        omega)
    rw [hrot_neg, lineReflect_comm]
  have hσ_unfold : ∀ k : ℕ, k ≤ n - 1 → ∀ x : E,
      unfoldReflect C ((finRotate n)^[n - k] 0) k
        (σ (unfoldReflect C (finRotate n 0) k (σ x))) = x := by
    intro k hk; induction k with
    | zero => intro x; simp [hσ_inv x]
    | succ k ih =>
      intro x
      have hinner := unfoldReflect_succ_apply C (finRotate n 0) k (σ x)
      rw [hinner, ← hσ_inv (unfoldReflect C (finRotate n 0) k (σ x)), hσ_edgeRefl,
        unfoldReflect_succ_left_apply]
      have hidx : -((finRotate n)^[k] (finRotate n (0 : Fin n))) =
          (finRotate n)^[n - (k + 1)] (0 : Fin n) := Fin.ext (by
        have hne : (finRotate n)^[k + 1] (0 : Fin n) ≠ 0 := fun h ↦ by
          have hv := congrArg Fin.val h
          rw [val_iterate_finRotate_reg, Fin.val_zero, zero_add,
            Nat.mod_eq_of_lt (by omega)] at hv
          omega
        rw [← Function.iterate_succ_apply (finRotate n) k 0, Fin.val_neg]
        simp only [hne, ↓reduceIte]
        rw [val_iterate_finRotate_reg, val_iterate_finRotate_reg, Fin.val_zero, zero_add,
          zero_add, Nat.mod_eq_of_lt (by omega : k + 1 < n),
          Nat.mod_eq_of_lt (by omega : n - (k + 1) < n)])
      have hnext : finRotate n ((finRotate n)^[n - (k + 1)] (0 : Fin n)) =
          (finRotate n)^[n - k] (0 : Fin n) := by
        rw [← Function.iterate_succ_apply' (finRotate n), show (n - (k + 1)).succ = n - k by omega]
      rw [hidx, edgeReflection_involutive, hnext]
      exact ih (by omega) x
  have hlen_sym : ∀ τ : ℝ, unfoldedLength C (1 - τ) = unfoldedLength C τ := fun τ ↦ by
    have hfull := hσ_unfold (n - 1) le_rfl (startPoint C τ)
    rw [show n - (n - 1) = 1 by omega, Function.iterate_one] at hfull
    rw [unfoldedLength_def, unfoldedLength_def, unfoldedEndPoint_def, unfoldedEndPoint_def,
      ← hσ_start τ]
    calc dist (σ (startPoint C τ)) (fullUnfoldReflect C (σ (startPoint C τ)))
        = dist (σ (σ (startPoint C τ))) (σ (fullUnfoldReflect C (σ (startPoint C τ)))) :=
          (σ.isometry.dist_eq _ _).symm
      _ = dist (startPoint C τ) (σ (fullUnfoldReflect C (σ (startPoint C τ)))) := by
          rw [hσ_inv]
      _ = dist (fullUnfoldReflect C (startPoint C τ))
            (fullUnfoldReflect C (σ (fullUnfoldReflect C (σ (startPoint C τ))))) :=
          ((fullUnfoldReflect C).isometry.dist_eq _ _).symm
      _ = dist (fullUnfoldReflect C (startPoint C τ)) (startPoint C τ) := by
          rw [fullUnfoldReflect_def, hfull]
      _ = dist (startPoint C τ) (fullUnfoldReflect C (startPoint C τ)) := dist_comm _ _
  have hinner0 : ⟪unfoldVec C (1 / 2 : ℝ),
      C.edgeVec 0 - (fullUnfoldReflect C).linear (C.edgeVec 0)⟫ = 0 := by
    have h1 := unfoldedLength_sq_expand C (1 / 2 : ℝ) 1
    have h2 := unfoldedLength_sq_expand C (1 / 2 : ℝ) (-1)
    have hsym := hlen_sym (-(1 / 2 : ℝ))
    rw [show (1 : ℝ) - -(1 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
      show -(1 / 2 : ℝ) = 1 / 2 + (-1 : ℝ) by norm_num] at hsym
    rw [hsym] at h1; linarith
  have hmin_half : ∀ τ : ℝ, unfoldedLength C (1 / 2 : ℝ) ≤ unfoldedLength C τ := fun τ ↦ by
    have hsq := unfoldedLength_sq_expand C (1 / 2 : ℝ) (τ - 1 / 2)
    rw [add_sub_cancel, hinner0, mul_zero, add_zero] at hsq
    have hle : unfoldedLength C (1 / 2 : ℝ) ^ 2 ≤ unfoldedLength C τ ^ 2 := by
      rw [hsq]
      nlinarith [sq_nonneg (τ - 1 / 2),
        sq_nonneg ‖C.edgeVec 0 - (fullUnfoldReflect C).linear (C.edgeVec 0)‖]
    have h0 : 0 ≤ unfoldedLength C (1 / 2 : ℝ) := by rw [unfoldedLength_def]; exact dist_nonneg
    have h1 : 0 ≤ unfoldedLength C τ := by rw [unfoldedLength_def]; exact dist_nonneg
    nlinarith
  exact (rem_alln_converse hC hn hQ_orbit fun τ _ ↦ hmin_half τ).1

/-- **Remark 5** (``), canonical `EuclideanSpace ℝ (Fin 2)` specialization. -/
theorem midpointPolygon_regular_isMinPerimeterInscribed {n : ℕ} (hn : 5 ≤ n)
    (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) :
    IsMinPerimeterInscribed EuclideanGeometry.stdPlaneOrientation (Polygon.regular n c r θ₀)
      ((Polygon.regular n c r θ₀).midpointPolygon ℝ) := by
  simpa only [Polygon.regular_def] using
    midpointPolygon_regularOfBasis_isMinPerimeterInscribed
      (b := EuclideanSpace.basisFun (Fin 2) ℝ) EuclideanGeometry.stdPlaneOrientation_def.symm
      hn c hr θ₀

/-- **Formalized counterexample for Remark 5 (``, line 307)**: the paper
writes that the midpoint polygon `Q` of a regular `n`-gon `C` is a "minimum area convex polygon
inscribed in `C`" before proving `Q ∈ F(C)` (minimum perimeter). For the unit regular pentagon
`C = Polygon.regular 5 0 1 0`, `C.midpointPolygon ℝ` is strictly not minimum-area inscribed:
the inscribed triangle `subpolygon C {0, 2, 3}` has strictly smaller area. -/
theorem midpointPolygon_regular_five_not_isMinAreaInscribed :
    ¬ IsMinAreaInscribed EuclideanGeometry.stdPlaneOrientation
      (Polygon.regular 5 0 1 0) ((Polygon.regular 5 0 1 0).midpointPolygon ℝ) := by
  set o := EuclideanGeometry.stdPlaneOrientation
  set C := Polygon.regular 5 0 1 0
  set S : Finset (Fin 5) := {0, 2, 3}
  have hC : C.IsStrictlyPosConvex o := isStrictlyPosConvex_regular (by omega) 0 zero_lt_one 0
  have hS_ins : IsInscribedIn o (subpolygon C S) C :=
    (IsStrictlyPosConvex.isInscribedIn_subpolygon_iff hC (by decide)).mpr (by decide)
  have hno : ∀ i ∉ S, finRotate 5 i ∈ S := by decide
  have hdecomp := signedArea_subpolygon_add_sum_dropped o C S hno
  have hcompl : Sᶜ = ({1, 4} : Finset (Fin 5)) := by decide
  rw [hcompl, Finset.sum_pair (by decide)] at hdecomp
  have hcorner : ∀ i : Fin 5,
      cornerTriangleArea o C i = 2 * Real.sin (Real.pi / 5) ^ 2 * Real.sin (2 * Real.pi / 5) := by
    intro i
    rw [cornerTriangleArea_def, vsub_eq_sub, vsub_eq_sub]
    have hCdef : C = regularOfBasis (EuclideanSpace.basisFun (Fin 2) ℝ) 5 0 1 0 :=
      Polygon.regular_def 5 0 1 0
    set θ := 2 * Real.pi / 5
    have hCi_area : o.areaForm (C i - C ((finRotate 5).symm i)) (C (finRotate 5 i) - C i) =
        2 * Real.sin θ - Real.sin (2 * θ) := by
      have hcoord : ∀ j : Fin 5, C j 0 = Real.cos (j.val * θ) ∧ C j 1 = Real.sin (j.val * θ) := by
        intro j; rw [hCdef, regularOfBasis_apply, vadd_eq_add, add_zero]
        have hang : 0 + 2 * Real.pi * (j.val : ℝ) / (5 : ℕ) = (j.val : ℝ) * θ := by
          dsimp only [θ]; push_cast; ring
        rw [hang]; simp
      have hp_mod : ∃ m : ℤ, (((finRotate 5).symm i).val : ℝ) * θ =
          ((i.val : ℝ) * θ - θ) + m * (2 * Real.pi) := by
        by_cases hi0 : i.val = 0
        · have hi_eq : i = 0 := Fin.ext hi0
          have hsym : (finRotate 5).symm (0 : Fin 5) = 4 := by decide
          refine ⟨1, ?_⟩
          rw [hi_eq, hsym]; dsimp only [θ]; norm_num; ring
        · have hs_eq : ((finRotate 5).symm i).val = i.val - 1 := by
            have h := congrArg Fin.val ((finRotate 5).apply_symm_apply i)
            rw [finRotate_val_eq_reg] at h
            have hlt := ((finRotate 5).symm i).isLt
            by_cases h1 : ((finRotate 5).symm i).val + 1 < 5
            · rw [Nat.mod_eq_of_lt h1] at h; omega
            · rw [show ((finRotate 5).symm i).val + 1 = 5 by omega, Nat.mod_self] at h; omega
          refine ⟨0, ?_⟩
          rw [hs_eq, show ((i.val - 1 : ℕ) : ℝ) = (i.val : ℝ) - 1 by
            rw [Nat.cast_sub (by omega), Nat.cast_one]]
          ring
      have hn_mod : ∃ m : ℤ, ((finRotate 5 i).val : ℝ) * θ =
          ((i.val : ℝ) * θ + θ) + m * (2 * Real.pi) := by
        by_cases hi4 : i.val + 1 < 5
        · refine ⟨0, ?_⟩
          rw [Fin.coe_finRotate_of_add_one_lt hi4, Nat.cast_add, Nat.cast_one]; ring
        · have hi_eq : i = 4 := Fin.ext (by have := i.isLt; omega)
          have hrot : finRotate 5 (4 : Fin 5) = 0 := by decide
          refine ⟨-1, ?_⟩
          rw [hi_eq, hrot]; dsimp only [θ]; norm_num; ring
      obtain ⟨mp, hmp⟩ := hp_mod
      obtain ⟨mn, hmn⟩ := hn_mod
      have hp : C ((finRotate 5).symm i) 0 = Real.cos ((i.val : ℝ) * θ - θ) ∧
          C ((finRotate 5).symm i) 1 = Real.sin ((i.val : ℝ) * θ - θ) := by
        obtain ⟨h0, h1⟩ := hcoord ((finRotate 5).symm i)
        rw [h0, h1, hmp, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
        exact ⟨rfl, rfl⟩
      have hn' : C (finRotate 5 i) 0 = Real.cos ((i.val : ℝ) * θ + θ) ∧
          C (finRotate 5 i) 1 = Real.sin ((i.val : ℝ) * θ + θ) := by
        obtain ⟨h0, h1⟩ := hcoord (finRotate 5 i)
        rw [h0, h1, hmn, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
        exact ⟨rfl, rfl⟩
      rw [EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
      simp only [PiLp.sub_apply, (hcoord i).1, (hcoord i).2, hp.1, hp.2, hn'.1, hn'.2]
      rw [Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add, Real.sin_two_mul]
      calc _ = (Real.sin ((i.val : ℝ) * θ) ^ 2 + Real.cos ((i.val : ℝ) * θ) ^ 2) *
              (2 * Real.sin θ - 2 * Real.sin θ * Real.cos θ) := by ring
        _ = 2 * Real.sin θ - 2 * Real.sin θ * Real.cos θ := by
            rw [Real.sin_sq_add_cos_sq, one_mul]
    rw [hCi_area, Real.sin_two_mul,
      show θ = 2 * (Real.pi / 5) by dsimp only [θ]; ring,
      Real.cos_two_mul']
    calc _ = Real.sin (2 * (Real.pi / 5)) *
            (1 - (Real.cos (Real.pi / 5) ^ 2 - Real.sin (Real.pi / 5) ^ 2)) := by ring
      _ = Real.sin (2 * (Real.pi / 5)) * (2 * Real.sin (Real.pi / 5) ^ 2) := by
          congr 1; linarith [Real.sin_sq_add_cos_sq (Real.pi / 5)]
      _ = 2 * Real.sin (Real.pi / 5) ^ 2 * Real.sin (2 * (Real.pi / 5)) := by ring
  have hmid_area : (C.midpointPolygon ℝ).signedArea o =
      (5 / 2 : ℝ) * Real.cos (Real.pi / 5) ^ 2 * Real.sin (2 * Real.pi / 5) := by
    have hmid_eq : C.midpointPolygon ℝ =
        Polygon.regular 5 0 (1 * Real.cos (Real.pi / 5)) (0 + Real.pi / 5) := by
      dsimp only [C]; rw [Polygon.regular_def, Polygon.regular_def]
      simpa only [Nat.cast_ofNat] using
        midpointPolygon_regularOfBasis (EuclideanSpace.basisFun (Fin 2) ℝ) (n := 5)
          (by omega) 0 1 0
    rw [hmid_eq, signedArea_regular]; norm_num
  have hC_area : C.signedArea o = (5 / 2 : ℝ) * Real.sin (2 * Real.pi / 5) := by
    rw [signedArea_regular]; norm_num
  have hS_area : (subpolygon C S).signedArea o =
      (5 / 2 - 4 * Real.sin (Real.pi / 5) ^ 2) * Real.sin (2 * Real.pi / 5) := by
    rw [hcorner 1, hcorner 4, hC_area] at hdecomp; linarith
  have hmid_area' : (C.midpointPolygon ℝ).signedArea o =
      (5 / 2 - 5 / 2 * Real.sin (Real.pi / 5) ^ 2) * Real.sin (2 * Real.pi / 5) := by
    rw [hmid_area, show Real.cos (Real.pi / 5) ^ 2 = 1 - Real.sin (Real.pi / 5) ^ 2 by
      linarith [Real.sin_sq_add_cos_sq (Real.pi / 5)]]
    ring
  have hsin1_pos : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hsin2_pos : 0 < Real.sin (2 * Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hlt : (subpolygon C S).signedArea o < (C.midpointPolygon ℝ).signedArea o := by
    rw [hS_area, hmid_area']
    nlinarith [sq_pos_of_pos hsin1_pos, hsin2_pos]
  intro hmin
  linarith [(isMinAreaInscribed_iff_forall_le.mp hmin).2 S.card (subpolygon C S) hS_ins]

end RegularPolygons

end Papers.arxiv_2101_03061
