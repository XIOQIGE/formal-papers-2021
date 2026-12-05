module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi Hu, Runhong Zong, "$U(1)$-Gauge
   Theories on $G_2$-Manifolds", arXiv:2102.05578 (v1), https://arxiv.org/abs/2102.05578.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_05578.Defs
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.LinearAlgebra.Orientation.Basic

/-!
# $G_2$ Transitivity on $S^6$, Covector Frame Alignment, and Bonan's Ricci-Flatness Theorem

Provides two geometric pillars used throughout the formalization of Hu–Zong
(`arXiv:2102.05578v1`):

1. **Transitivity of $G_2$ on the unit sphere $S^6 \subset \mathbb{R}^7$**
   (`g2_acts_transitively_on_sphere`) and its manifold corollary
   (`exists_g2Frame_covector_eq_smul_e0`), which aligns any covector `α ∈ T_x^* M` along the
   first axis `e⁰` of an oriented $G_2$-frame at `x` (used in `main.tex` Theorem `\ref{th}` and
   Theorem `\ref{thh}`). Constructed explicitly via six elementary 4-coordinate block-planar
   $G_2$ rotations.
2. **Bonan's Ricci-flatness theorem** (`ricciTensor_eq_zero_of_isParallelG2`,
   `scalarCurvature_eq_zero_of_isParallelG2`): every oriented Riemannian $7$-manifold equipped
   with a parallel $G_2$ $3$-form (`∇φ = 0`) is Ricci-flat and scalar-flat.

## Main declarations

- `g2_acts_transitively_on_sphere`
- `exists_g2Frame_covector_eq_smul_e0`
- `curvatureTensor_derivation_of_isParallelG2`
- `ricciTensor_eq_zero_of_isParallelG2`
- `scalarCurvature_eq_zero_of_isParallelG2`
-/

public section

noncomputable section

namespace Papers.arxiv_2102_05578

open Bundle FiberBundle Module TauCeti SpecialHolonomy Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

local notation "V₇" => EuclideanSpace ℝ (Fin 7)

/-! ### Elementary coordinate & basis helpers -/

private lemma stdBasis7_ofLp (m n : Fin 7) :
    (stdBasis7 m).ofLp n = if n = m then 1 else 0 := by
  rw [stdBasis7_def]
  simp [EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]

private lemma inner_stdBasis7_left (m : Fin 7) (v : V₇) :
    inner ℝ (stdBasis7 m) v = v.ofLp m := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, stdBasis7_ofLp, Finset.sum_ite_eq']

private lemma stdBasisForm_three_apply (a b c : Fin 7) (u : Fin 3 → V₇) :
    stdBasisForm ![a, b, c] u =
      (u 0).ofLp a * ((u 1).ofLp b * (u 2).ofLp c - (u 1).ofLp c * (u 2).ofLp b) -
      (u 0).ofLp b * ((u 1).ofLp a * (u 2).ofLp c - (u 1).ofLp c * (u 2).ofLp a) +
      (u 0).ofLp c * ((u 1).ofLp a * (u 2).ofLp b - (u 1).ofLp b * (u 2).ofLp a) := by
  rw [stdBasisForm_def, alternatingFormEquiv_ιMulti_apply, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, inner_stdBasis7_left]
  ring

private lemma paperStdG2Form_apply (u : Fin 3 → V₇) :
    paperStdG2Form u =
      ((u 0).ofLp 0 * ((u 1).ofLp 1 * (u 2).ofLp 2 - (u 1).ofLp 2 * (u 2).ofLp 1) -
       (u 0).ofLp 1 * ((u 1).ofLp 0 * (u 2).ofLp 2 - (u 1).ofLp 2 * (u 2).ofLp 0) +
       (u 0).ofLp 2 * ((u 1).ofLp 0 * (u 2).ofLp 1 - (u 1).ofLp 1 * (u 2).ofLp 0)) +
      ((u 0).ofLp 0 * ((u 1).ofLp 3 * (u 2).ofLp 4 - (u 1).ofLp 4 * (u 2).ofLp 3) -
       (u 0).ofLp 3 * ((u 1).ofLp 0 * (u 2).ofLp 4 - (u 1).ofLp 4 * (u 2).ofLp 0) +
       (u 0).ofLp 4 * ((u 1).ofLp 0 * (u 2).ofLp 3 - (u 1).ofLp 3 * (u 2).ofLp 0)) +
      ((u 0).ofLp 1 * ((u 1).ofLp 3 * (u 2).ofLp 5 - (u 1).ofLp 5 * (u 2).ofLp 3) -
       (u 0).ofLp 3 * ((u 1).ofLp 1 * (u 2).ofLp 5 - (u 1).ofLp 5 * (u 2).ofLp 1) +
       (u 0).ofLp 5 * ((u 1).ofLp 1 * (u 2).ofLp 3 - (u 1).ofLp 3 * (u 2).ofLp 1)) +
      ((u 0).ofLp 2 * ((u 1).ofLp 3 * (u 2).ofLp 6 - (u 1).ofLp 6 * (u 2).ofLp 3) -
       (u 0).ofLp 3 * ((u 1).ofLp 2 * (u 2).ofLp 6 - (u 1).ofLp 6 * (u 2).ofLp 2) +
       (u 0).ofLp 6 * ((u 1).ofLp 2 * (u 2).ofLp 3 - (u 1).ofLp 3 * (u 2).ofLp 2)) -
      ((u 0).ofLp 0 * ((u 1).ofLp 5 * (u 2).ofLp 6 - (u 1).ofLp 6 * (u 2).ofLp 5) -
       (u 0).ofLp 5 * ((u 1).ofLp 0 * (u 2).ofLp 6 - (u 1).ofLp 6 * (u 2).ofLp 0) +
       (u 0).ofLp 6 * ((u 1).ofLp 0 * (u 2).ofLp 5 - (u 1).ofLp 5 * (u 2).ofLp 0)) +
      ((u 0).ofLp 1 * ((u 1).ofLp 4 * (u 2).ofLp 6 - (u 1).ofLp 6 * (u 2).ofLp 4) -
       (u 0).ofLp 4 * ((u 1).ofLp 1 * (u 2).ofLp 6 - (u 1).ofLp 6 * (u 2).ofLp 1) +
       (u 0).ofLp 6 * ((u 1).ofLp 1 * (u 2).ofLp 4 - (u 1).ofLp 4 * (u 2).ofLp 1)) -
      ((u 0).ofLp 2 * ((u 1).ofLp 4 * (u 2).ofLp 5 - (u 1).ofLp 5 * (u 2).ofLp 4) -
       (u 0).ofLp 4 * ((u 1).ofLp 2 * (u 2).ofLp 5 - (u 1).ofLp 5 * (u 2).ofLp 2) +
       (u 0).ofLp 5 * ((u 1).ofLp 2 * (u 2).ofLp 4 - (u 1).ofLp 4 * (u 2).ofLp 2)) := by
  rw [paperStdG2Form_eq]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    stdBasisForm_three_apply]

/-! ### Elementary 2-coordinate and 4-coordinate $G_2$ rotations -/

section G2Transitivity

/-- Planar rotation on coordinates `(a, b)` of `V₇` by `(c, s)` with `c^2 + s^2 = 1`:
`(x_a, x_b) ↦ (c x_a + s x_b, -s x_a + c x_b)`, fixing all other coordinates. -/
private def rot2Map (a b : Fin 7) (c s : ℝ) : V₇ →ₗ[ℝ] V₇ where
  toFun x := WithLp.toLp 2 fun k ↦
    if k = a then c * x.ofLp a + s * x.ofLp b
    else if k = b then -s * x.ofLp a + c * x.ofLp b
    else x.ofLp k
  map_add' x y := by
    ext k; simp only [WithLp.ofLp_add, Pi.add_apply]
    split_ifs <;> ring
  map_smul' r x := by
    ext k; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

private def rot2Iso (a b : Fin 7) (hab : a ≠ b) (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    V₇ ≃ₗᵢ[ℝ] V₇ where
  toLinearEquiv := LinearEquiv.ofLinearMap (rot2Map a b c s) (rot2Map a b c (-s))
    (by
      ext x k
      simp only [LinearMap.comp_apply, LinearMap.id_apply, rot2Map, LinearMap.coe_mk,
        AddHom.coe_mk]
      by_cases hka : k = a
      · subst hka; simp only [↓reduceIte, hab.symm]
        linear_combination x.ofLp k * hcs
      · by_cases hkb : k = b
        · subst hkb; simp only [hka, ↓reduceIte]
          linear_combination x.ofLp k * hcs
        · simp only [hka, hkb, ↓reduceIte])
    (by
      ext x k
      simp only [LinearMap.comp_apply, LinearMap.id_apply, rot2Map, LinearMap.coe_mk,
        AddHom.coe_mk]
      by_cases hka : k = a
      · subst hka; simp only [↓reduceIte, hab.symm]
        linear_combination x.ofLp k * hcs
      · by_cases hkb : k = b
        · subst hkb; simp only [hka, ↓reduceIte]
          linear_combination x.ofLp k * hcs
        · simp only [hka, hkb, ↓reduceIte])
  norm_map' x := by
    change ‖rot2Map a b c s x‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    have hsplit (f : Fin 7 → ℝ) :
        ∑ k : Fin 7, f k = f a + f b + ∑ k ∈ (Finset.univ.erase a).erase b, f k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      have hba : b ∈ Finset.univ.erase a := Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩
      rw [← Finset.add_sum_erase _ _ hba]; ring
    rw [hsplit, hsplit]
    have hrest :
        ∑ k ∈ (Finset.univ.erase a).erase b, ((rot2Map a b c s x).ofLp k) ^ 2 =
          ∑ k ∈ (Finset.univ.erase a).erase b, (x.ofLp k) ^ 2 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkb : k ≠ b := (Finset.mem_erase.1 hk).1
      have hka : k ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
      simp only [rot2Map, LinearMap.coe_mk, AddHom.coe_mk, hka, hkb, ↓reduceIte]
    rw [hrest]
    simp only [rot2Map, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, hab.symm]
    linear_combination ((x.ofLp a) ^ 2 + (x.ofLp b) ^ 2) * hcs

private lemma rot2Iso_apply_ofLp (a b : Fin 7) (hab : a ≠ b) (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (x : V₇) (k : Fin 7) :
    (rot2Iso a b hab c s hcs x).ofLp k =
      if k = a then c * x.ofLp a + s * x.ofLp b
      else if k = b then -s * x.ofLp a + c * x.ofLp b
      else x.ofLp k :=
  rfl

private lemma rot2Iso_stdBasis7 (a b : Fin 7) (hab : a ≠ b) (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (j : Fin 7) :
    rot2Iso a b hab c s hcs (stdBasis7 j) =
      if j = a then c • stdBasis7 a + (-s) • stdBasis7 b
      else if j = b then s • stdBasis7 a + c • stdBasis7 b
      else stdBasis7 j := by
  ext k
  rw [rot2Iso_apply_ofLp]
  by_cases hja : j = a
  · subst hja
    simp only [↓reduceIte, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, stdBasis7_ofLp]
    by_cases hka : k = j
    · subst hka; simp [hab, hab.symm]
    · by_cases hkb : k = b
      · subst hkb; simp [hka]
      · simp [hka, hkb]
  · by_cases hjb : j = b
    · subst hjb
      simp only [hja, ↓reduceIte, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, stdBasis7_ofLp]
      by_cases hka : k = a
      · subst hka; simp [hab]
      · by_cases hkb : k = j
        · subst hkb; simp [hka, hab]
        · simp [hka, hkb]
    · simp only [hja, hjb, ↓reduceIte, stdBasis7_ofLp]
      by_cases hka : k = a
      · subst hka; simp [Ne.symm hja, Ne.symm hjb]
      · by_cases hkb : k = b
        · subst hkb; simp [hka, Ne.symm hja, Ne.symm hjb]
        · simp [hka, hkb]

private lemma rot2Iso_map_orientation (a b : Fin 7) (hab : a ≠ b) (c s : ℝ)
    (hcs : c ^ 2 + s ^ 2 = 1) :
    _root_.Orientation.map (Fin 7) (rot2Iso a b hab c s hcs).toLinearEquiv stdOrientation7 =
      stdOrientation7 := by
  let e := rot2Iso a b hab c s hcs
  have hvol1 : stdOrientation7.volumeForm (stdBasis7.map e).toBasis = 1 := by
    have hfun : (⇑(stdBasis7.map e).toBasis : Fin 7 → V₇) =
        Function.update (Function.update (⇑stdBasis7) a (c • stdBasis7 a + (-s) • stdBasis7 b))
          b (s • stdBasis7 a + c • stdBasis7 b) := by
      funext j
      change e (stdBasis7 j) = _
      rw [rot2Iso_stdBasis7]
      by_cases hjb : j = b
      · subst hjb; simp [hab.symm]
      · by_cases hja : j = a
        · subst hja; simp [hjb]
        · simp [hja, hjb]
    rw [hfun]
    let ω₀ := stdOrientation7.volumeForm
    have hstd : ω₀ (⇑stdBasis7) = 1 := by
      have h := stdOrientation7.volumeFormL_apply_orthonormal stdBasis7 stdOrientation7_def.symm
      simpa only [_root_.Orientation.volumeFormL_apply] using h
    have hupd_b :
        ω₀ (Function.update (Function.update (⇑stdBasis7) a
              (c • stdBasis7 a + (-s) • stdBasis7 b)) b (s • stdBasis7 a + c • stdBasis7 b)) =
          s * ω₀ (Function.update (Function.update (⇑stdBasis7) a
                (c • stdBasis7 a + (-s) • stdBasis7 b)) b (stdBasis7 a)) +
          c * ω₀ (Function.update (Function.update (⇑stdBasis7) a
                (c • stdBasis7 a + (-s) • stdBasis7 b)) b (stdBasis7 b)) := by
      rw [ω₀.map_update_add, ω₀.map_update_smul, ω₀.map_update_smul]; simp [smul_eq_mul]
    rw [hupd_b]
    have hcomm (u v : V₇) :
        Function.update (Function.update (⇑stdBasis7) a u) b v =
          Function.update (Function.update (⇑stdBasis7) b v) a u :=
      Function.update_comm hab u v (⇑stdBasis7)
    rw [hcomm _ (stdBasis7 a), hcomm _ (stdBasis7 b)]
    rw [ω₀.map_update_add, ω₀.map_update_smul, ω₀.map_update_smul,
      ω₀.map_update_add, ω₀.map_update_smul, ω₀.map_update_smul]
    have hz1 : ω₀ (Function.update (Function.update (⇑stdBasis7) b (stdBasis7 a)) a (stdBasis7 a)) =
        0 := ω₀.map_eq_zero_of_eq _ (by simp [hab.symm]) hab
    have hz2 : ω₀ (Function.update (Function.update (⇑stdBasis7) b (stdBasis7 b)) a (stdBasis7 b)) =
        0 := ω₀.map_eq_zero_of_eq _ (by simp [hab.symm]) hab
    have h1 : ω₀ (Function.update (Function.update (⇑stdBasis7) b (stdBasis7 b)) a (stdBasis7 a)) =
        1 := by
      have heq : Function.update (Function.update (⇑stdBasis7) b (stdBasis7 b)) a (stdBasis7 a) =
          ⇑stdBasis7 := by
        funext j; by_cases hja : j = a <;> by_cases hjb : j = b <;> simp [hja, hjb]
      rw [heq, hstd]
    have h2 : ω₀ (Function.update (Function.update (⇑stdBasis7) b (stdBasis7 a)) a (stdBasis7 b)) =
        -1 := by
      have heq : Function.update (Function.update (⇑stdBasis7) b (stdBasis7 a)) a (stdBasis7 b) =
          ⇑stdBasis7 ∘ Equiv.swap a b := by
        funext j
        by_cases hja : j = a
        · subst hja; simp
        · by_cases hjb : j = b
          · subst hjb; simp [hja]
          · simp [hja, hjb, Equiv.swap_apply_of_ne_of_ne]
      rw [heq, ω₀.map_swap (⇑stdBasis7) hab, hstd]
    rw [hz1, hz2, h1, h2]
    simp only [smul_eq_mul]
    linear_combination hcs
  have hor : (stdBasis7.map e).toBasis.orientation =
      _root_.Orientation.map (Fin 7) e.toLinearEquiv stdOrientation7 := by
    change (stdBasis7.toBasis.map e.toLinearEquiv).orientation = _
    rw [Module.Basis.orientation_map, stdOrientation7_def]
  rw [← hor]
  exact _root_.Orientation.volumeForm_apply_pos_iff.1 (by rw [hvol1]; norm_num)

/-- Four-coordinate paired planar rotation `(a, b)` by `(c, s)` and `(d, e)` by `(c, sgn * s)`. -/
private def rotPair4 (a b d e : Fin 7) (hab : a ≠ b) (hde : d ≠ e) (c s : ℝ)
    (hcs : c ^ 2 + s ^ 2 = 1) (sgn : ℝ) (hsgn : sgn ^ 2 = 1) : V₇ ≃ₗᵢ[ℝ] V₇ :=
  (rot2Iso d e hde c (sgn * s) (by nlinarith [hcs, hsgn])).trans (rot2Iso a b hab c s hcs)

private lemma rotPair4_map_orientation (a b d e : Fin 7) (hab : a ≠ b) (hde : d ≠ e) (c s : ℝ)
    (hcs : c ^ 2 + s ^ 2 = 1) (sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
    _root_.Orientation.map (Fin 7)
        (rotPair4 a b d e hab hde c s hcs sgn hsgn).toLinearEquiv stdOrientation7 =
      stdOrientation7 := by
  have hcomp :
      (rotPair4 a b d e hab hde c s hcs sgn hsgn).toLinearEquiv =
        (rot2Iso d e hde c (sgn * s) (by nlinarith [hcs, hsgn])).toLinearEquiv.trans
          (rot2Iso a b hab c s hcs).toLinearEquiv := rfl
  rw [hcomp, _root_.Orientation.map_trans,
    rot2Iso_map_orientation d e hde c (sgn * s) (by nlinarith [hcs, hsgn]),
    rot2Iso_map_orientation a b hab c s hcs]

private lemma paperStdG2Form_comp_rotPair4_aux (g : V₇ ≃ₗᵢ[ℝ] V₇)
    (h : ∀ u : Fin 3 → V₇, paperStdG2Form (fun i ↦ g (u i)) = paperStdG2Form u) :
    paperStdG2Form.compContinuousLinearMap g.toLinearIsometry.toContinuousLinearMap =
      paperStdG2Form := by
  ext u
  exact h u

private lemma rotPair4_34_56_preserves (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    paperStdG2Form.compContinuousLinearMap
      (rotPair4 3 4 5 6 (by decide) (by decide) c s hcs 1
        (by norm_num)).toLinearIsometry.toContinuousLinearMap =
      paperStdG2Form := by
  apply paperStdG2Form_comp_rotPair4_aux; intro u
  simp only [paperStdG2Form_apply, rotPair4, LinearIsometryEquiv.trans_apply, rot2Iso_apply_ofLp,
    Fin.isValue, ↓reduceIte, show (0 : Fin 7) ≠ 3 by decide, show (0 : Fin 7) ≠ 4 by decide,
    show (0 : Fin 7) ≠ 5 by decide, show (0 : Fin 7) ≠ 6 by decide,
    show (1 : Fin 7) ≠ 3 by decide, show (1 : Fin 7) ≠ 4 by decide,
    show (1 : Fin 7) ≠ 5 by decide, show (1 : Fin 7) ≠ 6 by decide,
    show (2 : Fin 7) ≠ 3 by decide, show (2 : Fin 7) ≠ 4 by decide,
    show (2 : Fin 7) ≠ 5 by decide, show (2 : Fin 7) ≠ 6 by decide,
    show (3 : Fin 7) ≠ 5 by decide, show (3 : Fin 7) ≠ 6 by decide,
    show (4 : Fin 7) ≠ 3 by decide, show (4 : Fin 7) ≠ 5 by decide, show (4 : Fin 7) ≠ 6 by decide,
    show (5 : Fin 7) ≠ 3 by decide, show (5 : Fin 7) ≠ 4 by decide,
    show (6 : Fin 7) ≠ 3 by decide, show (6 : Fin 7) ≠ 4 by decide, show (6 : Fin 7) ≠ 5 by decide]
  have hc2 : c ^ 2 = 1 - s ^ 2 := by linarith
  ring_nf; rw [hc2]; ring

private lemma rotPair4_12_34_preserves (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    paperStdG2Form.compContinuousLinearMap
      (rotPair4 1 2 3 4 (by decide) (by decide) c s hcs (-1)
        (by norm_num)).toLinearIsometry.toContinuousLinearMap =
      paperStdG2Form := by
  apply paperStdG2Form_comp_rotPair4_aux; intro u
  simp only [paperStdG2Form_apply, rotPair4, LinearIsometryEquiv.trans_apply, rot2Iso_apply_ofLp,
    Fin.isValue, ↓reduceIte, show (0 : Fin 7) ≠ 1 by decide, show (0 : Fin 7) ≠ 2 by decide,
    show (0 : Fin 7) ≠ 3 by decide, show (0 : Fin 7) ≠ 4 by decide,
    show (1 : Fin 7) ≠ 3 by decide, show (1 : Fin 7) ≠ 4 by decide,
    show (2 : Fin 7) ≠ 1 by decide, show (2 : Fin 7) ≠ 3 by decide, show (2 : Fin 7) ≠ 4 by decide,
    show (3 : Fin 7) ≠ 1 by decide, show (3 : Fin 7) ≠ 2 by decide,
    show (4 : Fin 7) ≠ 1 by decide, show (4 : Fin 7) ≠ 2 by decide, show (4 : Fin 7) ≠ 3 by decide,
    show (5 : Fin 7) ≠ 1 by decide, show (5 : Fin 7) ≠ 2 by decide,
    show (5 : Fin 7) ≠ 3 by decide, show (5 : Fin 7) ≠ 4 by decide,
    show (6 : Fin 7) ≠ 1 by decide, show (6 : Fin 7) ≠ 2 by decide,
    show (6 : Fin 7) ≠ 3 by decide, show (6 : Fin 7) ≠ 4 by decide]
  have hc2 : c ^ 2 = 1 - s ^ 2 := by linarith
  ring_nf; rw [hc2]; ring

private lemma rotPair4_35_46_preserves (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    paperStdG2Form.compContinuousLinearMap
      (rotPair4 3 5 4 6 (by decide) (by decide) c s hcs (-1)
        (by norm_num)).toLinearIsometry.toContinuousLinearMap =
      paperStdG2Form := by
  apply paperStdG2Form_comp_rotPair4_aux; intro u
  simp only [paperStdG2Form_apply, rotPair4, LinearIsometryEquiv.trans_apply, rot2Iso_apply_ofLp,
    Fin.isValue, ↓reduceIte, show (0 : Fin 7) ≠ 3 by decide, show (0 : Fin 7) ≠ 4 by decide,
    show (0 : Fin 7) ≠ 5 by decide, show (0 : Fin 7) ≠ 6 by decide,
    show (1 : Fin 7) ≠ 3 by decide, show (1 : Fin 7) ≠ 4 by decide,
    show (1 : Fin 7) ≠ 5 by decide, show (1 : Fin 7) ≠ 6 by decide,
    show (2 : Fin 7) ≠ 3 by decide, show (2 : Fin 7) ≠ 4 by decide,
    show (2 : Fin 7) ≠ 5 by decide, show (2 : Fin 7) ≠ 6 by decide,
    show (3 : Fin 7) ≠ 4 by decide, show (3 : Fin 7) ≠ 6 by decide,
    show (4 : Fin 7) ≠ 3 by decide, show (4 : Fin 7) ≠ 5 by decide,
    show (5 : Fin 7) ≠ 3 by decide, show (5 : Fin 7) ≠ 4 by decide, show (5 : Fin 7) ≠ 6 by decide,
    show (6 : Fin 7) ≠ 3 by decide, show (6 : Fin 7) ≠ 4 by decide, show (6 : Fin 7) ≠ 5 by decide]
  have hc2 : c ^ 2 = 1 - s ^ 2 := by linarith
  ring_nf; rw [hc2]; ring

private lemma rotPair4_12_56_preserves (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    paperStdG2Form.compContinuousLinearMap
      (rotPair4 1 2 5 6 (by decide) (by decide) c s hcs 1
        (by norm_num)).toLinearIsometry.toContinuousLinearMap =
      paperStdG2Form := by
  apply paperStdG2Form_comp_rotPair4_aux; intro u
  simp only [paperStdG2Form_apply, rotPair4, LinearIsometryEquiv.trans_apply, rot2Iso_apply_ofLp,
    Fin.isValue, ↓reduceIte, show (0 : Fin 7) ≠ 1 by decide, show (0 : Fin 7) ≠ 2 by decide,
    show (0 : Fin 7) ≠ 5 by decide, show (0 : Fin 7) ≠ 6 by decide,
    show (1 : Fin 7) ≠ 5 by decide, show (1 : Fin 7) ≠ 6 by decide,
    show (2 : Fin 7) ≠ 1 by decide, show (2 : Fin 7) ≠ 5 by decide, show (2 : Fin 7) ≠ 6 by decide,
    show (3 : Fin 7) ≠ 1 by decide, show (3 : Fin 7) ≠ 2 by decide,
    show (3 : Fin 7) ≠ 5 by decide, show (3 : Fin 7) ≠ 6 by decide,
    show (4 : Fin 7) ≠ 1 by decide, show (4 : Fin 7) ≠ 2 by decide,
    show (4 : Fin 7) ≠ 5 by decide, show (4 : Fin 7) ≠ 6 by decide,
    show (5 : Fin 7) ≠ 1 by decide, show (5 : Fin 7) ≠ 2 by decide,
    show (6 : Fin 7) ≠ 1 by decide, show (6 : Fin 7) ≠ 2 by decide, show (6 : Fin 7) ≠ 5 by decide]
  have hc2 : c ^ 2 = 1 - s ^ 2 := by linarith
  ring_nf; rw [hc2]; ring

private lemma rotPair4_13_24_preserves (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    paperStdG2Form.compContinuousLinearMap
      (rotPair4 1 3 2 4 (by decide) (by decide) c s hcs 1
        (by norm_num)).toLinearIsometry.toContinuousLinearMap =
      paperStdG2Form := by
  apply paperStdG2Form_comp_rotPair4_aux; intro u
  simp only [paperStdG2Form_apply, rotPair4, LinearIsometryEquiv.trans_apply, rot2Iso_apply_ofLp,
    Fin.isValue, ↓reduceIte, show (0 : Fin 7) ≠ 1 by decide, show (0 : Fin 7) ≠ 2 by decide,
    show (0 : Fin 7) ≠ 3 by decide, show (0 : Fin 7) ≠ 4 by decide,
    show (1 : Fin 7) ≠ 2 by decide, show (1 : Fin 7) ≠ 4 by decide,
    show (2 : Fin 7) ≠ 1 by decide, show (2 : Fin 7) ≠ 3 by decide,
    show (3 : Fin 7) ≠ 1 by decide, show (3 : Fin 7) ≠ 2 by decide, show (3 : Fin 7) ≠ 4 by decide,
    show (4 : Fin 7) ≠ 1 by decide, show (4 : Fin 7) ≠ 2 by decide, show (4 : Fin 7) ≠ 3 by decide,
    show (5 : Fin 7) ≠ 1 by decide, show (5 : Fin 7) ≠ 2 by decide,
    show (5 : Fin 7) ≠ 3 by decide, show (5 : Fin 7) ≠ 4 by decide,
    show (6 : Fin 7) ≠ 1 by decide, show (6 : Fin 7) ≠ 2 by decide,
    show (6 : Fin 7) ≠ 3 by decide, show (6 : Fin 7) ≠ 4 by decide]
  have hc2 : c ^ 2 = 1 - s ^ 2 := by linarith
  ring_nf; rw [hc2]; ring

private lemma rotPair4_01_36_preserves (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    paperStdG2Form.compContinuousLinearMap
      (rotPair4 0 1 3 6 (by decide) (by decide) c s hcs (-1)
        (by norm_num)).toLinearIsometry.toContinuousLinearMap =
      paperStdG2Form := by
  apply paperStdG2Form_comp_rotPair4_aux; intro u
  simp only [paperStdG2Form_apply, rotPair4, LinearIsometryEquiv.trans_apply, rot2Iso_apply_ofLp,
    Fin.isValue, ↓reduceIte, show (0 : Fin 7) ≠ 3 by decide,
    show (0 : Fin 7) ≠ 6 by decide, show (1 : Fin 7) ≠ 0 by decide, show (1 : Fin 7) ≠ 3 by decide,
    show (1 : Fin 7) ≠ 6 by decide, show (2 : Fin 7) ≠ 0 by decide, show (2 : Fin 7) ≠ 1 by decide,
    show (2 : Fin 7) ≠ 3 by decide, show (2 : Fin 7) ≠ 6 by decide,
    show (3 : Fin 7) ≠ 0 by decide, show (3 : Fin 7) ≠ 1 by decide,
    show (4 : Fin 7) ≠ 0 by decide, show (4 : Fin 7) ≠ 1 by decide,
    show (4 : Fin 7) ≠ 3 by decide, show (4 : Fin 7) ≠ 6 by decide,
    show (5 : Fin 7) ≠ 0 by decide, show (5 : Fin 7) ≠ 1 by decide,
    show (5 : Fin 7) ≠ 3 by decide, show (5 : Fin 7) ≠ 6 by decide,
    show (6 : Fin 7) ≠ 0 by decide, show (6 : Fin 7) ≠ 1 by decide, show (6 : Fin 7) ≠ 3 by decide]
  have hc2 : c ^ 2 = 1 - s ^ 2 := by linarith
  ring_nf; rw [hc2]; ring

private lemma exists_unit_rot (x y : ℝ) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ -s * x + c * y = 0 ∧ 0 ≤ c * x + s * y := by
  by_cases hxy : x = 0 ∧ y = 0
  · exact ⟨1, 0, by norm_num, by simp [hxy.1, hxy.2], by simp [hxy.1, hxy.2]⟩
  · have hpos : 0 < x ^ 2 + y ^ 2 := by
      rcases not_and_or.1 hxy with hx | hy <;> positivity
    let r := Real.sqrt (x ^ 2 + y ^ 2)
    have hr : 0 < r := Real.sqrt_pos.2 hpos
    refine ⟨x / r, y / r, ?_, ?_, ?_⟩
    · have hr2 : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hpos.le
      field_simp [hr.ne']
      linarith
    · field_simp [hr.ne']
      ring
    · have : x / r * x + y / r * y = (x ^ 2 + y ^ 2) / r := by field_simp [hr.ne']
      rw [this]
      exact div_nonneg hpos.le hr.le

private def IsG2Aut (g : V₇ ≃ₗᵢ[ℝ] V₇) : Prop :=
  _root_.Orientation.map (Fin 7) g.toLinearEquiv stdOrientation7 = stdOrientation7 ∧
  paperStdG2Form.compContinuousLinearMap g.toLinearIsometry.toContinuousLinearMap = paperStdG2Form

private lemma IsG2Aut.trans {g₁ g₂ : V₇ ≃ₗᵢ[ℝ] V₇} (h₁ : IsG2Aut g₁) (h₂ : IsG2Aut g₂) :
    IsG2Aut (g₁.trans g₂) := by
  refine ⟨?_, ?_⟩
  · change _root_.Orientation.map (Fin 7) (g₁.toLinearEquiv.trans g₂.toLinearEquiv)
      stdOrientation7 = stdOrientation7
    rw [_root_.Orientation.map_trans, h₁.1, h₂.1]
  · ext u
    have h2 := congrArg (fun α : V₇ [⋀^Fin 3]→L[ℝ] ℝ ↦ α (fun i ↦ g₁ (u i))) h₂.2
    have h1 := congrArg (fun α : V₇ [⋀^Fin 3]→L[ℝ] ℝ ↦ α u) h₁.2
    have hlhs : (paperStdG2Form.compContinuousLinearMap
        (g₁.trans g₂).toLinearIsometry.toContinuousLinearMap) u =
        (paperStdG2Form.compContinuousLinearMap g₂.toLinearIsometry.toContinuousLinearMap)
          (fun i ↦ g₁ (u i)) := rfl
    rw [hlhs, h2]
    exact h1

private lemma g2_kill_456 (u : V₇) :
    ∃ g : V₇ ≃ₗᵢ[ℝ] V₇, IsG2Aut g ∧
      (g u).ofLp 4 = 0 ∧ (g u).ofLp 5 = 0 ∧ (g u).ofLp 6 = 0 := by
  obtain ⟨c₁, s₁, hcs₁, hk₁, _⟩ := exists_unit_rot (u.ofLp 5) (u.ofLp 6)
  let g₁ := rotPair4 3 4 5 6 (by decide) (by decide) c₁ s₁ hcs₁ 1 (by norm_num)
  have hg₁ : IsG2Aut g₁ :=
    ⟨rotPair4_map_orientation _ _ _ _ _ _ _ _ _ _ _, rotPair4_34_56_preserves c₁ s₁ hcs₁⟩
  let u₁ := g₁ u
  have hu₁6 : u₁.ofLp 6 = 0 := by
    simp only [u₁, g₁, rotPair4, LinearIsometryEquiv.trans_apply, rot2Iso_apply_ofLp,
      Fin.isValue, ↓reduceIte, show (6 : Fin 7) ≠ 3 by decide, show (6 : Fin 7) ≠ 4 by decide,
      show (6 : Fin 7) ≠ 5 by decide, one_mul]
    exact hk₁
  obtain ⟨c₂, s₂', hcs₂', hk₂, _⟩ := exists_unit_rot (u₁.ofLp 3) (u₁.ofLp 4)
  have hcs₂ : c₂ ^ 2 + (-s₂') ^ 2 = 1 := by linarith
  let g₂ := rotPair4 1 2 3 4 (by decide) (by decide) c₂ (-s₂') hcs₂ (-1) (by norm_num)
  have hg₂ : IsG2Aut g₂ :=
    ⟨rotPair4_map_orientation _ _ _ _ _ _ _ _ _ _ _, rotPair4_12_34_preserves c₂ (-s₂') hcs₂⟩
  let u₂ := g₂ u₁
  have hu₂6 : u₂.ofLp 6 = 0 := by
    simp only [u₂, g₂, rotPair4, LinearIsometryEquiv.trans_apply, rot2Iso_apply_ofLp,
      Fin.isValue, show (6 : Fin 7) ≠ 1 by decide, show (6 : Fin 7) ≠ 2 by decide,
      show (6 : Fin 7) ≠ 3 by decide, show (6 : Fin 7) ≠ 4 by decide, ↓reduceIte, hu₁6]
  have hu₂4 : u₂.ofLp 4 = 0 := by
    simp only [u₂, g₂, rotPair4, LinearIsometryEquiv.trans_apply, rot2Iso_apply_ofLp,
      Fin.isValue, ↓reduceIte, show (4 : Fin 7) ≠ 1 by decide, show (4 : Fin 7) ≠ 2 by decide,
      show (4 : Fin 7) ≠ 3 by decide]
    linarith
  obtain ⟨c₃, s₃, hcs₃, hk₃, _⟩ := exists_unit_rot (u₂.ofLp 3) (u₂.ofLp 5)
  let g₃ := rotPair4 3 5 4 6 (by decide) (by decide) c₃ s₃ hcs₃ (-1) (by norm_num)
  have hg₃ : IsG2Aut g₃ :=
    ⟨rotPair4_map_orientation _ _ _ _ _ _ _ _ _ _ _, rotPair4_35_46_preserves c₃ s₃ hcs₃⟩
  refine ⟨(g₁.trans g₂).trans g₃, (hg₁.trans hg₂).trans hg₃, ?_, ?_, ?_⟩
  · change (g₃ u₂).ofLp 4 = 0
    simp only [g₃, rotPair4, LinearIsometryEquiv.trans_apply, rot2Iso_apply_ofLp,
      Fin.isValue, show (4 : Fin 7) ≠ 3 by decide, show (4 : Fin 7) ≠ 5 by decide,
      ↓reduceIte, hu₂4, hu₂6, mul_zero, add_zero]
  · change (g₃ u₂).ofLp 5 = 0
    simp only [g₃, rotPair4, LinearIsometryEquiv.trans_apply, rot2Iso_apply_ofLp,
      Fin.isValue, show (5 : Fin 7) ≠ 3 by decide, show (3 : Fin 7) ≠ 4 by decide,
      show (3 : Fin 7) ≠ 6 by decide, show (5 : Fin 7) ≠ 4 by decide,
      show (5 : Fin 7) ≠ 6 by decide, ↓reduceIte]
    exact hk₃
  · change (g₃ u₂).ofLp 6 = 0
    simp only [g₃, rotPair4, LinearIsometryEquiv.trans_apply, rot2Iso_apply_ofLp,
      Fin.isValue, show (6 : Fin 7) ≠ 3 by decide, show (6 : Fin 7) ≠ 5 by decide,
      show (6 : Fin 7) ≠ 4 by decide, ↓reduceIte, hu₂4, hu₂6, mul_zero, add_zero]

private lemma g2_kill_23_of_456 (u : V₇) (h4 : u.ofLp 4 = 0) (h5 : u.ofLp 5 = 0)
    (h6 : u.ofLp 6 = 0) :
    ∃ g : V₇ ≃ₗᵢ[ℝ] V₇, IsG2Aut g ∧
      (g u).ofLp 2 = 0 ∧ (g u).ofLp 3 = 0 ∧ (g u).ofLp 4 = 0 ∧
      (g u).ofLp 5 = 0 ∧ (g u).ofLp 6 = 0 := by
  obtain ⟨c₄, s₄, hcs₄, hk₄, _⟩ := exists_unit_rot (u.ofLp 1) (u.ofLp 2)
  let g₄ := rotPair4 1 2 5 6 (by decide) (by decide) c₄ s₄ hcs₄ 1 (by norm_num)
  have hg₄ : IsG2Aut g₄ :=
    ⟨rotPair4_map_orientation _ _ _ _ _ _ _ _ _ _ _, rotPair4_12_56_preserves c₄ s₄ hcs₄⟩
  let u₄ := g₄ u
  have hu₄4 : u₄.ofLp 4 = 0 := by
    simp only [u₄, g₄, rotPair4, LinearIsometryEquiv.trans_apply, rot2Iso_apply_ofLp,
      Fin.isValue, show (4 : Fin 7) ≠ 1 by decide, show (4 : Fin 7) ≠ 2 by decide,
      show (4 : Fin 7) ≠ 5 by decide, show (4 : Fin 7) ≠ 6 by decide, ↓reduceIte, h4]
  have hu₄5 : u₄.ofLp 5 = 0 := by
    simp only [u₄, g₄, rotPair4, LinearIsometryEquiv.trans_apply, rot2Iso_apply_ofLp,
      Fin.isValue, show (5 : Fin 7) ≠ 1 by decide, show (5 : Fin 7) ≠ 2 by decide,
      ↓reduceIte, h5, h6, mul_zero, add_zero]
  have hu₄6 : u₄.ofLp 6 = 0 := by
    simp only [u₄, g₄, rotPair4, LinearIsometryEquiv.trans_apply, rot2Iso_apply_ofLp,
      Fin.isValue, show (6 : Fin 7) ≠ 1 by decide, show (6 : Fin 7) ≠ 2 by decide,
      show (6 : Fin 7) ≠ 5 by decide, ↓reduceIte, h5, h6, mul_zero, add_zero]
  have hu₄2 : u₄.ofLp 2 = 0 := by
    simp only [u₄, g₄, rotPair4, LinearIsometryEquiv.trans_apply, rot2Iso_apply_ofLp,
      Fin.isValue, show (2 : Fin 7) ≠ 1 by decide, show (1 : Fin 7) ≠ 5 by decide,
      show (1 : Fin 7) ≠ 6 by decide, show (2 : Fin 7) ≠ 5 by decide,
      show (2 : Fin 7) ≠ 6 by decide, ↓reduceIte]
    exact hk₄
  obtain ⟨c₅, s₅, hcs₅, hk₅, _⟩ := exists_unit_rot (u₄.ofLp 1) (u₄.ofLp 3)
  let g₅ := rotPair4 1 3 2 4 (by decide) (by decide) c₅ s₅ hcs₅ 1 (by norm_num)
  have hg₅ : IsG2Aut g₅ :=
    ⟨rotPair4_map_orientation _ _ _ _ _ _ _ _ _ _ _, rotPair4_13_24_preserves c₅ s₅ hcs₅⟩
  refine ⟨g₄.trans g₅, hg₄.trans hg₅, ?_, ?_, ?_, ?_, ?_⟩
  · change (g₅ u₄).ofLp 2 = 0
    simp only [g₅, rotPair4, LinearIsometryEquiv.trans_apply, rot2Iso_apply_ofLp,
      Fin.isValue, show (2 : Fin 7) ≠ 1 by decide, show (2 : Fin 7) ≠ 3 by decide,
      ↓reduceIte, hu₄2, hu₄4, mul_zero, add_zero]
  · change (g₅ u₄).ofLp 3 = 0
    simp only [g₅, rotPair4, LinearIsometryEquiv.trans_apply, rot2Iso_apply_ofLp,
      Fin.isValue, show (3 : Fin 7) ≠ 1 by decide, show (1 : Fin 7) ≠ 2 by decide,
      show (1 : Fin 7) ≠ 4 by decide, show (3 : Fin 7) ≠ 2 by decide,
      show (3 : Fin 7) ≠ 4 by decide, ↓reduceIte]
    exact hk₅
  · change (g₅ u₄).ofLp 4 = 0
    simp only [g₅, rotPair4, LinearIsometryEquiv.trans_apply, rot2Iso_apply_ofLp,
      Fin.isValue, show (4 : Fin 7) ≠ 1 by decide, show (4 : Fin 7) ≠ 3 by decide,
      show (4 : Fin 7) ≠ 2 by decide, ↓reduceIte, hu₄2, hu₄4, mul_zero, add_zero]
  · change (g₅ u₄).ofLp 5 = 0
    simp only [g₅, rotPair4, LinearIsometryEquiv.trans_apply, rot2Iso_apply_ofLp,
      Fin.isValue, show (5 : Fin 7) ≠ 1 by decide, show (5 : Fin 7) ≠ 3 by decide,
      show (5 : Fin 7) ≠ 2 by decide, show (5 : Fin 7) ≠ 4 by decide, ↓reduceIte, hu₄5]
  · change (g₅ u₄).ofLp 6 = 0
    simp only [g₅, rotPair4, LinearIsometryEquiv.trans_apply, rot2Iso_apply_ofLp,
      Fin.isValue, show (6 : Fin 7) ≠ 1 by decide, show (6 : Fin 7) ≠ 3 by decide,
      show (6 : Fin 7) ≠ 2 by decide, show (6 : Fin 7) ≠ 4 by decide, ↓reduceIte, hu₄6]

/-- **Transitivity of $G_2$ on $S^6$**: for every unit vector `u ∈ ℝ⁷`, there is an oriented
$G_2$-automorphism `g : V₇ ≃ₗᵢ[ℝ] V₇` preserving `stdOrientation7` and `paperStdG2Form` with
`g u = stdBasis7 0`. -/
theorem g2_acts_transitively_on_sphere (u : V₇) (hu : ‖u‖ = 1) :
    ∃ g : V₇ ≃ₗᵢ[ℝ] V₇,
      _root_.Orientation.map (Fin 7) g.toLinearEquiv stdOrientation7 = stdOrientation7 ∧
      paperStdG2Form.compContinuousLinearMap g.toLinearIsometry.toContinuousLinearMap =
        paperStdG2Form ∧
      g u = stdBasis7 0 := by
  obtain ⟨ga, hga, ha4, ha5, ha6⟩ := g2_kill_456 u
  obtain ⟨gb, hgb, hb2, hb3, hb4, hb5, hb6⟩ := g2_kill_23_of_456 (ga u) ha4 ha5 ha6
  let v := gb (ga u)
  have hv_norm : ‖v‖ = 1 := by simp only [v, gb.norm_map, ga.norm_map, hu]
  obtain ⟨c₆, s₆, hcs₆, hk₆, hpos₆⟩ := exists_unit_rot (v.ofLp 0) (v.ofLp 1)
  let g₆ := rotPair4 0 1 3 6 (by decide) (by decide) c₆ s₆ hcs₆ (-1) (by norm_num)
  have hg₆ : IsG2Aut g₆ :=
    ⟨rotPair4_map_orientation _ _ _ _ _ _ _ _ _ _ _, rotPair4_01_36_preserves c₆ s₆ hcs₆⟩
  have hg := (hga.trans hgb).trans hg₆
  refine ⟨(ga.trans gb).trans g₆, hg.1, hg.2, ?_⟩
  change g₆ v = stdBasis7 0
  have hv1 : (g₆ v).ofLp 1 = 0 := by
    simp only [g₆, rotPair4, LinearIsometryEquiv.trans_apply, rot2Iso_apply_ofLp,
      Fin.isValue, show (1 : Fin 7) ≠ 0 by decide, show (0 : Fin 7) ≠ 3 by decide,
      show (0 : Fin 7) ≠ 6 by decide, show (1 : Fin 7) ≠ 3 by decide,
      show (1 : Fin 7) ≠ 6 by decide, ↓reduceIte]
    exact hk₆
  have hv2 : (g₆ v).ofLp 2 = 0 := by
    simp only [g₆, rotPair4, LinearIsometryEquiv.trans_apply, rot2Iso_apply_ofLp,
      Fin.isValue, show (2 : Fin 7) ≠ 0 by decide, show (2 : Fin 7) ≠ 1 by decide,
      show (2 : Fin 7) ≠ 3 by decide, show (2 : Fin 7) ≠ 6 by decide, ↓reduceIte, v, hb2]
  have hv3 : (g₆ v).ofLp 3 = 0 := by
    simp only [g₆, rotPair4, LinearIsometryEquiv.trans_apply, rot2Iso_apply_ofLp,
      Fin.isValue, show (3 : Fin 7) ≠ 0 by decide, show (3 : Fin 7) ≠ 1 by decide,
      ↓reduceIte, v, hb3, hb6, mul_zero, add_zero]
  have hv4 : (g₆ v).ofLp 4 = 0 := by
    simp only [g₆, rotPair4, LinearIsometryEquiv.trans_apply, rot2Iso_apply_ofLp,
      Fin.isValue, show (4 : Fin 7) ≠ 0 by decide, show (4 : Fin 7) ≠ 1 by decide,
      show (4 : Fin 7) ≠ 3 by decide, show (4 : Fin 7) ≠ 6 by decide, ↓reduceIte, v, hb4]
  have hv5 : (g₆ v).ofLp 5 = 0 := by
    simp only [g₆, rotPair4, LinearIsometryEquiv.trans_apply, rot2Iso_apply_ofLp,
      Fin.isValue, show (5 : Fin 7) ≠ 0 by decide, show (5 : Fin 7) ≠ 1 by decide,
      show (5 : Fin 7) ≠ 3 by decide, show (5 : Fin 7) ≠ 6 by decide, ↓reduceIte, v, hb5]
  have hv6 : (g₆ v).ofLp 6 = 0 := by
    simp only [g₆, rotPair4, LinearIsometryEquiv.trans_apply, rot2Iso_apply_ofLp,
      Fin.isValue, show (6 : Fin 7) ≠ 0 by decide, show (6 : Fin 7) ≠ 1 by decide,
      show (6 : Fin 7) ≠ 3 by decide, ↓reduceIte, v, hb3, hb6, mul_zero, add_zero]
  have hv0_nonneg : 0 ≤ (g₆ v).ofLp 0 := by
    simp only [g₆, rotPair4, LinearIsometryEquiv.trans_apply, rot2Iso_apply_ofLp,
      Fin.isValue, show (0 : Fin 7) ≠ 3 by decide, show (0 : Fin 7) ≠ 6 by decide,
      show (1 : Fin 7) ≠ 3 by decide, show (1 : Fin 7) ≠ 6 by decide, ↓reduceIte]
    exact hpos₆
  have hnorm : ‖g₆ v‖ ^ 2 = 1 := by rw [g₆.norm_map, hv_norm, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_seven] at hnorm
  simp only [Real.norm_eq_abs, sq_abs, hv1, hv2, hv3, hv4, hv5, hv6,
    show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero] at hnorm
  have hv0 : (g₆ v).ofLp 0 = 1 := by nlinarith [hv0_nonneg, hnorm]
  ext k
  rw [stdBasis7_ofLp]
  fin_cases k <;> simp [hv0, hv1, hv2, hv3, hv4, hv5, hv6]

end G2Transitivity

/-! ### Oriented $G_2$-frame alignment for any covector -/

section CovectorFrame

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- On any $G_2$-manifold `(M, o, φ)`, for any point `x : M` and any covector
`α : TangentSpace I x →L[ℝ] ℝ`, there exist an oriented $G_2$-frame
`e : TangentSpace I x ≃ₗᵢ[ℝ] V₇` and a non-negative scalar `c ≥ 0` such that
`α v = c * (e v).ofLp 0` for all `v` (and `c = 0 ↔ α = 0`). -/
theorem exists_g2Frame_covector_eq_smul_e0 {o : Manifold.Orientation I M (Fin 7)}
    {φ : SmoothForm I M ℝ 3} (hφ : IsG2Structure o φ) (x : M)
    (α : TangentSpace I x →L[ℝ] ℝ) :
    ∃ (e : TangentSpace I x ≃ₗᵢ[ℝ] V₇) (c : ℝ),
      0 ≤ c ∧
      _root_.Orientation.map (Fin 7) e.toLinearEquiv (o.orientationAt x) = stdOrientation7 ∧
      φ.1 x = paperStdG2Form.compContinuousLinearMap e.toLinearIsometry.toContinuousLinearMap ∧
      (∀ v : TangentSpace I x, α v = c * (e v).ofLp 0) ∧
      (c = 0 ↔ α = 0) := by
  obtain ⟨e₀, he₀_or, he₀_φ⟩ := (isG2Form_def o x (φ.1 x)).1 ((isG2Structure_def o φ).1 hφ x)
  let α' : V₇ →L[ℝ] ℝ := α.comp e₀.symm.toLinearIsometry.toContinuousLinearMap
  let riesz : V₇ := WithLp.toLp 2 fun k ↦ α' (stdBasis7 k)
  have hriesz (w : V₇) : α' w = inner ℝ riesz w := by
    have hw : w = ∑ k : Fin 7, w.ofLp k • stdBasis7 k := by
      ext j
      simp [stdBasis7_ofLp]
    conv_lhs => rw [hw]
    rw [map_sum, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [map_smul, smul_eq_mul, dotProduct, star_trivial, riesz]
  by_cases hr : riesz = 0
  · refine ⟨e₀, 0, le_rfl, he₀_or, he₀_φ, ?_, ?_⟩
    · intro v
      have hv : α v = α' (e₀ v) := by simp [α', LinearIsometryEquiv.symm_apply_apply]
      rw [hv, hriesz, hr, inner_zero_left, zero_mul]
    · constructor
      · intro _
        ext v
        have hv : α v = α' (e₀ v) := by simp [α', LinearIsometryEquiv.symm_apply_apply]
        rw [hv, hriesz, hr, inner_zero_left]; rfl
      · intro _; rfl
  · have hnorm_pos : 0 < ‖riesz‖ := norm_pos_iff.2 hr
    let u : V₇ := (‖riesz‖⁻¹) • riesz
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hnorm_pos),
        inv_mul_cancel₀ hnorm_pos.ne']
    obtain ⟨g, hg_or, hg_φ, hgu⟩ := g2_acts_transitively_on_sphere u hu
    let e := e₀.trans g
    refine ⟨e, ‖riesz‖, hnorm_pos.le, ?_, ?_, ?_, ?_⟩
    · change _root_.Orientation.map (Fin 7) (e₀.toLinearEquiv.trans g.toLinearEquiv)
        (o.orientationAt x) = stdOrientation7
      rw [_root_.Orientation.map_trans, he₀_or, hg_or]
    · rw [he₀_φ]
      ext v
      have hgv := congrArg (fun γ : V₇ [⋀^Fin 3]→L[ℝ] ℝ ↦ γ (fun i ↦ e₀ (v i))) hg_φ
      exact hgv.symm
    · intro v
      have hv : α v = α' (e₀ v) := by simp [α', LinearIsometryEquiv.symm_apply_apply]
      rw [hv, hriesz]
      have hru : riesz = ‖riesz‖ • u := by
        simp [u, smul_smul, mul_inv_cancel₀ hnorm_pos.ne']
      conv_lhs => rw [hru]
      rw [inner_smul_left, RCLike.conj_to_real, ← g.inner_map_map u (e₀ v), hgu]
      change ‖riesz‖ * inner ℝ (stdBasis7 0) (e v) = ‖riesz‖ * (e v).ofLp 0
      rw [inner_stdBasis7_left]
    · constructor
      · intro h0; exact (hnorm_pos.ne' h0).elim
      · intro hα
        exfalso; apply hr; ext k
        have hk : α' (stdBasis7 k) = 0 := by simp [α', hα]
        simpa [riesz] using hk

end CovectorFrame

/-! ### Bonan's Ricci-flatness theorem for parallel $G_2$-manifolds -/

section BonanRicciFlat

/-- Integer components `φ₀(a, b, c) ∈ {-1, 0, 1}` of `paperStdG2Form` (`main.tex` L406) on
`stdBasis7`. -/
private def phiZ (a b c : Fin 7) : ℤ :=
  det3Int 0 1 2 a b c + det3Int 0 3 4 a b c + det3Int 1 3 5 a b c +
    det3Int 2 3 6 a b c - det3Int 0 5 6 a b c + det3Int 1 4 6 a b c -
    det3Int 2 4 5 a b c

/-- Dual integer $4$-tensor `ψ_{ijkl} = δ_{ik} δ_{jl} - δ_{il} δ_{jk} - ∑_m φ_{ijm} φ_{klm}`. -/
private def psiZ (i j k l : Fin 7) : ℤ :=
  (if i = k ∧ j = l then 1 else 0) - (if i = l ∧ j = k then 1 else 0) -
    ∑ m : Fin 7, phiZ i j m * phiZ k l m

private lemma phiZ_eq_paperStdG2Form (a b c : Fin 7) :
    (phiZ a b c : ℝ) = paperStdG2Form ![stdBasis7 a, stdBasis7 b, stdBasis7 c] := by
  rw [paperStdG2Form_eq]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    stdBasisForm_apply_three, phiZ, Int.cast_add, Int.cast_sub]

private lemma psiZ_contraction_phiZ (p a m : Fin 7) :
    ∑ b : Fin 7, ∑ c : Fin 7, psiZ p a b c * phiZ m b c = -4 * phiZ p a m := by
  decide +revert

private lemma phiZ_contraction_phiZ (a d b c : Fin 7) :
    ∑ p : Fin 7, phiZ p a d * phiZ p b c =
      (if a = b ∧ d = c then 1 else 0) - (if a = c ∧ d = b then 1 else 0) - psiZ a d b c := by
  decide +revert

private lemma psiZ_cyc (a d b c : Fin 7) : psiZ a d b c = psiZ b d c a := by
  decide +revert

private lemma psiZ_swap12 (p a b c : Fin 7) : psiZ p a b c = -psiZ p b a c := by
  decide +revert

private lemma psiZ_swap13 (p a b c : Fin 7) : psiZ p a b c = -psiZ p c b a := by
  decide +revert

private lemma phiZ_antisymm_23 (a b c : Fin 7) : phiZ a b c = -phiZ a c b := by
  decide +revert

private lemma phiZ_antisymm_12 (a b c : Fin 7) : phiZ a b c = -phiZ b a c := by
  decide +revert

private lemma phiZ_swap13 (a b c : Fin 7) : phiZ a b c = -phiZ c b a := by
  decide +revert

/-- Purely algebraic Bonan contraction: any algebraic curvature tensor `R_{abcd}` in `Fin 7`
whose curvature endomorphisms annihilate `φ₀` has zero Ricci contraction `∑_a R_{adaf} = 0`. -/
private theorem ricci_eq_zero_of_g2_curvature (R : Fin 7 → Fin 7 → Fin 7 → Fin 7 → ℝ)
    (h1 : ∀ a b c d, R a b c d = -R b a c d)
    (hswap : ∀ a b c d, R a b c d = R c d a b)
    (hbianchi : ∀ a b c d, R a b c d + R b c a d + R c a b d = 0)
    (hder : ∀ u v a b c,
      (∑ m : Fin 7, (phiZ m b c : ℝ) * R u v a m) +
      (∑ m : Fin 7, (phiZ a m c : ℝ) * R u v b m) +
      (∑ m : Fin 7, (phiZ a b m : ℝ) * R u v c m) = 0) :
    ∀ d f : Fin 7, ∑ a : Fin 7, R a d a f = 0 := by
  -- Step 1: `R_{uv..} ∈ 𝔤₂`, i.e., `∑_{i,j} φ_{pij} R_{uvij} = 0`.
  have hg2 (p u v : Fin 7) : ∑ i : Fin 7, ∑ j : Fin 7, (phiZ p i j : ℝ) * R u v i j = 0 := by
    have h0 : ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, (psiZ p a b c : ℝ) *
        ((∑ m : Fin 7, (phiZ m b c : ℝ) * R u v a m) +
         (∑ m : Fin 7, (phiZ a m c : ℝ) * R u v b m) +
         (∑ m : Fin 7, (phiZ a b m : ℝ) * R u v c m)) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c _ ↦ by
        rw [hder u v a b c, mul_zero]
    have hsplit :
        (∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, (psiZ p a b c : ℝ) *
          ((∑ m : Fin 7, (phiZ m b c : ℝ) * R u v a m) +
           (∑ m : Fin 7, (phiZ a m c : ℝ) * R u v b m) +
           (∑ m : Fin 7, (phiZ a b m : ℝ) * R u v c m))) =
        (∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ m : Fin 7,
          (psiZ p a b c : ℝ) * (phiZ m b c : ℝ) * R u v a m) +
        (∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ m : Fin 7,
          (psiZ p a b c : ℝ) * (phiZ a m c : ℝ) * R u v b m) +
        (∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ m : Fin 7,
          (psiZ p a b c : ℝ) * (phiZ a b m : ℝ) * R u v c m) := by
      simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]
    have ht1 :
        (∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ m : Fin 7,
          (psiZ p a b c : ℝ) * (phiZ m b c : ℝ) * R u v a m) =
        -4 * ∑ i : Fin 7, ∑ j : Fin 7, (phiZ p i j : ℝ) * R u v i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      calc
        ∑ b : Fin 7, ∑ c : Fin 7, ∑ m : Fin 7,
            (psiZ p a b c : ℝ) * (phiZ m b c : ℝ) * R u v a m
            = ∑ b : Fin 7, ∑ m : Fin 7, ∑ c : Fin 7,
                (psiZ p a b c : ℝ) * (phiZ m b c : ℝ) * R u v a m :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ m : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7,
              (psiZ p a b c : ℝ) * (phiZ m b c : ℝ) * R u v a m := Finset.sum_comm
        _ = ∑ m : Fin 7, (∑ b : Fin 7, ∑ c : Fin 7,
              (psiZ p a b c : ℝ) * (phiZ m b c : ℝ)) * R u v a m := by
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              simp only [Finset.sum_mul]
        _ = ∑ m : Fin 7, (-4 * (phiZ p a m : ℝ)) * R u v a m := by
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              have hc : (∑ b : Fin 7, ∑ c : Fin 7,
                  (psiZ p a b c : ℝ) * (phiZ m b c : ℝ)) = -4 * (phiZ p a m : ℝ) := by
                have := congrArg (Int.cast : ℤ → ℝ) (psiZ_contraction_phiZ p a m)
                simpa only [Int.cast_sum, Int.cast_mul, Int.cast_neg, Int.cast_ofNat] using this
              rw [hc]
        _ = ∑ j : Fin 7, -4 * ((phiZ p a j : ℝ) * R u v a j) :=
              Finset.sum_congr rfl fun j _ ↦ by ring
    have ht2 :
        (∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ m : Fin 7,
          (psiZ p a b c : ℝ) * (phiZ a m c : ℝ) * R u v b m) =
        ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ m : Fin 7,
          (psiZ p a b c : ℝ) * (phiZ m b c : ℝ) * R u v a m := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      rw [psiZ_swap12 p a b c, phiZ_antisymm_12 a m c]
      simp only [Int.cast_neg]; ring
    have ht3 :
        (∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ m : Fin 7,
          (psiZ p a b c : ℝ) * (phiZ a b m : ℝ) * R u v c m) =
        ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ m : Fin 7,
          (psiZ p a b c : ℝ) * (phiZ m b c : ℝ) * R u v a m := by
      calc
        ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ m : Fin 7,
            (psiZ p a b c : ℝ) * (phiZ a b m : ℝ) * R u v c m
            = ∑ a : Fin 7, ∑ c : Fin 7, ∑ b : Fin 7, ∑ m : Fin 7,
                (psiZ p a b c : ℝ) * (phiZ a b m : ℝ) * R u v c m :=
              Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
        _ = ∑ c : Fin 7, ∑ a : Fin 7, ∑ b : Fin 7, ∑ m : Fin 7,
              (psiZ p a b c : ℝ) * (phiZ a b m : ℝ) * R u v c m := Finset.sum_comm
        _ = ∑ c : Fin 7, ∑ b : Fin 7, ∑ a : Fin 7, ∑ m : Fin 7,
              (psiZ p a b c : ℝ) * (phiZ a b m : ℝ) * R u v c m :=
              Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm
        _ = ∑ c : Fin 7, ∑ b : Fin 7, ∑ a : Fin 7, ∑ m : Fin 7,
              (psiZ p c b a : ℝ) * (phiZ m b a : ℝ) * R u v c m := by
              refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun b _ ↦
                Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
              rw [psiZ_swap13 p a b c, phiZ_swap13 a b m]
              simp only [Int.cast_neg]; ring
    rw [hsplit, ht2, ht3, ht1] at h0
    linarith
  -- Step 2: `H(p, a, d) := ∑_{b, c} φ_{pbc} R_{abcd} = 0` from Bianchi + `hg2`.
  have hH (p a d : Fin 7) : ∑ b : Fin 7, ∑ c : Fin 7, (phiZ p b c : ℝ) * R a b c d = 0 := by
    have hbi : ∑ b : Fin 7, ∑ c : Fin 7, (phiZ p b c : ℝ) *
        (R a b c d + R b c a d + R c a b d) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c _ ↦ by
        rw [hbianchi a b c d, mul_zero]
    have hmid : ∑ b : Fin 7, ∑ c : Fin 7, (phiZ p b c : ℝ) * R b c a d = 0 := by
      refine Eq.trans ?_ (hg2 p a d)
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ by rw [hswap b c a d]
    have hlast : ∑ b : Fin 7, ∑ c : Fin 7, (phiZ p b c : ℝ) * R c a b d =
        ∑ b : Fin 7, ∑ c : Fin 7, (phiZ p b c : ℝ) * R a b c d := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      rw [phiZ_antisymm_23 p c b, h1 b a c d]
      simp only [Int.cast_neg]; ring
    simp only [mul_add, Finset.sum_add_distrib] at hbi
    rw [hmid, hlast] at hbi
    linarith
  -- Step 3: contract `hH p a f` with `φ_{pad}` and sum over `p, a`.
  intro d f
  have hsum0 : ∑ a : Fin 7, ∑ p : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7,
      (phiZ p a d : ℝ) * (phiZ p b c : ℝ) * R a b c f = 0 :=
    Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun p _ ↦ by
      have := congrArg ((phiZ p a d : ℝ) * ·) (hH p a f)
      simpa only [Finset.mul_sum, mul_assoc, mul_zero] using this
  have hcontr :
      (∑ a : Fin 7, ∑ p : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7,
        (phiZ p a d : ℝ) * (phiZ p b c : ℝ) * R a b c f) =
      (∑ a : Fin 7, R a a d f) - (∑ a : Fin 7, R a d a f) -
        ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, (psiZ a d b c : ℝ) * R a b c f := by
    have hreord (a : Fin 7) :
        (∑ p : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7,
          (phiZ p a d : ℝ) * (phiZ p b c : ℝ) * R a b c f) =
        ∑ b : Fin 7, ∑ c : Fin 7,
          (∑ p : Fin 7, (phiZ p a d : ℝ) * (phiZ p b c : ℝ)) * R a b c f := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ by rw [Finset.sum_mul]
    simp_rw [hreord]
    have hsub (a b c : Fin 7) :
        (∑ p : Fin 7, (phiZ p a d : ℝ) * (phiZ p b c : ℝ)) =
        (if a = b ∧ d = c then (1 : ℝ) else 0) - (if a = c ∧ d = b then (1 : ℝ) else 0) -
          (psiZ a d b c : ℝ) := by
      have := congrArg (Int.cast : ℤ → ℝ) (phiZ_contraction_phiZ a d b c)
      simpa only [Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_ite, Int.cast_one,
        Int.cast_zero] using this
    simp_rw [hsub, sub_mul, Finset.sum_sub_distrib]
    congr 1; congr 1
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [ite_and, Finset.sum_ite_eq]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [ite_and, Finset.sum_ite_eq]
  have hdiag : ∑ a : Fin 7, R a a d f = 0 :=
    Finset.sum_eq_zero fun a _ ↦ by have := h1 a a d f; linarith
  have hpsi : ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, (psiZ a d b c : ℝ) * R a b c f = 0 := by
    let S := ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, (psiZ a d b c : ℝ) * R a b c f
    have hS1 : ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, (psiZ a d b c : ℝ) * R b c a f = S := by
      calc
        ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, (psiZ a d b c : ℝ) * R b c a f
            = ∑ b : Fin 7, ∑ a : Fin 7, ∑ c : Fin 7, (psiZ a d b c : ℝ) * R b c a f :=
              Finset.sum_comm
        _ = ∑ b : Fin 7, ∑ c : Fin 7, ∑ a : Fin 7, (psiZ a d b c : ℝ) * R b c a f :=
              Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
        _ = S := Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦
              Finset.sum_congr rfl fun a _ ↦ by rw [psiZ_cyc a d b c]
    have hS2 : ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, (psiZ a d b c : ℝ) * R c a b f = S := by
      calc
        ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, (psiZ a d b c : ℝ) * R c a b f
            = ∑ a : Fin 7, ∑ c : Fin 7, ∑ b : Fin 7, (psiZ a d b c : ℝ) * R c a b f :=
              Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
        _ = ∑ c : Fin 7, ∑ a : Fin 7, ∑ b : Fin 7, (psiZ a d b c : ℝ) * R c a b f :=
              Finset.sum_comm
        _ = S := Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦
              Finset.sum_congr rfl fun b _ ↦ by rw [psiZ_cyc a d b c, psiZ_cyc b d c a]
    have h3S : ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7,
        (psiZ a d b c : ℝ) * (R a b c f + R b c a f + R c a b f) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c _ ↦ by
        rw [hbianchi a b c f, mul_zero]
    simp only [mul_add, Finset.sum_add_distrib] at h3S
    rw [hS1, hS2] at h3S
    linarith
  rw [hcontr, hdiag, hpsi] at hsum0
  linarith

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma contMDiff_evalForm3 (φ : SmoothForm I M ℝ 3)
    {W₁ W₂ W₃ : Π y : M, TangentSpace I y}
    (hW₁ : CMDiff ∞ (T% W₁)) (hW₂ : CMDiff ∞ (T% W₂)) (hW₃ : CMDiff ∞ (T% W₃)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y : M ↦ (φ.1 y ![W₁ y, W₂ y, W₃ y] : ℝ)) := by
  have h := φ.contMDiff.continuousAlternatingMap_bundle_apply (b := id)
    (v := fun i y ↦ ![W₁, W₂, W₃] i y)
    (fun i ↦ by fin_cases i <;> assumption)
  have hfn : (fun y : M ↦ (φ.1 y (fun i ↦ ![W₁, W₂, W₃] i y) : ℝ)) =
      fun y : M ↦ (φ.1 y ![W₁ y, W₂ y, W₃ y] : ℝ) :=
    funext fun y ↦ congrArg (φ.1 y) (funext fun r ↦ by fin_cases r <;> rfl)
  rw [← hfn]
  intro x₀
  have hx := (Bundle.contMDiffAt_totalSpace_iff (IM := I) (IB := I) (n := ∞)).mp (h x₀)
  simpa [Bundle.Trivial.eq_trivialization] using hx.2

/-- If a $G_2$ $3$-form `φ` is parallel (`∇φ = 0`), then the Levi-Civita curvature endomorphism
`R(u, v)` acts as a derivation annihilating `φ_x`. -/
theorem curvatureTensor_derivation_of_isParallelG2 {o : Manifold.Orientation I M (Fin 7)}
    {φ : SmoothForm I M ℝ 3} (hφ : IsParallelG2 o φ) (x : M)
    (u v w₁ w₂ w₃ : TangentSpace I x) :
    let R := (CovariantDerivative.leviCivitaConnection I M).curvatureTensor x u v
    φ.1 x ![R w₁, w₂, w₃] + φ.1 x ![w₁, R w₂, w₃] + φ.1 x ![w₁, w₂, R w₃] = 0 := by
  let cov := CovariantDerivative.leviCivitaConnection I M
  let _ : CovariantDerivative.ContMDiffCovariantDerivative cov ∞ := inferInstance
  let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq (I := I) (F := E) ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq (I := I) (F := E) ∞ v
  obtain ⟨W₁, hW₁, rfl⟩ := FiberBundle.exists_contMDiff_section_eq (I := I) (F := E) ∞ w₁
  obtain ⟨W₂, hW₂, rfl⟩ := FiberBundle.exists_contMDiff_section_eq (I := I) (F := E) ∞ w₂
  obtain ⟨W₃, hW₃, rfl⟩ := FiberBundle.exists_contMDiff_section_eq (I := I) (F := E) ∞ w₃
  have hcov_cmd {A B : Π y : M, TangentSpace I y}
      (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) :
      CMDiff ∞ (T% (fun y ↦ cov B y (A y))) := by
    have hc : ContMDiffCovariantDerivativeOn E ∞ cov.toFun Set.univ :=
      CovariantDerivative.contMDiffCovariantDerivativeOn_of_isOpen cov isOpen_univ
    exact (contMDiffOn_univ.1 (ContMDiffOn.clm_bundle_apply
      (hc.contMDiff (contMDiffOn_univ.2 hB)) (contMDiffOn_univ.2 hA)))
  have hpar {Z A B C : Π y : M, TangentSpace I y}
      (hZ : CMDiff ∞ (T% Z)) (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B))
      (hC : CMDiff ∞ (T% C)) (y : M) :
      mvfderiv I (fun z ↦ (φ.1 z ![A z, B z, C z] : ℝ)) y (Z y) =
        φ.1 y ![cov A y (Z y), B y, C y] +
        φ.1 y ![A y, cov B y (Z y), C y] +
        φ.1 y ![A y, B y, cov C y (Z y)] := by
    have hp := (isParallelG2_def o φ).1 hφ |>.2 y Z A B C hZ hA hB hC
    rw [covariantDerivForm3_def] at hp
    linarith
  have hbr_cmd : CMDiff ∞ (T% (VectorField.mlieBracket I X Y)) :=
    VectorField.contMDiff_mlieBracket hX hY
  have hf_cmd : ContMDiff I 𝓘(ℝ) ∞ (fun y : M ↦ (φ.1 y ![W₁ y, W₂ y, W₃ y] : ℝ)) :=
    contMDiff_evalForm3 φ hW₁ hW₂ hW₃
  have hcomm := mvfderiv_mlieBracket (I := I) (f := fun y : M ↦ (φ.1 y ![W₁ y, W₂ y, W₃ y] : ℝ))
    (V := X) (W := Y) (x := x) (hf_cmd.contMDiffAt) (by simp)
    ((hX.contMDiffAt (x := x)).mdifferentiableAt (by simp))
    ((hY.contMDiffAt (x := x)).mdifferentiableAt (by simp))
  have hstep {A B : Π y : M, TangentSpace I y} (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) :
      mvfderiv I (fun y ↦ mvfderiv I (fun z ↦ (φ.1 z ![W₁ z, W₂ z, W₃ z] : ℝ)) y (B y)) x (A x) =
        φ.1 x ![cov (fun y ↦ cov W₁ y (B y)) x (A x), W₂ x, W₃ x] +
        φ.1 x ![cov W₁ x (B x), cov W₂ x (A x), W₃ x] +
        φ.1 x ![cov W₁ x (B x), W₂ x, cov W₃ x (A x)] +
        (φ.1 x ![cov W₁ x (A x), cov W₂ x (B x), W₃ x] +
         φ.1 x ![W₁ x, cov (fun y ↦ cov W₂ y (B y)) x (A x), W₃ x] +
         φ.1 x ![W₁ x, cov W₂ x (B x), cov W₃ x (A x)]) +
        (φ.1 x ![cov W₁ x (A x), W₂ x, cov W₃ x (B x)] +
         φ.1 x ![W₁ x, cov W₂ x (A x), cov W₃ x (B x)] +
         φ.1 x ![W₁ x, W₂ x, cov (fun y ↦ cov W₃ y (B y)) x (A x)]) := by
    have hfun : (fun y : M ↦ mvfderiv I (fun z ↦ (φ.1 z ![W₁ z, W₂ z, W₃ z] : ℝ)) y (B y)) =
        fun y : M ↦
          ((φ.1 y ![cov W₁ y (B y), W₂ y, W₃ y] : ℝ) +
           (φ.1 y ![W₁ y, cov W₂ y (B y), W₃ y] : ℝ)) +
          (φ.1 y ![W₁ y, W₂ y, cov W₃ y (B y)] : ℝ) := by
      funext y; exact hpar hB hW₁ hW₂ hW₃ y
    rw [hfun]
    have hm1 : MDifferentiableAt I 𝓘(ℝ)
        (fun y : M ↦ (φ.1 y ![cov W₁ y (B y), W₂ y, W₃ y] : ℝ)) x :=
      ((contMDiff_evalForm3 φ (hcov_cmd hB hW₁) hW₂ hW₃).contMDiffAt).mdifferentiableAt (by simp)
    have hm2 : MDifferentiableAt I 𝓘(ℝ)
        (fun y : M ↦ (φ.1 y ![W₁ y, cov W₂ y (B y), W₃ y] : ℝ)) x :=
      ((contMDiff_evalForm3 φ hW₁ (hcov_cmd hB hW₂) hW₃).contMDiffAt).mdifferentiableAt (by simp)
    have hm3 : MDifferentiableAt I 𝓘(ℝ)
        (fun y : M ↦ (φ.1 y ![W₁ y, W₂ y, cov W₃ y (B y)] : ℝ)) x :=
      ((contMDiff_evalForm3 φ hW₁ hW₂ (hcov_cmd hB hW₃)).contMDiffAt).mdifferentiableAt (by simp)
    have hm12 : MDifferentiableAt I 𝓘(ℝ)
        (fun y : M ↦ (φ.1 y ![cov W₁ y (B y), W₂ y, W₃ y] : ℝ) +
          (φ.1 y ![W₁ y, cov W₂ y (B y), W₃ y] : ℝ)) x := hm1.add hm2
    rw [mvfderiv_fun_add hm12 hm3, mvfderiv_fun_add hm1 hm2,
      add_apply, add_apply,
      hpar hA (hcov_cmd hB hW₁) hW₂ hW₃ x,
      hpar hA hW₁ (hcov_cmd hB hW₂) hW₃ x,
      hpar hA hW₁ hW₂ (hcov_cmd hB hW₃) x]
  rw [hpar hbr_cmd hW₁ hW₂ hW₃ x, hstep hX hY, hstep hY hX] at hcomm
  have hcurv {W : Π y : M, TangentSpace I y} (hW : CMDiff ∞ (T% W)) :
      cov.curvatureTensor x (X x) (Y x) (W x) =
        cov (fun y ↦ cov W y (Y y)) x (X x) - cov (fun y ↦ cov W y (X y)) x (Y x) -
          cov W x (VectorField.mlieBracket I X Y x) := by
    rw [cov.curvatureTensor_apply x hX hY hW, cov.curvatureOperator_apply]
  have hlin1 (a b c : TangentSpace I x) :
      φ.1 x ![a - b - c, W₂ x, W₃ x] =
        φ.1 x ![a, W₂ x, W₃ x] - φ.1 x ![b, W₂ x, W₃ x] - φ.1 x ![c, W₂ x, W₃ x] := by
    have h2 := (φ.1 x).toAlternatingMap.map_update_sub ![a, W₂ x, W₃ x] 0 (a - b) c
    have h1 := (φ.1 x).toAlternatingMap.map_update_sub ![a, W₂ x, W₃ x] 0 a b
    have hu (z : TangentSpace I x) : Function.update ![a, W₂ x, W₃ x] 0 z = ![z, W₂ x, W₃ x] := by
      funext r; fin_cases r <;> rfl
    simp only [hu] at h2 h1
    change φ.1 x ![a - b - c, W₂ x, W₃ x] =
      φ.1 x ![a - b, W₂ x, W₃ x] - φ.1 x ![c, W₂ x, W₃ x] at h2
    change φ.1 x ![a - b, W₂ x, W₃ x] =
      φ.1 x ![a, W₂ x, W₃ x] - φ.1 x ![b, W₂ x, W₃ x] at h1
    linarith
  have hlin2 (a b c : TangentSpace I x) :
      φ.1 x ![W₁ x, a - b - c, W₃ x] =
        φ.1 x ![W₁ x, a, W₃ x] - φ.1 x ![W₁ x, b, W₃ x] - φ.1 x ![W₁ x, c, W₃ x] := by
    have h2 := (φ.1 x).toAlternatingMap.map_update_sub ![W₁ x, a, W₃ x] 1 (a - b) c
    have h1 := (φ.1 x).toAlternatingMap.map_update_sub ![W₁ x, a, W₃ x] 1 a b
    have hu (z : TangentSpace I x) : Function.update ![W₁ x, a, W₃ x] 1 z = ![W₁ x, z, W₃ x] := by
      funext r; fin_cases r <;> rfl
    simp only [hu] at h2 h1
    change φ.1 x ![W₁ x, a - b - c, W₃ x] =
      φ.1 x ![W₁ x, a - b, W₃ x] - φ.1 x ![W₁ x, c, W₃ x] at h2
    change φ.1 x ![W₁ x, a - b, W₃ x] =
      φ.1 x ![W₁ x, a, W₃ x] - φ.1 x ![W₁ x, b, W₃ x] at h1
    linarith
  have hlin3 (a b c : TangentSpace I x) :
      φ.1 x ![W₁ x, W₂ x, a - b - c] =
        φ.1 x ![W₁ x, W₂ x, a] - φ.1 x ![W₁ x, W₂ x, b] - φ.1 x ![W₁ x, W₂ x, c] := by
    have h2 := (φ.1 x).toAlternatingMap.map_update_sub ![W₁ x, W₂ x, a] 2 (a - b) c
    have h1 := (φ.1 x).toAlternatingMap.map_update_sub ![W₁ x, W₂ x, a] 2 a b
    have hu (z : TangentSpace I x) : Function.update ![W₁ x, W₂ x, a] 2 z = ![W₁ x, W₂ x, z] := by
      funext r; fin_cases r <;> rfl
    simp only [hu] at h2 h1
    change φ.1 x ![W₁ x, W₂ x, a - b - c] =
      φ.1 x ![W₁ x, W₂ x, a - b] - φ.1 x ![W₁ x, W₂ x, c] at h2
    change φ.1 x ![W₁ x, W₂ x, a - b] =
      φ.1 x ![W₁ x, W₂ x, a] - φ.1 x ![W₁ x, W₂ x, b] at h1
    linarith
  dsimp only
  rw [hcurv hW₁, hcurv hW₂, hcurv hW₃, hlin1, hlin2, hlin3]
  linarith

/-- **Bonan's Theorem**: every parallel $G_2$-manifold `(M, o, φ)` (`∇φ = 0`) is Ricci-flat. -/
theorem ricciTensor_eq_zero_of_isParallelG2 {o : Manifold.Orientation I M (Fin 7)}
    {φ : SmoothForm I M ℝ 3} (hφ : IsParallelG2 o φ) (x : M) :
    (CovariantDerivative.leviCivitaConnection I M).ricciTensor x = 0 := by
  let cov := CovariantDerivative.leviCivitaConnection I M
  let _ : CovariantDerivative.ContMDiffCovariantDerivative cov ∞ := inferInstance
  have hmc : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov :=
    CovariantDerivative.isMetricCompatible_leviCivitaConnection I
  have htor : cov.torsion = 0 :=
    CovariantDerivative.torsion_leviCivitaConnection_eq_zero (I := I) (M := M)
  obtain ⟨e, _, hφx⟩ :=
    (isG2Form_def o x (φ.1 x)).1 ((isG2Structure_def o φ).1 ((isParallelG2_def o φ).1 hφ).1 x)
  let b : OrthonormalBasis (Fin 7) ℝ (TangentSpace I x) := stdBasis7.map e.symm
  let R : Fin 7 → Fin 7 → Fin 7 → Fin 7 → ℝ :=
    fun i j k l ↦ inner ℝ (cov.curvatureTensor x (b i) (b j) (b k)) (b l)
  have hR1 (i j k l : Fin 7) : R i j k l = -R j i k l := by
    simp only [R, cov.curvatureTensor_antisymm x (b i) (b j), LinearMap.neg_apply, inner_neg_left]
  have hR2 (i j k l : Fin 7) : R i j k l = -R i j l k := by
    simpa only [R, real_inner_comm] using hmc.inner_curvatureTensor_eq_neg x (b i) (b j) (b k) (b l)
  have hRswap (i j k l : Fin 7) : R i j k l = R k l i j :=
    hmc.inner_curvatureTensor_swap_pairs htor x (b i) (b j) (b k) (b l)
  have hRbi (i j k l : Fin 7) : R i j k l + R j k i l + R k i j l = 0 := by
    simpa only [R, inner_add_left, inner_zero_left] using
      congrArg (fun q ↦ inner ℝ q (b l))
        (cov.curvatureTensor_cyclic_eq_zero htor x (b i) (b j) (b k))
  have hφb (i j k : Fin 7) : φ.1 x ![b i, b j, b k] = (phiZ i j k : ℝ) := by
    rw [hφx, phiZ_eq_paperStdG2Form]
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometry.coe_toContinuousLinearMap]
    congr 1; funext r
    fin_cases r <;> simp [b, LinearIsometryEquiv.apply_symm_apply]
  have hRder (u v i j k : Fin 7) :
      (∑ m : Fin 7, (phiZ m j k : ℝ) * R u v i m) +
      (∑ m : Fin 7, (phiZ i m k : ℝ) * R u v j m) +
      (∑ m : Fin 7, (phiZ i j m : ℝ) * R u v k m) = 0 := by
    have hd := curvatureTensor_derivation_of_isParallelG2 hφ x (b u) (b v) (b i) (b j) (b k)
    dsimp only at hd
    have hexp (z : TangentSpace I x) : z = ∑ m : Fin 7, inner ℝ z (b m) • b m := by
      have := b.sum_repr' z
      simpa only [real_inner_comm] using this.symm
    have ht1 : φ.1 x ![cov.curvatureTensor x (b u) (b v) (b i), b j, b k] =
        ∑ m : Fin 7, (phiZ m j k : ℝ) * R u v i m := by
      conv_lhs => rw [hexp (cov.curvatureTensor x (b u) (b v) (b i))]
      have hupd (w : TangentSpace I x) :
          ![w, b j, b k] = Function.update ![b i, b j, b k] 0 w := by
        funext r; fin_cases r <;> rfl
      rw [hupd]
      change (φ.1 x).toAlternatingMap (Function.update ![b i, b j, b k] 0 _) = _
      rw [(φ.1 x).toAlternatingMap.map_update_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [(φ.1 x).toAlternatingMap.map_update_smul, ← hupd]
      change R u v i m * φ.1 x ![b m, b j, b k] = _
      rw [hφb]; ring
    have ht2 : φ.1 x ![b i, cov.curvatureTensor x (b u) (b v) (b j), b k] =
        ∑ m : Fin 7, (phiZ i m k : ℝ) * R u v j m := by
      conv_lhs => rw [hexp (cov.curvatureTensor x (b u) (b v) (b j))]
      have hupd (w : TangentSpace I x) :
          ![b i, w, b k] = Function.update ![b i, b j, b k] 1 w := by
        funext r; fin_cases r <;> rfl
      rw [hupd]
      change (φ.1 x).toAlternatingMap (Function.update ![b i, b j, b k] 1 _) = _
      rw [(φ.1 x).toAlternatingMap.map_update_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [(φ.1 x).toAlternatingMap.map_update_smul, ← hupd]
      change R u v j m * φ.1 x ![b i, b m, b k] = _
      rw [hφb]; ring
    have ht3 : φ.1 x ![b i, b j, cov.curvatureTensor x (b u) (b v) (b k)] =
        ∑ m : Fin 7, (phiZ i j m : ℝ) * R u v k m := by
      conv_lhs => rw [hexp (cov.curvatureTensor x (b u) (b v) (b k))]
      have hupd (w : TangentSpace I x) :
          ![b i, b j, w] = Function.update ![b i, b j, b k] 2 w := by
        funext r; fin_cases r <;> rfl
      rw [hupd]
      change (φ.1 x).toAlternatingMap (Function.update ![b i, b j, b k] 2 _) = _
      rw [(φ.1 x).toAlternatingMap.map_update_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [(φ.1 x).toAlternatingMap.map_update_smul, ← hupd]
      change R u v k m * φ.1 x ![b i, b j, b m] = _
      rw [hφb]; ring
    rw [ht1, ht2, ht3] at hd
    exact hd
  have hRic_basis (d f : Fin 7) : cov.ricciTensor x (b d) (b f) = 0 := by
    rw [cov.ricciTensor_eq_sum_inner x b (b d) (b f)]
    have hsum := ricci_eq_zero_of_g2_curvature R hR1 hRswap hRbi hRder d f
    have heq : ∑ a : Fin 7, inner ℝ (b a) (cov.curvatureTensor x (b a) (b d) (b f)) =
        -∑ a : Fin 7, R a d a f := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [real_inner_comm]
      exact hR2 a d f a
    rw [heq, hsum, neg_zero]
  ext u v
  change cov.ricciTensor x u v = 0
  conv_lhs => rw [← b.sum_repr' u, ← b.sum_repr' v]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, hRic_basis,
    smul_zero, Finset.sum_const_zero]

/-- Every parallel $G_2$-manifold `(M, o, φ)` (`∇φ = 0`) has zero scalar curvature. -/
theorem scalarCurvature_eq_zero_of_isParallelG2 {o : Manifold.Orientation I M (Fin 7)}
    {φ : SmoothForm I M ℝ 3} (hφ : IsParallelG2 o φ) (x : M) :
    (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x = 0 := by
  let cov := CovariantDerivative.leviCivitaConnection I M
  let _ : CovariantDerivative.ContMDiffCovariantDerivative cov ∞ := inferInstance
  obtain ⟨e, _, _⟩ :=
    (isG2Form_def o x (φ.1 x)).1 ((isG2Structure_def o φ).1 ((isParallelG2_def o φ).1 hφ).1 x)
  let b : OrthonormalBasis (Fin 7) ℝ (TangentSpace I x) := stdBasis7.map e.symm
  rw [cov.scalarCurvature_eq_sum x b, ricciTensor_eq_zero_of_isParallelG2 hφ x]
  simp

end BonanRicciFlat

end Papers.arxiv_2102_05578
end
end
