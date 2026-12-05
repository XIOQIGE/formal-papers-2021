module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Benincasa, William J. Torres
   Bobadilla, "Physical Representations for Scattering Amplitudes and the Wavefunction of the
   Universe", arXiv:2112.09028 (v2), https://arxiv.org/abs/2112.09028. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2112_09028.Basic
public import Papers.arxiv_2112_09028.FaceIntersections
public import Papers.arxiv_2112_09028.Wavefunction
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Explicit Wavefunctions for the Three-Site Line and One-Loop Two-Site Graphs

This module formalizes the explicit worked examples in Appendix A (`app:InvCF`,
`CP_CR.tex:2913-3223`) and Appendix B (`CP_CR.tex:3231-3408`) of Benincasa and Torres Bobadilla
(`arXiv:2112.09028v2`):

1. **Three-site line graph (`lineGraph3`)**: classification of its `6` connected subgraphs,
   exact numerator degree (`1`) and projective degree count (`4`, whereas `CP_CR.tex:3216`
   informally mentions `3`), explicit codimension-2 and codimension-3 outer-intersection faces
   (`Z_A`--`Z_F`) via `FaceIntersections`, 5D Levi-Civita determination of the numerator covector
   $\mathcal{C}_I$ (`CI3sL0`), $GL(1)$ scaling invariance, and dual-cone simplicial subdivisions
   yielding the `Z_A`, `Z_B`, OFPT, and unified rational wavefunction formulas.
2. **One-loop two-site banana graph (`bananaGraph 1`)**: classification of its `5` connected
   subgraphs, complementary markings and linear facet relation (`fig:Zeros1L2s`), and direct
   dual-cone triangulations yielding both the OFPT (`eq:cf1L2sOFPT`) and cyclic-CR
   (`eq:cf1L2sCR`) wavefunction representations.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2112_09028

open Function Graph MeasureTheory
open scoped Matrix Pointwise

section GeneralScalingAndConeHelpers

variable {V E : Type*}

/-- Positive `GL(1)` scaling homogeneity of the canonical function: rescaling `Y` by `c > 0`
rescales `canonicalFunction G Y` by `c ^ (-(|V| + |E|))`. -/
theorem canonicalFunction_smul [Fintype V] [Fintype E] (G : Graph V E)
    {c : ℝ} (hc : 0 < c) (Y : V ⊕ E → ℝ) :
    canonicalFunction G (c • Y) =
      c ^ (-(Fintype.card V + Fintype.card E : ℤ)) * canonicalFunction G Y := by
  have hdot (W) : dotLinear W (c • Y) = dotLinear (c • W) Y := by
    rw [map_smul, smul_eq_mul, dotLinear_comm W Y, ← smul_eq_mul, ← map_smul, dotLinear_comm]
  have hsmul : c • dualCone G = dualCone G := by
    ext W; simp only [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne', mem_dualCone_iff_vertices]
    have hinv (z) : dotLinear (c⁻¹ • W) z = c⁻¹ * dotLinear W z := by
      rw [dotLinear_comm, map_smul, smul_eq_mul, dotLinear_comm]
    refine ⟨fun h z hz ↦ ?_,
      fun h z hz ↦ (hinv z).symm ▸ mul_nonneg (inv_nonneg.2 hc.le) (h z hz)⟩
    have h0 := mul_nonneg hc.le (h z hz)
    rwa [hinv, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at h0
  rw [canonicalFunction_def, canonicalFunction_def]; simp_rw [hdot]
  rw [Measure.setIntegral_comp_smul_of_pos (μ := volume) (fun W ↦ Real.exp (-dotLinear W Y))
    (dualCone G) hc, hsmul, smul_eq_mul, Module.finrank_pi, Fintype.card_sum,
    zpow_neg, zpow_add₀ hc.ne', zpow_natCast, zpow_natCast, ← pow_add]; ring

/-- Individual positive `GL(1)` rescaling of the simplicial cone rays `B i ↦ λ i • B i` leaves
the Laplace evaluation `|det B| / ∏ i, dotLinear (B i) Y` invariant. -/
theorem integral_exp_neg_simplicialCone_smul_rays [Fintype V] [Fintype E] [DecidableEq (V ⊕ E)]
    {B : (V ⊕ E) → (V ⊕ E → ℝ)} (hdet : Matrix.det (Matrix.of B) ≠ 0)
    {lam : (V ⊕ E) → ℝ} (hlam : ∀ i, 0 < lam i)
    {Y : V ⊕ E → ℝ} (hpos : ∀ i, 0 < dotLinear (B i) Y) :
    ∫ W in simplicialCone (fun i ↦ lam i • B i), Real.exp (-dotLinear W Y) =
      ∫ W in simplicialCone B, Real.exp (-dotLinear W Y) := by
  have hmat : Matrix.of (fun i ↦ lam i • B i) = Matrix.diagonal lam * Matrix.of B := by
    ext i j; simp [Matrix.diagonal_apply, Matrix.mul_apply]
  have hdot (i) : dotLinear (lam i • B i) Y = lam i * dotLinear (B i) Y := by
    rw [dotLinear_comm, map_smul, smul_eq_mul, dotLinear_comm]
  have hlamP : 0 < ∏ i : V ⊕ E, lam i := Finset.prod_pos fun i _ ↦ hlam i
  have hdet' : Matrix.det (Matrix.of fun i ↦ lam i • B i) ≠ 0 := by
    rw [hmat, Matrix.det_mul, Matrix.det_diagonal]; exact mul_ne_zero hlamP.ne' hdet
  rw [integral_exp_neg_simplicialCone hdet' (fun i ↦ hdot i ▸ mul_pos (hlam i) (hpos i)),
    integral_exp_neg_simplicialCone hdet hpos, hmat, Matrix.det_mul, Matrix.det_diagonal, abs_mul,
    abs_of_pos hlamP]
  have hp2 : (∏ i : V ⊕ E, dotLinear (B i) Y) ≠ 0 := (Finset.prod_pos fun i _ ↦ hpos i).ne'
  simp_rw [hdot, Finset.prod_mul_distrib]; field_simp

private theorem integrableOn_exp_neg_dualCone [Fintype V] [Fintype E]
    {G : Graph V E} (hE : E(G) = Set.univ) (hnoIso : ∀ s : V, ∃ e, G.Inc e s)
    {x : V → ℝ} {y : E → ℝ} (hx : ∀ s, 0 < x s) (hy : ∀ e, 0 < y e) :
    IntegrableOn (fun W ↦ Real.exp (-dotLinear W (Sum.elim x y))) (dualCone G) volume := by
  classical
  have hYp : ∀ i, 0 < Sum.elim x y i := fun | Sum.inl s => hx s | Sum.inr e => hy e
  have hmeas : MeasurableSet (dualCone G) := by
    rw [show dualCone G = ⋂ z ∈ polytopeVertices G, {W | 0 ≤ dotLinear W z} from by
      ext W; simp [mem_dualCone_iff_vertices]]
    exact (isClosed_biInter fun z _ ↦ isClosed_le continuous_const <| by
      simp only [dotLinear_apply]; fun_prop).measurableSet
  have hdom : Integrable (fun W : V ⊕ E → ℝ ↦ ∏ i : V ⊕ E,
      (Set.Ici (0 : ℝ)).indicator (fun r ↦ Real.exp (-Sum.elim x y i * r)) (W i)) volume := by
    rw [volume_pi]; exact Integrable.fintype_prod fun i ↦ ((integrableOn_Ici_iff_integrableOn_Ioi).2
      (integrableOn_exp_mul_Ioi (neg_lt_zero.2 (hYp i)) 0)).integrable_indicator measurableSet_Ici
  rw [← integrable_indicator_iff hmeas]
  refine hdom.mono' (Measurable.indicator
    (by simp only [dotLinear_apply]; fun_prop) hmeas).aestronglyMeasurable
    (Filter.Eventually.of_forall fun W ↦ ?_)
  by_cases hW : W ∈ dualCone G
  · have hWnn : ∀ i, 0 ≤ W i := fun i ↦ match i with
      | Sum.inl s => ((mem_dualCone_iff G hnoIso W).1 hW).1 s
      | Sum.inr e => dualCone_nonneg_edge hE hnoIso hW e
    rw [Set.indicator_of_mem hW, Real.norm_of_nonneg (Real.exp_pos _).le,
      Finset.prod_congr rfl fun i _ ↦ Set.indicator_of_mem (hWnn i) _, ← Real.exp_sum,
      dotLinear_apply, ← Finset.sum_neg_distrib]
    exact le_of_eq (congrArg Real.exp (Finset.sum_congr rfl fun _ _ ↦ by ring))
  · rw [Set.indicator_of_notMem hW, norm_zero]
    exact Finset.prod_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _
private theorem mem_simplicialCone_of_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : ι → (ι → ℝ)} {φ : ι → (ι → ℝ) →ₗ[ℝ] ℝ} (hrep : ∀ W, W = ∑ i, φ i W • B i)
    (hdual : ∀ i j, φ i (B j) = if i = j then 1 else 0) (W : ι → ℝ) :
    W ∈ simplicialCone B ↔ ∀ i, 0 < φ i W := by
  rw [mem_simplicialCone_iff]; refine ⟨fun ⟨c, hc, hW⟩ i ↦ ?_, fun h ↦ ⟨fun i ↦ φ i W, h, hrep W⟩⟩
  rw [hW, map_sum, Finset.sum_eq_single i (fun j _ hji ↦ by simp [hdual i j, hji.symm])
    (fun h ↦ absurd (Finset.mem_univ i) h)]; simp [hdual i i, hc i]
private theorem nullMeasurableSet_simplicialCone_of_dualBasis {ι : Type*} [Fintype ι]
    [DecidableEq ι] {B : ι → (ι → ℝ)} {φ : ι → (ι → ℝ) →ₗ[ℝ] ℝ}
    (hrep : ∀ W, W = ∑ i, φ i W • B i) (hdual : ∀ i j, φ i (B j) = if i = j then 1 else 0) :
    NullMeasurableSet (simplicialCone B) volume := by
  rw [show simplicialCone B = ⋂ i : ι, {W : ι → ℝ | 0 < φ i W} from by
    ext W; simp [mem_simplicialCone_of_dualBasis hrep hdual]]
  exact (isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const
    (LinearMap.continuous_of_finiteDimensional (φ i))).measurableSet.nullMeasurableSet
private theorem simplicialCone_subset_dualCone [Fintype V] [Fintype E]
    {G : Graph V E} {B : (V ⊕ E) → (V ⊕ E → ℝ)} (hB : ∀ i, B i ∈ dualCone G) :
    simplicialCone B ⊆ dualCone G := fun _ hW ↦ by
  rcases mem_simplicialCone_iff.1 hW with ⟨c, hc, rfl⟩
  rw [mem_dualCone_iff_vertices]; intro z hz; rw [dotLinear_comm, map_sum]
  exact Finset.sum_nonneg fun i _ ↦ by
    rw [map_smul, smul_eq_mul, dotLinear_comm]
    exact mul_nonneg (hc i).le ((mem_dualCone_iff_vertices G (B i)).1 (hB i) z hz)
private theorem dotLinear_pos_of_mem_dualCone_ne_zero [Fintype V] [Fintype E]
    {G : Graph V E} (hE : E(G) = Set.univ) (hnoIso : ∀ s : V, ∃ e, G.Inc e s)
    {W : V ⊕ E → ℝ} (hW : W ∈ dualCone G) (hne : W ≠ 0)
    {x : V → ℝ} {y : E → ℝ} (hx : ∀ s, 0 < x s) (hy : ∀ e, 0 < y e) :
    0 < dotLinear W (Sum.elim x y) := by
  have hnn : ∀ i, 0 ≤ W i := fun i ↦ match i with
    | Sum.inl s => ((mem_dualCone_iff G hnoIso W).1 hW).1 s
    | Sum.inr e => dualCone_nonneg_edge hE hnoIso hW e
  have hYp : ∀ i, 0 < Sum.elim x y i := fun | Sum.inl s => hx s | Sum.inr e => hy e
  obtain ⟨i₀, hi₀⟩ : ∃ i, W i ≠ 0 := by by_contra h; push Not at h; exact hne (funext h)
  rw [dotLinear_apply]; exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hnn i) (hYp i).le)
    ⟨i₀, Finset.mem_univ _, mul_pos (lt_of_le_of_ne (hnn i₀) hi₀.symm) (hYp i₀)⟩
private noncomputable def intLin {N : ℕ} (e : V ⊕ E ≃ Fin N) (c : Fin N → ℤ) :
    (V ⊕ E → ℝ) →ₗ[ℝ] ℝ where
  toFun W := (∑ m : Fin N, (c m : ℝ) * W (e.symm m)) / 2
  map_add' W₁ W₂ := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]
  map_smul' r W := by simp [← mul_div_assoc, Finset.mul_sum, mul_left_comm]
private theorem intLin_apply {N : ℕ} (e : V ⊕ E ≃ Fin N) (c : Fin N → ℤ) (W : V ⊕ E → ℝ) :
    intLin e c W = (∑ m : Fin N, (c m : ℝ) * W (e.symm m)) / 2 := rfl
private theorem exists_intLin_ne_zero {N : ℕ} (e : V ⊕ E ≃ Fin N)
    {c : Fin N → ℤ} (hc : 0 < ∑ m : Fin N, c m ^ 2) : ∃ W₀, intLin e c W₀ ≠ 0 := by
  refine ⟨fun idx ↦ (c (e idx) : ℝ), fun h ↦ ?_⟩
  rw [intLin_apply, div_eq_zero_iff] at h; rcases h with h | h; swap; · norm_num at h
  simp only [Equiv.apply_symm_apply, ← sq, ← Int.cast_pow, ← Int.cast_sum] at h
  exact (Int.cast_pos (R := ℝ).2 hc).ne' h
private noncomputable def intRays {N : ℕ} (e : V ⊕ E ≃ Fin N) (v : Fin N → Fin N → ℤ) :
    (V ⊕ E) → (V ⊕ E → ℝ) := fun i idx ↦ (v (e i) (e idx) : ℝ)
private noncomputable def intDual {N : ℕ} (e : V ⊕ E ≃ Fin N) (d : Fin N → Fin N → ℤ) :
    (V ⊕ E) → (V ⊕ E → ℝ) →ₗ[ℝ] ℝ := fun i ↦ intLin e (d (e i))
private theorem intDual_intRays [DecidableEq (V ⊕ E)] {N : ℕ} (e : V ⊕ E ≃ Fin N)
    {v d : Fin N → Fin N → ℤ}
    (hdual : ∀ i k : Fin N, (∑ m : Fin N, d i m * v k m) = if i = k then 2 else 0)
    (i k : V ⊕ E) : intDual e d i (intRays e v k) = if i = k then 1 else 0 := by
  rw [intDual, intLin_apply, show (∑ m : Fin N, (d (e i) m : ℝ) * intRays e v k (e.symm m)) =
      ((∑ m : Fin N, d (e i) m * v (e k) m : ℤ) : ℝ) from by
    simp only [intRays, Equiv.apply_symm_apply, Int.cast_sum, Int.cast_mul], hdual (e i) (e k)]
  split_ifs with h <;> simp_all [e.injective.eq_iff]
private theorem intDual_rep [Fintype V] [Fintype E] {N : ℕ} (e : V ⊕ E ≃ Fin N)
    {v d : Fin N → Fin N → ℤ}
    (hrep : ∀ m n : Fin N, (∑ i : Fin N, d i n * v i m) = if n = m then 2 else 0)
    (W : V ⊕ E → ℝ) : W = ∑ i : V ⊕ E, intDual e d i W • intRays e v i := by
  ext idx; rw [Finset.sum_apply, ← e.symm.sum_comp]
  simp only [Pi.smul_apply, smul_eq_mul, intDual, intLin_apply, intRays, Equiv.apply_symm_apply]
  have hsum : (∑ i : Fin N, ((∑ n : Fin N, (d i n : ℝ) * W (e.symm n)) / 2) * (v i (e idx) : ℝ)) =
      (∑ n : Fin N, ((∑ i : Fin N, d i n * v i (e idx) : ℤ) : ℝ) * W (e.symm n)) / 2 := by
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul, Int.cast_sum, Int.cast_mul,
      Finset.sum_mul]; rw [Finset.sum_comm]; exact congrArg (· / 2) <|
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, Finset.sum_eq_single (e idx) (fun n _ hn ↦ by simp [hrep (e idx) n, hn])
    (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [hrep (e idx) (e idx)]
private def det3 {R : Type*} [Ring R] (b c d : Fin 4 → R) (j k l : Fin 4) : R :=
  b j * (c k * d l - c l * d k) - b k * (c j * d l - c l * d j) + b l * (c j * d k - c k * d j)
private def det4Formula {R : Type*} [Ring R] (a : Fin 4 → Fin 4 → R) : R :=
  a 0 0 * det3 (a 1) (a 2) (a 3) 1 2 3 - a 0 1 * det3 (a 1) (a 2) (a 3) 0 2 3 +
    a 0 2 * det3 (a 1) (a 2) (a 3) 0 1 3 - a 0 3 * det3 (a 1) (a 2) (a 3) 0 1 2
private def det5Int (A : Fin 5 → Fin 5 → ℤ) : ℤ :=
  ∑ j : Fin 5, (-1 : ℤ) ^ (j : ℕ) * A 0 j * det4Formula (fun r c ↦ A r.succ (j.succAbove c))
private theorem det_intRays_fin4 [Fintype V] [Fintype E] [DecidableEq (V ⊕ E)]
    (e : V ⊕ E ≃ Fin 4) (v : Fin 4 → Fin 4 → ℤ) :
    Matrix.det (Matrix.of (intRays e v)) = ((det4Formula v : ℤ) : ℝ) := by
  rw [← Matrix.det_reindex_self e (Matrix.of (intRays e v)),
    show Matrix.reindex e e (Matrix.of (intRays e v)) =
      Matrix.of (fun i j : Fin 4 ↦ (v i j : ℝ)) from Matrix.ext fun i j ↦ by simp [intRays],
    Matrix.det_fin_four]; simp only [det4Formula, det3, Matrix.of_apply]; push_cast; rfl
private theorem det_intRays_fin5 [Fintype V] [Fintype E] [DecidableEq (V ⊕ E)]
    (e : V ⊕ E ≃ Fin 5) (v : Fin 5 → Fin 5 → ℤ) :
    Matrix.det (Matrix.of (intRays e v)) = (det5Int v : ℝ) := by
  rw [← Matrix.det_reindex_self e (Matrix.of (intRays e v)),
    show Matrix.reindex e e (Matrix.of (intRays e v)) =
      Matrix.of (fun i j : Fin 5 ↦ (v i j : ℝ)) from Matrix.ext fun i j ↦ by simp [intRays],
    Matrix.det_succ_row_zero, det5Int]; push_cast; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.det_fin_four]; simp only [det4Formula, det3, Matrix.submatrix_apply, Matrix.of_apply]
  push_cast; rfl
private theorem canonicalFunction_of_int_cones [Fintype V] [Fintype E] [DecidableEq (V ⊕ E)]
    {G : Graph V E} (hE : E(G) = Set.univ) (hnoIso : ∀ s : V, ∃ e, G.Inc e s)
    (hcard : Fintype.card E = 2) {N nCones M : ℕ} (e : V ⊕ E ≃ Fin N)
    (sub : Fin nCones → Fin N → Graph V E) (hsub : ∀ j k, sub j k ≤ G)
    (v d : Fin nCones → Fin N → Fin N → ℤ)
    (hfac : ∀ j k idx, (v j k (e idx) : ℝ) = facetVec G (sub j k) idx)
    (hdual : ∀ j i k, (∑ m : Fin N, d j i m * v j k m) = if i = k then 2 else 0)
    (hrep : ∀ j m n, (∑ i : Fin N, d j i n * v j i m) = if n = m then 2 else 0)
    (hdet : ∀ j, |Matrix.det (Matrix.of (intRays e (v j)))| = 4)
    (hdisj : Pairwise fun j k ↦ ∀ W,
      (∀ i : Fin N, 0 < intLin e (d j i) W) → (∀ i : Fin N, 0 < intLin e (d k i) W) → False)
    (ψc : Fin M → Fin N → ℤ) (hψne : ∀ r, 0 < ∑ m : Fin N, ψc r m ^ 2)
    (hcov : ∀ W ∈ dualCone G, (∀ r, intLin e (ψc r) W ≠ 0) →
      ∃ j, ∀ i : Fin N, 0 < intLin e (d j i) W)
    {x : V → ℝ} {y : E → ℝ} (hx : ∀ s, 0 < x s) (hy : ∀ e', 0 < y e') :
    canonicalFunction G (Sum.elim x y) = ∑ j : Fin nCones,
      (∏ k : Fin N, subgraphEnergy G (sub j k) (Sum.elim x y))⁻¹ := by
  let B j := intRays e (v j); let φ j := intDual e (d j)
  have hrep' j W : W = ∑ i, φ j i W • B j i := intDual_rep e (hrep j) W
  have hdual' (j : Fin nCones) (i k : V ⊕ E) : φ j i (B j k) = if i = k then 1 else 0 :=
    intDual_intRays e (hdual j) i k
  have hBf j k : B j (e.symm k) = facetVec G (sub j k) :=
    funext fun idx ↦ by simp [B, intRays, hfac j k idx]
  have hBsub j i : B j i ∈ dualCone G := by
    rw [← e.symm_apply_apply i, hBf]; exact facetVec_mem_dualCone (hsub j (e i))
  have hae : (⋃ j ∈ (Finset.univ : Finset (Fin nCones)), simplicialCone (B j)) =ᵐ[volume]
      dualCone G := ae_eq_set.2 ⟨by
    rw [Set.sdiff_eq_empty.2 (Set.iUnion₂_subset fun j _ ↦ simplicialCone_subset_dualCone
      (hBsub j)), measure_empty],
    measure_mono_null (fun W ⟨hW, hnot⟩ ↦ by
      rw [Set.mem_iUnion]; by_contra hall; push Not at hall
      obtain ⟨j, hj⟩ := hcov W hW hall
      exact hnot (Set.mem_iUnion₂.2 ⟨j, Finset.mem_univ j,
        (mem_simplicialCone_of_dualBasis (hrep' j) (hdual' j) W).2 fun i ↦ hj (e i)⟩))
      (measure_iUnion_null fun r ↦ Measure.addHaar_submodule _ (LinearMap.ker (intLin e (ψc r)))
        fun htop ↦ (exists_intLin_ne_zero e (hψne r)).elim fun _ h0 ↦
          h0 (LinearMap.mem_ker.1 (htop.symm ▸ Submodule.mem_top)))⟩
  rw [canonicalFunction_eq_sum_of_subdivision Finset.univ (fun j ↦ simplicialCone (B j))
    (Sum.elim x y) (fun j _ ↦ nullMeasurableSet_simplicialCone_of_dualBasis (hrep' j) (hdual' j))
    (fun j _ k _ hjk ↦ (Set.disjoint_left.2 fun W hj hk ↦ hdisj hjk W
      (fun i ↦ by simpa [φ, intDual] using
        (mem_simplicialCone_of_dualBasis (hrep' j) (hdual' j) W).1 hj (e.symm i))
      (fun i ↦ by simpa [φ, intDual] using
        (mem_simplicialCone_of_dualBasis (hrep' k) (hdual' k) W).1 hk (e.symm i))).aedisjoint) hae
    (fun j _ ↦ (integrableOn_exp_neg_dualCone hE hnoIso hx hy).mono_set
      (simplicialCone_subset_dualCone (hBsub j)))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hprod : (∏ i : V ⊕ E, dotLinear (B j i) (Sum.elim x y)) =
      ∏ k : Fin N, subgraphEnergy G (sub j k) (Sum.elim x y) := by
    rw [← e.symm.prod_comp]; exact Finset.prod_congr rfl fun k _ ↦ by
      rw [subgraphEnergy_eq_facetCovector, facetCovector_apply, hBf]
  have hBpos i : 0 < dotLinear (B j i) (Sum.elim x y) := dotLinear_pos_of_mem_dualCone_ne_zero hE
    hnoIso (hBsub j i) (fun h ↦ by have hd := hdual' j i i; simp [h] at hd) hx hy
  rw [integral_exp_neg_simplicialCone (abs_ne_zero.1 (by rw [hdet j]; norm_num)) hBpos,
    hdet j, hprod, hcard]; norm_num; ring
private theorem eq_noEdge_of_vertexSet_singleton {G H : Graph V E} (hHG : H ≤ G)
    {s : V} (hle : Graph.noEdge {s} E ≤ G) (hloop : G.Loopless) (hV : V(H) = {s}) :
    H = Graph.noEdge {s} E :=
  (Graph.Compatible.of_le_le hHG hle).ext (by simp [hV]) (by
    ext e; simp only [Graph.edgeSet_noEdge, Set.mem_empty_iff_false, iff_false]; intro he
    obtain ⟨u, v, huv⟩ := H.exists_isLink_of_mem_edgeSet he
    rw [show u = s by simpa [hV] using huv.left_mem,
      show v = s by simpa [hV] using huv.right_mem] at huv
    exact hloop.not_isLoopAt e s (huv.mono hHG))

end GeneralScalingAndConeHelpers

section LineGraph3AppendixA

/-- The full three-site line graph `lineGraph3` as a connected subgraph of itself. -/
def lg3G : Graph (Fin 3) (Fin 2) := lineGraph3
/-- Single-site edgeless subgraph `{s}` of `lineGraph3`. -/
def lg3Site (s : Fin 3) : Graph (Fin 3) (Fin 2) := Graph.noEdge {s} (Fin 2)
/-- The two-site induced subgraph `{0, 1}` of `lineGraph3` containing edge `0`. -/
def lg3Edge12 : Graph (Fin 3) (Fin 2) := lineGraph3.induce {0, 1}
/-- The two-site induced subgraph `{1, 2}` of `lineGraph3` containing edge `1`. -/
def lg3Edge23 : Graph (Fin 3) (Fin 2) := lineGraph3.induce {1, 2}

theorem lg3G_def : lg3G = lineGraph3 := by unfold lg3G; rfl
theorem lg3Site_def (s : Fin 3) : lg3Site s = Graph.noEdge {s} (Fin 2) := by unfold lg3Site; rfl
theorem lg3Edge12_def : lg3Edge12 = lineGraph3.induce {0, 1} := by unfold lg3Edge12; rfl
theorem lg3Edge23_def : lg3Edge23 = lineGraph3.induce {1, 2} := by unfold lg3Edge23; rfl

private theorem lineGraph3_isLink_zero : lineGraph3.IsLink 0 0 1 := by
  rw [lineGraph3_def, mkGraph_isLink]; exact Or.inl ⟨rfl, rfl⟩
private theorem lineGraph3_isLink_one : lineGraph3.IsLink 1 1 2 := by
  rw [lineGraph3_def, mkGraph_isLink]; exact Or.inl ⟨rfl, rfl⟩
private theorem lineGraph3_isLink_iff (e : Fin 2) (u v : Fin 3) : lineGraph3.IsLink e u v ↔
    (e = 0 ∧ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))) ∨
      (e = 1 ∧ ((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1))) := by
  rw [lineGraph3_def, mkGraph_isLink]; fin_cases e <;> simp

theorem lineGraph3_connected : lineGraph3.Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨0, by simp [lineGraph3_def]⟩, fun x y _ _ ↦ ?_⟩
  have h01 := lineGraph3_isLink_zero.reachable; have h12 := lineGraph3_isLink_one.reachable
  fin_cases x <;> fin_cases y <;> dsimp <;> first
    | exact Graph.Reachable.refl (by simp [lineGraph3_def]) | exact h01 | exact h12
    | exact h01.symm | exact h12.symm | exact h01.trans h12 | exact (h01.trans h12).symm

theorem lg3G_le : lg3G ≤ lineGraph3 := by rw [lg3G_def]
theorem lg3G_connected : lg3G.Connected := lg3G_def ▸ lineGraph3_connected
theorem lg3Site_le (s : Fin 3) : lg3Site s ≤ lineGraph3 := by
  rw [lg3Site_def, Graph.noEdge_le_iff]; simp [lineGraph3_def]
theorem lg3Site_connected (s : Fin 3) : (lg3Site s).Connected :=
  lg3Site_def s ▸ Graph.connected_of_vertexSet_eq_singleton rfl
theorem lg3Edge12_le : lg3Edge12 ≤ lineGraph3 :=
  lg3Edge12_def ▸ Graph.induce_le (by simp [lineGraph3_def])
theorem lg3Edge23_le : lg3Edge23 ≤ lineGraph3 :=
  lg3Edge23_def ▸ Graph.induce_le (by simp [lineGraph3_def])
private theorem lg3Edge_connected {e : Fin 2} {u v : Fin 3} (hl : lineGraph3.IsLink e u v) :
    (lineGraph3.induce {u, v}).Connected := by
  rw [Graph.connected_iff_forall_reachable]; refine ⟨⟨u, by simp⟩, fun x y hx hy ↦ ?_⟩
  have h' : (lineGraph3.induce ({u, v} : Set (Fin 3))).IsLink e u v := by
    rw [Graph.induce_isLink]; exact ⟨hl, by simp, by simp⟩
  simp only [Graph.vertexSet_induce, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first
    | exact Graph.Reachable.refl (by simp) | exact h'.reachable | exact h'.symm.reachable
theorem lg3Edge12_connected : lg3Edge12.Connected :=
  lg3Edge12_def ▸ lg3Edge_connected lineGraph3_isLink_zero
theorem lg3Edge23_connected : lg3Edge23.Connected :=
  lg3Edge23_def ▸ lg3Edge_connected lineGraph3_isLink_one

private theorem lg3Edge12_edgeSet : E(lg3Edge12) = {0} := by
  ext e; rw [lg3Edge12_def, Graph.edgeSet_induce]
  fin_cases e <;> simp only [Set.mem_ofPred_eq, lineGraph3_isLink_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff] <;> decide
private theorem lg3Edge23_edgeSet : E(lg3Edge23) = {1} := by
  ext e; rw [lg3Edge23_def, Graph.edgeSet_induce]
  fin_cases e <;> simp only [Set.mem_ofPred_eq, lineGraph3_isLink_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff] <;> decide
private theorem lg3G_vertexSet : V(lg3G) = Set.univ := by rw [lg3G_def, lineGraph3_def]; simp
private theorem lg3G_edgeSet : E(lg3G) = Set.univ := by rw [lg3G_def, lineGraph3_def]; simp
private theorem lg3Site_vertexSet (s : Fin 3) : V(lg3Site s) = {s} := by rw [lg3Site_def]; simp
private theorem lg3Site_edgeSet (s : Fin 3) : E(lg3Site s) = ∅ := by rw [lg3Site_def]; simp
private theorem lg3Edge12_vertexSet : V(lg3Edge12) = {0, 1} := by rw [lg3Edge12_def]; simp
private theorem lg3Edge23_vertexSet : V(lg3Edge23) = {1, 2} := by rw [lg3Edge23_def]; simp
private theorem lineGraph3_edgeSet : E(lineGraph3) = Set.univ := by rw [lineGraph3_def]; simp
private theorem lineGraph3_noIso : ∀ s : Fin 3, ∃ e, lineGraph3.Inc e s :=
  exists_inc_of_connected_of_nonempty_edge lineGraph3_connected
    (by rw [lineGraph3_def]; simp) lineGraph3_edgeSet ⟨0⟩

/-- Classification of all connected subgraphs of `lineGraph3`: there are exactly `6` connected
subgraphs (`lg3G`, the three single-site graphs, and the two single-edge graphs). -/
theorem lineGraph3_connected_subgraph_iff (H : Graph (Fin 3) (Fin 2)) :
    H ≤ lineGraph3 ∧ H.Connected ↔
      H ∈ ({lg3G, lg3Site 0, lg3Site 1, lg3Site 2, lg3Edge12, lg3Edge23} :
        Set (Graph (Fin 3) (Fin 2))) := by
  refine ⟨fun ⟨hHG, hconn⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hstep {u v : Fin 3} (huv : u ≠ v) (hu : u ∈ V(H)) (hv : v ∈ V(H)) :
        ∃ e w, H.IsLink e u w ∧ lineGraph3.IsLink e u w := by
      obtain ⟨w⟩ := (Graph.reachable_def.1 (hconn.reachable hu hv)).2
      cases w with | nil => exact absurd rfl huv | @cons _ _ _ e h _ => exact ⟨e, _, h, h.mono hHG⟩
    have hn0 {v : Fin 3} (hne : 0 ≠ v) (h0 : 0 ∈ V(H)) (hv : v ∈ V(H)) :
        (0 : Fin 2) ∈ E(H) ∧ 1 ∈ V(H) := by
      obtain ⟨_, _, h, hl⟩ := hstep hne h0 hv
      rcases (lineGraph3_isLink_iff _ _ _).1 hl with
        ⟨rfl, ⟨_, rfl⟩ | ⟨h', _⟩⟩ | ⟨_, ⟨h', _⟩ | ⟨h', _⟩⟩ <;>
        first | exact ⟨h.edge_mem, h.right_mem⟩ | exact absurd h' (by decide)
    have hr1 (h2 : (2 : Fin 3) ∈ V(H)) (h1 : (1 : Fin 3) ∈ V(H)) : (1 : Fin 2) ∈ E(H) := by
      obtain ⟨_, _, h, hl⟩ := hstep (by decide) h2 h1
      rcases (lineGraph3_isLink_iff _ _ _).1 hl with ⟨_, ⟨h', _⟩ | ⟨h', _⟩⟩ | ⟨rfl, _⟩ <;>
        first | exact h.edge_mem | exact absurd h' (by decide)
    have hmemE {e u v} (hl : lineGraph3.IsLink e u v) (he : e ∈ E(H)) : u ∈ V(H) ∧ v ∈ V(H) := by
      obtain ⟨_, _, hxy⟩ := H.exists_isLink_of_mem_edgeSet he
      rcases (hxy.mono hHG).eq_and_eq_or_eq_and_eq hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨hxy.left_mem, hxy.right_mem⟩, ⟨hxy.right_mem, hxy.left_mem⟩]
    have hmk {G' : Graph (Fin 3) (Fin 2)} (hle : G' ≤ lineGraph3) :
        V(H) = V(G') → E(H) = E(G') → H = G' := (Graph.Compatible.of_le_le hHG hle).ext
    have hsite (s : Fin 3) (hV : V(H) = {s}) : H = lg3Site s := lg3Site_def s ▸
      eq_noEdge_of_vertexSet_singleton hHG (lg3Site_def s ▸ lg3Site_le s) lineGraph3_loopless hV
    by_cases h0 : (0 : Fin 3) ∈ V(H) <;> by_cases h1 : (1 : Fin 3) ∈ V(H) <;>
      by_cases h2 : (2 : Fin 3) ∈ V(H)
    · rw [hmk lg3G_le (by ext s; fin_cases s <;> simp [lg3G_vertexSet, h0, h1, h2])
        (by ext e; fin_cases e <;> simp [lg3G_edgeSet, (hn0 (by decide) h0 h1).1, hr1 h2 h1])]
      simp
    · rw [hmk lg3Edge12_le
        (by ext s; fin_cases s <;> dsimp <;> simp [lg3Edge12_vertexSet, h0, h1, h2])
        (by rw [lg3Edge12_edgeSet]; ext e; fin_cases e
            · simp [(hn0 (by decide) h0 h1).1]
            · exact ⟨fun h ↦ absurd (hmemE lineGraph3_isLink_one h).2 h2,
                fun h ↦ absurd h (by decide)⟩)]; simp
    · exact absurd (hn0 (by decide) h0 h2).2 h1
    · rw [hsite 0 (by ext s; fin_cases s <;> dsimp <;> simp [h0, h1, h2])]; simp
    · rw [hmk lg3Edge23_le
        (by ext s; fin_cases s <;> dsimp <;> simp [lg3Edge23_vertexSet, h0, h1, h2])
        (by rw [lg3Edge23_edgeSet]; ext e; fin_cases e
            · exact ⟨fun h ↦ absurd (hmemE lineGraph3_isLink_zero h).1 h0,
                fun h ↦ absurd h (by decide)⟩
            · simp [hr1 h2 h1])]; simp
    · rw [hsite 1 (by ext s; fin_cases s <;> simp [h0, h1, h2])]; simp
    · rw [hsite 2 (by ext s; fin_cases s <;> dsimp <;> simp [h0, h1, h2])]; simp
    · exfalso; obtain ⟨s, _⟩ := hconn.nonempty; fin_cases s <;> simp_all
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨lg3G_le, lg3G_connected⟩, ⟨lg3Site_le 0, lg3Site_connected 0⟩,
      ⟨lg3Site_le 1, lg3Site_connected 1⟩, ⟨lg3Site_le 2, lg3Site_connected 2⟩,
      ⟨lg3Edge12_le, lg3Edge12_connected⟩, ⟨lg3Edge23_le, lg3Edge23_connected⟩]

/-- The three-site line graph has exactly `6` connected subgraphs. -/
theorem connectedSubgraphCount_lineGraph3 : connectedSubgraphCount lineGraph3 = 6 := by
  let f : Fin 6 → Graph (Fin 3) (Fin 2) :=
    ![lg3G, lg3Site 0, lg3Site 1, lg3Site 2, lg3Edge12, lg3Edge23]
  have hset : {H : Graph (Fin 3) (Fin 2) | H ≤ lineGraph3 ∧ H.Connected} = Set.range f := by
    ext H; rw [Set.mem_ofPred_eq, lineGraph3_connected_subgraph_iff, Set.mem_range]
    refine ⟨?_, fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [f]⟩
    rintro (rfl | rfl | rfl | rfl | rfl | h)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, (Set.mem_singleton_iff.1 h).symm⟩]
  have hinj : Function.Injective f := fun i j h ↦ by
    have hV s : s ∈ V(f i) ↔ s ∈ V(f j) := by rw [h]
    fin_cases i <;> fin_cases j <;> first | rfl |
      (have := hV 0; have := hV 1; have := hV 2
       simp [f, lg3G_vertexSet, lg3Site_vertexSet, lg3Edge12_vertexSet, lg3Edge23_vertexSet] at *)
  rw [connectedSubgraphCount_def, hset, Set.ncard_range_of_injective hinj,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The canonical-form numerator of `lineGraph3` has degree `1`. -/
theorem numeratorDegree_lineGraph3 : numeratorDegree lineGraph3 = 1 := by
  rw [numeratorDegree_def, connectedSubgraphCount_lineGraph3]; norm_num

/-- The general numerator parameter formula gives `4` projective degrees of freedom for a linear
covector in `P^4` (noting that `CP_CR.tex` informally writes `3` before imposing outer-intersection
zeros). -/
theorem numeratorDOF_lineGraph3 : numeratorDOF lineGraph3 = 4 := by
  rw [numeratorDOF_def, numeratorDegree_lineGraph3]; decide

theorem facetVec_lg3G : facetVec lineGraph3 lg3G = Sum.elim ![1, 1, 1] ![0, 0] := by
  classical
  ext (s | e) <;> [fin_cases s; fin_cases e] <;>
    simp [facetVec_inr_of_mem, lg3G_def, lineGraph3_def]
private theorem facetVec_lg3Site (s : Fin 3) (x : Fin 3 → ℝ) (y : Fin 2 → ℝ)
    (hx : ∀ t, x t = if t = s then 1 else 0)
    (hy0 : y 0 = (if (0 : Fin 3) = s then 1 else 0) + (if (1 : Fin 3) = s then 1 else 0))
    (hy1 : y 1 = (if (1 : Fin 3) = s then 1 else 0) + (if (2 : Fin 3) = s then 1 else 0)) :
    facetVec lineGraph3 (lg3Site s) = Sum.elim x y := by
  classical
  ext (t | e); · simp [lg3Site_def, hx t]
  fin_cases e <;> dsimp <;> [rw [facetVec_inr_of_isLink (H := lg3Site s) lineGraph3_isLink_zero
      (by simp [lg3Site_def]), hy0];
    rw [facetVec_inr_of_isLink (H := lg3Site s) lineGraph3_isLink_one
      (by simp [lg3Site_def]), hy1]] <;> simp [lg3Site_def]
theorem facetVec_lg3Site_zero : facetVec lineGraph3 (lg3Site 0) = Sum.elim ![1, 0, 0] ![1, 0] :=
  facetVec_lg3Site 0 _ _ (fun t ↦ by fin_cases t <;> simp) (by simp) (by simp)
theorem facetVec_lg3Site_one : facetVec lineGraph3 (lg3Site 1) = Sum.elim ![0, 1, 0] ![1, 1] :=
  facetVec_lg3Site 1 _ _ (fun t ↦ by fin_cases t <;> simp) (by norm_num) (by norm_num)
theorem facetVec_lg3Site_two : facetVec lineGraph3 (lg3Site 2) = Sum.elim ![0, 0, 1] ![0, 1] :=
  facetVec_lg3Site 2 _ _ (fun t ↦ by fin_cases t <;> simp) (by simp) (by simp)
theorem facetVec_lg3Edge12 : facetVec lineGraph3 lg3Edge12 = Sum.elim ![1, 1, 0] ![0, 1] := by
  classical
  ext (s | e); · fin_cases s <;> simp [lg3Edge12_def]
  fin_cases e <;> dsimp <;> [rw [facetVec_inr_of_mem _ _ (by rw [lg3Edge12_edgeSet]; simp)];
    (rw [facetVec_inr_of_isLink (H := lg3Edge12) lineGraph3_isLink_one
      (by rw [lg3Edge12_edgeSet]; simp)]; simp [lg3Edge12_def])]
theorem facetVec_lg3Edge23 : facetVec lineGraph3 lg3Edge23 = Sum.elim ![0, 1, 1] ![1, 0] := by
  classical
  ext (s | e); · fin_cases s <;> simp [lg3Edge23_def]
  fin_cases e <;> dsimp <;> [(rw [facetVec_inr_of_isLink (H := lg3Edge23) lineGraph3_isLink_zero
      (by rw [lg3Edge23_edgeSet]; simp)]; simp [lg3Edge23_def]);
    rw [facetVec_inr_of_mem _ _ (by rw [lg3Edge23_edgeSet]; simp)]]

/-- Linear relation among facet covectors of `lineGraph3`:
$\mathcal{W}^{(\mathcal{G})} + \mathcal{W}^{(2)} = \mathcal{W}^{(12)} + \mathcal{W}^{(23)}$. -/
theorem lg3_facetVec_relation :
    facetVec lineGraph3 lg3G + facetVec lineGraph3 (lg3Site 1) =
      facetVec lineGraph3 lg3Edge12 + facetVec lineGraph3 lg3Edge23 := by
  ext (s | e) <;> [fin_cases s; fin_cases e] <;>
    simp [facetVec_lg3G, facetVec_lg3Site_one, facetVec_lg3Edge12, facetVec_lg3Edge23]

private theorem subgraphEnergy_sumElim_lg3 (W : Fin 3 ⊕ Fin 2 → ℝ) (x : Fin 3 → ℝ) (y : Fin 2 → ℝ) :
    dotLinear W (Sum.elim x y) = W (Sum.inl 0) * x 0 + W (Sum.inl 1) * x 1 +
      W (Sum.inl 2) * x 2 + W (Sum.inr 0) * y 0 + W (Sum.inr 1) * y 1 := by
  rw [dotLinear_apply, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_two]
  simp only [Sum.elim_inl, Sum.elim_inr]; ring
private theorem lg3_energy_eq {H : Graph (Fin 3) (Fin 2)} {a : Fin 3 → ℝ} {b : Fin 2 → ℝ}
    (h : facetVec lineGraph3 H = Sum.elim a b) (x : Fin 3 → ℝ) (y : Fin 2 → ℝ) :
    subgraphEnergy lineGraph3 H (Sum.elim x y) =
      a 0 * x 0 + a 1 * x 1 + a 2 * x 2 + b 0 * y 0 + b 1 * y 1 := by
  simp [subgraphEnergy_eq_facetCovector, facetCovector_apply, h, subgraphEnergy_sumElim_lg3]

theorem subgraphEnergy_lg3G (x : Fin 3 → ℝ) (y : Fin 2 → ℝ) :
    subgraphEnergy lineGraph3 lg3G (Sum.elim x y) = x 0 + x 1 + x 2 := by
  simp [lg3_energy_eq facetVec_lg3G]
theorem subgraphEnergy_lg3Site_zero (x : Fin 3 → ℝ) (y : Fin 2 → ℝ) :
    subgraphEnergy lineGraph3 (lg3Site 0) (Sum.elim x y) = x 0 + y 0 := by
  simp [lg3_energy_eq facetVec_lg3Site_zero]
theorem subgraphEnergy_lg3Site_one (x : Fin 3 → ℝ) (y : Fin 2 → ℝ) :
    subgraphEnergy lineGraph3 (lg3Site 1) (Sum.elim x y) = x 1 + y 0 + y 1 := by
  simp [lg3_energy_eq facetVec_lg3Site_one]
theorem subgraphEnergy_lg3Site_two (x : Fin 3 → ℝ) (y : Fin 2 → ℝ) :
    subgraphEnergy lineGraph3 (lg3Site 2) (Sum.elim x y) = x 2 + y 1 := by
  simp [lg3_energy_eq facetVec_lg3Site_two]
theorem subgraphEnergy_lg3Edge12 (x : Fin 3 → ℝ) (y : Fin 2 → ℝ) :
    subgraphEnergy lineGraph3 lg3Edge12 (Sum.elim x y) = x 0 + x 1 + y 1 := by
  simp [lg3_energy_eq facetVec_lg3Edge12]
theorem subgraphEnergy_lg3Edge23 (x : Fin 3 → ℝ) (y : Fin 2 → ℝ) :
    subgraphEnergy lineGraph3 lg3Edge23 (Sum.elim x y) = x 1 + x 2 + y 0 := by
  simp [lg3_energy_eq facetVec_lg3Edge23]

/-- The six polytope vertices of `lineGraph3`. -/
theorem polytopeVertices_lineGraph3 :
    polytopeVertices lineGraph3 =
      {edgeMidVertex 0 0 1, edgeEndVertex 0 0 1, edgeEndVertex 0 1 0,
       edgeMidVertex 1 1 2, edgeEndVertex 1 1 2, edgeEndVertex 1 2 1} := by
  ext z; rw [mem_polytopeVertices_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨e, u, v, hl, rfl | rfl⟩ <;> rw [lineGraph3_isLink_iff] at hl <;>
      rcases hl with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
      simp [edgeMidVertex_comm]
  · rintro (rfl | rfl | rfl | rfl | rfl | h)
    exacts [⟨0, 0, 1, lineGraph3_isLink_zero, Or.inl rfl⟩,
      ⟨0, 0, 1, lineGraph3_isLink_zero, Or.inr rfl⟩,
      ⟨0, 1, 0, lineGraph3_isLink_zero.symm, Or.inr rfl⟩,
      ⟨1, 1, 2, lineGraph3_isLink_one, Or.inl rfl⟩,
      ⟨1, 1, 2, lineGraph3_isLink_one, Or.inr rfl⟩,
      Set.mem_singleton_iff.1 h ▸ ⟨1, 2, 1, lineGraph3_isLink_one.symm, Or.inr rfl⟩]

private theorem interFaceVertices_lg3_mem_ends {ι : Type*} {F : ι → Graph (Fin 3) (Fin 2)}
    (hFG : ∀ i, F i ≤ lineGraph3) (hm0 : ∃ i, 0 ∈ E(F i)) (hm1 : ∃ i, 1 ∈ E(F i))
    (he01 : ∃ i, 1 ∈ V(F i) ∧ 0 ∉ E(F i)) (he12 : ∃ i, 1 ∈ V(F i) ∧ 1 ∉ E(F i))
    {z : Fin 3 ⊕ Fin 2 → ℝ} (hz : z ∈ interFaceVertices lineGraph3 F) :
    (z = edgeEndVertex 0 0 1 ∧ ∀ i, 0 ∈ V(F i) → 0 ∈ E(F i)) ∨
    (z = edgeEndVertex 1 2 1 ∧ ∀ i, 2 ∈ V(F i) → 1 ∈ E(F i)) := by
  have hzP := (mem_interFaceVertices_iff.1 hz).1; rw [polytopeVertices_lineGraph3] at hzP
  rcases hzP with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hm0.choose_spec
      ((edgeMidVertex_mem_interFaceVertices_iff hFG lineGraph3_isLink_zero).1 hz _)
  · exact Or.inl ⟨rfl, (edgeEndVertex_mem_interFaceVertices_iff hFG lineGraph3_isLink_zero).1 hz⟩
  · exact absurd ((edgeEndVertex_mem_interFaceVertices_iff hFG
        lineGraph3_isLink_zero.symm).1 hz _ he01.choose_spec.1) he01.choose_spec.2
  · exact absurd hm1.choose_spec
      ((edgeMidVertex_mem_interFaceVertices_iff hFG lineGraph3_isLink_one).1 hz _)
  · exact absurd ((edgeEndVertex_mem_interFaceVertices_iff hFG lineGraph3_isLink_one).1 hz _
        he12.choose_spec.1) he12.choose_spec.2
  · exact Or.inr ⟨rfl,
      (edgeEndVertex_mem_interFaceVertices_iff hFG lineGraph3_isLink_one.symm).1 hz⟩
private theorem forall_fin3 {p : Fin 3 → Prop} : (∀ i, p i) ↔ p 0 ∧ p 1 ∧ p 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ match i with | 0 => h0 | 1 => h1 | 2 => h2⟩
private theorem lg3Sv (s : Fin 3) : s ∈ V(lg3Site s) := by simp [lg3Site_vertexSet]
private theorem lg3Sne (s : Fin 3) (e : Fin 2) : e ∉ E(lg3Site s) := by simp [lg3Site_edgeSet]
private theorem lg3Ge (e : Fin 2) : e ∈ E(lg3G) := by simp [lg3G_edgeSet]
private theorem interFaceVertices_lg3_pair {F : Fin 2 → Graph (Fin 3) (Fin 2)}
    (hFG : ∀ i, F i ≤ lineGraph3) (hm0 : ∃ i, 0 ∈ E(F i)) (hm1 : ∃ i, 1 ∈ E(F i))
    (he01 : ∃ i, 1 ∈ V(F i) ∧ 0 ∉ E(F i)) (he12 : ∃ i, 1 ∈ V(F i) ∧ 1 ∉ E(F i))
    (hz0 : ∀ i, 0 ∈ V(F i) → 0 ∈ E(F i)) (hz2 : ∀ i, 2 ∈ V(F i) → 1 ∈ E(F i)) :
    interFaceVertices lineGraph3 F = {edgeEndVertex 0 0 1, edgeEndVertex 1 2 1} :=
  Set.ext fun _ ↦ ⟨fun hz ↦ (interFaceVertices_lg3_mem_ends hFG hm0 hm1 he01 he12 hz).elim
    (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1), fun h ↦ h.elim
    (fun h ↦ h ▸ (edgeEndVertex_mem_interFaceVertices_iff hFG lineGraph3_isLink_zero).2 hz0)
    (fun h ↦ h ▸ (edgeEndVertex_mem_interFaceVertices_iff hFG
      lineGraph3_isLink_one.symm).2 hz2)⟩

/-- Exact vertex set and outer-intersection codimension bound for `Z_A = ![lg3G, lg3Site 1]`:
its intersection with `cosmologicalPolytope lineGraph3` spans only a `2`-dimensional subspace
(projective line), strictly less than `5 - 2 = 3`. -/
theorem interFaceVertices_lg3_ZA :
    interFaceVertices lineGraph3 ![lg3G, lg3Site 1] =
      {edgeEndVertex 0 0 1, edgeEndVertex 1 2 1} ∧
    Module.finrank ℝ (Submodule.span ℝ (interFaceVertices lineGraph3 ![lg3G, lg3Site 1])) <
      Fintype.card (Fin 3) + Fintype.card (Fin 2) - 2 := by
  have hFG : ∀ i : Fin 2, (![lg3G, lg3Site 1] : Fin 2 → Graph (Fin 3) (Fin 2)) i ≤ lineGraph3 :=
    Fin.forall_fin_two.2 ⟨lg3G_le, lg3Site_le 1⟩
  refine ⟨interFaceVertices_lg3_pair hFG ⟨0, lg3Ge 0⟩ ⟨0, lg3Ge 1⟩ ⟨1, lg3Sv 1, lg3Sne 1 0⟩
    ⟨1, lg3Sv 1, lg3Sne 1 1⟩ (Fin.forall_fin_two.2 (by simp [lg3G_edgeSet, lg3Site_vertexSet]))
    (Fin.forall_fin_two.2 (by simp [lg3G_edgeSet, lg3Site_vertexSet])), ?_⟩
  have hdep : departingEdges lg3G (lg3Site 1) = Set.univ := by
    ext e; fin_cases e <;> simp only [mem_departingEdges_iff, lg3G_edgeSet, lg3Site_edgeSet,
      lg3Site_vertexSet, Set.mem_univ, Set.mem_empty_iff_false, not_false_eq_true,
      Set.mem_singleton_iff, true_and, iff_true]
    exacts [⟨1, rfl, lg3G_def ▸ lineGraph3_isLink_zero.inc_right⟩,
      ⟨1, rfl, lg3G_def ▸ lineGraph3_isLink_one.inc_left⟩]
  have hnest := finrank_span_interFaceVertices_nested_le (G := lineGraph3) (H₁ := lg3G)
    (H₂ := lg3Site 1) (by simp [lineGraph3_def]) lineGraph3_noIso (lg3Site_le 1) lg3G_le
    lg3G_connected (lg3Site_connected 1) (by
      rw [Graph.cyclomaticNumber_def, lg3G_def, Graph.componentCount_eq_one_iff.2
        lineGraph3_connected, ← lg3G_def, lg3G_edgeSet, lg3G_vertexSet, hdep]; simp)
  simp only [Fintype.card_fin] at hnest ⊢; omega

/-- Exact vertex set and outer-intersection codimension bound for
`Z_B = ![lg3Edge12, lg3Edge23]`: the partially overlapping pair spans only a `2`-dimensional
subspace, strictly less than `5 - 2 = 3`. -/
theorem interFaceVertices_lg3_ZB :
    interFaceVertices lineGraph3 ![lg3Edge12, lg3Edge23] =
      {edgeEndVertex 0 0 1, edgeEndVertex 1 2 1} ∧
    Module.finrank ℝ (Submodule.span ℝ (interFaceVertices lineGraph3 ![lg3Edge12, lg3Edge23])) <
      Fintype.card (Fin 3) + Fintype.card (Fin 2) - 2 := by
  have hFG : ∀ i : Fin 2, (![lg3Edge12, lg3Edge23] : Fin 2 → Graph (Fin 3) (Fin 2)) i ≤
      lineGraph3 := Fin.forall_fin_two.2 ⟨lg3Edge12_le, lg3Edge23_le⟩
  refine ⟨interFaceVertices_lg3_pair hFG ⟨0, by simp [lg3Edge12_edgeSet]⟩
    ⟨1, by simp [lg3Edge23_edgeSet]⟩ ⟨1, by simp [lg3Edge23_vertexSet], by simp [lg3Edge23_edgeSet]⟩
    ⟨0, by simp [lg3Edge12_vertexSet], by simp [lg3Edge12_edgeSet]⟩
    (Fin.forall_fin_two.2 (by simp [lg3Edge12_edgeSet, lg3Edge23_vertexSet]))
    (Fin.forall_fin_two.2 (by simp [lg3Edge12_vertexSet, lg3Edge23_edgeSet])), ?_⟩
  have hpair := finrank_span_interFaceVertices_pair_add_three_le (G := lineGraph3)
    (H₁ := lg3Edge12) (H₂ := lg3Edge23) (by simp [lineGraph3_def]) lineGraph3_noIso
    lg3Edge12_le lg3Edge23_le ⟨1, by simp [lg3Edge12_vertexSet], by simp [lg3Edge23_vertexSet]⟩
    ⟨0, by simp [lg3Edge12_vertexSet], by simp [lg3Edge23_vertexSet]⟩
    ⟨2, by simp [lg3Edge23_vertexSet], by simp [lg3Edge12_vertexSet]⟩
  simp only [Fintype.card_fin] at hpair ⊢; omega

private theorem interFaceVertices_lg3_singleton (F : Fin 3 → Graph (Fin 3) (Fin 2))
    (h0 : F 0 ≤ lineGraph3) (h1 : F 1 ≤ lineGraph3) (h2 : F 2 ≤ lineGraph3)
    (hm0 : ∃ i, 0 ∈ E(F i)) (hm1 : ∃ i, 1 ∈ E(F i))
    (he01 : ∃ i, 1 ∈ V(F i) ∧ 0 ∉ E(F i)) (he12 : ∃ i, 1 ∈ V(F i) ∧ 1 ∉ E(F i))
    {z₀ : Fin 3 ⊕ Fin 2 → ℝ}
    (hmem : (z₀ = edgeEndVertex 1 2 1 ∧ (∀ i, 2 ∈ V(F i) → 1 ∈ E(F i)) ∧
              ∃ i, 0 ∈ V(F i) ∧ 0 ∉ E(F i)) ∨
            (z₀ = edgeEndVertex 0 0 1 ∧ (∀ i, 0 ∈ V(F i) → 0 ∈ E(F i)) ∧
              ∃ i, 2 ∈ V(F i) ∧ 1 ∉ E(F i))) :
    interFaceVertices lineGraph3 F = {z₀} ∧
      Module.finrank ℝ (Submodule.span ℝ (interFaceVertices lineGraph3 F)) <
        Fintype.card (Fin 3) + Fintype.card (Fin 2) - 3 :=
  have hFG : ∀ i, F i ≤ lineGraph3 := forall_fin3.2 ⟨h0, h1, h2⟩
  have hinter : interFaceVertices lineGraph3 F = {z₀} := Set.ext fun z ↦ ⟨fun hz ↦
    (interFaceVertices_lg3_mem_ends hFG hm0 hm1 he01 he12 hz).elim
      (fun ⟨e, h⟩ ↦ hmem.elim (fun ⟨_, _, i, a, b⟩ ↦ absurd (h i a) b)
        fun ⟨e', _⟩ ↦ e.trans e'.symm)
      (fun ⟨e, h⟩ ↦ hmem.elim (fun ⟨e', _⟩ ↦ e.trans e'.symm)
        fun ⟨_, _, i, a, b⟩ ↦ absurd (h i a) b),
    fun h ↦ h.symm ▸ hmem.elim
      (fun ⟨e, hz, _⟩ ↦ e ▸ (edgeEndVertex_mem_interFaceVertices_iff hFG
        lineGraph3_isLink_one.symm).2 hz)
      (fun ⟨e, hz, _⟩ ↦ e ▸ (edgeEndVertex_mem_interFaceVertices_iff hFG
        lineGraph3_isLink_zero).2 hz)⟩
  ⟨hinter, by
    rw [hinter]; have hle := finrank_span_le_card (R := ℝ) ({z₀} : Set (Fin 3 ⊕ Fin 2 → ℝ))
    simp only [Set.toFinset_singleton, Finset.card_singleton, Fintype.card_fin] at hle ⊢; omega⟩

/-- Codimension-3 outer intersection `Z_C = ![lg3G, lg3Site 0, lg3Site 1]`: meets the polytope
only in a single vertex (dimension `1 < 5 - 3 = 2`). -/
theorem interFaceVertices_lg3_ZC :
    interFaceVertices lineGraph3 ![lg3G, lg3Site 0, lg3Site 1] = {edgeEndVertex 1 2 1} ∧
    Module.finrank ℝ (Submodule.span ℝ
      (interFaceVertices lineGraph3 ![lg3G, lg3Site 0, lg3Site 1])) <
        Fintype.card (Fin 3) + Fintype.card (Fin 2) - 3 :=
  interFaceVertices_lg3_singleton ![lg3G, lg3Site 0, lg3Site 1] lg3G_le (lg3Site_le 0)
    (lg3Site_le 1) ⟨0, lg3Ge 0⟩ ⟨0, lg3Ge 1⟩ ⟨2, lg3Sv 1, lg3Sne 1 0⟩ ⟨2, lg3Sv 1, lg3Sne 1 1⟩
    (Or.inl ⟨rfl, forall_fin3.2 (by simp [lg3G_edgeSet, lg3Site_vertexSet]),
      1, lg3Sv 0, lg3Sne 0 0⟩)

/-- Codimension-3 outer intersection `Z_D = ![lg3G, lg3Site 1, lg3Site 2]`. -/
theorem interFaceVertices_lg3_ZD :
    interFaceVertices lineGraph3 ![lg3G, lg3Site 1, lg3Site 2] = {edgeEndVertex 0 0 1} ∧
    Module.finrank ℝ (Submodule.span ℝ
      (interFaceVertices lineGraph3 ![lg3G, lg3Site 1, lg3Site 2])) <
        Fintype.card (Fin 3) + Fintype.card (Fin 2) - 3 :=
  interFaceVertices_lg3_singleton ![lg3G, lg3Site 1, lg3Site 2] lg3G_le (lg3Site_le 1)
    (lg3Site_le 2) ⟨0, lg3Ge 0⟩ ⟨0, lg3Ge 1⟩ ⟨1, lg3Sv 1, lg3Sne 1 0⟩ ⟨1, lg3Sv 1, lg3Sne 1 1⟩
    (Or.inr ⟨rfl, forall_fin3.2 (by simp [lg3G_edgeSet, lg3Site_vertexSet]),
      2, lg3Sv 2, lg3Sne 2 1⟩)

/-- Codimension-3 outer intersection `Z_E = ![lg3Edge12, lg3Edge23, lg3Site 0]`. -/
theorem interFaceVertices_lg3_ZE :
    interFaceVertices lineGraph3 ![lg3Edge12, lg3Edge23, lg3Site 0] = {edgeEndVertex 1 2 1} ∧
    Module.finrank ℝ (Submodule.span ℝ
      (interFaceVertices lineGraph3 ![lg3Edge12, lg3Edge23, lg3Site 0])) <
        Fintype.card (Fin 3) + Fintype.card (Fin 2) - 3 :=
  interFaceVertices_lg3_singleton ![lg3Edge12, lg3Edge23, lg3Site 0] lg3Edge12_le lg3Edge23_le
    (lg3Site_le 0) ⟨0, by simp [lg3Edge12_edgeSet]⟩ ⟨1, by simp [lg3Edge23_edgeSet]⟩
    ⟨1, by simp [lg3Edge23_vertexSet], by simp [lg3Edge23_edgeSet]⟩
    ⟨0, by simp [lg3Edge12_vertexSet], by simp [lg3Edge12_edgeSet]⟩
    (Or.inl ⟨rfl, forall_fin3.2 (by simp [lg3Edge12_vertexSet, lg3Edge23_edgeSet,
      lg3Site_vertexSet]), 2, lg3Sv 0, lg3Sne 0 0⟩)

/-- Codimension-3 outer intersection `Z_F = ![lg3Edge12, lg3Edge23, lg3Site 2]`. -/
theorem interFaceVertices_lg3_ZF :
    interFaceVertices lineGraph3 ![lg3Edge12, lg3Edge23, lg3Site 2] = {edgeEndVertex 0 0 1} ∧
    Module.finrank ℝ (Submodule.span ℝ
      (interFaceVertices lineGraph3 ![lg3Edge12, lg3Edge23, lg3Site 2])) <
        Fintype.card (Fin 3) + Fintype.card (Fin 2) - 3 :=
  interFaceVertices_lg3_singleton ![lg3Edge12, lg3Edge23, lg3Site 2] lg3Edge12_le lg3Edge23_le
    (lg3Site_le 2) ⟨0, by simp [lg3Edge12_edgeSet]⟩ ⟨1, by simp [lg3Edge23_edgeSet]⟩
    ⟨1, by simp [lg3Edge23_vertexSet], by simp [lg3Edge23_edgeSet]⟩
    ⟨0, by simp [lg3Edge12_vertexSet], by simp [lg3Edge12_edgeSet]⟩
    (Or.inr ⟨rfl, forall_fin3.2 (by simp [lg3Edge12_edgeSet, lg3Edge23_vertexSet,
      lg3Site_vertexSet]), 2, lg3Sv 2, lg3Sne 2 1⟩)

private def sgnDiff5 (i j : Fin 5) : ℤ := if i < j then 1 else if j < i then -1 else 0
private def leviCivita5Int (a b c d e : Fin 5) : ℤ :=
  sgnDiff5 a b * sgnDiff5 a c * sgnDiff5 a d * sgnDiff5 a e *
    sgnDiff5 b c * sgnDiff5 b d * sgnDiff5 b e * sgnDiff5 c d * sgnDiff5 c e * sgnDiff5 d e

/-- Totally antisymmetric 5D Levi-Civita symbol $\varepsilon_{abcde}$ with
$\varepsilon_{01234} = 1$. -/
def leviCivita5 (a b c d e : Fin 5) : ℝ := (leviCivita5Int a b c d e : ℝ)

theorem leviCivita5_apply (a b c d e : Fin 5) :
    leviCivita5 a b c d e =
      (((if a < b then (1 : ℤ) else if b < a then -1 else 0) *
        (if a < c then 1 else if c < a then -1 else 0) *
        (if a < d then 1 else if d < a then -1 else 0) *
        (if a < e then 1 else if e < a then -1 else 0) *
        (if b < c then 1 else if c < b then -1 else 0) *
        (if b < d then 1 else if d < b then -1 else 0) *
        (if b < e then 1 else if e < b then -1 else 0) *
        (if c < d then 1 else if d < c then -1 else 0) *
        (if c < e then 1 else if e < c then -1 else 0) *
        (if d < e then 1 else if e < d then -1 else 0) : ℤ) : ℝ) := by
  unfold leviCivita5 leviCivita5Int sgnDiff5; rfl

private theorem leviCivita5_eq_int (a b c d e : Fin 5) :
    leviCivita5 a b c d e = (leviCivita5Int a b c d e : ℝ) := rfl
private theorem sgnDiff5_antisymm (a b : Fin 5) : sgnDiff5 a b = -sgnDiff5 b a := by
  fin_cases a <;> fin_cases b <;> decide
private theorem leviCivita5Int_swap_right (f : Fin 5 → Fin 5) {x y : Fin 5} (hxy : x ≠ y) :
    leviCivita5Int (f (Equiv.swap x y 0)) (f (Equiv.swap x y 1)) (f (Equiv.swap x y 2))
      (f (Equiv.swap x y 3)) (f (Equiv.swap x y 4)) =
      -leviCivita5Int (f 0) (f 1) (f 2) (f 3) (f 4) := by
  wlog hlt : x < y generalizing x y
  · rw [Equiv.swap_comm]; exact this hxy.symm (lt_of_le_of_ne (not_lt.1 hlt) hxy.symm)
  fin_cases x <;> fin_cases y <;> dsimp <;> try exact absurd hlt (by decide)
  all_goals simp only [leviCivita5Int, Equiv.swap_apply_def, Fin.reduceEq, ↓reduceIte,
    sgnDiff5_antisymm (f 1) (f 0), sgnDiff5_antisymm (f 2) (f 0), sgnDiff5_antisymm (f 3) (f 0),
    sgnDiff5_antisymm (f 4) (f 0), sgnDiff5_antisymm (f 2) (f 1), sgnDiff5_antisymm (f 3) (f 1),
    sgnDiff5_antisymm (f 4) (f 1), sgnDiff5_antisymm (f 3) (f 2), sgnDiff5_antisymm (f 4) (f 2),
    sgnDiff5_antisymm (f 4) (f 3)]; ring
private theorem leviCivita5Int_perm (σ : Equiv.Perm (Fin 5)) :
    leviCivita5Int (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) = (Equiv.Perm.sign σ : ℤ) := by
  have h : ∀ τ : Equiv.Perm (Fin 5),
      leviCivita5Int (τ⁻¹ 0) (τ⁻¹ 1) (τ⁻¹ 2) (τ⁻¹ 3) (τ⁻¹ 4) = (Equiv.Perm.sign τ : ℤ) := by
    intro τ; induction τ using Equiv.Perm.swap_induction_on with
    | one => decide
    | swap_mul f x y hxy ih =>
      rw [show (Equiv.swap x y * f)⁻¹ = f⁻¹ * Equiv.swap x y by rw [mul_inv_rev, Equiv.swap_inv]]
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxy,
        Units.val_mul, Units.coe_neg_one]
      rw [leviCivita5Int_swap_right (fun k ↦ f⁻¹ k) hxy, ih]; ring
  simpa using h σ⁻¹
theorem leviCivita5_perm (σ : Equiv.Perm (Fin 5)) :
    leviCivita5 (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) = ((Equiv.Perm.sign σ : ℤ) : ℝ) := by
  rw [leviCivita5_eq_int, leviCivita5Int_perm]

/-- Contraction $\varepsilon^{IJKLM} u_K v_L w_M$ producing a 2-tensor from three 5-covectors. -/
def eps5Contract3 (u v w : Fin 5 → ℝ) (i j : Fin 5) : ℝ :=
  ∑ k : Fin 5, ∑ l : Fin 5, ∑ m : Fin 5, leviCivita5 i j k l m * u k * v l * w m
theorem eps5Contract3_def (u v w : Fin 5 → ℝ) (i j : Fin 5) :
    eps5Contract3 u v w i j = ∑ k : Fin 5, ∑ l : Fin 5, ∑ m : Fin 5,
      leviCivita5 i j k l m * u k * v l * w m := by unfold eps5Contract3; rfl

/-- Contraction $\varepsilon_{IJKLM} Z_1^{JK} Z_2^{LM}$ producing a 5-covector from two
2-tensors. -/
def eps5Contract22 (Z₁ Z₂ : Fin 5 → Fin 5 → ℝ) (i : Fin 5) : ℝ :=
  ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5, ∑ m : Fin 5, leviCivita5 i j k l m * Z₁ j k * Z₂ l m
theorem eps5Contract22_def (Z₁ Z₂ : Fin 5 → Fin 5 → ℝ) (i : Fin 5) :
    eps5Contract22 Z₁ Z₂ i = ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5, ∑ m : Fin 5,
      leviCivita5 i j k l m * Z₁ j k * Z₂ l m := by unfold eps5Contract22; rfl

/-- Coordinate representation of `facetVec lineGraph3 H` in `(x₀, x₁, x₂, y₀, y₁)` order. -/
noncomputable def lg3Facet5 (H : Graph (Fin 3) (Fin 2)) : Fin 5 → ℝ :=
  facetVec lineGraph3 H ∘ (finSumFinEquiv (m := 3) (n := 2)).symm
theorem lg3Facet5_def (H : Graph (Fin 3) (Fin 2)) :
    lg3Facet5 H = facetVec lineGraph3 H ∘ (finSumFinEquiv (m := 3) (n := 2)).symm := by
  unfold lg3Facet5; rfl

/-- The codimension-3 outer intersection tensor $\mathcal{Z}_C^{IJ}$. -/
noncomputable def lg3ZC : Fin 5 → Fin 5 → ℝ :=
  eps5Contract3 (lg3Facet5 lg3G) (lg3Facet5 (lg3Site 0)) (lg3Facet5 (lg3Site 1))
/-- The codimension-3 outer intersection tensor $\mathcal{Z}_D^{IJ}$. -/
noncomputable def lg3ZD : Fin 5 → Fin 5 → ℝ :=
  eps5Contract3 (lg3Facet5 lg3G) (lg3Facet5 (lg3Site 1)) (lg3Facet5 (lg3Site 2))
/-- The codimension-3 outer intersection tensor $\mathcal{Z}_E^{IJ}$. -/
noncomputable def lg3ZE : Fin 5 → Fin 5 → ℝ :=
  eps5Contract3 (lg3Facet5 lg3Edge12) (lg3Facet5 lg3Edge23) (lg3Facet5 (lg3Site 0))
/-- The codimension-3 outer intersection tensor $\mathcal{Z}_F^{IJ}$. -/
noncomputable def lg3ZF : Fin 5 → Fin 5 → ℝ :=
  eps5Contract3 (lg3Facet5 lg3Edge12) (lg3Facet5 lg3Edge23) (lg3Facet5 (lg3Site 2))
theorem lg3ZC_def : lg3ZC = eps5Contract3 (lg3Facet5 lg3G)
    (lg3Facet5 (lg3Site 0)) (lg3Facet5 (lg3Site 1)) := by unfold lg3ZC; rfl
theorem lg3ZD_def : lg3ZD = eps5Contract3 (lg3Facet5 lg3G)
    (lg3Facet5 (lg3Site 1)) (lg3Facet5 (lg3Site 2)) := by unfold lg3ZD; rfl
theorem lg3ZE_def : lg3ZE = eps5Contract3 (lg3Facet5 lg3Edge12)
    (lg3Facet5 lg3Edge23) (lg3Facet5 (lg3Site 0)) := by unfold lg3ZE; rfl
theorem lg3ZF_def : lg3ZF = eps5Contract3 (lg3Facet5 lg3Edge12)
    (lg3Facet5 lg3Edge23) (lg3Facet5 (lg3Site 2)) := by unfold lg3ZF; rfl

/-- Canonical numerator covector `(1, 2, 1, 1, 1)` for `lineGraph3` in `(x₀, x₁, x₂, y₀, y₁)`
order. -/
def lg3NumeratorCovector : Fin 5 → ℝ := ![1, 2, 1, 1, 1]
theorem lg3NumeratorCovector_def : lg3NumeratorCovector = ![1, 2, 1, 1, 1] := by
  unfold lg3NumeratorCovector; rfl

private noncomputable def lg3Sub : Fin 6 → Graph (Fin 3) (Fin 2) :=
  ![lg3G, lg3Site 0, lg3Site 1, lg3Site 2, lg3Edge12, lg3Edge23]
private def lg3Vec : Fin 6 → Fin 5 → ℤ :=
  ![ ![1, 1, 1, 0, 0], ![1, 0, 0, 1, 0], ![0, 1, 0, 1, 1],
     ![0, 0, 1, 0, 1], ![1, 1, 0, 0, 1], ![0, 1, 1, 1, 0] ]
private theorem finSum32_symm_val (i : Fin 5) :
    ((finSumFinEquiv (m := 3) (n := 2)).symm i) =
      ![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1] i := by fin_cases i <;> rfl
private theorem lg3Sub_le (k : Fin 6) : lg3Sub k ≤ lineGraph3 := by
  fin_cases k
  exacts [lg3G_le, lg3Site_le 0, lg3Site_le 1, lg3Site_le 2, lg3Edge12_le, lg3Edge23_le]
private theorem lg3Facet5_sub (k : Fin 6) : lg3Facet5 (lg3Sub k) = fun i ↦ (lg3Vec k i : ℝ) := by
  ext i; rw [lg3Facet5_def, Function.comp_apply, finSum32_symm_val]
  fin_cases k <;> fin_cases i <;> simp [lg3Sub, lg3Vec, facetVec_lg3G, facetVec_lg3Site_zero,
    facetVec_lg3Site_one, facetVec_lg3Site_two, facetVec_lg3Edge12, facetVec_lg3Edge23]
private def eps5Contract3Int (u v w : Fin 5 → ℤ) (i j : Fin 5) : ℤ :=
  ∑ k : Fin 5, ∑ l : Fin 5, ∑ m : Fin 5, leviCivita5Int i j k l m * u k * v l * w m
private def eps5Contract22Int (Z₁ Z₂ : Fin 5 → Fin 5 → ℤ) (i : Fin 5) : ℤ :=
  ∑ j : Fin 5, ∑ k : Fin 5, ∑ l : Fin 5, ∑ m : Fin 5, leviCivita5Int i j k l m * Z₁ j k * Z₂ l m
private theorem eps5Contract3_of_int (u v w : Fin 5 → ℤ) (i j : Fin 5) :
    eps5Contract3 (fun r ↦ (u r : ℝ)) (fun r ↦ (v r : ℝ)) (fun r ↦ (w r : ℝ)) i j =
      (eps5Contract3Int u v w i j : ℝ) := by
  rw [eps5Contract3_def, eps5Contract3Int]; simp only [leviCivita5_eq_int]; push_cast; rfl
private theorem eps5Contract22_of_int (Z₁ Z₂ : Fin 5 → Fin 5 → ℤ) (i : Fin 5) :
    eps5Contract22 (fun r s ↦ (Z₁ r s : ℝ)) (fun r s ↦ (Z₂ r s : ℝ)) i =
      (eps5Contract22Int Z₁ Z₂ i : ℝ) := by
  rw [eps5Contract22_def, eps5Contract22Int]; simp only [leviCivita5_eq_int]; push_cast; rfl
private theorem lg3_CI_CF_int : ∀ i : Fin 5, eps5Contract22Int
    (eps5Contract3Int (lg3Vec 0) (lg3Vec 1) (lg3Vec 2))
    (eps5Contract3Int (lg3Vec 4) (lg3Vec 5) (lg3Vec 3)) i = 16 * ![1, 2, 1, 1, 1] i := by decide
private theorem lg3_CI_DE_int : ∀ i : Fin 5, eps5Contract22Int
    (eps5Contract3Int (lg3Vec 0) (lg3Vec 2) (lg3Vec 3))
    (eps5Contract3Int (lg3Vec 4) (lg3Vec 5) (lg3Vec 1)) i = 16 * ![1, 2, 1, 1, 1] i := by decide
private theorem lg3_Z_int (a b c : Fin 6) :
    eps5Contract3 (lg3Facet5 (lg3Sub a)) (lg3Facet5 (lg3Sub b)) (lg3Facet5 (lg3Sub c)) =
      fun r s ↦ (eps5Contract3Int (lg3Vec a) (lg3Vec b) (lg3Vec c) r s : ℝ) :=
  funext fun r ↦ funext fun s ↦ by
    rw [lg3Facet5_sub, lg3Facet5_sub, lg3Facet5_sub, eps5Contract3_of_int]

/-- Both 5D Levi-Civita contractions `ε_{IJKLM} Z_C^{JK} Z_F^{LM}` and
`ε_{IJKLM} Z_D^{JK} Z_E^{LM}` yield `16 • (1, 2, 1, 1, 1)` in `(x₀, x₁, x₂, y₀, y₁)` order
(`CI3sL0`). -/
theorem lg3_leviCivita_numerator_covector :
    eps5Contract22 lg3ZC lg3ZF = (16 : ℝ) • lg3NumeratorCovector ∧
      eps5Contract22 lg3ZD lg3ZE = (16 : ℝ) • lg3NumeratorCovector := by
  rw [lg3ZC_def, lg3ZD_def, lg3ZE_def, lg3ZF_def,
    show lg3G = lg3Sub 0 from rfl, show lg3Site 0 = lg3Sub 1 from rfl,
    show lg3Site 1 = lg3Sub 2 from rfl, show lg3Site 2 = lg3Sub 3 from rfl,
    show lg3Edge12 = lg3Sub 4 from rfl, show lg3Edge23 = lg3Sub 5 from rfl,
    lg3_Z_int 0 1 2, lg3_Z_int 4 5 3, lg3_Z_int 0 2 3, lg3_Z_int 4 5 1]
  refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩ <;>
    [rw [eps5Contract22_of_int, lg3_CI_CF_int]; rw [eps5Contract22_of_int, lg3_CI_DE_int]] <;>
    (rw [lg3NumeratorCovector_def]; fin_cases i <;> norm_num)

/-- Contracting `lg3NumeratorCovector` with `Sum.elim x y` gives the exact numerator
`x 0 + 2 * x 1 + x 2 + y 0 + y 1 = q_{12} + q_{23} = q_G + q_2`. -/
theorem lg3NumeratorCovector_dot (x : Fin 3 → ℝ) (y : Fin 2 → ℝ) :
    dotLinear (lg3NumeratorCovector ∘ finSumFinEquiv (m := 3) (n := 2)) (Sum.elim x y) =
      x 0 + 2 * x 1 + x 2 + y 0 + y 1 := by
  rw [subgraphEnergy_sumElim_lg3, lg3NumeratorCovector_def]; simp only [Function.comp_apply]
  change (1 : ℝ) * x 0 + 2 * x 1 + 1 * x 2 + 1 * y 0 + 1 * y 1 = _; ring

theorem lg3Numerator_eq_sum_energies (x : Fin 3 → ℝ) (y : Fin 2 → ℝ) :
    dotLinear (lg3NumeratorCovector ∘ finSumFinEquiv (m := 3) (n := 2)) (Sum.elim x y) =
      subgraphEnergy lineGraph3 lg3Edge12 (Sum.elim x y) +
        subgraphEnergy lineGraph3 lg3Edge23 (Sum.elim x y) ∧
    dotLinear (lg3NumeratorCovector ∘ finSumFinEquiv (m := 3) (n := 2)) (Sum.elim x y) =
      subgraphEnergy lineGraph3 lg3G (Sum.elim x y) +
        subgraphEnergy lineGraph3 (lg3Site 1) (Sum.elim x y) := by
  rw [lg3NumeratorCovector_dot, subgraphEnergy_lg3Edge12, subgraphEnergy_lg3Edge23,
    subgraphEnergy_lg3G, subgraphEnergy_lg3Site_one]; exact ⟨by ring, by ring⟩

end LineGraph3AppendixA

section LineGraph3Triangulations

private noncomputable def e32 : Fin 3 ⊕ Fin 2 ≃ Fin 5 := finSumFinEquiv (m := 3) (n := 2)
private theorem intLin_fin32 (c : Fin 5 → ℤ) (W : Fin 3 ⊕ Fin 2 → ℝ) :
    intLin e32 c W = ((c 0 : ℝ) * W (Sum.inl 0) + (c 1 : ℝ) * W (Sum.inl 1) +
      (c 2 : ℝ) * W (Sum.inl 2) + (c 3 : ℝ) * W (Sum.inr 0) +
      (c 4 : ℝ) * W (Sum.inr 1)) / 2 := by
  simp only [intLin_apply, Fin.sum_univ_five, e32, finSum32_symm_val]; dsimp
private noncomputable def lg3Rays5 (h₀ h₁ h₂ h₃ h₄ : Graph (Fin 3) (Fin 2)) :
    (Fin 3 ⊕ Fin 2) → (Fin 3 ⊕ Fin 2 → ℝ) := fun
  | Sum.inl 0 => facetVec lineGraph3 h₀ | Sum.inl 1 => facetVec lineGraph3 h₁
  | Sum.inl 2 => facetVec lineGraph3 h₂ | Sum.inr 0 => facetVec lineGraph3 h₃
  | Sum.inr 1 => facetVec lineGraph3 h₄

/-- Simplicial-cone ray basis `Z_{A,1}` for `lineGraph3`
(`{lg3G, lg3Site 0, lg3Site 1, lg3Site 2, lg3Edge12}`). -/
noncomputable def lg3ZA1Rays : (Fin 3 ⊕ Fin 2) → (Fin 3 ⊕ Fin 2 → ℝ) :=
  lg3Rays5 lg3G (lg3Site 0) (lg3Site 1) (lg3Site 2) lg3Edge12
/-- Simplicial-cone ray basis `Z_{A,2}` for `lineGraph3`
(`{lg3G, lg3Site 0, lg3Site 1, lg3Site 2, lg3Edge23}`). -/
noncomputable def lg3ZA2Rays : (Fin 3 ⊕ Fin 2) → (Fin 3 ⊕ Fin 2 → ℝ) :=
  lg3Rays5 lg3G (lg3Site 0) (lg3Site 1) (lg3Site 2) lg3Edge23
/-- Simplicial-cone ray basis `Z_{B,1}` for `lineGraph3`
(`{lg3Edge12, lg3Edge23, lg3G, lg3Site 0, lg3Site 2}`). -/
noncomputable def lg3ZB1Rays : (Fin 3 ⊕ Fin 2) → (Fin 3 ⊕ Fin 2 → ℝ) :=
  lg3Rays5 lg3Edge12 lg3Edge23 lg3G (lg3Site 0) (lg3Site 2)
/-- Simplicial-cone ray basis `Z_{B,2}` for `lineGraph3`
(`{lg3Edge12, lg3Edge23, lg3Site 1, lg3Site 0, lg3Site 2}`). -/
noncomputable def lg3ZB2Rays : (Fin 3 ⊕ Fin 2) → (Fin 3 ⊕ Fin 2 → ℝ) :=
  lg3Rays5 lg3Edge12 lg3Edge23 (lg3Site 1) (lg3Site 0) (lg3Site 2)

private theorem lg3Vec_eq (k : Fin 6) :
    (fun idx ↦ (lg3Vec k (e32 idx) : ℝ)) = facetVec lineGraph3 (lg3Sub k) :=
  funext fun idx ↦ by simpa [lg3Facet5_def, e32] using (congrFun (lg3Facet5_sub k) (e32 idx)).symm
private def lg3Bound6Int : Fin 6 → Fin 5 → ℤ :=
  ![ ![0, 1, 1, 0, -1], ![1, 1, 0, -1, 0], ![1, -1, 0, 1, 0],
     ![-1, 1, 0, 1, 0], ![0, 1, -1, 0, 1], ![0, -1, 1, 0, 1] ]
private theorem lg3_dualCone_strict {W : Fin 3 ⊕ Fin 2 → ℝ} (hW : W ∈ dualCone lineGraph3)
    (hall : ∀ r : Fin 6, intLin e32 (lg3Bound6Int r) W ≠ 0) :
    ∀ r : Fin 6, 0 < intLin e32 (lg3Bound6Int r) W := by
  have ⟨_, hl⟩ := (mem_dualCone_iff lineGraph3 lineGraph3_noIso W).1 hW
  have h01 := hl 0 0 1 lineGraph3_isLink_zero; have h12 := hl 1 1 2 lineGraph3_isLink_one
  have ha0 := abs_le.1 h01.1; have ha1 := abs_le.1 h12.1
  intro r; refine lt_of_le_of_ne ?_ (hall r).symm
  rw [intLin_fin32]; fin_cases r <;> dsimp [lg3Bound6Int] <;> norm_num <;>
    linarith [h01.2, h12.2, ha0.1, ha0.2, ha1.1, ha1.2]

private theorem lg3_canonical_of_two_cones (idx : Fin 2 → Fin 5 → Fin 6)
    (d : Fin 2 → Fin 5 → Fin 5 → ℤ)
    (hdual : ∀ (j : Fin 2) (i k : Fin 5),
      (∑ m : Fin 5, d j i m * lg3Vec (idx j k) m) = if i = k then 2 else 0)
    (hrep : ∀ (j : Fin 2) (m n : Fin 5),
      (∑ i : Fin 5, d j i n * lg3Vec (idx j i) m) = if n = m then 2 else 0)
    (hdet : ∀ j, det5Int (fun k ↦ lg3Vec (idx j k)) = 4 ∨
      det5Int (fun k ↦ lg3Vec (idx j k)) = -4)
    (k_sep : Fin 3 ⊕ Fin 2) (hsep : ∀ m : Fin 5, d 1 (e32 k_sep) m = -d 0 (e32 k_sep) m)
    (bIdx : Fin 2 → Fin 5 → Fin 6)
    (hb : ∀ (j : Fin 2) (i : Fin 5), i ≠ e32 k_sep → d j i = lg3Bound6Int (bIdx j i))
    (hne_sep : 0 < ∑ m : Fin 5, d 0 (e32 k_sep) m ^ 2)
    {x : Fin 3 → ℝ} {y : Fin 2 → ℝ} (hx : ∀ s, 0 < x s) (hy : ∀ e, 0 < y e) :
    canonicalFunction lineGraph3 (Sum.elim x y) =
      (∏ k : Fin 5, subgraphEnergy lineGraph3 (lg3Sub (idx 0 k)) (Sum.elim x y))⁻¹ +
        (∏ k : Fin 5, subgraphEnergy lineGraph3 (lg3Sub (idx 1 k)) (Sum.elim x y))⁻¹ := by
  have hsep_neg W : intLin e32 (d 1 (e32 k_sep)) W = -intLin e32 (d 0 (e32 k_sep)) W := by
    simp only [intLin_apply, hsep, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, neg_div]
  rw [canonicalFunction_of_int_cones lineGraph3_edgeSet lineGraph3_noIso (Fintype.card_fin 2) e32
    (fun j k ↦ lg3Sub (idx j k)) (fun j k ↦ lg3Sub_le (idx j k)) (fun j k ↦ lg3Vec (idx j k)) d
    (fun j k i ↦ congrFun (lg3Vec_eq (idx j k)) i) hdual hrep
    (fun j ↦ by rw [det_intRays_fin5 e32]; rcases hdet j with h | h <;> rw [h] <;> norm_num)
    (fun j k hjk W hj hk ↦ by
      have h0 := hj (e32 k_sep); have h1 := hk (e32 k_sep); have hn := hsep_neg W
      fin_cases j <;> fin_cases k <;> dsimp at h0 h1 <;> first | exact absurd rfl hjk | linarith)
    (Fin.cons (d 0 (e32 k_sep)) lg3Bound6Int)
    (Fin.cases hne_sep (by decide : ∀ r : Fin 6, 0 < ∑ m, lg3Bound6Int r m ^ 2))
    (fun W hW hall ↦ by
      have hst := lg3_dualCone_strict hW fun r ↦ hall r.succ
      rcases lt_or_gt_of_ne (hall 0) with hlt | hgt
      · refine ⟨1, fun i ↦ ?_⟩; by_cases hi : i = e32 k_sep <;> [rw [hi, hsep_neg]; rw [hb 1 i hi]]
        exacts [neg_pos.2 hlt, hst _]
      · refine ⟨0, fun i ↦ ?_⟩; by_cases hi : i = e32 k_sep <;> [rw [hi]; rw [hb 0 i hi]]
        exacts [hgt, hst _]) hx hy, Fin.sum_univ_two]

/-- `Z_A`-triangulation of `canonicalFunction lineGraph3 (Sum.elim x y)` obtained by splitting
`dualCone lineGraph3` across the outer-intersection hyperplane `x₀ - x₂ - y₀ + y₁ = 0`. -/
theorem canonicalFunction_lineGraph3_ZA {x : Fin 3 → ℝ} {y : Fin 2 → ℝ}
    (hx : ∀ s, 0 < x s) (hy : ∀ e, 0 < y e) :
    canonicalFunction lineGraph3 (Sum.elim x y) =
      (1 / (subgraphEnergy lineGraph3 lg3G (Sum.elim x y) *
          subgraphEnergy lineGraph3 (lg3Site 1) (Sum.elim x y))) *
        (1 / (subgraphEnergy lineGraph3 (lg3Site 0) (Sum.elim x y) *
            subgraphEnergy lineGraph3 (lg3Site 2) (Sum.elim x y) *
            subgraphEnergy lineGraph3 lg3Edge12 (Sum.elim x y)) +
          1 / (subgraphEnergy lineGraph3 (lg3Site 0) (Sum.elim x y) *
            subgraphEnergy lineGraph3 (lg3Site 2) (Sum.elim x y) *
            subgraphEnergy lineGraph3 lg3Edge23 (Sum.elim x y))) := by
  let idx : Fin 2 → Fin 5 → Fin 6 := ![ ![0, 1, 2, 3, 4], ![0, 1, 2, 3, 5] ]
  let d : Fin 2 → Fin 5 → Fin 5 → ℤ :=
    ![ ![ ![0, 1, 1, 0, -1], ![1, -1, 0, 1, 0], ![-1, 1, 0, 1, 0],
          ![0, -1, 1, 0, 1], ![1, 0, -1, -1, 1] ],
       ![ ![1, 1, 0, -1, 0], ![1, -1, 0, 1, 0], ![0, 1, -1, 0, 1],
          ![0, -1, 1, 0, 1], ![-1, 0, 1, 1, -1] ] ]
  rw [lg3_canonical_of_two_cones idx d (by decide) (by decide) (by decide) (Sum.inr 1) (by decide)
    ![ ![0, 2, 3, 5, 0], ![1, 2, 4, 5, 0] ] (by decide) (by decide) hx hy]
  simp [idx, lg3Sub, Fin.prod_univ_five]; ring

/-- `Z_B`-triangulation of `canonicalFunction lineGraph3 (Sum.elim x y)` obtained by splitting
`dualCone lineGraph3` across the outer-intersection hyperplane `x₀ + x₂ - y₀ - y₁ = 0`. -/
theorem canonicalFunction_lineGraph3_ZB {x : Fin 3 → ℝ} {y : Fin 2 → ℝ}
    (hx : ∀ s, 0 < x s) (hy : ∀ e, 0 < y e) :
    canonicalFunction lineGraph3 (Sum.elim x y) =
      (1 / (subgraphEnergy lineGraph3 lg3Edge12 (Sum.elim x y) *
          subgraphEnergy lineGraph3 lg3Edge23 (Sum.elim x y))) *
        (1 / (subgraphEnergy lineGraph3 lg3G (Sum.elim x y) *
            subgraphEnergy lineGraph3 (lg3Site 0) (Sum.elim x y) *
            subgraphEnergy lineGraph3 (lg3Site 2) (Sum.elim x y)) +
          1 / (subgraphEnergy lineGraph3 (lg3Site 0) (Sum.elim x y) *
            subgraphEnergy lineGraph3 (lg3Site 1) (Sum.elim x y) *
            subgraphEnergy lineGraph3 (lg3Site 2) (Sum.elim x y))) := by
  let idx : Fin 2 → Fin 5 → Fin 6 := ![ ![4, 5, 0, 1, 3], ![4, 5, 2, 1, 3] ]
  let d : Fin 2 → Fin 5 → Fin 5 → ℤ :=
    ![ ![ ![0, 1, -1, 0, 1], ![-1, 1, 0, 1, 0], ![1, 0, 1, -1, -1],
          ![1, -1, 0, 1, 0], ![0, -1, 1, 0, 1] ],
       ![ ![1, 1, 0, -1, 0], ![0, 1, 1, 0, -1], ![-1, 0, -1, 1, 1],
          ![1, -1, 0, 1, 0], ![0, -1, 1, 0, 1] ] ]
  rw [lg3_canonical_of_two_cones idx d (by decide) (by decide) (by decide) (Sum.inl 2) (by decide)
    ![ ![4, 3, 0, 2, 5], ![1, 0, 0, 2, 5] ] (by decide) (by decide) hx hy]
  simp [idx, lg3Sub, Fin.prod_univ_five]; ring

/-- Exact unified rational wavefunction formula for `lineGraph3`: numerator
`x 0 + 2 * x 1 + x 2 + y 0 + y 1` over the product of all six subgraph energies. -/
theorem wavefunctionIntegrand_lineGraph3_eq_rational {x : Fin 3 → ℝ} {y : Fin 2 → ℝ}
    (hx : ∀ s, 0 < x s) (hy : ∀ e, 0 < y e) :
    wavefunctionIntegrand lineGraph3 x y =
      (x 0 + 2 * x 1 + x 2 + y 0 + y 1) /
        ((x 0 + x 1 + x 2) * (x 0 + y 0) * (x 1 + y 0 + y 1) * (x 2 + y 1) *
          (x 0 + x 1 + y 1) * (x 1 + x 2 + y 0)) := by
  rw [wavefunctionIntegrand_eq_canonicalFunction lineGraph3_edgeSet lineGraph3_noIso hx hy,
    canonicalFunction_lineGraph3_ZA hx hy, subgraphEnergy_lg3G, subgraphEnergy_lg3Site_zero,
    subgraphEnergy_lg3Site_one, subgraphEnergy_lg3Site_two, subgraphEnergy_lg3Edge12,
    subgraphEnergy_lg3Edge23]
  have := hx 0; have := hx 1; have := hx 2; have := hy 0; have := hy 1; field_simp; ring

/-- OFPT representation of the `lineGraph3` wavefunction integrand. -/
theorem wavefunctionIntegrand_lineGraph3_OFPT {x : Fin 3 → ℝ} {y : Fin 2 → ℝ}
    (hx : ∀ s, 0 < x s) (hy : ∀ e, 0 < y e) :
    wavefunctionIntegrand lineGraph3 x y =
      (1 / ((x 0 + x 1 + x 2) * (x 0 + y 0) * (x 1 + y 0 + y 1) * (x 2 + y 1))) *
        (1 / (x 0 + x 1 + y 1) + 1 / (x 1 + x 2 + y 0)) := by
  rw [wavefunctionIntegrand_lineGraph3_eq_rational hx hy]
  have := hx 0; have := hx 1; have := hx 2; have := hy 0; have := hy 1; field_simp; ring

/-- `Z_A`-triangulated representation of the `lineGraph3` wavefunction integrand. -/
theorem wavefunctionIntegrand_lineGraph3_ZA {x : Fin 3 → ℝ} {y : Fin 2 → ℝ}
    (hx : ∀ s, 0 < x s) (hy : ∀ e, 0 < y e) :
    wavefunctionIntegrand lineGraph3 x y =
      (1 / ((x 0 + x 1 + x 2) * (x 1 + y 0 + y 1))) *
        (1 / ((x 0 + y 0) * (x 2 + y 1) * (x 0 + x 1 + y 1)) +
          1 / ((x 0 + y 0) * (x 2 + y 1) * (x 1 + x 2 + y 0))) := by
  rw [wavefunctionIntegrand_eq_canonicalFunction lineGraph3_edgeSet lineGraph3_noIso hx hy,
    canonicalFunction_lineGraph3_ZA hx hy, subgraphEnergy_lg3G, subgraphEnergy_lg3Site_zero,
    subgraphEnergy_lg3Site_one, subgraphEnergy_lg3Site_two, subgraphEnergy_lg3Edge12,
    subgraphEnergy_lg3Edge23]

/-- `Z_B`-triangulated representation of the `lineGraph3` wavefunction integrand. -/
theorem wavefunctionIntegrand_lineGraph3_ZB {x : Fin 3 → ℝ} {y : Fin 2 → ℝ}
    (hx : ∀ s, 0 < x s) (hy : ∀ e, 0 < y e) :
    wavefunctionIntegrand lineGraph3 x y =
      (1 / ((x 0 + x 1 + y 1) * (x 1 + x 2 + y 0))) *
        (1 / ((x 0 + x 1 + x 2) * (x 0 + y 0) * (x 2 + y 1)) +
          1 / ((x 0 + y 0) * (x 1 + y 0 + y 1) * (x 2 + y 1))) := by
  rw [wavefunctionIntegrand_eq_canonicalFunction lineGraph3_edgeSet lineGraph3_noIso hx hy,
    canonicalFunction_lineGraph3_ZB hx hy, subgraphEnergy_lg3G, subgraphEnergy_lg3Site_zero,
    subgraphEnergy_lg3Site_one, subgraphEnergy_lg3Site_two, subgraphEnergy_lg3Edge12,
    subgraphEnergy_lg3Edge23]

end LineGraph3Triangulations

section BananaGraph1AppendixB

/-- The full one-loop two-site banana graph `bananaGraph 1` as a connected subgraph of itself. -/
def ban1G : Graph (Fin 2) (Fin 2) := bananaGraph 1
/-- Single-site edgeless subgraph `{s}` of `bananaGraph 1`. -/
def ban1Site (s : Fin 2) : Graph (Fin 2) (Fin 2) := Graph.noEdge {s} (Fin 2)
/-- Single-edge connected subgraph of `bananaGraph 1` obtained by deleting edge `e`. -/
def ban1Edge (e : Fin 2) : Graph (Fin 2) (Fin 2) := (bananaGraph 1).deleteEdges {e}

theorem ban1G_def : ban1G = bananaGraph 1 := by unfold ban1G; rfl
theorem ban1Site_def (s : Fin 2) : ban1Site s = Graph.noEdge {s} (Fin 2) := by rfl
theorem ban1Edge_def (e : Fin 2) : ban1Edge e = (bananaGraph 1).deleteEdges {e} := by rfl

private theorem ban1_isLink (e : Fin 2) : (bananaGraph 1).IsLink e 0 1 := by
  rw [bananaGraph_def, mkGraph_isLink]; exact Or.inl ⟨rfl, rfl⟩
private theorem ban1_isLink_iff (e u v : Fin 2) :
    (bananaGraph 1).IsLink e u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
  rw [bananaGraph_def, mkGraph_isLink]

theorem bananaGraph1_connected : (bananaGraph 1).Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨0, by simp [bananaGraph_def]⟩, fun x y _ _ ↦ ?_⟩
  fin_cases x <;> fin_cases y <;> first
    | exact Graph.Reachable.refl (by simp [bananaGraph_def])
    | exact (ban1_isLink 0).reachable | exact (ban1_isLink 0).symm.reachable

theorem ban1G_le : ban1G ≤ bananaGraph 1 := by rw [ban1G_def]
theorem ban1G_connected : ban1G.Connected := ban1G_def ▸ bananaGraph1_connected
theorem ban1Site_le (s : Fin 2) : ban1Site s ≤ bananaGraph 1 := by
  rw [ban1Site_def, Graph.noEdge_le_iff]; simp [bananaGraph_def]
theorem ban1Site_connected (s : Fin 2) : (ban1Site s).Connected :=
  ban1Site_def s ▸ Graph.connected_of_vertexSet_eq_singleton rfl
theorem ban1Edge_le (e : Fin 2) : ban1Edge e ≤ bananaGraph 1 :=
  ban1Edge_def e ▸ Graph.deleteEdges_le
private theorem ban1G_vertexSet : V(ban1G) = Set.univ := by rw [ban1G_def, bananaGraph_def]; simp
private theorem ban1G_edgeSet : E(ban1G) = Set.univ := by rw [ban1G_def, bananaGraph_def]; simp
private theorem ban1Site_vertexSet (s : Fin 2) : V(ban1Site s) = {s} := by rw [ban1Site_def]; simp
private theorem ban1Site_edgeSet (s : Fin 2) : E(ban1Site s) = ∅ := by rw [ban1Site_def]; simp
private theorem ban1Edge_vertexSet (e : Fin 2) : V(ban1Edge e) = Set.univ := by
  rw [ban1Edge_def, Graph.vertexSet_deleteEdges, bananaGraph_def]; simp
private theorem ban1Edge_edgeSet (e : Fin 2) : E(ban1Edge e) = {e + 1} := by
  ext a; rw [ban1Edge_def, Graph.edgeSet_deleteEdges, bananaGraph_def, mkGraph_edgeSet]
  fin_cases e <;> fin_cases a <;> simp
theorem ban1Edge_connected (e : Fin 2) : (ban1Edge e).Connected := by
  rw [Graph.connected_iff_forall_reachable]
  have hl : (ban1Edge e).IsLink (e + 1) 0 1 := by
    rw [ban1Edge_def, Graph.deleteEdges_isLink]
    exact ⟨ban1_isLink _, by rw [Set.mem_singleton_iff]; fin_cases e <;> decide⟩
  refine ⟨⟨0, by simp [ban1Edge_vertexSet]⟩, fun x y hx _ ↦ ?_⟩
  fin_cases x <;> fin_cases y <;> first
    | exact Graph.Reachable.refl hx | exact hl.reachable | exact hl.symm.reachable

/-- Classification of all connected subgraphs of `bananaGraph 1`: there are exactly `5` connected
subgraphs (`ban1G`, the two single-site graphs, and the two single-edge graphs). -/
theorem bananaGraph1_connected_subgraph_iff (H : Graph (Fin 2) (Fin 2)) :
    H ≤ bananaGraph 1 ∧ H.Connected ↔
      H ∈ ({ban1G, ban1Site 0, ban1Site 1, ban1Edge 0, ban1Edge 1} :
        Set (Graph (Fin 2) (Fin 2))) := by
  refine ⟨fun ⟨hHG, hconn⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hmk {G' : Graph (Fin 2) (Fin 2)} (hle : G' ≤ bananaGraph 1) :
        V(H) = V(G') → E(H) = E(G') → H = G' := (Graph.Compatible.of_le_le hHG hle).ext
    have hsite (s : Fin 2) (hV : V(H) = {s}) : H = ban1Site s := ban1Site_def s ▸
      eq_noEdge_of_vertexSet_singleton hHG (ban1Site_def s ▸ ban1Site_le s)
        (bananaGraph_loopless 1) hV
    by_cases h0 : (0 : Fin 2) ∈ V(H) <;> by_cases h1 : (1 : Fin 2) ∈ V(H)
    · have hV : V(H) = Set.univ := by ext s; fin_cases s <;> simp [h0, h1]
      by_cases he0 : (0 : Fin 2) ∈ E(H) <;> by_cases he1 : (1 : Fin 2) ∈ E(H)
      · rw [hmk ban1G_le (hV.trans ban1G_vertexSet.symm)
          (by rw [ban1G_edgeSet]; ext e; fin_cases e <;> simp [he0, he1])]; simp
      · rw [hmk (ban1Edge_le 1) (hV.trans (ban1Edge_vertexSet 1).symm)
          (by rw [ban1Edge_edgeSet]; ext e; fin_cases e <;> simp [he0, he1])]; simp
      · rw [hmk (ban1Edge_le 0) (hV.trans (ban1Edge_vertexSet 0).symm)
          (by rw [ban1Edge_edgeSet]; ext e; fin_cases e <;> simp [he0, he1])]; simp
      · obtain ⟨w⟩ := (Graph.reachable_def.1 (hconn.reachable h0 h1)).2
        cases w with | @cons _ _ _ e h _ => have := h.edge_mem; fin_cases e <;> contradiction
    · rw [hsite 0 (by ext s; fin_cases s <;> simp [h0, h1])]; simp
    · rw [hsite 1 (by ext s; fin_cases s <;> simp [h0, h1])]; simp
    · exfalso; obtain ⟨s, _⟩ := hconn.nonempty; fin_cases s <;> simp_all
  · rcases h with rfl | rfl | rfl | rfl | h
    exacts [⟨ban1G_le, ban1G_connected⟩, ⟨ban1Site_le 0, ban1Site_connected 0⟩,
      ⟨ban1Site_le 1, ban1Site_connected 1⟩, ⟨ban1Edge_le 0, ban1Edge_connected 0⟩,
      Set.mem_singleton_iff.1 h ▸ ⟨ban1Edge_le 1, ban1Edge_connected 1⟩]

/-- The one-loop two-site banana graph has exactly `5` connected subgraphs. -/
theorem connectedSubgraphCount_bananaGraph1 : connectedSubgraphCount (bananaGraph 1) = 5 := by
  let f : Fin 5 → Graph (Fin 2) (Fin 2) := ![ban1G, ban1Site 0, ban1Site 1, ban1Edge 0, ban1Edge 1]
  have hset : {H : Graph (Fin 2) (Fin 2) | H ≤ bananaGraph 1 ∧ H.Connected} = Set.range f := by
    ext H; rw [Set.mem_ofPred_eq, bananaGraph1_connected_subgraph_iff, Set.mem_range]
    refine ⟨?_, fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [f]⟩
    rintro (rfl | rfl | rfl | rfl | h)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, (Set.mem_singleton_iff.1 h).symm⟩]
  have hinj : Function.Injective f := fun i j h ↦ by
    have hV s : s ∈ V(f i) ↔ s ∈ V(f j) := by rw [h]
    have hE e : e ∈ E(f i) ↔ e ∈ E(f j) := by rw [h]
    fin_cases i <;> fin_cases j <;> first | rfl |
      (have := hV 0; have := hV 1; have := hE 0; have := hE 1
       simp [f, ban1G_vertexSet, ban1G_edgeSet, ban1Site_vertexSet,
         ban1Edge_vertexSet, ban1Edge_edgeSet] at *)
  rw [connectedSubgraphCount_def, hset, Set.ncard_range_of_injective hinj,
    Nat.card_eq_fintype_card, Fintype.card_fin]

theorem numeratorDegree_bananaGraph1 : numeratorDegree (bananaGraph 1) = 1 := by
  rw [numeratorDegree_def, connectedSubgraphCount_bananaGraph1]; norm_num
theorem numeratorDOF_bananaGraph1 : numeratorDOF (bananaGraph 1) = 3 := by
  rw [numeratorDOF_def, numeratorDegree_bananaGraph1]; decide

theorem facetVec_ban1G : facetVec (bananaGraph 1) ban1G = Sum.elim ![1, 1] ![0, 0] := by
  classical
  ext (s | e) <;> [fin_cases s; fin_cases e] <;>
    simp [facetVec_inr_of_mem, ban1G_def, bananaGraph_def]
private theorem facetVec_ban1Site (s : Fin 2) (a : Fin 2 → ℝ)
    (ha : ∀ t, a t = if t = s then 1 else 0) :
    facetVec (bananaGraph 1) (ban1Site s) = Sum.elim a ![1, 1] := by
  classical
  ext (t | e); · simp [ban1Site_def, ha t]
  rw [facetVec_inr_of_isLink (H := ban1Site s) (ban1_isLink e) (by simp [ban1Site_def])]
  fin_cases s <;> fin_cases e <;> simp [ban1Site_def]
theorem facetVec_ban1Site_zero :
    facetVec (bananaGraph 1) (ban1Site 0) = Sum.elim ![1, 0] ![1, 1] :=
  facetVec_ban1Site 0 _ fun t ↦ by fin_cases t <;> simp
theorem facetVec_ban1Site_one :
    facetVec (bananaGraph 1) (ban1Site 1) = Sum.elim ![0, 1] ![1, 1] :=
  facetVec_ban1Site 1 _ fun t ↦ by fin_cases t <;> simp
private theorem facetVec_ban1Edge (e : Fin 2) (b : Fin 2 → ℝ) (hb : b e = 2)
    (hb' : b (e + 1) = 0) : facetVec (bananaGraph 1) (ban1Edge e) = Sum.elim ![1, 1] b := by
  classical
  ext (s | f); · fin_cases s <;> dsimp <;> simp [ban1Edge_vertexSet]
  rcases (by fin_cases e <;> fin_cases f <;> decide : f = e ∨ f = e + 1) with rfl | rfl
  · rw [facetVec_inr_of_isLink (H := ban1Edge f) (ban1_isLink f)
      (by rw [ban1Edge_edgeSet, Set.mem_singleton_iff]; fin_cases f <;> decide)]
    simp [ban1Edge_vertexSet, hb]; norm_num
  · rw [facetVec_inr_of_mem _ _ (by rw [ban1Edge_edgeSet]; simp)]; simp [hb']
theorem facetVec_ban1Edge_zero :
    facetVec (bananaGraph 1) (ban1Edge 0) = Sum.elim ![1, 1] ![2, 0] :=
  facetVec_ban1Edge 0 _ rfl rfl
theorem facetVec_ban1Edge_one :
    facetVec (bananaGraph 1) (ban1Edge 1) = Sum.elim ![1, 1] ![0, 2] :=
  facetVec_ban1Edge 1 _ rfl rfl

/-- Linear facet relation for `bananaGraph 1` (`fig:Zeros1L2s`):
`W^{(G)} + W^{(1)} + W^{(2)} = W^{(e₁)} + W^{(e₂)} = 2 • 1`. -/
theorem bananaGraph1_facetVec_relation :
    facetVec (bananaGraph 1) ban1G + facetVec (bananaGraph 1) (ban1Site 0) +
        facetVec (bananaGraph 1) (ban1Site 1) =
      facetVec (bananaGraph 1) (ban1Edge 0) + facetVec (bananaGraph 1) (ban1Edge 1) ∧
    facetVec (bananaGraph 1) (ban1Edge 0) + facetVec (bananaGraph 1) (ban1Edge 1) =
      (2 : ℝ) • (1 : Fin 2 ⊕ Fin 2 → ℝ) := by
  refine ⟨?_, ?_⟩ <;> ext (s | e) <;> [fin_cases s; fin_cases e; fin_cases s; fin_cases e] <;>
    simp [facetVec_ban1G, facetVec_ban1Site_zero, facetVec_ban1Site_one,
      facetVec_ban1Edge_zero, facetVec_ban1Edge_one] <;> norm_num

private theorem sum_fin11 (f : Fin (1 + 1) → ℝ) : (∑ e : Fin (1 + 1), f e) = f 0 + f 1 :=
  Fin.sum_univ_two f
private theorem ban1_energy_eq {H : Graph (Fin 2) (Fin 2)} {a b : Fin 2 → ℝ}
    (h : facetVec (bananaGraph 1) H = Sum.elim a b) (x y : Fin 2 → ℝ) :
    subgraphEnergy (bananaGraph 1) H (Sum.elim x y) =
      a 0 * x 0 + a 1 * x 1 + b 0 * y 0 + b 1 * y 1 := by
  simp only [subgraphEnergy_eq_facetCovector, facetCovector_apply, h, dotLinear_apply,
    Fintype.sum_sum_type, sum_fin11, Sum.elim_inl, Sum.elim_inr]; ring
theorem subgraphEnergy_ban1G (x y : Fin 2 → ℝ) :
    subgraphEnergy (bananaGraph 1) ban1G (Sum.elim x y) = x 0 + x 1 := by
  simp [ban1_energy_eq facetVec_ban1G]
theorem subgraphEnergy_ban1Site_zero (x y : Fin 2 → ℝ) :
    subgraphEnergy (bananaGraph 1) (ban1Site 0) (Sum.elim x y) = x 0 + y 0 + y 1 := by
  simp [ban1_energy_eq facetVec_ban1Site_zero]
theorem subgraphEnergy_ban1Site_one (x y : Fin 2 → ℝ) :
    subgraphEnergy (bananaGraph 1) (ban1Site 1) (Sum.elim x y) = x 1 + y 0 + y 1 := by
  simp [ban1_energy_eq facetVec_ban1Site_one]
theorem subgraphEnergy_ban1Edge_zero (x y : Fin 2 → ℝ) :
    subgraphEnergy (bananaGraph 1) (ban1Edge 0) (Sum.elim x y) = x 0 + x 1 + 2 * y 0 := by
  simp [ban1_energy_eq facetVec_ban1Edge_zero]
theorem subgraphEnergy_ban1Edge_one (x y : Fin 2 → ℝ) :
    subgraphEnergy (bananaGraph 1) (ban1Edge 1) (Sum.elim x y) = x 0 + x 1 + 2 * y 1 := by
  simp [ban1_energy_eq facetVec_ban1Edge_one]

/-- The six polytope vertices of `bananaGraph 1`. -/
theorem polytopeVertices_bananaGraph1 :
    polytopeVertices (bananaGraph 1) =
      {edgeMidVertex 0 0 1, edgeEndVertex 0 0 1, edgeEndVertex 0 1 0,
       edgeMidVertex 1 0 1, edgeEndVertex 1 0 1, edgeEndVertex 1 1 0} := by
  ext z; rw [mem_polytopeVertices_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨e, u, v, hl, rfl | rfl⟩ <;> rw [ban1_isLink_iff] at hl <;>
      fin_cases e <;> rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [edgeMidVertex_comm]
  · rintro (rfl | rfl | rfl | rfl | rfl | h)
    exacts [⟨0, 0, 1, ban1_isLink 0, Or.inl rfl⟩, ⟨0, 0, 1, ban1_isLink 0, Or.inr rfl⟩,
      ⟨0, 1, 0, (ban1_isLink 0).symm, Or.inr rfl⟩, ⟨1, 0, 1, ban1_isLink 1, Or.inl rfl⟩,
      ⟨1, 0, 1, ban1_isLink 1, Or.inr rfl⟩,
      Set.mem_singleton_iff.1 h ▸ ⟨1, 1, 0, (ban1_isLink 1).symm, Or.inr rfl⟩]

private theorem ban1_unique_mid {n : ℕ} {F : Fin n → Graph (Fin 2) (Fin 2)}
    (hFG : ∀ i, F i ≤ bananaGraph 1) {e : Fin 2} (i₀ : Fin n) (h0 : e ∈ E(F i₀))
    (hu : ∀ i, e ∈ E(F i) → i = i₀) :
    ∃! i : Fin n, IsMarked (bananaGraph 1) (F i) (edgeMidVertex e 0 1) :=
  ⟨i₀, (isMarked_edgeMidVertex_iff (hFG i₀) (ban1_isLink e)).2 h0,
    fun i hi ↦ hu i ((isMarked_edgeMidVertex_iff (hFG i) (ban1_isLink e)).1 hi)⟩
private theorem ban1_unique_end {n : ℕ} {F : Fin n → Graph (Fin 2) (Fin 2)}
    (hFG : ∀ i, F i ≤ bananaGraph 1) {e u v : Fin 2} (hl : (bananaGraph 1).IsLink e u v)
    (i₀ : Fin n) (h0 : e ∉ E(F i₀) ∧ u ∈ V(F i₀)) (hu : ∀ i, e ∉ E(F i) ∧ u ∈ V(F i) → i = i₀) :
    ∃! i : Fin n, IsMarked (bananaGraph 1) (F i) (edgeEndVertex e u v) :=
  ⟨i₀, (isMarked_edgeEndVertex_iff (hFG i₀) hl).2 h0,
    fun i hi ↦ hu i ((isMarked_edgeEndVertex_iff (hFG i) hl).1 hi)⟩

/-- Every polytope vertex of `bananaGraph 1` is marked by a unique site-side facet in
`![ban1G, ban1Site 0, ban1Site 1]` (`fig:Zeros1L2s`). -/
theorem bananaGraph1_complementary_sites :
    ∀ z ∈ polytopeVertices (bananaGraph 1),
      ∃! i : Fin 3, IsMarked (bananaGraph 1) (![ban1G, ban1Site 0, ban1Site 1] i) z := by
  intro z hz; rw [polytopeVertices_bananaGraph1] at hz
  have hFG : ∀ i : Fin 3,
      (![ban1G, ban1Site 0, ban1Site 1] : Fin 3 → Graph (Fin 2) (Fin 2)) i ≤ bananaGraph 1 :=
    forall_fin3.2 ⟨ban1G_le, ban1Site_le 0, ban1Site_le 1⟩
  have hmid (e : Fin 2) := ban1_unique_mid (e := e) hFG 0 (by simp [ban1G_edgeSet])
    fun i hi ↦ by fin_cases i <;> simp [ban1Site_edgeSet] at hi ⊢
  have hend0 (e : Fin 2) := ban1_unique_end hFG (ban1_isLink e) 1
    (by simp [ban1Site_edgeSet, ban1Site_vertexSet])
    fun i hi ↦ by fin_cases i <;> simp [ban1G_edgeSet, ban1Site_vertexSet] at hi ⊢
  have hend1 (e : Fin 2) := ban1_unique_end hFG (ban1_isLink e).symm 2
    (by simp [ban1Site_edgeSet, ban1Site_vertexSet])
    fun i hi ↦ by fin_cases i <;> simp [ban1G_edgeSet, ban1Site_vertexSet] at hi ⊢
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [hmid 0, hend0 0, hend1 0, hmid 1, hend0 1, hend1 1]

/-- Every polytope vertex of `bananaGraph 1` is marked by a unique edge-side facet in
`![ban1Edge 0, ban1Edge 1]` (`fig:Zeros1L2s`). -/
theorem bananaGraph1_complementary_edges :
    ∀ z ∈ polytopeVertices (bananaGraph 1),
      ∃! i : Fin 2, IsMarked (bananaGraph 1) (![ban1Edge 0, ban1Edge 1] i) z := by
  intro z hz; rw [polytopeVertices_bananaGraph1] at hz
  have hFG : ∀ i : Fin 2,
      (![ban1Edge 0, ban1Edge 1] : Fin 2 → Graph (Fin 2) (Fin 2)) i ≤ bananaGraph 1 :=
    Fin.forall_fin_two.2 ⟨ban1Edge_le 0, ban1Edge_le 1⟩
  have hmid (e : Fin 2) := ban1_unique_mid (e := e) hFG (e + 1)
    (by fin_cases e <;> simp [ban1Edge_edgeSet])
    fun i hi ↦ by fin_cases e <;> fin_cases i <;> simp [ban1Edge_edgeSet] at hi ⊢
  have hend (e u v : Fin 2) (hl : (bananaGraph 1).IsLink e u v) := ban1_unique_end hFG hl e
    (by fin_cases e <;> simp [ban1Edge_edgeSet, ban1Edge_vertexSet])
    fun i hi ↦ by fin_cases e <;> fin_cases i <;> simp [ban1Edge_edgeSet] at hi ⊢
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [hmid 0, hend 0 0 1 (ban1_isLink 0), hend 0 1 0 (ban1_isLink 0).symm,
    hmid 1, hend 1 0 1 (ban1_isLink 1), hend 1 1 0 (ban1_isLink 1).symm]

theorem interFaceVertices_ban1_sites :
    interFaceVertices (bananaGraph 1) ![ban1G, ban1Site 0, ban1Site 1] = ∅ :=
  interFaceVertices_eq_empty_of_forall_exists_isMarked fun z hz ↦
    (bananaGraph1_complementary_sites z hz).exists
theorem interFaceVertices_ban1_edges :
    interFaceVertices (bananaGraph 1) ![ban1Edge 0, ban1Edge 1] = ∅ :=
  interFaceVertices_eq_empty_of_forall_exists_isMarked fun z hz ↦
    (bananaGraph1_complementary_edges z hz).exists

private theorem ban1_edgeSet : E(bananaGraph 1) = Set.univ := by rw [bananaGraph_def]; simp
private theorem ban1_noIso : ∀ s : Fin 2, ∃ e, (bananaGraph 1).Inc e s :=
  exists_inc_of_connected_of_nonempty_edge bananaGraph1_connected
    (by rw [bananaGraph_def]; simp) ban1_edgeSet ⟨0⟩
private noncomputable def e22 : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv (m := 2) (n := 2)
private theorem finSum22_symm_val (i : Fin 4) :
    e22.symm i = ![Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1] i := by fin_cases i <;> rfl
private theorem intLin_fin22 (c : Fin 4 → ℤ) (W : Fin 2 ⊕ Fin 2 → ℝ) :
    intLin e22 c W = ((c 0 : ℝ) * W (Sum.inl 0) + (c 1 : ℝ) * W (Sum.inl 1) +
      (c 2 : ℝ) * W (Sum.inr 0) + (c 3 : ℝ) * W (Sum.inr 1)) / 2 := by
  simp only [intLin_apply, Fin.sum_univ_four, finSum22_symm_val]; dsimp
private noncomputable def ban1Sub : Fin 5 → Graph (Fin 2) (Fin 2) :=
  ![ban1G, ban1Site 0, ban1Site 1, ban1Edge 0, ban1Edge 1]
private def ban1Vec : Fin 5 → Fin 4 → ℤ :=
  ![ ![1, 1, 0, 0], ![1, 0, 1, 1], ![0, 1, 1, 1], ![1, 1, 2, 0], ![1, 1, 0, 2] ]
private theorem ban1Sub_le (k : Fin 5) : ban1Sub k ≤ bananaGraph 1 := by
  fin_cases k; exacts [ban1G_le, ban1Site_le 0, ban1Site_le 1, ban1Edge_le 0, ban1Edge_le 1]
private theorem ban1Vec_eq (k : Fin 5) :
    (fun idx ↦ (ban1Vec k (e22 idx) : ℝ)) = facetVec (bananaGraph 1) (ban1Sub k) := by
  ext idx; generalize hi : e22 idx = i
  rw [← e22.symm_apply_apply idx, hi, finSum22_symm_val]
  fin_cases k <;> fin_cases i <;>
    simp [ban1Vec, ban1Sub, facetVec_ban1G, facetVec_ban1Site_zero,
      facetVec_ban1Site_one, facetVec_ban1Edge_zero, facetVec_ban1Edge_one]

private theorem ban1_canonical_of_cones {nCones M : ℕ} (idx : Fin nCones → Fin 4 → Fin 5)
    (d : Fin nCones → Fin 4 → Fin 4 → ℤ)
    (hdual : ∀ j i k, (∑ m : Fin 4, d j i m * ban1Vec (idx j k) m) = if i = k then 2 else 0)
    (hrep : ∀ j m n, (∑ i : Fin 4, d j i n * ban1Vec (idx j i) m) = if n = m then 2 else 0)
    (hdet : ∀ j, det4Formula (fun k ↦ ban1Vec (idx j k)) = 4 ∨
      det4Formula (fun k ↦ ban1Vec (idx j k)) = -4)
    (hdisj : Pairwise fun j k ↦ ∀ W,
      (∀ i : Fin 4, 0 < intLin e22 (d j i) W) → (∀ i : Fin 4, 0 < intLin e22 (d k i) W) → False)
    (ψc : Fin M → Fin 4 → ℤ) (hψne : ∀ r, 0 < ∑ m : Fin 4, ψc r m ^ 2)
    (hcov : ∀ W ∈ dualCone (bananaGraph 1), (∀ r, intLin e22 (ψc r) W ≠ 0) →
      ∃ j, ∀ i : Fin 4, 0 < intLin e22 (d j i) W)
    {x y : Fin 2 → ℝ} (hx : ∀ s, 0 < x s) (hy : ∀ e, 0 < y e) :
    canonicalFunction (bananaGraph 1) (Sum.elim x y) = ∑ j : Fin nCones,
      (∏ k : Fin 4, subgraphEnergy (bananaGraph 1) (ban1Sub (idx j k)) (Sum.elim x y))⁻¹ :=
  canonicalFunction_of_int_cones ban1_edgeSet ban1_noIso (Fintype.card_fin 2) e22
    (fun j k ↦ ban1Sub (idx j k)) (fun j k ↦ ban1Sub_le (idx j k))
    (fun j k ↦ ban1Vec (idx j k)) d (fun j k i ↦ congrFun (ban1Vec_eq (idx j k)) i) hdual hrep
    (fun j ↦ by rw [det_intRays_fin4]; rcases hdet j with h | h <;> rw [h] <;> norm_num)
    hdisj ψc hψne hcov hx hy

private def ban1Bound6Int : Fin 6 → Fin 4 → ℤ :=
  ![ ![1, 1, -1, 0], ![1, -1, 1, 0], ![-1, 1, 1, 0],
     ![1, 1, 0, -1], ![1, -1, 0, 1], ![-1, 1, 0, 1] ]
private theorem ban1_dualCone_strict {W : Fin 2 ⊕ Fin 2 → ℝ} (hW : W ∈ dualCone (bananaGraph 1))
    (hall : ∀ r : Fin 6, intLin e22 (ban1Bound6Int r) W ≠ 0) :
    ∀ r : Fin 6, 0 < intLin e22 (ban1Bound6Int r) W := by
  have ⟨_, hl⟩ := (mem_dualCone_iff (bananaGraph 1) ban1_noIso W).1 hW
  have h0 := hl 0 0 1 (ban1_isLink 0); have h1 := hl 1 0 1 (ban1_isLink 1)
  have ha0 := abs_le.1 h0.1; have ha1 := abs_le.1 h1.1
  intro r; refine lt_of_le_of_ne ?_ (hall r).symm
  rw [intLin_fin22]; fin_cases r <;> dsimp [ban1Bound6Int] <;> norm_num <;>
    linarith [h0.2, h1.2, ha0.1, ha0.2, ha1.1, ha1.2]

private def ban1OFPT_idx : Fin 2 → Fin 4 → Fin 5 := ![ ![0, 1, 2, 3], ![0, 1, 2, 4] ]
private def ban1OFPT_d : Fin 2 → Fin 4 → Fin 4 → ℤ :=
  ![ ![ ![1, 1, -1, 0], ![1, -1, 0, 1], ![-1, 1, 0, 1], ![0, 0, 1, -1] ],
     ![ ![1, 1, 0, -1], ![1, -1, 1, 0], ![-1, 1, 1, 0], ![0, 0, -1, 1] ] ]

/-- OFPT representation of the canonical function for `bananaGraph 1` (`eq:cf1L2sOFPT`),
obtained by triangulating `dualCone (bananaGraph 1)` along `y₀ = y₁`. -/
theorem canonicalFunction_bananaGraph1_OFPT {x y : Fin 2 → ℝ}
    (hx : ∀ s, 0 < x s) (hy : ∀ e, 0 < y e) :
    canonicalFunction (bananaGraph 1) (Sum.elim x y) =
      ((subgraphEnergy (bananaGraph 1) (ban1Edge 0) (Sum.elim x y))⁻¹ +
        (subgraphEnergy (bananaGraph 1) (ban1Edge 1) (Sum.elim x y))⁻¹) /
        (subgraphEnergy (bananaGraph 1) ban1G (Sum.elim x y) *
          subgraphEnergy (bananaGraph 1) (ban1Site 0) (Sum.elim x y) *
          subgraphEnergy (bananaGraph 1) (ban1Site 1) (Sum.elim x y)) := by
  rw [ban1_canonical_of_cones ban1OFPT_idx ban1OFPT_d (by decide) (by decide) (by decide)
    (fun j k hjk W hj hk ↦ by
      have h0 := hj 3; have h1' := hk 3
      fin_cases j <;> fin_cases k <;> simp [intLin_fin22, ban1OFPT_d] at h0 h1' <;>
        first | exact absurd rfl hjk | linarith)
    (Fin.cons ![0, 0, 1, -1] ban1Bound6Int) (by decide) (fun W hW hall ↦ by
      have hst := ban1_dualCone_strict hW fun r ↦ hall r.succ
      rcases lt_or_gt_of_ne (hall 0) with hlt | hgt
      · exact ⟨1, fun i ↦ by fin_cases i; exacts [hst 3, hst 1, hst 2,
          (by simp [intLin_fin22, ban1OFPT_d] at hlt ⊢; linarith)]⟩
      · exact ⟨0, fun i ↦ by fin_cases i; exacts [hst 0, hst 4, hst 5, hgt]⟩) hx hy,
    Fin.sum_univ_two]
  simp [ban1OFPT_idx, ban1Sub, Fin.prod_univ_four]; ring

/-- OFPT representation of the `bananaGraph 1` wavefunction integrand (`eq:cf1L2sOFPT`). -/
theorem wavefunctionIntegrand_bananaGraph1_OFPT {x y : Fin 2 → ℝ}
    (hx : ∀ s, 0 < x s) (hy : ∀ e, 0 < y e) :
    wavefunctionIntegrand (bananaGraph 1) x y =
      ((x 0 + x 1 + 2 * y 0)⁻¹ + (x 0 + x 1 + 2 * y 1)⁻¹) /
        ((x 0 + x 1) * (x 0 + y 0 + y 1) * (x 1 + y 0 + y 1)) := by
  rw [wavefunctionIntegrand_eq_canonicalFunction ban1_edgeSet ban1_noIso hx hy,
    canonicalFunction_bananaGraph1_OFPT hx hy, subgraphEnergy_ban1G, subgraphEnergy_ban1Site_zero,
    subgraphEnergy_ban1Site_one, subgraphEnergy_ban1Edge_zero, subgraphEnergy_ban1Edge_one]

private def ban1CR_idx : Fin 3 → Fin 4 → Fin 5 :=
  ![ ![3, 4, 0, 1], ![3, 4, 1, 2], ![3, 4, 2, 0] ]
private def ban1CR_d : Fin 3 → Fin 4 → Fin 4 → ℤ :=
  ![ ![ ![-1, 1, 1, 0], ![-1, 1, 0, 1], ![2, 0, -1, -1], ![2, -2, 0, 0] ],
     ![ ![1, 1, 0, -1], ![1, 1, -1, 0], ![0, -2, 1, 1], ![-2, 0, 1, 1] ],
     ![ ![1, -1, 1, 0], ![1, -1, 0, 1], ![-2, 2, 0, 0], ![0, 2, -1, -1] ] ]

/-- Cyclic-CR three-cone representation of the canonical function for `bananaGraph 1`
(`eq:cf1L2sCR`). -/
theorem canonicalFunction_bananaGraph1_CR {x y : Fin 2 → ℝ}
    (hx : ∀ s, 0 < x s) (hy : ∀ e, 0 < y e) :
    canonicalFunction (bananaGraph 1) (Sum.elim x y) =
      ((subgraphEnergy (bananaGraph 1) ban1G (Sum.elim x y) *
          subgraphEnergy (bananaGraph 1) (ban1Site 0) (Sum.elim x y))⁻¹ +
        (subgraphEnergy (bananaGraph 1) (ban1Site 0) (Sum.elim x y) *
          subgraphEnergy (bananaGraph 1) (ban1Site 1) (Sum.elim x y))⁻¹ +
        (subgraphEnergy (bananaGraph 1) (ban1Site 1) (Sum.elim x y) *
          subgraphEnergy (bananaGraph 1) ban1G (Sum.elim x y))⁻¹) /
        (subgraphEnergy (bananaGraph 1) (ban1Edge 0) (Sum.elim x y) *
          subgraphEnergy (bananaGraph 1) (ban1Edge 1) (Sum.elim x y)) := by
  let ψ : Fin 9 → Fin 4 → ℤ := Fin.cons ![2, 0, -1, -1]
    (Fin.cons ![0, 2, -1, -1] (Fin.cons ![2, -2, 0, 0] ban1Bound6Int))
  have hψ0 : ψ 0 = ![2, 0, -1, -1] := rfl; have hψ1 : ψ 1 = ![0, 2, -1, -1] := rfl
  have hψ2 : ψ 2 = ![2, -2, 0, 0] := rfl
  rw [ban1_canonical_of_cones ban1CR_idx ban1CR_d (by decide) (by decide) (by decide)
    (fun j k hjk W hj hk ↦ by
      have h02 := hj 2; have h03 := hj 3; have h12 := hk 2; have h13 := hk 3
      fin_cases j <;> fin_cases k <;> simp [intLin_fin22, ban1CR_d] at h02 h03 h12 h13 <;>
        first | exact absurd rfl hjk | linarith) ψ (by decide) (fun W hW hall ↦ by
      have hst := ban1_dualCone_strict hW fun r ↦ hall r.succ.succ.succ
      have hC : intLin e22 (ψ 2) W = intLin e22 (ψ 0) W - intLin e22 (ψ 1) W := by
        simp [intLin_fin22, hψ0, hψ1, hψ2]; ring
      have hc2 (hB : 0 < intLin e22 (ψ 1) W) (hC' : intLin e22 (ψ 2) W < 0) :
          ∃ j, ∀ i : Fin 4, 0 < intLin e22 (ban1CR_d j i) W := ⟨2, fun i ↦ by
        fin_cases i; exacts [hst 1, hst 4,
          (by simp [intLin_fin22, ban1CR_d, hψ2] at hC' ⊢; linarith), hB]⟩
      rcases lt_or_gt_of_ne (hall 0) with hA | hA
      · rcases lt_or_gt_of_ne (hall 1) with hB | hB
        · exact ⟨1, fun i ↦ by fin_cases i; exacts [hst 3, hst 0,
            (by simp [intLin_fin22, ban1CR_d, hψ1] at hB ⊢; linarith),
            (by simp [intLin_fin22, ban1CR_d, hψ0] at hA ⊢; linarith)]⟩
        · exact hc2 hB (by linarith)
      · rcases lt_or_gt_of_ne (hall 2) with hC' | hC'
        · exact hc2 (by linarith) hC'
        · exact ⟨0, fun i ↦ by fin_cases i; exacts [hst 2, hst 5, hA, hC']⟩) hx hy,
    Fin.sum_univ_three]
  simp [ban1CR_idx, ban1Sub, Fin.prod_univ_four]; ring

/-- Cyclic-CR representation of the `bananaGraph 1` wavefunction integrand (`eq:cf1L2sCR`). -/
theorem wavefunctionIntegrand_bananaGraph1_CR {x y : Fin 2 → ℝ}
    (hx : ∀ s, 0 < x s) (hy : ∀ e, 0 < y e) :
    wavefunctionIntegrand (bananaGraph 1) x y =
      (((x 0 + x 1) * (x 0 + y 0 + y 1))⁻¹ + ((x 0 + y 0 + y 1) * (x 1 + y 0 + y 1))⁻¹ +
        ((x 1 + y 0 + y 1) * (x 0 + x 1))⁻¹) /
        ((x 0 + x 1 + 2 * y 0) * (x 0 + x 1 + 2 * y 1)) := by
  rw [wavefunctionIntegrand_eq_canonicalFunction ban1_edgeSet ban1_noIso hx hy,
    canonicalFunction_bananaGraph1_CR hx hy, subgraphEnergy_ban1G, subgraphEnergy_ban1Site_zero,
    subgraphEnergy_ban1Site_one, subgraphEnergy_ban1Edge_zero, subgraphEnergy_ban1Edge_one]

end BananaGraph1AppendixB

end Papers.arxiv_2112_09028
