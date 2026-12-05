module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Hong Dai, Liwei Zhang, "Stability for
   Constrained Minimax Optimization", arXiv:2111.05680v1, https://arxiv.org/abs/2111.05680.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05680.KojimaDefs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Kojima–Generalized Equation Equivalence and Forward Implication `(d) ⟹ (c)`

Formalizes the sign-flip isometry `flipUpperIneq`, the canonical equivalence between the
perturbed Kojima system and the perturbed KKT generalized equation, `$C^1$` regularity of
`genEqMap`, and `(d) \implies (c)` of Theorem
`\label{th:sR}` in Dai and Zhang (2021, `arXiv:2111.05680v1`).

## Main declarations

- `flipUpperIneq` and its API (`_def`, `_apply`, `_symm_eq`, `_involutive`, `norm_`, `dist_`).
- `kojimaMap_eq_iff_mem_genEq_add_kktNormalCone`: Kojima / generalized equation equivalence.
- `contDiffAt_genEqMap`, `kojimaMap_eq_zero_of_hasFullKKT`,
  `kojimaMap_eq_flipUpperIneq_genEqMap_add`: decomposition and regularity of the Kojima map.
- `isLocalLipschitzHomeoAt_kojimaMap_of_isStronglyRegular`: `(d) \implies (c)` of `\label{th:sR}`.
-/

public section

open Filter Set
open scoped Topology BigOperators NNReal Pointwise ContDiff

namespace Papers.arxiv_2111_05680

/-! ### 1. Sign-Flip Isometry and Kojima–Generalized Equation Equivalence -/

section FlipUpperIneq
variable {X Y ιH ιG ιh ιg : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]

/-- Linear isometric involution on `PrimalDual X Y ιH ιG ιh ιg` negating `\eta_G`. -/
def flipUpperIneq : PrimalDual X Y ιH ιG ιh ιg ≃ₗᵢ[ℝ] PrimalDual X Y ιH ιG ιh ιg where
  toFun η := ((η.1.1, η.1.2.1, -η.1.2.2), (η.2.1, η.2.2.1, η.2.2.2))
  invFun η := ((η.1.1, η.1.2.1, -η.1.2.2), (η.2.1, η.2.2.1, η.2.2.2))
  left_inv _ := by ext <;> simp
  right_inv _ := by ext <;> simp
  map_add' _ _ := Prod.ext (Prod.ext rfl (Prod.ext rfl (by ext; dsimp; ring))) rfl
  map_smul' _ _ := by ext <;> simp [smul_neg]
  norm_map' _ := by simp [Prod.norm_def]

/-- Definitional unfolding of `flipUpperIneq`. -/
theorem flipUpperIneq_def (η : PrimalDual X Y ιH ιG ιh ιg) :
    flipUpperIneq η = ((η.1.1, η.1.2.1, -η.1.2.2), (η.2.1, η.2.2.1, η.2.2.2)) := by rfl

@[simp, grind =] theorem flipUpperIneq_apply (η : PrimalDual X Y ιH ιG ιh ιg) :
    flipUpperIneq η = ((η.1.1, η.1.2.1, -η.1.2.2), (η.2.1, η.2.2.1, η.2.2.2)) := by rfl

/-- The inverse of `flipUpperIneq` equals `flipUpperIneq`. -/
theorem flipUpperIneq_symm_eq : (flipUpperIneq (X := X) (Y := Y) (ιH := ιH) (ιG := ιG)
    (ιh := ιh) (ιg := ιg)).symm = flipUpperIneq := by rfl

/-- `flipUpperIneq` is an involution. -/
theorem flipUpperIneq_involutive : Function.Involutive
    (flipUpperIneq (X := X) (Y := Y) (ιH := ιH) (ιG := ιG) (ιh := ιh) (ιg := ιg)) :=
  fun _ ↦ by ext <;> simp

/-- Applying `flipUpperIneq` twice yields the identity. -/
theorem flipUpperIneq_flipUpperIneq (η : PrimalDual X Y ιH ιG ιh ιg) :
    flipUpperIneq (flipUpperIneq η) = η := flipUpperIneq_involutive η

/-- `flipUpperIneq` preserves norms. -/
theorem norm_flipUpperIneq (η : PrimalDual X Y ιH ιG ιh ιg) : ‖flipUpperIneq η‖ = ‖η‖ :=
  LinearIsometryEquiv.norm_map flipUpperIneq η

/-- `flipUpperIneq` preserves distances. -/
theorem dist_flipUpperIneq (η₁ η₂ : PrimalDual X Y ιH ιG ιh ιg) :
    dist (flipUpperIneq η₁) (flipUpperIneq η₂) = dist η₁ η₂ :=
  LinearIsometryEquiv.dist_map flipUpperIneq η₁ η₂
end FlipUpperIneq

section KojimaGenEqEquiv
variable {X Y ιH ιG ιh ιg : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]

/-- Membership in a translate `a +ᵥ S` in terms of `η - a ∈ S`. -/
theorem mem_vadd_set_iff_sub_mem {G : Type*} [AddCommGroup G] {a η : G} {S : Set G} :
    η ∈ a +ᵥ S ↔ η - a ∈ S := by
  rw [Set.mem_vadd_set]; exact ⟨fun ⟨_, hy, h⟩ ↦ by
    rw [vadd_eq_add] at h; rwa [← h, add_sub_cancel_left],
    fun h ↦ ⟨η - a, h, by rw [vadd_eq_add]; abel⟩⟩

private lemma posPart_add_eq_left_of_compl {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 0)
    (hab : a * b = 0) : max 0 (a + b) = a := by
  rcases mul_eq_zero.1 hab with rfl | rfl <;> simp [ha, hb]

private lemma negPart_add_eq_right_of_compl {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 0)
    (hab : a * b = 0) : min 0 (a + b) = b := by
  rcases mul_eq_zero.1 hab with rfl | rfl <;> simp [ha, hb]

private lemma pdExt {X Y ιH ιG ιh ιg : Type*} {a b : PrimalDual X Y ιH ιG ιh ιg}
    (h11 : a.1.1 = b.1.1) (h121 : a.1.2.1 = b.1.2.1) (h122 : a.1.2.2 = b.1.2.2)
    (h21 : a.2.1 = b.2.1) (h221 : a.2.2.1 = b.2.2.1) (h222 : a.2.2.2 = b.2.2.2) : a = b :=
  Prod.ext (Prod.ext h11 (Prod.ext h121 h122)) (Prod.ext h21 (Prod.ext h221 h222))

/-- Forward implication from the perturbed Kojima equation to the perturbed KKT generalized
equation. -/
theorem mem_genEq_add_kktNormalCone_of_kojimaMap_eq (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    {x : X} {u : ιH → ℝ} {w : ιG → ℝ} {y : Y} {μ : ιh → ℝ} {ξ : ιg → ℝ}
    {η : PrimalDual X Y ιH ιG ιh ιg} (h : P.kojimaMap ((x, u, w), (y, μ, ξ)) = flipUpperIneq η) :
    η ∈ P.genEqMap ((x, u, posPart w), (y, μ, posPart ξ)) +ᵥ
      kktNormalCone ((x, u, posPart w), (y, μ, posPart ξ)) := by
  rw [mem_vadd_set_iff_sub_mem, mem_kktNormalCone_iff, mem_kktCone_iff, P.genEqMap_def]
  rw [P.kojimaMap_def, flipUpperIneq_def] at h
  simp only [Prod.mk.injEq] at h; rcases h with ⟨⟨h11, h121, h122⟩, h21, h221, h222⟩
  refine ⟨⟨posPart_nonneg w, posPart_nonneg ξ⟩, sub_eq_zero.2 h11.symm, sub_eq_zero.2 h121.symm,
    fun i ↦ ?_, sub_eq_zero.2 h21.symm, sub_eq_zero.2 h221.symm, fun j ↦ ?_⟩
  · have hi : P.upperIneq i x - negPart w i = -η.1.2.2 i := congr_fun h122 i
    change η.1.2.2 i - -P.upperIneq i x ≤ 0 ∧ (η.1.2.2 i - -P.upperIneq i x) * posPart w i = 0
    rw [show η.1.2.2 i - -P.upperIneq i x = negPart w i by linarith]
    exact ⟨negPart_nonpos w i, mul_comm (negPart w i) _ ▸ posPart_mul_negPart w i⟩
  · have hj : -P.lowerIneq j x y + negPart ξ j = η.2.2.2 j := congr_fun h222 j
    change η.2.2.2 j - -P.lowerIneq j x y ≤ 0 ∧ (η.2.2.2 j - -P.lowerIneq j x y) * posPart ξ j = 0
    rw [show η.2.2.2 j - -P.lowerIneq j x y = negPart ξ j by linarith]
    exact ⟨negPart_nonpos ξ j, mul_comm (negPart ξ j) _ ▸ posPart_mul_negPart ξ j⟩

/-- Backward reconstruction from a solution of the perturbed generalized equation to a solution
of the perturbed Kojima equation. -/
theorem kojimaMap_eq_of_mem_genEq_add_kktNormalCone (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    {x : X} {u : ιH → ℝ} {v : ιG → ℝ} {y : Y} {μ : ιh → ℝ} {lam : ιg → ℝ}
    {η : PrimalDual X Y ιH ιG ιh ιg}
    (h : η ∈ P.genEqMap ((x, u, v), (y, μ, lam)) +ᵥ kktNormalCone ((x, u, v), (y, μ, lam))) :
    let w : ιG → ℝ := v + fun i ↦ P.upperIneq i x + η.1.2.2 i
    let ξ : ιg → ℝ := lam + fun j ↦ P.lowerIneq j x y + η.2.2.2 j
    posPart w = v ∧ posPart ξ = lam ∧ P.kojimaMap ((x, u, w), (y, μ, ξ)) = flipUpperIneq η := by
  intro w ξ; rw [mem_vadd_set_iff_sub_mem, mem_kktNormalCone_iff, mem_kktCone_iff,
    P.genEqMap_def] at h; rcases h with ⟨⟨hv, hlam⟩, h11, h121, h122, h21, h221, h222⟩
  have hf : ∀ a b c : ℝ, c - -b ≤ 0 ∧ (c - -b) * a = 0 → b + c ≤ 0 ∧ a * (b + c) = 0 :=
    fun a _ c ⟨h1, h2⟩ ↦ by rw [sub_neg_eq_add, add_comm] at h1 h2; exact ⟨h1, mul_comm a _ ▸ h2⟩
  have hpw : posPart w = v := funext fun i ↦
    posPart_add_eq_left_of_compl (hv i) (hf _ _ _ (h122 i)).1 (hf _ _ _ (h122 i)).2
  have hnw : negPart w = fun i ↦ P.upperIneq i x + η.1.2.2 i := funext fun i ↦
    negPart_add_eq_right_of_compl (hv i) (hf _ _ _ (h122 i)).1 (hf _ _ _ (h122 i)).2
  have hpξ : posPart ξ = lam := funext fun j ↦
    posPart_add_eq_left_of_compl (hlam j) (hf _ _ _ (h222 j)).1 (hf _ _ _ (h222 j)).2
  have hnξ : negPart ξ = fun j ↦ P.lowerIneq j x y + η.2.2.2 j := funext fun j ↦
    negPart_add_eq_right_of_compl (hlam j) (hf _ _ _ (h222 j)).1 (hf _ _ _ (h222 j)).2
  refine ⟨hpw, hpξ, ?_⟩; rw [P.kojimaMap_def, flipUpperIneq_def]
  exact pdExt (by rw [hpw, hpξ]; exact (sub_eq_zero.1 h11).symm) (sub_eq_zero.1 h121).symm
    (funext fun i ↦ by rw [hnw]; dsimp; ring) (by rw [hpξ]; exact (sub_eq_zero.1 h21).symm)
    (sub_eq_zero.1 h221).symm (funext fun j ↦ by rw [hnξ]; dsimp; ring)

/-- Canonical equivalence between the perturbed Kojima equation and the perturbed KKT
generalized equation. -/
theorem kojimaMap_eq_iff_mem_genEq_add_kktNormalCone (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    (x : X) (u : ιH → ℝ) (w : ιG → ℝ) (y : Y) (μ : ιh → ℝ) (ξ : ιg → ℝ)
    (η : PrimalDual X Y ιH ιG ιh ιg) :
    P.kojimaMap ((x, u, w), (y, μ, ξ)) = flipUpperIneq η ↔
      η ∈ P.genEqMap ((x, u, posPart w), (y, μ, posPart ξ)) +ᵥ
          kktNormalCone ((x, u, posPart w), (y, μ, posPart ξ)) ∧
        w = posPart w + (fun i ↦ P.upperIneq i x + η.1.2.2 i) ∧
        ξ = posPart ξ + (fun j ↦ P.lowerIneq j x y + η.2.2.2 j) := by
  constructor
  · intro h; refine ⟨mem_genEq_add_kktNormalCone_of_kojimaMap_eq P h, ?_, ?_⟩ <;>
      rw [P.kojimaMap_def, flipUpperIneq_def] at h
    · ext i; have hi := congr_fun (congr_arg (fun z ↦ z.1.2.2) h) i
      have hs := congr_fun (posPart_add_negPart w) i
      simp only [Pi.add_apply, Pi.neg_apply] at hi hs ⊢; linarith
    · ext j; have hj := congr_fun (congr_arg (fun z ↦ z.2.2.2) h) j
      have hs := congr_fun (posPart_add_negPart ξ) j
      simp only [Pi.add_apply] at hj hs ⊢; linarith
  · rintro ⟨hmem, hw, hξ⟩
    obtain ⟨_, _, hkoj⟩ := kojimaMap_eq_of_mem_genEq_add_kktNormalCone P hmem
    rwa [← hw, ← hξ] at hkoj
end KojimaGenEqEquiv

/-! ### 2. Primal-Dual Helpers, `$C^1$` Regularity of `genEqMap`, and `(d) ⟹ (c)` -/

/-- Embed inequality coordinates `(u, v)` into `PrimalDual X Y ιH ιG ιh ιg`. -/
@[expose] def ineqPad {X Y ιH ιG ιh ιg : Type*} [Zero X] [Zero Y] (u : ιG → ℝ) (v : ιg → ℝ) :
    PrimalDual X Y ιH ιG ιh ιg := (((0 : X), (0 : ιH → ℝ), u), ((0 : Y), (0 : ιh → ℝ), v))

/-- Definitional unfolding of `ineqPad`. -/
theorem ineqPad_def {X Y ιH ιG ιh ιg : Type*} [Zero X] [Zero Y] (u : ιG → ℝ) (v : ιg → ℝ) :
    ineqPad (X := X) (Y := Y) (ιH := ιH) (ιh := ιh) u v =
      (((0 : X), (0 : ιH → ℝ), u), ((0 : Y), (0 : ιh → ℝ), v)) := by rfl

/-- Subtraction formula for `ineqPad`. -/
theorem ineqPad_sub {X Y ιH ιG ιh ιg : Type*} [AddGroup X] [AddGroup Y] (u₁ u₂ : ιG → ℝ)
    (v₁ v₂ : ιg → ℝ) : ineqPad (X := X) (Y := Y) (ιH := ιH) (ιh := ιh) u₁ v₁ -
      ineqPad u₂ v₂ = ineqPad (u₁ - u₂) (v₁ - v₂) :=
  Prod.ext (Prod.ext (sub_zero _) (Prod.ext (sub_zero _) rfl))
    (Prod.ext (sub_zero _) (Prod.ext (sub_zero _) rfl))

/-- Action of `flipUpperIneq` on `ineqPad`. -/
theorem flipUpperIneq_ineqPad {X Y ιH ιG ιh ιg : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype ιH] [Fintype ιG]
    [Fintype ιh] [Fintype ιg] (u : ιG → ℝ) (v : ιg → ℝ) :
    flipUpperIneq (ineqPad (X := X) (Y := Y) (ιH := ιH) (ιh := ιh) u v) = ineqPad (-u) v := by
  rw [flipUpperIneq_def]; rfl

section PrimalDualNorms
variable {X Y ιH ιG ιh ιg : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
  [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]

/-- Norm bound for the upper inequality multiplier slot of `PrimalDual`. -/
theorem norm_ineq1_le (z : PrimalDual X Y ιH ιG ιh ιg) : ‖z.1.2.2‖ ≤ ‖z‖ :=
  (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))

/-- Norm bound for the lower inequality multiplier slot of `PrimalDual`. -/
theorem norm_ineq2_le (z : PrimalDual X Y ιH ιG ιh ιg) : ‖z.2.2.2‖ ≤ ‖z‖ :=
  (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- Coordinate absolute-value bound for the upper inequality slot of `PrimalDual`. -/
theorem abs_ineq1_le (z : PrimalDual X Y ιH ιG ιh ιg) (i : ιG) : |z.1.2.2 i| ≤ ‖z‖ :=
  (Real.norm_eq_abs _ ▸ norm_le_pi_norm z.1.2.2 i).trans (norm_ineq1_le z)

/-- Coordinate absolute-value bound for the lower inequality slot of `PrimalDual`. -/
theorem abs_ineq2_le (z : PrimalDual X Y ιH ιG ιh ιg) (j : ιg) : |z.2.2.2 j| ≤ ‖z‖ :=
  (Real.norm_eq_abs _ ▸ norm_le_pi_norm z.2.2.2 j).trans (norm_ineq2_le z)

/-- Norm bound for `ineqPad u v`. -/
theorem norm_ineqPad_le {u : ιG → ℝ} {v : ιg → ℝ} {c : ℝ} (hu : ‖u‖ ≤ c) (hv : ‖v‖ ≤ c) :
    ‖ineqPad (X := X) (Y := Y) (ιH := ιH) (ιh := ιh) u v‖ ≤ c := by
  have hc : 0 ≤ c := (norm_nonneg u).trans hu; simp only [ineqPad, Prod.norm_def, norm_zero]
  exact max_le (max_le hc (max_le hc hu)) (max_le hc (max_le hc hv))

/-- Lifting coordinate `1`-Lipschitz maps on inequality slots to `PrimalDual`. -/
theorem lipschitzWith_primalDual_ineq {f : (ιG → ℝ) → (ιG → ℝ)} {g : (ιg → ℝ) → (ιg → ℝ)}
    (hf : LipschitzWith 1 f) (hg : LipschitzWith 1 g) : LipschitzWith 1 (fun z :
      PrimalDual X Y ιH ιG ιh ιg ↦ ((z.1.1, z.1.2.1, f z.1.2.2), (z.2.1, z.2.2.1, g z.2.2.2))) :=
  lipschitzWith_iff_dist_le_mul.2 fun _ _ ↦ by
    rw [NNReal.coe_one, one_mul]; simp only [Prod.dist_eq]
    exact max_le_max (max_le_max le_rfl (max_le_max le_rfl (by simpa using hf.dist_le_mul _ _)))
      (max_le_max le_rfl (max_le_max le_rfl (by simpa using hg.dist_le_mul _ _)))
end PrimalDualNorms

/-- Product `1`-Lipschitz criterion on `ι → ℝ`. -/
theorem lipschitzWith_pi_one {ι : Type*} [Fintype ι] {f : (ι → ℝ) → (ι → ℝ)}
    (h : ∀ w₁ w₂ i, |f w₁ i - f w₂ i| ≤ |w₁ i - w₂ i|) : LipschitzWith 1 f :=
  lipschitzWith_iff_dist_le_mul.2 fun w₁ w₂ ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦
      (Real.norm_eq_abs _ ▸ h w₁ w₂ i).trans (norm_le_pi_norm (w₁ - w₂) i)

private lemma lipschitzWith_posPart {ι : Type*} [Fintype ι] : LipschitzWith 1 (posPart (ι := ι)) :=
  lipschitzWith_pi_one fun _ _ _ ↦ by simpa using abs_max_sub_max_le_max (0 : ℝ) _ 0 _

/-- Coordinatewise negative part is `1`-Lipschitz. -/
theorem lipschitzWith_negPart {ι : Type*} [Fintype ι] : LipschitzWith 1 (negPart (ι := ι)) :=
  lipschitzWith_pi_one fun _ _ _ ↦ by simpa using abs_min_sub_min_le_max (0 : ℝ) _ 0 _

/-- Positive-part projection on the inequality multiplier slots of `PrimalDual`. -/
@[expose] def projPos {X Y ιH ιG ιh ιg : Type*} (z : PrimalDual X Y ιH ιG ιh ιg) :
    PrimalDual X Y ιH ιG ιh ιg :=
  ((z.1.1, z.1.2.1, posPart z.1.2.2), (z.2.1, z.2.2.1, posPart z.2.2.2))

/-- Definitional unfolding of `projPos`. -/
theorem projPos_def {X Y ιH ιG ιh ιg : Type*} (z : PrimalDual X Y ιH ιG ιh ιg) :
    projPos z = ((z.1.1, z.1.2.1, posPart z.1.2.2), (z.2.1, z.2.2.1, posPart z.2.2.2)) := by rfl

private lemma lipschitzWith_projPos {X Y ιH ιG ιh ιg : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg] :
    LipschitzWith 1 (projPos (X := X) (Y := Y) (ιH := ιH) (ιG := ιG) (ιh := ιh) (ιg := ιg)) :=
  lipschitzWith_primalDual_ineq lipschitzWith_posPart lipschitzWith_posPart

/-- Remainder Lipschitz estimate on a closed ball around `z₀` from strict differentiability. -/
theorem exists_closedBall_lipschitzOnWith_remainder {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {G : Z → Z} {L : Z →L[ℝ] Z} {z₀ : Z} (hG : HasStrictFDerivAt G L z₀)
    {K : ℝ≥0} (hK : 0 < K) : ∃ r > (0 : ℝ),
      LipschitzOnWith K (fun z ↦ G z - G z₀ - L (z - z₀)) (Metric.closedBall z₀ r) := by
  have hrem : HasStrictFDerivAt (fun z ↦ G z - G z₀ - L (z - z₀)) (0 : Z →L[ℝ] Z) z₀ := by
    have h := (hG.sub (hasStrictFDerivAt_const (𝕜 := ℝ) (G z₀) z₀)).sub
      (L.hasStrictFDerivAt.sub (hasStrictFDerivAt_const (𝕜 := ℝ) (L z₀) z₀))
    rw [show ((G - fun _ ↦ G z₀) - (⇑L - fun _ ↦ L z₀)) = fun z ↦ G z - G z₀ - L (z - z₀) from
      funext fun z ↦ by simp [map_sub], sub_zero, sub_self] at h; exact h
  obtain ⟨s, hs, hlip⟩ := hrem.exists_lipschitzOnWith_of_nnNorm_lt K (by simpa using hK)
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.1 hs
  exact ⟨r₀ / 2, half_pos hr₀, hlip.mono fun _ hz ↦
    hball (Metric.mem_ball.2 ((Metric.mem_closedBall.1 hz).trans_lt (half_lt_self hr₀)))⟩

/-- Banach contraction theorem for Lipschitz perturbations `z = T (η - R z)` on closed balls. -/
theorem exists_lipschitzOnWith_fixedPoint_pert {Z : Type*} [NormedAddCommGroup Z]
    [CompleteSpace Z] {z₀ : Z} {δ ε r_R : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hr_R : 0 < r_R) {L : ℝ≥0} {T R : Z → Z} (hT0 : T 0 = z₀)
    (hT_lip : LipschitzOnWith L T (Metric.closedBall 0 δ)) (hR0 : R z₀ = 0)
    (hR_lip : LipschitzOnWith ⟨1 / (2 * ((L : ℝ) + 1)), by positivity⟩ R
      (Metric.closedBall z₀ r_R)) :
    ∃ ε₁ > (0 : ℝ), ∃ δ₁ > (0 : ℝ), ∃ sol : Z → Z, ε₁ ≤ ε ∧ ε₁ ≤ r_R ∧
      (∀ η ∈ Metric.closedBall (0 : Z) δ₁, ∀ z ∈ Metric.closedBall z₀ ε₁,
        η - R z ∈ Metric.closedBall (0 : Z) δ) ∧
      (∀ η ∈ Metric.closedBall (0 : Z) δ₁,
        sol η ∈ Metric.closedBall z₀ ε₁ ∧ sol η = T (η - R (sol η))) ∧
      (∀ η ∈ Metric.closedBall (0 : Z) δ₁, ∀ z ∈ Metric.closedBall z₀ ε₁,
        z = T (η - R z) → z = sol η) ∧
      LipschitzOnWith (2 * L) sol (Metric.closedBall (0 : Z) δ₁) := by
  classical
  let K_R : ℝ≥0 := ⟨1 / (2 * ((L : ℝ) + 1)), by positivity⟩
  let ε₁ := min ε (min r_R (((L : ℝ) + 1) * δ)); have hε₁ : 0 < ε₁ := by positivity
  have hε₁_rR : ε₁ ≤ r_R := (min_le_right _ _).trans (min_le_left _ _)
  let δ₁ := min (δ / 2) (ε₁ / (2 * ((L : ℝ) + 1))); have hδ₁ : 0 < δ₁ := by positivity
  have hR_bd : ∀ z ∈ Metric.closedBall z₀ ε₁, ‖R z‖ ≤ (K_R : ℝ) * ε₁ := fun z hz ↦ by
    have hd := hR_lip.dist_le_mul z (Metric.closedBall_subset_closedBall hε₁_rR hz) z₀
      (Metric.mem_closedBall_self hr_R.le); rw [hR0, dist_zero_right, dist_eq_norm] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left (dist_eq_norm z z₀ ▸ Metric.mem_closedBall.1 hz)
      K_R.coe_nonneg)
  have heta_mem : ∀ η ∈ Metric.closedBall (0 : Z) δ₁, ∀ z ∈ Metric.closedBall z₀ ε₁,
      η - R z ∈ Metric.closedBall (0 : Z) δ := fun η hη z hz ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hη ⊢
    have hKδ : (K_R : ℝ) * ε₁ ≤ δ / 2 := (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
      (min_le_right _ _)) K_R.coe_nonneg).trans_eq (by
        change 1 / (2 * ((L : ℝ) + 1)) * (((L : ℝ) + 1) * δ) = δ / 2; field_simp)
    exact (norm_sub_le η (R z)).trans ((add_le_add hη (hR_bd z hz)).trans
      ((add_le_add (min_le_left _ _) hKδ).trans_eq (add_halves δ)))
  have hdiv : (L : ℝ) * (K_R : ℝ) ≤ 1 / 2 := by
    change (L : ℝ) * (1 / (2 * ((L : ℝ) + 1))) ≤ 1 / 2
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hmaps : ∀ η ∈ Metric.closedBall (0 : Z) δ₁, ∀ z ∈ Metric.closedBall z₀ ε₁,
      T (η - R z) ∈ Metric.closedBall z₀ ε₁ := fun η hη z hz ↦ by
    have hd := hT_lip.dist_le_mul _ (heta_mem η hη z hz) 0 (Metric.mem_closedBall_self hδ.le)
    rw [hT0, dist_zero_right] at hd; rw [Metric.mem_closedBall, dist_zero_right] at hη
    have hη_le : ‖η‖ ≤ (K_R : ℝ) * ε₁ := hη.trans ((min_le_right _ _).trans_eq
      (by change _ = 1 / _ * _; ring))
    have hLK : (L : ℝ) * ‖η - R z‖ ≤ ε₁ :=
      (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        ((add_le_add hη_le (hR_bd z hz)).trans_eq (by ring))) L.coe_nonneg).trans
        ((by ring : (L : ℝ) * (2 * ((K_R : ℝ) * ε₁)) = 2 * ((L : ℝ) * (K_R : ℝ)) * ε₁) ▸
          mul_le_of_le_one_left hε₁.le (by linarith))
    exact Metric.mem_closedBall.2 (hd.trans hLK)
  have hK_c : L * K_R < 1 := by
    change (L : ℝ) * (1 / (2 * ((L : ℝ) + 1))) < 1
    rw [mul_one_div, div_lt_one (by positivity)]; linarith [L.coe_nonneg]
  have : Nonempty (Metric.closedBall z₀ ε₁) := ⟨⟨z₀, Metric.mem_closedBall_self hε₁.le⟩⟩
  have : CompleteSpace (Metric.closedBall z₀ ε₁) := Metric.isClosed_closedBall.completeSpace_coe
  let Φ (η : Z) (hη : η ∈ Metric.closedBall (0 : Z) δ₁) (z : Metric.closedBall z₀ ε₁) :
      Metric.closedBall z₀ ε₁ := ⟨T (η - R z.1), hmaps η hη z.1 z.2⟩
  have hΦ_contr : ∀ η (hη : η ∈ Metric.closedBall (0 : Z) δ₁),
      ContractingWith (L * K_R) (Φ η hη) := fun η hη ↦ ⟨hK_c,
    lipschitzWith_iff_dist_le_mul.2 fun z₁ z₂ ↦ by
      have hd1 := hT_lip.dist_le_mul _ (heta_mem η hη z₁.1 z₁.2) _ (heta_mem η hη z₂.1 z₂.2)
      have hd2 := hR_lip.dist_le_mul z₁.1 (Metric.closedBall_subset_closedBall hε₁_rR z₁.2)
        z₂.1 (Metric.closedBall_subset_closedBall hε₁_rR z₂.2)
      rw [show dist (η - R z₁.1) (η - R z₂.1) = dist (R z₁.1) (R z₂.1) by
        simp [dist_eq_norm, norm_sub_rev]] at hd1
      exact hd1.trans ((mul_le_mul_of_nonneg_left hd2 L.coe_nonneg).trans_eq (by
        change (L : ℝ) * ((K_R : ℝ) * dist z₁ z₂) = (L * K_R : ℝ≥0) * dist z₁ z₂
        rw [NNReal.coe_mul, mul_assoc]))⟩
  let sol : Z → Z := fun η ↦ if hη : η ∈ Metric.closedBall (0 : Z) δ₁ then
    (ContractingWith.fixedPoint (Φ η hη) (hΦ_contr η hη)).1 else z₀
  have hsol_mem : ∀ η ∈ Metric.closedBall (0 : Z) δ₁, sol η ∈ Metric.closedBall z₀ ε₁ :=
    fun η hη ↦ by simpa only [sol, hη, ↓reduceDIte] using
      (ContractingWith.fixedPoint (Φ η hη) (hΦ_contr η hη)).2
  have hsol_eq : ∀ η (hη : η ∈ Metric.closedBall (0 : Z) δ₁), sol η = T (η - R (sol η)) :=
    fun η hη ↦ by simpa only [sol, hη, ↓reduceDIte, Φ] using
      (congr_arg Subtype.val (ContractingWith.fixedPoint_isFixedPt (hΦ_contr η hη))).symm
  refine ⟨ε₁, hε₁, δ₁, hδ₁, sol, min_le_left _ _, hε₁_rR, heta_mem,
    fun η hη ↦ ⟨hsol_mem η hη, hsol_eq η hη⟩, fun η hη z hz hfix ↦ ?_,
    lipschitzOnWith_iff_dist_le_mul.2 fun η₁ hη₁ η₂ hη₂ ↦ ?_⟩
  · simp only [sol, hη, ↓reduceDIte]; exact congr_arg Subtype.val
      ((hΦ_contr η hη).fixedPoint_unique (Subtype.ext hfix.symm : Function.IsFixedPt _ ⟨z, hz⟩))
  · have hz₁ := hsol_mem η₁ hη₁; have hz₂ := hsol_mem η₂ hη₂
    have hdT := hT_lip.dist_le_mul _ (heta_mem η₁ hη₁ _ hz₁) _ (heta_mem η₂ hη₂ _ hz₂)
    rw [← hsol_eq η₁ hη₁, ← hsol_eq η₂ hη₂] at hdT
    have hdR := hR_lip.dist_le_mul _ (Metric.closedBall_subset_closedBall hε₁_rR hz₁)
      _ (Metric.closedBall_subset_closedBall hε₁_rR hz₂)
    have htri : dist (η₁ - R (sol η₁)) (η₂ - R (sol η₂)) ≤
        dist η₁ η₂ + dist (R (sol η₁)) (R (sol η₂)) := by
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, sub_sub_sub_comm]; exact norm_sub_le _ _
    have hcomb := hdT.trans (mul_le_mul_of_nonneg_left (htri.trans (add_le_add le_rfl hdR))
      L.coe_nonneg); rw [mul_add, ← mul_assoc] at hcomb
    have hLK := mul_le_mul_of_nonneg_right hdiv (dist_nonneg (x := sol η₁) (y := sol η₂))
    simp only [NNReal.coe_mul, NNReal.coe_ofNat]; linarith

section PrimalDualMaps
variable {X Y ιH ιG ιh ιg : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [Fintype ιH] [Fintype ιG] [Fintype ιh] [Fintype ιg]

/-- Decomposition of `kojimaMap` via `genEqMap ∘ projPos` plus the negative-part shift. -/
theorem kojimaMap_eq_flipUpperIneq_genEqMap_add (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    (z : PrimalDual X Y ιH ιG ιh ιg) : P.kojimaMap z = flipUpperIneq
      (P.genEqMap (projPos z)) + ineqPad (-negPart z.1.2.2) (negPart z.2.2.2) := by
  rw [P.kojimaMap_def, flipUpperIneq_def, P.genEqMap_def]; ext <;>
    simp [projPos, ineqPad, sub_eq_add_neg]

/-- `$C^1$` regularity of `P.genEqMap` under `$C^2$` problem data. -/
theorem contDiffAt_genEqMap (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    {xStar : X} {u : ιH → ℝ} {v : ιG → ℝ} {yStar : Y} {μ : ιh → ℝ} {lam : ιg → ℝ}
    (hobj : ContDiffAt ℝ 2 (fun p : X × Y ↦ P.obj p.1 p.2) (xStar, yStar))
    (hlowerEq : ∀ i : ιh, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerEq i p.1 p.2) (xStar, yStar))
    (hlowerIneq : ∀ j : ιg, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerIneq j p.1 p.2) (xStar, yStar))
    (hupperEq : ∀ j : ιH, ContDiffAt ℝ 2 (P.upperEq j) xStar)
    (hupperIneq : ∀ i : ιG, ContDiffAt ℝ 2 (P.upperIneq i) xStar) :
    ContDiffAt ℝ 1 P.genEqMap ((xStar, u, v), (yStar, μ, lam)) := by
  let z₀ : PrimalDual X Y ιH ιG ιh ιg := ((xStar, u, v), (yStar, μ, lam))
  rw [show P.genEqMap = fun z : PrimalDual X Y ιH ιG ιh ιg ↦ (((InnerProductSpace.toDual ℝ X).symm
      (fderiv ℝ (fun x' ↦ P.lagrangian x' z.2.1 z.2.2.1 z.2.2.2) z.1.1 +
        (∑ j : ιH, z.1.2.1 j • fderiv ℝ (P.upperEq j) z.1.1) +
        (∑ i : ιG, z.1.2.2 i • fderiv ℝ (P.upperIneq i) z.1.1)),
      fun j ↦ P.upperEq j z.1.1, fun i ↦ -P.upperIneq i z.1.1),
      ((InnerProductSpace.toDual ℝ Y).symm (fderiv ℝ (fun y' ↦ P.lagrangian z.1.1 y' z.2.2.1
        z.2.2.2) z.2.1), fun i ↦ P.lowerEq i z.1.1 z.2.1, fun j ↦ -P.lowerIneq j z.1.1 z.2.1))
    from funext P.genEqMap_def]
  have hx : ContDiffAt ℝ 1 (fun z ↦ z.1.1) z₀ := by fun_prop
  have hy : ContDiffAt ℝ 1 (fun z ↦ z.2.1) z₀ := by fun_prop
  have hxy : ContDiffAt ℝ 1 (fun z ↦ (z.1.1, z.2.1)) z₀ := by fun_prop
  let p₀ : (X × Y) × (ιh → ℝ) × (ιg → ℝ) := ((xStar, yStar), μ, lam)
  have hL_prod : ContDiffAt ℝ 2 (fun p ↦ P.lagrangian p.1.1 p.1.2 p.2.1 p.2.2) p₀ := by
    rw [show (fun p : (X × Y) × (ιh → ℝ) × (ιg → ℝ) ↦ P.lagrangian p.1.1 p.1.2 p.2.1 p.2.2) =
        fun p ↦ P.obj p.1.1 p.1.2 + (∑ i : ιh, p.2.1 i * P.lowerEq i p.1.1 p.1.2) -
          (∑ j : ιg, p.2.2 j * P.lowerIneq j p.1.1 p.1.2) from
      funext fun p ↦ P.lagrangian_apply ..]
    have hp : ContDiff ℝ 2 (fun p : (X × Y) × (ιh → ℝ) × (ιg → ℝ) ↦ p.1) := by fun_prop
    exact ((hobj.comp p₀ hp.contDiffAt).add (ContDiffAt.sum fun i _ ↦ (by fun_prop :
      ContDiffAt ℝ 2 (fun p ↦ p.2.1 i) p₀).mul ((hlowerEq i).comp p₀ hp.contDiffAt))).sub
      (ContDiffAt.sum fun j _ ↦ (by fun_prop : ContDiffAt ℝ 2 (fun p ↦ p.2.2 j) p₀).mul
        ((hlowerIneq j).comp p₀ hp.contDiffAt))
  have hLx_un : ContDiffAt ℝ 2 (Function.uncurry fun z (x' : X) ↦
      P.lagrangian x' z.2.1 z.2.2.1 z.2.2.2) (z₀, xStar) := ContDiffAt.fun_comp (z₀, xStar)
    (g := fun p : (X × Y) × (ιh → ℝ) × (ιg → ℝ) ↦ P.lagrangian p.1.1 p.1.2 p.2.1 p.2.2) hL_prod
    (by fun_prop : ContDiff ℝ 2 (fun q : PrimalDual X Y ιH ιG ιh ιg × X ↦
      ((q.2, q.1.2.1), q.1.2.2.1, q.1.2.2.2))).contDiffAt
  have hLy_un : ContDiffAt ℝ 2 (Function.uncurry fun z (y' : Y) ↦
      P.lagrangian z.1.1 y' z.2.2.1 z.2.2.2) (z₀, yStar) := ContDiffAt.fun_comp (z₀, yStar)
    (g := fun p : (X × Y) × (ιh → ℝ) × (ιg → ℝ) ↦ P.lagrangian p.1.1 p.1.2 p.2.1 p.2.2) hL_prod
    (by fun_prop : ContDiff ℝ 2 (fun q : PrimalDual X Y ιH ιG ιh ιg × Y ↦
      ((q.1.1.1, q.2), q.1.2.2.1, q.1.2.2.2))).contDiffAt
  have hsumH := ContDiffAt.sum fun j (_ : j ∈ Finset.univ) ↦ (by fun_prop : ContDiffAt ℝ 1
    (fun z ↦ z.1.2.1 j) z₀).smul (((hupperEq j).fderiv_right (m := 1) (by norm_num)).comp z₀ hx)
  have hsumG := ContDiffAt.sum fun i (_ : i ∈ Finset.univ) ↦ (by fun_prop : ContDiffAt ℝ 1
    (fun z ↦ z.1.2.2 i) z₀).smul (((hupperIneq i).fderiv_right (m := 1) (by norm_num)).comp z₀ hx)
  exact (((((InnerProductSpace.toDual ℝ X).symm.contDiff.contDiffAt).comp z₀
      (((ContDiffAt.fderiv hLx_un hx (by norm_num)).add hsumH).add hsumG)).prodMk
    ((contDiffAt_pi.2 fun j ↦ ((hupperEq j).of_le (by norm_num)).comp z₀ hx).prodMk
      (contDiffAt_pi.2 fun i ↦ (((hupperIneq i).of_le (by norm_num)).comp z₀ hx).neg))).prodMk
    ((((InnerProductSpace.toDual ℝ Y).symm.contDiff.contDiffAt).comp z₀
      (ContDiffAt.fderiv hLy_un hy (by norm_num))).prodMk
    ((contDiffAt_pi.2 fun i ↦ ((hlowerEq i).of_le (by norm_num)).fun_comp z₀ hxy).prodMk
      (contDiffAt_pi.2 fun j ↦ (((hlowerIneq j).of_le (by norm_num)).fun_comp z₀ hxy).neg))))

/-- At a full KKT point, `kojimaMap` vanishes at
`(w*, \xi*) = (v* + G(x*), \lambda* + g(x*, y*))`. -/
theorem kojimaMap_eq_zero_of_hasFullKKT (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    {xStar : X} {uStar : ιH → ℝ} {vStar : ιG → ℝ} {yStar : Y} {μStar : ιh → ℝ} {lamStar : ιg → ℝ}
    (hkkt : P.HasFullKKT xStar uStar vStar yStar μStar lamStar) :
    let wStar := vStar + fun i ↦ P.upperIneq i xStar
    let ξStar := lamStar + fun j ↦ P.lowerIneq j xStar yStar
    posPart wStar = vStar ∧ negPart wStar = (fun i ↦ P.upperIneq i xStar) ∧
      posPart ξStar = lamStar ∧ negPart ξStar = (fun j ↦ P.lowerIneq j xStar yStar) ∧
      P.kojimaMap ((xStar, uStar, wStar), (yStar, μStar, ξStar)) = 0 := by
  intro wStar ξStar; rw [ConstrainedMinimax.hasFullKKT_iff, ConstrainedMinimax.hasUpperKKT_iff,
    ConstrainedMinimax.hasLowerKKT_iff, ConstrainedMinimax.upperFeasible_iff,
    ConstrainedMinimax.lowerFeasible_iff] at hkkt
  rcases hkkt with ⟨⟨⟨hHeq, hGineq⟩, hv0, hvcomp, hstatX⟩,
    ⟨⟨hheq, hgineq⟩, hlam0, hlamcomp, hstatY⟩⟩
  have hpw : posPart wStar = vStar := funext fun i ↦
    posPart_add_eq_left_of_compl (hv0 i) (hGineq i) (hvcomp i)
  have hnw : negPart wStar = fun i ↦ P.upperIneq i xStar := funext fun i ↦
    negPart_add_eq_right_of_compl (hv0 i) (hGineq i) (hvcomp i)
  have hpξ : posPart ξStar = lamStar := funext fun j ↦
    posPart_add_eq_left_of_compl (hlam0 j) (hgineq j) (hlamcomp j)
  have hnξ : negPart ξStar = fun j ↦ P.lowerIneq j xStar yStar := funext fun j ↦
    negPart_add_eq_right_of_compl (hlam0 j) (hgineq j) (hlamcomp j)
  refine ⟨hpw, hnw, hpξ, hnξ, ?_⟩; rw [P.kojimaMap_def, hpw, hnw, hpξ, hnξ]
  exact pdExt (by dsimp only; rw [hstatX, map_zero]; rfl) (funext hHeq) (funext fun _ ↦ sub_self _)
    (by dsimp only; rw [hstatY, map_zero]; rfl) (funext hheq) (funext fun _ ↦ neg_add_cancel _)

private lemma lipschitzOnWith_kojimaMap_ball (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    {zStar z'_Star : PrimalDual X Y ιH ιG ιh ιg} (hproj0 : projPos zStar = z'_Star)
    {L_gen : ℝ≥0} {r_gen : ℝ}
    (hlip_gen : LipschitzOnWith L_gen P.genEqMap (Metric.closedBall z'_Star r_gen)) :
    LipschitzOnWith (L_gen + 1) P.kojimaMap (Metric.ball zStar r_gen) := by
  refine lipschitzOnWith_iff_dist_le_mul.2 fun z₁ hz₁ z₂ hz₂ ↦ ?_
  have hpz : ∀ z ∈ Metric.ball zStar r_gen, projPos z ∈ Metric.closedBall z'_Star r_gen :=
    fun z hz ↦ by
      rw [Metric.mem_closedBall, ← hproj0]
      have h1 := lipschitzWith_projPos.dist_le_mul z zStar; rw [NNReal.coe_one, one_mul] at h1
      exact h1.trans (Metric.mem_ball.1 hz).le
  let g₁ := flipUpperIneq (P.genEqMap (projPos z₁))
  let g₂ := flipUpperIneq (P.genEqMap (projPos z₂))
  let n₁ := ineqPad (X := X) (Y := Y) (ιH := ιH) (ιh := ιh) (-negPart z₁.1.2.2) (negPart z₁.2.2.2)
  let n₂ := ineqPad (X := X) (Y := Y) (ιH := ιH) (ιh := ιh) (-negPart z₂.1.2.2) (negPart z₂.2.2.2)
  have ht1 : ‖g₁ - g₂‖ ≤ (L_gen : ℝ) * dist z₁ z₂ := by
    rw [← dist_eq_norm, dist_flipUpperIneq]
    have h1 := lipschitzWith_projPos.dist_le_mul z₁ z₂; rw [NNReal.coe_one, one_mul] at h1
    exact (hlip_gen.dist_le_mul _ (hpz z₁ hz₁) _ (hpz z₂ hz₂)).trans
      (mul_le_mul_of_nonneg_left h1 L_gen.coe_nonneg)
  have ht2 : ‖n₁ - n₂‖ ≤ dist z₁ z₂ := by
    dsimp [n₁, n₂]; rw [ineqPad_sub, dist_eq_norm]
    have hn1 := lipschitzWith_negPart.dist_le_mul z₁.1.2.2 z₂.1.2.2
    have hn2 := lipschitzWith_negPart.dist_le_mul z₁.2.2.2 z₂.2.2.2
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at hn1 hn2
    have ha : ‖-negPart z₁.1.2.2 - -negPart z₂.1.2.2‖ ≤ ‖z₁ - z₂‖ := by
      rw [neg_sub_neg, norm_sub_rev]
      exact hn1.trans (norm_ineq1_le (z₁ - z₂))
    exact norm_ineqPad_le ha (hn2.trans (norm_ineq2_le (z₁ - z₂)))
  rw [kojimaMap_eq_flipUpperIneq_genEqMap_add P z₁, kojimaMap_eq_flipUpperIneq_genEqMap_add P z₂,
    dist_eq_norm, add_sub_add_comm]; simp only [NNReal.coe_add, NNReal.coe_one, add_mul, one_mul]
  exact (norm_add_le (g₁ - g₂) (n₁ - n₂)).trans (add_le_add ht1 ht2)

/-- **Strong regularity implies local bi-Lipschitz homeomorphism of the Kojima map**
(`(d) \implies (c)` of Theorem `\label{th:sR}` in `arXiv:2111.05680v1`, under $C^2$ regularity). -/
theorem isLocalLipschitzHomeoAt_kojimaMap_of_isStronglyRegular
    (P : ConstrainedMinimax X Y ιH ιG ιh ιg)
    {xStar : X} {uStar : ιH → ℝ} {vStar : ιG → ℝ} {yStar : Y} {μStar : ιh → ℝ} {lamStar : ιg → ℝ}
    (hobj : ContDiffAt ℝ 2 (fun p : X × Y ↦ P.obj p.1 p.2) (xStar, yStar))
    (hlowerEq : ∀ i : ιh, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerEq i p.1 p.2) (xStar, yStar))
    (hlowerIneq : ∀ j : ιg, ContDiffAt ℝ 2 (fun p : X × Y ↦ P.lowerIneq j p.1 p.2) (xStar, yStar))
    (hupperEq : ∀ j : ιH, ContDiffAt ℝ 2 (P.upperEq j) xStar)
    (hupperIneq : ∀ i : ιG, ContDiffAt ℝ 2 (P.upperIneq i) xStar)
    (hkkt : P.HasFullKKT xStar uStar vStar yStar μStar lamStar)
    (hsr : P.IsStronglyRegular ((xStar, uStar, vStar), (yStar, μStar, lamStar))) :
    IsLocalLipschitzHomeoAt P.kojimaMap ((xStar, uStar, vStar + fun i ↦ P.upperIneq i xStar),
      (yStar, μStar, lamStar + fun j ↦ P.lowerIneq j xStar yStar)) := by
  classical
  let z'_Star : PrimalDual X Y ιH ιG ιh ιg := ((xStar, uStar, vStar), (yStar, μStar, lamStar))
  let wStar := vStar + fun i ↦ P.upperIneq i xStar
  let ξStar := lamStar + fun j ↦ P.lowerIneq j xStar yStar
  let zStar : PrimalDual X Y ιH ιG ιh ιg := ((xStar, uStar, wStar), (yStar, μStar, ξStar))
  obtain ⟨hpwStar, _, hpξStar, _, hkoj0⟩ := kojimaMap_eq_zero_of_hasFullKKT P hkkt
  have hproj0 : projPos zStar = z'_Star := pdExt rfl rfl hpwStar rfl rfl hpξStar
  have hstrict : HasStrictFDerivAt P.genEqMap (fderiv ℝ P.genEqMap z'_Star) z'_Star :=
    (contDiffAt_genEqMap P hobj hlowerEq hlowerIneq hupperEq hupperIneq).hasStrictFDerivAt_fderiv
      one_ne_zero
  obtain ⟨L_gen, s_gen, hs_gen, hlip_gen_s⟩ := hstrict.exists_lipschitzOnWith
  obtain ⟨r_gen0, hr_gen0, hball_gen⟩ := Metric.mem_nhds_iff.1 hs_gen
  let r_gen := r_gen0 / 2; have hr_gen : 0 < r_gen := half_pos hr_gen0
  have hlip_gen : LipschitzOnWith L_gen P.genEqMap (Metric.closedBall z'_Star r_gen) :=
    hlip_gen_s.mono fun _ hz ↦ hball_gen (Metric.mem_ball.2
      ((Metric.mem_closedBall.1 hz).trans_lt (half_lt_self hr_gen0)))
  rw [ConstrainedMinimax.isStronglyRegular_def] at hsr
  rcases hsr with ⟨h0mem, δ, hδ, ε, hε, L, zHat, hzHat, hL⟩
  let L₀ := fderiv ℝ P.genEqMap z'_Star
  let R := fun z' ↦ P.genEqMap z' - P.genEqMap z'_Star - L₀ (z' - z'_Star)
  obtain ⟨r_R, hr_R, hlip_R⟩ := exists_closedBall_lipschitzOnWith_remainder hstrict
    (show (0 : ℝ≥0) < ⟨1 / (2 * ((L : ℝ) + 1)), by positivity⟩ from by
      change (0 : ℝ) < _; positivity)
  have hzHat0 : zHat 0 = z'_Star := ((hzHat 0 (Metric.mem_closedBall_self hδ.le)).2.2 z'_Star
    (Metric.mem_closedBall_self hε.le) (by
      rw [show z'_Star - ((xStar, uStar, vStar), (yStar, μStar, lamStar)) = 0 from sub_self _,
        map_zero, add_zero]; exact h0mem)).symm
  obtain ⟨ε₁, hε₁, δ₁, hδ₁, sol', hε₁_le, -, heta_mem, hsol'_eq, hsol'_uniq, hsol'_lip⟩ :=
    exists_lipschitzOnWith_fixedPoint_pert hδ (lt_min hε hr_gen) hr_R hzHat0 hL (by simp) hlip_R
  have h_ge_iff : ∀ η z', η ∈ P.genEqMap z' +ᵥ kktNormalCone z' ↔
      η - R z' ∈ (P.genEqMap z'_Star + L₀ (z' - z'_Star)) +ᵥ kktNormalCone z' := fun η z' ↦ by
    rw [mem_vadd_set_iff_sub_mem, mem_vadd_set_iff_sub_mem, show
      η - R z' - (P.genEqMap z'_Star + L₀ (z' - z'_Star)) = η - P.genEqMap z' by dsimp [R]; abel]
  have hsol'_solves : ∀ η ∈ Metric.closedBall 0 δ₁,
      η ∈ P.genEqMap (sol' η) +ᵥ kktNormalCone (sol' η) := fun η hη ↦ by
    rw [h_ge_iff]; have hmem := (hzHat (η - R (sol' η)) (heta_mem η hη _ (hsol'_eq η hη).1)).2.1
    rwa [← (hsol'_eq η hη).2] at hmem
  have hsol'_unique : ∀ η ∈ Metric.closedBall 0 δ₁, ∀ z' ∈ Metric.closedBall z'_Star ε₁,
      η ∈ P.genEqMap z' +ᵥ kktNormalCone z' → z' = sol' η := fun η hη z' hz' hge ↦ by
    rw [h_ge_iff] at hge; exact hsol'_uniq η hη z' hz'
      ((hzHat (η - R z') (heta_mem η hη z' hz')).2.2 z'
        (Metric.closedBall_subset_closedBall (hε₁_le.trans (min_le_left _ _)) hz') hge)
  let W : PrimalDual X Y ιH ιG ιh ιg → PrimalDual X Y ιH ιG ιh ιg →
      PrimalDual X Y ιH ιG ιh ιg := fun η z' ↦
    ((z'.1.1, z'.1.2.1, z'.1.2.2 + fun i ↦ P.upperIneq i z'.1.1 + η.1.2.2 i),
     (z'.2.1, z'.2.2.1, z'.2.2.2 + fun j ↦ P.lowerIneq j z'.1.1 z'.2.1 + η.2.2.2 j))
  have hW_lip : ∀ η₁ η₂ z'₁ z'₂, z'₁ ∈ Metric.closedBall z'_Star r_gen →
      z'₂ ∈ Metric.closedBall z'_Star r_gen →
      dist (W η₁ z'₁) (W η₂ z'₂) ≤ ((1 : ℝ) + L_gen) * dist z'₁ z'₂ + dist η₁ η₂ :=
    fun η₁ η₂ z'₁ z'₂ hz₁ hz₂ ↦ by
      have hW_eq : ∀ η z', W η z' = z' - ineqPad ((P.genEqMap z').1.2.2 - η.1.2.2)
          ((P.genEqMap z').2.2.2 - η.2.2.2) := fun η z' ↦ by
        rw [P.genEqMap_def]; exact pdExt (sub_zero _).symm (sub_zero _).symm
          (funext fun i ↦ by dsimp [W, ineqPad]; ring) (sub_zero _).symm (sub_zero _).symm
          (funext fun j ↦ by dsimp [W, ineqPad]; ring)
      rw [hW_eq, hW_eq, dist_eq_norm, sub_sub_sub_comm, ineqPad_sub]
      have hb : ‖(P.genEqMap z'₁ - η₁) - (P.genEqMap z'₂ - η₂)‖ ≤
          (L_gen : ℝ) * dist z'₁ z'₂ + dist η₁ η₂ := by
        rw [sub_sub_sub_comm]; exact (norm_sub_le _ _).trans (add_le_add (by
          simpa [dist_eq_norm] using hlip_gen.dist_le_mul z'₁ hz₁ z'₂ hz₂) (by rw [dist_eq_norm]))
      exact (norm_sub_le _ _).trans ((add_le_add (dist_eq_norm z'₁ z'₂).symm.le
        ((norm_ineqPad_le (norm_ineq1_le _) (norm_ineq2_le _)).trans hb)).trans (by linarith))
  have hkoj_lip := lipschitzOnWith_kojimaMap_ball P hproj0 hlip_gen
  let H_inv := fun y ↦ W (flipUpperIneq y) (sol' (flipUpperIneq y))
  let L_fwd : ℝ≥0 := L_gen + 1; let L_bwd : ℝ≥0 := (1 + L_gen) * (2 * L) + 1
  have hflip_cb : ∀ y ∈ Metric.closedBall (0 : PrimalDual X Y ιH ιG ιh ιg) δ₁,
      flipUpperIneq y ∈ Metric.closedBall 0 δ₁ := fun y hy ↦ by
    simpa only [Metric.mem_closedBall, dist_zero_right, norm_flipUpperIneq] using hy
  have hH_lip : LipschitzOnWith L_bwd H_inv (Metric.closedBall 0 δ₁) :=
    lipschitzOnWith_iff_dist_le_mul.2 fun y₁ hy₁ y₂ hy₂ ↦ by
      have hf1 := hflip_cb y₁ hy₁; have hf2 := hflip_cb y₂ hy₂
      have hw := hW_lip (flipUpperIneq y₁) (flipUpperIneq y₂) _ _
        (Metric.closedBall_subset_closedBall (hε₁_le.trans (min_le_right _ _)) (hsol'_eq _ hf1).1)
        (Metric.closedBall_subset_closedBall (hε₁_le.trans (min_le_right _ _)) (hsol'_eq _ hf2).1)
      have hs := hsol'_lip.dist_le_mul _ hf1 _ hf2
      simp only [NNReal.coe_mul, NNReal.coe_ofNat] at hs; rw [dist_flipUpperIneq] at hs hw
      simp only [H_inv, L_bwd, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_one, NNReal.coe_ofNat]
      nlinarith [L_gen.coe_nonneg]
  have hH0 : H_inv 0 = zStar := by
    have hs0 := (hsol'_unique 0 (Metric.mem_closedBall_self hδ₁.le) z'_Star
      (Metric.mem_closedBall_self hε₁.le) h0mem).symm
    simp only [H_inv, map_zero, hs0, W, z'_Star, zStar, wStar, ξStar]; ext <;> simp
  let r := min r_gen (min ε₁ (δ₁ / ((L_fwd : ℝ) + 1))); have hr : 0 < r := by positivity
  let r' := min δ₁ (r / ((L_bwd : ℝ) + 1)); have hr' : 0 < r' := by positivity
  have hright : ∀ y ∈ Metric.ball (P.kojimaMap zStar) r',
      H_inv y ∈ Metric.ball zStar r ∧ P.kojimaMap (H_inv y) = y := fun y hy ↦ by
    rw [hkoj0, Metric.mem_ball, dist_zero_right] at hy
    have hy_cb : y ∈ Metric.closedBall 0 δ₁ :=
      Metric.mem_closedBall.2 ((dist_zero_right y ▸ hy.le).trans (min_le_left _ _))
    have hd := hH_lip.dist_le_mul y hy_cb 0 (Metric.mem_closedBall_self hδ₁.le)
    rw [hH0, dist_zero_right] at hd
    have hdist : dist (H_inv y) zStar < r := hd.trans_lt ((mul_le_mul_of_nonneg_left
      (hy.trans_le (min_le_right _ _)).le L_bwd.coe_nonneg).trans_lt (by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [hr]))
    have hrec := kojimaMap_eq_of_mem_genEq_add_kktNormalCone P (hsol'_solves _ (hflip_cb y hy_cb))
    exact ⟨Metric.mem_ball.2 hdist, by rw [show P.kojimaMap (H_inv y) =
      flipUpperIneq (flipUpperIneq y) from hrec.2.2, flipUpperIneq_flipUpperIneq]⟩
  have hleft : ∀ z ∈ Metric.ball zStar r, H_inv (P.kojimaMap z) = z := fun z hz ↦ by
    have hdist_k : dist (P.kojimaMap z) 0 ≤ δ₁ := by
      rw [← hkoj0]; have hd := hkoj_lip.dist_le_mul z (Metric.ball_subset_ball (min_le_left _ _)
        hz) zStar (Metric.mem_ball_self hr_gen)
      have hz_d : dist z zStar < δ₁ / ((L_fwd : ℝ) + 1) :=
        (Metric.mem_ball.1 hz).trans_le ((min_le_right _ _).trans (min_le_right _ _))
      exact (hd.trans (mul_le_mul_of_nonneg_left hz_d.le L_fwd.coe_nonneg)).trans
        (by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [hδ₁])
    let η := flipUpperIneq (P.kojimaMap z)
    have hη_cb : η ∈ Metric.closedBall 0 δ₁ := by
      simpa only [η, Metric.mem_closedBall, dist_zero_right, norm_flipUpperIneq] using hdist_k
    have hproj_mem : projPos z ∈ Metric.closedBall z'_Star ε₁ := by
      rw [Metric.mem_closedBall, ← hproj0]
      have h1 := lipschitzWith_projPos.dist_le_mul z zStar; rw [NNReal.coe_one, one_mul] at h1
      exact h1.trans ((Metric.mem_ball.1 hz).le.trans ((min_le_right _ _).trans (min_le_left _ _)))
    obtain ⟨hmem_ge, hw_eq, hξ_eq⟩ := (kojimaMap_eq_iff_mem_genEq_add_kktNormalCone P z.1.1
      z.1.2.1 z.1.2.2 z.2.1 z.2.2.1 z.2.2.2 η).1 (by simp [η])
    have hsol_eq := hsol'_unique η hη_cb (projPos z) hproj_mem hmem_ge
    change W η (sol' η) = z; rw [← hsol_eq]; exact pdExt rfl rfl hw_eq.symm rfl rfl hξ_eq.symm
  have hH_ball : LipschitzOnWith L_bwd H_inv (Metric.ball (P.kojimaMap zStar) r') :=
    hH_lip.mono fun y hy ↦ by
      rw [hkoj0, Metric.mem_ball] at hy
      exact Metric.mem_closedBall.2 (hy.le.trans (min_le_left _ _))
  rw [isLocalLipschitzHomeoAt_def]
  exact ⟨r, hr, r', hr', H_inv, L_fwd, L_bwd, fun y hy ↦ ⟨_, (hright y hy).1, (hright y hy).2⟩,
    fun z₁ hz₁ z₂ hz₂ heq ↦ by rw [← hleft z₁ hz₁, ← hleft z₂ hz₂, heq], hkoj_lip.mono
      (Metric.ball_subset_ball (min_le_left _ _)), hright, fun z hz _ ↦ hleft z hz, hH_ball⟩

end PrimalDualMaps

end Papers.arxiv_2111_05680
