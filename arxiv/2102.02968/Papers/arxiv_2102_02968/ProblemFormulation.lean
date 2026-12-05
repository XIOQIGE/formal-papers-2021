module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hussein A. Ammar, Raviraj Adve, Shahram
   Shahbazpanahi, Gary Boudreau, Kothapalli Srinivas, "Resource Allocation and Scheduling in
   Non-coherent User-centric Cell-free MIMO", arXiv:2102.02968 (v1),
   https://arxiv.org/abs/2102.02968. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Fractional.QuadraticTransformExt
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2102_02968.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Problem Formulation, Lagrangian Dual Transform, and Proposition 2 (`arXiv:2102.02968v1`)

Formalizes the mathematical developments of Section III of
`main.tex` (`arXiv:2102.02968v1`):

1. **Denominator positivity & basic bounds**: positivity of `denomA`, `denomB`, and `totalDenom`
   under positive-semidefinite error covariances `Θ` and positive noise variance `σZSq`, together
   with nonnegativity of `sinrP2`.
2. **`(P1)`–`(P2)` indicator scheduling & bipartite identity**: `sigPower + denomB = totalDenom`
   when `u ∈ E r ↔ r ∈ C u`, equivalence of `wsrP1` and `wsrP2` under binary indicator scheduling,
   exact `ε = 0` feasibility equivalence `isFeasibleP1_of_isFeasibleP2_reweighted`, the strict
   bound `reweightedWeight_mul_normSq_lt_one` for `ε > 0`, and relaxation feasibility
   `isFeasibleP2_reweighted_of_isFeasibleP1`.
3. **Lagrangian dual transform `(P2)` ↔ `(P3)`**: coordinate stationarity of `lagrangianP2` at
   `ν_u = δ_u / (1 + γ_u)`, recovery of `f1Obj`, identification with
   `Optimization.FractionalProgramming.logSinrDualObj`, upper bound, unique attainment, strict
   concavity in `γ`, and `(P2)` ↔ `(P3)` equivalence.
4. **Proposition 2 (user-to-RRH reordering & quadratic transform)**: rewriting `f1Obj` via
   `f2Term`, identification of `f3Term` with
   `Optimization.FractionalProgramming.quadTransformSum`, upper bounds, unique attainment at
   `optBeta`, concavity in `β`, per-coordinate strict concavity, and joint equivalence of `f4Obj`,
   `f1Obj`, and `wsrP2`.
-/

public section

namespace Papers.arxiv_2102_02968

open PaperLib
open scoped InnerProductSpace Matrix ComplexOrder MatrixOrder

section DenominatorBounds

private theorem hermQuadForm_vecMulVec_hHat {M : ℕ} (a b : EuclideanSpace ℂ (Fin M)) :
    Matrix.hermQuadForm (Matrix.vecMulVec a.ofLp (star a.ofLp)) b.ofLp = ‖⟪a, b⟫_ℂ‖ ^ 2 := by
  rw [Matrix.hermQuadForm_vecMulVec_self_star, dotProduct_comm,
    ← EuclideanSpace.inner_eq_star_dotProduct]

/-- Under PSD estimation error covariances `Θ`, nonnegative scheduling weights `s`, and positive
noise power `σZSq`, the `(P1)` denominator `denomA` is strictly positive. -/
theorem denomA_pos {B U : Type*} [Fintype B] [DecidableEq U] {M : ℕ} (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    {σZSq : ℝ} {s : B → U → ℝ} (hΘ : ∀ r' u', (Θ r' u').PosSemidef)
    (hs : ∀ r' u', 0 ≤ s r' u') (hσ : 0 < σZSq) (w : B → U → EuclideanSpace ℂ (Fin M))
    (u : U) : 0 < denomA E hHat Θ σZSq s w u := by
  rw [denomA_def]
  exact add_pos_of_nonneg_of_pos (add_nonneg
    (Finset.sum_nonneg fun r' _ ↦ Finset.sum_nonneg fun u' _ ↦
      mul_nonneg (hs r' u') (sq_nonneg _))
    (Finset.sum_nonneg fun r' _ ↦ Finset.sum_nonneg fun u' _ ↦
      mul_nonneg (hs r' u') ((hΘ r' u).hermQuadForm_nonneg _))) hσ

/-- Under PSD estimation error covariances `Θ` and positive noise power `σZSq`, the `(P2)`
denominator `denomB` is strictly positive. -/
theorem denomB_pos {B U : Type*} [Fintype B] [DecidableEq U] {M : ℕ} (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    {σZSq : ℝ} (hΘ : ∀ r' u', (Θ r' u').PosSemidef) (hσ : 0 < σZSq)
    (w : B → U → EuclideanSpace ℂ (Fin M)) (u : U) : 0 < denomB E hHat Θ σZSq w u := by
  rw [denomB_def]
  exact add_pos_of_nonneg_of_pos (add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun r' _ ↦ Finset.sum_nonneg fun u' _ ↦
      (hΘ r' u).hermQuadForm_nonneg _)) hσ

/-- Under PSD estimation error covariances `Θ` and positive noise power `σZSq`, the total received
signal-plus-interference denominator `totalDenom` is strictly positive. -/
theorem totalDenom_pos {B U : Type*} [Fintype B] {M : ℕ} (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    {σZSq : ℝ} (hΘ : ∀ r' u', (Θ r' u').PosSemidef) (hσ : 0 < σZSq)
    (w : B → U → EuclideanSpace ℂ (Fin M)) (u : U) : 0 < totalDenom E hHat Θ σZSq w u := by
  rw [totalDenom_def]
  refine add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun r' _ ↦ Finset.sum_nonneg fun u' _ ↦ ?_) hσ
  rw [Matrix.hermQuadForm_add, hermQuadForm_vecMulVec_hHat]
  exact add_nonneg (sq_nonneg _) ((hΘ r' u).hermQuadForm_nonneg _)

/-- Under PSD `Θ` and `0 < σZSq`, the `(P2)` effective SINR `sinrP2` is nonnegative. -/
theorem sinrP2_nonneg {B U : Type*} [Fintype B] [DecidableEq U] {M : ℕ} (C : U → Finset B)
    (E : B → Finset U) (hHat : B → U → EuclideanSpace ℂ (Fin M))
    (Θ : B → U → Matrix (Fin M) (Fin M) ℂ) {σZSq : ℝ} (hΘ : ∀ r' u', (Θ r' u').PosSemidef)
    (hσ : 0 < σZSq) (w : B → U → EuclideanSpace ℂ (Fin M)) (u : U) :
    0 ≤ sinrP2 C E hHat Θ σZSq w u := by
  rw [sinrP2_def]
  exact div_nonneg (sigPower_nonneg C hHat w u) (denomB_pos E hHat Θ hΘ hσ w u).le

end DenominatorBounds

section ProblemP1P2Equivalence

/-- Under bipartite cluster duality `u ∈ E r ↔ r ∈ C u`, adding the useful signal power
`sigPower` and the interference-plus-error-plus-noise denominator `denomB` recovers
`totalDenom`. -/
theorem sigPower_add_denomB_eq_totalDenom {B U : Type*} [Fintype B] [DecidableEq U] {M : ℕ}
    (C : U → Finset B) (E : B → Finset U) (hCE : ∀ r u, u ∈ E r ↔ r ∈ C u)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (σZSq : ℝ) (w : B → U → EuclideanSpace ℂ (Fin M)) (u : U) :
    sigPower C hHat w u + denomB E hHat Θ σZSq w u = totalDenom E hHat Θ σZSq w u := by
  classical
  rw [sigPower_def, denomB_def, totalDenom_def]
  have hsig : ∑ r ∈ C u, ‖⟪hHat r u, w r u⟫_ℂ‖ ^ 2 =
      ∑ r' : B, if u ∈ E r' then ‖⟪hHat r' u, w r' u⟫_ℂ‖ ^ 2 else 0 := by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext r'; simp [hCE r' u]) fun _ _ ↦ rfl
  have hcomb : (∑ r ∈ C u, ‖⟪hHat r u, w r u⟫_ℂ‖ ^ 2) +
        (∑ r' : B, ∑ u' ∈ (E r').erase u, ‖⟪hHat r' u, w r' u'⟫_ℂ‖ ^ 2) =
      ∑ r' : B, ∑ u' ∈ E r', ‖⟪hHat r' u, w r' u'⟫_ℂ‖ ^ 2 := by
    rw [hsig, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r' _ ↦ ?_
    split_ifs with hu
    · exact Finset.add_sum_erase (E r') (fun u' ↦ ‖⟪hHat r' u, w r' u'⟫_ℂ‖ ^ 2) hu
    · rw [zero_add, Finset.erase_eq_of_notMem hu]
  simp_rw [Matrix.hermQuadForm_add, hermQuadForm_vecMulVec_hHat, Finset.sum_add_distrib]
  linarith

/-- Specialization of `sigPower_add_denomB_eq_totalDenom` to `E = servedUsers C`. -/
theorem sigPower_add_denomB_servedUsers_eq_totalDenom {B U : Type*} [Fintype B] [Fintype U]
    [DecidableEq B] [DecidableEq U] {M : ℕ} (C : U → Finset B)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (σZSq : ℝ) (w : B → U → EuclideanSpace ℂ (Fin M)) (u : U) :
    sigPower C hHat w u + denomB (servedUsers C) hHat Θ σZSq w u =
      totalDenom (servedUsers C) hHat Θ σZSq w u :=
  sigPower_add_denomB_eq_totalDenom C (servedUsers C) (fun r u ↦ mem_servedUsers_iff C r u)
    hHat Θ σZSq w u

private theorem indicator_mul_inner_sq {M : ℕ} (h : EuclideanSpace ℂ (Fin M)) {sVal : ℝ}
    {wVal : EuclideanSpace ℂ (Fin M)} (hs : (wVal = 0 → sVal = 0) ∧ (wVal ≠ 0 → sVal = 1)) :
    sVal * ‖⟪h, wVal⟫_ℂ‖ ^ 2 = ‖⟪h, wVal⟫_ℂ‖ ^ 2 := by
  by_cases hw : wVal = 0 <;> simp [hw, hs.2]

private theorem indicator_mul_hermQuadForm {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) {sVal : ℝ}
    {wVal : EuclideanSpace ℂ (Fin M)} (hs : (wVal = 0 → sVal = 0) ∧ (wVal ≠ 0 → sVal = 1)) :
    sVal * Matrix.hermQuadForm A wVal.ofLp = Matrix.hermQuadForm A wVal.ofLp := by
  by_cases hw : wVal = 0 <;> simp [hw, hs.2]

/-- Under the binary indicator relation `s_{ru} = ‖‖w_{ru}‖₂²‖₀`, the `(P1)` denominator `denomA`
equals the `(P2)` denominator `denomB`. -/
theorem denomA_eq_denomB_of_indicator {B U : Type*} [Fintype B] [DecidableEq U] {M : ℕ}
    (E : B → Finset U) (hHat : B → U → EuclideanSpace ℂ (Fin M))
    (Θ : B → U → Matrix (Fin M) (Fin M) ℂ) (σZSq : ℝ) {s : B → U → ℝ}
    {w : B → U → EuclideanSpace ℂ (Fin M)}
    (hs : ∀ r u, (w r u = 0 → s r u = 0) ∧ (w r u ≠ 0 → s r u = 1)) (u : U) :
    denomA E hHat Θ σZSq s w u = denomB E hHat Θ σZSq w u := by
  rw [denomA_def, denomB_def]; congr 1; congr 1
  · exact Finset.sum_congr rfl fun r' _ ↦ Finset.sum_congr rfl fun u' _ ↦
      indicator_mul_inner_sq (hHat r' u) (hs r' u')
  · exact Finset.sum_congr rfl fun r' _ ↦ Finset.sum_congr rfl fun u' _ ↦
      indicator_mul_hermQuadForm (Θ r' u) (hs r' u')

/-- Under the binary indicator relation `s_{ru} = ‖‖w_{ru}‖₂²‖₀`, the weighted sum-rate
objectives `wsrP1` and `wsrP2` are identical. -/
theorem wsrP1_eq_wsrP2_of_indicator {B U : Type*} [Fintype B] [Fintype U] [DecidableEq U]
    {M : ℕ} (C : U → Finset B) (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (σZSq : ℝ) (δ : U → ℝ) {s : B → U → ℝ} {w : B → U → EuclideanSpace ℂ (Fin M)}
    (hs : ∀ r u, (w r u = 0 → s r u = 0) ∧ (w r u ≠ 0 → s r u = 1)) :
    wsrP1 C E hHat Θ σZSq δ s w = wsrP2 C E hHat Θ σZSq δ w := by
  rw [wsrP1_def, wsrP2_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [sinrP2_def, sigPower_def, denomA_eq_denomB_of_indicator E hHat Θ σZSq hs u]
  congr 4
  exact Finset.sum_congr rfl fun r _ ↦ indicator_mul_inner_sq (hHat r u) (hs r u)

/-- Exact `ε = 0` feasibility equivalence between `(P1)` and `(P2)`: when `s` is the indicator of
nonzero beamformers and `α_{ru} = ‖w_{ru}‖₂⁻²` (with `0` when `w_{ru} = 0`), `IsFeasibleP2` is
equivalent to `IsFeasibleP1`. -/
theorem isFeasibleP1_of_isFeasibleP2_reweighted {B U : Type*} {M : ℕ} (E : B → Finset U)
    {α s : B → U → ℝ} (p : ℝ) {w : B → U → EuclideanSpace ℂ (Fin M)}
    (hs : ∀ r u, (w r u = 0 → s r u = 0) ∧ (w r u ≠ 0 → s r u = 1))
    (hα : ∀ r u, (w r u = 0 → α r u = 0) ∧ (w r u ≠ 0 → α r u = (‖w r u‖ ^ 2)⁻¹)) :
    IsFeasibleP2 E α p w ↔ IsFeasibleP1 E p s w := by
  rw [isFeasibleP2_iff, isFeasibleP1_iff]
  have hsum : ∀ r, ∑ u ∈ E r, α r u * ‖w r u‖ ^ 2 = ∑ u ∈ E r, s r u := fun r ↦
    Finset.sum_congr rfl fun u _ ↦ by
      by_cases hw : w r u = 0
      · simp [(hs r u).1 hw, (hα r u).1 hw]
      · rw [(hα r u).2 hw, (hs r u).2 hw, inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hw))]
  have hbin : ∀ r, ∀ u ∈ E r, s r u = 0 ∨ s r u = 1 := fun r u _ ↦ by
    by_cases hw : w r u = 0
    · exact Or.inl ((hs r u).1 hw)
    · exact Or.inr ((hs r u).2 hw)
  simp_rw [hsum]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2, hbin⟩, fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩⟩

/-- For any positive regularization parameter `0 < ε`, the reweighted `ℓ₁` product
`(‖v‖² + ε)⁻¹ * ‖v‖²` strictly under-approximates the binary indicator at `1`. -/
theorem reweightedWeight_mul_normSq_lt_one {M : ℕ} (v : EuclideanSpace ℂ (Fin M)) {ε : ℝ}
    (hε : 0 < ε) : (‖v‖ ^ 2 + ε)⁻¹ * ‖v‖ ^ 2 < 1 := by
  rw [inv_mul_lt_one₀ (by positivity)]; linarith

/-- Any `(P1)`-feasible beamformer `w` satisfies the reweighted `(P2)` feasibility constraints
with regularized weights `α_{ru} = (‖w_{ru}‖₂² + ε)⁻¹` for every `0 < ε`. -/
theorem isFeasibleP2_reweighted_of_isFeasibleP1 {B U : Type*} {M : ℕ} (E : B → Finset U)
    {s : B → U → ℝ} (p : ℝ) {w : B → U → EuclideanSpace ℂ (Fin M)} {ε : ℝ} (hε : 0 < ε)
    (hs : ∀ r u, (w r u = 0 → s r u = 0) ∧ (w r u ≠ 0 → s r u = 1))
    (hf : IsFeasibleP1 E p s w) :
    IsFeasibleP2 E (fun r u ↦ (‖w r u‖ ^ 2 + ε)⁻¹) p w := by
  rw [isFeasibleP1_iff] at hf; rw [isFeasibleP2_iff]
  refine ⟨fun r ↦ le_trans (Finset.sum_le_sum fun u _ ↦ ?_) (hf.1 r), hf.2.1⟩
  by_cases hw : w r u = 0
  · simp [hw, (hs r u).1 hw]
  · rw [(hs r u).2 hw]; exact (reweightedWeight_mul_normSq_lt_one (w r u) hε).le

end ProblemP1P2Equivalence

section LagrangianDualTransform

variable {B U : Type*} {M : ℕ}

private theorem sum_update_eq [Fintype U] [DecidableEq U] (f : U → ℝ → ℝ) (γ : U → ℝ) (u : U)
    (t : ℝ) :
    ∑ u' : U, f u' (Function.update γ u t u') =
      f u t + ∑ u' ∈ Finset.univ.erase u, f u' (γ u') := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u), Function.update_self]
  exact congrArg (f u t + ·) (Finset.sum_congr rfl fun u' hu' ↦
    by rw [Function.update_of_ne (Finset.ne_of_mem_erase hu')])

private theorem strictConcaveOn_logAffineTerm (δ a : ℝ) (hδ : 0 < δ) :
    StrictConcaveOn ℝ (Set.Ioi (-1 : ℝ))
      (fun x ↦ δ * (Real.log (1 + x) - x) + δ * ((1 + x) * a)) := by
  refine ⟨convex_Ioi (-1 : ℝ), fun x hx y hy hxy t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
  have hx1 : 1 + x ∈ Set.Ioi (0 : ℝ) := by simp only [Set.mem_Ioi] at hx ⊢; linarith
  have hy1 : 1 + y ∈ Set.Ioi (0 : ℝ) := by simp only [Set.mem_Ioi] at hy ⊢; linarith
  have hlog := strictConcaveOn_log_Ioi.2 hx1 hy1 (fun h ↦ hxy (by linarith)) ht₁ ht₂ hsum
  simp only [smul_eq_mul] at hlog ⊢
  rw [show t₁ * (1 + x) + t₂ * (1 + y) = 1 + (t₁ * x + t₂ * y) by linear_combination hsum] at hlog
  linarith [mul_lt_mul_of_pos_left hlog hδ,
    show t₁ * (δ * (-x + (1 + x) * a)) + t₂ * (δ * (-y + (1 + y) * a)) =
      δ * (-(t₁ * x + t₂ * y) + (1 + (t₁ * x + t₂ * y)) * a) by linear_combination (δ * a) * hsum]

private theorem f1Obj_update_eq [Fintype B] [Fintype U] [DecidableEq U]
    (C : U → Finset B) (E : B → Finset U) (hHat : B → U → EuclideanSpace ℂ (Fin M))
    (Θ : B → U → Matrix (Fin M) (Fin M) ℂ) (σZSq : ℝ) (δ : U → ℝ)
    (w : B → U → EuclideanSpace ℂ (Fin M)) (γ : U → ℝ) (u : U) :
    let c : ℝ := (∑ u' ∈ Finset.univ.erase u, δ u' * (Real.log (1 + γ u') - γ u')) +
      ∑ u' ∈ Finset.univ.erase u,
        δ u' * ((1 + γ u') * sigPower C hHat w u' / totalDenom E hHat Θ σZSq w u')
    (fun t ↦ f1Obj C E hHat Θ σZSq δ w (Function.update γ u t)) = fun t ↦
      δ u * (Real.log (1 + t) - t) +
        δ u * ((1 + t) * (sigPower C hHat w u / totalDenom E hHat Θ σZSq w u)) + c := by
  dsimp only; ext t
  rw [f1Obj_def, sum_update_eq (fun u' y ↦ δ u' * (Real.log (1 + y) - y)) γ u t,
    sum_update_eq (fun u' y ↦
      δ u' * ((1 + y) * sigPower C hHat w u' / totalDenom E hHat Θ σZSq w u')) γ u t]
  ring

private theorem isGreatest_image_iff_of_lift {W Q : Type*} {f : W → ℝ} {g : Q → ℝ}
    {P : W → Prop} {R : Q → Prop} (embed : W → Q) (proj : Q → W)
    (hmem : ∀ w, P w → R (embed w)) (heq : ∀ w, g (embed w) = f w)
    (hproj : ∀ q, R q → P (proj q) ∧ g q ≤ f (proj q)) (val : ℝ) :
    IsGreatest (f '' {w | P w}) val ↔ IsGreatest (g '' {q | R q}) val := by
  constructor
  · rintro ⟨⟨w₀, hw₀, rfl⟩, hmax⟩
    exact ⟨⟨embed w₀, hmem w₀ hw₀, heq w₀⟩,
      fun _ ⟨q, hq, hqeq⟩ ↦ hqeq ▸ (hproj q hq).2.trans (hmax ⟨proj q, (hproj q hq).1, rfl⟩)⟩
  · rintro ⟨⟨q₀, hq₀, hval⟩, hmax⟩
    have hge : val ≤ f (proj q₀) := hval ▸ (hproj q₀ hq₀).2
    have hle : f (proj q₀) ≤ val :=
      (heq (proj q₀)) ▸ hmax ⟨embed (proj q₀), hmem (proj q₀) (hproj q₀ hq₀).1, rfl⟩
    exact ⟨⟨proj q₀, (hproj q₀ hq₀).1, le_antisymm hle hge⟩,
      fun _ ⟨w, hw, hweq⟩ ↦ hweq ▸ (heq w) ▸ hmax ⟨embed w, hmem w hw, rfl⟩⟩

private theorem isMaxOn_iff_of_lift {W Q : Type*} (f : W → ℝ) (g : Q → ℝ)
    (P : W → Prop) (R : Q → Prop) (embed : W → Q) (proj : Q → W)
    (hmem : ∀ w, P w → R (embed w)) (heq : ∀ w, g (embed w) = f w)
    (hproj : ∀ q, R q → P (proj q) ∧ g q ≤ f (proj q)) (q : Q) (hq : R q) :
    IsMaxOn g {q' | R q'} q ↔ IsMaxOn f {w' | P w'} (proj q) ∧ g q = f (proj q) := by
  constructor
  · intro hmax
    have hqeq : g q = f (proj q) := le_antisymm (hproj q hq).2
      ((heq (proj q)) ▸ hmax (hmem (proj q) (hproj q hq).1))
    exact ⟨fun w' hw' ↦ (heq w').symm.trans_le ((hmax (hmem w' hw')).trans_eq hqeq), hqeq⟩
  · rintro ⟨hmax, hqeq⟩ q' hq'
    exact (hproj q' hq').2.trans ((hmax (hproj q' hq').1).trans_eq hqeq.symm)

/-- Exact coordinate derivative of the `(P2)` Lagrangian `lagrangianP2` with respect to `γ u`
at any point `x > -1`. -/
theorem hasDerivAt_lagrangianP2_coord [Fintype B] [Fintype U] [DecidableEq U]
    (C : U → Finset B) (E : B → Finset U) (hHat : B → U → EuclideanSpace ℂ (Fin M))
    (Θ : B → U → Matrix (Fin M) (Fin M) ℂ) (σZSq : ℝ) (δ : U → ℝ)
    (w : B → U → EuclideanSpace ℂ (Fin M)) (γ ν : U → ℝ) (u : U) {x : ℝ} (hx : -1 < x) :
    HasDerivAt (fun t ↦ lagrangianP2 C E hHat Θ σZSq δ w (Function.update γ u t) ν)
      (δ u / (1 + x) - ν u) x := by
  have heq : (fun t ↦ lagrangianP2 C E hHat Θ σZSq δ w (Function.update γ u t) ν) =
      fun t ↦ δ u * Real.log (1 + t) - ν u * (t - sinrP2 C E hHat Θ σZSq w u) +
        ((∑ u' ∈ Finset.univ.erase u, δ u' * Real.log (1 + γ u')) -
          ∑ u' ∈ Finset.univ.erase u, ν u' * (γ u' - sinrP2 C E hHat Θ σZSq w u')) := by
    ext t
    rw [lagrangianP2_def, sum_update_eq (fun u' y ↦ δ u' * Real.log (1 + y)) γ u t,
      sum_update_eq (fun u' y ↦ ν u' * (y - sinrP2 C E hHat Θ σZSq w u')) γ u t]
    ring
  rw [heq]
  have hlog := (((hasDerivAt_id x).const_add 1).log (by dsimp; linarith)).const_mul (δ u)
  have hlin := ((hasDerivAt_id x).sub_const (sinrP2 C E hHat Θ σZSq w u)).const_mul (ν u)
  have hcomb := (hlog.fun_sub hlin).add_const
    ((∑ u' ∈ Finset.univ.erase u, δ u' * Real.log (1 + γ u')) -
      ∑ u' ∈ Finset.univ.erase u, ν u' * (γ u' - sinrP2 C E hHat Θ σZSq w u'))
  rw [mul_one_div, mul_one] at hcomb; exact hcomb

/-- First-order stationarity of `lagrangianP2` with respect to `γ u` at `x > -1`: the
coordinate derivative vanishes if and only if `ν u = δ u / (1 + x)`. -/
theorem hasDerivAt_lagrangianP2_eq_zero_iff [Fintype B] [Fintype U] [DecidableEq U]
    (C : U → Finset B) (E : B → Finset U) (hHat : B → U → EuclideanSpace ℂ (Fin M))
    (Θ : B → U → Matrix (Fin M) (Fin M) ℂ) (σZSq : ℝ) (δ : U → ℝ)
    (w : B → U → EuclideanSpace ℂ (Fin M)) (γ ν : U → ℝ) (u : U) {x : ℝ} (hx : -1 < x) :
    HasDerivAt (fun t ↦ lagrangianP2 C E hHat Θ σZSq δ w (Function.update γ u t) ν) 0 x ↔
      ν u = δ u / (1 + x) := by
  have hd := hasDerivAt_lagrangianP2_coord C E hHat Θ σZSq δ w γ ν u hx
  refine ⟨fun h0 ↦ by linarith [h0.unique hd], fun hν ↦ ?_⟩
  rwa [show δ u / (1 + x) - ν u = 0 by linarith] at hd

/-- Identity relating `δ u / (1 + sinrP2 ... u)` to `δ u * denomB ... u / totalDenom ... u`. -/
theorem div_one_add_sinrP2_eq [Fintype B] [DecidableEq U]
    (C : U → Finset B) (E : B → Finset U) (hCE : ∀ r u, u ∈ E r ↔ r ∈ C u)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    {σZSq : ℝ} (hΘ : ∀ r' u', (Θ r' u').PosSemidef) (hσ : 0 < σZSq) (δ : U → ℝ)
    (w : B → U → EuclideanSpace ℂ (Fin M)) (u : U) :
    δ u / (1 + sinrP2 C E hHat Θ σZSq w u) =
      δ u * denomB E hHat Θ σZSq w u / totalDenom E hHat Θ σZSq w u := by
  have hBne : denomB E hHat Θ σZSq w u ≠ 0 := (denomB_pos E hHat Θ hΘ hσ w u).ne'
  have hTne : totalDenom E hHat Θ σZSq w u ≠ 0 := (totalDenom_pos E hHat Θ hΘ hσ w u).ne'
  have hsum := sigPower_add_denomB_eq_totalDenom C E hCE hHat Θ σZSq w u
  have h1s : 1 + sinrP2 C E hHat Θ σZSq w u =
      totalDenom E hHat Θ σZSq w u / denomB E hHat Θ σZSq w u := by
    rw [sinrP2_def, ← hsum]; field_simp; ring
  rw [h1s]; field_simp

/-- Substituting the optimal multiplier `ν u = δ u * denomB ... u / totalDenom ... u` into
`lagrangianP2` yields `f1Obj` identically for all `γ`. -/
theorem lagrangianP2_eq_f1Obj_at_multiplier [Fintype B] [Fintype U] [DecidableEq U]
    (C : U → Finset B) (E : B → Finset U) (hCE : ∀ r u, u ∈ E r ↔ r ∈ C u)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    {σZSq : ℝ} (hΘ : ∀ r' u', (Θ r' u').PosSemidef) (hσ : 0 < σZSq) (δ : U → ℝ)
    (w : B → U → EuclideanSpace ℂ (Fin M)) (γ ν : U → ℝ)
    (hν : ∀ u, ν u = δ u * denomB E hHat Θ σZSq w u / totalDenom E hHat Θ σZSq w u) :
    lagrangianP2 C E hHat Θ σZSq δ w γ ν = f1Obj C E hHat Θ σZSq δ w γ := by
  rw [lagrangianP2_def, f1Obj_def, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hB : denomB E hHat Θ σZSq w u ≠ 0 := (denomB_pos E hHat Θ hΘ hσ w u).ne'
  have hT : totalDenom E hHat Θ σZSq w u ≠ 0 := (totalDenom_pos E hHat Θ hΘ hσ w u).ne'
  have hsum := sigPower_add_denomB_eq_totalDenom C E hCE hHat Θ σZSq w u
  rw [hν u, sinrP2_def]; field_simp; rw [← hsum]; ring

/-- Variant of `lagrangianP2_eq_f1Obj_at_multiplier` expressed in terms of
`ν u = δ u / (1 + sinrP2 C E hHat Θ σZSq w u)`. -/
theorem lagrangianP2_eq_f1Obj_at_sinr_multiplier [Fintype B] [Fintype U] [DecidableEq U]
    (C : U → Finset B) (E : B → Finset U) (hCE : ∀ r u, u ∈ E r ↔ r ∈ C u)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    {σZSq : ℝ} (hΘ : ∀ r' u', (Θ r' u').PosSemidef) (hσ : 0 < σZSq) (δ : U → ℝ)
    (w : B → U → EuclideanSpace ℂ (Fin M)) (γ ν : U → ℝ)
    (hν : ∀ u, ν u = δ u / (1 + sinrP2 C E hHat Θ σZSq w u)) :
    lagrangianP2 C E hHat Θ σZSq δ w γ ν = f1Obj C E hHat Θ σZSq δ w γ :=
  lagrangianP2_eq_f1Obj_at_multiplier C E hCE hHat Θ hΘ hσ δ w γ ν fun u ↦
    (hν u).trans (div_one_add_sinrP2_eq C E hCE hHat Θ hΘ hσ δ w u)

/-- Under bipartite cluster duality `u ∈ E r ↔ r ∈ C u`, `f1Obj` coincides identically with
`Optimization.FractionalProgramming.logSinrDualObj` on `Finset.univ`. -/
theorem f1Obj_eq_logSinrDualObj [Fintype B] [Fintype U] [DecidableEq U]
    (C : U → Finset B) (E : B → Finset U) (hCE : ∀ r u, u ∈ E r ↔ r ∈ C u)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (σZSq : ℝ) (δ : U → ℝ) (w : B → U → EuclideanSpace ℂ (Fin M)) (γ : U → ℝ) :
    f1Obj C E hHat Θ σZSq δ w γ =
      Optimization.FractionalProgramming.logSinrDualObj Finset.univ δ (sigPower C hHat w)
        (denomB E hHat Θ σZSq w) γ := by
  rw [f1Obj_def, Optimization.FractionalProgramming.logSinrDualObj_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Optimization.lagrangianDualLogTerm_apply,
    sigPower_add_denomB_eq_totalDenom C E hCE hHat Θ σZSq w u, mul_add]

/-- Evaluating `f1Obj` at the exact SINR vector `sinrP2 C E hHat Θ σZSq w` recovers `wsrP2`. -/
theorem f1Obj_sinrP2 [Fintype B] [Fintype U] [DecidableEq U]
    (C : U → Finset B) (E : B → Finset U) (hCE : ∀ r u, u ∈ E r ↔ r ∈ C u)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    {σZSq : ℝ} (hΘ : ∀ r' u', (Θ r' u').PosSemidef) (hσ : 0 < σZSq) (δ : U → ℝ)
    (w : B → U → EuclideanSpace ℂ (Fin M)) :
    f1Obj C E hHat Θ σZSq δ w (sinrP2 C E hHat Θ σZSq w) = wsrP2 C E hHat Θ σZSq δ w := by
  rw [f1Obj_eq_logSinrDualObj C E hCE,
    Optimization.FractionalProgramming.logSinrDualObj_def, wsrP2_def]
  exact Finset.sum_congr rfl fun u _ ↦ by
    rw [sinrP2_def, Optimization.lagrangianDualLogTerm_div
      (sigPower_nonneg C hHat w u) (denomB_pos E hHat Θ hΘ hσ w u)]

/-- Upper bound: for nonnegative weights `δ` and `∀ u, -1 < γ u`, `f1Obj` is bounded above by
`wsrP2`. -/
theorem f1Obj_le_wsrP2 [Fintype B] [Fintype U] [DecidableEq U]
    (C : U → Finset B) (E : B → Finset U) (hCE : ∀ r u, u ∈ E r ↔ r ∈ C u)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    {σZSq : ℝ} (hΘ : ∀ r' u', (Θ r' u').PosSemidef) (hσ : 0 < σZSq) {δ : U → ℝ}
    (hδ : ∀ u, 0 ≤ δ u) (w : B → U → EuclideanSpace ℂ (Fin M)) {γ : U → ℝ} (hγ : ∀ u, -1 < γ u) :
    f1Obj C E hHat Θ σZSq δ w γ ≤ wsrP2 C E hHat Θ σZSq δ w := by
  rw [f1Obj_eq_logSinrDualObj C E hCE, wsrP2_def]; simp_rw [sinrP2_def]
  exact Optimization.FractionalProgramming.logSinrDualObj_le_sum_log Finset.univ (fun u _ ↦ hδ u)
    (fun u _ ↦ sigPower_nonneg C hHat w u) (fun u _ ↦ denomB_pos E hHat Θ hΘ hσ w u)
    fun u _ ↦ hγ u

/-- Unique attainment in `γ`: for strictly positive `δ` and `∀ u, -1 < γ u`, `f1Obj` equals
`wsrP2` if and only if `γ u = sinrP2 C E hHat Θ σZSq w u` for every `u`. -/
theorem f1Obj_eq_wsrP2_iff [Fintype B] [Fintype U] [DecidableEq U]
    (C : U → Finset B) (E : B → Finset U) (hCE : ∀ r u, u ∈ E r ↔ r ∈ C u)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    {σZSq : ℝ} (hΘ : ∀ r' u', (Θ r' u').PosSemidef) (hσ : 0 < σZSq) {δ : U → ℝ}
    (hδ : ∀ u, 0 < δ u) (w : B → U → EuclideanSpace ℂ (Fin M)) {γ : U → ℝ} (hγ : ∀ u, -1 < γ u) :
    f1Obj C E hHat Θ σZSq δ w γ = wsrP2 C E hHat Θ σZSq δ w ↔
      ∀ u, γ u = sinrP2 C E hHat Θ σZSq w u := by
  rw [f1Obj_eq_logSinrDualObj C E hCE, wsrP2_def]; simp_rw [sinrP2_def]
  simpa only [Finset.mem_univ, forall_true_left] using
    Optimization.FractionalProgramming.logSinrDualObj_eq_sum_log_iff Finset.univ (fun u _ ↦ hδ u)
      (fun u _ ↦ sigPower_nonneg C hHat w u) (fun u _ ↦ denomB_pos E hHat Θ hΘ hσ w u)
      fun u _ ↦ hγ u

/-- Greatest-element characterization of `γ ↦ f1Obj ... w γ` over `{γ | ∀ u, 0 ≤ γ u}`. -/
theorem isGreatest_f1Obj_Ici [Fintype B] [Fintype U] [DecidableEq U]
    (C : U → Finset B) (E : B → Finset U) (hCE : ∀ r u, u ∈ E r ↔ r ∈ C u)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    {σZSq : ℝ} (hΘ : ∀ r' u', (Θ r' u').PosSemidef) (hσ : 0 < σZSq) {δ : U → ℝ}
    (hδ : ∀ u, 0 ≤ δ u) (w : B → U → EuclideanSpace ℂ (Fin M)) :
    IsGreatest (f1Obj C E hHat Θ σZSq δ w '' {γ : U → ℝ | ∀ u, 0 ≤ γ u})
      (wsrP2 C E hHat Θ σZSq δ w) := by
  rw [show f1Obj C E hHat Θ σZSq δ w '' {γ : U → ℝ | ∀ u, 0 ≤ γ u} =
        Optimization.FractionalProgramming.logSinrDualObj Finset.univ δ (sigPower C hHat w)
          (denomB E hHat Θ σZSq w) '' {γ : U → ℝ | ∀ u ∈ Finset.univ, 0 ≤ γ u} from by
      ext y; simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_univ, forall_true_left,
        f1Obj_eq_logSinrDualObj C E hCE], wsrP2_def]
  simp_rw [sinrP2_def]
  exact Optimization.FractionalProgramming.isGreatest_logSinrDualObj Finset.univ (fun u _ ↦ hδ u)
    (fun u _ ↦ sigPower_nonneg C hHat w u) (fun u _ ↦ denomB_pos E hHat Θ hΘ hσ w u)

/-- Joint strict concavity of `γ ↦ f1Obj C E hHat Θ σZSq δ w γ` on `{γ | ∀ u, -1 < γ u}` when
every user weight `δ u` is strictly positive. -/
theorem strictConcaveOn_f1Obj_gamma [Fintype B] [Fintype U]
    (C : U → Finset B) (E : B → Finset U) (hHat : B → U → EuclideanSpace ℂ (Fin M))
    (Θ : B → U → Matrix (Fin M) (Fin M) ℂ) (σZSq : ℝ) {δ : U → ℝ} (hδ : ∀ u, 0 < δ u)
    (w : B → U → EuclideanSpace ℂ (Fin M)) :
    StrictConcaveOn ℝ {γ : U → ℝ | ∀ u, -1 < γ u} (f1Obj C E hHat Θ σZSq δ w) := by
  refine ⟨fun γ₁ hγ₁ γ₂ hγ₂ t₁ t₂ ht₁ ht₂ hsum u ↦ ?_,
    fun γ₁ hγ₁ γ₂ hγ₂ hne t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hγ₁ hγ₂ ⊢
    by_cases ht₁0 : t₁ = 0
    · rw [ht₁0, show t₂ = 1 by linarith, zero_mul, one_mul, zero_add]; exact hγ₂ u
    · have : 0 < t₁ := lt_of_le_of_ne ht₁ (Ne.symm ht₁0); nlinarith [hγ₁ u, hγ₂ u]
  · obtain ⟨u₀, hu₀⟩ := Function.ne_iff.1 hne
    let sc (u : U) := strictConcaveOn_logAffineTerm (δ u)
      (sigPower C hHat w u / totalDenom E hHat Θ σZSq w u) (hδ u)
    simp only [f1Obj_def, smul_eq_mul, Pi.add_apply, Pi.smul_apply, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_lt_sum (fun u _ ↦ ?_) ⟨u₀, Finset.mem_univ u₀, ?_⟩
    · simpa only [smul_eq_mul, mul_div_assoc] using
        (sc u).concaveOn.2 (hγ₁ u) (hγ₂ u) ht₁.le ht₂.le hsum
    · simpa only [smul_eq_mul, mul_div_assoc] using
        (sc u₀).2 (hγ₁ u₀) (hγ₂ u₀) hu₀ ht₁ ht₂ hsum

/-- Per-coordinate strict concavity of `x ↦ f1Obj C E hHat Θ σZSq δ w (Function.update γ u x)`
on `Set.Ioi (-1 : ℝ)` when `0 < δ u`. -/
theorem strictConcaveOn_f1Obj_coord [Fintype B] [Fintype U] [DecidableEq U]
    (C : U → Finset B) (E : B → Finset U) (hHat : B → U → EuclideanSpace ℂ (Fin M))
    (Θ : B → U → Matrix (Fin M) (Fin M) ℂ) (σZSq : ℝ) {δ : U → ℝ}
    (w : B → U → EuclideanSpace ℂ (Fin M)) (γ : U → ℝ) {u : U} (hδ : 0 < δ u) :
    StrictConcaveOn ℝ (Set.Ioi (-1 : ℝ))
      (fun x ↦ f1Obj C E hHat Θ σZSq δ w (Function.update γ u x)) := by
  rw [f1Obj_update_eq]
  exact (strictConcaveOn_logAffineTerm (δ u)
    (sigPower C hHat w u / totalDenom E hHat Θ σZSq w u) hδ).add_const _

/-- Exact coordinate derivative of `f1Obj` with respect to `γ u` at `x > -1`. -/
theorem hasDerivAt_f1Obj_coord [Fintype B] [Fintype U] [DecidableEq U]
    (C : U → Finset B) (E : B → Finset U) (hHat : B → U → EuclideanSpace ℂ (Fin M))
    (Θ : B → U → Matrix (Fin M) (Fin M) ℂ) (σZSq : ℝ) (δ : U → ℝ)
    (w : B → U → EuclideanSpace ℂ (Fin M)) (γ : U → ℝ) (u : U) {x : ℝ} (hx : -1 < x) :
    HasDerivAt (fun t ↦ f1Obj C E hHat Θ σZSq δ w (Function.update γ u t))
      (δ u * ((1 + x)⁻¹ - 1 + sigPower C hHat w u / totalDenom E hHat Θ σZSq w u)) x := by
  rw [f1Obj_update_eq]
  have h1 := ((((hasDerivAt_id x).const_add 1).log (by dsimp; linarith)).fun_sub
    (hasDerivAt_id x)).const_mul (δ u)
  have h2 := (((hasDerivAt_id x).const_add 1).mul_const
    (sigPower C hHat w u / totalDenom E hHat Θ σZSq w u)).const_mul (δ u)
  have hcomb := (h1.fun_add h2).add_const
    ((∑ u' ∈ Finset.univ.erase u, δ u' * (Real.log (1 + γ u') - γ u')) +
      ∑ u' ∈ Finset.univ.erase u,
        δ u' * ((1 + γ u') * sigPower C hHat w u' / totalDenom E hHat Θ σZSq w u'))
  rw [one_div, one_mul, ← mul_add] at hcomb; exact hcomb

/-- First-order stationarity of `f1Obj` with respect to `γ u` at `x > -1`: when `0 < δ u`,
`u ∈ E r ↔ r ∈ C u`, `Θ` is PSD, and `0 < σZSq`, the coordinate derivative vanishes if and only
if `x = sinrP2 C E hHat Θ σZSq w u`. -/
theorem hasDerivAt_f1Obj_gamma_zero_iff [Fintype B] [Fintype U] [DecidableEq U]
    (C : U → Finset B) (E : B → Finset U) (hCE : ∀ r u, u ∈ E r ↔ r ∈ C u)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    {σZSq : ℝ} (hΘ : ∀ r' u', (Θ r' u').PosSemidef) (hσ : 0 < σZSq) {δ : U → ℝ}
    (w : B → U → EuclideanSpace ℂ (Fin M)) (γ : U → ℝ) {u : U} (hδ : 0 < δ u) {x : ℝ}
    (hx : -1 < x) :
    HasDerivAt (fun t ↦ f1Obj C E hHat Θ σZSq δ w (Function.update γ u t)) 0 x ↔
      x = sinrP2 C E hHat Θ σZSq w u := by
  have hd := hasDerivAt_f1Obj_coord C E hHat Θ σZSq δ w γ u hx
  have hBne : denomB E hHat Θ σZSq w u ≠ 0 := (denomB_pos E hHat Θ hΘ hσ w u).ne'
  have hTne : totalDenom E hHat Θ σZSq w u ≠ 0 := (totalDenom_pos E hHat Θ hΘ hσ w u).ne'
  have h1xne : 1 + x ≠ 0 := by linarith
  have hsum := sigPower_add_denomB_eq_totalDenom C E hCE hHat Θ σZSq w u
  have hderiv_eq : δ u * ((1 + x)⁻¹ - 1 + sigPower C hHat w u / totalDenom E hHat Θ σZSq w u) =
      0 ↔ x = sinrP2 C E hHat Θ σZSq w u := by
    rw [mul_eq_zero, or_iff_right hδ.ne', sinrP2_def,
      show (1 + x)⁻¹ - 1 + sigPower C hHat w u / totalDenom E hHat Θ σZSq w u =
        (denomB E hHat Θ σZSq w u * (sigPower C hHat w u / denomB E hHat Θ σZSq w u - x)) /
          ((1 + x) * totalDenom E hHat Θ σZSq w u) by field_simp; rw [← hsum]; ring,
      div_eq_zero_iff, mul_eq_zero, mul_eq_zero]
    rw [or_iff_left (not_or.2 ⟨h1xne, hTne⟩), or_iff_right hBne, sub_eq_zero, eq_comm]
  exact ⟨fun h0 ↦ hderiv_eq.1 (h0.unique hd).symm, fun hxsinr ↦ (hderiv_eq.2 hxsinr) ▸ hd⟩

/-- Global problem equivalence `(P2)` ↔ `(P3)` in optimal values: `val` is the greatest value of
`wsrP2` over `{w | IsFeasibleP2 E α p w}` if and only if `val` is the greatest value of `f1Obj`
over `{p' | IsFeasibleP2 E α p p'.1 ∧ ∀ u, 0 ≤ p'.2 u}`. -/
theorem isGreatest_wsrP2_iff_isGreatest_f1Obj [Fintype B] [Fintype U] [DecidableEq U]
    (C : U → Finset B) (E : B → Finset U) (hCE : ∀ r u, u ∈ E r ↔ r ∈ C u)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    {σZSq : ℝ} (hΘ : ∀ r' u', (Θ r' u').PosSemidef) (hσ : 0 < σZSq) {δ : U → ℝ}
    (hδ : ∀ u, 0 ≤ δ u) (α : B → U → ℝ) (p val : ℝ) :
    IsGreatest (wsrP2 C E hHat Θ σZSq δ '' {w | IsFeasibleP2 E α p w}) val ↔
      IsGreatest
        ((fun p' : (B → U → EuclideanSpace ℂ (Fin M)) × (U → ℝ) ↦
          f1Obj C E hHat Θ σZSq δ p'.1 p'.2) ''
          {p' | IsFeasibleP2 E α p p'.1 ∧ ∀ u, 0 ≤ p'.2 u}) val :=
  isGreatest_image_iff_of_lift (fun w ↦ (w, sinrP2 C E hHat Θ σZSq w)) Prod.fst
    (fun w hw ↦ ⟨hw, fun u ↦ sinrP2_nonneg C E hHat Θ hΘ hσ w u⟩)
    (fun w ↦ f1Obj_sinrP2 C E hCE hHat Θ hΘ hσ δ w)
    (fun ⟨w, γ⟩ ⟨hw, hγ⟩ ↦ ⟨hw, f1Obj_le_wsrP2 C E hCE hHat Θ hΘ hσ hδ w
      fun u ↦ by linarith [hγ u]⟩) val

/-- Global maximizer equivalence between `(P2)` and `(P3)` for strictly positive weights `δ`. -/
theorem isMaxOn_wsrP2_iff_isMaxOn_f1Obj [Fintype B] [Fintype U] [DecidableEq U]
    (C : U → Finset B) (E : B → Finset U) (hCE : ∀ r u, u ∈ E r ↔ r ∈ C u)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    {σZSq : ℝ} (hΘ : ∀ r' u', (Θ r' u').PosSemidef) (hσ : 0 < σZSq) {δ : U → ℝ}
    (hδ : ∀ u, 0 < δ u) (α : B → U → ℝ) (p : ℝ)
    (w : B → U → EuclideanSpace ℂ (Fin M)) (γ : U → ℝ) :
    (IsFeasibleP2 E α p w ∧ (∀ u, 0 ≤ γ u) ∧
      IsMaxOn (fun p' : (B → U → EuclideanSpace ℂ (Fin M)) × (U → ℝ) ↦
          f1Obj C E hHat Θ σZSq δ p'.1 p'.2)
        {p' | IsFeasibleP2 E α p p'.1 ∧ ∀ u, 0 ≤ p'.2 u} (w, γ)) ↔
      (IsFeasibleP2 E α p w ∧
        IsMaxOn (wsrP2 C E hHat Θ σZSq δ) {w' | IsFeasibleP2 E α p w'} w ∧
        ∀ u, γ u = sinrP2 C E hHat Θ σZSq w u) := by
  have hδ0 : ∀ u, 0 ≤ δ u := fun u ↦ (hδ u).le
  have hiff (hw : IsFeasibleP2 E α p w) (hγ : ∀ u, 0 ≤ γ u) := isMaxOn_iff_of_lift
    (wsrP2 C E hHat Θ σZSq δ) (fun p' : (B → U → EuclideanSpace ℂ (Fin M)) × (U → ℝ) ↦
      f1Obj C E hHat Θ σZSq δ p'.1 p'.2)
    (IsFeasibleP2 E α p) (fun p' ↦ IsFeasibleP2 E α p p'.1 ∧ ∀ u, 0 ≤ p'.2 u)
    (fun w' ↦ (w', sinrP2 C E hHat Θ σZSq w')) Prod.fst
    (fun w' hw' ↦ ⟨hw', fun u ↦ sinrP2_nonneg C E hHat Θ hΘ hσ w' u⟩)
    (fun w' ↦ f1Obj_sinrP2 C E hCE hHat Θ hΘ hσ δ w')
    (fun ⟨w', γ'⟩ ⟨hw', hγ'⟩ ↦ ⟨hw', f1Obj_le_wsrP2 C E hCE hHat Θ hΘ hσ hδ0 w'
      fun u ↦ by linarith [hγ' u]⟩) (w, γ) ⟨hw, hγ⟩
  constructor
  · rintro ⟨hw, hγ, hmax⟩; obtain ⟨hmax', hγeq⟩ := (hiff hw hγ).1 hmax
    exact ⟨hw, hmax', (f1Obj_eq_wsrP2_iff C E hCE hHat Θ hΘ hσ hδ w
      fun u ↦ by linarith [hγ u]).1 hγeq⟩
  · rintro ⟨hw, hmax, hγ⟩
    have hγnn : ∀ u, 0 ≤ γ u := fun u ↦ (hγ u).symm ▸ sinrP2_nonneg C E hHat Θ hΘ hσ w u
    exact ⟨hw, hγnn, (hiff hw hγnn).2 ⟨hmax, (f1Obj_eq_wsrP2_iff C E hCE hHat Θ hΘ hσ hδ w
      fun u ↦ by linarith [hγnn u]).2 hγ⟩⟩

end LagrangianDualTransform

section ReorderingAndQuadraticTransform

variable {B U : Type*} {M : ℕ}

/-- User-to-RRH reordering identity (Proposition 2, first step): under `u ∈ E r ↔ r ∈ C u`,
`f1Obj` decomposes as `∑ u, δ u * (log (1 + γ u) - γ u) + ∑ r, f2Term E hHat Θ σZSq δ r w γ`. -/
theorem f1Obj_eq_add_sum_f2Term [Fintype B] [Fintype U]
    (C : U → Finset B) (E : B → Finset U) (hCE : ∀ r u, u ∈ E r ↔ r ∈ C u)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (σZSq : ℝ) (δ : U → ℝ) (w : B → U → EuclideanSpace ℂ (Fin M)) (γ : U → ℝ) :
    f1Obj C E hHat Θ σZSq δ w γ =
      ∑ u : U, δ u * (Real.log (1 + γ u) - γ u) +
        ∑ r : B, f2Term E hHat Θ σZSq δ r w γ := by
  classical
  rw [f1Obj_def]; congr 1
  simp_rw [f2Term_def, sigPower_def, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
  let g : B → U → ℝ := fun r u ↦
    δ u * ((1 + γ u) * ‖⟪hHat r u, w r u⟫_ℂ‖ ^ 2 / totalDenom E hHat Θ σZSq w u)
  change (∑ u : U, ∑ r ∈ C u, g r u) = ∑ r : B, ∑ u ∈ E r, g r u
  have hL : ∀ u : U, ∑ r ∈ C u, g r u = ∑ r : B, if r ∈ C u then g r u else 0 := fun u ↦ by
    rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
  have hR : ∀ r : B, ∑ u ∈ E r, g r u = ∑ u : U, if u ∈ E r then g r u else 0 := fun r ↦ by
    rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
  simp_rw [hL, hR]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun u _ ↦ by simp [hCE r u]

/-- Identification of `f3Term` with `Optimization.FractionalProgramming.quadTransformSum`. -/
theorem f3Term_eq_quadTransformSum [Fintype B] (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (σZSq : ℝ) (δ : U → ℝ) (r : B) (w : B → U → EuclideanSpace ℂ (Fin M)) (γ : U → ℝ)
    (βr : U → ℂ) :
    f3Term E hHat Θ σZSq δ r w γ βr =
      Optimization.FractionalProgramming.quadTransformSum (E r) (fun _ ↦ 1)
        (fun u ↦ (Real.sqrt (δ u * (1 + γ u)) : ℂ) * ⟪w r u, hHat r u⟫_ℂ)
        (fun u ↦ totalDenom E hHat Θ σZSq w u) βr := by
  rw [f3Term_def, Optimization.FractionalProgramming.quadTransformSum_def]
  exact Finset.sum_congr rfl fun u _ ↦ by
    rw [Optimization.FractionalProgramming.quadTransformTerm_def, one_mul]

private theorem f2Term_eq_sum_div [Fintype B] (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (σZSq : ℝ) {δ : U → ℝ} {r : B} (w : B → U → EuclideanSpace ℂ (Fin M)) {γ : U → ℝ}
    (hδ : ∀ u ∈ E r, 0 ≤ δ u) (hγ : ∀ u ∈ E r, -1 ≤ γ u) :
    f2Term E hHat Θ σZSq δ r w γ =
      ∑ u ∈ E r, (1 : ℝ) *
        (‖(Real.sqrt (δ u * (1 + γ u)) : ℂ) * ⟪w r u, hHat r u⟫_ℂ‖ ^ 2 /
          totalDenom E hHat Θ σZSq w u) := by
  rw [f2Term_def]; refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hnn : 0 ≤ δ u * (1 + γ u) := mul_nonneg (hδ u hu) (by linarith [hγ u hu])
  rw [one_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt hnn, ← inner_conj_symm (hHat r u) (w r u), RCLike.norm_conj]
  ring

/-- Upper bound for `f3Term`: for PSD `Θ`, `0 < σZSq`, `0 ≤ δ u`, and `-1 ≤ γ u` on `E r`,
`f3Term E hHat Θ σZSq δ r w γ βr ≤ f2Term E hHat Θ σZSq δ r w γ`. -/
theorem f3Term_le_f2Term [Fintype B] (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    {σZSq : ℝ} (hΘ : ∀ r' u', (Θ r' u').PosSemidef) (hσ : 0 < σZSq) {δ : U → ℝ} (r : B)
    (w : B → U → EuclideanSpace ℂ (Fin M)) {γ : U → ℝ} (hδ : ∀ u ∈ E r, 0 ≤ δ u)
    (hγ : ∀ u ∈ E r, -1 ≤ γ u) (βr : U → ℂ) :
    f3Term E hHat Θ σZSq δ r w γ βr ≤ f2Term E hHat Θ σZSq δ r w γ := by
  rw [f3Term_eq_quadTransformSum, f2Term_eq_sum_div E hHat Θ σZSq w hδ hγ]
  exact Optimization.FractionalProgramming.quadTransformSum_le_sum_div (E r)
    (fun _ _ ↦ zero_le_one) _ (fun u _ ↦ totalDenom_pos E hHat Θ hΘ hσ w u) βr

/-- Unique attainment for `f3Term`: for PSD `Θ`, `0 < σZSq`, `0 ≤ δ u`, and `-1 ≤ γ u` on `E r`,
`f3Term E hHat Θ σZSq δ r w γ βr = f2Term E hHat Θ σZSq δ r w γ` if and only if
`βr u = optBeta E hHat Θ σZSq δ w γ r u` for all `u ∈ E r`. -/
theorem f3Term_eq_f2Term_iff [Fintype B] (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    {σZSq : ℝ} (hΘ : ∀ r' u', (Θ r' u').PosSemidef) (hσ : 0 < σZSq) {δ : U → ℝ} (r : B)
    (w : B → U → EuclideanSpace ℂ (Fin M)) {γ : U → ℝ} (hδ : ∀ u ∈ E r, 0 ≤ δ u)
    (hγ : ∀ u ∈ E r, -1 ≤ γ u) (βr : U → ℂ) :
    f3Term E hHat Θ σZSq δ r w γ βr = f2Term E hHat Θ σZSq δ r w γ ↔
      ∀ u ∈ E r, βr u = optBeta E hHat Θ σZSq δ w γ r u := by
  rw [f3Term_eq_quadTransformSum, f2Term_eq_sum_div E hHat Θ σZSq w hδ hγ,
    Optimization.FractionalProgramming.quadTransformSum_eq_sum_div_iff (E r)
      (fun _ _ ↦ zero_lt_one) _ (fun u _ ↦ totalDenom_pos E hHat Θ hΘ hσ w u) βr]
  exact forall₂_congr fun u _ ↦ by rw [optBeta_def]; exact Iff.rfl

/-- Greatest-element characterization of `βr ↦ f3Term E hHat Θ σZSq δ r w γ βr` on `U → ℂ`. -/
theorem isGreatest_range_f3Term [Fintype B] (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    {σZSq : ℝ} (hΘ : ∀ r' u', (Θ r' u').PosSemidef) (hσ : 0 < σZSq) {δ : U → ℝ} (r : B)
    (w : B → U → EuclideanSpace ℂ (Fin M)) {γ : U → ℝ} (hδ : ∀ u ∈ E r, 0 ≤ δ u)
    (hγ : ∀ u ∈ E r, -1 ≤ γ u) :
    IsGreatest (Set.range (f3Term E hHat Θ σZSq δ r w γ)) (f2Term E hHat Θ σZSq δ r w γ) := by
  rw [show Set.range (f3Term E hHat Θ σZSq δ r w γ) =
        Set.range (Optimization.FractionalProgramming.quadTransformSum (E r) (fun _ ↦ 1)
          (fun u ↦ (Real.sqrt (δ u * (1 + γ u)) : ℂ) * ⟪w r u, hHat r u⟫_ℂ)
          (fun u ↦ totalDenom E hHat Θ σZSq w u)) from by
      ext y; simp only [Set.mem_range, f3Term_eq_quadTransformSum],
    f2Term_eq_sum_div E hHat Θ σZSq w hδ hγ]
  exact Optimization.FractionalProgramming.isGreatest_range_quadTransformSum (E r)
    (fun _ _ ↦ zero_le_one) _ (fun u _ ↦ totalDenom_pos E hHat Θ hΘ hσ w u)

/-- Concavity of `βr ↦ f3Term E hHat Θ σZSq δ r w γ βr` on `U → ℂ` under PSD `Θ` and `0 < σZSq`.
-/
theorem concaveOn_f3Term_beta [Fintype B] (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    {σZSq : ℝ} (hΘ : ∀ r' u', (Θ r' u').PosSemidef) (hσ : 0 < σZSq) (δ : U → ℝ) (r : B)
    (w : B → U → EuclideanSpace ℂ (Fin M)) (γ : U → ℝ) :
    ConcaveOn ℝ Set.univ (f3Term E hHat Θ σZSq δ r w γ) := by
  rw [show f3Term E hHat Θ σZSq δ r w γ =
      Optimization.FractionalProgramming.quadTransformSum (E r) (fun _ ↦ 1)
        (fun u ↦ (Real.sqrt (δ u * (1 + γ u)) : ℂ) * ⟪w r u, hHat r u⟫_ℂ)
        (fun u ↦ totalDenom E hHat Θ σZSq w u) from
    funext fun βr ↦ f3Term_eq_quadTransformSum E hHat Θ σZSq δ r w γ βr]
  exact Optimization.FractionalProgramming.concaveOn_quadTransformSum (E r)
    (fun _ _ ↦ zero_le_one) _ (fun u _ ↦ (totalDenom_pos E hHat Θ hΘ hσ w u).le)

/-- Per-coordinate strict concavity of `z ↦ f3Term E hHat Θ σZSq δ r w γ (Function.update βr u z)`
on `ℂ` whenever `u ∈ E r`, `Θ` is PSD, and `0 < σZSq`. -/
theorem strictConcaveOn_f3Term_coord [Fintype B] [DecidableEq U]
    (E : B → Finset U) (hHat : B → U → EuclideanSpace ℂ (Fin M))
    (Θ : B → U → Matrix (Fin M) (Fin M) ℂ) {σZSq : ℝ}
    (hΘ : ∀ r' u', (Θ r' u').PosSemidef) (hσ : 0 < σZSq) (δ : U → ℝ) (r : B)
    (w : B → U → EuclideanSpace ℂ (Fin M)) (γ : U → ℝ) (βr : U → ℂ) {u : U}
    (hu : u ∈ E r) :
    StrictConcaveOn ℝ Set.univ
      (fun z : ℂ ↦ f3Term E hHat Θ σZSq δ r w γ (Function.update βr u z)) := by
  let a : ℂ := (Real.sqrt (δ u * (1 + γ u)) : ℂ) * ⟪w r u, hHat r u⟫_ℂ
  rw [show (fun z : ℂ ↦ f3Term E hHat Θ σZSq δ r w γ (Function.update βr u z)) =
      fun z : ℂ ↦
        Optimization.FractionalProgramming.quadTransformTerm a (totalDenom E hHat Θ σZSq w u) z +
          ∑ u' ∈ (E r).erase u, Optimization.FractionalProgramming.quadTransformTerm
            ((Real.sqrt (δ u' * (1 + γ u')) : ℂ) * ⟪w r u', hHat r u'⟫_ℂ)
            (totalDenom E hHat Θ σZSq w u') (βr u') from by
    ext z; rw [f3Term_eq_quadTransformSum,
      Optimization.FractionalProgramming.quadTransformSum_def,
      ← Finset.add_sum_erase (E r) _ hu]
    simp only [one_mul, Function.update_self]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun u' hu' ↦
      by rw [Function.update_of_ne (Finset.ne_of_mem_erase hu')])]
  exact (Optimization.FractionalProgramming.strictConcaveOn_quadTransformTerm a
    (totalDenom_pos E hHat Θ hΘ hσ w u)).add_const _

/-- Upper bound for `f4Obj`: under `u ∈ E r ↔ r ∈ C u`, PSD `Θ`, `0 < σZSq`, `0 ≤ δ u`, and
`-1 ≤ γ u`, `f4Obj E hHat Θ σZSq δ w γ β ≤ f1Obj C E hHat Θ σZSq δ w γ`. -/
theorem f4Obj_le_f1Obj [Fintype B] [Fintype U] (C : U → Finset B)
    (E : B → Finset U) (hCE : ∀ r u, u ∈ E r ↔ r ∈ C u)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    {σZSq : ℝ} (hΘ : ∀ r' u', (Θ r' u').PosSemidef) (hσ : 0 < σZSq) {δ : U → ℝ}
    (hδ : ∀ u, 0 ≤ δ u) (w : B → U → EuclideanSpace ℂ (Fin M)) {γ : U → ℝ} (hγ : ∀ u, -1 ≤ γ u)
    (β : B → U → ℂ) : f4Obj E hHat Θ σZSq δ w γ β ≤ f1Obj C E hHat Θ σZSq δ w γ := by
  rw [f4Obj_def, f1Obj_eq_add_sum_f2Term C E hCE]
  exact add_le_add_right (Finset.sum_le_sum fun r _ ↦
    f3Term_le_f2Term E hHat Θ hΘ hσ r w (fun u _ ↦ hδ u) (fun u _ ↦ hγ u) (β r)) _

/-- Unique attainment in `β` for `f4Obj = f1Obj`. -/
theorem f4Obj_eq_f1Obj_iff [Fintype B] [Fintype U] (C : U → Finset B)
    (E : B → Finset U) (hCE : ∀ r u, u ∈ E r ↔ r ∈ C u)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    {σZSq : ℝ} (hΘ : ∀ r' u', (Θ r' u').PosSemidef) (hσ : 0 < σZSq) {δ : U → ℝ}
    (hδ : ∀ u, 0 ≤ δ u) (w : B → U → EuclideanSpace ℂ (Fin M)) {γ : U → ℝ} (hγ : ∀ u, -1 ≤ γ u)
    (β : B → U → ℂ) :
    f4Obj E hHat Θ σZSq δ w γ β = f1Obj C E hHat Θ σZSq δ w γ ↔
      ∀ r : B, ∀ u ∈ E r, β r u = optBeta E hHat Θ σZSq δ w γ r u := by
  rw [f4Obj_def, f1Obj_eq_add_sum_f2Term C E hCE, add_left_cancel_iff,
    Finset.sum_eq_sum_iff_of_le (fun r _ ↦
      f3Term_le_f2Term E hHat Θ hΘ hσ r w (fun u _ ↦ hδ u) (fun u _ ↦ hγ u) (β r))]
  simp only [Finset.mem_univ, forall_true_left]
  exact forall_congr' fun r ↦
    f3Term_eq_f2Term_iff E hHat Θ hΘ hσ r w (fun u _ ↦ hδ u) (fun u _ ↦ hγ u) (β r)

/-- Evaluating `f4Obj` at `optBeta E hHat Θ σZSq δ w γ` recovers `f1Obj`. -/
theorem f4Obj_optBeta [Fintype B] [Fintype U] (C : U → Finset B)
    (E : B → Finset U) (hCE : ∀ r u, u ∈ E r ↔ r ∈ C u)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    {σZSq : ℝ} (hΘ : ∀ r' u', (Θ r' u').PosSemidef) (hσ : 0 < σZSq) {δ : U → ℝ}
    (hδ : ∀ u, 0 ≤ δ u) (w : B → U → EuclideanSpace ℂ (Fin M)) {γ : U → ℝ} (hγ : ∀ u, -1 ≤ γ u) :
    f4Obj E hHat Θ σZSq δ w γ (optBeta E hHat Θ σZSq δ w γ) = f1Obj C E hHat Θ σZSq δ w γ :=
  (f4Obj_eq_f1Obj_iff C E hCE hHat Θ hΘ hσ hδ w hγ _).2 fun _ _ _ ↦ rfl

/-- Greatest-element characterization of `β ↦ f4Obj E hHat Θ σZSq δ w γ β` on `B → U → ℂ`. -/
theorem isGreatest_range_f4Obj_beta [Fintype B] [Fintype U] (C : U → Finset B)
    (E : B → Finset U) (hCE : ∀ r u, u ∈ E r ↔ r ∈ C u)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    {σZSq : ℝ} (hΘ : ∀ r' u', (Θ r' u').PosSemidef) (hσ : 0 < σZSq) {δ : U → ℝ}
    (hδ : ∀ u, 0 ≤ δ u) (w : B → U → EuclideanSpace ℂ (Fin M)) {γ : U → ℝ} (hγ : ∀ u, -1 ≤ γ u) :
    IsGreatest (Set.range (f4Obj E hHat Θ σZSq δ w γ)) (f1Obj C E hHat Θ σZSq δ w γ) :=
  ⟨⟨optBeta E hHat Θ σZSq δ w γ, f4Obj_optBeta C E hCE hHat Θ hΘ hσ hδ w hγ⟩,
    fun _ ⟨β, hβ⟩ ↦ hβ ▸ f4Obj_le_f1Obj C E hCE hHat Θ hΘ hσ hδ w hγ β⟩

/-- Concavity of `β ↦ f4Obj E hHat Θ σZSq δ w γ β` on `B → U → ℂ`. -/
theorem concaveOn_f4Obj_beta [Fintype B] [Fintype U] (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    {σZSq : ℝ} (hΘ : ∀ r' u', (Θ r' u').PosSemidef) (hσ : 0 < σZSq) (δ : U → ℝ)
    (w : B → U → EuclideanSpace ℂ (Fin M)) (γ : U → ℝ) :
    ConcaveOn ℝ Set.univ (f4Obj E hHat Θ σZSq δ w γ) := by
  refine ⟨convex_univ, fun β₁ _ β₂ _ t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
  simp only [f4Obj_def, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  have hsum_le := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦
    (concaveOn_f3Term_beta E hHat Θ hΘ hσ δ r w γ).2
      (Set.mem_univ (β₁ r)) (Set.mem_univ (β₂ r)) ht₁ ht₂ hsum
  simp only [smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
  linear_combination hsum_le + (∑ u : U, δ u * (Real.log (1 + γ u) - γ u)) * hsum

/-- Joint upper bound: `f4Obj E hHat Θ σZSq δ w γ β ≤ wsrP2 C E hHat Θ σZSq δ w` for
`0 ≤ δ u` and `-1 < γ u`. -/
theorem f4Obj_le_wsrP2 [Fintype B] [Fintype U] [DecidableEq U]
    (C : U → Finset B) (E : B → Finset U) (hCE : ∀ r u, u ∈ E r ↔ r ∈ C u)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    {σZSq : ℝ} (hΘ : ∀ r' u', (Θ r' u').PosSemidef) (hσ : 0 < σZSq) {δ : U → ℝ}
    (hδ : ∀ u, 0 ≤ δ u) (w : B → U → EuclideanSpace ℂ (Fin M)) {γ : U → ℝ} (hγ : ∀ u, -1 < γ u)
    (β : B → U → ℂ) : f4Obj E hHat Θ σZSq δ w γ β ≤ wsrP2 C E hHat Θ σZSq δ w :=
  (f4Obj_le_f1Obj C E hCE hHat Θ hΘ hσ hδ w (fun u ↦ (hγ u).le) β).trans
    (f1Obj_le_wsrP2 C E hCE hHat Θ hΘ hσ hδ w hγ)

/-- Joint unique attainment characterization for `f4Obj = wsrP2`. -/
theorem f4Obj_eq_wsrP2_iff [Fintype B] [Fintype U] [DecidableEq U]
    (C : U → Finset B) (E : B → Finset U) (hCE : ∀ r u, u ∈ E r ↔ r ∈ C u)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    {σZSq : ℝ} (hΘ : ∀ r' u', (Θ r' u').PosSemidef) (hσ : 0 < σZSq) {δ : U → ℝ}
    (hδ : ∀ u, 0 < δ u) (w : B → U → EuclideanSpace ℂ (Fin M)) {γ : U → ℝ} (hγ : ∀ u, -1 < γ u)
    (β : B → U → ℂ) :
    f4Obj E hHat Θ σZSq δ w γ β = wsrP2 C E hHat Θ σZSq δ w ↔
      (∀ u, γ u = sinrP2 C E hHat Θ σZSq w u) ∧
        (∀ r : B, ∀ u ∈ E r, β r u = optBeta E hHat Θ σZSq δ w γ r u) := by
  have hδ0 : ∀ u, 0 ≤ δ u := fun u ↦ (hδ u).le
  have hle₁ := f4Obj_le_f1Obj C E hCE hHat Θ hΘ hσ hδ0 w (fun u ↦ (hγ u).le) β
  have hle₂ := f1Obj_le_wsrP2 C E hCE hHat Θ hΘ hσ hδ0 w hγ
  rw [show (f4Obj E hHat Θ σZSq δ w γ β = wsrP2 C E hHat Θ σZSq δ w ↔
        f1Obj C E hHat Θ σZSq δ w γ = wsrP2 C E hHat Θ σZSq δ w ∧
          f4Obj E hHat Θ σZSq δ w γ β = f1Obj C E hHat Θ σZSq δ w γ) from
      ⟨fun h ↦ ⟨le_antisymm hle₂ (h ▸ hle₁), le_antisymm hle₁ (h.symm ▸ hle₂)⟩,
        fun ⟨h2, h1⟩ ↦ h1.trans h2⟩,
    f1Obj_eq_wsrP2_iff C E hCE hHat Θ hΘ hσ hδ w hγ,
    f4Obj_eq_f1Obj_iff C E hCE hHat Θ hΘ hσ hδ0 w (fun u ↦ (hγ u).le) β]

private theorem f4Obj_at_opt [Fintype B] [Fintype U] [DecidableEq U]
    (C : U → Finset B) (E : B → Finset U) (hCE : ∀ r u, u ∈ E r ↔ r ∈ C u)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    {σZSq : ℝ} (hΘ : ∀ r' u', (Θ r' u').PosSemidef) (hσ : 0 < σZSq) {δ : U → ℝ}
    (hδ : ∀ u, 0 ≤ δ u) (w : B → U → EuclideanSpace ℂ (Fin M)) :
    let γ := sinrP2 C E hHat Θ σZSq w
    f4Obj E hHat Θ σZSq δ w γ (optBeta E hHat Θ σZSq δ w γ) = wsrP2 C E hHat Θ σZSq δ w := by
  dsimp only; rw [f4Obj_optBeta C E hCE hHat Θ hΘ hσ hδ w
    (fun u ↦ by linarith [sinrP2_nonneg C E hHat Θ hΘ hσ w u]),
    f1Obj_sinrP2 C E hCE hHat Θ hΘ hσ δ w]

/-- Joint global equivalence between maximizing `wsrP2` in `(P2)` and maximizing `f4Obj` over
`(w, γ, β)`. -/
theorem isGreatest_wsrP2_iff_isGreatest_f4Obj [Fintype B] [Fintype U] [DecidableEq U]
    (C : U → Finset B) (E : B → Finset U) (hCE : ∀ r u, u ∈ E r ↔ r ∈ C u)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    {σZSq : ℝ} (hΘ : ∀ r' u', (Θ r' u').PosSemidef) (hσ : 0 < σZSq) {δ : U → ℝ}
    (hδ : ∀ u, 0 ≤ δ u) (α : B → U → ℝ) (p val : ℝ) :
    IsGreatest (wsrP2 C E hHat Θ σZSq δ '' {w | IsFeasibleP2 E α p w}) val ↔
      IsGreatest
        ((fun q : (B → U → EuclideanSpace ℂ (Fin M)) × (U → ℝ) × (B → U → ℂ) ↦
          f4Obj E hHat Θ σZSq δ q.1 q.2.1 q.2.2) ''
          {q | IsFeasibleP2 E α p q.1 ∧ ∀ u, 0 ≤ q.2.1 u}) val :=
  isGreatest_image_iff_of_lift
    (fun w ↦ (w, sinrP2 C E hHat Θ σZSq w, optBeta E hHat Θ σZSq δ w (sinrP2 C E hHat Θ σZSq w)))
    Prod.fst (fun w hw ↦ ⟨hw, fun u ↦ sinrP2_nonneg C E hHat Θ hΘ hσ w u⟩)
    (fun w ↦ f4Obj_at_opt C E hCE hHat Θ hΘ hσ hδ w)
    (fun ⟨w, γ, β⟩ ⟨hw, hγ⟩ ↦ ⟨hw, f4Obj_le_wsrP2 C E hCE hHat Θ hΘ hσ hδ w
      (fun u ↦ by linarith [hγ u]) β⟩) val

/-- Joint global equivalence between `(P3)` (`f1Obj`) and maximizing `f4Obj` over `(w, γ, β)`. -/
theorem isGreatest_f1Obj_iff_isGreatest_f4Obj [Fintype B] [Fintype U]
    (C : U → Finset B) (E : B → Finset U) (hCE : ∀ r u, u ∈ E r ↔ r ∈ C u)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    {σZSq : ℝ} (hΘ : ∀ r' u', (Θ r' u').PosSemidef) (hσ : 0 < σZSq) {δ : U → ℝ}
    (hδ : ∀ u, 0 ≤ δ u) (α : B → U → ℝ) (p val : ℝ) :
    IsGreatest ((fun p' : (B → U → EuclideanSpace ℂ (Fin M)) × (U → ℝ) ↦
        f1Obj C E hHat Θ σZSq δ p'.1 p'.2) ''
        {p' | IsFeasibleP2 E α p p'.1 ∧ ∀ u, 0 ≤ p'.2 u}) val ↔
      IsGreatest ((fun q : (B → U → EuclideanSpace ℂ (Fin M)) × (U → ℝ) × (B → U → ℂ) ↦
        f4Obj E hHat Θ σZSq δ q.1 q.2.1 q.2.2) ''
        {q | IsFeasibleP2 E α p q.1 ∧ ∀ u, 0 ≤ q.2.1 u}) val := by
  classical
  exact (isGreatest_wsrP2_iff_isGreatest_f1Obj C E hCE hHat Θ hΘ hσ hδ α p val).symm.trans
    (isGreatest_wsrP2_iff_isGreatest_f4Obj C E hCE hHat Θ hΘ hσ hδ α p val)

/-- Joint maximizer equivalence between `(P2)` (`wsrP2`) and `f4Obj` for strictly positive weights
`δ`. -/
theorem isMaxOn_wsrP2_iff_isMaxOn_f4Obj [Fintype B] [Fintype U] [DecidableEq U]
    (C : U → Finset B) (E : B → Finset U) (hCE : ∀ r u, u ∈ E r ↔ r ∈ C u)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    {σZSq : ℝ} (hΘ : ∀ r' u', (Θ r' u').PosSemidef) (hσ : 0 < σZSq) {δ : U → ℝ}
    (hδ : ∀ u, 0 < δ u) (α : B → U → ℝ) (p : ℝ)
    (w : B → U → EuclideanSpace ℂ (Fin M)) (γ : U → ℝ) (β : B → U → ℂ) :
    (IsFeasibleP2 E α p w ∧ (∀ u, 0 ≤ γ u) ∧
      IsMaxOn (fun q : (B → U → EuclideanSpace ℂ (Fin M)) × (U → ℝ) × (B → U → ℂ) ↦
          f4Obj E hHat Θ σZSq δ q.1 q.2.1 q.2.2)
        {q | IsFeasibleP2 E α p q.1 ∧ ∀ u, 0 ≤ q.2.1 u} (w, γ, β)) ↔
      (IsFeasibleP2 E α p w ∧
        IsMaxOn (wsrP2 C E hHat Θ σZSq δ) {w' | IsFeasibleP2 E α p w'} w ∧
        (∀ u, γ u = sinrP2 C E hHat Θ σZSq w u) ∧
        (∀ r : B, ∀ u ∈ E r, β r u = optBeta E hHat Θ σZSq δ w γ r u)) := by
  have hδ0 : ∀ u, 0 ≤ δ u := fun u ↦ (hδ u).le
  have hiff (hw : IsFeasibleP2 E α p w) (hγ : ∀ u, 0 ≤ γ u) := isMaxOn_iff_of_lift
    (wsrP2 C E hHat Θ σZSq δ)
    (fun q : (B → U → EuclideanSpace ℂ (Fin M)) × (U → ℝ) × (B → U → ℂ) ↦
      f4Obj E hHat Θ σZSq δ q.1 q.2.1 q.2.2)
    (IsFeasibleP2 E α p) (fun q ↦ IsFeasibleP2 E α p q.1 ∧ ∀ u, 0 ≤ q.2.1 u)
    (fun w' ↦ (w', sinrP2 C E hHat Θ σZSq w',
      optBeta E hHat Θ σZSq δ w' (sinrP2 C E hHat Θ σZSq w'))) Prod.fst
    (fun w' hw' ↦ ⟨hw', fun u ↦ sinrP2_nonneg C E hHat Θ hΘ hσ w' u⟩)
    (fun w' ↦ f4Obj_at_opt C E hCE hHat Θ hΘ hσ hδ0 w')
    (fun ⟨w', γ', β'⟩ ⟨hw', hγ'⟩ ↦ ⟨hw', f4Obj_le_wsrP2 C E hCE hHat Θ hΘ hσ hδ0 w'
      (fun u ↦ by linarith [hγ' u]) β'⟩) (w, γ, β) ⟨hw, hγ⟩
  constructor
  · rintro ⟨hw, hγ, hmax⟩; obtain ⟨hmax', hweq⟩ := (hiff hw hγ).1 hmax
    exact ⟨hw, hmax', (f4Obj_eq_wsrP2_iff C E hCE hHat Θ hΘ hσ hδ w
      (fun u ↦ by linarith [hγ u]) β).1 hweq⟩
  · rintro ⟨hw, hmax, hγ, hβ⟩
    have hγnn : ∀ u, 0 ≤ γ u := fun u ↦ (hγ u).symm ▸ sinrP2_nonneg C E hHat Θ hΘ hσ w u
    exact ⟨hw, hγnn, (hiff hw hγnn).2 ⟨hmax, (f4Obj_eq_wsrP2_iff C E hCE hHat Θ hΘ hσ hδ w
      (fun u ↦ by linarith [hγnn u]) β).2 ⟨hγ, hβ⟩⟩⟩

end ReorderingAndQuadraticTransform

end Papers.arxiv_2102_02968
