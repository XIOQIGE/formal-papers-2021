module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Nikitin, Carlos Canudas-de-Wit, Paolo
   Frasca, "A Continuation Method for Large-Scale Modeling and Control: from ODEs to PDE, a
   Round Trip", arXiv:2101.10060 (v1), https://arxiv.org/abs/2101.10060. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Group.Synonym
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.PiLex
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2101_10060.VectorCalculus
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# Newtonian Particle Forces, Inverse-Index Kinematics, and Positive Lattice Shell Isotropy

This module formalizes Section V-A, Section V-B, and Proposition 2 of Section V-C of Denis Nikitin,
Carlos Canudas-de-Wit, and Paolo Frasca, *"A Continuation Method for Large-Scale Modeling and
Control: from ODEs to PDE, a Round Trip"* (`arXiv:2101.10060v1`,
`ODE_to_PDE_paper.tex`, lines 939–1132), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.10060».scaledForceMag`, `Papers.«arxiv-2101.10060».interactionForce`,
  `Papers.«arxiv-2101.10060».SatisfiesForceDecay`, `Papers.«arxiv-2101.10060».toLex_pos_iff`,
  `Papers.«arxiv-2101.10060».newtonianForceSum`, `Papers.«arxiv-2101.10060».newtonianLexForceSum`,
  `Papers.«arxiv-2101.10060».newtonianForceSum_eq_lexForceSum`: central pairwise interaction forces
  $F(z) = (f(\|z\|)/\|z\|) z$ and rewriting of the cumulative force sum over $q \neq 0$ as the
  antisymmetric difference sum over lexicographically positive shifts $q > 0$.
* `Papers.«arxiv-2101.10060».jacobianX_indexMap_mul_posMap`,
  `Papers.«arxiv-2101.10060».timeDeriv_indexMap_add_jacobian`,
  `Papers.«arxiv-2101.10060».indexMap_transport_pde`,
  `Papers.«arxiv-2101.10060».compressionTensor_transport_pde`,
  `Papers.«arxiv-2101.10060».eulerian_velocity_timeDeriv`,
  `Papers.«arxiv-2101.10060».modeForceTerm`,
  `Papers.«arxiv-2101.10060».indexDirectionalDeriv_eq_modeForceTerm`: inverse-coordinate kinematics
  of $M(x, t)$ and divergence form of the anisotropic continuum momentum equation.
* `Papers.«arxiv-2101.10060».lexSphereSet`, `Papers.«arxiv-2101.10060».lexSphereFinset`,
  `Papers.«arxiv-2101.10060».shellBeta`, `Papers.«arxiv-2101.10060».prop2_outerProd_lexSphere_sum`:
  outer-product isotropy $\sum_{q > 0,\, \|q\| = r} q q^T = \beta(r) I$ over positive lattice
  shells.

## Source correspondence

* Section V-A (`ODE_to_PDE_paper.tex`, lines 951–975, 999–1004): `\label{Euler_force}`,
  `\label{Euler_force_condition}`, `\label{Euler_ODE}`, `\label{Euler_v_ODE}`.
* Section V-B (`ODE_to_PDE_paper.tex`, lines 976–1086): `\label{Euler_M_t}`, `\label{Euler_M_x}`,
  `\label{Euler_M_PDE}`, `\label{Euler_Mx_PDE}`, `\label{Euler_v_PDE_1}`, `\label{Euler_general}`.
* Section V-C, Proposition 2 (`ODE_to_PDE_paper.tex`, lines 1113–1131): `\label{Euler_qq}`.

## Formalization notes

None in the scope of this module (the Section V-C pressure-convergence and grid-topology notes are
documented in `EulerDerivation.lean` and `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2101_10060

open scoped Matrix ContDiff

variable {n : ℕ}

/-! ### Pairwise Central Interaction Force and Lexicographic Force Summation -/

/-- Scaled pairwise force magnitude `φ(s) = f(s) / s`. -/
noncomputable def scaledForceMag (f : ℝ → ℝ) (s : ℝ) : ℝ := f s / s

theorem scaledForceMag_def (f : ℝ → ℝ) : scaledForceMag f = fun s ↦ f s / s := by rfl
@[simp] theorem scaledForceMag_apply (f : ℝ → ℝ) (s : ℝ) : scaledForceMag f s = f s / s := by rfl

/-- Pairwise central interaction force `F(z) = φ(‖z‖) z = (f(‖z‖) / ‖z‖) z`. -/
noncomputable def interactionForce (f : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := scaledForceMag f ‖z‖ • z

theorem interactionForce_def (f : ℝ → ℝ) :
    interactionForce (n := n) f = fun z ↦ scaledForceMag f ‖z‖ • z := by rfl
@[simp] theorem interactionForce_apply (f : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (interactionForce f z).ofLp i = scaledForceMag f ‖z‖ * z.ofLp i := by rfl

/-- Decomposition `F(z) = f(‖z‖) (‖z‖⁻¹ z)` of the central interaction force. -/
theorem interactionForce_eq_smul_inv_norm (f : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    interactionForce f z = f ‖z‖ • (‖z‖⁻¹ • z) := by
  rw [interactionForce_def]; dsimp only; rw [scaledForceMag_apply, smul_smul, div_eq_mul_inv]

/-- For `z ≠ 0`, `interactionForce f z` acts along unit direction `‖z‖⁻¹ • z` with magnitude
`f ‖z‖`. -/
theorem interactionForce_of_ne_zero (f : ℝ → ℝ) {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) :
    interactionForce f z = f ‖z‖ • (‖z‖⁻¹ • z) ∧ ‖‖z‖⁻¹ • z‖ = 1 :=
  ⟨interactionForce_eq_smul_inv_norm f z, by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]⟩

@[simp] theorem interactionForce_zero (f : ℝ → ℝ) :
    interactionForce f (0 : EuclideanSpace ℝ (Fin n)) = 0 := by simp [interactionForce_def]

@[simp] theorem interactionForce_neg (f : ℝ → ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    interactionForce f (-z) = -interactionForce f z := by simp [interactionForce_def]

/-- Fast-decay integrability condition `∀ ε > 0, ∫_{(ε, ∞)} s^{n - 1} f(s) ds < ∞`. -/
def SatisfiesForceDecay (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → MeasureTheory.IntegrableOn (fun s : ℝ ↦ s ^ ((n : ℤ) - 1) * f s)
    (Set.Ioi ε) MeasureTheory.volume

theorem satisfiesForceDecay_def (n : ℕ) :
    SatisfiesForceDecay n = fun f ↦ ∀ ε : ℝ, 0 < ε →
      MeasureTheory.IntegrableOn (fun s : ℝ ↦ s ^ ((n : ℤ) - 1) * f s)
        (Set.Ioi ε) MeasureTheory.volume := by rfl
@[simp] theorem satisfiesForceDecay_iff {n : ℕ} {f : ℝ → ℝ} :
    SatisfiesForceDecay n f ↔ ∀ ε : ℝ, 0 < ε →
      MeasureTheory.IntegrableOn (fun s : ℝ ↦ s ^ ((n : ℤ) - 1) * f s)
        (Set.Ioi ε) MeasureTheory.volume := Iff.rfl

/-- Lexicographic positivity of `q : Fin n → ℤ`: its first nonzero coordinate is positive. -/
theorem toLex_pos_iff (q : Fin n → ℤ) :
    0 < toLex q ↔ ∃ k : Fin n, (∀ j < k, q j = 0) ∧ 0 < q k := by
  change Pi.Lex (· < ·) (· < ·) (0 : Fin n → ℤ) q ↔ _
  simp only [Pi.Lex, Pi.zero_apply, eq_comm]

/-- Every lexicographically positive multi-index is nonzero. -/
theorem ne_zero_of_toLex_pos {q : Fin n → ℤ} (hq : 0 < toLex q) : q ≠ 0 := by
  rcases (toLex_pos_iff q).mp hq with ⟨k, -, hk⟩; rintro rfl; simp at hk

private theorem toLex_neg_pos_iff_lt_zero (q : Fin n → ℤ) : 0 < toLex (-q) ↔ toLex q < 0 := by
  rw [toLex_pos_iff]
  change (∃ k : Fin n, (∀ j < k, (-q) j = 0) ∧ 0 < (-q) k) ↔
    Pi.Lex (· < ·) (· < ·) q (0 : Fin n → ℤ)
  simp only [Pi.Lex, Pi.neg_apply, Pi.zero_apply, neg_eq_zero, Left.neg_pos_iff]

/-- Lexicographic sign dichotomy for nonzero multi-indices: `q > 0` iff `-q` is not `> 0`. -/
theorem toLex_pos_iff_not_neg_pos {q : Fin n → ℤ} (hq : q ≠ 0) :
    0 < toLex q ↔ ¬ 0 < toLex (-q) := by
  rw [toLex_neg_pos_iff_lt_zero]
  have hne : toLex q ≠ 0 := by simpa using hq
  rcases lt_trichotomy (toLex q) 0 with hlt | heq | hgt
  · exact ⟨fun hp ↦ absurd (lt_trans hlt hp) (lt_irrefl _), fun hn ↦ False.elim (hn hlt)⟩
  · exact False.elim (hne heq)
  · exact ⟨fun _ hlt ↦ lt_irrefl _ (lt_trans hgt hlt), fun _ ↦ hgt⟩

/-- Cumulative Newtonian interaction force `∑_{q ≠ 0} F(x_i - x_{i + q})` on particle `i`. -/
noncomputable def newtonianForceSum (f : ℝ → ℝ)
    (x : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n)) (i : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  ∑' q : {q : Fin n → ℤ // q ≠ 0}, interactionForce f (x i - x (i + q.1))

theorem newtonianForceSum_def (f : ℝ → ℝ) : newtonianForceSum (n := n) f =
    fun x i ↦ ∑' q : {q : Fin n → ℤ // q ≠ 0}, interactionForce f (x i - x (i + q.1)) := by rfl
@[simp] theorem newtonianForceSum_apply (f : ℝ → ℝ)
    (x : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n)) (i : Fin n → ℤ) :
    newtonianForceSum f x i =
      ∑' q : {q : Fin n → ℤ // q ≠ 0}, interactionForce f (x i - x (i + q.1)) := by rfl

/-- Paired Newtonian interaction force `-∑_{q > 0} (F(x_{i + q} - x_i) - F(x_i - x_{i - q}))`. -/
noncomputable def newtonianLexForceSum (f : ℝ → ℝ)
    (x : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n)) (i : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  -∑' q : {q : Fin n → ℤ // 0 < toLex q},
    (interactionForce f (x (i + q.1) - x i) - interactionForce f (x i - x (i - q.1)))

theorem newtonianLexForceSum_def (f : ℝ → ℝ) : newtonianLexForceSum (n := n) f = fun x i ↦
    -∑' q : {q : Fin n → ℤ // 0 < toLex q},
      (interactionForce f (x (i + q.1) - x i) - interactionForce f (x i - x (i - q.1))) := by rfl
@[simp] theorem newtonianLexForceSum_apply (f : ℝ → ℝ)
    (x : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n)) (i : Fin n → ℤ) :
    newtonianLexForceSum f x i = -∑' q : {q : Fin n → ℤ // 0 < toLex q},
      (interactionForce f (x (i + q.1) - x i) - interactionForce f (x i - x (i - q.1))) := by rfl

private noncomputable def lexNonzeroSumEquiv (n : ℕ) :
    {q : Fin n → ℤ // 0 < toLex q} ⊕ {q : Fin n → ℤ // 0 < toLex q} ≃ {q : Fin n → ℤ // q ≠ 0} where
  toFun
    | Sum.inl ⟨q, hq⟩ => ⟨q, ne_zero_of_toLex_pos hq⟩
    | Sum.inr ⟨q, hq⟩ => ⟨-q, neg_ne_zero.mpr (ne_zero_of_toLex_pos hq)⟩
  invFun q := by
    classical
    exact if h : 0 < toLex q.1 then Sum.inl ⟨q.1, h⟩
      else Sum.inr ⟨-q.1, (toLex_pos_iff_not_neg_pos (neg_ne_zero.mpr q.2)).mpr (by simpa using h)⟩
  left_inv s := by
    classical
    rcases s with ⟨q, hq⟩ | ⟨q, hq⟩
    · simp [hq]
    · dsimp only; split_ifs with h
      · exact absurd h ((toLex_pos_iff_not_neg_pos (ne_zero_of_toLex_pos hq)).mp hq)
      · simp
  right_inv q := by classical by_cases h : 0 < toLex q.1 <;> simp [h]

private theorem lexNonzeroSumEquiv_inl_val (p : {q : Fin n → ℤ // 0 < toLex q}) :
    (lexNonzeroSumEquiv n (Sum.inl p)).1 = p.1 := rfl

private theorem lexNonzeroSumEquiv_inr_val (p : {q : Fin n → ℤ // 0 < toLex q}) :
    (lexNonzeroSumEquiv n (Sum.inr p)).1 = -p.1 := rfl

/-- Rewriting the cumulative Newtonian force sum over `q ≠ 0` as the antisymmetric difference sum
over lexicographically positive shifts `q > 0`. -/
theorem newtonianForceSum_eq_lexForceSum (f : ℝ → ℝ)
    (x : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n)) (i : Fin n → ℤ)
    (hsum : Summable fun q : {q : Fin n → ℤ // q ≠ 0} ↦ interactionForce f (x i - x (i + q.1))) :
    newtonianForceSum f x i = newtonianLexForceSum f x i := by
  let g : {q : Fin n → ℤ // q ≠ 0} → EuclideanSpace ℝ (Fin n) :=
    fun q ↦ interactionForce f (x i - x (i + q.1))
  let e := lexNonzeroSumEquiv n
  have hinl : Summable fun p : {q : Fin n → ℤ // 0 < toLex q} ↦ g (e (Sum.inl p)) :=
    (hsum.comp_injective e.injective).comp_injective Sum.inl_injective
  have hinr : Summable fun p : {q : Fin n → ℤ // 0 < toLex q} ↦ g (e (Sum.inr p)) :=
    (hsum.comp_injective e.injective).comp_injective Sum.inr_injective
  rw [newtonianForceSum_apply, ← e.tsum_eq g,
    Summable.tsum_sum (f := fun s ↦ g (e s)) hinl hinr, ← hinl.tsum_add hinr,
    newtonianLexForceSum_apply, ← tsum_neg]
  refine tsum_congr fun p ↦ ?_
  have hneg_diff : x i - x (i + p.1) = -(x (i + p.1) - x i) := by abel
  have hsub_idx : i + -p.1 = i - p.1 := (sub_eq_add_neg i p.1).symm
  dsimp only [g, e]
  rw [lexNonzeroSumEquiv_inl_val, lexNonzeroSumEquiv_inr_val, hneg_diff, interactionForce_neg,
    hsub_idx]
  ext j; simp [PiLp.sub_apply]; ring

/-! ### Inverse-Coordinate Kinematics and Anisotropic Continuum Equations -/

/-- Spatial-index Jacobian inversion identity `(∂_x M)(x, t) (∂_M x)(M(x, t), t) = I` and its
reversed-order counterpart. -/
theorem jacobianX_indexMap_mul_posMap
    {posMap indexMap : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (hM_diff : DifferentiableAt ℝ (fun y ↦ indexMap y t) x)
    (hx_diff : DifferentiableAt ℝ (fun m ↦ posMap m t) (indexMap x t))
    (hinv_x : ∀ y, posMap (indexMap y t) t = y) (hinv_m : ∀ m, indexMap (posMap m t) t = m) :
    jacobianX (fun y ↦ indexMap y t) x * jacobianX (fun m ↦ posMap m t) (indexMap x t) = 1 ∧
      jacobianX (fun m ↦ posMap m t) (indexMap x t) * jacobianX (fun y ↦ indexMap y t) x = 1 := by
  have hM_diff' : DifferentiableAt ℝ (fun y ↦ indexMap y t) (posMap (indexMap x t) t) := by
    rwa [hinv_x x]
  have h1 := jacobianX_comp hM_diff' hx_diff
  rw [show (fun m ↦ indexMap (posMap m t) t) = fun m ↦ m from funext hinv_m,
    jacobianX_id, hinv_x x] at h1
  have h2 := jacobianX_comp hx_diff hM_diff
  rw [show (fun y ↦ posMap (indexMap y t) t) = fun y ↦ y from funext hinv_x, jacobianX_id] at h2
  exact ⟨h1.symm, h2.symm⟩

/-- Inverse formula `(∂_M x)(M(x, t), t) = ((∂_x M)(x, t))⁻¹` for mutually inverse mappings. -/
theorem jacobianX_posMap_eq_inv_indexMap
    {posMap indexMap : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (hM_diff : DifferentiableAt ℝ (fun y ↦ indexMap y t) x)
    (hx_diff : DifferentiableAt ℝ (fun m ↦ posMap m t) (indexMap x t))
    (hinv_x : ∀ y, posMap (indexMap y t) t = y) (hinv_m : ∀ m, indexMap (posMap m t) t = m) :
    jacobianX (fun m ↦ posMap m t) (indexMap x t) = (jacobianX (fun y ↦ indexMap y t) x)⁻¹ :=
  (Matrix.inv_eq_right_inv
    (jacobianX_indexMap_mul_posMap x t hM_diff hx_diff hinv_x hinv_m).1).symm

private theorem differentiableAt_uncurry_left {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ → F} {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hΦ : DifferentiableAt ℝ (Function.uncurry Φ) (x, t)) :
    DifferentiableAt ℝ (fun y ↦ Φ y t) x := by
  have hx_emb : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (y, t))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  exact (hΦ.hasFDerivAt.comp x hx_emb).differentiableAt

private theorem fderiv_uncurry_split {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ → F} {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hΦ : DifferentiableAt ℝ (Function.uncurry Φ) (x, t)) (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (Function.uncurry Φ) (x, t) (v, 1) =
      fderiv ℝ (fun y ↦ Φ y t) x v + deriv (fun s ↦ Φ x s) t := by
  have hx_emb : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (y, t))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have hx := hΦ.hasFDerivAt.comp x hx_emb
  change HasFDerivAt (fun y ↦ Φ y t) _ x at hx
  have ht := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (x, s)) t hΦ.hasFDerivAt
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))
  change HasDerivAt (fun s ↦ Φ x s) (fderiv ℝ (Function.uncurry Φ) (x, t) (0, 1)) t at ht
  rw [congrArg (fun L ↦ L v) hx.fderiv, ht.deriv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ← map_add]
  congr 1; ext <;> simp

/-- Time-derivative Jacobian relation `∂_t M(x, t) + (∂_x M)(x, t) ∂_t x(M(x, t), t) = 0`. -/
theorem timeDeriv_indexMap_add_jacobian
    {posMap indexMap : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (hM : DifferentiableAt ℝ (Function.uncurry indexMap) (x, t))
    (hx_t : DifferentiableAt ℝ (fun s ↦ posMap (indexMap x t) s) t)
    (hinv_x : posMap (indexMap x t) t = x)
    (hinv_m : ∀ s, indexMap (posMap (indexMap x t) s) s = indexMap x t) :
    deriv (fun s ↦ indexMap x s) t + matVecApply (jacobianX (fun y ↦ indexMap y t) x)
      (deriv (fun s ↦ posMap (indexMap x t) s) t) = 0 := by
  let m := indexMap x t
  let γ : ℝ → EuclideanSpace ℝ (Fin n) × ℝ := fun s ↦ (posMap m s, s)
  have hγ : HasDerivAt γ (deriv (fun s ↦ posMap m s) t, 1) t :=
    hx_t.hasDerivAt.prodMk (hasDerivAt_id' t)
  have hM_pt : DifferentiableAt ℝ (Function.uncurry indexMap) (γ t) := by
    simpa [γ, m, hinv_x] using hM
  have h0 : (fderiv ℝ (Function.uncurry indexMap) (γ t)) (deriv (fun s ↦ posMap m s) t, 1) = 0 :=
    ((HasFDerivAt.comp_hasDerivAt (f := γ) t hM_pt.hasFDerivAt hγ).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ (hinv_m s).symm)).unique (hasDerivAt_const t m)
  dsimp only [γ, m] at h0
  rw [hinv_x, fderiv_uncurry_split hM] at h0
  rw [matVecApply_jacobianX (differentiableAt_uncurry_left hM), add_comm]; exact h0

/-- Transport PDE `∂_t M(x, t) = -(∂_x M)(x, t) u(x, t)` for the continuous particle-index field
`M` under `∂_t x(m, t) = v(m, t)` and `u(x, t) = v(M(x, t), t)`. -/
theorem indexMap_transport_pde
    {posMap indexMap velMap u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (hM : DifferentiableAt ℝ (Function.uncurry indexMap) (x, t))
    (hx_t : DifferentiableAt ℝ (fun s ↦ posMap (indexMap x t) s) t)
    (hinv_x : posMap (indexMap x t) t = x)
    (hinv_m : ∀ s, indexMap (posMap (indexMap x t) s) s = indexMap x t)
    (hvel : deriv (fun s ↦ posMap (indexMap x t) s) t = velMap (indexMap x t) t)
    (hu : u x t = velMap (indexMap x t) t) :
    deriv (fun s ↦ indexMap x s) t = -matVecApply (jacobianX (fun y ↦ indexMap y t) x) (u x t) := by
  have hrel := timeDeriv_indexMap_add_jacobian x t hM hx_t hinv_x hinv_m
  rw [hvel, ← hu] at hrel; exact eq_neg_of_add_eq_zero_left hrel

/-- Commutation of time differentiation and spatial partial differentiation `partialDerivX k` for
any $C^2$ spacetime scalar field on `EuclideanSpace ℝ (Fin n) × ℝ`. -/
theorem deriv_time_partialDerivX_comm {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) (k : Fin n) :
    DifferentiableAt ℝ (fun s ↦ partialDerivX k (fun y ↦ g (y, s)) x) t ∧
      deriv (fun s ↦ partialDerivX k (fun y ↦ g (y, s)) x) t =
        partialDerivX k (fun y ↦ deriv (fun s ↦ g (y, s)) t) x := by
  have hfg : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero
  let ek : EuclideanSpace ℝ (Fin n) × ℝ := (euclidBasis k, 0)
  let et : EuclideanSpace ℝ (Fin n) × ℝ := (0, 1)
  have hgx_eq : (fun s ↦ partialDerivX k (fun y ↦ g (y, s)) x) = fun s ↦ fderiv ℝ g (x, s) ek :=
    funext fun s ↦ by
      have hemb : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (y, s))
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ) x :=
        (hasFDerivAt_id x).prodMk (hasFDerivAt_const s x)
      have hc := (hg.differentiable (by norm_num) (x, s)).hasFDerivAt.comp x hemb
      change HasFDerivAt (fun y ↦ g (y, s)) _ x at hc
      rw [partialDerivX_def]; exact congrArg (fun L ↦ L (euclidBasis k)) hc.fderiv
  have hgt_eq : (fun y ↦ deriv (fun s ↦ g (y, s)) t) = fun y ↦ fderiv ℝ g (y, t) et :=
    funext fun y ↦ by
      have hc := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (y, s)) t
        (hg.differentiable (by norm_num) (y, t)).hasFDerivAt
        ((hasDerivAt_const t y).prodMk (hasDerivAt_id' t))
      change HasDerivAt (fun s ↦ g (y, s)) (fderiv ℝ g (y, t) et) t at hc
      exact hc.deriv
  let evk : ((EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ek
  let evt : ((EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ et
  have h_lhs := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (x, s)) t
    (evk.hasFDerivAt.comp (x, t) (hfg (x, t)).hasFDerivAt)
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))
  change HasDerivAt (fun s ↦ fderiv ℝ g (x, s) ek) ((fderiv ℝ (fderiv ℝ g) (x, t) et) ek) t at h_lhs
  have hx_emb : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (y, t))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have hrhs_fd := (evt.hasFDerivAt.comp (x, t) (hfg (x, t)).hasFDerivAt).comp x hx_emb
  change HasFDerivAt (fun y ↦ fderiv ℝ g (y, t) et) _ x at hrhs_fd
  have h_rhs : partialDerivX k (fun y ↦ fderiv ℝ g (y, t) et) x =
      (fderiv ℝ (fderiv ℝ g) (x, t) ek) et := by
    rw [partialDerivX_def, congrArg (fun L ↦ L (euclidBasis k)) hrhs_fd.fderiv]
    rfl
  rw [hgx_eq, hgt_eq]; refine ⟨h_lhs.differentiableAt, ?_⟩
  rw [h_lhs.deriv, h_rhs]
  exact (hg.contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])).eq et ek

/-- Matrix transport PDE `∂_t (∂_x M) = -∂_x ((∂_x M) u)` for the compression tensor of a $C^2$
index field `M(x, t)` satisfying `∂_t M = -(∂_x M) u`. -/
theorem compressionTensor_transport_pde
    {indexMap u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) (hM : ContDiff ℝ 2 (Function.uncurry indexMap))
    (hM_pde : ∀ y, deriv (fun s ↦ indexMap y s) t =
      -matVecApply (jacobianX (fun z ↦ indexMap z t) y) (u y t)) (i k : Fin n) :
    deriv (fun s ↦ jacobianX (fun y ↦ indexMap y s) x i k) t =
      -partialDerivX k
        (fun y ↦ (matVecApply (jacobianX (fun z ↦ indexMap z t) y) (u y t)).ofLp i) x := by
  let g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦ (indexMap p.1 p.2).ofLp i
  have hg : ContDiff ℝ 2 g := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hM
  have hcomm := (deriv_time_partialDerivX_comm hg x t k).2
  have hcoord : (fun y ↦ deriv (fun s ↦ g (y, s)) t) =
      fun y ↦ -(matVecApply (jacobianX (fun z ↦ indexMap z t) y) (u y t)).ofLp i :=
    funext fun y ↦ by
      have hdiff : DifferentiableAt ℝ (fun s ↦ indexMap y s) t :=
        (hM.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) t
      have hproj := (HasFDerivAt.comp_hasDerivAt (f := fun s ↦ indexMap y s) t
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt hdiff.hasDerivAt).deriv
      change deriv (fun s ↦ (indexMap y s).ofLp i) t =
        (deriv (fun s ↦ indexMap y s) t).ofLp i at hproj
      rw [hproj, hM_pde y, PiLp.neg_apply]
  rw [hcoord, partialDerivX_neg] at hcomm
  simpa only [jacobianX_apply, g] using hcomm

/-- Material-derivative decomposition `∂_t u(x, t) = -(∂_x u(x, t)) u(x, t) + (∂_t v)(M(x, t), t)`
for the Eulerian velocity field `u(x, t) = v(M(x, t), t)`. -/
theorem eulerian_velocity_timeDeriv
    {indexMap velMap u : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (hv : DifferentiableAt ℝ (Function.uncurry velMap) (indexMap x t, t))
    (hM_x : DifferentiableAt ℝ (fun y ↦ indexMap y t) x)
    (hM_t : DifferentiableAt ℝ (fun s ↦ indexMap x s) t)
    (hM_pde : deriv (fun s ↦ indexMap x s) t =
      -matVecApply (jacobianX (fun y ↦ indexMap y t) x) (u x t))
    (hu : ∀ y s, u y s = velMap (indexMap y s) s) :
    deriv (fun s ↦ u x s) t =
      -matVecApply (jacobianX (fun y ↦ u y t) x) (u x t) +
        deriv (fun s ↦ velMap (indexMap x t) s) t := by
  let γ : ℝ → EuclideanSpace ℝ (Fin n) × ℝ := fun s ↦ (indexMap x s, s)
  have hcomp := (HasFDerivAt.comp_hasDerivAt (f := γ) t hv.hasFDerivAt
    (hM_t.hasDerivAt.prodMk (hasDerivAt_id' t))).deriv
  have hv_m : DifferentiableAt ℝ (fun m ↦ velMap m t) (indexMap x t) :=
    differentiableAt_uncurry_left hv
  have hu_jac : jacobianX (fun y ↦ u y t) x =
      jacobianX (fun m ↦ velMap m t) (indexMap x t) * jacobianX (fun y ↦ indexMap y t) x := by
    rw [show (fun y ↦ u y t) = fun y ↦ velMap (indexMap y t) t from funext fun y ↦ hu y t]
    exact jacobianX_comp hv_m hM_x
  rw [show (fun s ↦ u x s) = Function.uncurry velMap ∘ γ from funext fun s ↦ hu x s, hcomp,
    fderiv_uncurry_split hv, ← matVecApply_jacobianX hv_m, hM_pde, matVecApply_neg,
    ← matVecApply_mul, ← hu_jac]

/-- Single-mode force-stress divergence vector
`∇ · (φ(‖A q‖) A q qᵀ Aᵀ) - φ(‖A q‖) A q qᵀ (∇ · A)ᵀ` for multi-index `q` and `A = ∂_M x`. -/
noncomputable def modeForceTerm (φ : ℝ → ℝ)
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℤ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let qv := intVecToEuclid q
  matDivX (fun y ↦ φ ‖matVecApply (A y) qv‖ • (A y * outerProd qv qv * (A y)ᵀ)) x -
    φ ‖matVecApply (A x) qv‖ • matVecApply (A x * outerProd qv qv) (matDivX A x)

theorem modeForceTerm_def (φ : ℝ → ℝ)
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℤ) :
    modeForceTerm φ A q = fun x ↦
      let qv := intVecToEuclid q
      matDivX (fun y ↦ φ ‖matVecApply (A y) qv‖ • (A y * outerProd qv qv * (A y)ᵀ)) x -
        φ ‖matVecApply (A x) qv‖ • matVecApply (A x * outerProd qv qv) (matDivX A x) := by rfl

@[simp] theorem modeForceTerm_apply (φ : ℝ → ℝ)
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℤ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (modeForceTerm φ A q x).ofLp j =
      (matDivX (fun y ↦ φ ‖matVecApply (A y) (intVecToEuclid q)‖ •
          (A y * outerProd (intVecToEuclid q) (intVecToEuclid q) * (A y)ᵀ)) x -
        φ ‖matVecApply (A x) (intVecToEuclid q)‖ •
          matVecApply (A x * outerProd (intVecToEuclid q) (intVecToEuclid q))
            (matDivX A x)).ofLp j := by rfl

/-- Equivalence between `modeForceTerm` and `(∂_x (φ(‖A q‖) A q)) (A q)`. -/
theorem modeForceTerm_eq_directionalDeriv (φ : ℝ → ℝ)
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} (q : Fin n → ℤ)
    {x : EuclideanSpace ℝ (Fin n)}
    (hφ : DifferentiableAt ℝ (fun y ↦ φ ‖matVecApply (A y) (intVecToEuclid q)‖) x)
    (hA : ∀ i j, DifferentiableAt ℝ (fun y ↦ A y i j) x) :
    let qv := intVecToEuclid q
    modeForceTerm φ A q x =
      matVecApply (jacobianX (fun y ↦ φ ‖matVecApply (A y) qv‖ • matVecApply (A y) qv) x)
        (matVecApply (A x) qv) :=
  (prop1_divergence_identity q hφ hA).symm

/-- When `A(x) q ≠ 0` and `φ` is differentiable at `‖A(x) q‖`, `modeForceTerm` equals the spatial
directional derivative `(∂_x (φ(‖A q‖) A q)) (A q)`. -/
theorem modeForceTerm_eq_directionalDeriv_of_ne_zero {φ : ℝ → ℝ}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} (q : Fin n → ℤ)
    {x : EuclideanSpace ℝ (Fin n)}
    (hφ : DifferentiableAt ℝ φ ‖matVecApply (A x) (intVecToEuclid q)‖)
    (hne : matVecApply (A x) (intVecToEuclid q) ≠ 0)
    (hA : ∀ i j, DifferentiableAt ℝ (fun y ↦ A y i j) x) :
    let qv := intVecToEuclid q
    modeForceTerm φ A q x =
      matVecApply (jacobianX (fun y ↦ φ ‖matVecApply (A y) qv‖ • matVecApply (A y) qv) x)
        (matVecApply (A x) qv) :=
  modeForceTerm_eq_directionalDeriv φ q
    (hφ.comp x ((differentiableAt_matVecApply hA (differentiableAt_const _)).norm ℝ hne)) hA

/-- Equivalence between the index-space directional derivative `(∂_M (F((∂_M x) q))) q` of the
continued force and `modeForceTerm (scaledForceMag f) A q x`. -/
theorem indexDirectionalDeriv_eq_modeForceTerm (f : ℝ → ℝ)
    {posMap indexMap : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (q : Fin n → ℤ)
    {x : EuclideanSpace ℝ (Fin n)} (hx_diff : DifferentiableAt ℝ posMap (indexMap x))
    (hinv_x : posMap (indexMap x) = x) (hinv_m : ∀ m, indexMap (posMap m) = m)
    (hφ : DifferentiableAt ℝ
      (fun y ↦ scaledForceMag f ‖matVecApply (jacobianX posMap (indexMap y)) (intVecToEuclid q)‖) x)
    (hA : ∀ i j, DifferentiableAt ℝ (fun y ↦ jacobianX posMap (indexMap y) i j) x) :
    let qv := intVecToEuclid q
    matVecApply
      (jacobianX (fun m ↦ interactionForce f (matVecApply (jacobianX posMap m) qv)) (indexMap x))
      qv = modeForceTerm (scaledForceMag f) (fun y ↦ jacobianX posMap (indexMap y)) q x := by
  intro qv
  let A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ :=
    fun y ↦ jacobianX posMap (indexMap y)
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ scaledForceMag f ‖matVecApply (A y) qv‖ • matVecApply (A y) qv
  have hF_pt : DifferentiableAt ℝ F (posMap (indexMap x)) := by
    rw [hinv_x]; exact hφ.smul (differentiableAt_matVecApply hA (differentiableAt_const qv))
  have hG_eq : (fun m ↦ interactionForce f (matVecApply (jacobianX posMap m) qv)) =
      fun m ↦ F (posMap m) := funext fun m ↦ by simp [F, A, interactionForce_def, hinv_m m]
  rw [hG_eq, jacobianX_comp hF_pt hx_diff, hinv_x, matVecApply_mul,
    modeForceTerm_eq_directionalDeriv (scaledForceMag f) q hφ hA]

/-! ### Outer-Product Isotropy over Lexicographically Positive Lattice Shells -/

/-- Set of lexicographically positive integer multi-indices `q > 0` of Euclidean norm `r`. -/
def lexSphereSet (n : ℕ) (r : ℝ) : Set (Fin n → ℤ) :=
  {q : Fin n → ℤ | 0 < toLex q ∧ ‖intVecToEuclid q‖ = r}

theorem lexSphereSet_def (n : ℕ) :
    lexSphereSet n = fun r ↦ {q : Fin n → ℤ | 0 < toLex q ∧ ‖intVecToEuclid q‖ = r} := by rfl
@[simp] theorem mem_lexSphereSet {n : ℕ} {r : ℝ} {q : Fin n → ℤ} :
    q ∈ lexSphereSet n r ↔ 0 < toLex q ∧ ‖intVecToEuclid q‖ = r := Iff.rfl

private def fullSphereSet (n : ℕ) (r : ℝ) : Set (Fin n → ℤ) := {q | ‖intVecToEuclid q‖ = r}

private theorem fullSphereSet_finite (n : ℕ) (r : ℝ) : (fullSphereSet n r).Finite := by
  let B : ℕ := Nat.ceil |r|
  refine (Set.Finite.pi fun _ : Fin n ↦ Set.finite_Icc (-(B : ℤ)) (B : ℤ)).subset fun q hq k _ ↦ ?_
  have hk : |(q k : ℝ)| ≤ (B : ℝ) := calc
    |(q k : ℝ)| = ‖(intVecToEuclid q).ofLp k‖ := by rw [intVecToEuclid_apply, Real.norm_eq_abs]
    _ ≤ ‖intVecToEuclid q‖ := PiLp.norm_apply_le (intVecToEuclid q) k
    _ ≤ (B : ℝ) := hq.trans_le ((le_abs_self r).trans (Nat.le_ceil |r|))
  exact ⟨Int.cast_le.mp (by simpa using (abs_le.mp hk).1),
    Int.cast_le.mp (by simpa using (abs_le.mp hk).2)⟩

/-- Finiteness of the set of positive integer multi-indices of Euclidean length `r`. -/
theorem lexSphereSet_finite (n : ℕ) (r : ℝ) : (lexSphereSet n r).Finite :=
  (fullSphereSet_finite n r).subset fun _ hq ↦ hq.2

/-- Finite set of lexicographically positive integer multi-indices `q > 0` with `‖q‖ = r`. -/
noncomputable def lexSphereFinset (n : ℕ) (r : ℝ) : Finset (Fin n → ℤ) :=
  (lexSphereSet_finite n r).toFinset

theorem lexSphereFinset_def (n : ℕ) :
    lexSphereFinset n = fun r ↦ (lexSphereSet_finite n r).toFinset := by rfl
@[simp] theorem mem_lexSphereFinset {n : ℕ} {r : ℝ} {q : Fin n → ℤ} :
    q ∈ lexSphereFinset n r ↔ 0 < toLex q ∧ ‖intVecToEuclid q‖ = r := by simp [lexSphereFinset_def]

/-- For `r ≤ 0`, there are no lexicographically positive multi-indices of length `r`. -/
theorem lexSphereFinset_eq_empty_of_nonpos {n : ℕ} {r : ℝ} (hr : r ≤ 0) :
    lexSphereFinset n r = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro q hq
  rcases mem_lexSphereFinset.mp hq with ⟨hlex, hnorm⟩
  rcases (toLex_pos_iff q).mp hlex with ⟨k, -, hk⟩
  have hqv_ne : intVecToEuclid q ≠ 0 := fun h0 ↦ by
    have hk0 : (q k : ℝ) = 0 := by
      simpa only [intVecToEuclid_apply, PiLp.zero_apply] using congrArg (fun v ↦ v.ofLp k) h0
    exact hk.ne' (Int.cast_eq_zero.mp hk0)
  linarith [norm_pos_iff.mpr hqv_ne]

/-- Radial shell outer-product coefficient `β(r) = (r² / n) # {q > 0 : ‖q‖ = r}` (`0` at `n = 0`).
-/
noncomputable def shellBeta (n : ℕ) (r : ℝ) : ℝ :=
  if n = 0 then 0 else (r ^ 2 / (n : ℝ)) * ((lexSphereFinset n r).card : ℝ)

theorem shellBeta_def (n : ℕ) : shellBeta n = fun r ↦
    if n = 0 then 0 else (r ^ 2 / (n : ℝ)) * ((lexSphereFinset n r).card : ℝ) := by rfl
@[simp] theorem shellBeta_zero_left (r : ℝ) : shellBeta 0 r = 0 := by simp [shellBeta_def]

theorem shellBeta_of_pos {n : ℕ} (hn : 0 < n) (r : ℝ) :
    shellBeta n r = (r ^ 2 / (n : ℝ)) * ((lexSphereFinset n r).card : ℝ) := by
  simp [shellBeta_def, hn.ne']

theorem shellBeta_eq_zero_of_nonpos {n : ℕ} {r : ℝ} (hr : r ≤ 0) : shellBeta n r = 0 := by
  simp [shellBeta_def, lexSphereFinset_eq_empty_of_nonpos hr]

theorem shellBeta_nonneg (n : ℕ) (r : ℝ) : 0 ≤ shellBeta n r := by
  rw [shellBeta_def]; dsimp only; split_ifs
  · exact le_rfl
  · exact mul_nonneg (div_nonneg (sq_nonneg r) (Nat.cast_nonneg n)) (Nat.cast_nonneg _)

/-- Explicit rational-multiple formula `β(√m) = (m / n) # {q > 0 : ‖q‖ = √m}` for `r² = m ∈ ℕ`. -/
theorem shellBeta_sqrt_nat (n m : ℕ) :
    shellBeta n (Real.sqrt m) =
      if n = 0 then 0 else ((m : ℝ) / (n : ℝ)) * ((lexSphereFinset n (Real.sqrt m)).card : ℝ) := by
  rw [shellBeta_def]; dsimp only; rw [Real.sq_sqrt (Nat.cast_nonneg m)]

private noncomputable def fullSphereFinset (n : ℕ) (r : ℝ) : Finset (Fin n → ℤ) :=
  (fullSphereSet_finite n r).toFinset

private theorem sum_outerProd_fullSphere_eq_two_smul {n : ℕ} {r : ℝ} (hr : 0 < r) :
    (∑ q ∈ fullSphereFinset n r, outerProd (intVecToEuclid q) (intVecToEuclid q)) =
      (2 : ℝ) • ∑ q ∈ lexSphereFinset n r, outerProd (intVecToEuclid q) (intVecToEuclid q) := by
  let Spos := lexSphereFinset n r
  let Sneg := Spos.image (fun q ↦ -q)
  have hdisj : Disjoint Spos Sneg := Finset.disjoint_left.mpr fun q hq1 hq2 ↦ by
    rcases Finset.mem_image.mp hq2 with ⟨p, hp, rfl⟩
    have hp_pos := (mem_lexSphereFinset.mp hp).1
    exact (toLex_pos_iff_not_neg_pos (ne_zero_of_toLex_pos hp_pos)).mp hp_pos
      (mem_lexSphereFinset.mp hq1).1
  have hunion : fullSphereFinset n r = Spos ∪ Sneg := by
    ext q
    simp only [fullSphereFinset, Set.Finite.mem_toFinset, fullSphereSet, Finset.mem_union,
      Spos, Sneg, mem_lexSphereFinset, Finset.mem_image]
    change ‖intVecToEuclid q‖ = r ↔ _
    refine ⟨fun hnorm ↦ ?_, fun h ↦ h.elim (·.2) fun ⟨_, hp, hq⟩ ↦ by simpa [← hq] using hp.2⟩
    have hne : q ≠ 0 := fun h0 ↦ by simp [h0] at hnorm; linarith
    by_cases hlex : 0 < toLex q
    · exact Or.inl ⟨hlex, hnorm⟩
    · exact Or.inr ⟨-q, ⟨(toLex_pos_iff_not_neg_pos (neg_ne_zero.mpr hne)).mpr
        (by simpa using hlex), by simp [hnorm]⟩, neg_neg q⟩
  have himg : (∑ q ∈ Sneg, outerProd (intVecToEuclid q) (intVecToEuclid q)) =
      ∑ q ∈ Spos, outerProd (intVecToEuclid q) (intVecToEuclid q) := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ neg_inj.mp h)]
    exact Finset.sum_congr rfl fun q _ ↦ by ext i j; simp [outerProd_apply]
  rw [hunion, Finset.sum_union hdisj, himg, two_smul]

/-- Sum of outer products `q qᵀ` over all lexicographically positive integer multi-indices of
Euclidean length `r` equals `shellBeta n r • I`. -/
theorem prop2_outerProd_lexSphere_sum (n : ℕ) (r : ℝ) :
    (∑ q ∈ lexSphereFinset n r, outerProd (intVecToEuclid q) (intVecToEuclid q)) =
      shellBeta n r • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  cases n with
  | zero => ext i j; exact Fin.elim0 i
  | succ d =>
    by_cases hr : r ≤ 0
    · rw [lexSphereFinset_eq_empty_of_nonpos hr, shellBeta_eq_zero_of_nonpos hr,
        Finset.sum_empty, zero_smul]
    · push Not at hr
      let S := ∑ q ∈ lexSphereFinset (d + 1) r, outerProd (intVecToEuclid q) (intVecToEuclid q)
      let F := ∑ q ∈ fullSphereFinset (d + 1) r, outerProd (intVecToEuclid q) (intVecToEuclid q)
      have hF_two : F = (2 : ℝ) • S := sum_outerProd_fullSphere_eq_two_smul hr
      have hoff : ∀ i j : Fin (d + 1), i ≠ j → F i j = 0 := fun i j hij ↦ by
        let flip : (Fin (d + 1) → ℤ) ≃ (Fin (d + 1) → ℤ) :=
          { toFun := fun q m ↦ if m = i then -q m else q m
            invFun := fun q m ↦ if m = i then -q m else q m
            left_inv := fun q ↦ by ext m; by_cases hm : m = i <;> simp [hm]
            right_inv := fun q ↦ by ext m; by_cases hm : m = i <;> simp [hm] }
        have hmem : ∀ q, flip q ∈ fullSphereFinset (d + 1) r ↔
            q ∈ fullSphereFinset (d + 1) r := fun q ↦ by
          have hsq : ‖intVecToEuclid (flip q)‖ ^ 2 = ‖intVecToEuclid q‖ ^ 2 := by
            rw [norm_sq_intVecToEuclid, norm_sq_intVecToEuclid]
            exact Finset.sum_congr rfl fun m _ ↦ by by_cases hm : m = i <;> simp [flip, hm]
          simp [fullSphereFinset, fullSphereSet,
            (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq]
        have hsum_eq : (∑ q ∈ fullSphereFinset (d + 1) r, (q i : ℝ) * (q j : ℝ)) =
            ∑ q ∈ fullSphereFinset (d + 1) r, -((q i : ℝ) * (q j : ℝ)) :=
          Finset.sum_bij (fun q _ ↦ flip q) (fun q hq ↦ (hmem q).mpr hq)
            (fun _ _ _ _ h ↦ flip.injective h)
            (fun q hq ↦ ⟨flip q, (hmem q).mpr hq, flip.right_inv q⟩)
            fun q _ ↦ by simp [flip, hij.symm]
        have hFij : F i j = ∑ q ∈ fullSphereFinset (d + 1) r, (q i : ℝ) * (q j : ℝ) := by
          simp [F, Matrix.sum_apply, outerProd_apply]
        linarith [Finset.sum_neg_distrib (s := fullSphereFinset (d + 1) r)
          (f := fun q ↦ (q i : ℝ) * (q j : ℝ))]
      have hdiag : ∀ i j : Fin (d + 1), F i i = F j j := fun i j ↦ by
        let swp : (Fin (d + 1) → ℤ) ≃ (Fin (d + 1) → ℤ) :=
          Equiv.arrowCongr (Equiv.swap i j) (Equiv.refl ℤ)
        have hmem : ∀ q, swp q ∈ fullSphereFinset (d + 1) r ↔
            q ∈ fullSphereFinset (d + 1) r := fun q ↦ by
          have hsq : ‖intVecToEuclid (swp q)‖ ^ 2 = ‖intVecToEuclid q‖ ^ 2 := by
            rw [norm_sq_intVecToEuclid, norm_sq_intVecToEuclid]
            exact Equiv.sum_comp (Equiv.swap i j) fun m ↦ (q m : ℝ) ^ 2
          simp [fullSphereFinset, fullSphereSet,
            (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq]
        simp only [F, Matrix.sum_apply, outerProd_apply, intVecToEuclid_apply]
        exact Finset.sum_bij (fun q _ ↦ swp q) (fun q hq ↦ (hmem q).mpr hq)
          (fun _ _ _ _ h ↦ swp.injective h)
          (fun q hq ↦ ⟨swp q, (hmem q).mpr hq, swp.right_inv q⟩) fun q _ ↦ by simp [swp]
      have hS_scalar : S = S 0 0 • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) := by
        ext i j; by_cases hij : i = j
        · subst hij; have hd := hdiag i 0; rw [hF_two] at hd
          simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one] at hd ⊢; linarith
        · have ho := hoff i j hij; rw [hF_two] at ho
          simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne hij, mul_zero] at ho ⊢
          linarith
      have htr_S : S.trace = ((lexSphereFinset (d + 1) r).card : ℝ) * r ^ 2 := by
        dsimp only [S]; rw [Matrix.trace_sum, Finset.sum_congr rfl fun q hq ↦ by
          rw [trace_outerProd, (mem_lexSphereFinset.mp hq).2], Finset.sum_const, nsmul_eq_mul]
      have htr_rhs : (S 0 0 • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)).trace =
          S 0 0 * ((d + 1 : ℕ) : ℝ) := by
        rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      have hn_ne : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
      have heq : S 0 0 * ((d + 1 : ℕ) : ℝ) = ((lexSphereFinset (d + 1) r).card : ℝ) * r ^ 2 := by
        rw [← htr_rhs, ← hS_scalar, htr_S]
      have hS00 : S 0 0 = shellBeta (d + 1) r := by
        rw [shellBeta_of_pos (Nat.succ_pos d), ← mul_div_cancel_right₀ (S 0 0) hn_ne, heq]; ring
      change S = _; rw [hS_scalar, hS00]

/-- Specialization of the outer-product shell identity to squared-integer radii `r = √m`. -/
theorem prop2_outerProd_lexSphere_sqrt_nat (n m : ℕ) :
    (∑ q ∈ lexSphereFinset n (Real.sqrt m), outerProd (intVecToEuclid q) (intVecToEuclid q)) =
      shellBeta n (Real.sqrt m) • (1 : Matrix (Fin n) (Fin n) ℝ) :=
  prop2_outerProd_lexSphere_sum n (Real.sqrt m)

/-- Explicit rational-coefficient shell identity when `r² = m ∈ ℕ` in positive dimension. -/
theorem prop2_outerProd_lexSphere_sq_nat {n m : ℕ} (hn : 0 < n) {r : ℝ} (hr : r ^ 2 = (m : ℝ)) :
    (∑ q ∈ lexSphereFinset n r, outerProd (intVecToEuclid q) (intVecToEuclid q)) =
      (((m : ℝ) / (n : ℝ)) * ((lexSphereFinset n r).card : ℝ)) •
        (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [prop2_outerProd_lexSphere_sum, shellBeta_of_pos hn, hr]

end Papers.arxiv_2101_10060
