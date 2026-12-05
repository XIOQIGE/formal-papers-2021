

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted from Bobo Hua, Wendi Xu (https://arxiv.org/abs/2108.00711); copyright (c) 2021 the
   author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   README.md.
-/

public import Papers.arxiv_2108_00711.NehariManifold
public import Papers.arxiv_2108_00711.Nonlinearity
public import Papers.arxiv_2108_00711.Sobolev
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
/-!
# Weighted Sobolev Spaces and Variational Schrödinger Functional on Locally Finite Graphs
This module builds the weighted Hilbert Sobolev space and $C^1$ variational Nehari framework for
semilinear discrete Schrödinger equations $-\Delta u + P(x) u = f(x, u)$ on locally finite simple
graphs $G = (V, E)$, connecting `SobolevH1 G`, `l2Nemytskii f`, and `IsSzulkinWethFunctional`:
1. **Dirichlet energy, bounded positive potentials, weak $H^1$ solutions, and ground states**:
   `dirichletEnergy`, `IsBoundedPositivePotential`, equivalence of `IsWeakSolution` and
   `IsPointwiseSolution`, and `IsGroundStateSolution` over `schrodingerNehariSet`.
2. **Weighted Hilbert Sobolev space `WeightedSobolevH1 G P`**: Hilbert inner product, linear
   homeomorphisms `weightedToSobolevEquiv` and `weightedToLp2Equiv`, density of finitely supported
   functions, and explicit two-sided norm equivalence bounds.
3. **Schrödinger variational functional & Szulkin--Weth instantiation**: $C^1$ regularity,
   critical-point characterization of weak/pointwise solutions, `IsSzulkinWethFunctional`
   verification, and equivalence between Nehari ground-state minimizers and `IsGroundStateSolution`.
4. **Automorphism pullbacks, weak-limit criticality, $\ell^q$-nonvanishing, and $K_2$ witnesses**:
   isometric pullbacks along `σ : G ≃g G`, weak-limit critical-point passage, $\ell^q$-nonvanishing
   and vertex concentration, and ground/excited-state witnesses on `completeGraph (Fin 2)`.
## Main declarations
- `GraphSchrodinger.dirichletEnergy`, `GraphSchrodinger.IsBoundedPositivePotential`,
  `GraphSchrodinger.IsWeakSolution`, `GraphSchrodinger.isWeakSolution_iff_isPointwiseSolution`,
  `GraphSchrodinger.schrodingerEnergy`, `GraphSchrodinger.schrodingerNehariSet`,
  `GraphSchrodinger.IsGroundStateSolution`, `GraphSchrodinger.WeightedSobolevH1`,
  `GraphSchrodinger.weightedToSobolevEquiv`, `GraphSchrodinger.weightedToLp2Equiv`.
- `GraphSchrodinger.schrodingerNemytskii`, `GraphSchrodinger.schrodingerFunctional`,
  `GraphSchrodinger.fderiv_schrodingerFunctional_eq_zero_iff_isWeakSolution`,
  `GraphSchrodinger.instIsSzulkinWethFunctionalSchrodingerNemytskii`,
  `GraphSchrodinger.isGroundStateSolution_of_nehari_minimizer`,
  `GraphSchrodinger.isGroundStateSolution_iff_of_exists_nehari_minimizer`.
- `GraphSchrodinger.sobolevPullback`, `GraphSchrodinger.weightedSobolevPullback`,
  `GraphSchrodinger.fderiv_schrodingerFunctional_eq_zero_of_tendsto_toWeakSpace`,
  `GraphSchrodinger.not_tendsto_tsum_rpow_of_unit_ray_bounded`,
  `GraphSchrodinger.not_tendsto_tsum_rpow_of_mem_nehariManifold`,
  `GraphSchrodinger.not_tendsto_tsum_rpow_of_norm_ge_of_tendsto_fderiv`,
  `GraphSchrodinger.exists_isGroundStateSolution_completeGraph_fin2`,
  `GraphSchrodinger.exists_weakSolution_not_isGroundStateSolution_completeGraph_fin2`.
## Source correspondence
Read against `NLS.tex` (B. Hua and W. Xu):
- Sections 1--2 (`\label{maineq}`, `\label{bdd ptt}`, lines 87--125, 184--245):
  `GraphSchrodinger.dirichletEnergy`, `GraphSchrodinger.IsBoundedPositivePotential`,
  `GraphSchrodinger.IsWeakSolution`, `GraphSchrodinger.IsGroundStateSolution`,
  `GraphSchrodinger.WeightedSobolevH1`, `GraphSchrodinger.weightedToSobolevEquiv`,
  `GraphSchrodinger.weightedToLp2Equiv`.
- Section 3 & Appendix (`\label{lem1}`, `\label{prop1}`, lines 250--266, 508--576):
  `GraphSchrodinger.schrodingerNemytskii`, `GraphSchrodinger.schrodingerFunctional`,
  `GraphSchrodinger.instIsSzulkinWethFunctionalSchrodingerNemytskii`,
  `GraphSchrodinger.isGroundStateSolution_of_nehari_minimizer`.
- Sections 4--5 (`\label{thm1}`, `\label{thm2}`, `\label{thm3}`, lines 330--432, 456--503):
  `GraphSchrodinger.sobolevPullback`, `GraphSchrodinger.weightedSobolevPullback`,
  `GraphSchrodinger.fderiv_schrodingerFunctional_eq_zero_of_tendsto_toWeakSpace`,
  `GraphSchrodinger.not_tendsto_tsum_rpow_of_unit_ray_bounded`,
  `GraphSchrodinger.not_tendsto_tsum_rpow_of_mem_nehariManifold`,
  `GraphSchrodinger.not_tendsto_tsum_rpow_of_norm_ge_of_tendsto_fderiv`.
## Formalization notes

`NLS.tex` lines 339/357 normalize $c_1 \ge 1$, generalized here to $c_1 > 0$; lines 398--403
use $\Phi'(u_n) u_n = 0$ on $\mathcal{N}$, so `not_tendsto_tsum_rpow_of_mem_nehariManifold` drops
unused hypotheses while `not_tendsto_tsum_rpow_of_norm_ge_of_tendsto_fderiv` treats general PS
sequences.
-/

@[expose] public section
noncomputable section

open Asymptotics Filter Set Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2108_00711

/-! ### 1. Dirichlet Energy, Bounded Positive Potentials, Weak Solutions, and Ground States -/

section DirichletEnergy

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

/-- Global discrete Dirichlet energy $\mathcal{E}(u) = \sum_{x \in V} |\nabla u|(x)^2$. -/
def dirichletEnergy (u : SobolevH1 G) : ℝ := ∑' x : V, gradNorm G u x ^ 2
lemma dirichletEnergy_def (u : SobolevH1 G) :
    dirichletEnergy G u = ∑' x : V, gradNorm G u x ^ 2 := rfl
@[simp, grind =] lemma dirichletEnergy_zero : dirichletEnergy G 0 = 0 := by
  rw [dirichletEnergy_def]; simp
@[simp, grind =] lemma dirichletEnergy_neg (u : SobolevH1 G) :
    dirichletEnergy G (-u) = dirichletEnergy G u := by
  rw [dirichletEnergy_def, dirichletEnergy_def]; simp

/-- Nonnegativity $\mathcal{E}(u) \ge 0$ of the global Dirichlet energy. -/
theorem dirichletEnergy_nonneg (u : SobolevH1 G) : 0 ≤ dirichletEnergy G u :=
  tsum_nonneg fun x ↦ sq_nonneg (gradNorm G u x)
/-- Equality $\mathcal{E}(u) = \sum_{x \in V} \Gamma(u, u)(x)$. -/
theorem dirichletEnergy_eq_tsum_dirichletForm (u : SobolevH1 G) :
    dirichletEnergy G u = ∑' x : V, dirichletForm G u u x := by
  rw [dirichletEnergy_def]; exact tsum_congr fun x ↦ sq_gradNorm G u x
/-- Summability of $x \mapsto |\nabla u|(x)^2$ for $u \in H^1(G)$. -/
theorem summable_sq_gradNorm (u : SobolevH1 G) : Summable fun x : V ↦ gradNorm G u x ^ 2 :=
  (summable_dirichletForm u u).congr fun x ↦ (sq_gradNorm G u x).symm
/-- Quadratic decomposition $\|u\|_{H^1}^2 = \mathcal{E}(u) + \|u\|_{\ell^2}^2$ on `SobolevH1 G`. -/
theorem norm_sq_sobolevH1_eq_dirichletEnergy_add_lp2 (u : SobolevH1 G) :
    ‖u‖ ^ 2 = dirichletEnergy G u + ‖toLp2CLM G u‖ ^ 2 := by
  have hsq : HasSum (fun x : V ↦ (u x) ^ 2) (‖toLp2CLM G u‖ ^ 2) := by
    simpa [Real.norm_eq_abs, sq_abs] using lp.hasSum_norm (p := 2) (by norm_num) (toLp2CLM G u)
  rw [norm_sq_sobolevH1_eq, (summable_sq_gradNorm G u).tsum_add hsq.summable,
    ← dirichletEnergy_def, hsq.tsum_eq]
/-- Under bounded degree `d`, $\mathcal{E}(u) \le 2 d \|u\|_{\ell^2}^2$ for $u \in H^1(G)$. -/
theorem dirichletEnergy_le_of_hasBoundedDegree {d : ℕ} (hd : G.HasBoundedDegree d)
    (u : SobolevH1 G) : dirichletEnergy G u ≤ 2 * (d : ℝ) * ‖toLp2CLM G u‖ ^ 2 := by
  rw [dirichletEnergy_eq_tsum_dirichletForm]
  exact tsum_dirichletForm_lp2_le_of_hasBoundedDegree G hd (toLp2CLM G u)
end DirichletEnergy

section BoundedPositivePotential
/-- Uniformly positive and bounded potential $c_1 \le P(x) \le c_2$ on `V` (`0 < c₁`, `0 < c₂`). -/
class IsBoundedPositivePotential {V : Type*} (P : V → ℝ) : Prop where
  /-- Uniform positive lower bound `0 < c₁ ≤ P x` for all `x : V`. -/
  exists_lower : ∃ c₁ > (0 : ℝ), ∀ x : V, c₁ ≤ P x
  /-- Uniform positive upper bound `P x ≤ c₂` (`0 < c₂`) for all `x : V`. -/
  exists_upper : ∃ c₂ > (0 : ℝ), ∀ x : V, P x ≤ c₂
/-- Explicit conjunction characterization of `GraphSchrodinger.IsBoundedPositivePotential`. -/
theorem isBoundedPositivePotential_iff {V : Type*} {P : V → ℝ} :
    IsBoundedPositivePotential P ↔
      (∃ c₁ > (0 : ℝ), ∀ x : V, c₁ ≤ P x) ∧ (∃ c₂ > (0 : ℝ), ∀ x : V, P x ≤ c₂) :=
  ⟨fun h ↦ ⟨h.exists_lower, h.exists_upper⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩
/-- Pointwise strict positivity `0 < P x` under `IsBoundedPositivePotential P`. -/
theorem IsBoundedPositivePotential.pos {V : Type*} {P : V → ℝ} [IsBoundedPositivePotential P]
    (x : V) : 0 < P x :=
  let ⟨_, hc₁, hlow⟩ := IsBoundedPositivePotential.exists_lower (P := P); hc₁.trans_le (hlow x)
/-- Pointwise nonnegativity `0 ≤ P x` under `IsBoundedPositivePotential P`. -/
theorem IsBoundedPositivePotential.nonneg {V : Type*} {P : V → ℝ} [IsBoundedPositivePotential P]
    (x : V) : 0 ≤ P x := (IsBoundedPositivePotential.pos x).le
/-- Positive constant potentials `fun _ ↦ c` (`0 < c`) satisfy `IsBoundedPositivePotential`. -/
theorem IsBoundedPositivePotential.const {V : Type*} {c : ℝ} (hc : 0 < c) :
    IsBoundedPositivePotential (fun _ : V ↦ c) :=
  ⟨⟨c, hc, fun _ ↦ le_rfl⟩, ⟨c, hc, fun _ ↦ le_rfl⟩⟩
/-- Pullback of `IsBoundedPositivePotential` along an arbitrary vertex map `σ : W → V`. -/
theorem IsBoundedPositivePotential.comp_left {V W : Type*} {P : V → ℝ}
    [IsBoundedPositivePotential P] (σ : W → V) :
    IsBoundedPositivePotential (fun w : W ↦ P (σ w)) where
  exists_lower := let ⟨c₁, hc₁, h₁⟩ := IsBoundedPositivePotential.exists_lower (P := P)
    ⟨c₁, hc₁, fun w ↦ h₁ (σ w)⟩
  exists_upper := let ⟨c₂, hc₂, h₂⟩ := IsBoundedPositivePotential.exists_upper (P := P)
    ⟨c₂, hc₂, fun w ↦ h₂ (σ w)⟩
private lemma summable_abs_pot_mul_lp2 {V : Type*} (P : V → ℝ) [IsBoundedPositivePotential P]
    (u v : lp (fun _ : V ↦ ℝ) 2) : Summable fun x : V ↦ |P x * (u x * v x)| := by
  obtain ⟨c₂, _, hhigh⟩ := IsBoundedPositivePotential.exists_upper (P := P)
  have hmul : Summable fun x : V ↦ |u x| * |v x| := by
    simpa only [Real.norm_eq_abs] using
      lp.summable_mul (by rw [Real.holderConjugate_iff]; norm_num) u v
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun x ↦ ?_) (hmul.mul_left c₂)
  rw [abs_mul, abs_mul, abs_of_pos (IsBoundedPositivePotential.pos x)]
  exact mul_le_mul_of_nonneg_right (hhigh x) (by positivity)
/-- Summability of $x \mapsto P(x) u(x) v(x)$ for $u, v \in H^1(G)$. -/
theorem summable_pot_mul_sobolevH1 {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (P : V → ℝ) [IsBoundedPositivePotential P] (u v : SobolevH1 G) :
    Summable fun x : V ↦ P x * (u x * v x) :=
  (summable_abs_pot_mul_lp2 P (toLp2CLM G u) (toLp2CLM G v)).of_abs
/-- Summability of $x \mapsto P(x) u(x)^2$ for $u \in H^1(G)$. -/
theorem summable_pot_sq_sobolevH1 {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (P : V → ℝ) [IsBoundedPositivePotential P] (u : SobolevH1 G) :
    Summable fun x : V ↦ P x * (u x) ^ 2 :=
  (summable_pot_mul_sobolevH1 P u u).congr fun _ ↦ by rw [sq]
end BoundedPositivePotential

section WeakAndGroundStateSolutions

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

/-- Weak $H^1(G)$-solution predicate for $-\Delta u + P(x) u = f(x, u)$. -/
def IsWeakSolution (P : V → ℝ) (f : V → ℝ → ℝ) (u : SobolevH1 G) : Prop :=
  ∀ φ : SobolevH1 G,
    (∑' x : V, (dirichletForm G u φ x + P x * (u x * φ x))) = ∑' x : V, f x (u x) * φ x
lemma isWeakSolution_def (P : V → ℝ) (f : V → ℝ → ℝ) (u : SobolevH1 G) :
    IsWeakSolution G P f u = ∀ φ : SobolevH1 G,
      (∑' x : V, (dirichletForm G u φ x + P x * (u x * φ x))) = ∑' x : V, f x (u x) * φ x := rfl
variable {G} in
@[simp, grind =] lemma isWeakSolution_iff {P : V → ℝ} {f : V → ℝ → ℝ} {u : SobolevH1 G} :
    IsWeakSolution G P f u ↔ ∀ φ : SobolevH1 G,
      (∑' x : V, (dirichletForm G u φ x + P x * (u x * φ x))) = ∑' x : V, f x (u x) * φ x :=
  Iff.rfl

variable {G} in
/-- Every weak $H^1(G)$-solution is unconditionally a weak $C_c(V)$-solution. -/
theorem IsWeakSolution.isWeakCcSolution {P : V → ℝ} {f : V → ℝ → ℝ} {u : SobolevH1 G}
    (hu : IsWeakSolution G P f u) : IsWeakCcSolution G P f u := by
  rw [isWeakCcSolution_iff]; intro ψ
  have hcoe : (ofFinsupp G ψ : V → ℝ) = (ψ : V → ℝ) := funext (ofFinsupp_apply ψ)
  simpa only [hcoe] using hu (ofFinsupp G ψ)

variable {G} in
/-- Every weak $H^1(G)$-solution is unconditionally a pointwise solution on `V`. -/
theorem IsWeakSolution.isPointwiseSolution {P : V → ℝ} {f : V → ℝ → ℝ} {u : SobolevH1 G}
    (hu : IsWeakSolution G P f u) : IsPointwiseSolution G P f u :=
  isWeakCcSolution_iff_isPointwiseSolution.mp hu.isWeakCcSolution

/-- Variational Schrödinger energy functional on `SobolevH1 G`. -/
def schrodingerEnergy (P : V → ℝ) (f : V → ℝ → ℝ) (u : SobolevH1 G) : ℝ :=
  (1 / 2 : ℝ) * (∑' x : V, (gradNorm G u x ^ 2 + P x * (u x) ^ 2)) - ∑' x : V, primitiveF f x (u x)
lemma schrodingerEnergy_def (P : V → ℝ) (f : V → ℝ → ℝ) (u : SobolevH1 G) :
    schrodingerEnergy G P f u =
      (1 / 2 : ℝ) * (∑' x : V, (gradNorm G u x ^ 2 + P x * (u x) ^ 2)) -
        ∑' x : V, primitiveF f x (u x) := rfl
@[simp, grind =] lemma schrodingerEnergy_zero (P : V → ℝ) (f : V → ℝ → ℝ) :
    schrodingerEnergy G P f 0 = 0 := by rw [schrodingerEnergy_def]; simp

/-- Nehari constraint set on `SobolevH1 G`. -/
def schrodingerNehariSet (P : V → ℝ) (f : V → ℝ → ℝ) : Set (SobolevH1 G) :=
  {u : SobolevH1 G |
    u ≠ 0 ∧ (∑' x : V, (gradNorm G u x ^ 2 + P x * (u x) ^ 2)) = ∑' x : V, f x (u x) * u x}
lemma schrodingerNehariSet_def (P : V → ℝ) (f : V → ℝ → ℝ) :
    schrodingerNehariSet G P f = {u : SobolevH1 G |
      u ≠ 0 ∧ (∑' x : V, (gradNorm G u x ^ 2 + P x * (u x) ^ 2)) = ∑' x : V, f x (u x) * u x} :=
  rfl
variable {G} in
@[simp, grind =] lemma mem_schrodingerNehariSet_iff {P : V → ℝ} {f : V → ℝ → ℝ}
    {u : SobolevH1 G} : u ∈ schrodingerNehariSet G P f ↔
      u ≠ 0 ∧ (∑' x : V, (gradNorm G u x ^ 2 + P x * (u x) ^ 2)) = ∑' x : V, f x (u x) * u x :=
  Iff.rfl

variable {G} in
/-- Every nonzero weak $H^1(G)$-solution belongs to `schrodingerNehariSet G P f`. -/
theorem IsWeakSolution.mem_schrodingerNehariSet {P : V → ℝ} {f : V → ℝ → ℝ} {u : SobolevH1 G}
    (hu0 : u ≠ 0) (hu : IsWeakSolution G P f u) : u ∈ schrodingerNehariSet G P f :=
  ⟨hu0, (tsum_congr fun _ ↦ by rw [sq_gradNorm, sq]).trans (hu u)⟩

/-- Ground-state solution predicate on `SobolevH1 G`: nonzero weak solution with strictly positive
energy attaining the minimum over `schrodingerNehariSet G P f`. -/
def IsGroundStateSolution (P : V → ℝ) (f : V → ℝ → ℝ) (u : SobolevH1 G) : Prop :=
  u ≠ 0 ∧ IsWeakSolution G P f u ∧ 0 < schrodingerEnergy G P f u ∧
    ∀ v ∈ schrodingerNehariSet G P f, schrodingerEnergy G P f u ≤ schrodingerEnergy G P f v
lemma isGroundStateSolution_def (P : V → ℝ) (f : V → ℝ → ℝ) (u : SobolevH1 G) :
    IsGroundStateSolution G P f u =
      (u ≠ 0 ∧ IsWeakSolution G P f u ∧ 0 < schrodingerEnergy G P f u ∧
        ∀ v ∈ schrodingerNehariSet G P f,
          schrodingerEnergy G P f u ≤ schrodingerEnergy G P f v) := rfl
variable {G} in
@[simp, grind =] lemma isGroundStateSolution_iff {P : V → ℝ} {f : V → ℝ → ℝ} {u : SobolevH1 G} :
    IsGroundStateSolution G P f u ↔
      u ≠ 0 ∧ IsWeakSolution G P f u ∧ 0 < schrodingerEnergy G P f u ∧
        ∀ v ∈ schrodingerNehariSet G P f,
          schrodingerEnergy G P f u ≤ schrodingerEnergy G P f v := Iff.rfl

variable {G} in
/-- Every ground-state solution is nonzero. -/
theorem IsGroundStateSolution.ne_zero {P : V → ℝ} {f : V → ℝ → ℝ} {u : SobolevH1 G}
    (h : IsGroundStateSolution G P f u) : u ≠ 0 := h.1
variable {G} in
/-- Every ground-state solution is a weak $H^1(G)$-solution. -/
theorem IsGroundStateSolution.isWeakSolution {P : V → ℝ} {f : V → ℝ → ℝ} {u : SobolevH1 G}
    (h : IsGroundStateSolution G P f u) : IsWeakSolution G P f u := h.2.1
variable {G} in
/-- Every ground-state solution has strictly positive Schrödinger energy. -/
theorem IsGroundStateSolution.schrodingerEnergy_pos {P : V → ℝ} {f : V → ℝ → ℝ} {u : SobolevH1 G}
    (h : IsGroundStateSolution G P f u) : 0 < schrodingerEnergy G P f u := h.2.2.1
variable {G} in
/-- Every ground-state solution is a pointwise solution on `V`. -/
theorem IsGroundStateSolution.isPointwiseSolution {P : V → ℝ} {f : V → ℝ → ℝ} {u : SobolevH1 G}
    (h : IsGroundStateSolution G P f u) : IsPointwiseSolution G P f u :=
  h.isWeakSolution.isPointwiseSolution
variable {G} in
/-- Every ground-state solution belongs to `schrodingerNehariSet G P f`. -/
theorem IsGroundStateSolution.mem_schrodingerNehariSet {P : V → ℝ} {f : V → ℝ → ℝ}
    {u : SobolevH1 G} (h : IsGroundStateSolution G P f u) : u ∈ schrodingerNehariSet G P f :=
  h.isWeakSolution.mem_schrodingerNehariSet h.ne_zero
variable {G} in
/-- A ground-state solution has energy less than or equal to every nonzero weak solution. -/
theorem IsGroundStateSolution.le_of_isWeakSolution {P : V → ℝ} {f : V → ℝ → ℝ}
    {u v : SobolevH1 G} (hu : IsGroundStateSolution G P f u) (hv0 : v ≠ 0)
    (hv : IsWeakSolution G P f v) : schrodingerEnergy G P f u ≤ schrodingerEnergy G P f v :=
  hu.2.2.2 v (hv.mem_schrodingerNehariSet hv0)

end WeakAndGroundStateSolutions

/-! ### 2. Weighted Hilbert Sobolev Space `WeightedSobolevH1 G P` -/

/-- Weighted discrete first-order Sobolev space $H^1_P(G)$ carrying the inner product
$\langle u, v \rangle_P = \sum_{x \in V} (\Gamma(u, v)(x) + P(x) u(x) v(x))$. -/
structure WeightedSobolevH1 {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (P : V → ℝ) where
  /-- Underlying unweighted Sobolev function in `SobolevH1 G`. -/
  toSobolev : SobolevH1 G

section WeightedSobolevAlgebraic

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {P : V → ℝ}

lemma WeightedSobolevH1.toSobolev_injective :
    Function.Injective (WeightedSobolevH1.toSobolev (G := G) (P := P)) :=
  fun ⟨_⟩ ⟨_⟩ h ↦ congrArg WeightedSobolevH1.mk h

/-- Coercion of `WeightedSobolevH1 G P` to vertex functions `V → ℝ`. -/
instance instFunLikeWeightedSobolevH1 : FunLike (WeightedSobolevH1 G P) V ℝ where
  coe u x := u.toSobolev x
  coe_injective _ _ h := congrArg WeightedSobolevH1.mk (SobolevH1.ext (congrFun h))

/-- Extensionality of elements in `WeightedSobolevH1 G P` by vertex evaluation. -/
@[ext] theorem WeightedSobolevH1.ext {u v : WeightedSobolevH1 G P} (h : ∀ x : V, u x = v x) :
    u = v := DFunLike.ext u v h
@[simp, grind =] lemma toSobolev_apply (u : WeightedSobolevH1 G P) (x : V) :
    u.toSobolev x = u x := rfl
@[simp, grind =] lemma mk_weightedSobolevH1_apply (u : SobolevH1 G) (x : V) :
    (⟨u⟩ : WeightedSobolevH1 G P) x = u x := rfl

/-- Zero element of `WeightedSobolevH1 G P`. -/
instance : Zero (WeightedSobolevH1 G P) := ⟨⟨0⟩⟩
/-- Addition on `WeightedSobolevH1 G P`. -/
instance : Add (WeightedSobolevH1 G P) := ⟨fun u v ↦ ⟨u.toSobolev + v.toSobolev⟩⟩
/-- Negation on `WeightedSobolevH1 G P`. -/
instance : Neg (WeightedSobolevH1 G P) := ⟨fun u ↦ ⟨-u.toSobolev⟩⟩
/-- Subtraction on `WeightedSobolevH1 G P`. -/
instance : Sub (WeightedSobolevH1 G P) := ⟨fun u v ↦ ⟨u.toSobolev - v.toSobolev⟩⟩
/-- Natural-number scalar action on `WeightedSobolevH1 G P`. -/
instance : SMul ℕ (WeightedSobolevH1 G P) := ⟨fun n u ↦ ⟨n • u.toSobolev⟩⟩
/-- Integer scalar action on `WeightedSobolevH1 G P`. -/
instance : SMul ℤ (WeightedSobolevH1 G P) := ⟨fun z u ↦ ⟨z • u.toSobolev⟩⟩
/-- Real scalar action on `WeightedSobolevH1 G P`. -/
instance : SMul ℝ (WeightedSobolevH1 G P) := ⟨fun c u ↦ ⟨c • u.toSobolev⟩⟩

/-- Additive commutative group structure on `WeightedSobolevH1 G P`. -/
instance instAddCommGroupWeightedSobolevH1 : AddCommGroup (WeightedSobolevH1 G P) :=
  (WeightedSobolevH1.toSobolev_injective (G := G) (P := P)).addCommGroup _ rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Real module structure on `WeightedSobolevH1 G P`. -/
instance instModuleWeightedSobolevH1 : Module ℝ (WeightedSobolevH1 G P) :=
  (WeightedSobolevH1.toSobolev_injective (G := G) (P := P)).module ℝ
    ⟨⟨WeightedSobolevH1.toSobolev, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

@[simp] lemma toSobolev_zero : (0 : WeightedSobolevH1 G P).toSobolev = 0 := rfl
@[simp, grind =] lemma toSobolev_add (u v : WeightedSobolevH1 G P) :
    (u + v).toSobolev = u.toSobolev + v.toSobolev := rfl
@[simp, grind =] lemma toSobolev_sub (u v : WeightedSobolevH1 G P) :
    (u - v).toSobolev = u.toSobolev - v.toSobolev := rfl
@[simp, grind =] lemma toSobolev_neg (u : WeightedSobolevH1 G P) :
    (-u).toSobolev = -u.toSobolev := rfl
@[simp, grind =] lemma toSobolev_smul (c : ℝ) (u : WeightedSobolevH1 G P) :
    (c • u).toSobolev = c • u.toSobolev := rfl
@[simp] lemma WeightedSobolevH1.coe_zero : ⇑(0 : WeightedSobolevH1 G P) = 0 := rfl
@[simp, grind =] lemma WeightedSobolevH1.coe_add (u v : WeightedSobolevH1 G P) :
    ⇑(u + v) = ⇑u + ⇑v := rfl
@[simp, grind =] lemma WeightedSobolevH1.coe_sub (u v : WeightedSobolevH1 G P) :
    ⇑(u - v) = ⇑u - ⇑v := rfl
@[simp, grind =] lemma WeightedSobolevH1.coe_neg (u : WeightedSobolevH1 G P) :
    ⇑(-u) = -⇑u := rfl
@[simp, grind =] lemma WeightedSobolevH1.coe_smul (c : ℝ) (u : WeightedSobolevH1 G P) :
    ⇑(c • u) = c • ⇑u := rfl
@[simp, grind =] lemma toSobolev_eq_zero_iff {u : WeightedSobolevH1 G P} :
    u.toSobolev = 0 ↔ u = 0 :=
  ⟨fun h ↦ WeightedSobolevH1.toSobolev_injective h, fun h ↦ by simp [h]⟩

/-- Nontriviality of `WeightedSobolevH1 G P` on any nonempty vertex type. -/
instance instNontrivialWeightedSobolevH1 [Nonempty V] : Nontrivial (WeightedSobolevH1 G P) :=
  let ⟨u, v, huv⟩ := exists_pair_ne (SobolevH1 G)
  ⟨⟨u⟩, ⟨v⟩, fun h ↦ huv (congrArg WeightedSobolevH1.toSobolev h)⟩

variable (G P) in
/-- Canonical linear inclusion of $V \to_0 \mathbb{R}$ into `WeightedSobolevH1 G P`. -/
def weightedOfFinsupp : (V →₀ ℝ) →ₗ[ℝ] WeightedSobolevH1 G P where
  toFun φ := ⟨ofFinsupp G φ⟩
  map_add' φ ψ := congrArg WeightedSobolevH1.mk ((ofFinsupp G).map_add φ ψ)
  map_smul' c φ := congrArg WeightedSobolevH1.mk ((ofFinsupp G).map_smul c φ)
@[simp, grind =] theorem weightedOfFinsupp_apply (φ : V →₀ ℝ) (x : V) :
    weightedOfFinsupp G P φ x = φ x := ofFinsupp_apply φ x
@[simp] theorem toSobolev_weightedOfFinsupp (φ : V →₀ ℝ) :
    (weightedOfFinsupp G P φ).toSobolev = ofFinsupp G φ := rfl

end WeightedSobolevAlgebraic

section WeightedSobolevHilbert

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (P : V → ℝ)
  [IsBoundedPositivePotential P]

variable {G P} in
private lemma summable_pot_mul (u v : WeightedSobolevH1 G P) :
    Summable fun x : V ↦ P x * (u x * v x) :=
  summable_pot_mul_sobolevH1 P u.toSobolev v.toSobolev

variable {G P} in
private lemma summable_pot_sq (u : WeightedSobolevH1 G P) :
    Summable fun x : V ↦ P x * (u x) ^ 2 :=
  summable_pot_sq_sobolevH1 P u.toSobolev

/-- Positive-definite real inner product core on `WeightedSobolevH1 G P`. -/
@[instance_reducible]
def weightedInnerProductCore : InnerProductSpace.Core ℝ (WeightedSobolevH1 G P) where
  inner u v := ∑' x : V, (dirichletForm G u.toSobolev v.toSobolev x + P x * (u x * v x))
  conj_inner_symm u v := by
    simp only [RCLike.conj_to_real]
    exact tsum_congr fun x ↦ by rw [dirichletForm_comm, mul_comm (v x) (u x)]
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    exact tsum_nonneg fun x ↦ add_nonneg (dirichletForm_self_nonneg G u.toSobolev x)
      (mul_nonneg (IsBoundedPositivePotential.nonneg x) (mul_self_nonneg (u x)))
  add_left u v w := by
    have hu := (summable_dirichletForm u.toSobolev w.toSobolev).add (summable_pot_mul u w)
    have hv := (summable_dirichletForm v.toSobolev w.toSobolev).add (summable_pot_mul v w)
    rw [← hu.tsum_add hv]; refine tsum_congr fun x ↦ ?_
    rw [toSobolev_add, coe_add, dirichletForm_add_left, WeightedSobolevH1.coe_add, Pi.add_apply]
    ring
  smul_left u v c := by
    simp only [RCLike.conj_to_real, ← tsum_mul_left]; refine tsum_congr fun x ↦ ?_
    rw [toSobolev_smul, coe_smul, dirichletForm_smul_left, WeightedSobolevH1.coe_smul,
      Pi.smul_apply, smul_eq_mul]; ring
  definite u hu := by
    ext x; change u x = 0
    have hsum := (summable_dirichletForm u.toSobolev u.toSobolev).add (summable_pot_mul u u)
    have hnn (y : V) : 0 ≤ dirichletForm G u.toSobolev u.toSobolev y + P y * (u y * u y) :=
      add_nonneg (dirichletForm_self_nonneg G u.toSobolev y)
        (mul_nonneg (IsBoundedPositivePotential.nonneg y) (mul_self_nonneg (u y)))
    have hx := le_antisymm ((hsum.le_tsum x fun y _ ↦ hnn y).trans_eq hu) (hnn x)
    have hPx : P x * (u x * u x) = 0 :=
      le_antisymm (by linarith [dirichletForm_self_nonneg G u.toSobolev x])
        (mul_nonneg (IsBoundedPositivePotential.nonneg x) (mul_self_nonneg (u x)))
    exact mul_self_eq_zero.mp ((mul_eq_zero.mp hPx).resolve_left
      (IsBoundedPositivePotential.pos x).ne')

/-- Weighted Sobolev norm structure on `WeightedSobolevH1 G P`. -/
instance instNormedAddCommGroupWeightedSobolevH1 :
    NormedAddCommGroup (WeightedSobolevH1 G P) :=
  let _ := weightedInnerProductCore G P; InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
/-- Weighted real Hilbert inner product structure on `WeightedSobolevH1 G P`. -/
instance instInnerProductSpaceWeightedSobolevH1 :
    InnerProductSpace ℝ (WeightedSobolevH1 G P) :=
  let _ := weightedInnerProductCore G P; InnerProductSpace.ofCore _

variable {G P}

/-- Weighted inner product $\langle u, v \rangle_P = \sum_x (\Gamma(u, v)(x) + P(x) u(x) v(x))$. -/
theorem inner_weightedSobolevH1_eq (u v : WeightedSobolevH1 G P) :
    ⟪u, v⟫_ℝ = ∑' x : V, (dirichletForm G u.toSobolev v.toSobolev x + P x * (u x * v x)) := rfl
/-- Split weighted inner product formula on `WeightedSobolevH1 G P`. -/
theorem inner_weightedSobolevH1_eq_add_tsum (u v : WeightedSobolevH1 G P) :
    ⟪u, v⟫_ℝ = (∑' x : V, dirichletForm G u.toSobolev v.toSobolev x) +
        ∑' x : V, P x * (u x * v x) :=
  (summable_dirichletForm u.toSobolev v.toSobolev).tsum_add (summable_pot_mul u v)
/-- Squared weighted norm $\|u\|_P^2 = \sum_x (|\nabla u|(x)^2 + P(x) u(x)^2)$. -/
theorem norm_sq_weightedSobolevH1_eq (u : WeightedSobolevH1 G P) :
    ‖u‖ ^ 2 = ∑' x : V, (gradNorm G u.toSobolev x ^ 2 + P x * (u x) ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, inner_weightedSobolevH1_eq]
  exact tsum_congr fun _ ↦ by rw [sq_gradNorm, sq]
/-- Decomposition $\|u\|_P^2 = \mathcal{E}(u) + \sum_x P(x) u(x)^2$ on `WeightedSobolevH1 G P`. -/
theorem norm_sq_weightedSobolevH1_eq_dirichletEnergy_add (u : WeightedSobolevH1 G P) :
    ‖u‖ ^ 2 = dirichletEnergy G u.toSobolev + ∑' x : V, P x * (u x) ^ 2 := by
  rw [norm_sq_weightedSobolevH1_eq, dirichletEnergy_def]
  exact (summable_sq_gradNorm G u.toSobolev).tsum_add (summable_pot_sq u)

/-- Lower norm comparison $\sqrt{\min(1, c_1)} \, \|u\|_{H^1} \le \|u\|_P$ when $0 < c_1 \le P$. -/
theorem sqrt_min_mul_norm_toSobolev_le {c₁ : ℝ} (hc₁ : 0 < c₁) (hlow : ∀ x : V, c₁ ≤ P x)
    (u : WeightedSobolevH1 G P) : Real.sqrt (min 1 c₁) * ‖u.toSobolev‖ ≤ ‖u‖ := by
  have hm : 0 < min 1 c₁ := lt_min zero_lt_one hc₁
  rw [← sq_le_sq₀ (by positivity) (norm_nonneg u), mul_pow, Real.sq_sqrt hm.le,
    norm_sq_sobolevH1_eq, norm_sq_weightedSobolevH1_eq, ← tsum_mul_left]
  have hs1 := ((summable_sq_gradNorm G u.toSobolev).add
    ((summable_mul_sobolevH1 u.toSobolev u.toSobolev).congr fun _ ↦ (sq _).symm)).mul_left
    (min 1 c₁)
  refine hs1.tsum_le_tsum (fun x ↦ ?_)
    ((summable_sq_gradNorm G u.toSobolev).add (summable_pot_sq u))
  have h1 := mul_le_of_le_one_left (sq_nonneg (gradNorm G u.toSobolev x)) (min_le_left 1 c₁)
  have h2 := mul_le_mul_of_nonneg_right ((min_le_right 1 c₁).trans (hlow x)) (sq_nonneg (u x))
  rw [toSobolev_apply]; linarith
/-- Upper norm comparison $\|u\|_P \le \sqrt{\max(1, c_2)} \, \|u\|_{H^1}$ when $P \le c_2$. -/
theorem norm_le_sqrt_max_mul_norm_toSobolev {c₂ : ℝ} (hhigh : ∀ x : V, P x ≤ c₂)
    (u : WeightedSobolevH1 G P) : ‖u‖ ≤ Real.sqrt (max 1 c₂) * ‖u.toSobolev‖ := by
  have hm : 0 ≤ max 1 c₂ := le_max_of_le_left zero_le_one
  rw [← sq_le_sq₀ (norm_nonneg u) (by positivity), mul_pow, Real.sq_sqrt hm,
    norm_sq_weightedSobolevH1_eq, norm_sq_sobolevH1_eq, ← tsum_mul_left]
  have hs2 := ((summable_sq_gradNorm G u.toSobolev).add
    ((summable_mul_sobolevH1 u.toSobolev u.toSobolev).congr fun _ ↦ (sq _).symm)).mul_left
    (max 1 c₂)
  refine ((summable_sq_gradNorm G u.toSobolev).add (summable_pot_sq u)).tsum_le_tsum
    (fun x ↦ ?_) hs2
  have h1 := le_mul_of_one_le_left (sq_nonneg (gradNorm G u.toSobolev x)) (le_max_left 1 c₂)
  have h2 := mul_le_mul_of_nonneg_right ((hhigh x).trans (le_max_right 1 c₂)) (sq_nonneg (u x))
  rw [toSobolev_apply]; linarith

variable (G P) in
/-- Continuous linear map forgetting the weight `WeightedSobolevH1 G P →L[ℝ] SobolevH1 G`. -/
def weightedToSobolevCLM : WeightedSobolevH1 G P →L[ℝ] SobolevH1 G :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := WeightedSobolevH1.toSobolev, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (by
      obtain ⟨c₁, hc₁, hlow⟩ := IsBoundedPositivePotential.exists_lower (P := P)
      have hm : 0 < Real.sqrt (min 1 c₁) := Real.sqrt_pos.mpr (lt_min zero_lt_one hc₁)
      refine ⟨(Real.sqrt (min 1 c₁))⁻¹, fun u ↦ ?_⟩
      rw [inv_mul_eq_div, le_div_iff₀ hm, mul_comm]
      exact sqrt_min_mul_norm_toSobolev_le hc₁ hlow u)
variable (G P) in
/-- Continuous linear map equipping `SobolevH1 G` with the potential weight `P`. -/
def sobolevToWeightedCLM : SobolevH1 G →L[ℝ] WeightedSobolevH1 G P :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := WeightedSobolevH1.mk, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (by
      obtain ⟨c₂, _, hhigh⟩ := IsBoundedPositivePotential.exists_upper (P := P)
      exact ⟨Real.sqrt (max 1 c₂), fun u ↦ norm_le_sqrt_max_mul_norm_toSobolev hhigh ⟨u⟩⟩)
variable (G P) in
/-- Topological linear isomorphism `WeightedSobolevH1 G P ≃L[ℝ] SobolevH1 G`. -/
def weightedToSobolevEquiv : WeightedSobolevH1 G P ≃L[ℝ] SobolevH1 G :=
  ContinuousLinearEquiv.equivOfInverse (weightedToSobolevCLM G P) (sobolevToWeightedCLM G P)
    (fun _ ↦ rfl) (fun _ ↦ rfl)
lemma weightedToSobolevEquiv_def : weightedToSobolevEquiv G P =
    ContinuousLinearEquiv.equivOfInverse (weightedToSobolevCLM G P) (sobolevToWeightedCLM G P)
      (fun _ ↦ rfl) (fun _ ↦ rfl) := rfl
@[simp, grind =] theorem weightedToSobolevEquiv_apply (u : WeightedSobolevH1 G P) :
    weightedToSobolevEquiv G P u = u.toSobolev := rfl
@[simp, grind =] theorem weightedToSobolevEquiv_symm_apply (u : SobolevH1 G) :
    (weightedToSobolevEquiv G P).symm u = ⟨u⟩ := rfl

/-- Two-sided norm equivalence between `WeightedSobolevH1 G P` and `SobolevH1 G`. -/
theorem exists_norm_equiv_weightedToSobolevEquiv :
    ∃ C > (0 : ℝ), ∀ u : WeightedSobolevH1 G P,
      C⁻¹ * ‖weightedToSobolevEquiv G P u‖ ≤ ‖u‖ ∧ ‖u‖ ≤ C * ‖weightedToSobolevEquiv G P u‖ := by
  obtain ⟨c₁, hc₁, hlow⟩ := IsBoundedPositivePotential.exists_lower (P := P)
  obtain ⟨c₂, _, hhigh⟩ := IsBoundedPositivePotential.exists_upper (P := P)
  have hm₁ : 0 < Real.sqrt (min 1 c₁) := Real.sqrt_pos.mpr (lt_min zero_lt_one hc₁)
  let C : ℝ := max (Real.sqrt (min 1 c₁))⁻¹ (Real.sqrt (max 1 c₂))
  have hC_pos : 0 < C := lt_of_lt_of_le (inv_pos.mpr hm₁) (le_max_left _ _)
  refine ⟨C, hC_pos, fun u ↦ ⟨(mul_le_mul_of_nonneg_right
    ((inv_le_comm₀ hC_pos hm₁).mpr (le_max_left _ _)) (norm_nonneg _)).trans
    (sqrt_min_mul_norm_toSobolev_le hc₁ hlow u), (norm_le_sqrt_max_mul_norm_toSobolev hhigh u).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩⟩
/-- Completeness of `WeightedSobolevH1 G P` as a real Hilbert space. -/
instance instCompleteSpaceWeightedSobolevH1 : CompleteSpace (WeightedSobolevH1 G P) :=
  (UniformEquiv.mk (weightedToSobolevEquiv G P).toEquiv
    (weightedToSobolevEquiv G P).toContinuousLinearMap.uniformContinuous
    (weightedToSobolevEquiv G P).symm.toContinuousLinearMap.uniformContinuous).completeSpace_iff.mpr
    inferInstance
/-- Finitely supported functions are dense in `WeightedSobolevH1 G P`. -/
theorem denseRange_weightedOfFinsupp : DenseRange (weightedOfFinsupp G P) := by
  have heq : ⇑(weightedOfFinsupp G P) = ⇑(weightedToSobolevEquiv G P).symm ∘ ⇑(ofFinsupp G) := rfl
  rw [heq]
  exact (weightedToSobolevEquiv G P).symm.surjective.denseRange.comp denseRange_ofFinsupp
    (weightedToSobolevEquiv G P).symm.continuous
/-- Equivalence of weak $H^1(G)$-solutions and pointwise solutions. -/
theorem isWeakSolution_iff_isPointwiseSolution {f : V → ℝ → ℝ} [IsNehariNonlinearity f]
    {u : SobolevH1 G} : IsWeakSolution G P f u ↔ IsPointwiseSolution G P f u := by
  refine ⟨IsWeakSolution.isPointwiseSolution, fun hp ↦ ?_⟩
  have hcc : IsWeakCcSolution G P f u := isWeakCcSolution_iff_isPointwiseSolution.mpr hp
  let L₁ : SobolevH1 G →L[ℝ] ℝ := (innerSL ℝ (⟨u⟩ : WeightedSobolevH1 G P)).comp
    (weightedToSobolevEquiv G P).symm.toContinuousLinearMap
  let L₂ : SobolevH1 G →L[ℝ] ℝ := (l2NemytskiiDeriv f (toLp2CLM G u)).comp (toLp2CLM G)
  have hL_eq : ⇑L₁ = ⇑L₂ := DenseRange.equalizer (f := ofFinsupp G) denseRange_ofFinsupp
    L₁.continuous L₂.continuous (funext fun ψ ↦ by
      have hcoe : (ofFinsupp G ψ : V → ℝ) = (ψ : V → ℝ) := funext (ofFinsupp_apply ψ)
      change ⟪(⟨u⟩ : WeightedSobolevH1 G P), ⟨ofFinsupp G ψ⟩⟫_ℝ =
        ∑' x : V, f x (u x) * ofFinsupp G ψ x
      rw [inner_weightedSobolevH1_eq]
      simpa only [toSobolev_apply, mk_weightedSobolevH1_apply, hcoe] using hcc ψ)
  exact fun φ ↦ congrFun hL_eq φ

variable (G P) in
/-- Continuous linear embedding of `WeightedSobolevH1 G P` into $\ell^2(V)$. -/
def weightedToLp2CLM : WeightedSobolevH1 G P →L[ℝ] lp (fun _ : V ↦ ℝ) 2 :=
  (toLp2CLM G).comp (weightedToSobolevEquiv G P).toContinuousLinearMap
lemma weightedToLp2CLM_def : weightedToLp2CLM G P =
    (toLp2CLM G).comp (weightedToSobolevEquiv G P).toContinuousLinearMap := rfl
lemma coe_weightedToLp2CLM (u : WeightedSobolevH1 G P) :
    (weightedToLp2CLM G P u : V → ℝ) = u := rfl
@[simp, grind =] theorem weightedToLp2CLM_apply (u : WeightedSobolevH1 G P) (x : V) :
    weightedToLp2CLM G P u x = u x := rfl
/-- Explicit lower comparison $\sqrt{c_1} \, \|u\|_{\ell^2} \le \|u\|_P$ when $0 < c_1 \le P$. -/
theorem sqrt_mul_norm_weightedToLp2CLM_le {c₁ : ℝ} (hc₁ : 0 < c₁) (hlow : ∀ x : V, c₁ ≤ P x)
    (u : WeightedSobolevH1 G P) : Real.sqrt c₁ * ‖weightedToLp2CLM G P u‖ ≤ ‖u‖ := by
  rw [← sq_le_sq₀ (by positivity) (norm_nonneg u), mul_pow, Real.sq_sqrt hc₁.le,
    norm_sq_weightedSobolevH1_eq_dirichletEnergy_add]
  have hsq : HasSum (fun x : V ↦ (u x) ^ 2) (‖weightedToLp2CLM G P u‖ ^ 2) := by
    simpa [Real.norm_eq_abs, sq_abs] using
      lp.hasSum_norm (p := 2) (by norm_num) (weightedToLp2CLM G P u)
  have hpot : c₁ * ‖weightedToLp2CLM G P u‖ ^ 2 ≤ ∑' x : V, P x * (u x) ^ 2 := by
    rw [← hsq.tsum_eq, ← tsum_mul_left]
    exact (hsq.summable.mul_left c₁).tsum_le_tsum
      (fun x ↦ mul_le_mul_of_nonneg_right (hlow x) (sq_nonneg _)) (summable_pot_sq u)
  linarith [dirichletEnergy_nonneg G u.toSobolev]
/-- Uniform $\ell^2$ control `∃ C > 0, ∀ u, ‖weightedToLp2CLM G P u‖ ≤ C * ‖u‖`. -/
theorem exists_norm_weightedToLp2CLM_le :
    ∃ C > (0 : ℝ), ∀ u : WeightedSobolevH1 G P, ‖weightedToLp2CLM G P u‖ ≤ C * ‖u‖ := by
  obtain ⟨c₁, hc₁, hlow⟩ := IsBoundedPositivePotential.exists_lower (P := P)
  have hs : 0 < Real.sqrt c₁ := Real.sqrt_pos.mpr hc₁
  refine ⟨(Real.sqrt c₁)⁻¹, inv_pos.mpr hs, fun u ↦ ?_⟩
  rw [inv_mul_eq_div, le_div_iff₀ hs, mul_comm]; exact sqrt_mul_norm_weightedToLp2CLM_le hc₁ hlow u

variable (G P) in
/-- Continuous point-evaluation functional `u ↦ u x` on `WeightedSobolevH1 G P`. -/
def weightedEvalCLM (x : V) : WeightedSobolevH1 G P →L[ℝ] ℝ :=
  (sobolevEvalCLM G x).comp (weightedToSobolevEquiv G P).toContinuousLinearMap
lemma weightedEvalCLM_def (x : V) : weightedEvalCLM G P x =
    (sobolevEvalCLM G x).comp (weightedToSobolevEquiv G P).toContinuousLinearMap := rfl
@[simp, grind =] theorem weightedEvalCLM_apply (x : V) (u : WeightedSobolevH1 G P) :
    weightedEvalCLM G P x u = u x := rfl
/-- Pointwise bound $|u(x)| \le \|u\|_{\ell^2}$ for `u : WeightedSobolevH1 G P`. -/
theorem abs_apply_le_weightedToLp2CLM (u : WeightedSobolevH1 G P) (x : V) :
    |u x| ≤ ‖weightedToLp2CLM G P u‖ := abs_apply_le_toLp2CLM u.toSobolev x
variable (G P) in
/-- Topological linear isomorphism `WeightedSobolevH1 G P ≃L[ℝ] lp (fun _ : V ↦ ℝ) 2` under
bounded degree `d`. -/
def weightedToLp2Equiv {d : ℕ} (hd : G.HasBoundedDegree d) :
    WeightedSobolevH1 G P ≃L[ℝ] lp (fun _ : V ↦ ℝ) 2 :=
  (weightedToSobolevEquiv G P).trans (sobolevEquivLp2 G hd)
lemma weightedToLp2Equiv_def {d : ℕ} (hd : G.HasBoundedDegree d) :
    weightedToLp2Equiv G P hd = (weightedToSobolevEquiv G P).trans (sobolevEquivLp2 G hd) := rfl
@[simp, grind =] theorem weightedToLp2Equiv_apply {d : ℕ} (hd : G.HasBoundedDegree d)
    (u : WeightedSobolevH1 G P) (x : V) : weightedToLp2Equiv G P hd u x = u x := rfl
@[simp, grind =] theorem weightedToLp2Equiv_symm_apply {d : ℕ} (hd : G.HasBoundedDegree d)
    (v : lp (fun _ : V ↦ ℝ) 2) (x : V) : (weightedToLp2Equiv G P hd).symm v x = v x := rfl
/-- Upper norm bound $\|u\|_P \le \sqrt{2 d + c_2} \, \|u\|_{\ell^2}$ under bounded degree `d`. -/
theorem norm_le_sqrt_add_mul_weightedToLp2Equiv {d : ℕ} (hd : G.HasBoundedDegree d) {c₂ : ℝ}
    (hc₂ : 0 < c₂) (hhigh : ∀ x : V, P x ≤ c₂) (u : WeightedSobolevH1 G P) :
    ‖u‖ ≤ Real.sqrt (2 * (d : ℝ) + c₂) * ‖weightedToLp2Equiv G P hd u‖ := by
  have heq_lp : weightedToLp2Equiv G P hd u = toLp2CLM G u.toSobolev := by ext; rfl
  rw [heq_lp, ← sq_le_sq₀ (norm_nonneg u) (by positivity), mul_pow, Real.sq_sqrt (by positivity),
    norm_sq_weightedSobolevH1_eq_dirichletEnergy_add]
  have hsq : HasSum (fun x : V ↦ (u x) ^ 2) (‖toLp2CLM G u.toSobolev‖ ^ 2) := by
    simpa [Real.norm_eq_abs, sq_abs] using
      lp.hasSum_norm (p := 2) (by norm_num) (toLp2CLM G u.toSobolev)
  have hpot : (∑' x : V, P x * (u x) ^ 2) ≤ c₂ * ‖toLp2CLM G u.toSobolev‖ ^ 2 := by
    rw [← hsq.tsum_eq, ← tsum_mul_left]
    exact (summable_pot_sq u).tsum_le_tsum
      (fun x ↦ mul_le_mul_of_nonneg_right (hhigh x) (sq_nonneg _)) (hsq.summable.mul_left c₂)
  linarith [dirichletEnergy_le_of_hasBoundedDegree G hd u.toSobolev]
/-- Two-sided norm equivalence between `WeightedSobolevH1 G P` and $\ell^2(V)$. -/
theorem exists_norm_equiv_weightedToLp2Equiv {d : ℕ} (hd : G.HasBoundedDegree d) :
    ∃ C > (0 : ℝ), ∀ u : WeightedSobolevH1 G P,
      C⁻¹ * ‖weightedToLp2Equiv G P hd u‖ ≤ ‖u‖ ∧ ‖u‖ ≤ C * ‖weightedToLp2Equiv G P hd u‖ := by
  obtain ⟨c₁, hc₁, hlow⟩ := IsBoundedPositivePotential.exists_lower (P := P)
  obtain ⟨c₂, hc₂, hhigh⟩ := IsBoundedPositivePotential.exists_upper (P := P)
  have hs₁ : 0 < Real.sqrt c₁ := Real.sqrt_pos.mpr hc₁
  let C : ℝ := max (Real.sqrt c₁)⁻¹ (Real.sqrt (2 * (d : ℝ) + c₂))
  have hC_pos : 0 < C := lt_of_lt_of_le (inv_pos.mpr hs₁) (le_max_left _ _)
  refine ⟨C, hC_pos, fun u ↦ ⟨?_, (norm_le_sqrt_add_mul_weightedToLp2Equiv hd hc₂ hhigh u).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩⟩
  have heq : weightedToLp2Equiv G P hd u = weightedToLp2CLM G P u := by ext; rfl
  rw [heq]
  exact (mul_le_mul_of_nonneg_right ((inv_le_comm₀ hC_pos hs₁).mpr (le_max_left _ _))
    (norm_nonneg _)).trans (sqrt_mul_norm_weightedToLp2CLM_le hc₁ hlow u)

end WeightedSobolevHilbert

/-! ### 3. Variational Schrödinger Functional and Szulkin--Weth Nehari Bridge -/

section SchrodingerFunctional

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (P : V → ℝ)
  [IsBoundedPositivePotential P] (f : V → ℝ → ℝ)

/-- Nemytskii potential $I(u) = \sum_{x \in V} F(x, u(x))$ on `WeightedSobolevH1 G P`. -/
def schrodingerNemytskii (u : WeightedSobolevH1 G P) : ℝ :=
  l2Nemytskii f (weightedToLp2CLM G P u)
lemma schrodingerNemytskii_def (u : WeightedSobolevH1 G P) :
    schrodingerNemytskii G P f u = l2Nemytskii f (weightedToLp2CLM G P u) := rfl

/-- Infinite-series representation $I(u) = \sum_{x \in V} F(x, u(x))$ of `schrodingerNemytskii`. -/
theorem schrodingerNemytskii_eq_tsum (u : WeightedSobolevH1 G P) :
    schrodingerNemytskii G P f u = ∑' x : V, primitiveF f x (u x) := by
  rw [schrodingerNemytskii_def, l2Nemytskii_def]; rfl
@[simp, grind =] theorem schrodingerNemytskii_zero : schrodingerNemytskii G P f 0 = 0 := by
  rw [schrodingerNemytskii_def, map_zero, l2Nemytskii_zero]

/-- Variational Schrödinger functional $\Phi(u) = \frac{1}{2} \|u\|_P^2 - I(u)$. -/
def schrodingerFunctional : WeightedSobolevH1 G P → ℝ :=
  actionFunctional (schrodingerNemytskii G P f)
lemma schrodingerFunctional_def :
    schrodingerFunctional G P f = actionFunctional (schrodingerNemytskii G P f) := rfl
@[simp, grind =] theorem schrodingerFunctional_apply (u : WeightedSobolevH1 G P) :
    schrodingerFunctional G P f u = (1 / 2 : ℝ) * ‖u‖ ^ 2 - schrodingerNemytskii G P f u := rfl
lemma schrodingerFunctional_zero : schrodingerFunctional G P f 0 = 0 := by simp
/-- Identification of `schrodingerFunctional G P f u` with `schrodingerEnergy G P f u.toSobolev`. -/
theorem schrodingerFunctional_eq_schrodingerEnergy (u : WeightedSobolevH1 G P) :
    schrodingerFunctional G P f u = schrodingerEnergy G P f u.toSobolev := by
  rw [schrodingerFunctional_apply, norm_sq_weightedSobolevH1_eq, schrodingerNemytskii_eq_tsum,
    schrodingerEnergy_def]; rfl

variable [IsNehariNonlinearity f]
/-- Fréchet differentiability of `schrodingerNemytskii G P f` on `WeightedSobolevH1 G P`. -/
theorem hasFDerivAt_schrodingerNemytskii (u : WeightedSobolevH1 G P) :
    HasFDerivAt (schrodingerNemytskii G P f)
      ((l2NemytskiiDeriv f (weightedToLp2CLM G P u)).comp (weightedToLp2CLM G P)) u :=
  (hasFDerivAt_l2Nemytskii f (weightedToLp2CLM G P u)).comp u
    ((weightedToLp2CLM G P).hasFDerivAt (x := u))
/-- Continuous Fréchet differentiability ($C^1$) of `schrodingerNemytskii G P f`. -/
theorem contDiff_schrodingerNemytskii : ContDiff ℝ 1 (schrodingerNemytskii G P f) :=
  (contDiff_l2Nemytskii f).comp (weightedToLp2CLM G P).contDiff
@[simp, grind =] theorem fderiv_schrodingerNemytskii_apply (u v : WeightedSobolevH1 G P) :
    fderiv ℝ (schrodingerNemytskii G P f) u v = ∑' x : V, f x (u x) * v x := by
  rw [(hasFDerivAt_schrodingerNemytskii G P f u).fderiv, ContinuousLinearMap.comp_apply,
    l2NemytskiiDeriv_apply]; rfl
/-- Fréchet differentiability of `schrodingerFunctional G P f` at `u : WeightedSobolevH1 G P`. -/
theorem hasFDerivAt_schrodingerFunctional (u : WeightedSobolevH1 G P) :
    HasFDerivAt (schrodingerFunctional G P f)
      (innerSL ℝ u -
        (l2NemytskiiDeriv f (weightedToLp2CLM G P u)).comp (weightedToLp2CLM G P)) u := by
  have hquad : HasFDerivAt (fun x : WeightedSobolevH1 G P ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
      (innerSL ℝ u) u := by
    convert (hasStrictFDerivAt_norm_sq u).hasFDerivAt.const_mul (1 / 2 : ℝ) using 1; ext v; simp
  exact hquad.sub (hasFDerivAt_schrodingerNemytskii G P f u)
/-- Pointwise evaluation $\Phi'(u) v = \langle u, v \rangle_P - \sum_x f(x, u(x)) v(x)$. -/
@[simp, grind =] theorem fderiv_schrodingerFunctional_apply (u v : WeightedSobolevH1 G P) :
    fderiv ℝ (schrodingerFunctional G P f) u v = ⟪u, v⟫_ℝ - ∑' x : V, f x (u x) * v x := by
  rw [(hasFDerivAt_schrodingerFunctional G P f u).fderiv]; simp [l2NemytskiiDeriv_apply]
variable {G P f} in
/-- Critical points of `schrodingerFunctional G P f` are precisely weak $H^1(G)$-solutions. -/
theorem fderiv_schrodingerFunctional_eq_zero_iff_isWeakSolution {u : WeightedSobolevH1 G P} :
    fderiv ℝ (schrodingerFunctional G P f) u = 0 ↔ IsWeakSolution G P f u.toSobolev := by
  rw [ContinuousLinearMap.ext_iff, isWeakSolution_iff]
  refine ⟨fun h φ ↦ ?_, fun h v ↦ ?_⟩
  · have hφ := h ⟨φ⟩
    rw [zero_apply, fderiv_schrodingerFunctional_apply, sub_eq_zero,
      inner_weightedSobolevH1_eq] at hφ; exact hφ
  · rw [zero_apply, fderiv_schrodingerFunctional_apply, sub_eq_zero,
      inner_weightedSobolevH1_eq]; exact h v.toSobolev
variable {G P f} in
/-- Critical points of `schrodingerFunctional G P f` are precisely pointwise solutions. -/
theorem fderiv_schrodingerFunctional_eq_zero_iff_isPointwiseSolution {u : WeightedSobolevH1 G P} :
    fderiv ℝ (schrodingerFunctional G P f) u = 0 ↔ IsPointwiseSolution G P f u := by
  rw [fderiv_schrodingerFunctional_eq_zero_iff_isWeakSolution,
    isWeakSolution_iff_isPointwiseSolution]; rfl
/-- Small-norm derivative decay `fderiv ℝ (schrodingerNemytskii G P f) =o[𝓝 0] id`. -/
theorem fderiv_schrodingerNemytskii_isLittleO :
    (fderiv ℝ (schrodingerNemytskii G P f)) =o[𝓝 (0 : WeightedSobolevH1 G P)] id := by
  let L := weightedToLp2CLM G P
  have h0L : Tendsto L (𝓝 (0 : WeightedSobolevH1 G P)) (𝓝 0) := by
    simpa only [map_zero] using L.continuous.tendsto (0 : WeightedSobolevH1 G P)
  have hcomp : (fun u : WeightedSobolevH1 G P ↦ l2NemytskiiDeriv f (L u)) =o[𝓝 0] id :=
    ((l2NemytskiiDeriv_isLittleO f).comp_tendsto h0L).trans_isBigO (L.isBigO_id (𝓝 0))
  rw [isLittleO_iff]; intro ε hε
  filter_upwards [hcomp.bound (div_pos hε (by positivity : 0 < ‖L‖ + 1))] with u hu
  rw [id_eq] at hu; rw [(hasFDerivAt_schrodingerNemytskii G P f u).fderiv, id_eq]
  calc ‖(l2NemytskiiDeriv f (L u)).comp L‖
      ≤ ‖l2NemytskiiDeriv f (L u)‖ * ‖L‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (ε / (‖L‖ + 1) * ‖u‖) * (‖L‖ + 1) :=
        mul_le_mul hu (by linarith) (norm_nonneg L) (by positivity)
    _ = ε * ‖u‖ := by field_simp
/-- Strict radial monotonicity of `s ↦ fderiv ℝ (schrodingerNemytskii G P f) (s • u) u / s`. -/
theorem strictMonoOn_schrodingerNemytskii_ray {u : WeightedSobolevH1 G P} (hu : u ≠ 0) :
    StrictMonoOn (fun s : ℝ ↦ fderiv ℝ (schrodingerNemytskii G P f) (s • u) u / s) (Ioi 0) := by
  have hu_lp : weightedToLp2CLM G P u ≠ 0 := fun h0 ↦ hu <| WeightedSobolevH1.ext fun x ↦ by
    simpa using congrArg (fun w : lp (fun _ : V ↦ ℝ) 2 ↦ w x) h0
  refine (strictMonoOn_l2Nemytskii_ray f hu_lp).congr fun s _ ↦ ?_
  dsimp only; rw [fderiv_schrodingerNemytskii_apply, l2NemytskiiDeriv_apply]; rfl

variable {G P f} in
/-- Uniform vertex lower bound on any nonempty weakly compact subset `W` of
`WeightedSobolevH1 G P \ {0}`. -/
theorem exists_pos_lt_abs_of_isCompact_toWeakSpace {W : Set (WeightedSobolevH1 G P)}
    (h0W : (0 : WeightedSobolevH1 G P) ∉ W) (hW_ne : W.Nonempty)
    (hW_comp : IsCompact (toWeakSpace ℝ (WeightedSobolevH1 G P) '' W)) :
    ∃ η > (0 : ℝ), ∀ u ∈ W, ∃ x : V, η < |u x| := by
  let H := WeightedSobolevH1 G P
  let ι := V × {r : ℝ // 0 < r}
  let U : ι → Set (WeakSpace ℝ H) := fun p ↦
    {z | p.2.1 < |(topDualPairing ℝ H).flip z (weightedEvalCLM G P p.1)|}
  have hU_open (p : ι) : IsOpen (U p) := isOpen_lt continuous_const
    ((WeakBilin.eval_continuous (topDualPairing ℝ H).flip (weightedEvalCLM G P p.1)).abs)
  have hcov : toWeakSpace ℝ H '' W ⊆ ⋃ p : ι, U p := by
    rintro _ ⟨u, huW, rfl⟩
    have hu0 : u ≠ 0 := fun h0 ↦ h0W (h0 ▸ huW)
    obtain ⟨x, hx⟩ : ∃ x : V, u x ≠ 0 := by by_contra! hall; exact hu0 (WeightedSobolevH1.ext hall)
    refine mem_iUnion.mpr ⟨(x, ⟨|u x| / 2, half_pos (abs_pos.mpr hx)⟩), ?_⟩
    change |u x| / 2 < |u x|; linarith [abs_pos.mpr hx]
  obtain ⟨t, ht⟩ := hW_comp.elim_finite_subcover U hU_open hcov
  obtain ⟨u₁, hu₁⟩ := hW_ne
  obtain ⟨p₁, hp₁⟩ : t.Nonempty :=
    let ⟨p, hp⟩ := mem_iUnion₂.mp (ht (mem_image_of_mem _ hu₁)); ⟨p, hp.1⟩
  refine ⟨t.inf' ⟨p₁, hp₁⟩ fun p ↦ p.2.1,
    (Finset.lt_inf'_iff ⟨p₁, hp₁⟩).mpr fun p _ ↦ p.2.2, fun u huW ↦ ?_⟩
  obtain ⟨p, hp_mem, hpU⟩ := mem_iUnion₂.mp (ht (mem_image_of_mem _ huW))
  exact ⟨p.1, (Finset.inf'_le (fun q : ι ↦ q.2.1) hp_mem).trans_lt hpU⟩

/-- Uniform superquadratic growth `schrodingerNemytskii G P f (s • u) / s ^ 2 → ∞` as `s → ∞` on
weakly compact subsets of `WeightedSobolevH1 G P \ {0}`. -/
theorem superquadratic_weakCompact_schrodingerNemytskii (W : Set (WeightedSobolevH1 G P))
    (h0W : (0 : WeightedSobolevH1 G P) ∉ W)
    (hW_comp : IsCompact (toWeakSpace ℝ (WeightedSobolevH1 G P) '' W)) (M : ℝ) :
    ∃ K > 0, ∀ s > K, ∀ u ∈ W, M < schrodingerNemytskii G P f (s • u) / s ^ 2 := by
  by_cases hW_ne : W.Nonempty
  · obtain ⟨η, hη_pos, hη⟩ := exists_pos_lt_abs_of_isCompact_toWeakSpace h0W hW_ne hW_comp
    let M' : ℝ := (max M 0 + 1) / η ^ 2
    obtain ⟨R, _, hsup⟩ := IsNehariNonlinearity.superquadratic (f := f) M'
    let K : ℝ := max 1 (R / η)
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨K, hK_pos, fun s hs u huW ↦ ?_⟩
    have hs_pos : 0 < s := hK_pos.trans hs
    obtain ⟨x, hx⟩ := hη u huW
    have hR_le : R ≤ |s * u x| := by
      have hsη : R < s * η := (div_lt_iff₀ hη_pos).mp ((le_max_right 1 (R / η)).trans_lt hs)
      rw [abs_mul, abs_of_pos hs_pos]
      exact hsη.le.trans (mul_le_mul_of_nonneg_left hx.le hs_pos.le)
    have hux_sq : η ^ 2 < (u x) ^ 2 := by
      simpa only [sq_abs] using pow_lt_pow_left₀ hx hη_pos.le two_ne_zero
    have h1 : max M 0 + 1 < primitiveF f x (s * u x) / s ^ 2 := calc
      max M 0 + 1 = M' * η ^ 2 := by dsimp [M']; field_simp [hη_pos.ne']
      _ < M' * (u x) ^ 2 := mul_lt_mul_of_pos_left hux_sq (by dsimp [M']; positivity)
      _ ≤ (primitiveF f x (s * u x) / (s * u x) ^ 2) * (u x) ^ 2 :=
          mul_le_mul_of_nonneg_right (hsup x (s * u x) hR_le) (sq_nonneg _)
      _ = primitiveF f x (s * u x) / s ^ 2 := by
          field_simp [(abs_pos.mp (hη_pos.trans hx)), hs_pos.ne']
    have hle_nem : primitiveF f x (s * u x) ≤ schrodingerNemytskii G P f (s • u) := by
      simpa [schrodingerNemytskii_def, map_smul] using
        primitiveF_le_l2Nemytskii f (s • weightedToLp2CLM G P u) x
    exact (le_max_left M 0).trans_lt ((lt_add_one _).trans
      (h1.trans_le (div_le_div_of_nonneg_right hle_nem (sq_nonneg s))))
  · exact ⟨1, zero_lt_one, fun _ _ u huW ↦ (hW_ne ⟨u, huW⟩).elim⟩

/-- `schrodingerNemytskii G P f` satisfies `IsSzulkinWethFunctional` on `WeightedSobolevH1 G P`. -/
instance instIsSzulkinWethFunctionalSchrodingerNemytskii :
    IsSzulkinWethFunctional (schrodingerNemytskii G P f) where
  contDiff := contDiff_schrodingerNemytskii G P f
  map_zero := schrodingerNemytskii_zero G P f
  fderiv_littleO := fderiv_schrodingerNemytskii_isLittleO G P f
  strictMonoOn_ray _ hu := strictMonoOn_schrodingerNemytskii_ray G P f hu
  superquadratic_weakCompact := superquadratic_weakCompact_schrodingerNemytskii G P f

variable {G P f}

/-- Norm-squared characterization of `TauCeti.nehariManifold (schrodingerFunctional G P f)`. -/
theorem mem_nehariManifold_schrodingerFunctional_iff_norm_sq {u : WeightedSobolevH1 G P} :
    u ∈ TauCeti.nehariManifold (schrodingerFunctional G P f) ↔
      u ≠ 0 ∧ ‖u‖ ^ 2 = ∑' x : V, f x (u x) * u x := by
  rw [TauCeti.mem_nehariManifold_iff, fderiv_schrodingerFunctional_apply G P f u u, sub_eq_zero,
    real_inner_self_eq_norm_sq]
/-- Membership in `TauCeti.nehariManifold (schrodingerFunctional G P f)` coincides with membership
of `u.toSobolev` in `schrodingerNehariSet G P f`. -/
theorem mem_nehariManifold_schrodingerFunctional_iff {u : WeightedSobolevH1 G P} :
    u ∈ TauCeti.nehariManifold (schrodingerFunctional G P f) ↔
      u.toSobolev ∈ schrodingerNehariSet G P f := by
  rw [mem_nehariManifold_schrodingerFunctional_iff_norm_sq, mem_schrodingerNehariSet_iff,
    ne_eq, ne_eq, toSobolev_eq_zero_iff (u := u), norm_sq_weightedSobolevH1_eq]; rfl
/-- Identity `TauCeti.nehariInfimum (schrodingerFunctional G P f) =
sInf (schrodingerEnergy G P f '' schrodingerNehariSet G P f)`. -/
theorem nehariInfimum_schrodingerFunctional_eq_sInf :
    TauCeti.nehariInfimum (schrodingerFunctional G P f) =
      sInf (schrodingerEnergy G P f '' schrodingerNehariSet G P f) := by
  rw [TauCeti.nehariInfimum_def]; congr 1; ext y; simp only [mem_image]
  exact ⟨fun ⟨u, hu, hy⟩ ↦ ⟨u.toSobolev, mem_nehariManifold_schrodingerFunctional_iff.mp hu,
      by rwa [← schrodingerFunctional_eq_schrodingerEnergy]⟩,
    fun ⟨v, hv, hy⟩ ↦ ⟨⟨v⟩, mem_nehariManifold_schrodingerFunctional_iff.mpr hv,
      by rwa [schrodingerFunctional_eq_schrodingerEnergy]⟩⟩
/-- Exact Nehari density identity $\sum_x e(x, u(x)) = \Phi(u) - \frac{1}{2} \Phi'(u) u$. -/
theorem tsum_nehariDensity_eq_schrodingerFunctional_sub (u : WeightedSobolevH1 G P) :
    (∑' x : V, nehariDensity f x (u x)) =
      schrodingerFunctional G P f u -
        (1 / 2 : ℝ) * fderiv ℝ (schrodingerFunctional G P f) u u := by
  have hd := tsum_nehariDensity_eq f (weightedToLp2CLM G P u)
  rw [l2NemytskiiDeriv_apply] at hd; simp only [weightedToLp2CLM_apply] at hd
  rw [hd, schrodingerFunctional_apply, schrodingerNemytskii_def,
    fderiv_schrodingerFunctional_apply G P f u u, real_inner_self_eq_norm_sq]; ring
/-- On `TauCeti.nehariManifold`, `schrodingerFunctional G P f u = ∑' x, nehariDensity f x (u x)`. -/
theorem schrodingerFunctional_eq_tsum_nehariDensity_of_mem_nehariManifold
    {u : WeightedSobolevH1 G P}
    (hu : u ∈ TauCeti.nehariManifold (schrodingerFunctional G P f)) :
    schrodingerFunctional G P f u = ∑' x : V, nehariDensity f x (u x) := by
  have h0 : fderiv ℝ (schrodingerFunctional G P f) u u = 0 :=
    (TauCeti.mem_nehariManifold_iff.mp hu).2
  rw [tsum_nehariDensity_eq_schrodingerFunctional_sub, h0, mul_zero, sub_zero]
/-- Any point on `TauCeti.nehariManifold` with energy `≤ nehariInfimum` is a critical point. -/
theorem fderiv_schrodingerFunctional_eq_zero_of_le_nehariInfimum {u : WeightedSobolevH1 G P}
    (hu : u ∈ TauCeti.nehariManifold (schrodingerFunctional G P f))
    (hle : schrodingerFunctional G P f u ≤ TauCeti.nehariInfimum (schrodingerFunctional G P f)) :
    fderiv ℝ (schrodingerFunctional G P f) u = 0 ∧
      schrodingerFunctional G P f u = TauCeti.nehariInfimum (schrodingerFunctional G P f) := by
  have hu_ne : u ≠ 0 := (TauCeti.mem_nehariManifold_iff.mp hu).1
  have hb := bddBelow_image_nehariManifold_actionFunctional (I := schrodingerNemytskii G P f)
  have heq := le_antisymm hle (TauCeti.nehariInfimum_le hb hu)
  have hloc : IsLocalMin (reducedFunctionalHat (schrodingerNemytskii G P f)) u := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hu_ne] with w hw
    rw [mem_compl_singleton_iff] at hw
    rw [reducedFunctionalHat_def, radialNehariProj_eq_self hu, reducedFunctionalHat_def]
    exact hle.trans (TauCeti.nehariInfimum_le hb (radialNehariProj_mem_nehariManifold hw))
  have hdf := hloc.fderiv_eq_zero
  rw [(hasFDerivAt_reducedFunctionalHat (I := schrodingerNemytskii G P f) hu_ne).fderiv,
    norm_radialNehariProj_div_norm hu_ne, nehariScale_eq_one_of_mem_nehariManifold hu,
    radialNehariProj_eq_self hu, one_smul] at hdf
  exact ⟨hdf, heq⟩
/-- Critical points on `nehariManifold` with energy `≤ nehariInfimum` yield ground states. -/
theorem isGroundStateSolution_of_nehari_minimizer {u : WeightedSobolevH1 G P}
    (hu : u ∈ TauCeti.nehariManifold (schrodingerFunctional G P f))
    (hcrit : fderiv ℝ (schrodingerFunctional G P f) u = 0)
    (hle : schrodingerFunctional G P f u ≤ TauCeti.nehariInfimum (schrodingerFunctional G P f)) :
    IsGroundStateSolution G P f u.toSobolev := by
  obtain ⟨α, hα_pos, hα⟩ :=
    exists_nehariManifold_energy_lower_bound (I := schrodingerNemytskii G P f)
  refine ⟨fun h0 ↦ (TauCeti.mem_nehariManifold_iff.mp hu).1 (toSobolev_eq_zero_iff.mp h0),
    fderiv_schrodingerFunctional_eq_zero_iff_isWeakSolution.mp hcrit,
    schrodingerFunctional_eq_schrodingerEnergy G P f u ▸ hα_pos.trans_le (hα u hu), fun v hv ↦ ?_⟩
  rw [← schrodingerFunctional_eq_schrodingerEnergy G P f u,
    ← schrodingerFunctional_eq_schrodingerEnergy G P f ⟨v⟩]
  exact hle.trans (TauCeti.nehariInfimum_le
    (bddBelow_image_nehariManifold_actionFunctional (I := schrodingerNemytskii G P f))
    (mem_nehariManifold_schrodingerFunctional_iff.mpr hv))
/-- Equivalence between `IsGroundStateSolution` and minimizing on `TauCeti.nehariManifold`. -/
theorem isGroundStateSolution_toSobolev_iff {u : WeightedSobolevH1 G P} :
    IsGroundStateSolution G P f u.toSobolev ↔
      u ∈ TauCeti.nehariManifold (schrodingerFunctional G P f) ∧
        schrodingerFunctional G P f u = TauCeti.nehariInfimum (schrodingerFunctional G P f) := by
  refine ⟨fun hg ↦ ?_, fun ⟨hu, heq⟩ ↦ isGroundStateSolution_of_nehari_minimizer hu
    (fderiv_schrodingerFunctional_eq_zero_of_le_nehariInfimum hu heq.le).1 heq.le⟩
  have hu : u ∈ TauCeti.nehariManifold (schrodingerFunctional G P f) :=
    mem_nehariManifold_schrodingerFunctional_iff.mpr hg.mem_schrodingerNehariSet
  refine ⟨hu, le_antisymm (TauCeti.le_nehariInfimum ⟨u, hu⟩ fun v hv ↦ ?_)
    (TauCeti.nehariInfimum_le
      (bddBelow_image_nehariManifold_actionFunctional (I := schrodingerNemytskii G P f)) hu)⟩
  rw [schrodingerFunctional_eq_schrodingerEnergy G P f u,
    schrodingerFunctional_eq_schrodingerEnergy G P f v]
  exact hg.2.2.2 v.toSobolev (mem_nehariManifold_schrodingerFunctional_iff.mp hv)
/-- When `nehariInfimum` is attained, ground states are least-energy nonzero weak solutions. -/
theorem isGroundStateSolution_iff_of_exists_nehari_minimizer
    (hmin : ∃ u₀ ∈ TauCeti.nehariManifold (schrodingerFunctional G P f),
      schrodingerFunctional G P f u₀ ≤ TauCeti.nehariInfimum (schrodingerFunctional G P f))
    {u : SobolevH1 G} :
    IsGroundStateSolution G P f u ↔
      u ≠ 0 ∧ IsWeakSolution G P f u ∧
        ∀ v : SobolevH1 G, v ≠ 0 → IsWeakSolution G P f v →
          schrodingerEnergy G P f u ≤ schrodingerEnergy G P f v := by
  refine ⟨fun hg ↦ ⟨hg.ne_zero, hg.isWeakSolution, fun _ hv0 hv ↦ hg.le_of_isWeakSolution hv0 hv⟩,
    fun ⟨hu0, huw, hleast⟩ ↦ ?_⟩
  obtain ⟨u₀, hu₀_mem, hu₀_le⟩ := hmin
  have hu₀_gs := isGroundStateSolution_of_nehari_minimizer hu₀_mem
    (fderiv_schrodingerFunctional_eq_zero_of_le_nehariInfimum hu₀_mem hu₀_le).1 hu₀_le
  have hle_u₀ : schrodingerFunctional G P f ⟨u⟩ ≤ schrodingerFunctional G P f u₀ := by
    rw [schrodingerFunctional_eq_schrodingerEnergy G P f ⟨u⟩,
      schrodingerFunctional_eq_schrodingerEnergy G P f u₀]
    exact hleast u₀.toSobolev hu₀_gs.ne_zero hu₀_gs.isWeakSolution
  exact isGroundStateSolution_of_nehari_minimizer
    (mem_nehariManifold_schrodingerFunctional_iff.mpr (huw.mem_schrodingerNehariSet hu0))
    (fderiv_schrodingerFunctional_eq_zero_iff_isWeakSolution.mpr huw) (hle_u₀.trans hu₀_le)

end SchrodingerFunctional

/-! ### 4. Automorphism Pullbacks, Weak-Limit Criticality, and $\ell^q$-Nonvanishing Helpers -/

section AutomorphismPullback

variable {V : Type*}

/-- Isometric reindexing `u ↦ fun x ↦ u (e.symm x)` on `lp (fun _ : α ↦ ℝ) 2`. -/
def lp2Pullback {α : Type*} (e : α ≃ α) :
    lp (fun _ : α ↦ ℝ) 2 ≃ₗᵢ[ℝ] lp (fun _ : α ↦ ℝ) 2 where
  toFun u := ⟨fun x ↦ u (e.symm x), memℓp_gen
    ((e.symm.summable_iff (f := fun x ↦ ‖u x‖ ^ (2 : ℝ≥0∞).toReal)).mpr
      ((lp.memℓp u).summable (by simp)))⟩
  invFun u := ⟨fun x ↦ u (e x), memℓp_gen
    ((e.summable_iff (f := fun x ↦ ‖u x‖ ^ (2 : ℝ≥0∞).toReal)).mpr
      ((lp.memℓp u).summable (by simp)))⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv u := by ext x; exact congrArg u (e.symm_apply_apply x)
  right_inv u := by ext x; exact congrArg u (e.apply_symm_apply x)
  norm_map' u := by
    have h2 : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by norm_num
    let u' : lp (fun _ : α ↦ ℝ) 2 := ⟨fun x ↦ u (e.symm x), memℓp_gen
      ((e.symm.summable_iff (f := fun x ↦ ‖u x‖ ^ (2 : ℝ≥0∞).toReal)).mpr
        ((lp.memℓp u).summable (by simp)))⟩
    change ‖u'‖ = ‖u‖; rw [← sq_eq_sq₀ (norm_nonneg u') (norm_nonneg u)]
    have hpow (w : lp (fun _ : α ↦ ℝ) 2) : ‖w‖ ^ 2 = ∑' x : α, ‖w x‖ ^ (2 : ℝ≥0∞).toReal := by
      calc ‖w‖ ^ 2 = ‖w‖ ^ (2 : ℝ≥0∞).toReal := by rw [h2, Real.rpow_natCast]
        _ = _ := lp.norm_rpow_eq_tsum (p := 2) (by simp) w
    rw [hpow u', hpow u]; exact e.symm.tsum_eq fun x ↦ ‖u x‖ ^ (2 : ℝ≥0∞).toReal

/-- Dart bijection induced by a graph automorphism `σ : G ≃g G`. -/
def dartIsoEquiv {G : SimpleGraph V} (σ : G ≃g G) : G.Dart ≃ G.Dart where
  toFun d := ⟨(σ d.fst, σ d.snd), σ.map_adj_iff.mpr d.adj⟩
  invFun d := ⟨(σ.symm d.fst, σ.symm d.snd), σ.symm.map_adj_iff.mpr d.adj⟩
  left_inv d :=
    SimpleGraph.Dart.ext _ _ (Prod.ext (σ.symm_apply_apply d.fst) (σ.symm_apply_apply d.snd))
  right_inv d :=
    SimpleGraph.Dart.ext _ _ (Prod.ext (σ.apply_symm_apply d.fst) (σ.apply_symm_apply d.snd))
/-- Isometric pullback on the ambient Hilbert product `ℓ²(V) ×₂ ℓ²(Dart G)` along `σ : G ≃g G`. -/
def ambientIsoPullback (G : SimpleGraph V) (σ : G ≃g G) :
    WithLp 2 (lp (fun _ : V ↦ ℝ) 2 × lp (fun _ : G.Dart ↦ ℝ) 2) ≃ₗᵢ[ℝ]
      WithLp 2 (lp (fun _ : V ↦ ℝ) 2 × lp (fun _ : G.Dart ↦ ℝ) 2) :=
  (lp2Pullback σ.toEquiv).withLpProdCongr 2 (lp2Pullback (dartIsoEquiv σ))
/-- Membership of `ambientIsoPullback G σ u.raw.val` in `sobolevSubmodule G`. -/
theorem ambientIsoPullback_mem_sobolevSubmodule (G : SimpleGraph V) [G.LocallyFinite]
    (σ : G ≃g G) (u : SobolevH1 G) :
    ambientIsoPullback G σ u.raw.val ∈ sobolevSubmodule G := by
  have hclosed : IsClosed
      (sobolevSubmodule G :
        Set (WithLp 2 (lp (fun _ : V ↦ ℝ) 2 × lp (fun _ : G.Dart ↦ ℝ) 2))) := by
    rw [sobolevSubmodule_def]; exact Submodule.isClosed_topologicalClosure _
  change ambientIsoPullback G σ u.raw.val ∈
    (sobolevSubmodule G : Set (WithLp 2 (lp (fun _ : V ↦ ℝ) 2 × lp (fun _ : G.Dart ↦ ℝ) 2)))
  rw [← hclosed.closure_eq, Metric.mem_closure_iff]; intro ε hε
  obtain ⟨_, ⟨φ, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp (denseRange_ofFinsupp (G := G) u) ε hε
  let ψ : V →₀ ℝ := Finsupp.equivMapDomain σ.toEquiv φ
  refine ⟨(ofFinsupp G ψ).raw.val, (ofFinsupp G ψ).raw.property, ?_⟩
  have heq : (ofFinsupp G ψ).raw.val = ambientIsoPullback G σ (ofFinsupp G φ).raw.val := by
    apply (WithLp.equiv 2 _).injective; apply Prod.ext
    · ext x; change ofFinsupp G ψ x = ofFinsupp G φ (σ.symm x)
      rw [ofFinsupp_apply, ofFinsupp_apply, Finsupp.equivMapDomain_apply]; rfl
    · ext d
      change (ofFinsupp G ψ).raw.val.snd d = (ofFinsupp G φ).raw.val.snd ((dartIsoEquiv σ).symm d)
      rw [SobolevH1.dart_snd_eq, SobolevH1.dart_snd_eq]
      change (ofFinsupp G ψ d.snd - ofFinsupp G ψ d.fst) / Real.sqrt 2 =
        (ofFinsupp G φ (σ.symm d.snd) - ofFinsupp G φ (σ.symm d.fst)) / Real.sqrt 2
      simp only [ofFinsupp_apply, ψ, Finsupp.equivMapDomain_apply]; rfl
  rw [heq, (ambientIsoPullback G σ).isometry.dist_eq]; exact hdist

variable (G : SimpleGraph V) [G.LocallyFinite]
/-- Isometric pullback `u ↦ fun x ↦ u (σ.symm x)` on `SobolevH1 G` along `σ : G ≃g G`. -/
def sobolevPullback (σ : G ≃g G) : SobolevH1 G ≃ₗᵢ[ℝ] SobolevH1 G where
  toFun u := ⟨⟨ambientIsoPullback G σ u.raw.val, ambientIsoPullback_mem_sobolevSubmodule G σ u⟩⟩
  invFun u :=
    ⟨⟨ambientIsoPullback G σ.symm u.raw.val, ambientIsoPullback_mem_sobolevSubmodule G σ.symm u⟩⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv u := by ext x; exact congrArg u (σ.symm_apply_apply x)
  right_inv u := by ext x; exact congrArg u (σ.apply_symm_apply x)
  norm_map' u := (ambientIsoPullback G σ).norm_map u.raw.val
@[simp, grind =] theorem sobolevPullback_apply (σ : G ≃g G) (u : SobolevH1 G) (x : V) :
    sobolevPullback G σ u x = u (σ.symm x) := rfl
@[simp, grind =] theorem sobolevPullback_symm (σ : G ≃g G) :
    (sobolevPullback G σ).symm = sobolevPullback G σ.symm := by
  ext u x; change u (σ x) = u (σ.symm.symm x); rfl
/-- Pointwise equivariance of `dirichletForm` under a graph automorphism `σ : G ≃g G`. -/
theorem dirichletForm_comp_symm (σ : G ≃g G) (u v : V → ℝ) (x : V) :
    dirichletForm G (fun y ↦ u (σ.symm y)) (fun y ↦ v (σ.symm y)) x =
      dirichletForm G u v (σ.symm x) := by
  rw [dirichletForm_def, dirichletForm_def]; congr 1
  refine Finset.sum_equiv σ.symm.toEquiv (fun y ↦ ?_) (fun _ _ ↦ rfl)
  rw [G.mem_neighborFinset, G.mem_neighborFinset]; exact σ.symm.map_adj_iff.symm
/-- Pointwise equivariance of `gradNorm` under a graph automorphism `σ : G ≃g G`. -/
theorem gradNorm_comp_symm (σ : G ≃g G) (u : V → ℝ) (x : V) :
    gradNorm G (fun y ↦ u (σ.symm y)) x = gradNorm G u (σ.symm x) := by
  rw [gradNorm_def, gradNorm_def, dirichletForm_comp_symm]
/-- Invariance of `dirichletEnergy` under `sobolevPullback G σ`. -/
@[simp] theorem dirichletEnergy_sobolevPullback (σ : G ≃g G) (u : SobolevH1 G) :
    dirichletEnergy G (sobolevPullback G σ u) = dirichletEnergy G u := by
  rw [dirichletEnergy_def, dirichletEnergy_def]
  have hcoe : (sobolevPullback G σ u : V → ℝ) = fun y ↦ u (σ.symm y) := rfl
  have hpt (x : V) : gradNorm G (sobolevPullback G σ u) x ^ 2 =
      gradNorm G u (σ.symm x) ^ 2 := by rw [hcoe, gradNorm_comp_symm]
  rw [tsum_congr hpt]; exact σ.symm.toEquiv.tsum_eq fun x ↦ gradNorm G u x ^ 2

section WeightedPullback
variable (P : V → ℝ) [IsBoundedPositivePotential P]
/-- Uniform weighted norm bound under arbitrary graph automorphisms `σ : G ≃g G`. -/
theorem exists_norm_sobolevPullback_weighted_le :
    ∃ C > (0 : ℝ), ∀ (σ : G ≃g G) (u : WeightedSobolevH1 G P),
      ‖(⟨sobolevPullback G σ u.toSobolev⟩ : WeightedSobolevH1 G P)‖ ≤ C * ‖u‖ := by
  obtain ⟨K, hK_pos, hK⟩ := exists_norm_equiv_weightedToSobolevEquiv (G := G) (P := P)
  refine ⟨K ^ 2, sq_pos_of_pos hK_pos, fun σ u ↦ ?_⟩
  have h1 := (hK ⟨sobolevPullback G σ u.toSobolev⟩).2
  have h2 := (hK u).1
  simp only [weightedToSobolevEquiv_apply, LinearIsometryEquiv.norm_map] at h1 h2
  have h2' : ‖u.toSobolev‖ ≤ K * ‖u‖ := by rwa [inv_mul_le_iff₀ hK_pos] at h2
  exact h1.trans ((mul_le_mul_of_nonneg_left h2' hK_pos.le).trans_eq (by ring))
/-- Isometric pullback `u ↦ fun x ↦ u (σ.symm x)` on `WeightedSobolevH1 G P` along a graph
automorphism `σ : G ≃g G` preserving `P` (`∀ x, P (σ x) = P x`). -/
def weightedSobolevPullback {σ : G ≃g G} (hP : ∀ x : V, P (σ x) = P x) :
    WeightedSobolevH1 G P ≃ₗᵢ[ℝ] WeightedSobolevH1 G P where
  toFun u := ⟨sobolevPullback G σ u.toSobolev⟩
  invFun u := ⟨sobolevPullback G σ.symm u.toSobolev⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv u := by ext x; exact congrArg u (σ.symm_apply_apply x)
  right_inv u := by ext x; exact congrArg u (σ.apply_symm_apply x)
  norm_map' u := by
    let u' : WeightedSobolevH1 G P := ⟨sobolevPullback G σ u.toSobolev⟩
    change ‖u'‖ = ‖u‖
    rw [← sq_eq_sq₀ (norm_nonneg u') (norm_nonneg u), norm_sq_weightedSobolevH1_eq,
      norm_sq_weightedSobolevH1_eq]
    have hcoe : (sobolevPullback G σ u.toSobolev : V → ℝ) = fun y ↦ u.toSobolev (σ.symm y) := rfl
    have hpt (x : V) : gradNorm G u'.toSobolev x ^ 2 + P x * (u' x) ^ 2 =
        gradNorm G u.toSobolev (σ.symm x) ^ 2 + P (σ.symm x) * (u (σ.symm x)) ^ 2 := by
      have hPsym : P x = P (σ.symm x) := by simpa using hP (σ.symm x)
      change gradNorm G (sobolevPullback G σ u.toSobolev) x ^ 2 + P x * (u (σ.symm x)) ^ 2 = _
      rw [hcoe, gradNorm_comp_symm, ← hPsym]
    rw [tsum_congr hpt]
    exact σ.symm.toEquiv.tsum_eq fun x ↦ gradNorm G u.toSobolev x ^ 2 + P x * (u x) ^ 2
@[simp, grind =] theorem weightedSobolevPullback_apply {σ : G ≃g G}
    (hP : ∀ x : V, P (σ x) = P x) (u : WeightedSobolevH1 G P) (x : V) :
    weightedSobolevPullback G P hP u x = u (σ.symm x) := rfl
@[simp, grind =] theorem weightedSobolevPullback_symm_apply {σ : G ≃g G}
    (hP : ∀ x : V, P (σ x) = P x) (u : WeightedSobolevH1 G P) (x : V) :
    (weightedSobolevPullback G P hP).symm u x = u (σ x) := rfl
@[simp] theorem toSobolev_weightedSobolevPullback {σ : G ≃g G} (hP : ∀ x : V, P (σ x) = P x)
    (u : WeightedSobolevH1 G P) :
    (weightedSobolevPullback G P hP u).toSobolev = sobolevPullback G σ u.toSobolev := rfl

variable {G P}
/-- Invariance of `schrodingerNemytskii G P f` along any `σ : G ≃g G` fixing `f`. -/
theorem schrodingerNemytskii_sobolevPullback {f : V → ℝ → ℝ} {σ : G ≃g G}
    (hf : ∀ (x : V) (t : ℝ), f (σ x) t = f x t) (u : WeightedSobolevH1 G P) :
    schrodingerNemytskii G P f ⟨sobolevPullback G σ u.toSobolev⟩ =
      schrodingerNemytskii G P f u := by
  rw [schrodingerNemytskii_eq_tsum, schrodingerNemytskii_eq_tsum]
  have hfsym (x : V) (t : ℝ) : f (σ.symm x) t = f x t := by simpa using (hf (σ.symm x) t).symm
  have hpt (x : V) : primitiveF f x (u (σ.symm x)) = primitiveF f (σ.symm x) (u (σ.symm x)) :=
    (primitiveF_apply_equiv (σ := σ.symm.toEquiv) hfsym x (u (σ.symm x))).symm
  change (∑' x : V, primitiveF f x (u (σ.symm x))) = _
  rw [tsum_congr hpt]; exact σ.symm.toEquiv.tsum_eq fun x ↦ primitiveF f x (u x)
/-- Invariance of `schrodingerNemytskii` under `weightedSobolevPullback`. -/
theorem schrodingerNemytskii_weightedSobolevPullback {f : V → ℝ → ℝ} {σ : G ≃g G}
    (hP : ∀ x : V, P (σ x) = P x) (hf : ∀ (x : V) (t : ℝ), f (σ x) t = f x t)
    (u : WeightedSobolevH1 G P) :
    schrodingerNemytskii G P f (weightedSobolevPullback G P hP u) =
      schrodingerNemytskii G P f u := schrodingerNemytskii_sobolevPullback hf u
/-- Invariance of `schrodingerFunctional` under `weightedSobolevPullback`. -/
theorem schrodingerFunctional_weightedSobolevPullback {f : V → ℝ → ℝ} {σ : G ≃g G}
    (hP : ∀ x : V, P (σ x) = P x) (hf : ∀ (x : V) (t : ℝ), f (σ x) t = f x t)
    (u : WeightedSobolevH1 G P) :
    schrodingerFunctional G P f (weightedSobolevPullback G P hP u) =
      schrodingerFunctional G P f u := by
  rw [schrodingerFunctional_apply, schrodingerFunctional_apply,
    LinearIsometryEquiv.norm_map, schrodingerNemytskii_weightedSobolevPullback hP hf u]
/-- Equivariance of `fderiv ℝ (schrodingerFunctional G P f)` under `weightedSobolevPullback`. -/
theorem fderiv_schrodingerFunctional_weightedSobolevPullback_apply {f : V → ℝ → ℝ}
    [IsNehariNonlinearity f] {σ : G ≃g G} (hP : ∀ x : V, P (σ x) = P x)
    (hf : ∀ (x : V) (t : ℝ), f (σ x) t = f x t) (u v : WeightedSobolevH1 G P) :
    fderiv ℝ (schrodingerFunctional G P f) (weightedSobolevPullback G P hP u)
        (weightedSobolevPullback G P hP v) =
      fderiv ℝ (schrodingerFunctional G P f) u v := by
  let L := weightedSobolevPullback G P hP
  have hcomp : HasFDerivAt (schrodingerFunctional G P f ∘ L)
      ((fderiv ℝ (schrodingerFunctional G P f) (L u)).comp
        L.toLinearIsometry.toContinuousLinearMap) u :=
    ((hasFDerivAt_schrodingerFunctional G P f (L u)).differentiableAt.hasFDerivAt).comp u
      (L.toLinearIsometry.toContinuousLinearMap.hasFDerivAt (x := u))
  rw [show schrodingerFunctional G P f ∘ L = schrodingerFunctional G P f from
    funext (schrodingerFunctional_weightedSobolevPullback hP hf)] at hcomp
  exact DFunLike.congr_fun hcomp.fderiv.symm v

/-- Dual-norm invariance of `fderiv ℝ (schrodingerFunctional G P f)`. -/
theorem norm_fderiv_schrodingerFunctional_weightedSobolevPullback {f : V → ℝ → ℝ}
    [IsNehariNonlinearity f] {σ : G ≃g G} (hP : ∀ x : V, P (σ x) = P x)
    (hf : ∀ (x : V) (t : ℝ), f (σ x) t = f x t) (u : WeightedSobolevH1 G P) :
    ‖fderiv ℝ (schrodingerFunctional G P f) (weightedSobolevPullback G P hP u)‖ =
      ‖fderiv ℝ (schrodingerFunctional G P f) u‖ := by
  let L := weightedSobolevPullback G P hP
  let D₁ := fderiv ℝ (schrodingerFunctional G P f) (L u)
  let D₂ := fderiv ℝ (schrodingerFunctional G P f) u
  refine le_antisymm (D₁.opNorm_le_bound (norm_nonneg D₂) fun w ↦ ?_)
    (D₂.opNorm_le_bound (norm_nonneg D₁) fun v ↦ ?_)
  · have h := fderiv_schrodingerFunctional_weightedSobolevPullback_apply hP hf u (L.symm w)
    rw [L.apply_symm_apply] at h
    rw [show D₁ w = D₂ (L.symm w) from h]
    exact (D₂.le_opNorm (L.symm w)).trans_eq (by rw [L.symm.norm_map w])
  · rw [show D₂ v = D₁ (L v) from
      (fderiv_schrodingerFunctional_weightedSobolevPullback_apply hP hf u v).symm]
    exact (D₁.le_opNorm (L v)).trans_eq (by rw [L.norm_map v])
/-- Invariance of `TauCeti.nehariManifold` under `weightedSobolevPullback`. -/
theorem weightedSobolevPullback_mem_nehariManifold_iff {f : V → ℝ → ℝ} [IsNehariNonlinearity f]
    {σ : G ≃g G} (hP : ∀ x : V, P (σ x) = P x) (hf : ∀ (x : V) (t : ℝ), f (σ x) t = f x t)
    {u : WeightedSobolevH1 G P} :
    weightedSobolevPullback G P hP u ∈ TauCeti.nehariManifold (schrodingerFunctional G P f) ↔
      u ∈ TauCeti.nehariManifold (schrodingerFunctional G P f) := by
  have heq := fderiv_schrodingerFunctional_weightedSobolevPullback_apply hP hf u u
  rw [TauCeti.mem_nehariManifold_iff, TauCeti.mem_nehariManifold_iff,
    map_ne_zero_iff _ (weightedSobolevPullback G P hP).injective, heq]
end WeightedPullback
end AutomorphismPullback

section WeakLimitAndNonvanishing
variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {P : V → ℝ}
  [IsBoundedPositivePotential P]

/-- Every norm-bounded sequence in `WeightedSobolevH1 G P` has a weakly convergent subsequence. -/
theorem exists_subseq_tendsto_toWeakSpace {u : ℕ → WeightedSobolevH1 G P}
    (hbdd : ∃ M : ℝ, ∀ n : ℕ, ‖u n‖ ≤ M) :
    ∃ (u₀ : WeightedSobolevH1 G P) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (WeightedSobolevH1 G P) (u (φ k))) atTop
        (𝓝 (toWeakSpace ℝ (WeightedSobolevH1 G P) u₀)) := by
  obtain ⟨M, hM⟩ := hbdd
  have hcpt := TauCeti.isCompact_toWeakSpace_closedBall (E := WeightedSobolevH1 G P) (𝕜 := ℝ)
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace 0 M
  obtain ⟨_, ⟨u₀, _, rfl⟩, φ, hφ, hlim⟩ := TauCeti.isSeqCompact_toWeakSpace_of_isCompact hcpt
    (x := fun n ↦ toWeakSpace ℝ (WeightedSobolevH1 G P) (u n)) fun n ↦
    mem_image_of_mem _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hM n)
  exact ⟨u₀, φ, hφ, hlim⟩
/-- Weak convergence in `WeightedSobolevH1 G P` implies pointwise convergence at each `x : V`. -/
theorem tendsto_apply_of_tendsto_toWeakSpace {ι : Type*} {l : Filter ι}
    {u : ι → WeightedSobolevH1 G P} {u₀ : WeightedSobolevH1 G P}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (WeightedSobolevH1 G P) (u n)) l
      (𝓝 (toWeakSpace ℝ (WeightedSobolevH1 G P) u₀))) (x : V) :
    Tendsto (fun n ↦ u n x) l (𝓝 (u₀ x)) :=
  (((WeakBilin.eval_continuous (topDualPairing ℝ (WeightedSobolevH1 G P)).flip
    (weightedEvalCLM G P x)).tendsto (toWeakSpace ℝ _ u₀)).comp hw).congr fun _ ↦ rfl
/-- **Weak-limit critical point passage.** -/
theorem fderiv_schrodingerFunctional_eq_zero_of_tendsto_toWeakSpace {f : V → ℝ → ℝ}
    [IsNehariNonlinearity f] {ι : Type*} {l : Filter ι} [l.NeBot]
    {u : ι → WeightedSobolevH1 G P} {u₀ : WeightedSobolevH1 G P}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ (WeightedSobolevH1 G P) (u n)) l
      (𝓝 (toWeakSpace ℝ (WeightedSobolevH1 G P) u₀)))
    (hd : Tendsto (fun n ↦ ‖fderiv ℝ (schrodingerFunctional G P f) (u n)‖) l (𝓝 0)) :
    fderiv ℝ (schrodingerFunctional G P f) u₀ = 0 := by
  let D₀ := fderiv ℝ (schrodingerFunctional G P f) u₀
  have hcc (φ : V →₀ ℝ) : D₀ (weightedOfFinsupp G P φ) = 0 := by
    classical
    let w := weightedOfFinsupp G P φ
    have hzero : Tendsto (fun n ↦ fderiv ℝ (schrodingerFunctional G P f) (u n) w) l (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <|
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa only [zero_mul] using hd.mul_const ‖w‖) (fun _ ↦ norm_nonneg _) fun n ↦
          (fderiv ℝ (schrodingerFunctional G P f) (u n)).le_opNorm w
    have hinner : Tendsto (fun n ↦ ⟪u n, w⟫_ℝ) l (𝓝 ⟪u₀, w⟫_ℝ) := by
      rw [real_inner_comm w u₀]
      exact (((WeakBilin.eval_continuous (topDualPairing ℝ (WeightedSobolevH1 G P)).flip
        (innerSL ℝ w)).tendsto (toWeakSpace ℝ _ u₀)).comp hw).congr fun n ↦
        real_inner_comm (u n) w
    have htsum_eq (v : WeightedSobolevH1 G P) :
        (∑' x : V, f x (v x) * w x) = ∑ x ∈ φ.support, f x (v x) * φ x :=
      tsum_eq_sum fun x hx ↦ by
        rw [weightedOfFinsupp_apply, Finsupp.notMem_support_iff.mp hx, mul_zero]
    have hnem : Tendsto (fun n ↦ ∑' x : V, f x (u n x) * w x) l
        (𝓝 (∑' x : V, f x (u₀ x) * w x)) := by
      simp_rw [htsum_eq]
      exact tendsto_finsetSum φ.support fun x _ ↦
        (((IsNehariNonlinearity.continuous_snd x).tendsto (u₀ x)).comp
          (tendsto_apply_of_tendsto_toWeakSpace hw x)).mul_const (φ x)
    have hlim : Tendsto (fun n ↦ fderiv ℝ (schrodingerFunctional G P f) (u n) w) l (𝓝 (D₀ w)) := by
      simpa only [fderiv_schrodingerFunctional_apply, D₀] using hinner.sub hnem
    exact tendsto_nhds_unique hlim hzero
  ext v
  exact congrFun (DenseRange.equalizer (f := weightedOfFinsupp G P) denseRange_weightedOfFinsupp
    D₀.continuous continuous_const (funext hcc)) v

variable (G P) in
private lemma exists_tsum_f_mul_self_le (f : V → ℝ → ℝ) [IsNehariNonlinearity f] :
    ∃ q > (2 : ℝ), ∃ C > (0 : ℝ), ∀ u : WeightedSobolevH1 G P,
      Summable (fun x : V ↦ |u x| ^ q) ∧
        (∑' x : V, f x (u x) * u x) ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 + C * ∑' x : V, |u x| ^ q := by
  obtain ⟨q, hq, hbound⟩ := exists_eps_growth_bound f
  obtain ⟨C_lp, hC_lp_pos, hC_lp⟩ := exists_norm_weightedToLp2CLM_le (G := G) (P := P)
  obtain ⟨C, hC_pos, hC⟩ := hbound ((1 / 2 : ℝ) / C_lp ^ 2) (by positivity)
  refine ⟨q, hq, C, hC_pos, fun u ↦ ?_⟩
  have hsum : Summable fun x : V ↦ |u x| ^ q :=
    summable_abs_rpow_of_lp2 (weightedToLp2CLM G P u) hq
  refine ⟨hsum, ?_⟩
  have hsq : HasSum (fun x : V ↦ (u x) ^ 2) (‖weightedToLp2CLM G P u‖ ^ 2) := by
    simpa [Real.norm_eq_abs, sq_abs] using
      lp.hasSum_norm (p := 2) (by norm_num) (weightedToLp2CLM G P u)
  have hrhs := (hsq.summable.mul_left ((1 / 2 : ℝ) / C_lp ^ 2)).add (hsum.mul_left C)
  have hpw (x : V) : f x (u x) * u x ≤ ((1 / 2 : ℝ) / C_lp ^ 2) * (u x) ^ 2 + C * |u x| ^ q := by
    have h1 := mul_le_mul_of_nonneg_right (hC x (u x)).1 (abs_nonneg (u x))
    have hpow : |u x| ^ (q - 1) * |u x| = |u x| ^ q := by
      rcases eq_or_lt_of_le (abs_nonneg (u x)) with h0 | hpos
      · rw [← h0, mul_zero, Real.zero_rpow (by linarith : q ≠ 0)]
      · rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
    exact (le_abs_self _).trans ((abs_mul (f x (u x)) (u x)) ▸ h1.trans_eq
      (by rw [add_mul, mul_assoc, ← sq, sq_abs, mul_assoc, hpow]))
  have htsum := (summable_f_mul f (weightedToLp2CLM G P u)
    (weightedToLp2CLM G P u)).tsum_le_tsum hpw hrhs
  rw [(hsq.summable.mul_left ((1 / 2 : ℝ) / C_lp ^ 2)).tsum_add (hsum.mul_left C),
    tsum_mul_left, tsum_mul_left, hsq.tsum_eq] at htsum
  have hlp_le : ((1 / 2 : ℝ) / C_lp ^ 2) * ‖weightedToLp2CLM G P u‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖u‖ ^ 2 := calc
    ((1 / 2 : ℝ) / C_lp ^ 2) * ‖weightedToLp2CLM G P u‖ ^ 2
      ≤ ((1 / 2 : ℝ) / C_lp ^ 2) * (C_lp * ‖u‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hC_lp u) 2) (by positivity)
    _ = (1 / 2 : ℝ) * ‖u‖ ^ 2 := by field_simp [hC_lp_pos.ne']
  exact htsum.trans (add_le_add hlp_le le_rfl)
/-- **Normalized ray $\ell^q$-nonvanishing.** -/
theorem not_tendsto_tsum_rpow_of_unit_ray_bounded {f : V → ℝ → ℝ} [IsNehariNonlinearity f]
    {v : ℕ → WeightedSobolevH1 G P} (hnorm : ∀ n : ℕ, ‖v n‖ = 1)
    (hray : ∃ B : ℝ, ∀ s > (0 : ℝ), ∀ᶠ n in atTop, schrodingerFunctional G P f (s • v n) ≤ B) :
    ∃ q > (2 : ℝ), (∀ n : ℕ, Summable fun x : V ↦ |v n x| ^ q) ∧
      ¬ Tendsto (fun n ↦ ∑' x : V, |v n x| ^ q) atTop (𝓝 0) := by
  obtain ⟨q, hq, hbound⟩ := exists_l2Nemytskii_lq_bound f
  have hsum (n : ℕ) : Summable fun x : V ↦ |v n x| ^ q :=
    summable_abs_rpow_of_lp2 (weightedToLp2CLM G P (v n)) hq
  refine ⟨q, hq, hsum, fun htend ↦ ?_⟩
  obtain ⟨B, hB⟩ := hray
  obtain ⟨C_lp, hC_lp_pos, hC_lp⟩ := exists_norm_weightedToLp2CLM_le (G := G) (P := P)
  let s : ℝ := Real.sqrt (4 * (max B 0 + 1))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 4 * (max B 0 + 1) := Real.sq_sqrt (by positivity)
  obtain ⟨C, _, hC⟩ := hbound ((1 / 4 : ℝ) / C_lp ^ 2) (by positivity)
  have hev_small : ∀ᶠ n in atTop, C * s ^ q * (∑' x : V, |v n x| ^ q) < 1 / 2 :=
    (by simpa only [mul_zero] using htend.const_mul (C * s ^ q) :
      Tendsto (fun n ↦ C * s ^ q * ∑' x : V, |v n x| ^ q) atTop (𝓝 0)).eventually
      (Iio_mem_nhds (by norm_num))
  obtain ⟨n, hnB, hn_small⟩ := ((hB s hs_pos).and hev_small).exists
  have hlp_sq : ‖weightedToLp2CLM G P (v n)‖ ^ 2 ≤ C_lp ^ 2 := by
    have hle := hC_lp (v n); rw [hnorm n, mul_one] at hle
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hnem_le : schrodingerNemytskii G P f (s • v n) ≤
      (1 / 4 : ℝ) * s ^ 2 + C * s ^ q * ∑' x : V, |v n x| ^ q := by
    have h1 := hC (weightedToLp2CLM G P (v n)) s hs_pos.le (hsum n)
    have h2 : (1 / 4 : ℝ) / C_lp ^ 2 * s ^ 2 * ‖weightedToLp2CLM G P (v n)‖ ^ 2 ≤
        (1 / 4 : ℝ) * s ^ 2 := calc
      (1 / 4 : ℝ) / C_lp ^ 2 * s ^ 2 * ‖weightedToLp2CLM G P (v n)‖ ^ 2
        ≤ (1 / 4 : ℝ) / C_lp ^ 2 * s ^ 2 * C_lp ^ 2 :=
          mul_le_mul_of_nonneg_left hlp_sq (by positivity)
      _ = (1 / 4 : ℝ) * s ^ 2 := by field_simp [hC_lp_pos.ne']
    simpa only [schrodingerNemytskii_def, map_smul, weightedToLp2CLM_apply] using
      h1.trans (add_le_add h2 le_rfl)
  have hΦ_eq : schrodingerFunctional G P f (s • v n) =
      (1 / 2 : ℝ) * s ^ 2 - schrodingerNemytskii G P f (s • v n) := by
    rw [schrodingerFunctional_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, hnorm n,
      mul_one]
  linarith [le_max_left B 0]
/-- **Bounded Palais--Smale $\ell^q$-nonvanishing away from zero.** -/
theorem not_tendsto_tsum_rpow_of_norm_ge_of_tendsto_fderiv {f : V → ℝ → ℝ} [IsNehariNonlinearity f]
    {u : ℕ → WeightedSobolevH1 G P} (hlow : ∃ δ > (0 : ℝ), ∀ᶠ n in atTop, δ ≤ ‖u n‖)
    (hbdd : ∃ M : ℝ, ∀ n : ℕ, ‖u n‖ ≤ M)
    (hd : Tendsto (fun n ↦ ‖fderiv ℝ (schrodingerFunctional G P f) (u n)‖) atTop (𝓝 0)) :
    ∃ q > (2 : ℝ), (∀ n : ℕ, Summable fun x : V ↦ |u n x| ^ q) ∧
      ¬ Tendsto (fun n ↦ ∑' x : V, |u n x| ^ q) atTop (𝓝 0) := by
  obtain ⟨q, hq, C, _, hfu⟩ := exists_tsum_f_mul_self_le G P f
  refine ⟨q, hq, fun n ↦ (hfu (u n)).1, fun htend ↦ ?_⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := hlow; obtain ⟨M, hM⟩ := hbdd
  have hdu_zero : Tendsto (fun n ↦ fderiv ℝ (schrodingerFunctional G P f) (u n) (u n))
      atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [zero_mul] using hd.mul_const (max M 0)) (fun _ ↦ norm_nonneg _) fun n ↦
        ((fderiv ℝ (schrodingerFunctional G P f) (u n)).le_opNorm (u n)).trans
          (mul_le_mul_of_nonneg_left ((hM n).trans (le_max_left M 0)) (norm_nonneg _))
  have hev_du := hdu_zero.eventually (Iio_mem_nhds (by positivity : 0 < (1 / 4 : ℝ) * δ ^ 2))
  have hev_lq : ∀ᶠ n in atTop, C * (∑' x : V, |u n x| ^ q) < (1 / 4 : ℝ) * δ ^ 2 :=
    (by simpa only [mul_zero] using htend.const_mul C :
      Tendsto (fun n ↦ C * ∑' x : V, |u n x| ^ q) atTop (𝓝 0)).eventually
      (Iio_mem_nhds (by positivity))
  obtain ⟨n, hn_δ, hn_du, hn_lq⟩ := (hδ.and (hev_du.and hev_lq)).exists
  have hδ_sq : δ ^ 2 ≤ ‖u n‖ ^ 2 := pow_le_pow_left₀ hδ_pos.le hn_δ 2
  have hdf_eq := fderiv_schrodingerFunctional_apply G P f (u n) (u n)
  rw [real_inner_self_eq_norm_sq] at hdf_eq; linarith [(hfu (u n)).2]
/-- **Uniform $\ell^q$ lower bound on the Nehari manifold.** -/
theorem exists_nehariManifold_rpow_lower_bound {f : V → ℝ → ℝ} [IsNehariNonlinearity f] :
    ∃ q > (2 : ℝ), ∃ η > (0 : ℝ),
      ∀ u ∈ TauCeti.nehariManifold (schrodingerFunctional G P f),
        Summable (fun x : V ↦ |u x| ^ q) ∧ η ≤ ∑' x : V, |u x| ^ q := by
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    exists_nehariManifold_norm_lower_bound (I := schrodingerNemytskii G P f)
  obtain ⟨q, hq, C, hC_pos, hfu⟩ := exists_tsum_f_mul_self_le G P f
  refine ⟨q, hq, (1 / 2 : ℝ) * δ ^ 2 / C, by positivity, fun u hu ↦ ⟨(hfu u).1, ?_⟩⟩
  rw [div_le_iff₀' hC_pos]
  have hneh := (mem_nehariManifold_schrodingerFunctional_iff_norm_sq.mp hu).2
  have hδ_sq : δ ^ 2 ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ hδ_pos.le (hδ u hu) 2
  linarith [(hfu u).2]
/-- **Nehari sequence $\ell^q$-nonvanishing.** -/
theorem not_tendsto_tsum_rpow_of_mem_nehariManifold {f : V → ℝ → ℝ} [IsNehariNonlinearity f]
    {u : ℕ → WeightedSobolevH1 G P}
    (hu : ∀ n : ℕ, u n ∈ TauCeti.nehariManifold (schrodingerFunctional G P f)) :
    ∃ q > (2 : ℝ), (∀ n : ℕ, Summable fun x : V ↦ |u n x| ^ q) ∧
      ¬ Tendsto (fun n ↦ ∑' x : V, |u n x| ^ q) atTop (𝓝 0) := by
  obtain ⟨q, hq, η, hη_pos, hη⟩ :=
    exists_nehariManifold_rpow_lower_bound (G := G) (P := P) (f := f)
  refine ⟨q, hq, fun n ↦ (hη (u n) (hu n)).1, fun htend ↦ ?_⟩
  obtain ⟨n, hn⟩ := (htend.eventually (Iio_mem_nhds hη_pos)).exists
  exact hn.not_ge (hη (u n) (hu n)).2
/-- **Vertex point-concentration for bounded Nehari elements.** -/
theorem exists_pos_le_abs_of_mem_nehariManifold_of_norm_le {f : V → ℝ → ℝ} [IsNehariNonlinearity f]
    {M : ℝ} (hM : 0 < M) :
    ∃ δ > (0 : ℝ), ∀ u ∈ TauCeti.nehariManifold (schrodingerFunctional G P f),
      ‖u‖ ≤ M → ∃ y : V, δ ≤ |u y| := by
  obtain ⟨q, hq, η, hη_pos, hη⟩ :=
    exists_nehariManifold_rpow_lower_bound (G := G) (P := P) (f := f)
  obtain ⟨C_lp, hC_lp_pos, hC_lp⟩ := exists_norm_weightedToLp2CLM_le (G := G) (P := P)
  have hB_pos : 0 < C_lp * M := mul_pos hC_lp_pos hM
  refine ⟨(η / (2 * (C_lp * M) ^ 2)) ^ (1 / (q - 2)), Real.rpow_pos_of_pos (by positivity) _,
    fun u hu hunorm ↦ exists_le_abs_of_le_tsum_rpow (u := weightedToLp2CLM G P u) hq hη_pos hB_pos
      (hη u hu).2 ((hC_lp u).trans (mul_le_mul_of_nonneg_left hunorm hC_lp_pos.le))⟩
end WeakLimitAndNonvanishing

/-! ### 5. Finite-Graph Ground-State Attainment and `[Nontrivial]` Witnesses on $K_2$ -/

section Witnesses
/-- Non-vacuity and non-tautology witnesses for `IsBoundedPositivePotential` on `Fin 2`. -/
theorem exists_isBoundedPositivePotential_and_not :
    (∃ P : Fin 2 → ℝ, IsBoundedPositivePotential P) ∧
      (∃ P : Fin 2 → ℝ, ¬ IsBoundedPositivePotential P) :=
  ⟨⟨fun i ↦ (i.val : ℝ) + 1,
    ⟨⟨1, zero_lt_one, fun i ↦ by linarith [Nat.cast_nonneg (α := ℝ) i.val]⟩,
     ⟨2, zero_lt_two, fun i ↦ by fin_cases i <;> norm_num⟩⟩⟩,
   ⟨fun _ ↦ 0, fun h ↦ (h.pos 0).ne' rfl⟩⟩
/-- **Finite-graph ground-state existence.** -/
theorem exists_isGroundStateSolution_of_finite {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) [G.LocallyFinite] (P : V → ℝ) [IsBoundedPositivePotential P]
    (f : V → ℝ → ℝ) [IsNehariNonlinearity f] :
    ∃ u : SobolevH1 G, IsGroundStateSolution G P f u := by
  let H := WeightedSobolevH1 G P
  let L : H →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun u x ↦ u x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have : FiniteDimensional ℝ H :=
    FiniteDimensional.of_injective L fun u v h ↦ WeightedSobolevH1.ext (congrFun h)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  have hS_ne : (Metric.sphere (0 : H) 1).Nonempty :=
    ⟨‖v₀‖⁻¹ • v₀, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hv₀_pos), inv_mul_cancel₀ hv₀_pos.ne']⟩
  have : Nonempty (Metric.sphere (0 : H) 1) := hS_ne.to_subtype
  have : CompactSpace (Metric.sphere (0 : H) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : H) 1)
  obtain ⟨w₀, -, hw₀_min⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (continuous_reducedFunctional (I := schrodingerNemytskii G P f)).continuousOn
  let u₀ : H := (nehariHomeo (schrodingerNemytskii G P f) w₀ : H)
  have hu₀_mem : u₀ ∈ TauCeti.nehariManifold (schrodingerFunctional G P f) :=
    (nehariHomeo (schrodingerNemytskii G P f) w₀).2
  have hu₀_le : schrodingerFunctional G P f u₀ ≤
      TauCeti.nehariInfimum (schrodingerFunctional G P f) := by
    rw [schrodingerFunctional_def, ← iInf_reducedFunctional_eq_nehariInfimum]
    exact le_ciInf fun w ↦ isMinOn_iff.mp hw₀_min w (mem_univ w)
  obtain ⟨hu₀_crit, _⟩ := fderiv_schrodingerFunctional_eq_zero_of_le_nehariInfimum hu₀_mem hu₀_le
  exact ⟨u₀.toSobolev, isGroundStateSolution_of_nehari_minimizer hu₀_mem hu₀_crit hu₀_le⟩
/-- Positive `[Nontrivial]` ground-state witness on `SimpleGraph.completeGraph (Fin 2)` for
$-\Delta u + u = u^3$. -/
theorem exists_isGroundStateSolution_completeGraph_fin2 :
    ∃ u : SobolevH1 (SimpleGraph.completeGraph (Fin 2)),
      IsGroundStateSolution (SimpleGraph.completeGraph (Fin 2))
        (fun _ ↦ (1 : ℝ)) (fun _ s ↦ s ^ 3) u := by
  let P : Fin 2 → ℝ := fun _ ↦ 1
  have : IsBoundedPositivePotential P := IsBoundedPositivePotential.const zero_lt_one
  exact exists_isGroundStateSolution_of_finite (SimpleGraph.completeGraph (Fin 2)) P
    (fun _ s ↦ s ^ 3)
/-- Active non-tautology witness on `SimpleGraph.completeGraph (Fin 2)`: the antisymmetric mode
$(\sqrt{3}, -\sqrt{3})$ is a nonzero weak solution of $-\Delta u + u = u^3$ that is **not** a
ground-state solution (its energy $9 / 2$ strictly exceeds the symmetric mode's energy $1 / 2$). -/
theorem exists_weakSolution_not_isGroundStateSolution_completeGraph_fin2 :
    ∃ u : SobolevH1 (SimpleGraph.completeGraph (Fin 2)),
      u ≠ 0 ∧
      IsWeakSolution (SimpleGraph.completeGraph (Fin 2)) (fun _ ↦ (1 : ℝ)) (fun _ s ↦ s ^ 3) u ∧
      ¬ IsGroundStateSolution (SimpleGraph.completeGraph (Fin 2))
          (fun _ ↦ (1 : ℝ)) (fun _ s ↦ s ^ 3) u := by
  let K₂ := SimpleGraph.completeGraph (Fin 2)
  let P : Fin 2 → ℝ := fun _ ↦ 1
  let f : Fin 2 → ℝ → ℝ := fun _ s ↦ s ^ 3
  have : IsBoundedPositivePotential P := IsBoundedPositivePotential.const zero_lt_one
  let u₁ : SobolevH1 K₂ := ofFinsupp K₂ (Finsupp.single 0 1 + Finsupp.single 1 1)
  let u₂ : SobolevH1 K₂ :=
    ofFinsupp K₂ (Finsupp.single 0 (Real.sqrt 3) + Finsupp.single 1 (-Real.sqrt 3))
  have hu₁_val : ∀ i : Fin 2, u₁ i = 1 := fun i ↦ by fin_cases i <;> simp [u₁]
  have hu₂_0 : u₂ 0 = Real.sqrt 3 := by simp [u₂]
  have hu₂_1 : u₂ 1 = -Real.sqrt 3 := by simp [u₂]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcub3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    calc Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
      _ = 3 * Real.sqrt 3 := by rw [hsq3]
  have hu₁_ne : u₁ ≠ 0 := fun h ↦ by
    have h0 : u₁ 0 = 0 := DFunLike.congr_fun h 0; linarith [hu₁_val 0]
  have hu₂_ne : u₂ ≠ 0 := fun h ↦ by
    have h0 : u₂ 0 = 0 := DFunLike.congr_fun h 0
    linarith [hu₂_0, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  have hu₁_weak : IsWeakSolution K₂ P f u₁ := by
    rw [isWeakSolution_iff_isPointwiseSolution, isPointwiseSolution_iff]; intro i
    rw [combLaplacian_def, Finset.sum_eq_zero fun j _ ↦ by rw [hu₁_val j, hu₁_val i, sub_self],
      hu₁_val i]; dsimp [P, f]; norm_num
  have hnb0 : K₂.neighborFinset 0 = {1} := by decide
  have hnb1 : K₂.neighborFinset 1 = {0} := by decide
  have hu₂_weak : IsWeakSolution K₂ P f u₂ := by
    rw [isWeakSolution_iff_isPointwiseSolution, isPointwiseSolution_iff]; intro i
    fin_cases i <;> dsimp
    · rw [combLaplacian_def, hnb0, Finset.sum_singleton, hu₂_0, hu₂_1]; dsimp [P, f]
      linarith [hcub3]
    · rw [combLaplacian_def, hnb1, Finset.sum_singleton, hu₂_0, hu₂_1]; dsimp [P, f]
      have hneg_cub : (-Real.sqrt 3) ^ 3 = -(3 * Real.sqrt 3) := by ring_nf; linarith [hcub3]
      linarith [hneg_cub]
  have hprim (i : Fin 2) (s : ℝ) : primitiveF f i s = s ^ 4 / 4 := by
    rw [primitiveF_def]; dsimp [f]
    have heq := integral_powerNonlinearity (q := 4) (by norm_num) s
    simp only [powerNonlinearity_four] at heq
    have hpow4 : |s| ^ (4 : ℝ) = s ^ 4 := by
      rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
      exact (even_iff_two_dvd.mpr ⟨2, rfl⟩).pow_abs s
    rwa [hpow4] at heq
  have hE₁ : schrodingerEnergy K₂ P f u₁ = 1 / 2 := by
    rw [schrodingerEnergy_def, tsum_fintype, tsum_fintype, Fin.sum_univ_two, Fin.sum_univ_two]
    have hg (i : Fin 2) : gradNorm K₂ u₁ i ^ 2 = 0 := by
      rw [sq_gradNorm, dirichletForm_def, Finset.sum_eq_zero fun j _ ↦ by
        rw [hu₁_val j, hu₁_val i, sub_self, mul_zero], mul_zero]
    rw [hg 0, hg 1, hu₁_val 0, hu₁_val 1, hprim 0 1, hprim 1 1]; dsimp [P]; norm_num
  have hE₂ : schrodingerEnergy K₂ P f u₂ = 9 / 2 := by
    rw [schrodingerEnergy_def, tsum_fintype, tsum_fintype, Fin.sum_univ_two, Fin.sum_univ_two]
    have hp4 : Real.sqrt 3 ^ 4 = 9 := by
      calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
        _ = 9 := by rw [hsq3]; norm_num
    have hg (i : Fin 2) : gradNorm K₂ u₂ i ^ 2 = 6 := by
      fin_cases i <;> dsimp <;> rw [sq_gradNorm, dirichletForm_def]
      · rw [hnb0, Finset.sum_singleton, hu₂_0, hu₂_1]; nlinarith [hsq3]
      · rw [hnb1, Finset.sum_singleton, hu₂_0, hu₂_1]; nlinarith [hsq3]
    rw [hg 0, hg 1, hu₂_0, hu₂_1, hprim 0 _, hprim 1 _]; dsimp [P]
    have hneg2 : (-Real.sqrt 3) ^ 2 = 3 := by ring_nf; exact hsq3
    have hneg4 : (-Real.sqrt 3) ^ 4 = 9 := by ring_nf; exact hp4
    linarith
  exact ⟨u₂, hu₂_ne, hu₂_weak, fun hgs ↦ by linarith [hgs.le_of_isWeakSolution hu₁_ne hu₁_weak]⟩
end Witnesses
end Papers.arxiv_2108_00711
