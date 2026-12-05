module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -F. Pommaret, "How Many Structure
   Constants Do Exist in Riemannian Geometry", arXiv:2105.15126 (v1),
   https://arxiv.org/abs/2105.15126. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_15126.PlanarProlongation
public import PaperLib.Geometry.GeometricStructures.SpencerDelta
public import PaperLib.Geometry.GeometricStructures.ProlongedSymbol

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Planar Non-Tensorial Symbol Homology, Gauge Rescaling, and Equivalence Obstruction

This module completes the formalization of Section 2 (Example 2.2) of J.-F. Pommaret, *How Many
Structure Constants Do Exist in Riemannian Geometry* (`arXiv:2105.15126v1`):

1. **Jet-projection epimorphism criterion**: the exact diagram for $R_{q+1} \to R_q \to T$,
   showing surjectivity reduces to $R^0_{q+1} \to R^0_q$ and $R_{q+1} \to T$ with shared kernel
   $g_{q+1}$, together with its two-step iteration for $q = 1, 2$.
2. **First-order symbol, prolonged symbols, snake-chase compatibility space, and flat CC**:
   the symbol `ex22Symbol1`, identification with the flat Medolaghi system, $\dim g_1 = 1$,
   $g_2 = g_3 = 0$, the snake-chase isomorphism $F_2 \simeq \Lambda^2 T^* \otimes g_1$ of
   dimension $1 = 9 - 8$, and the explicit flat second-order compatibility condition
   $d_{11} \Omega^1 + d_{22} \Omega^2 - d_{12} \Omega^3 = 0$.
3. **Gauge rescaling of $\omega^3$ and Vessiot constants**: invariance of the first-order
   Medolaghi system and prolongation relations under $\omega^3 \mapsto a \omega^3$ ($a \neq 0$),
   and the induced scaling $c \mapsto c / a$ preserving $c = 0$ vs. $c \neq 0$.
4. **Flat and diagonal Möbius specializations**: verification of $c = 0$ for $\omega = (0, 0, 1)$,
   the diagonal Möbius Lie form for $y^i = (a x^i + b)/(c x^i + d)$, and the specialization
   $\bar{\omega} = (0, 0, (x^2 - x^1)^{-2})$ yielding $\bar{c} = -2$.
5. **Non-solvability of the equivalence problem**: algebraic Vessiot constant obstruction,
   vanishing of the pullback Vessiot constant for separated maps $(f(x^1), g(x^2))$, local
   non-existence near the diagonal, and non-existence on any nonempty off-diagonal open set.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2105_15126

open scoped Topology
open Set Filter

/-! ## Section 1: Jet-Projection Epimorphism Criterion -/

section JetProjectionCriterion

variable {R R₁ R₀ T : Type*} [Ring R] [AddCommGroup R₁] [Module R R₁]
  [AddCommGroup R₀] [Module R R₀] [AddCommGroup T] [Module R T]

/-- Jet-projection epimorphism criterion: for any jet projection diagram `R_{q+1} → R_q → T`
with `p₀ ∘ π = p₁` and `p₀` surjective, `π` is surjective if and only if both the restricted
map `R^0_{q+1} → R^0_q` and the source projection `R_{q+1} → T` are surjective. -/
theorem ex22_jetProjection_surjective_iff {p₁ : R₁ →ₗ[R] T} {p₀ : R₀ →ₗ[R] T} {π : R₁ →ₗ[R] R₀}
    (hcomp : p₀.comp π = p₁) (hp₀ : Function.Surjective p₀) :
    Function.Surjective π ↔
      Function.Surjective (LinearMap.jetKerRestrict p₁ p₀ π hcomp) ∧ Function.Surjective p₁ :=
  LinearMap.jetProjection_surjective_iff hcomp hp₀

/-- Identification of the kernel `g_{q+1} = ker(R_{q+1} → R_q)` with the kernel of the
restricted projection `R^0_{q+1} → R^0_q`. -/
def ex22_jetProjection_kerEquiv (p₁ : R₁ →ₗ[R] T) (p₀ : R₀ →ₗ[R] T) (π : R₁ →ₗ[R] R₀)
    (hcomp : p₀.comp π = p₁) :
    LinearMap.ker (LinearMap.jetKerRestrict p₁ p₀ π hcomp) ≃ₗ[R] LinearMap.ker π :=
  LinearMap.jetKerRestrictKerEquiv p₁ p₀ π hcomp

/-- Successive application of the jet-projection epimorphism criterion at orders `q = 1` and
`q = 2`: given `R₃ → R₂ → R₁ → T` with `p₁ : R₁ → T` surjective, both `π₁ : R₂ → R₁` and
`π₂ : R₃ → R₂` are surjective if and only if `R^0₂ → R^0₁`, `R^0₃ → R^0₂`, and `p₃ : R₃ → T`
are all surjective. -/
theorem ex22_jetProjection_two_step {R₃ R₂ : Type*} [AddCommGroup R₃] [Module R R₃]
    [AddCommGroup R₂] [Module R R₂]
    {p₁ : R₀ →ₗ[R] T} {p₂ : R₂ →ₗ[R] T} {p₃ : R₃ →ₗ[R] T}
    {π₁ : R₂ →ₗ[R] R₀} {π₂ : R₃ →ₗ[R] R₂}
    (hcomp₁ : p₁.comp π₁ = p₂) (hcomp₂ : p₂.comp π₂ = p₃)
    (hp₁ : Function.Surjective p₁) :
    (Function.Surjective π₁ ∧ Function.Surjective π₂) ↔
      Function.Surjective (LinearMap.jetKerRestrict p₂ p₁ π₁ hcomp₁) ∧
      Function.Surjective (LinearMap.jetKerRestrict p₃ p₂ π₂ hcomp₂) ∧
      Function.Surjective p₃ := by
  constructor
  · rintro ⟨hπ₁, hπ₂⟩
    obtain ⟨hπ₁₀, hp₂⟩ := (ex22_jetProjection_surjective_iff hcomp₁ hp₁).mp hπ₁
    obtain ⟨hπ₂₀, hp₃⟩ := (ex22_jetProjection_surjective_iff hcomp₂ hp₂).mp hπ₂
    exact ⟨hπ₁₀, hπ₂₀, hp₃⟩
  · rintro ⟨hπ₁₀, hπ₂₀, hp₃⟩
    have hp₂ : Function.Surjective p₂ := by
      intro t
      obtain ⟨x₃, hx₃⟩ := hp₃ t
      exact ⟨π₂ x₃, by rw [← LinearMap.comp_apply, hcomp₂, hx₃]⟩
    exact ⟨(ex22_jetProjection_surjective_iff hcomp₁ hp₁).mpr ⟨hπ₁₀, hp₂⟩,
      (ex22_jetProjection_surjective_iff hcomp₂ hp₂).mpr ⟨hπ₂₀, hp₃⟩⟩

end JetProjectionCriterion

/-! ## Section 2: First-Order Symbol, Prolonged Symbols, Snake Chase, and Flat Second-Order CC -/

/-- First-order symbol `σ₁ : (T →ₗ[ℝ] T) →ₗ[ℝ] F₁` of the planar non-tensorial Medolaghi system
at the flat section `(0, 0, 1)`, mapping `L` to `(L e₁ 0, L e₀ 1, L e₀ 0 + L e₁ 1)`. -/
def ex22Symbol1 : ((Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun L := ![L (Pi.single 1 1) 0, L (Pi.single 0 1) 1,
    L (Pi.single 0 1) 0 + L (Pi.single 1 1) 1]
  map_add' L₁ L₂ := by
    ext i; fin_cases i
    · simp
    · simp
    · simp; abel
  map_smul' c L := by
    ext i; fin_cases i <;> simp [mul_add]

/-- Definitional unfolding of `ex22Symbol1`. -/
theorem ex22Symbol1_def (L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) :
    ex22Symbol1 L =
      ![L (Pi.single 1 1) 0, L (Pi.single 0 1) 1,
        L (Pi.single 0 1) 0 + L (Pi.single 1 1) 1] := by rfl

/-- Pointwise evaluation of `ex22Symbol1`. -/
@[simp, grind =] theorem ex22Symbol1_apply (L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) :
    ex22Symbol1 L =
      ![L (Pi.single 1 1) 0, L (Pi.single 0 1) 1,
        L (Pi.single 0 1) 0 + L (Pi.single 1 1) 1] := by rfl

private lemma partial2_coord_eq_fderiv {ξ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {x : Fin 2 → ℝ}
    (hξ : DifferentiableAt ℝ ξ x) (i j : Fin 2) :
    partial2 i (fun z ↦ ξ z j) x = fderiv ℝ ξ x (Pi.single i 1) j := by
  have hproj : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j) (ξ x) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).hasFDerivAt
  have hc := (hproj.comp x hξ.hasFDerivAt).fderiv
  rw [partial2_apply, show (fun z ↦ ξ z j) = (fun w : Fin 2 → ℝ ↦ w j) ∘ ξ from rfl, hc]
  rfl

/-- At the flat section `(0, 0, 1)`, applying `ex22Symbol1` to the Jacobian `fderiv ℝ ξ x`
recovers the three first-order Medolaghi operators `(Ω¹, Ω², Ω³)`. -/
theorem ex22Symbol1_eq_medolaghi {ξ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {x : Fin 2 → ℝ}
    (hξ : DifferentiableAt ℝ ξ x) :
    ex22Symbol1 (fderiv ℝ ξ x).toLinearMap =
      ![ex22Omega1 (fun _ ↦ 0) ξ x, ex22Omega2 (fun _ ↦ 0) ξ x,
        ex22Omega3 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) ξ x] := by
  ext i
  rcases i with ⟨_ | _ | _ | k, hk⟩
  · change ex22Symbol1 (fderiv ℝ ξ x).toLinearMap 0 = ex22Omega1 (fun _ ↦ 0) ξ x
    rw [ex22Symbol1_apply, ex22Omega1_apply, Matrix.cons_val_zero, partial2_coord_eq_fderiv hξ 1 0]
    simp
  · change ex22Symbol1 (fderiv ℝ ξ x).toLinearMap 1 = ex22Omega2 (fun _ ↦ 0) ξ x
    rw [ex22Symbol1_apply, ex22Omega2_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      partial2_coord_eq_fderiv hξ 0 1]
    simp
  · change ex22Symbol1 (fderiv ℝ ξ x).toLinearMap 2 =
      ex22Omega3 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) ξ x
    rw [ex22Symbol1_apply, ex22Omega3_apply, Matrix.cons_val_two,
      partial2_coord_eq_fderiv hξ 0 0, partial2_coord_eq_fderiv hξ 1 1]
    simp
  · omega

/-- Vanishing of the second-order symbol `g₂ = ker (prolongSymbol2 ex22Symbol1) = 0`. -/
theorem ker_prolongSymbol2_ex22Symbol1 :
    LinearMap.ker (LinearMap.prolongSymbol2 ex22Symbol1) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro B hB
  rw [LinearMap.mem_ker] at hB
  let e : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) := Pi.basisFun ℝ (Fin 2)
  have he0 : Pi.single (0 : Fin 2) (1 : ℝ) = e 0 := by ext i; simp [e]
  have he1 : Pi.single (1 : Fin 2) (1 : ℝ) = e 1 := by ext i; simp [e]
  have hp : ∀ u : Fin 2 → ℝ, ∀ k : Fin 3,
      LinearMap.prolongSymbol2 ex22Symbol1 B u k = 0 := fun u k ↦ by rw [hB]; rfl
  have h00 := hp (e 0) 0
  have h01 := hp (e 0) 1
  have h02 := hp (e 0) 2
  have h10 := hp (e 1) 0
  have h11 := hp (e 1) 1
  have h12 := hp (e 1) 2
  simp only [LinearMap.prolongSymbol2_apply, ex22Symbol1_apply, he0, he1,
    MultilinearMap.toBilinMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h00 h01 h02 h10 h11 h12
  have hs0 : B.1 ![e 0, e 1] 0 = B.1 ![e 1, e 0] 0 :=
    congrFun ((MultilinearMap.mem_symmetricSubmodule_finTwo_iff.mp B.2) (e 0) (e 1)) 0
  have hs1 : B.1 ![e 0, e 1] 1 = B.1 ![e 1, e 0] 1 :=
    congrFun ((MultilinearMap.mem_symmetricSubmodule_finTwo_iff.mp B.2) (e 0) (e 1)) 1
  apply Subtype.ext
  refine Module.Basis.ext_multilinear (fun _ : Fin 2 ↦ e) fun idx ↦ ?_
  have hidx : (fun s : Fin 2 ↦ e (idx s)) = ![e (idx 0), e (idx 1)] := by
    funext s; fin_cases s <;> rfl
  rw [hidx, ZeroMemClass.coe_zero, zero_apply]
  ext r
  rw [Pi.zero_apply]
  generalize idx 0 = i0, idx 1 = i1
  fin_cases i0 <;> fin_cases i1 <;> fin_cases r <;> dsimp <;> linarith

/-- Vanishing of the third-order symbol `g₃ = ker (prolongSymbol3 ex22Symbol1) = 0`. -/
theorem ker_prolongSymbol3_ex22Symbol1 :
    LinearMap.ker (LinearMap.prolongSymbol3 ex22Symbol1) = ⊥ :=
  LinearMap.ker_prolongSymbol3_eq_bot_of_ker_prolongSymbol2_eq_bot ker_prolongSymbol2_ex22Symbol1

/-- Surjectivity of `ex22Symbol1` onto `F₁ = ℝ³` (`dim F₁ = 3`). -/
theorem surjective_ex22Symbol1 : Function.Surjective ex22Symbol1 := by
  have hV : Module.finrank ℝ (Fin 2 → ℝ) = 2 := Module.finrank_fin_fun ℝ
  have hF₁ : Module.finrank ℝ (Fin 3 → ℝ) = 3 := Module.finrank_fin_fun ℝ
  refine LinearMap.surjective_of_ker_prolongSymbol2_eq_bot (by omega)
    ker_prolongSymbol2_ex22Symbol1 ?_
  rw [MultilinearMap.finrank_symmetricSubmodule_finTwo, hV, hF₁]
  decide

/-- The first-order symbol `g₁ = ker ex22Symbol1` has dimension `1`. -/
theorem finrank_ker_ex22Symbol1 : Module.finrank ℝ (LinearMap.ker ex22Symbol1) = 1 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker ex22Symbol1
  rw [LinearMap.range_eq_top.mpr surjective_ex22Symbol1, finrank_top,
    Module.finrank_linearMap, Module.finrank_fin_fun ℝ, Module.finrank_fin_fun ℝ] at hrn
  omega

/-- Snake-chase isomorphism `F₂ ≃ₗ[ℝ] Λ² T* ⊗ g₁` identifying the second compatibility cokernel
`(S₂ T* ⊗ F₁) / im(prolongSymbol3 σ₁)` with
`AlternatingMap ℝ (Fin 2 → ℝ) (ker ex22Symbol1) (Fin 2)`. -/
noncomputable def ex22SecondCompatEquiv :
    (MultilinearMap.symmetricSubmodule ℝ (Fin 2) (Fin 2 → ℝ) (Fin 3 → ℝ) ⧸
      LinearMap.range (LinearMap.prolongSymbol3 ex22Symbol1)) ≃ₗ[ℝ]
      AlternatingMap ℝ (Fin 2 → ℝ) (LinearMap.ker ex22Symbol1) (Fin 2) :=
  LinearMap.prolongSymbol3CokerEquiv
    (Module.finrank_fin_fun ℝ)
    ker_prolongSymbol2_ex22Symbol1
    (by
      rw [MultilinearMap.finrank_symmetricSubmodule_finTwo, Module.finrank_fin_fun ℝ,
        Module.finrank_fin_fun ℝ]
      decide)

/-- Dimension count for the second compatibility exact sequence
`0 → S₃ T* ⊗ T → S₂ T* ⊗ F₁ → F₂ → 0`: `dim F₂ = 1`, `dim(S₂ T* ⊗ F₁) = 9`, and
`dim(S₃ T* ⊗ T) = 8` (`9 - 8 = 1`). -/
theorem finrank_ex22_compat_dims :
    Module.finrank ℝ
        (MultilinearMap.symmetricSubmodule ℝ (Fin 2) (Fin 2 → ℝ) (Fin 3 → ℝ) ⧸
          LinearMap.range (LinearMap.prolongSymbol3 ex22Symbol1)) = 1 ∧
      Module.finrank ℝ (MultilinearMap.symmetricSubmodule ℝ (Fin 2) (Fin 2 → ℝ) (Fin 3 → ℝ)) =
        9 ∧
      Module.finrank ℝ (MultilinearMap.symmetricSubmodule ℝ (Fin 3) (Fin 2 → ℝ) (Fin 2 → ℝ)) =
        8 := by
  have hF2 :
      Module.finrank ℝ
        (MultilinearMap.symmetricSubmodule ℝ (Fin 2) (Fin 2 → ℝ) (Fin 3 → ℝ) ⧸
          LinearMap.range (LinearMap.prolongSymbol3 ex22Symbol1)) = 1 :=
    LinearMap.finrank_quotient_prolongSymbol3_eq_one
      (Module.finrank_fin_fun ℝ) (Module.finrank_fin_fun ℝ) (Module.finrank_fin_fun ℝ)
      ker_prolongSymbol2_ex22Symbol1
  have hS2F1 :
      Module.finrank ℝ (MultilinearMap.symmetricSubmodule ℝ (Fin 2) (Fin 2 → ℝ) (Fin 3 → ℝ)) =
        9 := by
    rw [MultilinearMap.finrank_symmetricSubmodule_finTwo, Module.finrank_fin_fun ℝ,
      Module.finrank_fin_fun ℝ]
    decide
  have : Module.Finite ℝ (MultilinearMap.symmetricSubmodule ℝ (Fin 2) (Fin 2 → ℝ) (Fin 3 → ℝ)) :=
    MultilinearMap.finite_symmetricSubmodule ℝ (Fin 2 → ℝ) (Fin 3 → ℝ) 2
  have hinj : Function.Injective (LinearMap.prolongSymbol3 ex22Symbol1) :=
    LinearMap.ker_eq_bot.mp ker_prolongSymbol3_ex22Symbol1
  have hS3 :
      Module.finrank ℝ (MultilinearMap.symmetricSubmodule ℝ (Fin 3) (Fin 2 → ℝ) (Fin 2 → ℝ)) =
        8 := by
    have hq := Submodule.finrank_quotient_add_finrank
      (LinearMap.range (LinearMap.prolongSymbol3 ex22Symbol1))
    have hrange :
        Module.finrank ℝ (LinearMap.range (LinearMap.prolongSymbol3 ex22Symbol1)) =
          Module.finrank ℝ
            (MultilinearMap.symmetricSubmodule ℝ (Fin 3) (Fin 2 → ℝ) (Fin 2 → ℝ)) :=
      (LinearEquiv.ofInjective (LinearMap.prolongSymbol3 ex22Symbol1) hinj).symm.finrank_eq
    omega
  exact ⟨hF2, hS2F1, hS3⟩

/-- Explicit flat second-order compatibility condition: for any `C³` planar vector field `ξ`,
with flat Medolaghi components `Ω¹ = ξ¹₂`, `Ω² = ξ²₁`, `Ω³ = ξ¹₁ + ξ²₂`, we have
`∂₁ ∂₁ Ω¹ + ∂₂ ∂₂ Ω² - ∂₁ ∂₂ Ω³ = 0`. -/
theorem ex22_flat_second_order_cc {ξ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {x : Fin 2 → ℝ}
    (hξ : ContDiffAt ℝ 3 ξ x) :
    partial2 0 (partial2 0 (ex22Omega1 0 ξ)) x +
      partial2 1 (partial2 1 (ex22Omega2 0 ξ)) x -
      partial2 0 (partial2 1 (ex22Omega3 0 0 1 ξ)) x = 0 := by
  have hξ0 : ContDiffAt ℝ 3 (fun z ↦ ξ z 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.contDiffAt.comp x hξ
  have hξ1 : ContDiffAt ℝ 3 (fun z ↦ ξ z 1) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.contDiffAt.comp x hξ
  have hzero_fn : (0 : (Fin 2 → ℝ) → ℝ) = fun _ ↦ 0 := rfl
  have hone_fn : (1 : (Fin 2 → ℝ) → ℝ) = fun _ ↦ 1 := rfl
  have hΩ1 : ex22Omega1 0 ξ = partial2 1 (fun z ↦ ξ z 0) := by
    funext z
    simp [ex22Omega1_apply, hzero_fn]
  have hΩ2 : ex22Omega2 0 ξ = partial2 0 (fun z ↦ ξ z 1) := by
    funext z
    simp [ex22Omega2_apply, hzero_fn]
  have hΩ3 : ex22Omega3 0 0 1 ξ =
      fun z ↦ partial2 0 (fun w ↦ ξ w 0) z + partial2 1 (fun w ↦ ξ w 1) z := by
    funext z
    simp [ex22Omega3_apply, hzero_fn, hone_fn]
  have hξ0_ev : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 (fun w ↦ ξ w 0) z :=
    (hξ0.of_le (by norm_num)).eventually (by norm_num)
  have hξ1_ev : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 (fun w ↦ ξ w 1) z :=
    (hξ1.of_le (by norm_num)).eventually (by norm_num)
  have h0_ev : partial2 0 (partial2 1 (fun z ↦ ξ z 0)) =ᶠ[𝓝 x]
      partial2 1 (partial2 0 (fun z ↦ ξ z 0)) :=
    hξ0_ev.mono fun z hz ↦ partial2_comm hz
  have h1_ev : partial2 1 (partial2 0 (fun z ↦ ξ z 1)) =ᶠ[𝓝 x]
      partial2 0 (partial2 1 (fun z ↦ ξ z 1)) :=
    hξ1_ev.mono fun z hz ↦ (partial2_comm hz).symm
  have h3_ev : partial2 1 (ex22Omega3 0 0 1 ξ) =ᶠ[𝓝 x]
      fun z ↦ partial2 1 (partial2 0 (fun w ↦ ξ w 0)) z +
        partial2 1 (partial2 1 (fun w ↦ ξ w 1)) z := by
    filter_upwards [hξ0_ev, hξ1_ev] with z hz0 hz1
    rw [hΩ3, partial2_add (differentiableAt_partial2 hz0) (differentiableAt_partial2 hz1)]
  have hc00 : ContDiffAt ℝ 2 (partial2 0 (fun z ↦ ξ z 0)) x := contDiffAt_partial2 (n := 2) hξ0
  have hc11 : ContDiffAt ℝ 2 (partial2 1 (fun z ↦ ξ z 1)) x := contDiffAt_partial2 (n := 2) hξ1
  rw [hΩ1, hΩ2, partial2_congr (i := 0) h0_ev, partial2_congr (i := 1) h1_ev,
    partial2_congr (i := 0) h3_ev,
    partial2_add (differentiableAt_partial2 hc00) (differentiableAt_partial2 hc11),
    ← partial2_comm hc11]
  ring

/-! ## Section 3: Gauge Rescaling of `ω³` and Vessiot Structure Constants -/

/-- Gauge rescaling `(ω¹, ω², ω³) ↦ (ω¹, ω², a ω³)` multiplies the third Medolaghi operator
`Ω³` by `a`, leaving the first-order Medolaghi system unchanged for `a ≠ 0`. -/
theorem ex22Omega3_gauge_rescale {ω₁ ω₂ ω₃ : (Fin 2 → ℝ) → ℝ}
    {ξ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {x : Fin 2 → ℝ} (a : ℝ)
    (hω3 : DifferentiableAt ℝ ω₃ x) :
    ex22Omega3 ω₁ ω₂ (fun z ↦ a * ω₃ z) ξ x = a * ex22Omega3 ω₁ ω₂ ω₃ ξ x := by
  simp only [ex22Omega3_apply, partial2_const_mul a hω3]
  ring

/-- For `a ≠ 0`, gauge rescaling `ω³ ↦ a ω³` produces an equivalent third Medolaghi equation. -/
theorem ex22Omega3_gauge_rescale_eq_zero_iff {ω₁ ω₂ ω₃ : (Fin 2 → ℝ) → ℝ}
    {ξ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {x : Fin 2 → ℝ} {a : ℝ} (ha : a ≠ 0)
    (hω3 : DifferentiableAt ℝ ω₃ x) :
    ex22Omega3 ω₁ ω₂ (fun z ↦ a * ω₃ z) ξ x = 0 ↔ ex22Omega3 ω₁ ω₂ ω₃ ξ x = 0 := by
  rw [ex22Omega3_gauge_rescale a hω3, mul_eq_zero]
  simp [ha]

/-- For `a ≠ 0`, gauge rescaling `ω³ ↦ a ω³` preserves all six prolongation relations with
the exact same prolonged components `(ω⁴, …, ω⁹)`. -/
theorem ex22ProlongRelations_gauge_rescale {ω₁ ω₂ ω₃ ω₄ ω₅ ω₆ ω₇ ω₈ ω₉ : (Fin 2 → ℝ) → ℝ}
    {x : Fin 2 → ℝ} {a : ℝ} (ha : a ≠ 0) (hω3 : DifferentiableAt ℝ ω₃ x) :
    Ex22ProlongRelations ω₁ ω₂ (fun z ↦ a * ω₃ z) ω₄ ω₅ ω₆ ω₇ ω₈ ω₉ x ↔
      Ex22ProlongRelations ω₁ ω₂ ω₃ ω₄ ω₅ ω₆ ω₇ ω₈ ω₉ x := by
  simp only [ex22ProlongRelations_iff, partial2_const_mul a hω3]
  have h5 : a * partial2 0 ω₃ x - a * ω₃ x * (ω₄ x + ω₈ x) = 0 ↔
      partial2 0 ω₃ x - ω₃ x * (ω₄ x + ω₈ x) = 0 := by
    rw [show a * partial2 0 ω₃ x - a * ω₃ x * (ω₄ x + ω₈ x) =
        a * (partial2 0 ω₃ x - ω₃ x * (ω₄ x + ω₈ x)) by ring, mul_eq_zero]
    simp [ha]
  have h6 : a * partial2 1 ω₃ x - a * ω₃ x * (ω₅ x + ω₇ x) = 0 ↔
      partial2 1 ω₃ x - ω₃ x * (ω₅ x + ω₇ x) = 0 := by
    rw [show a * partial2 1 ω₃ x - a * ω₃ x * (ω₅ x + ω₇ x) =
        a * (partial2 1 ω₃ x - ω₃ x * (ω₅ x + ω₇ x)) by ring, mul_eq_zero]
    simp [ha]
  tauto

/-- Under gauge rescaling `ω³ ↦ a ω³` (`a ≠ 0`), both Vessiot structure equations transform by
`c ↦ c / a`, preserving vanishing vs. non-vanishing of the structure constant. -/
theorem ex22_vessiot_gauge_rescale {ω₁ ω₂ ω₃ ω₄ ω₅ ω₇ ω₈ : (Fin 2 → ℝ) → ℝ}
    {x : Fin 2 → ℝ} {a c : ℝ} (ha : a ≠ 0) :
    (partial2 1 ω₄ x - partial2 0 ω₅ x = c * (ω₃ x * (1 - ω₁ x * ω₂ x)) ↔
      partial2 1 ω₄ x - partial2 0 ω₅ x = (c / a) * ((a * ω₃ x) * (1 - ω₁ x * ω₂ x))) ∧
    (partial2 0 ω₇ x - partial2 1 ω₈ x = c * (ω₃ x * (1 - ω₁ x * ω₂ x)) ↔
      partial2 0 ω₇ x - partial2 1 ω₈ x = (c / a) * ((a * ω₃ x) * (1 - ω₁ x * ω₂ x))) ∧
    (c = 0 ↔ c / a = 0) ∧ (c ≠ 0 ↔ c / a ≠ 0) := by
  have hscale : (c / a) * ((a * ω₃ x) * (1 - ω₁ x * ω₂ x)) =
      c * (ω₃ x * (1 - ω₁ x * ω₂ x)) := by
    field_simp [ha]
  refine ⟨by rw [hscale], by rw [hscale], ?_, ?_⟩
  · simp [div_eq_zero_iff, ha]
  · simp [div_eq_zero_iff, ha]

/-! ## Section 4: Flat and Diagonal Möbius Specializations -/

/-- Flat specialization `ω = (0, 0, 1)`: all prolonged components vanish uniquely, and both
Vessiot structure equations hold with structure constant `c = 0`. -/
theorem ex22_flat_specialization (x : Fin 2 → ℝ) :
    Ex22ProlongRelations 0 0 1 0 0 0 0 0 0 x ∧
    (∀ ω₄ ω₅ ω₆ ω₇ ω₈ ω₉ : (Fin 2 → ℝ) → ℝ,
      Ex22ProlongRelations 0 0 1 ω₄ ω₅ ω₆ ω₇ ω₈ ω₉ x →
      ω₄ x = 0 ∧ ω₅ x = 0 ∧ ω₆ x = 0 ∧ ω₇ x = 0 ∧ ω₈ x = 0 ∧ ω₉ x = 0) ∧
    partial2 1 (0 : (Fin 2 → ℝ) → ℝ) x - partial2 0 (0 : (Fin 2 → ℝ) → ℝ) x =
      (0 : ℝ) * ((1 : (Fin 2 → ℝ) → ℝ) x * (1 - (0 : (Fin 2 → ℝ) → ℝ) x *
        (0 : (Fin 2 → ℝ) → ℝ) x)) ∧
    partial2 0 (0 : (Fin 2 → ℝ) → ℝ) x - partial2 1 (0 : (Fin 2 → ℝ) → ℝ) x =
      (0 : ℝ) * ((1 : (Fin 2 → ℝ) → ℝ) x * (1 - (0 : (Fin 2 → ℝ) → ℝ) x *
        (0 : (Fin 2 → ℝ) → ℝ) x)) := by
  have h0 : (0 : (Fin 2 → ℝ) → ℝ) = fun _ ↦ 0 := rfl
  have h1 : (1 : (Fin 2 → ℝ) → ℝ) = fun _ ↦ 1 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [ex22ProlongRelations_iff, h0, h1]
  · intro ω₄ ω₅ ω₆ ω₇ ω₈ ω₉ hrel
    have hD : (1 : (Fin 2 → ℝ) → ℝ) x *
        (1 - (0 : (Fin 2 → ℝ) → ℝ) x * (0 : (Fin 2 → ℝ) → ℝ) x) ≠ 0 := by simp
    have hu := ex22_prolong_unique hrel hD
    simp only [h0, h1, partial2_const, zero_mul, sub_zero, add_zero, zero_div, zero_sub,
      mul_zero, div_one] at hu
    rcases hu with ⟨h4, h5, h6, h8, h7, h9⟩
    simp [h4, h5, h6, h7, h8, h9]
  · simp [h0]
  · simp [h0]

/-- Diagonal Möbius transformation `(x₁, x₂) ↦ ((a x₁ + b)/(c x₁ + d), (a x₂ + b)/(c x₂ + d))`.
-/
noncomputable def diagMoebius (a b c d : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(a * x 0 + b) / (c * x 0 + d), (a * x 1 + b) / (c * x 1 + d)]

/-- Definitional unfolding of `diagMoebius`. -/
theorem diagMoebius_def (a b c d : ℝ) :
    diagMoebius a b c d =
      fun x ↦ ![(a * x 0 + b) / (c * x 0 + d), (a * x 1 + b) / (c * x 1 + d)] := by rfl

/-- Pointwise evaluation of `diagMoebius`. -/
@[simp, grind =] theorem diagMoebius_apply (a b c d : ℝ) (x : Fin 2 → ℝ) :
    diagMoebius a b c d x =
      ![(a * x 0 + b) / (c * x 0 + d), (a * x 1 + b) / (c * x 1 + d)] := by rfl

/-- Every non-degenerate diagonal Möbius map `y = diagMoebius a b c d` satisfies the
off-diagonal Möbius Lie form `∂₂ y¹ = 0`, `∂₁ y² = 0`, `y² - y¹ ≠ 0`, and
`(∂₁ y¹ · ∂₂ y²) / (y² - y¹)² = 1 / (x² - x¹)²`. -/
theorem diagMoebius_lie_form {a b c d : ℝ} {x : Fin 2 → ℝ}
    (hdet : a * d - b * c ≠ 0) (hd0 : c * x 0 + d ≠ 0) (hd1 : c * x 1 + d ≠ 0)
    (hne : x 0 ≠ x 1) :
    let y := diagMoebius a b c d
    partial2 1 (fun z ↦ y z 0) x = 0 ∧
    partial2 0 (fun z ↦ y z 1) x = 0 ∧
    y x 1 - y x 0 ≠ 0 ∧
    (partial2 0 (fun z ↦ y z 0) x * partial2 1 (fun z ↦ y z 1) x) /
      (y x 1 - y x 0) ^ 2 = 1 / (x 1 - x 0) ^ 2 := by
  intro y
  have hproj0 : DifferentiableAt ℝ (fun z : Fin 2 → ℝ ↦ z 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).differentiableAt
  have hproj1 : DifferentiableAt ℝ (fun z : Fin 2 → ℝ ↦ z 1) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).differentiableAt
  have hn0 : DifferentiableAt ℝ (fun z : Fin 2 → ℝ ↦ a * z 0 + b) x :=
    (hproj0.const_mul a).add (differentiableAt_const b)
  have hde0 : DifferentiableAt ℝ (fun z : Fin 2 → ℝ ↦ c * z 0 + d) x :=
    (hproj0.const_mul c).add (differentiableAt_const d)
  have hn1 : DifferentiableAt ℝ (fun z : Fin 2 → ℝ ↦ a * z 1 + b) x :=
    (hproj1.const_mul a).add (differentiableAt_const b)
  have hde1 : DifferentiableAt ℝ (fun z : Fin 2 → ℝ ↦ c * z 1 + d) x :=
    (hproj1.const_mul c).add (differentiableAt_const d)
  have hy0_0 : partial2 0 (fun z ↦ y z 0) x = (a * d - b * c) / (c * x 0 + d) ^ 2 := by
    change partial2 0 (fun z ↦ (a * z 0 + b) / (c * z 0 + d)) x = _
    rw [partial2_div hn0 hde0 hd0,
      partial2_add (hproj0.const_mul a) (differentiableAt_const b),
      partial2_add (hproj0.const_mul c) (differentiableAt_const d),
      partial2_const_mul a hproj0, partial2_const_mul c hproj0,
      partial2_proj, partial2_const, partial2_const]
    simp only [↓reduceIte, mul_one, add_zero]
    ring
  have hy0_1 : partial2 1 (fun z ↦ y z 0) x = 0 := by
    change partial2 1 (fun z ↦ (a * z 0 + b) / (c * z 0 + d)) x = 0
    rw [partial2_div hn0 hde0 hd0,
      partial2_add (hproj0.const_mul a) (differentiableAt_const b),
      partial2_add (hproj0.const_mul c) (differentiableAt_const d),
      partial2_const_mul a hproj0, partial2_const_mul c hproj0,
      partial2_proj, partial2_const, partial2_const]
    simp
  have hy1_0 : partial2 0 (fun z ↦ y z 1) x = 0 := by
    change partial2 0 (fun z ↦ (a * z 1 + b) / (c * z 1 + d)) x = 0
    rw [partial2_div hn1 hde1 hd1,
      partial2_add (hproj1.const_mul a) (differentiableAt_const b),
      partial2_add (hproj1.const_mul c) (differentiableAt_const d),
      partial2_const_mul a hproj1, partial2_const_mul c hproj1,
      partial2_proj, partial2_const, partial2_const]
    simp
  have hy1_1 : partial2 1 (fun z ↦ y z 1) x = (a * d - b * c) / (c * x 1 + d) ^ 2 := by
    change partial2 1 (fun z ↦ (a * z 1 + b) / (c * z 1 + d)) x = _
    rw [partial2_div hn1 hde1 hd1,
      partial2_add (hproj1.const_mul a) (differentiableAt_const b),
      partial2_add (hproj1.const_mul c) (differentiableAt_const d),
      partial2_const_mul a hproj1, partial2_const_mul c hproj1,
      partial2_proj, partial2_const, partial2_const]
    simp only [↓reduceIte, mul_one, add_zero]
    ring
  have hdiff : y x 1 - y x 0 =
      (a * d - b * c) * (x 1 - x 0) / ((c * x 0 + d) * (c * x 1 + d)) := by
    simp only [y, diagMoebius_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [div_sub_div _ _ hd1 hd0, div_eq_div_iff (mul_ne_zero hd1 hd0) (mul_ne_zero hd0 hd1)]
    ring
  have hx10 : x 1 - x 0 ≠ 0 := sub_ne_zero.mpr hne.symm
  have hdiff_ne : y x 1 - y x 0 ≠ 0 := by
    rw [hdiff]
    exact div_ne_zero (mul_ne_zero hdet hx10) (mul_ne_zero hd0 hd1)
  refine ⟨hy0_1, hy1_0, hdiff_ne, ?_⟩
  rw [hy0_0, hy1_1, hdiff]
  field_simp [hdet, hd0, hd1, hx10]

/-- Diagonal Möbius section component `ω̄³(x) = 1 / (x² - x¹)²`. -/
noncomputable def moebiusOmega3 (x : Fin 2 → ℝ) : ℝ :=
  1 / (x 1 - x 0) ^ 2

/-- Prolonged diagonal Möbius component `ω̄⁴(x) = 2 / (x² - x¹)`. -/
noncomputable def moebiusOmega4 (x : Fin 2 → ℝ) : ℝ :=
  2 / (x 1 - x 0)

/-- Prolonged diagonal Möbius component `ω̄⁷(x) = -2 / (x² - x¹)`. -/
noncomputable def moebiusOmega7 (x : Fin 2 → ℝ) : ℝ :=
  -2 / (x 1 - x 0)

/-- Pointwise evaluation of `moebiusOmega3`. -/
@[simp, grind =] theorem moebiusOmega3_apply (x : Fin 2 → ℝ) :
    moebiusOmega3 x = 1 / (x 1 - x 0) ^ 2 := by rfl

/-- Pointwise evaluation of `moebiusOmega4`. -/
@[simp, grind =] theorem moebiusOmega4_apply (x : Fin 2 → ℝ) :
    moebiusOmega4 x = 2 / (x 1 - x 0) := by rfl

/-- Pointwise evaluation of `moebiusOmega7`. -/
@[simp, grind =] theorem moebiusOmega7_apply (x : Fin 2 → ℝ) :
    moebiusOmega7 x = -2 / (x 1 - x 0) := by rfl

/-- Diagonal Möbius specialization: for every off-diagonal point `x` (`x 0 ≠ x 1`), the section
`ω̄ = (0, 0, (x² - x¹)⁻²)` with prolonged components `ω̄⁴ = 2 / (x² - x¹)`,
`ω̄⁷ = -2 / (x² - x¹)`, and `ω̄⁵ = ω̄⁶ = ω̄⁸ = ω̄⁹ = 0` satisfies all six prolongation relations
and both Vessiot structure equations with structure constant `c̄ = -2`. -/
theorem ex22_moebius_specialization {x : Fin 2 → ℝ} (hne : x 0 ≠ x 1) :
    Ex22ProlongRelations 0 0 moebiusOmega3 moebiusOmega4 0 0 moebiusOmega7 0 0 x ∧
    partial2 1 moebiusOmega4 x - partial2 0 (fun _ ↦ 0) x =
      (-2) * (moebiusOmega3 x * (1 - 0 * 0)) ∧
    partial2 0 moebiusOmega7 x - partial2 1 (fun _ ↦ 0) x =
      (-2) * (moebiusOmega3 x * (1 - 0 * 0)) := by
  have hx : x 1 - x 0 ≠ 0 := sub_ne_zero.mpr hne.symm
  have hproj0 : DifferentiableAt ℝ (fun z : Fin 2 → ℝ ↦ z 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).differentiableAt
  have hproj1 : DifferentiableAt ℝ (fun z : Fin 2 → ℝ ↦ z 1) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).differentiableAt
  have hu : DifferentiableAt ℝ (fun z : Fin 2 → ℝ ↦ z 1 - z 0) x := hproj1.sub hproj0
  have hu2 : DifferentiableAt ℝ (fun z : Fin 2 → ℝ ↦ (z 1 - z 0) ^ 2) x := by
    simpa [sq] using hu.fun_mul hu
  have hdu0 : partial2 0 (fun z : Fin 2 → ℝ ↦ z 1 - z 0) x = -1 := by
    rw [partial2_sub hproj1 hproj0, partial2_proj, partial2_proj]; simp
  have hdu1 : partial2 1 (fun z : Fin 2 → ℝ ↦ z 1 - z 0) x = 1 := by
    rw [partial2_sub hproj1 hproj0, partial2_proj, partial2_proj]; simp
  have hdu2_0 : partial2 0 (fun z : Fin 2 → ℝ ↦ (z 1 - z 0) ^ 2) x = -2 * (x 1 - x 0) := by
    have hsq : (fun z : Fin 2 → ℝ ↦ (z 1 - z 0) ^ 2) = fun z ↦ (z 1 - z 0) * (z 1 - z 0) := by
      funext z; ring
    rw [hsq, partial2_mul hu hu, hdu0]; ring
  have hdu2_1 : partial2 1 (fun z : Fin 2 → ℝ ↦ (z 1 - z 0) ^ 2) x = 2 * (x 1 - x 0) := by
    have hsq : (fun z : Fin 2 → ℝ ↦ (z 1 - z 0) ^ 2) = fun z ↦ (z 1 - z 0) * (z 1 - z 0) := by
      funext z; ring
    rw [hsq, partial2_mul hu hu, hdu1]; ring
  have hd3_0 : partial2 0 moebiusOmega3 x = 2 / (x 1 - x 0) ^ 3 := by
    change partial2 0 (fun z ↦ (1 : ℝ) / (z 1 - z 0) ^ 2) x = _
    rw [partial2_div (differentiableAt_const 1) hu2 (pow_ne_zero 2 hx),
      partial2_const, hdu2_0]
    field_simp [hx]
    ring
  have hd3_1 : partial2 1 moebiusOmega3 x = -2 / (x 1 - x 0) ^ 3 := by
    change partial2 1 (fun z ↦ (1 : ℝ) / (z 1 - z 0) ^ 2) x = _
    rw [partial2_div (differentiableAt_const 1) hu2 (pow_ne_zero 2 hx),
      partial2_const, hdu2_1]
    field_simp [hx]
    ring
  have hd4_1 : partial2 1 moebiusOmega4 x = -2 / (x 1 - x 0) ^ 2 := by
    change partial2 1 (fun z ↦ (2 : ℝ) / (z 1 - z 0)) x = _
    rw [partial2_div (differentiableAt_const 2) hu hx, partial2_const, hdu1]
    field_simp [hx]
    ring
  have hd7_0 : partial2 0 moebiusOmega7 x = -2 / (x 1 - x 0) ^ 2 := by
    change partial2 0 (fun z ↦ (-2 : ℝ) / (z 1 - z 0)) x = _
    rw [partial2_div (differentiableAt_const (-2)) hu hx, partial2_const, hdu0]
    field_simp [hx]
    ring
  have h0 : (0 : (Fin 2 → ℝ) → ℝ) = fun _ ↦ 0 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [ex22ProlongRelations_iff]
    simp only [h0, partial2_const, zero_mul, sub_zero, add_zero, zero_add, hd3_0, hd3_1,
      moebiusOmega3_apply, moebiusOmega4_apply, moebiusOmega7_apply]
    refine ⟨trivial, trivial, trivial, trivial, ?_, ?_⟩ <;> (field_simp [hx]; ring)
  · rw [hd4_1, partial2_const, moebiusOmega3_apply]; field_simp [hx]; ring
  · rw [hd7_0, partial2_const, moebiusOmega3_apply]; field_simp [hx]; ring

/-! ## Section 5: Non-Solvability of the Equivalence Problem -/

/-- Algebraic Vessiot constant obstruction (`main.tex:167`): at any point `x` with nonvanishing
determinant density `ω₃ x * (1 - ω₁ x * ω₂ x) ≠ 0`, if the Vessiot structure equation holds
simultaneously for `(ω₁, ω₂, ω₃)` with constant `c` and for its gauge rescaling
`(ω₁, ω₂, a * ω₃)` (`a ≠ 0`) with constant `c'`, then `c = a * c'`; in particular, the flat
Vessiot constant `c = 0` cannot match the diagonal Möbius constant `c' = -2`. -/
theorem ex22_vessiot_const_obstruction {ω₁ ω₂ ω₃ ω₄ ω₅ : (Fin 2 → ℝ) → ℝ}
    {x : Fin 2 → ℝ} {a c c' : ℝ} (ha : a ≠ 0)
    (hD : ω₃ x * (1 - ω₁ x * ω₂ x) ≠ 0)
    (hc : partial2 1 ω₄ x - partial2 0 ω₅ x = c * (ω₃ x * (1 - ω₁ x * ω₂ x)))
    (hc' : partial2 1 ω₄ x - partial2 0 ω₅ x =
      c' * ((a * ω₃ x) * (1 - ω₁ x * ω₂ x))) :
    c = a * c' ∧ (c = 0 → c' ≠ -2) := by
  have h1 := ((ex22_vessiot_gauge_rescale (ω₁ := ω₁) (ω₂ := ω₂) (ω₃ := ω₃) (ω₄ := ω₄)
    (ω₅ := ω₅) (ω₇ := ω₄) (ω₈ := ω₅) (x := x) (c := c) ha).1).mp hc
  rw [hc'] at h1
  have hDa : (a * ω₃ x) * (1 - ω₁ x * ω₂ x) ≠ 0 := by
    rw [mul_assoc]; exact mul_ne_zero ha hD
  have hdiv : c / a = c' := mul_right_cancel₀ hDa h1.symm
  have hmul : c = a * c' := by rw [(div_eq_iff ha).mp hdiv, mul_comm]
  refine ⟨hmul, fun hc0 heq ↦ ?_⟩
  rw [hc0, heq] at hmul
  exact ha (by linarith)

/-- For any `C³` separated map `y(x¹, x²) = (f(x¹), g(x²))` with `f'(x¹) ≠ 0` and `g'(x²) ≠ 0`,
the pullback section `ω̄ = (0, 0, f'(x¹) g'(x²))` has unique prolonged components
`ω̄⁴ = f''(x¹) / f'(x¹)`, `ω̄⁷ = g''(x²) / g'(x²)`, and `ω̄⁵ = ω̄⁶ = ω̄⁸ = ω̄⁹ = 0`, satisfying both
Vessiot structure equations with structure constant `0` (hence never `-2`). -/
theorem ex22_pullback_flat_vessiot_zero {f g : ℝ → ℝ} {x : Fin 2 → ℝ}
    (hf : ContDiffAt ℝ 3 f (x 0)) (hg : ContDiffAt ℝ 3 g (x 1))
    (hf' : deriv f (x 0) ≠ 0) (hg' : deriv g (x 1) ≠ 0) :
    let ω₃ : (Fin 2 → ℝ) → ℝ := fun z ↦ deriv f (z 0) * deriv g (z 1)
    let ω₄ : (Fin 2 → ℝ) → ℝ := fun z ↦ deriv (deriv f) (z 0) / deriv f (z 0)
    let ω₇ : (Fin 2 → ℝ) → ℝ := fun z ↦ deriv (deriv g) (z 1) / deriv g (z 1)
    Ex22ProlongRelations 0 0 ω₃ ω₄ 0 0 ω₇ 0 0 x ∧
    partial2 1 ω₄ x - partial2 0 (fun _ ↦ 0) x = (0 : ℝ) * (ω₃ x * (1 - 0 * 0)) ∧
    partial2 0 ω₇ x - partial2 1 (fun _ ↦ 0) x = (0 : ℝ) * (ω₃ x * (1 - 0 * 0)) := by
  intro ω₃ ω₄ ω₇
  have hcf' : ContDiffAt ℝ 2 (deriv f) (x 0) := by
    have h1 : ContDiffAt ℝ 2 (fderiv ℝ f) (x 0) := hf.fderiv_right (by norm_num)
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp (x 0) h1
  have hcg' : ContDiffAt ℝ 2 (deriv g) (x 1) := by
    have h1 : ContDiffAt ℝ 2 (fderiv ℝ g) (x 1) := hg.fderiv_right (by norm_num)
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp (x 1) h1
  have hdf' : DifferentiableAt ℝ (deriv f) (x 0) := hcf'.differentiableAt (by norm_num)
  have hdg' : DifferentiableAt ℝ (deriv g) (x 1) := hcg'.differentiableAt (by norm_num)
  have hdf'' : DifferentiableAt ℝ (deriv (deriv f)) (x 0) := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ (deriv f)) (x 0) := hcf'.fderiv_right (by norm_num)
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp (x 0)
      h1).differentiableAt one_ne_zero
  have hdg'' : DifferentiableAt ℝ (deriv (deriv g)) (x 1) := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ (deriv g)) (x 1) := hcg'.fderiv_right (by norm_num)
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp (x 1)
      h1).differentiableAt one_ne_zero
  have hproj0 : DifferentiableAt ℝ (fun z : Fin 2 → ℝ ↦ z 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).differentiableAt
  have hproj1 : DifferentiableAt ℝ (fun z : Fin 2 → ℝ ↦ z 1) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).differentiableAt
  have hdf0 : DifferentiableAt ℝ (fun z : Fin 2 → ℝ ↦ deriv f (z 0)) x := by
    change DifferentiableAt ℝ (deriv f ∘ fun z : Fin 2 → ℝ ↦ z 0) x
    exact hdf'.comp x hproj0
  have hdg1 : DifferentiableAt ℝ (fun z : Fin 2 → ℝ ↦ deriv g (z 1)) x := by
    change DifferentiableAt ℝ (deriv g ∘ fun z : Fin 2 → ℝ ↦ z 1) x
    exact hdg'.comp x hproj1
  have hpf := partial2_comp_proj0 (deriv f) hdf'
  have hpg := partial2_comp_proj1 (deriv g) hdg'
  have hd3_0 : partial2 0 ω₃ x = deriv (deriv f) (x 0) * deriv g (x 1) := by
    change partial2 0 (fun z ↦ deriv f (z 0) * deriv g (z 1)) x = _
    rw [partial2_mul hdf0 hdg1, hpf.1, hpg.1]
    ring
  have hd3_1 : partial2 1 ω₃ x = deriv f (x 0) * deriv (deriv g) (x 1) := by
    change partial2 1 (fun z ↦ deriv f (z 0) * deriv g (z 1)) x = _
    rw [partial2_mul hdf0 hdg1, hpf.2, hpg.2]
    ring
  have hd4_1 : partial2 1 ω₄ x = 0 :=
    (partial2_comp_proj0 (fun t ↦ deriv (deriv f) t / deriv f t) (hdf''.div hdf' hf')).2
  have hd7_0 : partial2 0 ω₇ x = 0 :=
    (partial2_comp_proj1 (fun t ↦ deriv (deriv g) t / deriv g t) (hdg''.div hdg' hg')).1
  have h0 : (0 : (Fin 2 → ℝ) → ℝ) = fun _ ↦ 0 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [ex22ProlongRelations_iff]
    simp only [h0, partial2_const, zero_mul, sub_zero, add_zero, zero_add, hd3_0, hd3_1,
      ω₃, ω₄, ω₇]
    refine ⟨trivial, trivial, trivial, trivial, ?_, ?_⟩
    · field_simp [hf']; ring
    · field_simp [hg']; ring
  · rw [hd4_1, partial2_const]; ring
  · rw [hd7_0, partial2_const]; ring

/-- Local non-solvability near the diagonal: no map `y` of class `C¹` at a diagonal point
`x₀` (`x₀ 0 = x₀ 1`) can satisfy `∂₁ y¹ · ∂₂ y² = 1 / (x² - x¹)²` at all off-diagonal points
in a neighborhood of `x₀`. -/
theorem ex22_equivalence_no_solution_near_diag {x₀ : Fin 2 → ℝ} (hdiag : x₀ 0 = x₀ 1)
    {U : Set (Fin 2 → ℝ)} (hU : U ∈ 𝓝 x₀) {y : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hy : ContDiffAt ℝ 1 y x₀)
    (heq : ∀ x ∈ U, x 0 ≠ x 1 →
      partial2 0 (fun z ↦ y z 0) x * partial2 1 (fun z ↦ y z 1) x = 1 / (x 1 - x 0) ^ 2) :
    False := by
  let seq : ℕ → Fin 2 → ℝ := fun n ↦ ![x₀ 0, x₀ 1 + (1 : ℝ) / ((n : ℝ) + 1)]
  have hinv_tend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hseq_tend : Tendsto seq atTop (𝓝 x₀) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simp [seq]
    · simpa [seq] using tendsto_const_nhds.add hinv_tend
  have hseq_mem : ∀ᶠ n in atTop, seq n ∈ U := hseq_tend.eventually hU
  have hseq_ne : ∀ n : ℕ, seq n 0 ≠ seq n 1 := by
    intro n h
    simp only [seq, Matrix.cons_val_zero, Matrix.cons_val_one] at h
    have hpos : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    linarith
  have hprod_ev : ∀ᶠ n in atTop,
      (seq n 1 - seq n 0) ^ 2 *
        (partial2 0 (fun z ↦ y z 0) (seq n) * partial2 1 (fun z ↦ y z 1) (seq n)) = 1 := by
    filter_upwards [hseq_mem] with n hn
    have hne := sub_ne_zero.mpr (hseq_ne n).symm
    rw [heq (seq n) hn (hseq_ne n)]
    field_simp [hne]
  have hy0 : ContDiffAt ℝ 1 (fun z ↦ y z 0) x₀ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.contDiffAt.comp x₀ hy
  have hy1 : ContDiffAt ℝ 1 (fun z ↦ y z 1) x₀ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.contDiffAt.comp x₀ hy
  have hc0 : ContinuousAt (partial2 0 (fun z ↦ y z 0)) x₀ :=
    (contDiffAt_partial2 (n := 0) hy0).continuousAt
  have hc1 : ContinuousAt (partial2 1 (fun z ↦ y z 1)) x₀ :=
    (contDiffAt_partial2 (n := 0) hy1).continuousAt
  have hdiff_tend : Tendsto (fun n : ℕ ↦ (seq n 1 - seq n 0) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ seq n 1 - seq n 0) atTop (𝓝 (x₀ 1 - x₀ 0)) :=
      ((tendsto_pi_nhds.mp hseq_tend) 1).sub ((tendsto_pi_nhds.mp hseq_tend) 0)
    simpa [hdiag] using h1.pow 2
  have hlhs_tend : Tendsto (fun n : ℕ ↦
      (seq n 1 - seq n 0) ^ 2 *
        (partial2 0 (fun z ↦ y z 0) (seq n) * partial2 1 (fun z ↦ y z 1) (seq n)))
      atTop (𝓝 0) := by
    simpa using hdiff_tend.mul ((hc0.tendsto.comp hseq_tend).mul (hc1.tendsto.comp hseq_tend))
  have hrhs_tend : Tendsto (fun n : ℕ ↦
      (seq n 1 - seq n 0) ^ 2 *
        (partial2 0 (fun z ↦ y z 0) (seq n) * partial2 1 (fun z ↦ y z 1) (seq n)))
      atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (hprod_ev.mono fun _ h ↦ h.symm)
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hlhs_tend hrhs_tend
  norm_num at h01

private lemma hasDerivAt_pair_left {y : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {u v : ℝ}
    (hy : DifferentiableAt ℝ y ![u, v]) (j : Fin 2) :
    HasDerivAt (fun t : ℝ ↦ y ![t, v] j) (partial2 0 (fun z ↦ y z j) ![u, v]) u := by
  have hvec_eq : (fun t : ℝ ↦ (![t, v] : Fin 2 → ℝ)) =
      fun t : ℝ ↦ t • Pi.single (0 : Fin 2) (1 : ℝ) + ![0, v] := by
    ext t i; fin_cases i <;> simp
  have hvec : HasDerivAt (fun t : ℝ ↦ (![t, v] : Fin 2 → ℝ)) (Pi.single 0 1) u := by
    rw [hvec_eq]
    have hd := ((hasDerivAt_id u).smul_const (Pi.single (0 : Fin 2) (1 : ℝ))).add_const ![0, v]
    rwa [one_smul] at hd
  have hproj : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j) (y ![u, v]) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).hasFDerivAt
  have hcomp := (hproj.comp ![u, v] hy.hasFDerivAt).comp_hasDerivAt u hvec
  rw [partial2_coord_eq_fderiv hy 0 j]
  exact hcomp

private lemma hasDerivAt_pair_right {y : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {u v : ℝ}
    (hy : DifferentiableAt ℝ y ![u, v]) (j : Fin 2) :
    HasDerivAt (fun t : ℝ ↦ y ![u, t] j) (partial2 1 (fun z ↦ y z j) ![u, v]) v := by
  have hvec_eq : (fun t : ℝ ↦ (![u, t] : Fin 2 → ℝ)) =
      fun t : ℝ ↦ t • Pi.single (1 : Fin 2) (1 : ℝ) + ![u, 0] := by
    ext t i; fin_cases i <;> simp
  have hvec : HasDerivAt (fun t : ℝ ↦ (![u, t] : Fin 2 → ℝ)) (Pi.single 1 1) v := by
    rw [hvec_eq]
    have hd := ((hasDerivAt_id v).smul_const (Pi.single (1 : Fin 2) (1 : ℝ))).add_const ![u, 0]
    rwa [one_smul] at hd
  have hproj : HasFDerivAt (fun w : Fin 2 → ℝ ↦ w j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j) (y ![u, v]) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).hasFDerivAt
  have hcomp := (hproj.comp ![u, v] hy.hasFDerivAt).comp_hasDerivAt v hvec
  rw [partial2_coord_eq_fderiv hy 1 j]
  exact hcomp

private lemma no_solution_algebra {d ε : ℝ} (hε_pos : 0 < ε) (hε_d : 4 * ε ≤ |d|)
    (hprod : (1 / d ^ 2) * (1 / d ^ 2) =
      (1 / (d + ε / 2) ^ 2) * (1 / (d - ε / 2) ^ 2)) : False := by
  have hd_sq : (4 * ε) ^ 2 ≤ d ^ 2 := by
    nlinarith [sq_abs d, abs_nonneg d]
  have hd_ne : d ≠ 0 := by
    intro h
    rw [h] at hd_sq
    nlinarith
  have hd_plus_ne : d + ε / 2 ≠ 0 := by
    intro h
    have : d ^ 2 = (ε / 2) ^ 2 := by nlinarith
    nlinarith
  have hd_minus_ne : d - ε / 2 ≠ 0 := by
    intro h
    have : d ^ 2 = (ε / 2) ^ 2 := by nlinarith
    nlinarith
  have hclear : (d + ε / 2) ^ 2 * (d - ε / 2) ^ 2 = d ^ 2 * d ^ 2 := by
    have hmul := congrArg
      (fun t ↦ d ^ 2 * d ^ 2 * ((d + ε / 2) ^ 2 * (d - ε / 2) ^ 2) * t) hprod
    have hL : d ^ 2 * d ^ 2 * ((d + ε / 2) ^ 2 * (d - ε / 2) ^ 2) *
        ((1 / d ^ 2) * (1 / d ^ 2)) = (d + ε / 2) ^ 2 * (d - ε / 2) ^ 2 := by
      rw [show d ^ 2 * d ^ 2 * ((d + ε / 2) ^ 2 * (d - ε / 2) ^ 2) *
          ((1 / d ^ 2) * (1 / d ^ 2)) =
          ((d + ε / 2) ^ 2 * (d - ε / 2) ^ 2) *
          ((d ^ 2 * (1 / d ^ 2)) * (d ^ 2 * (1 / d ^ 2))) by ring,
        mul_one_div_cancel (pow_ne_zero 2 hd_ne), mul_one, mul_one]
    have hR : d ^ 2 * d ^ 2 * ((d + ε / 2) ^ 2 * (d - ε / 2) ^ 2) *
        ((1 / (d + ε / 2) ^ 2) * (1 / (d - ε / 2) ^ 2)) = d ^ 2 * d ^ 2 := by
      rw [show d ^ 2 * d ^ 2 * ((d + ε / 2) ^ 2 * (d - ε / 2) ^ 2) *
          ((1 / (d + ε / 2) ^ 2) * (1 / (d - ε / 2) ^ 2)) =
          (d ^ 2 * d ^ 2) *
          (((d + ε / 2) ^ 2 * (1 / (d + ε / 2) ^ 2)) *
            ((d - ε / 2) ^ 2 * (1 / (d - ε / 2) ^ 2))) by ring,
        mul_one_div_cancel (pow_ne_zero 2 hd_plus_ne),
        mul_one_div_cancel (pow_ne_zero 2 hd_minus_ne), mul_one, mul_one]
    linarith [hmul, hL, hR]
  have hfactor : (ε / 2) ^ 2 * (2 * d ^ 2 - (ε / 2) ^ 2) = 0 := by linarith
  have hpos1 : 0 < (ε / 2) ^ 2 := by positivity
  have hpos2 : 0 < 2 * d ^ 2 - (ε / 2) ^ 2 := by nlinarith
  nlinarith

/-- Non-solvability of the equivalence problem on any nonempty open off-diagonal domain:
there is no map `y` differentiable on a nonempty open set `U ⊆ {x | x 0 ≠ x 1}` satisfying
`∂₂ y¹ = 0`, `∂₁ y² = 0`, and `∂₁ y¹ · ∂₂ y² = 1 / (x² - x¹)²` on `U`. -/
theorem ex22_equivalence_no_solution_on_open {U : Set (Fin 2 → ℝ)}
    (hUo : IsOpen U) (hUne : U.Nonempty) (hUsub : U ⊆ {x : Fin 2 → ℝ | x 0 ≠ x 1})
    {y : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hy : ∀ x ∈ U, DifferentiableAt ℝ y x)
    (heq : ∀ x ∈ U,
      partial2 1 (fun z ↦ y z 0) x = 0 ∧
      partial2 0 (fun z ↦ y z 1) x = 0 ∧
      partial2 0 (fun z ↦ y z 0) x * partial2 1 (fun z ↦ y z 1) x = 1 / (x 1 - x 0) ^ 2) :
    False := by
  obtain ⟨x₀, hx₀⟩ := hUne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hUo x₀ hx₀
  have hd_ne : x₀ 1 - x₀ 0 ≠ 0 := sub_ne_zero.mpr (hUsub hx₀).symm
  have hd_abs_pos : 0 < |x₀ 1 - x₀ 0| := abs_pos.mpr hd_ne
  set ε : ℝ := min (r / 2) (|x₀ 1 - x₀ 0| / 4)
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
  have hε_r : ε < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_d : 4 * ε ≤ |x₀ 1 - x₀ 0| := by
    have := min_le_right (r / 2) (|x₀ 1 - x₀ 0| / 4)
    linarith
  set I₀ : Set ℝ := Set.Ioo (x₀ 0 - ε) (x₀ 0 + ε)
  set I₁ : Set ℝ := Set.Ioo (x₀ 1 - ε) (x₀ 1 + ε)
  have hbox_mem : ∀ u ∈ I₀, ∀ v ∈ I₁, (![u, v] : Fin 2 → ℝ) ∈ U := by
    intro u hu v hv
    simp only [I₀, I₁, Set.mem_Ioo] at hu hv
    apply hr_sub
    rw [Metric.mem_ball, dist_pi_lt_iff hr_pos]
    intro i
    rcases i with ⟨_ | _ | k, hk⟩
    · rw [Real.dist_eq, abs_lt]
      change -r < (![u, v] : Fin 2 → ℝ) 0 - x₀ 0 ∧ (![u, v] : Fin 2 → ℝ) 0 - x₀ 0 < r
      dsimp; constructor <;> linarith [hu.1, hu.2, hε_r]
    · rw [Real.dist_eq, abs_lt]
      change -r < (![u, v] : Fin 2 → ℝ) 1 - x₀ 1 ∧ (![u, v] : Fin 2 → ℝ) 1 - x₀ 1 < r
      dsimp; constructor <;> linarith [hv.1, hv.2, hε_r]
    · omega
  have hy0_indep : ∀ u ∈ I₀, ∀ v₁ ∈ I₁, ∀ v₂ ∈ I₁, y ![u, v₁] 0 = y ![u, v₂] 0 := by
    intro u hu v₁ hv₁ v₂ hv₂
    have hdiff : DifferentiableOn ℝ (fun s ↦ y ![u, s] 0) I₁ := fun t ht ↦
      (hasDerivAt_pair_right (hy _ (hbox_mem u hu t ht)) 0).differentiableAt.differentiableWithinAt
    have hderiv0 : Set.EqOn (deriv fun s ↦ y ![u, s] 0) 0 I₁ := fun t ht ↦ by
      rw [Pi.zero_apply, (hasDerivAt_pair_right (hy _ (hbox_mem u hu t ht)) 0).deriv]
      exact (heq _ (hbox_mem u hu t ht)).1
    obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff hderiv0
    rw [hc v₁ hv₁, hc v₂ hv₂]
  have hy1_indep : ∀ u₁ ∈ I₀, ∀ u₂ ∈ I₀, ∀ v ∈ I₁, y ![u₁, v] 1 = y ![u₂, v] 1 := by
    intro u₁ hu₁ u₂ hu₂ v hv
    have hdiff : DifferentiableOn ℝ (fun s ↦ y ![s, v] 1) I₀ := fun t ht ↦
      (hasDerivAt_pair_left (hy _ (hbox_mem t ht v hv)) 1).differentiableAt.differentiableWithinAt
    have hderiv0 : Set.EqOn (deriv fun s ↦ y ![s, v] 1) 0 I₀ := fun t ht ↦ by
      rw [Pi.zero_apply, (hasDerivAt_pair_left (hy _ (hbox_mem t ht v hv)) 1).deriv]
      exact (heq _ (hbox_mem t ht v hv)).2.1
    obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff hderiv0
    rw [hc u₁ hu₁, hc u₂ hu₂]
  have hdy0_indep : ∀ u ∈ I₀, ∀ v₁ ∈ I₁, ∀ v₂ ∈ I₁,
      partial2 0 (fun z ↦ y z 0) ![u, v₁] = partial2 0 (fun z ↦ y z 0) ![u, v₂] := by
    intro u hu v₁ hv₁ v₂ hv₂
    have hev : (fun t ↦ y ![t, v₁] 0) =ᶠ[𝓝 u] (fun t ↦ y ![t, v₂] 0) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hu) fun t ht ↦ hy0_indep t ht v₁ hv₁ v₂ hv₂
    rw [← (hasDerivAt_pair_left (hy _ (hbox_mem u hu v₁ hv₁)) 0).deriv,
      ← (hasDerivAt_pair_left (hy _ (hbox_mem u hu v₂ hv₂)) 0).deriv]
    exact hev.deriv_eq
  have hdy1_indep : ∀ u₁ ∈ I₀, ∀ u₂ ∈ I₀, ∀ v ∈ I₁,
      partial2 1 (fun z ↦ y z 1) ![u₁, v] = partial2 1 (fun z ↦ y z 1) ![u₂, v] := by
    intro u₁ hu₁ u₂ hu₂ v hv
    have hev : (fun t ↦ y ![u₁, t] 1) =ᶠ[𝓝 v] (fun t ↦ y ![u₂, t] 1) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hv) fun t ht ↦ hy1_indep u₁ hu₁ u₂ hu₂ t ht
    rw [← (hasDerivAt_pair_right (hy _ (hbox_mem u₁ hu₁ v hv)) 1).deriv,
      ← (hasDerivAt_pair_right (hy _ (hbox_mem u₂ hu₂ v hv)) 1).deriv]
    exact hev.deriv_eq
  set u₁ : ℝ := x₀ 0
  set u₂ : ℝ := x₀ 0 + ε / 2
  set v₁ : ℝ := x₀ 1
  set v₂ : ℝ := x₀ 1 + ε / 2
  have hu₁ : u₁ ∈ I₀ := by simp only [I₀, Set.mem_Ioo, u₁]; constructor <;> linarith
  have hu₂ : u₂ ∈ I₀ := by simp only [I₀, Set.mem_Ioo, u₂]; constructor <;> linarith
  have hv₁ : v₁ ∈ I₁ := by simp only [I₁, Set.mem_Ioo, v₁]; constructor <;> linarith
  have hv₂ : v₂ ∈ I₁ := by simp only [I₁, Set.mem_Ioo, v₂]; constructor <;> linarith
  have he11 := (heq _ (hbox_mem u₁ hu₁ v₁ hv₁)).2.2
  have he22 := (heq _ (hbox_mem u₂ hu₂ v₂ hv₂)).2.2
  have he12 := (heq _ (hbox_mem u₁ hu₁ v₂ hv₂)).2.2
  have he21 := (heq _ (hbox_mem u₂ hu₂ v₁ hv₁)).2.2
  rw [hdy0_indep u₁ hu₁ v₂ hv₂ v₁ hv₁] at he12
  rw [hdy1_indep u₂ hu₂ u₁ hu₁ v₁ hv₁] at he21
  rw [hdy0_indep u₂ hu₂ v₂ hv₂ v₁ hv₁, hdy1_indep u₂ hu₂ u₁ hu₁ v₂ hv₂] at he22
  have hv0 : ∀ a b : ℝ, (![a, b] : Fin 2 → ℝ) 0 = a := fun _ _ ↦ rfl
  have hv1 : ∀ a b : ℝ, (![a, b] : Fin 2 → ℝ) 1 = b := fun _ _ ↦ rfl
  rw [hv0, hv1] at he11 he22 he12 he21
  have hprod : (1 / (v₁ - u₁) ^ 2) * (1 / (v₂ - u₂) ^ 2) =
      (1 / (v₂ - u₁) ^ 2) * (1 / (v₁ - u₂) ^ 2) := by
    rw [← he11, ← he22, ← he12, ← he21]
    ring
  let d : ℝ := x₀ 1 - x₀ 0
  have hv1u1 : v₁ - u₁ = d := rfl
  have hv2u2 : v₂ - u₂ = d := by dsimp only [v₂, u₂, d]; ring
  have hv2u1 : v₂ - u₁ = d + ε / 2 := by dsimp only [v₂, u₁, d]; ring
  have hv1u2 : v₁ - u₂ = d - ε / 2 := by dsimp only [v₁, u₂, d]; ring
  rw [hv1u1, hv2u2, hv2u1, hv1u2] at hprod
  change 4 * ε ≤ |d| at hε_d
  exact no_solution_algebra hε_pos hε_d hprod

end Papers.arxiv_2105_15126
