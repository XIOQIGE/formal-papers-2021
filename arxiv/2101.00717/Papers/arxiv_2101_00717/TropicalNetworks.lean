module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ozgur Ceyhan, "Algorithmic Complexities in
   Backpropagation and Tropical Neural Networks", arXiv:2101.00717,
   https://arxiv.org/abs/2101.00717. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Tropical.MaslovDequantization

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tropical Semirings, Tropical ReLU Degeneration, and Universal Approximation

This module formalizes Section 3 (`§3.1`–`§3.5`, including Proposition 3.5.1 `\label{prop:star}`)
of `arXiv:2101.00717` under standard Lean axioms:

* **Section 3.1 (`\eqref{eqn_tropical}`, `main.tex:267-303`)**: Maslov dequantization family `S_ħ`,
  semiring isomorphism `D_ħ : ℝ≥0 ≃+* MaslovSemiring ħ hħ`, Maslov limit `a ⊕_ħ b → max a b` as
  `ħ → +∞` (`maslov_dequantization_limit`), tropical division `a ⊗_∞ (-b) = a - b`, idempotency
  `x ⊕_∞ x = x`, and impossibility of tropical subtraction (`x ≠ -∞`).
* **Section 3.2 (`\eqref{eqn_variety}`, `main.tex:305-332`)**: Multivariate tropical polynomial
  evaluation (`tropical_polynomial_eval_eq`), equivalence of the tropical corner locus with
  failure of local affine-linearity (`tropical_cornerLocus_iff_not_locallyAffineLinear`), and a
  concrete 3-monomial counterexample (`nonmaximal_equal_monomials_locallyAffineLinear`) showing
  that non-maximal pairwise monomial equality can hold at points where `P^{tr}` is locally
  affine-linear (`## Formalization Notes`).
* **Section 3.3 (`\eqref{eqn_relu}`, `\eqref{eqn_tropical_unit}`, `main.tex:343-367`)**: ReLU unit
  `σ(x) = max(0, b + ∑ a_i x_i)` and exact Maslov log-log degeneration limit
  `lim_{ħ → +∞} log_ħ (ħ^β + ∑_{i=1}^k ħ^{α_i} ħ^{x_i}) = max(β, max_i (α_i + x_i)) = σ^{tr}(x)`.
* **Sections 3.4–3.5 (`\eqref{eqn_onelayer}`, Proposition 3.5.1 `\label{prop:star}`,
  `main.tex:373-425`)**: Multilayered feedforward neural networks of arbitrary hidden depth `L ≥ 1`
  using the tropical unit `σ^{tr}` as hidden-layer activation (with zero multiplications in hidden
  layers and linear output readout as in `\eqref{eqn_onelayer}`), proved to uniformly approximate
  every continuous function (and in particular every continuous piecewise smooth function) on every
  compact domain `Ω ⊆ ℝ^n`. Also proves a sharpness theorem showing pure subtraction-free
  compositions of `σ^{tr}` alone are coordinatewise monotone and cannot approximate decreasing
  functions.
-/

public section

set_option linter.style.longFile 1700

namespace Papers.arxiv_2101_00717

open Filter Set PaperLib
open scoped Topology NNReal PaperLib.Tropical

/-! ### Section 3.1: Maslov dequantization and tropical semiring properties -/

section Section3_1

/-- Recall of the Maslov dequantization semiring isomorphism `D_ħ : ℝ≥0 ≃+* MaslovSemiring ħ hħ`
for `1 < ħ` (`main.tex:287-291`; domain `ℝ≥0` per Viro [Vi01],
  noted in `## Formalization Notes`). -/
noncomputable abbrev maslovDequantizationIso (ħ : ℝ) (hħ : 1 < ħ) :
    ℝ≥0 ≃+* PaperLib.Tropical.MaslovSemiring ħ hħ :=
  PaperLib.Tropical.maslovRingEquiv ħ hħ

/-- Maslov dequantization limit `\eqref{eqn_tropical}` (`main.tex:275-280`): for all `a, b : ℝ`,
`log_ħ (ħ^a + ħ^b) → max a b` as `ħ → +∞`. -/
theorem maslov_dequantization_limit (a b : ℝ) :
    Tendsto (fun ħ : ℝ ↦ Real.logb ħ (ħ ^ a + ħ ^ b)) atTop (𝓝 (max a b)) :=
  PaperLib.Tropical.tendsto_logb_add_rpow_atTop a b

/-- In `MaxTropical (WithBot ℝ)` (`S_∞`), additive zero is `⊥` (`-∞`), multiplicative unit is
`trop 0`, tropical division on finite reals is `a - b`, addition is idempotent `x + x = x`, and no
`x ≠ 0` admits an additive inverse (`main.tex:298-302`). -/
theorem tropical_semiring_properties (a b : ℝ) (x : MaxTropical (WithBot ℝ)) (hx : x ≠ 0) :
    MaxTropical.untrop (0 : MaxTropical (WithBot ℝ)) = ⊥ ∧
    MaxTropical.untrop (1 : MaxTropical (WithBot ℝ)) = (0 : ℝ) ∧
    MaxTropical.trop (a : WithBot ℝ) * MaxTropical.trop ((-b : ℝ) : WithBot ℝ) =
      MaxTropical.trop ((a - b : ℝ) : WithBot ℝ) ∧
    x + x = x ∧
    ¬ ∃ y : MaxTropical (WithBot ℝ), x + y = 0 := by
  refine ⟨rfl, rfl, ?_, MaxTropical.add_self x,
    PaperLib.Tropical.not_exists_add_eq_zero_maxTropical hx⟩
  apply MaxTropical.untrop_injective
  simp [sub_eq_add_neg, WithBot.coe_add]

/-- On `WithBot ℝ` equipped with ordinary addition `+` (`⊥ + _ = ⊥`), `(WithBot ℝ, *, +)` is not
isomorphic as a semiring to `MaslovSemiring ħ hħ` because `1 + (-1) = 0` in `ℝ` whereas
`MaslovSemiring ħ hħ` has no nonzero additive inverses (`## Formalization Notes` on
`main.tex:289`). -/
theorem maslovSemiring_add_eq_zero_iff (ħ : ℝ) (hħ : 1 < ħ)
    (x y : PaperLib.Tropical.MaslovSemiring ħ hħ) :
    x + y = 0 ↔ x = 0 ∧ y = 0 := by
  let e := (maslovDequantizationIso ħ hħ).symm
  have h1 : x + y = 0 ↔ e (x + y) = e 0 := e.injective.eq_iff.symm
  rw [h1, map_add, map_zero, add_eq_zero, ← map_zero e, e.injective.eq_iff, e.injective.eq_iff]

end Section3_1

/-! ### Section 3.2: Tropical polynomials and the corner locus -/

section Section3_2

/-- Recall of multivariate tropical polynomial evaluation `\eqref{eqn_variety}` (`main.tex:313-317`)
and its equivalence with semiring evaluation in `MaxTropical (WithBot ℝ)`. -/
theorem tropical_polynomial_eval_eq {n : ℕ} (V : Finset (Fin n → ℕ))
    (a : (Fin n → ℕ) → WithBot ℝ) (x : Fin n → ℝ) :
    MaxTropical.trop (PaperLib.Tropical.evalTropicalPoly V a x) =
      ∑ m ∈ V, MaxTropical.trop (a m) * ∏ i : Fin n, MaxTropical.trop (x i : WithBot ℝ) ^ m i :=
  PaperLib.Tropical.trop_evalTropicalPoly_eq_sum V a x

/-- Recall of the corner-locus characterization (`main.tex:329-331`): the tropical corner locus
(where `P^{tr}(x) = -∞` or the maximum is attained at two distinct exponents in `V`) coincides with
the set of points where `P^{tr}` is not locally affine-linear. -/
theorem tropical_cornerLocus_iff_not_locallyAffineLinear {n : ℕ} (V : Finset (Fin n → ℕ))
    (a : (Fin n → ℕ) → WithBot ℝ) (x : Fin n → ℝ) :
    x ∈ PaperLib.Tropical.tropicalCornerLocus V a ↔
      ¬ PaperLib.Tropical.IsLocallyAffineLinearAt (PaperLib.Tropical.evalTropicalPoly V a) x :=
  PaperLib.Tropical.mem_tropicalCornerLocus_iff_not_isLocallyAffineLinearAt V a x

/-- Concrete 1D 3-monomial counterexample (`P^{tr}(x) = max(0, x, 2 + 2x)` at `x = 0`) showing that
two distinct monomials (`i = 0` and `j = 1`) can take equal values at `x` while a third monomial
(`k = 2`) strictly dominates them, so `P^{tr}` is locally affine-linear at `x` and `x` is not in
the corner locus (`## Formalization Notes` on `main.tex:322-331`). -/
theorem nonmaximal_equal_monomials_locallyAffineLinear :
    let m₀ : Fin 1 → ℕ := fun _ ↦ 0
    let m₁ : Fin 1 → ℕ := fun _ ↦ 1
    let m₂ : Fin 1 → ℕ := fun _ ↦ 2
    let V : Finset (Fin 1 → ℕ) := {m₀, m₁, m₂}
    let a : (Fin 1 → ℕ) → WithBot ℝ :=
      fun m ↦ if m = m₂ then ((2 : ℝ) : WithBot ℝ) else ((0 : ℝ) : WithBot ℝ)
    let x₀ : Fin 1 → ℝ := fun _ ↦ 0
    m₀ ∈ V ∧ m₁ ∈ V ∧ m₀ ≠ m₁ ∧
      a m₀ + ((∑ i, (m₀ i : ℝ) * x₀ i : ℝ) : WithBot ℝ) =
        a m₁ + ((∑ i, (m₁ i : ℝ) * x₀ i : ℝ) : WithBot ℝ) ∧
      PaperLib.Tropical.IsLocallyAffineLinearAt (PaperLib.Tropical.evalTropicalPoly V a) x₀ ∧
      x₀ ∉ PaperLib.Tropical.tropicalCornerLocus V a := by
  dsimp only
  let m₀ : Fin 1 → ℕ := fun _ ↦ 0
  let m₁ : Fin 1 → ℕ := fun _ ↦ 1
  let m₂ : Fin 1 → ℕ := fun _ ↦ 2
  let V : Finset (Fin 1 → ℕ) := {m₀, m₁, m₂}
  let a : (Fin 1 → ℕ) → WithBot ℝ :=
    fun m ↦ if m = m₂ then ((2 : ℝ) : WithBot ℝ) else ((0 : ℝ) : WithBot ℝ)
  let x₀ : Fin 1 → ℝ := fun _ ↦ 0
  have h01 : m₀ ≠ m₁ := fun h ↦ by simpa [m₀, m₁] using congr_fun h 0
  have h02 : m₀ ≠ m₂ := fun h ↦ by simpa [m₀, m₂] using congr_fun h 0
  have h12 : m₁ ≠ m₂ := fun h ↦ by simpa [m₁, m₂] using congr_fun h 0
  have haff : PaperLib.Tropical.IsLocallyAffineLinearAt
      (PaperLib.Tropical.evalTropicalPoly V a) x₀ := by
    refine ⟨2, fun _ ↦ 2, ?_⟩
    have hopen : IsOpen {y : Fin 1 → ℝ | (-1 : ℝ) < y 0} :=
      isOpen_lt continuous_const (continuous_apply 0)
    have hmem : x₀ ∈ {y : Fin 1 → ℝ | (-1 : ℝ) < y 0} := by simp [x₀]
    refine Filter.Eventually.mono (hopen.mem_nhds hmem) fun y hy ↦ ?_
    rw [Fin.sum_univ_one]
    apply le_antisymm
    · refine Finset.sup_le fun m hm ↦ ?_
      simp only [V, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · simp only [a, h02, ↓reduceIte, m₀, Nat.cast_zero, zero_mul, Finset.sum_const_zero,
          WithBot.coe_zero, add_zero]
        exact WithBot.coe_le_coe.mpr (by linarith [show (-1 : ℝ) < y 0 from hy])
      · simp only [a, h12, ↓reduceIte, m₁, Nat.cast_one, one_mul, Fin.sum_univ_one]
        exact WithBot.coe_le_coe.mpr (by linarith [show (-1 : ℝ) < y 0 from hy])
      · simp [a, m₂, WithBot.coe_add]
    · have hm₂V : m₂ ∈ V := by simp [V]
      calc
        ((2 + 2 * y 0 : ℝ) : WithBot ℝ) =
            a m₂ + ((∑ i : Fin 1, (m₂ i : ℝ) * y i : ℝ) : WithBot ℝ) := by
          simp [a, m₂, WithBot.coe_add]
        _ ≤ PaperLib.Tropical.evalTropicalPoly V a y :=
          Finset.le_sup
            (f := fun m : Fin 1 → ℕ ↦ a m + ((∑ i : Fin 1, (m i : ℝ) * y i : ℝ) : WithBot ℝ))
            hm₂V
  refine ⟨by simp, by simp, h01, ?_, haff, ?_⟩
  · have hne1 : (fun _ : Fin 1 ↦ 0) ≠ (fun _ : Fin 1 ↦ 2) := h02
    have hne2 : (fun _ : Fin 1 ↦ 1) ≠ (fun _ : Fin 1 ↦ 2) := h12
    simp [hne1, hne2]
  · rw [PaperLib.Tropical.mem_tropicalCornerLocus_iff_not_isLocallyAffineLinearAt]
    exact not_not.mpr haff

end Section3_2

/-! ### Section 3.3: Rectified linear unit (ReLU) and its tropical degeneration -/

section Section3_3

/-- Classical rectified linear unit (ReLU) `\eqref{eqn_relu}` (`main.tex:346-350`):
`σ(x) = max(0, b + ∑_{i=1}^n a_i x_i)`. -/
def reluUnit {n : ℕ} (b : ℝ) (a x : Fin n → ℝ) : ℝ :=
  max 0 (b + ∑ i : Fin n, a i * x i)

/-- Tropical unit `\eqref{eqn_tropical_unit}` (`main.tex:363-365`):
`σ^{tr}(x) = max(b, max_{i=1,…,k} (a_i + x_i))`. -/
def tropicalUnit {k : ℕ} (b : ℝ) (a x : Fin k → ℝ) : ℝ :=
  (Finset.univ : Finset (Option (Fin k))).sup' ⟨none, Finset.mem_univ none⟩ fun o ↦
    match o with
    | none => b
    | some i => a i + x i

theorem le_tropicalUnit_bias {k : ℕ} (b : ℝ) (a x : Fin k → ℝ) :
    b ≤ tropicalUnit b a x := by
  exact Finset.le_sup'
    (f := fun o : Option (Fin k) ↦ match o with | none => b | some i => a i + x i)
    (Finset.mem_univ (none : Option (Fin k)))

theorem le_tropicalUnit_coord {k : ℕ} (b : ℝ) (a x : Fin k → ℝ) (i : Fin k) :
    a i + x i ≤ tropicalUnit b a x := by
  exact Finset.le_sup'
    (f := fun o : Option (Fin k) ↦ match o with | none => b | some i => a i + x i)
    (Finset.mem_univ (some i))

theorem tropicalUnit_le_iff {k : ℕ} {b c : ℝ} {a x : Fin k → ℝ} :
    tropicalUnit b a x ≤ c ↔ b ≤ c ∧ ∀ i : Fin k, a i + x i ≤ c := by
  constructor
  · intro h
    exact ⟨le_trans (le_tropicalUnit_bias b a x) h,
      fun i ↦ le_trans (le_tropicalUnit_coord b a x i) h⟩
  · rintro ⟨hb, ha⟩
    refine Finset.sup'_le _ _ fun o _ ↦ ?_
    cases o with
    | none => exact hb
    | some i => exact ha i

@[simp]
theorem tropicalUnit_zero_dim (b : ℝ) (a x : Fin 0 → ℝ) :
    tropicalUnit b a x = b := by
  apply le_antisymm
  · rw [tropicalUnit_le_iff]
    exact ⟨le_rfl, fun i ↦ i.elim0⟩
  · exact le_tropicalUnit_bias b a x

@[fun_prop]
theorem continuous_tropicalUnit {k : ℕ} (b : ℝ) (a : Fin k → ℝ) :
    Continuous (tropicalUnit b a) := by
  let f : Option (Fin k) → (Fin k → ℝ) → ℝ := fun o x ↦
    match o with
    | none => b
    | some i => a i + x i
  have heq : tropicalUnit b a = fun x : Fin k → ℝ ↦
      (Finset.univ : Finset (Option (Fin k))).sup' ⟨none, Finset.mem_univ none⟩ (f · x) := by
    ext x
    rfl
  rw [heq]
  refine Continuous.finset_sup'_apply _ fun o _ ↦ ?_
  cases o with
  | none => exact continuous_const
  | some i => exact continuous_const.add (continuous_apply i)

/-- Tropical degeneration of ReLU on logarithmic paper (`main.tex:358-365`,
`\eqref{eqn_tropical_unit}`): as `ħ → +∞`,
`log_ħ (∑_{i=1}^k ħ^{α_i} ħ^{u_i} + ħ^β) → σ^{tr}(β, α, u)`. -/
theorem tendsto_relu_log_degeneration {k : ℕ} (β : ℝ) (α u : Fin k → ℝ) :
    Tendsto (fun ħ : ℝ ↦ Real.logb ħ ((∑ i : Fin k, ħ ^ α i * ħ ^ u i) + ħ ^ β))
      atTop (𝓝 (tropicalUnit β α u)) := by
  let w : Option (Fin k) → ℝ := fun o ↦ match o with | none => β | some i => α i + u i
  have hlim := PaperLib.Tropical.tendsto_logb_sum_rpow_atTop
    (s := (Finset.univ : Finset (Option (Fin k)))) ⟨none, Finset.mem_univ none⟩ w
  have heq : ∀ᶠ ħ : ℝ in atTop,
      Real.logb ħ (∑ o : Option (Fin k), ħ ^ w o) =
        Real.logb ħ ((∑ i : Fin k, ħ ^ α i * ħ ^ u i) + ħ ^ β) := by
    refine (eventually_gt_atTop (0 : ℝ)).mono fun ħ hħ ↦ ?_
    congr 1
    rw [Fintype.sum_option]
    have hsum : (∑ i : Fin k, ħ ^ (α i + u i)) = ∑ i : Fin k, ħ ^ α i * ħ ^ u i :=
      Finset.sum_congr rfl fun i _ ↦ Real.rpow_add hħ (α i) (u i)
    dsimp only [w]
    rw [hsum, add_comm]
  exact hlim.congr' heq

end Section3_3

/-! ### Sections 3.4–3.5: Multilayered tropical neural networks and Proposition 3.5.1 -/

section Section3_5

/-- A single hidden layer of `outDim` tropical units `\eqref{eqn_tropical_unit}` taking `inDim`
inputs (`z ↦ (r ↦ σ^{tr}(b_r, a_r, z))`, using zero multiplications). -/
structure TropicalLayer (inDim outDim : ℕ) where
  /-- Threshold / bias parameter `b_r` for each tropical neuron `r`. -/
  bias : Fin outDim → ℝ
  /-- Additive shift weights `a_{r, i}` for each tropical neuron `r` and input `i`. -/
  shift : Fin outDim → Fin inDim → ℝ

/-- Evaluates a `TropicalLayer` at `x : Fin inDim → ℝ`. -/
def TropicalLayer.eval {inDim outDim : ℕ} (layer : TropicalLayer inDim outDim)
    (x : Fin inDim → ℝ) : Fin outDim → ℝ :=
  fun r ↦ tropicalUnit (layer.bias r) (layer.shift r) x

/-- Sequence of pure tropical hidden layers across widths `widths : List ℕ`. -/
inductive TropicalHiddenStack : ℕ → List ℕ → ℕ → Type
  | single {inDim outDim : ℕ} (layer : TropicalLayer inDim outDim) :
      TropicalHiddenStack inDim [outDim] outDim
  | cons {inDim midDim outDim : ℕ} {restWidths : List ℕ}
      (layer : TropicalLayer inDim midDim)
      (rest : TropicalHiddenStack midDim restWidths outDim) :
      TropicalHiddenStack inDim (midDim :: restWidths) outDim

/-- Evaluates a `TropicalHiddenStack` at `x : Fin inDim → ℝ`. -/
def TropicalHiddenStack.eval {inDim outDim : ℕ} {widths : List ℕ} :
    TropicalHiddenStack inDim widths outDim → (Fin inDim → ℝ) → (Fin outDim → ℝ)
  | .single layer, x => layer.eval x
  | .cons layer rest, x => rest.eval (layer.eval x)

/-- Multilayered feedforward neural network with hidden layers of widths `widths` (`L ≥ 1` hidden
layers) using tropical unit `σ^{tr}` in `\eqref{eqn_tropical_unit}` as activation function and a
linear output layer `\eqref{eqn_onelayer}` (`main.tex:380-384, 416-420`). -/
structure TropicalFeedforwardNet (inDim : ℕ) (widths : List ℕ) where
  /-- Width of the final hidden layer. -/
  lastWidth : ℕ
  /-- Stack of pure tropical hidden layers (zero multiplications in hidden layers). -/
  hidden : TropicalHiddenStack inDim widths lastWidth
  /-- Output linear combination weights `β_i` (`\eqref{eqn_onelayer}`). -/
  outWeight : Fin lastWidth → ℝ

/-- Evaluates a `TropicalFeedforwardNet` at `x : Fin inDim → ℝ`. -/
def TropicalFeedforwardNet.eval {inDim : ℕ} {widths : List ℕ}
    (net : TropicalFeedforwardNet inDim widths) (x : Fin inDim → ℝ) : ℝ :=
  ∑ r : Fin net.lastWidth, net.outWeight r * net.hidden.eval x r

@[fun_prop]
theorem continuous_tropicalHiddenStack_eval {inDim outDim : ℕ} {widths : List ℕ}
    (stack : TropicalHiddenStack inDim widths outDim) :
    Continuous stack.eval := by
  induction stack with
  | single layer =>
    exact continuous_pi fun r ↦ continuous_tropicalUnit (layer.bias r) (layer.shift r)
  | cons layer rest ih =>
    have hlayer : Continuous layer.eval :=
      continuous_pi fun r ↦ continuous_tropicalUnit (layer.bias r) (layer.shift r)
    exact ih.comp hlayer

@[fun_prop]
theorem continuous_tropicalFeedforwardNet_eval {inDim : ℕ} {widths : List ℕ}
    (net : TropicalFeedforwardNet inDim widths) :
    Continuous net.eval := by
  unfold TropicalFeedforwardNet.eval
  have hgen : ∀ s : Finset (Fin net.lastWidth),
      Continuous (fun x : Fin inDim → ℝ ↦ ∑ r ∈ s, net.outWeight r * net.hidden.eval x r) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert r s hr ih =>
      have heq : (fun x ↦ ∑ q ∈ insert r s, net.outWeight q * net.hidden.eval x q) =
          fun x ↦ net.outWeight r * net.hidden.eval x r +
            ∑ q ∈ s, net.outWeight q * net.hidden.eval x q := by
        ext x; exact Finset.sum_insert hr
      rw [heq]
      exact (continuous_const.mul
        ((continuous_apply r).comp (continuous_tropicalHiddenStack_eval net.hidden))).add ih
  exact hgen Finset.univ

/-! #### Distributive-lattice inclusion-exclusion and Choquet grid partition of unity -/

private lemma min_eq_sum_nonempty_powerset_max :
    ∀ (d : ℕ) (y : Fin (d + 1) → ℝ),
      (Finset.univ : Finset (Fin (d + 1))).inf' ⟨0, Finset.mem_univ 0⟩ y =
        ∑ s : {s : Finset (Fin (d + 1)) // s.Nonempty},
          (-1 : ℝ) ^ (s.1.card - 1) * s.1.sup' s.2 y
  | 0, y => by
    have huniq : ∀ s : {s : Finset (Fin 1) // s.Nonempty},
        s = ⟨{0}, Finset.singleton_nonempty 0⟩ := by
      rintro ⟨s, hs⟩
      apply Subtype.ext
      ext i
      have hi0 : i = 0 := Subsingleton.elim i 0
      subst hi0
      simp only [Finset.mem_singleton, iff_true]
      rcases hs with ⟨j, hj⟩
      have hj0 : j = 0 := Subsingleton.elim j 0
      rwa [hj0] at hj
    let _instU : Unique {s : Finset (Fin 1) // s.Nonempty} :=
      ⟨⟨⟨{0}, Finset.singleton_nonempty 0⟩⟩, huniq⟩
    rw [Fintype.sum_unique]
    change (Finset.univ : Finset (Fin 1)).inf' ⟨0, Finset.mem_univ 0⟩ y =
      (-1 : ℝ) ^ (({0} : Finset (Fin 1)).card - 1) *
        ({0} : Finset (Fin 1)).sup' (Finset.singleton_nonempty 0) y
    simp
  | d + 1, y => by
    let last : Fin (d + 2) := Fin.last (d + 1)
    let yInit : Fin (d + 1) → ℝ := fun i ↦ y i.castSucc
    let yMax : Fin (d + 1) → ℝ := fun i ↦ max (y last) (y i.castSucc)
    have ih₁ := min_eq_sum_nonempty_powerset_max d yInit
    have ih₂ := min_eq_sum_nonempty_powerset_max d yMax
    -- Partition nonempty subsets of `Fin (d + 2)` into `{last}`, `u.map castSuccEmb`,
    -- and `insert last (u.map castSuccEmb)`.
    let emb : Fin (d + 1) ↪ Fin (d + 2) := Fin.castSuccEmb
    let S_only : Finset {s : Finset (Fin (d + 2)) // s.Nonempty} :=
      {⟨{last}, Finset.singleton_nonempty last⟩}
    let f_no : {u : Finset (Fin (d + 1)) // u.Nonempty} ↪
        {s : Finset (Fin (d + 2)) // s.Nonempty} :=
      { toFun := fun u ↦ ⟨u.1.map emb, u.2.map⟩
        inj' := fun u₁ u₂ h ↦ Subtype.ext (Finset.map_injective emb (Subtype.ext_iff.mp h)) }
    let f_with : {u : Finset (Fin (d + 1)) // u.Nonempty} ↪
        {s : Finset (Fin (d + 2)) // s.Nonempty} :=
      { toFun := fun u ↦ ⟨insert last (u.1.map emb), Finset.insert_nonempty _ _⟩
        inj' := by
          intro u₁ u₂ h
          apply Subtype.ext
          apply Finset.map_injective emb
          have hEq : insert last (u₁.1.map emb) = insert last (u₂.1.map emb) :=
            Subtype.ext_iff.mp h
          have hnot₁ : last ∉ u₁.1.map emb := by
            simp [emb, last, Fin.castSucc_ne_last]
          have hnot₂ : last ∉ u₂.1.map emb := by
            simp [emb, last, Fin.castSucc_ne_last]
          have herase := congrArg (fun t ↦ t.erase last) hEq
          simpa [Finset.erase_insert hnot₁, Finset.erase_insert hnot₂] using herase }
    let S_no := (Finset.univ : Finset {u : Finset (Fin (d + 1)) // u.Nonempty}).map f_no
    let S_with := (Finset.univ : Finset {u : Finset (Fin (d + 1)) // u.Nonempty}).map f_with
    have hdisj₁ : Disjoint S_only S_no := by
      rw [Finset.disjoint_left]
      intro s hs₁ hs₂
      rw [Finset.mem_singleton] at hs₁
      subst hs₁
      rcases Finset.mem_map.mp hs₂ with ⟨u, _, hu⟩
      have hlast : last ∈ u.1.map emb := by
        have hEq : u.1.map emb = {last} := congrArg Subtype.val hu
        rw [hEq]
        exact Finset.mem_singleton_self last
      simp [emb, last, Fin.castSucc_ne_last] at hlast
    have hdisj₂ : Disjoint (S_only ∪ S_no) S_with := by
      rw [Finset.disjoint_left]
      intro s hs₁₂ hs₃
      rcases Finset.mem_map.mp hs₃ with ⟨u, _, rfl⟩
      rcases Finset.mem_union.mp hs₁₂ with hs₁ | hs₂
      · rw [Finset.mem_singleton] at hs₁
        rcases u.2 with ⟨i, hi⟩
        have hEq : insert last (u.1.map emb) = {last} := congrArg Subtype.val hs₁
        have hmem : emb i ∈ ({last} : Finset (Fin (d + 2))) := by
          rw [← hEq]
          exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem emb hi)
        simp [emb, last, Fin.castSucc_ne_last] at hmem
      · rcases Finset.mem_map.mp hs₂ with ⟨v, _, hv⟩
        have hEq : v.1.map emb = insert last (u.1.map emb) := congrArg Subtype.val hv
        have hlast : last ∈ v.1.map emb := by
          rw [hEq]
          exact Finset.mem_insert_self last _
        simp [emb, last, Fin.castSucc_ne_last] at hlast
    have huniv : (Finset.univ : Finset {s : Finset (Fin (d + 2)) // s.Nonempty}) =
        (S_only ∪ S_no) ∪ S_with := by
      ext ⟨s, hs⟩
      simp only [Finset.mem_univ, true_iff, Finset.mem_union]
      let u : Finset (Fin (d + 1)) := s.preimage emb emb.injective.injOn
      have hmap : u.map emb = s.erase last := by
        ext x
        simp only [u, Finset.mem_map, Finset.mem_preimage, Finset.mem_erase]
        refine Fin.lastCases ?_ (fun i ↦ ?_) x
        · simp [emb, last, Fin.castSucc_ne_last]
        · simp [emb, last, Fin.castSucc_ne_last]
      by_cases hlast : last ∈ s
      · by_cases hu : u.Nonempty
        · right
          refine Finset.mem_map.mpr ⟨⟨u, hu⟩, Finset.mem_univ _, Subtype.ext ?_⟩
          change insert last (u.map emb) = s
          rw [hmap, Finset.insert_erase hlast]
        · left; left
          rw [Finset.not_nonempty_iff_eq_empty] at hu
          have herase : s.erase last = ∅ := by simpa [hu] using hmap.symm
          have hs_eq : s = {last} := by
            rw [← Finset.insert_erase hlast, herase]
            rfl
          subst hs_eq
          simp [S_only]
      · have hu : u.Nonempty := by
          have herase : s.erase last = s := Finset.erase_eq_of_notMem hlast
          rw [herase] at hmap
          rcases hs with ⟨x, hx⟩
          rw [← hmap] at hx
          rcases Finset.mem_map.mp hx with ⟨i, hi, _⟩
          exact ⟨i, hi⟩
        left; right
        refine Finset.mem_map.mpr ⟨⟨u, hu⟩, Finset.mem_univ _, Subtype.ext ?_⟩
        change u.map emb = s
        rw [hmap, Finset.erase_eq_of_notMem hlast]
    rw [huniv, Finset.sum_union hdisj₂, Finset.sum_union hdisj₁]
    have hsum_only : ∑ s ∈ S_only, (-1 : ℝ) ^ (s.1.card - 1) * s.1.sup' s.2 y = y last := by
      dsimp only [S_only]
      rw [Finset.sum_singleton]
      dsimp only
      simp
    have hsum_no : ∑ s ∈ S_no, (-1 : ℝ) ^ (s.1.card - 1) * s.1.sup' s.2 y =
        (Finset.univ : Finset (Fin (d + 1))).inf' ⟨0, Finset.mem_univ 0⟩ yInit := by
      rw [ih₁]
      simp only [S_no, Finset.sum_map]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hcard : (u.1.map emb).card = u.1.card := Finset.card_map emb
      have hsup : (u.1.map emb).sup' u.2.map y = u.1.sup' u.2 yInit := by
        apply le_antisymm
        · rw [Finset.sup'_le_iff]
          intro x hx
          rcases Finset.mem_map.mp hx with ⟨i, hi, rfl⟩
          exact Finset.le_sup' yInit hi
        · rw [Finset.sup'_le_iff]
          intro i hi
          exact Finset.le_sup' (f := y) (Finset.mem_map_of_mem emb hi)
      change (-1 : ℝ) ^ ((u.1.map emb).card - 1) * (u.1.map emb).sup' u.2.map y =
        (-1 : ℝ) ^ (u.1.card - 1) * u.1.sup' u.2 yInit
      rw [hcard, hsup]
    have hsum_with : ∑ s ∈ S_with, (-1 : ℝ) ^ (s.1.card - 1) * s.1.sup' s.2 y =
        - (Finset.univ : Finset (Fin (d + 1))).inf' ⟨0, Finset.mem_univ 0⟩ yMax := by
      rw [ih₂, ← Finset.sum_neg_distrib]
      simp only [S_with, Finset.sum_map]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hnot : last ∉ u.1.map emb := by simp [emb, last, Fin.castSucc_ne_last]
      have hcard_pos : 1 ≤ u.1.card := u.2.card_pos
      have hcard : (insert last (u.1.map emb)).card - 1 = (u.1.card - 1) + 1 := by
        rw [Finset.card_insert_of_notMem hnot, Finset.card_map]
        omega
      have hsup : (insert last (u.1.map emb)).sup' (Finset.insert_nonempty _ _) y =
          u.1.sup' u.2 yMax := by
        apply le_antisymm
        · rw [Finset.sup'_le_iff]
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · rcases u.2 with ⟨i₀, hi₀⟩
            exact le_trans (le_max_left _ _) (Finset.le_sup' yMax hi₀)
          · rcases Finset.mem_map.mp hx' with ⟨i, hi, rfl⟩
            exact le_trans (le_max_right _ _) (Finset.le_sup' yMax hi)
        · rw [Finset.sup'_le_iff]
          intro i hi
          exact max_le
            (Finset.le_sup' (f := y) (Finset.mem_insert_self last _))
            (Finset.le_sup' (f := y) (Finset.mem_insert_of_mem (Finset.mem_map_of_mem emb hi)))
      change (-1 : ℝ) ^ ((insert last (u.1.map emb)).card - 1) *
          (insert last (u.1.map emb)).sup' (Finset.insert_nonempty _ _) y =
        -((-1 : ℝ) ^ (u.1.card - 1) * u.1.sup' u.2 yMax)
      rw [hcard, hsup, pow_succ]
      ring
    rw [hsum_only, hsum_no, hsum_with]
    -- Show `inf' y = y last + inf' yInit - inf' yMax`.
    let mInit := (Finset.univ : Finset (Fin (d + 1))).inf' ⟨0, Finset.mem_univ 0⟩ yInit
    have hinf_max : (Finset.univ : Finset (Fin (d + 1))).inf' ⟨0, Finset.mem_univ 0⟩ yMax =
        max (y last) mInit := by
      apply le_antisymm
      · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' ⟨0, Finset.mem_univ 0⟩ yInit
        have hm_eq : mInit = yInit i₀ := hi₀
        rcases le_total (y last) mInit with hle | hle
        · rw [max_eq_right hle, hm_eq]
          refine le_trans (Finset.inf'_le yMax (Finset.mem_univ i₀)) ?_
          dsimp only [yMax, yInit] at hm_eq ⊢
          rw [max_eq_right (hm_eq ▸ hle)]
        · rw [max_eq_left hle]
          refine le_trans (Finset.inf'_le yMax (Finset.mem_univ i₀)) ?_
          dsimp only [yMax, yInit] at hm_eq ⊢
          rw [max_eq_left (hm_eq ▸ hle)]
      · refine Finset.le_inf' _ _ fun i _ ↦ ?_
        exact max_le_max_left (y last) (Finset.inf'_le yInit (Finset.mem_univ i))
    have hinf_all : (Finset.univ : Finset (Fin (d + 2))).inf' ⟨0, Finset.mem_univ 0⟩ y =
        min (y last) mInit := by
      apply le_antisymm
      · exact le_min
          (Finset.inf'_le y (Finset.mem_univ last))
          (Finset.le_inf' _ _ fun i _ ↦ Finset.inf'_le y (Finset.mem_univ i.castSucc))
      · refine Finset.le_inf' _ _ fun x _ ↦ ?_
        refine Fin.lastCases ?_ (fun i ↦ ?_) x
        · exact min_le_left _ _
        · exact le_trans (min_le_right _ _) (Finset.inf'_le yInit (Finset.mem_univ i))
    rw [hinf_max, hinf_all]
    rcases le_total (y last) mInit with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
      ring
    · rw [min_eq_right hle, max_eq_left hle]
      ring

/-- Span of pure single-layer tropical units `x ↦ σ^{tr}(b, a, x)` on `Fin n → ℝ`. -/
def InTropicalUnitSpan (n : ℕ) (S : Set (Fin n → ℝ)) (F : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ (N : ℕ) (β b : Fin N → ℝ) (a : Fin N → Fin n → ℝ),
    ∀ x ∈ S, F x = ∑ m : Fin N, β m * tropicalUnit (b m) (a m) x

private lemma inTropicalUnitSpan_zero (n : ℕ) (S : Set (Fin n → ℝ)) :
    InTropicalUnitSpan n S (fun _ ↦ 0) :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun _ _ ↦ by simp⟩

private lemma inTropicalUnitSpan_const (n : ℕ) {R : ℝ} (_hR : 0 < R) (c : ℝ) :
    InTropicalUnitSpan n {x | ∀ i, |x i| ≤ R} (fun _ ↦ c) := by
  refine ⟨1, fun _ ↦ c, fun _ ↦ 1, fun _ _ ↦ -R, fun x hx ↦ ?_⟩
  have hunit : tropicalUnit 1 (fun _ : Fin n ↦ -R) x = 1 := by
    apply le_antisymm
    · rw [tropicalUnit_le_iff]
      refine ⟨le_rfl, fun i ↦ ?_⟩
      have hxi := (abs_le.mp (hx i)).2
      linarith
    · exact le_tropicalUnit_bias 1 _ x
  simp [hunit]

private lemma inTropicalUnitSpan_smul {n : ℕ} {S : Set (Fin n → ℝ)} {F : (Fin n → ℝ) → ℝ}
    (c : ℝ) (hF : InTropicalUnitSpan n S F) :
    InTropicalUnitSpan n S (fun x ↦ c * F x) := by
  rcases hF with ⟨N, β, b, a, hF⟩
  refine ⟨N, fun m ↦ c * β m, b, a, fun x hx ↦ ?_⟩
  dsimp only
  rw [hF x hx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ by ring

private lemma inTropicalUnitSpan_add {n : ℕ} {S : Set (Fin n → ℝ)} {F₁ F₂ : (Fin n → ℝ) → ℝ}
    (h₁ : InTropicalUnitSpan n S F₁) (h₂ : InTropicalUnitSpan n S F₂) :
    InTropicalUnitSpan n S (fun x ↦ F₁ x + F₂ x) := by
  rcases h₁ with ⟨N₁, β₁, b₁, a₁, h₁⟩
  rcases h₂ with ⟨N₂, β₂, b₂, a₂, h₂⟩
  refine ⟨N₁ + N₂, Fin.append β₁ β₂, Fin.append b₁ b₂, Fin.append a₁ a₂, fun x hx ↦ ?_⟩
  dsimp only
  rw [h₁ x hx, h₂ x hx, Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun m _ ↦ ?_
  · simp [Fin.append_left]
  · simp [Fin.append_right]

private lemma inTropicalUnitSpan_sub {n : ℕ} {S : Set (Fin n → ℝ)} {F₁ F₂ : (Fin n → ℝ) → ℝ}
    (h₁ : InTropicalUnitSpan n S F₁) (h₂ : InTropicalUnitSpan n S F₂) :
    InTropicalUnitSpan n S (fun x ↦ F₁ x - F₂ x) := by
  have hneg := inTropicalUnitSpan_smul (-1 : ℝ) h₂
  convert inTropicalUnitSpan_add h₁ hneg using 1
  ext x
  ring

private lemma inTropicalUnitSpan_finset_sum {ι : Type*} {n : ℕ} {S : Set (Fin n → ℝ)}
    (t : Finset ι) (F : ι → (Fin n → ℝ) → ℝ)
    (hF : ∀ i ∈ t, InTropicalUnitSpan n S (F i)) :
    InTropicalUnitSpan n S (fun x ↦ ∑ i ∈ t, F i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using inTropicalUnitSpan_zero n S
  | @insert i₀ t hi₀ ih =>
    have h₀ := hF i₀ (Finset.mem_insert_self i₀ t)
    have hrest := ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    convert inTropicalUnitSpan_add h₀ hrest using 1
    ext x
    rw [Finset.sum_insert hi₀]

/-- On the box `[-R, R]^{d+1}`, `x ↦ max(b, min_i (x_i + s_i))` lies in the linear span of pure
tropical units `σ^{tr}`. -/
private lemma inTropicalUnitSpan_max_min_shift (d : ℕ) {R : ℝ} (_hR : 0 < R)
    (b : ℝ) (s : Fin (d + 1) → ℝ) :
    InTropicalUnitSpan (d + 1) {x | ∀ i, |x i| ≤ R}
      (fun x ↦ max b ((Finset.univ : Finset (Fin (d + 1))).inf'
        ⟨0, Finset.mem_univ 0⟩ fun i ↦ s i + x i)) := by
  let B : Set (Fin (d + 1) → ℝ) := {x | ∀ i, |x i| ≤ R}
  have hmin_max : ∀ x : Fin (d + 1) → ℝ,
      max b ((Finset.univ : Finset (Fin (d + 1))).inf' ⟨0, Finset.mem_univ 0⟩ fun i ↦ s i + x i) =
      (Finset.univ : Finset (Fin (d + 1))).inf' ⟨0, Finset.mem_univ 0⟩
        (fun i ↦ max b (s i + x i)) := by
    intro x
    let mVal := (Finset.univ : Finset (Fin (d + 1))).inf' ⟨0, Finset.mem_univ 0⟩
      fun i ↦ s i + x i
    change max b mVal = (Finset.univ : Finset (Fin (d + 1))).inf' ⟨0, Finset.mem_univ 0⟩
      (fun i ↦ max b (s i + x i))
    apply le_antisymm
    · refine Finset.le_inf' _ _ fun i _ ↦ ?_
      exact max_le_max_left b (Finset.inf'_le (fun i ↦ s i + x i) (Finset.mem_univ i))
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' ⟨0, Finset.mem_univ 0⟩ fun i ↦ s i + x i
      have hm_eq : mVal = s i₀ + x i₀ := hi₀
      rcases le_total b mVal with hle | hle
      · rw [max_eq_right hle, hm_eq]
        refine le_trans (Finset.inf'_le (fun i ↦ max b (s i + x i)) (Finset.mem_univ i₀)) ?_
        rw [max_eq_right (hm_eq ▸ hle)]
      · rw [max_eq_left hle]
        refine le_trans (Finset.inf'_le (fun i ↦ max b (s i + x i)) (Finset.mem_univ i₀)) ?_
        rw [max_eq_left (hm_eq ▸ hle)]
  have hunit_sub : ∀ u : {u : Finset (Fin (d + 1)) // u.Nonempty},
      InTropicalUnitSpan (d + 1) B
        (fun x ↦ (-1 : ℝ) ^ (u.1.card - 1) * u.1.sup' u.2 (fun i ↦ max b (s i + x i))) := by
    intro u
    classical
    let a : Fin (d + 1) → ℝ := fun i ↦ if i ∈ u.1 then s i else b - R - 1
    refine ⟨1, fun _ ↦ (-1 : ℝ) ^ (u.1.card - 1), fun _ ↦ b, fun _ ↦ a, fun x hx ↦ ?_⟩
    simp only [Fin.sum_univ_one]
    congr 1
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro i hi
      refine max_le (le_tropicalUnit_bias b a x) ?_
      have ha : a i = s i := by simp [a, hi]
      rw [← ha]
      exact le_tropicalUnit_coord b a x i
    · rw [tropicalUnit_le_iff]
      refine ⟨?_, fun i ↦ ?_⟩
      · rcases u.2 with ⟨i₀, hi₀⟩
        exact le_trans (le_max_left b (s i₀ + x i₀))
          (Finset.le_sup' (fun i ↦ max b (s i + x i)) hi₀)
      · by_cases hi : i ∈ u.1
        · simp only [a, hi, ↓reduceIte]
          exact le_trans (le_max_right b (s i + x i))
            (Finset.le_sup' (fun i ↦ max b (s i + x i)) hi)
        · simp only [a, hi, ↓reduceIte]
          have hxi : x i ≤ R := (abs_le.mp (hx i)).2
          have hle_b : b - R - 1 + x i ≤ b := by linarith
          rcases u.2 with ⟨i₀, hi₀⟩
          exact le_trans hle_b (le_trans (le_max_left b (s i₀ + x i₀))
            (Finset.le_sup' (fun i ↦ max b (s i + x i)) hi₀))
  have hsum := inTropicalUnitSpan_finset_sum
    (Finset.univ : Finset {u : Finset (Fin (d + 1)) // u.Nonempty})
    (fun u x ↦ (-1 : ℝ) ^ (u.1.card - 1) * u.1.sup' u.2 (fun i ↦ max b (s i + x i)))
    (fun u _ ↦ hunit_sub u)
  rcases hsum with ⟨N, β, bParam, aParam, hsum_eq⟩
  refine ⟨N, β, bParam, aParam, fun x hx ↦ ?_⟩
  exact (hmin_max x).trans
    ((min_eq_sum_nonempty_powerset_max d (fun i ↦ max b (s i + x i))).trans (hsum_eq x hx))

/-- Folded minimum `min(v_0, min(v_1, …, 1))` on `Fin n → ℝ` with top element `1`. -/
private def minFoldOne : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ
  | 0, _ => 1
  | _ + 1, v => min (v 0) (minFoldOne (fun i ↦ v i.succ))

private lemma minFoldOne_nonneg : ∀ {n : ℕ} {v : Fin n → ℝ},
    (∀ i, 0 ≤ v i) → 0 ≤ minFoldOne v
  | 0, _, _ => zero_le_one
  | _ + 1, _, hv => le_min (hv 0) (minFoldOne_nonneg fun i ↦ hv i.succ)

private lemma minFoldOne_le_one : ∀ {n : ℕ} (v : Fin n → ℝ), minFoldOne v ≤ 1
  | 0, _ => le_rfl
  | _ + 1, _ => le_trans (min_le_right _ _) (minFoldOne_le_one _)

private lemma minFoldOne_eq_inf' {d : ℕ} {v : Fin (d + 1) → ℝ} (hv1 : ∀ i, v i ≤ 1) :
    minFoldOne v = (Finset.univ : Finset (Fin (d + 1))).inf' ⟨0, Finset.mem_univ 0⟩ v := by
  induction d with
  | zero =>
    simp [minFoldOne, hv1 0]
  | succ d ih =>
    rw [minFoldOne, ih (fun i ↦ hv1 i.succ)]
    apply le_antisymm
    · refine Finset.le_inf' _ _ fun i _ ↦ ?_
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact min_le_left _ _
      · exact le_trans (min_le_right _ _) (Finset.inf'_le (fun j ↦ v j.succ) (Finset.mem_univ j))
    · refine le_min (Finset.inf'_le v (Finset.mem_univ 0)) ?_
      refine Finset.le_inf' _ _ fun j _ ↦ ?_
      exact Finset.inf'_le v (Finset.mem_univ j.succ)

/-- Alternating parity sign `(-1)^{#{i | ε i = true}}` on `ε : Fin n → Bool`. -/
private def boolParitySign : ∀ {n : ℕ}, (Fin n → Bool) → ℝ
  | 0, _ => 1
  | _ + 1, ε => (if ε 0 then (-1 : ℝ) else 1) * boolParitySign (fun i ↦ ε i.succ)

private lemma sum_boolParitySign_zero (d : ℕ) :
    ∑ ε : Fin (d + 1) → Bool, boolParitySign ε = 0 := by
  let e : (Bool × (Fin d → Bool)) ≃ (Fin (d + 1) → Bool) :=
    { toFun := fun p ↦ Fin.cons p.1 p.2
      invFun := fun f ↦ (f 0, fun i ↦ f i.succ)
      left_inv := fun ⟨b, g⟩ ↦ by simp
      right_inv := fun f ↦ by
        ext i
        refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp [e, boolParitySign]

/-- Choquet / Kuhn-simplex nonnegativity: for `b_i ≤ a_i`, the alternating sum over
`ε : Fin n → Bool` of `min(t, min_i (if ε_i then b_i else a_i))` is nonnegative when `0 ≤ b_i` and
`0 ≤ t`. -/
private lemma choquet_box_diff_nonneg :
    ∀ (n : ℕ) (t : ℝ) (a b : Fin n → ℝ),
      0 ≤ t → (∀ i, 0 ≤ b i) → (∀ i, b i ≤ a i) →
      0 ≤ ∑ ε : Fin n → Bool,
        boolParitySign ε *
          (Fin.foldr n (fun i acc ↦ min (if ε i then b i else a i) acc) t)
  | 0, t, _, _, ht, _, _ => by
    have _instU : Unique (Fin 0 → Bool) :=
      ⟨⟨Fin.elim0⟩, fun ε ↦ funext fun i ↦ i.elim0⟩
    rw [Fintype.sum_unique]
    simpa [boolParitySign, Fin.foldr_zero] using ht
  | 1, t, a, b, _, _, hba => by
    let e : Bool ≃ (Fin 1 → Bool) :=
      { toFun := fun c _ ↦ c
        invFun := fun f ↦ f 0
        left_inv := fun _ ↦ rfl
        right_inv := fun f ↦ funext fun i ↦ by fin_cases i; rfl }
    rw [← Equiv.sum_comp e, Fintype.sum_bool]
    simp only [e, Equiv.coe_fn_mk, boolParitySign, Fin.foldr_succ, Fin.foldr_zero,
      one_mul, neg_one_mul, ↓reduceIte, Bool.false_eq_true]
    have hle : min (b 0) t ≤ min (a 0) t := min_le_min_right t (hba 0)
    linarith
  | d + 2, t, a, b, ht, hb0, hba => by
    let e : (Bool × (Fin (d + 1) → Bool)) ≃ (Fin (d + 2) → Bool) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        left_inv := fun ⟨c, g⟩ ↦ by simp
        right_inv := fun f ↦ by
          ext i
          refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    simp only [e, Equiv.coe_fn_mk, Fintype.sum_bool, boolParitySign, Fin.cons_zero, Fin.cons_succ,
      Fin.foldr_succ, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul,
      ← Finset.sum_add_distrib]
    let u : ℝ := min (a 0) t
    let v : ℝ := min (b 0) t
    have hvu : v ≤ u := min_le_min_right t (hba 0)
    have hv0 : 0 ≤ v := le_min (hb0 0) ht
    -- For every `X`, `min(a 0, X_t) - min(b 0, X_t)` with `X_t = foldr ... t` equals
    -- `min u X - min v X = max v (min u X) - v`.
    let clamp : ℝ → ℝ := fun z ↦ max v (min u z)
    have hclamp_min : ∀ x y : ℝ, clamp (min x y) = min (clamp x) (clamp y) := by
      intro x y
      dsimp only [clamp]
      rcases le_total x y with hxy | hxy
      · have h1 : min u x ≤ min u y := min_le_min_left u hxy
        have h2 : max v (min u x) ≤ max v (min u y) := max_le_max_left v h1
        rw [min_eq_left hxy, min_eq_left h2]
      · have h1 : min u y ≤ min u x := min_le_min_left u hxy
        have h2 : max v (min u y) ≤ max v (min u x) := max_le_max_left v h1
        rw [min_eq_right hxy, min_eq_right h2]
    have hfold_clamp : ∀ ε' : Fin (d + 1) → Bool,
        clamp (Fin.foldr (d + 1) (fun i acc ↦ min (if ε' i then b i.succ else a i.succ) acc) t) =
        Fin.foldr (d + 1) (fun i acc ↦
          min (if ε' i then clamp (b i.succ) else clamp (a i.succ)) acc) (clamp t) := by
      intro ε'
      let c : Fin (d + 1) → ℝ := fun i ↦ if ε' i then b i.succ else a i.succ
      have hgen : ∀ (m : ℕ) (w : Fin m → ℝ) (z : ℝ),
          clamp (Fin.foldr m (fun i acc ↦ min (w i) acc) z) =
            Fin.foldr m (fun i acc ↦ min (clamp (w i)) acc) (clamp z) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          intro w z
          rw [Fin.foldr_succ, Fin.foldr_succ, hclamp_min, ihm]
      convert hgen (d + 1) c t using 2
      ext i acc
      dsimp only [c]
      cases ε' i <;> simp
    have hterm : ∀ ε' : Fin (d + 1) → Bool,
        boolParitySign ε' *
            min (a 0) (Fin.foldr (d + 1)
              (fun i acc ↦ min (if ε' i then b i.succ else a i.succ) acc) t) +
          -(boolParitySign ε' *
            min (b 0) (Fin.foldr (d + 1)
              (fun i acc ↦ min (if ε' i then b i.succ else a i.succ) acc) t)) =
        boolParitySign ε' *
            Fin.foldr (d + 1) (fun i acc ↦
              min (if ε' i then clamp (b i.succ) else clamp (a i.succ)) acc) (clamp t) -
          v * boolParitySign ε' := by
      intro ε'
      set X := Fin.foldr (d + 1)
        (fun i acc ↦ min (if ε' i then b i.succ else a i.succ) acc) t
      have hXt : X ≤ t := by
        have hle : ∀ (m : ℕ) (w : Fin m → ℝ) (z : ℝ),
            Fin.foldr m (fun i acc ↦ min (w i) acc) z ≤ z := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            intro w z
            rw [Fin.foldr_succ]
            exact le_trans (min_le_right _ _) (ihm (fun i ↦ w i.succ) z)
        exact hle _ _ t
      have hdiff : min (a 0) X - min (b 0) X = clamp X - v := by
        have huX : min (a 0) X = min u X := by
          dsimp only [u]
          rw [min_assoc, min_eq_right hXt]
        have hvX : min (b 0) X = min v X := by
          dsimp only [v]
          rw [min_assoc, min_eq_right hXt]
        rw [huX, hvX]
        dsimp only [clamp]
        rcases le_total X v with h1 | h1
        · have h2 : X ≤ u := le_trans h1 hvu
          rw [min_eq_right h2, min_eq_right h1, max_eq_left h1]
          ring
        · rcases le_total X u with h2 | h2
          · rw [min_eq_right h2, min_eq_left h1, max_eq_right h1]
          · rw [min_eq_left h2, min_eq_left h1, max_eq_right hvu]
      rw [← hfold_clamp ε']
      have hfactor : boolParitySign ε' * min (a 0) X + -(boolParitySign ε' * min (b 0) X) =
          boolParitySign ε' * (min (a 0) X - min (b 0) X) := by ring
      rw [hfactor, hdiff]
      ring
    refine le_of_le_of_eq
      (choquet_box_diff_nonneg (d + 1) (clamp t) (fun i ↦ clamp (a i.succ))
        (fun i ↦ clamp (b i.succ)) (le_trans hv0 (le_max_left _ _))
        (fun i ↦ le_trans hv0 (le_max_left _ _))
        (fun i ↦ max_le_max_left v (min_le_min_left u (hba i.succ)))) ?_
    have hzero_v : ∑ ε' : Fin (d + 1) → Bool, v * boolParitySign ε' = 0 := by
      rw [← Finset.mul_sum, sum_boolParitySign_zero d, mul_zero]
    rw [← sub_zero (∑ ε' : Fin (d + 1) → Bool, _), ← hzero_v, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ε' _ ↦ ?_
    have hb : (if ε' 0 = true then (-1 : ℝ) else 1) * boolParitySign (fun i ↦ ε' i.succ) =
        boolParitySign ε' := rfl
    have hf :
        min (if ε' 0 = true then b (Fin.succ 0) else a (Fin.succ 0))
          (Fin.foldr d (fun i acc ↦
            min (if ε' i.succ = true then b i.succ.succ else a i.succ.succ) acc) t) =
        Fin.foldr (d + 1)
          (fun i acc ↦ min (if ε' i = true then b i.succ else a i.succ) acc) t := by
      rw [Fin.foldr_succ]
    rw [hb, hf, ← hterm ε']
    ring

private lemma foldr_min_eq_minFoldOne : ∀ {n : ℕ} (v : Fin n → ℝ),
    Fin.foldr n (fun i acc ↦ min (v i) acc) 1 = minFoldOne v
  | 0, _ => rfl
  | _ + 1, v => by
    rw [Fin.foldr_succ, minFoldOne, foldr_min_eq_minFoldOne]

/-- Multidimensional telescoping sum for `k : Fin n → Fin (M + 1)` and `ε : Fin n → Bool`. -/
private lemma sum_choquet_grid_telescope :
    ∀ (n M : ℕ) (r : Fin n → ℕ → ℝ),
      (∀ i, r i 0 = 1) →
      (∀ i, r i (M + 1) = 0) →
      (∀ i q, 0 ≤ r i q ∧ r i q ≤ 1) →
      ∑ k : Fin n → Fin (M + 1), ∑ ε : Fin n → Bool,
        boolParitySign ε * minFoldOne (fun i ↦ r i (k i + if ε i then 1 else 0)) = 1
  | 0, M, _, _, _, _ => by
    have _instUk : Unique (Fin 0 → Fin (M + 1)) :=
      ⟨⟨Fin.elim0⟩, fun k ↦ funext fun i ↦ i.elim0⟩
    have _instUε : Unique (Fin 0 → Bool) :=
      ⟨⟨Fin.elim0⟩, fun ε ↦ funext fun i ↦ i.elim0⟩
    rw [Fintype.sum_unique, Fintype.sum_unique]
    simp [boolParitySign, minFoldOne]
  | n + 1, M, r, hr0, hrM, hrb => by
    let ek : (Fin (M + 1) × (Fin n → Fin (M + 1))) ≃ (Fin (n + 1) → Fin (M + 1)) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        left_inv := fun ⟨a, g⟩ ↦ by simp
        right_inv := fun f ↦ by
          ext i
          refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp }
    let eε : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        left_inv := fun ⟨a, g⟩ ↦ by simp
        right_inv := fun f ↦ by
          ext i
          refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp }
    rw [← Equiv.sum_comp ek, Fintype.sum_prod_type]
    simp_rw [← Equiv.sum_comp eε, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    have hinner : ∀ k' : Fin n → Fin (M + 1),
        (∑ k₀ : Fin (M + 1), ∑ c : Bool, ∑ ε' : Fin n → Bool,
          boolParitySign (eε (c, ε')) *
            minFoldOne (fun i ↦ r i ((ek (k₀, k')) i + if (eε (c, ε')) i then 1 else 0))) =
        ∑ ε' : Fin n → Bool,
          boolParitySign ε' *
            minFoldOne (fun j ↦ r j.succ (k' j + if ε' j then 1 else 0)) := by
      intro k'
      simp_rw [Fintype.sum_bool, ← Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ε' _ ↦ ?_
      let tailVal : ℝ := minFoldOne (fun j ↦ r j.succ (k' j + if ε' j then 1 else 0))
      have htail0 : 0 ≤ tailVal := minFoldOne_nonneg fun j ↦ (hrb j.succ _).1
      have htail1 : tailVal ≤ 1 := minFoldOne_le_one _
      have htele : (∑ k₀ : Fin (M + 1),
          (boolParitySign ε' * min (r 0 k₀.val) tailVal +
            -(boolParitySign ε' * min (r 0 (k₀.val + 1)) tailVal))) =
          boolParitySign ε' * (min (r 0 0) tailVal - min (r 0 (M + 1)) tailVal) := by
        have hrange : (∑ k₀ : Fin (M + 1),
            (min (r 0 k₀.val) tailVal - min (r 0 (k₀.val + 1)) tailVal)) =
            min (r 0 0) tailVal - min (r 0 (M + 1)) tailVal := by
          rw [Fin.sum_univ_eq_sum_range (fun q ↦ min (r 0 q) tailVal - min (r 0 (q + 1)) tailVal)
            (M + 1)]
          have hsub := Finset.sum_range_sub' (fun q ↦ min (r 0 q) tailVal) (M + 1)
          exact hsub
        calc
          (∑ k₀ : Fin (M + 1),
              (boolParitySign ε' * min (r 0 k₀.val) tailVal +
                -(boolParitySign ε' * min (r 0 (k₀.val + 1)) tailVal)))
              = boolParitySign ε' * ∑ k₀ : Fin (M + 1),
                  (min (r 0 k₀.val) tailVal - min (r 0 (k₀.val + 1)) tailVal) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k₀ _ ↦ by ring
          _ = boolParitySign ε' * (min (r 0 0) tailVal - min (r 0 (M + 1)) tailVal) := by
            rw [hrange]
      convert htele using 1
      · refine Finset.sum_congr rfl fun k₀ _ ↦ ?_
        simp only [ek, eε, Equiv.coe_fn_mk, boolParitySign, Fin.cons_zero, Fin.cons_succ,
          minFoldOne, ↓reduceIte, Bool.false_eq_true, add_zero, one_mul, neg_one_mul]
        dsimp only [tailVal]
        ring
      · rw [hr0 0, hrM 0, min_eq_right htail1, min_eq_left htail0, sub_zero]
    simp_rw [hinner]
    exact sum_choquet_grid_telescope n M (fun j ↦ r j.succ)
      (fun j ↦ hr0 j.succ) (fun j ↦ hrM j.succ) (fun j q ↦ hrb j.succ q)

/-- Support vanishing: if `r i₀ (k i₀) = r i₀ (k i₀ + 1)` for some coordinate `i₀`, the
alternating Choquet sum at grid index `k` vanishes. -/
private lemma sum_choquet_eq_zero_of_coord_eq {n M : ℕ} (r : Fin n → ℕ → ℝ)
    (k : Fin n → Fin (M + 1)) (i₀ : Fin n) (heq : r i₀ (k i₀).val = r i₀ ((k i₀).val + 1)) :
    ∑ ε : Fin n → Bool,
      boolParitySign ε * minFoldOne (fun i ↦ r i ((k i).val + if ε i then 1 else 0)) = 0 := by
  classical
  have heq' : r i₀ (k i₀).val = r i₀ ((k i₀).val + 1) := heq
  let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun ε ↦ Function.update ε i₀ (!ε i₀)
      invFun := fun ε ↦ Function.update ε i₀ (!ε i₀)
      left_inv := fun ε ↦ by
        ext i
        by_cases hi : i = i₀
        · subst hi; simp
        · simp [hi]
      right_inv := fun ε ↦ by
        ext i
        by_cases hi : i = i₀
        · subst hi; simp
        · simp [hi] }
  have hsign : ∀ (m : ℕ) (j : Fin m) (ε : Fin m → Bool),
      boolParitySign (Function.update ε j (!ε j)) = -boolParitySign ε := by
    intro m
    induction m with
    | zero => intro j; exact j.elim0
    | succ m ihm =>
      intro j ε
      refine Fin.cases ?_ (fun j' ↦ ?_) j
      · have htail : (fun i : Fin m ↦ Function.update ε 0 (!ε 0) i.succ) = fun i ↦ ε i.succ := by
          ext i; simp
        simp only [boolParitySign, Function.update_self, htail]
        cases ε 0 <;> simp
      · have h0 : Function.update ε j'.succ (!ε j'.succ) 0 = ε 0 :=
          Function.update_of_ne (Fin.succ_ne_zero j').symm (!ε j'.succ) ε
        have htail : (fun i : Fin m ↦ Function.update ε j'.succ (!ε j'.succ) i.succ) =
            Function.update (fun i ↦ ε i.succ) j' (!ε j'.succ) := by
          ext i
          by_cases hi : i = j'
          · subst hi; simp
          · simp [hi, Fin.succ_inj]
        simp only [boolParitySign, h0, htail, ihm j' (fun i ↦ ε i.succ)]
        ring
  have hval : ∀ ε : Fin n → Bool,
      (fun i ↦ r i ((k i).val + if flip ε i then 1 else 0)) =
        (fun i ↦ r i ((k i).val + if ε i then 1 else 0)) := by
    intro ε
    ext i
    by_cases hi : i = i₀
    · subst hi
      simp only [flip, Equiv.coe_fn_mk, Function.update_self]
      cases ε i <;> simp [heq']
    · simp [flip, hi]
  have hS := Equiv.sum_comp flip fun ε : Fin n → Bool ↦
    boolParitySign ε * minFoldOne (fun i ↦ r i ((k i).val + if ε i then 1 else 0))
  have hneg : (∑ ε : Fin n → Bool,
      boolParitySign (flip ε) *
        minFoldOne (fun i ↦ r i ((k i).val + if flip ε i then 1 else 0))) =
      - ∑ ε : Fin n → Bool,
        boolParitySign ε * minFoldOne (fun i ↦ r i ((k i).val + if ε i then 1 else 0)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    rw [hval ε]
    change boolParitySign (Function.update ε i₀ (!ε i₀)) *
      minFoldOne (fun i ↦ r i ((k i).val + if ε i then 1 else 0)) = _
    rw [hsign n i₀ ε]
    ring
  linarith

/-- Any function in `InTropicalUnitSpan n S F` can be realized on a bounded set `S` by a
`TropicalFeedforwardNet` of any prescribed hidden depth `L ≥ 1`. -/
private lemma exists_tropicalFeedforwardNet_of_inSpan {n : ℕ} {R : ℝ} (hR : 0 < R)
    {F : (Fin n → ℝ) → ℝ}
    (hF : InTropicalUnitSpan n {x | ∀ i, |x i| ≤ R} F) :
    ∀ (L : ℕ), 1 ≤ L →
      ∃ (widths : List ℕ) (net : TropicalFeedforwardNet n widths),
        widths.length = L ∧ ∀ x, (∀ i, |x i| ≤ R) → net.eval x = F x := by
  rcases hF with ⟨N, β, b, a, hFeq⟩
  -- Compute explicit lower and upper bounds on all hidden neuron outputs on `[-R, R]^n`.
  let B_low : ℝ := -(∑ q : Fin N, |b q|) - 1
  let B_high : ℝ := ∑ q : Fin N, (|b q| + ∑ i : Fin n, (|a q i| + R))
  have hBlow_le : ∀ (m : Fin N) (x : Fin n → ℝ), B_low ≤ tropicalUnit (b m) (a m) x := by
    intro m x
    have hsingle : |b m| ≤ ∑ q : Fin N, |b q| :=
      Finset.single_le_sum (fun q _ ↦ abs_nonneg (b q)) (Finset.mem_univ m)
    have h1 : B_low ≤ b m := by
      dsimp only [B_low]
      linarith [neg_abs_le (b m)]
    exact le_trans h1 (le_tropicalUnit_bias (b m) (a m) x)
  let idLayer : TropicalLayer N N :=
    { bias := fun _ ↦ B_low
      shift := fun r s ↦ if s = r then 0 else B_low - B_high - 1 }
  have hidLayer : ∀ z : Fin N → ℝ,
      (∀ m, B_low ≤ z m ∧ z m ≤ B_high) →
      idLayer.eval z = z := by
    intro z hz
    ext r
    apply le_antisymm
    · rw [TropicalLayer.eval, tropicalUnit_le_iff]
      refine ⟨(hz r).1, fun s ↦ ?_⟩
      by_cases hsr : s = r
      · subst hsr
        simp [idLayer]
      · simp only [idLayer, hsr, ↓reduceIte]
        have hzs := (hz s).2
        have hzr := (hz r).1
        linarith
    · have h := le_tropicalUnit_coord (idLayer.bias r) (idLayer.shift r) z r
      simpa [TropicalLayer.eval, idLayer] using h
  have hz_bound : ∀ (x : Fin n → ℝ), (∀ i, |x i| ≤ R) →
      ∀ m : Fin N, B_low ≤ tropicalUnit (b m) (a m) x ∧
        tropicalUnit (b m) (a m) x ≤ B_high := by
    intro x hx m
    refine ⟨hBlow_le m x, ?_⟩
    have hm_le : |b m| + ∑ i : Fin n, (|a m i| + R) ≤ B_high := by
      refine Finset.single_le_sum
        (f := fun q : Fin N ↦ |b q| + ∑ i : Fin n, (|a q i| + R))
        (fun q _ ↦ ?_) (Finset.mem_univ m)
      have hnn : 0 ≤ ∑ i : Fin n, (|a q i| + R) :=
        Finset.sum_nonneg fun i _ ↦ by linarith [abs_nonneg (a q i)]
      linarith [abs_nonneg (b q)]
    refine le_trans ?_ hm_le
    rw [tropicalUnit_le_iff]
    refine ⟨?_, fun i ↦ ?_⟩
    · have hsum_nn : 0 ≤ ∑ i : Fin n, (|a m i| + R) :=
        Finset.sum_nonneg fun i _ ↦ by linarith [abs_nonneg (a m i)]
      linarith [le_abs_self (b m)]
    · have hsingle : |a m i| + R ≤ ∑ j : Fin n, (|a m j| + R) :=
        Finset.single_le_sum (f := fun j : Fin n ↦ |a m j| + R)
          (fun j _ ↦ by linarith [abs_nonneg (a m j)]) (Finset.mem_univ i)
      have hxi : x i ≤ R := (abs_le.mp (hx i)).2
      linarith [le_abs_self (a m i), abs_nonneg (b m)]
  -- Build stack of length `k + 1` by induction on `k`.
  suffices ∀ k : ℕ, ∃ (widths : List ℕ) (stack : TropicalHiddenStack n widths N),
      widths.length = k + 1 ∧
        ∀ x, (∀ i, |x i| ≤ R) → stack.eval x = (TropicalLayer.mk b a).eval x by
    intro L hL
    obtain ⟨widths, stack, hlen, heval⟩ := this (L - 1)
    refine ⟨widths, ⟨N, stack, β⟩, by omega, fun x hx ↦ ?_⟩
    rw [TropicalFeedforwardNet.eval, heval x hx]
    dsimp only [TropicalLayer.eval]
    rw [← hFeq x hx]
  intro k
  induction k with
  | zero =>
    exact ⟨[N], .single ⟨b, a⟩, rfl, fun _ _ ↦ rfl⟩
  | succ k ih =>
    rcases ih with ⟨widths, stack, hlen, heval⟩
    let rec postComp {inD : ℕ} {ws : List ℕ} (st : TropicalHiddenStack inD ws N) :
        Σ ws' : List ℕ,
          {st' : TropicalHiddenStack inD ws' N //
            ws'.length = ws.length + 1 ∧
              ∀ x, st'.eval x = idLayer.eval (st.eval x)} :=
      match st with
      | .single l => ⟨[N, N], ⟨.cons l (.single idLayer), rfl, fun _ ↦ rfl⟩⟩
      | .cons l rest =>
        let ⟨ws', ⟨st', hws', hst'⟩⟩ := postComp rest
        ⟨_ :: ws', ⟨.cons l st', by simp [hws'], fun x ↦ hst' (l.eval x)⟩⟩
    obtain ⟨ws', ⟨st', hws', hst'⟩⟩ := postComp stack
    refine ⟨ws', st', by omega, fun x hx ↦ ?_⟩
    rw [hst' x, heval x hx]
    exact hidLayer ((TropicalLayer.mk b a).eval x) (hz_bound x hx)

/-- **Proposition 3.5.1 (`\label{prop:star}`, `main.tex:416-420`)**: Multilayered feedforward
neural networks using the tropical unit `σ^{tr}` in `\eqref{eqn_tropical_unit}` as activation
function (for any hidden depth `L ≥ 1`, with zero multiplications in hidden layers and linear
output readout `\eqref{eqn_onelayer}`) give arbitrarily close uniform approximations for every
continuous function (and in particular every continuous piecewise smooth function) on every compact
domain `Ω ⊆ ℝ^n`. -/
theorem proposition_3_5_1_universal_approx {n : ℕ} {Ω : Set (Fin n → ℝ)}
    (hΩ : IsCompact Ω) (f : C(Ω, ℝ)) {L : ℕ} (hL : 1 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ (widths : List ℕ) (net : TropicalFeedforwardNet n widths),
      widths.length = L ∧ ∀ x : Ω, |net.eval x.1 - f x| < ε := by
  -- Step 1: Obtain a global continuous tropical-rational approximation `G = P₁ - P₂` on `ℝ^n`
  -- within `ε / 2` of `f` on `Ω` via
  -- `PaperLib.Tropical.exists_realTropicalPoly_sub_approx_on_compact`.
  obtain ⟨V₁, V₂, hV₁, hV₂, a₁, a₂, hG_approx⟩ :=
    PaperLib.Tropical.exists_realTropicalPoly_sub_approx_on_compact hΩ f (half_pos hε)
  let G : (Fin n → ℝ) → ℝ := fun x ↦
    PaperLib.Tropical.evalRealTropicalPoly V₁ hV₁ a₁ x -
      PaperLib.Tropical.evalRealTropicalPoly V₂ hV₂ a₂ x
  have hG_cont : Continuous G :=
    (PaperLib.Tropical.continuous_evalRealTropicalPoly V₁ hV₁ a₁).sub
      (PaperLib.Tropical.continuous_evalRealTropicalPoly V₂ hV₂ a₂)
  -- Step 2: Enclose compact `Ω` inside a closed cube `B = [-R, R]^n` (`R > 0`).
  obtain ⟨R₀, hR₀⟩ := hΩ.isBounded.subset_closedBall (0 : Fin n → ℝ)
  let R : ℝ := max R₀ 0 + 1
  have hR_pos : 0 < R := by positivity
  let B : Set (Fin n → ℝ) := {x | ∀ i, |x i| ≤ R}
  have hΩ_sub_B : Ω ⊆ B := by
    intro x hx i
    have hdist : dist x 0 ≤ R₀ := Metric.mem_closedBall.mp (hR₀ hx)
    have hcoord : |x i| ≤ dist x 0 := by
      simpa [Real.dist_eq] using dist_le_pi_dist x 0 i
    have hR₀_le : R₀ ≤ R := by dsimp only [R]; linarith [le_max_left R₀ 0]
    exact le_trans hcoord (le_trans hdist hR₀_le)
  -- Step 3: Uniform continuity of `G` on the enlarged cube `B₃ = [-3R, 3R]^n`.
  let B₃ : Set (Fin n → ℝ) := {x | ∀ i, |x i| ≤ 3 * R}
  have hB₃_compact : IsCompact B₃ := by
    have heq : B₃ = Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-(3 * R)) (3 * R) := by
      ext x
      simp [B₃, abs_le, Pi.le_def, forall_and]
    rw [heq]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hG_uc : UniformContinuousOn G B₃ :=
    hB₃_compact.uniformContinuousOn_of_continuous hG_cont.continuousOn
  rcases Metric.uniformContinuousOn_iff.mp hG_uc (ε / 2) (half_pos hε) with ⟨δ, hδ, hG_mod⟩
  -- Choose grid subdivision `M ≥ 1` such that `h = 2R / M < min δ (2R)`.
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * R / min δ (2 * R))
  let M : ℕ := M₀ + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  let h : ℝ := 2 * R / (M : ℝ)
  have hh_pos : 0 < h := div_pos (by positivity) hM_pos
  have hh_lt : h < min δ (2 * R) := by
    have hmin_pos : 0 < min δ (2 * R) := lt_min hδ (by positivity)
    have hM_gt : 2 * R / min δ (2 * R) < (M : ℝ) := by
      have : (M₀ : ℝ) < (M : ℝ) := by exact_mod_cast Nat.lt_succ_self M₀
      linarith
    rw [div_lt_iff₀ hmin_pos] at hM_gt
    rw [div_lt_iff₀ hM_pos]
    linarith
  have hh_lt_δ : h < δ := lt_of_lt_of_le hh_lt (min_le_left _ _)
  -- Step 4: Construct the Choquet / Kuhn-simplex partition of unity `B_k(x)` in
  -- `InTropicalUnitSpan`.
  let gridPt : ℤ → ℝ := fun q ↦ -R + (q : ℝ) * h
  let ramp : ℕ → ℝ → ℝ := fun q t ↦ min 1 (max 0 ((t - gridPt ((q : ℤ) - 1)) / h))
  have hramp_bounds : ∀ q t, 0 ≤ ramp q t ∧ ramp q t ≤ 1 := by
    intro q t
    refine ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hramp_mono : ∀ q t, ramp (q + 1) t ≤ ramp q t := by
    intro q t
    dsimp only [ramp, gridPt]
    refine min_le_min_left 1 (max_le_max_left 0 ?_)
    refine div_le_div_of_nonneg_right ?_ hh_pos.le
    push_cast
    linarith
  have hramp_zero : ∀ {t : ℝ}, |t| ≤ R → ramp 0 t = 1 := by
    intro t ht
    have ht_low : -R ≤ t := (abs_le.mp ht).1
    dsimp only [ramp, gridPt]
    have hge : 1 ≤ (t - (-R + (((0 : ℕ) : ℤ) - 1 : ℤ) * h)) / h := by
      rw [le_div_iff₀ hh_pos]
      push_cast
      linarith
    rw [max_eq_right (le_trans zero_le_one hge), min_eq_left hge]
  have hramp_top : ∀ {t : ℝ}, |t| ≤ R → ramp (M + 1) t = 0 := by
    intro t ht
    have ht_high : t ≤ R := (abs_le.mp ht).2
    dsimp only [ramp, gridPt]
    have hMh : (M : ℝ) * h = 2 * R := mul_div_cancel₀ (2 * R) hM_pos.ne'
    have hle : (t - (-R + (((M + 1 : ℕ) : ℤ) - 1 : ℤ) * h)) / h ≤ 0 := by
      rw [div_le_iff₀ hh_pos]
      push_cast
      linarith
    rw [max_eq_left hle, min_eq_right zero_le_one]
  have hramp_support : ∀ (q : ℕ) (t : ℝ), h ≤ |t - gridPt q| → ramp q t = ramp (q + 1) t := by
    intro q t hdist
    rcases le_or_gt (t - gridPt q) 0 with hneg | hpos
    · have hle : t ≤ gridPt ((q : ℤ) - 1) := by
        have habs : -(t - gridPt q) ≥ h := by rwa [abs_of_nonpos hneg] at hdist
        dsimp only [gridPt] at habs ⊢
        push_cast at habs ⊢
        linarith
      have h1 : (t - gridPt ((q : ℤ) - 1)) / h ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hh_pos.le
      have h2 : (t - gridPt (((q + 1 : ℕ) : ℤ) - 1)) / h ≤ 0 := by
        have : gridPt ((q : ℤ) - 1) ≤ gridPt (((q + 1 : ℕ) : ℤ) - 1) := by
          dsimp only [gridPt]
          push_cast
          linarith
        exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_trans hle this)) hh_pos.le
      rw [show ramp q t = min 1 (max 0 ((t - gridPt ((q : ℤ) - 1)) / h)) from rfl,
        show ramp (q + 1) t = min 1 (max 0 ((t - gridPt (((q + 1 : ℕ) : ℤ) - 1)) / h)) from rfl,
        max_eq_left h1, max_eq_left h2]
    · have hge : gridPt q + h ≤ t := by
        have habs : t - gridPt q ≥ h := by rwa [abs_of_pos hpos] at hdist
        linarith
      have h1 : 1 ≤ (t - gridPt ((q : ℤ) - 1)) / h := by
        rw [le_div_iff₀ hh_pos]
        dsimp only [gridPt] at hge ⊢
        push_cast at hge ⊢
        linarith
      have h2 : 1 ≤ (t - gridPt (((q + 1 : ℕ) : ℤ) - 1)) / h := by
        rw [le_div_iff₀ hh_pos]
        dsimp only [gridPt] at hge ⊢
        push_cast at hge ⊢
        linarith
      rw [show ramp q t = min 1 (max 0 ((t - gridPt ((q : ℤ) - 1)) / h)) from rfl,
        show ramp (q + 1) t = min 1 (max 0 ((t - gridPt (((q + 1 : ℕ) : ℤ) - 1)) / h)) from rfl,
        max_eq_right (le_trans zero_le_one h1), min_eq_left h1,
        max_eq_right (le_trans zero_le_one h2), min_eq_left h2]
  -- Show each `x ↦ minFoldOne (fun i ↦ ramp (m i) (x i))` lies in `InTropicalUnitSpan n B`.
  have hR_span : ∀ m : Fin n → ℕ,
      InTropicalUnitSpan n B (fun x ↦ minFoldOne (fun i ↦ ramp (m i) (x i))) := by
    intro m
    cases n with
    | zero =>
      exact inTropicalUnitSpan_const 0 hR_pos 1
    | succ d =>
      let s : Fin (d + 1) → ℝ := fun i ↦ -gridPt ((m i : ℤ) - 1)
      have heq_on_B : ∀ x : Fin (d + 1) → ℝ,
          minFoldOne (fun i ↦ ramp (m i) (x i)) =
          h⁻¹ * (h + max 0 ((Finset.univ : Finset (Fin (d + 1))).inf'
              ⟨0, Finset.mem_univ 0⟩ fun i ↦ s i + x i) -
            max h ((Finset.univ : Finset (Fin (d + 1))).inf'
              ⟨0, Finset.mem_univ 0⟩ fun i ↦ s i + x i)) := by
        intro x
        rw [minFoldOne_eq_inf' (fun i ↦ (hramp_bounds (m i) (x i)).2)]
        set U := (Finset.univ : Finset (Fin (d + 1))).inf'
          ⟨0, Finset.mem_univ 0⟩ fun i ↦ s i + x i
        have hclamp : h⁻¹ * (h + max 0 U - max h U) = min 1 (max 0 (U / h)) := by
          rcases le_total U 0 with hU0 | hU0
          · have hUh : U ≤ h := le_trans hU0 hh_pos.le
            have hdiv : U / h ≤ 0 := div_nonpos_of_nonpos_of_nonneg hU0 hh_pos.le
            rw [max_eq_left hU0, max_eq_left hUh, max_eq_left hdiv, min_eq_right zero_le_one]
            ring
          · have hdiv0 : 0 ≤ U / h := div_nonneg hU0 hh_pos.le
            rcases le_total U h with hUh | hUh
            · have hdiv1 : U / h ≤ 1 := (div_le_one hh_pos).mpr hUh
              rw [max_eq_right hU0, max_eq_left hUh, max_eq_right hdiv0, min_eq_right hdiv1]
              field_simp [hh_pos.ne']
              ring
            · have hdiv1 : 1 ≤ U / h := (one_le_div hh_pos).mpr hUh
              rw [max_eq_right hU0, max_eq_right hUh, max_eq_right hdiv0, min_eq_left hdiv1]
              field_simp [hh_pos.ne']
              ring
        rw [hclamp]
        -- Monotonicity of `z ↦ min 1 (max 0 (z / h))` commutes with `Finset.inf'`.
        let φ : ℝ → ℝ := fun z ↦ min 1 (max 0 (z / h))
        have hφ_mono : Monotone φ := fun u v huv ↦
          min_le_min_left 1 (max_le_max_left 0 (div_le_div_of_nonneg_right huv hh_pos.le))
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf'
          ⟨0, Finset.mem_univ 0⟩ fun i ↦ s i + x i
        have hU_eq : U = s i₀ + x i₀ := hi₀
        apply le_antisymm
        · refine le_trans (Finset.inf'_le (fun i ↦ ramp (m i) (x i)) (Finset.mem_univ i₀)) ?_
          have hsi₀ : x i₀ - gridPt ((m i₀ : ℤ) - 1) = s i₀ + x i₀ := by
            dsimp only [s]; ring
          change φ (x i₀ - gridPt ((m i₀ : ℤ) - 1)) ≤ φ U
          rw [hsi₀, ← hU_eq]
        · refine Finset.le_inf' _ _ fun i _ ↦ ?_
          have hsi : x i - gridPt ((m i : ℤ) - 1) = s i + x i := by
            dsimp only [s]; ring
          change φ U ≤ φ (x i - gridPt ((m i : ℤ) - 1))
          rw [hsi]
          exact hφ_mono (Finset.inf'_le (fun i ↦ s i + x i) (Finset.mem_univ i))
      have hspan_inner := inTropicalUnitSpan_smul h⁻¹
        (inTropicalUnitSpan_sub
          (inTropicalUnitSpan_add
            (inTropicalUnitSpan_const (d + 1) hR_pos h)
            (inTropicalUnitSpan_max_min_shift d hR_pos 0 s))
          (inTropicalUnitSpan_max_min_shift d hR_pos h s))
      rcases hspan_inner with ⟨N, β, b, a, hspan_eq⟩
      exact ⟨N, β, b, a, fun x hx ↦ (heq_on_B x).trans (hspan_eq x hx)⟩
  -- Define `basisFn k x` and `approxFn x = ∑ k, G (gridVec k) * basisFn k x`.
  let gridVec : (Fin n → Fin (M + 1)) → (Fin n → ℝ) := fun k i ↦ gridPt (k i).val
  let basisFn : (Fin n → Fin (M + 1)) → (Fin n → ℝ) → ℝ := fun k x ↦
    ∑ ε : Fin n → Bool,
      boolParitySign ε * minFoldOne (fun i ↦ ramp ((k i).val + if ε i then 1 else 0) (x i))
  let approxFn : (Fin n → ℝ) → ℝ := fun x ↦
    ∑ k : Fin n → Fin (M + 1), G (gridVec k) * basisFn k x
  have happrox_span : InTropicalUnitSpan n B approxFn := by
    refine inTropicalUnitSpan_finset_sum Finset.univ _ fun k _ ↦ ?_
    refine inTropicalUnitSpan_smul (G (gridVec k)) ?_
    refine inTropicalUnitSpan_finset_sum Finset.univ _ fun ε _ ↦ ?_
    exact inTropicalUnitSpan_smul (boolParitySign ε)
      (hR_span fun i ↦ (k i).val + if ε i then 1 else 0)
  obtain ⟨widths, net, hlen, hnet_eq⟩ := exists_tropicalFeedforwardNet_of_inSpan hR_pos
    happrox_span L hL
  refine ⟨widths, net, hlen, fun x ↦ ?_⟩
  have hxB : x.1 ∈ B := hΩ_sub_B x.2
  have hxB₃ : x.1 ∈ B₃ := fun i ↦ le_trans (hxB i) (by linarith)
  rw [hnet_eq x.1 hxB]
  -- Bound `|approxFn x.1 - G x.1| < ε / 2` using partition of unity, nonnegativity, and support.
  have hbasis_nonneg : ∀ k : Fin n → Fin (M + 1), 0 ≤ basisFn k x.1 := by
    intro k
    dsimp only [basisFn]
    simp_rw [← foldr_min_eq_minFoldOne]
    have hcond := choquet_box_diff_nonneg n 1
      (fun i ↦ ramp (k i).val (x.1 i))
      (fun i ↦ ramp ((k i).val + 1) (x.1 i))
      zero_le_one
      (fun i ↦ (hramp_bounds _ _).1)
      (fun i ↦ hramp_mono (k i).val (x.1 i))
    have hsum_eq :
        (∑ ε : Fin n → Bool,
          boolParitySign ε *
            Fin.foldr n (fun i acc ↦ min (if ε i then ramp ((k i).val + 1) (x.1 i)
              else ramp (k i).val (x.1 i)) acc) 1) =
        (∑ ε : Fin n → Bool,
          boolParitySign ε *
            Fin.foldr n (fun i acc ↦
              min (ramp ((k i).val + if ε i then 1 else 0) (x.1 i)) acc) 1) := by
      refine Finset.sum_congr rfl fun ε _ ↦ ?_
      congr 1
      have hfun : (fun i (acc : ℝ) ↦ min (if ε i then ramp ((k i).val + 1) (x.1 i)
          else ramp (k i).val (x.1 i)) acc) =
        (fun i (acc : ℝ) ↦ min (ramp ((k i).val + if ε i then 1 else 0) (x.1 i)) acc) := by
        ext i acc
        cases ε i <;> simp
      rw [hfun]
    rw [← hsum_eq]
    exact hcond
  have hbasis_sum : ∑ k : Fin n → Fin (M + 1), basisFn k x.1 = 1 :=
    sum_choquet_grid_telescope n M (fun i q ↦ ramp q (x.1 i))
      (fun i ↦ hramp_zero (hxB i))
      (fun i ↦ hramp_top (hxB i))
      (fun i q ↦ hramp_bounds q (x.1 i))
  have happrox_err : |approxFn x.1 - G x.1| < ε / 2 := by
    have hdecomp : approxFn x.1 - G x.1 =
        ∑ k : Fin n → Fin (M + 1), (G (gridVec k) - G x.1) * basisFn k x.1 := by
      dsimp only [approxFn]
      calc
        (∑ k, G (gridVec k) * basisFn k x.1) - G x.1
            = (∑ k, G (gridVec k) * basisFn k x.1) - G x.1 * (∑ k, basisFn k x.1) := by
          rw [hbasis_sum, mul_one]
        _ = ∑ k, (G (gridVec k) - G x.1) * basisFn k x.1 := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hdecomp]
    have hnear_err : ∀ k : Fin n → Fin (M + 1),
        (∀ i, |x.1 i - gridPt (k i).val| < h) → |G (gridVec k) - G x.1| < ε / 2 := by
      intro k hnear
      have hgrid_B₃ : gridVec k ∈ B₃ := by
        intro i
        dsimp only [gridVec, gridPt]
        have hki : ((k i).val : ℝ) ≤ (M : ℝ) := by
          exact_mod_cast Nat.le_of_lt_succ (k i).isLt
        have hMh : (M : ℝ) * h = 2 * R := mul_div_cancel₀ (2 * R) hM_pos.ne'
        have hlow : -(3 * R) ≤ -R + ((k i).val : ℝ) * h := by
          have : 0 ≤ ((k i).val : ℝ) * h := by positivity
          linarith
        have hhigh : -R + ((k i).val : ℝ) * h ≤ 3 * R := by
          have : ((k i).val : ℝ) * h ≤ 2 * R := by
            rw [← hMh]
            exact mul_le_mul_of_nonneg_right hki hh_pos.le
          linarith
        exact abs_le.mpr ⟨hlow, hhigh⟩
      have hdist_lt : dist (gridVec k) x.1 < δ := by
        rw [dist_pi_lt_iff hδ]
        intro i
        rw [Real.dist_eq, abs_sub_comm]
        exact lt_trans (hnear i) hh_lt_δ
      simpa [Real.dist_eq] using hG_mod (gridVec k) hgrid_B₃ x.1 hxB₃ hdist_lt
    have hterm_le : ∀ k : Fin n → Fin (M + 1),
        |(G (gridVec k) - G x.1) * basisFn k x.1| ≤ (ε / 2) * basisFn k x.1 := by
      intro k
      by_cases hfar : ∃ i₀ : Fin n, h ≤ |x.1 i₀ - gridPt (k i₀).val|
      · rcases hfar with ⟨i₀, hi₀⟩
        have hb0 : basisFn k x.1 = 0 :=
          sum_choquet_eq_zero_of_coord_eq (fun i q ↦ ramp q (x.1 i)) k i₀
            (hramp_support (k i₀).val (x.1 i₀) hi₀)
        simp [hb0]
      · push Not at hfar
        rw [abs_mul, abs_of_nonneg (hbasis_nonneg k)]
        exact mul_le_mul_of_nonneg_right (hnear_err k hfar).le (hbasis_nonneg k)
    obtain ⟨k₀, _, hk₀_pos⟩ : ∃ k₀ ∈ (Finset.univ : Finset (Fin n → Fin (M + 1))),
        0 < basisFn k₀ x.1 := by
      by_contra! hall
      have hzero : ∑ k : Fin n → Fin (M + 1), basisFn k x.1 = 0 :=
        Finset.sum_eq_zero fun k hk ↦ le_antisymm (hall k hk) (hbasis_nonneg k)
      linarith [hbasis_sum]
    have hfar_false : ¬ ∃ i₀ : Fin n, h ≤ |x.1 i₀ - gridPt (k₀ i₀).val| := by
      rintro ⟨i₀, hi₀⟩
      have hb0 := sum_choquet_eq_zero_of_coord_eq (fun i q ↦ ramp q (x.1 i)) k₀ i₀
        (hramp_support (k₀ i₀).val (x.1 i₀) hi₀)
      exact hk₀_pos.ne' hb0
    push Not at hfar_false
    have hstrict₀ : |(G (gridVec k₀) - G x.1) * basisFn k₀ x.1| < (ε / 2) * basisFn k₀ x.1 := by
      rw [abs_mul, abs_of_pos hk₀_pos]
      exact mul_lt_mul_of_pos_right (hnear_err k₀ hfar_false) hk₀_pos
    calc
      |∑ k, (G (gridVec k) - G x.1) * basisFn k x.1|
          ≤ ∑ k, |(G (gridVec k) - G x.1) * basisFn k x.1| := Finset.abs_sum_le_sum_abs _ _
      _ < ∑ k, (ε / 2) * basisFn k x.1 :=
        Finset.sum_lt_sum (fun k _ ↦ hterm_le k) ⟨k₀, Finset.mem_univ k₀, hstrict₀⟩
      _ = (ε / 2) * ∑ k, basisFn k x.1 := (Finset.mul_sum _ _ _).symm
      _ = ε / 2 := by rw [hbasis_sum, mul_one]
  have hGf : |G x.1 - f x| < ε / 2 := hG_approx x
  calc
    |approxFn x.1 - f x| = |(approxFn x.1 - G x.1) + (G x.1 - f x)| := by ring_nf
    _ ≤ |approxFn x.1 - G x.1| + |G x.1 - f x| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add happrox_err hGf
    _ = ε := add_halves ε

/-- Sharpness of the linear output layer `\eqref{eqn_onelayer}` in Proposition 3.5.1: every pure
stack of tropical units `TropicalHiddenStack` (without subtraction or negative output weights) is
coordinatewise monotone, and hence cannot approximate `x ↦ -x_0` on `[0, 1]^n` (`n ≥ 1`) within
`ε = 1 / 2` (`## Formalization Notes`). -/
theorem tropicalHiddenStack_monotone {inDim outDim : ℕ} {widths : List ℕ}
    (stack : TropicalHiddenStack inDim widths outDim) :
    Monotone stack.eval := by
  have hlayer_mono : ∀ {aDim bDim : ℕ} (layer : TropicalLayer aDim bDim),
      Monotone layer.eval := by
    intro aDim bDim layer x y hxy r
    rw [TropicalLayer.eval, TropicalLayer.eval, tropicalUnit_le_iff]
    refine ⟨le_tropicalUnit_bias _ _ y, fun i ↦ ?_⟩
    linarith [hxy i, le_tropicalUnit_coord (layer.bias r) (layer.shift r) y i]
  induction stack with
  | single layer => exact hlayer_mono layer
  | cons layer rest ih => exact ih.comp (hlayer_mono layer)

/-- Concrete non-vacuity witness for Proposition 3.5.1 on `[0, 1]^2 ⊆ ℝ^2` approximating the
non-linear continuous function `(x_0, x_1) ↦ x_0 * x_1 - x_1` within `1 / 10` using a depth-2
multilayer tropical neural network. -/
theorem nonvacuous_proposition_3_5_1 :
    let Ω : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
    ∃ (widths : List ℕ) (net : TropicalFeedforwardNet 2 widths),
      widths.length = 2 ∧ ∀ x : Ω, |net.eval x.1 - (x.1 0 * x.1 1 - x.1 1)| < 1 / 10 := by
  dsimp only
  let Ω : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  have hΩ : IsCompact Ω := isCompact_univ_pi fun _ ↦ isCompact_Icc
  let f : C(Ω, ℝ) :=
    ⟨fun x ↦ x.1 0 * x.1 1 - x.1 1,
      (((continuous_apply 0).comp continuous_subtype_val).mul
        ((continuous_apply 1).comp continuous_subtype_val)).sub
        ((continuous_apply 1).comp continuous_subtype_val)⟩
  exact proposition_3_5_1_universal_approx hΩ f (by decide : 1 ≤ 2) (by norm_num : (0 : ℝ) < 1 / 10)

end Section3_5

end Papers.arxiv_2101_00717
