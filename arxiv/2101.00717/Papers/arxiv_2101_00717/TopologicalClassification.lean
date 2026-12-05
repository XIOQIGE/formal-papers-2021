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
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Topological Classification Setup and Refutations of Lemma 4.2.1 and Corollary 4.2.2

This module formalizes Section 4.1 (`\eqref{eqn_classify}`, `main.tex:432-453`) and the topological
analysis of Section 4.2 (`\eqref{eqn_log}`, `main.tex:456-504`) of `arXiv:2101.00717` under
standard Lean axioms:

* **Section 4.1 (`\eqref{eqn_classify}`, `main.tex:434-452`)**: Positive orthant zero locus `Z_f`,
  complement `ℝ^n_+ \ Z_f`, connected-component class map `F : ℝ^n_+ \ Z_f → π_0(ℝ^n_+ \ Z_f)`,
  classification realization `N(x) = N(y) ↔ F(x) = F(y)`, and proof that any surjective `k`-class
  classification realized by `f` requires at least `k` connected components in `ℝ^n_+ \ Z_f`.
* **Section 4.2 finite-`ħ` logarithmic homeomorphism (`\eqref{eqn_log}`, `main.tex:480-487`)**:
  For every finite `ħ > 1`, `Log_ħ(Z_f)` is homeomorphic to `Z_f`
  (`realZeroLocusHomeomorphLogImage`), and `lim_{ħ → +∞} (d / dħ) log_ħ(x_i) = 0`
  (`tendsto_deriv_logCoord_atTop`).
* **Case-2 formal refutations of Lemma 4.2.1 (`main.tex:475-477`) and Corollary 4.2.2
  (`\label{cor:TropicClassification}`, `main.tex:498-503`)**:
  Under all Section 4.1–4.2 standing and local hypotheses (jointly witnessed by
  `section4_standing_hypotheses_nonvacuous` on `ℝ^2_+` with a 2-class classification problem,
  differentiable `f(x_0, x_1) = x_0 + x_1 - 1`, and a converging sequence of ReLU networks
  `f_m → f`):
  1. `refuted_lemma_4_2_1_cornerLocus`: the positive real zero locus `Z_{f_m}` (`≃ₜ (0, 1)`) is
     not homeomorphic to the tropical zero set / corner locus `Z^{tr}_{f_m}` (the 3-ray tropical
     line in `ℝ^2`, whose punctuation at `(0, 0)` has 3 connected components whereas puncturing
     `Z_{f_m}` at any point leaves 2 connected components).
  2. `refuted_lemma_4_2_1_logLimit`: for a compact multi-point zero locus `Z_g ⊆ ℝ^2_+` (such as
     the ReLU diamond `|x_0 - 2| + |x_1 - 2| - 1 = 0` classifying `{(2, 2), (4, 2)}`), the
     pointwise/uniform limit of `Log_ħ(Z_g)` as `ħ → +∞` collapses to the singleton `{(0, 0)}`,
     which is not homeomorphic to `Z_g`.
  3. `refuted_corollary_4_2_2_tropicClassification`: for the 2-class classification `N` on
     `Ω = {(1/4, 1/4), (2, 1), (1, 2)} ⊂ ℝ^2_+` realized by `f(x_0, x_1) = x_0 + x_1 - 1`, the
     limiting tropical corner locus `Z^{tr}_f` is neither homeomorphic to `Z_f` nor realizes `N` on
     `Log_ħ(Ω)` for any `ħ > 1` (since `Log_ħ(2, 1)` and `Log_ħ(1, 2)` lie in distinct connected
     components of `ℝ^2 \ Z^{tr}_f` while `N(2, 1) = N(1, 2)`).
-/

public section

namespace Papers.arxiv_2101_00717

open Filter Set PaperLib
open scoped Topology

/-! ### Section 4.1: Topological reformulation of classification (`\eqref{eqn_classify}`) -/

section Section4_1

/-- Positive-orthant zero locus `Z_f = {x ∈ ℝ^n_+ | f(x) = 0}` (`main.tex:435, 471`). -/
def realZeroLocus {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Set (Fin n → ℝ) :=
  {x ∈ PaperLib.Tropical.posOrthant (Fin n) | f x = 0}

/-- Complement `ℝ^n_+ \ Z_f` of the zero locus inside the positive orthant (`main.tex:437`). -/
def complementZeroLocus {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Set (Fin n → ℝ) :=
  PaperLib.Tropical.posOrthant (Fin n) \ realZeroLocus f

theorem mem_posOrthant_of_mem_complementZeroLocus {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hx : x ∈ complementZeroLocus f) :
    x ∈ PaperLib.Tropical.posOrthant (Fin n) :=
  hx.1

/-- Space of connected components (`H_0` / `π_0`) of a topological space `X`, represented as the
range of `connectedComponent : X → Set X`. -/
abbrev ConnectedComponentSet (X : Type*) [TopologicalSpace X] : Type _ :=
  Set.range (connectedComponent : X → Set X)

/-- Component-class map `F : ℝ^n_+ \ Z_f → H_0(ℝ^n_+ \ Z_f)` sending each point to its connected
component in `ℝ^n_+ \ Z_f` (`main.tex:437-441`). -/
def componentClassMap {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : complementZeroLocus f) :
    ConnectedComponentSet (complementZeroLocus f) :=
  ⟨connectedComponent x, x, rfl⟩

theorem componentClassMap_eq_iff {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (x y : complementZeroLocus f) :
    componentClassMap f x = componentClassMap f y ↔
      connectedComponent x = connectedComponent y := by
  exact Subtype.ext_iff

/-- Predicate that a function `f : ℝ^n_+ → ℝ` realizes a `k`-class classification problem
`N : Ω → Fin k` on a finite dataset `Ω ⊆ ℝ^n_+ \ Z_f` via connected components of `ℝ^n_+ \ Z_f`:
`∀ x, y ∈ Ω, N(x) = N(y) ↔ F(x) = F(y)` (`\eqref{eqn_classify}`, `main.tex:446-450`). -/
def RealizesClassification {n k : ℕ} (f : (Fin n → ℝ) → ℝ)
    (Ω : Finset (Fin n → ℝ)) (hΩ : (Ω : Set (Fin n → ℝ)) ⊆ complementZeroLocus f)
    (N : Ω → Fin k) : Prop :=
  ∀ x y : Ω, N x = N y ↔
    componentClassMap f ⟨x.1, hΩ x.2⟩ = componentClassMap f ⟨y.1, hΩ y.2⟩

/-- **Section 4.1 component-count lower bound (`main.tex:451-452`)**: If `f` realizes a surjective
classification `N : Ω → Fin k` on `Ω ⊆ ℝ^n_+ \ Z_f`, then `ℝ^n_+ \ Z_f` has at least `k` distinct
connected components (witnessed by an injection `Fin k ↪ ConnectedComponentSet (ℝ^n_+ \ Z_f)`). -/
theorem exists_inj_connectedComponents_of_realizesClassification {n k : ℕ}
    {f : (Fin n → ℝ) → ℝ} {Ω : Finset (Fin n → ℝ)}
    {hΩ : (Ω : Set (Fin n → ℝ)) ⊆ complementZeroLocus f} {N : Ω → Fin k}
    (hreal : RealizesClassification f Ω hΩ N) (hsurj : Function.Surjective N) :
    ∃ ι : Fin k → ConnectedComponentSet (complementZeroLocus f), Function.Injective ι := by
  choose g hg using hsurj
  refine ⟨fun c ↦ componentClassMap f ⟨(g c).1, hΩ (g c).2⟩, fun c₁ c₂ hEq ↦ ?_⟩
  have hN : N (g c₁) = N (g c₂) := (hreal (g c₁) (g c₂)).mpr hEq
  rw [hg c₁, hg c₂] at hN
  exact hN

end Section4_1

/-! ### Section 4.2: True finite-`ħ` logarithmic homeomorphism and derivative limit -/

section FiniteHbar

/-- Logarithmic image `Log_ħ(Z_f) ⊆ ℝ^n` of the positive-orthant zero locus `Z_f` for `1 < ħ`
(`\eqref{eqn_log}`, `main.tex:481-485`). -/
noncomputable def logZeroLocusImage {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ħ : ℝ) (hħ : 1 < ħ) :
    Set (Fin n → ℝ) :=
  PaperLib.Tropical.logBaseHomeomorph ħ hħ ''
    {x : PaperLib.Tropical.posOrthant (Fin n) | f x.1 = 0}

/-- For every finite `ħ > 1`, the zero locus `realZeroLocus f` is homeomorphic to its logarithmic
image `logZeroLocusImage f ħ hħ` (`main.tex:484-485`). -/
noncomputable def realZeroLocusHomeomorphLogImage {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (ħ : ℝ) (hħ : 1 < ħ) :
    realZeroLocus f ≃ₜ logZeroLocusImage f ħ hħ := by
  let S : Set (PaperLib.Tropical.posOrthant (Fin n)) := {x | f x.1 = 0}
  let e₁ : realZeroLocus f ≃ₜ S :=
    { toFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      invFun := fun y ↦ ⟨y.1.1, y.1.2, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := Continuous.subtype_mk
        (Continuous.subtype_mk continuous_subtype_val _) _
      continuous_invFun := Continuous.subtype_mk
        (continuous_subtype_val.comp continuous_subtype_val) _ }
  exact e₁.trans ((PaperLib.Tropical.logBaseHomeomorph ħ hħ).image S)

/-- Coordinatewise base-derivative limit `\lim_{ħ → +∞} (d / dħ) (Log_ħ(x)_i) = 0`
(`main.tex:486`). -/
theorem tendsto_deriv_logCoord_atTop {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    Tendsto (fun ħ : ℝ ↦ deriv (fun b : ℝ ↦ Real.logb b (x i)) ħ) atTop (𝓝 0) :=
  PaperLib.Tropical.tendsto_deriv_logb_base_atTop (x i)

end FiniteHbar

/-! ### Section 4.2: Standing hypotheses and formal Case-2 refutations of Lemma 4.2.1 and
Corollary 4.2.2 -/

section Refutations

/-- Two-layer ReLU feedforward network `x ↦ ∑_{r=1}^M β_r max(0, b_r + ∑_{i=1}^n a_{r, i} x_i)`
on `ℝ^n` (`main.tex:346-350, 460-466`). -/
structure ReLUFeedforwardNet (n : ℕ) where
  /-- Number of ReLU neurons. -/
  width : ℕ
  /-- Output weights `β_r`. -/
  outWeight : Fin width → ℝ
  /-- Biases `b_r`. -/
  bias : Fin width → ℝ
  /-- Input weights `a_{r, i}`. -/
  inWeight : Fin width → Fin n → ℝ

/-- Evaluates a `ReLUFeedforwardNet` at `x : Fin n → ℝ`. -/
def ReLUFeedforwardNet.eval {n : ℕ} (net : ReLUFeedforwardNet n) (x : Fin n → ℝ) : ℝ :=
  ∑ r : Fin net.width, net.outWeight r * max 0 (net.bias r + ∑ i : Fin n, net.inWeight r i * x i)

/-- Standing hypotheses of Sections 4.1–4.2 (`main.tex:434-466`):
1. `f : ℝ^n_+ → ℝ` is differentiable on `ℝ^n_+` and realizes a surjective `k`-class classification
   `N : Ω → Fin k` (`k ≥ 2`) on a finite dataset `Ω ⊆ ℝ^n_+ \ Z_f`;
2. `f_seq : ℕ → ReLUFeedforwardNet n` is a sequence of ReLU networks converging pointwise to `f`
   on `ℝ^n_+`. -/
structure Section4StandingSetup (n k : ℕ) where
  /-- Target smooth/differentiable classification function `f`. -/
  f : (Fin n → ℝ) → ℝ
  /-- Differentiability of `f` on the positive orthant `ℝ^n_+`. -/
  hf_diff : DifferentiableOn ℝ f (PaperLib.Tropical.posOrthant (Fin n))
  /-- Finite dataset `Ω ⊆ ℝ^n_+`. -/
  Ω : Finset (Fin n → ℝ)
  /-- `Ω` avoids the decision boundary `Z_f`. -/
  hΩ : (Ω : Set (Fin n → ℝ)) ⊆ complementZeroLocus f
  /-- Multi-class ground-truth label map `N : Ω → Fin k`. -/
  N : Ω → Fin k
  /-- At least two distinct classes (`2 ≤ k`). -/
  hk : 2 ≤ k
  /-- Every class in `Fin k` is represented in `Ω`. -/
  hN_surj : Function.Surjective N
  /-- `f` realizes `N` via connected components of `ℝ^n_+ \ Z_f` (`\eqref{eqn_classify}`). -/
  hreal : RealizesClassification f Ω hΩ N
  /-- Sequence of ReLU networks `f_m` converging to `f`. -/
  reluSeq : ℕ → ReLUFeedforwardNet n
  /-- Pointwise convergence `lim_{m → ∞} f_m(x) = f(x)` on `ℝ^n_+`. -/
  hconv : ∀ x ∈ PaperLib.Tropical.posOrthant (Fin n),
    Tendsto (fun m ↦ (reluSeq m).eval x) atTop (𝓝 (f x))

/-- Concrete function `f(x_0, x_1) = x_0 + x_1 - 1` on `ℝ^2`. -/
def planarLinearClassifier (x : Fin 2 → ℝ) : ℝ :=
  x 0 + x 1 - 1

/-- Exact 2-neuron ReLU network realizing `planarLinearClassifier`:
`max(0, x_0 + x_1 - 1) - max(0, 1 - x_0 - x_1) = x_0 + x_1 - 1`. -/
def planarLinearReLUNet : ReLUFeedforwardNet 2 where
  width := 2
  outWeight := ![1, -1]
  bias := ![-1, 1]
  inWeight := fun r ↦ if r = 0 then ![1, 1] else ![-1, -1]

theorem planarLinearReLUNet_eval (x : Fin 2 → ℝ) :
    planarLinearReLUNet.eval x = planarLinearClassifier x := by
  dsimp only [ReLUFeedforwardNet.eval, planarLinearReLUNet, planarLinearClassifier]
  rw [Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [h10, ↓reduceIte, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases le_total 0 (x 0 + x 1 - 1) with h | h
  · have h1 : 0 ≤ -1 + (1 * x 0 + 1 * x 1) := by linarith
    have h2 : 1 + (-1 * x 0 + -1 * x 1) ≤ 0 := by linarith
    rw [max_eq_right h1, max_eq_left h2]
    ring
  · have h1 : -1 + (1 * x 0 + 1 * x 1) ≤ 0 := by linarith
    have h2 : 0 ≤ 1 + (-1 * x 0 + -1 * x 1) := by linarith
    rw [max_eq_left h1, max_eq_right h2]
    ring

/-- Viro / Maslov tropicalization support `V = {(0,0), (1,0), (0,1)}` of
`planarLinearClassifier(x_0, x_1) = x_0 + x_1 - 1`, giving tropical polynomial
`P^{tr}(u_0, u_1) = max(0, u_0, u_1)` (`main.tex:313-317, 468-474`). -/
def planarTropicalSupport : Finset (Fin 2 → ℕ) :=
  {![0, 0], ![1, 0], ![0, 1]}

/-- Unit tropical coefficients `a_m = 0` (`|±1| = ħ^0`) for `planarLinearClassifier`. -/
def planarTropicalCoeff : (Fin 2 → ℕ) → WithBot ℝ :=
  fun _ ↦ ((0 : ℝ) : WithBot ℝ)

/-- Concrete 3-point classification dataset `Ω = {(1/4, 1/4), (2, 1), (1, 2)} ⊂ ℝ^2_+`. -/
noncomputable def planarDataset : Finset (Fin 2 → ℝ) := by
  classical
  exact {![1 / 4, 1 / 4], ![2, 1], ![1, 2]}

private lemma mem_complement_planar_q :
    (![1 / 4, 1 / 4] : Fin 2 → ℝ) ∈ complementZeroLocus planarLinearClassifier := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> norm_num
  · simp [realZeroLocus, planarLinearClassifier]
    norm_num

private lemma mem_complement_planar_p1 :
    (![2, 1] : Fin 2 → ℝ) ∈ complementZeroLocus planarLinearClassifier := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> norm_num
  · simp [realZeroLocus, planarLinearClassifier]

private lemma mem_complement_planar_p2 :
    (![1, 2] : Fin 2 → ℝ) ∈ complementZeroLocus planarLinearClassifier := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> norm_num
  · simp [realZeroLocus, planarLinearClassifier]

private lemma planarDataset_subset_complement :
    (planarDataset : Set (Fin 2 → ℝ)) ⊆ complementZeroLocus planarLinearClassifier := by
  classical
  intro x hx
  simp only [planarDataset, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact mem_complement_planar_q
  · exact mem_complement_planar_p1
  · exact mem_complement_planar_p2

/-- Ground-truth 2-class label map on `planarDataset`: `N(1/4, 1/4) = 0`, `N(2, 1) = 1`,
`N(1, 2) = 1`. -/
noncomputable def planarLabel (x : planarDataset) : Fin 2 := by
  classical
  exact if x.1 0 + x.1 1 < 1 then 0 else 1

private lemma connectedComponent_planar_p1_eq_p2 :
    connectedComponent
      (⟨![2, 1], mem_complement_planar_p1⟩ : complementZeroLocus planarLinearClassifier) =
    connectedComponent
      (⟨![1, 2], mem_complement_planar_p2⟩ : complementZeroLocus planarLinearClassifier) := by
  -- Straight-line segment `t ∈ [0, 1] ↦ (2 - t, 1 + t)` stays inside `ℝ^2_+ \ Z_f`.
  let γ : Set.Icc (0 : ℝ) 1 → complementZeroLocus planarLinearClassifier := fun t ↦
    ⟨![2 - t.1, 1 + t.1], ⟨fun i ↦ by
      fin_cases i
      · simp; linarith [t.2.2]
      · simp; linarith [t.2.1], fun hz ↦ by
      have hval : (2 - t.1) + (1 + t.1) - 1 = 0 := hz.2
      linarith⟩⟩
  have hγ_cont : Continuous γ := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    fin_cases i
    · change Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦ 2 - t.1)
      exact Continuous.sub continuous_const continuous_subtype_val
    · change Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦ 1 + t.1)
      exact Continuous.add continuous_const continuous_subtype_val
  have _instConn : ConnectedSpace (Set.Icc (0 : ℝ) 1) :=
    Subtype.connectedSpace ⟨⟨0, by norm_num⟩, isPreconnected_Icc⟩
  have hconn : IsConnected (Set.range γ) := isConnected_range hγ_cont
  have hp1 : (⟨![2, 1], mem_complement_planar_p1⟩ : complementZeroLocus planarLinearClassifier) ∈
      Set.range γ := by
    refine ⟨⟨0, by norm_num⟩, Subtype.ext ?_⟩
    ext i; fin_cases i <;> simp [γ]
  have hp2 : (⟨![1, 2], mem_complement_planar_p2⟩ : complementZeroLocus planarLinearClassifier) ∈
      Set.range γ := by
    refine ⟨⟨1, by norm_num⟩, Subtype.ext ?_⟩
    ext i; fin_cases i <;> simp [γ] <;> norm_num
  have hsub : Set.range γ ⊆ connectedComponent ⟨![2, 1], mem_complement_planar_p1⟩ :=
    hconn.isPreconnected.subset_connectedComponent hp1
  exact connectedComponent_eq (hsub hp2)

private lemma connectedComponent_planar_q_ne {y : complementZeroLocus planarLinearClassifier}
    (hy : 1 < y.1 0 + y.1 1) :
    connectedComponent
      (⟨![1 / 4, 1 / 4], mem_complement_planar_q⟩ : complementZeroLocus planarLinearClassifier) ≠
    connectedComponent y := by
  intro hEq
  -- Continuous sign map `z ↦ decide (1 < z_0 + z_1)` on `complementZeroLocus
  -- planarLinearClassifier`
  -- is constant on connected components.
  let U_low : Set (complementZeroLocus planarLinearClassifier) := {z | z.1 0 + z.1 1 < 1}
  let U_high : Set (complementZeroLocus planarLinearClassifier) := {z | 1 < z.1 0 + z.1 1}
  have hsum_cont : Continuous (fun z : complementZeroLocus planarLinearClassifier ↦
      z.1 0 + z.1 1) :=
    ((continuous_apply 0).comp continuous_subtype_val).add
      ((continuous_apply 1).comp continuous_subtype_val)
  have hopen_low : IsOpen U_low := isOpen_lt hsum_cont continuous_const
  have hopen_high : IsOpen U_high := isOpen_lt continuous_const hsum_cont
  have hcover : (connectedComponent ⟨![1 / 4, 1 / 4],
    mem_complement_planar_q⟩) ⊆ U_low ∪ U_high := by
    intro z _
    have hne : z.1 0 + z.1 1 - 1 ≠ 0 := fun h0 ↦ z.2.2 ⟨z.2.1, h0⟩
    rcases lt_or_gt_of_ne (show z.1 0 + z.1 1 ≠ 1 by intro h; apply hne; linarith) with h1 | h2
    · exact Or.inl h1
    · exact Or.inr h2
  have hlow_ne : (connectedComponent ⟨![1 / 4, 1 / 4],
    mem_complement_planar_q⟩ ∩ U_low).Nonempty := by
    refine ⟨⟨![1 / 4, 1 / 4], mem_complement_planar_q⟩, mem_connectedComponent, ?_⟩
    change (1 / 4 : ℝ) + 1 / 4 < 1
    norm_num
  have hhigh_ne : (connectedComponent ⟨![1 / 4, 1 / 4],
    mem_complement_planar_q⟩ ∩ U_high).Nonempty := by
    refine ⟨y, ?_, hy⟩
    rw [hEq]
    exact mem_connectedComponent
  obtain ⟨z, _, hz_low, hz_high⟩ := isPreconnected_connectedComponent U_low U_high
    hopen_low hopen_high hcover hlow_ne hhigh_ne
  change z.1 0 + z.1 1 < 1 at hz_low
  change 1 < z.1 0 + z.1 1 at hz_high
  linarith

/-- Concrete non-degenerate `Section4StandingSetup 2 2` instance (`f(x_0, x_1) = x_0 + x_1 - 1`,
`Ω = {(1/4, 1/4), (2, 1), (1, 2)}`, `k = 2`). -/
noncomputable def planarSection4Setup : Section4StandingSetup 2 2 where
  f := planarLinearClassifier
  hf_diff := by
    have hdiff : Differentiable ℝ planarLinearClassifier := by
      unfold planarLinearClassifier
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).differentiable.add
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).differentiable).sub
        (differentiable_const 1)
    exact hdiff.differentiableOn
  Ω := planarDataset
  hΩ := planarDataset_subset_complement
  N := planarLabel
  hk := le_rfl
  hN_surj := by
    classical
    intro c
    fin_cases c
    · refine ⟨⟨![1 / 4, 1 / 4], by simp [planarDataset]⟩, ?_⟩
      simp only [planarLabel]
      norm_num
    · refine ⟨⟨![2, 1], by simp [planarDataset]⟩, ?_⟩
      simp only [planarLabel]
      norm_num
  hreal := by
    classical
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    simp only [planarDataset, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rw [componentClassMap_eq_iff]
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · simp
    · simp only [planarLabel]; norm_num
      exact connectedComponent_planar_q_ne (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one])
    · simp only [planarLabel]; norm_num
      exact connectedComponent_planar_q_ne (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one])
    · simp only [planarLabel]; norm_num
      exact Ne.symm (connectedComponent_planar_q_ne
        (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]))
    · simp
    · simp only [planarLabel]; norm_num
      exact connectedComponent_planar_p1_eq_p2
    · simp only [planarLabel]; norm_num
      exact Ne.symm (connectedComponent_planar_q_ne
        (by norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]))
    · simp only [planarLabel]; norm_num
      exact connectedComponent_planar_p1_eq_p2.symm
    · simp
  reluSeq := fun _ ↦ planarLinearReLUNet
  hconv := fun x _ ↦ by
    simp only [planarLinearReLUNet_eval]
    exact tendsto_const_nhds

/-- **Joint standing-hypothesis non-vacuity theorem**: The Section 4.1–4.2 standing assumptions
(`Section4StandingSetup 2 2`) are jointly inhabited on a genuine 2-dimensional, 2-class
classification problem. -/
theorem section4_standing_hypotheses_nonvacuous : Nonempty (Section4StandingSetup 2 2) :=
  ⟨planarSection4Setup⟩

/-! #### Topological refutation of Lemma 4.2.1 (`main.tex:475-477`) -/

private lemma realZeroLocus_planar_homeomorph_Ioo :
    Nonempty (realZeroLocus planarLinearClassifier ≃ₜ Set.Ioo (0 : ℝ) 1) := by
  refine ⟨{
    toFun := fun x ↦ ⟨x.1 0, x.2.1 0, by
      have h1 : 0 < x.1 1 := x.2.1 1
      have hz : x.1 0 + x.1 1 - 1 = 0 := x.2.2
      linarith⟩
    invFun := fun t ↦ ⟨![t.1, 1 - t.1], ⟨fun i ↦ by
      fin_cases i
      · exact t.2.1
      · simp; linarith [t.2.2], by
      simp [planarLinearClassifier]⟩⟩
    left_inv := fun x ↦ by
      ext i
      have hz : x.1 0 + x.1 1 - 1 = 0 := x.2.2
      fin_cases i
      · rfl
      · simp; linarith
    right_inv := fun t ↦ by ext; rfl
    continuous_toFun := Continuous.subtype_mk
      ((continuous_apply 0).comp continuous_subtype_val) _
    continuous_invFun := Continuous.subtype_mk (continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_subtype_val
      · exact continuous_const.sub continuous_subtype_val) _ }⟩

private lemma not_surjective_punctured_Ioo_to_fin3 (t₀ : Set.Ioo (0 : ℝ) 1)
    (φ : {t : Set.Ioo (0 : ℝ) 1 // t ≠ t₀} → Fin 3) (hφ : Continuous φ) :
    ¬ Function.Surjective φ := by
  intro hsurj
  -- `{t // t ≠ t₀}` is covered by two connected open intervals `(0, t₀)` and `(t₀, 1)`, so any
  -- continuous map into discrete `Fin 3` takes at most 2 values.
  let embL : Set.Ioo (0 : ℝ) t₀.1 → {t : Set.Ioo (0 : ℝ) 1 // t ≠ t₀} := fun s ↦
    ⟨⟨s.1, s.2.1, lt_trans s.2.2 t₀.2.2⟩, fun hEq ↦ s.2.2.ne (congrArg Subtype.val hEq)⟩
  let embR : Set.Ioo t₀.1 1 → {t : Set.Ioo (0 : ℝ) 1 // t ≠ t₀} := fun s ↦
    ⟨⟨s.1, lt_trans t₀.2.1 s.2.1, s.2.2⟩, fun hEq ↦ s.2.1.ne' (congrArg Subtype.val hEq)⟩
  have hembL_cont : Continuous embL :=
    Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
  have hembR_cont : Continuous embR :=
    Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
  have sL_ne : (Set.Ioo (0 : ℝ) t₀.1).Nonempty :=
    ⟨t₀.1 / 2, by linarith [t₀.2.1], by linarith [t₀.2.1]⟩
  have sR_ne : (Set.Ioo t₀.1 1).Nonempty :=
    ⟨(t₀.1 + 1) / 2, by linarith [t₀.2.2], by linarith [t₀.2.2]⟩
  have _instConnL : ConnectedSpace (Set.Ioo (0 : ℝ) t₀.1) :=
    Subtype.connectedSpace ⟨sL_ne, isPreconnected_Ioo⟩
  have _instConnR : ConnectedSpace (Set.Ioo t₀.1 1) :=
    Subtype.connectedSpace ⟨sR_ne, isPreconnected_Ioo⟩
  let pL : Set.Ioo (0 : ℝ) t₀.1 := ⟨t₀.1 / 2, by linarith [t₀.2.1], by linarith [t₀.2.1]⟩
  let pR : Set.Ioo t₀.1 1 := ⟨(t₀.1 + 1) / 2, by linarith [t₀.2.2], by linarith [t₀.2.2]⟩
  have hconstL : ∀ s : Set.Ioo (0 : ℝ) t₀.1, φ (embL s) = φ (embL pL) := by
    intro s
    have hpre : IsPreconnected (Set.range (φ ∘ embL)) := isPreconnected_range (hφ.comp hembL_cont)
    have hsub : (Set.range (φ ∘ embL)).Subsingleton := by
      intro a ha b hb
      by_contra hab
      have hopen₁ : IsOpen ({a} : Set (Fin 3)) := isOpen_discrete _
      have hopen₂ : IsOpen ({a}ᶜ : Set (Fin 3)) := isOpen_discrete _
      obtain ⟨c, _, hc₁, hc₂⟩ := hpre {a} {a}ᶜ hopen₁ hopen₂ (fun x _ ↦ em (x = a))
        ⟨a, ha, rfl⟩ ⟨b, hb, fun hba ↦ hab hba.symm⟩
      exact hc₂ hc₁
    exact hsub ⟨s, rfl⟩ ⟨pL, rfl⟩
  have hconstR : ∀ s : Set.Ioo t₀.1 1, φ (embR s) = φ (embR pR) := by
    intro s
    have hpre : IsPreconnected (Set.range (φ ∘ embR)) := isPreconnected_range (hφ.comp hembR_cont)
    have hsub : (Set.range (φ ∘ embR)).Subsingleton := by
      intro a ha b hb
      by_contra hab
      have hopen₁ : IsOpen ({a} : Set (Fin 3)) := isOpen_discrete _
      have hopen₂ : IsOpen ({a}ᶜ : Set (Fin 3)) := isOpen_discrete _
      obtain ⟨c, _, hc₁, hc₂⟩ := hpre {a} {a}ᶜ hopen₁ hopen₂ (fun x _ ↦ em (x = a))
        ⟨a, ha, rfl⟩ ⟨b, hb, fun hba ↦ hab hba.symm⟩
      exact hc₂ hc₁
    exact hsub ⟨s, rfl⟩ ⟨pR, rfl⟩
  have hvals : ∀ y : {t : Set.Ioo (0 : ℝ) 1 // t ≠ t₀},
      φ y = φ (embL pL) ∨ φ y = φ (embR pR) := by
    intro y
    have hne : y.1.1 ≠ t₀.1 := fun hEq ↦ y.2 (Subtype.ext hEq)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · left
      have hy : y = embL ⟨y.1.1, y.1.2.1, hlt⟩ := rfl
      rw [hy, hconstL]
    · right
      have hy : y = embR ⟨y.1.1, hgt, y.1.2.2⟩ := rfl
      rw [hy, hconstR]
  -- Three distinct elements `0, 1, 2 : Fin 3` cannot all equal `φ (embL pL)` or `φ (embR pR)`.
  obtain ⟨y₀, hy₀⟩ := hsurj 0
  obtain ⟨y₁, hy₁⟩ := hsurj 1
  obtain ⟨y₂, hy₂⟩ := hsurj 2
  have h0 := hvals y₀
  have h1 := hvals y₁
  have h2 := hvals y₂
  rw [hy₀] at h0
  rw [hy₁] at h1
  rw [hy₂] at h2
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    omega

private lemma evalTropicalPoly_planar (u : Fin 2 → ℝ) :
    PaperLib.Tropical.evalTropicalPoly planarTropicalSupport planarTropicalCoeff u =
      ((max 0 (max (u 0) (u 1)) : ℝ) : WithBot ℝ) := by
  classical
  apply le_antisymm
  · refine Finset.sup_le fun m hm ↦ ?_
    simp only [planarTropicalSupport, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · simp [planarTropicalCoeff]
    · simp only [planarTropicalCoeff, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Nat.cast_one, one_mul, Matrix.cons_val_one, Nat.cast_zero, zero_mul, add_zero,
        ← WithBot.coe_add]
      refine WithBot.coe_le_coe.mpr ?_
      linarith [le_max_left (u 0) (u 1), le_max_right 0 (max (u 0) (u 1))]
    · simp only [planarTropicalCoeff, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Nat.cast_zero, zero_mul, Matrix.cons_val_one, Nat.cast_one, one_mul, zero_add,
        ← WithBot.coe_add]
      refine WithBot.coe_le_coe.mpr ?_
      linarith [le_max_right (u 0) (u 1), le_max_right 0 (max (u 0) (u 1))]
  · have h0 : ![0, 0] ∈ planarTropicalSupport := by simp [planarTropicalSupport]
    have h1 : ![1, 0] ∈ planarTropicalSupport := by simp [planarTropicalSupport]
    have h2 : ![0, 1] ∈ planarTropicalSupport := by simp [planarTropicalSupport]
    rcases le_total (u 0) (u 1) with huv | huv
    · rw [max_eq_right huv]
      rcases le_total (0 : ℝ) (u 1) with h0u | h0u
      · rw [max_eq_right h0u]
        refine le_trans ?_
          (Finset.le_sup (f := fun m ↦ planarTropicalCoeff m +
            ((∑ i : Fin 2, (m i : ℝ) * u i : ℝ) : WithBot ℝ)) h2)
        simp [planarTropicalCoeff, Fin.sum_univ_two]
      · rw [max_eq_left h0u]
        refine le_trans ?_
          (Finset.le_sup (f := fun m ↦ planarTropicalCoeff m +
            ((∑ i : Fin 2, (m i : ℝ) * u i : ℝ) : WithBot ℝ)) h0)
        simp [planarTropicalCoeff, Fin.sum_univ_two]
    · rw [max_eq_left huv]
      rcases le_total (0 : ℝ) (u 0) with h0u | h0u
      · rw [max_eq_right h0u]
        refine le_trans ?_
          (Finset.le_sup (f := fun m ↦ planarTropicalCoeff m +
            ((∑ i : Fin 2, (m i : ℝ) * u i : ℝ) : WithBot ℝ)) h1)
        simp [planarTropicalCoeff, Fin.sum_univ_two]
      · rw [max_eq_left h0u]
        refine le_trans ?_
          (Finset.le_sup (f := fun m ↦ planarTropicalCoeff m +
            ((∑ i : Fin 2, (m i : ℝ) * u i : ℝ) : WithBot ℝ)) h0)
        simp [planarTropicalCoeff, Fin.sum_univ_two]

private lemma mem_planar_tropicalCornerLocus_iff (u : Fin 2 → ℝ) :
    u ∈ PaperLib.Tropical.tropicalCornerLocus planarTropicalSupport planarTropicalCoeff ↔
      (u 0 ≤ 0 ∧ u 1 = 0) ∨ (u 1 ≤ 0 ∧ u 0 = 0) ∨ (0 ≤ u 0 ∧ u 0 = u 1) := by
  classical
  have hm01 : (![0, 0] : Fin 2 → ℕ) ≠ ![1, 0] := fun h ↦ by
    simpa using congr_fun h 0
  have hm02 : (![0, 0] : Fin 2 → ℕ) ≠ ![0, 1] := fun h ↦ by
    simpa using congr_fun h 1
  have hm12 : (![1, 0] : Fin 2 → ℕ) ≠ ![0, 1] := fun h ↦ by
    simpa using congr_fun h 0
  constructor
  · rintro (hbot | ⟨m₁, hm₁, m₂, hm₂, hne, heq₁, heq₂⟩)
    · rw [evalTropicalPoly_planar] at hbot
      exact absurd hbot WithBot.coe_ne_bot
    · rw [evalTropicalPoly_planar] at heq₁ heq₂
      simp only [planarTropicalSupport, Finset.mem_insert, Finset.mem_singleton] at hm₁ hm₂
      rcases hm₁ with rfl | rfl | rfl <;> rcases hm₂ with rfl | rfl | rfl
      · exact absurd rfl hne
      · simp only [planarTropicalCoeff, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, add_zero,
          ← WithBot.coe_add, WithBot.coe_eq_coe] at heq₁ heq₂
        have hu0 : u 0 = 0 := by linarith
        have hu1 : u 1 ≤ 0 := by
          have : max 0 (max (u 0) (u 1)) = 0 := by linarith
          have hle : max (u 0) (u 1) ≤ 0 := le_trans (le_max_right 0 _) (le_of_eq this)
          exact le_trans (le_max_right (u 0) (u 1)) hle
        exact Or.inr (Or.inl ⟨hu1, hu0⟩)
      · simp only [planarTropicalCoeff, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, add_zero, zero_add,
          ← WithBot.coe_add, WithBot.coe_eq_coe] at heq₁ heq₂
        have hu1 : u 1 = 0 := by linarith
        have hu0 : u 0 ≤ 0 := by
          have : max 0 (max (u 0) (u 1)) = 0 := by linarith
          have hle : max (u 0) (u 1) ≤ 0 := le_trans (le_max_right 0 _) (le_of_eq this)
          exact le_trans (le_max_left (u 0) (u 1)) hle
        exact Or.inl ⟨hu0, hu1⟩
      · simp only [planarTropicalCoeff, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, add_zero,
          ← WithBot.coe_add, WithBot.coe_eq_coe] at heq₁ heq₂
        have hu0 : u 0 = 0 := by linarith
        have hu1 : u 1 ≤ 0 := by
          have : max 0 (max (u 0) (u 1)) = 0 := by linarith
          exact le_trans (le_max_right (u 0) (u 1))
            (le_trans (le_max_right 0 _) (le_of_eq this))
        exact Or.inr (Or.inl ⟨hu1, hu0⟩)
      · exact absurd rfl hne
      · simp only [planarTropicalCoeff, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, add_zero, zero_add,
          ← WithBot.coe_add, WithBot.coe_eq_coe] at heq₁ heq₂
        have heq : u 0 = u 1 := by linarith
        have h0u : 0 ≤ u 0 := by
          have : max 0 (max (u 0) (u 1)) = u 0 := by linarith
          exact le_trans (le_max_left 0 _) (le_of_eq this)
        exact Or.inr (Or.inr ⟨h0u, heq⟩)
      · simp only [planarTropicalCoeff, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, add_zero, zero_add,
          ← WithBot.coe_add, WithBot.coe_eq_coe] at heq₁ heq₂
        have hu1 : u 1 = 0 := by linarith
        have hu0 : u 0 ≤ 0 := by
          have : max 0 (max (u 0) (u 1)) = 0 := by linarith
          exact le_trans (le_max_left (u 0) (u 1))
            (le_trans (le_max_right 0 _) (le_of_eq this))
        exact Or.inl ⟨hu0, hu1⟩
      · simp only [planarTropicalCoeff, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, add_zero, zero_add,
          ← WithBot.coe_add, WithBot.coe_eq_coe] at heq₁ heq₂
        have heq : u 0 = u 1 := by linarith
        have h0u : 0 ≤ u 0 := by
          have : max 0 (max (u 0) (u 1)) = u 0 := by linarith
          exact le_trans (le_max_left 0 _) (le_of_eq this)
        exact Or.inr (Or.inr ⟨h0u, heq⟩)
      · exact absurd rfl hne
  · intro h
    right
    rcases h with ⟨hu0, hu1⟩ | ⟨hu1, hu0⟩ | ⟨h0u, heq⟩
    · refine ⟨![0, 0], by simp [planarTropicalSupport], ![0, 1], by simp [planarTropicalSupport],
        hm02, ?_, ?_⟩
      · rw [evalTropicalPoly_planar, hu1, max_eq_right hu0, max_self]
        simp [planarTropicalCoeff]
      · rw [evalTropicalPoly_planar, hu1, max_eq_right hu0, max_self]
        simp [planarTropicalCoeff, Fin.sum_univ_two, hu1]
    · refine ⟨![0, 0], by simp [planarTropicalSupport], ![1, 0], by simp [planarTropicalSupport],
        hm01, ?_, ?_⟩
      · rw [evalTropicalPoly_planar, hu0, max_eq_left hu1, max_self]
        simp [planarTropicalCoeff]
      · rw [evalTropicalPoly_planar, hu0, max_eq_left hu1, max_self]
        simp [planarTropicalCoeff, Fin.sum_univ_two, hu0]
    · refine ⟨![1, 0], by simp [planarTropicalSupport], ![0, 1], by simp [planarTropicalSupport],
        hm12, ?_, ?_⟩
      · rw [evalTropicalPoly_planar, ← heq, max_self, max_eq_right h0u]
        simp [planarTropicalCoeff, Fin.sum_univ_two]
      · rw [evalTropicalPoly_planar, ← heq, max_self, max_eq_right h0u]
        simp [planarTropicalCoeff, Fin.sum_univ_two, ← heq]

private lemma isEmpty_homeomorph_planar_zeroLocus_cornerLocus :
    IsEmpty (realZeroLocus planarLinearClassifier ≃ₜ
      PaperLib.Tropical.tropicalCornerLocus planarTropicalSupport planarTropicalCoeff) := by
  constructor
  intro e
  obtain ⟨eIoo⟩ := realZeroLocus_planar_homeomorph_Ioo
  let T := PaperLib.Tropical.tropicalCornerLocus planarTropicalSupport planarTropicalCoeff
  let e' : Set.Ioo (0 : ℝ) 1 ≃ₜ T := eIoo.symm.trans e
  have hv₀_mem : (![0, 0] : Fin 2 → ℝ) ∈ T := by
    rw [mem_planar_tropicalCornerLocus_iff]
    exact Or.inl ⟨le_rfl, rfl⟩
  let v₀ : T := ⟨![0, 0], hv₀_mem⟩
  let t₀ : Set.Ioo (0 : ℝ) 1 := e'.symm v₀
  -- Punctured homeomorphism `{t : Ioo 0 1 // t ≠ t₀} ≃ₜ {u : T // u ≠ v₀}`.
  let pMap : {t : Set.Ioo (0 : ℝ) 1 // t ≠ t₀} → {u : T // u ≠ v₀} := fun t ↦
    ⟨e' t.1, fun hEq ↦ t.2 (by
      have := congrArg e'.symm hEq
      simpa [t₀] using this)⟩
  have hp_cont : Continuous pMap :=
    Continuous.subtype_mk (e'.continuous.comp continuous_subtype_val) _
  -- Continuous surjective 3-branch map on `{u : T // u ≠ v₀}`.
  let branch : {u : T // u ≠ v₀} → Fin 3 := fun u ↦
    if u.1.1 0 < 0 then 0 else if u.1.1 1 < 0 then 1 else 2
  have hbranch_tri : ∀ u : {u : T // u ≠ v₀},
      (u.1.1 0 < 0 ∧ u.1.1 1 = 0) ∨ (u.1.1 1 < 0 ∧ u.1.1 0 = 0) ∨
        (0 < u.1.1 0 ∧ 0 < u.1.1 1 ∧ u.1.1 0 = u.1.1 1) := by
    intro u
    have hmem := (mem_planar_tropicalCornerLocus_iff u.1.1).mp u.1.2
    have hne : u.1.1 0 ≠ 0 ∨ u.1.1 1 ≠ 0 := by
      by_contra! hall
      apply u.2
      apply Subtype.ext
      ext i
      fin_cases i <;> simp [v₀, hall.1, hall.2]
    rcases hmem with ⟨h0, h1⟩ | ⟨h1, h0⟩ | ⟨h0, heq⟩
    · rcases hne with h0ne | h1ne
      · exact Or.inl ⟨lt_of_le_of_ne h0 h0ne, h1⟩
      · exact absurd h1 h1ne
    · rcases hne with h0ne | h1ne
      · exact absurd h0 h0ne
      · exact Or.inr (Or.inl ⟨lt_of_le_of_ne h1 h1ne, h0⟩)
    · have h0pos : 0 < u.1.1 0 := by
        refine lt_of_le_of_ne h0 fun h0eq ↦ ?_
        rcases hne with h0ne | h1ne
        · exact h0ne h0eq.symm
        · exact h1ne (heq.symm.trans h0eq.symm)
      exact Or.inr (Or.inr ⟨h0pos, heq ▸ h0pos, heq⟩)
  have hbranch_cont : Continuous branch := by
    rw [continuous_discrete_rng]
    intro c
    fin_cases c
    · have hpre : branch ⁻¹' {(0 : Fin 3)} = {u | u.1.1 0 < 0} := by
        ext u
        change branch u = 0 ↔ u.1.1 0 < 0
        dsimp only [branch]
        split_ifs with h0 h1
        · simp [h0]
        · simp [h0]
        · simp [h0]
      change IsOpen (branch ⁻¹' {(0 : Fin 3)})
      rw [hpre]
      exact isOpen_lt ((continuous_apply 0).comp
        (continuous_subtype_val.comp continuous_subtype_val)) continuous_const
    · have hpre : branch ⁻¹' {(1 : Fin 3)} = {u | u.1.1 1 < 0} := by
        ext u
        change branch u = 1 ↔ u.1.1 1 < 0
        dsimp only [branch]
        rcases hbranch_tri u with ⟨h0, h1⟩ | ⟨h1, h0⟩ | ⟨h0, h1, _⟩
        · simp [h0, h1]
        · have : ¬ u.1.1 0 < 0 := by linarith
          simp [this, h1]
        · have hn0 : ¬ u.1.1 0 < 0 := by linarith
          have hn1 : ¬ u.1.1 1 < 0 := by linarith
          simp [hn0, hn1]
      change IsOpen (branch ⁻¹' {(1 : Fin 3)})
      rw [hpre]
      exact isOpen_lt ((continuous_apply 1).comp
        (continuous_subtype_val.comp continuous_subtype_val)) continuous_const
    · have hpre : branch ⁻¹' {(2 : Fin 3)} = {u | 0 < u.1.1 0} := by
        ext u
        change branch u = 2 ↔ 0 < u.1.1 0
        dsimp only [branch]
        rcases hbranch_tri u with ⟨h0, _⟩ | ⟨h1, h0⟩ | ⟨h0, h1, _⟩
        · have hn : ¬ 0 < u.1.1 0 := by linarith
          simp [h0, hn]
        · have hn0 : ¬ u.1.1 0 < 0 := by linarith
          have hn : ¬ 0 < u.1.1 0 := by linarith
          simp [hn0, h1, hn]
        · have hn0 : ¬ u.1.1 0 < 0 := by linarith
          have hn1 : ¬ u.1.1 1 < 0 := by linarith
          simp [hn0, hn1, h0]
      change IsOpen (branch ⁻¹' {(2 : Fin 3)})
      rw [hpre]
      exact isOpen_lt continuous_const ((continuous_apply 0).comp
        (continuous_subtype_val.comp continuous_subtype_val))
  have hcomp_surj : Function.Surjective (branch ∘ pMap) := by
    intro c
    have hex_u : ∃ u : {u : T // u ≠ v₀}, branch u = c := by
      fin_cases c
      · have hm : (![-1, 0] : Fin 2 → ℝ) ∈ T := by
          rw [mem_planar_tropicalCornerLocus_iff]
          exact Or.inl ⟨by norm_num, rfl⟩
        refine ⟨⟨⟨![-1, 0], hm⟩, fun hEq ↦ ?_⟩, ?_⟩
        · have := congr_fun (congrArg Subtype.val hEq) 0
          norm_num [v₀] at this
        · simp [branch]
      · have hm : (![0, -1] : Fin 2 → ℝ) ∈ T := by
          rw [mem_planar_tropicalCornerLocus_iff]
          exact Or.inr (Or.inl ⟨by norm_num, rfl⟩)
        refine ⟨⟨⟨![0, -1], hm⟩, fun hEq ↦ ?_⟩, ?_⟩
        · have := congr_fun (congrArg Subtype.val hEq) 1
          norm_num [v₀] at this
        · simp [branch]
      · have hm : (![1, 1] : Fin 2 → ℝ) ∈ T := by
          rw [mem_planar_tropicalCornerLocus_iff]
          exact Or.inr (Or.inr ⟨by norm_num, rfl⟩)
        refine ⟨⟨⟨![1, 1], hm⟩, fun hEq ↦ ?_⟩, ?_⟩
        · have := congr_fun (congrArg Subtype.val hEq) 0
          norm_num [v₀] at this
        · simp [branch]; norm_num
    rcases hex_u with ⟨u, hu⟩
    let t : Set.Ioo (0 : ℝ) 1 := e'.symm u.1
    have ht_ne : t ≠ t₀ := fun hEq ↦ u.2 (by
      have := congrArg e' hEq
      simpa [t, t₀] using this)
    refine ⟨⟨t, ht_ne⟩, ?_⟩
    have hp : pMap ⟨t, ht_ne⟩ = u := by
      apply Subtype.ext
      simp [pMap, t]
    simp [hp, hu]
  exact not_surjective_punctured_Ioo_to_fin3 t₀ (branch ∘ pMap)
    (hbranch_cont.comp hp_cont) hcomp_surj

/-- **Refutation of Lemma 4.2.1 (`main.tex:475-477`, corner-locus formulation)**: Under all
Section 4.1–4.2 standing hypotheses (`planarSection4Setup`, where `f_m(x_0, x_1) = x_0 + x_1 - 1`
is a sequence of ReLU networks converging to `f`), the positive-orthant zero locus `Z_{f_m}` is
**not** homeomorphic to the Viro / Maslov tropical zero set (corner locus) `Z^{tr}_{f_m}` of
`P^{tr}(u_0, u_1) = max(0, u_0, u_1)`. -/
theorem refuted_lemma_4_2_1_cornerLocus :
    ∃ (setup : Section4StandingSetup 2 2),
      ∀ m : ℕ,
        (∀ x, (setup.reluSeq m).eval x = planarLinearClassifier x) ∧
        IsEmpty (realZeroLocus ((setup.reluSeq m).eval) ≃ₜ
          PaperLib.Tropical.tropicalCornerLocus planarTropicalSupport planarTropicalCoeff) := by
  refine ⟨planarSection4Setup, fun m ↦ ⟨planarLinearReLUNet_eval, ?_⟩⟩
  have heq : (planarSection4Setup.reluSeq m).eval = planarLinearClassifier :=
    funext planarLinearReLUNet_eval
  rw [heq]
  exact isEmpty_homeomorph_planar_zeroLocus_cornerLocus

/-- **Refutation of Lemma 4.2.1 (`main.tex:475-488`, `Log_ħ` limit formulation)**: Even though
`Log_ħ` is a homeomorphism for every finite `ħ > 1` and `lim_{ħ → +∞} (d / dħ) Log_ħ = 0`, for the
ReLU diamond classifier `g(x_0, x_1) = |x_0 - 2| + |x_1 - 2| - 1` on `ℝ^2_+` (whose zero locus
`Z_g ⊂ [1, 3]^2 ⊂ ℝ^2_+` contains distinct points `(1, 2)` and `(3, 2)`), every point `x ∈ Z_g`
satisfies `lim_{ħ → +∞} Log_ħ(x) = (0, 0)`, so the limiting tropical image `{0}` is not
homeomorphic to `Z_g`. -/
theorem refuted_lemma_4_2_1_logLimit :
    let g : (Fin 2 → ℝ) → ℝ := fun x ↦
      max 0 (x 0 - 2) + max 0 (2 - x 0) + max 0 (x 1 - 2) + max 0 (2 - x 1) - 1
    let limSet : Set (Fin 2 → ℝ) :=
      {u | ∃ x : PaperLib.Tropical.posOrthant (Fin 2),
        g x.1 = 0 ∧
        Tendsto (fun ħ : ℝ ↦ fun i : Fin 2 ↦ Real.logb ħ (x.1 i)) atTop (𝓝 u)}
    limSet = {0} ∧ IsEmpty (realZeroLocus g ≃ₜ limSet) := by
  dsimp only
  let g : (Fin 2 → ℝ) → ℝ := fun x ↦
    max 0 (x 0 - 2) + max 0 (2 - x 0) + max 0 (x 1 - 2) + max 0 (2 - x 1) - 1
  let limSet : Set (Fin 2 → ℝ) :=
    {u | ∃ x : PaperLib.Tropical.posOrthant (Fin 2),
      g x.1 = 0 ∧
      Tendsto (fun ħ : ℝ ↦ fun i : Fin 2 ↦ Real.logb ħ (x.1 i)) atTop (𝓝 u)}
  have hp₁ : (![1, 2] : Fin 2 → ℝ) ∈ realZeroLocus g := by
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    dsimp only [g]; norm_num
  have hp₂ : (![3, 2] : Fin 2 → ℝ) ∈ realZeroLocus g := by
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    dsimp only [g]; norm_num
  have hlim_eq : limSet = {0} := by
    ext u
    change (∃ x : PaperLib.Tropical.posOrthant (Fin 2),
        g x.1 = 0 ∧
        Tendsto (fun ħ : ℝ ↦ fun i : Fin 2 ↦ Real.logb ħ (x.1 i)) atTop (𝓝 u)) ↔ u = 0
    constructor
    · rintro ⟨x, _, htend⟩
      have h0 : Tendsto (fun ħ : ℝ ↦ fun i : Fin 2 ↦ Real.logb ħ (x.1 i)) atTop (𝓝 0) :=
        tendsto_pi_nhds.mpr fun i ↦ PaperLib.Tropical.tendsto_logb_base_atTop (x.1 i)
      exact tendsto_nhds_unique htend h0
    · rintro rfl
      refine ⟨⟨![1, 2], hp₁.1⟩, hp₁.2, ?_⟩
      exact tendsto_pi_nhds.mpr fun i ↦ PaperLib.Tropical.tendsto_logb_base_atTop _
  refine ⟨hlim_eq, ⟨fun e ↦ ?_⟩⟩
  have hsub : Subsingleton limSet := by
    rw [hlim_eq]
    infer_instance
  let z₁ : realZeroLocus g := ⟨![1, 2], hp₁⟩
  let z₂ : realZeroLocus g := ⟨![3, 2], hp₂⟩
  have hEq : z₁ = z₂ := e.injective (Subsingleton.elim (e z₁) (e z₂))
  have := congr_fun (congrArg Subtype.val hEq) 0
  norm_num [z₁, z₂] at this

/-- **Refutation of Corollary 4.2.2 (`\label{cor:TropicClassification}`, `main.tex:498-503`)**:
Under all Section 4.1–4.2 standing hypotheses (`planarSection4Setup`), the tropical corner locus
`Z^{tr}_f` of `f^{tr} = lim_{m → ∞} f^{tr}_m`:
1. is not homeomorphic to `Z_f`, and
2. fails to realize the classification `N` on `Log_ħ(Ω)` for every `ħ > 1`, because the points
   `x = (2, 1)` and `y = (1, 2)` in `Ω` share the same class `N(x) = N(y) = 1`, yet their
   logarithmic images `Log_ħ(x) = (log_ħ 2, 0)` and `Log_ħ(y) = (0, log_ħ 2)` lie in
   `(ℝ^2 \ Z^{tr}_f)` and belong to **distinct** connected components of `ℝ^2 \ Z^{tr}_f`. -/
theorem refuted_corollary_4_2_2_tropicClassification :
    let T := PaperLib.Tropical.tropicalCornerLocus planarTropicalSupport planarTropicalCoeff
    IsEmpty (realZeroLocus planarSection4Setup.f ≃ₜ T) ∧
    ∃ x y : planarSection4Setup.Ω,
      planarSection4Setup.N x = planarSection4Setup.N y ∧
      ∀ (ħ : ℝ) (hħ : 1 < ħ),
        ∃ (hxT : PaperLib.Tropical.logBaseHomeomorph ħ hħ ⟨x.1,
          mem_posOrthant_of_mem_complementZeroLocus (planarSection4Setup.hΩ x.2)⟩ ∈ Tᶜ)
          (hyT : PaperLib.Tropical.logBaseHomeomorph ħ hħ ⟨y.1,
            mem_posOrthant_of_mem_complementZeroLocus (planarSection4Setup.hΩ y.2)⟩ ∈ Tᶜ),
          connectedComponent (⟨_, hxT⟩ : ↥(Tᶜ)) ≠ connectedComponent (⟨_, hyT⟩ : ↥(Tᶜ)) := by
  classical
  dsimp only
  let T := PaperLib.Tropical.tropicalCornerLocus planarTropicalSupport planarTropicalCoeff
  refine ⟨isEmpty_homeomorph_planar_zeroLocus_cornerLocus, ?_⟩
  let x : planarSection4Setup.Ω := ⟨![2, 1], by simp [planarSection4Setup, planarDataset]⟩
  let y : planarSection4Setup.Ω := ⟨![1, 2], by simp [planarSection4Setup, planarDataset]⟩
  have hNxy : planarSection4Setup.N x = planarSection4Setup.N y := by
    simp only [planarSection4Setup, planarLabel, x, y]
    norm_num
  refine ⟨x, y, hNxy, fun ħ hħ ↦ ?_⟩
  have hlog2 : 0 < Real.logb ħ 2 := Real.logb_pos hħ (by norm_num : (1 : ℝ) < 2)
  have hx_val : PaperLib.Tropical.logBaseHomeomorph ħ hħ
      ⟨x.1, mem_posOrthant_of_mem_complementZeroLocus (planarSection4Setup.hΩ x.2)⟩ =
      ![Real.logb ħ 2, 0] := by
    ext i
    fin_cases i <;> simp [x]
  have hy_val : PaperLib.Tropical.logBaseHomeomorph ħ hħ
      ⟨y.1, mem_posOrthant_of_mem_complementZeroLocus (planarSection4Setup.hΩ y.2)⟩ =
      ![0, Real.logb ħ 2] := by
    ext i
    fin_cases i <;> simp [y]
  have hxT : PaperLib.Tropical.logBaseHomeomorph ħ hħ
      ⟨x.1, mem_posOrthant_of_mem_complementZeroLocus (planarSection4Setup.hΩ x.2)⟩ ∈ Tᶜ := by
    rw [Set.mem_compl_iff, hx_val, mem_planar_tropicalCornerLocus_iff]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    intro h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h3⟩ <;> linarith
  have hyT : PaperLib.Tropical.logBaseHomeomorph ħ hħ
      ⟨y.1, mem_posOrthant_of_mem_complementZeroLocus (planarSection4Setup.hΩ y.2)⟩ ∈ Tᶜ := by
    rw [Set.mem_compl_iff, hy_val, mem_planar_tropicalCornerLocus_iff]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    intro h
    rcases h with ⟨_, h1⟩ | ⟨h2, _⟩ | ⟨_, h3⟩ <;> linarith
  refine ⟨hxT, hyT, fun hcomp ↦ ?_⟩
  -- Separate `Tᶜ` into open region `U₁ = {u ∈ Tᶜ | max 0 (u 1) < u 0}` and
  -- open region `U₂ = {u ∈ Tᶜ | u 0 < max 0 (u 1)}`.
  let U₁ : Set ↥(Tᶜ) := {u | max 0 (u.1 1) < u.1 0}
  let U₂ : Set ↥(Tᶜ) := {u | u.1 0 < max 0 (u.1 1)}
  have hcont0 : Continuous (fun u : ↥(Tᶜ) ↦ u.1 0) :=
    (continuous_apply 0).comp continuous_subtype_val
  have hcontMax : Continuous (fun u : ↥(Tᶜ) ↦ max (0 : ℝ) (u.1 1)) :=
    continuous_const.max ((continuous_apply 1).comp continuous_subtype_val)
  have hopen₁ : IsOpen U₁ := isOpen_lt hcontMax hcont0
  have hopen₂ : IsOpen U₂ := isOpen_lt hcont0 hcontMax
  have hcover : connectedComponent (⟨_, hxT⟩ : ↥(Tᶜ)) ⊆ U₁ ∪ U₂ := by
    intro u _
    have hnotT : u.1 ∉ T := u.2
    rw [mem_planar_tropicalCornerLocus_iff] at hnotT
    have hne : u.1 0 ≠ max 0 (u.1 1) := by
      intro hEq
      apply hnotT
      rcases le_total (0 : ℝ) (u.1 1) with h01 | h01
      · rw [max_eq_right h01] at hEq
        exact Or.inr (Or.inr ⟨hEq ▸ h01, hEq⟩)
      · rw [max_eq_left h01] at hEq
        exact Or.inr (Or.inl ⟨h01, hEq⟩)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inr hlt
    · exact Or.inl hgt
  have hne₁ : (connectedComponent (⟨_, hxT⟩ : ↥(Tᶜ)) ∩ U₁).Nonempty := by
    refine ⟨⟨_, hxT⟩, mem_connectedComponent, ?_⟩
    change max 0 ((PaperLib.Tropical.logBaseHomeomorph ħ hħ
      ⟨x.1, mem_posOrthant_of_mem_complementZeroLocus (planarSection4Setup.hΩ x.2)⟩) 1) <
      (PaperLib.Tropical.logBaseHomeomorph ħ hħ
      ⟨x.1, mem_posOrthant_of_mem_complementZeroLocus (planarSection4Setup.hΩ x.2)⟩) 0
    rw [hx_val]
    simp [hlog2]
  have hne₂ : (connectedComponent (⟨_, hxT⟩ : ↥(Tᶜ)) ∩ U₂).Nonempty := by
    refine ⟨⟨_, hyT⟩, ?_, ?_⟩
    · rw [hcomp]
      exact mem_connectedComponent
    · change (PaperLib.Tropical.logBaseHomeomorph ħ hħ
        ⟨y.1, mem_posOrthant_of_mem_complementZeroLocus (planarSection4Setup.hΩ y.2)⟩) 0 <
        max 0 ((PaperLib.Tropical.logBaseHomeomorph ħ hħ
        ⟨y.1, mem_posOrthant_of_mem_complementZeroLocus (planarSection4Setup.hΩ y.2)⟩) 1)
      rw [hy_val]
      simp [max_eq_right hlog2.le, hlog2]
  obtain ⟨z, _, hz₁, hz₂⟩ := isPreconnected_connectedComponent U₁ U₂
    hopen₁ hopen₂ hcover hne₁ hne₂
  change max 0 (z.1 1) < z.1 0 at hz₁
  change z.1 0 < max 0 (z.1 1) at hz₂
  linarith

end Refutations

end Papers.arxiv_2101_00717
