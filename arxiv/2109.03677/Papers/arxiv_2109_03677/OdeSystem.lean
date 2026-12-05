module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Nunes da Silva, Keti Tenenblat,
   "Self-Similar Solutions to the Curvature Flow and its Inverse on the 2-dimensional Light
   Cone", arXiv:2109.03677, https://arxiv.org/abs/2109.03677, DOI:
   https://doi.org/10.1007/s10231-022-01240-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Self-Similar ODE System, Maximal Solutions, Invariance, and Lemmas `novo` and `tri`

Formalization of `\eqref{s2}` for self-similar curvature-flow solutions on $Q_+^2$, the invariant
$2\alpha\eta + \tau^2$, regions $H, C, S$ (`\eqref{h}`), maximal existence and endpoint blow-up,
invariance of $H, C, S$, Lemmas `novo` and `tri`, and the Lyapunov function $g = c\alpha + \eta$.

## Main declarations

- Regions & invariant: `ssVecField`, `ssInvariant`, `setH`, `setC`, `setC_orig`, `setS`,
  `disjoint_setH_setC`, `disjoint_setH_setS`, `disjoint_setC_setS`, `setH_eta_pos`.
- Solutions & maximality: `IsSsSolOn`, `hasDerivAt_{alpha,tau,eta}`, `hasDerivAt2_{alpha,tau,eta}`,
  `contDiffOn_of_isSsSolOn`, `eqOn_of_isSsSolOn`, `IsMaximalSsSol`, `exists_maximalSsSol`,
  `Iic_subset_of_isMaximalSsSol_bdd`, `Ici_subset_of_isMaximalSsSol_bdd`.
- Invariance, lemmas & Lyapunov: `ssInvariant_eq_of_isSsSolOn`, `mem_set{H,C,S}_of_isSsSolOn`,
  `lem_novo`, `IsTrivialSsSol`, `lem_tri`, `lyapG`, `hasDerivAt_lyapG`, `antitoneOn_lyapG`.

## Source correspondence & errata

- `Self_similar_cone2021.tex` Sec. 2 (`\eqref{s2}`, `\eqref{h}`, `Lemma novo`, `Lemma tri`,
  lines 450–533, and $g(s)$ at lines 628, 727).
- `\eqref{h}` (line 461): the source omits $\eta \ge 0$ in $C$ (`setC_orig`); invariance requires
  $\eta \ge 0$ (`setC`).
- `Lemma tri` (line 517): $\tau \equiv b$ implies $b \in \{-1, 0, 1\} \wedge I = \mathbb{R}$, with
  the converse holding constructively when $c + ab = 0$ for $b \neq 0$.
-/

public section

open Filter Set Topology
open scoped ContDiff Pointwise

namespace Papers.arxiv_2109_03677

/-! ### 1. Vector Field `\eqref{s2}`, Invariant, and Regions $H, C, S$ -/

/-- Autonomous vector field of `\eqref{s2}` for $(\alpha, \tau, \eta)$. -/
def ssVecField (a c : ℝ) (ψ : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (ψ.2.1, (c + a * ψ.2.1) * ψ.1 - ψ.2.2, -(c + a * ψ.2.1) * ψ.2.1)

lemma ssVecField_def (a c : ℝ) (ψ : ℝ × ℝ × ℝ) :
    ssVecField a c ψ = (ψ.2.1, (c + a * ψ.2.1) * ψ.1 - ψ.2.2, -(c + a * ψ.2.1) * ψ.2.1) := by
  rfl

@[simp] lemma ssVecField_fst (a c : ℝ) (ψ : ℝ × ℝ × ℝ) : (ssVecField a c ψ).1 = ψ.2.1 := by rfl
@[simp] lemma ssVecField_snd_fst (a c : ℝ) (ψ : ℝ × ℝ × ℝ) :
    (ssVecField a c ψ).2.1 = (c + a * ψ.2.1) * ψ.1 - ψ.2.2 := by rfl
@[simp] lemma ssVecField_snd_snd (a c : ℝ) (ψ : ℝ × ℝ × ℝ) :
    (ssVecField a c ψ).2.2 = -(c + a * ψ.2.1) * ψ.2.1 := by rfl

/-- The vector field `ssVecField a c` is $C^\infty$ on $\mathbb{R}^3$. -/
theorem contDiff_ssVecField (a c : ℝ) : ContDiff ℝ ∞ (ssVecField a c) :=
  let ht : ContDiff ℝ ∞ (fun ψ : ℝ × ℝ × ℝ ↦ ψ.2.1) := contDiff_fst.comp contDiff_snd
  ht.prodMk ((((contDiff_const.add (contDiff_const.mul ht)).mul contDiff_fst).sub
    (contDiff_snd.comp contDiff_snd)).prodMk
    (((contDiff_const.add (contDiff_const.mul ht)).neg).mul ht))

/-- Conserved quadratic quantity $2\alpha\eta + \tau^2$ along `\eqref{s2}`. -/
def ssInvariant (ψ : ℝ × ℝ × ℝ) : ℝ := 2 * ψ.1 * ψ.2.2 + ψ.2.1 ^ 2

lemma ssInvariant_def (ψ : ℝ × ℝ × ℝ) : ssInvariant ψ = 2 * ψ.1 * ψ.2.2 + ψ.2.1 ^ 2 := by rfl
@[simp] lemma ssInvariant_mk (α τ η : ℝ) : ssInvariant (α, τ, η) = 2 * α * η + τ ^ 2 := by rfl

/-- Timelike region $H = \{(\alpha, \tau, \eta) \mid 2\alpha\eta + \tau^2 = -1, \alpha < 0\}$. -/
def setH : Set (ℝ × ℝ × ℝ) := {ψ | ssInvariant ψ = -1 ∧ ψ.1 < 0}

/-- Repaired lightlike region $C = \{(\alpha, \tau, \eta) \neq 0 \mid 2\alpha\eta + \tau^2 = 0,
\alpha \le 0, \eta \ge 0\}$. -/
def setC : Set (ℝ × ℝ × ℝ) := {ψ | ψ ≠ 0 ∧ ssInvariant ψ = 0 ∧ ψ.1 ≤ 0 ∧ 0 ≤ ψ.2.2}

/-- Unrepaired lightlike region from `\eqref{h}` omitting $\eta \ge 0$ (for errata). -/
def setC_orig : Set (ℝ × ℝ × ℝ) := {ψ | ψ ≠ 0 ∧ ssInvariant ψ = 0 ∧ ψ.1 ≤ 0}

/-- Spacelike region $S = \{(\alpha, \tau, \eta) \mid 2\alpha\eta + \tau^2 = 1\}$. -/
def setS : Set (ℝ × ℝ × ℝ) := {ψ | ssInvariant ψ = 1}

@[simp] lemma mem_setH_iff {ψ : ℝ × ℝ × ℝ} : ψ ∈ setH ↔ ssInvariant ψ = -1 ∧ ψ.1 < 0 := by rfl
@[simp] lemma mem_setC_iff {ψ : ℝ × ℝ × ℝ} :
    ψ ∈ setC ↔ ψ ≠ 0 ∧ ssInvariant ψ = 0 ∧ ψ.1 ≤ 0 ∧ 0 ≤ ψ.2.2 := by rfl
@[simp] lemma mem_setC_orig_iff {ψ : ℝ × ℝ × ℝ} :
    ψ ∈ setC_orig ↔ ψ ≠ 0 ∧ ssInvariant ψ = 0 ∧ ψ.1 ≤ 0 := by rfl
@[simp] lemma mem_setS_iff {ψ : ℝ × ℝ × ℝ} : ψ ∈ setS ↔ ssInvariant ψ = 1 := by rfl

lemma setC_subset_setC_orig : setC ⊆ setC_orig := fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1⟩
lemma disjoint_setH_setC : Disjoint setH setC :=
  Set.disjoint_left.mpr fun _ hH hC ↦ by linarith [hH.1, hC.2.1]
lemma disjoint_setH_setS : Disjoint setH setS :=
  Set.disjoint_left.mpr fun _ hH hS ↦ by linarith [hH.1, mem_setS_iff.mp hS]
lemma disjoint_setC_setS : Disjoint setC setS :=
  Set.disjoint_left.mpr fun _ hC hS ↦ by linarith [hC.2.1, mem_setS_iff.mp hS]

lemma setH_eta_pos {ψ : ℝ × ℝ × ℝ} (hψ : ψ ∈ setH) : 0 < ψ.2.2 := by
  have h1 : 2 * ψ.1 * ψ.2.2 = -1 - ψ.2.1 ^ 2 := by
    have := hψ.1; rw [ssInvariant_def] at this; linarith
  nlinarith [hψ.2, sq_nonneg ψ.2.1]

/-! ### 2. Solutions, Derivatives, Regularity, and Uniqueness -/

/-- A solution $\psi = (\alpha, \tau, \eta)$ to `\eqref{s2}` on an open interval $I \ni 0$. -/
def IsSsSolOn (a c : ℝ) (ψ : ℝ → ℝ × ℝ × ℝ) (I : Set ℝ) : Prop :=
  IsOpen I ∧ I.OrdConnected ∧ (0 : ℝ) ∈ I ∧
    ∀ s ∈ I, HasDerivAt ψ (ssVecField a c (ψ s)) s

lemma isSsSolOn_iff {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} :
    IsSsSolOn a c ψ I ↔ IsOpen I ∧ I.OrdConnected ∧ (0 : ℝ) ∈ I ∧
      ∀ s ∈ I, HasDerivAt ψ (ssVecField a c (ψ s)) s := by rfl

lemma IsSsSolOn.isOpen {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} (h : IsSsSolOn a c ψ I) :
    IsOpen I := h.1
lemma IsSsSolOn.ordConnected {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (h : IsSsSolOn a c ψ I) : I.OrdConnected := h.2.1
lemma IsSsSolOn.isPreconnected {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (h : IsSsSolOn a c ψ I) : IsPreconnected I := h.2.1.isPreconnected
lemma IsSsSolOn.zero_mem {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} (h : IsSsSolOn a c ψ I) :
    (0 : ℝ) ∈ I := h.2.2.1
lemma IsSsSolOn.hasDerivAt {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} (h : IsSsSolOn a c ψ I)
    {s : ℝ} (hs : s ∈ I) : HasDerivAt ψ (ssVecField a c (ψ s)) s := h.2.2.2 s hs
lemma IsSsSolOn.continuousOn {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} (h : IsSsSolOn a c ψ I) :
    ContinuousOn ψ I := fun _ hs ↦ (h.hasDerivAt hs).continuousAt.continuousWithinAt

/-- The zero curve is a constant solution of `\eqref{s2}` on $\mathbb{R}$. -/
lemma isSsSolOn_zero (a c : ℝ) : IsSsSolOn a c (fun _ ↦ (0 : ℝ × ℝ × ℝ)) Set.univ := by
  refine ⟨isOpen_univ, ordConnected_univ, mem_univ 0, fun s _ ↦ ?_⟩
  rw [show ssVecField a c (0 : ℝ × ℝ × ℝ) = 0 by ext <;> simp [ssVecField]]
  exact hasDerivAt_const s (0 : ℝ × ℝ × ℝ)

lemma hasDerivAt_alpha {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} (hψ : IsSsSolOn a c ψ I)
    {s : ℝ} (hs : s ∈ I) : HasDerivAt (fun t ↦ (ψ t).1) (ψ s).2.1 s :=
  ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s
    (hψ.hasDerivAt hs)).congr_deriv (by simp)

lemma hasDerivAt_tau {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} (hψ : IsSsSolOn a c ψ I)
    {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (fun t ↦ (ψ t).2.1) ((c + a * (ψ s).2.1) * (ψ s).1 - (ψ s).2.2) s :=
  ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt).comp_hasDerivAt s
    (hψ.hasDerivAt hs)).congr_deriv (by simp)

lemma hasDerivAt_eta {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} (hψ : IsSsSolOn a c ψ I)
    {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (fun t ↦ (ψ t).2.2) (-(c + a * (ψ s).2.1) * (ψ s).2.1) s :=
  ((((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt).comp_hasDerivAt s
    (hψ.hasDerivAt hs)).congr_deriv (by simp)

lemma deriv_alpha_eq {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} (hψ : IsSsSolOn a c ψ I)
    {s : ℝ} (hs : s ∈ I) : deriv (fun t ↦ (ψ t).1) s = (ψ s).2.1 :=
  (hasDerivAt_alpha hψ hs).deriv

lemma deriv_tau_eq {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} (hψ : IsSsSolOn a c ψ I)
    {s : ℝ} (hs : s ∈ I) :
    deriv (fun t ↦ (ψ t).2.1) s = (c + a * (ψ s).2.1) * (ψ s).1 - (ψ s).2.2 :=
  (hasDerivAt_tau hψ hs).deriv

lemma deriv_eta_eq {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} (hψ : IsSsSolOn a c ψ I)
    {s : ℝ} (hs : s ∈ I) :
    deriv (fun t ↦ (ψ t).2.2) s = -(c + a * (ψ s).2.1) * (ψ s).2.1 :=
  (hasDerivAt_eta hψ hs).deriv

lemma hasDerivAt2_alpha {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} (hψ : IsSsSolOn a c ψ I)
    {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (deriv (fun t ↦ (ψ t).1)) ((c + a * (ψ s).2.1) * (ψ s).1 - (ψ s).2.2) s := by
  refine (hasDerivAt_tau hψ hs).congr_of_eventuallyEq ?_
  filter_upwards [hψ.isOpen.mem_nhds hs] with t ht; exact deriv_alpha_eq hψ ht

lemma hasDerivAt2_tau {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} (hψ : IsSsSolOn a c ψ I)
    {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (deriv (fun t ↦ (ψ t).2.1))
      (a * (ψ s).1 * ((c + a * (ψ s).2.1) * (ψ s).1 - (ψ s).2.2) +
        2 * (c + a * (ψ s).2.1) * (ψ s).2.1) s := by
  have hd := (((hasDerivAt_const s c).fun_add ((hasDerivAt_tau hψ hs).const_mul a)).fun_mul
    (hasDerivAt_alpha hψ hs)).fun_sub (hasDerivAt_eta hψ hs)
  refine (hd.congr_deriv (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [hψ.isOpen.mem_nhds hs] with t ht; exact deriv_tau_eq hψ ht

lemma hasDerivAt2_eta {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} (hψ : IsSsSolOn a c ψ I)
    {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (deriv (fun t ↦ (ψ t).2.2))
      (-(c + 2 * a * (ψ s).2.1) * ((c + a * (ψ s).2.1) * (ψ s).1 - (ψ s).2.2)) s := by
  have hd := (((hasDerivAt_const s c).fun_add ((hasDerivAt_tau hψ hs).const_mul a)).fun_neg).fun_mul
    (hasDerivAt_tau hψ hs)
  refine (hd.congr_deriv (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [hψ.isOpen.mem_nhds hs] with t ht; exact deriv_eta_eq hψ ht

/-- Any solution of `\eqref{s2}` on an open interval $I$ is $C^\infty$ on $I$. -/
theorem contDiffOn_of_isSsSolOn {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSsSolOn a c ψ I) : ContDiffOn ℝ ∞ ψ I := by
  rw [contDiffOn_infty]; intro n
  induction n with
  | zero => rw [Nat.cast_zero, contDiffOn_zero]; exact hψ.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen hψ.isOpen]
    refine ⟨fun _ hs ↦ (hψ.hasDerivAt hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (((contDiff_ssVecField a c).of_le (by simp)).contDiffOn.comp ih
      (mapsTo_univ _ _)).congr fun s hs ↦ (hψ.hasDerivAt hs).deriv

/-- Two solutions of `\eqref{s2}` agreeing at some $s_0 \in I \cap J$ agree on $I \cap J$. -/
theorem eqOn_of_isSsSolOn {a c : ℝ} {ψ δ : ℝ → ℝ × ℝ × ℝ} {I J : Set ℝ}
    (hψ : IsSsSolOn a c ψ I) (hδ : IsSsSolOn a c δ J)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I ∩ J) (h0 : ψ s₀ = δ s₀) : EqOn ψ δ (I ∩ J) := by
  let K : Set ℝ := (fun u ↦ s₀ + u) ⁻¹' (I ∩ J)
  have hK_open : IsOpen K :=
    (hψ.isOpen.inter hδ.isOpen).preimage (continuous_const.add continuous_id)
  have hK_ord : K.OrdConnected := ⟨fun _ hu₁ _ hu₂ _ hu ↦
    (hψ.ordConnected.inter hδ.ordConnected).out hu₁ hu₂ ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
  obtain ⟨_, _, -, -, -, -, -, huniq, -, -⟩ := ODE.exists_maximalSolutionOn_open isOpen_univ
    ((contDiff_ssVecField a c).of_le (by simp)).contDiffOn (mem_univ (ψ s₀))
  have h1 := (huniq K (fun u ↦ ψ (s₀ + u)) hK_open hK_ord (by simpa [K] using hs₀) (by simp)
    fun u hu ↦ ⟨mem_univ _, by simpa [Function.comp_def] using
      (hψ.hasDerivAt (show s₀ + u ∈ I from hu.1)).scomp u ((hasDerivAt_id' u).const_add s₀)⟩).2
  have h2 := (huniq K (fun u ↦ δ (s₀ + u)) hK_open hK_ord (by simpa [K] using hs₀) (by simp [h0])
    fun u hu ↦ ⟨mem_univ _, by simpa [Function.comp_def] using
      (hδ.hasDerivAt (show s₀ + u ∈ J from hu.2)).scomp u ((hasDerivAt_id' u).const_add s₀)⟩).2
  intro s hs; have hsK : s - s₀ ∈ K := by simpa [K, add_sub_cancel] using hs
  simpa [add_sub_cancel] using (h1 hsK).trans (h2 hsK).symm

/-! ### 3. Maximal Solutions and Finite-Endpoint Escape -/

/-- A maximal open-interval solution $\psi : I \to \mathbb{R}^3$ of `\eqref{s2}` with norm
blow-up at any finite endpoint of $I$. -/
def IsMaximalSsSol (a c : ℝ) (ψ : ℝ → ℝ × ℝ × ℝ) (I : Set ℝ) : Prop :=
  IsSsSolOn a c ψ I ∧
    (∀ (J : Set ℝ) (δ : ℝ → ℝ × ℝ × ℝ), IsSsSolOn a c δ J → δ 0 = ψ 0 → J ⊆ I ∧ EqOn δ ψ J) ∧
    (BddAbove I → Tendsto (fun s ↦ ‖ψ s‖) (𝓝[<] (sSup I)) atTop) ∧
    (BddBelow I → Tendsto (fun s ↦ ‖ψ s‖) (𝓝[>] (sInf I)) atTop)

lemma isMaximalSsSol_iff {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} :
    IsMaximalSsSol a c ψ I ↔ IsSsSolOn a c ψ I ∧
      (∀ (J : Set ℝ) (δ : ℝ → ℝ × ℝ × ℝ), IsSsSolOn a c δ J → δ 0 = ψ 0 → J ⊆ I ∧ EqOn δ ψ J) ∧
      (BddAbove I → Tendsto (fun s ↦ ‖ψ s‖) (𝓝[<] (sSup I)) atTop) ∧
      (BddBelow I → Tendsto (fun s ↦ ‖ψ s‖) (𝓝[>] (sInf I)) atTop) := by rfl

lemma IsMaximalSsSol.isSsSolOn {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (h : IsMaximalSsSol a c ψ I) : IsSsSolOn a c ψ I := h.1
lemma IsMaximalSsSol.maximal {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (h : IsMaximalSsSol a c ψ I) {J : Set ℝ} {δ : ℝ → ℝ × ℝ × ℝ}
    (hδ : IsSsSolOn a c δ J) (h0 : δ 0 = ψ 0) : J ⊆ I ∧ EqOn δ ψ J := h.2.1 J δ hδ h0
lemma IsMaximalSsSol.tendsto_norm_nhdsLT {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (h : IsMaximalSsSol a c ψ I) (hb : BddAbove I) :
    Tendsto (fun s ↦ ‖ψ s‖) (𝓝[<] (sSup I)) atTop := h.2.2.1 hb
lemma IsMaximalSsSol.tendsto_norm_nhdsGT {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (h : IsMaximalSsSol a c ψ I) (hb : BddBelow I) :
    Tendsto (fun s ↦ ‖ψ s‖) (𝓝[>] (sInf I)) atTop := h.2.2.2 hb

/-- **Existence of maximal solutions for `\eqref{s2}`**: for any $a, c \in \mathbb{R}$ and
$\psi_0 \in \mathbb{R}^3$, there exists a maximal open-interval solution with $\psi(0) = \psi_0$. -/
theorem exists_maximalSsSol (a c : ℝ) (ψ₀ : ℝ × ℝ × ℝ) :
    ∃ (I : Set ℝ) (ψ : ℝ → ℝ × ℝ × ℝ), ψ 0 = ψ₀ ∧ IsMaximalSsSol a c ψ I := by
  obtain ⟨Jp, γp, hJp_open, hJp_ord, h0Jp, hγp0, hγp_sol, huniq_p, -, hescape_p⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ
      ((contDiff_ssVecField a c).of_le (by simp)).contDiffOn (mem_univ ψ₀)
  obtain ⟨Jm, γm, hJm_open, hJm_ord, h0Jm, hγm0, hγm_sol, huniq_m, -, hescape_m⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ
      ((contDiff_ssVecField a c).neg.of_le (by simp)).contDiffOn (mem_univ ψ₀)
  have hneg_ord : ∀ {S : Set ℝ}, S.OrdConnected → (Neg.neg ⁻¹' S).OrdConnected := fun hS ↦
    ⟨fun _ hu₁ _ hu₂ _ hu ↦ hS.out hu₂ hu₁ ⟨neg_le_neg hu.2, neg_le_neg hu.1⟩⟩
  have hsub_pm : Neg.neg ⁻¹' Jm ⊆ Jp ∧ EqOn (fun s ↦ γm (-s)) γp (Neg.neg ⁻¹' Jm) := by
    refine huniq_p (Neg.neg ⁻¹' Jm) (fun s ↦ γm (-s)) (hJm_open.preimage continuous_neg)
      (hneg_ord hJm_ord) (by simpa using h0Jm) (by simpa using hγm0) fun t ht ↦ ⟨mem_univ _, ?_⟩
    simpa [Function.comp_def, smul_neg, neg_neg] using
      (hγm_sol (-t) ht).2.scomp t (hasDerivAt_neg t)
  have hsub_mp : Neg.neg ⁻¹' Jp ⊆ Jm ∧ EqOn (fun s ↦ γp (-s)) γm (Neg.neg ⁻¹' Jp) := by
    refine huniq_m (Neg.neg ⁻¹' Jp) (fun s ↦ γp (-s)) (hJp_open.preimage continuous_neg)
      (hneg_ord hJp_ord) (by simpa using h0Jp) (by simpa using hγp0) fun t ht ↦ ⟨mem_univ _, ?_⟩
    simpa [Function.comp_def] using (hγp_sol (-t) ht).2.scomp t (hasDerivAt_neg t)
  have hJ_eq : Jp = -Jm := by
    ext t; exact ⟨fun ht ↦ hsub_mp.1 (by simpa using ht), fun ht ↦ hsub_pm.1 ht⟩
  have hγ_eq : ∀ t ∈ Jp, γp t = γm (-t) := fun t ht ↦
    (hsub_pm.2 (by rw [hJ_eq] at ht; exact ht)).symm
  refine ⟨Jp, γp, hγp0, ⟨hJp_open, hJp_ord, h0Jp, fun t ht ↦ (hγp_sol t ht).2⟩, ?_, ?_, ?_⟩
  · exact fun J δ hδ hδ0 ↦ huniq_p J δ hδ.isOpen hδ.ordConnected hδ.zero_mem (hδ0.trans hγp0)
      fun t ht ↦ ⟨mem_univ _, hδ.hasDerivAt ht⟩
  · intro hbdd; rw [tendsto_atTop]; intro R
    filter_upwards [hescape_p hbdd (Metric.closedBall 0 R) (isCompact_closedBall 0 R)
      (subset_univ _)] with s hs
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hs; exact hs.le
  · intro hbdd
    have hbdd_m : BddAbove Jm := by
      obtain ⟨m, hm⟩ := hbdd
      exact ⟨-m, fun u hu ↦ by linarith [hm (show -u ∈ Jp by rw [hJ_eq]; simp [hu])]⟩
    have hten_m : Tendsto (fun u ↦ ‖γm u‖) (𝓝[<] (sSup Jm)) atTop := by
      rw [tendsto_atTop]; intro R
      filter_upwards [hescape_m hbdd_m (Metric.closedBall 0 R) (isCompact_closedBall 0 R)
        (subset_univ _)] with u hu
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hu; exact hu.le
    have hJp_mem : ∀ᶠ s in 𝓝[>] (sInf Jp), s ∈ Jp := by
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJp_open 0 h0Jp
      have hneg_mem : -(ε / 2) ∈ Jp := hball (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hε)]; linarith)
      filter_upwards [Ioo_mem_nhdsGT (lt_of_le_of_lt (csInf_le hbdd hneg_mem)
        (neg_lt_zero.mpr (half_pos hε)))] with s hs
      obtain ⟨t, ht, hts⟩ := exists_lt_of_csInf_lt ⟨0, h0Jp⟩ hs.1
      exact hJp_ord.out ht h0Jp ⟨hts.le, hs.2.le⟩
    refine (show Tendsto (fun s ↦ ‖γm (-s)‖) (𝓝[>] (sInf Jp)) atTop by
      rw [hJ_eq, Real.sInf_neg]; exact hten_m.comp tendsto_neg_nhdsGT_neg).congr' ?_
    filter_upwards [hJp_mem] with s hs; rw [hγ_eq s hs]

theorem not_bddBelow_of_isMaximalSsSol_bdd {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a c ψ I) {sbar M : ℝ} (hsbar : sbar ∈ I)
    (hbdd : ∀ s ∈ I ∩ Iio sbar, ‖ψ s‖ ≤ M) : ¬ BddBelow I := fun hlow ↦ by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hmax.isSsSolOn.isOpen sbar hsbar
  have hmem : sbar - ε / 2 ∈ I := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε)]
    linarith)
  have hev_in : ∀ᶠ s in 𝓝[>] (sInf I), s ∈ I ∩ Iio sbar := by
    filter_upwards [Ioo_mem_nhdsGT (lt_of_le_of_lt (csInf_le hlow hmem)
      (sub_lt_self sbar (half_pos hε)))] with s hs
    obtain ⟨t, ht, hts⟩ := exists_lt_of_csInf_lt ⟨sbar, hsbar⟩ hs.1
    exact ⟨hmax.isSsSolOn.ordConnected.out ht hsbar ⟨hts.le, hs.2.le⟩, hs.2⟩
  obtain ⟨s, hs_top, hs_in⟩ :=
    (((hmax.tendsto_norm_nhdsGT hlow).eventually (eventually_gt_atTop M)).and hev_in).exists
  linarith [hbdd s hs_in]

theorem Iic_subset_of_isMaximalSsSol_bdd {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a c ψ I) {sbar M : ℝ} (hsbar : sbar ∈ I)
    (hbdd : ∀ s ∈ I ∩ Iio sbar, ‖ψ s‖ ≤ M) : Iic sbar ⊆ I := fun s hs ↦ by
  obtain ⟨t, ht, hts⟩ := not_bddBelow_iff.mp (not_bddBelow_of_isMaximalSsSol_bdd hmax hsbar hbdd) s
  exact hmax.isSsSolOn.ordConnected.out ht hsbar ⟨hts.le, hs⟩

theorem not_bddAbove_of_isMaximalSsSol_bdd {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a c ψ I) {sbar M : ℝ} (hsbar : sbar ∈ I)
    (hbdd : ∀ s ∈ I ∩ Ioi sbar, ‖ψ s‖ ≤ M) : ¬ BddAbove I := fun hhigh ↦ by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hmax.isSsSolOn.isOpen sbar hsbar
  have hmem : sbar + ε / 2 ∈ I := hball (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]; linarith)
  have hev_in : ∀ᶠ s in 𝓝[<] (sSup I), s ∈ I ∩ Ioi sbar := by
    filter_upwards [Ioo_mem_nhdsLT (lt_of_lt_of_le (lt_add_of_pos_right sbar (half_pos hε))
      (le_csSup hhigh hmem))] with s hs
    obtain ⟨t, ht, hst⟩ := IsLUB.exists_between (isLUB_csSup ⟨sbar, hsbar⟩ hhigh) hs.2
    exact ⟨hmax.isSsSolOn.ordConnected.out hsbar ht ⟨hs.1.le, hst.1.le⟩, hs.1⟩
  obtain ⟨s, hs_top, hs_in⟩ :=
    (((hmax.tendsto_norm_nhdsLT hhigh).eventually (eventually_gt_atTop M)).and hev_in).exists
  linarith [hbdd s hs_in]

theorem Ici_subset_of_isMaximalSsSol_bdd {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a c ψ I) {sbar M : ℝ} (hsbar : sbar ∈ I)
    (hbdd : ∀ s ∈ I ∩ Ioi sbar, ‖ψ s‖ ≤ M) : Ici sbar ⊆ I := fun s hs ↦ by
  obtain ⟨t, ht, hst⟩ := not_bddAbove_iff.mp (not_bddAbove_of_isMaximalSsSol_bdd hmax hsbar hbdd) s
  exact hmax.isSsSolOn.ordConnected.out hsbar ht ⟨hs, hst.le⟩

/-! ### 4. Invariance of $2\alpha\eta + \tau^2$ and of $H, C, S$ -/

lemma hasDerivAt_ssInvariant {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSsSolOn a c ψ I) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (fun t ↦ ssInvariant (ψ t)) 0 s := by
  rw [show (fun t ↦ ssInvariant (ψ t)) = fun t ↦ 2 * (ψ t).1 * (ψ t).2.2 + (ψ t).2.1 ^ 2 by
    funext t; rfl]
  exact ((((hasDerivAt_alpha hψ hs).const_mul 2).fun_mul (hasDerivAt_eta hψ hs)).fun_add
    ((hasDerivAt_tau hψ hs).pow 2)).congr_deriv (by ring)

/-- The invariant $2\alpha\eta + \tau^2$ is constant along every solution of `\eqref{s2}`. -/
theorem ssInvariant_eq_of_isSsSolOn {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSsSolOn a c ψ I) {s : ℝ} (hs : s ∈ I) : ssInvariant (ψ s) = ssInvariant (ψ 0) :=
  hψ.isOpen.is_const_of_deriv_eq_zero hψ.isPreconnected
    (fun _ ht ↦ (hasDerivAt_ssInvariant hψ ht).differentiableAt.differentiableWithinAt)
    (fun _ ht ↦ (hasDerivAt_ssInvariant hψ ht).deriv) hs hψ.zero_mem

private lemma neg_of_continuousOn_of_ne_zero {f : ℝ → ℝ} {I : Set ℝ}
    (hI_ord : I.OrdConnected) (hf : ContinuousOn f I) (h0I : (0 : ℝ) ∈ I)
    (hf0 : f 0 < 0) (hne : ∀ t ∈ I, f t ≠ 0) {s : ℝ} (hs : s ∈ I) : f s < 0 := by
  by_contra hnot; have hge : 0 ≤ f s := not_lt.mp hnot
  rcases le_total 0 s with h0s | hs0
  · obtain ⟨t, ht, hft⟩ := intermediate_value_Icc h0s (hf.mono (hI_ord.out h0I hs)) ⟨hf0.le, hge⟩
    exact hne t (hI_ord.out h0I hs ht) hft
  · obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' hs0 (hf.mono (hI_ord.out hs h0I)) ⟨hf0.le, hge⟩
    exact hne t (hI_ord.out hs h0I ht) hft

/-- Any solution starting in $H$ remains in $H$ on its entire interval $I$. -/
theorem mem_setH_of_isSsSolOn {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSsSolOn a c ψ I) (h0 : ψ 0 ∈ setH) {s : ℝ} (hs : s ∈ I) : ψ s ∈ setH :=
  ⟨(ssInvariant_eq_of_isSsSolOn hψ hs).trans h0.1,
    neg_of_continuousOn_of_ne_zero hψ.ordConnected
      (continuous_fst.comp_continuousOn hψ.continuousOn) hψ.zero_mem h0.2 (fun t ht hα ↦ by
        have := (ssInvariant_eq_of_isSsSolOn hψ ht).trans h0.1
        rw [ssInvariant_def, show (ψ t).1 = 0 from hα] at this
        nlinarith [sq_nonneg (ψ t).2.1]) hs⟩

/-- No nontrivial solution of `\eqref{s2}` passes through $(0,0,0)$. -/
theorem ne_zero_of_isSsSolOn {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSsSolOn a c ψ I) (h0 : ψ 0 ≠ 0) {s : ℝ} (hs : s ∈ I) : ψ s ≠ 0 := fun hs0 ↦
  h0 (eqOn_of_isSsSolOn hψ (isSsSolOn_zero a c) ⟨hs, mem_univ s⟩ hs0 ⟨hψ.zero_mem, mem_univ 0⟩)

/-- Along any solution starting in $C$, $\alpha(s) - \eta(s) < 0$ everywhere on $I$. -/
lemma alpha_sub_eta_neg_of_setC {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSsSolOn a c ψ I) (h0 : ψ 0 ∈ setC) {s : ℝ} (hs : s ∈ I) :
    (ψ s).1 - (ψ s).2.2 < 0 := by
  have hne_sub : ∀ t ∈ I, (ψ t).1 - (ψ t).2.2 ≠ 0 := fun t ht heq ↦ by
    have hαη : (ψ t).1 = (ψ t).2.2 := sub_eq_zero.mp heq
    have ht_inv := (ssInvariant_eq_of_isSsSolOn hψ ht).trans h0.2.1
    rw [ssInvariant_def, ← hαη] at ht_inv
    have hα0 : (ψ t).1 = 0 := by nlinarith [sq_nonneg (ψ t).1, sq_nonneg (ψ t).2.1]
    have hτ0 : (ψ t).2.1 = 0 := by nlinarith [sq_nonneg (ψ t).1, sq_nonneg (ψ t).2.1]
    exact ne_zero_of_isSsSolOn hψ h0.1 ht (by ext <;> simp [hα0, hτ0, hαη.symm.trans hα0])
  exact neg_of_continuousOn_of_ne_zero hψ.ordConnected
    ((continuous_fst.comp_continuousOn hψ.continuousOn).sub
      ((continuous_snd.comp continuous_snd).comp_continuousOn hψ.continuousOn))
    hψ.zero_mem (lt_of_le_of_ne (sub_nonpos.mpr (h0.2.2.1.trans h0.2.2.2))
      (hne_sub 0 hψ.zero_mem)) hne_sub hs

/-- Any solution starting in the repaired region $C$ remains in $C$ on its entire interval $I$. -/
theorem mem_setC_of_isSsSolOn {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSsSolOn a c ψ I) (h0 : ψ 0 ∈ setC) {s : ℝ} (hs : s ∈ I) : ψ s ∈ setC := by
  have hinv : ssInvariant (ψ s) = 0 := (ssInvariant_eq_of_isSsSolOn hψ hs).trans h0.2.1
  have hsub := alpha_sub_eta_neg_of_setC hψ h0 hs
  have hprod : (ψ s).1 * (ψ s).2.2 ≤ 0 := by
    have := hinv; rw [ssInvariant_def] at this; nlinarith [sq_nonneg (ψ s).2.1]
  exact ⟨ne_zero_of_isSsSolOn hψ h0.1 hs, hinv, by nlinarith, by nlinarith⟩

/-- Any solution starting in $S$ remains in $S$ on its entire interval $I$. -/
theorem mem_setS_of_isSsSolOn {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSsSolOn a c ψ I) (h0 : ψ 0 ∈ setS) {s : ℝ} (hs : s ∈ I) : ψ s ∈ setS :=
  (ssInvariant_eq_of_isSsSolOn hψ hs).trans h0

/-! ### 5. Lemma `novo` (`\eqref{novo1}` and `\eqref{novo2}`) -/

theorem lem_novo_invariant {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSsSolOn a c ψ I) {s : ℝ} (hs : s ∈ I) :
    let α := (ψ s).1; let τ := (ψ s).2.1; let η := (ψ s).2.2
    let τ' := deriv (fun t ↦ (ψ t).2.1) s
    (c + a * τ) * α ^ 2 - α * τ' + τ ^ 2 / 2 = ssInvariant (ψ 0) / 2 ∧
    η ^ 2 + η * τ' + (c + a * τ) * τ ^ 2 / 2 = (c + a * τ) * ssInvariant (ψ 0) / 2 := by
  have hτ' := deriv_tau_eq hψ hs; have hinv := ssInvariant_eq_of_isSsSolOn hψ hs
  rw [ssInvariant_def] at hinv; rw [hτ', ← hinv]; constructor <;> ring
theorem lem_novo_setH {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSsSolOn a c ψ I) (h0 : ψ 0 ∈ setH) {s : ℝ} (hs : s ∈ I) :
    let α := (ψ s).1; let τ := (ψ s).2.1; let η := (ψ s).2.2
    let τ' := deriv (fun t ↦ (ψ t).2.1) s
    (c + a * τ) * α ^ 2 - α * τ' + τ ^ 2 / 2 = -(1 / 2) ∧
    η ^ 2 + η * τ' + (c + a * τ) * τ ^ 2 / 2 = -(c + a * τ) / 2 := by
  obtain ⟨h1, h2⟩ := lem_novo_invariant hψ hs; rw [h0.1] at h1 h2; exact ⟨by linarith, by linarith⟩
theorem lem_novo_setC {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSsSolOn a c ψ I) (h0 : ψ 0 ∈ setC) {s : ℝ} (hs : s ∈ I) :
    let α := (ψ s).1; let τ := (ψ s).2.1; let η := (ψ s).2.2
    let τ' := deriv (fun t ↦ (ψ t).2.1) s
    (c + a * τ) * α ^ 2 - α * τ' + τ ^ 2 / 2 = 0 ∧
    η ^ 2 + η * τ' + (c + a * τ) * τ ^ 2 / 2 = 0 := by
  obtain ⟨h1, h2⟩ := lem_novo_invariant hψ hs
  rw [h0.2.1] at h1 h2; exact ⟨by linarith, by linarith⟩
theorem lem_novo_setS {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSsSolOn a c ψ I) (h0 : ψ 0 ∈ setS) {s : ℝ} (hs : s ∈ I) :
    let α := (ψ s).1; let τ := (ψ s).2.1; let η := (ψ s).2.2
    let τ' := deriv (fun t ↦ (ψ t).2.1) s
    (c + a * τ) * α ^ 2 - α * τ' + τ ^ 2 / 2 = 1 / 2 ∧
    η ^ 2 + η * τ' + (c + a * τ) * τ ^ 2 / 2 = (c + a * τ) / 2 := by
  obtain ⟨h1, h2⟩ := lem_novo_invariant hψ hs
  rw [mem_setS_iff.mp h0] at h1 h2; exact ⟨by linarith, by linarith⟩

/-- **Lemma `novo`** (`\label{novo}`, `\eqref{novo1}`–`\eqref{novo2}`): algebraic identities linking
$\alpha, \tau, \tau', \eta$ for any solution of `\eqref{s2}` with $\psi(0) \in H \cup C \cup S$. -/
theorem lem_novo {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSsSolOn a c ψ I) (h0 : ψ 0 ∈ setH ∪ setC ∪ setS) {s : ℝ} (hs : s ∈ I) :
    let α := (ψ s).1; let τ := (ψ s).2.1; let η := (ψ s).2.2
    let τ' := deriv (fun t ↦ (ψ t).2.1) s
    (ψ 0 ∈ setH ∧ (c + a * τ) * α ^ 2 - α * τ' + τ ^ 2 / 2 = -(1 / 2) ∧
      η ^ 2 + η * τ' + (c + a * τ) * τ ^ 2 / 2 = -(c + a * τ) / 2) ∨
    (ψ 0 ∈ setC ∧ (c + a * τ) * α ^ 2 - α * τ' + τ ^ 2 / 2 = 0 ∧
      η ^ 2 + η * τ' + (c + a * τ) * τ ^ 2 / 2 = 0) ∨
    (ψ 0 ∈ setS ∧ (c + a * τ) * α ^ 2 - α * τ' + τ ^ 2 / 2 = 1 / 2 ∧
      η ^ 2 + η * τ' + (c + a * τ) * τ ^ 2 / 2 = (c + a * τ) / 2) :=
  h0.elim (fun h ↦ h.elim (fun hH ↦ Or.inl ⟨hH, lem_novo_setH hψ hH hs⟩)
    (fun hC ↦ Or.inr (Or.inl ⟨hC, lem_novo_setC hψ hC hs⟩)))
    fun hS ↦ Or.inr (Or.inr ⟨hS, lem_novo_setS hψ hS hs⟩)

/-! ### 6. Trivial Solutions and Lemma `tri` -/

/-- A solution $\psi$ of `\eqref{s2}` on $I$ is trivial if $\tau$ is constant on $I$. -/
def IsTrivialSsSol (ψ : ℝ → ℝ × ℝ × ℝ) (I : Set ℝ) : Prop :=
  ∃ b : ℝ, ∀ s ∈ I, (ψ s).2.1 = b

lemma isTrivialSsSol_iff {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ} :
    IsTrivialSsSol ψ I ↔ ∃ b : ℝ, ∀ s ∈ I, (ψ s).2.1 = b := by rfl

/-- Constant (singular) solution $s \mapsto (\alpha_0, 0, c\alpha_0)$ is maximal on $\mathbb{R}$. -/
theorem isMaximalSsSol_singular (a c α₀ : ℝ) :
    IsMaximalSsSol a c (fun _ ↦ (α₀, 0, c * α₀)) Set.univ := by
  have hsol : IsSsSolOn a c (fun _ ↦ (α₀, 0, c * α₀)) Set.univ :=
    ⟨isOpen_univ, ordConnected_univ, mem_univ 0, fun s _ ↦ by
      rw [show ssVecField a c (α₀, 0, c * α₀) = 0 by ext <;> simp [ssVecField]]
      exact hasDerivAt_const s (α₀, 0, c * α₀)⟩
  refine ⟨hsol, fun _ _ hγ hγ0 ↦ ⟨subset_univ _, fun s hs ↦
    eqOn_of_isSsSolOn hγ hsol ⟨hγ.zero_mem, mem_univ 0⟩ hγ0 ⟨hs, mem_univ s⟩⟩,
    fun h ↦ absurd h not_bddAbove_univ, fun h ↦ absurd h not_bddBelow_univ⟩

/-- Linear solution $s \mapsto (b s + \alpha_0, b, 0)$ (when $c + ab = 0$) is maximal on
$\mathbb{R}$. -/
theorem isMaximalSsSol_linear {a c α₀ b : ℝ} (hcab : c + a * b = 0) :
    IsMaximalSsSol a c (fun s ↦ (b * s + α₀, b, 0)) Set.univ := by
  have hsol : IsSsSolOn a c (fun s ↦ (b * s + α₀, b, 0)) Set.univ :=
    ⟨isOpen_univ, ordConnected_univ, mem_univ 0, fun s _ ↦ by
      rw [show ssVecField a c (b * s + α₀, b, 0) = (b, 0, 0) by ext <;> simp [ssVecField, hcab]]
      exact (by simpa using ((hasDerivAt_id' s).const_mul b).add_const α₀ :
        HasDerivAt (fun t ↦ b * t + α₀) b s).prodMk
          ((hasDerivAt_const s b).prodMk (hasDerivAt_const s (0 : ℝ)))⟩
  refine ⟨hsol, fun _ _ hγ hγ0 ↦ ⟨subset_univ _, fun s hs ↦
    eqOn_of_isSsSolOn hγ hsol ⟨hγ.zero_mem, mem_univ 0⟩ hγ0 ⟨hs, mem_univ s⟩⟩,
    fun h ↦ absurd h not_bddAbove_univ, fun h ↦ absurd h not_bddBelow_univ⟩

lemma not_mem_setH_singular_of_nonneg {c : ℝ} (hc : 0 ≤ c) (α₀ : ℝ) :
    (α₀, 0, c * α₀) ∉ setH := fun h ↦ by
  have := h.1; rw [ssInvariant_mk] at this; nlinarith [sq_nonneg α₀, hc]
lemma not_mem_setS_singular_of_nonpos {c : ℝ} (hc : c ≤ 0) (α₀ : ℝ) :
    (α₀, 0, c * α₀) ∉ setS := fun h ↦ by
  have := mem_setS_iff.mp h; rw [ssInvariant_mk] at this; nlinarith [sq_nonneg α₀, hc]

private lemma affine_of_hasDerivAt_const {f : ℝ → ℝ} {I : Set ℝ} (hI_open : IsOpen I)
    (hI_ord : I.OrdConnected) (h0I : (0 : ℝ) ∈ I) (k : ℝ) (hf : ∀ s ∈ I, HasDerivAt f k s)
    {s : ℝ} (hs : s ∈ I) : f s = f 0 + k * s := by
  have hconst := hI_open.is_const_of_deriv_eq_zero hI_ord.isPreconnected (f := fun r ↦ f r - k * r)
    (fun u hu ↦ ((hf u hu).fun_sub ((hasDerivAt_id' u).const_mul k)).differentiableAt
      |>.differentiableWithinAt)
    (fun u hu ↦ by simpa using ((hf u hu).fun_sub
      (by simpa using (hasDerivAt_id' u).const_mul k : HasDerivAt (fun r ↦ k * r) k u)).deriv)
    hs h0I
  linarith [show f 0 - k * 0 = f 0 by ring]

/-- **Lemma `tri`** (`\label{tri}`): any maximal solution of `\eqref{s2}` with
$\psi(0) \in H \cup C \cup S$ and constant $\tau \equiv b$ on $I$ satisfies $b \in \{-1, 0, 1\}$ and
$I = \mathbb{R}$, and is explicitly either the singular solution (item `i`) or a linear solution in
$S$ with $a^2 = c^2$ (item `ii`). -/
theorem lem_tri {a c b : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hmax : IsMaximalSsSol a c ψ I) (h0 : ψ 0 ∈ setH ∪ setC ∪ setS)
    (hb : ∀ s ∈ I, (ψ s).2.1 = b) :
    (b ∈ ({-1, 0, 1} : Set ℝ) ∧ I = Set.univ) ∧
    (b = 0 → (∀ s, ψ s = ((ψ 0).1, 0, c * (ψ 0).1)) ∧ (c < 0 → ∀ s, ψ s ∈ setH) ∧
      (c = 0 → ∀ s, ψ s ∈ setC) ∧ (0 < c → ∀ s, ψ s ∈ setS)) ∧
    (b ^ 2 = 1 → a ^ 2 = c ^ 2 ∧ c + a * b = 0 ∧
      (∀ s, ψ s = (b * s + (ψ 0).1, b, 0)) ∧ ∀ s, ψ s ∈ setS) := by
  have hsol := hmax.isSsSolOn; let α₀ : ℝ := (ψ 0).1; let η₀ : ℝ := (ψ 0).2.2
  have hα_eq : ∀ s ∈ I, (ψ s).1 = b * s + α₀ := fun s hs ↦ by
    linarith [affine_of_hasDerivAt_const hsol.isOpen hsol.ordConnected hsol.zero_mem b
      (fun u hu ↦ by rw [← hb u hu]; exact hasDerivAt_alpha hsol hu) hs]
  have hη_eq : ∀ s ∈ I, (ψ s).2.2 = η₀ - (c + a * b) * b * s := fun s hs ↦ by
    linarith [affine_of_hasDerivAt_const hsol.isOpen hsol.ordConnected hsol.zero_mem
      (-(c + a * b) * b) (fun u hu ↦ by rw [← hb u hu]; exact hasDerivAt_eta hsol hu) hs]
  have hτ'_zero : ∀ s ∈ I, (c + a * b) * (ψ s).1 - (ψ s).2.2 = 0 := fun s hs ↦ by
    have hev : (fun t ↦ (ψ t).2.1) =ᶠ[𝓝 s] fun _ ↦ b :=
      Filter.eventually_of_mem (hsol.isOpen.mem_nhds hs) hb
    have hd := deriv_tau_eq hsol hs; rw [hb s hs, hev.deriv_eq, deriv_const'] at hd; exact hd.symm
  have hη₀_eq : η₀ = (c + a * b) * α₀ := by
    have h := hτ'_zero 0 hsol.zero_mem; change (c + a * b) * α₀ - η₀ = 0 at h; linarith
  have hprod_zero : (c + a * b) * b = 0 := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hsol.isOpen 0 hsol.zero_mem
    have hmem : ε / 2 ∈ I := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)
    have h := hτ'_zero (ε / 2) hmem; rw [hα_eq (ε / 2) hmem, hη_eq (ε / 2) hmem, hη₀_eq] at h
    exact (mul_eq_zero.mp (by linear_combination h)).resolve_right hε.ne'
  have hψ0_eq : ψ 0 = (α₀, b, η₀) := by ext <;> simp [α₀, hb 0 hsol.zero_mem, η₀]
  have hcab_of_ne : b ≠ 0 → c + a * b = 0 := (mul_eq_zero.mp hprod_zero).resolve_right
  have hI_univ : I = Set.univ := Set.eq_univ_iff_forall.mpr fun s ↦ by
    rcases eq_or_ne b 0 with rfl | hb0
    · exact (hmax.maximal (isMaximalSsSol_singular a c α₀).isSsSolOn
        (by rw [hψ0_eq, hη₀_eq]; simp)).1 (mem_univ s)
    · have hcab := hcab_of_ne hb0
      exact (hmax.maximal (isMaximalSsSol_linear (α₀ := α₀) hcab).isSsSolOn
        (by rw [hψ0_eq, hη₀_eq, hcab]; simp)).1 (mem_univ s)
  have hb_mem : b ∈ ({-1, 0, 1} : Set ℝ) := by
    rcases eq_or_ne b 0 with rfl | hb0
    · simp
    · have hinv0 : ssInvariant (ψ 0) = b ^ 2 := by
        rw [hψ0_eq, hη₀_eq, hcab_of_ne hb0, ssInvariant_mk]; ring
      have hsq : b ^ 2 = 1 := h0.elim (fun h ↦ h.elim
        (fun hH ↦ absurd hH.1 (by rw [hinv0]; nlinarith [sq_nonneg b]))
        (fun hC ↦ absurd hC.2.1 (by rw [hinv0]; exact pow_ne_zero 2 hb0)))
        (fun hS ↦ hinv0 ▸ mem_setS_iff.mp hS)
      rcases sq_eq_one_iff.mp hsq with rfl | rfl <;> simp
  refine ⟨⟨hb_mem, hI_univ⟩, ?_, ?_⟩
  · intro hb0; subst hb0
    have hψ_all : ∀ s, ψ s = (α₀, 0, c * α₀) := fun s ↦ by
      ext <;> [exact (hα_eq s (hI_univ ▸ mem_univ s)).trans (by ring);
        exact hb s (hI_univ ▸ mem_univ s);
        exact (hη_eq s (hI_univ ▸ mem_univ s)).trans (by rw [hη₀_eq]; ring)]
    have hinv0 : ssInvariant (ψ 0) = 2 * c * α₀ ^ 2 := by rw [hψ_all 0, ssInvariant_mk]; ring
    have hC_ne : c ≠ 0 → ψ 0 ∉ setC := fun hc0 hC ↦ hC.1 (by
      have hsq : α₀ ^ 2 = 0 := (mul_eq_zero.mp (hinv0 ▸ hC.2.1)).resolve_left
        (mul_ne_zero two_ne_zero hc0)
      rw [hψ_all 0, sq_eq_zero_iff.mp hsq]; ext <;> simp)
    refine ⟨hψ_all,
      fun hc s ↦ mem_setH_of_isSsSolOn hsol (h0.elim (fun h ↦ h.elim id (fun hC ↦
        absurd hC (hC_ne hc.ne))) fun hS ↦ absurd (by
          have := mem_setS_iff.mp hS; rw [hinv0] at this; nlinarith [sq_nonneg α₀, hc])
        id) (hI_univ ▸ mem_univ s),
      fun hc s ↦ mem_setC_of_isSsSolOn hsol (h0.elim (fun h ↦ h.elim (fun hH ↦
        absurd (hψ_all 0 ▸ hH) (not_mem_setH_singular_of_nonneg hc.ge α₀)) id)
        fun hS ↦ absurd (hψ_all 0 ▸ hS) (not_mem_setS_singular_of_nonpos hc.le α₀))
        (hI_univ ▸ mem_univ s),
      fun hc s ↦ mem_setS_of_isSsSolOn hsol (h0.elim (fun h ↦ h.elim (fun hH ↦
        absurd (hψ_all 0 ▸ hH) (not_mem_setH_singular_of_nonneg hc.le α₀))
        fun hC ↦ absurd hC (hC_ne hc.ne')) id) (hI_univ ▸ mem_univ s)⟩
  · intro hbsq
    have hcab := hcab_of_ne fun h ↦ by rw [h] at hbsq; norm_num at hbsq
    have hψ_all : ∀ s, ψ s = (b * s + α₀, b, 0) := fun s ↦ by
      ext <;> [exact hα_eq s (hI_univ ▸ mem_univ s); exact hb s (hI_univ ▸ mem_univ s);
        exact (hη_eq s (hI_univ ▸ mem_univ s)).trans (by rw [hη₀_eq, hcab]; ring)]
    exact ⟨by rw [eq_neg_of_add_eq_zero_left hcab, neg_sq, mul_pow, hbsq, mul_one], hcab, hψ_all,
      fun s ↦ by rw [mem_setS_iff, hψ_all s, ssInvariant_mk, hbsq]; ring⟩

/-! ### 7. Lyapunov Function $g(s) = c\alpha(s) + \eta(s)$ -/

/-- Auxiliary Lyapunov function $g(\alpha, \tau, \eta) = c\alpha + \eta$ (from Lemma `ln5`). -/
def lyapG (c : ℝ) (ψ : ℝ × ℝ × ℝ) : ℝ := c * ψ.1 + ψ.2.2

lemma lyapG_def (c : ℝ) (ψ : ℝ × ℝ × ℝ) : lyapG c ψ = c * ψ.1 + ψ.2.2 := by rfl
@[simp] lemma lyapG_mk (c α τ η : ℝ) : lyapG c (α, τ, η) = c * α + η := by rfl

/-- Along any solution of `\eqref{s2}`, $g'(s) = -a \tau^2(s)$. -/
theorem hasDerivAt_lyapG {a c : ℝ} {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSsSolOn a c ψ I) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (fun t ↦ lyapG c (ψ t)) (-a * (ψ s).2.1 ^ 2) s := by
  rw [show (fun t ↦ lyapG c (ψ t)) = fun t ↦ c * (ψ t).1 + (ψ t).2.2 by funext t; rfl]
  exact (((hasDerivAt_alpha hψ hs).const_mul c).fun_add (hasDerivAt_eta hψ hs)).congr_deriv
    (by ring)

/-- For $a > 0$, $s \mapsto c\alpha(s) + \eta(s)$ is antitone (nonincreasing) on $I$. -/
theorem antitoneOn_lyapG {a c : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ} {I : Set ℝ}
    (hψ : IsSsSolOn a c ψ I) : AntitoneOn (fun s ↦ lyapG c (ψ s)) I :=
  antitoneOn_of_hasDerivWithinAt_nonpos hψ.ordConnected.convex (f' := fun s ↦ -a * (ψ s).2.1 ^ 2)
    (fun _ hs ↦ (hasDerivAt_lyapG hψ hs).continuousAt.continuousWithinAt)
    (fun _ hs ↦ (hasDerivAt_lyapG hψ (interior_subset hs)).hasDerivWithinAt)
    (fun s _ ↦ by nlinarith [sq_nonneg (ψ s).2.1, ha.le])

end Papers.arxiv_2109_03677
