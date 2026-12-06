module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jehanzeb Chaudhry, Donald Estep, Simon
   Tavener, "A posteriori error analysis for a space-time parallel discretization of parabolic
   partial differential equations", arXiv:2111.00606, https://arxiv.org/abs/2111.00606. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Topology.Algebra.Module.Basic
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import PaperLib.NumericalAnalysis.TimeIntegration.Parareal

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Core Structures and Parareal Algorithms for Space-Time Parallel Error Analysis

This module defines the canonical Gelfand-triple parabolic PDE problem, quantity of interest,
temporal subdomain partitions, subgrid time partitions, subdomain evolution propagators, and both
the variational and standard formulations of the Parareal algorithm.

## Main declarations

- `ParabolicSystem`: abstract parabolic PDE $(\dot{u}, v)_H + a(u, v) = l(v)$ on $(0, T]$ with
  coercive continuous bilinear form $a$ on $V \hookrightarrow H$ and terminal quantity of
  interest $\mathcal{Q}(w) = (\psi, w)_H$.
- `IsWeakParabolicSolutionOn`, `IsWeakAdjointSolutionOn`: weak primal and backward adjoint
  solution predicates on subintervals $(a_0, b_0]$.
- `TemporalPartition`, `SubgridPartition`, `SubdomainPropagator`: synchronization partition
  $0 = T_0 < T_1 < \dots < T_{P_t} = T$, local step partitions, and initial-value-preserving
  subdomain evolution operators.
- `PararealState`, `vparStep`, `vparIter`, `vparStepLiteral`, `vparIterLiteral`: variational
  Parareal algorithm (`VPAR`) with the corrected jump index $C^{p-1,\{k_t-1\}}$ as well as the
  literal typeset index $C^{p,\{k_t-1\}}$ for discrepancy analysis.
- `StdPararealState`, `stdParStep`, `stdParIter`, `globalFineEnd`: standard Parareal algorithm
  (`PAR`) at synchronization nodes and terminal fine-scale evaluation.

## Source correspondence

- `\eqref{eq:pde}`, `\eqref{eq:qoi_def}` (`Parareal_PDE.tex`):
  `ParabolicSystem`, `ParabolicSystem.qoi`, `IsWeakParabolicSolutionOn`.
- `\label{sec:TPA}`, `\label{alg:parareal_variational}`: `TemporalPartition`,
  `SubdomainPropagator`, `PararealState`, `vparStep`, `vparIter`, `globalFineEnd`.
- `\label{sec:time_space_discretization}`: `SubgridPartition`.
- `\eqref{eq:generic_phi_p}`: `IsWeakAdjointSolutionOn`.
- `\label{alg:parareal_standard}`: `StdPararealState`, `stdParStep`, `stdParIter`.

## Formalization Notes

- In `\label{alg:parareal_variational}` (`Parareal_PDE.tex`, line 411), the coarse update is
  typeset with $+ C^{p,\{k_t-1\}}$ instead of $+ C^{p-1,\{k_t-1\}}$. `vparIter` uses the
  mathematically intended index $+ C^{p-1,\{k_t-1\}}$ (matching `\label{sec:appendix_Parareal}`
  and `\label{sec:appendix_coarse_error}`), while `vparIterLiteral` preserves the literal index
  for the counterexample in `AppendixAndExamples.lean`.
-/

namespace Papers.arxiv_2111_00606

open scoped InnerProductSpace

public section

universe u v

/-- Abstract parabolic PDE system in a Gelfand triple $V \hookrightarrow H \hookrightarrow V^*$:
$(\dot{u}(t), v)_H + a(u(t), v) = l(v)$ on $(0, T]$ with initial condition $u(0) = u_0$ and
terminal quantity of interest $\mathcal{Q}(w) = (\psi, w)_H$. -/
structure ParabolicSystem (H : Type u) (V : Type v)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] where
  /-- Continuous dense embedding $V \hookrightarrow H$ (e.g. $H_0^1(\Omega) \hookrightarrow
  L^2(\Omega)$). -/
  ι : V →L[ℝ] H
  /-- Continuous bilinear form $a : V \times V \to \mathbb{R}$. -/
  a : V →L[ℝ] V →L[ℝ] ℝ
  /-- Coercivity of the bilinear form $a$ on $V$. -/
  ha : IsCoercive a
  /-- Continuous right-hand side functional $l \in V^*$. -/
  l : StrongDual ℝ V
  /-- Initial condition $u_0 \in H$. -/
  u₀ : H
  /-- Adjoint terminal data $\psi \in H$ defining the quantity of interest. -/
  ψ : H
  /-- Final simulation time $T > 0$. -/
  T : ℝ
  /-- Positivity of the final time $T$. -/
  hT : 0 < T

section SystemAPI

variable {H : Type u} {V : Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Terminal quantity of interest $\mathcal{Q}(w) = (\psi, w)_H$. -/
def ParabolicSystem.qoi (sys : ParabolicSystem H V) (w : H) : ℝ :=
  ⟪sys.ψ, w⟫_ℝ

/-- Evaluation lemma for `ParabolicSystem.qoi`. -/
@[simp]
lemma ParabolicSystem.qoi_apply (sys : ParabolicSystem H V) (w : H) :
    sys.qoi w = ⟪sys.ψ, w⟫_ℝ := by
  unfold ParabolicSystem.qoi
  rfl

/-- Linearity of the quantity of interest under subtraction. -/
lemma ParabolicSystem.qoi_sub (sys : ParabolicSystem H V) (w₁ w₂ : H) :
    sys.qoi (w₁ - w₂) = sys.qoi w₁ - sys.qoi w₂ := by
  simp only [ParabolicSystem.qoi_apply, inner_sub_right]

/-- Weak primal parabolic equation $(\dot{u}(t), v)_H + a(u(t), v) = l(v)$ for all $v \in V$ and
$t \in (a_0, b_0]$. -/
def IsWeakParabolicSolutionOn (sys : ParabolicSystem H V) (a₀ b₀ : ℝ)
    (u : ℝ → V) (uDot : ℝ → H) : Prop :=
  ∀ t ∈ Set.Ioc a₀ b₀, ∀ v : V, ⟪uDot t, sys.ι v⟫_ℝ + sys.a (u t) v = sys.l v

/-- Unfolding characterization of `IsWeakParabolicSolutionOn`. -/
lemma isWeakParabolicSolutionOn_iff (sys : ParabolicSystem H V) (a₀ b₀ : ℝ)
    (u : ℝ → V) (uDot : ℝ → H) :
    IsWeakParabolicSolutionOn sys a₀ b₀ u uDot ↔
      ∀ t ∈ Set.Ioc a₀ b₀, ∀ v : V, ⟪uDot t, sys.ι v⟫_ℝ + sys.a (u t) v = sys.l v := by
  unfold IsWeakParabolicSolutionOn
  exact Iff.rfl

/-- Weak backward adjoint equation $(-\dot{\phi}(t), v)_H = -a(v, \phi(t))$ for all $v \in V$ and
$t \in (a_0, b_0]$. -/
def IsWeakAdjointSolutionOn (sys : ParabolicSystem H V) (a₀ b₀ : ℝ)
    (φ : ℝ → V) (φDot : ℝ → H) : Prop :=
  ∀ t ∈ Set.Ioc a₀ b₀, ∀ v : V, ⟪-φDot t, sys.ι v⟫_ℝ = -sys.a v (φ t)

/-- Unfolding characterization of `IsWeakAdjointSolutionOn`. -/
lemma isWeakAdjointSolutionOn_iff (sys : ParabolicSystem H V) (a₀ b₀ : ℝ)
    (φ : ℝ → V) (φDot : ℝ → H) :
    IsWeakAdjointSolutionOn sys a₀ b₀ φ φDot ↔
      ∀ t ∈ Set.Ioc a₀ b₀, ∀ v : V, ⟪-φDot t, sys.ι v⟫_ℝ = -sys.a v (φ t) := by
  unfold IsWeakAdjointSolutionOn
  exact Iff.rfl

end SystemAPI

/-- Partition $0 = T_0 < T_1 < \dots < T_{P_t} = T$ of $[0, T]$ into $P_t \ge 1$ non-overlapping
temporal subdomains $[T_{p-1}, T_p]$. -/
structure TemporalPartition (T : ℝ) where
  /-- Number of temporal subdomains $P_t$. -/
  P_t : ℕ
  /-- Positivity of the number of temporal subdomains. -/
  hP : 0 < P_t
  /-- Synchronization times $T_0, T_1, \dots, T_{P_t}$. -/
  Tnode : Fin (P_t + 1) → ℝ
  /-- Left endpoint $T_0 = 0$. -/
  hZero : Tnode 0 = 0
  /-- Right endpoint $T_{P_t} = T$. -/
  hEnd : Tnode ⟨P_t, Nat.lt_succ_self P_t⟩ = T
  /-- Strict monotonicity $T_0 < T_1 < \dots < T_{P_t}$. -/
  hMono : StrictMono Tnode

section PartitionAPI

variable {T : ℝ}

/-- Left endpoint of temporal subdomain $p \in \{0, \dots, P_t - 1\}$. -/
def TemporalPartition.leftEnd (part : TemporalPartition T) (p : Fin part.P_t) : ℝ :=
  part.Tnode p.castSucc

/-- Right endpoint of temporal subdomain $p \in \{0, \dots, P_t - 1\}$. -/
def TemporalPartition.rightEnd (part : TemporalPartition T) (p : Fin part.P_t) : ℝ :=
  part.Tnode p.succ

/-- Unfolding lemma for `TemporalPartition.leftEnd`. -/
@[simp]
lemma TemporalPartition.leftEnd_apply (part : TemporalPartition T) (p : Fin part.P_t) :
    part.leftEnd p = part.Tnode p.castSucc := by
  unfold TemporalPartition.leftEnd
  rfl

/-- Unfolding lemma for `TemporalPartition.rightEnd`. -/
@[simp]
lemma TemporalPartition.rightEnd_apply (part : TemporalPartition T) (p : Fin part.P_t) :
    part.rightEnd p = part.Tnode p.succ := by
  unfold TemporalPartition.rightEnd
  rfl

/-- Strict ordering $T_p < T_{p+1}$ across each temporal subdomain. -/
lemma TemporalPartition.leftEnd_lt_rightEnd (part : TemporalPartition T) (p : Fin part.P_t) :
    part.leftEnd p < part.rightEnd p := by
  simp only [TemporalPartition.leftEnd_apply, TemporalPartition.rightEnd_apply]
  exact part.hMono Fin.castSucc_lt_succ

/-- Ordering $T_p \le T_{p+1}$ across each temporal subdomain. -/
lemma TemporalPartition.leftEnd_le_rightEnd (part : TemporalPartition T) (p : Fin part.P_t) :
    part.leftEnd p ≤ part.rightEnd p :=
  (part.leftEnd_lt_rightEnd p).le

/-- Monotonicity $T_i \le T_j$ for $i \le j$. -/
lemma TemporalPartition.Tnode_le_of_le (part : TemporalPartition T)
    {i j : Fin (part.P_t + 1)} (hij : i ≤ j) :
    part.Tnode i ≤ part.Tnode j :=
  part.hMono.monotone hij

end PartitionAPI

/-- Local subgrid partition $t_{\mathrm{left}} = t_0 < t_1 < \dots < t_N = t_{\mathrm{right}}$ of
a temporal subdomain into $N \ge 1$ time steps. -/
structure SubgridPartition (tLeft tRight : ℝ) where
  /-- Number of local time steps $N$. -/
  N : ℕ
  /-- Positivity of the number of local time steps. -/
  hN : 0 < N
  /-- Local time nodes $t_0, \dots, t_N$. -/
  t : Fin (N + 1) → ℝ
  /-- Left endpoint $t_0 = t_{\mathrm{left}}$. -/
  hZero : t 0 = tLeft
  /-- Right endpoint $t_N = t_{\mathrm{right}}$. -/
  hEnd : t ⟨N, Nat.lt_succ_self N⟩ = tRight
  /-- Strict monotonicity $t_0 < t_1 < \dots < t_N$. -/
  hMono : StrictMono t

section SubgridAPI

variable {tLeft tRight : ℝ}

/-- Local time step size $\Delta t_n = t_{n+1} - t_n$. -/
def SubgridPartition.dt (grid : SubgridPartition tLeft tRight) (n : Fin grid.N) : ℝ :=
  grid.t n.succ - grid.t n.castSucc

/-- Evaluation lemma for `SubgridPartition.dt`. -/
@[simp]
lemma SubgridPartition.dt_apply (grid : SubgridPartition tLeft tRight) (n : Fin grid.N) :
    grid.dt n = grid.t n.succ - grid.t n.castSucc := by
  unfold SubgridPartition.dt
  rfl

/-- Positivity $\Delta t_n > 0$ of every local time step. -/
lemma SubgridPartition.dt_pos (grid : SubgridPartition tLeft tRight) (n : Fin grid.N) :
    0 < grid.dt n := by
  rw [SubgridPartition.dt_apply]
  exact sub_pos.mpr (grid.hMono Fin.castSucc_lt_succ)

/-- Ordering $t_n \le t_{n+1}$ across each local time step. -/
lemma SubgridPartition.node_le_succ (grid : SubgridPartition tLeft tRight) (n : Fin grid.N) :
    grid.t n.castSucc ≤ grid.t n.succ :=
  (grid.hMono Fin.castSucc_lt_succ).le

end SubgridAPI

/-- Space-time subdomain propagator $F^p[\alpha](t)$ on temporal subdomains $[T_{p-1}, T_p]$,
preserving the initial value $F^p[\alpha](T_{p-1}) = \alpha$. -/
structure SubdomainPropagator {T : ℝ} (part : TemporalPartition T) (H : Type u) where
  /-- Space-time solver map $(p, \alpha, t) \mapsto F^p[\alpha](t)$. -/
  eval : Fin part.P_t → H → ℝ → H
  /-- Initial-value consistency $F^p[\alpha](T_p) = \alpha$ at the left endpoint. -/
  hInit : ∀ (p : Fin part.P_t) (α : H), eval p α (part.leftEnd p) = α

section PararealAlgorithms

variable {T : ℝ} {H : Type u}

/-- State of the variational Parareal algorithm (`VPAR`) after a sweep: coarse space-time
solutions $\widehat{U}^{p,\{k_t\}}(t)$, fine space-time solutions $U^{p,\{k_t\}}(t)$, and
inter-subdomain corrections $C^{p,\{k_t\}}$. Index $0$ corresponds to the initial boundary at
$T_0 = 0$, and index $p.\mathrm{succ}$ ($p \in \mathrm{Fin}\,P_t$) corresponds to subdomain
$p + 1 \in \{1, \dots, P_t\}$. -/
structure PararealState (P_t : ℕ) (H : Type u) where
  /-- Coarse space-time trajectories $\widehat{U}^{p,\{k_t\}}(t)$. -/
  Uhat : Fin (P_t + 1) → ℝ → H
  /-- Fine space-time trajectories $U^{p,\{k_t\}}(t)$. -/
  U : Fin (P_t + 1) → ℝ → H
  /-- Parareal corrections $C^{p,\{k_t\}}$. -/
  corr : Fin (P_t + 1) → H

/-- Global fine-scale Parareal solution $U^{\{k_t\}}(T)$ at the final time $T = T_{P_t}$. -/
def globalFineEnd (part : TemporalPartition T) (st : PararealState part.P_t H) : H :=
  st.U ⟨part.P_t, Nat.lt_succ_self part.P_t⟩ (part.Tnode ⟨part.P_t, Nat.lt_succ_self part.P_t⟩)

/-- Unfolding lemma for `globalFineEnd`. -/
@[simp]
lemma globalFineEnd_apply (part : TemporalPartition T) (st : PararealState part.P_t H) :
    globalFineEnd part st =
      st.U ⟨part.P_t, Nat.lt_succ_self part.P_t⟩
        (part.Tnode ⟨part.P_t, Nat.lt_succ_self part.P_t⟩) := by
  unfold globalFineEnd
  rfl

private def prefixRec {S : Type*} {P_t : ℕ} (s₀ : S)
    (step : (m : ℕ) → m < P_t → S → S) : (m : ℕ) → m ≤ P_t → S
  | 0, _ => s₀
  | m + 1, hm => step m (Nat.lt_of_succ_le hm) (prefixRec s₀ step m (Nat.le_of_succ_le hm))

private lemma prefixRec_agree {S : Type*} {P_t : ℕ} (s₀ : S)
    (step : (m : ℕ) → m < P_t → S → S) {m k : ℕ} (hmk : m ≤ k) (hk : k ≤ P_t)
    (P : S → Prop) (hinv : ∀ (r : ℕ) (hr : r < P_t) (s : S), m ≤ r → (P (step r hr s) ↔ P s)) :
    P (prefixRec s₀ step k hk) ↔ P (prefixRec s₀ step m (hmk.trans hk)) := by
  induction k with
  | zero =>
      obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hmk
      exact Iff.rfl
  | succ k ih =>
      rcases Nat.eq_or_lt_of_le hmk with rfl | hlt
      · exact Iff.rfl
      · have hmk' : m ≤ k := Nat.le_of_lt_succ hlt
        have hk' : k ≤ P_t := Nat.le_of_succ_le hk
        calc
          P (prefixRec s₀ step (k + 1) hk)
              ↔ P (prefixRec s₀ step k hk') := hinv k (Nat.lt_of_succ_le hk) _ hmk'
          _ ↔ P (prefixRec s₀ step m (hmk'.trans hk')) := ih hmk' hk'

variable [AddCommGroup H]

private def vparSubdomainStep (part : TemporalPartition T) (G F : SubdomainPropagator part H)
    (prev : PararealState part.P_t H) (m : ℕ) (hm : m < part.P_t)
    (st : PararealState part.P_t H) : PararealState part.P_t H :=
  let p : Fin part.P_t := ⟨m, hm⟩
  let initP : H := st.Uhat p.castSucc (part.leftEnd p) + prev.corr p.castSucc
  let uhatP : ℝ → H := fun t ↦ G.eval p initP t
  let uP : ℝ → H := fun t ↦ F.eval p (uhatP (part.leftEnd p)) t
  let corrP : H := uP (part.rightEnd p) - G.eval p (uhatP (part.leftEnd p)) (part.rightEnd p)
  { Uhat := Function.update st.Uhat p.succ uhatP
    U := Function.update st.U p.succ uP
    corr := Function.update st.corr p.succ corrP }

/-- Single outer iteration $k_t \mapsto k_t + 1$ of the variational Parareal algorithm (`VPAR`)
with the corrected index $+ C^{p-1,\{k_t-1\}}$. -/
def vparStep (part : TemporalPartition T) (G F : SubdomainPropagator part H)
    (Uhat₀ : H) (prev : PararealState part.P_t H) : PararealState part.P_t H :=
  prefixRec { Uhat := fun _ _ ↦ Uhat₀, U := fun _ _ ↦ Uhat₀, corr := fun _ ↦ 0 }
    (vparSubdomainStep part G F prev) part.P_t le_rfl

/-- Multi-iteration variational Parareal sequence $k_t \mapsto (\widehat{U}^{\{k_t\}},
U^{\{k_t\}}, C^{\{k_t\}})$ initialized with $C^{p,\{0\}} = 0$. -/
def vparIter (part : TemporalPartition T) (G F : SubdomainPropagator part H)
    (Uhat₀ : H) : ℕ → PararealState part.P_t H
  | 0 =>
      { Uhat := fun _ _ ↦ Uhat₀
        U := fun _ _ ↦ Uhat₀
        corr := fun _ ↦ 0 }
  | k + 1 => vparStep part G F Uhat₀ (vparIter part G F Uhat₀ k)

private def vparLiteralSubdomainStep (part : TemporalPartition T)
    (G F : SubdomainPropagator part H) (prev : PararealState part.P_t H)
    (m : ℕ) (hm : m < part.P_t) (st : PararealState part.P_t H) : PararealState part.P_t H :=
  let p : Fin part.P_t := ⟨m, hm⟩
  let initP : H := st.Uhat p.castSucc (part.leftEnd p) + prev.corr p.succ
  let uhatP : ℝ → H := fun t ↦ G.eval p initP t
  let uP : ℝ → H := fun t ↦ F.eval p (uhatP (part.leftEnd p)) t
  let corrP : H := uP (part.rightEnd p) - G.eval p (uhatP (part.leftEnd p)) (part.rightEnd p)
  { Uhat := Function.update st.Uhat p.succ uhatP
    U := Function.update st.U p.succ uP
    corr := Function.update st.corr p.succ corrP }

/-- Single outer iteration for the literal typeset index $+ C^{p,\{k_t-1\}}$ in
`\label{alg:parareal_variational}` (line 411). -/
def vparStepLiteral (part : TemporalPartition T) (G F : SubdomainPropagator part H)
    (Uhat₀ : H) (prev : PararealState part.P_t H) : PararealState part.P_t H :=
  prefixRec { Uhat := fun _ _ ↦ Uhat₀, U := fun _ _ ↦ Uhat₀, corr := fun _ ↦ 0 }
    (vparLiteralSubdomainStep part G F prev) part.P_t le_rfl

/-- Multi-iteration variational Parareal sequence using the literal typeset index
$+ C^{p,\{k_t-1\}}$. -/
def vparIterLiteral (part : TemporalPartition T) (G F : SubdomainPropagator part H)
    (Uhat₀ : H) : ℕ → PararealState part.P_t H
  | 0 =>
      { Uhat := fun _ _ ↦ Uhat₀
        U := fun _ _ ↦ Uhat₀
        corr := fun _ ↦ 0 }
  | k + 1 => vparStepLiteral part G F Uhat₀ (vparIterLiteral part G F Uhat₀ k)

/-- State of the standard Parareal algorithm (`PAR`) at
synchronization points $T_0, \dots, T_{P_t}$: coarse predictor values $\widetilde{U}_p^{(k_t)}$,
fine values $\overline{U}_p^{(k_t)}$, and corrections $C_p^{k_t}$. -/
structure StdPararealState (P_t : ℕ) (H : Type u) where
  /-- Coarse predictor values $\widetilde{U}_p^{(k_t)}$ at $T_p$. -/
  Utilde : Fin (P_t + 1) → H
  /-- Fine solution values $\overline{U}_p^{(k_t)}$ at $T_p$. -/
  Ubar : Fin (P_t + 1) → H
  /-- Parareal corrections $C_p^{k_t}$. -/
  corr : Fin (P_t + 1) → H

private def stdParSubdomainStep (part : TemporalPartition T) (G F : SubdomainPropagator part H)
    (prev : StdPararealState part.P_t H) (m : ℕ) (hm : m < part.P_t)
    (st : StdPararealState part.P_t H) : StdPararealState part.P_t H :=
  let p : Fin part.P_t := ⟨m, hm⟩
  let utildeP : H := G.eval p (st.Utilde p.castSucc) (part.rightEnd p) + prev.corr p.succ
  let ubarP : H := F.eval p (st.Utilde p.castSucc) (part.rightEnd p)
  let corrP : H := ubarP - G.eval p (st.Utilde p.castSucc) (part.rightEnd p)
  { Utilde := Function.update st.Utilde p.succ utildeP
    Ubar := Function.update st.Ubar p.succ ubarP
    corr := Function.update st.corr p.succ corrP }

/-- Single outer sweep $k_t \mapsto k_t + 1$ of the standard Parareal algorithm (`PAR`). -/
def stdParStep (part : TemporalPartition T) (G F : SubdomainPropagator part H)
    (Uhat₀ : H) (prev : StdPararealState part.P_t H) : StdPararealState part.P_t H :=
  prefixRec { Utilde := fun _ ↦ Uhat₀, Ubar := fun _ ↦ Uhat₀, corr := fun _ ↦ 0 }
    (stdParSubdomainStep part G F prev) part.P_t le_rfl

/-- Multi-iteration standard Parareal sequence initialized with $C_p^0 = 0$. -/
def stdParIter (part : TemporalPartition T) (G F : SubdomainPropagator part H)
    (Uhat₀ : H) : ℕ → StdPararealState part.P_t H
  | 0 =>
      { Utilde := fun _ ↦ Uhat₀
        Ubar := fun _ ↦ Uhat₀
        corr := fun _ ↦ 0 }
  | k + 1 => stdParStep part G F Uhat₀ (stdParIter part G F Uhat₀ k)

/-- Unfolding of `vparIter` at $k_t = 0$. -/
@[simp]
lemma vparIter_zero (part : TemporalPartition T) (G F : SubdomainPropagator part H)
    (Uhat₀ : H) :
    vparIter part G F Uhat₀ 0 =
      { Uhat := fun _ _ ↦ Uhat₀, U := fun _ _ ↦ Uhat₀, corr := fun _ ↦ 0 } := by
  simp [vparIter]

/-- Unfolding of `vparIter` at $k_t + 1$. -/
@[simp]
lemma vparIter_succ (part : TemporalPartition T) (G F : SubdomainPropagator part H)
    (Uhat₀ : H) (k : ℕ) :
    vparIter part G F Uhat₀ (k + 1) = vparStep part G F Uhat₀ (vparIter part G F Uhat₀ k) := by
  simp [vparIter]

/-- Unfolding of `vparIterLiteral` at $k_t = 0$. -/
@[simp]
lemma vparIterLiteral_zero (part : TemporalPartition T) (G F : SubdomainPropagator part H)
    (Uhat₀ : H) :
    vparIterLiteral part G F Uhat₀ 0 =
      { Uhat := fun _ _ ↦ Uhat₀, U := fun _ _ ↦ Uhat₀, corr := fun _ ↦ 0 } := by
  simp [vparIterLiteral]

/-- Unfolding of `vparIterLiteral` at $k_t + 1$. -/
@[simp]
lemma vparIterLiteral_succ (part : TemporalPartition T) (G F : SubdomainPropagator part H)
    (Uhat₀ : H) (k : ℕ) :
    vparIterLiteral part G F Uhat₀ (k + 1) =
      vparStepLiteral part G F Uhat₀ (vparIterLiteral part G F Uhat₀ k) := by
  simp [vparIterLiteral]

/-- Unfolding of `stdParIter` at $k_t = 0$. -/
@[simp]
lemma stdParIter_zero (part : TemporalPartition T) (G F : SubdomainPropagator part H)
    (Uhat₀ : H) :
    stdParIter part G F Uhat₀ 0 =
      { Utilde := fun _ ↦ Uhat₀, Ubar := fun _ ↦ Uhat₀, corr := fun _ ↦ 0 } := by
  simp [stdParIter]

/-- Unfolding of `stdParIter` at $k_t + 1$. -/
@[simp]
lemma stdParIter_succ (part : TemporalPartition T) (G F : SubdomainPropagator part H)
    (Uhat₀ : H) (k : ℕ) :
    stdParIter part G F Uhat₀ (k + 1) =
      stdParStep part G F Uhat₀ (stdParIter part G F Uhat₀ k) := by
  simp [stdParIter]

private lemma prefixRec_eval_succ {S : Type*} {P_t : ℕ} (s₀ : S)
    (step : (m : ℕ) → m < P_t → S → S) {α : Type*} (proj : S → α) (p : Fin P_t)
    (hinv : ∀ (r : ℕ) (hr : r < P_t) (s : S), p.succ ≠ (⟨r, hr⟩ : Fin P_t).succ →
      proj (step r hr s) = proj s) :
    proj (prefixRec s₀ step P_t le_rfl) =
      proj (step p.val p.isLt (prefixRec s₀ step p.val (Nat.le_of_lt p.isLt))) := by
  set x := proj (step p.val p.isLt (prefixRec s₀ step p.val (Nat.le_of_lt p.isLt)))
  refine (prefixRec_agree s₀ step p.isLt le_rfl (fun s ↦ proj s = x) (fun r hr s hpr ↦ ?_)).mpr ?_
  · have hne : p.succ ≠ (⟨r, hr⟩ : Fin P_t).succ := by
      intro h
      have hv := congrArg Fin.val h
      dsimp at hv
      omega
    rw [hinv r hr s hne]
  · simp [prefixRec, x]

private lemma prefixRec_eval_castSucc {S : Type*} {P_t : ℕ} (s₀ : S)
    (step : (m : ℕ) → m < P_t → S → S) {α : Type*} (proj : S → α) (p : Fin P_t)
    (hinv : ∀ (r : ℕ) (hr : r < P_t) (s : S), p.castSucc ≠ (⟨r, hr⟩ : Fin P_t).succ →
      proj (step r hr s) = proj s) :
    proj (prefixRec s₀ step P_t le_rfl) =
      proj (prefixRec s₀ step p.val (Nat.le_of_lt p.isLt)) := by
  set x := proj (prefixRec s₀ step p.val (Nat.le_of_lt p.isLt))
  refine (prefixRec_agree s₀ step (Nat.le_of_lt p.isLt) le_rfl
    (fun s ↦ proj s = x) (fun r hr s hpr ↦ ?_)).mpr rfl
  have hne : p.castSucc ≠ (⟨r, hr⟩ : Fin P_t).succ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  rw [hinv r hr s hne]

private lemma vparStep_prefix_castSucc (part : TemporalPartition T)
    (G F : SubdomainPropagator part H) (Uhat₀ : H) (prev : PararealState part.P_t H)
    (p : Fin part.P_t) :
    (prefixRec { Uhat := fun _ _ ↦ Uhat₀, U := fun _ _ ↦ Uhat₀, corr := fun _ ↦ 0 }
      (vparSubdomainStep part G F prev) part.P_t le_rfl).Uhat p.castSucc (part.leftEnd p) =
      (prefixRec { Uhat := fun _ _ ↦ Uhat₀, U := fun _ _ ↦ Uhat₀, corr := fun _ ↦ 0 }
        (vparSubdomainStep part G F prev) p.val (Nat.le_of_lt p.isLt)).Uhat
        p.castSucc (part.leftEnd p) :=
  prefixRec_eval_castSucc _ _
    (fun (s : PararealState part.P_t H) ↦ s.Uhat p.castSucc (part.leftEnd p)) p
    (fun _ _ s hne ↦ by dsimp only [vparSubdomainStep]; rw [Function.update_of_ne hne])

private lemma vparLiteral_prefix_castSucc (part : TemporalPartition T)
    (G F : SubdomainPropagator part H) (Uhat₀ : H) (prev : PararealState part.P_t H)
    (p : Fin part.P_t) :
    (prefixRec { Uhat := fun _ _ ↦ Uhat₀, U := fun _ _ ↦ Uhat₀, corr := fun _ ↦ 0 }
      (vparLiteralSubdomainStep part G F prev) part.P_t le_rfl).Uhat p.castSucc (part.leftEnd p) =
      (prefixRec { Uhat := fun _ _ ↦ Uhat₀, U := fun _ _ ↦ Uhat₀, corr := fun _ ↦ 0 }
        (vparLiteralSubdomainStep part G F prev) p.val (Nat.le_of_lt p.isLt)).Uhat
        p.castSucc (part.leftEnd p) :=
  prefixRec_eval_castSucc _ _
    (fun (s : PararealState part.P_t H) ↦ s.Uhat p.castSucc (part.leftEnd p)) p
    (fun _ _ s hne ↦ by dsimp only [vparLiteralSubdomainStep]; rw [Function.update_of_ne hne])

private lemma stdPar_prefix_castSucc (part : TemporalPartition T) (G F : SubdomainPropagator part H)
    (Uhat₀ : H) (prev : StdPararealState part.P_t H) (p : Fin part.P_t) :
    (prefixRec { Utilde := fun _ ↦ Uhat₀, Ubar := fun _ ↦ Uhat₀, corr := fun _ ↦ 0 }
      (stdParSubdomainStep part G F prev) part.P_t le_rfl).Utilde p.castSucc =
      (prefixRec { Utilde := fun _ ↦ Uhat₀, Ubar := fun _ ↦ Uhat₀, corr := fun _ ↦ 0 }
        (stdParSubdomainStep part G F prev) p.val (Nat.le_of_lt p.isLt)).Utilde p.castSucc :=
  prefixRec_eval_castSucc _ _
    (fun (s : StdPararealState part.P_t H) ↦ s.Utilde p.castSucc) p
    (fun _ _ s hne ↦ by dsimp only [stdParSubdomainStep]; rw [Function.update_of_ne hne])

/-- Initial boundary value $\widehat{U}^{0,\{k_t+1\}}(t) = \widehat{U}_0$ in `vparStep`. -/
@[simp]
lemma vparStep_Uhat_zero (part : TemporalPartition T) (G F : SubdomainPropagator part H)
    (Uhat₀ : H) (prev : PararealState part.P_t H) (t : ℝ) :
    (vparStep part G F Uhat₀ prev).Uhat 0 t = Uhat₀ := by
  unfold vparStep
  refine (prefixRec_agree _ _ (Nat.zero_le part.P_t) le_rfl
    (fun (s : PararealState part.P_t H) ↦ s.Uhat 0 t = Uhat₀) (fun r hr s _ ↦ ?_)).mpr rfl
  dsimp only [vparSubdomainStep]
  rw [Function.update_of_ne (Fin.succ_ne_zero _).symm]

/-- Initial boundary correction $C^{0,\{k_t+1\}} = 0$ in `vparStep`. -/
@[simp]
lemma vparStep_corr_zero (part : TemporalPartition T) (G F : SubdomainPropagator part H)
    (Uhat₀ : H) (prev : PararealState part.P_t H) :
    (vparStep part G F Uhat₀ prev).corr 0 = 0 := by
  unfold vparStep
  refine (prefixRec_agree _ _ (Nat.zero_le part.P_t) le_rfl
    (fun (s : PararealState part.P_t H) ↦ s.corr 0 = 0) (fun r hr s _ ↦ ?_)).mpr rfl
  dsimp only [vparSubdomainStep]
  rw [Function.update_of_ne (Fin.succ_ne_zero _).symm]

/-- Coarse sweep recurrence on subdomain $p + 1$ in `vparStep`. -/
lemma vparStep_Uhat_succ (part : TemporalPartition T) (G F : SubdomainPropagator part H)
    (Uhat₀ : H) (prev : PararealState part.P_t H) (p : Fin part.P_t) (t : ℝ) :
    (vparStep part G F Uhat₀ prev).Uhat p.succ t =
      G.eval p ((vparStep part G F Uhat₀ prev).Uhat p.castSucc (part.leftEnd p) +
        prev.corr p.castSucc) t := by
  unfold vparStep
  rw [prefixRec_eval_succ _ _ (fun (s : PararealState part.P_t H) ↦ s.Uhat p.succ t) p
      (fun _ _ s hne ↦ by dsimp only [vparSubdomainStep]; rw [Function.update_of_ne hne]),
    vparStep_prefix_castSucc]
  dsimp only [vparSubdomainStep]; simp only [Fin.eta, Function.update_self]

/-- Fine sweep recurrence on subdomain $p + 1$ in `vparStep`. -/
lemma vparStep_U_succ (part : TemporalPartition T) (G F : SubdomainPropagator part H)
    (Uhat₀ : H) (prev : PararealState part.P_t H) (p : Fin part.P_t) (t : ℝ) :
    (vparStep part G F Uhat₀ prev).U p.succ t =
      F.eval p ((vparStep part G F Uhat₀ prev).Uhat p.succ (part.leftEnd p)) t := by
  rw [vparStep_Uhat_succ]
  unfold vparStep
  rw [prefixRec_eval_succ _ _ (fun (s : PararealState part.P_t H) ↦ s.U p.succ t) p
      (fun _ _ s hne ↦ by dsimp only [vparSubdomainStep]; rw [Function.update_of_ne hne]),
    vparStep_prefix_castSucc]
  dsimp only [vparSubdomainStep]; simp only [Fin.eta, Function.update_self]

/-- Correction update on subdomain $p + 1$ in `vparStep`. -/
lemma vparStep_corr_succ (part : TemporalPartition T) (G F : SubdomainPropagator part H)
    (Uhat₀ : H) (prev : PararealState part.P_t H) (p : Fin part.P_t) :
    (vparStep part G F Uhat₀ prev).corr p.succ =
      (vparStep part G F Uhat₀ prev).U p.succ (part.rightEnd p) -
        G.eval p ((vparStep part G F Uhat₀ prev).Uhat p.succ (part.leftEnd p))
          (part.rightEnd p) := by
  rw [vparStep_U_succ, vparStep_Uhat_succ]
  unfold vparStep
  rw [prefixRec_eval_succ _ _ (fun (s : PararealState part.P_t H) ↦ s.corr p.succ) p
      (fun _ _ s hne ↦ by dsimp only [vparSubdomainStep]; rw [Function.update_of_ne hne]),
    vparStep_prefix_castSucc]
  dsimp only [vparSubdomainStep]; simp only [Fin.eta, Function.update_self]

/-- Left-endpoint continuity $U^{p,\{k_t+1\}}(T_{p-1}) = \widehat{U}^{p,\{k_t+1\}}(T_{p-1})$. -/
lemma vparStep_U_leftEnd_eq_Uhat (part : TemporalPartition T) (G F : SubdomainPropagator part H)
    (Uhat₀ : H) (prev : PararealState part.P_t H) (p : Fin part.P_t) :
    (vparStep part G F Uhat₀ prev).U p.succ (part.leftEnd p) =
      (vparStep part G F Uhat₀ prev).Uhat p.succ (part.leftEnd p) := by
  rw [vparStep_U_succ, F.hInit]

/-- Left-endpoint coarse jump $\widehat{U}^{p,\{k_t+1\}}(T_{p-1}) =
\widehat{U}^{p-1,\{k_t+1\}}(T_{p-1}) + C^{p-1,\{k_t\}}$. -/
lemma vparStep_Uhat_leftEnd_eq (part : TemporalPartition T) (G F : SubdomainPropagator part H)
    (Uhat₀ : H) (prev : PararealState part.P_t H) (p : Fin part.P_t) :
    (vparStep part G F Uhat₀ prev).Uhat p.succ (part.leftEnd p) =
      (vparStep part G F Uhat₀ prev).Uhat p.castSucc (part.leftEnd p) + prev.corr p.castSucc := by
  rw [vparStep_Uhat_succ, G.hInit]

/-- Initial boundary value $\widehat{U}^{0,\{k_t+1\}}(t) = \widehat{U}_0$ in
`vparStepLiteral`. -/
@[simp]
lemma vparStepLiteral_Uhat_zero (part : TemporalPartition T) (G F : SubdomainPropagator part H)
    (Uhat₀ : H) (prev : PararealState part.P_t H) (t : ℝ) :
    (vparStepLiteral part G F Uhat₀ prev).Uhat 0 t = Uhat₀ := by
  unfold vparStepLiteral
  refine (prefixRec_agree _ _ (Nat.zero_le part.P_t) le_rfl
    (fun (s : PararealState part.P_t H) ↦ s.Uhat 0 t = Uhat₀) (fun r hr s _ ↦ ?_)).mpr rfl
  dsimp only [vparLiteralSubdomainStep]
  rw [Function.update_of_ne (Fin.succ_ne_zero _).symm]

/-- Coarse sweep recurrence on subdomain $p + 1$ in `vparStepLiteral`. -/
lemma vparStepLiteral_Uhat_succ (part : TemporalPartition T) (G F : SubdomainPropagator part H)
    (Uhat₀ : H) (prev : PararealState part.P_t H) (p : Fin part.P_t) (t : ℝ) :
    (vparStepLiteral part G F Uhat₀ prev).Uhat p.succ t =
      G.eval p ((vparStepLiteral part G F Uhat₀ prev).Uhat p.castSucc (part.leftEnd p) +
        prev.corr p.succ) t := by
  unfold vparStepLiteral
  rw [prefixRec_eval_succ _ _ (fun (s : PararealState part.P_t H) ↦ s.Uhat p.succ t) p
      (fun _ _ s hne ↦ by dsimp only [vparLiteralSubdomainStep]; rw [Function.update_of_ne hne]),
    vparLiteral_prefix_castSucc]
  dsimp only [vparLiteralSubdomainStep]; simp only [Fin.eta, Function.update_self]

/-- Fine sweep recurrence on subdomain $p + 1$ in `vparStepLiteral`. -/
lemma vparStepLiteral_U_succ (part : TemporalPartition T) (G F : SubdomainPropagator part H)
    (Uhat₀ : H) (prev : PararealState part.P_t H) (p : Fin part.P_t) (t : ℝ) :
    (vparStepLiteral part G F Uhat₀ prev).U p.succ t =
      F.eval p ((vparStepLiteral part G F Uhat₀ prev).Uhat p.succ (part.leftEnd p)) t := by
  rw [vparStepLiteral_Uhat_succ]
  unfold vparStepLiteral
  rw [prefixRec_eval_succ _ _ (fun (s : PararealState part.P_t H) ↦ s.U p.succ t) p
      (fun _ _ s hne ↦ by dsimp only [vparLiteralSubdomainStep]; rw [Function.update_of_ne hne]),
    vparLiteral_prefix_castSucc]
  dsimp only [vparLiteralSubdomainStep]; simp only [Fin.eta, Function.update_self]

/-- Correction update on subdomain $p + 1$ in `vparStepLiteral`. -/
lemma vparStepLiteral_corr_succ (part : TemporalPartition T) (G F : SubdomainPropagator part H)
    (Uhat₀ : H) (prev : PararealState part.P_t H) (p : Fin part.P_t) :
    (vparStepLiteral part G F Uhat₀ prev).corr p.succ =
      (vparStepLiteral part G F Uhat₀ prev).U p.succ (part.rightEnd p) -
        G.eval p ((vparStepLiteral part G F Uhat₀ prev).Uhat p.succ (part.leftEnd p))
          (part.rightEnd p) := by
  rw [vparStepLiteral_U_succ, vparStepLiteral_Uhat_succ]
  unfold vparStepLiteral
  rw [prefixRec_eval_succ _ _ (fun (s : PararealState part.P_t H) ↦ s.corr p.succ) p
      (fun _ _ s hne ↦ by dsimp only [vparLiteralSubdomainStep]; rw [Function.update_of_ne hne]),
    vparLiteral_prefix_castSucc]
  dsimp only [vparLiteralSubdomainStep]; simp only [Fin.eta, Function.update_self]

/-- Initial value $\widetilde{U}_0^{(k_t+1)} = \widehat{U}_0$ in `stdParStep`. -/
@[simp]
lemma stdParStep_Utilde_zero (part : TemporalPartition T) (G F : SubdomainPropagator part H)
    (Uhat₀ : H) (prev : StdPararealState part.P_t H) :
    (stdParStep part G F Uhat₀ prev).Utilde 0 = Uhat₀ := by
  unfold stdParStep
  refine (prefixRec_agree _ _ (Nat.zero_le part.P_t) le_rfl
    (fun (s : StdPararealState part.P_t H) ↦ s.Utilde 0 = Uhat₀) (fun r hr s _ ↦ ?_)).mpr rfl
  dsimp only [stdParSubdomainStep]
  rw [Function.update_of_ne (Fin.succ_ne_zero _).symm]

/-- Coarse predictor recurrence on subdomain $p + 1$ in `stdParStep`. -/
lemma stdParStep_Utilde_succ (part : TemporalPartition T) (G F : SubdomainPropagator part H)
    (Uhat₀ : H) (prev : StdPararealState part.P_t H) (p : Fin part.P_t) :
    (stdParStep part G F Uhat₀ prev).Utilde p.succ =
      G.eval p ((stdParStep part G F Uhat₀ prev).Utilde p.castSucc) (part.rightEnd p) +
        prev.corr p.succ := by
  unfold stdParStep
  rw [prefixRec_eval_succ _ _ (fun (s : StdPararealState part.P_t H) ↦ s.Utilde p.succ) p
      (fun _ _ s hne ↦ by dsimp only [stdParSubdomainStep]; rw [Function.update_of_ne hne]),
    stdPar_prefix_castSucc]
  dsimp only [stdParSubdomainStep]; simp only [Fin.eta, Function.update_self]

/-- Fine evaluation on subdomain $p + 1$ in `stdParStep`. -/
lemma stdParStep_Ubar_succ (part : TemporalPartition T) (G F : SubdomainPropagator part H)
    (Uhat₀ : H) (prev : StdPararealState part.P_t H) (p : Fin part.P_t) :
    (stdParStep part G F Uhat₀ prev).Ubar p.succ =
      F.eval p ((stdParStep part G F Uhat₀ prev).Utilde p.castSucc) (part.rightEnd p) := by
  unfold stdParStep
  rw [prefixRec_eval_succ _ _ (fun (s : StdPararealState part.P_t H) ↦ s.Ubar p.succ) p
      (fun _ _ s hne ↦ by dsimp only [stdParSubdomainStep]; rw [Function.update_of_ne hne]),
    stdPar_prefix_castSucc]
  dsimp only [stdParSubdomainStep]; simp only [Fin.eta, Function.update_self]

/-- Correction update on subdomain $p + 1$ in `stdParStep`. -/
lemma stdParStep_corr_succ (part : TemporalPartition T) (G F : SubdomainPropagator part H)
    (Uhat₀ : H) (prev : StdPararealState part.P_t H) (p : Fin part.P_t) :
    (stdParStep part G F Uhat₀ prev).corr p.succ =
      (stdParStep part G F Uhat₀ prev).Ubar p.succ -
        G.eval p ((stdParStep part G F Uhat₀ prev).Utilde p.castSucc) (part.rightEnd p) := by
  rw [stdParStep_Ubar_succ]
  unfold stdParStep
  rw [prefixRec_eval_succ _ _ (fun (s : StdPararealState part.P_t H) ↦ s.corr p.succ) p
      (fun _ _ s hne ↦ by dsimp only [stdParSubdomainStep]; rw [Function.update_of_ne hne]),
    stdPar_prefix_castSucc]
  dsimp only [stdParSubdomainStep]; simp only [Fin.eta, Function.update_self]

end PararealAlgorithms

section SpaceTimePolynomials

variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Element of the space-time polynomial space
$W_{p,n}^{q_t, q_s} = \{ w(t) = \sum_{j=0}^{q_t} t^j v_j : v_j \in V_s \}$ over a spatial finite
element subspace $V_s \le V$. -/
structure SlabPoly (q_t : ℕ) (Vs : Submodule ℝ V) where
  /-- Spatial finite element coefficients $v_0, \dots, v_{q_t} \in V_s$. -/
  coeff : Fin (q_t + 1) → Vs

/-- Evaluation $w(t) = \sum_{j=0}^{q_t} t^j v_j \in V$ of a space-time polynomial. -/
def SlabPoly.eval {q_t : ℕ} {Vs : Submodule ℝ V} (w : SlabPoly q_t Vs) (t : ℝ) : V :=
  ∑ j : Fin (q_t + 1), (t ^ (j : ℕ)) • (w.coeff j : V)

/-- Unfolding lemma for `SlabPoly.eval`. -/
@[simp]
lemma SlabPoly.eval_apply {q_t : ℕ} {Vs : Submodule ℝ V} (w : SlabPoly q_t Vs) (t : ℝ) :
    w.eval t = ∑ j : Fin (q_t + 1), (t ^ (j : ℕ)) • (w.coeff j : V) := by
  unfold SlabPoly.eval
  rfl

/-- Time derivative $\dot{w}(t) = \sum_{j=1}^{q_t} j t^{j-1} v_j \in V$ of a space-time
polynomial. -/
def SlabPoly.derivV {q_t : ℕ} {Vs : Submodule ℝ V} (w : SlabPoly q_t Vs) (t : ℝ) : V :=
  ∑ j : Fin (q_t + 1), (((j : ℕ) : ℝ) * t ^ ((j : ℕ) - 1)) • (w.coeff j : V)

/-- For degree $q_t = 0$, the time derivative $\dot{w}(t)$ vanishes identically. -/
@[simp]
lemma SlabPoly.derivV_zero {Vs : Submodule ℝ V} (w : SlabPoly 0 Vs) (t : ℝ) :
    w.derivV t = 0 := by
  unfold SlabPoly.derivV
  rw [Fin.sum_univ_one]
  simp only [Fin.val_zero, CharP.cast_eq_zero, zero_mul, zero_smul]

/-- For degree $q_t = 0$, `SlabPoly.eval` is constant in time. -/
lemma SlabPoly.eval_zero_deg {Vs : Submodule ℝ V} (w : SlabPoly 0 Vs) (t : ℝ) :
    w.eval t = (w.coeff 0 : V) := by
  simp [SlabPoly.eval_apply]

/-- For every `SlabPoly`, `t ↦ w.eval t` is continuous on `ℝ`. -/
lemma SlabPoly.continuous_eval {q_t : ℕ} {Vs : Submodule ℝ V} (w : SlabPoly q_t Vs) :
    Continuous w.eval := by
  unfold SlabPoly.eval
  induction (Finset.univ : Finset (Fin (q_t + 1))) using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((continuous_pow (a : ℕ)).smul continuous_const).add ih

end SpaceTimePolynomials

section PiecewiseTrajectories

/-- One-sided limit trajectory data on a subgrid `grid : SubgridPartition a₀ b₀`: piecewise
space-time values $U_n(t)$ on $(t_n, t_{n+1})$, one-sided limits $U_n^+$ at $t_n$ and $U_{n+1}^-$
at $t_{n+1}$, and an incoming left value $U_0^-$ at $t_0 = a_0$. -/
structure PiecewiseTrajectory (a₀ b₀ : ℝ) (grid : SubgridPartition a₀ b₀) (V : Type v) where
  /-- Local space-time function $U_n(t)$ on slab $n$. -/
  slab : Fin grid.N → ℝ → V
  /-- Time derivative $\dot{U}_n(t)$ on slab $n$. -/
  slabDot : Fin grid.N → ℝ → V
  /-- Right limit $U_n^+$ at the left endpoint $t_n$ of slab $n$. -/
  rightLim : Fin grid.N → V
  /-- Left limit $U_{n+1}^-$ at the right endpoint $t_{n+1}$ of slab $n$. -/
  leftLim : Fin grid.N → V
  /-- Incoming left value $U_0^-$ at $t_0 = a_0$ (e.g. previous subdomain value or initial data). -/
  initLeft : V

/-- Incoming left limit at node $n \in \mathrm{Fin}\,grid.N$: equals `initLeft` for $n = 0$ and
`leftLim ⟨n - 1, ...⟩` for $n > 0$. -/
def PiecewiseTrajectory.nodeLeft {V : Type v} {a₀ b₀ : ℝ} {grid : SubgridPartition a₀ b₀}
    (tr : PiecewiseTrajectory a₀ b₀ grid V) (n : Fin grid.N) : V :=
  match n with
  | ⟨0, _⟩ => tr.initLeft
  | ⟨k + 1, hk⟩ => tr.leftLim ⟨k, Nat.lt_of_succ_lt hk⟩

/-- At the first slab $n = 0$, `nodeLeft` equals `initLeft`. -/
@[simp]
lemma PiecewiseTrajectory.nodeLeft_zero {V : Type v} {a₀ b₀ : ℝ} {grid : SubgridPartition a₀ b₀}
    (tr : PiecewiseTrajectory a₀ b₀ grid V) (hk : 0 < grid.N) :
    tr.nodeLeft ⟨0, hk⟩ = tr.initLeft := by
  unfold PiecewiseTrajectory.nodeLeft
  rfl

/-- At slab $n = k + 1$, `nodeLeft` equals `leftLim k`. -/
@[simp]
lemma PiecewiseTrajectory.nodeLeft_succ {V : Type v} {a₀ b₀ : ℝ} {grid : SubgridPartition a₀ b₀}
    (tr : PiecewiseTrajectory a₀ b₀ grid V) (k : ℕ) (hk : k + 1 < grid.N) :
    tr.nodeLeft ⟨k + 1, hk⟩ = tr.leftLim ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  unfold PiecewiseTrajectory.nodeLeft
  rfl

/-- Jump $[U]_n = U_n^+ - U_n^-$ at the left endpoint $t_n$ of slab $n$. -/
def PiecewiseTrajectory.jump {V : Type v} [Sub V] {a₀ b₀ : ℝ} {grid : SubgridPartition a₀ b₀}
    (tr : PiecewiseTrajectory a₀ b₀ grid V) (n : Fin grid.N) : V :=
  tr.rightLim n - tr.nodeLeft n

/-- Unfolding lemma for `PiecewiseTrajectory.jump`. -/
@[simp]
lemma PiecewiseTrajectory.jump_apply {V : Type v} [Sub V] {a₀ b₀ : ℝ}
    {grid : SubgridPartition a₀ b₀} (tr : PiecewiseTrajectory a₀ b₀ grid V) (n : Fin grid.N) :
    tr.jump n = tr.rightLim n - tr.nodeLeft n := by
  unfold PiecewiseTrajectory.jump
  rfl

/-- Terminal value $U_N^-$ at $t_N = b_0$ (via `grid.hN : 0 < grid.N`). -/
def PiecewiseTrajectory.finalVal {V : Type v} {a₀ b₀ : ℝ} {grid : SubgridPartition a₀ b₀}
    (tr : PiecewiseTrajectory a₀ b₀ grid V) : V :=
  tr.leftLim ⟨grid.N - 1, Nat.sub_lt grid.hN Nat.one_pos⟩

/-- Unfolding lemma for `PiecewiseTrajectory.finalVal`. -/
lemma PiecewiseTrajectory.finalVal_def {V : Type v} {a₀ b₀ : ℝ} {grid : SubgridPartition a₀ b₀}
    (tr : PiecewiseTrajectory a₀ b₀ grid V) :
    tr.finalVal = tr.leftLim ⟨grid.N - 1, Nat.sub_lt grid.hN Nat.one_pos⟩ := by
  unfold PiecewiseTrajectory.finalVal
  rfl

end PiecewiseTrajectories

end

end Papers.arxiv_2111_00606
