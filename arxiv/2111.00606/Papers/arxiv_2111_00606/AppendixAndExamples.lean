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

public import Papers.arxiv_2111_00606.SpaceTimeError
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.PDE.Spectrum.Interval
public import TauCeti.Analysis.PDE.Spectrum.Sequence
public import TauCeti.Analysis.Sobolev.W1p.Extension
public import Mathlib.Analysis.Normed.Operator.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Appendices B–C, Source Discrepancy Witnesses, and Non-Vacuous Sobolev PDE Instantiations

This module formalizes the remaining appendices, erratum counterexamples, and concrete PDE
instantiations of `arXiv:2111.00606`:
1. Appendix B: exact
   equivalence `vpar_equiv_stdPar` between the variational Parareal algorithm (`vparIter`,
   Algorithm 1) and the standard Parareal algorithm (`stdParIter`, Algorithm 3), plus exact
   identification `stdParIter_succ_Utilde_eq_pararealIter` with
   `PaperLib.NumericalAnalysis.TimeIntegration.Parareal.pararealIter` and finite-horizon
   exact convergence `vparIter_eq_seqTraj_of_horizon` in $k_t \ge P_t$ iterations.
2. Source erratum counterexamples:
   - `exists_vparIterLiteral_ne_stdParIter`: concrete two-subdomain counterexample showing that the
     literal typeset jump index $+ C^{p,\{k_t-1\}}$ in Algorithm 1 (`Parareal_PDE.tex`, line 411)
     disagrees with standard Parareal (`stdParIter`) at $k_t = 2$, whereas the corrected index
     $+ C^{p-1,\{k_t-1\}}$ (`vparIter`) agrees identically.
   - `not_isCoercive_neg_laplacian_interval`: concrete demonstration on $H_0^1((0, 1))$ that the
     negative Dirichlet form $-(\nabla u, \nabla v)$ written in Eq.
     `\eqref{eq:temporal_errors_test_equation}` (line 1147) is not coercive, whereas
     $+(\nabla u, \nabla v)$ is coercive and matches the heat equation
     $(\dot{u}, v)_H + a(u, v) = l(v)$ (`\eqref{eq:pde}`).
3. Appendix C (`\label{sec:appendix_coarse_error}`, `\eqref{eq:coarse_err}`): coarse-scale QoI
   error representation `coarse_error_rep`.
4. Non-vacuous Sobolev-space PDE and domain decomposition witnesses:
   - `exists_nonvacuous_sobolev_parabolic_setup`: concrete instantiation of `ParabolicSystem` on
     $H = L^2((0, 1))$ and $V = H_0^1((0, 1))$ with nonzero initial state $u_0 \ne 0$, nonzero QoI
     terminal functional $\psi \ne 0$, a two-subdomain temporal partition $0 < 1 < 2 = T$, and
     exact analytical primal and backward adjoint solutions along the fundamental Dirichlet sine
     mode satisfying all hypotheses of `parareal_error_decomp` jointly.
   - `exists_nonvacuous_spatialDDSetup`: concrete two-subdomain `SpatialDDSetup` on
     $V = H_0^1((0, 1))$ with distinct nontrivial subspaces $V_0, V_1 \le V_s \le V$ instantiating
     `dd_error_decomp`.

## Source correspondence

- `\label{sec:appendix_Parareal}`, `\label{alg:parareal_standard}`
  (`Parareal_PDE.tex`, lines 1707–1756):
  `vpar_equiv_stdPar_zero`, `vpar_equiv_stdPar`, `stdParIter_succ_Utilde_eq_pararealIter`,
  `vparIter_eq_seqTraj_of_horizon`.
- `\label{alg:parareal_variational}` (line 411): `exists_vparIterLiteral_ne_stdParIter`.
- `\eqref{eq:temporal_errors_test_equation}` (line 1147): `not_isCoercive_neg_laplacian_interval`.
- `\label{sec:appendix_coarse_error}`, `\eqref{eq:coarse_err}` (lines 1760–1773):
  `coarse_error_rep`.
- Sections 3–5:
  `exists_nonvacuous_sobolev_parabolic_setup`, `exists_nonvacuous_spatialDDSetup`.
-/

namespace Papers.arxiv_2111_00606

open scoped InnerProductSpace
open MeasureTheory

public section

universe u

section AppendixBPararealEquivalence

variable {T : ℝ} {H : Type u} [AddCommGroup H]

/-- At iteration $k_t = 0$, the variational Parareal state (`vparIter`) and standard Parareal state
(`stdParIter`) coincide at every synchronization node $T_p$. -/
theorem vpar_equiv_stdPar_zero (part : TemporalPartition T) (G F : SubdomainPropagator part H)
    (Uhat₀ : H) (p : Fin (part.P_t + 1)) :
    (stdParIter part G F Uhat₀ 0).Utilde p =
      (vparIter part G F Uhat₀ 0).Uhat p (part.Tnode p) ∧
    (stdParIter part G F Uhat₀ 0).Ubar p =
      (vparIter part G F Uhat₀ 0).U p (part.Tnode p) ∧
    (stdParIter part G F Uhat₀ 0).corr p =
      (vparIter part G F Uhat₀ 0).corr p := by
  simp [stdParIter_zero, vparIter_zero]

/-- **Appendix B Equivalence Theorem** (`\label{sec:appendix_Parareal}`, lines 1747–1754): for
every iteration $k_t \ge 1$ (written $k + 1$) and every subdomain index $p \in \mathrm{Fin}\,P_t$
(corresponding to mathematical subdomain $p + 1 \in \{1, \dots, P_t\}$ with right endpoint
$T_{p+1} = \mathrm{rightEnd}\,p$), the standard Parareal (`PAR`, Algorithm 3) and variational
Parareal (`VPAR`, Algorithm 1 with corrected index $+ C^{p-1,\{k_t-1\}}$) satisfy
$\widetilde{U}_p^{(k_t)} = \widehat{U}^{p,\{k_t\}}(T_p) + C^{p,\{k_t-1\}}$,
$\overline{U}_p^{(k_t)} = U^{p,\{k_t\}}(T_p)$, and $C_p^{k_t} = C^{p,\{k_t\}}$. -/
theorem vpar_equiv_stdPar (part : TemporalPartition T) (G F : SubdomainPropagator part H)
    (Uhat₀ : H) (k : ℕ) (p : Fin part.P_t) :
    (stdParIter part G F Uhat₀ (k + 1)).Utilde p.succ =
      (vparIter part G F Uhat₀ (k + 1)).Uhat p.succ (part.rightEnd p) +
        (vparIter part G F Uhat₀ k).corr p.succ ∧
    (stdParIter part G F Uhat₀ (k + 1)).Ubar p.succ =
      (vparIter part G F Uhat₀ (k + 1)).U p.succ (part.rightEnd p) ∧
    (stdParIter part G F Uhat₀ (k + 1)).corr p.succ =
      (vparIter part G F Uhat₀ (k + 1)).corr p.succ := by
  have hzero_ut : ∀ m : ℕ,
      (stdParIter part G F Uhat₀ (m + 1)).Utilde 0 =
        (vparIter part G F Uhat₀ (m + 1)).Uhat 0 (part.Tnode 0) +
          (vparIter part G F Uhat₀ m).corr 0 := by
    intro m
    have hcorr0 : (vparIter part G F Uhat₀ m).corr 0 = 0 := by
      cases m with
      | zero => simp [vparIter_zero]
      | succ m' => simp [vparIter_succ]
    simp [stdParIter_succ, vparIter_succ, hcorr0]
  induction k generalizing p with
  | zero =>
      have hcast : ∀ q : Fin part.P_t,
          (stdParIter part G F Uhat₀ 1).Utilde q.castSucc =
            (vparIter part G F Uhat₀ 1).Uhat q.castSucc (part.leftEnd q) +
              (vparIter part G F Uhat₀ 0).corr q.castSucc := by
        intro q
        obtain ⟨m, hm⟩ := q
        induction m with
        | zero =>
            have h0c : (⟨0, hm⟩ : Fin part.P_t).castSucc = 0 := rfl
            rw [h0c, TemporalPartition.leftEnd_apply, h0c]
            exact hzero_ut 0
        | succ m' ihm =>
            have hm' : m' < part.P_t := Nat.lt_of_succ_lt hm
            let q' : Fin part.P_t := ⟨m', hm'⟩
            have hq's : q'.succ = (⟨m' + 1, hm⟩ : Fin part.P_t).castSucc := rfl
            have hprev_c : (vparIter part G F Uhat₀ 0).corr q'.succ = 0 := by
              simp [vparIter_zero]
            have hprev_s : (stdParIter part G F Uhat₀ 0).corr q'.succ = 0 := by
              simp [stdParIter_zero]
            rw [TemporalPartition.leftEnd_apply, ← hq's, stdParIter_succ, stdParStep_Utilde_succ,
              ← stdParIter_succ, hprev_s, add_zero, vparIter_succ, vparStep_Uhat_succ,
              ← vparIter_succ, ← ihm hm', hprev_c, add_zero, TemporalPartition.rightEnd_apply]
      have hprev_s : (stdParIter part G F Uhat₀ 0).corr p.succ = 0 := by
        simp [stdParIter_zero]
      have hprev_c : (vparIter part G F Uhat₀ 0).corr p.succ = 0 := by
        simp [vparIter_zero]
      have huhat_l : (vparIter part G F Uhat₀ 1).Uhat p.succ (part.leftEnd p) =
          (stdParIter part G F Uhat₀ 1).Utilde p.castSucc := by
        rw [vparIter_succ, vparStep_Uhat_leftEnd_eq, ← vparIter_succ, hcast p]
      refine ⟨?_, ?_, ?_⟩
      · rw [stdParIter_succ, stdParStep_Utilde_succ, ← stdParIter_succ, hprev_s, add_zero,
          vparIter_succ, vparStep_Uhat_succ, ← vparIter_succ, ← hcast p, hprev_c, add_zero]
      · rw [stdParIter_succ, stdParStep_Ubar_succ, ← stdParIter_succ, vparIter_succ,
          vparStep_U_succ, ← vparIter_succ, huhat_l]
      · rw [stdParIter_succ, stdParStep_corr_succ, ← stdParIter_succ, vparIter_succ,
          vparStep_corr_succ, ← vparIter_succ, huhat_l]
        have hubar : (stdParIter part G F Uhat₀ 1).Ubar p.succ =
            (vparIter part G F Uhat₀ 1).U p.succ (part.rightEnd p) := by
          rw [stdParIter_succ, stdParStep_Ubar_succ, ← stdParIter_succ, vparIter_succ,
            vparStep_U_succ, ← vparIter_succ, huhat_l]
        rw [hubar]
  | succ k ih =>
      have hcast : ∀ q : Fin part.P_t,
          (stdParIter part G F Uhat₀ (k + 2)).Utilde q.castSucc =
            (vparIter part G F Uhat₀ (k + 2)).Uhat q.castSucc (part.leftEnd q) +
              (vparIter part G F Uhat₀ (k + 1)).corr q.castSucc := by
        intro q
        obtain ⟨m, hm⟩ := q
        induction m with
        | zero =>
            have h0c : (⟨0, hm⟩ : Fin part.P_t).castSucc = 0 := rfl
            rw [h0c, TemporalPartition.leftEnd_apply, h0c]
            exact hzero_ut (k + 1)
        | succ m' ihm =>
            have hm' : m' < part.P_t := Nat.lt_of_succ_lt hm
            let q' : Fin part.P_t := ⟨m', hm'⟩
            have hq's : q'.succ = (⟨m' + 1, hm⟩ : Fin part.P_t).castSucc := rfl
            obtain ⟨_, _, ih_corr⟩ := ih q'
            rw [TemporalPartition.leftEnd_apply, ← hq's, stdParIter_succ, stdParStep_Utilde_succ,
              ← stdParIter_succ, vparIter_succ, vparStep_Uhat_succ, ← vparIter_succ, ← ihm hm',
              ih_corr, TemporalPartition.rightEnd_apply]
      obtain ⟨_, _, ih_corr⟩ := ih p
      have huhat_l : (vparIter part G F Uhat₀ (k + 2)).Uhat p.succ (part.leftEnd p) =
          (stdParIter part G F Uhat₀ (k + 2)).Utilde p.castSucc := by
        rw [vparIter_succ, vparStep_Uhat_leftEnd_eq, ← vparIter_succ, hcast p]
      refine ⟨?_, ?_, ?_⟩
      · rw [stdParIter_succ, stdParStep_Utilde_succ, ← stdParIter_succ, vparIter_succ,
          vparStep_Uhat_succ, ← vparIter_succ, ← hcast p, ih_corr]
      · rw [stdParIter_succ, stdParStep_Ubar_succ, ← stdParIter_succ, vparIter_succ,
          vparStep_U_succ, ← vparIter_succ, huhat_l]
      · rw [stdParIter_succ, stdParStep_corr_succ, ← stdParIter_succ, vparIter_succ,
          vparStep_corr_succ, ← vparIter_succ, huhat_l]
        have hubar : (stdParIter part G F Uhat₀ (k + 2)).Ubar p.succ =
            (vparIter part G F Uhat₀ (k + 2)).U p.succ (part.rightEnd p) := by
          rw [stdParIter_succ, stdParStep_Ubar_succ, ← stdParIter_succ, vparIter_succ,
            vparStep_U_succ, ← vparIter_succ, huhat_l]
        rw [hubar]

/-- Nodal slice coarse propagator $G_n : H \to H$ extracted from `G : SubdomainPropagator part H`
for $n < P_t$ (totalized by `id` for $n \ge P_t$). -/
def SubdomainPropagator.sliceMap {part : TemporalPartition T}
    (G : SubdomainPropagator part H) (n : ℕ) (x : H) : H :=
  if hn : n < part.P_t then G.eval ⟨n, hn⟩ x (part.rightEnd ⟨n, hn⟩) else x

/-- Identification of the standard Parareal nodal predictor $\widetilde{U}_n^{(k_t+1)}$ with the
shifted `PaperLib.NumericalAnalysis.TimeIntegration.Parareal.pararealIter` sequence starting
from the coarse rollout `seqTraj G.sliceMap Uhat₀`. -/
theorem stdParIter_succ_Utilde_eq_pararealIter (part : TemporalPartition T)
    (G F : SubdomainPropagator part H) (Uhat₀ : H) (k n : ℕ) (hn : n ≤ part.P_t) :
    (stdParIter part G F Uhat₀ (k + 1)).Utilde ⟨n, Nat.lt_succ_of_le hn⟩ =
      pararealIter G.sliceMap F.sliceMap Uhat₀ (seqTraj G.sliceMap Uhat₀) k n := by
  induction k generalizing n with
  | zero =>
      rw [pararealIter_zero]
      induction n with
      | zero =>
          rw [seqTraj_zero]
          simp [stdParIter_succ]
      | succ m ihm =>
          have hm : m < part.P_t := Nat.lt_of_succ_le hn
          let q : Fin part.P_t := ⟨m, hm⟩
          have hq_succ : q.succ = ⟨m + 1, Nat.lt_succ_of_le hn⟩ := rfl
          have hq_cast : q.castSucc = ⟨m, Nat.lt_succ_of_le hm.le⟩ := rfl
          have hcorr0 : (stdParIter part G F Uhat₀ 0).corr q.succ = 0 := by
            simp [stdParIter_zero]
          rw [← hq_succ, stdParIter_succ, stdParStep_Utilde_succ, ← stdParIter_succ, hcorr0,
            add_zero, hq_cast, ihm hm.le, seqTraj_succ]
          simp [SubdomainPropagator.sliceMap, hm, q]
  | succ k ih =>
      induction n with
      | zero =>
          rw [pararealIter_succ, pararealStep_zero]
          simp [stdParIter_succ]
      | succ m ihm =>
          have hm : m < part.P_t := Nat.lt_of_succ_le hn
          let q : Fin part.P_t := ⟨m, hm⟩
          have hq_succ : q.succ = ⟨m + 1, Nat.lt_succ_of_le hn⟩ := rfl
          have hq_cast : q.castSucc = ⟨m, Nat.lt_succ_of_le hm.le⟩ := rfl
          rw [← hq_succ, stdParIter_succ, stdParStep_Utilde_succ, ← stdParIter_succ, hq_cast,
            ihm hm.le, pararealIter_succ, pararealStep_succ, stdParIter_succ,
            stdParStep_corr_succ, stdParStep_Ubar_succ, ← stdParIter_succ, hq_cast, ih m hm.le]
          simp [SubdomainPropagator.sliceMap, hm, q]

/-- Finite-horizon exact convergence of variational Parareal (`vparIter`): after $k_t \ge P_t$
iterations, the fine solution $U^{p,\{k_t\}}(T_p)$ equals the exact sequential fine rollout
`seqTraj F.sliceMap Uhat₀ p` at every synchronization node $p \in \{1, \dots, P_t\}$. -/
theorem vparIter_eq_seqTraj_of_horizon (part : TemporalPartition T)
    (G F : SubdomainPropagator part H) (Uhat₀ : H) {k_t : ℕ} (hk : part.P_t ≤ k_t)
    (m : ℕ) (hm : m < part.P_t) :
    (vparIter part G F Uhat₀ k_t).U (⟨m, hm⟩ : Fin part.P_t).succ
      (part.rightEnd ⟨m, hm⟩) =
      seqTraj F.sliceMap Uhat₀ (m + 1) := by
  have hkpos : 1 ≤ k_t := part.hP.trans_le hk
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hkpos
  have hmk : m ≤ k := Nat.le_of_lt_succ (hm.trans_le hk)
  let q : Fin part.P_t := ⟨m, hm⟩
  have hq_cast : q.castSucc = ⟨m, Nat.lt_succ_of_le hm.le⟩ := rfl
  rw [← (vpar_equiv_stdPar part G F Uhat₀ k q).2.1, stdParIter_succ, stdParStep_Ubar_succ,
    ← stdParIter_succ, hq_cast, stdParIter_succ_Utilde_eq_pararealIter part G F Uhat₀ k m hm.le,
    pararealIter_seqTraj_eq_seqTraj_of_le G.sliceMap F.sliceMap Uhat₀ hmk, seqTraj_succ]
  simp [SubdomainPropagator.sliceMap, hm, q]

end AppendixBPararealEquivalence

section Erratum1Counterexample

private def twoSubPartition : TemporalPartition 2 where
  P_t := 2
  hP := Nat.zero_lt_two
  Tnode i := (i : ℝ)
  hZero := by simp
  hEnd := by norm_num
  hMono i j hij := Nat.cast_lt.mpr hij

private def counterexampleCoarseProp : SubdomainPropagator twoSubPartition ℝ where
  eval _ α _ := α
  hInit _ _ := rfl

private def counterexampleFineProp : SubdomainPropagator twoSubPartition ℝ where
  eval p α t := α + (t - twoSubPartition.leftEnd p)
  hInit p α := by simp

private def litSeq (n : ℕ) : PararealState twoSubPartition.P_t ℝ :=
  vparIterLiteral twoSubPartition counterexampleCoarseProp counterexampleFineProp 0 n

private lemma litSeq_succ (n : ℕ) :
    litSeq (n + 1) =
      vparStepLiteral twoSubPartition counterexampleCoarseProp counterexampleFineProp 0
        (litSeq n) :=
  vparIterLiteral_succ _ _ _ _ n

private def stdSeq (n : ℕ) : StdPararealState twoSubPartition.P_t ℝ :=
  stdParIter twoSubPartition counterexampleCoarseProp counterexampleFineProp 0 n

private lemma stdSeq_succ (n : ℕ) :
    stdSeq (n + 1) =
      stdParStep twoSubPartition counterexampleCoarseProp counterexampleFineProp 0 (stdSeq n) :=
  stdParIter_succ _ _ _ _ n

/-- **Erratum 1 Counterexample** (`\label{alg:parareal_variational}`, `Parareal_PDE.tex` line 411):
when Algorithm 1 is executed literally with $+ C^{p,\{k_t-1\}}$ (`vparIterLiteral`) instead of
$+ C^{p-1,\{k_t-1\}}$ (`vparIter`), the $k_t = 2$ iterate on $P_t = 2$ subdomains fails to match
standard Parareal (`stdParIter`), whereas `vparIter` matches identically. -/
theorem exists_vparIterLiteral_ne_stdParIter :
    ∃ (part : TemporalPartition 2) (G F : SubdomainPropagator part ℝ),
      (vparIterLiteral part G F 0 2).U 2 (part.Tnode 2) ≠
        (stdParIter part G F 0 2).Ubar 2 ∧
      (vparIter part G F 0 2).U 2 (part.Tnode 2) =
        (stdParIter part G F 0 2).Ubar 2 := by
  let q0 : Fin twoSubPartition.P_t := ⟨0, Nat.zero_lt_two⟩
  let q1 : Fin twoSubPartition.P_t := ⟨1, Nat.one_lt_two⟩
  have hq0s : q0.succ = 1 := rfl
  have hq1s : q1.succ = 2 := rfl
  have hq0c : q0.castSucc = 0 := rfl
  have hq1c : q1.castSucc = 1 := rfl
  refine ⟨twoSubPartition, counterexampleCoarseProp, counterexampleFineProp, ?_, ?_⟩
  · have hlit1_c0 : (litSeq 1).corr q0.succ = 1 := by
      rw [litSeq_succ 0, vparStepLiteral_corr_succ twoSubPartition _ _ 0 (litSeq 0) q0,
        vparStepLiteral_U_succ, vparStepLiteral_Uhat_succ, hq0c, vparStepLiteral_Uhat_zero]
      simp [counterexampleCoarseProp, counterexampleFineProp, twoSubPartition, q0]
    have hlit1_c1 : (litSeq 1).corr q1.succ = 1 := by
      rw [litSeq_succ 0, vparStepLiteral_corr_succ twoSubPartition _ _ 0 (litSeq 0) q1,
        vparStepLiteral_U_succ, vparStepLiteral_Uhat_succ, hq1c, ← hq0s, vparStepLiteral_Uhat_succ,
        hq0c, vparStepLiteral_Uhat_zero]
      simp [counterexampleCoarseProp, counterexampleFineProp, twoSubPartition, q0, q1]
      norm_num
    have hlit2 : (litSeq 2).U 2 (twoSubPartition.Tnode 2) = 3 := by
      rw [litSeq_succ 1, ← hq1s, vparStepLiteral_U_succ, vparStepLiteral_Uhat_succ, hq1c, ← hq0s,
        vparStepLiteral_Uhat_succ, hq0c, vparStepLiteral_Uhat_zero, hlit1_c0, hlit1_c1]
      simp [counterexampleCoarseProp, counterexampleFineProp, twoSubPartition, q0, q1]
      norm_num
    have hstd1_c0 : (stdSeq 1).corr q0.succ = 1 := by
      rw [stdSeq_succ 0, stdParStep_corr_succ, stdParStep_Ubar_succ, hq0c,
        stdParStep_Utilde_zero]
      simp [counterexampleCoarseProp, counterexampleFineProp, twoSubPartition, q0]
    have hstd2 : (stdSeq 2).Ubar 2 = 2 := by
      rw [stdSeq_succ 1, ← hq1s, stdParStep_Ubar_succ, hq1c, ← hq0s, stdParStep_Utilde_succ,
        hq0c, stdParStep_Utilde_zero, hstd1_c0]
      simp [counterexampleCoarseProp, counterexampleFineProp, twoSubPartition, q0, q1]
    change (litSeq 2).U 2 (twoSubPartition.Tnode 2) ≠ (stdSeq 2).Ubar 2
    rw [hlit2, hstd2]
    norm_num
  · have h := (vpar_equiv_stdPar twoSubPartition counterexampleCoarseProp
        counterexampleFineProp 0 1 q1).2.1
    simpa only [hq1s, TemporalPartition.rightEnd_apply] using h.symm

end Erratum1Counterexample

section AppendixCCoarseError

variable {H : Type u} {V : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

private lemma sum_split_last_appendix {P_t : ℕ} (hP : 0 < P_t) (f : Fin P_t → ℝ) :
    (∑ p : Fin P_t, f p) =
      (∑ j : Fin (P_t - 1), f (ifaceLeft j)) + f ⟨P_t - 1, Nat.sub_lt hP Nat.one_pos⟩ := by
  have heq : P_t - 1 + 1 = P_t := Nat.sub_add_cancel hP
  rw [Fintype.sum_equiv (finCongr heq.symm) f (fun i ↦ f (i.cast heq)) (fun _ ↦ rfl),
    Fin.sum_univ_castSucc]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  ext
  simp [ifaceLeft_val]

private lemma sum_split_first_appendix {P_t : ℕ} (hP : 0 < P_t) (f : Fin P_t → ℝ) :
    (∑ p : Fin P_t, f p) = f ⟨0, hP⟩ + ∑ j : Fin (P_t - 1), f (ifaceRight j) := by
  have heq : P_t - 1 + 1 = P_t := Nat.sub_add_cancel hP
  rw [Fintype.sum_equiv (finCongr heq.symm) f (fun i ↦ f (i.cast heq)) (fun _ ↦ rfl),
    Fin.sum_univ_succ]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  ext
  simp [ifaceRight_val]

/-- **Appendix C Coarse-Scale Error Representation**
(`\label{sec:appendix_coarse_error}`, `\eqref{eq:coarse_err}`, lines 1765–1772):
for every iteration $k_t \ge 1$, the terminal coarse-scale QoI error satisfies
$(\psi_T, \widehat{e}^{P_t,\{k_t\}}(T)) =
\sum_{p=1}^{P_t} \widehat{\mathcal{R}}^p(\widehat{U}^{p,\{k_t\}}, \widehat{\phi}) -
\sum_{p=1}^{P_t-1} (\widehat{\phi}(T_p), C^{p,\{k_t-1\}}) +
(\widehat{\phi}(0), \widehat{e}^{1,\{k_t\}}(0))$. -/
theorem coarse_error_rep (sys : ParabolicSystem H V)
    (part : TemporalPartition sys.T) (G F : SubdomainPropagator part H)
    (Uhat₀ : H) {k_t : ℕ} (hk : 1 ≤ k_t) (u : ℝ → H)
    (φhat : ℝ → V) (φhatDot : ℝ → H) (hφhat : IsCoarseAdjoint sys φhat φhatDot)
    (Rcoarse : Fin part.P_t → (ℝ → V) → ℝ)
    (hCoarse : ∀ p : Fin part.P_t,
      HasSubdomainErrorRep sys (part.leftEnd p) (part.rightEnd p)
        u ((vparIter part G F Uhat₀ k_t).Uhat p.succ) (Rcoarse p) φhat) :
    let st := vparIter part G F Uhat₀ k_t
    let stPrev := vparIter part G F Uhat₀ (k_t - 1)
    ⟪sys.ψ, u sys.T - st.Uhat ⟨part.P_t, Nat.lt_succ_self part.P_t⟩ sys.T⟫_ℝ =
      (∑ p : Fin part.P_t, Rcoarse p φhat) -
        (∑ j : Fin (part.P_t - 1),
          ⟪sys.ι (φhat (part.rightEnd (ifaceLeft j))), stPrev.corr (ifaceLeft j).succ⟫_ℝ) +
        ⟪sys.ι (φhat 0), u 0 - st.Uhat ⟨1, Nat.succ_lt_succ part.hP⟩ 0⟫_ℝ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  set st := vparIter part G F Uhat₀ (k + 1)
  set stPrev := vparIter part G F Uhat₀ k
  have hres : ∀ p : Fin part.P_t, Rcoarse p φhat =
      ⟪sys.ι (φhat (part.rightEnd p)),
        u (part.rightEnd p) - st.Uhat p.succ (part.rightEnd p)⟫_ℝ -
      ⟪sys.ι (φhat (part.leftEnd p)),
        u (part.leftEnd p) - st.Uhat p.succ (part.leftEnd p)⟫_ℝ := by
    intro p
    have hacc := hCoarse p
    rw [hasSubdomainErrorRep_iff] at hacc
    linarith
  have hsum_res : (∑ p : Fin part.P_t, Rcoarse p φhat) =
      (∑ p : Fin part.P_t,
        ⟪sys.ι (φhat (part.rightEnd p)),
          u (part.rightEnd p) - st.Uhat p.succ (part.rightEnd p)⟫_ℝ) -
      ∑ p : Fin part.P_t,
        ⟪sys.ι (φhat (part.leftEnd p)),
          u (part.leftEnd p) - st.Uhat p.succ (part.leftEnd p)⟫_ℝ := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ hres p
  have hsplitR := sum_split_last_appendix part.hP (fun p : Fin part.P_t ↦
    ⟪sys.ι (φhat (part.rightEnd p)),
      u (part.rightEnd p) - st.Uhat p.succ (part.rightEnd p)⟫_ℝ)
  have hsplitL := sum_split_first_appendix part.hP (fun p : Fin part.P_t ↦
    ⟪sys.ι (φhat (part.leftEnd p)),
      u (part.leftEnd p) - st.Uhat p.succ (part.leftEnd p)⟫_ℝ)
  have hlast_eq :
      ⟪sys.ι (φhat (part.rightEnd ⟨part.P_t - 1, Nat.sub_lt part.hP Nat.one_pos⟩)),
        u (part.rightEnd ⟨part.P_t - 1, Nat.sub_lt part.hP Nat.one_pos⟩) -
          st.Uhat (⟨part.P_t - 1, Nat.sub_lt part.hP Nat.one_pos⟩ : Fin part.P_t).succ
            (part.rightEnd ⟨part.P_t - 1, Nat.sub_lt part.hP Nat.one_pos⟩)⟫_ℝ =
      ⟪sys.ψ, u sys.T - st.Uhat ⟨part.P_t, Nat.lt_succ_self part.P_t⟩ sys.T⟫_ℝ := by
    have hpsi := (isCoarseAdjoint_iff sys φhat φhatDot).mp hφhat |>.2
    have hidx : (⟨part.P_t - 1, Nat.sub_lt part.hP Nat.one_pos⟩ : Fin part.P_t).succ =
        ⟨part.P_t, Nat.lt_succ_self part.P_t⟩ := by
      ext; simp [Nat.sub_add_cancel part.hP]
    rw [part.rightEnd_last, hidx, hpsi]
  have hzero_eq :
      ⟪sys.ι (φhat (part.leftEnd ⟨0, part.hP⟩)),
        u (part.leftEnd ⟨0, part.hP⟩) -
          st.Uhat (⟨0, part.hP⟩ : Fin part.P_t).succ (part.leftEnd ⟨0, part.hP⟩)⟫_ℝ =
      ⟪sys.ι (φhat 0), u 0 - st.Uhat ⟨1, Nat.succ_lt_succ part.hP⟩ 0⟫_ℝ := by
    have hp0s : (⟨0, part.hP⟩ : Fin part.P_t).succ = ⟨1, Nat.succ_lt_succ part.hP⟩ := rfl
    rw [part.leftEnd_zero, hp0s]
  have hiface_pt : ∀ j : Fin (part.P_t - 1),
      ⟪sys.ι (φhat (part.rightEnd (ifaceLeft j))),
          u (part.rightEnd (ifaceLeft j)) -
            st.Uhat (ifaceLeft j).succ (part.rightEnd (ifaceLeft j))⟫_ℝ -
        ⟪sys.ι (φhat (part.leftEnd (ifaceRight j))),
          u (part.leftEnd (ifaceRight j)) -
            st.Uhat (ifaceRight j).succ (part.leftEnd (ifaceRight j))⟫_ℝ =
      ⟪sys.ι (φhat (part.rightEnd (ifaceLeft j))), stPrev.corr (ifaceLeft j).succ⟫_ℝ := by
    intro j
    let t := part.rightEnd (ifaceLeft j)
    have hjump : st.Uhat (ifaceRight j).succ t =
        st.Uhat (ifaceLeft j).succ t + stPrev.corr (ifaceLeft j).succ := by
      have hleft : t = part.leftEnd (ifaceRight j) := part.rightEnd_ifaceLeft j
      rw [hleft, show st = vparIter part G F Uhat₀ (k + 1) from rfl, vparIter_succ,
        vparStep_Uhat_leftEnd_eq, ← vparIter_succ, ← ifaceLeft_succ_eq_ifaceRight_castSucc, ← hleft]
    rw [← part.rightEnd_ifaceLeft j]
    change ⟪sys.ι (φhat t), u t - st.Uhat (ifaceLeft j).succ t⟫_ℝ -
        ⟪sys.ι (φhat t), u t - st.Uhat (ifaceRight j).succ t⟫_ℝ =
      ⟪sys.ι (φhat t), stPrev.corr (ifaceLeft j).succ⟫_ℝ
    rw [hjump, ← inner_sub_right]
    congr 1
    abel
  rw [hsplitR, hsplitL, hlast_eq, hzero_eq] at hsum_res
  rw [← Finset.sum_congr rfl fun j _ ↦ hiface_pt j, Finset.sum_sub_distrib]
  linarith

end AppendixCCoarseError

section SobolevPDEExamples

open TopologicalSpace TauCeti TauCeti.PDE

/-- The open unit interval $(0, 1) \subset \mathbb{R}^1$. -/
noncomputable def unitIntervalDomain : Opens (EuclideanSpace ℝ (Fin 1)) :=
  intervalDomain 0 1

private lemma unitIntervalDomain_eq : unitIntervalDomain = intervalDomain 0 1 := rfl

/-- Ambient Hilbert space $H = L^2((0, 1))$ on the open unit interval. -/
noncomputable def UnitIntervalH : Type :=
  Lp ℝ 2 (volume.restrict (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin 1))))

/-- Coercive energy space $V = H_0^1((0, 1))$ on the open unit interval. -/
noncomputable def UnitIntervalV : Type :=
  W1p0 volume unitIntervalDomain 2

noncomputable instance instNormedAddCommGroupUnitIntervalH :
    NormedAddCommGroup UnitIntervalH :=
  inferInstanceAs (NormedAddCommGroup
    (Lp ℝ 2 (volume.restrict (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin 1))))))

noncomputable instance instInnerProductSpaceUnitIntervalH :
    InnerProductSpace ℝ UnitIntervalH :=
  inferInstanceAs (InnerProductSpace ℝ
    (Lp ℝ 2 (volume.restrict (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin 1))))))

instance instCompleteSpaceUnitIntervalH : CompleteSpace UnitIntervalH :=
  inferInstanceAs (CompleteSpace
    (Lp ℝ 2 (volume.restrict (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin 1))))))

noncomputable instance instNormedAddCommGroupUnitIntervalV :
    NormedAddCommGroup UnitIntervalV :=
  inferInstanceAs (NormedAddCommGroup (W1p0 volume unitIntervalDomain 2))

noncomputable instance instInnerProductSpaceUnitIntervalV :
    InnerProductSpace ℝ UnitIntervalV :=
  inferInstanceAs (InnerProductSpace ℝ (W1p0 volume unitIntervalDomain 2))

instance instCompleteSpaceUnitIntervalV : CompleteSpace UnitIntervalV :=
  inferInstanceAs (CompleteSpace (W1p0 volume unitIntervalDomain 2))

private noncomputable def unitIntervalEmbed : UnitIntervalV →L[ℝ] UnitIntervalH :=
  W1p0.valueL (mu := volume) (Omega := unitIntervalDomain) (p := 2)

/-- The Dirichlet bilinear form $(\nabla u, \nabla v)_{L^2((0,1))}$ on $H_0^1((0, 1))$. -/
noncomputable def unitIntervalDirichletForm
    (hcoeff : MemLp (fun x ↦ energyIntegrand
      ((fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) x)
      ((0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x)
      ((0 : EuclideanSpace ℝ (Fin 1) → ℝ) x)) ⊤
      (volume.restrict (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin 1))))) :
    UnitIntervalV →L[ℝ] UnitIntervalV →L[ℝ] ℝ :=
  energyFormH1L0 hcoeff

private lemma isCoercive_unitIntervalDirichletForm
    (hcoeff : MemLp (fun x ↦ energyIntegrand
      ((fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) x)
      ((0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x)
      ((0 : EuclideanSpace ℝ (Fin 1) → ℝ) x)) ⊤
      (volume.restrict (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin 1)))))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) :
    IsCoercive (unitIntervalDirichletForm hcoeff) :=
  hcoercive

private lemma unitIntervalDomain_isBounded :
    Bornology.IsBounded (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin 1))) := by
  rw [unitIntervalDomain_eq]
  exact isBounded_intervalDomain

private lemma unitIntervalDomain_nonempty :
    (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin 1))).Nonempty := by
  rw [unitIntervalDomain_eq]
  exact nonempty_intervalDomain_iff.mpr zero_lt_one

private lemma unitInterval_eigFn_valueL_ne_zero
    {basis : HilbertBasis ℕ ℝ (Lp ℝ 2
      (volume.restrict (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin 1)))))}
    {eigFn : ℕ → W1p0 volume unitIntervalDomain 2}
    (hval : ∀ n, W1p.value (eigFn n : W1p volume unitIntervalDomain 2) = basis n) (n : ℕ) :
    (W1p0.valueL (mu := volume) (Omega := unitIntervalDomain) (p := 2)) (eigFn n) ≠ 0 := by
  intro h0
  have hnorm : ‖(W1p0.valueL (mu := volume) (Omega := unitIntervalDomain) (p := 2))
      (eigFn n)‖ = 1 := by
    rw [W1p0.valueL_apply, hval n]
    exact basis.orthonormal.1 n
  rw [h0, norm_zero] at hnorm
  norm_num at hnorm

/-- **Erratum 2 / Model-Problem Sign Check** (`\eqref{eq:temporal_errors_test_equation}`,
`Parareal_PDE.tex` line 1147): on $H_0^1((0, 1))$, the negative Dirichlet form
$-(\nabla u, \nabla v)$ is strictly negative on nonzero eigenmodes and hence fails `IsCoercive`,
whereas $+(\nabla u, \nabla v)$ is coercive positive definite and yields the heat equation
$(\dot{u}, v)_H + a(u, v) = l(v)$ (`\eqref{eq:pde}`). -/
theorem not_isCoercive_neg_laplacian_interval :
    ∃ (hcoeff : MemLp (fun x ↦ energyIntegrand
        ((fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) x)
        ((0 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) x)
        ((0 : EuclideanSpace ℝ (Fin 1) → ℝ) x)) ⊤
        (volume.restrict (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin 1))))),
      IsCoercive (unitIntervalDirichletForm hcoeff) ∧
      ¬ IsCoercive (E := UnitIntervalV) (-unitIntervalDirichletForm hcoeff) := by
  refine (exists_isCoercive_laplacian_of_isBounded (n := 0) unitIntervalDomain_isBounded).elim
    fun hcoeff hcoercive ↦ ?_
  refine ⟨hcoeff, isCoercive_unitIntervalDirichletForm hcoeff hcoercive, fun hneg ↦ ?_⟩
  obtain ⟨C, hC, hlower⟩ := hneg
  obtain ⟨w0, hw_ne⟩ :=
    W1p0.exists_value_ne_zero (mu := volume) (p := 2) unitIntervalDomain_nonempty
  let w : UnitIntervalV := w0
  have hw0 : w ≠ 0 := fun h0 ↦ hw_ne (by
    rw [← W1p0.valueL_apply (mu := volume) (Omega := unitIntervalDomain) (p := 2) w0]
    change unitIntervalEmbed w = 0
    rw [h0, map_zero])
  have hnorm_pos : 0 < ‖w‖ := by simp [hw0]
  have hpos_form : 0 < unitIntervalDirichletForm hcoeff w w := by
    obtain ⟨α, hα, hcoer⟩ := isCoercive_unitIntervalDirichletForm hcoeff hcoercive
    have hαw : 0 < α * ‖w‖ * ‖w‖ := by positivity
    linarith [hcoer w]
  have hneg_le : C * ‖w‖ * ‖w‖ ≤ -unitIntervalDirichletForm hcoeff w w := by
    have hw := hlower w
    rw [neg_apply] at hw
    exact hw
  have hCw : 0 < C * ‖w‖ * ‖w‖ := by positivity
  linarith

private lemma exists_unitInterval_dirichlet_data :
    ∃ (a : UnitIntervalV →L[ℝ] UnitIntervalV →L[ℝ] ℝ) (w₀ : UnitIntervalV) (lam₀ : ℝ),
      IsCoercive a ∧
      (∀ u v : UnitIntervalV, a u v = a v u) ∧
      unitIntervalEmbed w₀ ≠ 0 ∧
      ∀ v : UnitIntervalV,
        a w₀ v = lam₀ * ⟪unitIntervalEmbed w₀, unitIntervalEmbed v⟫_ℝ := by
  refine (exists_isCoercive_laplacian_of_isBounded (n := 0) unitIntervalDomain_isBounded).elim
    fun hcoeff hcoercive ↦ ?_
  refine (exists_hilbertBasis_nat_isDirichletEigenvalue_laplacian_monotone
      unitIntervalDomain_isBounded unitIntervalDomain_nonempty).elim
    fun basis h ↦ h.elim fun κ h ↦ h.elim fun eigFn h ↦ ?_
  refine ⟨unitIntervalDirichletForm hcoeff, eigFn 0, κ 0,
    isCoercive_unitIntervalDirichletForm hcoeff hcoercive, ?_,
    unitInterval_eigFn_valueL_ne_zero h.2.2.2.2.1 0, ?_⟩
  · exact energyFormH1L0_comm hcoeff fun u' v' ↦
      energyFormH1_comm_of_isSymm_ae
        (Filter.Eventually.of_forall fun _ ↦ Matrix.isSymm_one) _ _
  · intro v
    let v' : W1p0 volume unitIntervalDomain 2 := v
    have hv1 : W1p.value (eigFn 0 : W1p volume unitIntervalDomain 2) =
        W1p0.valueL (mu := volume) (Omega := unitIntervalDomain) (p := 2) (eigFn 0) :=
      (W1p0.valueL_apply (eigFn 0)).symm
    have hv2 : W1p.value (v' : W1p volume unitIntervalDomain 2) =
        W1p0.valueL (mu := volume) (Omega := unitIntervalDomain) (p := 2) v' :=
      (W1p0.valueL_apply v').symm
    refine (energyFormH1L0_apply hcoeff (eigFn 0) v').trans ?_
    refine (h.2.2.2.2.2.1 0 v').trans ?_
    exact congrArg (fun x : ℝ ↦ κ 0 * x)
      (congrArg₂ (@inner ℝ (Lp ℝ 2
        (volume.restrict (unitIntervalDomain : Set (EuclideanSpace ℝ (Fin 1))))) _) hv1 hv2)

private lemma exists_unitInterval_two_modes :
    ∃ (a : UnitIntervalV →L[ℝ] UnitIntervalV →L[ℝ] ℝ) (w₀ w₁ : UnitIntervalV),
      IsCoercive a ∧
      unitIntervalEmbed w₀ ≠ 0 ∧
      unitIntervalEmbed w₁ ≠ 0 ∧
      ⟪unitIntervalEmbed w₀, unitIntervalEmbed w₁⟫_ℝ = 0 := by
  refine (exists_isCoercive_laplacian_of_isBounded (n := 0) unitIntervalDomain_isBounded).elim
    fun hcoeff hcoercive ↦ ?_
  refine (exists_hilbertBasis_nat_isDirichletEigenvalue_laplacian_monotone
      unitIntervalDomain_isBounded unitIntervalDomain_nonempty).elim
    fun basis h ↦ h.elim fun _ h ↦ h.elim fun eigFn h ↦ ?_
  refine ⟨unitIntervalDirichletForm hcoeff, eigFn 0, eigFn 1,
    isCoercive_unitIntervalDirichletForm hcoeff hcoercive,
    unitInterval_eigFn_valueL_ne_zero h.2.2.2.2.1 0,
    unitInterval_eigFn_valueL_ne_zero h.2.2.2.2.1 1, ?_⟩
  change ⟪(W1p0.valueL (mu := volume) (Omega := unitIntervalDomain) (p := 2)) (eigFn 0),
        (W1p0.valueL (mu := volume) (Omega := unitIntervalDomain) (p := 2)) (eigFn 1)⟫_ℝ = 0
  rw [W1p0.valueL_apply, W1p0.valueL_apply, h.2.2.2.2.1 0, h.2.2.2.2.1 1]
  exact basis.orthonormal.2 zero_ne_one

attribute [local irreducible] UnitIntervalH UnitIntervalV

private noncomputable def unitIntervalProp
    (part : TemporalPartition 2) (lam₀ : ℝ) :
    SubdomainPropagator part UnitIntervalH where
  eval p α t := Real.exp (-lam₀ * (t - part.leftEnd p)) • α
  hInit p α := by simp

private noncomputable def unitIntervalSystem
    (a : UnitIntervalV →L[ℝ] UnitIntervalV →L[ℝ] ℝ)
    (ha : IsCoercive a) (w₀ : UnitIntervalV) :
    ParabolicSystem UnitIntervalH UnitIntervalV where
  ι := unitIntervalEmbed
  a := a
  ha := ha
  l := 0
  u₀ := unitIntervalEmbed w₀
  ψ := unitIntervalEmbed w₀
  T := 2
  hT := zero_lt_two

private lemma unitIntervalSystem_ι (a : UnitIntervalV →L[ℝ] UnitIntervalV →L[ℝ] ℝ)
    (ha : IsCoercive a) (w₀ : UnitIntervalV) :
    (unitIntervalSystem a ha w₀).ι = unitIntervalEmbed := rfl

private lemma unitIntervalSystem_a (a : UnitIntervalV →L[ℝ] UnitIntervalV →L[ℝ] ℝ)
    (ha : IsCoercive a) (w₀ : UnitIntervalV) :
    (unitIntervalSystem a ha w₀).a = a := rfl

private lemma unitIntervalSystem_l (a : UnitIntervalV →L[ℝ] UnitIntervalV →L[ℝ] ℝ)
    (ha : IsCoercive a) (w₀ : UnitIntervalV) :
    (unitIntervalSystem a ha w₀).l = 0 := rfl

private lemma unitIntervalSystem_u₀ (a : UnitIntervalV →L[ℝ] UnitIntervalV →L[ℝ] ℝ)
    (ha : IsCoercive a) (w₀ : UnitIntervalV) :
    (unitIntervalSystem a ha w₀).u₀ = unitIntervalEmbed w₀ := rfl

private lemma unitIntervalSystem_ψ (a : UnitIntervalV →L[ℝ] UnitIntervalV →L[ℝ] ℝ)
    (ha : IsCoercive a) (w₀ : UnitIntervalV) :
    (unitIntervalSystem a ha w₀).ψ = unitIntervalEmbed w₀ := rfl

private lemma unitIntervalSystem_T (a : UnitIntervalV →L[ℝ] UnitIntervalV →L[ℝ] ℝ)
    (ha : IsCoercive a) (w₀ : UnitIntervalV) :
    (unitIntervalSystem a ha w₀).T = 2 := rfl

private lemma unitInterval_exact_traj (a : UnitIntervalV →L[ℝ] UnitIntervalV →L[ℝ] ℝ)
    (ha : IsCoercive a) (w₀ : UnitIntervalV) (lam₀ : ℝ) (p : Fin twoSubPartition.P_t)
    (t : ℝ) :
    (vparIter twoSubPartition (unitIntervalProp twoSubPartition lam₀)
        (unitIntervalProp twoSubPartition lam₀)
        (unitIntervalSystem a ha w₀).u₀ 1).U p.succ t =
      (unitIntervalSystem a ha w₀).ι (Real.exp (-lam₀ * t) • w₀) ∧
    (vparIter twoSubPartition (unitIntervalProp twoSubPartition lam₀)
        (unitIntervalProp twoSubPartition lam₀)
        (unitIntervalSystem a ha w₀).u₀ 1).Uhat p.succ t =
      (unitIntervalSystem a ha w₀).ι (Real.exp (-lam₀ * t) • w₀) := by
  let part := twoSubPartition
  let F := unitIntervalProp part lam₀
  let sys := unitIntervalSystem a ha w₀
  have hsys_u₀ : sys.u₀ = sys.ι w₀ := by
    rw [show sys.u₀ = unitIntervalEmbed w₀ from unitIntervalSystem_u₀ a ha w₀,
      show sys.ι = unitIntervalEmbed from unitIntervalSystem_ι a ha w₀]
  have hF_eval : ∀ q α s, F.eval q α s = Real.exp (-lam₀ * (s - part.leftEnd q)) • α :=
    fun _ _ _ ↦ rfl
  have h0 : ∀ s, (vparIter part F F sys.u₀ 1).U (⟨0, Nat.zero_lt_two⟩ : Fin part.P_t).succ s =
      sys.ι (Real.exp (-lam₀ * s) • w₀) ∧
    (vparIter part F F sys.u₀ 1).Uhat (⟨0, Nat.zero_lt_two⟩ : Fin part.P_t).succ s =
      sys.ι (Real.exp (-lam₀ * s) • w₀) := by
    intro s
    have hp0c : (⟨0, Nat.zero_lt_two⟩ : Fin part.P_t).castSucc = 0 := rfl
    have hcorr0 : (vparIter part F F sys.u₀ 0).corr 0 = 0 := by simp [vparIter_zero]
    have hl0 : part.leftEnd ⟨0, Nat.zero_lt_two⟩ = 0 := part.leftEnd_zero
    have huhat0_step : ∀ r,
        (vparStep part F F sys.u₀ (vparIter part F F sys.u₀ 0)).Uhat
          (⟨0, Nat.zero_lt_two⟩ : Fin part.P_t).succ r =
        sys.ι (Real.exp (-lam₀ * r) • w₀) := by
      intro r
      rw [vparStep_Uhat_succ, hp0c, vparStep_Uhat_zero, hcorr0, add_zero, hF_eval, hsys_u₀, hl0,
        ← map_smul]
      ring_nf
    refine ⟨?_, ?_⟩
    · rw [vparIter_succ, vparStep_U_succ, huhat0_step, hF_eval, hl0, ← map_smul, ← mul_smul,
        ← Real.exp_add]
      ring_nf
    · rw [vparIter_succ]
      exact huhat0_step s
  have h1 : ∀ s, (vparIter part F F sys.u₀ 1).U (⟨1, Nat.one_lt_two⟩ : Fin part.P_t).succ s =
      sys.ι (Real.exp (-lam₀ * s) • w₀) ∧
    (vparIter part F F sys.u₀ 1).Uhat (⟨1, Nat.one_lt_two⟩ : Fin part.P_t).succ s =
      sys.ι (Real.exp (-lam₀ * s) • w₀) := by
    intro s
    have hp1c : (⟨1, Nat.one_lt_two⟩ : Fin part.P_t).castSucc =
        (⟨0, Nat.zero_lt_two⟩ : Fin part.P_t).succ := rfl
    have hcorr0 : (vparIter part F F sys.u₀ 0).corr
        (⟨1, Nat.one_lt_two⟩ : Fin part.P_t).castSucc = 0 := by
      simp [vparIter_zero]
    have hl1 : part.leftEnd ⟨1, Nat.one_lt_two⟩ = 1 := by
      rw [TemporalPartition.leftEnd_apply]
      simp [part, twoSubPartition]
    have huhat1_step : ∀ r,
        (vparStep part F F sys.u₀ (vparIter part F F sys.u₀ 0)).Uhat
          (⟨1, Nat.one_lt_two⟩ : Fin part.P_t).succ r =
        sys.ι (Real.exp (-lam₀ * r) • w₀) := by
      intro r
      rw [vparStep_Uhat_succ, hcorr0, add_zero, hp1c, ← vparIter_succ, (h0 _).2, hF_eval, hl1,
        ← map_smul, ← mul_smul, ← Real.exp_add]
      ring_nf
    refine ⟨?_, ?_⟩
    · rw [vparIter_succ, vparStep_U_succ, huhat1_step, hF_eval, hl1, ← map_smul, ← mul_smul,
        ← Real.exp_add]
      ring_nf
    · rw [vparIter_succ]
      exact huhat1_step s
  obtain ⟨m, hm⟩ := p
  have hm2 : m < 2 := hm
  interval_cases m
  · exact h0 t
  · exact h1 t

/-- **Non-Vacuous Concrete Sobolev-Space PDE Witness**: constructs a genuine infinite-dimensional
`ParabolicSystem` on $H = L^2((0, 1))$ and $V = H_0^1((0, 1))$ with coercive Dirichlet energy
form $a(u, v) = \int_0^1 \nabla u \cdot \nabla v\,dx$, nonzero initial state $u_0 \ne 0$, nonzero
QoI terminal functional $\psi \ne 0$, a two-subdomain temporal partition $0 < 1 < 2 = T$, and
exact analytical primal and backward adjoint solutions along the fundamental Dirichlet sine mode
satisfying all hypotheses of `parareal_error_decomp` jointly. -/
theorem exists_nonvacuous_sobolev_parabolic_setup :
    ∃ (sys : ParabolicSystem UnitIntervalH UnitIntervalV)
      (part : TemporalPartition sys.T)
      (G F : SubdomainPropagator part UnitIntervalH)
      (u uDot φhat φhatDot : ℝ → UnitIntervalV)
      (φ φDot : Fin part.P_t → ℝ → UnitIntervalV)
      (φAux φAuxDot : Fin (part.P_t - 1) → ℝ → UnitIntervalV)
      (Rfine Rcoarse : Fin part.P_t → (ℝ → UnitIntervalV) → ℝ),
      sys.u₀ ≠ 0 ∧
      sys.ψ ≠ 0 ∧
      part.P_t = 2 ∧
      IsWeakParabolicSolutionOn sys 0 sys.T u (fun t ↦ sys.ι (uDot t)) ∧
      IsCoarseAdjoint sys φhat (fun t ↦ sys.ι (φhatDot t)) ∧
      (∀ p : Fin part.P_t, IsFineAdjointSub sys part φhat p (φ p) (fun t ↦ sys.ι (φDot p t))) ∧
      (∀ j : Fin (part.P_t - 1),
        IsAuxAdjointSub sys part φhat (ifaceRight j)
          (φ (ifaceRight j)) (φAux j) (fun t ↦ sys.ι (φAuxDot j t))) ∧
      (∀ p : Fin part.P_t,
        HasSubdomainErrorRep sys (part.leftEnd p) (part.rightEnd p)
          (fun t ↦ sys.ι (u t)) ((vparIter part G F sys.u₀ 1).U p.succ) (Rfine p) (φ p)) ∧
      (∀ (j : Fin (part.P_t - 1)) (k : Fin part.P_t), (k : ℕ) ≤ j.val →
        HasSubdomainErrorRep sys (part.leftEnd k) (part.rightEnd k)
          (fun t ↦ sys.ι (u t)) ((vparIter part G F sys.u₀ 1).Uhat k.succ)
          (Rcoarse k) (φAux j)) := by
  obtain ⟨a, w₀, lam₀, hcoercive, hsymm, hw₀_ne, ha_eig₀⟩ := exists_unitInterval_dirichlet_data
  let sys := unitIntervalSystem a hcoercive w₀
  let part : TemporalPartition sys.T := twoSubPartition
  let u : ℝ → UnitIntervalV := fun t ↦ Real.exp (-lam₀ * t) • w₀
  let uDot : ℝ → UnitIntervalV := fun t ↦ (-lam₀ * Real.exp (-lam₀ * t)) • w₀
  let φhat : ℝ → UnitIntervalV := fun t ↦ Real.exp (-(2 - t) * lam₀) • w₀
  let φhatDot : ℝ → UnitIntervalV := fun t ↦ (lam₀ * Real.exp (-(2 - t) * lam₀)) • w₀
  let φ : Fin part.P_t → ℝ → UnitIntervalV := fun _ ↦ φhat
  let φDot : Fin part.P_t → ℝ → UnitIntervalV := fun _ ↦ φhatDot
  let φAux : Fin (part.P_t - 1) → ℝ → UnitIntervalV := fun _ _ ↦ 0
  let φAuxDot : Fin (part.P_t - 1) → ℝ → UnitIntervalV := fun _ _ ↦ 0
  let Rfine : Fin part.P_t → (ℝ → UnitIntervalV) → ℝ := fun _ _ ↦ 0
  let Rcoarse : Fin part.P_t → (ℝ → UnitIntervalV) → ℝ := fun _ _ ↦ 0
  have ha_eig : ∀ v : UnitIntervalV,
      sys.a w₀ v = lam₀ * ⟪sys.ι w₀, sys.ι v⟫_ℝ := by
    intro v
    rw [show sys.a = a from unitIntervalSystem_a a hcoercive w₀,
      show sys.ι = unitIntervalEmbed from unitIntervalSystem_ι a hcoercive w₀]
    exact ha_eig₀ v
  have ha_eig_right : ∀ v : UnitIntervalV,
      sys.a v w₀ = lam₀ * ⟪sys.ι v, sys.ι w₀⟫_ℝ := by
    intro v
    have hsymm_v : sys.a v w₀ = sys.a w₀ v := by
      rw [show sys.a = a from unitIntervalSystem_a a hcoercive w₀]
      exact hsymm v w₀
    rw [hsymm_v, ha_eig v, real_inner_comm]
  have hu_sol : IsWeakParabolicSolutionOn sys 0 2 u (fun t ↦ sys.ι (uDot t)) := by
    rw [isWeakParabolicSolutionOn_iff]
    intro t _ v
    dsimp only [u, uDot]
    rw [map_smul, map_smul, smul_apply, inner_smul_left, smul_eq_mul, ha_eig v,
      show sys.l = 0 from unitIntervalSystem_l a hcoercive w₀, zero_apply]
    simp only [conj_trivial]
    ring
  have hadj_exp : ∀ (Tref a₀ b₀ : ℝ),
      IsWeakAdjointSolutionOn sys a₀ b₀
        (fun t ↦ Real.exp (-(Tref - t) * lam₀) • w₀)
        (fun t ↦ sys.ι ((lam₀ * Real.exp (-(Tref - t) * lam₀)) • w₀)) := by
    intro Tref a₀ b₀
    rw [isWeakAdjointSolutionOn_iff]
    intro t _ v
    rw [map_smul, map_smul, inner_neg_left, inner_smul_left, smul_eq_mul, ha_eig_right v,
      real_inner_comm]
    simp only [conj_trivial]
    ring
  have hφhat : IsCoarseAdjoint sys φhat (fun t ↦ sys.ι (φhatDot t)) := by
    rw [isCoarseAdjoint_iff]
    refine ⟨hadj_exp 2 0 2, ?_⟩
    rw [show sys.ι = unitIntervalEmbed from unitIntervalSystem_ι a hcoercive w₀,
      show sys.T = 2 from unitIntervalSystem_T a hcoercive w₀,
      show sys.ψ = unitIntervalEmbed w₀ from unitIntervalSystem_ψ a hcoercive w₀]
    simp [φhat]
  have hφ : ∀ p : Fin part.P_t,
      IsFineAdjointSub sys part φhat p (φ p) (fun t ↦ sys.ι (φDot p t)) := by
    intro p
    rw [isFineAdjointSub_iff]
    exact ⟨hadj_exp 2 (part.leftEnd p) (part.rightEnd p), rfl⟩
  have hAux : ∀ j : Fin (part.P_t - 1),
      IsAuxAdjointSub sys part φhat (ifaceRight j)
        (φ (ifaceRight j)) (φAux j) (fun t ↦ sys.ι (φAuxDot j t)) := by
    intro j
    rw [isAuxAdjointSub_iff]
    refine ⟨?_, ?_⟩
    · rw [isWeakAdjointSolutionOn_iff]
      intro t _ v
      simp [φAux, φAuxDot]
    · simp [φ, φAux]
  refine ⟨sys, part,
    unitIntervalProp part lam₀, unitIntervalProp part lam₀,
    u, uDot, φhat, φhatDot, φ, φDot, φAux, φAuxDot,
    Rfine, Rcoarse, hw₀_ne, hw₀_ne, rfl, hu_sol, hφhat, hφ, hAux, ?_, ?_⟩
  · intro p
    rw [hasSubdomainErrorRep_iff]
    have h1 := (unitInterval_exact_traj a hcoercive w₀ lam₀ p (twoSubPartition.rightEnd p)).1
    have h2 := (unitInterval_exact_traj a hcoercive w₀ lam₀ p (twoSubPartition.leftEnd p)).1
    change ⟪sys.ι (φ p (twoSubPartition.rightEnd p)),
        sys.ι (u (twoSubPartition.rightEnd p)) -
          (vparIter twoSubPartition (unitIntervalProp twoSubPartition lam₀)
              (unitIntervalProp twoSubPartition lam₀) sys.u₀ 1).U
            p.succ (twoSubPartition.rightEnd p)⟫_ℝ =
      ⟪sys.ι (φ p (twoSubPartition.leftEnd p)),
          sys.ι (u (twoSubPartition.leftEnd p)) -
            (vparIter twoSubPartition (unitIntervalProp twoSubPartition lam₀)
                (unitIntervalProp twoSubPartition lam₀) sys.u₀ 1).U
              p.succ (twoSubPartition.leftEnd p)⟫_ℝ +
        Rfine p (φ p)
    rw [h1, h2]
    dsimp only [u, sys, Rfine]
    simp only [sub_self, inner_zero_right, add_zero]
  · intro j k _
    rw [hasSubdomainErrorRep_iff]
    have h1 := (unitInterval_exact_traj a hcoercive w₀ lam₀ k (twoSubPartition.rightEnd k)).2
    have h2 := (unitInterval_exact_traj a hcoercive w₀ lam₀ k (twoSubPartition.leftEnd k)).2
    change ⟪sys.ι (φAux j (twoSubPartition.rightEnd k)),
        sys.ι (u (twoSubPartition.rightEnd k)) -
          (vparIter twoSubPartition (unitIntervalProp twoSubPartition lam₀)
              (unitIntervalProp twoSubPartition lam₀) sys.u₀ 1).Uhat
            k.succ (twoSubPartition.rightEnd k)⟫_ℝ =
      ⟪sys.ι (φAux j (twoSubPartition.leftEnd k)),
          sys.ι (u (twoSubPartition.leftEnd k)) -
            (vparIter twoSubPartition (unitIntervalProp twoSubPartition lam₀)
                (unitIntervalProp twoSubPartition lam₀) sys.u₀ 1).Uhat
              k.succ (twoSubPartition.leftEnd k)⟫_ℝ +
        Rcoarse k (φAux j)
    rw [h1, h2]
    dsimp only [u, sys, Rcoarse]
    simp only [sub_self, inner_zero_right, add_zero]

/-- **Non-Vacuous Spatial Domain Decomposition Witness**: constructs a genuine two-subdomain
`SpatialDDSetup` on $V = H_0^1((0, 1))$ with distinct nontrivial subspaces
$V_0 = \mathbb{R} w_0$, $V_1 = \mathbb{R} w_1$, and $V_s = \mathrm{span}\{w_0, w_1\}$ spanned by
orthogonal Dirichlet sine eigenmodes, jointly instantiating `dd_error_decomp`. -/
theorem exists_nonvacuous_spatialDDSetup :
    ∃ (sys : ParabolicSystem UnitIntervalH UnitIntervalV) (setup : SpatialDDSetup sys)
      (w₀ : UnitIntervalV) (hPs : setup.P_s = 2),
      w₀ ≠ 0 ∧
      sys.u₀ ≠ 0 ∧
      setup.Vi ⟨0, hPs ▸ Nat.zero_lt_two⟩ ≠ ⊥ ∧
      setup.Vi ⟨1, hPs ▸ Nat.one_lt_two⟩ ≠ ⊥ ∧
      setup.Vi ⟨0, hPs ▸ Nat.zero_lt_two⟩ ≠ setup.Vi ⟨1, hPs ▸ Nat.one_lt_two⟩ ∧
      ⟪sys.ι ((isCoercive_stepBilin sys zero_lt_one).solutionOfFunctional
          (stepForcing sys 1 w₀) -
          asddIter sys zero_lt_one setup (1 / 2) (stepForcing sys 1 w₀) 0 1),
        sys.ι w₀⟫_ℝ =
        ddIterationErrStep sys zero_lt_one setup (1 / 2) w₀ 1 (stepForcing sys 1 w₀) 0 +
          ddDiscretizationErrStep sys zero_lt_one setup (1 / 2) w₀ 1 (stepForcing sys 1 w₀) 0 := by
  obtain ⟨a, w₀, w₁, hcoercive, hw₀_ne, hw₁_ne, horth⟩ := exists_unitInterval_two_modes
  let sys := unitIntervalSystem a hcoercive w₀
  let V0 : ClosedSubmodule ℝ UnitIntervalV :=
    { toSubmodule := Submodule.span ℝ ({w₀} : Set UnitIntervalV)
      isClosed' := Submodule.isClosed_of_finiteDimensional _ }
  let V1 : ClosedSubmodule ℝ UnitIntervalV :=
    { toSubmodule := Submodule.span ℝ ({w₁} : Set UnitIntervalV)
      isClosed' := Submodule.isClosed_of_finiteDimensional _ }
  have : FiniteDimensional ℝ ↥(Submodule.span ℝ ({w₀, w₁} : Set UnitIntervalV)) :=
    FiniteDimensional.span_of_finite ℝ (by simp)
  let Vs : ClosedSubmodule ℝ UnitIntervalV :=
    { toSubmodule := Submodule.span ℝ ({w₀, w₁} : Set UnitIntervalV)
      isClosed' := Submodule.isClosed_of_finiteDimensional _ }
  let setup : SpatialDDSetup sys :=
    { P_s := 2
      hP_s := Nat.zero_lt_two
      H0 := fun _ ↦ ⊤
      Vs := Vs
      Vi := ![V0, V1]
      hVi_le_Vs := fun i ↦ by
        fin_cases i
        · exact Submodule.span_mono (Set.singleton_subset_iff.mpr (by simp))
        · exact Submodule.span_mono (Set.singleton_subset_iff.mpr (by simp))
      hVi_le_H0 := fun _ _ _ ↦ trivial
      overlapInner := fun _ _ ↦ 0
      overlapA := fun _ _ ↦ 0 }
  have hw₀V : w₀ ≠ 0 := fun h0 ↦ hw₀_ne (by rw [h0, map_zero])
  have hw₁V : w₁ ≠ 0 := fun h1 ↦ hw₁_ne (by rw [h1, map_zero])
  refine ⟨sys, setup, w₀, rfl, hw₀V, hw₀_ne, ?_, ?_, ?_, ?_⟩
  · intro hbot
    have hmem : w₀ ∈ setup.Vi ⟨0, Nat.zero_lt_two⟩ :=
      Submodule.subset_span (Set.mem_singleton w₀)
    rw [hbot] at hmem
    exact hw₀V ((Submodule.mem_bot ℝ).mp hmem)
  · intro hbot
    have hmem : w₁ ∈ setup.Vi ⟨1, Nat.one_lt_two⟩ :=
      Submodule.subset_span (Set.mem_singleton w₁)
    rw [hbot] at hmem
    exact hw₁V ((Submodule.mem_bot ℝ).mp hmem)
  · intro heq
    have hmem : w₀ ∈ setup.Vi ⟨1, Nat.one_lt_two⟩ := by
      rw [← heq]
      exact Submodule.subset_span (Set.mem_singleton w₀)
    change w₀ ∈ Submodule.span ℝ ({w₁} : Set UnitIntervalV) at hmem
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    have hinner : ⟪unitIntervalEmbed w₀, unitIntervalEmbed w₁⟫_ℝ = 0 := horth
    rw [← hc, map_smul, inner_smul_left, conj_trivial] at hinner
    rcases mul_eq_zero.mp hinner with hc0 | hw10
    · exact hw₀V (by rw [← hc, hc0, zero_smul])
    · exact hw₁_ne (inner_self_eq_zero.mp hw10)
  · exact dd_error_decomp sys zero_lt_one setup (1 / 2) w₀ 1 (stepForcing sys 1 w₀) 0

end SobolevPDEExamples

end

end Papers.arxiv_2111_00606
