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

public import Papers.arxiv_2111_00606.VariationalMethods

import Mathlib.Algebra.BigOperators.Fin

/-!
# Temporal Error Analysis for the Time Parallel Algorithm (TPA)

This module formalizes Section 4 of the paper:
1. Coarse (`IsCoarseAdjoint`, `\eqref{eq:coarse_adjoint}`), fine subdomain (`IsFineAdjointSub`,
   `\eqref{eq:fine_adjoint_equation}`), and auxiliary (`IsAuxAdjointSub`,
   `\eqref{eq:auxiliary_adjoint_equation}`) backward adjoint equations.
2. Single-subdomain error accumulation `HasSubdomainErrorRep` (`\eqref{eq:fres}`,
   `\eqref{eq:cres}`) and bridge lemmas `hasSubdomainErrorRep_implicitEuler`,
   `hasSubdomainErrorRep_dg`, and `hasSubdomainErrorRep_cg` from `VariationalMethods`.
3. Lemma 2 (`parareal_error_rep_without_aux`, `\eqref{eq:par_err_rep_without_aux_errs}`), the
   auxiliary error identity (`parareal_aux_error_rep`, `\eqref{eq:aux_err}`), the four error
   components `temporalFineErr`, `temporalAuxErr`, `temporalCoarseJumpErr`,
   `temporalIterJumpErr`, Theorem 1 (`parareal_error_decomp`, `\label{thm:par_err}` /
   `\eqref{eq:err_decomp_parareal}`), and its implicit Euler specialization
   `parareal_error_decomp_implicitEuler`.
-/

namespace Papers.arxiv_2111_00606

open scoped InnerProductSpace

public section

universe u v

section PartitionHelpers

variable {T : ℝ} {H : Type u}

/-- Left subdomain index $p - 1 \in \{0, \dots, P_t - 2\}$ adjacent to interface
$j \in \mathrm{Fin}\,(P_t - 1)$. -/
def ifaceLeft {P_t : ℕ} (j : Fin (P_t - 1)) : Fin P_t :=
  ⟨j.val, Nat.lt_of_lt_pred j.isLt⟩

/-- Right subdomain index $p \in \{1, \dots, P_t - 1\}$ adjacent to interface
$j \in \mathrm{Fin}\,(P_t - 1)$. -/
def ifaceRight {P_t : ℕ} (j : Fin (P_t - 1)) : Fin P_t :=
  ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩

/-- Coarse subdomain index $k \in \{0, \dots, j\}$ appearing in the auxiliary error sum up to
interface $j \in \mathrm{Fin}\,(P_t - 1)$. -/
def auxSub {P_t : ℕ} (j : Fin (P_t - 1)) (m : Fin (j.val + 1)) : Fin P_t :=
  ⟨m.val, Nat.lt_of_lt_of_le m.isLt (Nat.succ_le_of_lt (Nat.lt_of_lt_pred j.isLt))⟩

/-- Earlier interface index $k - 1 < j$ appearing in the auxiliary coarse-jump sum for
interface $j \in \mathrm{Fin}\,(P_t - 1)$. -/
def auxIface {P_t : ℕ} (j : Fin (P_t - 1)) (m : Fin j.val) : Fin (P_t - 1) :=
  ⟨m.val, m.isLt.trans j.isLt⟩

/-- Underlying natural number value of `ifaceLeft`. -/
@[simp]
lemma ifaceLeft_val {P_t : ℕ} (j : Fin (P_t - 1)) : (ifaceLeft j : ℕ) = j.val := by
  unfold ifaceLeft; rfl

/-- Underlying natural number value of `ifaceRight`. -/
@[simp]
lemma ifaceRight_val {P_t : ℕ} (j : Fin (P_t - 1)) : (ifaceRight j : ℕ) = j.val + 1 := by
  unfold ifaceRight; rfl

/-- Underlying natural number value of `auxSub`. -/
@[simp]
lemma auxSub_val {P_t : ℕ} (j : Fin (P_t - 1)) (m : Fin (j.val + 1)) :
    (auxSub j m : ℕ) = m.val := by
  unfold auxSub; rfl

/-- Underlying natural number value of `auxIface`. -/
@[simp]
lemma auxIface_val {P_t : ℕ} (j : Fin (P_t - 1)) (m : Fin j.val) :
    (auxIface j m : ℕ) = m.val := by
  unfold auxIface; rfl

/-- Index coincidence `(ifaceLeft j).succ = (ifaceRight j).castSucc` in `Fin (P_t + 1)`. -/
lemma ifaceLeft_succ_eq_ifaceRight_castSucc {P_t : ℕ} (j : Fin (P_t - 1)) :
    (ifaceLeft j).succ = (ifaceRight j).castSucc := by
  ext; simp

/-- Synchronization node identity $T_{j+1} = \mathrm{rightEnd}(\mathrm{ifaceLeft}\,j) =
\mathrm{leftEnd}(\mathrm{ifaceRight}\,j)$. -/
lemma TemporalPartition.rightEnd_ifaceLeft (part : TemporalPartition T) (j : Fin (part.P_t - 1)) :
    part.rightEnd (ifaceLeft j) = part.leftEnd (ifaceRight j) := by
  simp only [TemporalPartition.rightEnd_apply, TemporalPartition.leftEnd_apply,
    ifaceLeft_succ_eq_ifaceRight_castSucc]

/-- Initial boundary $T_0 = 0$ as the left endpoint of subdomain `0`. -/
lemma TemporalPartition.leftEnd_zero (part : TemporalPartition T) :
    part.leftEnd ⟨0, part.hP⟩ = 0 := by
  rw [TemporalPartition.leftEnd_apply]; exact part.hZero

/-- Terminal boundary $T_{P_t} = T$ as the right endpoint of subdomain `P_t - 1`. -/
lemma TemporalPartition.rightEnd_last (part : TemporalPartition T) :
    part.rightEnd ⟨part.P_t - 1, Nat.sub_lt part.hP Nat.one_pos⟩ = T := by
  rw [TemporalPartition.rightEnd_apply]
  have hidx : (⟨part.P_t - 1, Nat.sub_lt part.hP Nat.one_pos⟩ : Fin part.P_t).succ =
      ⟨part.P_t, Nat.lt_succ_self part.P_t⟩ := by ext; simp [Nat.sub_add_cancel part.hP]
  rw [hidx]; exact part.hEnd

/-- Characterization of `globalFineEnd` in terms of the last subdomain `P_t - 1` and its right
endpoint. -/
lemma globalFineEnd_eq_last (part : TemporalPartition T) (st : PararealState part.P_t H) :
    globalFineEnd part st =
      st.U (⟨part.P_t - 1, Nat.sub_lt part.hP Nat.one_pos⟩ : Fin part.P_t).succ
        (part.rightEnd ⟨part.P_t - 1, Nat.sub_lt part.hP Nat.one_pos⟩) := by
  rw [globalFineEnd_apply, TemporalPartition.rightEnd_last]
  have hidx : (⟨part.P_t - 1, Nat.sub_lt part.hP Nat.one_pos⟩ : Fin part.P_t).succ =
      ⟨part.P_t, Nat.lt_succ_self part.P_t⟩ := by ext; simp [Nat.sub_add_cancel part.hP]
  rw [hidx, part.hEnd]

/-- Left-endpoint continuity $U^{p,\{k_t\}}(T_{p-1}) = \widehat{U}^{p,\{k_t\}}(T_{p-1})$ for
every iterate $k_t \ge 1$ of `vparIter`. -/
lemma vparIter_U_leftEnd_eq_Uhat [AddCommGroup H] (part : TemporalPartition T)
    (G F : SubdomainPropagator part H) (Uhat₀ : H) {k_t : ℕ} (hk : 1 ≤ k_t)
    (p : Fin part.P_t) :
    (vparIter part G F Uhat₀ k_t).U p.succ (part.leftEnd p) =
      (vparIter part G F Uhat₀ k_t).Uhat p.succ (part.leftEnd p) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [vparIter_succ, vparStep_U_leftEnd_eq_Uhat]

/-- Initial boundary value $\widehat{U}^{1,\{k_t\}}(0) = \widehat{U}_0$ for every iterate
$k_t \ge 1$ of `vparIter`. -/
lemma vparIter_Uhat_one_zero [AddCommGroup H] (part : TemporalPartition T)
    (G F : SubdomainPropagator part H) (Uhat₀ : H) {k_t : ℕ} (hk : 1 ≤ k_t) :
    (vparIter part G F Uhat₀ k_t).Uhat ⟨1, Nat.succ_lt_succ part.hP⟩ 0 = Uhat₀ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hp0 : (⟨0, part.hP⟩ : Fin part.P_t).succ = ⟨1, Nat.succ_lt_succ part.hP⟩ := rfl
  have hp0c : (⟨0, part.hP⟩ : Fin part.P_t).castSucc = 0 := rfl
  rw [← hp0, ← part.leftEnd_zero, vparIter_succ, vparStep_Uhat_leftEnd_eq, hp0c,
    vparStep_Uhat_zero]
  have hcorr : (vparIter part G F Uhat₀ k).corr 0 = 0 := by
    cases k with
    | zero => simp [vparIter_zero]
    | succ k' => simp [vparIter_succ]
  rw [hcorr, add_zero]

end PartitionHelpers

section AdjointAndErrorPredicates

variable {H : Type u} {V : Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Coarse-scale backward adjoint problem (`\eqref{eq:coarse_adjoint}`):
$(-\dot{\widehat{\phi}}, v)_H = -a(v, \widehat{\phi})$ for all $v \in V$ and $t \in (0, T]$, with
terminal condition $\widehat{\phi}(T) = \psi$ in $H$. -/
def IsCoarseAdjoint (sys : ParabolicSystem H V) (φhat : ℝ → V) (φhatDot : ℝ → H) : Prop :=
  IsWeakAdjointSolutionOn sys 0 sys.T φhat φhatDot ∧ sys.ι (φhat sys.T) = sys.ψ

/-- Unfolding characterization of `IsCoarseAdjoint`. -/
lemma isCoarseAdjoint_iff (sys : ParabolicSystem H V) (φhat : ℝ → V) (φhatDot : ℝ → H) :
    IsCoarseAdjoint sys φhat φhatDot ↔
      IsWeakAdjointSolutionOn sys 0 sys.T φhat φhatDot ∧ sys.ι (φhat sys.T) = sys.ψ := by
  unfold IsCoarseAdjoint; exact Iff.rfl

/-- Fine-scale backward adjoint problem on temporal subdomain $p$
(`\eqref{eq:fine_adjoint_equation}`): $(-\dot{\phi}^p, v)_H = -a(v, \phi^p)$ on
$(T_{p-1}, T_p]$, with terminal condition $\phi^p(T_p) = \widehat{\phi}(T_p)$ in $H$. -/
def IsFineAdjointSub (sys : ParabolicSystem H V) (part : TemporalPartition sys.T)
    (φhat : ℝ → V) (p : Fin part.P_t) (φp : ℝ → V) (φpDot : ℝ → H) : Prop :=
  IsWeakAdjointSolutionOn sys (part.leftEnd p) (part.rightEnd p) φp φpDot ∧
    sys.ι (φp (part.rightEnd p)) = sys.ι (φhat (part.rightEnd p))

/-- Unfolding characterization of `IsFineAdjointSub`. -/
lemma isFineAdjointSub_iff (sys : ParabolicSystem H V) (part : TemporalPartition sys.T)
    (φhat : ℝ → V) (p : Fin part.P_t) (φp : ℝ → V) (φpDot : ℝ → H) :
    IsFineAdjointSub sys part φhat p φp φpDot ↔
      IsWeakAdjointSolutionOn sys (part.leftEnd p) (part.rightEnd p) φp φpDot ∧
        sys.ι (φp (part.rightEnd p)) = sys.ι (φhat (part.rightEnd p)) := by
  unfold IsFineAdjointSub; exact Iff.rfl

/-- Auxiliary backward adjoint problem on $(0, T_{p-1}]$
(`\eqref{eq:auxiliary_adjoint_equation}`):
$(-\dot{\widehat{\phi}}_{\mathrm{aux}}^p, v)_H = -a(v, \widehat{\phi}_{\mathrm{aux}}^p)$ on
$(0, T_{p-1}]$, with terminal condition
$\widehat{\phi}_{\mathrm{aux}}^p(T_{p-1}) = \phi^p(T_{p-1}) - \widehat{\phi}(T_{p-1})$ in $H$. -/
def IsAuxAdjointSub (sys : ParabolicSystem H V) (part : TemporalPartition sys.T)
    (φhat : ℝ → V) (p : Fin part.P_t) (φp φAux : ℝ → V) (φAuxDot : ℝ → H) : Prop :=
  IsWeakAdjointSolutionOn sys 0 (part.leftEnd p) φAux φAuxDot ∧
    sys.ι (φAux (part.leftEnd p)) = sys.ι (φp (part.leftEnd p) - φhat (part.leftEnd p))

/-- Unfolding characterization of `IsAuxAdjointSub`. -/
lemma isAuxAdjointSub_iff (sys : ParabolicSystem H V) (part : TemporalPartition sys.T)
    (φhat : ℝ → V) (p : Fin part.P_t) (φp φAux : ℝ → V) (φAuxDot : ℝ → H) :
    IsAuxAdjointSub sys part φhat p φp φAux φAuxDot ↔
      IsWeakAdjointSolutionOn sys 0 (part.leftEnd p) φAux φAuxDot ∧
        sys.ι (φAux (part.leftEnd p)) =
          sys.ι (φp (part.leftEnd p) - φhat (part.leftEnd p)) := by
  unfold IsAuxAdjointSub; exact Iff.rfl

/-- Single-subdomain error accumulation relation (`\eqref{eq:fres}` and `\eqref{eq:cres}`) at
$H$-valued endpoint trajectories $u$ and $U_H$:
$(\phi(b_0), u(b_0) - U_H(b_0))_H = (\phi(a_0), u(a_0) - U_H(a_0))_H + R(\phi)$. -/
def HasSubdomainErrorRep (sys : ParabolicSystem H V) (a₀ b₀ : ℝ)
    (u UH : ℝ → H) (R : (ℝ → V) → ℝ) (φ : ℝ → V) : Prop :=
  ⟪sys.ι (φ b₀), u b₀ - UH b₀⟫_ℝ = ⟪sys.ι (φ a₀), u a₀ - UH a₀⟫_ℝ + R φ

/-- Unfolding characterization of `HasSubdomainErrorRep`. -/
lemma hasSubdomainErrorRep_iff (sys : ParabolicSystem H V) (a₀ b₀ : ℝ)
    (u UH : ℝ → H) (R : (ℝ → V) → ℝ) (φ : ℝ → V) :
    HasSubdomainErrorRep sys a₀ b₀ u UH R φ ↔
      ⟪sys.ι (φ b₀), u b₀ - UH b₀⟫_ℝ = ⟪sys.ι (φ a₀), u a₀ - UH a₀⟫_ℝ + R φ := by
  unfold HasSubdomainErrorRep; exact Iff.rfl

end AdjointAndErrorPredicates

section VariationalBridge

variable {H : Type u} {V : Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Bridge from `VariationalMethods.implicitEuler_error_rep` to `HasSubdomainErrorRep` for any
trajectory `UH : ℝ → H` (such as `st.U p.succ` or `st.Uhat p.succ`) matching the nodal `dG(0)` /
implicit Euler sequence `w` at the subdomain endpoints. -/
lemma hasSubdomainErrorRep_implicitEuler (sys : ParabolicSystem H V)
    {a₀ b₀ : ℝ} (grid : SubgridPartition a₀ b₀)
    {u uDot φ φDot : ℝ → V}
    (hu_sol : IsWeakParabolicSolutionOn sys a₀ b₀ u (fun t ↦ sys.ι (uDot t)))
    (hφ_sol : IsWeakAdjointSolutionOn sys a₀ b₀ φ (fun t ↦ sys.ι (φDot t)))
    (hu_cont : ∀ n : Fin grid.N,
      ContinuousOn (fun t ↦ sys.ι (u t)) (Set.Icc (grid.t n.castSucc) (grid.t n.succ)))
    (hφ_cont : ∀ n : Fin grid.N,
      ContinuousOn (fun t ↦ sys.ι (φ t)) (Set.Icc (grid.t n.castSucc) (grid.t n.succ)))
    (hu_deriv : ∀ n : Fin grid.N, ∀ t ∈ Set.Ioo (grid.t n.castSucc) (grid.t n.succ),
      HasDerivAt (fun s ↦ sys.ι (u s)) (sys.ι (uDot t)) t)
    (hφ_deriv : ∀ n : Fin grid.N, ∀ t ∈ Set.Ioo (grid.t n.castSucc) (grid.t n.succ),
      HasDerivAt (fun s ↦ sys.ι (φ s)) (sys.ι (φDot t)) t)
    (w : Fin (grid.N + 1) → V) {UH : ℝ → H}
    (hUH_left : UH a₀ = sys.ι (w 0))
    (hUH_right : UH b₀ = sys.ι (w ⟨grid.N, Nat.lt_succ_self grid.N⟩))
    (hIoc_sub : ∀ n : Fin grid.N, Set.Ioc (grid.t n.castSucc) (grid.t n.succ) ⊆ Set.Ioc a₀ b₀)
    (hint : ∀ n : Fin grid.N,
      IntervalIntegrable
        (fun t ↦ ⟪sys.ι (φ t), sys.ι (uDot t - 0)⟫_ℝ +
          ⟪sys.ι (φDot t), sys.ι (u t - w n.succ)⟫_ℝ)
        MeasureTheory.volume (grid.t n.castSucc) (grid.t n.succ)) :
    HasSubdomainErrorRep sys a₀ b₀ (fun t ↦ sys.ι (u t)) UH
      (implicitEulerResidualSub sys grid w) φ := by
  rw [hasSubdomainErrorRep_iff, hUH_left, hUH_right, ← map_sub, ← map_sub]
  exact implicitEuler_error_rep sys grid hu_sol hφ_sol hu_cont hφ_cont hu_deriv hφ_deriv w
    hIoc_sub hint

/-- Bridge from `VariationalMethods.singleSubdomain_error_rep_dg` to `HasSubdomainErrorRep` for
any `H`-valued trajectory matching a `dG` trajectory `tr` at the subdomain endpoints. -/
lemma hasSubdomainErrorRep_dg (sys : ParabolicSystem H V)
    {a₀ b₀ : ℝ} (grid : SubgridPartition a₀ b₀)
    {u uDot φ φDot : ℝ → V}
    (hu_sol : IsWeakParabolicSolutionOn sys a₀ b₀ u (fun t ↦ sys.ι (uDot t)))
    (hφ_sol : IsWeakAdjointSolutionOn sys a₀ b₀ φ (fun t ↦ sys.ι (φDot t)))
    (hu_cont : ∀ n : Fin grid.N,
      ContinuousOn (fun t ↦ sys.ι (u t)) (Set.Icc (grid.t n.castSucc) (grid.t n.succ)))
    (hφ_cont : ∀ n : Fin grid.N,
      ContinuousOn (fun t ↦ sys.ι (φ t)) (Set.Icc (grid.t n.castSucc) (grid.t n.succ)))
    (hu_deriv : ∀ n : Fin grid.N, ∀ t ∈ Set.Ioo (grid.t n.castSucc) (grid.t n.succ),
      HasDerivAt (fun s ↦ sys.ι (u s)) (sys.ι (uDot t)) t)
    (hφ_deriv : ∀ n : Fin grid.N, ∀ t ∈ Set.Ioo (grid.t n.castSucc) (grid.t n.succ),
      HasDerivAt (fun s ↦ sys.ι (φ s)) (sys.ι (φDot t)) t)
    (tr : PiecewiseTrajectory a₀ b₀ grid V) {UH : ℝ → H}
    (hUH_left : UH a₀ = sys.ι tr.initLeft)
    (hUH_right : UH b₀ = sys.ι tr.finalVal)
    (htr_cont : ∀ n : Fin grid.N,
      ContinuousOn (fun t ↦ sys.ι (tr.slab n t)) (Set.Icc (grid.t n.castSucc) (grid.t n.succ)))
    (htr_deriv : ∀ n : Fin grid.N, ∀ t ∈ Set.Ioo (grid.t n.castSucc) (grid.t n.succ),
      HasDerivAt (fun s ↦ sys.ι (tr.slab n s)) (sys.ι (tr.slabDot n t)) t)
    (hmatch : ∀ n : Fin grid.N, tr.slab n (grid.t n.castSucc) = tr.rightLim n ∧
      tr.slab n (grid.t n.succ) = tr.leftLim n)
    (hIoc_sub : ∀ n : Fin grid.N, Set.Ioc (grid.t n.castSucc) (grid.t n.succ) ⊆ Set.Ioc a₀ b₀)
    (hint : ∀ n : Fin grid.N,
      IntervalIntegrable
        (fun t ↦ ⟪sys.ι (φ t), sys.ι (uDot t - tr.slabDot n t)⟫_ℝ +
          ⟪sys.ι (φDot t), sys.ι (u t - tr.slab n t)⟫_ℝ)
        MeasureTheory.volume (grid.t n.castSucc) (grid.t n.succ)) :
    HasSubdomainErrorRep sys a₀ b₀ (fun t ↦ sys.ι (u t)) UH (varResidualDG sys grid tr) φ := by
  rw [hasSubdomainErrorRep_iff, hUH_left, hUH_right, ← map_sub, ← map_sub]
  exact singleSubdomain_error_rep_dg sys grid hu_sol hφ_sol hu_cont hφ_cont hu_deriv hφ_deriv tr
    htr_cont htr_deriv hmatch hIoc_sub hint

/-- Bridge from `VariationalMethods.singleSubdomain_error_rep_cg` to `HasSubdomainErrorRep` for
any `H`-valued trajectory matching a `cG` trajectory `tr` (`IsCGSolutionOn`) at the endpoints. -/
lemma hasSubdomainErrorRep_cg (sys : ParabolicSystem H V)
    {a₀ b₀ : ℝ} (grid : SubgridPartition a₀ b₀)
    {u uDot φ φDot : ℝ → V}
    (hu_sol : IsWeakParabolicSolutionOn sys a₀ b₀ u (fun t ↦ sys.ι (uDot t)))
    (hφ_sol : IsWeakAdjointSolutionOn sys a₀ b₀ φ (fun t ↦ sys.ι (φDot t)))
    (hu_cont : ∀ n : Fin grid.N,
      ContinuousOn (fun t ↦ sys.ι (u t)) (Set.Icc (grid.t n.castSucc) (grid.t n.succ)))
    (hφ_cont : ∀ n : Fin grid.N,
      ContinuousOn (fun t ↦ sys.ι (φ t)) (Set.Icc (grid.t n.castSucc) (grid.t n.succ)))
    (hu_deriv : ∀ n : Fin grid.N, ∀ t ∈ Set.Ioo (grid.t n.castSucc) (grid.t n.succ),
      HasDerivAt (fun s ↦ sys.ι (u s)) (sys.ι (uDot t)) t)
    (hφ_deriv : ∀ n : Fin grid.N, ∀ t ∈ Set.Ioo (grid.t n.castSucc) (grid.t n.succ),
      HasDerivAt (fun s ↦ sys.ι (φ s)) (sys.ι (φDot t)) t)
    (q_t : ℕ) (Vs : Submodule ℝ V) (tr : PiecewiseTrajectory a₀ b₀ grid V)
    (hcg : IsCGSolutionOn sys grid q_t Vs tr) {UH : ℝ → H}
    (hUH_left : UH a₀ = sys.ι tr.initLeft)
    (hUH_right : UH b₀ = sys.ι tr.finalVal)
    (htr_cont : ∀ n : Fin grid.N,
      ContinuousOn (fun t ↦ sys.ι (tr.slab n t)) (Set.Icc (grid.t n.castSucc) (grid.t n.succ)))
    (htr_deriv : ∀ n : Fin grid.N, ∀ t ∈ Set.Ioo (grid.t n.castSucc) (grid.t n.succ),
      HasDerivAt (fun s ↦ sys.ι (tr.slab n s)) (sys.ι (tr.slabDot n t)) t)
    (hmatch : ∀ n : Fin grid.N, tr.slab n (grid.t n.castSucc) = tr.rightLim n ∧
      tr.slab n (grid.t n.succ) = tr.leftLim n)
    (hIoc_sub : ∀ n : Fin grid.N, Set.Ioc (grid.t n.castSucc) (grid.t n.succ) ⊆ Set.Ioc a₀ b₀)
    (hint : ∀ n : Fin grid.N,
      IntervalIntegrable
        (fun t ↦ ⟪sys.ι (φ t), sys.ι (uDot t - tr.slabDot n t)⟫_ℝ +
          ⟪sys.ι (φDot t), sys.ι (u t - tr.slab n t)⟫_ℝ)
        MeasureTheory.volume (grid.t n.castSucc) (grid.t n.succ)) :
    HasSubdomainErrorRep sys a₀ b₀ (fun t ↦ sys.ι (u t)) UH (varResidualCG sys grid tr) φ := by
  rw [hasSubdomainErrorRep_iff, hUH_left, hUH_right, ← map_sub, ← map_sub]
  exact singleSubdomain_error_rep_cg sys grid hu_sol hφ_sol hu_cont hφ_cont hu_deriv hφ_deriv
    q_t Vs tr hcg htr_cont htr_deriv hmatch hIoc_sub hint

end VariationalBridge

section TemporalErrorDecomposition

variable {H : Type u} {V : Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

private lemma sum_split_last {P_t : ℕ} (hP : 0 < P_t) (f : Fin P_t → ℝ) :
    (∑ p : Fin P_t, f p) =
      (∑ j : Fin (P_t - 1), f (ifaceLeft j)) + f ⟨P_t - 1, Nat.sub_lt hP Nat.one_pos⟩ := by
  have heq : P_t - 1 + 1 = P_t := Nat.sub_add_cancel hP
  rw [Fintype.sum_equiv (finCongr heq.symm) f (fun i ↦ f (i.cast heq)) (fun _ ↦ rfl),
    Fin.sum_univ_castSucc]; rfl

private lemma sum_split_first {P_t : ℕ} (hP : 0 < P_t) (f : Fin P_t → ℝ) :
    (∑ p : Fin P_t, f p) = f ⟨0, hP⟩ + ∑ j : Fin (P_t - 1), f (ifaceRight j) := by
  have heq : P_t - 1 + 1 = P_t := Nat.sub_add_cancel hP
  rw [Fintype.sum_equiv (finCongr heq.symm) f (fun i ↦ f (i.cast heq)) (fun _ ↦ rfl),
    Fin.sum_univ_succ]; rfl

private lemma iface_split_inner (sys : ParabolicSystem H V) (φR φhat : V)
    (u uHatL uHatR uL uR : H) (hmatchR : uR = uHatR) :
    ⟪sys.ι φR, u - uR⟫_ℝ - ⟪sys.ι φhat, u - uL⟫_ℝ =
      ⟪sys.ι (φR - φhat), u - uHatL⟫_ℝ +
        ⟪sys.ι (φR - φhat), uHatL - uHatR⟫_ℝ +
        ⟪sys.ι φhat, uL - uR⟫_ℝ := by
  subst hmatchR; simp only [map_sub, inner_sub_left, inner_sub_right]; ring

/-- Fine-scale discretization error component $\mathcal{D}$
(`\eqref{eq:fine_scale_temporal_error_comps}`):
$\sum_{p=1}^{P_t} \mathcal{R}^p(U^{p,\{k_t\}}, \phi^p) + (\phi^1, \widehat{e}^{1,\{k_t\}})(0)$. -/
def temporalFineErr (sys : ParabolicSystem H V) (part : TemporalPartition sys.T)
    (st : PararealState part.P_t H) (u : ℝ → H)
    (Rfine : Fin part.P_t → (ℝ → V) → ℝ) (φ : Fin part.P_t → ℝ → V) : ℝ :=
  (∑ p : Fin part.P_t, Rfine p (φ p)) +
    ⟪sys.ι (φ ⟨0, part.hP⟩ 0), u 0 - st.Uhat ⟨1, Nat.succ_lt_succ part.hP⟩ 0⟫_ℝ

/-- Unfolding lemma for `temporalFineErr`. -/
lemma temporalFineErr_def (sys : ParabolicSystem H V) (part : TemporalPartition sys.T)
    (st : PararealState part.P_t H) (u : ℝ → H)
    (Rfine : Fin part.P_t → (ℝ → V) → ℝ) (φ : Fin part.P_t → ℝ → V) :
    temporalFineErr sys part st u Rfine φ =
      (∑ p : Fin part.P_t, Rfine p (φ p)) +
        ⟪sys.ι (φ ⟨0, part.hP⟩ 0), u 0 - st.Uhat ⟨1, Nat.succ_lt_succ part.hP⟩ 0⟫_ℝ := by
  unfold temporalFineErr; rfl

/-- Temporal auxiliary error component $\mathcal{A}$
(`\eqref{eq:fine_scale_temporal_error_comps}`) arising from discontinuities of the fine-scale
adjoints at synchronization nodes. -/
def temporalAuxErr (sys : ParabolicSystem H V) (part : TemporalPartition sys.T)
    (st : PararealState part.P_t H) (u : ℝ → H)
    (Rcoarse : Fin part.P_t → (ℝ → V) → ℝ)
    (φAux : Fin (part.P_t - 1) → ℝ → V) : ℝ :=
  ∑ j : Fin (part.P_t - 1),
    ((∑ m : Fin j.val,
        ⟪sys.ι (φAux j (part.leftEnd (ifaceRight (auxIface j m)))),
          st.Uhat (ifaceLeft (auxIface j m)).succ (part.leftEnd (ifaceRight (auxIface j m))) -
            st.Uhat (ifaceRight (auxIface j m)).succ
              (part.leftEnd (ifaceRight (auxIface j m)))⟫_ℝ) +
      (∑ m : Fin (j.val + 1), Rcoarse (auxSub j m) (φAux j)) +
      ⟪sys.ι (φAux j 0), u 0 - st.Uhat ⟨1, Nat.succ_lt_succ part.hP⟩ 0⟫_ℝ)

/-- Unfolding lemma for `temporalAuxErr`. -/
lemma temporalAuxErr_def (sys : ParabolicSystem H V) (part : TemporalPartition sys.T)
    (st : PararealState part.P_t H) (u : ℝ → H)
    (Rcoarse : Fin part.P_t → (ℝ → V) → ℝ)
    (φAux : Fin (part.P_t - 1) → ℝ → V) :
    temporalAuxErr sys part st u Rcoarse φAux =
      ∑ j : Fin (part.P_t - 1),
        ((∑ m : Fin j.val,
            ⟪sys.ι (φAux j (part.leftEnd (ifaceRight (auxIface j m)))),
              st.Uhat (ifaceLeft (auxIface j m)).succ
                  (part.leftEnd (ifaceRight (auxIface j m))) -
                st.Uhat (ifaceRight (auxIface j m)).succ
                  (part.leftEnd (ifaceRight (auxIface j m)))⟫_ℝ) +
          (∑ m : Fin (j.val + 1), Rcoarse (auxSub j m) (φAux j)) +
          ⟪sys.ι (φAux j 0), u 0 - st.Uhat ⟨1, Nat.succ_lt_succ part.hP⟩ 0⟫_ℝ) := by
  unfold temporalAuxErr; rfl

/-- Temporal coarse-jump error component $\mathcal{C}$
(`\eqref{eq:fine_scale_temporal_error_comps}`):
$\sum_{p=2}^{P_t} (\phi^p - \widehat{\phi}, \widehat{U}^{p-1,\{k_t\}} -
\widehat{U}^{p,\{k_t\}})(T_{p-1})$. -/
def temporalCoarseJumpErr (sys : ParabolicSystem H V) (part : TemporalPartition sys.T)
    (st : PararealState part.P_t H) (φhat : ℝ → V) (φ : Fin part.P_t → ℝ → V) : ℝ :=
  ∑ j : Fin (part.P_t - 1),
    ⟪sys.ι (φ (ifaceRight j) (part.leftEnd (ifaceRight j)) -
        φhat (part.leftEnd (ifaceRight j))),
      st.Uhat (ifaceLeft j).succ (part.leftEnd (ifaceRight j)) -
        st.Uhat (ifaceRight j).succ (part.leftEnd (ifaceRight j))⟫_ℝ

/-- Unfolding lemma for `temporalCoarseJumpErr`. -/
lemma temporalCoarseJumpErr_def (sys : ParabolicSystem H V) (part : TemporalPartition sys.T)
    (st : PararealState part.P_t H) (φhat : ℝ → V) (φ : Fin part.P_t → ℝ → V) :
    temporalCoarseJumpErr sys part st φhat φ =
      ∑ j : Fin (part.P_t - 1),
        ⟪sys.ι (φ (ifaceRight j) (part.leftEnd (ifaceRight j)) -
            φhat (part.leftEnd (ifaceRight j))),
          st.Uhat (ifaceLeft j).succ (part.leftEnd (ifaceRight j)) -
            st.Uhat (ifaceRight j).succ (part.leftEnd (ifaceRight j))⟫_ℝ := by
  unfold temporalCoarseJumpErr; rfl

/-- Temporal iteration-jump error component $\mathcal{K}$
(`\eqref{eq:fine_scale_temporal_error_comps}`):
$\sum_{p=2}^{P_t} (\widehat{\phi}, U^{p-1,\{k_t\}} - U^{p,\{k_t\}})(T_{p-1})$. -/
def temporalIterJumpErr (sys : ParabolicSystem H V) (part : TemporalPartition sys.T)
    (st : PararealState part.P_t H) (φhat : ℝ → V) : ℝ :=
  ∑ j : Fin (part.P_t - 1),
    ⟪sys.ι (φhat (part.leftEnd (ifaceRight j))),
      st.U (ifaceLeft j).succ (part.leftEnd (ifaceRight j)) -
        st.U (ifaceRight j).succ (part.leftEnd (ifaceRight j))⟫_ℝ

/-- Unfolding lemma for `temporalIterJumpErr`. -/
lemma temporalIterJumpErr_def (sys : ParabolicSystem H V) (part : TemporalPartition sys.T)
    (st : PararealState part.P_t H) (φhat : ℝ → V) :
    temporalIterJumpErr sys part st φhat =
      ∑ j : Fin (part.P_t - 1),
        ⟪sys.ι (φhat (part.leftEnd (ifaceRight j))),
          st.U (ifaceLeft j).succ (part.leftEnd (ifaceRight j)) -
            st.U (ifaceRight j).succ (part.leftEnd (ifaceRight j))⟫_ℝ := by
  unfold temporalIterJumpErr; rfl

/-- General `PararealState` form of Lemma 2 (`\eqref{eq:par_err_rep_without_aux_errs}`) assuming
left-endpoint continuity $U^{p}(T_{p-1}) = \widehat{U}^{p}(T_{p-1})$. -/
lemma pararealState_error_rep_without_aux (sys : ParabolicSystem H V)
    (part : TemporalPartition sys.T) (st : PararealState part.P_t H)
    (hLeft : ∀ p : Fin part.P_t, st.U p.succ (part.leftEnd p) = st.Uhat p.succ (part.leftEnd p))
    (u : ℝ → H) (φhat : ℝ → V) (φhatDot : ℝ → H) (hφhat : IsCoarseAdjoint sys φhat φhatDot)
    (φ : Fin part.P_t → ℝ → V) (φDot : Fin part.P_t → ℝ → H)
    (hφ : ∀ p : Fin part.P_t, IsFineAdjointSub sys part φhat p (φ p) (φDot p))
    (Rfine : Fin part.P_t → (ℝ → V) → ℝ)
    (hFine : ∀ p : Fin part.P_t, HasSubdomainErrorRep sys (part.leftEnd p) (part.rightEnd p)
      u (st.U p.succ) (Rfine p) (φ p)) :
    ⟪sys.ψ, u sys.T - globalFineEnd part st⟫_ℝ =
      (∑ p : Fin part.P_t, Rfine p (φ p)) +
        ⟪sys.ι (φ ⟨0, part.hP⟩ 0), u 0 - st.Uhat ⟨1, Nat.succ_lt_succ part.hP⟩ 0⟫_ℝ +
        ∑ j : Fin (part.P_t - 1),
          (⟪sys.ι (φ (ifaceRight j) (part.leftEnd (ifaceRight j)) -
              φhat (part.leftEnd (ifaceRight j))),
            u (part.leftEnd (ifaceRight j)) -
              st.Uhat (ifaceLeft j).succ (part.leftEnd (ifaceRight j))⟫_ℝ +
           ⟪sys.ι (φ (ifaceRight j) (part.leftEnd (ifaceRight j)) -
              φhat (part.leftEnd (ifaceRight j))),
            st.Uhat (ifaceLeft j).succ (part.leftEnd (ifaceRight j)) -
              st.Uhat (ifaceRight j).succ (part.leftEnd (ifaceRight j))⟫_ℝ +
           ⟪sys.ι (φhat (part.leftEnd (ifaceRight j))),
            st.U (ifaceLeft j).succ (part.leftEnd (ifaceRight j)) -
              st.U (ifaceRight j).succ (part.leftEnd (ifaceRight j))⟫_ℝ) := by
  have hres : ∀ p : Fin part.P_t, Rfine p (φ p) =
      ⟪sys.ι (φhat (part.rightEnd p)), u (part.rightEnd p) - st.U p.succ (part.rightEnd p)⟫_ℝ -
        ⟪sys.ι (φ p (part.leftEnd p)),
          u (part.leftEnd p) - st.U p.succ (part.leftEnd p)⟫_ℝ := by
    intro p
    have hacc := hFine p; rw [hasSubdomainErrorRep_iff] at hacc
    have hterm := (isFineAdjointSub_iff sys part φhat p (φ p) (φDot p)).mp (hφ p) |>.2
    rw [hterm] at hacc; linarith
  have hsum_res : (∑ p : Fin part.P_t, Rfine p (φ p)) =
      (∑ p : Fin part.P_t,
        ⟪sys.ι (φhat (part.rightEnd p)), u (part.rightEnd p) - st.U p.succ (part.rightEnd p)⟫_ℝ) -
        ∑ p : Fin part.P_t,
          ⟪sys.ι (φ p (part.leftEnd p)),
            u (part.leftEnd p) - st.U p.succ (part.leftEnd p)⟫_ℝ := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun p _ ↦ hres p
  have hsplitR := sum_split_last part.hP (fun p : Fin part.P_t ↦
    ⟪sys.ι (φhat (part.rightEnd p)), u (part.rightEnd p) - st.U p.succ (part.rightEnd p)⟫_ℝ)
  have hsplitL := sum_split_first part.hP (fun p : Fin part.P_t ↦
    ⟪sys.ι (φ p (part.leftEnd p)), u (part.leftEnd p) - st.U p.succ (part.leftEnd p)⟫_ℝ)
  have hlast_eq :
      ⟪sys.ι (φhat (part.rightEnd ⟨part.P_t - 1, Nat.sub_lt part.hP Nat.one_pos⟩)),
        u (part.rightEnd ⟨part.P_t - 1, Nat.sub_lt part.hP Nat.one_pos⟩) -
          st.U (⟨part.P_t - 1, Nat.sub_lt part.hP Nat.one_pos⟩ : Fin part.P_t).succ
            (part.rightEnd ⟨part.P_t - 1, Nat.sub_lt part.hP Nat.one_pos⟩)⟫_ℝ =
      ⟪sys.ψ, u sys.T - globalFineEnd part st⟫_ℝ := by
    have hpsi := (isCoarseAdjoint_iff sys φhat φhatDot).mp hφhat |>.2
    rw [← globalFineEnd_eq_last part st, part.rightEnd_last, hpsi]
  have hzero_eq :
      ⟪sys.ι (φ ⟨0, part.hP⟩ (part.leftEnd ⟨0, part.hP⟩)),
        u (part.leftEnd ⟨0, part.hP⟩) -
          st.U (⟨0, part.hP⟩ : Fin part.P_t).succ (part.leftEnd ⟨0, part.hP⟩)⟫_ℝ =
      ⟪sys.ι (φ ⟨0, part.hP⟩ 0), u 0 - st.Uhat ⟨1, Nat.succ_lt_succ part.hP⟩ 0⟫_ℝ := by
    have hp0s : (⟨0, part.hP⟩ : Fin part.P_t).succ = ⟨1, Nat.succ_lt_succ part.hP⟩ := rfl
    rw [hLeft ⟨0, part.hP⟩, part.leftEnd_zero, hp0s]
  have hiface_pt : ∀ j : Fin (part.P_t - 1),
      ⟪sys.ι (φ (ifaceRight j) (part.leftEnd (ifaceRight j))),
          u (part.leftEnd (ifaceRight j)) -
            st.U (ifaceRight j).succ (part.leftEnd (ifaceRight j))⟫_ℝ -
        ⟪sys.ι (φhat (part.rightEnd (ifaceLeft j))),
          u (part.rightEnd (ifaceLeft j)) -
            st.U (ifaceLeft j).succ (part.rightEnd (ifaceLeft j))⟫_ℝ =
      ⟪sys.ι (φ (ifaceRight j) (part.leftEnd (ifaceRight j)) -
          φhat (part.leftEnd (ifaceRight j))),
        u (part.leftEnd (ifaceRight j)) -
          st.Uhat (ifaceLeft j).succ (part.leftEnd (ifaceRight j))⟫_ℝ +
       ⟪sys.ι (φ (ifaceRight j) (part.leftEnd (ifaceRight j)) -
          φhat (part.leftEnd (ifaceRight j))),
        st.Uhat (ifaceLeft j).succ (part.leftEnd (ifaceRight j)) -
          st.Uhat (ifaceRight j).succ (part.leftEnd (ifaceRight j))⟫_ℝ +
       ⟪sys.ι (φhat (part.leftEnd (ifaceRight j))),
        st.U (ifaceLeft j).succ (part.leftEnd (ifaceRight j)) -
          st.U (ifaceRight j).succ (part.leftEnd (ifaceRight j))⟫_ℝ := by
    intro j; rw [part.rightEnd_ifaceLeft j]; let t := part.leftEnd (ifaceRight j)
    exact iface_split_inner sys (φ (ifaceRight j) t) (φhat t) (u t)
      (st.Uhat (ifaceLeft j).succ t) (st.Uhat (ifaceRight j).succ t)
      (st.U (ifaceLeft j).succ t) (st.U (ifaceRight j).succ t) (hLeft (ifaceRight j))
  rw [hsplitR, hsplitL, hlast_eq, hzero_eq] at hsum_res
  rw [← Finset.sum_congr rfl fun j _ ↦ hiface_pt j, Finset.sum_sub_distrib]
  linarith

/-- Lemma 2 (`\eqref{eq:par_err_rep_without_aux_errs}`): representation of the global fine-scale
QoI error $(\psi, u(T) - U^{\{k_t\}}(T))$ after $k_t \ge 1$ Parareal iterations without
introducing auxiliary adjoints. -/
theorem parareal_error_rep_without_aux (sys : ParabolicSystem H V)
    (part : TemporalPartition sys.T) (G F : SubdomainPropagator part H)
    (Uhat₀ : H) {k_t : ℕ} (hk : 1 ≤ k_t) (u : ℝ → H)
    (φhat : ℝ → V) (φhatDot : ℝ → H) (hφhat : IsCoarseAdjoint sys φhat φhatDot)
    (φ : Fin part.P_t → ℝ → V) (φDot : Fin part.P_t → ℝ → H)
    (hφ : ∀ p : Fin part.P_t, IsFineAdjointSub sys part φhat p (φ p) (φDot p))
    (Rfine : Fin part.P_t → (ℝ → V) → ℝ)
    (hFine : ∀ p : Fin part.P_t,
      HasSubdomainErrorRep sys (part.leftEnd p) (part.rightEnd p)
        u ((vparIter part G F Uhat₀ k_t).U p.succ) (Rfine p) (φ p)) :
    let st := vparIter part G F Uhat₀ k_t
    ⟪sys.ψ, u sys.T - globalFineEnd part st⟫_ℝ =
      (∑ p : Fin part.P_t, Rfine p (φ p)) +
        ⟪sys.ι (φ ⟨0, part.hP⟩ 0), u 0 - st.Uhat ⟨1, Nat.succ_lt_succ part.hP⟩ 0⟫_ℝ +
        ∑ j : Fin (part.P_t - 1),
          (⟪sys.ι (φ (ifaceRight j) (part.leftEnd (ifaceRight j)) -
              φhat (part.leftEnd (ifaceRight j))),
            u (part.leftEnd (ifaceRight j)) -
              st.Uhat (ifaceLeft j).succ (part.leftEnd (ifaceRight j))⟫_ℝ +
           ⟪sys.ι (φ (ifaceRight j) (part.leftEnd (ifaceRight j)) -
              φhat (part.leftEnd (ifaceRight j))),
            st.Uhat (ifaceLeft j).succ (part.leftEnd (ifaceRight j)) -
              st.Uhat (ifaceRight j).succ (part.leftEnd (ifaceRight j))⟫_ℝ +
           ⟪sys.ι (φhat (part.leftEnd (ifaceRight j))),
            st.U (ifaceLeft j).succ (part.leftEnd (ifaceRight j)) -
              st.U (ifaceRight j).succ (part.leftEnd (ifaceRight j))⟫_ℝ) :=
  pararealState_error_rep_without_aux sys part (vparIter part G F Uhat₀ k_t)
    (vparIter_U_leftEnd_eq_Uhat part G F Uhat₀ hk) u φhat φhatDot hφhat φ φDot hφ Rfine hFine

/-- Auxiliary error identity (`\eqref{eq:aux_err}`) expressing the unknown coarse interface error
$(\phi^p - \widehat{\phi}, u - \widehat{U}^{p-1})(T_{p-1})$ at synchronization interface
$j \in \mathrm{Fin}\,(P_t - 1)$ (representing mathematical subdomain $p = j + 2$) via the
auxiliary adjoint $\widehat{\phi}_{\mathrm{aux}}^p$ over subdomains $k = 1, \dots, p - 1$. -/
theorem parareal_aux_error_rep (sys : ParabolicSystem H V)
    (part : TemporalPartition sys.T) (st : PararealState part.P_t H) (u : ℝ → H)
    (φhat : ℝ → V) (φ : Fin part.P_t → ℝ → V) (j : Fin (part.P_t - 1))
    (φAux : ℝ → V) (φAuxDot : ℝ → H)
    (hAux : IsAuxAdjointSub sys part φhat (ifaceRight j) (φ (ifaceRight j)) φAux φAuxDot)
    (Rcoarse : Fin part.P_t → (ℝ → V) → ℝ)
    (hCoarse : ∀ k : Fin part.P_t, (k : ℕ) ≤ j.val →
      HasSubdomainErrorRep sys (part.leftEnd k) (part.rightEnd k)
        u (st.Uhat k.succ) (Rcoarse k) φAux) :
    ⟪sys.ι (φ (ifaceRight j) (part.leftEnd (ifaceRight j)) -
        φhat (part.leftEnd (ifaceRight j))),
      u (part.leftEnd (ifaceRight j)) -
        st.Uhat (ifaceLeft j).succ (part.leftEnd (ifaceRight j))⟫_ℝ =
      (∑ m : Fin j.val,
        ⟪sys.ι (φAux (part.leftEnd (ifaceRight (auxIface j m)))),
          st.Uhat (ifaceLeft (auxIface j m)).succ (part.leftEnd (ifaceRight (auxIface j m))) -
            st.Uhat (ifaceRight (auxIface j m)).succ
              (part.leftEnd (ifaceRight (auxIface j m)))⟫_ℝ) +
        (∑ m : Fin (j.val + 1), Rcoarse (auxSub j m) φAux) +
        ⟪sys.ι (φAux 0), u 0 - st.Uhat ⟨1, Nat.succ_lt_succ part.hP⟩ 0⟫_ℝ := by
  let A : Fin (j.val + 1) → ℝ := fun m ↦ ⟪sys.ι (φAux (part.rightEnd (auxSub j m))),
    u (part.rightEnd (auxSub j m)) - st.Uhat (auxSub j m).succ (part.rightEnd (auxSub j m))⟫_ℝ
  let B : Fin (j.val + 1) → ℝ := fun m ↦ ⟪sys.ι (φAux (part.leftEnd (auxSub j m))),
    u (part.leftEnd (auxSub j m)) - st.Uhat (auxSub j m).succ (part.leftEnd (auxSub j m))⟫_ℝ
  have hres : ∀ m : Fin (j.val + 1), Rcoarse (auxSub j m) φAux = A m - B m := by
    intro m
    have hmle : (auxSub j m : ℕ) ≤ j.val := by
      simp only [auxSub_val]; exact Nat.le_of_lt_succ m.isLt
    have hacc := hCoarse (auxSub j m) hmle
    rw [hasSubdomainErrorRep_iff] at hacc; dsimp only [A, B]; linarith
  have hsum : (∑ m : Fin (j.val + 1), Rcoarse (auxSub j m) φAux) =
      (∑ m : Fin (j.val + 1), A m) - ∑ m : Fin (j.val + 1), B m := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun m _ ↦ hres m
  have hsplitA := Fin.sum_univ_castSucc A
  have hsplitB := Fin.sum_univ_succ B
  have hAlast : A (Fin.last j.val) =
      ⟪sys.ι (φ (ifaceRight j) (part.leftEnd (ifaceRight j)) -
          φhat (part.leftEnd (ifaceRight j))),
        u (part.leftEnd (ifaceRight j)) -
          st.Uhat (ifaceLeft j).succ (part.leftEnd (ifaceRight j))⟫_ℝ := by
    have hsub : auxSub j (Fin.last j.val) = ifaceLeft j := by ext; simp
    have hterm := (isAuxAdjointSub_iff sys part φhat (ifaceRight j) (φ (ifaceRight j))
      φAux φAuxDot).mp hAux |>.2
    dsimp only [A]; rw [hsub, part.rightEnd_ifaceLeft j, hterm]
  have hB0 : B 0 = ⟪sys.ι (φAux 0), u 0 - st.Uhat ⟨1, Nat.succ_lt_succ part.hP⟩ 0⟫_ℝ := by
    have hsub : auxSub j 0 = ⟨0, part.hP⟩ := by ext; simp
    have hsuc : (⟨0, part.hP⟩ : Fin part.P_t).succ = ⟨1, Nat.succ_lt_succ part.hP⟩ := rfl
    dsimp only [B]; rw [hsub, part.leftEnd_zero, hsuc]
  have hmid_pt : ∀ m : Fin j.val, A m.castSucc - B m.succ =
      -⟪sys.ι (φAux (part.leftEnd (ifaceRight (auxIface j m)))),
        st.Uhat (ifaceLeft (auxIface j m)).succ (part.leftEnd (ifaceRight (auxIface j m))) -
          st.Uhat (ifaceRight (auxIface j m)).succ
            (part.leftEnd (ifaceRight (auxIface j m)))⟫_ℝ := by
    intro m
    have hsubL : auxSub j m.castSucc = ifaceLeft (auxIface j m) := by ext; simp
    have hsubR : auxSub j m.succ = ifaceRight (auxIface j m) := by ext; simp
    dsimp only [A, B]
    rw [hsubL, hsubR, part.rightEnd_ifaceLeft (auxIface j m),
      ← inner_sub_right, ← inner_neg_right]
    congr 1; abel
  have hmid : (∑ m : Fin j.val, A m.castSucc) - ∑ m : Fin j.val, B m.succ =
      -∑ m : Fin j.val, ⟪sys.ι (φAux (part.leftEnd (ifaceRight (auxIface j m)))),
        st.Uhat (ifaceLeft (auxIface j m)).succ (part.leftEnd (ifaceRight (auxIface j m))) -
          st.Uhat (ifaceRight (auxIface j m)).succ
            (part.leftEnd (ifaceRight (auxIface j m)))⟫_ℝ := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ hmid_pt m
  linarith [hsum, hsplitA, hsplitB, hAlast, hB0, hmid]

/-- General `PararealState` form of Theorem 1 (`\label{thm:par_err}` /
`\eqref{eq:err_decomp_parareal}`) assuming left-endpoint continuity
$U^p(T_{p-1}) = \widehat{U}^p(T_{p-1})$. -/
lemma pararealState_error_decomp (sys : ParabolicSystem H V)
    (part : TemporalPartition sys.T) (st : PararealState part.P_t H)
    (hLeft : ∀ p : Fin part.P_t, st.U p.succ (part.leftEnd p) = st.Uhat p.succ (part.leftEnd p))
    (u : ℝ → H) (φhat : ℝ → V) (φhatDot : ℝ → H) (hφhat : IsCoarseAdjoint sys φhat φhatDot)
    (φ : Fin part.P_t → ℝ → V) (φDot : Fin part.P_t → ℝ → H)
    (hφ : ∀ p : Fin part.P_t, IsFineAdjointSub sys part φhat p (φ p) (φDot p))
    (φAux : Fin (part.P_t - 1) → ℝ → V) (φAuxDot : Fin (part.P_t - 1) → ℝ → H)
    (hAux : ∀ j : Fin (part.P_t - 1),
      IsAuxAdjointSub sys part φhat (ifaceRight j)
        (φ (ifaceRight j)) (φAux j) (φAuxDot j))
    (Rfine Rcoarse : Fin part.P_t → (ℝ → V) → ℝ)
    (hFine : ∀ p : Fin part.P_t,
      HasSubdomainErrorRep sys (part.leftEnd p) (part.rightEnd p)
        u (st.U p.succ) (Rfine p) (φ p))
    (hCoarse : ∀ (j : Fin (part.P_t - 1)) (k : Fin part.P_t), (k : ℕ) ≤ j.val →
      HasSubdomainErrorRep sys (part.leftEnd k) (part.rightEnd k)
        u (st.Uhat k.succ) (Rcoarse k) (φAux j)) :
    ⟪sys.ψ, u sys.T - globalFineEnd part st⟫_ℝ =
      temporalFineErr sys part st u Rfine φ +
        temporalAuxErr sys part st u Rcoarse φAux +
        temporalCoarseJumpErr sys part st φhat φ +
        temporalIterJumpErr sys part st φhat := by
  have hnoaux := pararealState_error_rep_without_aux sys part st hLeft u φhat φhatDot hφhat
    φ φDot hφ Rfine hFine
  have haux_pt : ∀ j : Fin (part.P_t - 1),
      ⟪sys.ι (φ (ifaceRight j) (part.leftEnd (ifaceRight j)) -
          φhat (part.leftEnd (ifaceRight j))),
        u (part.leftEnd (ifaceRight j)) -
          st.Uhat (ifaceLeft j).succ (part.leftEnd (ifaceRight j))⟫_ℝ =
      (∑ m : Fin j.val,
        ⟪sys.ι (φAux j (part.leftEnd (ifaceRight (auxIface j m)))),
          st.Uhat (ifaceLeft (auxIface j m)).succ (part.leftEnd (ifaceRight (auxIface j m))) -
            st.Uhat (ifaceRight (auxIface j m)).succ
              (part.leftEnd (ifaceRight (auxIface j m)))⟫_ℝ) +
        (∑ m : Fin (j.val + 1), Rcoarse (auxSub j m) (φAux j)) +
        ⟪sys.ι (φAux j 0), u 0 - st.Uhat ⟨1, Nat.succ_lt_succ part.hP⟩ 0⟫_ℝ :=
    fun j ↦ parareal_aux_error_rep sys part st u φhat φ j (φAux j) (φAuxDot j)
      (hAux j) Rcoarse (hCoarse j)
  rw [hnoaux, temporalFineErr_def, temporalAuxErr_def, temporalCoarseJumpErr_def,
    temporalIterJumpErr_def]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun j _ ↦ haux_pt j]
  simp only [Finset.sum_add_distrib]; ring

/-- Theorem 1 (`\label{thm:par_err}` / `\eqref{eq:err_decomp_parareal}`): decomposition of the
global fine-scale Parareal QoI error after $k_t \ge 1$ iterations into fine discretization,
auxiliary, coarse-jump, and iteration-jump components
$(\psi, e^{\{k_t\}}(T)) = \mathcal{D} + \mathcal{A} + \mathcal{C} + \mathcal{K}$. -/
theorem parareal_error_decomp (sys : ParabolicSystem H V)
    (part : TemporalPartition sys.T) (G F : SubdomainPropagator part H)
    (Uhat₀ : H) {k_t : ℕ} (hk : 1 ≤ k_t) (u : ℝ → H)
    (φhat : ℝ → V) (φhatDot : ℝ → H) (hφhat : IsCoarseAdjoint sys φhat φhatDot)
    (φ : Fin part.P_t → ℝ → V) (φDot : Fin part.P_t → ℝ → H)
    (hφ : ∀ p : Fin part.P_t, IsFineAdjointSub sys part φhat p (φ p) (φDot p))
    (φAux : Fin (part.P_t - 1) → ℝ → V) (φAuxDot : Fin (part.P_t - 1) → ℝ → H)
    (hAux : ∀ j : Fin (part.P_t - 1),
      IsAuxAdjointSub sys part φhat (ifaceRight j)
        (φ (ifaceRight j)) (φAux j) (φAuxDot j))
    (Rfine Rcoarse : Fin part.P_t → (ℝ → V) → ℝ)
    (hFine : ∀ p : Fin part.P_t,
      HasSubdomainErrorRep sys (part.leftEnd p) (part.rightEnd p)
        u ((vparIter part G F Uhat₀ k_t).U p.succ) (Rfine p) (φ p))
    (hCoarse : ∀ (j : Fin (part.P_t - 1)) (k : Fin part.P_t), (k : ℕ) ≤ j.val →
      HasSubdomainErrorRep sys (part.leftEnd k) (part.rightEnd k)
        u ((vparIter part G F Uhat₀ k_t).Uhat k.succ) (Rcoarse k) (φAux j)) :
    let st := vparIter part G F Uhat₀ k_t
    ⟪sys.ψ, u sys.T - globalFineEnd part st⟫_ℝ =
      temporalFineErr sys part st u Rfine φ +
        temporalAuxErr sys part st u Rcoarse φAux +
        temporalCoarseJumpErr sys part st φhat φ +
        temporalIterJumpErr sys part st φhat :=
  pararealState_error_decomp sys part (vparIter part G F Uhat₀ k_t)
    (vparIter_U_leftEnd_eq_Uhat part G F Uhat₀ hk) u φhat φhatDot hφhat φ φDot hφ
    φAux φAuxDot hAux Rfine Rcoarse hFine hCoarse

end TemporalErrorDecomposition

section ImplicitEulerSpecialization

variable {H : Type u} {V : Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

private lemma isWeakParabolicSolutionOn_mono (sys : ParabolicSystem H V)
    {a₀ b₀ a₁ b₁ : ℝ} (hsub : Set.Ioc a₁ b₁ ⊆ Set.Ioc a₀ b₀)
    {u : ℝ → V} {uDot : ℝ → H} (hu : IsWeakParabolicSolutionOn sys a₀ b₀ u uDot) :
    IsWeakParabolicSolutionOn sys a₁ b₁ u uDot := by
  rw [isWeakParabolicSolutionOn_iff] at hu ⊢; exact fun t ht v ↦ hu t (hsub ht) v

private lemma isWeakAdjointSolutionOn_mono (sys : ParabolicSystem H V)
    {a₀ b₀ a₁ b₁ : ℝ} (hsub : Set.Ioc a₁ b₁ ⊆ Set.Ioc a₀ b₀)
    {φ : ℝ → V} {φDot : ℝ → H} (hφ : IsWeakAdjointSolutionOn sys a₀ b₀ φ φDot) :
    IsWeakAdjointSolutionOn sys a₁ b₁ φ φDot := by
  rw [isWeakAdjointSolutionOn_iff] at hφ ⊢; exact fun t ht v ↦ hφ t (hsub ht) v

private lemma icc_sub {a₀ b₀ a₁ b₁ : ℝ} (ha : a₀ ≤ a₁) (hb : b₁ ≤ b₀) :
    Set.Icc a₁ b₁ ⊆ Set.Icc a₀ b₀ := fun _ ht ↦ ⟨ha.trans ht.1, ht.2.trans hb⟩

private lemma ioo_sub {a₀ b₀ a₁ b₁ : ℝ} (ha : a₀ ≤ a₁) (hb : b₁ ≤ b₀) :
    Set.Ioo a₁ b₁ ⊆ Set.Ioo a₀ b₀ := fun _ ht ↦ ⟨lt_of_le_of_lt ha ht.1, lt_of_lt_of_le ht.2 hb⟩

private lemma ioc_sub {a₀ b₀ a₁ b₁ : ℝ} (ha : a₀ ≤ a₁) (hb : b₁ ≤ b₀) :
    Set.Ioc a₁ b₁ ⊆ Set.Ioc a₀ b₀ := fun _ ht ↦ ⟨lt_of_le_of_lt ha ht.1, ht.2.trans hb⟩

private lemma subgrid_left_le {a₀ b₀ : ℝ} (grid : SubgridPartition a₀ b₀) (n : Fin grid.N) :
    a₀ ≤ grid.t n.castSucc :=
  grid.hZero.symm.trans_le (grid.hMono.monotone (Fin.zero_le _))

private lemma subgrid_le_right {a₀ b₀ : ℝ} (grid : SubgridPartition a₀ b₀) (n : Fin grid.N) :
    grid.t n.succ ≤ b₀ :=
  (grid.hMono.monotone (Fin.le_last _)).trans_eq grid.hEnd

private lemma part_zero_le_leftEnd {T : ℝ} (part : TemporalPartition T) (p : Fin part.P_t) :
    0 ≤ part.leftEnd p := by
  rw [TemporalPartition.leftEnd_apply]
  exact part.hZero.symm.trans_le (part.Tnode_le_of_le (Fin.zero_le _))

private lemma part_rightEnd_le_T {T : ℝ} (part : TemporalPartition T) (p : Fin part.P_t) :
    part.rightEnd p ≤ T := by
  rw [TemporalPartition.rightEnd_apply]
  exact (part.Tnode_le_of_le (Fin.le_last _)).trans_eq part.hEnd

private lemma part_rightEnd_le_iface {T : ℝ} (part : TemporalPartition T)
    {j : Fin (part.P_t - 1)} {k : Fin part.P_t} (hkj : (k : ℕ) ≤ j.val) :
    part.rightEnd k ≤ part.leftEnd (ifaceRight j) := by
  rw [TemporalPartition.rightEnd_apply, TemporalPartition.leftEnd_apply]
  refine part.Tnode_le_of_le ?_
  change (k : ℕ) + 1 ≤ j.val + 1; exact Nat.add_le_add_right hkj 1

private lemma hasSubdomainErrorRep_implicitEuler_of_bounds (sys : ParabolicSystem H V)
    {a₀ b₀ aU bU aφ bφ : ℝ} (haU : aU ≤ a₀) (hbU : b₀ ≤ bU)
    (haφ : aφ ≤ a₀) (hbφ : b₀ ≤ bφ) (grid : SubgridPartition a₀ b₀)
    {u uDot φ φDot : ℝ → V}
    (hu_sol : IsWeakParabolicSolutionOn sys aU bU u (fun t ↦ sys.ι (uDot t)))
    (hu_cont : ContinuousOn (fun t ↦ sys.ι (u t)) (Set.Icc aU bU))
    (huDot_cont : ContinuousOn (fun t ↦ sys.ι (uDot t)) (Set.Icc aU bU))
    (hu_deriv : ∀ t ∈ Set.Ioo aU bU, HasDerivAt (fun s ↦ sys.ι (u s)) (sys.ι (uDot t)) t)
    (hφ_sol : IsWeakAdjointSolutionOn sys aφ bφ φ (fun t ↦ sys.ι (φDot t)))
    (hφ_cont : ContinuousOn (fun t ↦ sys.ι (φ t)) (Set.Icc aφ bφ))
    (hφDot_cont : ContinuousOn (fun t ↦ sys.ι (φDot t)) (Set.Icc aφ bφ))
    (hφ_deriv : ∀ t ∈ Set.Ioo aφ bφ, HasDerivAt (fun s ↦ sys.ι (φ s)) (sys.ι (φDot t)) t)
    (w : Fin (grid.N + 1) → V) {UH : ℝ → H}
    (hUH_left : UH a₀ = sys.ι (w 0))
    (hUH_right : UH b₀ = sys.ι (w ⟨grid.N, Nat.lt_succ_self grid.N⟩)) :
    HasSubdomainErrorRep sys a₀ b₀ (fun t ↦ sys.ι (u t)) UH
      (implicitEulerResidualSub sys grid w) φ := by
  have hu_c : ∀ n : Fin grid.N, ContinuousOn (fun t ↦ sys.ι (u t))
      (Set.Icc (grid.t n.castSucc) (grid.t n.succ)) := fun n ↦ hu_cont.mono
    (icc_sub (haU.trans (subgrid_left_le grid n)) ((subgrid_le_right grid n).trans hbU))
  have hφ_c : ∀ n : Fin grid.N, ContinuousOn (fun t ↦ sys.ι (φ t))
      (Set.Icc (grid.t n.castSucc) (grid.t n.succ)) := fun n ↦ hφ_cont.mono
    (icc_sub (haφ.trans (subgrid_left_le grid n)) ((subgrid_le_right grid n).trans hbφ))
  refine hasSubdomainErrorRep_implicitEuler sys grid
    (isWeakParabolicSolutionOn_mono sys (ioc_sub haU hbU) hu_sol)
    (isWeakAdjointSolutionOn_mono sys (ioc_sub haφ hbφ) hφ_sol) hu_c hφ_c
    (fun n t ht ↦ hu_deriv t (ioo_sub (haU.trans (subgrid_left_le grid n))
      ((subgrid_le_right grid n).trans hbU) ht))
    (fun n t ht ↦ hφ_deriv t (ioo_sub (haφ.trans (subgrid_left_le grid n))
      ((subgrid_le_right grid n).trans hbφ) ht))
    w hUH_left hUH_right
    (fun n ↦ ioc_sub (subgrid_left_le grid n) (subgrid_le_right grid n)) fun n ↦ ?_
  have hstep := icc_sub (subgrid_left_le grid n) (subgrid_le_right grid n)
  have huDot_sub : ContinuousOn (fun t ↦ sys.ι (uDot t - 0))
      (Set.Icc (grid.t n.castSucc) (grid.t n.succ)) := by
    simpa only [sub_zero] using huDot_cont.mono (hstep.trans (icc_sub haU hbU))
  have herr_cont : ContinuousOn (fun t ↦ sys.ι (u t - w n.succ))
      (Set.Icc (grid.t n.castSucc) (grid.t n.succ)) := by
    have heq : (fun t ↦ sys.ι (u t - w n.succ)) =
        (fun t ↦ sys.ι (u t) - sys.ι (w n.succ)) := by ext t; simp [map_sub]
    rw [heq]; exact (hu_c n).sub continuousOn_const
  exact ((hφ_c n).inner huDot_sub).add ((hφDot_cont.mono
    (hstep.trans (icc_sub haφ hbφ))).inner herr_cont) |>.intervalIntegrable_of_Icc
    (grid.node_le_succ n)

/-- End-to-end specialization of Theorem 1 to implicit Euler (`dG(0)`)
coarse and fine subdomain trajectories, deriving all single-subdomain error accumulation
identities directly from `VariationalMethods.implicitEuler_error_rep` without an abstract
`HasSubdomainErrorRep` hypothesis. -/
theorem parareal_error_decomp_implicitEuler (sys : ParabolicSystem H V)
    (part : TemporalPartition sys.T) (G F : SubdomainPropagator part H)
    (Uhat₀ : H) {k_t : ℕ} (hk : 1 ≤ k_t) (u uDot : ℝ → V)
    (hu_sol : IsWeakParabolicSolutionOn sys 0 sys.T u (fun t ↦ sys.ι (uDot t)))
    (hu_cont : ContinuousOn (fun t ↦ sys.ι (u t)) (Set.Icc 0 sys.T))
    (huDot_cont : ContinuousOn (fun t ↦ sys.ι (uDot t)) (Set.Icc 0 sys.T))
    (hu_deriv : ∀ t ∈ Set.Ioo 0 sys.T, HasDerivAt (fun s ↦ sys.ι (u s)) (sys.ι (uDot t)) t)
    (φhat : ℝ → V) (φhatDot : ℝ → H) (hφhat : IsCoarseAdjoint sys φhat φhatDot)
    (φ φDot : Fin part.P_t → ℝ → V)
    (hφ : ∀ p : Fin part.P_t,
      IsFineAdjointSub sys part φhat p (φ p) (fun t ↦ sys.ι (φDot p t)))
    (hφ_cont : ∀ p : Fin part.P_t,
      ContinuousOn (fun t ↦ sys.ι (φ p t)) (Set.Icc (part.leftEnd p) (part.rightEnd p)))
    (hφDot_cont : ∀ p : Fin part.P_t,
      ContinuousOn (fun t ↦ sys.ι (φDot p t)) (Set.Icc (part.leftEnd p) (part.rightEnd p)))
    (hφ_deriv : ∀ p : Fin part.P_t, ∀ t ∈ Set.Ioo (part.leftEnd p) (part.rightEnd p),
      HasDerivAt (fun s ↦ sys.ι (φ p s)) (sys.ι (φDot p t)) t)
    (φAux φAuxDot : Fin (part.P_t - 1) → ℝ → V)
    (hAux : ∀ j : Fin (part.P_t - 1),
      IsAuxAdjointSub sys part φhat (ifaceRight j) (φ (ifaceRight j))
        (φAux j) (fun t ↦ sys.ι (φAuxDot j t)))
    (hAux_cont : ∀ j : Fin (part.P_t - 1),
      ContinuousOn (fun t ↦ sys.ι (φAux j t)) (Set.Icc 0 (part.leftEnd (ifaceRight j))))
    (hAuxDot_cont : ∀ j : Fin (part.P_t - 1),
      ContinuousOn (fun t ↦ sys.ι (φAuxDot j t)) (Set.Icc 0 (part.leftEnd (ifaceRight j))))
    (hAux_deriv : ∀ j : Fin (part.P_t - 1), ∀ t ∈ Set.Ioo 0 (part.leftEnd (ifaceRight j)),
      HasDerivAt (fun s ↦ sys.ι (φAux j s)) (sys.ι (φAuxDot j t)) t)
    (gridFine : ∀ p : Fin part.P_t, SubgridPartition (part.leftEnd p) (part.rightEnd p))
    (wFine : ∀ p : Fin part.P_t, Fin ((gridFine p).N + 1) → V)
    (hwFine_left : ∀ p : Fin part.P_t,
      (vparIter part G F Uhat₀ k_t).U p.succ (part.leftEnd p) = sys.ι (wFine p 0))
    (hwFine_right : ∀ p : Fin part.P_t,
      (vparIter part G F Uhat₀ k_t).U p.succ (part.rightEnd p) =
        sys.ι (wFine p ⟨(gridFine p).N, Nat.lt_succ_self _⟩))
    (gridCoarse : ∀ p : Fin part.P_t, SubgridPartition (part.leftEnd p) (part.rightEnd p))
    (wCoarse : ∀ p : Fin part.P_t, Fin ((gridCoarse p).N + 1) → V)
    (hwCoarse_left : ∀ p : Fin part.P_t,
      (vparIter part G F Uhat₀ k_t).Uhat p.succ (part.leftEnd p) = sys.ι (wCoarse p 0))
    (hwCoarse_right : ∀ p : Fin part.P_t,
      (vparIter part G F Uhat₀ k_t).Uhat p.succ (part.rightEnd p) =
        sys.ι (wCoarse p ⟨(gridCoarse p).N, Nat.lt_succ_self _⟩)) :
    let st := vparIter part G F Uhat₀ k_t
    let uH : ℝ → H := fun t ↦ sys.ι (u t)
    let Rfine : Fin part.P_t → (ℝ → V) → ℝ :=
      fun p ↦ implicitEulerResidualSub sys (gridFine p) (wFine p)
    let Rcoarse : Fin part.P_t → (ℝ → V) → ℝ :=
      fun p ↦ implicitEulerResidualSub sys (gridCoarse p) (wCoarse p)
    ⟪sys.ψ, uH sys.T - globalFineEnd part st⟫_ℝ =
      temporalFineErr sys part st uH Rfine φ +
        temporalAuxErr sys part st uH Rcoarse φAux +
        temporalCoarseJumpErr sys part st φhat φ +
        temporalIterJumpErr sys part st φhat := by
  refine parareal_error_decomp sys part G F Uhat₀ hk (fun t ↦ sys.ι (u t)) φhat φhatDot hφhat
    φ (fun p t ↦ sys.ι (φDot p t)) hφ φAux (fun j t ↦ sys.ι (φAuxDot j t)) hAux
    (fun p ↦ implicitEulerResidualSub sys (gridFine p) (wFine p))
    (fun p ↦ implicitEulerResidualSub sys (gridCoarse p) (wCoarse p)) ?_ ?_
  · intro p
    exact hasSubdomainErrorRep_implicitEuler_of_bounds sys (part_zero_le_leftEnd part p)
      (part_rightEnd_le_T part p) le_rfl le_rfl (gridFine p) hu_sol hu_cont huDot_cont hu_deriv
      ((isFineAdjointSub_iff sys part φhat p (φ p) _).mp (hφ p)).1
      (hφ_cont p) (hφDot_cont p) (hφ_deriv p) (wFine p) (hwFine_left p) (hwFine_right p)
  · intro j k hkj
    exact hasSubdomainErrorRep_implicitEuler_of_bounds sys (part_zero_le_leftEnd part k)
      (part_rightEnd_le_T part k) (part_zero_le_leftEnd part k)
      (part_rightEnd_le_iface part hkj) (gridCoarse k) hu_sol hu_cont huDot_cont hu_deriv
      ((isAuxAdjointSub_iff sys part φhat (ifaceRight j) (φ (ifaceRight j))
        (φAux j) _).mp (hAux j)).1
      (hAux_cont j) (hAuxDot_cont j) (hAux_deriv j)
      (wCoarse k) (hwCoarse_left k) (hwCoarse_right k)

end ImplicitEulerSpecialization

end

end Papers.arxiv_2111_00606
