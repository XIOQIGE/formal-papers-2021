module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juncheng Li, Trivikram Dokka, Guglielmo
   Lulli, Fabrizio Lacalandra, "Data-driven Heuristics for DC optimal transmission switching
   problem", arXiv:2110.08141, https://arxiv.org/abs/2110.08141. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_08141.Model
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Data.Matrix.Basic

import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Compact Matrix DC OPF, Fuller KKT Shadow Prices, and Dual MIS Polyhedron

This module formalizes the linear-programming duality and minimal infeasible subsystem (MIS)
foundations used by the $k$-shortest-path ($k$SP) heuristic in Section 3.1 of
`arXiv:2110.08141`:

- The compact matrix-vector reformulation $\hat{A} x = \hat{b}$, $\hat{H} x \geq \hat{g}$ of the
  DC Optimal Power Flow (DC OPF) problem using the node-arc incidence matrix $\Omega$ and the
  branch susceptance incidence matrix $B$.
- The KKT stationarity and complementary slackness conditions at $x_e = 1$ for the
  Fuller–Ramasra–Cha (2012) DC OPF formulation, yielding the branch
  shadow-price identity $\alpha_{ij} = (\pi_i - \pi_j) f_{ij}$.
- Minimal infeasible subsystems, the hitting-set property for feasible subsystems, the
  dual MIS polyhedron, equivalence between primal infeasibility and
  nonemptiness of the dual MIS polyhedron via Farkas duality, the Gleeson–Ryan (1990) theorem that
  every extreme point of the dual MIS polyhedron defines an MIS, and the Kirchhoff hitting-set
  corollary for restoring feasibility in reduced DC OPF subproblems.

## Main declarations

- `nodeArcIncidence`, `susceptanceIncidence`, `packOPFState`, `opfEqMatrix`, `opfEqRhs`,
  `opfIneqMatrix`, `opfIneqRhs`, `isOPFFeasible_iff_matrixSystem`: compact matrix-vector DC OPF
  formulation and equivalence with `DCOTSNetwork.IsOPFFeasible`.
- `FullerKKTMultipliers`, `DCOTSNetwork.IsFullerKKTAtOne`,
  `shadowPrice_eq_duality_diff_mul_flow`: Fuller et al. (2012) KKT shadow-price formula.
- `LinearSystemFeasible`, `SubsystemFeasible`, `IsMinimalInfeasibleSubsystem`,
  `mis_hitting_set`: minimal infeasible subsystems and their hitting-set property.
- `dualMISPolyhedron`, `infeasible_iff_dualMISPolyhedron_nonempty`,
  `extremePoint_dualMISPolyhedron_isMIS`: dual MIS polyhedron, Farkas feasibility characterization,
  and Gleeson–Ryan extreme-point MIS theorem.
- `DCOTSNetwork.IsReducedOPFFeasible`, `reducedOpfEqMatrix`, `opf_mis_kirchhoff_hitting`:
  reduced DC OPF feasibility and necessity of switching off at least one branch in
  $E_{\mathrm{MIS}}$.

## Source correspondence

- `OTS_paper.tex` (`arXiv:2110.08141v1`), Section 3.1:
  - Fuller et al. (2012) DC OPF KKT shadow price (Section 3.1, KKT conditions at $x_e = 1$).
  - Minimal infeasible subsystem and hitting-set property.
  - Compact matrix-vector DC OPF ($\hat{A} x = \hat{b}$, $\hat{H} x \geq \hat{g}$).
  - Dual MIS polyhedron and Gleeson–Ryan extreme-point theorem.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2110_08141

open Finset Matrix

public section

section CompactMatrixOPF

universe u v

variable {N : Type u} {E : Type v}

/-- Node-arc incidence matrix $\Omega \in \mathbb{R}^{N \times E}$ with entry $+1$ at
$\mathrm{dst}(e)$, $-1$ at $\mathrm{src}(e)$, and $0$ otherwise (including self-loops). -/
@[expose] def nodeArcIncidence [DecidableEq N] (net : DCOTSNetwork N E) : Matrix N E ℝ :=
  Matrix.of fun i e ↦
    (if net.dst e = i then (1 : ℝ) else 0) - (if net.src e = i then 1 else 0)

lemma nodeArcIncidence_def [DecidableEq N] (net : DCOTSNetwork N E) :
    nodeArcIncidence net =
      Matrix.of fun i e ↦
        (if net.dst e = i then (1 : ℝ) else 0) - (if net.src e = i then 1 else 0) :=
  rfl

@[simp]
lemma nodeArcIncidence_apply [DecidableEq N] (net : DCOTSNetwork N E) (i : N) (e : E) :
    nodeArcIncidence net i e =
      (if net.dst e = i then (1 : ℝ) else 0) - (if net.src e = i then 1 else 0) :=
  rfl

/-- Multiplying the node-arc incidence matrix $\Omega$ by a flow vector $f$ yields `netInflow`. -/
@[simp]
lemma nodeArcIncidence_mulVec_apply [DecidableEq N] [Fintype E]
    (net : DCOTSNetwork N E) (f : E → ℝ) (i : N) :
    (nodeArcIncidence net *ᵥ f) i = netInflow net f i := by
  simp only [mulVec, dotProduct, nodeArcIncidence_apply, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, ← Finset.sum_filter, netInflow_def net]

/-- Branch susceptance incidence matrix $B \in \mathbb{R}^{E \times N}$ with entry $B_e$ at
$\mathrm{src}(e)$, $-B_e$ at $\mathrm{dst}(e)$, and $0$ otherwise (including self-loops). -/
@[expose] def susceptanceIncidence [DecidableEq N] (net : DCOTSNetwork N E) : Matrix E N ℝ :=
  Matrix.of fun e i ↦
    (if net.src e = i then net.susceptance e else 0) -
      (if net.dst e = i then net.susceptance e else 0)

lemma susceptanceIncidence_def [DecidableEq N] (net : DCOTSNetwork N E) :
    susceptanceIncidence net =
      Matrix.of fun e i ↦
        (if net.src e = i then net.susceptance e else 0) -
          (if net.dst e = i then net.susceptance e else 0) :=
  rfl

@[simp]
lemma susceptanceIncidence_apply [DecidableEq N] (net : DCOTSNetwork N E) (e : E) (i : N) :
    susceptanceIncidence net e i =
      (if net.src e = i then net.susceptance e else 0) -
        (if net.dst e = i then net.susceptance e else 0) :=
  rfl

/-- Multiplying the susceptance incidence matrix $B$ by phase angles $\theta$ yields
$B_e (\theta_{\mathrm{src}(e)} - \theta_{\mathrm{dst}(e)})$ on each branch $e$. -/
@[simp]
lemma susceptanceIncidence_mulVec_apply [DecidableEq N] [Fintype N]
    (net : DCOTSNetwork N E) (θ : N → ℝ) (e : E) :
    (susceptanceIncidence net *ᵥ θ) e =
      net.susceptance e * (θ (net.src e) - θ (net.dst e)) := by
  simp only [mulVec, dotProduct, susceptanceIncidence_apply, sub_mul, Finset.sum_sub_distrib,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

/-- Pack a DC OPF decision state $(p, \theta, f)$ into a single coordinate vector
$x = (p_n, \theta_n, f_m) : N \oplus N \oplus E \to \mathbb{R}$. -/
@[expose] def packOPFState (opf : DCOPFState N E) : N ⊕ N ⊕ E → ℝ
  | Sum.inl i => opf.power i
  | Sum.inr (Sum.inl i) => opf.angle i
  | Sum.inr (Sum.inr e) => opf.flow e

lemma packOPFState_def (opf : DCOPFState N E) :
    packOPFState opf = fun c ↦ match c with
      | Sum.inl i => opf.power i
      | Sum.inr (Sum.inl i) => opf.angle i
      | Sum.inr (Sum.inr e) => opf.flow e := by
  have _ := opf.power
  ext (_ | _ | _) <;> rfl

@[simp]
lemma packOPFState_inl (opf : DCOPFState N E) (i : N) :
    packOPFState opf (Sum.inl i) = opf.power i :=
  rfl

@[simp]
lemma packOPFState_inr_inl (opf : DCOPFState N E) (i : N) :
    packOPFState opf (Sum.inr (Sum.inl i)) = opf.angle i :=
  rfl

@[simp]
lemma packOPFState_inr_inr (opf : DCOPFState N E) (e : E) :
    packOPFState opf (Sum.inr (Sum.inr e)) = opf.flow e :=
  rfl

/-- Objective cost vector $\hat{c} = (c_n, 0_n, 0_m)$ for compact matrix-vector DC OPF. -/
@[expose] def opfObjVec [DecidableEq N] (net : DCOTSNetwork N E) : N ⊕ N ⊕ E → ℝ
  | Sum.inl i => if i ∈ net.generators then net.cost i else 0
  | Sum.inr _ => 0

lemma opfObjVec_def [DecidableEq N] (net : DCOTSNetwork N E) :
    opfObjVec net = fun c ↦ match c with
      | Sum.inl i => if i ∈ net.generators then net.cost i else 0
      | Sum.inr _ => 0 := by
  have _ := net.cost
  ext (_ | _) <;> rfl

@[simp]
lemma opfObjVec_inl [DecidableEq N] (net : DCOTSNetwork N E) (i : N) :
    opfObjVec net (Sum.inl i) = if i ∈ net.generators then net.cost i else 0 :=
  rfl

@[simp]
lemma opfObjVec_inr [DecidableEq N] (net : DCOTSNetwork N E) (c : N ⊕ E) :
    opfObjVec net (Sum.inr c) = 0 :=
  rfl

/-- Inner product $\hat{c}^T x$ recovers the DC OPF generation cost objective. -/
@[simp]
lemma opfObjVec_dotProduct_packOPFState [DecidableEq N] [Fintype N] [Fintype E]
    (net : DCOTSNetwork N E) (opf : DCOPFState N E) :
    opfObjVec net ⬝ᵥ packOPFState opf = net.objective opf.power := by
  simp only [dotProduct, Fintype.sum_sum_type, opfObjVec_inl, opfObjVec_inr,
    packOPFState_inl opf, zero_mul, Finset.sum_const_zero, add_zero, ite_mul,
    ← Finset.sum_filter, net.objective_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ mul_comm _ _
  ext i
  simp

/-- Equality constraint matrix $\hat{A} = \begin{pmatrix} I & 0 & \Omega \\ 0 & B & -I
\end{pmatrix}$ of the compact DC OPF formulation. -/
@[expose] def opfEqMatrix [DecidableEq N] [DecidableEq E] (net : DCOTSNetwork N E) :
    Matrix (N ⊕ E) (N ⊕ N ⊕ E) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl i, Sum.inl j => if i = j then 1 else 0
    | Sum.inl _, Sum.inr (Sum.inl _) => 0
    | Sum.inl i, Sum.inr (Sum.inr e) => nodeArcIncidence net i e
    | Sum.inr _, Sum.inl _ => 0
    | Sum.inr e, Sum.inr (Sum.inl j) => susceptanceIncidence net e j
    | Sum.inr e, Sum.inr (Sum.inr e') => if e = e' then -1 else 0

lemma opfEqMatrix_def [DecidableEq N] [DecidableEq E] (net : DCOTSNetwork N E) :
    opfEqMatrix net =
      Matrix.of fun r c ↦ match r, c with
        | Sum.inl i, Sum.inl j => if i = j then 1 else 0
        | Sum.inl _, Sum.inr (Sum.inl _) => 0
        | Sum.inl i, Sum.inr (Sum.inr e) => nodeArcIncidence net i e
        | Sum.inr _, Sum.inl _ => 0
        | Sum.inr e, Sum.inr (Sum.inl j) => susceptanceIncidence net e j
        | Sum.inr e, Sum.inr (Sum.inr e') => if e = e' then -1 else 0 :=
  rfl

/-- Right-hand side vector $\hat{b} = \begin{pmatrix} d_n \\ 0_m \end{pmatrix}$ of the compact DC
OPF equality constraints. -/
@[expose] def opfEqRhs (net : DCOTSNetwork N E) : N ⊕ E → ℝ
  | Sum.inl i => net.demand i
  | Sum.inr _ => 0

lemma opfEqRhs_def (net : DCOTSNetwork N E) :
    opfEqRhs net = fun r ↦ match r with
      | Sum.inl i => net.demand i
      | Sum.inr _ => 0 := by
  have _ := net.demand
  ext (_ | _) <;> rfl

@[simp]
lemma opfEqRhs_inl (net : DCOTSNetwork N E) (i : N) :
    opfEqRhs net (Sum.inl i) = net.demand i :=
  rfl

@[simp]
lemma opfEqRhs_inr (net : DCOTSNetwork N E) (e : E) :
    opfEqRhs net (Sum.inr e) = 0 :=
  rfl

@[simp]
lemma opfEqMatrix_mulVec_inl [DecidableEq N] [DecidableEq E] [Fintype N] [Fintype E]
    (net : DCOTSNetwork N E) (opf : DCOPFState N E) (i : N) :
    (opfEqMatrix net *ᵥ packOPFState opf) (Sum.inl i) =
      netInflow net opf.flow i + opf.power i := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, opfEqMatrix, of_apply,
    packOPFState_inl, packOPFState_inr_inl, packOPFState_inr_inr, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero,
    zero_add]
  have hflow : (∑ e : E, nodeArcIncidence net i e * opf.flow e) = netInflow net opf.flow i :=
    nodeArcIncidence_mulVec_apply net opf.flow i
  rw [hflow, add_comm]

@[simp]
lemma opfEqMatrix_mulVec_inr [DecidableEq N] [DecidableEq E] [Fintype N] [Fintype E]
    (net : DCOTSNetwork N E) (opf : DCOPFState N E) (e : E) :
    (opfEqMatrix net *ᵥ packOPFState opf) (Sum.inr e) =
      net.susceptance e * (opf.angle (net.src e) - opf.angle (net.dst e)) - opf.flow e := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, opfEqMatrix, of_apply,
    packOPFState_inl, packOPFState_inr_inl, packOPFState_inr_inr, zero_mul,
    Finset.sum_const_zero, zero_add, ite_mul, neg_mul, one_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hkir : (∑ j : N, susceptanceIncidence net e j * opf.angle j) =
      net.susceptance e * (opf.angle (net.src e) - opf.angle (net.dst e)) :=
    susceptanceIncidence_mulVec_apply net opf.angle e
  rw [hkir]
  ring

/-- Inequality constraint matrix $\hat{H} = \begin{pmatrix} 0 & 0 & I \\ 0 & 0 & -I \\
I & 0 & 0 \\ -I & 0 & 0 \end{pmatrix}$ of the compact DC OPF formulation. -/
@[expose] def opfIneqMatrix [DecidableEq N] [DecidableEq E] (_net : DCOTSNetwork N E) :
    Matrix (E ⊕ E ⊕ N ⊕ N) (N ⊕ N ⊕ E) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl e, Sum.inr (Sum.inr e') => if e = e' then 1 else 0
    | Sum.inr (Sum.inl e), Sum.inr (Sum.inr e') => if e = e' then -1 else 0
    | Sum.inr (Sum.inr (Sum.inl i)), Sum.inl j => if i = j then 1 else 0
    | Sum.inr (Sum.inr (Sum.inr i)), Sum.inl j => if i = j then -1 else 0
    | _, _ => 0

lemma opfIneqMatrix_def [DecidableEq N] [DecidableEq E] (net : DCOTSNetwork N E) :
    opfIneqMatrix net =
      Matrix.of fun r c ↦ match r, c with
        | Sum.inl e, Sum.inr (Sum.inr e') => if e = e' then 1 else 0
        | Sum.inr (Sum.inl e), Sum.inr (Sum.inr e') => if e = e' then -1 else 0
        | Sum.inr (Sum.inr (Sum.inl i)), Sum.inl j => if i = j then 1 else 0
        | Sum.inr (Sum.inr (Sum.inr i)), Sum.inl j => if i = j then -1 else 0
        | _, _ => 0 :=
  rfl

/-- Right-hand side vector $\hat{g} = (-\bar{f}_m, -\bar{f}_m, \underline{p}_n, -\bar{p}_n)^T$
of the compact DC OPF inequality constraints $\hat{H} x \geq \hat{g}$ (with
$\underline{p}_i = \bar{p}_i = 0$ for $i \notin G$). -/
@[expose] def opfIneqRhs [DecidableEq N] (net : DCOTSNetwork N E) : E ⊕ E ⊕ N ⊕ N → ℝ
  | Sum.inl e => -net.flowLimit e
  | Sum.inr (Sum.inl e) => -net.flowLimit e
  | Sum.inr (Sum.inr (Sum.inl i)) => if i ∈ net.generators then net.genMin i else 0
  | Sum.inr (Sum.inr (Sum.inr i)) => if i ∈ net.generators then -net.genMax i else 0

lemma opfIneqRhs_def [DecidableEq N] (net : DCOTSNetwork N E) :
    opfIneqRhs net = fun r ↦ match r with
      | Sum.inl e => -net.flowLimit e
      | Sum.inr (Sum.inl e) => -net.flowLimit e
      | Sum.inr (Sum.inr (Sum.inl i)) => if i ∈ net.generators then net.genMin i else 0
      | Sum.inr (Sum.inr (Sum.inr i)) => if i ∈ net.generators then -net.genMax i else 0 := by
  have _ := net.flowLimit
  ext (_ | _ | _ | _) <;> rfl

@[simp]
lemma opfIneqRhs_inl [DecidableEq N] (net : DCOTSNetwork N E) (e : E) :
    opfIneqRhs net (Sum.inl e) = -net.flowLimit e :=
  rfl

@[simp]
lemma opfIneqRhs_inr_inl [DecidableEq N] (net : DCOTSNetwork N E) (e : E) :
    opfIneqRhs net (Sum.inr (Sum.inl e)) = -net.flowLimit e :=
  rfl

@[simp]
lemma opfIneqRhs_inr_inr_inl [DecidableEq N] (net : DCOTSNetwork N E) (i : N) :
    opfIneqRhs net (Sum.inr (Sum.inr (Sum.inl i))) =
      if i ∈ net.generators then net.genMin i else 0 :=
  rfl

@[simp]
lemma opfIneqRhs_inr_inr_inr [DecidableEq N] (net : DCOTSNetwork N E) (i : N) :
    opfIneqRhs net (Sum.inr (Sum.inr (Sum.inr i))) =
      if i ∈ net.generators then -net.genMax i else 0 :=
  rfl

@[simp]
lemma opfIneqMatrix_mulVec_inl [DecidableEq N] [DecidableEq E] [Fintype N] [Fintype E]
    (net : DCOTSNetwork N E) (opf : DCOPFState N E) (e : E) :
    (opfIneqMatrix net *ᵥ packOPFState opf) (Sum.inl e) = opf.flow e := by
  rw [opfIneqMatrix_def (net := net), packOPFState_def (opf := opf)]
  simp [mulVec, dotProduct, Fintype.sum_sum_type]

@[simp]
lemma opfIneqMatrix_mulVec_inr_inl [DecidableEq N] [DecidableEq E] [Fintype N] [Fintype E]
    (net : DCOTSNetwork N E) (opf : DCOPFState N E) (e : E) :
    (opfIneqMatrix net *ᵥ packOPFState opf) (Sum.inr (Sum.inl e)) = -opf.flow e := by
  rw [opfIneqMatrix_def (net := net), packOPFState_def (opf := opf)]
  simp [mulVec, dotProduct, Fintype.sum_sum_type]

@[simp]
lemma opfIneqMatrix_mulVec_inr_inr_inl [DecidableEq N] [DecidableEq E] [Fintype N] [Fintype E]
    (net : DCOTSNetwork N E) (opf : DCOPFState N E) (i : N) :
    (opfIneqMatrix net *ᵥ packOPFState opf) (Sum.inr (Sum.inr (Sum.inl i))) = opf.power i := by
  rw [opfIneqMatrix_def (net := net), packOPFState_def (opf := opf)]
  simp [mulVec, dotProduct, Fintype.sum_sum_type]

@[simp]
lemma opfIneqMatrix_mulVec_inr_inr_inr [DecidableEq N] [DecidableEq E] [Fintype N] [Fintype E]
    (net : DCOTSNetwork N E) (opf : DCOPFState N E) (i : N) :
    (opfIneqMatrix net *ᵥ packOPFState opf) (Sum.inr (Sum.inr (Sum.inr i))) = -opf.power i := by
  rw [opfIneqMatrix_def (net := net), packOPFState_def (opf := opf)]
  simp [mulVec, dotProduct, Fintype.sum_sum_type]

/-- Exact equivalence between `DCOTSNetwork.IsOPFFeasible` and the compact matrix-vector linear
system $\hat{A} x = \hat{b}$, $\hat{H} x \geq \hat{g}$ of Section 3.1. -/
theorem isOPFFeasible_iff_matrixSystem [DecidableEq N] [DecidableEq E] [Fintype N] [Fintype E]
    (net : DCOTSNetwork N E) (opf : DCOPFState N E) :
    net.IsOPFFeasible opf ↔
      opfEqMatrix net *ᵥ packOPFState opf = opfEqRhs net ∧
        opfIneqRhs net ≤ opfIneqMatrix net *ᵥ packOPFState opf := by
  rw [DCOTSNetwork.isOPFFeasible_iff]
  constructor
  · rintro ⟨hbal, hp0, hkir, hfl, hgen⟩
    refine ⟨?_, ?_⟩
    · ext (i | e)
      · simp [hbal i]
      · simp [hkir e, sub_self]
    · rintro (e | e | i | i)
      · simp [(hfl e).1]
      · simp only [opfIneqRhs_inr_inl, opfIneqMatrix_mulVec_inr_inl, neg_le_neg_iff]
        exact (hfl e).2
      · simp only [opfIneqRhs_inr_inr_inl, opfIneqMatrix_mulVec_inr_inr_inl]
        by_cases hi : i ∈ net.generators
        · simp [hi, (hgen i hi).1]
        · simp [hi, hp0 i hi]
      · simp only [opfIneqRhs_inr_inr_inr, opfIneqMatrix_mulVec_inr_inr_inr]
        by_cases hi : i ∈ net.generators
        · simp [hi, (hgen i hi).2]
        · simp [hi, hp0 i hi]
  · rintro ⟨heq, hineq⟩
    refine ⟨fun i ↦ ?_, fun i hi ↦ ?_, fun e ↦ ?_, fun e ↦ ?_, fun i hi ↦ ?_⟩
    · have hi := congrFun heq (Sum.inl i)
      simpa using hi
    · have hlo := hineq (Sum.inr (Sum.inr (Sum.inl i)))
      have hup := hineq (Sum.inr (Sum.inr (Sum.inr i)))
      simp only [opfIneqRhs_inr_inr_inl, opfIneqMatrix_mulVec_inr_inr_inl, hi, ↓reduceIte] at hlo
      simp only [opfIneqRhs_inr_inr_inr, opfIneqMatrix_mulVec_inr_inr_inr, hi, ↓reduceIte] at hup
      linarith
    · have he := congrFun heq (Sum.inr e)
      simp only [opfEqMatrix_mulVec_inr, opfEqRhs_inr, sub_eq_zero] at he
      exact he.symm
    · have hlo := hineq (Sum.inl e)
      have hup := hineq (Sum.inr (Sum.inl e))
      simp only [opfIneqRhs_inl, opfIneqMatrix_mulVec_inl] at hlo
      simp only [opfIneqRhs_inr_inl, opfIneqMatrix_mulVec_inr_inl, neg_le_neg_iff] at hup
      exact ⟨hlo, hup⟩
    · have hlo := hineq (Sum.inr (Sum.inr (Sum.inl i)))
      have hup := hineq (Sum.inr (Sum.inr (Sum.inr i)))
      simp only [opfIneqRhs_inr_inr_inl, opfIneqMatrix_mulVec_inr_inr_inl, hi, ↓reduceIte] at hlo
      simp only [opfIneqRhs_inr_inr_inr, opfIneqMatrix_mulVec_inr_inr_inr, hi, ↓reduceIte,
        neg_le_neg_iff] at hup
      exact ⟨hlo, hup⟩

end CompactMatrixOPF

section FullerKKT

universe u v

variable {N : Type u} {E : Type v}

/-- Dual multipliers for the Fuller–Ramasra–Cha (2012) DC OPF reformulation: nodal power balance
multipliers $\pi$, Kirchhoff multipliers
$\sigma$, branch-fixing multipliers $\alpha$ for $1 - x_e = 0$, and lower/upper thermal flow
limit multipliers $\mu^-, \mu^+$. -/
@[ext]
structure FullerKKTMultipliers (N : Type u) (E : Type v) where
  /-- Dual variables $\pi_i$ of the nodal power balance constraints. -/
  pi : N → ℝ
  /-- Dual variables $\sigma_e$ of the switching Kirchhoff constraints. -/
  sigma : E → ℝ
  /-- Dual shadow prices $\alpha_e$ of the branch-fixing constraints $1 - x_e = 0$. -/
  alpha : E → ℝ
  /-- Nonnegative dual multipliers $\mu^-_e$ of $-\bar{f}_e x_e \leq f_e$. -/
  muLower : E → ℝ
  /-- Nonnegative dual multipliers $\mu^+_e$ of $f_e \leq \bar{f}_e x_e$. -/
  muUpper : E → ℝ

/-- KKT stationarity (with respect to branch flows $f_e$ and switch variables $x_e$) and
complementary slackness conditions evaluated at $x_e = 1$ for the Fuller et al. (2012) DC OPF
formulation. -/
@[expose] def DCOTSNetwork.IsFullerKKTAtOne (net : DCOTSNetwork N E) (opf : DCOPFState N E)
    (mult : FullerKKTMultipliers N E) : Prop :=
  (∀ e : E, opf.flow e = net.susceptance e * (opf.angle (net.src e) - opf.angle (net.dst e))) ∧
  (∀ e : E, (mult.pi (net.src e) - mult.pi (net.dst e)) +
    mult.sigma e - mult.muLower e + mult.muUpper e = 0) ∧
  (∀ e : E, -mult.sigma e * (net.susceptance e * (opf.angle (net.src e) - opf.angle (net.dst e))) -
    mult.alpha e - mult.muLower e * net.flowLimit e - mult.muUpper e * net.flowLimit e = 0) ∧
  (∀ e : E, 0 ≤ mult.muLower e ∧ 0 ≤ mult.muUpper e ∧
    mult.muLower e * (opf.flow e + net.flowLimit e) = 0 ∧
    mult.muUpper e * (net.flowLimit e - opf.flow e) = 0)

lemma DCOTSNetwork.isFullerKKTAtOne_iff (net : DCOTSNetwork N E) (opf : DCOPFState N E)
    (mult : FullerKKTMultipliers N E) :
    net.IsFullerKKTAtOne opf mult ↔
      (∀ e : E,
        opf.flow e = net.susceptance e * (opf.angle (net.src e) - opf.angle (net.dst e))) ∧
      (∀ e : E, (mult.pi (net.src e) - mult.pi (net.dst e)) +
        mult.sigma e - mult.muLower e + mult.muUpper e = 0) ∧
      (∀ e : E, -mult.sigma e *
          (net.susceptance e * (opf.angle (net.src e) - opf.angle (net.dst e))) -
        mult.alpha e - mult.muLower e * net.flowLimit e - mult.muUpper e * net.flowLimit e = 0) ∧
      (∀ e : E, 0 ≤ mult.muLower e ∧ 0 ≤ mult.muUpper e ∧
        mult.muLower e * (opf.flow e + net.flowLimit e) = 0 ∧
        mult.muUpper e * (net.flowLimit e - opf.flow e) = 0) := by rfl

/-- **Fuller et al. (2012) KKT shadow-price theorem** (Section 3.1): at $x_e = 1$, the dual
shadow price $\alpha_e$ of $1 - x_e = 0$ in the Fuller et al. (2012) DC OPF formulation satisfies
$\alpha_e = (\pi_{\mathrm{src}(e)} - \pi_{\mathrm{dst}(e)}) f_e$. -/
theorem shadowPrice_eq_duality_diff_mul_flow (net : DCOTSNetwork N E) (opf : DCOPFState N E)
    (mult : FullerKKTMultipliers N E) (hkkt : net.IsFullerKKTAtOne opf mult) (e : E) :
    mult.alpha e = (mult.pi (net.src e) - mult.pi (net.dst e)) * opf.flow e := by
  rcases hkkt with ⟨hkir, hstat_f, hstat_x, hcomp⟩
  have hke := hkir e
  have hsf := hstat_f e
  have hsx := hstat_x e
  rcases hcomp e with ⟨_, _, hcs_lo, hcs_hi⟩
  rw [← hke] at hsx
  linear_combination
    -hsx - opf.flow e * hsf - hcs_lo - hcs_hi

end FullerKKT

section DualMIS

universe u v w

/-- Feasibility of the linear equality-inequality system $\{x \mid A x = b,\ H x \geq g\}$. -/
@[expose] def LinearSystemFeasible {m : Type u} {n : Type v} {k : Type w} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (H : Matrix k n ℝ) (g : k → ℝ) : Prop :=
  ∃ x : n → ℝ, A *ᵥ x = b ∧ g ≤ H *ᵥ x

lemma linearSystemFeasible_iff {m : Type u} {n : Type v} {k : Type w} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (H : Matrix k n ℝ) (g : k → ℝ) :
    LinearSystemFeasible A b H g ↔ ∃ x : n → ℝ, A *ᵥ x = b ∧ g ≤ H *ᵥ x := by rfl

/-- Feasibility of a subsystem indexed by equality rows `I_eq : Set m` and inequality rows
`I_ineq : Set k`. -/
@[expose] def SubsystemFeasible {m : Type u} {n : Type v} {k : Type w} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (H : Matrix k n ℝ) (g : k → ℝ)
    (I_eq : Set m) (I_ineq : Set k) : Prop :=
  ∃ x : n → ℝ, (∀ i ∈ I_eq, (A *ᵥ x) i = b i) ∧ (∀ j ∈ I_ineq, g j ≤ (H *ᵥ x) j)

lemma subsystemFeasible_iff {m : Type u} {n : Type v} {k : Type w} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (H : Matrix k n ℝ) (g : k → ℝ)
    (I_eq : Set m) (I_ineq : Set k) :
    SubsystemFeasible A b H g I_eq I_ineq ↔
      ∃ x : n → ℝ, (∀ i ∈ I_eq, (A *ᵥ x) i = b i) ∧ (∀ j ∈ I_ineq, g j ≤ (H *ᵥ x) j) := by rfl

/-- Dropping constraints preserves subsystem feasibility. -/
lemma SubsystemFeasible.mono {m : Type u} {n : Type v} {k : Type w} [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {H : Matrix k n ℝ} {g : k → ℝ}
    {I_eq I_eq' : Set m} {I_ineq I_ineq' : Set k}
    (heq : I_eq' ⊆ I_eq) (hineq : I_ineq' ⊆ I_ineq)
    (h : SubsystemFeasible A b H g I_eq I_ineq) :
    SubsystemFeasible A b H g I_eq' I_ineq' := by
  rcases h with ⟨x, hxeq, hxineq⟩
  exact ⟨x, fun i hi ↦ hxeq i (heq hi), fun j hj ↦ hxineq j (hineq hj)⟩

/-- Selecting all equality and inequality rows recovers `LinearSystemFeasible`. -/
lemma subsystemFeasible_univ_iff {m : Type u} {n : Type v} {k : Type w} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (H : Matrix k n ℝ) (g : k → ℝ) :
    SubsystemFeasible A b H g Set.univ Set.univ ↔ LinearSystemFeasible A b H g := by
  simp only [SubsystemFeasible, LinearSystemFeasible, Set.mem_univ, forall_true_left, Pi.le_def]
  refine exists_congr fun x ↦ and_congr ?_ Iff.rfl
  exact ⟨fun h ↦ funext h, fun h i ↦ congrFun h i⟩

/-- A pair `(I_eq, I_ineq)` is a minimal infeasible subsystem (MIS) of
$\{x \mid A x = b,\ H x \geq g\}$ if it has no feasible solution, whereas every strict
sub-pair `(I_eq', I_ineq') ⊂ (I_eq, I_ineq)` is feasible. -/
@[expose] def IsMinimalInfeasibleSubsystem {m : Type u} {n : Type v} {k : Type w} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (H : Matrix k n ℝ) (g : k → ℝ)
    (I_eq : Set m) (I_ineq : Set k) : Prop :=
  ¬ SubsystemFeasible A b H g I_eq I_ineq ∧
    ∀ (I_eq' : Set m) (I_ineq' : Set k),
      I_eq' ⊆ I_eq → I_ineq' ⊆ I_ineq → (I_eq' ≠ I_eq ∨ I_ineq' ≠ I_ineq) →
        SubsystemFeasible A b H g I_eq' I_ineq'

lemma isMinimalInfeasibleSubsystem_iff {m : Type u} {n : Type v} {k : Type w} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (H : Matrix k n ℝ) (g : k → ℝ)
    (I_eq : Set m) (I_ineq : Set k) :
    IsMinimalInfeasibleSubsystem A b H g I_eq I_ineq ↔
      ¬ SubsystemFeasible A b H g I_eq I_ineq ∧
        ∀ (I_eq' : Set m) (I_ineq' : Set k),
          I_eq' ⊆ I_eq → I_ineq' ⊆ I_ineq → (I_eq' ≠ I_eq ∨ I_ineq' ≠ I_ineq) →
            SubsystemFeasible A b H g I_eq' I_ineq' := by rfl

/-- Inclusion-minimality of an infeasible subsystem is equivalent to feasibility upon removing
any single equality or inequality constraint. -/
theorem isMinimalInfeasibleSubsystem_iff_erase {m : Type u} {n : Type v} {k : Type w} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (H : Matrix k n ℝ) (g : k → ℝ)
    (I_eq : Set m) (I_ineq : Set k) :
    IsMinimalInfeasibleSubsystem A b H g I_eq I_ineq ↔
      ¬ SubsystemFeasible A b H g I_eq I_ineq ∧
        (∀ i ∈ I_eq, SubsystemFeasible A b H g (I_eq \ {i}) I_ineq) ∧
        (∀ j ∈ I_ineq, SubsystemFeasible A b H g I_eq (I_ineq \ {j})) := by
  refine ⟨fun ⟨hinf, hmin⟩ ↦ ⟨hinf, fun i hi ↦ ?_, fun j hj ↦ ?_⟩, ?_⟩
  · refine hmin (I_eq \ {i}) I_ineq Set.sdiff_subset (fun _ hx ↦ hx) (Or.inl fun h ↦ ?_)
    have hmem : i ∈ I_eq \ {i} := by simpa [h] using hi
    exact hmem.2 rfl
  · refine hmin I_eq (I_ineq \ {j}) (fun _ hx ↦ hx) Set.sdiff_subset (Or.inr fun h ↦ ?_)
    have hmem : j ∈ I_ineq \ {j} := by simpa [h] using hj
    exact hmem.2 rfl
  · rintro ⟨hinf, herase_eq, herase_ineq⟩
    refine ⟨hinf, fun I_eq' I_ineq' heq hineq hne ↦ ?_⟩
    rcases hne with hne_eq | hne_ineq
    · have hssub : I_eq' ⊂ I_eq := ssubset_iff_subset_ne.mpr ⟨heq, hne_eq⟩
      obtain ⟨i, hi_eq, hi_notMem⟩ := Set.exists_of_ssubset hssub
      have hsub_diff : I_eq' ⊆ I_eq \ {i} := fun x hx ↦
        ⟨heq hx, fun hxi ↦ hi_notMem (hxi ▸ hx)⟩
      exact (herase_eq i hi_eq).mono hsub_diff hineq
    · have hssub : I_ineq' ⊂ I_ineq := ssubset_iff_subset_ne.mpr ⟨hineq, hne_ineq⟩
      obtain ⟨j, hj_ineq, hj_notMem⟩ := Set.exists_of_ssubset hssub
      have hsub_diff : I_ineq' ⊆ I_ineq \ {j} := fun x hx ↦
        ⟨hineq hx, fun hxj ↦ hj_notMem (hxj ▸ hx)⟩
      exact (herase_ineq j hj_ineq).mono heq hsub_diff

/-- **MIS hitting-set property** (Section 3.1): if `(I_eq, I_ineq)` is an MIS of
$\{x \mid A x = b,\ H x \geq g\}$, no feasible subsystem `(J_eq, J_ineq)` can contain
`(I_eq, I_ineq)` — equivalently, at least one constraint of `(I_eq, I_ineq)` must be removed to
restore feasibility. -/
theorem mis_hitting_set {m : Type u} {n : Type v} {k : Type w} [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {H : Matrix k n ℝ} {g : k → ℝ}
    {I_eq J_eq : Set m} {I_ineq J_ineq : Set k}
    (hMIS : IsMinimalInfeasibleSubsystem A b H g I_eq I_ineq)
    (hfeas : SubsystemFeasible A b H g J_eq J_ineq) :
    ¬ (I_eq ⊆ J_eq ∧ I_ineq ⊆ J_ineq) := by
  rintro ⟨heq, hineq⟩
  exact hMIS.1 (hfeas.mono heq hineq)

/-- The dual MIS polyhedron:
$\{(y, u) \mid H^T y + A^T u = 0,\ y^T g + u^T b = 1,\ y \geq 0\}$. -/
@[expose] def dualMISPolyhedron {m : Type u} {n : Type v} {k : Type w} [Fintype m] [Fintype k]
    (A : Matrix m n ℝ) (b : m → ℝ) (H : Matrix k n ℝ) (g : k → ℝ) :
    Set ((k → ℝ) × (m → ℝ)) :=
  { p | Hᵀ *ᵥ p.1 + Aᵀ *ᵥ p.2 = 0 ∧ p.1 ⬝ᵥ g + p.2 ⬝ᵥ b = 1 ∧ 0 ≤ p.1 }

lemma dualMISPolyhedron_def {m : Type u} {n : Type v} {k : Type w} [Fintype m] [Fintype k]
    (A : Matrix m n ℝ) (b : m → ℝ) (H : Matrix k n ℝ) (g : k → ℝ) :
    dualMISPolyhedron A b H g =
      { p | Hᵀ *ᵥ p.1 + Aᵀ *ᵥ p.2 = 0 ∧ p.1 ⬝ᵥ g + p.2 ⬝ᵥ b = 1 ∧ 0 ≤ p.1 } :=
  rfl

lemma mem_dualMISPolyhedron_iff {m : Type u} {n : Type v} {k : Type w} [Fintype m] [Fintype k]
    {A : Matrix m n ℝ} {b : m → ℝ} {H : Matrix k n ℝ} {g : k → ℝ}
    {p : (k → ℝ) × (m → ℝ)} :
    p ∈ dualMISPolyhedron A b H g ↔
      Hᵀ *ᵥ p.1 + Aᵀ *ᵥ p.2 = 0 ∧ p.1 ⬝ᵥ g + p.2 ⬝ᵥ b = 1 ∧ 0 ≤ p.1 := by rfl

private def combinedIneqMatrix {m : Type u} {n : Type v} {k : Type w}
    (A : Matrix m n ℝ) (H : Matrix k n ℝ) : Matrix (k ⊕ m ⊕ m) n ℝ :=
  Matrix.of fun r j ↦ match r with
    | Sum.inl i => -H i j
    | Sum.inr (Sum.inl i) => A i j
    | Sum.inr (Sum.inr i) => -A i j

private def combinedIneqRhs {m : Type u} {k : Type w}
    (b : m → ℝ) (g : k → ℝ) : k ⊕ m ⊕ m → ℝ
  | Sum.inl i => -g i
  | Sum.inr (Sum.inl i) => b i
  | Sum.inr (Sum.inr i) => -b i

private lemma linearSystemFeasible_iff_combinedIneq
    {m : Type u} {n : Type v} {k : Type w} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (H : Matrix k n ℝ) (g : k → ℝ) :
    LinearSystemFeasible A b H g ↔
      ∃ x : n → ℝ, combinedIneqMatrix A H *ᵥ x ≤ combinedIneqRhs b g := by
  refine exists_congr fun x ↦ ?_
  simp only [Pi.le_def, Sum.forall, combinedIneqMatrix, combinedIneqRhs, mulVec, dotProduct,
    of_apply, neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
  refine ⟨fun ⟨hA, hH⟩ ↦ ⟨hH, fun i ↦ (congrFun hA i).le, fun i ↦ (congrFun hA i).ge⟩, ?_⟩
  rintro ⟨hH, hAle, hAge⟩
  exact ⟨funext fun i ↦ le_antisymm (hAle i) (hAge i), hH⟩

/-- **Farkas feasibility characterization of the dual MIS polyhedron** (Section 3.1):
$\{x \mid A x = b,\ H x \geq g\}$ is infeasible if and only if `dualMISPolyhedron A b H g` is
nonempty. -/
theorem infeasible_iff_dualMISPolyhedron_nonempty
    {m : Type u} {n : Type v} {k : Type w} [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (b : m → ℝ) (H : Matrix k n ℝ) (g : k → ℝ) :
    ¬ LinearSystemFeasible A b H g ↔ (dualMISPolyhedron A b H g).Nonempty := by
  rw [linearSystemFeasible_iff_combinedIneq,
    Matrix.exists_mulVec_le_iff_not_exists_dual (combinedIneqMatrix A H) (combinedIneqRhs b g),
    not_not]
  constructor
  · rintro ⟨w, hw, hDw, hwd⟩
    let y₀ : k → ℝ := fun i ↦ w (Sum.inl i)
    let u₀ : m → ℝ := fun i ↦ w (Sum.inr (Sum.inr i)) - w (Sum.inr (Sum.inl i))
    have hlin : Hᵀ *ᵥ y₀ + Aᵀ *ᵥ u₀ = 0 := by
      ext j
      have hj := congrFun hDw j
      simp only [combinedIneqMatrix, mulVec, dotProduct, transpose_apply, of_apply,
        Fintype.sum_sum_type, neg_mul, Finset.sum_neg_distrib, Pi.zero_apply] at hj
      simp only [Pi.add_apply, Pi.zero_apply, mulVec, dotProduct, transpose_apply, y₀, u₀,
        mul_sub, Finset.sum_sub_distrib]
      linarith
    have hdot : y₀ ⬝ᵥ g + u₀ ⬝ᵥ b = -(w ⬝ᵥ combinedIneqRhs b g) := by
      simp only [combinedIneqRhs, dotProduct, Fintype.sum_sum_type, mul_neg,
        Finset.sum_neg_distrib, y₀, u₀, sub_mul, Finset.sum_sub_distrib]
      linarith
    have hpos : 0 < y₀ ⬝ᵥ g + u₀ ⬝ᵥ b := by linarith
    let s : ℝ := (y₀ ⬝ᵥ g + u₀ ⬝ᵥ b)⁻¹
    have hs_pos : 0 < s := inv_pos.mpr hpos
    refine ⟨(s • y₀, s • u₀), ?_, ?_, ?_⟩
    · rw [mulVec_smul, mulVec_smul, ← smul_add, hlin, smul_zero]
    · simp only [smul_dotProduct, smul_eq_mul, ← mul_add, s, inv_mul_cancel₀ hpos.ne']
    · intro i
      exact mul_nonneg hs_pos.le (hw (Sum.inl i))
  · rintro ⟨⟨y, u⟩, hlin, hdot, hy⟩
    let w : k ⊕ m ⊕ m → ℝ
      | Sum.inl i => y i
      | Sum.inr (Sum.inl i) => max 0 (-u i)
      | Sum.inr (Sum.inr i) => max 0 (u i)
    have hu_diff (i : m) : w (Sum.inr (Sum.inr i)) - w (Sum.inr (Sum.inl i)) = u i := by
      simp only [w]
      rcases le_total 0 (u i) with h | h
      · have h1 : max 0 (u i) = u i := max_eq_right h
        have h2 : max 0 (-u i) = 0 := max_eq_left (neg_nonpos.mpr h)
        linarith
      · have h1 : max 0 (u i) = 0 := max_eq_left h
        have h2 : max 0 (-u i) = -u i := max_eq_right (neg_nonneg.mpr h)
        linarith
    refine ⟨w, ?_, ?_, ?_⟩
    · rintro (i | i | i)
      · exact hy i
      · exact le_max_left 0 _
      · exact le_max_left 0 _
    · ext j
      have hj := congrFun hlin j
      simp only [Pi.add_apply, Pi.zero_apply, mulVec, dotProduct, transpose_apply] at hj
      simp only [combinedIneqMatrix, mulVec, dotProduct, transpose_apply, of_apply,
        Fintype.sum_sum_type, neg_mul, Finset.sum_neg_distrib, Pi.zero_apply]
      have hsub :
          (∑ i : m, A i j * w (Sum.inr (Sum.inr i))) -
            (∑ i : m, A i j * w (Sum.inr (Sum.inl i))) =
            ∑ i : m, A i j * u i := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mul_sub, hu_diff i]
      linarith
    · simp only [combinedIneqRhs, dotProduct, Fintype.sum_sum_type, mul_neg,
        Finset.sum_neg_distrib]
      have hsub :
          (∑ i : m, w (Sum.inr (Sum.inr i)) * b i) -
            (∑ i : m, w (Sum.inr (Sum.inl i)) * b i) =
            ∑ i : m, u i * b i := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← sub_mul, hu_diff i]
      have hdot' : (∑ i : k, y i * g i) + ∑ i : m, u i * b i = 1 := hdot
      linarith

private lemma not_subsystemFeasible_of_mem_dualMISPolyhedron
    {m : Type u} {n : Type v} {k : Type w} [Fintype m] [Fintype n] [Fintype k]
    {A : Matrix m n ℝ} {b : m → ℝ} {H : Matrix k n ℝ} {g : k → ℝ}
    {y : k → ℝ} {u : m → ℝ}
    (hp : (y, u) ∈ dualMISPolyhedron A b H g) :
    ¬ SubsystemFeasible A b H g {j : m | u j ≠ 0} {i : k | y i ≠ 0} := by
  rcases hp with ⟨hlin, hdot, hy⟩
  rintro ⟨x, hxeq, hxineq⟩
  have h1 : y ⬝ᵥ g ≤ y ⬝ᵥ (H *ᵥ x) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hyi : y i = 0
    · simp [hyi]
    · exact mul_le_mul_of_nonneg_left (hxineq i hyi) (hy i)
  have h2 : u ⬝ᵥ b = u ⬝ᵥ (A *ᵥ x) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases huj : u j = 0
    · simp [huj]
    · rw [hxeq j huj]
  have hpair : y ⬝ᵥ (H *ᵥ x) + u ⬝ᵥ (A *ᵥ x) = (Hᵀ *ᵥ y + Aᵀ *ᵥ u) ⬝ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_mulVec, ← mulVec_transpose,
      add_dotProduct]
  rw [hlin, zero_dotProduct] at hpair
  linarith

private lemma exists_dual_supported_on_of_not_subsystemFeasible
    {m : Type u} {n : Type v} {k : Type w} [Fintype m] [Fintype n] [Fintype k]
    {A : Matrix m n ℝ} {b : m → ℝ} {H : Matrix k n ℝ} {g : k → ℝ}
    {I_eq : Set m} {I_ineq : Set k}
    (hinf : ¬ SubsystemFeasible A b H g I_eq I_ineq) :
    ∃ (y' : k → ℝ) (u' : m → ℝ),
      (y', u') ∈ dualMISPolyhedron A b H g ∧
        (∀ i : k, i ∉ I_ineq → y' i = 0) ∧
        (∀ j : m, j ∉ I_eq → u' j = 0) := by
  classical
  let A' : Matrix I_eq n ℝ := A.submatrix Subtype.val id
  let b' : I_eq → ℝ := fun j ↦ b j.1
  let H' : Matrix I_ineq n ℝ := H.submatrix Subtype.val id
  let g' : I_ineq → ℝ := fun i ↦ g i.1
  have hinf' : ¬ LinearSystemFeasible A' b' H' g' := by
    rintro ⟨x, hAx, hHx⟩
    refine hinf ⟨x, fun j hj ↦ ?_, fun i hi ↦ ?_⟩
    · exact congrFun hAx ⟨j, hj⟩
    · exact hHx ⟨i, hi⟩
  obtain ⟨⟨y₀, u₀⟩, hlin₀, hdot₀, hy₀⟩ :=
    (infeasible_iff_dualMISPolyhedron_nonempty A' b' H' g').mp hinf'
  let y' : k → ℝ := fun i ↦ if hi : i ∈ I_ineq then y₀ ⟨i, hi⟩ else 0
  let u' : m → ℝ := fun j ↦ if hj : j ∈ I_eq then u₀ ⟨j, hj⟩ else 0
  have hy_sum (f : k → ℝ) : (∑ i : k, y' i * f i) = ∑ i : I_ineq, y₀ i * f i.1 := by
    have h1 : (∑ i : k, y' i * f i) =
        ∑ i ∈ Finset.univ.filter (fun i : k ↦ i ∈ I_ineq), y' i * f i := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : k ↦ i ∈ I_ineq)]
      have hzero : (∑ i ∈ Finset.univ.filter (fun i : k ↦ ¬ i ∈ I_ineq), y' i * f i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hnot : i ∉ I_ineq := (Finset.mem_filter.mp hi).2
          simp [y', hnot]
      rw [hzero, add_zero]
    rw [h1]
    refine Finset.sum_bij (fun i hi ↦ (⟨i, (Finset.mem_filter.mp hi).2⟩ : I_ineq))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a₁ _ a₂ _ h ↦ congrArg Subtype.val h)
      (fun b _ ↦ ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
      (fun i hi ↦ ?_)
    have hmem : i ∈ I_ineq := (Finset.mem_filter.mp hi).2
    simp [y', hmem]
  have hu_sum (f : m → ℝ) : (∑ j : m, u' j * f j) = ∑ j : I_eq, u₀ j * f j.1 := by
    have h1 : (∑ j : m, u' j * f j) =
        ∑ j ∈ Finset.univ.filter (fun j : m ↦ j ∈ I_eq), u' j * f j := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : m ↦ j ∈ I_eq)]
      have hzero : (∑ j ∈ Finset.univ.filter (fun j : m ↦ ¬ j ∈ I_eq), u' j * f j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hnot : j ∉ I_eq := (Finset.mem_filter.mp hj).2
          simp [u', hnot]
      rw [hzero, add_zero]
    rw [h1]
    refine Finset.sum_bij (fun j hj ↦ (⟨j, (Finset.mem_filter.mp hj).2⟩ : I_eq))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a₁ _ a₂ _ h ↦ congrArg Subtype.val h)
      (fun b _ ↦ ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
      (fun j hj ↦ ?_)
    have hmem : j ∈ I_eq := (Finset.mem_filter.mp hj).2
    simp [u', hmem]
  refine ⟨y', u', ⟨?_, ?_, ?_⟩, fun i hi ↦ by simp [y', hi], fun j hj ↦ by simp [u', hj]⟩
  · ext c
    have hc := congrFun hlin₀ c
    simp only [Pi.add_apply, Pi.zero_apply, mulVec, dotProduct, transpose_apply,
      submatrix_apply, id_eq, H', A'] at hc ⊢
    have hHy : (∑ i : k, H i c * y' i) = ∑ i : I_ineq, H i.1 c * y₀ i := by
      simpa only [mul_comm] using hy_sum (fun i ↦ H i c)
    have hAu : (∑ j : m, A j c * u' j) = ∑ j : I_eq, A j.1 c * u₀ j := by
      simpa only [mul_comm] using hu_sum (fun j ↦ A j c)
    rw [hHy, hAu]
    exact hc
  · simp only [dotProduct] at hdot₀ ⊢
    rw [hy_sum g, hu_sum b]
    exact hdot₀
  · intro i
    by_cases hi : i ∈ I_ineq
    · simp only [y', hi, ↓reduceDIte]
      exact hy₀ ⟨i, hi⟩
    · simp [y', hi]

private lemma not_mem_extremePoints_dualMISPolyhedron
    {m : Type u} {n : Type v} {k : Type w} [Fintype m] [Fintype k]
    {A : Matrix m n ℝ} {b : m → ℝ} {H : Matrix k n ℝ} {g : k → ℝ}
    {y y' : k → ℝ} {u u' : m → ℝ}
    (hp : (y, u) ∈ dualMISPolyhedron A b H g)
    (hp' : (y', u') ∈ dualMISPolyhedron A b H g)
    (hsupp : ∀ i : k, y i = 0 → y' i = 0)
    (hne : y' ≠ y ∨ u' ≠ u) :
    (y, u) ∉ (dualMISPolyhedron A b H g).extremePoints ℝ := by
  classical
  intro hextr
  rcases mem_extremePoints.mp hextr with ⟨_, hextr_seg⟩
  let dy : k → ℝ := y' - y
  let du : m → ℝ := u' - u
  have hdy_zero : ∀ i : k, y i = 0 → dy i = 0 := by
    intro i hyi
    simp [dy, hsupp i hyi, hyi]
  let S : Finset k := Finset.univ.filter (fun i : k ↦ y i ≠ 0 ∧ dy i ≠ 0)
  let ε : ℝ := if hS : S.Nonempty then
    min 1 (S.inf' hS fun i ↦ y i / |dy i|) else 1
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    split_ifs with hS
    · refine lt_min zero_lt_one ?_
      rw [Finset.lt_inf'_iff]
      intro i hi
      rcases Finset.mem_filter.mp hi with ⟨_, hyi, hdyi⟩
      have hy_pos : 0 < y i := lt_of_le_of_ne (hp.2.2 i) (Ne.symm hyi)
      exact div_pos hy_pos (abs_pos.mpr hdyi)
    · exact zero_lt_one
  have hε_bound : ∀ i : k, y i ≠ 0 → dy i ≠ 0 → ε ≤ y i / |dy i| := by
    intro i hyi hdyi
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyi, hdyi⟩
    dsimp only [ε]
    split_ifs with hS
    · exact (min_le_right _ _).trans (Finset.inf'_le _ hiS)
    · exact False.elim (hS ⟨i, hiS⟩)
  have hnonneg_pm (sgn : ℝ) (hsgn : |sgn| ≤ 1) : 0 ≤ y + (sgn * ε) • dy := by
    intro i
    change 0 ≤ y i + sgn * ε * dy i
    by_cases hyi : y i = 0
    · simp [hyi, hdy_zero i hyi]
    · by_cases hdyi : dy i = 0
      · simp only [hdyi, mul_zero, add_zero]
        exact hp.2.2 i
      · have hb : ε ≤ y i / |dy i| := hε_bound i hyi hdyi
        have habs_pos : 0 < |dy i| := abs_pos.mpr hdyi
        have hmul : ε * |dy i| ≤ y i := (le_div_iff₀ habs_pos).mp hb
        have hstep : |sgn * ε * dy i| ≤ y i := by
          rw [abs_mul, abs_mul, abs_of_pos hε_pos]
          calc
            |sgn| * ε * |dy i| ≤ 1 * ε * |dy i| := by gcongr
            _ = ε * |dy i| := by ring
            _ ≤ y i := hmul
        have hneg : -y i ≤ sgn * ε * dy i := (abs_le.mp hstep).1
        linarith
  have hmem_pm (sgn : ℝ) (hsgn : |sgn| ≤ 1) :
      (y + (sgn * ε) • dy, u + (sgn * ε) • du) ∈ dualMISPolyhedron A b H g := by
    rcases hp with ⟨hlin, hdot, _⟩
    rcases hp' with ⟨hlin', hdot', _⟩
    have hdlin : Hᵀ *ᵥ dy + Aᵀ *ᵥ du = 0 := by
      simp only [dy, du, mulVec_sub]
      have h1 : (Hᵀ *ᵥ y' - Hᵀ *ᵥ y) + (Aᵀ *ᵥ u' - Aᵀ *ᵥ u) =
          (Hᵀ *ᵥ y' + Aᵀ *ᵥ u') - (Hᵀ *ᵥ y + Aᵀ *ᵥ u) := by abel
      rw [h1, hlin', hlin, sub_self]
    have hddot : dy ⬝ᵥ g + du ⬝ᵥ b = 0 := by
      simp only [dy, du, sub_dotProduct]
      linarith
    refine ⟨?_, ?_, hnonneg_pm sgn hsgn⟩
    · rw [mulVec_add, mulVec_smul, mulVec_add, mulVec_smul]
      have h1 : (Hᵀ *ᵥ y + (sgn * ε) • (Hᵀ *ᵥ dy)) + (Aᵀ *ᵥ u + (sgn * ε) • (Aᵀ *ᵥ du)) =
          (Hᵀ *ᵥ y + Aᵀ *ᵥ u) + (sgn * ε) • (Hᵀ *ᵥ dy + Aᵀ *ᵥ du) := by
        rw [smul_add]; abel
      rw [h1, hlin, hdlin, smul_zero, add_zero]
    · rw [add_dotProduct, smul_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul,
        smul_eq_mul]
      have h1 : (y ⬝ᵥ g + sgn * ε * (dy ⬝ᵥ g)) + (u ⬝ᵥ b + sgn * ε * (du ⬝ᵥ b)) =
          (y ⬝ᵥ g + u ⬝ᵥ b) + sgn * ε * (dy ⬝ᵥ g + du ⬝ᵥ b) := by ring
      rw [h1, hdot, hddot, mul_zero, add_zero]
  have hp_plus := hmem_pm 1 (by norm_num)
  have hp_minus := hmem_pm (-1) (by norm_num)
  have hseg : (y, u) ∈ openSegment ℝ
      (y + ((1 : ℝ) * ε) • dy, u + ((1 : ℝ) * ε) • du)
      (y + ((-1 : ℝ) * ε) • dy, u + ((-1 : ℝ) * ε) • du) := by
    refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
    ext <;> simp [smul_smul] <;> ring
  have heq_plus := (hextr_seg _ hp_plus _ hp_minus hseg).1
  rcases hne with hne_y | hne_u
  · apply hne_y
    have hy_eq : y + ((1 : ℝ) * ε) • dy = y := congrArg Prod.fst heq_plus
    ext i
    have hi_eq : y i + 1 * ε * dy i = y i := congrFun hy_eq i
    have hprod : ε * (y' i - y i) = 0 := by
      change ε * dy i = 0
      linarith
    rcases mul_eq_zero.mp hprod with hε0 | hdiff0
    · exact False.elim (hε_pos.ne' hε0)
    · exact sub_eq_zero.mp hdiff0
  · apply hne_u
    have hu_eq : u + ((1 : ℝ) * ε) • du = u := congrArg Prod.snd heq_plus
    ext j
    have hj_eq : u j + 1 * ε * du j = u j := congrFun hu_eq j
    have hprod : ε * (u' j - u j) = 0 := by
      change ε * du j = 0
      linarith
    rcases mul_eq_zero.mp hprod with hε0 | hdiff0
    · exact False.elim (hε_pos.ne' hε0)
    · exact sub_eq_zero.mp hdiff0

/-- **Gleeson–Ryan (1990) extreme-point MIS theorem** (Section 3.1):
for every vertex $(y, u)$ of the dual MIS polyhedron, the nonzero support
$(\{j \mid u_j \neq 0\}, \{i \mid y_i \neq 0\})$ is a minimal infeasible subsystem of
$\{x \mid A x = b,\ H x \geq g\}$. -/
theorem extremePoint_dualMISPolyhedron_isMIS
    {m : Type u} {n : Type v} {k : Type w} [Fintype m] [Fintype n] [Fintype k]
    {A : Matrix m n ℝ} {b : m → ℝ} {H : Matrix k n ℝ} {g : k → ℝ}
    {y : k → ℝ} {u : m → ℝ}
    (hextr : (y, u) ∈ (dualMISPolyhedron A b H g).extremePoints ℝ) :
    IsMinimalInfeasibleSubsystem A b H g {j : m | u j ≠ 0} {i : k | y i ≠ 0} := by
  have hp : (y, u) ∈ dualMISPolyhedron A b H g := hextr.1
  rw [isMinimalInfeasibleSubsystem_iff_erase]
  refine ⟨not_subsystemFeasible_of_mem_dualMISPolyhedron hp, fun j₀ hj₀ ↦ ?_, fun i₀ hi₀ ↦ ?_⟩
  · by_contra hinf
    obtain ⟨y', u', hp', hy'_supp, hu'_supp⟩ :=
      exists_dual_supported_on_of_not_subsystemFeasible hinf
    refine not_mem_extremePoints_dualMISPolyhedron hp hp'
      (fun i hyi ↦ hy'_supp i (by simp [hyi])) (Or.inr fun hu_eq ↦ hj₀ ?_) hextr
    have hu'j₀ : u' j₀ = 0 := hu'_supp j₀ (by simp)
    rw [← congrFun hu_eq j₀, hu'j₀]
  · by_contra hinf
    obtain ⟨y', u', hp', hy'_supp, hu'_supp⟩ :=
      exists_dual_supported_on_of_not_subsystemFeasible hinf
    refine not_mem_extremePoints_dualMISPolyhedron hp hp'
      (fun i hyi ↦ hy'_supp i (by simp [hyi])) (Or.inl fun hy_eq ↦ hi₀ ?_) hextr
    have hy'i₀ : y' i₀ = 0 := hy'_supp i₀ (by simp)
    rw [← congrFun hy_eq i₀, hy'i₀]

section ReducedOPF

variable {N : Type u} {E : Type v}

/-- Feasibility of a reduced DC OPF problem on an active branch set $S \subseteq E$: branches in
$S$ satisfy the DC Kirchhoff law, while removed branches $e \notin S$ carry zero flow $f_e = 0$. -/
@[expose] def DCOTSNetwork.IsReducedOPFFeasible [DecidableEq N] [Fintype E]
    (net : DCOTSNetwork N E) (S : Set E) (opf : DCOPFState N E) : Prop :=
  (∀ i : N, netInflow net opf.flow i + opf.power i = net.demand i) ∧
  (∀ i ∉ net.generators, opf.power i = 0) ∧
  (∀ e ∈ S, opf.flow e = net.susceptance e * (opf.angle (net.src e) - opf.angle (net.dst e))) ∧
  (∀ e ∉ S, opf.flow e = 0) ∧
  (∀ e : E, -net.flowLimit e ≤ opf.flow e ∧ opf.flow e ≤ net.flowLimit e) ∧
  (∀ i ∈ net.generators, net.genMin i ≤ opf.power i ∧ opf.power i ≤ net.genMax i)

lemma DCOTSNetwork.isReducedOPFFeasible_iff [DecidableEq N] [Fintype E]
    (net : DCOTSNetwork N E) (S : Set E) (opf : DCOPFState N E) :
    net.IsReducedOPFFeasible S opf ↔
      (∀ i : N, netInflow net opf.flow i + opf.power i = net.demand i) ∧
      (∀ i ∉ net.generators, opf.power i = 0) ∧
      (∀ e ∈ S,
        opf.flow e = net.susceptance e * (opf.angle (net.src e) - opf.angle (net.dst e))) ∧
      (∀ e ∉ S, opf.flow e = 0) ∧
      (∀ e : E, -net.flowLimit e ≤ opf.flow e ∧ opf.flow e ≤ net.flowLimit e) ∧
      (∀ i ∈ net.generators, net.genMin i ≤ opf.power i ∧ opf.power i ≤ net.genMax i) := by rfl

/-- When all branches are active ($S = \mathrm{univ}$), `IsReducedOPFFeasible` coincides with
`IsOPFFeasible`. -/
lemma DCOTSNetwork.isReducedOPFFeasible_univ_iff [DecidableEq N] [Fintype E]
    (net : DCOTSNetwork N E) (opf : DCOPFState N E) :
    net.IsReducedOPFFeasible Set.univ opf ↔ net.IsOPFFeasible opf := by
  simp [net.isReducedOPFFeasible_iff Set.univ opf, net.isOPFFeasible_iff opf]

/-- Equality constraint matrix $\hat{A}_S$ of the reduced DC OPF on active branch set $S$:
for $e \in S$, row `Sum.inr e` enforces Kirchhoff $B_e(\theta_{\mathrm{src}(e)} -
\theta_{\mathrm{dst}(e)}) - f_e = 0$; for $e \notin S$, it enforces $-f_e = 0$. -/
@[expose] noncomputable def reducedOpfEqMatrix [DecidableEq N] [DecidableEq E]
    (net : DCOTSNetwork N E) (S : Set E) : Matrix (N ⊕ E) (N ⊕ N ⊕ E) ℝ :=
  by
    classical
    exact Matrix.of fun r c ↦ match r, c with
      | Sum.inl i, Sum.inl j => if i = j then 1 else 0
      | Sum.inl _, Sum.inr (Sum.inl _) => 0
      | Sum.inl i, Sum.inr (Sum.inr e) => nodeArcIncidence net i e
      | Sum.inr _, Sum.inl _ => 0
      | Sum.inr e, Sum.inr (Sum.inl j) => if e ∈ S then susceptanceIncidence net e j else 0
      | Sum.inr e, Sum.inr (Sum.inr e') => if e = e' then -1 else 0

lemma reducedOpfEqMatrix_def [DecidableEq N] [DecidableEq E]
    (net : DCOTSNetwork N E) (S : Set E) :
    reducedOpfEqMatrix net S =
      by
        classical
        exact Matrix.of fun r c ↦ match r, c with
          | Sum.inl i, Sum.inl j => if i = j then 1 else 0
          | Sum.inl _, Sum.inr (Sum.inl _) => 0
          | Sum.inl i, Sum.inr (Sum.inr e) => nodeArcIncidence net i e
          | Sum.inr _, Sum.inl _ => 0
          | Sum.inr e, Sum.inr (Sum.inl j) => if e ∈ S then susceptanceIncidence net e j else 0
          | Sum.inr e, Sum.inr (Sum.inr e') => if e = e' then -1 else 0 :=
  rfl

lemma reducedOpfEqMatrix_univ [DecidableEq N] [DecidableEq E] (net : DCOTSNetwork N E) :
    reducedOpfEqMatrix net Set.univ = opfEqMatrix net := by
  rw [reducedOpfEqMatrix_def (net := net), opfEqMatrix_def (net := net)]
  ext (i | e) (j | j | e') <;> simp

private lemma reducedOpfEqMatrix_mulVec_inl [DecidableEq N] [DecidableEq E] [Fintype N] [Fintype E]
    (net : DCOTSNetwork N E) (S : Set E) (opf : DCOPFState N E) (i : N) :
    (reducedOpfEqMatrix net S *ᵥ packOPFState opf) (Sum.inl i) =
      netInflow net opf.flow i + opf.power i := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, reducedOpfEqMatrix, of_apply,
    packOPFState_inl, packOPFState_inr_inl, packOPFState_inr_inr, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero,
    zero_add]
  have hflow : (∑ e : E, nodeArcIncidence net i e * opf.flow e) = netInflow net opf.flow i :=
    nodeArcIncidence_mulVec_apply net opf.flow i
  rw [hflow, add_comm]

private lemma reducedOpfEqMatrix_mulVec_inr_mem [DecidableEq N] [DecidableEq E]
    [Fintype N] [Fintype E] (net : DCOTSNetwork N E) {S : Set E} (opf : DCOPFState N E)
    {e : E} (he : e ∈ S) :
    (reducedOpfEqMatrix net S *ᵥ packOPFState opf) (Sum.inr e) =
      net.susceptance e * (opf.angle (net.src e) - opf.angle (net.dst e)) - opf.flow e := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, reducedOpfEqMatrix, of_apply,
    packOPFState_inl, packOPFState_inr_inl, packOPFState_inr_inr, zero_mul,
    Finset.sum_const_zero, zero_add, he, ↓reduceIte, ite_mul, neg_mul, one_mul,
    Finset.sum_ite_eq, Finset.mem_univ]
  have hkir : (∑ j : N, susceptanceIncidence net e j * opf.angle j) =
      net.susceptance e * (opf.angle (net.src e) - opf.angle (net.dst e)) :=
    susceptanceIncidence_mulVec_apply net opf.angle e
  rw [hkir]
  ring

private lemma reducedOpfEqMatrix_mulVec_inr_notMem [DecidableEq N] [DecidableEq E]
    [Fintype N] [Fintype E] (net : DCOTSNetwork N E) {S : Set E} (opf : DCOPFState N E)
    {e : E} (he : e ∉ S) :
    (reducedOpfEqMatrix net S *ᵥ packOPFState opf) (Sum.inr e) = -opf.flow e := by
  simp [mulVec, dotProduct, Fintype.sum_sum_type, reducedOpfEqMatrix, he]

/-- Matrix-vector characterization of reduced DC OPF feasibility on active branch set $S$. -/
theorem isReducedOPFFeasible_iff_matrixSystem [DecidableEq N] [DecidableEq E]
    [Fintype N] [Fintype E] (net : DCOTSNetwork N E) (S : Set E) (opf : DCOPFState N E) :
    net.IsReducedOPFFeasible S opf ↔
      reducedOpfEqMatrix net S *ᵥ packOPFState opf = opfEqRhs net ∧
        opfIneqRhs net ≤ opfIneqMatrix net *ᵥ packOPFState opf := by
  rw [DCOTSNetwork.isReducedOPFFeasible_iff]
  constructor
  · rintro ⟨hbal, hp0, hkir, hzero, hfl, hgen⟩
    refine ⟨?_, ?_⟩
    · ext (i | e)
      · rw [reducedOpfEqMatrix_mulVec_inl, hbal i, opfEqRhs_inl]
      · by_cases he : e ∈ S
        · simp [reducedOpfEqMatrix_mulVec_inr_mem net opf he, hkir e he, sub_self]
        · simp [reducedOpfEqMatrix_mulVec_inr_notMem net opf he, hzero e he]
    · rintro (e | e | i | i)
      · simp [(hfl e).1]
      · simp only [opfIneqRhs_inr_inl, opfIneqMatrix_mulVec_inr_inl, neg_le_neg_iff]
        exact (hfl e).2
      · simp only [opfIneqRhs_inr_inr_inl, opfIneqMatrix_mulVec_inr_inr_inl]
        by_cases hi : i ∈ net.generators
        · simp [hi, (hgen i hi).1]
        · simp [hi, hp0 i hi]
      · simp only [opfIneqRhs_inr_inr_inr, opfIneqMatrix_mulVec_inr_inr_inr]
        by_cases hi : i ∈ net.generators
        · simp [hi, (hgen i hi).2]
        · simp [hi, hp0 i hi]
  · rintro ⟨heq, hineq⟩
    refine ⟨fun i ↦ ?_, fun i hi ↦ ?_, fun e he ↦ ?_, fun e he ↦ ?_, fun e ↦ ?_, fun i hi ↦ ?_⟩
    · have hi := congrFun heq (Sum.inl i)
      simpa [reducedOpfEqMatrix_mulVec_inl] using hi
    · have hlo := hineq (Sum.inr (Sum.inr (Sum.inl i)))
      have hup := hineq (Sum.inr (Sum.inr (Sum.inr i)))
      simp only [opfIneqRhs_inr_inr_inl, opfIneqMatrix_mulVec_inr_inr_inl, hi, ↓reduceIte] at hlo
      simp only [opfIneqRhs_inr_inr_inr, opfIneqMatrix_mulVec_inr_inr_inr, hi, ↓reduceIte] at hup
      linarith
    · have he' := congrFun heq (Sum.inr e)
      simp only [reducedOpfEqMatrix_mulVec_inr_mem net opf he, opfEqRhs_inr, sub_eq_zero] at he'
      exact he'.symm
    · have he' := congrFun heq (Sum.inr e)
      simp only [reducedOpfEqMatrix_mulVec_inr_notMem net opf he, opfEqRhs_inr, neg_eq_zero] at he'
      exact he'
    · have hlo := hineq (Sum.inl e)
      have hup := hineq (Sum.inr (Sum.inl e))
      simp only [opfIneqRhs_inl, opfIneqMatrix_mulVec_inl] at hlo
      simp only [opfIneqRhs_inr_inl, opfIneqMatrix_mulVec_inr_inl, neg_le_neg_iff] at hup
      exact ⟨hlo, hup⟩
    · have hlo := hineq (Sum.inr (Sum.inr (Sum.inl i)))
      have hup := hineq (Sum.inr (Sum.inr (Sum.inr i)))
      simp only [opfIneqRhs_inr_inr_inl, opfIneqMatrix_mulVec_inr_inr_inl, hi, ↓reduceIte] at hlo
      simp only [opfIneqRhs_inr_inr_inr, opfIneqMatrix_mulVec_inr_inr_inr, hi, ↓reduceIte,
        neg_le_neg_iff] at hup
      exact ⟨hlo, hup⟩

/-- **Kirchhoff MIS hitting-set theorem for reduced DC OPF** (Section 3.1): if `(I_eq, I_ineq)` is
a minimal infeasible subsystem of the reduced DC OPF system on active branch set $S$ and
$E_{\mathrm{MIS}} = \{e \in S \mid \mathrm{inr}(e) \in I_{\mathrm{eq}}\}$ is the set of active
Kirchhoff branch rows in the MIS, then any further branch-removal restoration $S' \subseteq S$
admitting a feasible reduced DC OPF solution must switch off at least one branch in
$E_{\mathrm{MIS}}$. -/
theorem opf_mis_kirchhoff_hitting [DecidableEq N] [DecidableEq E] [Fintype N] [Fintype E]
    (net : DCOTSNetwork N E) {S S' : Set E} (hS' : S' ⊆ S)
    {I_eq : Set (N ⊕ E)} {I_ineq : Set (E ⊕ E ⊕ N ⊕ N)}
    (hMIS : IsMinimalInfeasibleSubsystem (reducedOpfEqMatrix net S) (opfEqRhs net)
      (opfIneqMatrix net) (opfIneqRhs net) I_eq I_ineq)
    (hrest : ∃ opf : DCOPFState N E, net.IsReducedOPFFeasible S' opf) :
    ∃ e ∈ {e : E | e ∈ S ∧ Sum.inr e ∈ I_eq}, e ∉ S' := by
  by_contra hno
  push Not at hno
  obtain ⟨opf, hopf⟩ := hrest
  obtain ⟨heq', hineq'⟩ := (isReducedOPFFeasible_iff_matrixSystem net S' opf).mp hopf
  refine hMIS.1 ⟨packOPFState opf, fun r hr ↦ ?_, fun q _ ↦ hineq' q⟩
  cases r with
  | inl i =>
    have hi := congrFun heq' (Sum.inl i)
    simpa [reducedOpfEqMatrix_mulVec_inl] using hi
  | inr e =>
    by_cases heS : e ∈ S
    · have heS' : e ∈ S' := hno e ⟨heS, hr⟩
      have he := congrFun heq' (Sum.inr e)
      rw [reducedOpfEqMatrix_mulVec_inr_mem net opf heS'] at he
      rw [reducedOpfEqMatrix_mulVec_inr_mem net opf heS]
      exact he
    · have heS' : e ∉ S' := fun h ↦ heS (hS' h)
      have he := congrFun heq' (Sum.inr e)
      rw [reducedOpfEqMatrix_mulVec_inr_notMem net opf heS'] at he
      rw [reducedOpfEqMatrix_mulVec_inr_notMem net opf heS]
      exact he

end ReducedOPF

end DualMIS

end

end Papers.arxiv_2110_08141
