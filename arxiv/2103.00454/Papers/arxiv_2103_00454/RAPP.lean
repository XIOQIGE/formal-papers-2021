module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordi Zomer, Nikola Bešinović, Mathijs M.
   de Weerdt, Rob M. P. Goverde, "The Maintenance Scheduling and Location Choice Problem for
   Railway Rolling Stock", arXiv:2103.00454, https://arxiv.org/abs/2103.00454. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2103_00454.APP
public import TauCeti.Combinatorics.Network.ShortestAugmentation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Relaxed Activity Planning Problem (RAPP) and Single-Team APP Relaxation

Formalizes the single-team *Relaxed Activity Planning Problem* (RAPP), its bipartite `TauCeti`
maximum-flow network, its Hall-type subset capacity infeasibility condition, and the continuous
single-team APP-to-RAPP relaxation theorem for railway rolling stock maintenance scheduling under
standard Lean axioms.

Given a finite job set $Q$ with nonnegative release times $r_q \in \mathbb{R}$, deadline times
$t_q \in \mathbb{R}$, and positive integer durations $v_q \in \mathbb{N}$ satisfying
$r_q + v_q \le t_q$, each job $q$ is available at the discrete integer instants
$P_q = \{x \in \mathbb{N} : \lfloor r_q \rfloor \le x \le \lceil t_q \rceil\}$, and
$P = \bigcup_{q \in Q} P_q$ denotes the set of all active instants. RAPP constructs a bipartite
flow network $G = (N_G, E_G)$ with vertex set $\{s\} \sqcup Q \sqcup P \sqcup \{t\}$ and capacities
$v_q$ on $(s, q)$, $1$ on $(q, p)$ for $p \in P_q$, and $1$ on $(p, t)$ for $p \in P$.

RAPP is feasible when $G$ admits an $s$–$t$ flow whose value equals $\sum_{q \in Q} v_q$, the
total outgoing capacity from the source $s$. Every valid continuous non-preemptive single-team APP
schedule (`APPFeasible appInst 1`) with nonnegative release times and integer durations induces
pairwise disjoint discrete instant blocks $\mathrm{Ico}\,\lfloor s_q \rfloor\,(\lfloor s_q \rfloor
+ v_q) \subseteq P_q$ and hence a feasible RAPP flow (`APPFeasible.toRAPPFeasible_one`), so RAPP
infeasibility certifies single-team APP infeasibility (`not_appFeasible_one_of_not_rappFeasible`,
`appMinTeams_one_eq_top_of_not_rappFeasible`). Minimum-cut conflict extraction and redundant-cut
post-processing are formalized in `Papers.arxiv_2103_00454.MinCut`.

## Main declarations

- **RAPP instances and discrete availability instants**: `windowInstants`, `windowInstants_def`,
  `mem_windowInstants_iff`, `card_windowInstants_ge`, `RAPPInstance`, `RAPPInstance.restrict`,
  `RAPPInstance.jobInstants`, `RAPPInstance.allInstants`, `RAPPInstance.ofTimeWindows`,
  `RAPPInstance.mem_jobInstants_ofTimeWindows_iff`, `RAPPInstance.sum_ite_biUnion_eq_card`.
- **Directed RAPP flow network**: `RAPPVertex`, `RAPPVertex.equivSum`, `RAPPHom`, `rappCap`,
  `rappCap_nonneg`, `rappCap_pos`, `rappNetwork`.
- **Arrow-sum and flow-conservation identities**: `rappHom_sum_in_sink`, `rappHom_sum_out_sink`,
  `rappHom_sum_in_job`, `rappHom_sum_out_job`, `rappHom_sum_in_instant`, `rappHom_sum_out_instant`,
  `arrowSum_rappCap_source`, `rappFlow_val_eq_sum_sourceToJob`,
  `rappFlow_val_eq_sum_instantToSink`, `rappFlow_job_conservation`,
  `rappFlow_instant_conservation`, `rappFlow_val_le_sum_dur`.
- **Total edge-flow identity and display discrepancy**: `sum_all_edges_rappFlow_eq_three_mul_val`,
  `exists_rapp_all_edges_sum_counterexample`.
- **RAPP feasibility and Hall-type cut condition**: `RAPPFeasible`,
  `isMaximum_of_val_eq_sum_dur`, `rappFeasible_iff_exists_maxFlow_eq`,
  `rappFeasible_iff_capacity_eq`, `rappFeasible_iff_maxFlow_eq_sourceOutCap`,
  `sourceToJob_eq_intDur_of_val_eq`, `not_rappFeasible_of_card_biUnion_lt`.
- **Continuous 1-team APP-to-RAPP relaxation**: `APPInstance.toRAPPInstance`,
  `APPInstance.toRAPPInstance_restrict`, `APPFeasible.toRAPPFeasible_one`,
  `not_appFeasible_one_of_not_rappFeasible`, `appMinTeams_one_eq_top_of_not_rappFeasible`.

## Source correspondence

Corresponds to Section 5.3.4 (`sec:CMSLCPmodel_mincut`, `05_MSLCP.tex`, lines 173–219) of
`arXiv:2103.00454v1`:

- `05_MSLCP.tex`, lines 174–180 (single-team RAPP as a discrete preemptive relaxation of APP whose
  infeasibility implies APP infeasibility): `APPInstance.toRAPPInstance`,
  `APPInstance.toRAPPInstance_restrict`, `APPFeasible.toRAPPFeasible_one`,
  `not_appFeasible_one_of_not_rappFeasible`, `appMinTeams_one_eq_top_of_not_rappFeasible`.
- `05_MSLCP.tex`, lines 184–195 (`\paragraph{RAPP definition}`): `RAPPInstance`,
  `RAPPInstance.restrict`, `RAPPInstance.jobInstants`, `RAPPInstance.allInstants`,
  `windowInstants`, `mem_windowInstants_iff`, `RAPPInstance.ofTimeWindows`,
  `RAPPInstance.mem_jobInstants_ofTimeWindows_iff`.
- `05_MSLCP.tex`, lines 197–219 (`\paragraph{Step 1: find the maximum flow}`,
  Eq. `eq:cmslcp_intelligentcutgen_feasibilitycondition`, `fig:intelligentcutgen_flowgraphs`):
  `RAPPVertex`, `RAPPHom`, `rappCap`, `rappNetwork`, `RAPPFeasible`,
  `rappFeasible_iff_exists_maxFlow_eq`, `rappFeasible_iff_capacity_eq`,
  `rappFeasible_iff_maxFlow_eq_sourceOutCap`, `not_rappFeasible_of_card_biUnion_lt`.

## Formalization Notes

- Display `eq:cmslcp_intelligentcutgen_feasibilitycondition` (`05_MSLCP.tex`, line 215) writes the
  left-hand side of the feasibility condition as $\sum_{e \in E_G} f_e$ while stating in prose
  (lines 213–216) that RAPP is feasible if and only if the value of the maximum flow equals
  $\sum_{q \in Q} v_q = \sum_{e \in \{(s, v) \in E_G : v \in Q\}} c_e$. Because every path from $s$
  to $t$ in $G$ traverses three layers ($s \to Q \to P \to t$), flow conservation gives
  $\sum_{e \in E_G} f_e = 3\,\mathrm{val}(f)$ for every $s$–$t$ flow $f$
  (`sum_all_edges_rappFlow_eq_three_mul_val`). On a feasible one-job instance with $v_q = 1$,
  $\mathrm{val}(f) = 1 = \sum_{q \in Q} v_q$ whereas $\sum_{e \in E_G} f_e = 3 \ne 1$
  (`exists_rapp_all_edges_sum_counterexample`). `RAPPFeasible` formalizes the prose flow-value
  equality $\mathrm{val}(f) = \sum_{q \in Q} v_q$.
-/

public section

namespace Papers.arxiv_2103_00454

open Finset

/-! ### 1. RAPP problem data and discrete availability instants -/

/-- Discrete integer instants
$P_q = \{x \in \mathbb{N} : \lfloor r \rfloor \le x \le \lceil t \rceil\}$ associated with a
continuous release-deadline window $[r, t] \subseteq [0, \infty)$. -/
noncomputable def windowInstants (r t : ℝ) : Finset ℕ :=
  Finset.Icc ⌊r⌋₊ ⌈t⌉₊

theorem windowInstants_def (r t : ℝ) :
    windowInstants r t = Finset.Icc ⌊r⌋₊ ⌈t⌉₊ := by rfl

/-- When `0 ≤ r` and `r ≤ t`, membership in `windowInstants r t` coincides with the integer
floor-and-ceiling inequalities $\lfloor r \rfloor \le x \le \lceil t \rceil$. -/
theorem mem_windowInstants_iff {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) {x : ℕ} :
    x ∈ windowInstants r t ↔ ⌊r⌋ ≤ (x : ℤ) ∧ (x : ℤ) ≤ ⌈t⌉ := by
  rw [windowInstants_def, Finset.mem_Icc]
  have ht : 0 ≤ t := hr.trans hrt
  have hfl : (⌊r⌋₊ : ℤ) = ⌊r⌋ := Int.natCast_floor_eq_floor hr
  have hcl : (⌈t⌉₊ : ℤ) = ⌈t⌉ := Int.natCast_ceil_eq_ceil ht
  omega

/-- If `r + d ≤ t` with `0 ≤ r`, then `windowInstants r t` contains at least `d + 1` instants
(and in particular at least `d` instants). -/
theorem card_windowInstants_ge {r t : ℝ} {d : ℕ} (hr : 0 ≤ r) (hwin : r + (d : ℝ) ≤ t) :
    d + 1 ≤ (windowInstants r t).card := by
  rw [windowInstants_def, Nat.card_Icc]
  have hle : ⌊r⌋₊ + d ≤ ⌈t⌉₊ := by
    have h1 : (⌊r⌋₊ : ℝ) ≤ r := Nat.floor_le hr
    have h2 : t ≤ (⌈t⌉₊ : ℝ) := Nat.le_ceil t
    have h3 : ((⌊r⌋₊ + d : ℕ) : ℝ) ≤ (⌈t⌉₊ : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h3
  omega

/-- Problem data for the single-team *Relaxed Activity Planning Problem* (RAPP) over a finite job
type `Q`: discrete available instant sets `avail` ($P_q \subseteq \mathbb{N}$) and positive integer
durations `intDur` ($v_q \in \mathbb{N}$) with $v_q \le |P_q|$. -/
@[ext]
structure RAPPInstance (Q : Type*) [Fintype Q] where
  /-- Set of discrete instants $P_q \subseteq \mathbb{N}$ at which job $q$ is available. -/
  avail : Q → Finset ℕ
  /-- Positive integer duration $v_q \in \mathbb{N}$ of job $q$, in instants. -/
  intDur : Q → ℕ
  /-- Every job has strictly positive integer duration. -/
  hDurPos : ∀ q, 0 < intDur q
  /-- Each job's availability set contains at least as many instants as its duration. -/
  hAvailCard : ∀ q, intDur q ≤ (avail q).card

namespace RAPPInstance

section Basic

variable {Q : Type*} [Fintype Q] (inst : RAPPInstance Q)

/-- Restriction of a `RAPPInstance` to a finite subset of jobs `S : Finset Q`. -/
def restrict (S : Finset Q) : RAPPInstance S where
  avail q := inst.avail q.1
  intDur q := inst.intDur q.1
  hDurPos q := inst.hDurPos q.1
  hAvailCard q := inst.hAvailCard q.1

@[simp, grind =]
theorem restrict_avail (S : Finset Q) (q : S) :
    (inst.restrict S).avail q = inst.avail q.1 := by rfl

@[simp, grind =]
theorem restrict_intDur (S : Finset Q) (q : S) :
    (inst.restrict S).intDur q = inst.intDur q.1 := by rfl

/-- Set of discrete instants $P_q$ at which job `q` is available. -/
def jobInstants (q : Q) : Finset ℕ :=
  inst.avail q

theorem jobInstants_def (q : Q) : inst.jobInstants q = inst.avail q := by rfl

@[simp, grind =]
theorem restrict_jobInstants (S : Finset Q) (q : S) :
    (inst.restrict S).jobInstants q = inst.jobInstants q.1 := by rfl

/-- Set of all active discrete instants $P = \bigcup_{q \in Q} P_q$ at which at least one job in
`Q` is available. -/
def allInstants : Finset ℕ :=
  Finset.univ.biUnion inst.jobInstants

theorem allInstants_def :
    inst.allInstants = Finset.univ.biUnion inst.jobInstants := by rfl

@[simp, grind =]
theorem mem_allInstants_iff {x : ℕ} :
    x ∈ inst.allInstants ↔ ∃ q : Q, x ∈ inst.jobInstants q := by
  simp [allInstants_def]

/-- Every instant available to a job `q` belongs to `inst.allInstants`. -/
theorem subset_allInstants (q : Q) : inst.jobInstants q ⊆ inst.allInstants :=
  Finset.subset_biUnion_of_mem inst.jobInstants (Finset.mem_univ q)

@[simp, grind =]
theorem restrict_allInstants (S : Finset Q) :
    (inst.restrict S).allInstants = S.biUnion inst.jobInstants := by
  ext x
  simp [allInstants_def]

/-- Summing the indicator of membership in `S.biUnion inst.jobInstants` over all active instants
`inst.allInstants` yields the cardinality `((S.biUnion inst.jobInstants).card : ℝ)`. -/
theorem sum_ite_biUnion_eq_card (S : Finset Q) :
    (∑ p : inst.allInstants, if p.1 ∈ S.biUnion inst.jobInstants then (1 : ℝ) else 0) =
      ((S.biUnion inst.jobInstants).card : ℝ) := by
  have hsub : S.biUnion inst.jobInstants ⊆ inst.allInstants := fun x hx ↦ by
    obtain ⟨q, -, hqx⟩ := Finset.mem_biUnion.1 hx
    exact inst.subset_allInstants q hqx
  rw [Finset.sum_coe_sort inst.allInstants
      (fun x ↦ if x ∈ S.biUnion inst.jobInstants then (1 : ℝ) else 0),
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hsub,
    Finset.sum_const, nsmul_one]

/-- Canonical construction of a `RAPPInstance` from continuous release times `release`, deadline
times `deadline`, and positive integer durations `intDur` satisfying $0 \le r_q$ and
$r_q + v_q \le t_q$, setting
$P_q = \{x \in \mathbb{N} : \lfloor r_q \rfloor \le x \le \lceil t_q \rceil\}$. -/
noncomputable def ofTimeWindows (release deadline : Q → ℝ) (intDur : Q → ℕ)
    (hRel : ∀ q, 0 ≤ release q)
    (hWin : ∀ q, release q + (intDur q : ℝ) ≤ deadline q)
    (hDur : ∀ q, 0 < intDur q) : RAPPInstance Q where
  avail q := windowInstants (release q) (deadline q)
  intDur := intDur
  hDurPos := hDur
  hAvailCard q := Nat.le_of_succ_le (card_windowInstants_ge (hRel q) (hWin q))

@[simp, grind =]
theorem ofTimeWindows_avail (release deadline : Q → ℝ) (intDur : Q → ℕ)
    (hRel : ∀ q, 0 ≤ release q) (hWin : ∀ q, release q + (intDur q : ℝ) ≤ deadline q)
    (hDur : ∀ q, 0 < intDur q) (q : Q) :
    (ofTimeWindows release deadline intDur hRel hWin hDur).avail q =
      windowInstants (release q) (deadline q) := by rfl

@[simp, grind =]
theorem ofTimeWindows_jobInstants (release deadline : Q → ℝ) (intDur : Q → ℕ)
    (hRel : ∀ q, 0 ≤ release q) (hWin : ∀ q, release q + (intDur q : ℝ) ≤ deadline q)
    (hDur : ∀ q, 0 < intDur q) (q : Q) :
    (ofTimeWindows release deadline intDur hRel hWin hDur).jobInstants q =
      windowInstants (release q) (deadline q) := by rfl

@[simp, grind =]
theorem ofTimeWindows_intDur (release deadline : Q → ℝ) (intDur : Q → ℕ)
    (hRel : ∀ q, 0 ≤ release q) (hWin : ∀ q, release q + (intDur q : ℝ) ≤ deadline q)
    (hDur : ∀ q, 0 < intDur q) (q : Q) :
    (ofTimeWindows release deadline intDur hRel hWin hDur).intDur q = intDur q := by rfl

/-- Integer floor-and-ceiling characterization of `jobInstants` for any `RAPPInstance` built via
`ofTimeWindows`: $x \in P_q \iff \lfloor r_q \rfloor \le x \le \lceil t_q \rceil$. -/
theorem mem_jobInstants_ofTimeWindows_iff {release deadline : Q → ℝ} {intDur : Q → ℕ}
    {hRel : ∀ q, 0 ≤ release q} {hWin : ∀ q, release q + (intDur q : ℝ) ≤ deadline q}
    {hDur : ∀ q, 0 < intDur q} {q : Q} {x : ℕ} :
    x ∈ (ofTimeWindows release deadline intDur hRel hWin hDur).jobInstants q ↔
      ⌊release q⌋ ≤ (x : ℤ) ∧ (x : ℤ) ≤ ⌈deadline q⌉ := by
  have hrt : release q ≤ deadline q := by
    have hw := hWin q
    have hd : (0 : ℝ) ≤ (intDur q : ℝ) := Nat.cast_nonneg _
    linarith
  exact mem_windowInstants_iff (hRel q) hrt

end Basic

end RAPPInstance

/-! ### 2. Directed RAPP flow network on `TauCeti.Network` -/

/-- Vertices $N_G = \{s\} \sqcup Q \sqcup P \sqcup \{t\}$ of the bipartite RAPP flow graph $G$. -/
inductive RAPPVertex (Q P : Type*)
  | source : RAPPVertex Q P
  | job (q : Q) : RAPPVertex Q P
  | instant (p : P) : RAPPVertex Q P
  | sink : RAPPVertex Q P
  deriving DecidableEq

namespace RAPPVertex

/-- Equivalence between `RAPPVertex Q P` and `(Unit ⊕ Q) ⊕ (P ⊕ Unit)`, providing canonical
`Fintype` enumeration. -/
def equivSum (Q P : Type*) : RAPPVertex Q P ≃ (Unit ⊕ Q) ⊕ (P ⊕ Unit) where
  toFun | .source => .inl (.inl ()) | .job q => .inl (.inr q)
        | .instant p => .inr (.inl p) | .sink => .inr (.inr ())
  invFun | .inl (.inl ()) => .source | .inl (.inr q) => .job q
         | .inr (.inl p) => .instant p | .inr (.inr ()) => .sink
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with ((⟨⟩ | q) | (p | ⟨⟩)) <;> rfl

/-- Finite enumeration of `RAPPVertex Q P` when `Q` and `P` are finite. -/
instance instFintype {Q P : Type*} [Fintype Q] [Fintype P] : Fintype (RAPPVertex Q P) :=
  Fintype.ofEquiv ((Unit ⊕ Q) ⊕ (P ⊕ Unit)) (equivSum Q P).symm

end RAPPVertex

/-- Directed edges $E_G$ of the RAPP flow graph $G$: source-to-job edges $(s, q)$, job-to-instant
availability edges $(q, p)$ for $p \in P_q$, and instant-to-sink edges $(p, t)$. -/
inductive RAPPHom {Q : Type*} [Fintype Q] (inst : RAPPInstance Q) :
    RAPPVertex Q inst.allInstants → RAPPVertex Q inst.allInstants → Type _
  | sourceToJob (q : Q) : RAPPHom inst .source (.job q)
  | jobToInstant (q : Q) (p : inst.allInstants) (hp : p.1 ∈ inst.jobInstants q) :
      RAPPHom inst (.job q) (.instant p)
  | instantToSink (p : inst.allInstants) : RAPPHom inst (.instant p) .sink

namespace RAPPHom

section Instances

variable {Q : Type*} [Fintype Q] (inst : RAPPInstance Q)

/-- At most one directed edge exists between any two vertices of `G`. -/
instance instSubsingleton (u v : RAPPVertex Q inst.allInstants) :
    Subsingleton (RAPPHom inst u v) :=
  ⟨fun a b ↦ by cases a <;> cases b <;> rfl⟩

/-- Decidable equality on arrows between any two vertices of `G`. -/
instance instDecidableEq (u v : RAPPVertex Q inst.allInstants) :
    DecidableEq (RAPPHom inst u v) :=
  fun a b ↦ isTrue (Subsingleton.elim a b)

/-- Explicit finite enumeration of `RAPPHom inst u v` by endpoint pattern matching. -/
noncomputable instance instFintype (u v : RAPPVertex Q inst.allInstants) :
    Fintype (RAPPHom inst u v) := by
  classical
  exact match u, v with
  | .source, .job q => ⟨{.sourceToJob q}, fun e ↦ by cases e; simp⟩
  | .job q, .instant p =>
      if hp : p.1 ∈ inst.jobInstants q then ⟨{.jobToInstant q p hp}, fun e ↦ by cases e; simp⟩
      else ⟨∅, fun e ↦ by cases e; exact absurd ‹_› hp⟩
  | .instant p, .sink => ⟨{.instantToSink p}, fun e ↦ by cases e; simp⟩
  | .source, .source | .source, .instant _ | .source, .sink
  | .job _, .source | .job _, .job _ | .job _, .sink
  | .instant _, .source | .instant _, .job _ | .instant _, .instant _
  | .sink, .source | .sink, .job _ | .sink, .instant _ | .sink, .sink => ⟨∅, fun e ↦ by cases e⟩

end Instances

end RAPPHom

/-- Edge capacities $c_e$ on the RAPP flow graph $G$: capacity $v_q$ on $(s, q)$ and unit capacity
$1$ on $(q, p)$ and $(p, t)$. -/
def rappCap {Q : Type*} [Fintype Q] (inst : RAPPInstance Q) :
    TauCeti.Assignment (RAPPHom inst) ℝ
  | _, _, .sourceToJob q => (inst.intDur q : ℝ)
  | _, _, .jobToInstant _ _ _ => 1
  | _, _, .instantToSink _ => 1

@[simp, grind =]
theorem rappCap_sourceToJob {Q : Type*} [Fintype Q] (inst : RAPPInstance Q) (q : Q) :
    rappCap inst (.sourceToJob q) = (inst.intDur q : ℝ) := by rfl

@[simp, grind =]
theorem rappCap_jobToInstant {Q : Type*} [Fintype Q] (inst : RAPPInstance Q) (q : Q)
    (p : inst.allInstants) (hp : p.1 ∈ inst.jobInstants q) :
    rappCap inst (.jobToInstant q p hp) = 1 := by rfl

@[simp, grind =]
theorem rappCap_instantToSink {Q : Type*} [Fintype Q] (inst : RAPPInstance Q)
    (p : inst.allInstants) : rappCap inst (.instantToSink p) = 1 := by rfl

/-- All edge capacities of the RAPP flow network are nonnegative. -/
theorem rappCap_nonneg {Q : Type*} [Fintype Q] (inst : RAPPInstance Q) :
    0 ≤ rappCap inst := fun _ _ e ↦ by
  cases e <;> first | exact Nat.cast_nonneg _ | exact zero_le_one

/-- Every edge of the RAPP flow network has strictly positive capacity. -/
theorem rappCap_pos {Q : Type*} [Fintype Q] (inst : RAPPInstance Q)
    {u v : RAPPVertex Q inst.allInstants} (e : RAPPHom inst u v) :
    0 < rappCap inst e := by
  cases e with
  | sourceToJob q => exact Nat.cast_pos.mpr (inst.hDurPos q)
  | jobToInstant _ _ _ | instantToSink _ => exact zero_lt_one

/-- The directed RAPP flow network $G = (N_G, E_G)$ as an ordinary `TauCeti.Network` with zero
lower bounds and upper bounds `rappCap inst`. -/
@[expose]
def rappNetwork {Q : Type*} [Fintype Q] (inst : RAPPInstance Q) :
    TauCeti.Network ℝ (RAPPVertex Q inst.allInstants) :=
  TauCeti.Network.ofCapacity (RAPPHom inst) (rappCap inst) (fun e ↦ rappCap_nonneg inst _ _ e)

@[simp]
theorem rappNetwork_Hom {Q : Type*} [Fintype Q] (inst : RAPPInstance Q) :
    (rappNetwork inst).Hom = RAPPHom inst := by rfl

@[simp]
theorem rappNetwork_upper {Q : Type*} [Fintype Q] (inst : RAPPInstance Q)
    {u v : RAPPVertex Q inst.allInstants} (e : RAPPHom inst u v) :
    (rappNetwork inst).upper e = rappCap inst e := by rfl

@[simp]
theorem rappNetwork_lower {Q : Type*} [Fintype Q] (inst : RAPPInstance Q)
    {u v : RAPPVertex Q inst.allInstants} (e : RAPPHom inst u v) :
    (rappNetwork inst).lower e = 0 := by rfl

/-! ### 3. Arrow-sum identities, flow conservation, and total edge-sum discrepancy -/

section FlowSums

variable {Q : Type*} [Fintype Q] (inst : RAPPInstance Q)

private lemma sum_hom_source_job {M : Type*} [AddCommMonoid M] {q : Q}
    (g : TauCeti.Assignment (RAPPHom inst) M) :
    (∑ e : RAPPHom inst .source (.job q), g e) = g (.sourceToJob q) :=
  Fintype.sum_eq_single (RAPPHom.sourceToJob q) fun e he ↦
    absurd (Subsingleton.elim e (RAPPHom.sourceToJob q)) he

private lemma sum_hom_job_instant {M : Type*} [AddCommMonoid M] {q : Q} {p : inst.allInstants}
    (g : TauCeti.Assignment (RAPPHom inst) M) :
    (∑ e : RAPPHom inst (.job q) (.instant p), g e) =
      if hp : p.1 ∈ inst.jobInstants q then g (.jobToInstant q p hp) else 0 := by
  split_ifs with hp
  · exact Fintype.sum_eq_single (RAPPHom.jobToInstant q p hp) fun e he ↦
      absurd (Subsingleton.elim e (RAPPHom.jobToInstant q p hp)) he
  · exact Finset.sum_eq_zero fun e _ ↦ by cases e with | jobToInstant _ _ hp' => exact absurd hp' hp

private lemma sum_hom_instant_sink {M : Type*} [AddCommMonoid M] {p : inst.allInstants}
    (g : TauCeti.Assignment (RAPPHom inst) M) :
    (∑ e : RAPPHom inst (.instant p) .sink, g e) = g (.instantToSink p) :=
  Fintype.sum_eq_single (RAPPHom.instantToSink p) fun e he ↦
    absurd (Subsingleton.elim e (RAPPHom.instantToSink p)) he

private lemma sum_rappVertex {M : Type*} [AddCommMonoid M]
    (h : RAPPVertex Q inst.allInstants → M) :
    (∑ v : RAPPVertex Q inst.allInstants, h v) =
      h .source + (∑ q : Q, h (.job q)) +
        (∑ p : inst.allInstants, h (.instant p)) + h .sink := by
  rw [← (RAPPVertex.equivSum Q inst.allInstants).symm.sum_comp h]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, RAPPVertex.equivSum, Equiv.coe_fn_symm_mk]
  abel

private lemma sum_out_source {M : Type*} [AddCommMonoid M]
    (g : TauCeti.Assignment (RAPPHom inst) M) :
    (∑ w : RAPPVertex Q inst.allInstants, ∑ e : RAPPHom inst .source w, g e) =
      ∑ q : Q, g (.sourceToJob q) := by
  rw [sum_rappVertex]
  have h1 : (∑ e : RAPPHom inst .source .source, g e) = 0 := Finset.sum_eq_zero fun e _ ↦ by cases e
  have h2 : (∑ p : inst.allInstants, ∑ e : RAPPHom inst .source (.instant p), g e) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun e _ ↦ by cases e
  have h3 : (∑ e : RAPPHom inst .source .sink, g e) = 0 := Finset.sum_eq_zero fun e _ ↦ by cases e
  simp only [h1, h2, h3, sum_hom_source_job, zero_add, add_zero]

private lemma sum_in_source {M : Type*} [AddCommMonoid M]
    (g : TauCeti.Assignment (RAPPHom inst) M) :
    (∑ w : RAPPVertex Q inst.allInstants, ∑ e : RAPPHom inst w .source, g e) = 0 :=
  Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun e _ ↦ by cases e

/-- Total incoming assignment weight into `.sink` across all RAPP arrows equals the sum over
instant-to-sink arcs `(p, t)`. -/
theorem rappHom_sum_in_sink {M : Type*} [AddCommMonoid M]
    (g : TauCeti.Assignment (RAPPHom inst) M) :
    (∑ w : RAPPVertex Q inst.allInstants, ∑ e : RAPPHom inst w .sink, g e) =
      ∑ p : inst.allInstants, g (.instantToSink p) := by
  rw [sum_rappVertex]
  have h1 : (∑ e : RAPPHom inst .source .sink, g e) = 0 := Finset.sum_eq_zero fun e _ ↦ by cases e
  have h2 : (∑ q : Q, ∑ e : RAPPHom inst (.job q) .sink, g e) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun e _ ↦ by cases e
  have h3 : (∑ e : RAPPHom inst .sink .sink, g e) = 0 := Finset.sum_eq_zero fun e _ ↦ by cases e
  simp only [h1, h2, h3, sum_hom_instant_sink, zero_add, add_zero]

/-- No RAPP arrow leaves `.sink`, so any outgoing assignment sum from `.sink` vanishes. -/
theorem rappHom_sum_out_sink {M : Type*} [AddCommMonoid M]
    (g : TauCeti.Assignment (RAPPHom inst) M) :
    (∑ w : RAPPVertex Q inst.allInstants, ∑ e : RAPPHom inst .sink w, g e) = 0 :=
  Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun e _ ↦ by cases e

/-- Total incoming assignment weight into `.job q` equals the single source-to-job value
`g (.sourceToJob q)`. -/
theorem rappHom_sum_in_job {M : Type*} [AddCommMonoid M]
    (g : TauCeti.Assignment (RAPPHom inst) M) (q : Q) :
    (∑ w : RAPPVertex Q inst.allInstants, ∑ e : RAPPHom inst w (.job q), g e) =
      g (.sourceToJob q) := by
  rw [sum_rappVertex]
  have h2 : (∑ q' : Q, ∑ e : RAPPHom inst (.job q') (.job q), g e) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun e _ ↦ by cases e
  have h3 : (∑ p : inst.allInstants, ∑ e : RAPPHom inst (.instant p) (.job q), g e) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun e _ ↦ by cases e
  have h4 : (∑ e : RAPPHom inst .sink (.job q), g e) = 0 := Finset.sum_eq_zero fun e _ ↦ by cases e
  simp only [sum_hom_source_job, h2, h3, h4, add_zero]

/-- Total outgoing assignment weight from `.job q` equals the sum over available instants
`p ∈ inst.jobInstants q` of `g (.jobToInstant q p hp)`. -/
theorem rappHom_sum_out_job {M : Type*} [AddCommMonoid M]
    (g : TauCeti.Assignment (RAPPHom inst) M) (q : Q) :
    (∑ w : RAPPVertex Q inst.allInstants, ∑ e : RAPPHom inst (.job q) w, g e) =
      ∑ p : inst.allInstants,
        if hp : p.1 ∈ inst.jobInstants q then g (.jobToInstant q p hp) else 0 := by
  rw [sum_rappVertex]
  have h1 : (∑ e : RAPPHom inst (.job q) .source, g e) = 0 :=
    Finset.sum_eq_zero fun e _ ↦ by cases e
  have h2 : (∑ q' : Q, ∑ e : RAPPHom inst (.job q) (.job q'), g e) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun e _ ↦ by cases e
  have h4 : (∑ e : RAPPHom inst (.job q) .sink, g e) = 0 := Finset.sum_eq_zero fun e _ ↦ by cases e
  simp only [h1, h2, h4, sum_hom_job_instant, zero_add, add_zero]

/-- Total incoming assignment weight into `.instant p` equals the sum over jobs `q` available at
`p` of `g (.jobToInstant q p hp)`. -/
theorem rappHom_sum_in_instant {M : Type*} [AddCommMonoid M]
    (g : TauCeti.Assignment (RAPPHom inst) M) (p : inst.allInstants) :
    (∑ w : RAPPVertex Q inst.allInstants, ∑ e : RAPPHom inst w (.instant p), g e) =
      ∑ q : Q, if hp : p.1 ∈ inst.jobInstants q then g (.jobToInstant q p hp) else 0 := by
  rw [sum_rappVertex]
  have h1 : (∑ e : RAPPHom inst .source (.instant p), g e) = 0 :=
    Finset.sum_eq_zero fun e _ ↦ by cases e
  have h3 : (∑ p' : inst.allInstants, ∑ e : RAPPHom inst (.instant p') (.instant p), g e) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun e _ ↦ by cases e
  have h4 : (∑ e : RAPPHom inst .sink (.instant p), g e) = 0 :=
    Finset.sum_eq_zero fun e _ ↦ by cases e
  simp only [h1, h3, h4, sum_hom_job_instant, zero_add, add_zero]

/-- Total outgoing assignment weight from `.instant p` equals the single instant-to-sink value
`g (.instantToSink p)`. -/
theorem rappHom_sum_out_instant {M : Type*} [AddCommMonoid M]
    (g : TauCeti.Assignment (RAPPHom inst) M) (p : inst.allInstants) :
    (∑ w : RAPPVertex Q inst.allInstants, ∑ e : RAPPHom inst (.instant p) w, g e) =
      g (.instantToSink p) := by
  rw [sum_rappVertex]
  have h1 : (∑ e : RAPPHom inst (.instant p) .source, g e) = 0 :=
    Finset.sum_eq_zero fun e _ ↦ by cases e
  have h2 : (∑ q : Q, ∑ e : RAPPHom inst (.instant p) (.job q), g e) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun e _ ↦ by cases e
  have h3 : (∑ p' : inst.allInstants, ∑ e : RAPPHom inst (.instant p) (.instant p'), g e) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun e _ ↦ by cases e
  simp only [h1, h2, h3, sum_hom_instant_sink, zero_add]

/-- The total capacity of all outgoing edges from the source `s` in the RAPP flow network equals
the sum of all job durations $\sum_{q \in Q} v_q$. -/
theorem arrowSum_rappCap_source [DecidableEq (RAPPVertex Q inst.allInstants)] :
    TauCeti.arrowSum (rappCap inst) {.source} {.source}ᶜ =
      ∑ q : Q, (inst.intDur q : ℝ) := by
  rw [TauCeti.arrowSum_def, Finset.sum_singleton]
  have hs : (∑ e : RAPPHom inst .source .source, rappCap inst e) = 0 :=
    Finset.sum_eq_zero fun e _ ↦ by cases e
  have hcompl := Finset.sum_add_sum_compl {.source}
    (fun w : RAPPVertex Q inst.allInstants ↦ ∑ e : RAPPHom inst .source w, rappCap inst e)
  rw [Finset.sum_singleton, hs, zero_add] at hcompl
  rw [hcompl, sum_out_source]; rfl

/-- Flow conservation at `.source`: the value of any RAPP $s$–$t$ flow equals the sum of flow
values on the source-to-job arcs $(s, q)$. -/
theorem rappFlow_val_eq_sum_sourceToJob
    (f : TauCeti.Flow (rappCap inst) .source .sink) :
    f.val = ∑ q : Q, f.toFun (.sourceToJob q) := by
  have hs := f.toBoundedFlow.excessAt_source
  rw [TauCeti.excessAt_def, sum_in_source, sum_out_source, zero_sub, neg_inj] at hs
  exact hs.symm

/-- Flow conservation at `.sink`: the value of any RAPP $s$–$t$ flow equals the sum of flow values
on the instant-to-sink arcs $(p, t)$. -/
theorem rappFlow_val_eq_sum_instantToSink
    (f : TauCeti.Flow (rappCap inst) .source .sink) :
    f.val = ∑ p : inst.allInstants, f.toFun (.instantToSink p) := by
  rw [TauCeti.BoundedFlow.val_def, TauCeti.excessAt_def,
    rappHom_sum_in_sink, rappHom_sum_out_sink, sub_zero]

/-- Flow conservation at a job vertex `.job q`: the flow entering from `.source` equals the total
flow leaving to available instants $p \in P_q$. -/
theorem rappFlow_job_conservation
    (f : TauCeti.Flow (rappCap inst) .source .sink) (q : Q) :
    f.toFun (.sourceToJob q) =
      ∑ p : inst.allInstants,
        if hp : p.1 ∈ inst.jobInstants q then f.toFun (.jobToInstant q p hp) else 0 := by
  have hc := f.conserve (.job q) (by rintro ⟨⟩) (by rintro ⟨⟩)
  rwa [TauCeti.excessAt_def, rappHom_sum_in_job, rappHom_sum_out_job, sub_eq_zero] at hc

/-- Flow conservation at an instant vertex `.instant p`: the total flow entering from jobs $q$
with $p \in P_q$ equals the flow leaving to `.sink`. -/
theorem rappFlow_instant_conservation
    (f : TauCeti.Flow (rappCap inst) .source .sink) (p : inst.allInstants) :
    (∑ q : Q, if hp : p.1 ∈ inst.jobInstants q then f.toFun (.jobToInstant q p hp) else 0) =
      f.toFun (.instantToSink p) := by
  have hc := f.conserve (.instant p) (by rintro ⟨⟩) (by rintro ⟨⟩)
  rwa [TauCeti.excessAt_def, rappHom_sum_in_instant, rappHom_sum_out_instant, sub_eq_zero] at hc

/-- Every $s$–$t$ flow in the RAPP network has value at most $\sum_{q \in Q} v_q$. -/
theorem rappFlow_val_le_sum_dur
    (f : TauCeti.Flow (rappCap inst) .source .sink) :
    f.val ≤ ∑ q : Q, (inst.intDur q : ℝ) := by
  rw [rappFlow_val_eq_sum_sourceToJob]
  exact Finset.sum_le_sum fun q _ ↦ f.le_upper (.sourceToJob q)

/-- **Three-layer total edge-flow identity.** Because every path from $s$ to $t$ in $G$ traverses
exact layers $s \to Q \to P \to t$, the sum of $f_e$ over *all* directed edges $e \in E_G$ equals
$3\,\mathrm{val}(f)$ for every $s$–$t$ flow $f$. -/
theorem sum_all_edges_rappFlow_eq_three_mul_val
    (f : TauCeti.Flow (rappCap inst) .source .sink) :
    TauCeti.arrowSum f.toFun Finset.univ Finset.univ = 3 * f.val := by
  rw [TauCeti.arrowSum_def, sum_rappVertex, sum_out_source, rappHom_sum_out_sink, add_zero]
  have hjobs : (∑ q : Q, ∑ w : RAPPVertex Q inst.allInstants,
      ∑ e : RAPPHom inst (.job q) w, f.toFun e) = f.val := by
    simp_rw [rappHom_sum_out_job, ← rappFlow_job_conservation inst f]
    exact (rappFlow_val_eq_sum_sourceToJob inst f).symm
  have hinst : (∑ p : inst.allInstants, ∑ w : RAPPVertex Q inst.allInstants,
      ∑ e : RAPPHom inst (.instant p) w, f.toFun e) = f.val := by
    simp_rw [rappHom_sum_out_instant]
    exact (rappFlow_val_eq_sum_instantToSink inst f).symm
  rw [← rappFlow_val_eq_sum_sourceToJob inst f, hjobs, hinst]; ring

end FlowSums

/-! ### 4. RAPP feasibility, maximum-flow characterizations, and Hall cut infeasibility -/

/-- A single-team `RAPPInstance` is *feasible* when the RAPP flow network admits an ordinary
$s$–$t$ flow whose value equals the sum of all job durations $\sum_{q \in Q} v_q$. -/
def RAPPFeasible {Q : Type*} [Fintype Q] (inst : RAPPInstance Q) : Prop :=
  ∃ f : TauCeti.Flow (rappCap inst) .source .sink, f.val = ∑ q : Q, (inst.intDur q : ℝ)

theorem rappFeasible_def {Q : Type*} [Fintype Q] (inst : RAPPInstance Q) :
    RAPPFeasible inst ↔
      ∃ f : TauCeti.Flow (rappCap inst) .source .sink, f.val = ∑ q : Q, (inst.intDur q : ℝ) := by
  rfl

/-- Any $s$–$t$ flow achieving total job duration $\sum_{q \in Q} v_q$ is automatically a maximum
flow, because $\sum_{q \in Q} v_q$ is the capacity of the source cut $\{s\}$. -/
theorem isMaximum_of_val_eq_sum_dur {Q : Type*} [Fintype Q] {inst : RAPPInstance Q}
    {f : TauCeti.Flow (rappCap inst) .source .sink}
    (hf : f.val = ∑ q : Q, (inst.intDur q : ℝ)) : f.IsMaximum :=
  TauCeti.Flow.isMaximum_iff.2 fun g ↦ hf ▸ rappFlow_val_le_sum_dur inst g

/-- RAPP is feasible if and only if there exists a *maximum* $s$–$t$ flow of value
$\sum_{q \in Q} v_q$. -/
theorem rappFeasible_iff_exists_maxFlow_eq {Q : Type*} [Fintype Q] (inst : RAPPInstance Q) :
    RAPPFeasible inst ↔
      ∃ f : TauCeti.Flow (rappCap inst) .source .sink,
        f.IsMaximum ∧ f.val = ∑ q : Q, (inst.intDur q : ℝ) :=
  ⟨fun h ↦ ⟨h.choose, isMaximum_of_val_eq_sum_dur h.choose_spec, h.choose_spec⟩,
   fun h ↦ ⟨h.choose, h.choose_spec.2⟩⟩

/-- RAPP is feasible if and only if *every* maximum $s$–$t$ flow has value equal to
$\sum_{q \in Q} v_q$ (and equivalently to the total outgoing capacity from `.source`). -/
theorem rappFeasible_iff_capacity_eq {Q : Type*} [Fintype Q] (inst : RAPPInstance Q) :
    RAPPFeasible inst ↔
      ∀ f : TauCeti.Flow (rappCap inst) .source .sink,
        f.IsMaximum → f.val = ∑ q : Q, (inst.intDur q : ℝ) := by
  refine ⟨fun ⟨g, hg⟩ f hf ↦
    le_antisymm (rappFlow_val_le_sum_dur inst f) (hg ▸ TauCeti.Flow.isMaximum_iff.1 hf g),
    fun h ↦ ?_⟩
  obtain ⟨f, hf⟩ :=
    TauCeti.Flow.exists_isMaximum (s := .source) (t := .sink) (rappCap_nonneg inst)
  exact ⟨f, h f hf⟩

/-- Equivalence of `RAPPFeasible` with saturation of the outgoing source cut capacity by every
maximum flow, matching the right-hand equality of
`eq:cmslcp_intelligentcutgen_feasibilitycondition`. -/
theorem rappFeasible_iff_maxFlow_eq_sourceOutCap {Q : Type*} [Fintype Q]
    (inst : RAPPInstance Q) [DecidableEq (RAPPVertex Q inst.allInstants)] :
    RAPPFeasible inst ↔
      ∀ f : TauCeti.Flow (rappCap inst) .source .sink,
        f.IsMaximum → f.val = TauCeti.arrowSum (rappCap inst) {.source} {.source}ᶜ := by
  rw [rappFeasible_iff_capacity_eq, arrowSum_rappCap_source]

/-- If a flow achieves total job duration $\sum_{q \in Q} v_q$, then every source-to-job arc
$(s, q)$ is saturated: $f(s, q) = v_q$. -/
theorem sourceToJob_eq_intDur_of_val_eq {Q : Type*} [Fintype Q] {inst : RAPPInstance Q}
    {f : TauCeti.Flow (rappCap inst) .source .sink}
    (hf : f.val = ∑ q : Q, (inst.intDur q : ℝ)) (q : Q) :
    f.toFun (.sourceToJob q) = (inst.intDur q : ℝ) := by
  rw [rappFlow_val_eq_sum_sourceToJob] at hf
  have hsub : (∑ q' : Q, ((inst.intDur q' : ℝ) - f.toFun (.sourceToJob q'))) = 0 := by
    rw [Finset.sum_sub_distrib, hf, sub_self]
  have hnn : ∀ q' ∈ (Finset.univ : Finset Q),
      0 ≤ (inst.intDur q' : ℝ) - f.toFun (.sourceToJob q') :=
    fun q' _ ↦ sub_nonneg.mpr (f.le_upper (.sourceToJob q'))
  linarith [(Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsub q (Finset.mem_univ q)]

/-- Concrete witness for the display discrepancy in
`eq:cmslcp_intelligentcutgen_feasibilitycondition`: there exists a one-job `RAPPInstance` with
$v_0 = 1$ and window $[0, 1]$ that is RAPP-feasible (`f.val = 1 = ∑ v_q`), yet every feasible
witness flow `f` satisfies $\sum_{e \in E_G} f_e = 3 \ne \sum_{q \in Q} v_q$. -/
theorem exists_rapp_all_edges_sum_counterexample :
    ∃ (inst : RAPPInstance (Fin 1)) (f : TauCeti.Flow (rappCap inst) .source .sink),
      f.IsMaximum ∧
      f.val = ∑ q : Fin 1, (inst.intDur q : ℝ) ∧
      TauCeti.arrowSum f.toFun Finset.univ Finset.univ = 3 ∧
      TauCeti.arrowSum f.toFun Finset.univ Finset.univ ≠
        ∑ q : Fin 1, (inst.intDur q : ℝ) := by
  let inst : RAPPInstance (Fin 1) :=
    RAPPInstance.ofTimeWindows (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1)
      (fun _ ↦ le_rfl) (fun _ ↦ by norm_num) (fun _ ↦ Nat.zero_lt_one)
  have hmem0 : (0 : ℕ) ∈ inst.jobInstants 0 := by simp [inst, windowInstants]
  let p0 : inst.allInstants := ⟨0, inst.subset_allInstants 0 hmem0⟩
  let toFun : TauCeti.Assignment (RAPPHom inst) ℝ := fun _ _ e ↦
    match e with
    | .sourceToJob _ => 1
    | .jobToInstant _ p _ => if p = p0 then 1 else 0
    | .instantToSink p => if p = p0 then 1 else 0
  have hIcc : toFun ∈ Set.Icc 0 (rappCap inst) := by
    refine ⟨fun _ _ e ↦ ?_, fun _ _ e ↦ ?_⟩
    · cases e <;> dsimp [toFun]
      · exact zero_le_one
      all_goals split_ifs <;> norm_num
    · cases e <;> dsimp [toFun, rappCap, inst]
      · simp
      all_goals split_ifs <;> norm_num
  have hcons : ∀ v : RAPPVertex (Fin 1) inst.allInstants,
      v ≠ .source → v ≠ .sink → TauCeti.excessAt toFun v = 0 := by
    intro v hvs hvt
    cases v with
    | source => exact absurd rfl hvs
    | sink => exact absurd rfl hvt
    | job q =>
      obtain rfl : q = 0 := Subsingleton.elim q 0
      rw [TauCeti.excessAt_def, rappHom_sum_in_job, rappHom_sum_out_job,
        Fintype.sum_eq_single p0]
      · simp [toFun, p0, hmem0]
      · intro p hpne; split_ifs <;> simp [toFun, hpne]
    | instant p =>
      rw [TauCeti.excessAt_def, rappHom_sum_in_instant, rappHom_sum_out_instant,
        Fintype.sum_unique]
      by_cases hp : p = p0
      · subst hp; simp [toFun, p0, hmem0]
      · obtain ⟨q, hq⟩ := (RAPPInstance.mem_allInstants_iff inst).1 p.2
        simp [toFun, hp, Subsingleton.elim q 0 ▸ hq]
  have hex_sink : 0 ≤ TauCeti.excessAt toFun .sink := by
    rw [TauCeti.excessAt_def, rappHom_sum_in_sink, rappHom_sum_out_sink, sub_zero]
    exact Finset.sum_nonneg fun _ _ ↦ by dsimp [toFun]; split_ifs <;> norm_num
  let f : TauCeti.Flow (rappCap inst) .source .sink := ⟨⟨toFun, hIcc, hcons⟩, hex_sink⟩
  have hfval : f.val = 1 := by rw [rappFlow_val_eq_sum_sourceToJob, Fintype.sum_unique]
  have hsumdur : (∑ q : Fin 1, (inst.intDur q : ℝ)) = 1 := by simp [inst]
  have hfmax : f.IsMaximum := isMaximum_of_val_eq_sum_dur (hfval.trans hsumdur.symm)
  have hallsum : TauCeti.arrowSum f.toFun Finset.univ Finset.univ = 3 := by
    rw [sum_all_edges_rappFlow_eq_three_mul_val, hfval, mul_one]
  exact ⟨inst, f, hfmax, hfval.trans hsumdur.symm, hallsum, by rw [hallsum, hsumdur]; norm_num⟩

section HallCut

private noncomputable def hallCutVertices {Q : Type*} [Fintype Q]
    (inst : RAPPInstance Q) (S : Finset Q) :
    Finset (RAPPVertex Q inst.allInstants) := by
  classical
  exact Finset.univ.filter fun v ↦
    match v with
    | .source => True | .job q => q ∈ S
    | .instant p => p.1 ∈ S.biUnion inst.jobInstants | .sink => False

private lemma mem_hallCutVertices_iff {Q : Type*} [Fintype Q]
    (inst : RAPPInstance Q) (S : Finset Q) (v : RAPPVertex Q inst.allInstants) :
    v ∈ hallCutVertices inst S ↔
      match v with
      | .source => True | .job q => q ∈ S
      | .instant p => p.1 ∈ S.biUnion inst.jobInstants | .sink => False := by
  classical
  simp [hallCutVertices]

private lemma not_rappFeasible_of_card_biUnion_lt_aux {Q : Type*} [Fintype Q]
    (inst : RAPPInstance Q) (S : Finset Q)
    (hS : (S.biUnion inst.jobInstants).card < ∑ q ∈ S, inst.intDur q) :
    ¬ RAPPFeasible inst := by
  classical
  rintro ⟨f, hf⟩
  let cutA : TauCeti.Assignment (RAPPHom inst) ℝ := fun u w e ↦
    if u ∈ hallCutVertices inst S ∧ w ∉ hallCutVertices inst S then rappCap inst e else 0
  have hs : RAPPVertex.source ∈ hallCutVertices inst S :=
    (mem_hallCutVertices_iff inst S .source).2 trivial
  have ht : RAPPVertex.sink ∉ hallCutVertices inst S :=
    fun h ↦ (mem_hallCutVertices_iff inst S .sink).1 h
  have hle := f.val_le_arrowSum hs ht
  have hcap : TauCeti.arrowSum (rappCap inst) (hallCutVertices inst S) (hallCutVertices inst S)ᶜ =
      (∑ q ∈ Sᶜ, (inst.intDur q : ℝ)) + ((S.biUnion inst.jobInstants).card : ℝ) := by
    rw [TauCeti.arrowSum_eq_sum_ite]
    simp only [Finset.mem_compl]
    change (∑ u : RAPPVertex Q inst.allInstants,
      ∑ w : RAPPVertex Q inst.allInstants, ∑ e : RAPPHom inst u w, cutA e) = _
    rw [sum_rappVertex, sum_out_source inst cutA, rappHom_sum_out_sink inst cutA, add_zero]
    have hsrc : (∑ q : Q, cutA (.sourceToJob q)) = ∑ q ∈ Sᶜ, (inst.intDur q : ℝ) := by
      have hsq : ∀ q : Q, cutA (.sourceToJob q) = if q ∉ S then (inst.intDur q : ℝ) else 0 :=
        fun q ↦ by simp [cutA, mem_hallCutVertices_iff]
      simp_rw [hsq, ← Finset.sum_filter]; congr 1; ext q; simp
    have hjobs : (∑ q : Q, ∑ w : RAPPVertex Q inst.allInstants,
        ∑ e : RAPPHom inst (.job q) w, cutA e) = 0 :=
      Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun e _ ↦ by
        cases e with
        | jobToInstant q p hp =>
          dsimp [cutA]; split_ifs with h
          · exact absurd ((mem_hallCutVertices_iff inst S (.instant p)).2
              (Finset.mem_biUnion.2 ⟨q, (mem_hallCutVertices_iff inst S (.job q)).1 h.1, hp⟩)) h.2
          · rfl
    have hinst : (∑ p : inst.allInstants, ∑ w : RAPPVertex Q inst.allInstants,
        ∑ e : RAPPHom inst (.instant p) w, cutA e) =
        ((S.biUnion inst.jobInstants).card : ℝ) := by
      simp_rw [rappHom_sum_out_instant inst cutA]
      have hp1 : ∀ p : inst.allInstants,
          cutA (.instantToSink p) = if p.1 ∈ S.biUnion inst.jobInstants then (1 : ℝ) else 0 :=
        fun p ↦ by simp [cutA, mem_hallCutVertices_iff]
      simp_rw [hp1]
      exact inst.sum_ite_biUnion_eq_card S
    rw [hsrc, hjobs, hinst, add_zero]
  rw [hcap, hf] at hle
  have hsplit : (∑ q : Q, (inst.intDur q : ℝ)) =
      (∑ q ∈ S, (inst.intDur q : ℝ)) + ∑ q ∈ Sᶜ, (inst.intDur q : ℝ) := by
    rw [Finset.sum_add_sum_compl]
  have hltR : ((S.biUnion inst.jobInstants).card : ℝ) < ∑ q ∈ S, (inst.intDur q : ℝ) := by
    exact_mod_cast hS
  linarith

/-- **Hall-type cut infeasibility.** If a subset of jobs $S \subseteq Q$ has fewer available
discrete instants than its total required integer duration,
$|\bigcup_{q \in S} P_q| < \sum_{q \in S} v_q$, then neither the restricted instance
`inst.restrict S` nor the full instance `inst` is RAPP-feasible. -/
theorem not_rappFeasible_of_card_biUnion_lt {Q : Type*} [Fintype Q]
    {inst : RAPPInstance Q} {S : Finset Q}
    (hS : (S.biUnion inst.jobInstants).card < ∑ q ∈ S, inst.intDur q) :
    ¬ RAPPFeasible (inst.restrict S) ∧ ¬ RAPPFeasible inst := by
  refine ⟨?_, not_rappFeasible_of_card_biUnion_lt_aux inst S hS⟩
  have hS' : ((Finset.univ : Finset S).biUnion (inst.restrict S).jobInstants).card <
      ∑ q ∈ (Finset.univ : Finset S), (inst.restrict S).intDur q := by
    have hbi : (Finset.univ : Finset S).biUnion (inst.restrict S).jobInstants =
        S.biUnion inst.jobInstants := by ext x; simp
    have hsum : (∑ q : S, (inst.restrict S).intDur q) = ∑ x ∈ S, inst.intDur x :=
      Finset.sum_coe_sort S inst.intDur
    rwa [hbi, hsum]
  exact not_rappFeasible_of_card_biUnion_lt_aux (inst.restrict S) Finset.univ hS'

end HallCut

/-! ### 5. Continuous single-team APP-to-RAPP relaxation -/

section APPRelaxation

/-- Canonical single-team RAPP relaxation of an `APPInstance Q` with nonnegative release times
`hRel : ∀ q, 0 ≤ appInst.release q` and integer job durations `intDur : Q → ℕ` matching
`hDurEq : ∀ q, appInst.duration q = (intDur q : ℝ)`. -/
noncomputable def APPInstance.toRAPPInstance {Q : Type*} [Fintype Q]
    (appInst : APPInstance Q) (intDur : Q → ℕ)
    (hRel : ∀ q, 0 ≤ appInst.release q)
    (hDurEq : ∀ q, appInst.duration q = (intDur q : ℝ)) : RAPPInstance Q :=
  RAPPInstance.ofTimeWindows appInst.release appInst.deadline intDur hRel
    (fun q ↦ hDurEq q ▸ appInst.hWindow q)
    (fun q ↦ (Nat.cast_pos (α := ℝ)).1 (hDurEq q ▸ appInst.hDurPos q))

theorem APPInstance.toRAPPInstance_def {Q : Type*} [Fintype Q]
    (appInst : APPInstance Q) (intDur : Q → ℕ)
    (hRel : ∀ q, 0 ≤ appInst.release q)
    (hDurEq : ∀ q, appInst.duration q = (intDur q : ℝ)) :
    appInst.toRAPPInstance intDur hRel hDurEq =
      RAPPInstance.ofTimeWindows appInst.release appInst.deadline intDur hRel
        (fun q ↦ hDurEq q ▸ appInst.hWindow q)
        (fun q ↦ (Nat.cast_pos (α := ℝ)).1 (hDurEq q ▸ appInst.hDurPos q)) := by rfl

@[simp, grind =]
theorem APPInstance.toRAPPInstance_avail {Q : Type*} [Fintype Q]
    (appInst : APPInstance Q) (intDur : Q → ℕ)
    (hRel : ∀ q, 0 ≤ appInst.release q)
    (hDurEq : ∀ q, appInst.duration q = (intDur q : ℝ)) (q : Q) :
    (appInst.toRAPPInstance intDur hRel hDurEq).avail q =
      windowInstants (appInst.release q) (appInst.deadline q) := by rfl

@[simp, grind =]
theorem APPInstance.toRAPPInstance_jobInstants {Q : Type*} [Fintype Q]
    (appInst : APPInstance Q) (intDur : Q → ℕ)
    (hRel : ∀ q, 0 ≤ appInst.release q)
    (hDurEq : ∀ q, appInst.duration q = (intDur q : ℝ)) (q : Q) :
    (appInst.toRAPPInstance intDur hRel hDurEq).jobInstants q =
      windowInstants (appInst.release q) (appInst.deadline q) := by rfl

@[simp, grind =]
theorem APPInstance.toRAPPInstance_intDur {Q : Type*} [Fintype Q]
    (appInst : APPInstance Q) (intDur : Q → ℕ)
    (hRel : ∀ q, 0 ≤ appInst.release q)
    (hDurEq : ∀ q, appInst.duration q = (intDur q : ℝ)) (q : Q) :
    (appInst.toRAPPInstance intDur hRel hDurEq).intDur q = intDur q := by rfl

/-- Restricting `appInst.toRAPPInstance` to a finite subset of jobs `S : Finset Q` commutes with
`APPInstance.restrict`. -/
theorem APPInstance.toRAPPInstance_restrict {Q : Type*} [Fintype Q]
    (appInst : APPInstance Q) (intDur : Q → ℕ)
    (hRel : ∀ q, 0 ≤ appInst.release q)
    (hDurEq : ∀ q, appInst.duration q = (intDur q : ℝ)) (S : Finset Q) :
    (appInst.toRAPPInstance intDur hRel hDurEq).restrict S =
      (appInst.restrict S).toRAPPInstance (fun q ↦ intDur q.1)
        (fun q ↦ hRel q.1) (fun q ↦ hDurEq q.1) := by
  ext q x <;> rfl

private lemma disjoint_Ico_floor_of_add_le {s₁ s₂ : ℝ} {d₁ d₂ : ℕ}
    (hs₁ : 0 ≤ s₁) (hle : s₁ + (d₁ : ℝ) ≤ s₂) :
    Disjoint (Finset.Ico ⌊s₁⌋₊ (⌊s₁⌋₊ + d₁)) (Finset.Ico ⌊s₂⌋₊ (⌊s₂⌋₊ + d₂)) := by
  have hbound : ⌊s₁⌋₊ + d₁ ≤ ⌊s₂⌋₊ := by
    rw [← Nat.floor_add_natCast hs₁ d₁]
    exact Nat.floor_mono hle
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [Finset.mem_Ico] at hx₁ hx₂
  omega

/-- **Single-team APP-to-RAPP relaxation soundness.** Every continuous non-preemptive 1-team
schedule for `appInst` with nonnegative release times and integer durations induces a feasible
$s$–$t$ flow in the discrete preemptive relaxation `appInst.toRAPPInstance intDur hRel hDurEq`. -/
theorem APPFeasible.toRAPPFeasible_one {Q : Type*} [Fintype Q]
    {appInst : APPInstance Q} {intDur : Q → ℕ}
    {hRel : ∀ q, 0 ≤ appInst.release q}
    {hDurEq : ∀ q, appInst.duration q = (intDur q : ℝ)}
    (hFeas : APPFeasible appInst 1) :
    RAPPFeasible (appInst.toRAPPInstance intDur hRel hDurEq) := by
  classical
  obtain ⟨sched, hValid⟩ := (appFeasible_iff appInst 1).1 hFeas
  obtain ⟨hWin, hDisj⟩ := (isAPPValid_iff appInst sched).1 hValid
  set rapp := appInst.toRAPPInstance intDur hRel hDurEq
  let block : Q → Finset ℕ := fun q ↦ Finset.Ico ⌊sched.start q⌋₊ (⌊sched.start q⌋₊ + intDur q)
  have hStartGe : ∀ q : Q, appInst.release q ≤ sched.start q :=
    fun q ↦ ((Scheduling.isInTimeWindow_iff _ _ _ _).1 (hWin q)).1
  have hEndLe : ∀ q : Q, sched.start q + (intDur q : ℝ) ≤ appInst.deadline q := fun q ↦ by
    have he := ((Scheduling.isInTimeWindow_iff _ _ _ _).1 (hWin q)).2
    rwa [hDurEq q] at he
  have hStartNonneg : ∀ q : Q, 0 ≤ sched.start q := fun q ↦ (hRel q).trans (hStartGe q)
  have hsub : ∀ q : Q, block q ⊆ rapp.jobInstants q := fun q x hx ↦ by
    rw [Finset.mem_Ico] at hx
    simp only [rapp, APPInstance.toRAPPInstance_jobInstants, windowInstants_def, Finset.mem_Icc]
    refine ⟨(Nat.floor_mono (hStartGe q)).trans hx.1, ?_⟩
    have hxlt : (x : ℝ) < (⌈appInst.deadline q⌉₊ : ℝ) := by
      have hxR : (x : ℝ) < ((⌊sched.start q⌋₊ + intDur q : ℕ) : ℝ) := Nat.cast_lt.2 hx.2
      push_cast at hxR
      linarith [Nat.floor_le (hStartNonneg q), hEndLe q, Nat.le_ceil (appInst.deadline q)]
    exact (Nat.cast_lt.1 hxlt).le
  have hdisj_block : ∀ {q₁ q₂ : Q}, q₁ ≠ q₂ → Disjoint (block q₁) (block q₂) :=
    fun {q₁ q₂} hne ↦ by
      rcases hDisj q₁ q₂ hne (Subsingleton.elim (sched.team q₁) (sched.team q₂)) with h12 | h21
      · rw [hDurEq q₁] at h12
        exact disjoint_Ico_floor_of_add_le (hStartNonneg q₁) h12
      · rw [hDurEq q₂] at h21
        exact (disjoint_Ico_floor_of_add_le (hStartNonneg q₂) h21).symm
  let toFun : TauCeti.Assignment (RAPPHom rapp) ℝ := fun _ _ e ↦
    match e with
    | .sourceToJob q => (intDur q : ℝ)
    | .jobToInstant q p _ => if p.1 ∈ block q then 1 else 0
    | .instantToSink p => if ∃ q : Q, p.1 ∈ block q then 1 else 0
  have hIcc : toFun ∈ Set.Icc 0 (rappCap rapp) := by
    refine ⟨fun _ _ e ↦ ?_, fun _ _ e ↦ ?_⟩
    · cases e <;> dsimp [toFun]
      · exact Nat.cast_nonneg _
      all_goals split_ifs <;> norm_num
    · cases e <;> dsimp [toFun]
      · simp [rapp]
      all_goals split_ifs <;> simp
  have hcons : ∀ v : RAPPVertex Q rapp.allInstants,
      v ≠ .source → v ≠ .sink → TauCeti.excessAt toFun v = 0 := by
    intro v hvs hvt
    cases v with
    | source => exact absurd rfl hvs
    | sink => exact absurd rfl hvt
    | job q =>
      rw [TauCeti.excessAt_def, rappHom_sum_in_job, rappHom_sum_out_job, sub_eq_zero]
      have hterm : ∀ p : rapp.allInstants,
          (if hp : p.1 ∈ rapp.jobInstants q then toFun (.jobToInstant q p hp) else 0) =
            if p.1 ∈ block q then (1 : ℝ) else 0 := fun p ↦ by
        by_cases hbq : p.1 ∈ block q
        · have hp : p.1 ∈ rapp.jobInstants q := hsub q hbq
          simp [toFun, hp, hbq]
        · split_ifs <;> simp [toFun, hbq]
      simp_rw [hterm]
      have hsub_all : block q ⊆ rapp.allInstants := (hsub q).trans (rapp.subset_allInstants q)
      rw [Finset.sum_coe_sort rapp.allInstants (fun x ↦ if x ∈ block q then (1 : ℝ) else 0),
        ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hsub_all,
        Finset.sum_const, nsmul_one]
      simp [toFun, block]
    | instant p =>
      rw [TauCeti.excessAt_def, rappHom_sum_in_instant, rappHom_sum_out_instant, sub_eq_zero]
      have hterm : ∀ q : Q,
          (if hp : p.1 ∈ rapp.jobInstants q then toFun (.jobToInstant q p hp) else 0) =
            if p.1 ∈ block q then (1 : ℝ) else 0 := fun q ↦ by
        by_cases hbq : p.1 ∈ block q
        · have hp : p.1 ∈ rapp.jobInstants q := hsub q hbq
          simp [toFun, hp, hbq]
        · split_ifs <;> simp [toFun, hbq]
      simp_rw [hterm]
      dsimp [toFun]
      split_ifs with hex
      · obtain ⟨q₀, hq₀⟩ := hex
        rw [Fintype.sum_eq_single q₀]
        · simp [hq₀]
        · intro q hne
          have hnot : p.1 ∉ block q := Finset.disjoint_left.1 (hdisj_block hne.symm) hq₀
          simp [hnot]
      · push Not at hex
        exact Finset.sum_eq_zero fun q _ ↦ by simp [hex q]
  have hex_sink : 0 ≤ TauCeti.excessAt toFun .sink := by
    rw [TauCeti.excessAt_def, rappHom_sum_in_sink, rappHom_sum_out_sink, sub_zero]
    exact Finset.sum_nonneg fun _ _ ↦ by dsimp [toFun]; split_ifs <;> norm_num
  refine ⟨⟨⟨toFun, hIcc, hcons⟩, hex_sink⟩, ?_⟩
  rw [rappFlow_val_eq_sum_sourceToJob]
  simp [toFun, rapp]

/-- **Contrapositive single-team infeasibility transfer.** If the RAPP relaxation
`appInst.toRAPPInstance intDur hRel hDurEq` is infeasible, then `appInst` admits no valid
single-team continuous schedule (`¬ APPFeasible appInst 1`). -/
theorem not_appFeasible_one_of_not_rappFeasible {Q : Type*} [Fintype Q]
    {appInst : APPInstance Q} {intDur : Q → ℕ}
    {hRel : ∀ q, 0 ≤ appInst.release q}
    {hDurEq : ∀ q, appInst.duration q = (intDur q : ℝ)}
    (hInfeas : ¬ RAPPFeasible (appInst.toRAPPInstance intDur hRel hDurEq)) :
    ¬ APPFeasible appInst 1 :=
  fun hFeas ↦ hInfeas hFeas.toRAPPFeasible_one

/-- When the RAPP relaxation `appInst.toRAPPInstance intDur hRel hDurEq` is infeasible, the
single-team minimum team-count objective equals `⊤` (`appMinTeams appInst 1 = ⊤`). -/
theorem appMinTeams_one_eq_top_of_not_rappFeasible {Q : Type*} [Fintype Q]
    {appInst : APPInstance Q} {intDur : Q → ℕ}
    {hRel : ∀ q, 0 ≤ appInst.release q}
    {hDurEq : ∀ q, appInst.duration q = (intDur q : ℝ)}
    (hInfeas : ¬ RAPPFeasible (appInst.toRAPPInstance intDur hRel hDurEq)) :
    appMinTeams appInst 1 = ⊤ :=
  (appMinTeams_eq_top_iff appInst 1).2 (not_appFeasible_one_of_not_rappFeasible hInfeas)

end APPRelaxation

end Papers.arxiv_2103_00454
