module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ellen Cardinaels, Sem Borst, Johan S. H.
   van Leeuwaarden, "Power-of-two sampling in redundancy systems: the impact of assignment
   constraints", arXiv:2111.05777, https://arxiv.org/abs/2111.05777. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05777.RingPolicy

import Mathlib.Basic.Countable.Defs

/-!
# Redundancy Cancel-on-Start Occupancy State Space and Product-Form Stationary Law

This module formalizes the Assign-to-Longest-Idle-Server (ALIS) occupancy state space, total job
count, compatible arrival rates, unnormalized product-form occupancy weights, summability across
the stability region, and stationary occupancy and queue-length `PMF`s and `Measure ℕ` for
parallel-server redundancy cancel-on-start (c.o.s.) systems (`arXiv:2111.05777v2`), verified under
standard Lean axioms.

## Main declarations

* `CosState`, `cosTotalJobs`, `idleListsOfLength`, `cosFiberFinset`, `cosLevelFinset`: feasible
  c.o.s. occupancy states $(c_1, \dots, c_{Q'}; u_1, \dots, u_L)$, total job count
  $Q' + (N - L)$, idle-server list enumerators, and finite level sets $\mathcal{S}_q$.
* `cosCompatArrivalRate`, `HasIncidentSupport`, `hasIncidentSupport_uniformPolicy`,
  `hasIncidentSupport_homRingPolicy`, `cosCompatArrivalRate_pos`: compatible arrival rate
  $\lambda_{\mathcal{C}(u_1, \dots, u_l)}$ and non-isolated server condition.
* `cosIdleWeight`, `cosUnnormWeight`, `summable_cosUnnormWeight`, `cosNormConst`,
  `cosOccupancyPMF`, `cosQueuePMF`, `cosQueueMeasure`,
  `cosQueuePMF_apply_toReal_eq_sum_cosLevelFinset`: product-form c.o.s. occupancy weights,
  summability, normalization constant $C'$, and stationary queue-length law.

## Source correspondence

Source file: `redundancy_systems_light_traffic_arxiv.tex`
(`arXiv:2111.05777v2`):

* Subsection 4.2 (`\label{eq:stat_distr_cos}`, lines 445–460, 512): `CosState`,
  `cosCompatArrivalRate`, `HasIncidentSupport`, `cosIdleWeight`, `cosUnnormWeight`,
  `summable_cosUnnormWeight`, `cosNormConst`, `cosOccupancyPMF`, `cosOccupancyPMF_empty_toReal`.
* Appendix D (`\label{app:cos}`, lines 740–749): `cosTotalJobs`,
  `CosState.idle_length_add_two_le`, `cosLevelFinset`, `cosQueuePMF`, `cosQueueMeasure`,
  `cosQueuePMF_apply_toReal_eq_sum_cosLevelFinset`, `sum_cosFiberFinset_cosUnnormWeight`.

## Formalization Notes

None in this module (see `Papers/arxiv_2111_05777/FourServerCos.lean` for the four-server closed
forms).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace Papers.arxiv_2111_05777

/-! ### Feasible Cancel-on-Start Occupancy States and Finite Level Fibers -/

section StateSpace

/-- Feasible occupancy state $(c_1, \dots, c_{Q'}; u_1, \dots, u_L)$ of an $N$-server redundancy
cancel-on-start (c.o.s.) system with Assign-to-Longest-Idle-Server (ALIS) tie-breaking: `waiting`
lists the $Q'$ waiting job types in FCFS order, `idle` lists the $L$ distinct idle servers ordered
from longest-idle to most-recently-idle, and `compatible` ensures that no waiting job can be
served by any currently idle server. -/
@[ext]
structure CosState (N : ℕ) : Type where
  /-- Waiting job types $(c_1, \dots, c_{Q'})$ ordered from oldest to newest. -/
  waiting : List (ServerPair N)
  /-- Idle servers $(u_1, \dots, u_L)$ ordered from longest-idle to most-recently-idle. -/
  idle : List (Fin N)
  /-- Distinctness of the listed idle servers. -/
  idle_nodup : idle.Nodup
  /-- Feasibility constraint: no waiting job is compatible with any idle server. -/
  compatible : Disjoint (coveredServers waiting) idle.toFinset

instance instDecidableEqCosState (N : ℕ) : DecidableEq (CosState N) := fun a b ↦
  decidable_of_iff (a.waiting = b.waiting ∧ a.idle = b.idle) (by simp [CosState.ext_iff])

instance instCountableCosState (N : ℕ) : Countable (CosState N) :=
  Function.Injective.countable (f := fun s : CosState N ↦ (s.waiting, s.idle))
    (fun _ _ h ↦ CosState.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2)

/-- Reference c.o.s. occupancy state with zero waiting jobs and zero idle servers (all $N$ servers
busy). -/
def CosState.empty (N : ℕ) : CosState N := ⟨[], [], List.nodup_nil, by simp⟩

/-- Definitional unfolding of `CosState.empty`. -/
theorem CosState.empty_def (N : ℕ) :
    CosState.empty N = ⟨[], [], List.nodup_nil, by simp⟩ := by rfl

@[simp, grind =]
theorem CosState.empty_waiting (N : ℕ) : (CosState.empty N).waiting = [] := by rfl

@[simp, grind =]
theorem CosState.empty_idle (N : ℕ) : (CosState.empty N).idle = [] := by rfl

/-- Characterization of disjointness between `coveredServers c` and a server set $U$. -/
theorem disjoint_coveredServers_iff {N : ℕ} {c : List (ServerPair N)} {U : Finset (Fin N)} :
    Disjoint (coveredServers c) U ↔ ∀ e ∈ c, Disjoint (pairServers e) U := by
  simp only [Finset.disjoint_left, mem_coveredServers_iff]
  exact ⟨fun h e he v hv ↦ h ⟨e, he, hv⟩, fun h v ⟨e, he, hv⟩ ↦ h e he hv⟩

/-- Every waiting job in a `CosState N` is disjoint from the set of idle servers. -/
theorem CosState.disjoint_pairServers_idle {N : ℕ} (s : CosState N) {e : ServerPair N}
    (he : e ∈ s.waiting) : Disjoint (pairServers e) s.idle.toFinset :=
  disjoint_coveredServers_iff.mp s.compatible e he

/-- An $N$-server c.o.s. state has at most $N$ idle servers. -/
theorem CosState.idle_length_le {N : ℕ} (s : CosState N) : s.idle.length ≤ N := by
  calc s.idle.length = s.idle.toFinset.card := (List.toFinset_card_of_nodup s.idle_nodup).symm
    _ ≤ Fintype.card (Fin N) := Finset.card_le_univ _
    _ = N := Fintype.card_fin N

/-- When at least one job is waiting, at least two servers are busy, so `s.idle.length + 2 ≤ N`. -/
theorem CosState.idle_length_add_two_le {N : ℕ} (s : CosState N) (hw : s.waiting ≠ []) :
    s.idle.length + 2 ≤ N := by
  have h2 : 2 ≤ (coveredServers s.waiting).card := two_le_card_coveredServers hw
  have hcard : (coveredServers s.waiting).card + s.idle.toFinset.card ≤ N := by
    rw [← Finset.card_union_of_disjoint s.compatible]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
  have hidle : s.idle.toFinset.card = s.idle.length := List.toFinset_card_of_nodup s.idle_nodup
  omega

/-- Total number of jobs $Q' + (N - L)$ present in the system (waiting plus in service) in state
`s`. -/
def cosTotalJobs {N : ℕ} (s : CosState N) : ℕ := s.waiting.length + (N - s.idle.length)

/-- Definitional unfolding of `cosTotalJobs`. -/
theorem cosTotalJobs_def {N : ℕ} (s : CosState N) :
    cosTotalJobs s = s.waiting.length + (N - s.idle.length) := by rfl

@[simp, grind =]
theorem cosTotalJobs_mk_nil {N : ℕ} (u : List (Fin N)) (hu : u.Nodup)
    (hc : Disjoint (coveredServers ([] : List (ServerPair N))) u.toFinset) :
    cosTotalJobs ⟨[], u, hu, hc⟩ = N - u.length := by simp [cosTotalJobs]

@[simp, grind =]
theorem cosTotalJobs_empty (N : ℕ) : cosTotalJobs (CosState.empty N) = N := by
  simp [CosState.empty, cosTotalJobs]

/-- Any c.o.s. state with at least one waiting job has at least $3$ total jobs in the system. -/
theorem CosState.three_le_cosTotalJobs_of_waiting_ne_nil {N : ℕ} (s : CosState N)
    (hw : s.waiting ≠ []) : 3 ≤ cosTotalJobs s := by
  have hlen : 1 ≤ s.waiting.length := List.length_pos_iff.mpr hw
  have hidle : s.idle.length + 2 ≤ N := s.idle_length_add_two_le hw
  rw [cosTotalJobs_def]; omega

/-- Any c.o.s. state with fewer than $3$ total jobs has no waiting jobs. -/
theorem CosState.waiting_eq_nil_of_cosTotalJobs_lt_three {N : ℕ} (s : CosState N)
    (hq : cosTotalJobs s < 3) : s.waiting = [] := by
  by_contra hw; exact absurd (s.three_le_cosTotalJobs_of_waiting_ne_nil hw) (by omega)

/-- Enumerates all duplicate-free idle-server lists of length $L$ in `Fin N`. -/
def idleListsOfLength (N : ℕ) : ℕ → Finset (List (Fin N))
  | 0 => {[]}
  | L + 1 =>
    (idleListsOfLength N L).biUnion fun u ↦
      ((Finset.univ : Finset (Fin N)).filter fun v ↦ v ∉ u).image fun v ↦ v :: u

@[simp, grind =]
theorem idleListsOfLength_zero (N : ℕ) : idleListsOfLength N 0 = {[]} := by rfl

/-- Step recurrence for `idleListsOfLength`. -/
theorem idleListsOfLength_succ (N L : ℕ) :
    idleListsOfLength N (L + 1) =
      (idleListsOfLength N L).biUnion fun u ↦
        ((Finset.univ : Finset (Fin N)).filter fun v ↦ v ∉ u).image fun v ↦ v :: u := by rfl

@[simp, grind =]
theorem mem_idleListsOfLength {N L : ℕ} {u : List (Fin N)} :
    u ∈ idleListsOfLength N L ↔ u.Nodup ∧ u.length = L := by
  induction L generalizing u with
  | zero =>
    simp only [idleListsOfLength_zero, Finset.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h ↦ ⟨h ▸ List.nodup_nil, h⟩, fun h ↦ h.2⟩
  | succ L ih =>
    rw [idleListsOfLength_succ, Finset.mem_biUnion]
    constructor
    · rintro ⟨tl, htl, hu⟩
      rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
      obtain ⟨htl_nd, htl_len⟩ := ih.mp htl
      exact ⟨List.nodup_cons.mpr ⟨(Finset.mem_filter.mp hv).2, htl_nd⟩, by simp [htl_len]⟩
    · rintro ⟨hnd, hlen⟩
      rcases u with _ | ⟨v, tl⟩
      · simp at hlen
      · rw [List.nodup_cons] at hnd
        exact ⟨tl, ih.mpr ⟨hnd.2, by simpa using hlen⟩,
          Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hnd.1⟩, rfl⟩⟩

private def allIdleLists (N : ℕ) : Finset (List (Fin N)) :=
  (Finset.range (N + 1)).biUnion (idleListsOfLength N)

private lemma mem_allIdleLists {N : ℕ} {u : List (Fin N)} :
    u ∈ allIdleLists N ↔ u.Nodup := by
  rw [allIdleLists, Finset.mem_biUnion]
  refine ⟨fun ⟨_, _, hu⟩ ↦ (mem_idleListsOfLength.mp hu).1, fun hnd ↦ ?_⟩
  have hle : u.length ≤ N :=
    (List.toFinset_card_of_nodup hnd).symm.trans_le
      ((Finset.card_le_univ _).trans_eq (Fintype.card_fin N))
  exact ⟨u.length, Finset.mem_range.mpr (Nat.lt_succ_of_le hle),
    mem_idleListsOfLength.mpr ⟨hnd, rfl⟩⟩

/-- Finite set of length-$m$ waiting-job tuples whose server pairs are disjoint from $U$. -/
def compatWaitingTupleFinset (N m : ℕ) (U : Finset (Fin N)) :
    Finset (Fin m → ServerPair N) :=
  Fintype.piFinset fun _ : Fin m ↦
    Finset.univ.filter fun e : ServerPair N ↦ Disjoint (pairServers e) U

/-- Definitional unfolding of `compatWaitingTupleFinset`. -/
theorem compatWaitingTupleFinset_def (N m : ℕ) (U : Finset (Fin N)) :
    compatWaitingTupleFinset N m U =
      Fintype.piFinset fun _ : Fin m ↦
        Finset.univ.filter fun e : ServerPair N ↦ Disjoint (pairServers e) U := by rfl

@[simp, grind =]
theorem mem_compatWaitingTupleFinset {N m : ℕ} {U : Finset (Fin N)}
    {c : Fin m → ServerPair N} :
    c ∈ compatWaitingTupleFinset N m U ↔ ∀ i : Fin m, Disjoint (pairServers (c i)) U := by
  simp [compatWaitingTupleFinset, Fintype.mem_piFinset]

/-- Any tuple in `compatWaitingTupleFinset N m U` yields a waiting list disjoint from $U$. -/
theorem disjoint_coveredServers_ofFn_of_mem {N m : ℕ} {U : Finset (Fin N)}
    {c : Fin m → ServerPair N} (hc : c ∈ compatWaitingTupleFinset N m U) :
    Disjoint (coveredServers (List.ofFn c)) U := by
  rw [disjoint_coveredServers_iff]
  intro e he
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
  exact mem_compatWaitingTupleFinset.mp hc i

/-- Finite set of all `CosState N` states with `s.waiting.length = m` and `s.idle = u`. -/
def cosFiberFinset (N m : ℕ) (u : List (Fin N)) (hu : u.Nodup) : Finset (CosState N) :=
  (compatWaitingTupleFinset N m u.toFinset).attach.image fun c ↦
    ⟨List.ofFn c.1, u, hu, disjoint_coveredServers_ofFn_of_mem c.2⟩

/-- Definitional unfolding of `cosFiberFinset`. -/
theorem cosFiberFinset_def (N m : ℕ) (u : List (Fin N)) (hu : u.Nodup) :
    cosFiberFinset N m u hu =
      (compatWaitingTupleFinset N m u.toFinset).attach.image fun c ↦
        ⟨List.ofFn c.1, u, hu, disjoint_coveredServers_ofFn_of_mem c.2⟩ := by rfl

@[simp, grind =]
theorem mem_cosFiberFinset {N m : ℕ} {u : List (Fin N)} {hu : u.Nodup} {s : CosState N} :
    s ∈ cosFiberFinset N m u hu ↔ s.waiting.length = m ∧ s.idle = u := by
  rw [cosFiberFinset_def, Finset.mem_image]
  refine ⟨fun ⟨_, _, hs⟩ ↦ hs ▸ ⟨List.length_ofFn, rfl⟩, fun ⟨hlen, hsu⟩ ↦ ?_⟩
  subst hsu
  let c : Fin m → ServerPair N := fun i ↦ s.waiting[i.val]'(hlen ▸ i.isLt)
  have hc : c ∈ compatWaitingTupleFinset N m s.idle.toFinset :=
    mem_compatWaitingTupleFinset.mpr fun _ ↦ s.disjoint_pairServers_idle (List.getElem_mem _)
  refine ⟨⟨c, hc⟩, Finset.mem_attach _ _, CosState.ext ?_ rfl⟩
  exact List.ext_getElem (by simp [hlen]) fun _ _ _ ↦ by simp [c]

/-- Finite level set $\mathcal{S}_q$ of all feasible c.o.s. occupancy states in `CosState N` with
`cosTotalJobs s = q`. -/
def cosLevelFinset (N q : ℕ) : Finset (CosState N) :=
  ((Finset.range (N + 1)).filter fun L ↦ N - L ≤ q).biUnion fun L ↦
    (idleListsOfLength N L).attach.biUnion fun u ↦
      cosFiberFinset N (q - (N - L)) u.1 (mem_idleListsOfLength.mp u.2).1

/-- Definitional unfolding of `cosLevelFinset`. -/
theorem cosLevelFinset_def (N q : ℕ) :
    cosLevelFinset N q =
      ((Finset.range (N + 1)).filter fun L ↦ N - L ≤ q).biUnion fun L ↦
        (idleListsOfLength N L).attach.biUnion fun u ↦
          cosFiberFinset N (q - (N - L)) u.1 (mem_idleListsOfLength.mp u.2).1 := by rfl

@[simp, grind =]
theorem mem_cosLevelFinset {N q : ℕ} {s : CosState N} :
    s ∈ cosLevelFinset N q ↔ cosTotalJobs s = q := by
  rw [cosLevelFinset_def]
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, Finset.mem_attach, true_and,
    Subtype.exists, mem_idleListsOfLength, mem_cosFiberFinset]
  refine ⟨fun ⟨L, ⟨_, hNL⟩, u, ⟨_, huL⟩, hw, hsu⟩ ↦ by rw [cosTotalJobs_def, hw, hsu, huL]; omega,
    fun hq ↦ ?_⟩
  rw [cosTotalJobs_def] at hq
  exact ⟨s.idle.length, ⟨Nat.lt_succ_of_le s.idle_length_le, by omega⟩, s.idle,
    ⟨s.idle_nodup, rfl⟩, by omega, rfl⟩

/-- Finiteness of the fiber `{s : CosState N // cosTotalJobs s = q}` at every queue level $q$. -/
instance instFiniteCosTotalJobsFiber (N q : ℕ) :
    Finite {s : CosState N // cosTotalJobs s = q} :=
  Finite.of_injective
    (fun x : {s : CosState N // cosTotalJobs s = q} ↦
      (⟨x.1, mem_cosLevelFinset.mpr x.2⟩ : {s : CosState N // s ∈ cosLevelFinset N q}))
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

/-- Partition of a sum over `cosLevelFinset N q` by idle-server count $L$ and ordered idle list
$u$. -/
theorem sum_cosLevelFinset_eq_sum_idleListsOfLength (N q : ℕ) (f : CosState N → ℝ) :
    ∑ s ∈ cosLevelFinset N q, f s =
      ∑ L ∈ (Finset.range (N + 1)).filter (fun L ↦ N - L ≤ q),
        ∑ u ∈ (idleListsOfLength N L).attach,
          ∑ s ∈ cosFiberFinset N (q - (N - L)) u.1 (mem_idleListsOfLength.mp u.2).1, f s := by
  rw [cosLevelFinset_def, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun L _ ↦ Finset.sum_biUnion fun u₁ _ u₂ _ hne ↦ ?_
    rw [Function.onFun, Finset.disjoint_left]
    intro s hs₁ hs₂
    exact hne (Subtype.ext ((mem_cosFiberFinset.mp hs₁).2.symm.trans (mem_cosFiberFinset.mp hs₂).2))
  · intro L₁ _ L₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro s hs₁ hs₂
    simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists,
      mem_cosFiberFinset] at hs₁ hs₂
    obtain ⟨u₁, hu₁, _, rfl⟩ := hs₁
    obtain ⟨u₂, hu₂, _, heq⟩ := hs₂
    exact hne ((mem_idleListsOfLength.mp hu₁).2.symm.trans
      (heq ▸ (mem_idleListsOfLength.mp hu₂).2))

end StateSpace

/-! ### Compatible Idle-Server Arrival Rate and Non-Isolated Server Condition -/

section ArrivalRates

/-- Total arrival rate $\lambda_{\mathcal{C}(U)} = N\lambda \sum_{e : e \cap U \ne \emptyset} P(e)$
of jobs compatible with at least one server in $U \subseteq \{0, \dots, N - 1\}$. -/
noncomputable def cosCompatArrivalRate (N : ℕ) (lam : ℝ) (P : ServerPair N → ℝ)
    (U : Finset (Fin N)) : ℝ :=
  (N : ℝ) * lam *
    ∑ e ∈ Finset.univ.filter (fun e : ServerPair N ↦ ¬ Disjoint (pairServers e) U), P e

/-- Definitional unfolding of `cosCompatArrivalRate`. -/
theorem cosCompatArrivalRate_def (N : ℕ) (lam : ℝ) (P : ServerPair N → ℝ)
    (U : Finset (Fin N)) :
    cosCompatArrivalRate N lam P U =
      (N : ℝ) * lam *
        ∑ e ∈ Finset.univ.filter (fun e : ServerPair N ↦ ¬ Disjoint (pairServers e) U), P e := by
  rfl

@[simp, grind =]
theorem cosCompatArrivalRate_empty (N : ℕ) (lam : ℝ) (P : ServerPair N → ℝ) :
    cosCompatArrivalRate N lam P ∅ = 0 := by simp [cosCompatArrivalRate]

/-- Complement-edge formula for `cosCompatArrivalRate` under a probability distribution $P$. -/
theorem cosCompatArrivalRate_eq_sub_disjoint (N : ℕ) (lam : ℝ) {P : ServerPair N → ℝ}
    (hP : IsProbDist P) (U : Finset (Fin N)) :
    cosCompatArrivalRate N lam P U =
      (N : ℝ) * lam *
        (1 -
          ∑ e ∈ Finset.univ.filter (fun e : ServerPair N ↦ Disjoint (pairServers e) U), P e) := by
  rw [cosCompatArrivalRate_def]
  have hadd := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun e : ServerPair N ↦ Disjoint (pairServers e) U) P
  rw [hP.sum_eq_one] at hadd
  congr 1; linarith

/-- Whenever at most one server lies outside $U$ (`N ≤ U.card + 1`), every server pair intersects
$U$, so `cosCompatArrivalRate N lam P U = N * lam`. -/
theorem cosCompatArrivalRate_of_le_card_add_one {N : ℕ} (lam : ℝ) {P : ServerPair N → ℝ}
    (hP : IsProbDist P) {U : Finset (Fin N)} (hU : N ≤ U.card + 1) :
    cosCompatArrivalRate N lam P U = (N : ℝ) * lam := by
  rw [cosCompatArrivalRate_eq_sub_disjoint N lam hP U]
  have hempty : (Finset.univ.filter fun e : ServerPair N ↦ Disjoint (pairServers e) U) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro e _ hdisj
    have hcard := Finset.card_union_of_disjoint hdisj
    have hle : (pairServers e ∪ U).card ≤ N :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
    have he2 : (pairServers e).card = 2 := card_pairServers e
    omega
  rw [hempty, Finset.sum_empty, sub_zero, mul_one]

/-- When all $N$ servers are idle (`U = Finset.univ`), `cosCompatArrivalRate` equals $N\lambda$. -/
theorem cosCompatArrivalRate_univ (N : ℕ) (lam : ℝ) {P : ServerPair N → ℝ} (hP : IsProbDist P) :
    cosCompatArrivalRate N lam P Finset.univ = (N : ℝ) * lam :=
  cosCompatArrivalRate_of_le_card_add_one lam hP (by simp)

/-- Nonnegativity of `cosCompatArrivalRate` for nonnegative arrival rate and edge weights. -/
theorem cosCompatArrivalRate_nonneg (N : ℕ) {lam : ℝ} {P : ServerPair N → ℝ}
    (hlam : 0 ≤ lam) (hP : ∀ e, 0 ≤ P e) (U : Finset (Fin N)) :
    0 ≤ cosCompatArrivalRate N lam P U := by
  rw [cosCompatArrivalRate_def]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hlam) (Finset.sum_nonneg fun e _ ↦ hP e)

/-- Non-isolated server condition: every server $v \in \{0, \dots, N - 1\}$ belongs to at least one
supported server pair $e \in \mathcal{E}$. -/
def HasIncidentSupport {N : ℕ} (P : ServerPair N → ℝ) : Prop :=
  ∀ v : Fin N, ∃ e ∈ edgeSupport P, v ∈ pairServers e

/-- Definitional unfolding of `HasIncidentSupport`. -/
theorem hasIncidentSupport_def {N : ℕ} (P : ServerPair N → ℝ) :
    HasIncidentSupport P = (∀ v : Fin N, ∃ e ∈ edgeSupport P, v ∈ pairServers e) := by rfl

@[simp, grind =]
theorem hasIncidentSupport_iff {N : ℕ} {P : ServerPair N → ℝ} :
    HasIncidentSupport P ↔ ∀ v : Fin N, ∃ e ∈ edgeSupport P, v ∈ pairServers e := by rfl

/-- For $N \ge 2$ servers, `uniformPolicy N` satisfies `HasIncidentSupport`. -/
theorem hasIncidentSupport_uniformPolicy {N : ℕ} (hN : 2 ≤ N) :
    HasIncidentSupport (uniformPolicy N) := fun v ↦
  ⟨ringEdge hN v, by rw [edgeSupport_uniformPolicy hN]; exact Finset.mem_univ _, by simp⟩

/-- On $N \ge 3$ servers with $\varepsilon \in (0, 1)$, `hetRingPolicy N eps` satisfies
`HasIncidentSupport`. -/
theorem hasIncidentSupport_hetRingPolicy {N : ℕ} (hN : 3 ≤ N) {eps : ℝ}
    (heps : eps ∈ Set.Ioo (0 : ℝ) 1) : HasIncidentSupport (hetRingPolicy N eps) := fun v ↦
  ⟨ringEdge (by omega) v,
    by rw [edgeSupport_hetRingPolicy hN heps]; exact Finset.mem_image_of_mem _ (Finset.mem_univ v),
    by simp⟩

/-- For $N \ge 3$ servers, `homRingPolicy N` satisfies `HasIncidentSupport`. -/
theorem hasIncidentSupport_homRingPolicy {N : ℕ} (hN : 3 ≤ N) :
    HasIncidentSupport (homRingPolicy N) := by
  rw [homRingPolicy_def]
  exact hasIncidentSupport_hetRingPolicy hN ⟨by norm_num, by norm_num⟩

/-- Strict positivity of `cosCompatArrivalRate` on any nonempty server subset $U$ under
`HasIncidentSupport P`. -/
theorem cosCompatArrivalRate_pos {N : ℕ} {lam : ℝ} {P : ServerPair N → ℝ}
    (hlam : 0 < lam) (hP : ∀ e, 0 ≤ P e) (hInc : HasIncidentSupport P)
    {U : Finset (Fin N)} (hU : U.Nonempty) :
    0 < cosCompatArrivalRate N lam P U := by
  obtain ⟨v, hvU⟩ := hU
  obtain ⟨e₀, he₀_supp, hv_e₀⟩ := hInc v
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Fin.pos v
  have he₀_mem : e₀ ∈ Finset.univ.filter (fun e : ServerPair N ↦ ¬ Disjoint (pairServers e) U) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, Finset.not_disjoint_iff.mpr ⟨v, hv_e₀, hvU⟩⟩
  rw [cosCompatArrivalRate_def]
  exact mul_pos (mul_pos hN_pos hlam)
    (lt_of_lt_of_le (mem_edgeSupport_iff.mp he₀_supp)
      (Finset.single_le_sum (fun e _ ↦ hP e) he₀_mem))

end ArrivalRates

/-! ### Product-Form c.o.s. Occupancy Weights, Summability, and Queue-Length Law -/

section ProductFormCos

/-- Idle-server product factor
$\prod_{l=1}^{|u|} \frac{\mu}{\lambda_{\mathcal{C}(u_1, \dots, u_l)}}$ for an ordered idle-server
list `u`. -/
noncomputable def cosIdleWeight (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ)
    (u : List (Fin N)) : ℝ :=
  ∏ l : Fin u.length, mu / cosCompatArrivalRate N lam P (u.take (l.val + 1)).toFinset

/-- Definitional unfolding of `cosIdleWeight`. -/
theorem cosIdleWeight_def (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ) (u : List (Fin N)) :
    cosIdleWeight N lam mu P u =
      ∏ l : Fin u.length, mu / cosCompatArrivalRate N lam P (u.take (l.val + 1)).toFinset := by
  rfl

@[simp, grind =]
theorem cosIdleWeight_nil (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ) :
    cosIdleWeight N lam mu P [] = 1 := by simp [cosIdleWeight]

@[simp, grind =]
theorem cosIdleWeight_singleton (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ) (v : Fin N) :
    cosIdleWeight N lam mu P [v] = mu / cosCompatArrivalRate N lam P {v} := by
  rw [cosIdleWeight_def]; simp only [List.length_singleton]; rw [Fin.prod_univ_one]; simp

/-- Appending a newly idle server `v` multiplies `cosIdleWeight` by
`mu / cosCompatArrivalRate N lam P (u ++ [v]).toFinset`. -/
theorem cosIdleWeight_append_singleton (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ)
    (u : List (Fin N)) (v : Fin N) :
    cosIdleWeight N lam mu P (u ++ [v]) =
      cosIdleWeight N lam mu P u *
        (mu / cosCompatArrivalRate N lam P (u ++ [v]).toFinset) := by
  rw [cosIdleWeight_def, cosIdleWeight_def]
  have hlen : (u ++ [v]).length = u.length + 1 := by simp
  rw [← (finCongr hlen).symm.prod_comp
    (fun l : Fin (u ++ [v]).length ↦
      mu / cosCompatArrivalRate N lam P ((u ++ [v]).take (l.val + 1)).toFinset),
    Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun l _ ↦ ?_
    have hval : ((finCongr hlen).symm l.castSucc).val = l.val := rfl
    rw [hval, List.take_append_of_le_length (Nat.succ_le_of_lt l.isLt)]
  · have htake_last : (u ++ [v]).take (((finCongr hlen).symm (Fin.last u.length)).val + 1) =
        u ++ [v] := by simp [hlen]
    rw [htake_last]

/-- Nonnegativity of `cosIdleWeight` for nonnegative rates and edge weights. -/
theorem cosIdleWeight_nonneg {N : ℕ} {lam mu : ℝ} {P : ServerPair N → ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hP : ∀ e, 0 ≤ P e) (u : List (Fin N)) :
    0 ≤ cosIdleWeight N lam mu P u :=
  Finset.prod_nonneg fun _ _ ↦ div_nonneg hmu (cosCompatArrivalRate_nonneg N hlam hP _)

/-- Strict positivity of `cosIdleWeight` under `HasIncidentSupport P`. -/
theorem cosIdleWeight_pos {N : ℕ} {lam mu : ℝ} {P : ServerPair N → ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hP : ∀ e, 0 ≤ P e) (hInc : HasIncidentSupport P)
    (u : List (Fin N)) : 0 < cosIdleWeight N lam mu P u := by
  rw [cosIdleWeight_def]
  refine Finset.prod_pos fun l _ ↦ div_pos hmu (cosCompatArrivalRate_pos hlam hP hInc ?_)
  have hpos : 0 < u.length := Nat.zero_lt_of_lt l.isLt
  exact ⟨u[0]'hpos, List.mem_toFinset.mpr (List.mem_iff_getElem.mpr ⟨0, by simp, by simp⟩)⟩

/-- Unnormalized product-form occupancy weight
$w^{\mathrm{c.o.s.}}(c; u) = w^{\mathrm{c.o.c.}}(c) \cdot \prod_{l=1}^{|u|}
\frac{\mu}{\lambda_{\mathcal{C}(u_1, \dots, u_l)}}$ of a c.o.s. state `s`. -/
noncomputable def cosUnnormWeight (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ)
    (s : CosState N) : ℝ :=
  cocUnnormWeight N lam mu P s.waiting * cosIdleWeight N lam mu P s.idle

/-- Definitional unfolding of `cosUnnormWeight`. -/
theorem cosUnnormWeight_def (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ) (s : CosState N) :
    cosUnnormWeight N lam mu P s =
      cocUnnormWeight N lam mu P s.waiting * cosIdleWeight N lam mu P s.idle := by rfl

@[simp, grind =]
theorem cosUnnormWeight_empty (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ) :
    cosUnnormWeight N lam mu P (CosState.empty N) = 1 := by simp [CosState.empty, cosUnnormWeight]

@[simp, grind =]
theorem cosUnnormWeight_mk_nil (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ)
    (u : List (Fin N)) (hu : u.Nodup)
    (hc : Disjoint (coveredServers ([] : List (ServerPair N))) u.toFinset) :
    cosUnnormWeight N lam mu P ⟨[], u, hu, hc⟩ = cosIdleWeight N lam mu P u := by
  simp [cosUnnormWeight]

/-- Nonnegativity of `cosUnnormWeight` for nonnegative rates and edge weights. -/
theorem cosUnnormWeight_nonneg {N : ℕ} {lam mu : ℝ} {P : ServerPair N → ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hP : ∀ e, 0 ≤ P e) (s : CosState N) :
    0 ≤ cosUnnormWeight N lam mu P s :=
  mul_nonneg (cocUnnormWeight_nonneg hlam hmu hP s.waiting)
    (cosIdleWeight_nonneg hlam hmu hP s.idle)

/-- Restricted edge-weight function retaining only server pairs disjoint from an idle-server set
$U$. -/
noncomputable def compatWaitingPolicy {N : ℕ} (P : ServerPair N → ℝ) (U : Finset (Fin N))
    (e : ServerPair N) : ℝ :=
  if Disjoint (pairServers e) U then P e else 0

/-- Definitional unfolding of `compatWaitingPolicy`. -/
theorem compatWaitingPolicy_def {N : ℕ} (P : ServerPair N → ℝ) (U : Finset (Fin N)) :
    compatWaitingPolicy P U = fun e ↦ if Disjoint (pairServers e) U then P e else 0 := by rfl

@[simp, grind =]
theorem compatWaitingPolicy_apply {N : ℕ} (P : ServerPair N → ℝ) (U : Finset (Fin N))
    (e : ServerPair N) :
    compatWaitingPolicy P U e = if Disjoint (pairServers e) U then P e else 0 := by rfl

@[simp, grind =]
theorem compatWaitingPolicy_empty {N : ℕ} (P : ServerPair N → ℝ) :
    compatWaitingPolicy P ∅ = P := by ext e; simp [compatWaitingPolicy]

/-- Summing `cosUnnormWeight` over `cosFiberFinset N m u hu` factors into the restricted occupancy
polynomial `alphaCoeff N (compatWaitingPolicy P u.toFinset) m * (N * lam / mu) ^ m` times
`cosIdleWeight N lam mu P u`. -/
theorem sum_cosFiberFinset_cosUnnormWeight (N m : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ)
    (u : List (Fin N)) (hu : u.Nodup) :
    ∑ s ∈ cosFiberFinset N m u hu, cosUnnormWeight N lam mu P s =
      alphaCoeff N (compatWaitingPolicy P u.toFinset) m * ((N : ℝ) * lam / mu) ^ m *
        cosIdleWeight N lam mu P u := by
  rw [← sum_cocUnnormWeight_ofFn N lam mu (compatWaitingPolicy P u.toFinset) m,
    cosFiberFinset_def, Finset.sum_image]
  · rw [Finset.sum_mul]
    have hsub :
        (∑ c ∈ compatWaitingTupleFinset N m u.toFinset,
          cocUnnormWeight N lam mu (compatWaitingPolicy P u.toFinset) (List.ofFn c) *
            cosIdleWeight N lam mu P u) =
        ∑ c : Fin m → ServerPair N,
          cocUnnormWeight N lam mu (compatWaitingPolicy P u.toFinset) (List.ofFn c) *
            cosIdleWeight N lam mu P u := by
      refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ ?_
      rw [mem_compatWaitingTupleFinset, not_forall] at hc
      obtain ⟨j, hj⟩ := hc
      have hj' : j.val < (List.ofFn c).length := by simp
      have hzero : cocUnnormWeight N lam mu (compatWaitingPolicy P u.toFinset) (List.ofFn c) =
          0 := by
        rw [cocUnnormWeight_def]
        refine Finset.prod_eq_zero (Finset.mem_univ (⟨j.val, hj'⟩ : Fin (List.ofFn c).length)) ?_
        simp [hj]
      rw [hzero, zero_mul]
    rw [← hsub, ← Finset.sum_attach (compatWaitingTupleFinset N m u.toFinset)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [cosUnnormWeight_def]; congr 1
    rw [cocUnnormWeight_def, cocUnnormWeight_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    let j : Fin m := ⟨i.val, by simpa using i.isLt⟩
    have hget : (List.ofFn c.1).get i = c.1 j := by simp [j]
    have hdisj : Disjoint (pairServers (c.1 j)) u.toFinset := mem_compatWaitingTupleFinset.mp c.2 j
    rw [hget, compatWaitingPolicy_apply, ite_eq_left_iff.mpr fun h ↦ absurd hdisj h]
  · exact fun _ _ _ _ h ↦ Subtype.ext (List.ofFn_injective (congrArg CosState.waiting h))

/-- Under `IsProbDist P` and `IsCocStable N lam mu P`, the unnormalized c.o.s. occupancy weights
`cosUnnormWeight N lam mu P` are summable over `CosState N`. -/
theorem summable_cosUnnormWeight {N : ℕ} {lam mu : ℝ} {P : ServerPair N → ℝ}
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) :
    Summable (cosUnnormWeight N lam mu P) := by
  have hcoc := summable_cocUnnormWeight hP hStab
  let Bcoc : ℝ := ∑' c : List (ServerPair N), cocUnnormWeight N lam mu P c
  let Bidle : ℝ := ∑ u ∈ allIdleLists N, cosIdleWeight N lam mu P u
  refine summable_of_sum_le (c := Bcoc * Bidle)
    (cosUnnormWeight_nonneg hStab.lam_pos.le hStab.mu_pos.le hP.nonneg) fun F ↦ ?_
  let C : Finset (List (ServerPair N)) := F.image CosState.waiting
  let emb : CosState N → List (ServerPair N) × List (Fin N) := fun s ↦ (s.waiting, s.idle)
  have hemb_inj : Set.InjOn emb F := fun _ _ _ _ h ↦
    CosState.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2
  have hsub : F.image emb ⊆ C ×ˢ allIdleLists N := fun p hp ↦ by
    rcases Finset.mem_image.mp hp with ⟨s, hs, rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hs, mem_allIdleLists.mpr s.idle_nodup⟩
  have hnn : ∀ p : List (ServerPair N) × List (Fin N),
      0 ≤ cocUnnormWeight N lam mu P p.1 * cosIdleWeight N lam mu P p.2 := fun p ↦
    mul_nonneg (cocUnnormWeight_nonneg hStab.lam_pos.le hStab.mu_pos.le hP.nonneg p.1)
      (cosIdleWeight_nonneg hStab.lam_pos.le hStab.mu_pos.le hP.nonneg p.2)
  have hC_le : ∑ c ∈ C, cocUnnormWeight N lam mu P c ≤ Bcoc :=
    hcoc.sum_le_tsum C fun c _ ↦ cocUnnormWeight_nonneg hStab.lam_pos.le hStab.mu_pos.le hP.nonneg c
  have hBidle_nn : 0 ≤ Bidle := Finset.sum_nonneg fun u _ ↦
    cosIdleWeight_nonneg hStab.lam_pos.le hStab.mu_pos.le hP.nonneg u
  calc ∑ s ∈ F, cosUnnormWeight N lam mu P s
      = ∑ p ∈ F.image emb, cocUnnormWeight N lam mu P p.1 * cosIdleWeight N lam mu P p.2 := by
        rw [Finset.sum_image hemb_inj]; simp_rw [cosUnnormWeight_def]; rfl
    _ ≤ ∑ p ∈ C ×ˢ allIdleLists N,
          cocUnnormWeight N lam mu P p.1 * cosIdleWeight N lam mu P p.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ hnn p
    _ = (∑ c ∈ C, cocUnnormWeight N lam mu P c) * Bidle := by
        rw [Finset.sum_product]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; rfl
    _ ≤ Bcoc * Bidle := mul_le_mul_of_nonneg_right hC_le hBidle_nn

/-- Total unnormalized c.o.s. partition weight is at least $1$. -/
theorem one_le_tsum_cosUnnormWeight {N : ℕ} {lam mu : ℝ} {P : ServerPair N → ℝ}
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) :
    1 ≤ ∑' s : CosState N, cosUnnormWeight N lam mu P s := by
  calc (1 : ℝ) = cosUnnormWeight N lam mu P (CosState.empty N) :=
        (cosUnnormWeight_empty N lam mu P).symm
    _ ≤ ∑' s : CosState N, cosUnnormWeight N lam mu P s :=
        (summable_cosUnnormWeight hP hStab).le_tsum (CosState.empty N) fun s _ ↦
          cosUnnormWeight_nonneg hStab.lam_pos.le hStab.mu_pos.le hP.nonneg s

/-- Strict positivity of the unnormalized c.o.s. partition sum. -/
theorem tsum_cosUnnormWeight_pos {N : ℕ} {lam mu : ℝ} {P : ServerPair N → ℝ}
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) :
    0 < ∑' s : CosState N, cosUnnormWeight N lam mu P s :=
  lt_of_lt_of_le zero_lt_one (one_le_tsum_cosUnnormWeight hP hStab)

/-- Normalization constant $C' = (\sum_s w^{\mathrm{c.o.s.}}(s))^{-1}$ of the stationary c.o.s.
occupancy distribution. -/
noncomputable def cosNormConst (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ) : ℝ :=
  (∑' s : CosState N, cosUnnormWeight N lam mu P s)⁻¹

/-- Definitional unfolding of `cosNormConst`. -/
theorem cosNormConst_def (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ) :
    cosNormConst N lam mu P = (∑' s : CosState N, cosUnnormWeight N lam mu P s)⁻¹ := by rfl

/-- Strict positivity of `cosNormConst` under stability. -/
theorem cosNormConst_pos {N : ℕ} {lam mu : ℝ} {P : ServerPair N → ℝ}
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) :
    0 < cosNormConst N lam mu P :=
  inv_pos.mpr (tsum_cosUnnormWeight_pos hP hStab)

/-- Upper bound `cosNormConst N lam mu P ≤ 1` under stability. -/
theorem cosNormConst_le_one {N : ℕ} {lam mu : ℝ} {P : ServerPair N → ℝ}
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) :
    cosNormConst N lam mu P ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_tsum_cosUnnormWeight hP hStab)

private lemma hasSum_cosOccupancyPMF_aux {N : ℕ} {lam mu : ℝ} {P : ServerPair N → ℝ}
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) (hInc : HasIncidentSupport P) :
    HasSum (fun s : CosState N ↦
      ENNReal.ofReal (cosNormConst N lam mu P * cosUnnormWeight N lam mu P s)) 1 := by
  let sIdle : CosState N := ⟨[], List.finRange N, List.nodup_finRange N, by simp⟩
  have hsIdle_pos : 0 < cosUnnormWeight N lam mu P sIdle := by
    simpa [sIdle] using
      cosIdleWeight_pos hStab.lam_pos hStab.mu_pos hP.nonneg hInc (List.finRange N)
  have htsum_pos : 0 < ∑' s : CosState N, cosUnnormWeight N lam mu P s :=
    lt_of_lt_of_le hsIdle_pos ((summable_cosUnnormWeight hP hStab).le_tsum sIdle fun s _ ↦
      cosUnnormWeight_nonneg hStab.lam_pos.le hStab.mu_pos.le hP.nonneg s)
  rw [CompleteLattice.summable.hasSum_iff]
  have hnn : ∀ s, 0 ≤ cosNormConst N lam mu P * cosUnnormWeight N lam mu P s := fun s ↦
    mul_nonneg (inv_nonneg.mpr htsum_pos.le)
      (cosUnnormWeight_nonneg hStab.lam_pos.le hStab.mu_pos.le hP.nonneg s)
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn ((summable_cosUnnormWeight hP hStab).mul_left _),
    tsum_mul_left, cosNormConst_def, inv_mul_cancel₀ htsum_pos.ne', ENNReal.ofReal_one]

/-- Stationary occupancy `PMF` $\pi^{\mathrm{c.o.s.}}$ on `CosState N` under `IsProbDist P`,
`IsCocStable N lam mu P`, and `HasIncidentSupport P`. -/
noncomputable def cosOccupancyPMF (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ)
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) (hInc : HasIncidentSupport P) :
    PMF (CosState N) :=
  ⟨fun s ↦ ENNReal.ofReal (cosNormConst N lam mu P * cosUnnormWeight N lam mu P s),
    hasSum_cosOccupancyPMF_aux hP hStab hInc⟩

/-- Definitional characterization of `cosOccupancyPMF`. -/
theorem cosOccupancyPMF_def (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ)
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) (hInc : HasIncidentSupport P) :
    ⇑(cosOccupancyPMF N lam mu P hP hStab hInc) =
      fun s ↦ ENNReal.ofReal (cosNormConst N lam mu P * cosUnnormWeight N lam mu P s) := by rfl

/-- Pointwise `ℝ≥0∞` evaluation of `cosOccupancyPMF`. -/
theorem cosOccupancyPMF_apply (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ)
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) (hInc : HasIncidentSupport P)
    (s : CosState N) :
    cosOccupancyPMF N lam mu P hP hStab hInc s =
      ENNReal.ofReal (cosNormConst N lam mu P * cosUnnormWeight N lam mu P s) := by rfl

@[simp, grind =]
theorem cosOccupancyPMF_apply_toReal (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ)
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) (hInc : HasIncidentSupport P)
    (s : CosState N) :
    (cosOccupancyPMF N lam mu P hP hStab hInc s).toReal =
      cosNormConst N lam mu P * cosUnnormWeight N lam mu P s := by
  rw [cosOccupancyPMF_apply]
  exact ENNReal.toReal_ofReal (mul_nonneg (cosNormConst_pos hP hStab).le
    (cosUnnormWeight_nonneg hStab.lam_pos.le hStab.mu_pos.le hP.nonneg s))

/-- Normalization constant $C'$ equals the stationary probability of `CosState.empty N`. -/
theorem cosOccupancyPMF_empty_toReal (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ)
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) (hInc : HasIncidentSupport P) :
    (cosOccupancyPMF N lam mu P hP hStab hInc (CosState.empty N)).toReal =
      cosNormConst N lam mu P := by simp

/-- Stationary `PMF` of total jobs $Q^{\mathrm{c.o.s.}}(P) = Q' + (N - L)$ via `PMF.map`. -/
noncomputable def cosQueuePMF (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ)
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) (hInc : HasIncidentSupport P) : PMF ℕ :=
  (cosOccupancyPMF N lam mu P hP hStab hInc).map cosTotalJobs

/-- Definitional unfolding of `cosQueuePMF`. -/
theorem cosQueuePMF_def (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ)
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) (hInc : HasIncidentSupport P) :
    cosQueuePMF N lam mu P hP hStab hInc =
      (cosOccupancyPMF N lam mu P hP hStab hInc).map cosTotalJobs := by rfl

/-- Stationary probability measure on $\mathbb{N}$ of total jobs $Q^{\mathrm{c.o.s.}}(P)$. -/
noncomputable def cosQueueMeasure (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ)
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) (hInc : HasIncidentSupport P) :
    Measure ℕ := (cosQueuePMF N lam mu P hP hStab hInc).toMeasure

/-- Definitional unfolding of `cosQueueMeasure`. -/
theorem cosQueueMeasure_def (N : ℕ) (lam mu : ℝ) (P : ServerPair N → ℝ)
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) (hInc : HasIncidentSupport P) :
    cosQueueMeasure N lam mu P hP hStab hInc =
      (cosQueuePMF N lam mu P hP hStab hInc).toMeasure := by rfl

/-- Exact `ℝ≥0∞` aggregation of `cosQueuePMF` at level $q$ over `cosLevelFinset N q`. -/
theorem cosQueuePMF_apply_eq_sum_cosLevelFinset (N : ℕ) {lam mu : ℝ} {P : ServerPair N → ℝ}
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) (hInc : HasIncidentSupport P) (q : ℕ) :
    cosQueuePMF N lam mu P hP hStab hInc q =
      ∑ s ∈ cosLevelFinset N q, cosOccupancyPMF N lam mu P hP hStab hInc s := by
  classical
  rw [cosQueuePMF_def, PMF.map_apply]
  let g : CosState N → ℝ≥0∞ :=
    fun s ↦ if q = cosTotalJobs s then cosOccupancyPMF N lam mu P hP hStab hInc s else 0
  have hdec : (∑' s, @ite ℝ≥0∞ (q = cosTotalJobs s) (Classical.propDecidable _)
      (cosOccupancyPMF N lam mu P hP hStab hInc s) 0) = ∑' s, g s :=
    tsum_congr fun s ↦ by dsimp only [g]; split_ifs <;> rfl
  rw [hdec, tsum_eq_sum (s := cosLevelFinset N q)]
  · exact Finset.sum_congr rfl fun s hs ↦ by simp [g, (mem_cosLevelFinset.mp hs).symm]
  · exact fun s hs ↦ by
      simp [g, show q ≠ cosTotalJobs s from fun h ↦ hs (mem_cosLevelFinset.mpr h.symm)]

/-- Real-valued level aggregation of the stationary c.o.s. queue-length distribution:
$\mathbb{P}\{Q^{\mathrm{c.o.s.}} = q\} = \sum_{s \in \mathcal{S}_q} \pi^{\mathrm{c.o.s.}}(s)$. -/
theorem cosQueuePMF_apply_toReal_eq_sum_cosLevelFinset (N : ℕ) {lam mu : ℝ}
    {P : ServerPair N → ℝ} (hP : IsProbDist P) (hStab : IsCocStable N lam mu P)
    (hInc : HasIncidentSupport P) (q : ℕ) :
    (cosQueuePMF N lam mu P hP hStab hInc q).toReal =
      ∑ s ∈ cosLevelFinset N q, (cosOccupancyPMF N lam mu P hP hStab hInc s).toReal := by
  rw [cosQueuePMF_apply_eq_sum_cosLevelFinset,
    ENNReal.toReal_sum fun s _ ↦ PMF.apply_ne_top (cosOccupancyPMF N lam mu P hP hStab hInc) s]

/-- Factorization of `(cosQueuePMF ... q).toReal` via `cosNormConst` and `cosLevelFinset N q`. -/
theorem cosQueuePMF_apply_toReal_eq_normConst_mul_sum (N : ℕ) {lam mu : ℝ}
    {P : ServerPair N → ℝ} (hP : IsProbDist P) (hStab : IsCocStable N lam mu P)
    (hInc : HasIncidentSupport P) (q : ℕ) :
    (cosQueuePMF N lam mu P hP hStab hInc q).toReal =
      cosNormConst N lam mu P * ∑ s ∈ cosLevelFinset N q, cosUnnormWeight N lam mu P s := by
  rw [cosQueuePMF_apply_toReal_eq_sum_cosLevelFinset]
  simp_rw [cosOccupancyPMF_apply_toReal, ← Finset.mul_sum]

/-- Normalization constant inversion from `HasSum` over `cosLevelFinset N q`. -/
theorem cosNormConst_eq_inv_of_hasSum_level {N : ℕ} {lam mu : ℝ} {P : ServerPair N → ℝ}
    (hP : IsProbDist P) (hStab : IsCocStable N lam mu P) (hInc : HasIncidentSupport P)
    {Z : ℝ} (hZ : HasSum (fun q : ℕ ↦ ∑ s ∈ cosLevelFinset N q, cosUnnormWeight N lam mu P s) Z) :
    cosNormConst N lam mu P = Z⁻¹ := by
  let p := cosQueuePMF N lam mu P hP hStab hInc
  have hp_one : ∑' q : ℕ, (p q).toReal = 1 := by
    have h := pmf_toMeasure_Ici_toReal p 0
    rw [show Set.Ici (0 : ℕ) = Set.univ from Set.ext fun _ ↦ by simp, measure_univ,
      ENNReal.toReal_one] at h
    simpa only [zero_add] using h.symm
  have hmul : HasSum (fun q : ℕ ↦ (p q).toReal) (cosNormConst N lam mu P * Z) := by
    dsimp only [p]; simp_rw [cosQueuePMF_apply_toReal_eq_normConst_mul_sum N hP hStab hInc]
    exact hZ.mul_left (cosNormConst N lam mu P)
  exact eq_inv_of_mul_eq_one_left (hmul.tsum_eq.symm.trans hp_one)

end ProductFormCos

end Papers.arxiv_2111_05777
