module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, Fedor V. Fomin, Petr
   A. Golovach, Nidhi Purohit, Kirill Simonov, "FPT Approximation for Fair Minimum-Load
   Clustering", arXiv:2107.09481, https://arxiv.org/abs/2107.09481. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.Basic
public import Papers.arxiv_2107_09481.FairLP

import CslibFrontier.Algorithms.Lean.MaxFlow.EdmondsKarp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Network Flow Rounding for Fair-LP

Formalizes the group-by-group flow network construction $G_N$, fractional-to-integral
flow rounding (via `Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense`), and load
analysis from Section 3 (`main.tex:611–680`, Observations 5–6 including
`obs:saturatedarcs`, and Lemmas 2–3 including `lem:singlegrpcost`) of `arXiv:2107.09481`.

## Main definitions

* `RealFlow`: real-valued feasible flow on an integral-capacity `Network V`.
* `integralMaxFlowViaEdmondsKarp`: explicit integral maximum flow computed by
  `Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense` via `Fintype.equivFin`.
* `GroupFlowVertex`, `groupFlowNetwork`: the network $G_N$ (`main.tex:611`,
  Figure `fig:net`) for a protected group $g$.
* `groupAssignOfFlow`, `combinedAssignOfFairLP`: integral assignment $\varphi_f$
  extracted from the Edmonds–Karp flows across all $\ell$ groups.

## Main results

* `RealFlow.value_le_cutCapacity` and `integralMaxFlowViaEdmondsKarp_value_ge_of_realFlow`:
  weak duality for real flows and flow integrality via Edmonds–Karp.
* `groupRealFlow_value` (Observation 5, `main.tex:615–617`): $G_N$ admits a fractional
  flow of value $|P_g|$.
* `card_groupAssign_eq_y` (Observation 6 / `obs:saturatedarcs`, `main.tex:630–636`):
  the number of points in $P_g$ assigned to each $c_i$ is exactly $y_{gi}^*$.
* `sum_classDist_neg_le` (Equation `eq:sumofcheapdistances`, `main.tex:648`):
  $\sum_{t < 0} d_t \le \epsilon B$.
* `single_group_roundedLoad_le` (Lemma 2 / `lem:singlegrpcost`, `main.tex:640–661`):
  per-group rounded load bound $\sum_t d_t \lambda_{it}^g + \epsilon B$.
* `combinedAssignOfFairLP_isFair` and `combinedAssignOfFairLP_roundedLoad_le`
  (Lemma 3, `main.tex:665–680`): fairness and $(1 + (\ell + 1) \epsilon) B$ load bound.
-/

public section

namespace Papers.arxiv_2107_09481

open Cslib.Algorithms.Lean.MaxFlow

section RealFlowIntegrality

variable {V : Type*} [Fintype V]

/-- A real-valued feasible fractional flow on an integral-capacity network `N : Network V`. -/
@[ext]
structure RealFlow (N : Network V) where
  /-- Flow value on each directed arc `(u, v)`. -/
  toFun : V → V → ℝ
  /-- Nonnegativity on every directed arc. -/
  nonneg : ∀ u v : V, 0 ≤ toFun u v
  /-- Capacity bound on every directed arc. -/
  le_cap : ∀ u v : V, toFun u v ≤ (N.cap u v : ℝ)
  /-- Flow conservation at every intermediate vertex `v ≠ N.s, N.t`. -/
  conserve : ∀ v : V, v ≠ N.s → v ≠ N.t → ∑ u : V, toFun u v = ∑ w : V, toFun v w

/-- Net outflow of a fractional flow `f` at vertex `v`. -/
def RealFlow.netOut {N : Network V} (f : RealFlow N) (v : V) : ℝ :=
  (∑ w : V, f.toFun v w) - ∑ u : V, f.toFun u v

/-- Value of a fractional flow `f`: net outflow from the source `N.s`. -/
def RealFlow.value {N : Network V} (f : RealFlow N) : ℝ :=
  f.netOut N.s

/-- Weak duality for fractional flows: `f.value ≤ N.cutCapacity S` for every `s`-`t` cut `S`. -/
theorem RealFlow.value_le_cutCapacity [DecidableEq V] {N : Network V} (f : RealFlow N)
    {S : Finset V} (hS : N.IsCut S) :
    f.value ≤ (N.cutCapacity S : ℝ) := by
  have hnet0 : ∀ u ∈ S, u ≠ N.s → f.netOut u = 0 := by
    intro u hu hus
    have hut : u ≠ N.t := fun h ↦ hS.2 (h ▸ hu)
    unfold RealFlow.netOut
    linarith [f.conserve u hus hut]
  have hval : f.value = ∑ u ∈ S, f.netOut u := by
    symm
    exact Finset.sum_eq_single N.s (fun u hu hus ↦ hnet0 u hu hus) (fun hs ↦ absurd hS.1 hs)
  have hsplit : ∀ g : V → ℝ, ∑ v : V, g v = (∑ v ∈ S, g v) + ∑ v ∈ Finset.univ \ S, g v := by
    intro g
    rw [← Finset.sum_union disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.subset_univ S)]
  have hcross : f.value =
      (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, f.toFun u v) -
      (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, f.toFun v u) := by
    rw [hval]
    simp only [RealFlow.netOut, Finset.sum_sub_distrib, hsplit, Finset.sum_add_distrib]
    have hcomm : (∑ u ∈ S, ∑ v ∈ S, f.toFun v u) = ∑ u ∈ S, ∑ v ∈ S, f.toFun u v :=
      Finset.sum_comm
    linarith
  rw [hcross]
  have hfwd : ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, f.toFun u v ≤ (N.cutCapacity S : ℝ) := by
    simp only [Network.cutCapacity, Nat.cast_sum]
    exact Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ f.le_cap u v
  have hrev : 0 ≤ ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, f.toFun v u :=
    Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ f.nonneg v u
  linarith

/-- Explicit integral maximum flow on `N : Network V` computed via Edmonds–Karp
(`Cslib.Algorithms.Lean.MaxFlow.edmondsKarpDense`) after reindexing `V ≃ Fin (Fintype.card V)`. -/
noncomputable def integralMaxFlowViaEdmondsKarp (N : Network V) : N.Flow :=
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  (edmondsKarpDense (N.reindex e)).flow.ofReindex e

/-- **Integrality of flow via Edmonds–Karp (`main.tex:620`)**: if an integral-capacity network
`N` with `N.s ≠ N.t` admits a real fractional flow `f_frac`, then `integralMaxFlowViaEdmondsKarp N`
is an integral maximum flow whose value is at least `f_frac.value`. -/
theorem integralMaxFlowViaEdmondsKarp_value_ge_of_realFlow {N : Network V}
    (hst : N.s ≠ N.t) (f_frac : RealFlow N) :
    f_frac.value ≤ ((integralMaxFlowViaEdmondsKarp N).value : ℝ) := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hst' : (N.reindex e).s ≠ (N.reindex e).t := fun h ↦ hst (e.injective h)
  have hcor := edmondsKarpDense_correct hst'
  set out := edmondsKarpDense (N.reindex e)
  have hcut : N.IsCut (Network.cutOfReindex e out.cut) :=
    Network.isCut_cutOfReindex e hcor.2.1.1
  have hcap_eq : N.cutCapacity (Network.cutOfReindex e out.cut) =
      (N.reindex e).cutCapacity out.cut :=
    Network.cutCapacity_cutOfReindex e N out.cut
  have hval_eq : (integralMaxFlowViaEdmondsKarp N).value =
      (N.cutCapacity (Network.cutOfReindex e out.cut) : ℤ) := by
    change (out.flow.ofReindex e).value = _
    rw [Network.Flow.value_ofReindex, hcor.2.2.1, hcap_eq]
  have hreal_val : ((integralMaxFlowViaEdmondsKarp N).value : ℝ) =
      (N.cutCapacity (Network.cutOfReindex e out.cut) : ℝ) := by
    rw [hval_eq]
    norm_cast
  rw [hreal_val]
  exact f_frac.value_le_cutCapacity hcut

end RealFlowIntegrality

section GroupFlowVertexDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- Vertices of the rounding network $G_N = (V_N, E_N)$ (`main.tex:611`, Figure `fig:net`) for
group `g : Fin ℓ`: source $S$, sink $T$, point nodes $v_j$ ($p_j \in P_g$), distance-class
nodes $w_{it}$, and center nodes $u_i$ ($c_i \in C$). -/
inductive GroupFlowVertex {ℓ : ℕ} (P C : Finset X) (group : X → Fin ℓ) (ε B : ℝ) (g : Fin ℓ)
  | src : GroupFlowVertex P C group ε B g
  | snk : GroupFlowVertex P C group ε B g
  | pt (p : groupPoints P group g) : GroupFlowVertex P C group ε B g
  | cls (c : C) (d : activeDistClasses ε B P c.1) : GroupFlowVertex P C group ε B g
  | ctr (c : C) : GroupFlowVertex P C group ε B g
  deriving DecidableEq

/-- Equivalence between `GroupFlowVertex` and a concrete finite sum of subtypes. -/
noncomputable def groupFlowVertexEquiv {ℓ : ℕ} (P C : Finset X) (group : X → Fin ℓ)
    (ε B : ℝ) (g : Fin ℓ) :
    GroupFlowVertex P C group ε B g ≃
      Unit ⊕ Unit ⊕ (groupPoints P group g) ⊕
        ((c : C) × activeDistClasses ε B P c.1) ⊕ C where
  toFun
    | .src => Sum.inl ()
    | .snk => Sum.inr (Sum.inl ())
    | .pt p => Sum.inr (Sum.inr (Sum.inl p))
    | .cls c d => Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨c, d⟩)))
    | .ctr c => Sum.inr (Sum.inr (Sum.inr (Sum.inr c)))
  invFun
    | Sum.inl () => .src
    | Sum.inr (Sum.inl ()) => .snk
    | Sum.inr (Sum.inr (Sum.inl p)) => .pt p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨c, d⟩))) => .cls c d
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr c))) => .ctr c
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with ⟨⟩ | ⟨⟩ | p | ⟨c, d⟩ | c <;> rfl

noncomputable instance instFintypeGroupFlowVertex {ℓ : ℕ} (P C : Finset X) (group : X → Fin ℓ)
    (ε B : ℝ) (g : Fin ℓ) : Fintype (GroupFlowVertex P C group ε B g) :=
  Fintype.ofEquiv _ (groupFlowVertexEquiv P C group ε B g).symm

/-- Size of $V_N$ is polynomial in `|P|` and `|C|` (`main.tex:613`):
$|V_N| \le 2 + |P| + |C| \cdot |P| + |C|$. -/
theorem card_groupFlowVertex_le {ℓ : ℕ} (P C : Finset X) (group : X → Fin ℓ)
    (ε B : ℝ) (g : Fin ℓ) :
    Fintype.card (GroupFlowVertex P C group ε B g) ≤ 2 + P.card + C.card * P.card + C.card := by
  rw [Fintype.card_congr (groupFlowVertexEquiv P C group ε B g)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_sigma, Fintype.card_coe]
  have hPg : (groupPoints P group g).card ≤ P.card :=
    Finset.card_le_card (groupPoints_subset P group g)
  have hcls : ∑ c : C, (activeDistClasses ε B P c.1).card ≤ C.card * P.card := by
    calc ∑ c : C, (activeDistClasses ε B P c.1).card
        ≤ ∑ _c : C, P.card := Finset.sum_le_sum fun c _ ↦ card_activeDistClasses_le ε B P c.1
      _ = C.card * P.card := by simp
  omega

/-- Helper to split a sum over `GroupFlowVertex` into its 5 vertex layers. -/
private theorem sum_groupFlowVertex {ℓ : ℕ} {P C : Finset X} {group : X → Fin ℓ} {ε B : ℝ}
    {g : Fin ℓ} {M : Type*} [AddCommMonoid M] (F : GroupFlowVertex P C group ε B g → M) :
    ∑ v : GroupFlowVertex P C group ε B g, F v =
      F .src + F .snk + (∑ p : groupPoints P group g, F (.pt p)) +
      (∑ c : C, ∑ d : activeDistClasses ε B P c.1, F (.cls c d)) +
      (∑ c : C, F (.ctr c)) := by
  let e := groupFlowVertexEquiv P C group ε B g
  rw [← e.symm.sum_comp]
  simp only [e, groupFlowVertexEquiv, Equiv.coe_fn_symm_mk, Fintype.sum_sum_type,
    Finset.univ_unique, Finset.sum_singleton, Fintype.sum_sigma]
  ac_rfl

end GroupFlowVertexDefs

section GroupRoundingNetwork

variable {X : Type*} [PseudoMetricSpace X] [DecidableEq X]

/-- The rounding network $G_N$ (`main.tex:611`, Figure `fig:net`) built from a feasible
`FairLPSol` for group `g`. -/
noncomputable def groupFlowNetwork {ℓ : ℕ} {P C : Finset X} {group : X → Fin ℓ} {α β : Fin ℓ → ℝ}
    {ε B : ℝ} {z : CostlyProfile C ℓ ε} (sol : FairLPSol P C group α β ε B z) (g : Fin ℓ) :
    Network (GroupFlowVertex P C group ε B g) where
  s := .src
  t := .snk
  cap u v :=
    match u, v with
    | .src, .pt _ => 1
    | .pt p, .cls c d => if distClassOf ε B (dist p.1 c.1) = d.1 then 1 else 0
    | .cls c d, .ctr c' => if c = c' then ⌈sol.groupClassWeight g c d.1⌉₊ else 0
    | .ctr c, .snk => sol.y g c
    | _, _ => 0

/-- **Observation 5 (`main.tex:615–617`)**: the `Fair-LP` solution `(x*, y*)` projected onto group
`g` induces a feasible fractional flow of value `|P_g|` in `groupFlowNetwork sol g`. -/
noncomputable def groupRealFlow {ℓ : ℕ} {P C : Finset X} {group : X → Fin ℓ} {α β : Fin ℓ → ℝ}
    {ε B : ℝ} {z : CostlyProfile C ℓ ε} (sol : FairLPSol P C group α β ε B z) (g : Fin ℓ) :
    RealFlow (groupFlowNetwork sol g) where
  toFun u v :=
    match u, v with
    | .src, .pt _ => 1
    | .pt p, .cls c d =>
        if distClassOf ε B (dist p.1 c.1) = d.1 then
          sol.x c ⟨p.1, (mem_groupPoints_iff.mp p.2).1⟩
        else 0
    | .cls c d, .ctr c' => if c = c' then sol.groupClassWeight g c d.1 else 0
    | .ctr c, .snk => (sol.y g c : ℝ)
    | _, _ => 0
  nonneg u v := by
    cases u <;> cases v <;> simp only [le_refl, zero_le_one]
    · split_ifs
      · exact sol.x_nonneg _ _
      · exact le_rfl
    · split_ifs
      · exact sol.groupClassWeight_nonneg _ _ _
      · exact le_rfl
    · exact Nat.cast_nonneg _
  le_cap u v := by
    cases u <;> cases v <;> simp only [groupFlowNetwork, Nat.cast_zero, Nat.cast_one, le_refl]
    · split_ifs
      · simpa using sol.x_le_one _ _
      · simp
    · split_ifs
      · exact Nat.le_ceil _
      · simp
  conserve v hvs hvt := by
    cases v with
    | src => exact absurd rfl hvs
    | snk => exact absurd rfl hvt
    | pt p =>
      rw [sum_groupFlowVertex, sum_groupFlowVertex]
      simp only [Finset.sum_const_zero, add_zero, zero_add]
      have hsub : ∀ c : C,
          ∑ d : activeDistClasses ε B P c.1,
            (if distClassOf ε B (dist p.1 c.1) = d.1 then
              sol.x c ⟨p.1, (mem_groupPoints_iff.mp p.2).1⟩
            else 0) = sol.x c ⟨p.1, (mem_groupPoints_iff.mp p.2).1⟩ := by
        intro c
        have hdmem : distClassOf ε B (dist p.1 c.1) ∈ activeDistClasses ε B P c.1 :=
          mem_activeDistClasses_iff.mpr ⟨p.1, (mem_groupPoints_iff.mp p.2).1, rfl⟩
        rw [Finset.sum_eq_single ⟨distClassOf ε B (dist p.1 c.1), hdmem⟩]
        · simp
        · intro d _ hne
          have hne' : distClassOf ε B (dist p.1 c.1) ≠ d.1 :=
            fun h ↦ hne (Subtype.ext h.symm)
          simp [hne']
        · intro h
          exact absurd (Finset.mem_univ _) h
      simp_rw [hsub]
      exact (sol.sum_x_eq_one ⟨p.1, (mem_groupPoints_iff.mp p.2).1⟩).symm
    | cls c d =>
      rw [sum_groupFlowVertex, sum_groupFlowVertex]
      simp only [Finset.sum_const_zero, add_zero, zero_add, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
      rw [FairLPSol.groupClassWeight_eq_sum]
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun p _ ↦ ⟨p.1, (mem_groupPoints_iff.mp p.2).1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨(mem_groupPoints_iff.mp p.2).2, hp⟩
      · intro p₁ _ p₂ _ h
        exact Subtype.ext (congrArg (Subtype.val : P → X) h)
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine ⟨⟨q.1, mem_groupPoints_iff.mpr ⟨q.2, hq.1⟩⟩, ?_, rfl⟩
        simp [hq.2]
      · intro p _
        rfl
    | ctr c =>
      rw [sum_groupFlowVertex, sum_groupFlowVertex]
      simp only [Finset.sum_const_zero, add_zero, zero_add]
      have hinner : ∀ c' : C,
          ∑ d : activeDistClasses ε B P c'.1,
            (if c' = c then sol.groupClassWeight g c' d.1 else 0) =
          if c' = c then
            ∑ d : activeDistClasses ε B P c.1, sol.groupClassWeight g c d.1
          else 0 := by
        intro c'
        split_ifs with hc'
        · subst hc'; rfl
        · simp
      simp_rw [hinner]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [Finset.sum_coe_sort (activeDistClasses ε B P c.1) (fun d ↦ sol.groupClassWeight g c d)]
      exact sol.sum_groupClassWeight_active g c

/-- **Observation 5 (`main.tex:615–617`)**: `groupRealFlow` has value `|P_g|`. -/
theorem groupRealFlow_value {ℓ : ℕ} {P C : Finset X} {group : X → Fin ℓ} {α β : Fin ℓ → ℝ}
    {ε B : ℝ} {z : CostlyProfile C ℓ ε} (sol : FairLPSol P C group α β ε B z) (g : Fin ℓ) :
    (groupRealFlow sol g).value = ((groupPoints P group g).card : ℝ) := by
  unfold RealFlow.value RealFlow.netOut
  change (∑ w, (groupRealFlow sol g).toFun .src w) -
      (∑ u, (groupRealFlow sol g).toFun u .src) = _
  rw [sum_groupFlowVertex, sum_groupFlowVertex]
  simp [groupRealFlow]

/-- Integral flow computed on `groupFlowNetwork sol g` by Edmonds–Karp (`main.tex:620`). -/
noncomputable def groupIntegralFlow {ℓ : ℕ} {P C : Finset X} {group : X → Fin ℓ}
    {α β : Fin ℓ → ℝ} {ε B : ℝ} {z : CostlyProfile C ℓ ε}
    (sol : FairLPSol P C group α β ε B z) (g : Fin ℓ) :
    (groupFlowNetwork sol g).Flow :=
  integralMaxFlowViaEdmondsKarp (groupFlowNetwork sol g)

/-- The integral flow `groupIntegralFlow sol g` has value exactly `|P_g|` (`main.tex:620`). -/
theorem groupIntegralFlow_value {ℓ : ℕ} {P C : Finset X} {group : X → Fin ℓ}
    {α β : Fin ℓ → ℝ} {ε B : ℝ} {z : CostlyProfile C ℓ ε}
    (sol : FairLPSol P C group α β ε B z) (g : Fin ℓ) :
    (groupIntegralFlow sol g).value = ((groupPoints P group g).card : ℤ) := by
  have hst : (groupFlowNetwork sol g).s ≠ (groupFlowNetwork sol g).t := by
    simp [groupFlowNetwork]
  have hge_real : ((groupPoints P group g).card : ℝ) ≤ ((groupIntegralFlow sol g).value : ℝ) := by
    rw [← groupRealFlow_value sol g]
    exact integralMaxFlowViaEdmondsKarp_value_ge_of_realFlow hst (groupRealFlow sol g)
  have hge : ((groupPoints P group g).card : ℤ) ≤ (groupIntegralFlow sol g).value := by
    exact_mod_cast hge_real
  have hle : (groupIntegralFlow sol g).value ≤ ((groupPoints P group g).card : ℤ) := by
    have hout := (groupIntegralFlow sol g).value_le_source_outCap
    have hcap : (groupFlowNetwork sol g).cutCapacity {.src} = (groupPoints P group g).card := by
      unfold Network.cutCapacity
      simp only [Finset.sum_singleton]
      have htot : ∑ v : GroupFlowVertex P C group ε B g, (groupFlowNetwork sol g).cap .src v =
          (groupPoints P group g).card := by
        rw [sum_groupFlowVertex]
        simp [groupFlowNetwork]
      have h0 : (groupFlowNetwork sol g).cap .src .src = 0 := rfl
      rw [← htot, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ .src), h0, zero_add]
      congr 1
      ext v
      simp
    have hout' : (groupIntegralFlow sol g).value ≤
        ((groupFlowNetwork sol g).cutCapacity {.src} : ℤ) := hout
    rw [hcap] at hout'
    exact hout'
  omega

/-- Every source-to-point arc `(S, v_j)` carries unit flow in `groupIntegralFlow sol g`. -/
theorem groupIntegralFlow_src_pt {ℓ : ℕ} {P C : Finset X} {group : X → Fin ℓ}
    {α β : Fin ℓ → ℝ} {ε B : ℝ} {z : CostlyProfile C ℓ ε}
    (sol : FairLPSol P C group α β ε B z) (g : Fin ℓ) (p : groupPoints P group g) :
    groupIntegralFlow sol g .src (.pt p) = 1 := by
  set f := groupIntegralFlow sol g
  have hval := groupIntegralFlow_value sol g
  have hin0 : ∀ u : GroupFlowVertex P C group ε B g, f u .src = 0 := fun u ↦ by
    have hle := f.le_cap u .src
    have hcap : (groupFlowNetwork sol g).cap u .src = 0 := by cases u <;> rfl
    omega
  have hout_other : ∀ v : GroupFlowVertex P C group ε B g,
      (∀ q, v ≠ .pt q) → f .src v = 0 := fun v hv ↦ by
    have hle := f.le_cap .src v
    cases v with
    | pt q => exact absurd rfl (hv q)
    | src => simp [groupFlowNetwork] at hle; omega
    | snk => simp [groupFlowNetwork] at hle; omega
    | cls c d => simp [groupFlowNetwork] at hle; omega
    | ctr c => simp [groupFlowNetwork] at hle; omega
  have hsum : ∑ q : groupPoints P group g, f .src (.pt q) = (groupPoints P group g).card := by
    have hval' : (f.value : ℤ) = (∑ q : groupPoints P group g, (f .src (.pt q) : ℤ)) := by
      unfold Network.Flow.value Network.Flow.netOut
      change (∑ w, (f .src w : ℤ)) - (∑ u, (f u .src : ℤ)) = _
      have hin : ∑ u, (f u .src : ℤ) = 0 := Finset.sum_eq_zero fun u _ ↦ by simp [hin0 u]
      rw [hin, sub_zero, sum_groupFlowVertex]
      simp [hout_other .src (by simp), hout_other .snk (by simp),
        fun c d ↦ hout_other (.cls c d) (by simp), fun c ↦ hout_other (.ctr c) (by simp)]
    rw [hval] at hval'
    have hcast : ((∑ q : groupPoints P group g, f .src (.pt q) : ℕ) : ℤ) =
        ((groupPoints P group g).card : ℤ) := by
      rw [Nat.cast_sum]
      exact hval'.symm
    exact_mod_cast hcast
  have hle1 : ∀ q : groupPoints P group g, f .src (.pt q) ≤ 1 := fun q ↦ f.le_cap .src (.pt q)
  have hrest : ∑ q ∈ Finset.univ.erase p, f .src (.pt q) ≤
      (Finset.univ.erase p).card := by
    calc ∑ q ∈ Finset.univ.erase p, f .src (.pt q)
        ≤ ∑ _q ∈ Finset.univ.erase p, 1 := Finset.sum_le_sum fun q _ ↦ hle1 q
      _ = (Finset.univ.erase p).card := by simp
  have hsplit := Finset.add_sum_erase Finset.univ (fun q ↦ f .src (.pt q)) (Finset.mem_univ p)
  have hcard : (Finset.univ.erase p).card + 1 = (groupPoints P group g).card := by
    rw [Finset.card_erase_add_one (Finset.mem_univ p), Finset.card_univ, Fintype.card_coe]
  have hp1 := hle1 p
  omega

/-- Each point node `v_j` ($p_j \in P_g$) sends flow `1` to a unique `(c, d)` pair (and `0` to
all others), with `distClassOf ε B (dist p_j c) = d`. -/
theorem groupIntegralFlow_existsUnique_cls {ℓ : ℕ} {P C : Finset X} {group : X → Fin ℓ}
    {α β : Fin ℓ → ℝ} {ε B : ℝ} {z : CostlyProfile C ℓ ε}
    (sol : FairLPSol P C group α β ε B z) (g : Fin ℓ) (p : groupPoints P group g) :
    ∃! cd : (c : C) × activeDistClasses ε B P c.1,
      groupIntegralFlow sol g (.pt p) (.cls cd.1 cd.2) = 1 ∧
      distClassOf ε B (dist p.1 cd.1.1) = cd.2.1 := by
  set f := groupIntegralFlow sol g
  have hcons := f.conserve (.pt p) (by simp [groupFlowNetwork]) (by simp [groupFlowNetwork])
  have hin : ∑ u, f u (.pt p) = 1 := by
    rw [sum_groupFlowVertex]
    have h0 : ∀ u, u ≠ .src → f u (.pt p) = 0 := fun u hu ↦ by
      have hle := f.le_cap u (.pt p)
      cases u with
      | src => exact absurd rfl hu
      | snk => simp [groupFlowNetwork] at hle; omega
      | pt _ => simp [groupFlowNetwork] at hle; omega
      | cls _ _ => simp [groupFlowNetwork] at hle; omega
      | ctr _ => simp [groupFlowNetwork] at hle; omega
    simp only [h0 .snk (by simp), fun q ↦ h0 (.pt q) (by simp),
      fun c d ↦ h0 (.cls c d) (by simp), fun c ↦ h0 (.ctr c) (by simp),
      Finset.sum_const_zero, add_zero]
    exact groupIntegralFlow_src_pt sol g p
  have hout : ∑ w, f (.pt p) w =
      ∑ cd : (c : C) × activeDistClasses ε B P c.1, f (.pt p) (.cls cd.1 cd.2) := by
    rw [sum_groupFlowVertex, Fintype.sum_sigma]
    have h0 : ∀ w, (∀ c d, w ≠ .cls c d) → f (.pt p) w = 0 := fun w hw ↦ by
      have hle := f.le_cap (.pt p) w
      cases w with
      | cls c d => exact absurd rfl (hw c d)
      | src => simp [groupFlowNetwork] at hle; omega
      | snk => simp [groupFlowNetwork] at hle; omega
      | pt _ => simp [groupFlowNetwork] at hle; omega
      | ctr _ => simp [groupFlowNetwork] at hle; omega
    simp [h0 .src (by simp), h0 .snk (by simp),
      fun q ↦ h0 (.pt q) (by simp), fun c ↦ h0 (.ctr c) (by simp)]
  have hsum1 : ∑ cd : (c : C) × activeDistClasses ε B P c.1, f (.pt p) (.cls cd.1 cd.2) = 1 := by
    linarith
  have hne0 : ∃ cd : (c : C) × activeDistClasses ε B P c.1,
      f (.pt p) (.cls cd.1 cd.2) ≠ 0 := by
    by_contra hall
    push Not at hall
    have : ∑ cd : (c : C) × activeDistClasses ε B P c.1, f (.pt p) (.cls cd.1 cd.2) = 0 :=
      Finset.sum_eq_zero fun cd _ ↦ hall cd
    omega
  obtain ⟨cd, hcd⟩ := hne0
  have hle1 : f (.pt p) (.cls cd.1 cd.2) ≤ 1 := by
    have hsingle : f (.pt p) (.cls cd.1 cd.2) ≤
        ∑ cd' : (c : C) × activeDistClasses ε B P c.1, f (.pt p) (.cls cd'.1 cd'.2) :=
      Finset.single_le_sum
        (f := fun cd' : (c : C) × activeDistClasses ε B P c.1 ↦ f (.pt p) (.cls cd'.1 cd'.2))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ cd)
    omega
  have hval1 : f (.pt p) (.cls cd.1 cd.2) = 1 := by omega
  have hcls : distClassOf ε B (dist p.1 cd.1.1) = cd.2.1 := by
    by_contra hne
    have hcap := f.le_cap (.pt p) (.cls cd.1 cd.2)
    simp [groupFlowNetwork, hne] at hcap
    omega
  refine ⟨cd, ⟨hval1, hcls⟩, fun cd' ⟨hval1', _⟩ ↦ ?_⟩
  by_contra hne
  have hpair : f (.pt p) (.cls cd.1 cd.2) + f (.pt p) (.cls cd'.1 cd'.2) ≤
      ∑ x : (c : C) × activeDistClasses ε B P c.1, f (.pt p) (.cls x.1 x.2) := by
    have h2 : ({cd, cd'} : Finset _) ⊆ Finset.univ := Finset.subset_univ _
    have hs := Finset.sum_le_sum_of_subset h2 (f := fun x ↦ f (.pt p) (.cls x.1 x.2))
    rw [Finset.sum_pair (Ne.symm hne)] at hs
    exact hs
  omega

/-- Integral assignment $\varphi_f$ on group `g` extracted from `groupIntegralFlow sol g`
(`main.tex:620`). -/
noncomputable def groupAssignOfFlow {ℓ : ℕ} {P C : Finset X} {group : X → Fin ℓ}
    {α β : Fin ℓ → ℝ} {ε B : ℝ} {z : CostlyProfile C ℓ ε}
    (sol : FairLPSol P C group α β ε B z) (g : Fin ℓ) (x : X) : X :=
  if hx : x ∈ groupPoints P group g then
    (Classical.choose (groupIntegralFlow_existsUnique_cls sol g ⟨x, hx⟩)).1.1
  else x

/-- `groupAssignOfFlow sol g` maps every `x ∈ P_g` into `C`. -/
theorem groupAssignOfFlow_mem {ℓ : ℕ} {P C : Finset X} {group : X → Fin ℓ}
    {α β : Fin ℓ → ℝ} {ε B : ℝ} {z : CostlyProfile C ℓ ε}
    (sol : FairLPSol P C group α β ε B z) (g : Fin ℓ) {x : X} (hx : x ∈ groupPoints P group g) :
    groupAssignOfFlow sol g x ∈ C := by
  simp only [groupAssignOfFlow, hx, ↓reduceDIte]
  exact (Classical.choose (groupIntegralFlow_existsUnique_cls sol g ⟨x, hx⟩)).1.2

/-- Characterization of when `groupAssignOfFlow sol g p = c` via the flow arc `(v_j, w_{it})`. -/
private theorem groupAssignOfFlow_eq_iff {ℓ : ℕ} {P C : Finset X} {group : X → Fin ℓ}
    {α β : Fin ℓ → ℝ} {ε B : ℝ} {z : CostlyProfile C ℓ ε}
    (sol : FairLPSol P C group α β ε B z) (g : Fin ℓ) (p : groupPoints P group g)
    (c : C) (d : activeDistClasses ε B P c.1) :
    (groupAssignOfFlow sol g p.1 = c.1 ∧ distClassOf ε B (dist p.1 c.1) = d.1) ↔
      groupIntegralFlow sol g (.pt p) (.cls c d) = 1 := by
  have hex := Classical.choose_spec (groupIntegralFlow_existsUnique_cls sol g p)
  have hval : groupAssignOfFlow sol g p.1 =
      (Classical.choose (groupIntegralFlow_existsUnique_cls sol g p)).1.1 := by
    simp [groupAssignOfFlow, p.2]
  generalize Classical.choose (groupIntegralFlow_existsUnique_cls sol g p) = cd at hex hval
  rw [hval]
  constructor
  · rintro ⟨hc, hd⟩
    rcases cd with ⟨c₀, d₀⟩
    have hc' : c₀ = c := Subtype.ext hc
    subst hc'
    have hd₀ : d₀ = d := Subtype.ext (hex.1.2.symm.trans hd)
    subst hd₀
    exact hex.1.1
  · intro hf1
    have hcls : distClassOf ε B (dist p.1 c.1) = d.1 := by
      by_contra hne
      have hcap := (groupIntegralFlow sol g).le_cap (.pt p) (.cls c d)
      simp [groupFlowNetwork, hne] at hcap
      omega
    have heq : ⟨c, d⟩ = cd := hex.2 ⟨c, d⟩ ⟨hf1, hcls⟩
    have hc : c = cd.1 := congrArg Sigma.fst heq
    exact ⟨congrArg Subtype.val hc.symm, hcls⟩

/-- For each center `c` and active distance class `d`, the number of points in $P_g \cap S_{it}$
assigned to `c` by `groupAssignOfFlow` equals the flow on arc `(w_{it}, u_i)`. -/
theorem card_groupAssign_class_eq_flow {ℓ : ℕ} {P C : Finset X} {group : X → Fin ℓ}
    {α β : Fin ℓ → ℝ} {ε B : ℝ} {z : CostlyProfile C ℓ ε}
    (sol : FairLPSol P C group α β ε B z) (g : Fin ℓ) (c : C)
    (d : activeDistClasses ε B P c.1) :
    ((groupPoints P group g).filter fun p ↦
      groupAssignOfFlow sol g p = c.1 ∧ distClassOf ε B (dist p c.1) = d.1).card =
      groupIntegralFlow sol g (.cls c d) (.ctr c) := by
  set f := groupIntegralFlow sol g
  have hcons := f.conserve (.cls c d) (by simp [groupFlowNetwork]) (by simp [groupFlowNetwork])
  have hin : ∑ u, f u (.cls c d) =
      ∑ p : groupPoints P group g, f (.pt p) (.cls c d) := by
    rw [sum_groupFlowVertex]
    have h0 : ∀ u, (∀ p, u ≠ .pt p) → f u (.cls c d) = 0 := fun u hu ↦ by
      have hle := f.le_cap u (.cls c d)
      cases u with
      | pt p => exact absurd rfl (hu p)
      | src => simp [groupFlowNetwork] at hle; omega
      | snk => simp [groupFlowNetwork] at hle; omega
      | cls _ _ => simp [groupFlowNetwork] at hle; omega
      | ctr _ => simp [groupFlowNetwork] at hle; omega
    simp [h0 .src (by simp), h0 .snk (by simp),
      fun c' d' ↦ h0 (.cls c' d') (by simp), fun c' ↦ h0 (.ctr c') (by simp)]
  have hout : ∑ w, f (.cls c d) w = f (.cls c d) (.ctr c) := by
    rw [sum_groupFlowVertex]
    have h0 : ∀ w, w ≠ .ctr c → f (.cls c d) w = 0 := fun w hw ↦ by
      have hle := f.le_cap (.cls c d) w
      cases w with
      | ctr c' =>
        have hne : c ≠ c' := fun h ↦ hw (by subst h; rfl)
        simp [groupFlowNetwork, hne] at hle; omega
      | src => simp [groupFlowNetwork] at hle; omega
      | snk => simp [groupFlowNetwork] at hle; omega
      | pt _ => simp [groupFlowNetwork] at hle; omega
      | cls _ _ => simp [groupFlowNetwork] at hle; omega
    simp only [h0 .src (by simp), h0 .snk (by simp),
      fun p ↦ h0 (.pt p) (by simp), fun c' d' ↦ h0 (.cls c' d') (by simp),
      Finset.sum_const_zero, zero_add]
    exact Finset.sum_eq_single c (fun c' _ hne ↦ h0 (.ctr c') (by simp [hne]))
      (fun h ↦ absurd (Finset.mem_univ _) h)
  have h01 : ∀ p : groupPoints P group g,
      f (.pt p) (.cls c d) =
        if groupAssignOfFlow sol g p.1 = c.1 ∧ distClassOf ε B (dist p.1 c.1) = d.1
        then 1 else 0 := by
    intro p
    have hle1 : f (.pt p) (.cls c d) ≤ 1 := by
      have hcap := f.le_cap (.pt p) (.cls c d)
      simp only [groupFlowNetwork] at hcap
      split_ifs at hcap <;> omega
    split_ifs with h
    · exact (groupAssignOfFlow_eq_iff sol g p c d).mp h
    · by_contra hne
      have h1 : f (.pt p) (.cls c d) = 1 := by omega
      exact h ((groupAssignOfFlow_eq_iff sol g p c d).mpr h1)
  have hcard : ((groupPoints P group g).filter fun p ↦
      groupAssignOfFlow sol g p = c.1 ∧ distClassOf ε B (dist p c.1) = d.1).card =
      ∑ p : groupPoints P group g, f (.pt p) (.cls c d) := by
    simp_rw [h01]
    simp only [Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_one, mul_zero, add_zero]
    refine Finset.card_bij (fun p hp ↦ ⟨p, (Finset.mem_filter.mp hp).1⟩) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_univ _, hp.2⟩
    · intro p₁ _ p₂ _ h
      exact congrArg Subtype.val h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨p.1, Finset.mem_filter.mpr ⟨p.2, hp⟩, rfl⟩
  omega

/-- For each center `c`, the number of points in `P_g` assigned to `c` equals the flow on
`(u_i, T)`. -/
theorem card_groupAssign_eq_flow {ℓ : ℕ} {P C : Finset X} {group : X → Fin ℓ}
    {α β : Fin ℓ → ℝ} {ε B : ℝ} {z : CostlyProfile C ℓ ε}
    (sol : FairLPSol P C group α β ε B z) (g : Fin ℓ) (c : C) :
    ((groupPoints P group g).filter fun p ↦ groupAssignOfFlow sol g p = c.1).card =
      groupIntegralFlow sol g (.ctr c) .snk := by
  set f := groupIntegralFlow sol g
  have hcons := f.conserve (.ctr c) (by simp [groupFlowNetwork]) (by simp [groupFlowNetwork])
  have hin : ∑ u, f u (.ctr c) =
      ∑ d : activeDistClasses ε B P c.1, f (.cls c d) (.ctr c) := by
    rw [sum_groupFlowVertex]
    have h0 : ∀ u, (∀ d, u ≠ .cls c d) → f u (.ctr c) = 0 := fun u hu ↦ by
      have hle := f.le_cap u (.ctr c)
      cases u with
      | cls c' d =>
        have hne : c' ≠ c := fun h ↦ hu (h ▸ d) (by subst h; rfl)
        simp [groupFlowNetwork, hne] at hle; omega
      | src => simp [groupFlowNetwork] at hle; omega
      | snk => simp [groupFlowNetwork] at hle; omega
      | pt _ => simp [groupFlowNetwork] at hle; omega
      | ctr _ => simp [groupFlowNetwork] at hle; omega
    simp only [h0 .src (by simp), h0 .snk (by simp),
      fun p ↦ h0 (.pt p) (by simp), fun c' ↦ h0 (.ctr c') (by simp),
      Finset.sum_const_zero, zero_add, add_zero]
    rw [Finset.sum_eq_single c]
    · intro c' _ hne
      exact Finset.sum_eq_zero fun d _ ↦ h0 (.cls c' d) (by simp [hne])
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hout : ∑ w, f (.ctr c) w = f (.ctr c) .snk := by
    rw [sum_groupFlowVertex]
    have h0 : ∀ w, w ≠ .snk → f (.ctr c) w = 0 := fun w hw ↦ by
      have hle := f.le_cap (.ctr c) w
      cases w with
      | snk => exact absurd rfl hw
      | src => simp [groupFlowNetwork] at hle; omega
      | pt _ => simp [groupFlowNetwork] at hle; omega
      | cls _ _ => simp [groupFlowNetwork] at hle; omega
      | ctr _ => simp [groupFlowNetwork] at hle; omega
    simp [h0 .src (by simp), fun p ↦ h0 (.pt p) (by simp),
      fun c' d' ↦ h0 (.cls c' d') (by simp), fun c' ↦ h0 (.ctr c') (by simp)]
  have hpart :
      ((groupPoints P group g).filter fun p ↦ groupAssignOfFlow sol g p = c.1) =
      Finset.univ.biUnion fun d : activeDistClasses ε B P c.1 ↦
        (groupPoints P group g).filter fun p ↦
          groupAssignOfFlow sol g p = c.1 ∧ distClassOf ε B (dist p c.1) = d.1 := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hp, hφ⟩
      have hdmem : distClassOf ε B (dist p c.1) ∈ activeDistClasses ε B P c.1 :=
        mem_activeDistClasses_iff.mpr ⟨p, (mem_groupPoints_iff.mp hp).1, rfl⟩
      exact ⟨⟨distClassOf ε B (dist p c.1), hdmem⟩, hp, hφ, rfl⟩
    · rintro ⟨_, hp, hφ, _⟩
      exact ⟨hp, hφ⟩
  rw [hpart, Finset.card_biUnion]
  · simp_rw [card_groupAssign_class_eq_flow sol g c]
    change ∑ d : activeDistClasses ε B P c.1, f (.cls c d) (.ctr c) = f (.ctr c) .snk
    omega
  · intro d₁ _ d₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_filter] at hp₁ hp₂
    exact hne (Subtype.ext (hp₁.2.2.symm.trans hp₂.2.2))

/-- **Observation 6 (`obs:saturatedarcs`, `main.tex:630–636`)**: for every group `g` and center
`c_i ∈ C`, the number of points of `P_g` assigned to `c_i` via $\varphi_f$ is exactly
$y_{gi}^*$. -/
theorem card_groupAssign_eq_y {ℓ : ℕ} {P C : Finset X} {group : X → Fin ℓ}
    {α β : Fin ℓ → ℝ} {ε B : ℝ} {z : CostlyProfile C ℓ ε}
    (sol : FairLPSol P C group α β ε B z) (g : Fin ℓ) (c : C) :
    ((groupPoints P group g).filter fun p ↦ groupAssignOfFlow sol g p = c.1).card =
      sol.y g c := by
  have hle : ∀ c' : C,
      ((groupPoints P group g).filter fun p ↦ groupAssignOfFlow sol g p = c'.1).card ≤
        sol.y g c' := fun c' ↦ by
    rw [card_groupAssign_eq_flow sol g c']
    exact (groupIntegralFlow sol g).le_cap (.ctr c') .snk
  have hsum_card : ∑ c' : C,
      ((groupPoints P group g).filter fun p ↦ groupAssignOfFlow sol g p = c'.1).card =
      (groupPoints P group g).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨_, hp, _⟩ ↦ hp, fun hp ↦
        ⟨⟨groupAssignOfFlow sol g p, groupAssignOfFlow_mem sol g hp⟩, hp, rfl⟩⟩
    · intro c₁ _ c₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_filter] at hp₁ hp₂
      exact hne (Subtype.ext (hp₁.2.symm.trans hp₂.2))
  have hsum_y : ∑ c' : C, sol.y g c' = (groupPoints P group g).card := sol.sum_y_over_centers g
  have hrest : ∑ c' ∈ Finset.univ.erase c,
      ((groupPoints P group g).filter fun p ↦ groupAssignOfFlow sol g p = c'.1).card ≤
      ∑ c' ∈ Finset.univ.erase c, sol.y g c' :=
    Finset.sum_le_sum fun c' _ ↦ hle c'
  have hsp1 := Finset.add_sum_erase Finset.univ
    (fun c' : C ↦ ((groupPoints P group g).filter fun p ↦ groupAssignOfFlow sol g p = c'.1).card)
    (Finset.mem_univ c)
  have hsp2 := Finset.add_sum_erase Finset.univ (fun c' : C ↦ sol.y g c') (Finset.mem_univ c)
  have hlec := hle c
  omega

/-- **Geometric sum bound (Equation `eq:sumofcheapdistances`, `main.tex:648`)**: for any finite
set `T` of negative distance-class indices, $\sum_{t \in T} d_t \le \epsilon B$. -/
theorem sum_classDist_neg_le {ε B : ℝ} (hε : 0 < ε) (hB : 0 < B) (T : Finset ℤ)
    (hT : ∀ t ∈ T, t < 0) :
    ∑ t ∈ T, classDist ε B t ≤ ε * B := by
  let M : ℕ := T.sup fun t ↦ (-t).toNat
  let r : ℝ := (1 + ε)⁻¹
  have h1pos : 0 < 1 + ε := by linarith
  have hrpos : 0 < r := inv_pos.mpr h1pos
  have hrlt : r < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hsub : T.image (fun t ↦ (-t).toNat) ⊆ Finset.Icc 1 M := by
    intro m hm
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hm
    have hlt := hT t ht
    rw [Finset.mem_Icc]
    exact ⟨by omega, Finset.le_sup (f := fun t ↦ (-t).toNat) ht⟩
  have hsum_zpow : ∑ t ∈ T, (1 + ε) ^ t ≤ ∑ m ∈ Finset.Icc 1 M, r ^ m := by
    have hinj : Set.InjOn (fun t : ℤ ↦ (-t).toNat) (T : Set ℤ) := by
      intro t₁ ht₁ t₂ ht₂ heq
      have h1 := hT t₁ ht₁
      have h2 := hT t₂ ht₂
      dsimp only at heq
      omega
    have hrew : ∑ t ∈ T, (1 + ε) ^ t = ∑ m ∈ T.image (fun t ↦ (-t).toNat), r ^ m := by
      rw [Finset.sum_image (fun a ha b hb h ↦ hinj ha hb h)]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hlt := hT t ht
      have ht_eq : t = -(((-t).toNat : ℕ) : ℤ) := by omega
      conv_lhs => rw [ht_eq]
      rw [zpow_neg, zpow_natCast, inv_pow]
    rw [hrew]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hrpos.le _
  have hgeom : (1 - r) * ∑ m ∈ Finset.Icc 1 M, r ^ m = r - r ^ (M + 1) := by
    induction M with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), mul_add, ih]
      ring
  have hgeom_le : ∑ m ∈ Finset.Icc 1 M, r ^ m ≤ 1 / ε := by
    have h1r : 0 < 1 - r := sub_pos.mpr hrlt
    have hle1 : (1 - r) * ∑ m ∈ Finset.Icc 1 M, r ^ m ≤ r := by
      rw [hgeom]
      linarith [pow_nonneg hrpos.le (M + 1)]
    have hdiv : ∑ m ∈ Finset.Icc 1 M, r ^ m ≤ r / (1 - r) :=
      (le_div_iff₀' h1r).mpr hle1
    have hreq : r / (1 - r) = 1 / ε := by
      dsimp only [r]
      have hne : 1 - (1 + ε)⁻¹ ≠ 0 := (sub_pos.mpr hrlt).ne'
      field_simp [hε.ne', h1pos.ne', hne]
      ring
    rwa [hreq] at hdiv
  calc ∑ t ∈ T, classDist ε B t
      = (∑ t ∈ T, (1 + ε) ^ t) * (ε ^ 2 * B) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [classDist_eq, mul_assoc]
    _ ≤ (∑ m ∈ Finset.Icc 1 M, r ^ m) * (ε ^ 2 * B) :=
        mul_le_mul_of_nonneg_right hsum_zpow (by positivity)
    _ ≤ (1 / ε) * (ε ^ 2 * B) := mul_le_mul_of_nonneg_right hgeom_le (by positivity)
    _ = ε * B := by field_simp

/-- **Lemma 2 (`lem:singlegrpcost`, `main.tex:640–661`)**: for each group `g` and center `c_i ∈ C`,
the rounded load contributed by `P_g` under `groupAssignOfFlow` is at most
$\sum_t d_t \lambda_{it}^g + \epsilon B$. -/
theorem single_group_roundedLoad_le {ℓ : ℕ} {P C : Finset X} {group : X → Fin ℓ}
    {α β : Fin ℓ → ℝ} {ε B : ℝ} (hε : 0 < ε) (hB : 0 < B) {z : CostlyProfile C ℓ ε}
    (sol : FairLPSol P C group α β ε B z) (g : Fin ℓ) (c : C) :
    ∑ p ∈ (groupPoints P group g).filter (fun p ↦ groupAssignOfFlow sol g p = c.1),
        roundedDist ε B (dist p c.1) ≤
      (∑ d ∈ activeDistClasses ε B P c.1, distClassVal ε B d * sol.groupClassWeight g c d) +
        ε * B := by
  have hpart :
      ((groupPoints P group g).filter fun p ↦ groupAssignOfFlow sol g p = c.1) =
      (activeDistClasses ε B P c.1).biUnion fun d ↦
        (groupPoints P group g).filter fun p ↦
          groupAssignOfFlow sol g p = c.1 ∧ distClassOf ε B (dist p c.1) = d := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_biUnion, mem_activeDistClasses_iff]
    constructor
    · rintro ⟨hp, hφ⟩
      exact ⟨distClassOf ε B (dist p c.1), ⟨p, (mem_groupPoints_iff.mp hp).1, rfl⟩, hp, hφ, rfl⟩
    · rintro ⟨_, _, hp, hφ, _⟩
      exact ⟨hp, hφ⟩
  rw [hpart, Finset.sum_biUnion]
  · have hcls_le : ∀ d ∈ activeDistClasses ε B P c.1,
        ∑ p ∈ (groupPoints P group g).filter (fun p ↦
            groupAssignOfFlow sol g p = c.1 ∧ distClassOf ε B (dist p c.1) = d),
            roundedDist ε B (dist p c.1) ≤
          distClassVal ε B d * sol.groupClassWeight g c d +
            match d with
            | none => 0
            | some t => if t < 0 then classDist ε B t else 0 := by
      intro d hd
      have hsum_eq :
          ∑ p ∈ (groupPoints P group g).filter (fun p ↦
              groupAssignOfFlow sol g p = c.1 ∧ distClassOf ε B (dist p c.1) = d),
              roundedDist ε B (dist p c.1) =
          distClassVal ε B d *
            (((groupPoints P group g).filter fun p ↦
              groupAssignOfFlow sol g p = c.1 ∧ distClassOf ε B (dist p c.1) = d).card : ℝ) := by
        rw [mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        simp only [Finset.mem_filter] at hp
        rw [roundedDist_eq_distClassVal, hp.2.2]
      rw [hsum_eq]
      have hcard_le :
          (((groupPoints P group g).filter fun p ↦
            groupAssignOfFlow sol g p = c.1 ∧ distClassOf ε B (dist p c.1) = d).card : ℝ) ≤
          (⌈sol.groupClassWeight g c d⌉₊ : ℝ) := by
        have hflow := card_groupAssign_class_eq_flow sol g c ⟨d, hd⟩
        have hcap := (groupIntegralFlow sol g).le_cap (.cls c ⟨d, hd⟩) (.ctr c)
        simp only [groupFlowNetwork, ↓reduceIte] at hcap
        exact_mod_cast (hflow.le.trans hcap)
      cases d with
      | none =>
        simp only [distClassVal_none, zero_mul, add_zero, le_refl]
      | some t =>
        simp only [distClassVal_some]
        by_cases hneg : t < 0
        · simp only [hneg, ↓reduceIte]
          have hceil : (⌈sol.groupClassWeight g c (some t)⌉₊ : ℝ) ≤
              sol.groupClassWeight g c (some t) + 1 :=
            (Nat.ceil_lt_add_one (sol.groupClassWeight_nonneg g c (some t))).le
          have hpos : 0 ≤ classDist ε B t := classDist_nonneg hε.le hB.le t
          nlinarith
        · simp only [hneg, ↓reduceIte, add_zero]
          have ht0 : 0 ≤ t := not_lt.mp hneg
          by_cases hleΔ : t ≤ (maxCostlyClass ε : ℤ)
          · have htnat : t.toNat < maxCostlyClass ε + 1 := by omega
            have hteq : (t.toNat : ℤ) = t := Int.toNat_of_nonneg ht0
            have hlam : sol.groupClassWeight g c (some t) =
                ((z c ⟨t.toNat, htnat⟩ g).1 : ℝ) := by
              have h := sol.groupClassWeight_costly g c ⟨t.toNat, htnat⟩
              rwa [hteq] at h
            have hceil_eq : (⌈sol.groupClassWeight g c (some t)⌉₊ : ℝ) =
                sol.groupClassWeight g c (some t) := by
              rw [hlam, Nat.ceil_natCast]
            rw [hceil_eq] at hcard_le
            exact mul_le_mul_of_nonneg_left hcard_le (classDist_nonneg hε.le hB.le t)
          · have hgtΔ : (maxCostlyClass ε : ℤ) < t := not_le.mp hleΔ
            have hlam0 : sol.groupClassWeight g c (some t) = 0 :=
              sol.groupClassWeight_of_gt_maxCostlyClass hε hB g c hgtΔ
            rw [hlam0, Nat.ceil_zero, Nat.cast_zero] at hcard_le
            rw [hlam0]
            exact mul_le_mul_of_nonneg_left hcard_le (classDist_nonneg hε.le hB.le t)
    have hsum1 := Finset.sum_le_sum hcls_le
    rw [Finset.sum_add_distrib] at hsum1
    have htail :
        ∑ d ∈ activeDistClasses ε B P c.1,
          (match d with | none => (0 : ℝ) | some t => if t < 0 then classDist ε B t else 0) ≤
        ε * B := by
      have hsub : (activeCheapClasses ε B P c.1).image Option.some ⊆
          activeDistClasses ε B P c.1 := by
        intro d hd
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hd
        obtain ⟨_, p, hp, hdp⟩ := mem_activeCheapClasses_iff.mp ht
        exact mem_activeDistClasses_iff.mpr ⟨p, hp, hdp⟩
      have heq :
          ∑ d ∈ activeDistClasses ε B P c.1,
            (match d with | none => (0 : ℝ) | some t => if t < 0 then classDist ε B t else 0) =
          ∑ t ∈ activeCheapClasses ε B P c.1, classDist ε B t := by
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          simp [lt_zero_of_mem_activeCheapClasses ht]
        · intro d hd hnot
          cases d with
          | none => rfl
          | some t =>
            simp only [ite_eq_right_iff]
            intro hlt
            exfalso
            apply hnot
            refine Finset.mem_image.mpr ⟨t, ?_, rfl⟩
            obtain ⟨p, hp, hdp⟩ := mem_activeDistClasses_iff.mp hd
            exact mem_activeCheapClasses_iff.mpr ⟨hlt, p, hp, hdp⟩
      rw [heq]
      exact sum_classDist_neg_le hε hB (activeCheapClasses ε B P c.1)
        fun t ht ↦ lt_zero_of_mem_activeCheapClasses ht
    linarith
  · intro d₁ _ d₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_filter] at hp₁ hp₂
    exact hne (hp₁.2.2.symm.trans hp₂.2.2)

/-- Combined integral assignment $\varphi_f : P \to C$ across all $\ell$ disjoint groups
(`main.tex:663`). -/
noncomputable def combinedAssignOfFairLP {ℓ : ℕ} {P C : Finset X} {group : X → Fin ℓ}
    {α β : Fin ℓ → ℝ} {ε B : ℝ} {z : CostlyProfile C ℓ ε}
    (sol : FairLPSol P C group α β ε B z) (x : X) : X :=
  groupAssignOfFlow sol (group x) x

/-- For each group `g` and center `c`, the group fiber of `combinedAssignOfFairLP` coincides with
the `groupAssignOfFlow` fiber for group `g`. -/
theorem assignedGroupPoints_combinedAssignOfFairLP {ℓ : ℕ} {P C : Finset X} {group : X → Fin ℓ}
    {α β : Fin ℓ → ℝ} {ε B : ℝ} {z : CostlyProfile C ℓ ε}
    (sol : FairLPSol P C group α β ε B z) (g : Fin ℓ) (c : X) :
    assignedGroupPoints P group (combinedAssignOfFairLP sol) g c =
      (groupPoints P group g).filter fun p ↦ groupAssignOfFlow sol g p = c := by
  ext p
  simp only [mem_assignedGroupPoints_iff, Finset.mem_filter, mem_groupPoints_iff,
    combinedAssignOfFairLP]
  constructor
  · rintro ⟨hpP, hgp, hφ⟩
    rw [hgp] at hφ
    exact ⟨⟨hpP, hgp⟩, hφ⟩
  · rintro ⟨⟨hpP, hgp⟩, hφ⟩
    exact ⟨hpP, hgp, by rwa [hgp]⟩

/-- **Fairness of the rounded assignment (`main.tex:663`)**: `combinedAssignOfFairLP sol` is an
$(\alpha, \beta)$-fair assignment from `P` to `C`. -/
theorem combinedAssignOfFairLP_isFair {ℓ : ℕ} {P C : Finset X} {group : X → Fin ℓ}
    {α β : Fin ℓ → ℝ} {ε B : ℝ} {z : CostlyProfile C ℓ ε}
    (sol : FairLPSol P C group α β ε B z) :
    IsFairAssignment P C group α β (combinedAssignOfFairLP sol) := by
  rw [isFairAssignment_iff]
  refine ⟨fun x hx ↦ ?_, fun c hc g ↦ ?_⟩
  · unfold combinedAssignOfFairLP
    exact groupAssignOfFlow_mem sol (group x) (mem_groupPoints_iff.mpr ⟨hx, rfl⟩)
  · have hgrp : ∀ g' : Fin ℓ,
        (assignedGroupPoints P group (combinedAssignOfFairLP sol) g' c).card =
          sol.y g' ⟨c, hc⟩ := fun g' ↦ by
      rw [assignedGroupPoints_combinedAssignOfFairLP]
      exact card_groupAssign_eq_y sol g' ⟨c, hc⟩
    have htot : ((assignedPoints P (combinedAssignOfFairLP sol) c).card : ℝ) =
        ∑ p : P, sol.x ⟨c, hc⟩ p := by
      rw [← sum_card_assignedGroupPoints P group (combinedAssignOfFairLP sol) c, Nat.cast_sum]
      simp_rw [hgrp]
      exact sol.sum_y_over_groups ⟨c, hc⟩
    rw [hgrp g, htot]
    exact ⟨sol.fair_lower ⟨c, hc⟩ g, sol.fair_upper ⟨c, hc⟩ g⟩

/-- **Lemma 3 (`main.tex:665–680`)**: for every center $c_i \in C$, the rounded load under
`combinedAssignOfFairLP sol` is at most $(1 + (\ell + 1) \epsilon) B$. -/
theorem combinedAssignOfFairLP_roundedLoad_le {ℓ : ℕ} {P C : Finset X} {group : X → Fin ℓ}
    {α β : Fin ℓ → ℝ} {ε B : ℝ} (hε : 0 < ε) (hB : 0 < B) {z : CostlyProfile C ℓ ε}
    (sol : FairLPSol P C group α β ε B z) (c : C) :
    roundedAssignLoad ε B P (combinedAssignOfFairLP sol) c.1 ≤
      (1 + ((ℓ : ℝ) + 1) * ε) * B := by
  have hpart_g :
      roundedAssignLoad ε B P (combinedAssignOfFairLP sol) c.1 =
      ∑ g : Fin ℓ, ∑ p ∈ (groupPoints P group g).filter (fun p ↦ groupAssignOfFlow sol g p = c.1),
        roundedDist ε B (dist p c.1) := by
    rw [roundedAssignLoad_eq_sum, ← biUnion_assignedGroupPoints P group
      (combinedAssignOfFairLP sol) c.1, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [assignedGroupPoints_combinedAssignOfFairLP]
    · intro g₁ _ g₂ _ hne
      simp only [Function.onFun]
      exact (pairwiseDisjoint_groupPoints P group hne).mono
        (assignedGroupPoints_subset_groupPoints P group _ g₁ c.1)
        (assignedGroupPoints_subset_groupPoints P group _ g₂ c.1)
  have hsum_lem2 :
      roundedAssignLoad ε B P (combinedAssignOfFairLP sol) c.1 ≤
      (∑ d ∈ activeDistClasses ε B P c.1,
        distClassVal ε B d * ∑ g : Fin ℓ, sol.groupClassWeight g c d) +
      (ℓ : ℝ) * (ε * B) := by
    rw [hpart_g]
    calc ∑ g : Fin ℓ,
          ∑ p ∈ (groupPoints P group g).filter (fun p ↦ groupAssignOfFlow sol g p = c.1),
            roundedDist ε B (dist p c.1)
        ≤ ∑ g : Fin ℓ,
          ((∑ d ∈ activeDistClasses ε B P c.1,
              distClassVal ε B d * sol.groupClassWeight g c d) + ε * B) :=
          Finset.sum_le_sum fun g _ ↦ single_group_roundedLoad_le hε hB sol g c
      _ = (∑ g : Fin ℓ, ∑ d ∈ activeDistClasses ε B P c.1,
            distClassVal ε B d * sol.groupClassWeight g c d) + (ℓ : ℝ) * (ε * B) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ = (∑ d ∈ activeDistClasses ε B P c.1,
            distClassVal ε B d * ∑ g : Fin ℓ, sol.groupClassWeight g c d) + (ℓ : ℝ) * (ε * B) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ ↦ by rw [← Finset.mul_sum]
  have hfrac_le :
      ∑ d ∈ activeDistClasses ε B P c.1,
        distClassVal ε B d * ∑ g : Fin ℓ, sol.groupClassWeight g c d ≤
      (1 + ε) * B := by
    set Dcostly := (activeDistClasses ε B P c.1).filter fun d ↦
      ∃ t : Fin (maxCostlyClass ε + 1), d = some (t.1 : ℤ)
    set Dcheap := (activeDistClasses ε B P c.1).filter fun d ↦
      ∃ t ∈ activeCheapClasses ε B P c.1, d = some t
    have hdisj : Disjoint Dcostly Dcheap := by
      rw [Finset.disjoint_left]
      intro d hd₁ hd₂
      simp only [Dcostly, Dcheap, Finset.mem_filter] at hd₁ hd₂
      rcases hd₁.2 with ⟨t₁, rfl⟩
      rcases hd₂.2 with ⟨t₂, ht₂, hEq⟩
      have h1 : (t₁.1 : ℤ) = t₂ := Option.some.inj hEq
      have hlt := lt_zero_of_mem_activeCheapClasses ht₂
      omega
    have hsub : Dcostly ∪ Dcheap ⊆ activeDistClasses ε B P c.1 :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hrestrict :
        ∑ d ∈ activeDistClasses ε B P c.1,
          distClassVal ε B d * ∑ g : Fin ℓ, sol.groupClassWeight g c d =
        (∑ d ∈ Dcostly, distClassVal ε B d * ∑ g : Fin ℓ, sol.groupClassWeight g c d) +
        (∑ d ∈ Dcheap, distClassVal ε B d * ∑ g : Fin ℓ, sol.groupClassWeight g c d) := by
      rw [← Finset.sum_union hdisj]
      symm
      refine Finset.sum_subset hsub fun d hd hnot ↦ ?_
      cases d with
      | none => simp
      | some t =>
        by_cases hneg : t < 0
        · exfalso
          apply hnot
          refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hd, t, ?_, rfl⟩)
          obtain ⟨p, hp, hdp⟩ := mem_activeDistClasses_iff.mp hd
          exact mem_activeCheapClasses_iff.mpr ⟨hneg, p, hp, hdp⟩
        · have ht0 : 0 ≤ t := not_lt.mp hneg
          by_cases hleΔ : t ≤ (maxCostlyClass ε : ℤ)
          · exfalso
            apply hnot
            have htnat : t.toNat < maxCostlyClass ε + 1 := by omega
            refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hd, ⟨t.toNat, htnat⟩, ?_⟩)
            rw [Int.toNat_of_nonneg ht0]
          · have hgtΔ : (maxCostlyClass ε : ℤ) < t := not_le.mp hleΔ
            have h0 : ∑ g : Fin ℓ, sol.groupClassWeight g c (some t) = 0 :=
              Finset.sum_eq_zero fun g _ ↦ sol.groupClassWeight_of_gt_maxCostlyClass hε hB g c hgtΔ
            rw [h0, mul_zero]
    have hcostly_le :
        ∑ d ∈ Dcostly, distClassVal ε B d * ∑ g : Fin ℓ, sol.groupClassWeight g c d ≤
        ∑ g : Fin ℓ, ∑ t : Fin (maxCostlyClass ε + 1),
          classDist ε B (t.1 : ℤ) * ((z c t g).1 : ℝ) := by
      let f : Fin (maxCostlyClass ε + 1) → DistClass := fun t ↦ some (t.1 : ℤ)
      have hfinj : Function.Injective f := fun t₁ t₂ h ↦
        Fin.ext (Int.ofNat.inj (Option.some.inj h))
      have hsub_img : Dcostly ⊆ Finset.univ.image f := by
        intro d hd
        obtain ⟨_, t, rfl⟩ := Finset.mem_filter.mp hd
        exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
      calc ∑ d ∈ Dcostly, distClassVal ε B d * ∑ g : Fin ℓ, sol.groupClassWeight g c d
          ≤ ∑ d ∈ Finset.univ.image f,
              distClassVal ε B d * ∑ g : Fin ℓ, sol.groupClassWeight g c d :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun d _ _ ↦
              mul_nonneg (distClassVal_nonneg hε.le hB.le d)
                (Finset.sum_nonneg fun g _ ↦ sol.groupClassWeight_nonneg g c d)
        _ = ∑ t : Fin (maxCostlyClass ε + 1),
              classDist ε B (t.1 : ℤ) * ∑ g : Fin ℓ, ((z c t g).1 : ℝ) := by
            rw [Finset.sum_image (fun _ _ _ _ h ↦ hfinj h)]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            simp only [f, distClassVal_some]
            congr 1
            exact Finset.sum_congr rfl fun g _ ↦ sol.groupClassWeight_costly g c t
        _ = ∑ g : Fin ℓ, ∑ t : Fin (maxCostlyClass ε + 1),
              classDist ε B (t.1 : ℤ) * ((z c t g).1 : ℝ) := by
            simp_rw [Finset.mul_sum]
            exact Finset.sum_comm
    have hcheap_eq :
        ∑ d ∈ Dcheap, distClassVal ε B d * ∑ g : Fin ℓ, sol.groupClassWeight g c d =
        ∑ t ∈ activeCheapClasses ε B P c.1,
          classDist ε B t *
            ∑ p ∈ Finset.univ.filter (fun p : P ↦ distClassOf ε B (dist p.1 c.1) = some t),
              sol.x c p := by
      have hDcheap : Dcheap = (activeCheapClasses ε B P c.1).image Option.some := by
        ext d
        simp only [Dcheap, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨_, t, ht, rfl⟩
          exact ⟨t, ht, rfl⟩
        · rintro ⟨t, ht, rfl⟩
          obtain ⟨_, p, hp, hdp⟩ := mem_activeCheapClasses_iff.mp ht
          exact ⟨mem_activeDistClasses_iff.mpr ⟨p, hp, hdp⟩, t, ht, rfl⟩
      rw [hDcheap, Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [distClassVal_some, sol.sum_groupClassWeight_groups c (some t)]
    rw [hrestrict, hcheap_eq]
    linarith [sol.load_bound c]
  linarith

/-- **Lemma 3, original-metric corollary (`main.tex:665–680`)**: the original minimum-load cost
of `combinedAssignOfFairLP sol` is at most $(1 + (\ell + 1) \epsilon) B$. -/
theorem combinedAssignOfFairLP_assignCost_le {ℓ : ℕ} {P C : Finset X} {group : X → Fin ℓ}
    {α β : Fin ℓ → ℝ} {ε B : ℝ} (hε : 0 < ε) (hB : 0 < B) {z : CostlyProfile C ℓ ε}
    (sol : FairLPSol P C group α β ε B z) :
    assignCost P C (combinedAssignOfFairLP sol) ≤ (1 + ((ℓ : ℝ) + 1) * ε) * B := by
  rcases C.eq_empty_or_nonempty with rfl | hC
  · rw [assignCost_empty]
    positivity
  · rw [assignCost_le_iff hC]
    intro c hc
    exact le_trans (assignLoad_le_roundedAssignLoad hε hB P (combinedAssignOfFairLP sol) c)
      (combinedAssignOfFairLP_roundedLoad_le hε hB sol ⟨c, hc⟩)

end GroupRoundingNetwork

end Papers.arxiv_2107_09481
