module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiqi Zhang, Victor M. Zavala,
   "Remunerating Space-Time, Load-Shifting Flexibility from Data Centers in Electricity
   Markets", arXiv:2105.11416 (v3), https://arxiv.org/abs/2105.11416. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Core Space-Time Market Clearing Carriers and Primal Formulation

Core network structures, spatial and temporal market specializations, directed transmission
edges, primal linear programming formulation, zero-allocation feasibility, objective boundedness,
and virtual-link capacity expansion operators for Zhang and Zavala, *Remunerating Space-Time,
Load-Shifting Flexibility from Data Centers in Electricity Markets* (`arXiv:2105.11416v3`).

## Main declarations

- `Papers.arxiv_2105_11416.SpaceTimeMarket`, `Papers.arxiv_2105_11416.VirtualLink`,
  `Papers.arxiv_2105_11416.SpaceTimeMarket.Nonneg`,
  `Papers.arxiv_2105_11416.AreNonnegVirtualLinks`:
  space-time electricity market network, virtual links, and standing nonnegativity conditions.
- `Papers.arxiv_2105_11416.SpaceTimeMarket.ofSpatial`,
  `Papers.arxiv_2105_11416.SpaceTimeMarket.ofTemporal`:
  single-period spatial and single-bus multi-period temporal market specializations.
- `Papers.arxiv_2105_11416.STDirEdge`, `Papers.arxiv_2105_11416.STPrimalSol`,
  `Papers.arxiv_2105_11416.withdrawnLoad`, `Papers.arxiv_2105_11416.IsSTInnerFeasible`,
  `Papers.arxiv_2105_11416.IsSTPrimalFeasible`, `Papers.arxiv_2105_11416.stPrimalObj`,
  `Papers.arxiv_2105_11416.stSocialSurplus`, `Papers.arxiv_2105_11416.IsSTPrimalOptimal`,
  `Papers.arxiv_2105_11416.zero_isSTPrimalFeasible`,
  `Papers.arxiv_2105_11416.bddBelow_stPrimalObj`,
  `Papers.arxiv_2105_11416.expandVirtualLinkCap`:
  directed transmission edges, space-time primal market clearing formulation, and single-link
  capacity expansion.

## Source correspondence

- Spatial market formulation (2.39) (Section 2.5): `SpaceTimeMarket.ofSpatial`.
- Temporal market formulation (2.41) (Section 2.6): `SpaceTimeMarket.ofTemporal`.
- Space-time clearing problem (3.42) (Section 3): `SpaceTimeMarket`, `VirtualLink`,
  `STPrimalSol`, `withdrawnLoad`, `IsSTPrimalFeasible`, `stPrimalObj`, `stSocialSurplus`,
  `IsSTPrimalOptimal`.
- Parametric virtual-link capacity perturbation `\mathcal{M}(\epsilon)` (Section 3.2):
  `expandVirtualLinkCap`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2105_11416

/-! ### 1. Space-time market model and spatial/temporal specializations -/

/-- Space-time electricity market with suppliers `S`, consumers `D`, geographical nodes `N`,
transmission lines `L`, and discrete time periods `T`. -/
@[ext]
structure SpaceTimeMarket (N T S D L : Type*) where
  /-- Grid node at which supplier `i` is connected. -/
  supplierNode : S → N
  /-- Generation offer price `\alpha^p_{i,t}` of supplier `i` at period `t`. -/
  bidPriceP : S → T → ℝ
  /-- Available generation capacity `\bar{p}_{i,t}` of supplier `i` at period `t`. -/
  capP : S → T → ℝ
  /-- Grid node at which consumer `j` is connected. -/
  consumerNode : D → N
  /-- Demand bid price `\alpha^d_{j,t}` of consumer `j` at period `t`. -/
  bidPriceD : D → T → ℝ
  /-- Requested demand capacity `\bar{d}_{j,t}` of consumer `j` at period `t`. -/
  capD : D → T → ℝ
  /-- Sending node `\mathrm{snd}(l)` of transmission line `l`. -/
  snd : L → N
  /-- Receiving node `\mathrm{rec}(l)` of transmission line `l`. -/
  recv : L → N
  /-- Electrical susceptance `B_l` of transmission line `l`. -/
  susceptance : L → ℝ
  /-- Transmission usage bid price `\alpha^f_{l,t}` on line `l` at period `t`. -/
  bidPriceF : L → T → ℝ
  /-- Phase-angle difference limit `\Delta\bar{\theta}_{l,t}` on line `l` at period `t`. -/
  angleLimit : L → T → ℝ
  /-- Computing power capacity `\bar{d}^{\max}_{n,t}` at space-time node `(n, t)`. -/
  compCap : N → T → ℝ

/-- Virtual link connecting a sending space-time node `(n, t)` to a receiving space-time node
`(n', t')` with unit shifting bid cost `\alpha^\delta_v`. -/
@[ext]
structure VirtualLink (N T : Type*) where
  /-- Sending space-time node `\mathrm{snd}(v)` from which load is shifted. -/
  snd : N × T
  /-- Receiving space-time node `\mathrm{rec}(v)` to which load is shifted. -/
  recv : N × T
  /-- Unit load-shifting bid price `\alpha^\delta_v`. -/
  bidPrice : ℝ

/-- Standing nonnegativity conditions on bid prices, capacities, susceptances, and angle limits
for a `SpaceTimeMarket`. -/
def SpaceTimeMarket.Nonneg {N T S D L : Type*} (M : SpaceTimeMarket N T S D L) : Prop :=
  (∀ i t, 0 ≤ M.bidPriceP i t) ∧ (∀ i t, 0 ≤ M.capP i t) ∧
  (∀ j t, 0 ≤ M.bidPriceD j t) ∧ (∀ j t, 0 ≤ M.capD j t) ∧
  (∀ l, 0 ≤ M.susceptance l) ∧ (∀ l t, 0 ≤ M.bidPriceF l t) ∧
  (∀ l t, 0 ≤ M.angleLimit l t) ∧ (∀ n t, 0 ≤ M.compCap n t)

lemma SpaceTimeMarket.nonneg_def {N T S D L : Type*} (M : SpaceTimeMarket N T S D L) :
    M.Nonneg =
      ((∀ i t, 0 ≤ M.bidPriceP i t) ∧ (∀ i t, 0 ≤ M.capP i t) ∧
       (∀ j t, 0 ≤ M.bidPriceD j t) ∧ (∀ j t, 0 ≤ M.capD j t) ∧
       (∀ l, 0 ≤ M.susceptance l) ∧ (∀ l t, 0 ≤ M.bidPriceF l t) ∧
       (∀ l t, 0 ≤ M.angleLimit l t) ∧ (∀ n t, 0 ≤ M.compCap n t)) := by rfl

@[simp, grind =]
lemma SpaceTimeMarket.nonneg_iff {N T S D L : Type*} (M : SpaceTimeMarket N T S D L) :
    M.Nonneg ↔
      (∀ i t, 0 ≤ M.bidPriceP i t) ∧ (∀ i t, 0 ≤ M.capP i t) ∧
      (∀ j t, 0 ≤ M.bidPriceD j t) ∧ (∀ j t, 0 ≤ M.capD j t) ∧
      (∀ l, 0 ≤ M.susceptance l) ∧ (∀ l t, 0 ≤ M.bidPriceF l t) ∧
      (∀ l t, 0 ≤ M.angleLimit l t) ∧ (∀ n t, 0 ≤ M.compCap n t) := by rfl

/-- Standing nonnegativity conditions on virtual-link bid prices and shifting capacities. -/
def AreNonnegVirtualLinks {N T V : Type*}
    (links : V → VirtualLink N T) (δbar : V → ℝ) : Prop :=
  ∀ v, 0 ≤ (links v).bidPrice ∧ 0 ≤ δbar v

lemma areNonnegVirtualLinks_def {N T V : Type*}
    (links : V → VirtualLink N T) (δbar : V → ℝ) :
    AreNonnegVirtualLinks links δbar = ∀ v, 0 ≤ (links v).bidPrice ∧ 0 ≤ δbar v := by rfl

@[simp, grind =]
lemma areNonnegVirtualLinks_iff {N T V : Type*}
    (links : V → VirtualLink N T) (δbar : V → ℝ) :
    AreNonnegVirtualLinks links δbar ↔ ∀ v, 0 ≤ (links v).bidPrice ∧ 0 ≤ δbar v := by rfl

/-- Single-period spatial market specialization (`T := Unit`) with purely spatial load-shifting
virtual links. -/
def SpaceTimeMarket.ofSpatial {N S D L : Type*}
    (supplierNode : S → N) (bidPriceP capP : S → ℝ)
    (consumerNode : D → N) (bidPriceD capD : D → ℝ)
    (snd recv : L → N) (susceptance bidPriceF angleLimit : L → ℝ)
    (compCap : N → ℝ) : SpaceTimeMarket N Unit S D L where
  supplierNode := supplierNode
  bidPriceP := fun i _ => bidPriceP i
  capP := fun i _ => capP i
  consumerNode := consumerNode
  bidPriceD := fun j _ => bidPriceD j
  capD := fun j _ => capD j
  snd := snd
  recv := recv
  susceptance := susceptance
  bidPriceF := fun l _ => bidPriceF l
  angleLimit := fun l _ => angleLimit l
  compCap := fun n _ => compCap n

section SpatialSpecialization

variable {N S D L : Type*} (supplierNode : S → N) (bidPriceP capP : S → ℝ)
  (consumerNode : D → N) (bidPriceD capD : D → ℝ) (snd recv : L → N)
  (susceptance bidPriceF angleLimit : L → ℝ) (compCap : N → ℝ)

@[simp, grind =]
lemma SpaceTimeMarket.ofSpatial_supplierNode :
    (SpaceTimeMarket.ofSpatial supplierNode bidPriceP capP consumerNode bidPriceD capD
      snd recv susceptance bidPriceF angleLimit compCap).supplierNode = supplierNode := by rfl

@[simp, grind =]
lemma SpaceTimeMarket.ofSpatial_consumerNode :
    (SpaceTimeMarket.ofSpatial supplierNode bidPriceP capP consumerNode bidPriceD capD
      snd recv susceptance bidPriceF angleLimit compCap).consumerNode = consumerNode := by rfl

@[simp, grind =]
lemma SpaceTimeMarket.ofSpatial_snd :
    (SpaceTimeMarket.ofSpatial supplierNode bidPriceP capP consumerNode bidPriceD capD
      snd recv susceptance bidPriceF angleLimit compCap).snd = snd := by rfl

@[simp, grind =]
lemma SpaceTimeMarket.ofSpatial_recv :
    (SpaceTimeMarket.ofSpatial supplierNode bidPriceP capP consumerNode bidPriceD capD
      snd recv susceptance bidPriceF angleLimit compCap).recv = recv := by rfl

@[simp, grind =]
lemma SpaceTimeMarket.ofSpatial_susceptance :
    (SpaceTimeMarket.ofSpatial supplierNode bidPriceP capP consumerNode bidPriceD capD
      snd recv susceptance bidPriceF angleLimit compCap).susceptance = susceptance := by rfl

@[simp, grind =]
lemma SpaceTimeMarket.ofSpatial_bidPriceP (i : S) (t : Unit) :
    (SpaceTimeMarket.ofSpatial supplierNode bidPriceP capP consumerNode bidPriceD capD
      snd recv susceptance bidPriceF angleLimit compCap).bidPriceP i t = bidPriceP i := by rfl

@[simp, grind =]
lemma SpaceTimeMarket.ofSpatial_capP (i : S) (t : Unit) :
    (SpaceTimeMarket.ofSpatial supplierNode bidPriceP capP consumerNode bidPriceD capD
      snd recv susceptance bidPriceF angleLimit compCap).capP i t = capP i := by rfl

@[simp, grind =]
lemma SpaceTimeMarket.ofSpatial_bidPriceD (j : D) (t : Unit) :
    (SpaceTimeMarket.ofSpatial supplierNode bidPriceP capP consumerNode bidPriceD capD
      snd recv susceptance bidPriceF angleLimit compCap).bidPriceD j t = bidPriceD j := by rfl

@[simp, grind =]
lemma SpaceTimeMarket.ofSpatial_capD (j : D) (t : Unit) :
    (SpaceTimeMarket.ofSpatial supplierNode bidPriceP capP consumerNode bidPriceD capD
      snd recv susceptance bidPriceF angleLimit compCap).capD j t = capD j := by rfl

@[simp, grind =]
lemma SpaceTimeMarket.ofSpatial_bidPriceF (l : L) (t : Unit) :
    (SpaceTimeMarket.ofSpatial supplierNode bidPriceP capP consumerNode bidPriceD capD
      snd recv susceptance bidPriceF angleLimit compCap).bidPriceF l t = bidPriceF l := by rfl

@[simp, grind =]
lemma SpaceTimeMarket.ofSpatial_angleLimit (l : L) (t : Unit) :
    (SpaceTimeMarket.ofSpatial supplierNode bidPriceP capP consumerNode bidPriceD capD
      snd recv susceptance bidPriceF angleLimit compCap).angleLimit l t = angleLimit l := by rfl

@[simp, grind =]
lemma SpaceTimeMarket.ofSpatial_compCap (n : N) (t : Unit) :
    (SpaceTimeMarket.ofSpatial supplierNode bidPriceP capP consumerNode bidPriceD capD
      snd recv susceptance bidPriceF angleLimit compCap).compCap n t = compCap n := by rfl

/-- Characterization of `SpaceTimeMarket.Nonneg` for the spatial specialization. -/
lemma SpaceTimeMarket.nonneg_ofSpatial_iff :
    (SpaceTimeMarket.ofSpatial supplierNode bidPriceP capP consumerNode bidPriceD
      capD snd recv susceptance bidPriceF angleLimit compCap).Nonneg ↔
      (∀ i, 0 ≤ bidPriceP i) ∧ (∀ i, 0 ≤ capP i) ∧
      (∀ j, 0 ≤ bidPriceD j) ∧ (∀ j, 0 ≤ capD j) ∧
      (∀ l, 0 ≤ susceptance l) ∧ (∀ l, 0 ≤ bidPriceF l) ∧
      (∀ l, 0 ≤ angleLimit l) ∧ (∀ n, 0 ≤ compCap n) := by
  simp [SpaceTimeMarket.nonneg_iff]

end SpatialSpecialization

/-- Single-bus multi-period temporal market specialization (`N := Unit`, `L := Empty`,
`D := Unit`) with temporal load-shifting virtual links. -/
def SpaceTimeMarket.ofTemporal {T S : Type*}
    (bidPriceP capP : S → T → ℝ) (bidPriceD capD compCap : T → ℝ) :
    SpaceTimeMarket Unit T S Unit Empty where
  supplierNode := fun _ => ()
  bidPriceP := bidPriceP
  capP := capP
  consumerNode := fun _ => ()
  bidPriceD := fun _ t => bidPriceD t
  capD := fun _ t => capD t
  snd := Empty.elim
  recv := Empty.elim
  susceptance := Empty.elim
  bidPriceF := Empty.elim
  angleLimit := Empty.elim
  compCap := fun _ t => compCap t

section TemporalSpecialization

variable {T S : Type*} (bidPriceP capP : S → T → ℝ) (bidPriceD capD compCap : T → ℝ)

@[simp, grind =]
lemma SpaceTimeMarket.ofTemporal_supplierNode (i : S) :
    (SpaceTimeMarket.ofTemporal bidPriceP capP bidPriceD capD compCap).supplierNode i = () := by
  rfl

@[simp, grind =]
lemma SpaceTimeMarket.ofTemporal_consumerNode (j : Unit) :
    (SpaceTimeMarket.ofTemporal bidPriceP capP bidPriceD capD compCap).consumerNode j = () := by
  rfl

@[simp, grind =]
lemma SpaceTimeMarket.ofTemporal_bidPriceP (i : S) (t : T) :
    (SpaceTimeMarket.ofTemporal bidPriceP capP bidPriceD capD compCap).bidPriceP i t =
      bidPriceP i t := by rfl

@[simp, grind =]
lemma SpaceTimeMarket.ofTemporal_capP (i : S) (t : T) :
    (SpaceTimeMarket.ofTemporal bidPriceP capP bidPriceD capD compCap).capP i t = capP i t := by
  rfl

@[simp, grind =]
lemma SpaceTimeMarket.ofTemporal_bidPriceD (j : Unit) (t : T) :
    (SpaceTimeMarket.ofTemporal bidPriceP capP bidPriceD capD compCap).bidPriceD j t =
      bidPriceD t := by rfl

@[simp, grind =]
lemma SpaceTimeMarket.ofTemporal_capD (j : Unit) (t : T) :
    (SpaceTimeMarket.ofTemporal bidPriceP capP bidPriceD capD compCap).capD j t = capD t := by rfl

@[simp, grind =]
lemma SpaceTimeMarket.ofTemporal_compCap (n : Unit) (t : T) :
    (SpaceTimeMarket.ofTemporal bidPriceP capP bidPriceD capD compCap).compCap n t =
      compCap t := by rfl

/-- Characterization of `SpaceTimeMarket.Nonneg` for the temporal specialization. -/
lemma SpaceTimeMarket.nonneg_ofTemporal_iff :
    (SpaceTimeMarket.ofTemporal bidPriceP capP bidPriceD capD compCap).Nonneg ↔
      (∀ i t, 0 ≤ bidPriceP i t) ∧ (∀ i t, 0 ≤ capP i t) ∧
      (∀ t, 0 ≤ bidPriceD t) ∧ (∀ t, 0 ≤ capD t) ∧ (∀ t, 0 ≤ compCap t) := by
  simp [SpaceTimeMarket.nonneg_iff, SpaceTimeMarket.ofTemporal]

end TemporalSpecialization

/-! ### 2. Directed transmission edges and primal clearing problem -/

/-- Directed transmission edge `k ∈ L × Bool`, pairing each undirected line `l` with forward
(`true`) and reverse (`false`) orientations. -/
abbrev STDirEdge (L : Type*) := L × Bool

/-- Sending node of a directed transmission edge. -/
def stDirSnd {N T S D L : Type*} (M : SpaceTimeMarket N T S D L) (k : STDirEdge L) : N :=
  if k.2 then M.snd k.1 else M.recv k.1

/-- Receiving node of a directed transmission edge. -/
def stDirRec {N T S D L : Type*} (M : SpaceTimeMarket N T S D L) (k : STDirEdge L) : N :=
  if k.2 then M.recv k.1 else M.snd k.1

/-- Bid price of a directed transmission edge at period `t`. -/
def stDirBidPrice {N T S D L : Type*}
    (M : SpaceTimeMarket N T S D L) (k : STDirEdge L) (t : T) : ℝ :=
  M.bidPriceF k.1 t

lemma stDirSnd_def {N T S D L : Type*} (M : SpaceTimeMarket N T S D L) (k : STDirEdge L) :
    stDirSnd M k = if k.2 then M.snd k.1 else M.recv k.1 := by rfl

lemma stDirRec_def {N T S D L : Type*} (M : SpaceTimeMarket N T S D L) (k : STDirEdge L) :
    stDirRec M k = if k.2 then M.recv k.1 else M.snd k.1 := by rfl

lemma stDirBidPrice_def {N T S D L : Type*}
    (M : SpaceTimeMarket N T S D L) (k : STDirEdge L) (t : T) :
    stDirBidPrice M k t = M.bidPriceF k.1 t := by rfl

@[simp, grind =]
lemma stDirSnd_true {N T S D L : Type*} (M : SpaceTimeMarket N T S D L) (l : L) :
    stDirSnd M (l, true) = M.snd l := by rfl

@[simp, grind =]
lemma stDirSnd_false {N T S D L : Type*} (M : SpaceTimeMarket N T S D L) (l : L) :
    stDirSnd M (l, false) = M.recv l := by rfl

@[simp, grind =]
lemma stDirRec_true {N T S D L : Type*} (M : SpaceTimeMarket N T S D L) (l : L) :
    stDirRec M (l, true) = M.recv l := by rfl

@[simp, grind =]
lemma stDirRec_false {N T S D L : Type*} (M : SpaceTimeMarket N T S D L) (l : L) :
    stDirRec M (l, false) = M.snd l := by rfl

@[simp, grind =]
lemma stDirBidPrice_apply {N T S D L : Type*}
    (M : SpaceTimeMarket N T S D L) (k : STDirEdge L) (t : T) :
    stDirBidPrice M k t = M.bidPriceF k.1 t := by rfl

/-- Primal allocation vector `(d, p, f, \theta, \delta)` for the space-time market clearing
problem. -/
@[ext]
structure STPrimalSol (N T S D L V : Type*) where
  /-- Cleared demand `d_{j,t}` for consumer `j` at period `t`. -/
  d : D → T → ℝ
  /-- Cleared generation `p_{i,t}` for supplier `i` at period `t`. -/
  p : S → T → ℝ
  /-- Directed transmission flow `f_{k,t}` on edge `k` at period `t`. -/
  f : STDirEdge L → T → ℝ
  /-- Bus phase angle `\theta_{n,t}` at node `n` and period `t`. -/
  θ : N → T → ℝ
  /-- Virtual link flow `\delta_v` along virtual link `v`. -/
  δ : V → ℝ

/-- Zero primal allocation `(0, 0, 0, 0, 0)`. -/
def STPrimalSol.zero {N T S D L V : Type*} : STPrimalSol N T S D L V :=
  ⟨0, 0, 0, 0, 0⟩

@[simp, grind =]
lemma STPrimalSol.zero_d {N T S D L V : Type*} (j : D) (t : T) :
    (STPrimalSol.zero : STPrimalSol N T S D L V).d j t = 0 := by rfl

@[simp, grind =]
lemma STPrimalSol.zero_p {N T S D L V : Type*} (i : S) (t : T) :
    (STPrimalSol.zero : STPrimalSol N T S D L V).p i t = 0 := by rfl

@[simp, grind =]
lemma STPrimalSol.zero_f {N T S D L V : Type*} (k : STDirEdge L) (t : T) :
    (STPrimalSol.zero : STPrimalSol N T S D L V).f k t = 0 := by rfl

@[simp, grind =]
lemma STPrimalSol.zero_θ {N T S D L V : Type*} (n : N) (t : T) :
    (STPrimalSol.zero : STPrimalSol N T S D L V).θ n t = 0 := by rfl

@[simp, grind =]
lemma STPrimalSol.zero_δ {N T S D L V : Type*} (v : V) :
    (STPrimalSol.zero : STPrimalSol N T S D L V).δ v = 0 := by rfl

/-- Net computing load withdrawn at space-time node `(n, t)` after incoming and outgoing
virtual-link shifts. -/
def withdrawnLoad {N T S D L V : Type*} [Fintype D] [Fintype V] [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (x : STPrimalSol N T S D L V) (n : N) (t : T) : ℝ :=
  (∑ j with M.consumerNode j = n, x.d j t) +
    (∑ v with (links v).recv = (n, t), x.δ v) -
    (∑ v with (links v).snd = (n, t), x.δ v)

lemma withdrawnLoad_def {N T S D L V : Type*} [Fintype D] [Fintype V]
    [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (x : STPrimalSol N T S D L V) (n : N) (t : T) :
    withdrawnLoad M links x n t =
      (∑ j with M.consumerNode j = n, x.d j t) +
        (∑ v with (links v).recv = (n, t), x.δ v) -
        (∑ v with (links v).snd = (n, t), x.δ v) := by rfl

@[simp, grind =]
lemma withdrawnLoad_zero {N T S D L V : Type*} [Fintype D] [Fintype V]
    [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T) (n : N) (t : T) :
    withdrawnLoad M links STPrimalSol.zero n t = 0 := by
  simp [withdrawnLoad_def]

/-- Inner feasibility conditions `(d, p, \theta, \delta) \in \mathcal{C}` and
`f \in \mathcal{F}` (DC Kirchhoff voltage law, box capacities, and phase-angle limits). -/
def IsSTInnerFeasible {N T S D L V : Type*}
    (M : SpaceTimeMarket N T S D L) (δbar : V → ℝ) (x : STPrimalSol N T S D L V) : Prop :=
  (∀ l t, x.f (l, true) t - x.f (l, false) t =
    M.susceptance l * (x.θ (M.snd l) t - x.θ (M.recv l) t)) ∧
  (∀ j t, 0 ≤ x.d j t ∧ x.d j t ≤ M.capD j t) ∧
  (∀ i t, 0 ≤ x.p i t ∧ x.p i t ≤ M.capP i t) ∧
  (∀ l t, -M.angleLimit l t ≤ x.θ (M.recv l) t - x.θ (M.snd l) t ∧
    x.θ (M.recv l) t - x.θ (M.snd l) t ≤ M.angleLimit l t) ∧
  (∀ v, 0 ≤ x.δ v ∧ x.δ v ≤ δbar v) ∧
  (∀ k t, 0 ≤ x.f k t)

lemma isSTInnerFeasible_def {N T S D L V : Type*}
    (M : SpaceTimeMarket N T S D L) (δbar : V → ℝ) (x : STPrimalSol N T S D L V) :
    IsSTInnerFeasible M δbar x =
      ((∀ l t, x.f (l, true) t - x.f (l, false) t =
        M.susceptance l * (x.θ (M.snd l) t - x.θ (M.recv l) t)) ∧
       (∀ j t, 0 ≤ x.d j t ∧ x.d j t ≤ M.capD j t) ∧
       (∀ i t, 0 ≤ x.p i t ∧ x.p i t ≤ M.capP i t) ∧
       (∀ l t, -M.angleLimit l t ≤ x.θ (M.recv l) t - x.θ (M.snd l) t ∧
         x.θ (M.recv l) t - x.θ (M.snd l) t ≤ M.angleLimit l t) ∧
       (∀ v, 0 ≤ x.δ v ∧ x.δ v ≤ δbar v) ∧ (∀ k t, 0 ≤ x.f k t)) := by rfl

@[simp, grind =]
lemma isSTInnerFeasible_iff {N T S D L V : Type*}
    (M : SpaceTimeMarket N T S D L) (δbar : V → ℝ) (x : STPrimalSol N T S D L V) :
    IsSTInnerFeasible M δbar x ↔
      (∀ l t, x.f (l, true) t - x.f (l, false) t =
        M.susceptance l * (x.θ (M.snd l) t - x.θ (M.recv l) t)) ∧
      (∀ j t, 0 ≤ x.d j t ∧ x.d j t ≤ M.capD j t) ∧
      (∀ i t, 0 ≤ x.p i t ∧ x.p i t ≤ M.capP i t) ∧
      (∀ l t, -M.angleLimit l t ≤ x.θ (M.recv l) t - x.θ (M.snd l) t ∧
        x.θ (M.recv l) t - x.θ (M.snd l) t ≤ M.angleLimit l t) ∧
      (∀ v, 0 ≤ x.δ v ∧ x.δ v ≤ δbar v) ∧ (∀ k t, 0 ≤ x.f k t) := by rfl

/-- Primal feasibility for the space-time market clearing linear program: nodal power balance,
DC Kirchhoff voltage law, computing capacity bounds, and variable box constraints. -/
def IsSTPrimalFeasible {N T S D L V : Type*} [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (δbar : V → ℝ) (x : STPrimalSol N T S D L V) : Prop :=
  (∀ n t,
    (∑ k with stDirRec M k = n, x.f k t) + (∑ i with M.supplierNode i = n, x.p i t) +
      (∑ v with (links v).snd = (n, t), x.δ v) =
    (∑ k with stDirSnd M k = n, x.f k t) + (∑ j with M.consumerNode j = n, x.d j t) +
      (∑ v with (links v).recv = (n, t), x.δ v)) ∧
  (∀ l t, x.f (l, true) t - x.f (l, false) t =
    M.susceptance l * (x.θ (M.snd l) t - x.θ (M.recv l) t)) ∧
  (∀ n t, 0 ≤ withdrawnLoad M links x n t ∧ withdrawnLoad M links x n t ≤ M.compCap n t) ∧
  (∀ j t, 0 ≤ x.d j t ∧ x.d j t ≤ M.capD j t) ∧
  (∀ i t, 0 ≤ x.p i t ∧ x.p i t ≤ M.capP i t) ∧
  (∀ l t, -M.angleLimit l t ≤ x.θ (M.recv l) t - x.θ (M.snd l) t ∧
    x.θ (M.recv l) t - x.θ (M.snd l) t ≤ M.angleLimit l t) ∧
  (∀ v, 0 ≤ x.δ v ∧ x.δ v ≤ δbar v) ∧
  (∀ k t, 0 ≤ x.f k t)

lemma isSTPrimalFeasible_def {N T S D L V : Type*}
    [Fintype S] [Fintype D] [Fintype L] [Fintype V] [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (δbar : V → ℝ) (x : STPrimalSol N T S D L V) :
    IsSTPrimalFeasible M links δbar x =
      ((∀ n t,
        (∑ k with stDirRec M k = n, x.f k t) + (∑ i with M.supplierNode i = n, x.p i t) +
          (∑ v with (links v).snd = (n, t), x.δ v) =
        (∑ k with stDirSnd M k = n, x.f k t) + (∑ j with M.consumerNode j = n, x.d j t) +
          (∑ v with (links v).recv = (n, t), x.δ v)) ∧
       (∀ l t, x.f (l, true) t - x.f (l, false) t =
         M.susceptance l * (x.θ (M.snd l) t - x.θ (M.recv l) t)) ∧
       (∀ n t, 0 ≤ withdrawnLoad M links x n t ∧ withdrawnLoad M links x n t ≤ M.compCap n t) ∧
       (∀ j t, 0 ≤ x.d j t ∧ x.d j t ≤ M.capD j t) ∧
       (∀ i t, 0 ≤ x.p i t ∧ x.p i t ≤ M.capP i t) ∧
       (∀ l t, -M.angleLimit l t ≤ x.θ (M.recv l) t - x.θ (M.snd l) t ∧
         x.θ (M.recv l) t - x.θ (M.snd l) t ≤ M.angleLimit l t) ∧
       (∀ v, 0 ≤ x.δ v ∧ x.δ v ≤ δbar v) ∧ (∀ k t, 0 ≤ x.f k t)) := by rfl

@[simp, grind =]
lemma isSTPrimalFeasible_iff {N T S D L V : Type*}
    [Fintype S] [Fintype D] [Fintype L] [Fintype V] [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (δbar : V → ℝ) (x : STPrimalSol N T S D L V) :
    IsSTPrimalFeasible M links δbar x ↔
      (∀ n t,
        (∑ k with stDirRec M k = n, x.f k t) + (∑ i with M.supplierNode i = n, x.p i t) +
          (∑ v with (links v).snd = (n, t), x.δ v) =
        (∑ k with stDirSnd M k = n, x.f k t) + (∑ j with M.consumerNode j = n, x.d j t) +
          (∑ v with (links v).recv = (n, t), x.δ v)) ∧
      (∀ l t, x.f (l, true) t - x.f (l, false) t =
        M.susceptance l * (x.θ (M.snd l) t - x.θ (M.recv l) t)) ∧
      (∀ n t, 0 ≤ withdrawnLoad M links x n t ∧ withdrawnLoad M links x n t ≤ M.compCap n t) ∧
      (∀ j t, 0 ≤ x.d j t ∧ x.d j t ≤ M.capD j t) ∧
      (∀ i t, 0 ≤ x.p i t ∧ x.p i t ≤ M.capP i t) ∧
      (∀ l t, -M.angleLimit l t ≤ x.θ (M.recv l) t - x.θ (M.snd l) t ∧
        x.θ (M.recv l) t - x.θ (M.snd l) t ≤ M.angleLimit l t) ∧
      (∀ v, 0 ≤ x.δ v ∧ x.δ v ≤ δbar v) ∧ (∀ k t, 0 ≤ x.f k t) := by rfl

/-- Every primal feasible solution satisfies the inner feasibility conditions. -/
lemma IsSTPrimalFeasible.to_isSTInnerFeasible {N T S D L V : Type*}
    [Fintype S] [Fintype D] [Fintype L] [Fintype V] [DecidableEq N] [DecidableEq T]
    {M : SpaceTimeMarket N T S D L} {links : V → VirtualLink N T}
    {δbar : V → ℝ} {x : STPrimalSol N T S D L V} (hx : IsSTPrimalFeasible M links δbar x) :
    IsSTInnerFeasible M δbar x := by
  rw [isSTPrimalFeasible_iff] at hx
  rw [isSTInnerFeasible_iff]
  exact ⟨hx.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2.1, hx.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2⟩

/-- Primal objective function (negative social surplus) minimized in the space-time clearing
problem. -/
def stPrimalObj {N T S D L V : Type*}
    [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (x : STPrimalSol N T S D L V) : ℝ :=
  (∑ t, ((∑ i, M.bidPriceP i t * x.p i t) + (∑ k, stDirBidPrice M k t * x.f k t) -
    (∑ j, M.bidPriceD j t * x.d j t))) + (∑ v, (links v).bidPrice * x.δ v)

lemma stPrimalObj_def {N T S D L V : Type*}
    [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (x : STPrimalSol N T S D L V) :
    stPrimalObj M links x =
      (∑ t, ((∑ i, M.bidPriceP i t * x.p i t) + (∑ k, stDirBidPrice M k t * x.f k t) -
        (∑ j, M.bidPriceD j t * x.d j t))) + (∑ v, (links v).bidPrice * x.δ v) := by rfl

@[simp, grind =]
lemma stPrimalObj_zero {N T S D L V : Type*}
    [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T) :
    stPrimalObj M links STPrimalSol.zero = 0 := by
  simp [stPrimalObj_def]

/-- Total social surplus `-stPrimalObj M links x` generated by allocation `x`. -/
def stSocialSurplus {N T S D L V : Type*}
    [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (x : STPrimalSol N T S D L V) : ℝ :=
  -stPrimalObj M links x

lemma stSocialSurplus_def {N T S D L V : Type*}
    [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (x : STPrimalSol N T S D L V) :
    stSocialSurplus M links x = -stPrimalObj M links x := by rfl

@[simp, grind =]
lemma stSocialSurplus_zero {N T S D L V : Type*}
    [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T) :
    stSocialSurplus M links STPrimalSol.zero = 0 := by
  simp [stSocialSurplus_def]

/-- Primal optimality for the space-time market clearing problem. -/
def IsSTPrimalOptimal {N T S D L V : Type*}
    [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V] [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (δbar : V → ℝ) (x : STPrimalSol N T S D L V) : Prop :=
  IsSTPrimalFeasible M links δbar x ∧
    ∀ x', IsSTPrimalFeasible M links δbar x' → stPrimalObj M links x ≤ stPrimalObj M links x'

lemma isSTPrimalOptimal_def {N T S D L V : Type*}
    [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V] [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (δbar : V → ℝ) (x : STPrimalSol N T S D L V) :
    IsSTPrimalOptimal M links δbar x =
      (IsSTPrimalFeasible M links δbar x ∧
        ∀ x', IsSTPrimalFeasible M links δbar x' →
          stPrimalObj M links x ≤ stPrimalObj M links x') := by rfl

@[simp, grind =]
lemma isSTPrimalOptimal_iff {N T S D L V : Type*}
    [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V] [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (δbar : V → ℝ) (x : STPrimalSol N T S D L V) :
    IsSTPrimalOptimal M links δbar x ↔
      IsSTPrimalFeasible M links δbar x ∧
        ∀ x', IsSTPrimalFeasible M links δbar x' →
          stPrimalObj M links x ≤ stPrimalObj M links x' := by rfl

/-- The zero allocation `(0, 0, 0, 0, 0)` is primal feasible whenever the market and virtual-link
capacities are nonnegative. -/
theorem zero_isSTPrimalFeasible {N T S D L V : Type*}
    [Fintype S] [Fintype D] [Fintype L] [Fintype V] [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T) (δbar : V → ℝ)
    (hM : M.Nonneg) (hδ : ∀ v, 0 ≤ δbar v) :
    IsSTPrimalFeasible M links δbar STPrimalSol.zero := by
  rw [SpaceTimeMarket.nonneg_iff] at hM
  rcases hM with ⟨_, hcapP, _, hcapD, _, _, hang, hcomp⟩
  rw [isSTPrimalFeasible_iff]
  refine ⟨fun _ _ => by simp, fun _ _ => by simp, fun n t => ?_,
    fun j t => ⟨le_rfl, hcapD j t⟩, fun i t => ⟨le_rfl, hcapP i t⟩,
    fun l t => ⟨by simpa using hang l t, by simpa using hang l t⟩,
    fun v => ⟨le_rfl, hδ v⟩, fun _ _ => le_rfl⟩
  rw [withdrawnLoad_zero]
  exact ⟨le_rfl, hcomp n t⟩

private lemma neg_abs_mul_le_mul {a z u : ℝ} (hz0 : 0 ≤ z) (hzu : z ≤ u) :
    -(|a| * u) ≤ a * z := by
  have h1 : -(|a| * z) ≤ a * z := by
    rw [← neg_mul]
    exact mul_le_mul_of_nonneg_right (neg_abs_le a) hz0
  have h2 : |a| * z ≤ |a| * u := mul_le_mul_of_nonneg_left hzu (abs_nonneg a)
  linarith

/-- The primal objective `stPrimalObj` is bounded below on all primal feasible points whenever
`M.Nonneg` holds. -/
theorem bddBelow_stPrimalObj {N T S D L V : Type*}
    [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V] [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T) (δbar : V → ℝ)
    (hM : M.Nonneg) :
    BddBelow (stPrimalObj M links '' {x | IsSTPrimalFeasible M links δbar x}) := by
  rw [SpaceTimeMarket.nonneg_iff] at hM
  rcases hM with ⟨hbpP, _, hbpD, _, _, hbpF, _, _⟩
  refine ⟨-(∑ t, ∑ j, M.bidPriceD j t * M.capD j t) -
    (∑ v, |(links v).bidPrice| * δbar v), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  change IsSTPrimalFeasible M links δbar x at hx
  rw [isSTPrimalFeasible_iff] at hx
  rcases hx with ⟨_, _, _, hd, hp, _, hδx, hf⟩
  have ht : ∀ t, -(∑ j, M.bidPriceD j t * M.capD j t) ≤
      (∑ i, M.bidPriceP i t * x.p i t) + (∑ k, stDirBidPrice M k t * x.f k t) -
      (∑ j, M.bidPriceD j t * x.d j t) := fun t => by
    have hpSum : 0 ≤ ∑ i, M.bidPriceP i t * x.p i t :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hbpP i t) (hp i t).1
    have hfSum : 0 ≤ ∑ k, stDirBidPrice M k t * x.f k t :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hbpF k.1 t) (hf k t)
    have hdSum : ∑ j, M.bidPriceD j t * x.d j t ≤ ∑ j, M.bidPriceD j t * M.capD j t :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hd j t).2 (hbpD j t)
    linarith
  have hv : -(∑ v, |(links v).bidPrice| * δbar v) ≤ ∑ v, (links v).bidPrice * x.δ v := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun v _ => neg_abs_mul_le_mul (hδx v).1 (hδx v).2
  have hts : -(∑ t, ∑ j, M.bidPriceD j t * M.capD j t) ≤
      ∑ t, ((∑ i, M.bidPriceP i t * x.p i t) + (∑ k, stDirBidPrice M k t * x.f k t) -
        (∑ j, M.bidPriceD j t * x.d j t)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun t _ => ht t
  rw [stPrimalObj_def]
  linarith

/-- Perturbed virtual-link capacity vector `\bar{\delta}^\epsilon` obtained by adding `\epsilon`
to link `v₀` while leaving all other link capacities unchanged (`\mathcal{M}(\epsilon)`). -/
def expandVirtualLinkCap {V : Type*} [DecidableEq V]
    (δbar₀ : V → ℝ) (v₀ : V) (ε : ℝ) (v : V) : ℝ :=
  if v = v₀ then δbar₀ v₀ + ε else δbar₀ v

lemma expandVirtualLinkCap_def {V : Type*} [DecidableEq V]
    (δbar₀ : V → ℝ) (v₀ : V) (ε : ℝ) (v : V) :
    expandVirtualLinkCap δbar₀ v₀ ε v = if v = v₀ then δbar₀ v₀ + ε else δbar₀ v := by rfl

@[simp, grind =]
lemma expandVirtualLinkCap_self {V : Type*} [DecidableEq V]
    (δbar₀ : V → ℝ) (v₀ : V) (ε : ℝ) :
    expandVirtualLinkCap δbar₀ v₀ ε v₀ = δbar₀ v₀ + ε := by
  simp [expandVirtualLinkCap_def]

@[simp, grind =]
lemma expandVirtualLinkCap_of_ne {V : Type*} [DecidableEq V]
    (δbar₀ : V → ℝ) {v₀ v : V} (ε : ℝ) (h : v ≠ v₀) :
    expandVirtualLinkCap δbar₀ v₀ ε v = δbar₀ v := by
  simp [expandVirtualLinkCap_def, h]

@[simp, grind =]
lemma expandVirtualLinkCap_zero {V : Type*} [DecidableEq V]
    (δbar₀ : V → ℝ) (v₀ : V) :
    expandVirtualLinkCap δbar₀ v₀ 0 = δbar₀ := by
  ext v
  by_cases h : v = v₀
  · subst h; simp
  · simp [h]

lemma expandVirtualLinkCap_add {V : Type*} [DecidableEq V]
    (δbar₀ : V → ℝ) (v₀ : V) (ε₁ ε₂ : ℝ) :
    expandVirtualLinkCap (expandVirtualLinkCap δbar₀ v₀ ε₁) v₀ ε₂ =
      expandVirtualLinkCap δbar₀ v₀ (ε₁ + ε₂) := by
  ext v
  by_cases h : v = v₀
  · subst h; simp [add_assoc]
  · simp [h]

end Papers.arxiv_2105_11416
