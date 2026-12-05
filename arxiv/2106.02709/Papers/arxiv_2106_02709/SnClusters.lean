module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaš Šemrl, "Domain Range Semigroups and
   Finite Representations", arXiv:2106.02709, https://arxiv.org/abs/2106.02709. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02709.SnStructure
public import Papers.arxiv_2106_02709.Networks

/-!
# Cluster-State Networks for `S_n`

Structured cluster-state representation of closed networks over `S_n` used to implement Eloise's
winning strategy in `Γ_n(S_n)` (Section 5, `lem:ws`, `main.tex:377-471` of Jaš Šemrl,
*Domain Range Semigroups and Finite Representations*, `arXiv:2106.02709`).

## Main definitions

* `Papers.arxiv_2106_02709.NodeSort`, `ClusterState`: node-sorted closed-network states over
  `Sn n`.
* `Papers.arxiv_2106_02709.ClusterState.Valid`, `ClusterState.abSlack`: structural closure
  invariants and cyclic `ab_i` slack budget.
* `Papers.arxiv_2106_02709.ClusterState.addFreshR`, `addFreshD`, `addMToCluster`,
  `addFreshCluster`: cluster-preserving network extensions.
-/

public section

namespace Papers.arxiv_2106_02709

/-! ### Cluster-State Invariant for Eloise's Strategy in `Γ_n(S_n)` -/

/-- Node sorts in Eloise's closed networks over `S_n` (`main.tex:383-468`). Each cluster
`(i, cid)` pairs one `ε_i`-node with one or more `m_i`-nodes. -/
inductive NodeSort (n : ℕ) : Type
  /-- Domain node `D`. -/
  | nodeD
  /-- Range node `R`. -/
  | nodeR
  /-- Middle node `m_i` in cluster `cid`. -/
  | nodeM (i : Fin (2 * n + 1)) (cid : ℕ)
  /-- Upper node `ε_i` in cluster `cid`. -/
  | nodeE (i : Fin (2 * n + 1)) (cid : ℕ)
  deriving DecidableEq

/-- Structured state generating a closed network `C.toNetwork : Network (Sn n)` with a single
forbidden label `botVal ∈ ⊥(botX, botY)`. -/
structure ClusterState (n : ℕ) where
  /-- Number of nodes in the network. -/
  size : ℕ
  /-- Sort assigned to each node. -/
  sort : Fin size → NodeSort n
  /-- Strict upper bound on allocated cluster identifiers. -/
  nextCid : ℕ
  /-- `touchD u i cid` records that `D`-node `u` touches cluster `(i, cid)`. -/
  touchD : Fin size → Fin (2 * n + 1) → ℕ → Prop
  /-- `touchR i cid w` records that cluster `(i, cid)` touches `R`-node `w`. -/
  touchR : Fin (2 * n + 1) → ℕ → Fin size → Prop
  /-- Direct `a_i`-edge between a `D`-node and an `m_i`-node. -/
  edgeA : Fin size → Fin size → Prop
  /-- Direct `b_i`-edge between an `m_i`-node and an `R`-node. -/
  edgeB : Fin size → Fin size → Prop
  /-- Direct `ab_k`-edge between a `D`-node and an `R`-node. -/
  edgeAB : Fin size → Fin size → Fin (2 * n + 1) → Prop
  /-- Source node of the single forbidden label. -/
  botX : Fin size
  /-- Target node of the single forbidden label. -/
  botY : Fin size
  /-- Single forbidden label placed on `(botX, botY)`. -/
  botVal : Sn n

namespace ClusterState

/-- Deterministic positive edge labels `⊤(x, y)` determined by a `ClusterState n`. -/
@[expose]
def edgeTop {n : ℕ} (C : ClusterState n) (x y : Fin C.size) : Set (Sn n) :=
  {s |
    (x = y ∧ C.sort x = .nodeD ∧ s = .domD) ∨
    (x = y ∧ C.sort x = .nodeR ∧ s = .ranR) ∨
    (x = y ∧ ∃ i cid, C.sort x = .nodeM i cid ∧ (s = .m i ∨ s = .cd i)) ∨
    (x ≠ y ∧ ∃ i cid, C.sort x = .nodeM i cid ∧ C.sort y = .nodeM i cid ∧ s = .cd i) ∨
    (x = y ∧ ∃ i cid, C.sort x = .nodeE i cid ∧ s = .eps i) ∨
    (∃ i cid, C.sort x = .nodeM i cid ∧ C.sort y = .nodeE i cid ∧ s = .c i) ∨
    (∃ i cid, C.sort x = .nodeE i cid ∧ C.sort y = .nodeM i cid ∧ s = .d i) ∨
    (∃ i cid, C.sort x = .nodeD ∧ C.sort y = .nodeE i cid ∧ C.touchD x i cid ∧ s = .ac i) ∨
    (∃ i cid, C.sort x = .nodeD ∧ C.sort y = .nodeM i cid ∧
      ((s = .acd i ∧ C.touchD x i cid) ∨ (s = .a i ∧ C.edgeA x y))) ∨
    (∃ i cid, C.sort x = .nodeE i cid ∧ C.sort y = .nodeR ∧ C.touchR i cid y ∧ s = .db i) ∨
    (∃ i cid, C.sort x = .nodeM i cid ∧ C.sort y = .nodeR ∧
      ((s = .cdb i ∧ C.touchR i cid y) ∨ (s = .b i ∧ C.edgeB x y))) ∨
    (C.sort x = .nodeD ∧ C.sort y = .nodeR ∧ ∃ k, s = .ab k ∧ C.edgeAB x y k)}

/-- Network induced by a `ClusterState n`. -/
@[expose]
def toNetwork {n : ℕ} (C : ClusterState n) : Network (Sn n) where
  size := C.size
  top := C.edgeTop
  bot x y := if x = C.botX ∧ y = C.botY then {C.botVal} else ∅

/-- Size of `C.toNetwork`. -/
@[simp]
theorem size_toNetwork {n : ℕ} (C : ClusterState n) : C.toNetwork.size = C.size := rfl

/-- Positive edge labels of `C.toNetwork`. -/
@[simp]
theorem toNetwork_top {n : ℕ} (C : ClusterState n) (x y : Fin C.size) :
    C.toNetwork.top x y = C.edgeTop x y := rfl

/-- Negative edge label of `C.toNetwork` at `(C.botX, C.botY)`. -/
@[simp]
theorem toNetwork_bot_self {n : ℕ} (C : ClusterState n) :
    C.toNetwork.bot C.botX C.botY = {C.botVal} := by
  simp [toNetwork]

/-- Negative label membership in `C.toNetwork.bot` at coordinates matching `C.botX` and `C.botY`. -/
theorem mem_toNetwork_bot_of_val {n : ℕ} (C : ClusterState n) {x y : Fin C.toNetwork.size}
    (hx : x.1 = C.botX.1) (hy : y.1 = C.botY.1) : C.botVal ∈ C.toNetwork.bot x y := by
  dsimp only [toNetwork] at x y ⊢
  rw [Fin.ext hx, Fin.ext hy]
  simp

/-- Structural invariants ensuring `C.toNetwork` is closed under `domRan`, `compDom`, and `comp`
(Choice 1) and that `C.nextCid` exceeds all used cluster identifiers. -/
structure Valid {n : ℕ} (C : ClusterState n) : Prop where
  /-- Every `m_i`-node belongs to a cluster with an `ε_i`-node. -/
  hasE : ∀ x i cid, C.sort x = .nodeM i cid → ∃ y, C.sort y = .nodeE i cid
  /-- Each cluster has at most one `ε_i`-node. -/
  uniqE : ∀ y₁ y₂ i cid, C.sort y₁ = .nodeE i cid → C.sort y₂ = .nodeE i cid → y₁ = y₂
  /-- Every `ε_i`-node belongs to a cluster with at least one `m_i`-node. -/
  hasM : ∀ y i cid, C.sort y = .nodeE i cid → ∃ x, C.sort x = .nodeM i cid
  /-- Direct `a_i`-edges imply `touchD` to the target cluster. -/
  edgeA_touch : ∀ u x i cid, C.sort u = .nodeD → C.sort x = .nodeM i cid →
    C.edgeA u x → C.touchD u i cid
  /-- Direct `b_i`-edges imply `touchR` from the source cluster. -/
  edgeB_touch : ∀ x w i cid, C.sort x = .nodeM i cid → C.sort w = .nodeR →
    C.edgeB x w → C.touchR i cid w
  /-- Touching a cluster on both sides forces `ab_{i+1}`. -/
  bridge_next : ∀ u w i cid, C.sort u = .nodeD → C.sort w = .nodeR →
    C.touchD u i cid → C.touchR i cid w → C.edgeAB u w (nextIdx i)
  /-- Matching direct `a_i`- and `b_i`-edges through a common `m_i`-node force `ab_i`. -/
  bridge_direct : ∀ u x w i cid, C.sort u = .nodeD → C.sort x = .nodeM i cid →
    C.sort w = .nodeR → C.edgeA u x → C.edgeB x w → C.edgeAB u w i
  /-- All `m_i`-node cluster IDs are strictly below `nextCid`. -/
  cid_sortM : ∀ x i cid, C.sort x = .nodeM i cid → cid < C.nextCid
  /-- All `ε_i`-node cluster IDs are strictly below `nextCid`. -/
  cid_sortE : ∀ x i cid, C.sort x = .nodeE i cid → cid < C.nextCid
  /-- All `touchD` cluster IDs are strictly below `nextCid`. -/
  cid_touchD : ∀ u i cid, C.touchD u i cid → cid < C.nextCid
  /-- All `touchR` cluster IDs are strictly below `nextCid`. -/
  cid_touchR : ∀ w i cid, C.touchR i cid w → cid < C.nextCid

/-- Remaining slack `k`: `botVal` cannot be reached on `(botX, botY)` within `k` steps of
incrementing `ab_i ↦ ab_{i+1}`. -/
@[expose]
def abSlack {n : ℕ} (C : ClusterState n) (k : ℕ) : Prop :=
  match C.botVal with
  | .ab j => ∀ i, Sn.ab i ∈ C.edgeTop C.botX C.botY → k < cycDist i j
  | _ => C.botVal ∉ C.edgeTop C.botX C.botY

/-- Introduce `C.abSlack k` when `C.botVal` is absent and no `ab_j` lies on `(botX, botY)`. -/
theorem abSlack_of_not_mem_and_no_ab {n : ℕ} {C : ClusterState n} {k : ℕ}
    (hnot : C.botVal ∉ C.edgeTop C.botX C.botY)
    (hnoab : ∀ j, Sn.ab j ∉ C.edgeTop C.botX C.botY) : C.abSlack k := by
  unfold abSlack
  cases h : C.botVal with
  | ab j => intro i hi; exact (hnoab i hi).elim
  | _ => simpa [h] using hnot

/-- Introduce `C.abSlack k` when `C.botVal = .ab j`. -/
theorem abSlack_of_botVal_ab {n : ℕ} {C : ClusterState n} {k : ℕ} {j : Fin (2 * n + 1)}
    (h : C.botVal = .ab j) (hab : ∀ i, Sn.ab i ∈ C.edgeTop C.botX C.botY → k < cycDist i j) :
    C.abSlack k := by
  unfold abSlack
  rw [h]
  exact hab

/-- Introduce `C.abSlack k` when `C.botVal` is not of the form `.ab j`. -/
theorem abSlack_of_not_ab {n : ℕ} {C : ClusterState n} {k : ℕ}
    (h : ∀ j, C.botVal ≠ .ab j) (hnot : C.botVal ∉ C.edgeTop C.botX C.botY) : C.abSlack k := by
  unfold abSlack
  cases hv : C.botVal with
  | ab j => exact (h j hv).elim
  | _ => simpa [hv] using hnot

theorem edgeTop_ne_zero {n : ℕ} {C : ClusterState n} {x y : Fin C.size}
    (h : Sn.zero ∈ C.edgeTop x y) : False := by
  rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, h | h⟩ | ⟨_, _, _, _, _, h⟩ |
    ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
    ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩ |
    ⟨_, _, _, h, _⟩ <;> cases h

theorem edgeTop_dr_refl {n : ℕ} {C : ClusterState n} {x y : Fin C.size} {s t : Sn n}
    (hs : s ∈ C.edgeTop x y) (hdr : s = drDom t ∨ s = drRan t) : x = y := by
  have hDR : snIsDR s = true := (snIsDR_iff s).mpr ⟨t, hdr.imp Eq.symm Eq.symm⟩
  rcases hs with ⟨hxy, _, _⟩ | ⟨hxy, _, _⟩ | ⟨hxy, _⟩ | ⟨_, _, _, _, _, rfl⟩ |
    ⟨hxy, _⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨_, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨_, _, _, rfl, _⟩
  · exact hxy
  · exact hxy
  · exact hxy
  · simp at hDR
  · exact hxy
  · simp at hDR
  · simp at hDR
  · simp at hDR
  · simp at hDR
  · simp at hDR
  · simp at hDR
  · simp at hDR
  · simp at hDR
  · simp at hDR

theorem consistent_of_abSlack {n : ℕ} {C : ClusterState n} {k : ℕ}
    (hs : C.abSlack k) : C.toNetwork.Consistent := by
  rw [Network.consistent_iff]
  refine ⟨fun x y s htop hbot ↦ ?_, fun x y s t htop hdr ↦ edgeTop_dr_refl htop hdr⟩
  dsimp only [toNetwork] at x y htop hbot
  split_ifs at hbot with hxy
  · rcases hxy with ⟨rfl, rfl⟩
    rw [Set.mem_singleton_iff] at hbot
    subst hbot
    unfold abSlack at hs
    cases hbv : C.botVal with
    | ab j =>
      rw [hbv] at hs htop
      have hlt : k < cycDist j j := hs j htop
      have hz : cycDist j j = 0 := (cycDist_eq_zero_iff j j).mpr rfl
      omega
    | _ =>
      rw [hbv] at hs htop
      exact hs htop
  · exact hbot

theorem edgeTop_dom_ran {n : ℕ} {C : ClusterState n} {x y : Fin C.size} {s : Sn n}
    (h : s ∈ C.edgeTop x y) :
    drDom s ∈ C.edgeTop x x ∧ drRan s ∈ C.edgeTop y y := by
  have hD : ∀ u, C.sort u = .nodeD → Sn.domD ∈ C.edgeTop u u := fun u hu ↦
    .inl ⟨rfl, hu, rfl⟩
  have hR : ∀ u, C.sort u = .nodeR → Sn.ranR ∈ C.edgeTop u u := fun u hu ↦
    .inr (.inl ⟨rfl, hu, rfl⟩)
  have hM : ∀ u i cid, C.sort u = .nodeM i cid → Sn.m i ∈ C.edgeTop u u := fun u i cid hu ↦
    .inr (.inr (.inl ⟨rfl, i, cid, hu, .inl rfl⟩))
  have hE : ∀ u i cid, C.sort u = .nodeE i cid → Sn.eps i ∈ C.edgeTop u u := fun u i cid hu ↦
    .inr (.inr (.inr (.inr (.inl ⟨rfl, i, cid, hu, rfl⟩))))
  rcases h with ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩ | ⟨rfl, i, cid, hx, rfl | rfl⟩ |
    ⟨_, i, cid, hx, hy, rfl⟩ | ⟨rfl, i, cid, hx, rfl⟩ | ⟨i, cid, hx, hy, rfl⟩ |
    ⟨i, cid, hx, hy, rfl⟩ | ⟨i, cid, hx, hy, _, rfl⟩ |
    ⟨i, cid, hx, hy, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨i, cid, hx, hy, _, rfl⟩ |
    ⟨i, cid, hx, hy, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨hx, hy, k, rfl, _⟩
  · exact ⟨hD x hx, hD x hx⟩
  · exact ⟨hR x hx, hR x hx⟩
  · exact ⟨hM x i cid hx, hM x i cid hx⟩
  · exact ⟨hM x i cid hx, hM x i cid hx⟩
  · exact ⟨hM x i cid hx, hM y i cid hy⟩
  · exact ⟨hE x i cid hx, hE x i cid hx⟩
  · exact ⟨hM x i cid hx, hE y i cid hy⟩
  · exact ⟨hE x i cid hx, hM y i cid hy⟩
  · exact ⟨hD x hx, hE y i cid hy⟩
  · exact ⟨hD x hx, hM y i cid hy⟩
  · exact ⟨hD x hx, hM y i cid hy⟩
  · exact ⟨hE x i cid hx, hR y hy⟩
  · exact ⟨hM x i cid hx, hR y hy⟩
  · exact ⟨hM x i cid hx, hR y hy⟩
  · exact ⟨hD x hx, hR y hy⟩

theorem edgeTop_cd_of_sortM {n : ℕ} {C : ClusterState n} {x y : Fin C.size}
    {i : Fin (2 * n + 1)} {cid : ℕ} (hx : C.sort x = .nodeM i cid) (hy : C.sort y = .nodeM i cid) :
    Sn.cd i ∈ C.edgeTop x y := by
  by_cases hxy : x = y
  · subst hxy; exact .inr (.inr (.inl ⟨rfl, i, cid, hx, .inr rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨hxy, i, cid, hx, hy, rfl⟩)))

private theorem edgeTop_dr_unique {n : ℕ} {C : ClusterState n} {x : Fin C.size} {s t : Sn n}
    (hs : s ∈ C.edgeTop x x) (ht : t ∈ C.edgeTop x x)
    (hsDR : snIsDR s = true) (htDR : snIsDR t = true) : s = t := by
  have hsort : ∀ u, u ∈ C.edgeTop x x → snIsDR u = true →
      (C.sort x = .nodeD ∧ u = .domD) ∨
      (C.sort x = .nodeR ∧ u = .ranR) ∨
      (∃ i cid, C.sort x = .nodeM i cid ∧ u = .m i) ∨
      (∃ i cid, C.sort x = .nodeE i cid ∧ u = .eps i) := by
    intro u hu huDR
    rcases hu with ⟨_, hx, rfl⟩ | ⟨_, hx, rfl⟩ | ⟨_, i, cid, hx, rfl | rfl⟩ |
      ⟨hneq, _⟩ | ⟨_, i, cid, hx, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨_, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨_, _, _, rfl, _⟩ <;>
      first
      | exact (hneq rfl).elim
      | (simp at huDR; done)
      | exact .inl ⟨hx, rfl⟩
      | exact .inr (.inl ⟨hx, rfl⟩)
      | exact .inr (.inr (.inl ⟨i, cid, hx, rfl⟩))
      | exact .inr (.inr (.inr ⟨i, cid, hx, rfl⟩))
  rcases hsort s hs hsDR with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨i1, c1, h1, rfl⟩ | ⟨i1, c1, h1, rfl⟩ <;>
    rcases hsort t ht htDR with ⟨h2, rfl⟩ | ⟨h2, rfl⟩ | ⟨i2, c2, h2, rfl⟩ | ⟨i2, c2, h2, rfl⟩ <;>
    rw [h1] at h2 <;> cases h2 <;> rfl

theorem edgeTop_comp {n : ℕ} {C : ClusterState n} (hV : C.Valid)
    {x y z : Fin C.size} {s t : Sn n}
    (hs : s ∈ C.edgeTop x y) (ht : t ∈ C.edgeTop y z) :
    drComp s t ∈ C.edgeTop x z := by
  -- Handle DR factors first (every node has a unique DR element on its loop).
  by_cases hsDR : snIsDR s = true
  · obtain ⟨u, hu⟩ := (snIsDR_iff s).mp hsDR
    have hxy : x = y := edgeTop_dr_refl hs (hu.imp Eq.symm Eq.symm)
    subst hxy
    have hdt : drDom t = s :=
      edgeTop_dr_unique (edgeTop_dom_ran ht).1 hs ((snIsDR_iff (drDom t)).mpr ⟨t, .inl rfl⟩) hsDR
    have hs0 : s ≠ .zero := fun h ↦ edgeTop_ne_zero (h ▸ hs)
    have ht0 : t ≠ .zero := fun h ↦ edgeTop_ne_zero (h ▸ ht)
    have hprod : drComp s t = t := by
      rw [drComp_sn, snComp_of_isDR_left hs0 ht0 hsDR, ← drDom_sn, hdt]
      simp
    rw [hprod]; exact ht
  by_cases htDR : snIsDR t = true
  · obtain ⟨u, hu⟩ := (snIsDR_iff t).mp htDR
    have hyz : y = z := edgeTop_dr_refl ht (hu.imp Eq.symm Eq.symm)
    subst hyz
    have hrs : drRan s = t :=
      edgeTop_dr_unique (edgeTop_dom_ran hs).2 ht ((snIsDR_iff (drRan s)).mpr ⟨s, .inr rfl⟩) htDR
    have hs0 : s ≠ .zero := fun h ↦ edgeTop_ne_zero (h ▸ hs)
    have ht0 : t ≠ .zero := fun h ↦ edgeTop_ne_zero (h ▸ ht)
    have hsF : snIsDR s = false := Bool.eq_false_iff.mpr hsDR
    have hprod : drComp s t = s := by
      rw [drComp_sn, snComp_of_isDR_right hs0 ht0 hsF htDR, ← drRan_sn, hrs]
      simp
    rw [hprod]; exact hs
  -- Non-DR × Non-DR: match the 20 compatible pairs according to `C.sort y`.
  rcases hs with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨rfl, i, cid, hx, rfl | rfl⟩ |
    ⟨_, i, cid, hx, hy, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨i, cid, hx, hy, rfl⟩ |
    ⟨i, cid, hx, hy, rfl⟩ | ⟨i, cid, hx, hy, htx, rfl⟩ |
    ⟨i, cid, hx, hy, ⟨rfl, htx⟩ | ⟨rfl, hax⟩⟩ | ⟨i, cid, hx, hy, _, rfl⟩ |
    ⟨i, cid, hx, hy, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨hx, hy, k, rfl, _⟩ <;>
    simp only [snIsDR_domD, snIsDR_ranR, snIsDR_m, snIsDR_eps, snIsDR_cd,
      snIsDR_a, snIsDR_b, snIsDR_c, snIsDR_d, snIsDR_ac, snIsDR_acd, snIsDR_cdb, snIsDR_db,
      snIsDR_ab, Bool.false_eq_true, not_false_eq_true, not_true_eq_false] at hsDR
  -- Helper: in all remaining branches, `ht` is also non-DR and matches `hy`.
  all_goals
    rcases ht with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨rfl, j, cid', hy', rfl | rfl⟩ |
      ⟨_, j, cid', hy', hz, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨j, cid', hy', hz, rfl⟩ |
      ⟨j, cid', hy', hz, rfl⟩ | ⟨j, cid', hy', hz, _, rfl⟩ |
      ⟨j, cid', hy', hz, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨j, cid', hy', hz, htz, rfl⟩ |
      ⟨j, cid', hy', hz, ⟨rfl, htz⟩ | ⟨rfl, hbz⟩⟩ | ⟨hy', hz, _, rfl, _⟩ <;>
      simp only [snIsDR_domD, snIsDR_ranR, snIsDR_m, snIsDR_eps, snIsDR_cd,
        snIsDR_a, snIsDR_b, snIsDR_c, snIsDR_d, snIsDR_ac, snIsDR_acd, snIsDR_cdb, snIsDR_db,
        snIsDR_ab, Bool.false_eq_true, not_false_eq_true, not_true_eq_false] at htDR <;>
      (first | rw [hx] at hy'; cases hy' | rw [hy] at hy'; cases hy') <;>
      simp only [drComp_sn, snComp_cd_cd, snComp_cd_c, snComp_cd_cdb, snComp_cd_b,
        snComp_c_d, snComp_c_db, snComp_d_cd, snComp_d_c, snComp_d_cdb, snComp_d_b,
        snComp_ac_d, snComp_ac_db, snComp_acd_cd, snComp_acd_c, snComp_acd_cdb, snComp_acd_b,
        snComp_a_cd, snComp_a_c, snComp_a_cdb, snComp_a_b]
  -- 1-4: s = cd i (x = y), t ∈ {cd, c, cdb, b}
  · exact edgeTop_cd_of_sortM hx hx
  · exact edgeTop_cd_of_sortM hx hz
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨i, cid, hx, hz, rfl⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i, cid, hx, hz, .inl ⟨rfl, htz⟩⟩))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i, cid, hx, hz, .inl ⟨rfl, hV.edgeB_touch _ _ _ _ hx hz hbz⟩⟩))))))))))
  -- 5-8: s = cd i (x ≠ y), t ∈ {cd, c, cdb, b}
  · exact edgeTop_cd_of_sortM hx hy
  · exact edgeTop_cd_of_sortM hx hz
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨i, cid, hx, hz, rfl⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i, cid, hx, hz, .inl ⟨rfl, htz⟩⟩))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i, cid, hx, hz, .inl ⟨rfl, hV.edgeB_touch _ _ _ _ hy hz hbz⟩⟩))))))))))
  -- 9-10: s = c i, t ∈ {d, db}
  · exact edgeTop_cd_of_sortM hx hz
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i, cid, hx, hz, .inl ⟨rfl, htz⟩⟩))))))))))
  -- 11-15: s = d i, t ∈ {cd (loop/nonloop), c, cdb, b}
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, cid, hx, hy, rfl⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, cid, hx, hz, rfl⟩))))))
  · have hxz : x = z := hV.uniqE x z i cid hx hz
    subst hxz
    exact .inr (.inr (.inr (.inr (.inl ⟨rfl, i, cid, hx, rfl⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i, cid, hx, hz, htz, rfl⟩)))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i, cid, hx, hz, hV.edgeB_touch _ _ _ _ hy hz hbz, rfl⟩)))))))))
  -- 16-17: s = ac i, t ∈ {d, db}
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i, cid, hx, hz, .inl ⟨rfl, htx⟩⟩))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      ⟨hx, hz, nextIdx i, rfl, hV.bridge_next _ _ _ _ hx hz htx htz⟩))))))))))
  -- 18-22: s = acd i, t ∈ {cd (loop/nonloop), c, cdb, b}
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i, cid, hx, hy, .inl ⟨rfl, htx⟩⟩))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i, cid, hx, hz, .inl ⟨rfl, htx⟩⟩))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, cid, hx, hz, htx, rfl⟩)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      ⟨hx, hz, nextIdx i, rfl, hV.bridge_next _ _ _ _ hx hz htx htz⟩))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      ⟨hx, hz, nextIdx i, rfl,
        hV.bridge_next _ _ _ _ hx hz htx (hV.edgeB_touch _ _ _ _ hy hz hbz)⟩))))))))))
  -- 23-27: s = a i, t ∈ {cd (loop/nonloop), c, cdb, b}
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i, cid, hx, hy, .inl ⟨rfl, hV.edgeA_touch _ _ _ _ hx hy hax⟩⟩))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i, cid, hx, hz, .inl ⟨rfl, hV.edgeA_touch _ _ _ _ hx hy hax⟩⟩))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i, cid, hx, hz, hV.edgeA_touch _ _ _ _ hx hy hax, rfl⟩)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      ⟨hx, hz, nextIdx i, rfl,
        hV.bridge_next _ _ _ _ hx hz (hV.edgeA_touch _ _ _ _ hx hy hax) htz⟩))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      ⟨hx, hz, i, rfl, hV.bridge_direct _ _ _ _ _ hx hy hz hax hbz⟩))))))))))

/-! ### Network Extension Helpers and One-Node / Two-Node State Builders -/

theorem extends_of_addTopSame {S : Type*} {N N' : Network S}
    {x y : Fin N.size} {a : S} (hExt : N.Extends N')
    (ha : ∀ h : N.size ≤ N'.size, a ∈ N'.top (x.castLE h) (y.castLE h)) :
    (N.addTopSame x y a).Extends N' := by
  rw [Network.extends_iff] at hExt ⊢
  rcases hExt with ⟨hle, hsub⟩
  refine ⟨hle, fun u v ↦ ⟨fun s hs ↦ ?_, (hsub u v).2⟩⟩
  rcases Network.mem_addTopSame_top.mp hs with ⟨hu, hv, hs'⟩ | hs'
  · rw [hu, hv, hs']; exact ha hle
  · exact (hsub u v).1 hs'

theorem extends_addNode_of_mono {S : Type*} {N N' : Network S}
    (hle : N.size + 1 ≤ N'.size)
    (hsub : ∀ x y : Fin N.size,
      N.top x y ⊆ N'.top (x.castLE (Nat.le_of_succ_le hle)) (y.castLE (Nat.le_of_succ_le hle)) ∧
      N.bot x y ⊆ N'.bot (x.castLE (Nat.le_of_succ_le hle)) (y.castLE (Nat.le_of_succ_le hle))) :
    N.addNode.Extends N' := by
  rw [Network.extends_iff]
  refine ⟨hle, fun u v ↦ ?_⟩
  by_cases hu : u.1 < N.size
  · by_cases hv : v.1 < N.size
    · have hu' : (⟨u.1, hu⟩ : Fin N.size).castLE (Nat.le_of_succ_le hle) = u.castLE hle :=
        Fin.ext rfl
      have hv' : (⟨v.1, hv⟩ : Fin N.size).castLE (Nat.le_of_succ_le hle) = v.castLE hle :=
        Fin.ext rfl
      have h1 := hsub ⟨u.1, hu⟩ ⟨v.1, hv⟩
      rw [hu', hv'] at h1
      rw [Network.addNode_top_eq, Network.addNode_bot_eq]
      simp only [hu, hv, ↓reduceDIte]
      exact h1
    · rw [Network.addNode_top_eq, Network.addNode_bot_eq]; simp [hu, hv]
  · rw [Network.addNode_top_eq, Network.addNode_bot_eq]; simp [hu]

theorem extends_of_step {n : ℕ} {C C' : ClusterState n}
    (hle : C.size ≤ C'.size)
    (hbotX : C'.botX = C.botX.castLE hle)
    (hbotY : C'.botY = C.botY.castLE hle)
    (hbotV : C'.botVal = C.botVal)
    (htop : ∀ x y : Fin C.size, C.edgeTop x y ⊆ C'.edgeTop (x.castLE hle) (y.castLE hle)) :
    C.toNetwork.Extends C'.toNetwork := by
  rw [Network.extends_iff]
  refine ⟨hle, fun x y ↦ ⟨htop x y, fun s hs ↦ ?_⟩⟩
  dsimp only [toNetwork] at x y hs ⊢
  split_ifs at hs with hxy
  · rcases hxy with ⟨rfl, rfl⟩
    rw [hbotX, hbotY, hbotV]
    simpa using hs
  · exact hs.elim

theorem extends_of_addTopSame_val {n : ℕ} {N : Network (Sn n)} {C' : ClusterState n}
    {x y : Fin N.size} {a : Sn n} (hExt : N.Extends C'.toNetwork)
    (x' y' : Fin C'.size) (hx : x'.1 = x.1) (hy : y'.1 = y.1)
    (ha : a ∈ C'.edgeTop x' y') :
    (N.addTopSame x y a).Extends C'.toNetwork := by
  refine extends_of_addTopSame hExt (fun hle ↦ ?_)
  have hx' : x.castLE hle = x' := Fin.ext hx.symm
  have hy' : y.castLE hle = y' := Fin.ext hy.symm
  rw [hx', hy']
  exact ha

theorem extends_addNode_cluster {n : ℕ} {C C' : ClusterState n}
    (hle : C.size + 1 ≤ C'.size)
    (hbotX : C'.botX.1 = C.botX.1)
    (hbotY : C'.botY.1 = C.botY.1)
    (hbotV : C'.botVal = C.botVal)
    (htop : ∀ u v : Fin C.size,
      C.edgeTop u v ⊆ C'.edgeTop (u.castLE (Nat.le_of_succ_le hle))
        (v.castLE (Nat.le_of_succ_le hle))) :
    C.toNetwork.addNode.Extends C'.toNetwork := by
  refine extends_addNode_of_mono hle (fun u v ↦ ⟨htop u v, fun s hs ↦ ?_⟩)
  dsimp only [toNetwork] at u v hs ⊢
  split_ifs at hs with huv
  · rcases huv with ⟨rfl, rfl⟩
    have hx : C.botX.castLE (Nat.le_of_succ_le hle) = C'.botX := Fin.ext hbotX.symm
    have hy : C.botY.castLE (Nat.le_of_succ_le hle) = C'.botY := Fin.ext hbotY.symm
    rw [hx, hy, hbotV]
    simpa using hs
  · exact hs.elim

theorem abSlack_step {n : ℕ} {C C' : ClusterState n} {k : ℕ}
    (hs : C.abSlack (k + 1)) (hle : C.size ≤ C'.size)
    (hbotX : C'.botX = C.botX.castLE hle)
    (hbotY : C'.botY = C.botY.castLE hle)
    (hbotV : C'.botVal = C.botVal)
    (hstep : ∀ s ∈ C'.edgeTop (C.botX.castLE hle) (C.botY.castLE hle),
      s ∈ C.edgeTop C.botX C.botY ∨
      ∃ i, s = Sn.ab (nextIdx i) ∧ Sn.ab i ∈ C.edgeTop C.botX C.botY) :
    C'.abSlack k := by
  unfold abSlack at hs ⊢
  rw [hbotX, hbotY, hbotV]
  cases hbv : C.botVal with
  | ab j =>
    rw [hbv] at hs
    intro i hi
    rcases hstep (Sn.ab i) hi with hold | ⟨i', heq, hi'⟩
    · exact Nat.lt_of_succ_lt (hs i hold)
    · have hne : i' ≠ j := by
        intro h
        subst h
        have hlt := hs i' hi'
        rw [(cycDist_eq_zero_iff i' i').mpr rfl] at hlt
        omega
      have hdist : cycDist (nextIdx i') j + 1 = cycDist i' j := cycDist_nextIdx_left i' j hne
      have hlt := hs i' hi'
      have hii' : i = nextIdx i' := Sn.ab.inj heq
      rw [hii']
      omega
  | _ =>
    rw [hbv] at hs
    intro hmem
    rcases hstep _ hmem with hold | ⟨i, heq, _⟩
    · exact hs hold
    · cases heq

/-- Helper lifting a 1-node extension of `sort`. -/
@[expose]
def ext1 {k : ℕ} {α : Type*} (f : Fin k → α) (a : α) (x : Fin (k + 1)) : α :=
  if hx : x.1 < k then f ⟨x.1, hx⟩ else a

/-- Helper lifting a 2-node extension of `sort`. -/
@[expose]
def ext2 {k : ℕ} {α : Type*} (f : Fin k → α) (a b : α) (x : Fin (k + 2)) : α :=
  if hx : x.1 < k then f ⟨x.1, hx⟩ else if x.1 = k then a else b

/-- Add one fresh `R`-node `Fin.last C.size`, either attached to an existing cluster `(i, cid)`
(optionally with `edgeB src rNew`) or attached to a `D`-node `u` via `ab_k`. -/
@[expose]
def addFreshR {n : ℕ} (C : ClusterState n)
    (clusterOpt : Option (Fin (2 * n + 1) × ℕ × Option (Fin C.size)))
    (abOpt : Option (Fin C.size × Fin (2 * n + 1))) : ClusterState n where
  size := C.size + 1
  sort := ext1 C.sort .nodeR
  nextCid := C.nextCid
  touchD u i cid := if hu : u.1 < C.size then C.touchD ⟨u.1, hu⟩ i cid else False
  touchR i cid w :=
    if hw : w.1 < C.size then C.touchR i cid ⟨w.1, hw⟩
    else match clusterOpt with
      | some (i₀, cid₀, _) => i = i₀ ∧ cid = cid₀
      | none => False
  edgeA u x :=
    if hu : u.1 < C.size then if hx : x.1 < C.size then C.edgeA ⟨u.1, hu⟩ ⟨x.1, hx⟩ else False
    else False
  edgeB x w :=
    if hx : x.1 < C.size then
      if hw : w.1 < C.size then C.edgeB ⟨x.1, hx⟩ ⟨w.1, hw⟩
      else match clusterOpt with
        | some (_, _, some src) => ⟨x.1, hx⟩ = src
        | _ => False
    else False
  edgeAB u w k :=
    if hu : u.1 < C.size then
      if hw : w.1 < C.size then C.edgeAB ⟨u.1, hu⟩ ⟨w.1, hw⟩ k
      else
        (match clusterOpt with
          | some (i₀, cid₀, srcOpt) =>
            (C.touchD ⟨u.1, hu⟩ i₀ cid₀ ∧ k = nextIdx i₀) ∨
            (match srcOpt with
              | some src => C.edgeA ⟨u.1, hu⟩ src ∧ k = i₀
              | none => False)
          | none => False) ∨
        (match abOpt with
          | some (u₀, k₀) => ⟨u.1, hu⟩ = u₀ ∧ k = k₀
          | none => False)
    else False
  botX := C.botX.castSucc
  botY := C.botY.castSucc
  botVal := C.botVal

theorem addFreshR_valid {n : ℕ} {C : ClusterState n} (hV : C.Valid)
    {clusterOpt : Option (Fin (2 * n + 1) × ℕ × Option (Fin C.size))}
    {abOpt : Option (Fin C.size × Fin (2 * n + 1))}
    (hCl : ∀ i₀ cid₀ srcOpt, clusterOpt = some (i₀, cid₀, srcOpt) →
      cid₀ < C.nextCid ∧ ∀ src, srcOpt = some src → C.sort src = .nodeM i₀ cid₀) :
    (C.addFreshR clusterOpt abOpt).Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x i cid hx
    by_cases hlt : x.1 < C.size
    · simp only [addFreshR, ext1, hlt, ↓reduceDIte] at hx
      obtain ⟨y, hy⟩ := hV.hasE ⟨x.1, hlt⟩ i cid hx
      exact ⟨y.castSucc, by simp [addFreshR, ext1, y.2, hy]⟩
    · simp [addFreshR, ext1, hlt] at hx
  · intro y₁ y₂ i cid h1 h2
    by_cases hlt1 : y₁.1 < C.size <;> by_cases hlt2 : y₂.1 < C.size
    · simp only [addFreshR, ext1, hlt1, hlt2, ↓reduceDIte] at h1 h2
      have hval : y₁.1 = y₂.1 :=
        congrArg (Fin.val (n := C.size)) (hV.uniqE ⟨y₁.1, hlt1⟩ ⟨y₂.1, hlt2⟩ i cid h1 h2)
      exact Fin.ext hval
    · simp [addFreshR, ext1, hlt2] at h2
    · simp [addFreshR, ext1, hlt1] at h1
    · simp [addFreshR, ext1, hlt1] at h1
  · intro y i cid hy
    by_cases hlt : y.1 < C.size
    · simp only [addFreshR, ext1, hlt, ↓reduceDIte] at hy
      obtain ⟨x, hx⟩ := hV.hasM ⟨y.1, hlt⟩ i cid hy
      exact ⟨x.castSucc, by simp [addFreshR, ext1, x.2, hx]⟩
    · simp [addFreshR, ext1, hlt] at hy
  · intro u x i cid hu hx ha
    by_cases hlu : u.1 < C.size <;> by_cases hlx : x.1 < C.size
    · simp only [addFreshR, ext1, hlu, hlx, ↓reduceDIte] at hu hx ha ⊢
      exact hV.edgeA_touch _ _ i cid hu hx ha
    · simp [addFreshR, hlu, hlx] at ha
    · simp [addFreshR, hlu] at ha
    · simp [addFreshR, hlu] at ha
  · intro x w i cid hx hw hb
    by_cases hlx : x.1 < C.size
    · by_cases hlw : w.1 < C.size
      · simp only [addFreshR, ext1, hlx, hlw, ↓reduceDIte] at hx hw hb ⊢
        exact hV.edgeB_touch _ _ i cid hx hw hb
      · simp only [addFreshR, ext1, hlx, hlw, ↓reduceDIte] at hx hb ⊢
        cases hco : clusterOpt with
        | none => rw [hco] at hb; exact hb.elim
        | some p =>
          rcases p with ⟨i₀, cid₀, srcOpt⟩
          rw [hco] at hb
          cases srcOpt with
          | none => exact hb.elim
          | some src =>
            have hsrc := (hCl i₀ cid₀ (some src) hco).2 src rfl
            rw [hb, hsrc] at hx
            cases hx
            exact ⟨rfl, rfl⟩
    · simp [addFreshR, hlx] at hb
  · intro u w i cid hu hw htd htr
    by_cases hlu : u.1 < C.size
    · by_cases hlw : w.1 < C.size
      · simp only [addFreshR, ext1, hlu, hlw, ↓reduceDIte] at hu hw htd htr ⊢
        exact hV.bridge_next _ _ i cid hu hw htd htr
      · simp only [addFreshR, hlu, hlw, ↓reduceDIte] at htd htr ⊢
        cases hco : clusterOpt with
        | none => rw [hco] at htr; exact htr.elim
        | some p =>
          rcases p with ⟨i₀, cid₀, srcOpt⟩
          rw [hco] at htr
          rcases htr with ⟨rfl, rfl⟩
          exact .inl (.inl ⟨htd, rfl⟩)
    · simp [addFreshR, hlu] at htd
  · intro u x w i cid hu hx hw ha hb
    by_cases hlu : u.1 < C.size <;> by_cases hlx : x.1 < C.size
    · by_cases hlw : w.1 < C.size
      · simp only [addFreshR, ext1, hlu, hlx, hlw, ↓reduceDIte] at hu hx hw ha hb ⊢
        exact hV.bridge_direct _ _ _ i cid hu hx hw ha hb
      · simp only [addFreshR, ext1, hlu, hlx, hlw, ↓reduceDIte] at hx ha hb ⊢
        cases hco : clusterOpt with
        | none => rw [hco] at hb; exact hb.elim
        | some p =>
          rcases p with ⟨i₀, cid₀, srcOpt⟩
          rw [hco] at hb
          cases srcOpt with
          | none => exact hb.elim
          | some src =>
            have hsrc := (hCl i₀ cid₀ (some src) hco).2 src rfl
            rw [hb, hsrc] at hx
            cases hx
            exact .inl (.inr ⟨hb ▸ ha, rfl⟩)
    · simp [addFreshR, hlu, hlx] at ha
    · simp [addFreshR, hlu] at ha
    · simp [addFreshR, hlu] at ha
  · intro x i cid hx
    by_cases hlt : x.1 < C.size
    · simp only [addFreshR, ext1, hlt, ↓reduceDIte] at hx ⊢
      exact hV.cid_sortM _ i cid hx
    · simp [addFreshR, ext1, hlt] at hx
  · intro x i cid hx
    by_cases hlt : x.1 < C.size
    · simp only [addFreshR, ext1, hlt, ↓reduceDIte] at hx ⊢
      exact hV.cid_sortE _ i cid hx
    · simp [addFreshR, ext1, hlt] at hx
  · intro u i cid hu
    by_cases hlt : u.1 < C.size
    · simp only [addFreshR, hlt, ↓reduceDIte] at hu ⊢
      exact hV.cid_touchD _ i cid hu
    · simp [addFreshR, hlt] at hu
  · intro w i cid hw
    by_cases hlt : w.1 < C.size
    · simp only [addFreshR, hlt, ↓reduceDIte] at hw ⊢
      exact hV.cid_touchR _ i cid hw
    · simp only [addFreshR, hlt, ↓reduceDIte] at hw ⊢
      cases hco : clusterOpt with
      | none => rw [hco] at hw; exact hw.elim
      | some p =>
        rcases p with ⟨i₀, cid₀, srcOpt⟩
        rw [hco] at hw
        rcases hw with ⟨rfl, rfl⟩
        exact (hCl _ _ srcOpt hco).1

theorem addFreshR_oldEdgeTop {n : ℕ} (C : ClusterState n)
    (clusterOpt : Option (Fin (2 * n + 1) × ℕ × Option (Fin C.size)))
    (abOpt : Option (Fin C.size × Fin (2 * n + 1))) (x y : Fin C.size) :
    (C.addFreshR clusterOpt abOpt).edgeTop x.castSucc y.castSucc = C.edgeTop x y := by
  ext s
  have hcast : (x.castSucc = y.castSucc) ↔ (x = y) := Fin.castSucc_inj
  simp [edgeTop, addFreshR, ext1, x.2, y.2, hcast]

/-- Add one fresh `D`-node `Fin.last C.size`, either attached to an existing cluster `(i, cid)`
(optionally with `edgeA dNew tgt`) or attached to an `R`-node `w` via `ab_k`. -/
@[expose]
def addFreshD {n : ℕ} (C : ClusterState n)
    (clusterOpt : Option (Fin (2 * n + 1) × ℕ × Option (Fin C.size)))
    (abOpt : Option (Fin C.size × Fin (2 * n + 1))) : ClusterState n where
  size := C.size + 1
  sort := ext1 C.sort .nodeD
  nextCid := C.nextCid
  touchD u i cid :=
    if hu : u.1 < C.size then C.touchD ⟨u.1, hu⟩ i cid
    else match clusterOpt with
      | some (i₀, cid₀, _) => i = i₀ ∧ cid = cid₀
      | none => False
  touchR i cid w := if hw : w.1 < C.size then C.touchR i cid ⟨w.1, hw⟩ else False
  edgeA u x :=
    if hx : x.1 < C.size then
      if hu : u.1 < C.size then C.edgeA ⟨u.1, hu⟩ ⟨x.1, hx⟩
      else match clusterOpt with
        | some (_, _, some tgt) => ⟨x.1, hx⟩ = tgt
        | _ => False
    else False
  edgeB x w :=
    if hx : x.1 < C.size then if hw : w.1 < C.size then C.edgeB ⟨x.1, hx⟩ ⟨w.1, hw⟩ else False
    else False
  edgeAB u w k :=
    if hw : w.1 < C.size then
      if hu : u.1 < C.size then C.edgeAB ⟨u.1, hu⟩ ⟨w.1, hw⟩ k
      else
        (match clusterOpt with
          | some (i₀, cid₀, tgtOpt) =>
            (C.touchR i₀ cid₀ ⟨w.1, hw⟩ ∧ k = nextIdx i₀) ∨
            (match tgtOpt with
              | some tgt => C.edgeB tgt ⟨w.1, hw⟩ ∧ k = i₀
              | none => False)
          | none => False) ∨
        (match abOpt with
          | some (w₀, k₀) => ⟨w.1, hw⟩ = w₀ ∧ k = k₀
          | none => False)
    else False
  botX := C.botX.castSucc
  botY := C.botY.castSucc
  botVal := C.botVal

theorem addFreshD_valid {n : ℕ} {C : ClusterState n} (hV : C.Valid)
    {clusterOpt : Option (Fin (2 * n + 1) × ℕ × Option (Fin C.size))}
    {abOpt : Option (Fin C.size × Fin (2 * n + 1))}
    (hCl : ∀ i₀ cid₀ tgtOpt, clusterOpt = some (i₀, cid₀, tgtOpt) →
      cid₀ < C.nextCid ∧ ∀ tgt, tgtOpt = some tgt → C.sort tgt = .nodeM i₀ cid₀) :
    (C.addFreshD clusterOpt abOpt).Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x i cid hx
    by_cases hlt : x.1 < C.size
    · simp only [addFreshD, ext1, hlt, ↓reduceDIte] at hx
      obtain ⟨y, hy⟩ := hV.hasE ⟨x.1, hlt⟩ i cid hx
      exact ⟨y.castSucc, by simp [addFreshD, ext1, y.2, hy]⟩
    · simp [addFreshD, ext1, hlt] at hx
  · intro y₁ y₂ i cid h1 h2
    by_cases hlt1 : y₁.1 < C.size <;> by_cases hlt2 : y₂.1 < C.size
    · simp only [addFreshD, ext1, hlt1, hlt2, ↓reduceDIte] at h1 h2
      have hval : y₁.1 = y₂.1 :=
        congrArg (Fin.val (n := C.size)) (hV.uniqE ⟨y₁.1, hlt1⟩ ⟨y₂.1, hlt2⟩ i cid h1 h2)
      exact Fin.ext hval
    · simp [addFreshD, ext1, hlt2] at h2
    · simp [addFreshD, ext1, hlt1] at h1
    · simp [addFreshD, ext1, hlt1] at h1
  · intro y i cid hy
    by_cases hlt : y.1 < C.size
    · simp only [addFreshD, ext1, hlt, ↓reduceDIte] at hy
      obtain ⟨x, hx⟩ := hV.hasM ⟨y.1, hlt⟩ i cid hy
      exact ⟨x.castSucc, by simp [addFreshD, ext1, x.2, hx]⟩
    · simp [addFreshD, ext1, hlt] at hy
  · intro u x i cid hu hx ha
    by_cases hlx : x.1 < C.size
    · by_cases hlu : u.1 < C.size
      · simp only [addFreshD, ext1, hlu, hlx, ↓reduceDIte] at hu hx ha ⊢
        exact hV.edgeA_touch _ _ i cid hu hx ha
      · simp only [addFreshD, ext1, hlu, hlx, ↓reduceDIte] at hx ha ⊢
        cases hco : clusterOpt with
        | none => rw [hco] at ha; exact ha.elim
        | some p =>
          rcases p with ⟨i₀, cid₀, tgtOpt⟩
          rw [hco] at ha
          cases tgtOpt with
          | none => exact ha.elim
          | some tgt =>
            have htgt := (hCl i₀ cid₀ (some tgt) hco).2 tgt rfl
            rw [ha, htgt] at hx
            cases hx
            exact ⟨rfl, rfl⟩
    · simp [addFreshD, hlx] at ha
  · intro x w i cid hx hw hb
    by_cases hlx : x.1 < C.size <;> by_cases hlw : w.1 < C.size
    · simp only [addFreshD, ext1, hlx, hlw, ↓reduceDIte] at hx hw hb ⊢
      exact hV.edgeB_touch _ _ i cid hx hw hb
    · simp [addFreshD, hlx, hlw] at hb
    · simp [addFreshD, hlx] at hb
    · simp [addFreshD, hlx] at hb
  · intro u w i cid hu hw htd htr
    by_cases hlw : w.1 < C.size
    · by_cases hlu : u.1 < C.size
      · simp only [addFreshD, ext1, hlu, hlw, ↓reduceDIte] at hu hw htd htr ⊢
        exact hV.bridge_next _ _ i cid hu hw htd htr
      · simp only [addFreshD, hlu, hlw, ↓reduceDIte] at htd htr ⊢
        cases hco : clusterOpt with
        | none => rw [hco] at htd; exact htd.elim
        | some p =>
          rcases p with ⟨i₀, cid₀, tgtOpt⟩
          rw [hco] at htd
          rcases htd with ⟨rfl, rfl⟩
          exact .inl (.inl ⟨htr, rfl⟩)
    · simp [addFreshD, hlw] at htr
  · intro u x w i cid hu hx hw ha hb
    by_cases hlx : x.1 < C.size <;> by_cases hlw : w.1 < C.size
    · by_cases hlu : u.1 < C.size
      · simp only [addFreshD, ext1, hlu, hlx, hlw, ↓reduceDIte] at hu hx hw ha hb ⊢
        exact hV.bridge_direct _ _ _ i cid hu hx hw ha hb
      · simp only [addFreshD, ext1, hlu, hlx, hlw, ↓reduceDIte] at hx ha hb ⊢
        cases hco : clusterOpt with
        | none => rw [hco] at ha; exact ha.elim
        | some p =>
          rcases p with ⟨i₀, cid₀, tgtOpt⟩
          rw [hco] at ha
          cases tgtOpt with
          | none => exact ha.elim
          | some tgt =>
            have htgt := (hCl i₀ cid₀ (some tgt) hco).2 tgt rfl
            rw [ha, htgt] at hx
            cases hx
            exact .inl (.inr ⟨ha ▸ hb, rfl⟩)
    · simp [addFreshD, hlx, hlw] at hb
    · simp [addFreshD, hlx] at hb
    · simp [addFreshD, hlx] at hb
  · intro x i cid hx
    by_cases hlt : x.1 < C.size
    · simp only [addFreshD, ext1, hlt, ↓reduceDIte] at hx ⊢
      exact hV.cid_sortM _ i cid hx
    · simp [addFreshD, ext1, hlt] at hx
  · intro x i cid hx
    by_cases hlt : x.1 < C.size
    · simp only [addFreshD, ext1, hlt, ↓reduceDIte] at hx ⊢
      exact hV.cid_sortE _ i cid hx
    · simp [addFreshD, ext1, hlt] at hx
  · intro u i cid hu
    by_cases hlt : u.1 < C.size
    · simp only [addFreshD, hlt, ↓reduceDIte] at hu ⊢
      exact hV.cid_touchD _ i cid hu
    · simp only [addFreshD, hlt, ↓reduceDIte] at hu ⊢
      cases hco : clusterOpt with
      | none => rw [hco] at hu; exact hu.elim
      | some p =>
        rcases p with ⟨i₀, cid₀, tgtOpt⟩
        rw [hco] at hu
        rcases hu with ⟨rfl, rfl⟩
        exact (hCl _ _ tgtOpt hco).1
  · intro w i cid hw
    by_cases hlt : w.1 < C.size
    · simp only [addFreshD, hlt, ↓reduceDIte] at hw ⊢
      exact hV.cid_touchR _ i cid hw
    · simp [addFreshD, hlt] at hw

theorem addFreshD_oldEdgeTop {n : ℕ} (C : ClusterState n)
    (clusterOpt : Option (Fin (2 * n + 1) × ℕ × Option (Fin C.size)))
    (abOpt : Option (Fin C.size × Fin (2 * n + 1))) (x y : Fin C.size) :
    (C.addFreshD clusterOpt abOpt).edgeTop x.castSucc y.castSucc = C.edgeTop x y := by
  ext s
  have hcast : (x.castSucc = y.castSucc) ↔ (x = y) := Fin.castSucc_inj
  simp [edgeTop, addFreshD, ext1, x.2, y.2, hcast]

/-- Add one fresh `M_i`-node `Fin.last C.size` to an existing cluster `(i, cid)`, setting EITHER
`edgeA anchor mNew` (when `isA = true`, with no `edgeB`) OR `edgeB mNew anchor` (when
`isA = false`, with no `edgeA`). -/
@[expose]
def addMToCluster {n : ℕ} (C : ClusterState n) (i : Fin (2 * n + 1)) (cid : ℕ)
    (isA : Bool) (anchor : Fin C.size) : ClusterState n where
  size := C.size + 1
  sort := ext1 C.sort (.nodeM i cid)
  nextCid := C.nextCid
  touchD u j c := if hu : u.1 < C.size then C.touchD ⟨u.1, hu⟩ j c else False
  touchR j c w := if hw : w.1 < C.size then C.touchR j c ⟨w.1, hw⟩ else False
  edgeA u x :=
    if hu : u.1 < C.size then
      if hx : x.1 < C.size then C.edgeA ⟨u.1, hu⟩ ⟨x.1, hx⟩
      else isA = true ∧ ⟨u.1, hu⟩ = anchor
    else False
  edgeB x w :=
    if hw : w.1 < C.size then
      if hx : x.1 < C.size then C.edgeB ⟨x.1, hx⟩ ⟨w.1, hw⟩
      else isA = false ∧ ⟨w.1, hw⟩ = anchor
    else False
  edgeAB u w k :=
    if hu : u.1 < C.size then
      if hw : w.1 < C.size then C.edgeAB ⟨u.1, hu⟩ ⟨w.1, hw⟩ k else False
    else False
  botX := C.botX.castSucc
  botY := C.botY.castSucc
  botVal := C.botVal

theorem addMToCluster_valid {n : ℕ} {C : ClusterState n} (hV : C.Valid)
    {i : Fin (2 * n + 1)} {cid : ℕ} {isA : Bool} {anchor : Fin C.size}
    (hE : ∃ y : Fin C.size, C.sort y = .nodeE i cid) (hcid : cid < C.nextCid)
    (hA : isA = true → C.touchD anchor i cid)
    (hB : isA = false → C.touchR i cid anchor) :
    (C.addMToCluster i cid isA anchor).Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x j c hx
    by_cases hlt : x.1 < C.size
    · simp only [addMToCluster, ext1, hlt, ↓reduceDIte] at hx
      obtain ⟨y, hy⟩ := hV.hasE ⟨x.1, hlt⟩ j c hx
      exact ⟨y.castSucc, by simp [addMToCluster, ext1, y.2, hy]⟩
    · simp only [addMToCluster, ext1, hlt, ↓reduceDIte] at hx
      cases hx
      obtain ⟨y, hy⟩ := hE
      exact ⟨y.castSucc, by simp [addMToCluster, ext1, y.2, hy]⟩
  · intro y₁ y₂ j c h1 h2
    by_cases hlt1 : y₁.1 < C.size <;> by_cases hlt2 : y₂.1 < C.size
    · simp only [addMToCluster, ext1, hlt1, hlt2, ↓reduceDIte] at h1 h2
      have hval : y₁.1 = y₂.1 :=
        congrArg (Fin.val (n := C.size)) (hV.uniqE ⟨y₁.1, hlt1⟩ ⟨y₂.1, hlt2⟩ j c h1 h2)
      exact Fin.ext hval
    · simp [addMToCluster, ext1, hlt2] at h2
    · simp [addMToCluster, ext1, hlt1] at h1
    · simp [addMToCluster, ext1, hlt1] at h1
  · intro y j c hy
    by_cases hlt : y.1 < C.size
    · simp only [addMToCluster, ext1, hlt, ↓reduceDIte] at hy
      obtain ⟨x, hx⟩ := hV.hasM ⟨y.1, hlt⟩ j c hy
      exact ⟨x.castSucc, by simp [addMToCluster, ext1, x.2, hx]⟩
    · simp [addMToCluster, ext1, hlt] at hy
  · intro u x j c hu hx ha
    by_cases hlu : u.1 < C.size
    · by_cases hlx : x.1 < C.size
      · simp only [addMToCluster, ext1, hlu, hlx, ↓reduceDIte] at hu hx ha ⊢
        exact hV.edgeA_touch _ _ j c hu hx ha
      · simp only [addMToCluster, ext1, hlu, hlx, ↓reduceDIte] at hx ha ⊢
        cases hx
        rcases ha with ⟨hisA, heq⟩
        rw [heq]; exact hA hisA
    · simp [addMToCluster, hlu] at ha
  · intro x w j c hx hw hb
    by_cases hlw : w.1 < C.size
    · by_cases hlx : x.1 < C.size
      · simp only [addMToCluster, ext1, hlx, hlw, ↓reduceDIte] at hx hw hb ⊢
        exact hV.edgeB_touch _ _ j c hx hw hb
      · simp only [addMToCluster, ext1, hlx, hlw, ↓reduceDIte] at hx hb ⊢
        cases hx
        rcases hb with ⟨hisA, heq⟩
        rw [heq]; exact hB hisA
    · simp [addMToCluster, hlw] at hb
  · intro u w j c hu hw htd htr
    by_cases hlu : u.1 < C.size <;> by_cases hlw : w.1 < C.size
    · simp only [addMToCluster, ext1, hlu, hlw, ↓reduceDIte] at hu hw htd htr ⊢
      exact hV.bridge_next _ _ j c hu hw htd htr
    · simp [addMToCluster, hlw] at htr
    · simp [addMToCluster, hlu] at htd
    · simp [addMToCluster, hlu] at htd
  · intro u x w j c hu hx hw ha hb
    by_cases hlu : u.1 < C.size <;> by_cases hlw : w.1 < C.size
    · by_cases hlx : x.1 < C.size
      · simp only [addMToCluster, ext1, hlu, hlx, hlw, ↓reduceDIte] at hu hx hw ha hb ⊢
        exact hV.bridge_direct _ _ _ j c hu hx hw ha hb
      · simp only [addMToCluster, hlu, hlx, hlw, ↓reduceDIte] at ha hb
        rcases ha with ⟨h1, _⟩
        rcases hb with ⟨h2, _⟩
        rw [h1] at h2; cases h2
    · simp [addMToCluster, hlw] at hb
    · simp [addMToCluster, hlu] at ha
    · simp [addMToCluster, hlu] at ha
  · intro x j c hx
    by_cases hlt : x.1 < C.size
    · simp only [addMToCluster, ext1, hlt, ↓reduceDIte] at hx ⊢
      exact hV.cid_sortM _ j c hx
    · simp only [addMToCluster, ext1, hlt, ↓reduceDIte] at hx ⊢
      cases hx; exact hcid
  · intro x j c hx
    by_cases hlt : x.1 < C.size
    · simp only [addMToCluster, ext1, hlt, ↓reduceDIte] at hx ⊢
      exact hV.cid_sortE _ j c hx
    · simp [addMToCluster, ext1, hlt] at hx
  · intro u j c hu
    by_cases hlt : u.1 < C.size
    · simp only [addMToCluster, hlt, ↓reduceDIte] at hu ⊢
      exact hV.cid_touchD _ j c hu
    · simp [addMToCluster, hlt] at hu
  · intro w j c hw
    by_cases hlt : w.1 < C.size
    · simp only [addMToCluster, hlt, ↓reduceDIte] at hw ⊢
      exact hV.cid_touchR _ j c hw
    · simp [addMToCluster, hlt] at hw

theorem addMToCluster_oldEdgeTop {n : ℕ} (C : ClusterState n) (i : Fin (2 * n + 1))
    (cid : ℕ) (isA : Bool) (anchor : Fin C.size) (x y : Fin C.size) :
    (C.addMToCluster i cid isA anchor).edgeTop x.castSucc y.castSucc = C.edgeTop x y := by
  ext s
  have hcast : (x.castSucc = y.castSucc) ↔ (x = y) := Fin.castSucc_inj
  simp [edgeTop, addMToCluster, ext1, x.2, y.2, hcast]

/-- Add a brand-new 2-node cluster `(i, C.nextCid)` (with `Fin.last C.size` and
`Fin.last (C.size + 1)`), optionally touching `dOpt` on the left (with `edgeA` if `withA`) and
`rOpt` on the right (with `edgeB` if `withB`). -/
@[expose]
def addFreshCluster {n : ℕ} (C : ClusterState n) (i : Fin (2 * n + 1))
    (eFirst : Bool) (dOpt rOpt : Option (Fin C.size)) (withA withB : Bool) : ClusterState n where
  size := C.size + 2
  sort := ext2 C.sort
    (if eFirst then .nodeE i C.nextCid else .nodeM i C.nextCid)
    (if eFirst then .nodeM i C.nextCid else .nodeE i C.nextCid)
  nextCid := C.nextCid + 1
  touchD u j c :=
    if hu : u.1 < C.size then
      C.touchD ⟨u.1, hu⟩ j c ∨ (dOpt = some ⟨u.1, hu⟩ ∧ j = i ∧ c = C.nextCid)
    else False
  touchR j c w :=
    if hw : w.1 < C.size then
      C.touchR j c ⟨w.1, hw⟩ ∨ (rOpt = some ⟨w.1, hw⟩ ∧ j = i ∧ c = C.nextCid)
    else False
  edgeA u x :=
    if hu : u.1 < C.size then
      if hx : x.1 < C.size then C.edgeA ⟨u.1, hu⟩ ⟨x.1, hx⟩
      else withA = true ∧ dOpt = some ⟨u.1, hu⟩ ∧ x.1 = if eFirst then C.size + 1 else C.size
    else False
  edgeB x w :=
    if hw : w.1 < C.size then
      if hx : x.1 < C.size then C.edgeB ⟨x.1, hx⟩ ⟨w.1, hw⟩
      else withB = true ∧ rOpt = some ⟨w.1, hw⟩ ∧ x.1 = if eFirst then C.size + 1 else C.size
    else False
  edgeAB u w k :=
    if hu : u.1 < C.size then
      if hw : w.1 < C.size then
        C.edgeAB ⟨u.1, hu⟩ ⟨w.1, hw⟩ k ∨
          (dOpt = some ⟨u.1, hu⟩ ∧ rOpt = some ⟨w.1, hw⟩ ∧ k = nextIdx i)
      else False
    else False
  botX := C.botX.castAdd 2
  botY := C.botY.castAdd 2
  botVal := C.botVal

theorem addFreshCluster_valid {n : ℕ} {C : ClusterState n} (hV : C.Valid)
    {i : Fin (2 * n + 1)} {eFirst : Bool} {dOpt rOpt : Option (Fin C.size)} {withA withB : Bool}
    (hDirect : ∀ u w, withA = true → withB = true → dOpt = some u → rOpt = some w →
      C.edgeAB u w i) :
    (C.addFreshCluster i eFirst dOpt rOpt withA withB).Valid := by
  let mIdx : Fin (C.size + 2) := if eFirst then ⟨C.size + 1, by omega⟩ else ⟨C.size, by omega⟩
  let eIdx : Fin (C.size + 2) := if eFirst then ⟨C.size, by omega⟩ else ⟨C.size + 1, by omega⟩
  have hmSort : (C.addFreshCluster i eFirst dOpt rOpt withA withB).sort mIdx =
      .nodeM i C.nextCid := by
    cases eFirst <;> simp [addFreshCluster, ext2, mIdx]
  have heSort : (C.addFreshCluster i eFirst dOpt rOpt withA withB).sort eIdx =
      .nodeE i C.nextCid := by
    cases eFirst <;> simp [addFreshCluster, ext2, eIdx]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x j c hx
    by_cases hlt : x.1 < C.size
    · simp only [addFreshCluster, ext2, hlt, ↓reduceDIte] at hx
      obtain ⟨y, hy⟩ := hV.hasE ⟨x.1, hlt⟩ j c hx
      exact ⟨y.castAdd 2, by simp [addFreshCluster, ext2, y.2, hy]⟩
    · simp only [addFreshCluster, ext2, hlt, ↓reduceDIte] at hx
      cases eFirst <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx <;>
        split_ifs at hx <;> cases hx
      · exact ⟨eIdx, heSort⟩
      · exact ⟨eIdx, heSort⟩
  · intro y₁ y₂ j c h1 h2
    by_cases h1lt : y₁.1 < C.size <;> by_cases h2lt : y₂.1 < C.size
    · simp only [addFreshCluster, ext2, h1lt, h2lt, ↓reduceDIte] at h1 h2
      have hval : y₁.1 = y₂.1 :=
        congrArg (Fin.val (n := C.size)) (hV.uniqE ⟨y₁.1, h1lt⟩ ⟨y₂.1, h2lt⟩ j c h1 h2)
      exact Fin.ext hval
    · simp only [addFreshCluster, ext2, h1lt, h2lt, ↓reduceDIte] at h1 h2
      have hltc := hV.cid_sortE ⟨y₁.1, h1lt⟩ j c h1
      cases eFirst <;> simp only [Bool.false_eq_true, ↓reduceIte] at h2 <;>
        split_ifs at h2 <;> cases h2 <;> omega
    · simp only [addFreshCluster, ext2, h1lt, h2lt, ↓reduceDIte] at h1 h2
      have hltc := hV.cid_sortE ⟨y₂.1, h2lt⟩ j c h2
      cases eFirst <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 <;>
        split_ifs at h1 <;> cases h1 <;> omega
    · simp only [addFreshCluster, ext2, h1lt, h2lt, ↓reduceDIte] at h1 h2
      have hy1 : y₁.1 < C.size + 2 := y₁.2
      have hy2 : y₂.1 < C.size + 2 := y₂.2
      cases eFirst <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 <;>
        split_ifs at h1 h2 <;> cases h1 <;> cases h2
      · exact Fin.ext (by omega)
      · exact Fin.ext (by omega)
  · intro y j c hy
    by_cases hlt : y.1 < C.size
    · simp only [addFreshCluster, ext2, hlt, ↓reduceDIte] at hy
      obtain ⟨x, hx⟩ := hV.hasM ⟨y.1, hlt⟩ j c hy
      exact ⟨x.castAdd 2, by simp [addFreshCluster, ext2, x.2, hx]⟩
    · simp only [addFreshCluster, ext2, hlt, ↓reduceDIte] at hy
      cases eFirst <;> simp only [Bool.false_eq_true, ↓reduceIte] at hy <;>
        split_ifs at hy <;> cases hy
      · exact ⟨mIdx, hmSort⟩
      · exact ⟨mIdx, hmSort⟩
  · intro u x j c hu hx ha
    by_cases hlu : u.1 < C.size
    · by_cases hlx : x.1 < C.size
      · simp only [addFreshCluster, ext2, hlu, hlx, ↓reduceDIte] at hu hx ha ⊢
        exact .inl (hV.edgeA_touch _ _ j c hu hx ha)
      · simp only [addFreshCluster, ext2, hlu, hlx, ↓reduceDIte] at hx ha ⊢
        rcases ha with ⟨_, hd, _⟩
        cases eFirst <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx <;>
          split_ifs at hx <;> cases hx
        · exact .inr ⟨hd, rfl, rfl⟩
        · exact .inr ⟨hd, rfl, rfl⟩
    · simp [addFreshCluster, hlu] at ha
  · intro x w j c hx hw hb
    by_cases hlw : w.1 < C.size
    · by_cases hlx : x.1 < C.size
      · simp only [addFreshCluster, ext2, hlx, hlw, ↓reduceDIte] at hx hw hb ⊢
        exact .inl (hV.edgeB_touch _ _ j c hx hw hb)
      · simp only [addFreshCluster, ext2, hlx, hlw, ↓reduceDIte] at hx hb ⊢
        rcases hb with ⟨_, hr, _⟩
        cases eFirst <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx <;>
          split_ifs at hx <;> cases hx
        · exact .inr ⟨hr, rfl, rfl⟩
        · exact .inr ⟨hr, rfl, rfl⟩
    · simp [addFreshCluster, hlw] at hb
  · intro u w j c hu hw htd htr
    by_cases hlu : u.1 < C.size <;> by_cases hlw : w.1 < C.size
    · simp only [addFreshCluster, ext2, hlu, hlw, ↓reduceDIte] at hu hw htd htr ⊢
      rcases htd with htd | ⟨hd, rfl, rfl⟩ <;> rcases htr with htr | ⟨hr, hj, hc⟩
      · exact .inl (hV.bridge_next _ _ j c hu hw htd htr)
      · have := hV.cid_touchD _ j c htd; omega
      · have := hV.cid_touchR _ j C.nextCid htr; omega
      · exact .inr ⟨hd, hr, rfl⟩
    · simp [addFreshCluster, hlw] at htr
    · simp [addFreshCluster, hlu] at htd
    · simp [addFreshCluster, hlu] at htd
  · intro u x w j c hu hx hw ha hb
    by_cases hlu : u.1 < C.size <;> by_cases hlw : w.1 < C.size
    · by_cases hlx : x.1 < C.size
      · simp only [addFreshCluster, ext2, hlu, hlx, hlw, ↓reduceDIte] at hu hx hw ha hb ⊢
        exact .inl (hV.bridge_direct _ _ _ j c hu hx hw ha hb)
      · simp only [addFreshCluster, ext2, hlu, hlx, hlw, ↓reduceDIte] at hx ha hb ⊢
        rcases ha with ⟨hwa, hd, _⟩
        rcases hb with ⟨hwb, hr, _⟩
        cases eFirst <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx <;>
          split_ifs at hx <;> cases hx
        · exact .inl (hDirect _ _ hwa hwb hd hr)
        · exact .inl (hDirect _ _ hwa hwb hd hr)
    · simp [addFreshCluster, hlw] at hb
    · simp [addFreshCluster, hlu] at ha
    · simp [addFreshCluster, hlu] at ha
  · intro x j c hx
    by_cases hlt : x.1 < C.size
    · simp only [addFreshCluster, ext2, hlt, ↓reduceDIte] at hx ⊢
      exact Nat.lt_succ_of_lt (hV.cid_sortM _ j c hx)
    · simp only [addFreshCluster, ext2, hlt, ↓reduceDIte] at hx ⊢
      cases eFirst <;> split_ifs at hx <;> cases hx <;> omega
  · intro x j c hx
    by_cases hlt : x.1 < C.size
    · simp only [addFreshCluster, ext2, hlt, ↓reduceDIte] at hx ⊢
      exact Nat.lt_succ_of_lt (hV.cid_sortE _ j c hx)
    · simp only [addFreshCluster, ext2, hlt, ↓reduceDIte] at hx ⊢
      cases eFirst <;> split_ifs at hx <;> cases hx <;> omega
  · intro u j c hu
    by_cases hlt : u.1 < C.size
    · simp only [addFreshCluster, hlt, ↓reduceDIte] at hu ⊢
      rcases hu with hu | ⟨_, _, rfl⟩
      · exact Nat.lt_succ_of_lt (hV.cid_touchD _ j c hu)
      · omega
    · simp [addFreshCluster, hlt] at hu
  · intro w j c hw
    by_cases hlt : w.1 < C.size
    · simp only [addFreshCluster, hlt, ↓reduceDIte] at hw ⊢
      rcases hw with hw | ⟨_, _, rfl⟩
      · exact Nat.lt_succ_of_lt (hV.cid_touchR _ j c hw)
      · omega
    · simp [addFreshCluster, hlt] at hw

theorem addFreshCluster_oldEdgeTop_mono {n : ℕ} (C : ClusterState n)
    (i : Fin (2 * n + 1)) (eFirst : Bool) (dOpt rOpt : Option (Fin C.size))
    (withA withB : Bool) (x y : Fin C.size) :
    C.edgeTop x y ⊆ (C.addFreshCluster i eFirst dOpt rOpt withA withB).edgeTop
      (x.castAdd 2) (y.castAdd 2) := by
  intro s hs
  have hcast : (x.castAdd 2 = y.castAdd 2) ↔ (x = y) := by
    simp [Fin.ext_iff]
  rcases hs with ⟨hxy, hx, rfl⟩ | ⟨hxy, hx, rfl⟩ | ⟨hxy, j, cid, hx, h⟩ |
    ⟨hxy, j, cid, hx, hy, rfl⟩ | ⟨hxy, j, cid, hx, rfl⟩ | ⟨j, cid, hx, hy, rfl⟩ |
    ⟨j, cid, hx, hy, rfl⟩ | ⟨j, cid, hx, hy, htx, rfl⟩ |
    ⟨j, cid, hx, hy, ⟨rfl, htx⟩ | ⟨rfl, hax⟩⟩ | ⟨j, cid, hx, hy, hty, rfl⟩ |
    ⟨j, cid, hx, hy, ⟨rfl, hty⟩ | ⟨rfl, hby⟩⟩ | ⟨hx, hy, k, rfl, hab⟩
  · exact .inl ⟨hcast.mpr hxy, by simp [addFreshCluster, ext2, x.2, hx], rfl⟩
  · exact .inr (.inl ⟨hcast.mpr hxy, by simp [addFreshCluster, ext2, x.2, hx], rfl⟩)
  · exact .inr (.inr (.inl ⟨hcast.mpr hxy, j, cid, by simp [addFreshCluster, ext2, x.2, hx], h⟩))
  · exact .inr (.inr (.inr (.inl ⟨fun h ↦ hxy (hcast.mp h), j, cid,
      by simp [addFreshCluster, ext2, x.2, hx], by simp [addFreshCluster, ext2, y.2, hy], rfl⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨hcast.mpr hxy, j, cid,
      by simp [addFreshCluster, ext2, x.2, hx], rfl⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨j, cid, by simp [addFreshCluster, ext2, x.2, hx],
      by simp [addFreshCluster, ext2, y.2, hy], rfl⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨j, cid,
      by simp [addFreshCluster, ext2, x.2, hx], by simp [addFreshCluster, ext2, y.2, hy], rfl⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨j, cid,
      by simp [addFreshCluster, ext2, x.2, hx], by simp [addFreshCluster, ext2, y.2, hy],
      by simp [addFreshCluster, x.2, htx], rfl⟩)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨j, cid,
      by simp [addFreshCluster, ext2, x.2, hx], by simp [addFreshCluster, ext2, y.2, hy],
      .inl ⟨rfl, by simp [addFreshCluster, x.2, htx]⟩⟩))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨j, cid,
      by simp [addFreshCluster, ext2, x.2, hx], by simp [addFreshCluster, ext2, y.2, hy],
      .inr ⟨rfl, by simp [addFreshCluster, x.2, y.2, hax]⟩⟩))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨j, cid,
      by simp [addFreshCluster, ext2, x.2, hx], by simp [addFreshCluster, ext2, y.2, hy],
      by simp [addFreshCluster, y.2, hty], rfl⟩)))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨j, cid,
      by simp [addFreshCluster, ext2, x.2, hx], by simp [addFreshCluster, ext2, y.2, hy],
      .inl ⟨rfl, by simp [addFreshCluster, y.2, hty]⟩⟩))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨j, cid,
      by simp [addFreshCluster, ext2, x.2, hx], by simp [addFreshCluster, ext2, y.2, hy],
      .inr ⟨rfl, by simp [addFreshCluster, x.2, y.2, hby]⟩⟩))))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      ⟨by simp [addFreshCluster, ext2, x.2, hx], by simp [addFreshCluster, ext2, y.2, hy],
      k, rfl, by simp [addFreshCluster, x.2, y.2, hab]⟩))))))))))

theorem addFreshCluster_oldEdgeTop_step {n : ℕ} {C : ClusterState n} (hV : C.Valid)
    (i : Fin (2 * n + 1)) (eFirst : Bool) (dOpt rOpt : Option (Fin C.size))
    (withA withB : Bool)
    (hstepAB : ∀ u w, dOpt = some u → rOpt = some w → C.sort u = .nodeD → C.sort w = .nodeR →
      C.edgeAB u w (nextIdx i) ∨ C.edgeAB u w i)
    (x y : Fin C.size) {s : Sn n}
    (hs : s ∈ (C.addFreshCluster i eFirst dOpt rOpt withA withB).edgeTop
      (x.castAdd 2) (y.castAdd 2)) :
    s ∈ C.edgeTop x y ∨ ∃ k, s = Sn.ab (nextIdx k) ∧ Sn.ab k ∈ C.edgeTop x y := by
  have hcast : (x.castAdd 2 = y.castAdd 2) ↔ (x = y) := by simp [Fin.ext_iff]
  rcases hs with ⟨hxy, hx, rfl⟩ | ⟨hxy, hx, rfl⟩ | ⟨hxy, j, cid, hx, h⟩ |
    ⟨hxy, j, cid, hx, hy, rfl⟩ | ⟨hxy, j, cid, hx, rfl⟩ | ⟨j, cid, hx, hy, rfl⟩ |
    ⟨j, cid, hx, hy, rfl⟩ | ⟨j, cid, hx, hy, htx, rfl⟩ |
    ⟨j, cid, hx, hy, ⟨rfl, htx⟩ | ⟨rfl, hax⟩⟩ | ⟨j, cid, hx, hy, hty, rfl⟩ |
    ⟨j, cid, hx, hy, ⟨rfl, hty⟩ | ⟨rfl, hby⟩⟩ | ⟨hx, hy, k, rfl, hab⟩
  · exact .inl (.inl ⟨hcast.mp hxy, by simpa [addFreshCluster, ext2, x.2] using hx, rfl⟩)
  · exact .inl (.inr (.inl ⟨hcast.mp hxy, by simpa [addFreshCluster, ext2, x.2] using hx, rfl⟩))
  · exact .inl (.inr (.inr (.inl ⟨hcast.mp hxy, j, cid,
      by simpa [addFreshCluster, ext2, x.2] using hx, h⟩)))
  · exact .inl (.inr (.inr (.inr (.inl ⟨fun h ↦ hxy (hcast.mpr h), j, cid,
      by simpa [addFreshCluster, ext2, x.2] using hx,
      by simpa [addFreshCluster, ext2, y.2] using hy, rfl⟩))))
  · exact .inl (.inr (.inr (.inr (.inr (.inl ⟨hcast.mp hxy, j, cid,
      by simpa [addFreshCluster, ext2, x.2] using hx, rfl⟩)))))
  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inl ⟨j, cid,
      by simpa [addFreshCluster, ext2, x.2] using hx,
      by simpa [addFreshCluster, ext2, y.2] using hy, rfl⟩))))))
  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨j, cid,
      by simpa [addFreshCluster, ext2, x.2] using hx,
      by simpa [addFreshCluster, ext2, y.2] using hy, rfl⟩)))))))
  · simp only [addFreshCluster, ext2, Fin.val_castAdd, x.2, y.2, ↓reduceDIte] at hx hy htx
    rcases htx with htx | ⟨_, _, rfl⟩
    · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨j, cid, hx, hy, htx, rfl⟩))))))))
    · have := hV.cid_sortE y j C.nextCid hy; omega
  · simp only [addFreshCluster, ext2, Fin.val_castAdd, x.2, y.2, ↓reduceDIte] at hx hy htx
    rcases htx with htx | ⟨_, _, rfl⟩
    · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        (.inl ⟨j, cid, hx, hy, .inl ⟨rfl, htx⟩⟩)))))))))
    · have := hV.cid_sortM y j C.nextCid hy; omega
  · simp only [addFreshCluster, ext2, Fin.val_castAdd, x.2, y.2, ↓reduceDIte] at hx hy hax
    exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inl ⟨j, cid, hx, hy, .inr ⟨rfl, hax⟩⟩)))))))))
  · simp only [addFreshCluster, ext2, Fin.val_castAdd, x.2, y.2, ↓reduceDIte] at hx hy hty
    rcases hty with hty | ⟨_, _, rfl⟩
    · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        (.inl ⟨j, cid, hx, hy, hty, rfl⟩))))))))))
    · have := hV.cid_sortE x j C.nextCid hx; omega
  · simp only [addFreshCluster, ext2, Fin.val_castAdd, x.2, y.2, ↓reduceDIte] at hx hy hty
    rcases hty with hty | ⟨_, _, rfl⟩
    · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        (.inl ⟨j, cid, hx, hy, .inl ⟨rfl, hty⟩⟩)))))))))))
    · have := hV.cid_sortM x j C.nextCid hx; omega
  · simp only [addFreshCluster, ext2, Fin.val_castAdd, x.2, y.2, ↓reduceDIte] at hx hy hby
    exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inl ⟨j, cid, hx, hy, .inr ⟨rfl, hby⟩⟩)))))))))))
  · simp only [addFreshCluster, ext2, Fin.val_castAdd, x.2, y.2, ↓reduceDIte] at hx hy hab
    rcases hab with hab | ⟨hd, hr, rfl⟩
    · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        ⟨hx, hy, k, rfl, hab⟩)))))))))))
    · rcases hstepAB x y hd hr hx hy with hnext | hcur
      · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
          ⟨hx, hy, nextIdx i, rfl, hnext⟩)))))))))))
      · exact .inr ⟨i, rfl, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
          ⟨hx, hy, i, rfl, hcur⟩))))))))))⟩

/-! ### Projection API Lemmas for State Extensions -/

/-- Sort of an existing node after `addFreshR`. -/
@[simp] theorem addFreshR_sort_castSucc {n : ℕ} (C : ClusterState n)
    (co : Option (Fin (2 * n + 1) × ℕ × Option (Fin C.size)))
    (ao : Option (Fin C.size × Fin (2 * n + 1))) (x : Fin C.size) :
    (C.addFreshR co ao).sort x.castSucc = C.sort x := by simp [addFreshR, ext1, x.2]

/-- Sort of the fresh node after `addFreshR`. -/
@[simp] theorem addFreshR_sort_last {n : ℕ} (C : ClusterState n)
    (co : Option (Fin (2 * n + 1) × ℕ × Option (Fin C.size)))
    (ao : Option (Fin C.size × Fin (2 * n + 1))) :
    (C.addFreshR co ao).sort (Fin.last C.size) = .nodeR := by simp [addFreshR, ext1]

/-- Cluster touch of the fresh `R`-node after `addFreshR`. -/
@[simp] theorem addFreshR_touchR_last {n : ℕ} (C : ClusterState n)
    (i : Fin (2 * n + 1)) (cid : ℕ) (srcOpt : Option (Fin C.size))
    (ao : Option (Fin C.size × Fin (2 * n + 1))) :
    (C.addFreshR (some (i, cid, srcOpt)) ao).touchR i cid (Fin.last C.size) := by simp [addFreshR]

/-- Direct `b`-edge to the fresh `R`-node after `addFreshR`. -/
@[simp] theorem addFreshR_edgeB_castSucc_last {n : ℕ} (C : ClusterState n)
    (i : Fin (2 * n + 1)) (cid : ℕ) (x : Fin C.size)
    (ao : Option (Fin C.size × Fin (2 * n + 1))) :
    (C.addFreshR (some (i, cid, some x)) ao).edgeB x.castSucc (Fin.last C.size) := by
  simp [addFreshR, x.2]

/-- Direct `ab`-edge to the fresh `R`-node after `addFreshR`. -/
@[simp] theorem addFreshR_edgeAB_castSucc_last {n : ℕ} (C : ClusterState n)
    (co : Option (Fin (2 * n + 1) × ℕ × Option (Fin C.size)))
    (x : Fin C.size) (j : Fin (2 * n + 1)) :
    (C.addFreshR co (some (x, j))).edgeAB x.castSucc (Fin.last C.size) j := by
  simp [addFreshR, x.2]

/-- Sort of an existing node after `addFreshD`. -/
@[simp] theorem addFreshD_sort_castSucc {n : ℕ} (C : ClusterState n)
    (co : Option (Fin (2 * n + 1) × ℕ × Option (Fin C.size)))
    (ao : Option (Fin C.size × Fin (2 * n + 1))) (y : Fin C.size) :
    (C.addFreshD co ao).sort y.castSucc = C.sort y := by simp [addFreshD, ext1, y.2]

/-- Sort of the fresh node after `addFreshD`. -/
@[simp] theorem addFreshD_sort_last {n : ℕ} (C : ClusterState n)
    (co : Option (Fin (2 * n + 1) × ℕ × Option (Fin C.size)))
    (ao : Option (Fin C.size × Fin (2 * n + 1))) :
    (C.addFreshD co ao).sort (Fin.last C.size) = .nodeD := by simp [addFreshD, ext1]

/-- Cluster touch of the fresh `D`-node after `addFreshD`. -/
@[simp] theorem addFreshD_touchD_last {n : ℕ} (C : ClusterState n)
    (i : Fin (2 * n + 1)) (cid : ℕ) (tgtOpt : Option (Fin C.size))
    (ao : Option (Fin C.size × Fin (2 * n + 1))) :
    (C.addFreshD (some (i, cid, tgtOpt)) ao).touchD (Fin.last C.size) i cid := by simp [addFreshD]

/-- Direct `a`-edge from the fresh `D`-node after `addFreshD`. -/
@[simp] theorem addFreshD_edgeA_last_castSucc {n : ℕ} (C : ClusterState n)
    (i : Fin (2 * n + 1)) (cid : ℕ) (y : Fin C.size)
    (ao : Option (Fin C.size × Fin (2 * n + 1))) :
    (C.addFreshD (some (i, cid, some y)) ao).edgeA (Fin.last C.size) y.castSucc := by
  simp [addFreshD, y.2]

/-- Direct `ab`-edge from the fresh `D`-node after `addFreshD`. -/
@[simp] theorem addFreshD_edgeAB_last_castSucc {n : ℕ} (C : ClusterState n)
    (co : Option (Fin (2 * n + 1) × ℕ × Option (Fin C.size)))
    (y : Fin C.size) (j : Fin (2 * n + 1)) :
    (C.addFreshD co (some (y, j))).edgeAB (Fin.last C.size) y.castSucc j := by
  simp [addFreshD, y.2]

/-- Sort of an existing node after `addMToCluster`. -/
@[simp] theorem addMToCluster_sort_castSucc {n : ℕ} (C : ClusterState n)
    (i : Fin (2 * n + 1)) (cid : ℕ) (isA : Bool) (anchor x : Fin C.size) :
    (C.addMToCluster i cid isA anchor).sort x.castSucc = C.sort x := by
  simp [addMToCluster, ext1, x.2]

/-- Sort of the fresh `M`-node after `addMToCluster`. -/
@[simp] theorem addMToCluster_sort_last {n : ℕ} (C : ClusterState n)
    (i : Fin (2 * n + 1)) (cid : ℕ) (isA : Bool) (anchor : Fin C.size) :
    (C.addMToCluster i cid isA anchor).sort (Fin.last C.size) = .nodeM i cid := by
  simp [addMToCluster, ext1]

/-- Direct `a`-edge into the fresh `M`-node after `addMToCluster` with `isA = true`. -/
@[simp] theorem addMToCluster_edgeA_castSucc_last {n : ℕ} (C : ClusterState n)
    (i : Fin (2 * n + 1)) (cid : ℕ) (x : Fin C.size) :
    (C.addMToCluster i cid true x).edgeA x.castSucc (Fin.last C.size) := by
  simp [addMToCluster, x.2]

/-- Direct `b`-edge from the fresh `M`-node after `addMToCluster` with `isA = false`. -/
@[simp] theorem addMToCluster_edgeB_last_castSucc {n : ℕ} (C : ClusterState n)
    (i : Fin (2 * n + 1)) (cid : ℕ) (z : Fin C.size) :
    (C.addMToCluster i cid false z).edgeB (Fin.last C.size) z.castSucc := by
  simp [addMToCluster, z.2]

/-- Sort of an existing node after `addFreshCluster`. -/
@[simp] theorem addFreshCluster_sort_castAdd {n : ℕ} (C : ClusterState n)
    (i : Fin (2 * n + 1)) (eFirst : Bool) (dOpt rOpt : Option (Fin C.size))
    (withA withB : Bool) (x : Fin C.size) :
    (C.addFreshCluster i eFirst dOpt rOpt withA withB).sort (x.castAdd 2) = C.sort x := by
  simp [addFreshCluster, ext2, x.2]

/-- Sort of the first fresh node `C.size` in `addFreshCluster` when `eFirst = false`. -/
@[simp] theorem addFreshCluster_sort_mid_false {n : ℕ} (C : ClusterState n)
    (i : Fin (2 * n + 1)) (dOpt rOpt : Option (Fin C.size))
    (withA withB : Bool) (h : C.size < C.size + 2) :
    (C.addFreshCluster i false dOpt rOpt withA withB).sort ⟨C.size, h⟩ = .nodeM i C.nextCid := by
  simp [addFreshCluster, ext2]

/-- Sort of the first fresh node `C.size` in `addFreshCluster` when `eFirst = true`. -/
@[simp] theorem addFreshCluster_sort_mid_true {n : ℕ} (C : ClusterState n)
    (i : Fin (2 * n + 1)) (dOpt rOpt : Option (Fin C.size))
    (withA withB : Bool) (h : C.size < C.size + 2) :
    (C.addFreshCluster i true dOpt rOpt withA withB).sort ⟨C.size, h⟩ = .nodeE i C.nextCid := by
  simp [addFreshCluster, ext2]

/-- `touchD` for the attached `D`-node in `addFreshCluster`. -/
@[simp] theorem addFreshCluster_touchD_castAdd {n : ℕ} (C : ClusterState n)
    (i : Fin (2 * n + 1)) (eFirst : Bool) (x : Fin C.size) (rOpt : Option (Fin C.size))
    (withA withB : Bool) :
    (C.addFreshCluster i eFirst (some x) rOpt withA withB).touchD (x.castAdd 2) i C.nextCid := by
  simp [addFreshCluster, x.2]

/-- `touchR` for the attached `R`-node in `addFreshCluster`. -/
@[simp] theorem addFreshCluster_touchR_castAdd {n : ℕ} (C : ClusterState n)
    (i : Fin (2 * n + 1)) (eFirst : Bool) (dOpt : Option (Fin C.size)) (z : Fin C.size)
    (withA withB : Bool) :
    (C.addFreshCluster i eFirst dOpt (some z) withA withB).touchR i C.nextCid (z.castAdd 2) := by
  simp [addFreshCluster, z.2]

/-- Direct `a`-edge into the fresh `M`-node in `addFreshCluster`. -/
@[simp] theorem addFreshCluster_edgeA_castAdd_mid {n : ℕ} (C : ClusterState n)
    (i : Fin (2 * n + 1)) (x : Fin C.size) (rOpt : Option (Fin C.size))
    (withB : Bool) (h : C.size < C.size + 2) :
    (C.addFreshCluster i false (some x) rOpt true withB).edgeA (x.castAdd 2) ⟨C.size, h⟩ := by
  simp [addFreshCluster, x.2]

/-- Direct `b`-edge from the fresh `M`-node in `addFreshCluster`. -/
@[simp] theorem addFreshCluster_edgeB_mid_castAdd {n : ℕ} (C : ClusterState n)
    (i : Fin (2 * n + 1)) (dOpt : Option (Fin C.size)) (z : Fin C.size)
    (withA : Bool) (h : C.size < C.size + 2) :
    (C.addFreshCluster i false dOpt (some z) withA true).edgeB ⟨C.size, h⟩ (z.castAdd 2) := by
  simp [addFreshCluster, z.2]

end ClusterState

end Papers.arxiv_2106_02709
