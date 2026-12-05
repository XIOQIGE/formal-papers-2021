module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Korotyaev, Natalia Saburova, "On
   continuous spectrum of magnetic Schr\"odinger operators on periodic discrete graphs",
   arXiv:2101.05571, https://arxiv.org/abs/2101.05571. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.LinearAlgebra.Basis.Defs
public import TauCeti.Combinatorics.Graph.Serre.Basic

/-!
# Periodic Discrete Graphs and Fundamental Graph Quotients

This module defines $\Gamma$-periodic discrete graphs $\mathcal{G} = (\mathcal{V}, \mathcal{E})$
embedded in $\mathbb{R}^d$ with respect to a rank-$d$ lattice $\Gamma$ with basis
$\mathbb{A} = \{a_1, \ldots, a_d\}$, together with their lattice coordinate decompositions,
oriented edge indices $\tau(\mathbf{e}) \in \mathbb{Z}^d$, fundamental quotient graphs
$\mathcal{G}_* = \mathcal{G}/\Gamma$, and canonical fundamental-cell representatives.

## Main declarations

* `Papers.arxiv_2101_05571.PeriodicGraph`: a locally finite connected $\Gamma$-periodic
  Serre graph embedded in $\mathbb{R}^d$ with finite fundamental quotient $\mathcal{G}_*$.
* `Papers.arxiv_2101_05571.PeriodicGraph.vertexLatticeCoord`: the integer lattice coordinate
  $[v]_{\mathbb{A}} \in \mathbb{Z}^d$ of a vertex $v \in \mathcal{V}$.
* `Papers.arxiv_2101_05571.PeriodicGraph.edgeIndex`: the edge index
  $\tau(\mathbf{e}) = [\mathrm{tgt}(\mathbf{e})]_{\mathbb{A}} -
  [\mathrm{src}(\mathbf{e})]_{\mathbb{A}} \in \mathbb{Z}^d$.
* `Papers.arxiv_2101_05571.PeriodicGraph.quotSerreGraph`: the finite fundamental graph
  $\mathcal{G}_* = \mathcal{G}/\Gamma$.
* `Papers.arxiv_2101_05571.PeriodicGraph.vertexEquiv`: the canonical bijection
  $\mathcal{V}_* \times \mathbb{Z}^d \simeq \mathcal{V}$ induced by fundamental-cell
  representatives.
* `Papers.arxiv_2101_05571.PeriodicGraph.cellRep_eq_of_mem_Ico` and
  `Papers.arxiv_2101_05571.PeriodicGraph.eq_vTrans_unique`: uniqueness of the fundamental-cell
  decomposition $v = v_0 + [v]$ with $v_0 \in \Omega$ and $[v] \in \Gamma$.
* `Papers.arxiv_2101_05571.PeriodicGraph.exists_quotCycle_index_ne_zero`: existence of a cycle
  in $\mathcal{G}_*$ with nonzero cycle index when $1 \le d$.

## Source correspondence

* `main.tex`, Subsection 1.1 (`\er{fuce}`) and Subsections
  2.1–2.2 (`\er{cola}`–`\er{inin}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_05571

universe u v

/-- A connected $\Gamma$-periodic multigraph $\mathcal{G} = (\mathcal{V}, \mathcal{E})$ embedded
in $\mathbb{R}^d$ with respect to a rank-$d$ lattice $\Gamma$ having basis
$\{a_1, \ldots, a_d\}$, such that the fundamental quotient $\mathcal{G}_* = \mathcal{G}/\Gamma$
is finite. -/
structure PeriodicGraph (d : ℕ) where
  /-- Underlying directed-dart multigraph allowing loops and parallel edges. -/
  toSerreGraph : TauCeti.SerreGraph.{u, v}
  /-- Basis $\{a_1, \ldots, a_d\}$ of the period lattice $\Gamma \subset \mathbb{R}^d$. -/
  basis : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))
  /-- Embedding of vertices into $\mathbb{R}^d$. -/
  pos : toSerreGraph.V → EuclideanSpace ℝ (Fin d)
  /-- Lattice translation action of $\mathbb{Z}^d \cong \Gamma$ on vertices. -/
  vTrans : (Fin d → ℤ) → toSerreGraph.V → toSerreGraph.V
  /-- Lattice translation action of $\mathbb{Z}^d \cong \Gamma$ on oriented edges. -/
  eTrans : (Fin d → ℤ) → toSerreGraph.E → toSerreGraph.E
  /-- Zero lattice shift acts trivially on vertices. -/
  zero_vTrans : ∀ w, vTrans 0 w = w
  /-- Compatibility of vertex shifts with addition in $\mathbb{Z}^d$. -/
  add_vTrans : ∀ m n w, vTrans (m + n) w = vTrans m (vTrans n w)
  /-- Zero lattice shift acts trivially on oriented edges. -/
  zero_eTrans : ∀ e, eTrans 0 e = e
  /-- Compatibility of oriented-edge shifts with addition in $\mathbb{Z}^d$. -/
  add_eTrans : ∀ m n e, eTrans (m + n) e = eTrans m (eTrans n e)
  /-- Lattice shifts commute with taking the initial vertex of an oriented edge. -/
  src_eTrans : ∀ m e, toSerreGraph.src (eTrans m e) = vTrans m (toSerreGraph.src e)
  /-- Lattice shifts commute with edge reversal. -/
  rev_eTrans : ∀ m e, toSerreGraph.rev (eTrans m e) = eTrans m (toSerreGraph.rev e)
  /-- Shifting a vertex by $m \in \mathbb{Z}^d$ shifts its lattice coordinates by $m$. -/
  pos_vTrans : ∀ m w s,
    basis.repr (pos (vTrans m w)) s = basis.repr (pos w) s + (m s : ℝ)
  /-- The vertex set $\mathcal{V}$ is nonempty. -/
  nonemptyV : Nonempty toSerreGraph.V
  /-- The periodic graph $\mathcal{G}$ is path-connected. -/
  connected : ∀ x y : toSerreGraph.V, Nonempty (toSerreGraph.toQuiver.Path x y)
  /-- The quotient vertex set $\mathcal{V}_* = \mathcal{V}/\Gamma$ is finite. -/
  finiteQuotV : Finite (Quotient ⟨fun x y => ∃ m : Fin d → ℤ, vTrans m x = y,
    ⟨fun x => ⟨0, zero_vTrans x⟩,
     fun ⟨m, hm⟩ => ⟨-m, by rw [← hm, ← add_vTrans, neg_add_cancel, zero_vTrans]⟩,
     fun ⟨m, hm⟩ ⟨n, hn⟩ => ⟨n + m, by rw [add_vTrans, hm, hn]⟩⟩⟩)
  /-- The quotient oriented-edge set $\mathcal{A}_* = \mathcal{A}/\Gamma$ is finite. -/
  finiteQuotE : Finite (Quotient ⟨fun e₁ e₂ => ∃ m : Fin d → ℤ, eTrans m e₁ = e₂,
    ⟨fun e => ⟨0, zero_eTrans e⟩,
     fun ⟨m, hm⟩ => ⟨-m, by rw [← hm, ← add_eTrans, neg_add_cancel, zero_eTrans]⟩,
     fun ⟨m, hm⟩ ⟨n, hn⟩ => ⟨n + m, by rw [add_eTrans, hm, hn]⟩⟩⟩)

namespace PeriodicGraph

variable {d : ℕ} (G : PeriodicGraph.{u, v} d)

/-- Lattice shifts commute with taking the terminal vertex of an oriented edge. -/
@[simp]
theorem tgt_eTrans (m : Fin d → ℤ) (e : G.toSerreGraph.E) :
    G.toSerreGraph.tgt (G.eTrans m e) = G.vTrans m (G.toSerreGraph.tgt e) := by
  simp only [TauCeti.SerreGraph.tgt_def, G.rev_eTrans, G.src_eTrans]

/-- Lattice translation on vertices is injective in the lattice vector. -/
theorem vTrans_left_injective (w : G.toSerreGraph.V) :
    Function.Injective (fun m : Fin d → ℤ => G.vTrans m w) := by
  intro m n hmn
  ext s
  have h := congrArg (fun x => G.basis.repr (G.pos x) s) hmn
  simp only [G.pos_vTrans, add_right_inj, Int.cast_inj] at h
  exact h

/-- Lattice translation on vertices is injective in the vertex for a fixed shift. -/
theorem vTrans_right_injective (m : Fin d → ℤ) :
    Function.Injective (G.vTrans m) := by
  intro x y hxy
  calc
    x = G.vTrans (-m) (G.vTrans m x) := by
      rw [← G.add_vTrans, neg_add_cancel, G.zero_vTrans]
    _ = G.vTrans (-m) (G.vTrans m y) := by rw [hxy]
    _ = y := by rw [← G.add_vTrans, neg_add_cancel, G.zero_vTrans]

/-- Lattice translation on oriented edges is injective in the edge for a fixed shift. -/
theorem eTrans_right_injective (m : Fin d → ℤ) :
    Function.Injective (G.eTrans m) := by
  intro e₁ e₂ he
  calc
    e₁ = G.eTrans (-m) (G.eTrans m e₁) := by
      rw [← G.add_eTrans, neg_add_cancel, G.zero_eTrans]
    _ = G.eTrans (-m) (G.eTrans m e₂) := by rw [he]
    _ = e₂ := by rw [← G.add_eTrans, neg_add_cancel, G.zero_eTrans]

/-- Lattice translation on oriented edges is injective in the lattice vector. -/
theorem eTrans_left_injective (e : G.toSerreGraph.E) :
    Function.Injective (fun m : Fin d → ℤ => G.eTrans m e) := by
  intro m n hmn
  have h := congrArg G.toSerreGraph.src hmn
  rw [G.src_eTrans, G.src_eTrans] at h
  exact G.vTrans_left_injective _ h

/-- The integer lattice coordinate $[v]_{\mathbb{A}} \in \mathbb{Z}^d$ of a vertex
$v \in \mathcal{V}$ with respect to the basis $\mathbb{A} = \{a_1, \ldots, a_d\}$. -/
noncomputable def vertexLatticeCoord (w : G.toSerreGraph.V) : Fin d → ℤ :=
  fun s => ⌊G.basis.repr (G.pos w) s⌋

theorem vertexLatticeCoord_def (w : G.toSerreGraph.V) :
    G.vertexLatticeCoord w = fun s => ⌊G.basis.repr (G.pos w) s⌋ := by
  ext s
  simp [vertexLatticeCoord]

/-- Lattice coordinates are equivariant under $\Gamma$-translations. -/
@[simp]
theorem vertexLatticeCoord_vTrans (m : Fin d → ℤ) (w : G.toSerreGraph.V) :
    G.vertexLatticeCoord (G.vTrans m w) = G.vertexLatticeCoord w + m := by
  ext s
  simp only [vertexLatticeCoord, G.pos_vTrans, Pi.add_apply, Int.floor_add_intCast]

/-- The edge index $\tau(\mathbf{e}) = [\mathrm{tgt}(\mathbf{e})]_{\mathbb{A}} -
[\mathrm{src}(\mathbf{e})]_{\mathbb{A}} \in \mathbb{Z}^d$ of an oriented edge
$\mathbf{e} \in \mathcal{A}$. -/
noncomputable def edgeIndex (e : G.toSerreGraph.E) : Fin d → ℤ :=
  G.vertexLatticeCoord (G.toSerreGraph.tgt e) - G.vertexLatticeCoord (G.toSerreGraph.src e)

theorem edgeIndex_def (e : G.toSerreGraph.E) :
    G.edgeIndex e =
      G.vertexLatticeCoord (G.toSerreGraph.tgt e) -
        G.vertexLatticeCoord (G.toSerreGraph.src e) := by
  rw [edgeIndex]

/-- Reversing an oriented edge negates its edge index: $\tau(\underline{\mathbf{e}}) =
-\tau(\mathbf{e})$. -/
@[simp]
theorem edgeIndex_rev (e : G.toSerreGraph.E) :
    G.edgeIndex (G.toSerreGraph.rev e) = -G.edgeIndex e := by
  simp only [edgeIndex, TauCeti.SerreGraph.src_rev, TauCeti.SerreGraph.tgt_rev, neg_sub]

/-- Edge indices are $\Gamma$-periodic: $\tau(\mathbf{e} + a) = \tau(\mathbf{e})$. -/
@[simp]
theorem edgeIndex_eTrans (m : Fin d → ℤ) (e : G.toSerreGraph.E) :
    G.edgeIndex (G.eTrans m e) = G.edgeIndex e := by
  simp only [edgeIndex, tgt_eTrans, G.src_eTrans, vertexLatticeCoord_vTrans,
    add_sub_add_right_eq_sub]

/-- Orbit equivalence relation on vertices under $\Gamma$-translations. -/
@[expose] def vOrbitSetoid : Setoid G.toSerreGraph.V where
  r x y := ∃ m : Fin d → ℤ, G.vTrans m x = y
  iseqv :=
    ⟨fun x => ⟨0, G.zero_vTrans x⟩,
     fun ⟨m, hm⟩ => ⟨-m, by rw [← hm, ← G.add_vTrans, neg_add_cancel, G.zero_vTrans]⟩,
     fun ⟨m, hm⟩ ⟨n, hn⟩ => ⟨n + m, by rw [G.add_vTrans, hm, hn]⟩⟩

/-- Orbit equivalence relation on oriented edges under $\Gamma$-translations. -/
@[expose] def eOrbitSetoid : Setoid G.toSerreGraph.E where
  r e₁ e₂ := ∃ m : Fin d → ℤ, G.eTrans m e₁ = e₂
  iseqv :=
    ⟨fun e => ⟨0, G.zero_eTrans e⟩,
     fun ⟨m, hm⟩ => ⟨-m, by rw [← hm, ← G.add_eTrans, neg_add_cancel, G.zero_eTrans]⟩,
     fun ⟨m, hm⟩ ⟨n, hn⟩ => ⟨n + m, by rw [G.add_eTrans, hm, hn]⟩⟩

/-- The vertex set $\mathcal{V}_* = \mathcal{V}/\Gamma$ of the fundamental graph. -/
abbrev QuotV : Type u := Quotient (vOrbitSetoid G)

/-- The oriented edge set $\mathcal{A}_* = \mathcal{A}/\Gamma$ of the fundamental graph. -/
abbrev QuotE : Type v := Quotient (eOrbitSetoid G)

noncomputable instance instFintypeQuotV : Fintype (QuotV G) :=
  @Fintype.ofFinite (QuotV G) G.finiteQuotV

noncomputable instance instFintypeQuotE : Fintype (QuotE G) :=
  @Fintype.ofFinite (QuotE G) G.finiteQuotE

noncomputable instance instDecidableEqQuotV : DecidableEq (QuotV G) :=
  Classical.decEq _

noncomputable instance instDecidableEqQuotE : DecidableEq (QuotE G) :=
  Classical.decEq _

instance instNonemptyQuotV : Nonempty (QuotV G) :=
  let ⟨w⟩ := G.nonemptyV
  ⟨Quotient.mk (vOrbitSetoid G) w⟩

/-- Quotient projection $\mathcal{V} \to \mathcal{V}_*$. -/
@[expose] def toQuotV (w : G.toSerreGraph.V) : QuotV G :=
  Quotient.mk (vOrbitSetoid G) w

/-- Quotient projection $\varphi : \mathcal{A} \to \mathcal{A}_*$. -/
@[expose] def toQuotE (e : G.toSerreGraph.E) : QuotE G :=
  Quotient.mk (eOrbitSetoid G) e

@[simp]
theorem toQuotV_vTrans (m : Fin d → ℤ) (w : G.toSerreGraph.V) :
    G.toQuotV (G.vTrans m w) = G.toQuotV w :=
  Quotient.sound ⟨-m, by rw [← G.add_vTrans, neg_add_cancel, G.zero_vTrans]⟩

@[simp]
theorem toQuotE_eTrans (m : Fin d → ℤ) (e : G.toSerreGraph.E) :
    G.toQuotE (G.eTrans m e) = G.toQuotE e :=
  Quotient.sound ⟨-m, by rw [← G.add_eTrans, neg_add_cancel, G.zero_eTrans]⟩

theorem toQuotV_eq_iff {x y : G.toSerreGraph.V} :
    G.toQuotV x = G.toQuotV y ↔ ∃ m : Fin d → ℤ, G.vTrans m x = y :=
  Quotient.eq (r := vOrbitSetoid G)

theorem toQuotE_eq_iff {e₁ e₂ : G.toSerreGraph.E} :
    G.toQuotE e₁ = G.toQuotE e₂ ↔ ∃ m : Fin d → ℤ, G.eTrans m e₁ = e₂ :=
  Quotient.eq (r := eOrbitSetoid G)

/-- Initial vertex map on the fundamental graph $\mathcal{G}_*$. -/
@[expose] def quotSrc : QuotE G → QuotV G :=
  Quotient.lift (fun e => G.toQuotV (G.toSerreGraph.src e)) fun _ _ ⟨m, hm⟩ =>
    Quotient.sound ⟨m, by rw [← hm, G.src_eTrans]⟩

@[simp]
theorem quotSrc_toQuotE (e : G.toSerreGraph.E) :
    G.quotSrc (G.toQuotE e) = G.toQuotV (G.toSerreGraph.src e) :=
  rfl

/-- Edge reversal map on the fundamental graph $\mathcal{G}_*$. -/
@[expose] def quotRev : QuotE G → QuotE G :=
  Quotient.lift (fun e => G.toQuotE (G.toSerreGraph.rev e)) fun _ _ ⟨m, hm⟩ =>
    Quotient.sound ⟨m, by rw [← hm, G.rev_eTrans]⟩

@[simp]
theorem quotRev_toQuotE (e : G.toSerreGraph.E) :
    G.quotRev (G.toQuotE e) = G.toQuotE (G.toSerreGraph.rev e) :=
  rfl

@[simp]
theorem quotRev_quotRev (e : QuotE G) : G.quotRev (G.quotRev e) = e := by
  induction e using Quotient.inductionOn with
  | h e =>
    change G.quotRev (G.quotRev (G.toQuotE e)) = G.toQuotE e
    rw [quotRev_toQuotE, quotRev_toQuotE, G.toSerreGraph.rev_rev]

theorem quotRev_ne (e : QuotE G) : G.quotRev e ≠ e := by
  induction e using Quotient.inductionOn with
  | h e =>
    change G.quotRev (G.toQuotE e) ≠ G.toQuotE e
    rw [quotRev_toQuotE]
    intro h
    obtain ⟨m, hm⟩ := (toQuotE_eq_iff G).mp h
    have hme : G.eTrans m e = G.toSerreGraph.rev e := by
      calc
        G.eTrans m e = G.eTrans m (G.toSerreGraph.rev (G.toSerreGraph.rev e)) := by
          rw [G.toSerreGraph.rev_rev]
        _ = G.toSerreGraph.rev (G.eTrans m (G.toSerreGraph.rev e)) :=
          (G.rev_eTrans m (G.toSerreGraph.rev e)).symm
        _ = G.toSerreGraph.rev e := by rw [hm]
    have hrev2 : G.eTrans (m + m) e = e := by
      rw [G.add_eTrans, hme, hm]
    have h1 : m + m = 0 := G.eTrans_left_injective e (hrev2.trans (G.zero_eTrans e).symm)
    have hm0 : m = 0 := by
      ext s
      have hs := congrFun h1 s
      simp only [Pi.add_apply, Pi.zero_apply] at hs
      exact add_self_eq_zero.mp hs
    rw [hm0, G.zero_eTrans] at hm
    exact G.toSerreGraph.rev_ne e hm

/-- The fundamental quotient graph $\mathcal{G}_* = \mathcal{G}/\Gamma$ as a finite
`TauCeti.SerreGraph`. -/
@[expose] def quotSerreGraph : TauCeti.SerreGraph.{u, v} where
  V := QuotV G
  E := QuotE G
  src := G.quotSrc
  rev := G.quotRev
  rev_rev := G.quotRev_quotRev
  rev_ne := G.quotRev_ne

/-- Terminal vertex map on the fundamental graph $\mathcal{G}_*$. -/
@[expose] def quotTgt (e : QuotE G) : QuotV G :=
  (G.quotSerreGraph).tgt e

@[simp]
theorem quotTgt_toQuotE (e : G.toSerreGraph.E) :
    G.quotTgt (G.toQuotE e) = G.toQuotV (G.toSerreGraph.tgt e) :=
  rfl

/-- Induced edge index $\tau(\mathbf{e}_*) \in \mathbb{Z}^d$ on the fundamental graph
$\mathcal{G}_*$. -/
@[expose] noncomputable def quotEdgeIndex : QuotE G → (Fin d → ℤ) :=
  Quotient.lift G.edgeIndex fun _ _ ⟨m, hm⟩ => by
    rw [← hm, edgeIndex_eTrans]

@[simp]
theorem quotEdgeIndex_toQuotE (e : G.toSerreGraph.E) :
    G.quotEdgeIndex (G.toQuotE e) = G.edgeIndex e :=
  rfl

@[simp]
theorem quotEdgeIndex_quotRev (e : QuotE G) :
    G.quotEdgeIndex (G.quotRev e) = -G.quotEdgeIndex e := by
  induction e using Quotient.inductionOn with
  | h e =>
    change G.quotEdgeIndex (G.quotRev (G.toQuotE e)) = -G.quotEdgeIndex (G.toQuotE e)
    rw [quotRev_toQuotE, quotEdgeIndex_toQuotE, quotEdgeIndex_toQuotE, edgeIndex_rev]

/-- Canonical representative of $v_* \in \mathcal{V}_*$ lying in the fundamental cell
$\Omega = \{ \sum_{s=1}^d t_s a_s : 0 \le t_s < 1 \}$. -/
noncomputable def cellRep (w : QuotV G) : G.toSerreGraph.V :=
  G.vTrans (-G.vertexLatticeCoord w.out) w.out

@[simp]
theorem toQuotV_cellRep (w : QuotV G) :
    G.toQuotV (G.cellRep w) = w := by
  dsimp only [cellRep]
  rw [G.toQuotV_vTrans]
  exact Quotient.out_eq w

@[simp]
theorem vertexLatticeCoord_cellRep (w : QuotV G) :
    G.vertexLatticeCoord (G.cellRep w) = 0 := by
  simp only [cellRep, vertexLatticeCoord_vTrans, add_neg_cancel]

/-- The fundamental-cell representative has lattice coordinates $t_s \in [0, 1)$. -/
theorem basis_repr_pos_cellRep_mem_Ico (w : QuotV G) (s : Fin d) :
    G.basis.repr (G.pos (G.cellRep w)) s ∈ Set.Ico (0 : ℝ) 1 := by
  dsimp only [cellRep]
  rw [G.pos_vTrans, Pi.neg_apply, vertexLatticeCoord_def, Int.cast_neg]
  set x : ℝ := G.basis.repr (G.pos w.out) s
  constructor
  · have h : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
    linarith
  · have h : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
    linarith

/-- Every vertex $v \in \mathcal{V}$ decomposes uniquely as
$v = \mathrm{vTrans}\, [v]_{\mathbb{A}}\, (\mathrm{cellRep}\, [v]_*)$. -/
theorem eq_vTrans_cellRep (w : G.toSerreGraph.V) :
    G.vTrans (G.vertexLatticeCoord w) (G.cellRep (G.toQuotV w)) = w := by
  obtain ⟨m, hm⟩ := (toQuotV_eq_iff G).mp (G.toQuotV_cellRep (G.toQuotV w))
  have hcoord : G.vertexLatticeCoord w = G.vertexLatticeCoord (G.cellRep (G.toQuotV w)) + m := by
    conv_lhs => rw [← hm]
    exact G.vertexLatticeCoord_vTrans m (G.cellRep (G.toQuotV w))
  rw [vertexLatticeCoord_cellRep, zero_add] at hcoord
  rw [hcoord, hm]

/-- A vertex whose lattice coordinates all lie in $[0, 1)$ coincides with the fundamental-cell
representative of its quotient class. -/
theorem cellRep_eq_of_mem_Ico (v₀ : G.toSerreGraph.V)
    (hv₀ : ∀ s : Fin d, G.basis.repr (G.pos v₀) s ∈ Set.Ico (0 : ℝ) 1) :
    G.cellRep (G.toQuotV v₀) = v₀ := by
  have hcoord : G.vertexLatticeCoord v₀ = 0 := by
    ext s
    simp only [vertexLatticeCoord_def, Pi.zero_apply]
    exact Int.floor_eq_zero_iff.mpr (hv₀ s)
  have h := G.eq_vTrans_cellRep v₀
  rw [hcoord, G.zero_vTrans] at h
  exact h

/-- Uniqueness of the fundamental-cell decomposition $v = v_0 + [v]$ for a vertex $v_0$ in the
fundamental cell $\Omega$ and a lattice shift $m \in \mathbb{Z}^d$. -/
theorem eq_vTrans_unique {v₀ : G.toSerreGraph.V} {m : Fin d → ℤ} {w : G.toSerreGraph.V}
    (hv₀ : ∀ s : Fin d, G.basis.repr (G.pos v₀) s ∈ Set.Ico (0 : ℝ) 1)
    (hw : G.vTrans m v₀ = w) :
    v₀ = G.cellRep (G.toQuotV w) ∧ m = G.vertexLatticeCoord w := by
  have hcoord : G.vertexLatticeCoord v₀ = 0 := by
    ext s
    simp only [vertexLatticeCoord_def, Pi.zero_apply]
    exact Int.floor_eq_zero_iff.mpr (hv₀ s)
  constructor
  · rw [← hw, G.toQuotV_vTrans, G.cellRep_eq_of_mem_Ico v₀ hv₀]
  · rw [← hw, G.vertexLatticeCoord_vTrans, hcoord, zero_add]

/-- Canonical equivalence $\mathcal{V}_* \times \mathbb{Z}^d \simeq \mathcal{V}$. -/
@[expose] noncomputable def vertexEquiv : QuotV G × (Fin d → ℤ) ≃ G.toSerreGraph.V where
  toFun p := G.vTrans p.2 (G.cellRep p.1)
  invFun w := (G.toQuotV w, G.vertexLatticeCoord w)
  left_inv p := by
    ext
    · simp
    · simp
  right_inv w := G.eq_vTrans_cellRep w

@[simp]
theorem vertexEquiv_apply (p : QuotV G × (Fin d → ℤ)) :
    G.vertexEquiv p = G.vTrans p.2 (G.cellRep p.1) :=
  rfl

@[simp]
theorem vertexEquiv_symm_apply (w : G.toSerreGraph.V) :
    G.vertexEquiv.symm w = (G.toQuotV w, G.vertexLatticeCoord w) :=
  rfl

private theorem out_src_eq {w : G.toSerreGraph.V}
    (e : {e' : QuotE G // G.quotSrc e' = G.toQuotV w}) :
    G.toQuotV (G.toSerreGraph.src e.1.out) = G.toQuotV w := by
  have hout : G.toQuotE e.1.out = e.1 := Quotient.out_eq e.1
  rw [← G.quotSrc_toQuotE, hout, e.2]

/-- Lifting an oriented edge $\mathbf{e}_* \in \mathcal{A}_*$ to start at a given lift $w$ of
$\mathrm{src}(\mathbf{e}_*)$. -/
noncomputable def liftOutDart {w : G.toSerreGraph.V}
    (e : {e' : QuotE G // G.quotSrc e' = G.toQuotV w}) :
    {d₀ : G.toSerreGraph.E // G.toSerreGraph.src d₀ = w} :=
  let m := Classical.choose ((toQuotV_eq_iff G).mp (out_src_eq G e))
  have hm : G.vTrans m (G.toSerreGraph.src e.1.out) = w :=
    Classical.choose_spec ((toQuotV_eq_iff G).mp (out_src_eq G e))
  ⟨G.eTrans m e.1.out, by rw [G.src_eTrans, hm]⟩

/-- Bijection between outgoing oriented edges at $w \in \mathcal{V}$ and outgoing oriented edges
at $[w]_* \in \mathcal{V}_*$. -/
noncomputable def outDartEquiv (w : G.toSerreGraph.V) :
    {d₀ : G.toSerreGraph.E // G.toSerreGraph.src d₀ = w} ≃
      {e' : QuotE G // G.quotSrc e' = G.toQuotV w} where
  toFun d₀ := ⟨G.toQuotE d₀.1, by simp [d₀.2]⟩
  invFun e := G.liftOutDart e
  left_inv d₀ := by
    apply Subtype.ext
    let e₁ : {e' : QuotE G // G.quotSrc e' = G.toQuotV w} := ⟨G.toQuotE d₀.1, by simp [d₀.2]⟩
    change (G.liftOutDart e₁).1 = d₀.1
    have h1 : G.toQuotE (G.liftOutDart e₁).1 = G.toQuotE d₀.1 := by
      dsimp only [liftOutDart, e₁]
      rw [G.toQuotE_eTrans]
      exact Quotient.out_eq (G.toQuotE d₀.1)
    obtain ⟨m, hm⟩ := (toQuotE_eq_iff G).mp h1
    have hsrc :
        G.vTrans m (G.toSerreGraph.src (G.liftOutDart e₁).1) = G.toSerreGraph.src d₀.1 := by
      rw [← G.src_eTrans, hm]
    rw [(G.liftOutDart e₁).2, d₀.2] at hsrc
    have hm0 : m = 0 := G.vTrans_left_injective w (hsrc.trans (G.zero_vTrans w).symm)
    rw [hm0, G.zero_eTrans] at hm
    exact hm
  right_inv e := by
    apply Subtype.ext
    dsimp only [liftOutDart]
    rw [G.toQuotE_eTrans]
    exact Quotient.out_eq e.1

@[simp]
theorem outDartEquiv_apply (w : G.toSerreGraph.V)
    (d₀ : {d₀ : G.toSerreGraph.E // G.toSerreGraph.src d₀ = w}) :
    (G.outDartEquiv w d₀).1 = G.toQuotE d₀.1 := by
  rw [outDartEquiv]
  rfl

@[simp]
theorem outDartEquiv_symm_apply_toQuotE (w : G.toSerreGraph.V)
    (e : {e' : QuotE G // G.quotSrc e' = G.toQuotV w}) :
    G.toQuotE ((G.outDartEquiv w).symm e).1 = e.1 := by
  have h := congrArg Subtype.val ((G.outDartEquiv w).apply_symm_apply e)
  rwa [G.outDartEquiv_apply] at h

/-- The degree $\kappa_{v_*}$ of a vertex $v_* \in \mathcal{V}_*$ in the fundamental graph
$\mathcal{G}_*$. -/
noncomputable def quotDegree (w : QuotV G) : ℕ :=
  Fintype.card {e' : QuotE G // G.quotSrc e' = w}

theorem quotDegree_def (w : QuotV G) :
    G.quotDegree w = Fintype.card {e' : QuotE G // G.quotSrc e' = w} := by
  simp [quotDegree]

/-- Every lift $w \in \mathcal{V}$ of $v_* \in \mathcal{V}_*$ has finite outgoing dart set of
cardinality $\kappa_{v_*}$. -/
@[instance_reducible] noncomputable def outDartFintype (w : G.toSerreGraph.V) :
    Fintype {d₀ : G.toSerreGraph.E // G.toSerreGraph.src d₀ = w} :=
  Fintype.ofEquiv _ (G.outDartEquiv w).symm

theorem card_outDart_eq_quotDegree (w : G.toSerreGraph.V) :
    @Fintype.card _ (G.outDartFintype w) = G.quotDegree (G.toQuotV w) := by
  let _ : Fintype {d₀ : G.toSerreGraph.E // G.toSerreGraph.src d₀ = w} := G.outDartFintype w
  exact Fintype.card_congr (G.outDartEquiv w)

/-- Predicate that a list of oriented edges $(\mathbf{e}_1, \ldots, \mathbf{e}_n)$ in
$\mathcal{A}_*$ forms a directed walk from $u$ to $w$ in $\mathcal{G}_*$. -/
def IsQuotWalk : QuotV G → QuotV G → List (QuotE G) → Prop
  | u, w, [] => u = w
  | u, w, e :: es => G.quotSrc e = u ∧ IsQuotWalk (G.quotTgt e) w es

@[simp]
theorem isQuotWalk_nil (u w : QuotV G) : G.IsQuotWalk u w [] ↔ u = w :=
  Iff.rfl

@[simp]
theorem isQuotWalk_cons (u w : QuotV G) (e : QuotE G) (es : List (QuotE G)) :
    G.IsQuotWalk u w (e :: es) ↔ G.quotSrc e = u ∧ G.IsQuotWalk (G.quotTgt e) w es :=
  Iff.rfl

theorem isQuotWalk_append {u z w : QuotV G} {es₁ es₂ : List (QuotE G)}
    (h₁ : G.IsQuotWalk u z es₁) (h₂ : G.IsQuotWalk z w es₂) :
    G.IsQuotWalk u w (es₁ ++ es₂) := by
  induction es₁ generalizing u with
  | nil =>
    rw [isQuotWalk_nil] at h₁
    subst h₁
    exact h₂
  | cons e es₁ ih =>
    rw [isQuotWalk_cons] at h₁
    rw [List.cons_append, isQuotWalk_cons]
    exact ⟨h₁.1, ih h₁.2⟩

/-- Total index $\tau(\mathbf{p}) = \sum_{\mathbf{e} \in \mathbf{p}} \tau(\mathbf{e}) \in
\mathbb{Z}^d$ of a walk in the fundamental graph $\mathcal{G}_*$. -/
noncomputable def quotWalkIndex (es : List (QuotE G)) : Fin d → ℤ :=
  (es.map G.quotEdgeIndex).sum

theorem quotWalkIndex_def (es : List (QuotE G)) :
    G.quotWalkIndex es = (es.map G.quotEdgeIndex).sum := by
  simp [quotWalkIndex]

@[simp]
theorem quotWalkIndex_nil : G.quotWalkIndex [] = 0 := by
  simp [quotWalkIndex]

@[simp]
theorem quotWalkIndex_cons (e : QuotE G) (es : List (QuotE G)) :
    G.quotWalkIndex (e :: es) = G.quotEdgeIndex e + G.quotWalkIndex es := by
  simp [quotWalkIndex]

@[simp]
theorem quotWalkIndex_append (es₁ es₂ : List (QuotE G)) :
    G.quotWalkIndex (es₁ ++ es₂) = G.quotWalkIndex es₁ + G.quotWalkIndex es₂ := by
  simp [quotWalkIndex]

@[simp]
theorem quotSrc_quotRev (e : QuotE G) : G.quotSrc (G.quotRev e) = G.quotTgt e := by
  induction e using Quotient.inductionOn with
  | h e =>
    change G.quotSrc (G.quotRev (G.toQuotE e)) = G.quotTgt (G.toQuotE e)
    rw [quotRev_toQuotE, quotSrc_toQuotE, quotTgt_toQuotE, TauCeti.SerreGraph.src_rev]

@[simp]
theorem quotTgt_quotRev (e : QuotE G) : G.quotTgt (G.quotRev e) = G.quotSrc e := by
  induction e using Quotient.inductionOn with
  | h e =>
    change G.quotTgt (G.quotRev (G.toQuotE e)) = G.quotSrc (G.toQuotE e)
    rw [quotRev_toQuotE, quotTgt_toQuotE, quotSrc_toQuotE, TauCeti.SerreGraph.tgt_rev]

/-- The reversed walk $\underline{\mathbf{p}}$ obtained by reversing edge order and orientation
in $\mathcal{G}_*$. -/
def quotWalkRev (es : List (QuotE G)) : List (QuotE G) :=
  (es.map G.quotRev).reverse

theorem quotWalkRev_def (es : List (QuotE G)) :
    G.quotWalkRev es = (es.map G.quotRev).reverse := by
  rw [quotWalkRev]

@[simp]
theorem quotWalkRev_nil : G.quotWalkRev [] = [] := by
  simp [quotWalkRev]

theorem quotWalkRev_cons (e : QuotE G) (es : List (QuotE G)) :
    G.quotWalkRev (e :: es) = G.quotWalkRev es ++ [G.quotRev e] := by
  simp [quotWalkRev]

theorem quotWalkRev_append (es₁ es₂ : List (QuotE G)) :
    G.quotWalkRev (es₁ ++ es₂) = G.quotWalkRev es₂ ++ G.quotWalkRev es₁ := by
  simp [quotWalkRev]

/-- Reversing a directed walk from $u$ to $w$ produces a directed walk from $w$ to $u$. -/
theorem isQuotWalk_rev {u w : QuotV G} {es : List (QuotE G)}
    (h : G.IsQuotWalk u w es) : G.IsQuotWalk w u (G.quotWalkRev es) := by
  induction es generalizing u with
  | nil =>
    rw [isQuotWalk_nil] at h
    subst h
    simp
  | cons e es ih =>
    rw [isQuotWalk_cons] at h
    rw [quotWalkRev_cons]
    refine G.isQuotWalk_append (ih h.2) ?_
    simp [h.1]

/-- Reversing a walk negates its walk index: $\tau(\underline{\mathbf{p}}) = -\tau(\mathbf{p})$. -/
@[simp]
theorem quotWalkIndex_rev (es : List (QuotE G)) :
    G.quotWalkIndex (G.quotWalkRev es) = -G.quotWalkIndex es := by
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [quotWalkRev_cons, quotWalkIndex_append, ih, quotWalkIndex_cons, quotWalkIndex_cons,
      quotWalkIndex_nil, add_zero, quotEdgeIndex_quotRev]
    abel

/-- Projecting a path in $\mathcal{G}$ to a walk in the fundamental graph $\mathcal{G}_*$. -/
def quotProjectWalk :
    ∀ {x y : G.toSerreGraph.V}, G.toSerreGraph.toQuiver.Path x y → List (QuotE G)
  | _, _, Quiver.Path.nil => []
  | _, _, Quiver.Path.cons p e => quotProjectWalk p ++ [G.toQuotE e.1]

theorem isQuotWalk_quotProjectWalk :
    ∀ {x y : G.toSerreGraph.V} (p : G.toSerreGraph.toQuiver.Path x y),
      G.IsQuotWalk (G.toQuotV x) (G.toQuotV y) (G.quotProjectWalk p)
  | _, _, Quiver.Path.nil => by simp [quotProjectWalk]
  | _, _, Quiver.Path.cons p e => by
    simp only [quotProjectWalk]
    refine G.isQuotWalk_append (isQuotWalk_quotProjectWalk p) ?_
    simp [e.2.1, e.2.2]

theorem quotWalkIndex_quotProjectWalk :
    ∀ {x y : G.toSerreGraph.V} (p : G.toSerreGraph.toQuiver.Path x y),
      G.quotWalkIndex (G.quotProjectWalk p) = G.vertexLatticeCoord y - G.vertexLatticeCoord x
  | _, _, Quiver.Path.nil => by simp [quotProjectWalk]
  | _, _, Quiver.Path.cons p e => by
    simp only [quotProjectWalk]
    rw [quotWalkIndex_append, quotWalkIndex_quotProjectWalk p, quotWalkIndex_cons,
      quotWalkIndex_nil, add_zero, quotEdgeIndex_toQuotE, edgeIndex]
    have hs := e.2.1
    have ht := e.2.2
    rw [hs, ht]
    abel

/-- The fundamental quotient graph $\mathcal{G}_*$ is connected by directed walks. -/
theorem quotConnected (u w : QuotV G) :
    ∃ es : List (QuotE G), G.IsQuotWalk u w es := by
  obtain ⟨p⟩ := G.connected (G.cellRep u) (G.cellRep w)
  refine ⟨G.quotProjectWalk p, ?_⟩
  have h := G.isQuotWalk_quotProjectWalk p
  rwa [G.toQuotV_cellRep, G.toQuotV_cellRep] at h

/-- Because $\mathcal{G}$ is connected and $\Gamma$ has rank $d \ge 1$, there exists a closed
cycle $\mathbf{c}$ in the fundamental graph $\mathcal{G}_*$ with nonzero cycle index
$\tau(\mathbf{c}) \ne 0$. -/
theorem exists_quotCycle_index_ne_zero (hd : 1 ≤ d) :
    ∃ (w : QuotV G) (c : List (QuotE G)),
      G.IsQuotWalk w w c ∧ G.quotWalkIndex c ≠ 0 := by
  obtain ⟨w⟩ := G.nonemptyV
  let s₀ : Fin d := ⟨0, hd⟩
  let e₁ : Fin d → ℤ := Pi.single s₀ 1
  obtain ⟨p⟩ := G.connected w (G.vTrans e₁ w)
  refine ⟨G.toQuotV w, G.quotProjectWalk p, ?_, ?_⟩
  · have h := G.isQuotWalk_quotProjectWalk p
    rwa [G.toQuotV_vTrans] at h
  · rw [G.quotWalkIndex_quotProjectWalk, G.vertexLatticeCoord_vTrans, add_sub_cancel_left]
    intro h0
    have := congrFun h0 s₀
    simp [e₁] at this

end PeriodicGraph

end Papers.arxiv_2101_05571
