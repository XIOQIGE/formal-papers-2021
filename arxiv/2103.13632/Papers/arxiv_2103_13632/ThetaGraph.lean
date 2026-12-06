module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monu Kadyan, Bikash Bhattacharjya,
   "Switching equivalence of Hermitian adjacency matrices of mixed graphs",
   arXiv:2103.13632 (revised 2023-02-16), https://arxiv.org/abs/2103.13632. Public domain
   dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.SurfaceEmbedding.Basic
public import PaperLib.Combinatorics.SurfaceEmbedding.SphereOrientability
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Sum
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases

/-!
# Parameterized Theta Graph and Genus-0 Surface Embedding

Constructs `Θ(n₁₁, n₁₂, n₂₂)` (`n₁₁, n₁₂, n₂₂ ≥ 2`) from Section 4 and Figure 3
(`main.tex:601-656`) of Monu Kadyan and Bikash Bhattacharjya, *Switching equivalence of Hermitian
adjacency matrices of mixed graphs* (`arXiv:2103.13632`), proves `2`-vertex-connectivity
(`isVertexConnected_two_thetaGraph`), and constructs its explicit genus-`0` closed 2-cell surface
embedding (`thetaSurfaceEmbedding`) on `Fin 3` (`0`: outer face, `1`: `C₁`, `2`: `C₂`).

## Source correspondence

- Section 4 Example and Figure 3 (`main.tex:601-656`): `ThetaVert`, `thetaGraph`,
  `thetaLeftEdges`, `thetaMidEdges`, `thetaRightEdges`, `isVertexConnected_two_thetaGraph`,
  `thetaSurfaceEmbedding`, and face-walk dart identifications.
-/

public section

namespace Papers.arxiv_2103_13632

open SimpleGraph TauCeti TauCeti.PolygonalComplex TauCeti.SurfaceModel

/-! ### Vertex Type and Branch Paths -/

/-- The vertex type of `Θ(n₁₁, n₁₂, n₂₂)`, consisting of endpoints `top` and `bot` together with
internal vertices along the left (`n₁₁ - 1`), middle (`n₁₂ - 1`), and right (`n₂₂ - 1`) paths. -/
inductive ThetaVert (n₁₁ n₁₂ n₂₂ : ℕ) : Type
  | top | bot
  | left : Fin (n₁₁ - 1) → ThetaVert n₁₁ n₁₂ n₂₂
  | mid : Fin (n₁₂ - 1) → ThetaVert n₁₁ n₁₂ n₂₂
  | right : Fin (n₂₂ - 1) → ThetaVert n₁₁ n₁₂ n₂₂
  deriving DecidableEq

/-- Equivalence between `ThetaVert n₁₁ n₁₂ n₂₂` and a disjoint sum of `Fin` types. -/
@[expose] def thetaVertEquivSum (n₁₁ n₁₂ n₂₂ : ℕ) :
    ThetaVert n₁₁ n₁₂ n₂₂ ≃ Unit ⊕ Unit ⊕ Fin (n₁₁ - 1) ⊕ Fin (n₁₂ - 1) ⊕ Fin (n₂₂ - 1) where
  toFun
    | .top => .inl () | .bot => .inr (.inl ()) | .left i => .inr (.inr (.inl i))
    | .mid i => .inr (.inr (.inr (.inl i))) | .right i => .inr (.inr (.inr (.inr i)))
  invFun
    | .inl () => .top | .inr (.inl ()) => .bot | .inr (.inr (.inl i)) => .left i
    | .inr (.inr (.inr (.inl i))) => .mid i | .inr (.inr (.inr (.inr i))) => .right i
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with _ | _ | _ | _ | _ <;> rfl

instance instFintypeThetaVert (n₁₁ n₁₂ n₂₂ : ℕ) : Fintype (ThetaVert n₁₁ n₁₂ n₂₂) :=
  Fintype.ofEquiv _ (thetaVertEquivSum n₁₁ n₁₂ n₂₂).symm

/-- Cardinality of `ThetaVert n₁₁ n₁₂ n₂₂` when `n₁₁, n₁₂, n₂₂ ≥ 2`. -/
theorem card_thetaVert {n₁₁ n₁₂ n₂₂ : ℕ} (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂) :
    Fintype.card (ThetaVert n₁₁ n₁₂ n₂₂) = n₁₁ + n₁₂ + n₂₂ - 1 := by
  rw [Fintype.card_congr (thetaVertEquivSum n₁₁ n₁₂ n₂₂)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]; omega

/-- Branch path map sending `0 ↦ top`, `L ↦ bot`, and internal indices `j + 1 ↦ inner j`. -/
@[expose] def branchPt {V : Type*} (top bot : V) {L : ℕ} (inner : Fin (L - 1) → V)
    (i : Fin (L + 1)) : V :=
  if _h0 : i.1 = 0 then top else if _hL : i.1 = L then bot else inner ⟨i.1 - 1, by omega⟩

private lemma branchPt_inj {V : Type*} {top bot : V} (htb : top ≠ bot) {L : ℕ}
    {inn : Fin (L - 1) → V} (hi : Function.Injective inn)
    (ht : ∀ j, inn j ≠ top) (hb : ∀ j, inn j ≠ bot) :
    Function.Injective (branchPt top bot inn) := by
  intro i j hij; dsimp only [branchPt] at hij
  split_ifs at hij with hi0 hj0 hjL hiL hj0' hjL'
  exacts [Fin.ext (hi0.trans hj0.symm), (htb hij).elim, (ht _ hij.symm).elim,
    (htb hij.symm).elim, Fin.ext (hiL.trans hjL'.symm), (hb _ hij.symm).elim,
    (ht _ hij).elim, (hb _ hij).elim,
    Fin.ext (by have hv := congrArg Fin.val (hi hij); dsimp at hv; omega)]

/-- Vertex sequence `0 ↦ top, …, n₁₁ ↦ bot` along the left outer branch of `Θ(n₁₁, n₁₂, n₂₂)`. -/
@[expose] def thetaLeftPt (n₁₁ n₁₂ n₂₂ : ℕ) (i : Fin (n₁₁ + 1)) : ThetaVert n₁₁ n₁₂ n₂₂ :=
  branchPt .top .bot .left i

@[simp, grind =] theorem thetaLeftPt_zero (n₁₁ n₁₂ n₂₂ : ℕ) :
    thetaLeftPt n₁₁ n₁₂ n₂₂ 0 = .top := by simp [thetaLeftPt, branchPt]

@[simp, grind =] theorem thetaLeftPt_last {n₁₁ n₁₂ n₂₂ : ℕ} (hn₁₁ : 1 ≤ n₁₁) :
    thetaLeftPt n₁₁ n₁₂ n₂₂ ⟨n₁₁, Nat.lt_succ_self n₁₁⟩ = .bot := by
  simp [thetaLeftPt, branchPt, show n₁₁ ≠ 0 by omega]

@[simp, grind =] theorem thetaLeftPt_succ_castSucc {n₁₁ n₁₂ n₂₂ : ℕ} (j : Fin (n₁₁ - 1)) :
    thetaLeftPt n₁₁ n₁₂ n₂₂ ⟨j.1 + 1, by omega⟩ = .left j := by
  simp [thetaLeftPt, branchPt, show j.1 + 1 ≠ n₁₁ by omega]

theorem thetaLeftPt_injective {n₁₁ n₁₂ n₂₂ : ℕ} : Function.Injective (thetaLeftPt n₁₁ n₁₂ n₂₂) :=
  branchPt_inj (by rintro ⟨⟩) (fun _ _ h ↦ ThetaVert.left.inj h)
    (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)

/-- Vertex sequence `0 ↦ top, …, n₁₂ ↦ bot` along the shared middle path of `Θ(n₁₁, n₁₂, n₂₂)`. -/
@[expose] def thetaMidPt (n₁₁ n₁₂ n₂₂ : ℕ) (i : Fin (n₁₂ + 1)) : ThetaVert n₁₁ n₁₂ n₂₂ :=
  branchPt .top .bot .mid i

@[simp, grind =] theorem thetaMidPt_zero (n₁₁ n₁₂ n₂₂ : ℕ) :
    thetaMidPt n₁₁ n₁₂ n₂₂ 0 = .top := by simp [thetaMidPt, branchPt]

@[simp, grind =] theorem thetaMidPt_last {n₁₁ n₁₂ n₂₂ : ℕ} (hn₁₂ : 1 ≤ n₁₂) :
    thetaMidPt n₁₁ n₁₂ n₂₂ ⟨n₁₂, Nat.lt_succ_self n₁₂⟩ = .bot := by
  simp [thetaMidPt, branchPt, show n₁₂ ≠ 0 by omega]

@[simp, grind =] theorem thetaMidPt_succ_castSucc {n₁₁ n₁₂ n₂₂ : ℕ} (j : Fin (n₁₂ - 1)) :
    thetaMidPt n₁₁ n₁₂ n₂₂ ⟨j.1 + 1, by omega⟩ = .mid j := by
  simp [thetaMidPt, branchPt, show j.1 + 1 ≠ n₁₂ by omega]

theorem thetaMidPt_injective {n₁₁ n₁₂ n₂₂ : ℕ} : Function.Injective (thetaMidPt n₁₁ n₁₂ n₂₂) :=
  branchPt_inj (by rintro ⟨⟩) (fun _ _ h ↦ ThetaVert.mid.inj h)
    (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)

/-- Vertex sequence `0 ↦ top, …, n₂₂ ↦ bot` along the right outer branch of `Θ(n₁₁, n₁₂, n₂₂)`. -/
@[expose] def thetaRightPt (n₁₁ n₁₂ n₂₂ : ℕ) (i : Fin (n₂₂ + 1)) : ThetaVert n₁₁ n₁₂ n₂₂ :=
  branchPt .top .bot .right i

@[simp, grind =] theorem thetaRightPt_zero (n₁₁ n₁₂ n₂₂ : ℕ) :
    thetaRightPt n₁₁ n₁₂ n₂₂ 0 = .top := by simp [thetaRightPt, branchPt]

@[simp, grind =] theorem thetaRightPt_last {n₁₁ n₁₂ n₂₂ : ℕ} (hn₂₂ : 1 ≤ n₂₂) :
    thetaRightPt n₁₁ n₁₂ n₂₂ ⟨n₂₂, Nat.lt_succ_self n₂₂⟩ = .bot := by
  simp [thetaRightPt, branchPt, show n₂₂ ≠ 0 by omega]

@[simp, grind =] theorem thetaRightPt_succ_castSucc {n₁₁ n₁₂ n₂₂ : ℕ} (j : Fin (n₂₂ - 1)) :
    thetaRightPt n₁₁ n₁₂ n₂₂ ⟨j.1 + 1, by omega⟩ = .right j := by
  simp [thetaRightPt, branchPt, show j.1 + 1 ≠ n₂₂ by omega]

theorem thetaRightPt_injective {n₁₁ n₁₂ n₂₂ : ℕ} :
    Function.Injective (thetaRightPt n₁₁ n₁₂ n₂₂) :=
  branchPt_inj (by rintro ⟨⟩) (fun _ _ h ↦ ThetaVert.right.inj h)
    (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)

/-! ### Theta Graph and Branch Edge Sets -/

/-- Forward adjacency step along one of the three branches of `Θ(n₁₁, n₁₂, n₂₂)`. -/
abbrev ThetaFwd {n₁₁ n₁₂ n₂₂ : ℕ} (u v : ThetaVert n₁₁ n₁₂ n₂₂) : Prop :=
  (∃ i : Fin n₁₁, u = thetaLeftPt n₁₁ n₁₂ n₂₂ i.castSucc ∧ v = thetaLeftPt n₁₁ n₁₂ n₂₂ i.succ) ∨
  (∃ i : Fin n₁₂, u = thetaMidPt n₁₁ n₁₂ n₂₂ i.castSucc ∧ v = thetaMidPt n₁₁ n₁₂ n₂₂ i.succ) ∨
  (∃ i : Fin n₂₂, u = thetaRightPt n₁₁ n₁₂ n₂₂ i.castSucc ∧ v = thetaRightPt n₁₁ n₁₂ n₂₂ i.succ)

private lemma thetaFwd_ne {n₁₁ n₁₂ n₂₂ : ℕ} {u v : ThetaVert n₁₁ n₁₂ n₂₂}
    (h : ThetaFwd u v) : u ≠ v := by
  rintro rfl; have cne : ∀ {L} (i : Fin L), i.castSucc ≠ i.succ := fun i hi ↦ by
    have hv := congrArg Fin.val hi; simp at hv
  rcases h with ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩
  exacts [cne i (thetaLeftPt_injective (h1.symm.trans h2)),
    cne i (thetaMidPt_injective (h1.symm.trans h2)),
    cne i (thetaRightPt_injective (h1.symm.trans h2))]

/-- The parameterized Theta simple graph `Θ(n₁₁, n₁₂, n₂₂)`. -/
def thetaGraph (n₁₁ n₁₂ n₂₂ : ℕ) : SimpleGraph (ThetaVert n₁₁ n₁₂ n₂₂) where
  Adj u v := ThetaFwd u v ∨ ThetaFwd v u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.elim (fun h' ↦ thetaFwd_ne h' rfl) (fun h' ↦ thetaFwd_ne h' rfl)⟩

instance instDecidableRelThetaGraphAdj (n₁₁ n₁₂ n₂₂ : ℕ) :
    DecidableRel (thetaGraph n₁₁ n₁₂ n₂₂).Adj := fun u v ↦
  inferInstanceAs (Decidable (ThetaFwd u v ∨ ThetaFwd v u))

/-- Characterization of adjacency in `thetaGraph n₁₁ n₁₂ n₂₂`. -/
theorem thetaGraph_adj_def {n₁₁ n₁₂ n₂₂ : ℕ} {u v : ThetaVert n₁₁ n₁₂ n₂₂} :
    (thetaGraph n₁₁ n₁₂ n₂₂).Adj u v ↔
      ((∃ i : Fin n₁₁, u = thetaLeftPt n₁₁ n₁₂ n₂₂ i.castSucc ∧
          v = thetaLeftPt n₁₁ n₁₂ n₂₂ i.succ) ∨
       (∃ i : Fin n₁₂, u = thetaMidPt n₁₁ n₁₂ n₂₂ i.castSucc ∧
          v = thetaMidPt n₁₁ n₁₂ n₂₂ i.succ) ∨
       (∃ i : Fin n₂₂, u = thetaRightPt n₁₁ n₁₂ n₂₂ i.castSucc ∧
          v = thetaRightPt n₁₁ n₁₂ n₂₂ i.succ)) ∨
      ((∃ i : Fin n₁₁, v = thetaLeftPt n₁₁ n₁₂ n₂₂ i.castSucc ∧
          u = thetaLeftPt n₁₁ n₁₂ n₂₂ i.succ) ∨
       (∃ i : Fin n₁₂, v = thetaMidPt n₁₁ n₁₂ n₂₂ i.castSucc ∧
          u = thetaMidPt n₁₁ n₁₂ n₂₂ i.succ) ∨
       (∃ i : Fin n₂₂, v = thetaRightPt n₁₁ n₁₂ n₂₂ i.castSucc ∧
          u = thetaRightPt n₁₁ n₁₂ n₂₂ i.succ)) := Iff.rfl

/-- Consecutive vertices along the left branch of `thetaGraph` are adjacent. -/
theorem thetaGraph_adj_left {n₁₁ n₁₂ n₂₂ : ℕ} (i : Fin n₁₁) :
    (thetaGraph n₁₁ n₁₂ n₂₂).Adj
      (thetaLeftPt n₁₁ n₁₂ n₂₂ i.castSucc) (thetaLeftPt n₁₁ n₁₂ n₂₂ i.succ) :=
  thetaGraph_adj_def.mpr (.inl (.inl ⟨i, rfl, rfl⟩))

/-- Consecutive vertices along the middle branch of `thetaGraph` are adjacent. -/
theorem thetaGraph_adj_mid {n₁₁ n₁₂ n₂₂ : ℕ} (i : Fin n₁₂) :
    (thetaGraph n₁₁ n₁₂ n₂₂).Adj
      (thetaMidPt n₁₁ n₁₂ n₂₂ i.castSucc) (thetaMidPt n₁₁ n₁₂ n₂₂ i.succ) :=
  thetaGraph_adj_def.mpr (.inl (.inr (.inl ⟨i, rfl, rfl⟩)))

/-- Consecutive vertices along the right branch of `thetaGraph` are adjacent. -/
theorem thetaGraph_adj_right {n₁₁ n₁₂ n₂₂ : ℕ} (i : Fin n₂₂) :
    (thetaGraph n₁₁ n₁₂ n₂₂).Adj
      (thetaRightPt n₁₁ n₁₂ n₂₂ i.castSucc) (thetaRightPt n₁₁ n₁₂ n₂₂ i.succ) :=
  thetaGraph_adj_def.mpr (.inl (.inr (.inr ⟨i, rfl, rfl⟩)))

/-- The finite set `E₁₁` of edges on the left outer branch of `Θ(n₁₁, n₁₂, n₂₂)`. -/
@[expose] def thetaLeftEdges (n₁₁ n₁₂ n₂₂ : ℕ) : Finset (Sym2 (ThetaVert n₁₁ n₁₂ n₂₂)) :=
  Finset.univ.image fun i : Fin n₁₁ ↦
    s(thetaLeftPt n₁₁ n₁₂ n₂₂ i.castSucc, thetaLeftPt n₁₁ n₁₂ n₂₂ i.succ)

/-- The finite set `E₁₂` of edges on the shared middle branch of `Θ(n₁₁, n₁₂, n₂₂)`. -/
@[expose] def thetaMidEdges (n₁₁ n₁₂ n₂₂ : ℕ) : Finset (Sym2 (ThetaVert n₁₁ n₁₂ n₂₂)) :=
  Finset.univ.image fun i : Fin n₁₂ ↦
    s(thetaMidPt n₁₁ n₁₂ n₂₂ i.castSucc, thetaMidPt n₁₁ n₁₂ n₂₂ i.succ)

/-- The finite set `E₂₂` of edges on the right outer branch of `Θ(n₁₁, n₁₂, n₂₂)`. -/
@[expose] def thetaRightEdges (n₁₁ n₁₂ n₂₂ : ℕ) : Finset (Sym2 (ThetaVert n₁₁ n₁₂ n₂₂)) :=
  Finset.univ.image fun i : Fin n₂₂ ↦
    s(thetaRightPt n₁₁ n₁₂ n₂₂ i.castSucc, thetaRightPt n₁₁ n₁₂ n₂₂ i.succ)

theorem thetaLeftEdges_def (n₁₁ n₁₂ n₂₂ : ℕ) :
    thetaLeftEdges n₁₁ n₁₂ n₂₂ = Finset.univ.image fun i : Fin n₁₁ ↦
      s(thetaLeftPt n₁₁ n₁₂ n₂₂ i.castSucc, thetaLeftPt n₁₁ n₁₂ n₂₂ i.succ) := rfl

theorem thetaMidEdges_def (n₁₁ n₁₂ n₂₂ : ℕ) :
    thetaMidEdges n₁₁ n₁₂ n₂₂ = Finset.univ.image fun i : Fin n₁₂ ↦
      s(thetaMidPt n₁₁ n₁₂ n₂₂ i.castSucc, thetaMidPt n₁₁ n₁₂ n₂₂ i.succ) := rfl

theorem thetaRightEdges_def (n₁₁ n₁₂ n₂₂ : ℕ) :
    thetaRightEdges n₁₁ n₁₂ n₂₂ = Finset.univ.image fun i : Fin n₂₂ ↦
      s(thetaRightPt n₁₁ n₁₂ n₂₂ i.castSucc, thetaRightPt n₁₁ n₁₂ n₂₂ i.succ) := rfl

private lemma card_branchEdges {V : Type*} [DecidableEq V] {L : ℕ} {f : Fin (L + 1) → V}
    (hf : Function.Injective f) :
    (Finset.univ.image fun i : Fin L ↦ s(f i.castSucc, f i.succ)).card = L := by
  refine (Finset.card_image_of_injective _ fun i j hij ↦ ?_).trans (Finset.card_fin L)
  rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact Fin.castSucc_inj.mp (hf h1)
  · have hv1 := congrArg Fin.val (hf h1); have hv2 := congrArg Fin.val (hf h2)
    simp at hv1 hv2; omega

@[simp, grind =] theorem card_thetaLeftEdges (n₁₁ n₁₂ n₂₂ : ℕ) :
    (thetaLeftEdges n₁₁ n₁₂ n₂₂).card = n₁₁ := card_branchEdges thetaLeftPt_injective

@[simp, grind =] theorem card_thetaMidEdges (n₁₁ n₁₂ n₂₂ : ℕ) :
    (thetaMidEdges n₁₁ n₁₂ n₂₂).card = n₁₂ := card_branchEdges thetaMidPt_injective

@[simp, grind =] theorem card_thetaRightEdges (n₁₁ n₁₂ n₂₂ : ℕ) :
    (thetaRightEdges n₁₁ n₁₂ n₂₂).card = n₂₂ := card_branchEdges thetaRightPt_injective

private lemma disjoint_branchEdges {V : Type*} [DecidableEq V] {top bot : V} {L₁ L₂ : ℕ}
    (hL₁ : 2 ≤ L₁) {in₁ : Fin (L₁ - 1) → V} {in₂ : Fin (L₂ - 1) → V}
    (ht : ∀ k, in₁ k ≠ top) (hb : ∀ k, in₁ k ≠ bot) (hdisj : ∀ j k, in₂ j ≠ in₁ k) :
    Disjoint (Finset.univ.image fun i : Fin L₁ ↦
        s(branchPt top bot in₁ i.castSucc, branchPt top bot in₁ i.succ))
      (Finset.univ.image fun i : Fin L₂ ↦
        s(branchPt top bot in₂ i.castSucc, branchPt top bot in₂ i.succ)) := by
  rw [Finset.disjoint_left]; rintro e h1 h2
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h2
  have ⟨k, hk⟩ : ∃ k : Fin (L₁ - 1), in₁ k ∈
      s(branchPt top bot in₁ i.castSucc, branchPt top bot in₁ i.succ) := by
    by_cases hi0 : i.1 = 0
    · exact ⟨⟨0, by omega⟩,
        Sym2.mem_iff.mpr (.inr (by simp [branchPt, hi0, show (1 : ℕ) ≠ L₁ by omega]))⟩
    · exact ⟨⟨i.1 - 1, by omega⟩,
        Sym2.mem_iff.mpr (.inl (by simp [branchPt, hi0, show i.1 ≠ L₁ by omega]))⟩
  rw [← hj] at hk; rcases Sym2.mem_iff.mp hk with h | h <;>
    (dsimp only [branchPt] at h; split_ifs at h; exacts [ht k h, hb k h, hdisj _ k h.symm])

theorem disjoint_thetaLeftEdges_thetaMidEdges {n₁₁ n₁₂ n₂₂ : ℕ} (hn₁₁ : 2 ≤ n₁₁) :
    Disjoint (thetaLeftEdges n₁₁ n₁₂ n₂₂) (thetaMidEdges n₁₁ n₁₂ n₂₂) :=
  disjoint_branchEdges hn₁₁ (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ _ h ↦ by cases h)

theorem disjoint_thetaLeftEdges_thetaRightEdges {n₁₁ n₁₂ n₂₂ : ℕ} (hn₁₁ : 2 ≤ n₁₁) :
    Disjoint (thetaLeftEdges n₁₁ n₁₂ n₂₂) (thetaRightEdges n₁₁ n₁₂ n₂₂) :=
  disjoint_branchEdges hn₁₁ (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ _ h ↦ by cases h)

theorem disjoint_thetaMidEdges_thetaRightEdges {n₁₁ n₁₂ n₂₂ : ℕ} (hn₁₂ : 2 ≤ n₁₂) :
    Disjoint (thetaMidEdges n₁₁ n₁₂ n₂₂) (thetaRightEdges n₁₁ n₁₂ n₂₂) :=
  disjoint_branchEdges hn₁₂ (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ _ h ↦ by cases h)

/-- The edge finset of `thetaGraph n₁₁ n₁₂ n₂₂` partitions into `thetaLeftEdges`, `thetaMidEdges`,
and `thetaRightEdges`. -/
theorem edgeFinset_thetaGraph (n₁₁ n₁₂ n₂₂ : ℕ) :
    (thetaGraph n₁₁ n₁₂ n₂₂).edgeFinset =
      thetaLeftEdges n₁₁ n₁₂ n₂₂ ∪ thetaMidEdges n₁₁ n₁₂ n₂₂ ∪ thetaRightEdges n₁₁ n₁₂ n₂₂ := by
  ext e; induction e using Sym2.ind with | _ u v =>
  simp only [mem_edgeFinset, mem_edgeSet, thetaGraph_adj_def, Finset.mem_union,
    thetaLeftEdges_def, thetaMidEdges_def, thetaRightEdges_def, Finset.mem_image,
    Finset.mem_univ, true_and, Sym2.eq_iff]
  constructor
  · rintro (h | h) <;> rcases h with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
    exacts [.inl (.inl ⟨i, .inl ⟨rfl, rfl⟩⟩), .inl (.inr ⟨i, .inl ⟨rfl, rfl⟩⟩),
      .inr ⟨i, .inl ⟨rfl, rfl⟩⟩, .inl (.inl ⟨i, .inr ⟨rfl, rfl⟩⟩),
      .inl (.inr ⟨i, .inr ⟨rfl, rfl⟩⟩), .inr ⟨i, .inr ⟨rfl, rfl⟩⟩]
  · rintro ((⟨i, h⟩ | ⟨i, h⟩) | ⟨i, h⟩) <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [.inl (.inl ⟨i, rfl, rfl⟩), .inr (.inl ⟨i, rfl, rfl⟩),
      .inl (.inr (.inl ⟨i, rfl, rfl⟩)), .inr (.inr (.inl ⟨i, rfl, rfl⟩)),
      .inl (.inr (.inr ⟨i, rfl, rfl⟩)), .inr (.inr (.inr ⟨i, rfl, rfl⟩))]

@[simp, grind =] theorem card_edgeFinset_thetaGraph {n₁₁ n₁₂ n₂₂ : ℕ}
    (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) :
    (thetaGraph n₁₁ n₁₂ n₂₂).edgeFinset.card = n₁₁ + n₁₂ + n₂₂ := by
  rw [edgeFinset_thetaGraph,
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨disjoint_thetaLeftEdges_thetaRightEdges hn₁₁, disjoint_thetaMidEdges_thetaRightEdges hn₁₂⟩),
    Finset.card_union_of_disjoint (disjoint_thetaLeftEdges_thetaMidEdges hn₁₁),
    card_thetaLeftEdges, card_thetaMidEdges, card_thetaRightEdges]

/-! ### 2-Vertex-Connectivity of the Theta Graph -/

private lemma branch_seg_reach {n₁₁ n₁₂ n₂₂ L : ℕ} {pt : Fin (L + 1) → ThetaVert n₁₁ n₁₂ n₂₂}
    (hadj : ∀ j : Fin L, (thetaGraph n₁₁ n₁₂ n₂₂).Adj (pt j.castSucc) (pt j.succ))
    {s : Set (ThetaVert n₁₁ n₁₂ n₂₂)} {a d : ℕ} (had : a + d ≤ L)
    (hfree : ∀ (j : ℕ) (_ : a ≤ j) (_ : j ≤ a + d), pt ⟨j, by omega⟩ ∉ s)
    {u v : ThetaVert n₁₁ n₁₂ n₂₂} (hu : pt ⟨a, by omega⟩ = u) (hv : pt ⟨a + d, by omega⟩ = v)
    (hus : u ∉ s) (hvs : v ∉ s) :
    ((thetaGraph n₁₁ n₁₂ n₂₂).induce sᶜ).Reachable ⟨u, hus⟩ ⟨v, hvs⟩ := by
  subst hu hv; induction d with
  | zero => exact .refl _
  | succ m ih =>
    have hm := hadj ⟨a + m, by omega⟩
    have heq : (⟨a + m, by omega⟩ : Fin L).succ = ⟨a + (m + 1), by omega⟩ := Fin.ext rfl
    exact (ih (by omega) (fun j h1 h2 ↦ hfree j h1 (by omega))
      hus (hfree (a + m) (by omega) (by omega))).trans (Adj.reachable (heq ▸ hm))

private lemma branch_inner_reach {n₁₁ n₁₂ n₂₂ L : ℕ} (pt : Fin (L + 1) → ThetaVert n₁₁ n₁₂ n₂₂)
    (h0 : pt 0 = .top) (hlast : pt ⟨L, Nat.lt_succ_self L⟩ = .bot)
    (hadj : ∀ j : Fin L, (thetaGraph n₁₁ n₁₂ n₂₂).Adj (pt j.castSucc) (pt j.succ))
    (hinj : Function.Injective pt) {s : Set (ThetaVert n₁₁ n₁₂ n₂₂)} (hs : s.Subsingleton)
    {base : ThetaVert n₁₁ n₁₂ n₂₂} (hbase : base ∉ s)
    (hT : (ht : ThetaVert.top ∉ s) →
      ((thetaGraph n₁₁ n₁₂ n₂₂).induce sᶜ).Reachable ⟨.top, ht⟩ ⟨base, hbase⟩)
    (hB : (hb : ThetaVert.bot ∉ s) →
      ((thetaGraph n₁₁ n₁₂ n₂₂).induce sᶜ).Reachable ⟨.bot, hb⟩ ⟨base, hbase⟩)
    {k : Fin (L - 1)} {x : ThetaVert n₁₁ n₁₂ n₂₂} (hx_eq : pt ⟨k.1 + 1, by omega⟩ = x)
    (hx : x ∉ s) : ((thetaGraph n₁₁ n₁₂ n₂₂).induce sᶜ).Reachable ⟨x, hx⟩ ⟨base, hbase⟩ := by
  by_cases hpre : ∀ (j : ℕ) (_ : j ≤ k.1 + 1), pt ⟨j, by omega⟩ ∉ s
  · have htop : ThetaVert.top ∉ s := fun hm ↦ hpre 0 (Nat.zero_le _) (by simpa [h0] using hm)
    exact (branch_seg_reach hadj (a := 0) (d := k.1 + 1) (by omega) (fun j _ _ ↦ hpre j (by omega))
      h0 (by simpa using hx_eq) htop hx).symm.trans (hT htop)
  · push Not at hpre; obtain ⟨j₀, hj₀_le, hj₀_mem⟩ := hpre
    have hsuf : ∀ (j : ℕ) (_ : k.1 + 1 ≤ j) (_ : j ≤ k.1 + 1 + (L - (k.1 + 1))),
        pt ⟨j, by omega⟩ ∉ s := fun j h1 h2 hm ↦ by
      have hfin := congrArg Fin.val (hinj (hs hj₀_mem hm))
      have hne : j₀ ≠ k.1 + 1 := fun he ↦ hx (hx_eq ▸ by
        rwa [← show (⟨j₀, by omega⟩ : Fin (L + 1)) = ⟨k.1 + 1, by omega⟩ from Fin.ext he])
      dsimp at hfin; omega
    have hbot : ThetaVert.bot ∉ s := fun hm ↦
      hsuf L (by omega) (by omega) (by simpa [hlast] using hm)
    exact (branch_seg_reach hadj (a := k.1 + 1) (d := L - (k.1 + 1)) (by omega) hsuf
      hx_eq ((congrArg pt (Fin.ext (by dsimp; omega))).trans hlast) hx hbot).trans (hB hbot)

/-- The parameterized Theta graph `Θ(n₁₁, n₁₂, n₂₂)` (`n₁₁, n₁₂, n₂₂ ≥ 2`) is
`2`-vertex-connected. -/
theorem isVertexConnected_two_thetaGraph {n₁₁ n₁₂ n₂₂ : ℕ}
    (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂) :
    (thetaGraph n₁₁ n₁₂ n₂₂).IsVertexConnected 2 := by
  rw [isVertexConnected_iff]; refine ⟨?_, fun s hs ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
  · rw [ENat.card_eq_coe_fintype_card, card_thetaVert hn₁₁ hn₁₂ hn₂₂]
    exact_mod_cast (by omega : 3 ≤ n₁₁ + n₁₂ + n₂₂ - 1)
  have hs_sub : s.Subsingleton :=
    Set.encard_le_one_iff_subsingleton.mp (ENat.lt_natCast_add_one_iff.mp hs)
  have ⟨h11, h12, h22⟩ : 1 ≤ n₁₁ ∧ 1 ≤ n₁₂ ∧ 1 ≤ n₂₂ := ⟨by omega, by omega, by omega⟩
  let G := thetaGraph n₁₁ n₁₂ n₂₂
  have reach_tb (base : ThetaVert n₁₁ n₁₂ n₂₂) (hb : base ∉ s)
      (hT : (ht : ThetaVert.top ∉ s) → (G.induce sᶜ).Reachable ⟨.top, ht⟩ ⟨base, hb⟩)
      (hB : (hbt : ThetaVert.bot ∉ s) → (G.induce sᶜ).Reachable ⟨.bot, hbt⟩ ⟨base, hb⟩)
      (x : ThetaVert n₁₁ n₁₂ n₂₂) (hx : x ∉ s) :
      (G.induce sᶜ).Reachable ⟨x, hx⟩ ⟨base, hb⟩ := by
    cases x with
    | top => exact hT hx
    | bot => exact hB hx
    | left k =>
      exact branch_inner_reach _ (thetaLeftPt_zero ..) (thetaLeftPt_last h11)
        thetaGraph_adj_left thetaLeftPt_injective hs_sub hb hT hB
        (thetaLeftPt_succ_castSucc k) hx
    | mid k =>
      exact branch_inner_reach _ (thetaMidPt_zero ..) (thetaMidPt_last h12)
        thetaGraph_adj_mid thetaMidPt_injective hs_sub hb hT hB
        (thetaMidPt_succ_castSucc k) hx
    | right k =>
      exact branch_inner_reach _ (thetaRightPt_zero ..) (thetaRightPt_last h22)
        thetaGraph_adj_right thetaRightPt_injective hs_sub hb hT hB
        (thetaRightPt_succ_castSucc k) hx
  by_cases htop : ThetaVert.top ∈ s
  · have hbot : ThetaVert.bot ∉ s := fun h ↦ by cases hs_sub htop h
    have h := reach_tb .bot hbot (fun ht ↦ (ht htop).elim) (fun _ ↦ .refl _)
    exact (h u hu).trans (h v hv).symm
  · by_cases hbot : ThetaVert.bot ∈ s
    · have h := reach_tb .top htop (fun _ ↦ .refl _) (fun hb ↦ (hb hbot).elim)
      exact (h u hu).trans (h v hv).symm
    · have htb : (G.induce sᶜ).Reachable ⟨.top, htop⟩ ⟨.bot, hbot⟩ := by
        by_cases hL : ∀ j : Fin (n₁₁ + 1), thetaLeftPt n₁₁ n₁₂ n₂₂ j ∉ s
        · exact branch_seg_reach thetaGraph_adj_left (a := 0) (d := n₁₁) (by omega)
            (fun j _ _ ↦ hL ⟨j, by omega⟩) (thetaLeftPt_zero ..)
            (by simpa using thetaLeftPt_last h11) htop hbot
        · push Not at hL; obtain ⟨j₀, hj₀⟩ := hL
          refine branch_seg_reach thetaGraph_adj_mid (a := 0) (d := n₁₂) (by omega)
            (fun j _ _ hm ↦ ?_) (thetaMidPt_zero ..)
            (by simpa using thetaMidPt_last h12) htop hbot
          have heq := hs_sub hj₀ hm
          dsimp only [thetaLeftPt, thetaMidPt, branchPt] at hj₀ heq
          split_ifs at hj₀ heq <;> first | exact htop hj₀ | exact hbot hj₀
      have h := reach_tb .top htop (fun _ ↦ .refl _) (fun _ ↦ htb.symm)
      exact (h u hu).trans (h v hv).symm

/-! ### Explicit Genus-0 Closed 2-Cell Surface Embedding -/

/-- Forward dart map along a branch vertex sequence `pt`. -/
@[expose] def mkFwd {V : Type*} {G : SimpleGraph V} {L : ℕ} (pt : Fin (L + 1) → V)
    (hadj : ∀ i : Fin L, G.Adj (pt i.castSucc) (pt i.succ)) (i : Fin L) : G.Dart :=
  ⟨(pt i.castSucc, pt i.succ), hadj i⟩

/-- Side lengths of the 3 faces of `thetaSurfaceEmbedding`. -/
@[expose] def thetaSides (n₁₁ n₁₂ n₂₂ : ℕ) : Fin 3 → ℕ
  | 0 => n₁₁ + n₂₂ | 1 => n₁₂ + n₁₁ | 2 => n₂₂ + n₁₂

/-- Cyclic boundary dart list formed by concatenating `fwd` followed by reversed `bwd`. -/
@[expose] def cycleDart {V : Type*} {G : SimpleGraph V} {A B : ℕ}
    (fwd : Fin A → G.Dart) (bwd : Fin B → G.Dart) (k : Fin (A + B)) : G.Dart :=
  if h : k.1 < A then fwd ⟨k.1, h⟩ else bwd ⟨B - 1 - (k.1 - A), by omega⟩

private lemma cycleDart_lt {V : Type*} {G : SimpleGraph V} {A B : ℕ}
    (fwd : Fin A → G.Dart) (bwd : Fin B → G.Dart) {k : Fin (A + B)} (hk : k.1 < A) :
    cycleDart fwd bwd k = fwd ⟨k.1, hk⟩ := by dsimp [cycleDart]; split_ifs; rfl

private lemma cycleDart_ge {V : Type*} {G : SimpleGraph V} {A B : ℕ}
    (fwd : Fin A → G.Dart) (bwd : Fin B → G.Dart) {k : Fin (A + B)} (hk : ¬ k.1 < A) :
    cycleDart fwd bwd k = bwd ⟨B - 1 - (k.1 - A), by omega⟩ := by dsimp [cycleDart]; split_ifs; rfl

private lemma finRotate_val_lt {n : ℕ} (k : Fin n) (hk : k.1 + 1 < n) :
    (finRotate n k).1 = k.1 + 1 := by
  have _ : NeZero n := ⟨by omega⟩; have h1 : 1 < n := by omega
  rw [finRotate_apply, Fin.val_add, show ((1 : Fin n) : ℕ) = 1 from Nat.mod_eq_of_lt h1,
    Nat.mod_eq_of_lt hk]

private lemma finRotate_symm_zero (n : ℕ) [NeZero n] :
    (finRotate n).symm 0 = ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ := by
  apply (finRotate n).injective; rw [Equiv.apply_symm_apply]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (NeZero.pos n)) with h1 | hgt
  · ext; rw [finRotate_apply, Fin.val_add]; simp [← h1]
  · ext; rw [finRotate_apply, Fin.val_add, show ((1 : Fin n) : ℕ) = 1 from Nat.mod_eq_of_lt hgt,
      show n - 1 + 1 = n by omega, Nat.mod_self, Fin.val_zero]

private lemma finRotate_symm_pos {n k : ℕ} (hk0 : 0 < k) (hk : k < n) :
    (finRotate n).symm ⟨k, hk⟩ = ⟨k - 1, by omega⟩ := by
  have _ : NeZero n := ⟨by omega⟩; apply (finRotate n).injective; rw [Equiv.apply_symm_apply]
  exact Fin.ext (by rw [finRotate_val_lt _ (by dsimp; omega)]; dsimp; omega)

private lemma cycleDart_fst_eq {V : Type*} {G : SimpleGraph V} {A B : ℕ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (top bot : V) (ptA : Fin (A + 1) → V) (ptB : Fin (B + 1) → V)
    (hadjA : ∀ i : Fin A, G.Adj (ptA i.castSucc) (ptA i.succ))
    (hadjB : ∀ i : Fin B, G.Adj (ptB i.castSucc) (ptB i.succ))
    (hA0 : ptA 0 = top) (hAL : ptA ⟨A, Nat.lt_succ_self A⟩ = bot)
    (hB0 : ptB 0 = top) (hBL : ptB ⟨B, Nat.lt_succ_self B⟩ = bot) (k : Fin (A + B)) :
    (cycleDart (mkFwd ptA hadjA) (fun i ↦ (mkFwd ptB hadjB i).symm) k).snd =
      (cycleDart (mkFwd ptA hadjA) (fun i ↦ (mkFwd ptB hadjB i).symm)
        (finRotate (A + B) k)).fst := by
  have _ : NeZero (A + B) := ⟨by omega⟩; have h1lt : 1 < A + B := by omega
  by_cases hk : k.1 < A
  · have hrot := finRotate_val_lt k (by omega); rw [cycleDart_lt _ _ hk]
    rcases Nat.lt_or_eq_of_le hk with hlt | _
    · rw [cycleDart_lt _ _ (by rw [hrot]; exact hlt)]
      exact congrArg ptA (Fin.ext (by dsimp; rw [hrot]))
    · rw [cycleDart_ge _ _ (by rw [hrot]; omega)]; dsimp [mkFwd]
      exact (congrArg ptA (Fin.ext (by dsimp; omega))).trans (hAL.trans
        ((congrArg ptB (Fin.ext (by dsimp; rw [hrot]; omega))).trans hBL).symm)
  · rw [cycleDart_ge _ _ hk]
    by_cases hlast : k.1 + 1 = A + B
    · have hr0 : (finRotate (A + B) k).1 = 0 := by
        rw [finRotate_apply, Fin.val_add, show ((1 : Fin (A + B)) : ℕ) = 1 from
          Nat.mod_eq_of_lt h1lt, hlast, Nat.mod_self]
      rw [cycleDart_lt _ _ (by rw [hr0]; omega)]; dsimp [mkFwd]
      exact (congrArg ptB (Fin.ext (by dsimp; omega))).trans (hB0.trans
        ((congrArg ptA (Fin.ext (by dsimp; omega))).trans hA0).symm)
    · have hrot := finRotate_val_lt k (by omega); rw [cycleDart_ge _ _ (by rw [hrot]; omega)]
      exact congrArg ptB (Fin.ext (by dsimp; rw [hrot]; omega))

/-- Side-attaching map for the 3 faces of `thetaSurfaceEmbedding`. -/
@[expose] def thetaSideFn {n₁₁ n₁₂ n₂₂ : ℕ} :
    (f : Fin 3) → Fin (thetaSides n₁₁ n₁₂ n₂₂ f) → (thetaGraph n₁₁ n₁₂ n₂₂).Dart
  | 0, k =>
    cycleDart (mkFwd _ thetaGraph_adj_left) (fun i ↦ (mkFwd _ thetaGraph_adj_right i).symm) k
  | 1, k =>
    cycleDart (mkFwd _ thetaGraph_adj_mid) (fun i ↦ (mkFwd _ thetaGraph_adj_left i).symm) k
  | 2, k =>
    cycleDart (mkFwd _ thetaGraph_adj_right) (fun i ↦ (mkFwd _ thetaGraph_adj_mid i).symm) k

private abbrev dFwdL (n₁₁ n₁₂ n₂₂ : ℕ) := mkFwd (thetaLeftPt n₁₁ n₁₂ n₂₂) thetaGraph_adj_left
private abbrev dFwdM (n₁₁ n₁₂ n₂₂ : ℕ) := mkFwd (thetaMidPt n₁₁ n₁₂ n₂₂) thetaGraph_adj_mid
private abbrev dFwdR (n₁₁ n₁₂ n₂₂ : ℕ) := mkFwd (thetaRightPt n₁₁ n₁₂ n₂₂) thetaGraph_adj_right

private lemma thetaSideFn_lt {n₁₁ n₁₂ n₂₂ : ℕ} :
    (∀ {k : Fin (thetaSides n₁₁ n₁₂ n₂₂ 0)} (hk : k.1 < n₁₁),
      thetaSideFn 0 k = dFwdL n₁₁ n₁₂ n₂₂ ⟨k.1, hk⟩) ∧
    (∀ {k : Fin (thetaSides n₁₁ n₁₂ n₂₂ 1)} (hk : k.1 < n₁₂),
      thetaSideFn 1 k = dFwdM n₁₁ n₁₂ n₂₂ ⟨k.1, hk⟩) ∧
    (∀ {k : Fin (thetaSides n₁₁ n₁₂ n₂₂ 2)} (hk : k.1 < n₂₂),
      thetaSideFn 2 k = dFwdR n₁₁ n₁₂ n₂₂ ⟨k.1, hk⟩) :=
  ⟨fun {_} hk ↦ cycleDart_lt (dFwdL n₁₁ n₁₂ n₂₂) (fun i ↦ (dFwdR n₁₁ n₁₂ n₂₂ i).symm) hk,
   fun {_} hk ↦ cycleDart_lt (dFwdM n₁₁ n₁₂ n₂₂) (fun i ↦ (dFwdL n₁₁ n₁₂ n₂₂ i).symm) hk,
   fun {_} hk ↦ cycleDart_lt (dFwdR n₁₁ n₁₂ n₂₂) (fun i ↦ (dFwdM n₁₁ n₁₂ n₂₂ i).symm) hk⟩

private lemma thetaSideFn_ge {n₁₁ n₁₂ n₂₂ : ℕ} :
    (∀ {k : Fin (thetaSides n₁₁ n₁₂ n₂₂ 0)} (_ : ¬ k.1 < n₁₁), thetaSideFn 0 k =
      (dFwdR n₁₁ n₁₂ n₂₂ ⟨n₂₂ - 1 - (k.1 - n₁₁), by dsimp [thetaSides] at *; omega⟩).symm) ∧
    (∀ {k : Fin (thetaSides n₁₁ n₁₂ n₂₂ 1)} (_ : ¬ k.1 < n₁₂), thetaSideFn 1 k =
      (dFwdL n₁₁ n₁₂ n₂₂ ⟨n₁₁ - 1 - (k.1 - n₁₂), by dsimp [thetaSides] at *; omega⟩).symm) ∧
    (∀ {k : Fin (thetaSides n₁₁ n₁₂ n₂₂ 2)} (_ : ¬ k.1 < n₂₂), thetaSideFn 2 k =
      (dFwdM n₁₁ n₁₂ n₂₂ ⟨n₁₂ - 1 - (k.1 - n₂₂), by dsimp [thetaSides] at *; omega⟩).symm) :=
  ⟨fun {_} hk ↦ cycleDart_ge (dFwdL n₁₁ n₁₂ n₂₂) (fun i ↦ (dFwdR n₁₁ n₁₂ n₂₂ i).symm) hk,
   fun {_} hk ↦ cycleDart_ge (dFwdM n₁₁ n₁₂ n₂₂) (fun i ↦ (dFwdL n₁₁ n₁₂ n₂₂ i).symm) hk,
   fun {_} hk ↦ cycleDart_ge (dFwdR n₁₁ n₁₂ n₂₂) (fun i ↦ (dFwdM n₁₁ n₁₂ n₂₂ i).symm) hk⟩

private lemma thetaSideFn_tgt {n₁₁ n₁₂ n₂₂ : ℕ} (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂)
    (f : Fin 3) (k : Fin (thetaSides n₁₁ n₁₂ n₂₂ f)) :
    (thetaSideFn f k).snd = (thetaSideFn f (finRotate (thetaSides n₁₁ n₁₂ n₂₂ f) k)).fst := by
  fin_cases f
  exacts [cycleDart_fst_eq (by omega) (by omega) .top .bot _ _ _ _ (thetaLeftPt_zero ..)
      (thetaLeftPt_last (by omega)) (thetaRightPt_zero ..) (thetaRightPt_last (by omega)) k,
    cycleDart_fst_eq (by omega) (by omega) .top .bot _ _ _ _ (thetaMidPt_zero ..)
      (thetaMidPt_last (by omega)) (thetaLeftPt_zero ..) (thetaLeftPt_last (by omega)) k,
    cycleDart_fst_eq (by omega) (by omega) .top .bot _ _ _ _ (thetaRightPt_zero ..)
      (thetaRightPt_last (by omega)) (thetaMidPt_zero ..) (thetaMidPt_last (by omega)) k]

private abbrev thetaComplex {n₁₁ n₁₂ n₂₂ : ℕ}
    (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂) : PolygonalComplex.{0, 0, 0} where
  graph := (thetaGraph n₁₁ n₁₂ n₂₂).toSerreGraph; Face := Fin 3
  sides := thetaSides n₁₁ n₁₂ n₂₂
  sides_pos f := by fin_cases f <;> dsimp [thetaSides] <;> omega
  side := thetaSideFn; tgt_side := thetaSideFn_tgt hn₁₁ hn₁₂ hn₂₂

private lemma thetaComplex_bijective_outgoing {n₁₁ n₁₂ n₂₂ : ℕ}
    (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂) :
    Function.Bijective (thetaComplex hn₁₁ hn₁₂ hn₂₂).outgoing := by
  let C := thetaComplex hn₁₁ hn₁₂ hn₂₂
  have _ : Finite C.Face := inferInstanceAs (Finite (Fin 3))
  have _ : Finite C.Corner := inferInstance
  have hcard : Nat.card C.Corner = Nat.card (thetaGraph n₁₁ n₁₂ n₂₂).Dart := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_sigma, Fin.sum_univ_three,
      dart_card_eq_twice_card_edges, card_edgeFinset_thetaGraph hn₁₁ hn₁₂]
    simp only [Fintype.card_fin]
    change thetaSides n₁₁ n₁₂ n₂₂ 0 + thetaSides n₁₁ n₁₂ n₂₂ 1 + thetaSides n₁₁ n₁₂ n₂₂ 2 =
      2 * (n₁₁ + n₁₂ + n₂₂)
    dsimp [thetaSides]; omega
  refine (Nat.bijective_iff_surjective_and_card C.outgoing).mpr ⟨fun ⟨⟨u, v⟩, hadj⟩ ↦ ?_, hcard⟩
  have mkBwd {A B : ℕ} (hB : 0 < B) {pt : Fin (B + 1) → ThetaVert n₁₁ n₁₂ n₂₂}
      {hadjB : ∀ i : Fin B, (thetaGraph n₁₁ n₁₂ n₂₂).Adj (pt i.castSucc) (pt i.succ)}
      (f : Fin 3) (hf : thetaSides n₁₁ n₁₂ n₂₂ f = A + B)
      (hs : ∀ (k : Fin (thetaSides n₁₁ n₁₂ n₂₂ f)) (hk : ¬ k.1 < A), thetaSideFn f k =
        (mkFwd pt hadjB ⟨B - 1 - (k.1 - A), by rw [hf] at *; omega⟩).symm)
      (i : Fin B) : ∃ c, C.outgoing c = (mkFwd pt hadjB i).symm := by
    let k : Fin (thetaSides n₁₁ n₁₂ n₂₂ f) := ⟨A + (B - 1 - i.1), by rw [hf]; omega⟩
    exact ⟨⟨f, k⟩, (C.outgoing_def ⟨f, k⟩).trans ((hs k (by dsimp [k]; omega)).trans
      (congrArg (fun j ↦ (mkFwd pt hadjB j).symm) (Fin.ext (by dsimp [k]; omega))))⟩
  have h := hadj; rw [thetaGraph_adj_def] at h
  rcases h with (⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩) |
      (⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
  · exact ⟨⟨0, ⟨i.1, by change i.1 < n₁₁ + n₂₂; omega⟩⟩,
      (C.outgoing_def _).trans (thetaSideFn_lt.1 i.2)⟩
  · exact ⟨⟨1, ⟨i.1, by change i.1 < n₁₂ + n₁₁; omega⟩⟩,
      (C.outgoing_def _).trans (thetaSideFn_lt.2.1 i.2)⟩
  · exact ⟨⟨2, ⟨i.1, by change i.1 < n₂₂ + n₁₂; omega⟩⟩,
      (C.outgoing_def _).trans (thetaSideFn_lt.2.2 i.2)⟩
  exacts [mkBwd (by omega) 1 rfl (fun _ ↦ thetaSideFn_ge.2.1) i,
    mkBwd (by omega) 2 rfl (fun _ ↦ thetaSideFn_ge.2.2) i,
    mkBwd (by omega) 0 rfl (fun _ ↦ thetaSideFn_ge.1) i]

private lemma thetaComplex_sideCount {n₁₁ n₁₂ n₂₂ : ℕ}
    (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂)
    (d : (thetaComplex hn₁₁ hn₁₂ hn₂₂).graph.E) :
    let _ : Finite (thetaComplex hn₁₁ hn₁₂ hn₂₂).Face := inferInstanceAs (Finite (Fin 3))
    (thetaComplex hn₁₁ hn₁₂ hn₂₂).sideCount d = 1 := by
  let C := thetaComplex hn₁₁ hn₁₂ hn₂₂
  have _ : Finite C.Face := inferInstanceAs (Finite (Fin 3))
  have _ : Finite C.Corner := inferInstance
  have hbij := thetaComplex_bijective_outgoing hn₁₁ hn₁₂ hn₂₂
  rw [C.sideCount_def]; obtain ⟨c, hc⟩ := hbij.2 d
  have _ : Unique {x : C.Corner // C.outgoing x = d} :=
    ⟨⟨⟨c, hc⟩⟩, fun ⟨x, hx⟩ ↦ Subtype.ext (hbij.1 (hx.trans hc.symm))⟩
  exact Nat.card_unique

private lemma link_step {n₁₁ n₁₂ n₂₂ : ℕ} (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂)
    {x : ThetaVert n₁₁ n₁₂ n₂₂} {a b : ((thetaComplex hn₁₁ hn₁₂ hn₂₂).vertexLink x).V}
    (f : Fin 3) (k : Fin (thetaSides n₁₁ n₁₂ n₂₂ f)) (hc : (thetaSideFn f k).fst = x)
    (ha : a.1 = thetaSideFn f k)
    (hb : b.1 = (thetaSideFn f ((finRotate (thetaSides n₁₁ n₁₂ n₂₂ f)).symm k)).symm) :
    Nonempty (((thetaComplex hn₁₁ hn₁₂ hn₂₂).vertexLink x).Path a b) :=
  (thetaComplex hn₁₁ hn₁₂ hn₂₂).nonempty_vertexLink_path
    ⟨⟨f, k⟩, ((thetaComplex hn₁₁ hn₁₂ hn₂₂).src_outgoing ⟨f, k⟩).symm.trans
      ((congrArg (thetaComplex hn₁₁ hn₁₂ hn₂₂).graph.src
        ((thetaComplex hn₁₁ hn₁₂ hn₂₂).outgoing_def ⟨f, k⟩)).trans hc)⟩
    (ha.trans ((thetaComplex hn₁₁ hn₁₂ hn₂₂).outgoing_def ⟨f, k⟩).symm)
    (hb.trans (congrArg (thetaComplex hn₁₁ hn₁₂ hn₂₂).graph.rev
      ((thetaComplex hn₁₁ hn₁₂ hn₂₂).incoming_def ⟨f, k⟩).symm))

private lemma link_dartEq {n₁₁ n₁₂ n₂₂ : ℕ} (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂)
    {x w : ThetaVert n₁₁ n₁₂ n₂₂} (d : (thetaGraph n₁₁ n₁₂ n₂₂).Dart)
    (hx : d.fst = x) (hadj : (thetaGraph n₁₁ n₁₂ n₂₂).Adj x w)
    (hu : ((⟨(x, w), hadj⟩ : (thetaGraph n₁₁ n₁₂ n₂₂).Dart)).fst = x) (hw : w = d.snd) :
    (⟨⟨(x, w), hadj⟩, hu⟩ : ((thetaComplex hn₁₁ hn₁₂ hn₂₂).vertexLink x).V) = ⟨d, hx⟩ :=
  Subtype.ext (Dart.ext _ _ (Prod.ext (hu.trans hx.symm) hw))

private lemma link_inner {n₁₁ n₁₂ n₂₂ : ℕ} (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂)
    {L : ℕ} (pt : Fin (L + 1) → ThetaVert n₁₁ n₁₂ n₂₂)
    (hadj : ∀ i : Fin L, (thetaGraph n₁₁ n₁₂ n₂₂).Adj (pt i.castSucc) (pt i.succ))
    (hinj : Function.Injective pt) (f : Fin 3) (B : ℕ) (hf : thetaSides n₁₁ n₁₂ n₂₂ f = L + B)
    (hside : ∀ i : Fin L, thetaSideFn f ⟨i.1, by omega⟩ = mkFwd pt hadj i)
    (m : Fin (L - 1)) (xm : ThetaVert n₁₁ n₁₂ n₂₂) (hxm : pt ⟨m.1 + 1, by omega⟩ = xm)
    (hdisj : ∀ w, (thetaGraph n₁₁ n₁₂ n₂₂).Adj xm w →
      (∃ i : Fin L, xm = pt i.castSucc ∧ w = pt i.succ) ∨
        (∃ i : Fin L, w = pt i.castSucc ∧ xm = pt i.succ)) :
    ((thetaComplex hn₁₁ hn₁₂ hn₂₂).vertexLink xm).Connected := by
  let C := thetaComplex hn₁₁ hn₁₂ hn₂₂
  let dF := mkFwd pt hadj ⟨m.1 + 1, by omega⟩; let dB := (mkFwd pt hadj ⟨m.1, by omega⟩).symm
  let kf : Fin (thetaSides n₁₁ n₁₂ n₂₂ f) := ⟨m.1 + 1, by omega⟩
  have hks : dF = thetaSideFn f kf := (hside ⟨m.1 + 1, by omega⟩).symm
  have hkp : (thetaSideFn f ((finRotate (thetaSides n₁₁ n₁₂ n₂₂ f)).symm kf)).symm = dB := by
    rw [show (finRotate (thetaSides n₁₁ n₁₂ n₂₂ f)).symm kf = ⟨m.1, by omega⟩ by
      simpa [kf] using finRotate_symm_pos (n := thetaSides n₁₁ n₁₂ n₂₂ f)
        (k := m.1 + 1) (by omega) (by omega), hside ⟨m.1, by omega⟩]
  have hdF : dF.fst = xm := hxm; have hdB : dB.fst = xm := hxm
  have hp := link_step hn₁₁ hn₁₂ hn₂₂ f kf (a := ⟨dF, hdF⟩) (b := ⟨dB, hdB⟩)
    (hks ▸ hdF) hks hkp.symm
  refine ((C.vertexLink xm).connected_iff).2 ⟨⟨⟨dF, hdF⟩⟩,
    (C.vertexLink xm).preconnected_of_forall_nonempty_path ⟨dF, hdF⟩ fun ⟨⟨⟨u, w⟩, hadjw⟩, hu⟩ ↦ ?_⟩
  have hux : u = xm := hu; subst hux
  rcases hdisj w hadjw with ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩
  · have him : i = ⟨m.1 + 1, by omega⟩ := Fin.ext (congrArg Fin.val (hinj (hxm.trans h1))).symm
    rw [link_dartEq hn₁₁ hn₁₂ hn₂₂ dF hdF hadjw hu
      (h2.trans (congrArg (fun j : Fin L ↦ pt j.succ) him))]
    exact ⟨@Quiver.Path.nil _ (C.vertexLink u).toQuiver _⟩
  · have him : i = ⟨m.1, by omega⟩ :=
      Fin.ext (Nat.succ.inj (congrArg Fin.val (hinj (hxm.trans h2))).symm)
    rw [link_dartEq hn₁₁ hn₁₂ hn₂₂ dB hdB hadjw hu
      (h1.trans (congrArg (fun j : Fin L ↦ pt j.castSucc) him))]; exact hp

private lemma thetaComplex_hasSurfaceLink {n₁₁ n₁₂ n₂₂ : ℕ}
    (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂)
    (v : (thetaComplex hn₁₁ hn₁₂ hn₂₂).graph.V) :
    (thetaComplex hn₁₁ hn₁₂ hn₂₂).HasSurfaceLink v := by
  let C := thetaComplex hn₁₁ hn₁₂ hn₂₂
  have _ : Finite C.Face := inferInstanceAs (Finite (Fin 3))
  have _ : Finite C.Corner := inferInstance
  rw [C.hasSurfaceLink_iff]
  refine ⟨inferInstance, ?_, .inl fun e _ ↦ by
    rw [C.linkDegree_eq_sideCount_rev_add_sideCount,
      thetaComplex_sideCount, thetaComplex_sideCount]⟩
  have ⟨h11, h12, h22⟩ : 1 ≤ n₁₁ ∧ 1 ≤ n₁₂ ∧ 1 ≤ n₂₂ := ⟨by omega, by omega, by omega⟩
  let vx : ThetaVert n₁₁ n₁₂ n₂₂ := v; change (C.vertexLink vx).Connected
  cases vx with
  | top =>
    have cycTop (f : Fin 3) {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
        (ptA : Fin (A + 1) → ThetaVert n₁₁ n₁₂ n₂₂) (ptB : Fin (B + 1) → ThetaVert n₁₁ n₁₂ n₂₂)
        (hadjA : ∀ i : Fin A, (thetaGraph n₁₁ n₁₂ n₂₂).Adj (ptA i.castSucc) (ptA i.succ))
        (hadjB : ∀ i : Fin B, (thetaGraph n₁₁ n₁₂ n₂₂).Adj (ptB i.castSucc) (ptB i.succ))
        (hA0 : ptA 0 = .top) (hB0 : ptB 0 = .top) (hf : thetaSides n₁₁ n₁₂ n₂₂ f = A + B)
        (hside : ∀ k : Fin (thetaSides n₁₁ n₁₂ n₂₂ f), thetaSideFn f k =
          cycleDart (mkFwd ptA hadjA) (fun i ↦ (mkFwd ptB hadjB i).symm) ⟨k.1, by omega⟩) :
        Nonempty ((C.vertexLink .top).Path
          ⟨mkFwd ptA hadjA ⟨0, hA⟩, hA0⟩ ⟨mkFwd ptB hadjB ⟨0, hB⟩, hB0⟩) := by
      let k0 : Fin (thetaSides n₁₁ n₁₂ n₂₂ f) := ⟨0, by omega⟩
      have _ : NeZero (thetaSides n₁₁ n₁₂ n₂₂ f) := ⟨by omega⟩
      have hk0 : thetaSideFn f k0 = mkFwd ptA hadjA ⟨0, hA⟩ :=
        (hside k0).trans (cycleDart_lt _ _ (by dsimp [k0]; omega))
      refine link_step hn₁₁ hn₁₂ hn₂₂ f k0 (hk0 ▸ hA0) hk0.symm ?_
      rw [show k0 = 0 from rfl, finRotate_symm_zero, hside,
        cycleDart_ge _ _ (by dsimp; omega), Dart.symm_symm]
      exact congrArg (mkFwd ptB hadjB) (Fin.ext (by dsimp; omega))
    have f0 {L} (hL : 1 ≤ L) {pt : Fin (L + 1) → ThetaVert n₁₁ n₁₂ n₂₂}
        (hinj : Function.Injective pt) (h0 : pt 0 = .top) {i : Fin L}
        (hi : .top = pt i.castSucc) : i.succ = (⟨0, hL⟩ : Fin L).succ :=
      congrArg Fin.succ (Fin.ext (by
        have hv := congrArg Fin.val (hinj (h0.trans hi)); simp at hv; exact hv.symm))
    have hp0 :=
      cycTop 0 h11 h22 _ _ _ _ (thetaLeftPt_zero ..) (thetaRightPt_zero ..) rfl fun _ ↦ rfl
    have hp1 := Nonempty.intro (cycTop
      1 h12 h11 _ _ _ _ (thetaMidPt_zero ..) (thetaLeftPt_zero ..) rfl fun _ ↦ rfl).some.reverse
    let a₀ : (C.vertexLink .top).V := ⟨dFwdL n₁₁ n₁₂ n₂₂ ⟨0, h11⟩, thetaLeftPt_zero ..⟩
    refine (C.vertexLink .top).connected_iff.2 ⟨⟨a₀⟩,
      (C.vertexLink .top).preconnected_of_forall_nonempty_path a₀ fun ⟨⟨⟨u, w⟩, hadj⟩, hu⟩ ↦ ?_⟩
    have hut : u = .top := hu; subst hut; have h' := hadj; rw [thetaGraph_adj_def] at h'
    rcases h' with
        (⟨_, hi, h2⟩ | ⟨_, hi, h2⟩ | ⟨_, hi, h2⟩) | (⟨_, _, hi⟩ | ⟨_, _, hi⟩ | ⟨_, _, hi⟩)
    · rw [link_dartEq hn₁₁ hn₁₂ hn₂₂ (dFwdL n₁₁ n₁₂ n₂₂ ⟨0, h11⟩) (thetaLeftPt_zero ..) hadj hu
        (h2.trans (congrArg _ (f0 h11 thetaLeftPt_injective (thetaLeftPt_zero ..) hi)))]
      exact ⟨@Quiver.Path.nil _ (C.vertexLink _).toQuiver _⟩
    · rw [link_dartEq hn₁₁ hn₁₂ hn₂₂ (dFwdM n₁₁ n₁₂ n₂₂ ⟨0, h12⟩) (thetaMidPt_zero ..) hadj hu
        (h2.trans (congrArg _ (f0 h12 thetaMidPt_injective (thetaMidPt_zero ..) hi)))]; exact hp1
    · rw [link_dartEq hn₁₁ hn₁₂ hn₂₂ (dFwdR n₁₁ n₁₂ n₂₂ ⟨0, h22⟩) (thetaRightPt_zero ..) hadj hu
        (h2.trans (congrArg _ (f0 h22 thetaRightPt_injective (thetaRightPt_zero ..) hi)))]
      exact hp0
    · exfalso; have hv := congrArg Fin.val (thetaLeftPt_injective ((thetaLeftPt_zero ..).trans hi))
      simp at hv
    · exfalso; have hv := congrArg Fin.val (thetaMidPt_injective ((thetaMidPt_zero ..).trans hi))
      simp at hv
    · exfalso
      have hv := congrArg Fin.val (thetaRightPt_injective ((thetaRightPt_zero ..).trans hi))
      simp at hv
  | bot =>
    have cycBot (f : Fin 3) {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
        (ptA : Fin (A + 1) → ThetaVert n₁₁ n₁₂ n₂₂) (ptB : Fin (B + 1) → ThetaVert n₁₁ n₁₂ n₂₂)
        (hadjA : ∀ i : Fin A, (thetaGraph n₁₁ n₁₂ n₂₂).Adj (ptA i.castSucc) (ptA i.succ))
        (hadjB : ∀ i : Fin B, (thetaGraph n₁₁ n₁₂ n₂₂).Adj (ptB i.castSucc) (ptB i.succ))
        (hAL : ptA ⟨A, Nat.lt_succ_self A⟩ = .bot) (hBL : ptB ⟨B, Nat.lt_succ_self B⟩ = .bot)
        (hf : thetaSides n₁₁ n₁₂ n₂₂ f = A + B)
        (hside : ∀ k : Fin (thetaSides n₁₁ n₁₂ n₂₂ f), thetaSideFn f k =
          cycleDart (mkFwd ptA hadjA) (fun i ↦ (mkFwd ptB hadjB i).symm) ⟨k.1, by omega⟩) :
        Nonempty ((C.vertexLink .bot).Path
          ⟨(mkFwd ptB hadjB ⟨B - 1, Nat.sub_lt hB one_pos⟩).symm,
            (congrArg ptB (Fin.ext (by dsimp; omega))).trans hBL⟩
          ⟨(mkFwd ptA hadjA ⟨A - 1, Nat.sub_lt hA one_pos⟩).symm,
            (congrArg ptA (Fin.ext (by dsimp; omega))).trans hAL⟩) := by
      let kA : Fin (thetaSides n₁₁ n₁₂ n₂₂ f) := ⟨A, by omega⟩
      have hdk : thetaSideFn f kA = (mkFwd ptB hadjB ⟨B - 1, Nat.sub_lt hB one_pos⟩).symm :=
        (hside kA).trans ((cycleDart_ge _ _ (by dsimp [kA]; omega)).trans
          (congrArg (fun j ↦ (mkFwd ptB hadjB j).symm) (Fin.ext (by dsimp [kA]; omega))))
      refine link_step hn₁₁ hn₁₂ hn₂₂ f kA
        (hdk ▸ (congrArg ptB (Fin.ext (by dsimp; omega))).trans hBL) hdk.symm ?_
      rw [show (finRotate (thetaSides n₁₁ n₁₂ n₂₂ f)).symm kA = ⟨A - 1, by omega⟩ from
        finRotate_symm_pos hA (by omega), hside, cycleDart_lt _ _ (by dsimp; omega)]
    have bL {L} (hL : 1 ≤ L) {pt : Fin (L + 1) → ThetaVert n₁₁ n₁₂ n₂₂}
        (hinj : Function.Injective pt) (hl : pt ⟨L, Nat.lt_succ_self L⟩ = .bot) {i : Fin L}
        (hi : .bot = pt i.succ) :
        i.castSucc = (⟨L - 1, Nat.sub_lt hL one_pos⟩ : Fin L).castSucc :=
      congrArg Fin.castSucc (Fin.ext (by
        have hv := congrArg Fin.val (hinj (hl.trans hi)); dsimp at hv ⊢; omega))
    have hp0 :=
      cycBot 0 h11 h22 _ _ _ _ (thetaLeftPt_last h11) (thetaRightPt_last h22) rfl fun _ ↦ rfl
    have hp1 :=
      cycBot 1 h12 h11 _ _ _ _ (thetaMidPt_last h12) (thetaLeftPt_last h11) rfl fun _ ↦ rfl
    have lastFst {L} (hL : 1 ≤ L) (pt : Fin (L + 1) → ThetaVert n₁₁ n₁₂ n₂₂)
        (hadj : ∀ i : Fin L, (thetaGraph n₁₁ n₁₂ n₂₂).Adj (pt i.castSucc) (pt i.succ))
        (hl : pt ⟨L, Nat.lt_succ_self L⟩ = .bot) :
        (mkFwd pt hadj ⟨L - 1, Nat.sub_lt hL one_pos⟩).symm.fst = .bot :=
      (congrArg pt (Fin.ext (by dsimp; omega))).trans hl
    have hLl := lastFst h11 _ thetaGraph_adj_left (thetaLeftPt_last h11)
    have hMl := lastFst h12 _ thetaGraph_adj_mid (thetaMidPt_last h12)
    have hRl := lastFst h22 _ thetaGraph_adj_right (thetaRightPt_last h22)
    let b₀ : (C.vertexLink .bot).V :=
      ⟨(dFwdL n₁₁ n₁₂ n₂₂ ⟨n₁₁ - 1, Nat.sub_lt h11 one_pos⟩).symm, hLl⟩
    refine (C.vertexLink .bot).connected_iff.2 ⟨⟨b₀⟩,
      (C.vertexLink .bot).preconnected_of_forall_nonempty_path b₀ fun ⟨⟨⟨u, w⟩, hadj⟩, hu⟩ ↦ ?_⟩
    have hub : u = .bot := hu; subst hub; have h' := hadj; rw [thetaGraph_adj_def] at h'
    rcases h' with
        (⟨_, hi, _⟩ | ⟨_, hi, _⟩ | ⟨_, hi, _⟩) | (⟨_, h1, hi⟩ | ⟨_, h1, hi⟩ | ⟨_, h1, hi⟩)
    · exfalso; have hv := congrArg Fin.val (thetaLeftPt_injective ((thetaLeftPt_last h11).trans hi))
      dsimp at hv; omega
    · exfalso; have hv := congrArg Fin.val (thetaMidPt_injective ((thetaMidPt_last h12).trans hi))
      dsimp at hv; omega
    · exfalso
      have hv := congrArg Fin.val (thetaRightPt_injective ((thetaRightPt_last h22).trans hi))
      dsimp at hv; omega
    · rw [link_dartEq hn₁₁ hn₁₂ hn₂₂
          (dFwdL n₁₁ n₁₂ n₂₂ ⟨n₁₁ - 1, Nat.sub_lt h11 one_pos⟩).symm hLl hadj hu
          (h1.trans (congrArg _ (bL h11 thetaLeftPt_injective (thetaLeftPt_last h11) hi)))]
      exact ⟨@Quiver.Path.nil _ (C.vertexLink _).toQuiver _⟩
    · rw [link_dartEq hn₁₁ hn₁₂ hn₂₂
          (dFwdM n₁₁ n₁₂ n₂₂ ⟨n₁₂ - 1, Nat.sub_lt h12 one_pos⟩).symm hMl hadj hu
          (h1.trans (congrArg _ (bL h12 thetaMidPt_injective (thetaMidPt_last h12) hi)))]
      exact hp1
    · rw [link_dartEq hn₁₁ hn₁₂ hn₂₂
          (dFwdR n₁₁ n₁₂ n₂₂ ⟨n₂₂ - 1, Nat.sub_lt h22 one_pos⟩).symm hRl hadj hu
          (h1.trans (congrArg _ (bL h22 thetaRightPt_injective (thetaRightPt_last h22) hi)))]
      exact ⟨hp0.some.reverse⟩
  | left m =>
    refine link_inner hn₁₁ hn₁₂ hn₂₂ _ thetaGraph_adj_left thetaLeftPt_injective 0 n₂₂ rfl
      (fun i ↦ thetaSideFn_lt.1 i.2) m _ (thetaLeftPt_succ_castSucc m) fun w hadj ↦ ?_
    rw [thetaGraph_adj_def] at hadj
    rcases hadj with (h | ⟨_, h, _⟩ | ⟨_, h, _⟩) | (h | ⟨_, _, h⟩ | ⟨_, _, h⟩) <;>
      first | exact .inl h | exact .inr h |
        (dsimp only [thetaMidPt, thetaRightPt, branchPt] at h; split_ifs at h)
  | mid m =>
    refine link_inner hn₁₁ hn₁₂ hn₂₂ _ thetaGraph_adj_mid thetaMidPt_injective 1 n₁₁ rfl
      (fun i ↦ thetaSideFn_lt.2.1 i.2) m _ (thetaMidPt_succ_castSucc m) fun w hadj ↦ ?_
    rw [thetaGraph_adj_def] at hadj
    rcases hadj with (⟨_, h, _⟩ | h | ⟨_, h, _⟩) | (⟨_, _, h⟩ | h | ⟨_, _, h⟩) <;>
      first | exact .inl h | exact .inr h |
        (dsimp only [thetaLeftPt, thetaRightPt, branchPt] at h; split_ifs at h)
  | right m =>
    refine link_inner hn₁₁ hn₁₂ hn₂₂ _ thetaGraph_adj_right thetaRightPt_injective 2 n₁₂ rfl
      (fun i ↦ thetaSideFn_lt.2.2 i.2) m _ (thetaRightPt_succ_castSucc m) fun w hadj ↦ ?_
    rw [thetaGraph_adj_def] at hadj
    rcases hadj with (⟨_, h, _⟩ | ⟨_, h, _⟩ | h) | (⟨_, _, h⟩ | ⟨_, _, h⟩ | h) <;>
      first | exact .inl h | exact .inr h |
        (dsimp only [thetaLeftPt, thetaMidPt, branchPt] at h; split_ifs at h)

/-- The explicit genus-`0` closed 2-cell surface embedding of `thetaGraph n₁₁ n₁₂ n₂₂` on
`Fin 3`: `0` is the outer face, `1` is clockwise `C₁`, and `2` is clockwise `C₂`. -/
@[expose] def thetaSurfaceEmbedding {n₁₁ n₁₂ n₂₂ : ℕ}
    (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂) :
    (thetaGraph n₁₁ n₁₂ n₂₂).SurfaceEmbedding.{0, 0} where
  Face := Fin 3; finite_face := inferInstanceAs (Finite (Fin 3))
  sides := thetaSides n₁₁ n₁₂ n₂₂
  sides_pos f := by fin_cases f <;> dsimp [thetaSides] <;> omega
  side := thetaSideFn; tgt_side := by exact thetaSideFn_tgt hn₁₁ hn₁₂ hn₂₂
  connected := toSerreGraph_connected_of_connected
    ((isVertexConnected_two_thetaGraph hn₁₁ hn₁₂ hn₂₂).connected (by norm_num))
  hasSurfaceLink := by exact thetaComplex_hasSurfaceLink hn₁₁ hn₁₂ hn₂₂
  isClosed := isClosed_iff_forall_linkDegree_eq_two.mpr fun e ↦ by
    let C := thetaComplex hn₁₁ hn₁₂ hn₂₂
    have _ : Finite C.Face := inferInstanceAs (Finite (Fin 3))
    change C.linkDegree e = 2
    rw [C.linkDegree_eq_sideCount_rev_add_sideCount, thetaComplex_sideCount, thetaComplex_sideCount]

/-- The face type of `thetaSurfaceEmbedding` is `Fin 3`. -/
@[simp, grind =] theorem thetaSurfaceEmbedding_face {n₁₁ n₁₂ n₂₂ : ℕ}
    (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂) :
    (thetaSurfaceEmbedding hn₁₁ hn₁₂ hn₂₂).Face = Fin 3 := rfl

@[simp, grind =] theorem thetaSurfaceEmbedding_sides_zero {n₁₁ n₁₂ n₂₂ : ℕ}
    (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂) :
    (thetaSurfaceEmbedding hn₁₁ hn₁₂ hn₂₂).sides (0 : Fin 3) = n₁₁ + n₂₂ := rfl

@[simp, grind =] theorem thetaSurfaceEmbedding_sides_one {n₁₁ n₁₂ n₂₂ : ℕ}
    (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂) :
    (thetaSurfaceEmbedding hn₁₁ hn₁₂ hn₂₂).sides (1 : Fin 3) = n₁₂ + n₁₁ := rfl

@[simp, grind =] theorem thetaSurfaceEmbedding_sides_two {n₁₁ n₁₂ n₂₂ : ℕ}
    (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂) :
    (thetaSurfaceEmbedding hn₁₁ hn₁₂ hn₂₂).sides (2 : Fin 3) = n₂₂ + n₁₂ := rfl

/-- The outgoing-side map on corners of `thetaSurfaceEmbedding` is a bijection onto the darts of
`thetaGraph n₁₁ n₁₂ n₂₂`. -/
theorem thetaSurfaceEmbedding_outgoing_bijective {n₁₁ n₁₂ n₂₂ : ℕ}
    (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂) :
    Function.Bijective (thetaSurfaceEmbedding hn₁₁ hn₁₂ hn₂₂).toSurfaceModel.outgoing :=
  thetaComplex_bijective_outgoing hn₁₁ hn₁₂ hn₂₂

/-- The surface embedding `thetaSurfaceEmbedding` is consistently orientable
(`σ = fun _ ↦ true`). -/
theorem isOrientable_thetaSurfaceEmbedding {n₁₁ n₁₂ n₂₂ : ℕ}
    (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂) :
    (thetaSurfaceEmbedding hn₁₁ hn₁₂ hn₂₂).IsOrientable := by
  rw [SurfaceEmbedding.isOrientable_iff, PolygonalComplex.isOrientable_iff]
  refine ⟨fun _ ↦ true, fun c₁ c₂ hne hgeom ↦ ?_⟩
  rw [orientedSide_of_eq_true _ rfl, orientedSide_of_eq_true _ rfl,
    SerreGraph.toGeomEdge_eq_toGeomEdge_iff] at *
  rcases hgeom with heq | hrev
  · exact (hne ((thetaSurfaceEmbedding_outgoing_bijective hn₁₁ hn₁₂ hn₂₂).1 heq.symm)).elim
  · exact hrev

/-- The Euler characteristic of `thetaSurfaceEmbedding` equals `2`. -/
@[simp, grind =] theorem eulerChar_thetaSurfaceEmbedding {n₁₁ n₁₂ n₂₂ : ℕ}
    (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂) :
    (thetaSurfaceEmbedding hn₁₁ hn₁₂ hn₂₂).eulerChar = 2 := by
  rw [SurfaceEmbedding.eulerChar_def, PolygonalComplex.eulerChar_def]
  have hV : Nat.card (thetaGraph n₁₁ n₁₂ n₂₂).toSerreGraph.V = n₁₁ + n₁₂ + n₂₂ - 1 := by
    change Nat.card (ThetaVert n₁₁ n₁₂ n₂₂) = n₁₁ + n₁₂ + n₂₂ - 1
    rw [Nat.card_eq_fintype_card, card_thetaVert hn₁₁ hn₁₂ hn₂₂]
  have hE : Nat.card (thetaGraph n₁₁ n₁₂ n₂₂).toSerreGraph.GeomEdge = n₁₁ + n₁₂ + n₂₂ := by
    rw [SurfaceEmbedding.natCard_geomEdge_eq_ncard_edgeSet, ← coe_edgeFinset,
      Set.ncard_coe_finset, card_edgeFinset_thetaGraph hn₁₁ hn₁₂]
  have hF : Nat.card (thetaSurfaceEmbedding hn₁₁ hn₁₂ hn₂₂).Face = 3 := Nat.card_fin 3
  change (Nat.card (thetaGraph n₁₁ n₁₂ n₂₂).toSerreGraph.V : ℤ) -
    Nat.card (thetaGraph n₁₁ n₁₂ n₂₂).toSerreGraph.GeomEdge +
    Nat.card (thetaSurfaceEmbedding hn₁₁ hn₁₂ hn₂₂).Face = 2
  rw [hV, hE, hF]; omega

/-- The genus of `thetaSurfaceEmbedding` is `0`. -/
@[simp, grind =] theorem genus_thetaSurfaceEmbedding {n₁₁ n₁₂ n₂₂ : ℕ}
    (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂) :
    (thetaSurfaceEmbedding hn₁₁ hn₁₂ hn₂₂).genus = 0 := by
  have h := (thetaSurfaceEmbedding hn₁₁ hn₁₂ hn₂₂).eulerChar_eq_two_sub_two_mul_genus
    (isOrientable_thetaSurfaceEmbedding hn₁₁ hn₁₂ hn₂₂)
  rw [eulerChar_thetaSurfaceEmbedding] at h; omega

private lemma faceEdges_theta_aux {n₁₁ n₁₂ n₂₂ A B : ℕ}
    (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂) (f : Fin 3)
    (ptF : Fin (A + 1) → ThetaVert n₁₁ n₁₂ n₂₂) (ptB : Fin (B + 1) → ThetaVert n₁₁ n₁₂ n₂₂)
    (hF : ∀ i : Fin A, (thetaGraph n₁₁ n₁₂ n₂₂).Adj (ptF i.castSucc) (ptF i.succ))
    (hB : ∀ i : Fin B, (thetaGraph n₁₁ n₁₂ n₂₂).Adj (ptB i.castSucc) (ptB i.succ))
    (hs : thetaSides n₁₁ n₁₂ n₂₂ f = A + B)
    (hside : ∀ k : Fin (thetaSides n₁₁ n₁₂ n₂₂ f),
      thetaSideFn f k = cycleDart (mkFwd ptF hF) (fun i ↦ (mkFwd ptB hB i).symm) ⟨k.1, by omega⟩) :
    (thetaSurfaceEmbedding hn₁₁ hn₁₂ hn₂₂).faceEdges f =
      ↑(Finset.univ.image (fun i : Fin A ↦ s(ptF i.castSucc, ptF i.succ)) ∪
        Finset.univ.image (fun i : Fin B ↦ s(ptB i.castSucc, ptB i.succ))) := by
  refine (SurfaceEmbedding.faceEdges_def (thetaSurfaceEmbedding hn₁₁ hn₁₂ hn₂₂) f).trans ?_
  have hr : Set.range (fun i : Fin (thetaSides n₁₁ n₁₂ n₂₂ f) ↦ (thetaSideFn f i).edge) =
      Set.range (fun k : Fin (A + B) ↦
        (cycleDart (mkFwd ptF hF) (fun i ↦ (mkFwd ptB hB i).symm) k).edge) := by
    ext e; simp only [Set.mem_range]; constructor
    · rintro ⟨i, rfl⟩; exact ⟨⟨i.1, by omega⟩, congrArg Dart.edge (hside i).symm⟩
    · rintro ⟨k, rfl⟩; exact ⟨⟨k.1, by omega⟩, congrArg Dart.edge (hside ⟨k.1, by omega⟩)⟩
  rw [show (Set.range fun i : Fin ((thetaSurfaceEmbedding hn₁₁ hn₁₂ hn₂₂).sides f) ↦
      ((thetaSurfaceEmbedding hn₁₁ hn₁₂ hn₂₂).side f i).edge) =
      Set.range (fun k : Fin (A + B) ↦
        (cycleDart (mkFwd ptF hF) (fun i ↦ (mkFwd ptB hB i).symm) k).edge) from hr]
  ext e; simp only [Set.mem_range, Finset.mem_coe, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, rfl⟩; by_cases hk : k.1 < A
    · exact .inl ⟨⟨k.1, hk⟩, by rw [cycleDart_lt _ _ hk]; rfl⟩
    · exact .inr ⟨⟨B - 1 - (k.1 - A), by omega⟩, by
        rw [cycleDart_ge _ _ hk]; simp [mkFwd, Sym2.eq_swap]⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨⟨i.1, by omega⟩, by rw [cycleDart_lt _ _ i.2]; rfl⟩
    · exact ⟨⟨A + (B - 1 - i.1), by omega⟩, by
        rw [cycleDart_ge _ _ (by dsimp; omega)]
        simp [mkFwd, Sym2.eq_swap, show B - 1 - (B - 1 - i.1) = i.1 by omega]⟩

/-- The boundary edge set of the outer face `0` of `thetaSurfaceEmbedding` is `E₁₁ ∪ E₂₂`. -/
theorem faceEdges_thetaSurfaceEmbedding_zero {n₁₁ n₁₂ n₂₂ : ℕ}
    (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂) :
    (thetaSurfaceEmbedding hn₁₁ hn₁₂ hn₂₂).faceEdges (0 : Fin 3) =
      ↑(thetaLeftEdges n₁₁ n₁₂ n₂₂ ∪ thetaRightEdges n₁₁ n₁₂ n₂₂) :=
  faceEdges_theta_aux hn₁₁ hn₁₂ hn₂₂ 0 _ _ _ _ rfl fun _ ↦ rfl

/-- The boundary edge set of the left inner cycle `1` (`C₁`) of `thetaSurfaceEmbedding` is
`E₁₂ ∪ E₁₁`. -/
theorem faceEdges_thetaSurfaceEmbedding_one {n₁₁ n₁₂ n₂₂ : ℕ}
    (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂) :
    (thetaSurfaceEmbedding hn₁₁ hn₁₂ hn₂₂).faceEdges (1 : Fin 3) =
      ↑(thetaMidEdges n₁₁ n₁₂ n₂₂ ∪ thetaLeftEdges n₁₁ n₁₂ n₂₂) :=
  faceEdges_theta_aux hn₁₁ hn₁₂ hn₂₂ 1 _ _ _ _ rfl fun _ ↦ rfl

/-- The boundary edge set of the right inner cycle `2` (`C₂`) of `thetaSurfaceEmbedding` is
`E₂₂ ∪ E₁₂`. -/
theorem faceEdges_thetaSurfaceEmbedding_two {n₁₁ n₁₂ n₂₂ : ℕ}
    (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂) :
    (thetaSurfaceEmbedding hn₁₁ hn₁₂ hn₂₂).faceEdges (2 : Fin 3) =
      ↑(thetaRightEdges n₁₁ n₁₂ n₂₂ ∪ thetaMidEdges n₁₁ n₁₂ n₂₂) :=
  faceEdges_theta_aux hn₁₁ hn₁₂ hn₂₂ 2 _ _ _ _ rfl fun _ ↦ rfl

private lemma list_ofFn_cycleDart {V : Type*} {G : SimpleGraph V} {A B : ℕ}
    (fwd : Fin A → G.Dart) (bwd : Fin B → G.Dart) :
    List.ofFn (cycleDart fwd bwd) = List.ofFn fwd ++ (List.ofFn bwd).reverse := by
  apply List.ext_getElem; · simp [List.length_ofFn, List.length_append, List.length_reverse]
  · intro i hi1 hi2
    simp only [List.length_ofFn, List.getElem_ofFn, List.getElem_append, List.getElem_reverse]
      at hi1 ⊢
    by_cases h : i < A
    · rw [cycleDart_lt fwd bwd (k := ⟨i, hi1⟩) h]; split_ifs; rfl
    · rw [cycleDart_ge fwd bwd (k := ⟨i, hi1⟩) h]; split_ifs; simp

/-- The dart list of `faceWalk 0` traverses `left` forward then `right` backward. -/
theorem darts_faceWalk_thetaSurfaceEmbedding_zero {n₁₁ n₁₂ n₂₂ : ℕ}
    (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂) :
    ((thetaSurfaceEmbedding hn₁₁ hn₁₂ hn₂₂).faceWalk (0 : Fin 3)).darts =
      List.ofFn (fun i : Fin n₁₁ ↦
        (⟨(thetaLeftPt n₁₁ n₁₂ n₂₂ i.castSucc, thetaLeftPt n₁₁ n₁₂ n₂₂ i.succ),
          thetaGraph_adj_left i⟩ : (thetaGraph n₁₁ n₁₂ n₂₂).Dart)) ++
      (List.ofFn (fun i : Fin n₂₂ ↦
        (⟨(thetaRightPt n₁₁ n₁₂ n₂₂ i.succ, thetaRightPt n₁₁ n₁₂ n₂₂ i.castSucc),
          (thetaGraph_adj_right i).symm⟩ : (thetaGraph n₁₁ n₁₂ n₂₂).Dart))).reverse :=
  (SurfaceEmbedding.darts_faceWalk (thetaSurfaceEmbedding hn₁₁ hn₁₂ hn₂₂) (0 : Fin 3)).trans
    (list_ofFn_cycleDart (dFwdL n₁₁ n₁₂ n₂₂) (fun i ↦ (dFwdR n₁₁ n₁₂ n₂₂ i).symm))

/-- The dart list of `faceWalk 1` (`C₁`) traverses `mid` forward then `left` backward. -/
theorem darts_faceWalk_thetaSurfaceEmbedding_one {n₁₁ n₁₂ n₂₂ : ℕ}
    (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂) :
    ((thetaSurfaceEmbedding hn₁₁ hn₁₂ hn₂₂).faceWalk (1 : Fin 3)).darts =
      List.ofFn (fun i : Fin n₁₂ ↦
        (⟨(thetaMidPt n₁₁ n₁₂ n₂₂ i.castSucc, thetaMidPt n₁₁ n₁₂ n₂₂ i.succ),
          thetaGraph_adj_mid i⟩ : (thetaGraph n₁₁ n₁₂ n₂₂).Dart)) ++
      (List.ofFn (fun i : Fin n₁₁ ↦
        (⟨(thetaLeftPt n₁₁ n₁₂ n₂₂ i.succ, thetaLeftPt n₁₁ n₁₂ n₂₂ i.castSucc),
          (thetaGraph_adj_left i).symm⟩ : (thetaGraph n₁₁ n₁₂ n₂₂).Dart))).reverse :=
  (SurfaceEmbedding.darts_faceWalk (thetaSurfaceEmbedding hn₁₁ hn₁₂ hn₂₂) (1 : Fin 3)).trans
    (list_ofFn_cycleDart (dFwdM n₁₁ n₁₂ n₂₂) (fun i ↦ (dFwdL n₁₁ n₁₂ n₂₂ i).symm))

/-- The dart list of `faceWalk 2` (`C₂`) traverses `right` forward then `mid` backward. -/
theorem darts_faceWalk_thetaSurfaceEmbedding_two {n₁₁ n₁₂ n₂₂ : ℕ}
    (hn₁₁ : 2 ≤ n₁₁) (hn₁₂ : 2 ≤ n₁₂) (hn₂₂ : 2 ≤ n₂₂) :
    ((thetaSurfaceEmbedding hn₁₁ hn₁₂ hn₂₂).faceWalk (2 : Fin 3)).darts =
      List.ofFn (fun i : Fin n₂₂ ↦
        (⟨(thetaRightPt n₁₁ n₁₂ n₂₂ i.castSucc, thetaRightPt n₁₁ n₁₂ n₂₂ i.succ),
          thetaGraph_adj_right i⟩ : (thetaGraph n₁₁ n₁₂ n₂₂).Dart)) ++
      (List.ofFn (fun i : Fin n₁₂ ↦
        (⟨(thetaMidPt n₁₁ n₁₂ n₂₂ i.succ, thetaMidPt n₁₁ n₁₂ n₂₂ i.castSucc),
          (thetaGraph_adj_mid i).symm⟩ : (thetaGraph n₁₁ n₁₂ n₂₂).Dart))).reverse :=
  (SurfaceEmbedding.darts_faceWalk (thetaSurfaceEmbedding hn₁₁ hn₁₂ hn₂₂) (2 : Fin 3)).trans
    (list_ofFn_cycleDart (dFwdR n₁₁ n₁₂ n₂₂) (fun i ↦ (dFwdM n₁₁ n₁₂ n₂₂ i).symm))

attribute [nolint defsWithUnderscore] ThetaFwd branchPt cycleDart instDecidableEqThetaVert
  instDecidableEqThetaVert.decEq instDecidableRelThetaGraphAdj instFintypeThetaVert mkFwd
  thetaGraph thetaLeftEdges thetaLeftPt thetaMidEdges thetaMidPt thetaRightEdges thetaRightPt
  thetaSideFn thetaSides thetaSurfaceEmbedding thetaVertEquivSum

end Papers.arxiv_2103_13632
