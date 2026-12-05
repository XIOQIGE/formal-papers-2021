module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Haythorpe, Alex Newcombe,
   "Constructing Families of Cospectral Regular Graphs", arXiv:2110.04985 (v1),
   https://arxiv.org/abs/2110.04985, DOI: https://doi.org/10.1017/s096354832000019x.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_04985.VertexReplaceable

import Mathlib.Data.Fintype.Sum

/-!
# Concrete Cospectral Cubic Examples (`Fig5` and `Fig6`)

Formalizes the concrete 16-vertex cubic pairs `{exG1, exG2}` and `{exH1, exH2}` of Figure 5
(`eg1.eps`) with replaceable vertices proven via half-integer orthogonal intertwiners, together
with the four pairwise cospectral, pairwise non-isomorphic connected 30-vertex cubic compositions
`comp11`, `comp21`, `comp12`, `comp22` of Figure 6 (`eg2.eps`, Section 3 Example L169–185).

## Main declarations

* 16-vertex cubic graphs (``): `exG1Edges`, `exG2Edges`, `exH1Edges`, `exH2Edges`,
  `edgeListAdj`, `exG1`, `exG2`, `exH1`, `exH2`, with `_def`, `@[simp, grind =]` `_adj` lemmas,
  `DecidableRel` instances, connectedness (`exG1_connected`, `exG2_connected`, `exH1_connected`,
  `exH2_connected`), 3-regularity (`exG1_isRegular`, `exG2_isRegular`, `exH1_isRegular`,
  `exH2_isRegular`), neighborhood bijections (`exGEquiv`, `exHEquiv`, `exFEquiv`), and
  non-isomorphism (`exG_not_iso`, `exH_not_iso`).
* Half-integer Godsil–McKay orthogonal intertwiners and replaceability: `twoQG`, `twoQH`,
  `exG_areReplaceableVerticesWith`, `exH_areReplaceableVerticesWith`,
  `exG_areReplaceableVertices`, `exH_areReplaceableVertices`, `exG_areCospectral`,
  `exH_areCospectral`.
* 30-vertex cubic compositions (``): `comp11`, `comp21`, `comp12`, `comp22`, with
  order `30` (`card_comp11`, `card_comp21`, `card_comp12`, `card_comp22`), 3-regularity
  (`comp11_isRegular`, `comp21_isRegular`, `comp12_isRegular`, `comp22_isRegular`), connectedness
  (`comp11_connected`, `comp21_connected`, `comp12_connected`, `comp22_connected`), all 6 pairwise
  `AreCospectral` theorems, and all 6 pairwise `IsEmpty (_ ≃g _)` non-isomorphism theorems.

## Source correspondence

Corresponds to `CospecpaperCambridge_revised3.tex` (`v1`),
Section 3:
* Example L169–171 & Figure 5 (``, `eg1.eps`, L173–178): `exG1`, `exG2`, `exH1`,
  `exH2`, `exGEquiv`, `exHEquiv`, `exFEquiv`, `exG_areReplaceableVerticesWith`,
  `exH_areReplaceableVerticesWith`, `exG_areCospectral`, `exH_areCospectral`, `exG_not_iso`,
  `exH_not_iso`.
* Example L169–171 & Figure 6 (``, `eg2.eps`, L180–185): `comp11`, `comp21`, `comp12`,
  `comp22`, order-30/3-regular/connected lemmas, all 6 pairwise cospectrality theorems, and all 6
  pairwise non-isomorphism theorems.

## Formalization Notes

None for the Section 3 Example or Figures 5–6.
-/

public section

namespace Papers.arxiv_2110_04985

open SimpleGraph
open scoped Matrix

/-! ### 1. Concrete 16-Vertex Cubic Graphs (`Fig5`) -/

/-- Edge list of the top-left 16-vertex cubic graph `G₁` in Figure 5 (``). -/
@[expose] def exG1Edges : List (Fin 16 × Fin 16) :=
  [(0, 1), (0, 2), (0, 8), (1, 3), (1, 15), (2, 3), (2, 10), (3, 4), (4, 5), (4, 6), (5, 6),
   (5, 8), (6, 7), (7, 9), (7, 10), (8, 9), (9, 15), (10, 11), (11, 12), (11, 13), (12, 13),
   (12, 14), (13, 14), (14, 15)]

/-- Edge list of the top-right 16-vertex cubic graph `G₂` in Figure 5 (``). -/
@[expose] def exG2Edges : List (Fin 16 × Fin 16) :=
  [(0, 1), (0, 3), (0, 6), (1, 2), (1, 15), (2, 4), (2, 10), (3, 7), (3, 10), (4, 5), (4, 8),
   (5, 6), (5, 8), (6, 7), (7, 9), (8, 9), (9, 15), (10, 11), (11, 12), (11, 13), (12, 13),
   (12, 14), (13, 14), (14, 15)]

/-- Edge list of the bottom-left 16-vertex cubic graph `H₁` in Figure 5 (``). -/
@[expose] def exH1Edges : List (Fin 16 × Fin 16) :=
  [(0, 1), (0, 4), (0, 5), (1, 6), (1, 9), (2, 3), (2, 10), (2, 14), (3, 6), (3, 15), (4, 7),
   (4, 15), (5, 14), (5, 15), (6, 8), (7, 9), (7, 11), (8, 11), (8, 12), (9, 12), (10, 11),
   (10, 13), (12, 13), (13, 14)]

/-- Edge list of the bottom-right 16-vertex cubic graph `H₂` in Figure 5 (``). -/
@[expose] def exH2Edges : List (Fin 16 × Fin 16) :=
  [(0, 1), (0, 2), (0, 4), (1, 13), (1, 14), (2, 3), (2, 7), (3, 4), (3, 5), (4, 12), (5, 6),
   (5, 11), (6, 7), (6, 14), (7, 8), (8, 9), (8, 11), (9, 10), (9, 13), (10, 11), (10, 15),
   (12, 13), (12, 15), (14, 15)]

/-- Symmetric boolean edge-list membership test on `Fin 16`. -/
@[expose] def edgeListAdj (es : List (Fin 16 × Fin 16)) (u v : Fin 16) : Bool :=
  es.any fun e ↦ (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)

private lemma edgeListAdj_symm (es : List (Fin 16 × Fin 16)) (u v : Fin 16) :
    edgeListAdj es u v = edgeListAdj es v u := by
  simp only [edgeListAdj]; congr 1; ext e; exact Bool.or_comm _ _

/-- Top-left 16-vertex cubic graph `G₁` of Figure 5 (``, `eg1.eps`), with
distinguished replaceable vertex `t₁ = 12` and neighbors `t₂ = 11, t₃ = 13, t₄ = 14`. -/
@[expose] def exG1 : SimpleGraph (Fin 16) where
  Adj u v := edgeListAdj exG1Edges u v = true
  symm := ⟨fun u v h ↦ by rwa [edgeListAdj_symm] at h⟩
  loopless := ⟨by intro u; revert u; decide⟩

/-- Definitional expansion of `exG1.Adj`. -/
theorem exG1_def (u v : Fin 16) : exG1.Adj u v = (edgeListAdj exG1Edges u v = true) := rfl

/-- Decidable adjacency instance for `exG1`. -/
instance instDecidableRelExG1Adj : DecidableRel exG1.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (edgeListAdj exG1Edges u v = true))

/-- Characterization of `exG1.Adj`. -/
@[simp, grind =]
theorem exG1_adj (u v : Fin 16) : exG1.Adj u v ↔ edgeListAdj exG1Edges u v = true := Iff.rfl

/-- Top-right 16-vertex cubic graph `G₂` of Figure 5 (``, `eg1.eps`), with
distinguished replaceable vertex `u₁ = 12` and neighbors `u₂ = 14, u₃ = 13, u₄ = 11`. -/
@[expose] def exG2 : SimpleGraph (Fin 16) where
  Adj u v := edgeListAdj exG2Edges u v = true
  symm := ⟨fun u v h ↦ by rwa [edgeListAdj_symm] at h⟩
  loopless := ⟨by intro u; revert u; decide⟩

/-- Definitional expansion of `exG2.Adj`. -/
theorem exG2_def (u v : Fin 16) : exG2.Adj u v = (edgeListAdj exG2Edges u v = true) := rfl

/-- Decidable adjacency instance for `exG2`. -/
instance instDecidableRelExG2Adj : DecidableRel exG2.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (edgeListAdj exG2Edges u v = true))

/-- Characterization of `exG2.Adj`. -/
@[simp, grind =]
theorem exG2_adj (u v : Fin 16) : exG2.Adj u v ↔ edgeListAdj exG2Edges u v = true := Iff.rfl

/-- Bottom-left 16-vertex cubic graph `H₁` of Figure 5 (``, `eg1.eps`), with
distinguished replaceable vertex `v₁ = 0` and neighbors `v₂ = 5, v₃ = 4, v₄ = 1`. -/
@[expose] def exH1 : SimpleGraph (Fin 16) where
  Adj u v := edgeListAdj exH1Edges u v = true
  symm := ⟨fun u v h ↦ by rwa [edgeListAdj_symm] at h⟩
  loopless := ⟨by intro u; revert u; decide⟩

/-- Definitional expansion of `exH1.Adj`. -/
theorem exH1_def (u v : Fin 16) : exH1.Adj u v = (edgeListAdj exH1Edges u v = true) := rfl

/-- Decidable adjacency instance for `exH1`. -/
instance instDecidableRelExH1Adj : DecidableRel exH1.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (edgeListAdj exH1Edges u v = true))

/-- Characterization of `exH1.Adj`. -/
@[simp, grind =]
theorem exH1_adj (u v : Fin 16) : exH1.Adj u v ↔ edgeListAdj exH1Edges u v = true := Iff.rfl

/-- Bottom-right 16-vertex cubic graph `H₂` of Figure 5 (``, `eg1.eps`), with
distinguished replaceable vertex `w₁ = 0` and neighbors `w₂ = 2, w₃ = 4, w₄ = 1`. -/
@[expose] def exH2 : SimpleGraph (Fin 16) where
  Adj u v := edgeListAdj exH2Edges u v = true
  symm := ⟨fun u v h ↦ by rwa [edgeListAdj_symm] at h⟩
  loopless := ⟨by intro u; revert u; decide⟩

/-- Definitional expansion of `exH2.Adj`. -/
theorem exH2_def (u v : Fin 16) : exH2.Adj u v = (edgeListAdj exH2Edges u v = true) := rfl

/-- Decidable adjacency instance for `exH2`. -/
instance instDecidableRelExH2Adj : DecidableRel exH2.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (edgeListAdj exH2Edges u v = true))

/-- Characterization of `exH2.Adj`. -/
@[simp, grind =]
theorem exH2_adj (u v : Fin 16) : exH2.Adj u v ↔ edgeListAdj exH2Edges u v = true := Iff.rfl

/-! ### 2. Regularity, Connectedness, and Neighborhood Bijections -/

private lemma connected_of_parent_tree {V : Type*} (G : SimpleGraph V) (r : V) (par : V → V)
    (N : ℕ) (hstep : ∀ v : V, par v = v ∨ G.Adj v (par v)) (hroot : ∀ v : V, par^[N] v = r) :
    G.Connected := by
  have hreach_iter : ∀ (n : ℕ) (v : V), G.Reachable v (par^[n] v) := by
    intro n
    induction n with
    | zero => exact fun v ↦ .refl v
    | succ n ih =>
      intro v
      rw [Function.iterate_succ_apply]
      rcases hstep v with hfix | hadj
      · rw [hfix]; exact ih v
      · exact hadj.reachable.trans (ih (par v))
  refine { preconnected := fun u v ↦ ?_, nonempty := ⟨r⟩ }
  exact (hroot u ▸ hreach_iter N u).trans (hroot v ▸ hreach_iter N v).symm

/-- `exG1` is connected. -/
theorem exG1_connected : exG1.Connected :=
  connected_of_parent_tree exG1 0
    ![0, 0, 0, 1, 3, 8, 5, 10, 0, 8, 2, 10, 14, 14, 15, 1] 16 (by decide) (by decide)

/-- `exG2` is connected. -/
theorem exG2_connected : exG2.Connected :=
  connected_of_parent_tree exG2 0
    ![0, 0, 1, 0, 2, 6, 0, 3, 5, 15, 3, 10, 14, 14, 15, 1] 16 (by decide) (by decide)

/-- `exH1` is connected. -/
theorem exH1_connected : exH1.Connected :=
  connected_of_parent_tree exH1 0
    ![0, 0, 14, 6, 0, 0, 1, 4, 6, 1, 11, 7, 9, 14, 5, 4] 16 (by decide) (by decide)

/-- `exH2` is connected. -/
theorem exH2_connected : exH2.Connected :=
  connected_of_parent_tree exH2 0
    ![0, 0, 0, 2, 0, 3, 14, 2, 7, 13, 9, 5, 4, 1, 1, 14] 16 (by decide) (by decide)

/-- `exG1` is 3-regular. -/
theorem exG1_isRegular : exG1.IsRegularOfDegree 3 := by intro v; revert v; decide

/-- `exG2` is 3-regular. -/
theorem exG2_isRegular : exG2.IsRegularOfDegree 3 := by intro v; revert v; decide

/-- `exH1` is 3-regular. -/
theorem exH1_isRegular : exH1.IsRegularOfDegree 3 := by intro v; revert v; decide

/-- `exH2` is 3-regular. -/
theorem exH2_isRegular : exH2.IsRegularOfDegree 3 := by intro v; revert v; decide

/-- Neighborhood bijection `g : N_{G₁}(12) ≃ N_{G₂}(12)` mapping `11 ↦ 14, 13 ↦ 13, 14 ↦ 11`
(`g(t_i) = u_i` for `i = 2, 3, 4` in Section 3 Example L170). -/
@[expose] def exGEquiv : exG1.neighborSet 12 ≃ exG2.neighborSet 12 where
  toFun x :=
    if x.1 = 11 then ⟨14, show exG2.Adj 12 14 by decide⟩
    else if x.1 = 13 then ⟨13, show exG2.Adj 12 13 by decide⟩
    else ⟨11, show exG2.Adj 12 11 by decide⟩
  invFun y :=
    if y.1 = 14 then ⟨11, show exG1.Adj 12 11 by decide⟩
    else if y.1 = 13 then ⟨13, show exG1.Adj 12 13 by decide⟩
    else ⟨14, show exG1.Adj 12 14 by decide⟩
  left_inv := by rintro ⟨x, hx⟩; revert hx; fin_cases x <;> decide
  right_inv := by rintro ⟨y, hy⟩; revert hy; fin_cases y <;> decide

/-- Neighborhood bijection `h : N_{H₁}(0) ≃ N_{H₂}(0)` mapping `5 ↦ 2, 4 ↦ 4, 1 ↦ 1`
(`h(v_i) = w_i` for `i = 2, 3, 4` in Section 3 Example L170). -/
@[expose] def exHEquiv : exH1.neighborSet 0 ≃ exH2.neighborSet 0 where
  toFun x :=
    if x.1 = 5 then ⟨2, show exH2.Adj 0 2 by decide⟩
    else if x.1 = 4 then ⟨4, show exH2.Adj 0 4 by decide⟩
    else ⟨1, show exH2.Adj 0 1 by decide⟩
  invFun y :=
    if y.1 = 2 then ⟨5, show exH1.Adj 0 5 by decide⟩
    else if y.1 = 4 then ⟨4, show exH1.Adj 0 4 by decide⟩
    else ⟨1, show exH1.Adj 0 1 by decide⟩
  left_inv := by rintro ⟨x, hx⟩; revert hx; fin_cases x <;> decide
  right_inv := by rintro ⟨y, hy⟩; revert hy; fin_cases y <;> decide

/-- Composition matching bijection `f : N_{G₁}(12) ≃ N_{H₁}(0)` mapping `11 ↦ 5, 13 ↦ 4, 14 ↦ 1`
(`f(t_i) = v_i` for `i = 2, 3, 4` in Section 3 Example L170). -/
@[expose] def exFEquiv : exG1.neighborSet 12 ≃ exH1.neighborSet 0 where
  toFun x :=
    if x.1 = 11 then ⟨5, show exH1.Adj 0 5 by decide⟩
    else if x.1 = 13 then ⟨4, show exH1.Adj 0 4 by decide⟩
    else ⟨1, show exH1.Adj 0 1 by decide⟩
  invFun y :=
    if y.1 = 5 then ⟨11, show exG1.Adj 12 11 by decide⟩
    else if y.1 = 4 then ⟨13, show exG1.Adj 12 13 by decide⟩
    else ⟨14, show exG1.Adj 12 14 by decide⟩
  left_inv := by rintro ⟨x, hx⟩; revert hx; fin_cases x <;> decide
  right_inv := by rintro ⟨y, hy⟩; revert hy; fin_cases y <;> decide

/-! ### 3. Half-Integer Orthogonal Intertwiners and Replaceable Vertices -/

/-- Twice the Godsil–McKay orthogonal intertwiner `2 Q_G ∈ M_{16}(ℤ)` between `exG1` and
`exG2`. -/
@[expose] def twoQG : Matrix (Fin 16) (Fin 16) ℤ :=
  Matrix.of fun i j ↦
    match i.1 with
    | 0 => if j = 0 then 2 else 0
    | 1 => if j = 2 then 1 else if j = 4 then -1 else if j = 7 ∨ j = 8 then 1 else 0
    | 2 => if j = 9 then 2 else 0
    | 3 => if j = 1 then 2 else 0
    | 4 => if j = 2 then -1 else if j = 4 ∨ j = 7 ∨ j = 8 then 1 else 0
    | 5 => if j = 5 then 2 else 0
    | 6 => if j = 7 then -1 else if j = 2 ∨ j = 4 ∨ j = 8 then 1 else 0
    | 7 => if j = 3 then 2 else 0
    | 8 => if j = 6 then 2 else 0
    | 9 => if j = 8 then -1 else if j = 2 ∨ j = 4 ∨ j = 7 then 1 else 0
    | 10 => if j = 15 then 2 else 0
    | 11 => if j = 14 then 2 else 0
    | 12 => if j = 12 then 2 else 0
    | 13 => if j = 13 then 2 else 0
    | 14 => if j = 11 then 2 else 0
    | _ => if j = 10 then 2 else 0

/-- Twice the Godsil–McKay orthogonal intertwiner `2 Q_H ∈ M_{16}(ℤ)` between `exH1` and
`exH2`. -/
@[expose] def twoQH : Matrix (Fin 16) (Fin 16) ℤ :=
  Matrix.of fun i j ↦
    match i.1 with
    | 0 => if j = 0 then 2 else 0
    | 1 => if j = 1 then 2 else 0
    | 2 => if j = 5 then 2 else 0
    | 3 => if j = 12 then -1 else if j = 7 ∨ j = 14 ∨ j = 15 then 1 else 0
    | 4 => if j = 4 then 2 else 0
    | 5 => if j = 8 then -1 else if j = 2 ∨ j = 3 ∨ j = 11 then 1 else 0
    | 6 => if j = 11 then -1 else if j = 2 ∨ j = 3 ∨ j = 8 then 1 else 0
    | 7 => if j = 7 then -1 else if j = 12 ∨ j = 14 ∨ j = 15 then 1 else 0
    | 8 => if j = 13 then 2 else 0
    | 9 => if j = 15 then -1 else if j = 7 ∨ j = 12 ∨ j = 14 then 1 else 0
    | 10 => if j = 3 then -1 else if j = 2 ∨ j = 8 ∨ j = 11 then 1 else 0
    | 11 => if j = 10 then 2 else 0
    | 12 => if j = 14 then -1 else if j = 7 ∨ j = 12 ∨ j = 15 then 1 else 0
    | 13 => if j = 9 then 2 else 0
    | 14 => if j = 6 then 2 else 0
    | _ => if j = 2 then -1 else if j = 3 ∨ j = 8 ∨ j = 11 then 1 else 0

private lemma areReplaceableVerticesWith_of_twoQ {n : ℕ}
    {G₁ G₂ : SimpleGraph (Fin n)} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {u v : Fin n} {g : G₁.neighborSet u ≃ G₂.neighborSet v}
    (M : Matrix (Fin n) (Fin n) ℤ)
    (hMTM : Mᵀ * M = (4 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ))
    (hMMT : M * Mᵀ = (4 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ))
    (hinter : M * G₁.adjMatrix ℤ = G₂.adjMatrix ℤ * M)
    (hcol : ∀ a : G₁.neighborSet u, ∀ w : Fin n, M w a.1 = if w = (g a).1 then 2 else 0) :
    AreReplaceableVerticesWith G₁ G₂ u v g := by
  rw [areReplaceableVerticesWith_iff]
  let φ := (Int.castRingHom ℝ).mapMatrix (m := Fin n)
  let MR : Matrix (Fin n) (Fin n) ℝ := φ M
  let Q : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • MR
  have hcast_adj : ∀ H : SimpleGraph (Fin n), ∀ [DecidableRel H.Adj],
      φ (H.adjMatrix ℤ) = H.adjMatrix ℝ := fun H _ ↦ by
    ext i j; simp only [φ, RingHom.mapMatrix_apply, Matrix.map_apply, adjMatrix_apply]
    split_ifs <;> simp
  have ht : φ Mᵀ = MRᵀ := by ext i j; rfl
  have hrhs : φ ((4 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) =
      (4 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    simp only [φ, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Int.coe_castRingHom]
    split_ifs <;> norm_num
  have hQTQ : Qᵀ * Q = 1 := by
    have h1 : MRᵀ * MR = (4 : ℝ) • 1 := by
      have hmap := congrArg φ hMTM
      rwa [map_mul, ht, hrhs] at hmap
    simp only [Q, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, h1, smul_smul]
    norm_num
  have hQQT : Q * Qᵀ = 1 := by
    have h1 : MR * MRᵀ = (4 : ℝ) • 1 := by
      have hmap := congrArg φ hMMT
      rwa [map_mul, ht, hrhs] at hmap
    simp only [Q, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, h1, smul_smul]
    norm_num
  have hQinter : Q * G₁.adjMatrix ℝ = G₂.adjMatrix ℝ * Q := by
    have h1 : MR * G₁.adjMatrix ℝ = G₂.adjMatrix ℝ * MR := by
      have hmap := congrArg φ hinter
      rwa [map_mul, map_mul, hcast_adj G₁, hcast_adj G₂] at hmap
    simp only [Q, Matrix.smul_mul, Matrix.mul_smul, h1]
  refine areRemovalCospectralWith_of_orthogonal_intertwiner Q hQTQ hQQT hQinter fun a w ↦ ?_
  simp only [Q, MR, φ, RingHom.mapMatrix_apply, Matrix.smul_apply, Matrix.map_apply,
    Int.coe_castRingHom, hcol a w]
  split_ifs <;> norm_num

/-- Vertices `12` of `exG1` and `12` of `exG2` are replaceable along `exGEquiv`
(``). -/
theorem exG_areReplaceableVerticesWith :
    AreReplaceableVerticesWith exG1 exG2 12 12 exGEquiv :=
  areReplaceableVerticesWith_of_twoQ twoQG
    (by ext i j; revert i j; decide)
    (by ext i j; revert i j; decide)
    (by ext i j; revert i j; decide)
    (by rintro ⟨x, hx⟩ w; revert hx w; fin_cases x <;> decide)

/-- Vertices `0` of `exH1` and `0` of `exH2` are replaceable along `exHEquiv` (``). -/
theorem exH_areReplaceableVerticesWith :
    AreReplaceableVerticesWith exH1 exH2 0 0 exHEquiv :=
  areReplaceableVerticesWith_of_twoQ twoQH
    (by ext i j; revert i j; decide)
    (by ext i j; revert i j; decide)
    (by ext i j; revert i j; decide)
    (by rintro ⟨x, hx⟩ w; revert hx w; fin_cases x <;> decide)

/-- Vertices `12` of `exG1` and `12` of `exG2` are replaceable (``). -/
theorem exG_areReplaceableVertices : AreReplaceableVertices exG1 exG2 12 12 :=
  (areReplaceableVertices_iff exG1 exG2 12 12).mpr ⟨exGEquiv, exG_areReplaceableVerticesWith⟩

/-- Vertices `0` of `exH1` and `0` of `exH2` are replaceable (``). -/
theorem exH_areReplaceableVertices : AreReplaceableVertices exH1 exH2 0 0 :=
  (areReplaceableVertices_iff exH1 exH2 0 0).mpr ⟨exHEquiv, exH_areReplaceableVerticesWith⟩

/-- `exG1` and `exG2` are cospectral (``). -/
theorem exG_areCospectral : exG1.AreCospectral exG2 :=
  exG_areReplaceableVerticesWith.areCospectral

/-- `exH1` and `exH2` are cospectral (``). -/
theorem exH_areCospectral : exH1.AreCospectral exH2 :=
  exH_areReplaceableVerticesWith.areCospectral

/-! ### 4. Closed 5-Walk Invariant and Non-Isomorphism -/

private lemma iso_adjMatrix_pow_apply {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    ∀ (k : ℕ) (u v : V), ((G.adjMatrix ℕ) ^ k) u v = ((H.adjMatrix ℕ) ^ k) (e u) (e v)
  | 0, u, v => by simp [Matrix.one_apply, e.injective.eq_iff]
  | k + 1, u, v => by
      rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
      rw [← Equiv.sum_comp e.toEquiv
        (fun w ↦ H.adjMatrix ℕ (e u) w * ((H.adjMatrix ℕ) ^ k) w (e v))]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hadj : G.adjMatrix ℕ u w = H.adjMatrix ℕ (e u) (e w) := by
        simp [adjMatrix_apply, e.map_adj_iff]
      rw [hadj, iso_adjMatrix_pow_apply e k w v]; rfl

private lemma iso_card_closedWalk5_eq {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (m : ℕ) :
    (Finset.univ.filter fun v : V ↦ ((G.adjMatrix ℕ) ^ 5) v v = m).card =
      (Finset.univ.filter fun w : W ↦ ((H.adjMatrix ℕ) ^ 5) w w = m).card :=
  Finset.card_equiv e.toEquiv fun v ↦ by
    simp [Finset.mem_filter, iso_adjMatrix_pow_apply e 5 v v]

private def dfsWalkCount {n : ℕ} (nbrs : Fin n → List (Fin n)) (target : Fin n) :
    ℕ → Fin n → ℕ
  | 0, u => if u == target then 1 else 0
  | k + 1, u => (nbrs u).foldr (fun w acc ↦ dfsWalkCount nbrs target k w + acc) 0

private lemma foldr_add_eq_sum_filter {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (f : Fin n → ℕ) (u : Fin n) :
    ((List.finRange n).filter fun w ↦ decide (G.Adj u w)).foldr (fun w acc ↦ f w + acc) 0 =
      ∑ w : Fin n, G.adjMatrix ℕ u w * f w := by
  have h1 : ((List.finRange n).filter fun w ↦ decide (G.Adj u w)).foldr
      (fun w acc ↦ f w + acc) 0 =
      (((List.finRange n).filter fun w ↦ decide (G.Adj u w)).map f).sum := by
    induction (List.finRange n).filter fun w ↦ decide (G.Adj u w) with
    | nil => rfl
    | cons a l ih => simp [ih]
  rw [h1]
  have hnodup : ((List.finRange n).filter fun w ↦ decide (G.Adj u w)).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.sum_toFinset f hnodup]
  have hset : ((List.finRange n).filter fun w ↦ decide (G.Adj u w)).toFinset =
      Finset.univ.filter (G.Adj u) := by
    ext w; simp
  rw [hset, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [adjMatrix_apply]; split_ifs <;> simp

private lemma dfsWalkCount_eq_adjMatrix_pow {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v : Fin n) :
    ∀ (k : ℕ) (u : Fin n),
      dfsWalkCount (fun x ↦ (List.finRange n).filter fun w ↦ decide (G.Adj x w)) v k u =
        ((G.adjMatrix ℕ) ^ k) u v
  | 0, u => by simp [dfsWalkCount, Matrix.one_apply]
  | k + 1, u => by
      simp only [dfsWalkCount]
      rw [foldr_add_eq_sum_filter (G := G), pow_succ', Matrix.mul_apply]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [dfsWalkCount_eq_adjMatrix_pow G v k w]

private def diag5CountFin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (m : ℕ) : ℕ :=
  let nbrs : Fin n → List (Fin n) :=
    fun x ↦ (List.finRange n).filter fun w ↦ decide (G.Adj x w)
  (List.finRange n).countP fun v ↦ dfsWalkCount nbrs v 5 v == m

private lemma diag5CountFin_eq_card_filter {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (m : ℕ) :
    diag5CountFin G m =
      (Finset.univ.filter fun v : Fin n ↦ ((G.adjMatrix ℕ) ^ 5) v v = m).card := by
  simp only [diag5CountFin, List.countP_eq_length_filter]
  have hnodup : ((List.finRange n).filter fun v ↦
      dfsWalkCount (fun x ↦ (List.finRange n).filter fun w ↦ decide (G.Adj x w)) v 5 v ==
        m).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1; ext v
  simp [dfsWalkCount_eq_adjMatrix_pow G v 5 v]

/-- `exG1` and `exG2` are non-isomorphic (``). -/
theorem exG_not_iso : IsEmpty (exG1 ≃g exG2) :=
  ⟨fun e ↦ by
    have hinv := iso_card_closedWalk5_eq e 0
    rw [← diag5CountFin_eq_card_filter, ← diag5CountFin_eq_card_filter] at hinv
    have h1 : diag5CountFin exG1 0 = 1 := by decide
    have h2 : diag5CountFin exG2 0 = 0 := by decide
    omega⟩

/-- `exH1` and `exH2` are non-isomorphic (``). -/
theorem exH_not_iso : IsEmpty (exH1 ≃g exH2) :=
  ⟨fun e ↦ by
    have hinv := iso_card_closedWalk5_eq e 4
    rw [← diag5CountFin_eq_card_filter, ← diag5CountFin_eq_card_filter] at hinv
    have h1 : diag5CountFin exH1 4 = 3 := by decide
    have h2 : diag5CountFin exH2 4 = 5 := by decide
    omega⟩

/-! ### 5. Four Order-30 Cubic Compositions (`Fig6`) -/

/-- First 30-vertex cubic composition `((G₁ ∘ H₁), t₁, v₁, f)` in Figure 6
(``, `eg2.eps`). -/
@[expose] def comp11 :
    SimpleGraph (↥({(12 : Fin 16)} : Set (Fin 16))ᶜ ⊕ ↥({(0 : Fin 16)} : Set (Fin 16))ᶜ) :=
  vertexComp exG1 exH1 12 0 exFEquiv

/-- Second 30-vertex cubic composition `((G₂ ∘ H₁), u₁, v₁, f ∘ g⁻¹)` in Figure 6
(``, `eg2.eps`). -/
@[expose] def comp21 :
    SimpleGraph (↥({(12 : Fin 16)} : Set (Fin 16))ᶜ ⊕ ↥({(0 : Fin 16)} : Set (Fin 16))ᶜ) :=
  vertexComp exG2 exH1 12 0 (exGEquiv.symm.trans exFEquiv)

/-- Third 30-vertex cubic composition `((G₁ ∘ H₂), t₁, w₁, h ∘ f)` in Figure 6
(``, `eg2.eps`). -/
@[expose] def comp12 :
    SimpleGraph (↥({(12 : Fin 16)} : Set (Fin 16))ᶜ ⊕ ↥({(0 : Fin 16)} : Set (Fin 16))ᶜ) :=
  vertexComp exG1 exH2 12 0 (exFEquiv.trans exHEquiv)

/-- Fourth 30-vertex cubic composition `((G₂ ∘ H₂), u₁, w₁, h ∘ f ∘ g⁻¹)` in Figure 6
(``, `eg2.eps`). -/
@[expose] def comp22 :
    SimpleGraph (↥({(12 : Fin 16)} : Set (Fin 16))ᶜ ⊕ ↥({(0 : Fin 16)} : Set (Fin 16))ᶜ) :=
  vertexComp exG2 exH2 12 0 ((exGEquiv.symm.trans exFEquiv).trans exHEquiv)

/-- Decidable adjacency instance for `comp11`. -/
instance instDecidableRelComp11Adj : DecidableRel comp11.Adj :=
  instDecidableRelVertexCompAdj exG1 exH1 12 0 exFEquiv

/-- Decidable adjacency instance for `comp21`. -/
instance instDecidableRelComp21Adj : DecidableRel comp21.Adj :=
  instDecidableRelVertexCompAdj exG2 exH1 12 0 (exGEquiv.symm.trans exFEquiv)

/-- Decidable adjacency instance for `comp12`. -/
instance instDecidableRelComp12Adj : DecidableRel comp12.Adj :=
  instDecidableRelVertexCompAdj exG1 exH2 12 0 (exFEquiv.trans exHEquiv)

/-- Decidable adjacency instance for `comp22`. -/
instance instDecidableRelComp22Adj : DecidableRel comp22.Adj :=
  instDecidableRelVertexCompAdj exG2 exH2 12 0 ((exGEquiv.symm.trans exFEquiv).trans exHEquiv)

/-- Common vertex count `30` of the Figure 6 vertex compositions (``). -/
theorem card_compVerts :
    Fintype.card (↥({(12 : Fin 16)} : Set (Fin 16))ᶜ ⊕ ↥({(0 : Fin 16)} : Set (Fin 16))ᶜ) =
      30 := by
  have h := card_vertexComp (12 : Fin 16) (0 : Fin 16)
  simp only [Fintype.card_fin] at h; omega

/-- `comp11` has `30` vertices. -/
theorem card_comp11 :
    Fintype.card (↥({(12 : Fin 16)} : Set (Fin 16))ᶜ ⊕ ↥({(0 : Fin 16)} : Set (Fin 16))ᶜ) = 30 :=
  card_compVerts

/-- `comp21` has `30` vertices. -/
theorem card_comp21 :
    Fintype.card (↥({(12 : Fin 16)} : Set (Fin 16))ᶜ ⊕ ↥({(0 : Fin 16)} : Set (Fin 16))ᶜ) = 30 :=
  card_compVerts

/-- `comp12` has `30` vertices. -/
theorem card_comp12 :
    Fintype.card (↥({(12 : Fin 16)} : Set (Fin 16))ᶜ ⊕ ↥({(0 : Fin 16)} : Set (Fin 16))ᶜ) = 30 :=
  card_compVerts

/-- `comp22` has `30` vertices. -/
theorem card_comp22 :
    Fintype.card (↥({(12 : Fin 16)} : Set (Fin 16))ᶜ ⊕ ↥({(0 : Fin 16)} : Set (Fin 16))ᶜ) = 30 :=
  card_compVerts

/-- `comp11` is 3-regular. -/
theorem comp11_isRegular : comp11.IsRegularOfDegree 3 :=
  isRegularOfDegree_vertexComp exG1_isRegular exH1_isRegular 12 0 exFEquiv

/-- `comp21` is 3-regular. -/
theorem comp21_isRegular : comp21.IsRegularOfDegree 3 :=
  isRegularOfDegree_vertexComp exG2_isRegular exH1_isRegular 12 0 (exGEquiv.symm.trans exFEquiv)

/-- `comp12` is 3-regular. -/
theorem comp12_isRegular : comp12.IsRegularOfDegree 3 :=
  isRegularOfDegree_vertexComp exG1_isRegular exH2_isRegular 12 0 (exFEquiv.trans exHEquiv)

/-- `comp22` is 3-regular. -/
theorem comp22_isRegular : comp22.IsRegularOfDegree 3 :=
  isRegularOfDegree_vertexComp exG2_isRegular exH2_isRegular 12 0
    ((exGEquiv.symm.trans exFEquiv).trans exHEquiv)

private lemma preconnected_induce_compl_zero {H : SimpleGraph (Fin 16)}
    (par : Fin 16 → Fin 16) (hp_ne : ∀ v : Fin 16, v ≠ 0 → par v ≠ 0)
    (hstep : ∀ v : Fin 16, v = 0 ∨ par v = v ∨ H.Adj v (par v))
    (hroot : ∀ v : Fin 16, v = 0 ∨ par^[15] v = 1) :
    (H.induce ({(0 : Fin 16)} : Set (Fin 16))ᶜ).Preconnected := by
  let par' : ↥({(0 : Fin 16)} : Set (Fin 16))ᶜ → ↥({(0 : Fin 16)} : Set (Fin 16))ᶜ :=
    fun ⟨v, hv⟩ ↦ ⟨par v, hp_ne v hv⟩
  have hval_iter : ∀ (n : ℕ) (x : ↥({(0 : Fin 16)} : Set (Fin 16))ᶜ),
      (par'^[n] x).1 = par^[n] x.1 := by
    intro n
    induction n with
    | zero => exact fun _ ↦ rfl
    | succ n ih => intro x; simp [Function.iterate_succ_apply, ih (par' x), par']
  refine (connected_of_parent_tree (H.induce ({(0 : Fin 16)} : Set (Fin 16))ᶜ)
    ⟨1, by decide⟩ par' 15 (fun ⟨v, hv⟩ ↦ ?_) (fun x ↦ ?_)).preconnected
  · rcases hstep v with rfl | hfix | hadj
    · exact (hv rfl).elim
    · exact Or.inl (Subtype.ext hfix)
    · exact Or.inr hadj
  · rcases hroot x.1 with h0 | h1
    · exact (x.2 h0).elim
    · exact Subtype.ext ((hval_iter 15 x).trans h1)

private lemma exH1_induce_compl_preconnected :
    (exH1.induce ({(0 : Fin 16)} : Set (Fin 16))ᶜ).Preconnected :=
  preconnected_induce_compl_zero
    ![0, 1, 3, 6, 7, 15, 1, 9, 6, 1, 2, 8, 9, 12, 2, 3]
    (by decide) (by decide) (by decide)

private lemma exH2_induce_compl_preconnected :
    (exH2.induce ({(0 : Fin 16)} : Set (Fin 16))ᶜ).Preconnected :=
  preconnected_induce_compl_zero
    ![0, 1, 7, 4, 12, 6, 14, 6, 9, 13, 9, 8, 13, 1, 1, 14]
    (by decide) (by decide) (by decide)

/-- `comp11` is connected. -/
theorem comp11_connected : comp11.Connected :=
  vertexComp_connected_of_preconnected_right exG1_connected 12 0 exH1_induce_compl_preconnected
    exFEquiv ⟨11, show exG1.Adj 12 11 by decide⟩

/-- `comp21` is connected. -/
theorem comp21_connected : comp21.Connected :=
  vertexComp_connected_of_preconnected_right exG2_connected 12 0 exH1_induce_compl_preconnected
    (exGEquiv.symm.trans exFEquiv) ⟨14, show exG2.Adj 12 14 by decide⟩

/-- `comp12` is connected. -/
theorem comp12_connected : comp12.Connected :=
  vertexComp_connected_of_preconnected_right exG1_connected 12 0 exH2_induce_compl_preconnected
    (exFEquiv.trans exHEquiv) ⟨11, show exG1.Adj 12 11 by decide⟩

/-- `comp22` is connected. -/
theorem comp22_connected : comp22.Connected :=
  vertexComp_connected_of_preconnected_right exG2_connected 12 0 exH2_induce_compl_preconnected
    ((exGEquiv.symm.trans exFEquiv).trans exHEquiv) ⟨14, show exG2.Adj 12 14 by decide⟩

/-- `comp11` and `comp21` are cospectral (``). -/
theorem comp11_areCospectral_comp21 : comp11.AreCospectral comp21 :=
  exG_areReplaceableVerticesWith.vertexComp_areCospectral 0 exFEquiv

/-- `comp11` and `comp22` are cospectral (``). -/
theorem comp11_areCospectral_comp22 : comp11.AreCospectral comp22 :=
  exG_areReplaceableVerticesWith.vertexComp_areCospectral_two exH_areReplaceableVerticesWith
    exFEquiv

/-- `comp12` and `comp22` are cospectral (``). -/
theorem comp12_areCospectral_comp22 : comp12.AreCospectral comp22 := by
  have h := exG_areReplaceableVerticesWith.vertexComp_areCospectral 0
    (exFEquiv.trans exHEquiv)
  have heq : exGEquiv.symm.trans (exFEquiv.trans exHEquiv) =
      (exGEquiv.symm.trans exFEquiv).trans exHEquiv := by ext x; rfl
  simpa [comp12, comp22, heq] using h

/-- `comp11` and `comp12` are cospectral (``). -/
theorem comp11_areCospectral_comp12 : comp11.AreCospectral comp12 :=
  comp11_areCospectral_comp22.trans comp12_areCospectral_comp22.symm

/-- `comp21` and `comp22` are cospectral (``). -/
theorem comp21_areCospectral_comp22 : comp21.AreCospectral comp22 :=
  comp11_areCospectral_comp21.symm.trans comp11_areCospectral_comp22

/-- `comp21` and `comp12` are cospectral (``). -/
theorem comp21_areCospectral_comp12 : comp21.AreCospectral comp12 :=
  comp21_areCospectral_comp22.trans comp12_areCospectral_comp22.symm

private abbrev CompVerts : Type :=
  ↥({(12 : Fin 16)} : Set (Fin 16))ᶜ ⊕ ↥({(0 : Fin 16)} : Set (Fin 16))ᶜ

private def fin30ToCompVerts (k : Fin 30) : CompVerts :=
  if hk1 : k.1 < 12 then
    .inl ⟨⟨k.1, by omega⟩, by intro h; have := congrArg Fin.val h; dsimp at this; omega⟩
  else if hk2 : k.1 < 15 then
    .inl ⟨⟨k.1 + 1, by omega⟩, by intro h; have := congrArg Fin.val h; dsimp at this; omega⟩
  else
    .inr ⟨⟨k.1 - 14, by omega⟩, by intro h; have := congrArg Fin.val h; dsimp at this; omega⟩

private def compVertsToFin30 : CompVerts → Fin 30
  | .inl x =>
      if hx : x.1.1 < 12 then ⟨x.1.1, by omega⟩
      else ⟨x.1.1 - 1, by have : x.1.1 ≠ 12 := fun e ↦ x.2 (Fin.ext e); omega⟩
  | .inr y => ⟨y.1.1 + 14, by have : y.1.1 ≠ 0 := fun e ↦ y.2 (Fin.ext e); omega⟩

private def fin30CompEquiv : Fin 30 ≃ CompVerts where
  toFun := fin30ToCompVerts
  invFun := compVertsToFin30
  left_inv k := by fin_cases k <;> rfl
  right_inv z := by
    rcases z with ⟨x, hx⟩ | ⟨y, hy⟩
    · revert hx; fin_cases x <;> intro hx <;> first | exact (hx rfl).elim | rfl
    · revert hy; fin_cases y <;> intro hy <;> first | exact (hy rfl).elim | rfl

private def fin30GraphOf (G : SimpleGraph CompVerts) : SimpleGraph (Fin 30) :=
  G.comap fin30CompEquiv

private instance instDecidableRelFin30GraphOfAdj (G : SimpleGraph CompVerts)
    [DecidableRel G.Adj] : DecidableRel (fin30GraphOf G).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (G.Adj (fin30CompEquiv i) (fin30CompEquiv j)))

private def fin30GraphIso (G : SimpleGraph CompVerts) : fin30GraphOf G ≃g G :=
  RelIso.mk fin30CompEquiv fun {_ _} ↦ Iff.rfl

private lemma comp_card_closedWalk5_eq (G : SimpleGraph CompVerts) [DecidableRel G.Adj] :
    (Finset.univ.filter fun v : CompVerts ↦ ((G.adjMatrix ℕ) ^ 5) v v = 4).card =
      diag5CountFin (fin30GraphOf G) 4 := by
  rw [diag5CountFin_eq_card_filter]
  exact (iso_card_closedWalk5_eq (fin30GraphIso G) 4).symm

private lemma comp_not_iso_of_diag5 {G H : SimpleGraph CompVerts}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hne : diag5CountFin (fin30GraphOf G) 4 ≠ diag5CountFin (fin30GraphOf H) 4) :
    IsEmpty (G ≃g H) :=
  ⟨fun e ↦ hne <| by
    rw [← comp_card_closedWalk5_eq G, ← comp_card_closedWalk5_eq H]
    exact iso_card_closedWalk5_eq e 4⟩

private lemma diag5_comp11 : diag5CountFin (fin30GraphOf comp11) 4 = 6 := by decide
private lemma diag5_comp21 : diag5CountFin (fin30GraphOf comp21) 4 = 7 := by decide
private lemma diag5_comp12 : diag5CountFin (fin30GraphOf comp12) 4 = 10 := by decide
private lemma diag5_comp22 : diag5CountFin (fin30GraphOf comp22) 4 = 11 := by decide

/-- `comp11` and `comp21` are non-isomorphic (``). -/
theorem comp11_not_iso_comp21 : IsEmpty (comp11 ≃g comp21) :=
  comp_not_iso_of_diag5 (by rw [diag5_comp11, diag5_comp21]; decide)

/-- `comp11` and `comp12` are non-isomorphic (``). -/
theorem comp11_not_iso_comp12 : IsEmpty (comp11 ≃g comp12) :=
  comp_not_iso_of_diag5 (by rw [diag5_comp11, diag5_comp12]; decide)

/-- `comp11` and `comp22` are non-isomorphic (``). -/
theorem comp11_not_iso_comp22 : IsEmpty (comp11 ≃g comp22) :=
  comp_not_iso_of_diag5 (by rw [diag5_comp11, diag5_comp22]; decide)

/-- `comp21` and `comp12` are non-isomorphic (``). -/
theorem comp21_not_iso_comp12 : IsEmpty (comp21 ≃g comp12) :=
  comp_not_iso_of_diag5 (by rw [diag5_comp21, diag5_comp12]; decide)

/-- `comp21` and `comp22` are non-isomorphic (``). -/
theorem comp21_not_iso_comp22 : IsEmpty (comp21 ≃g comp22) :=
  comp_not_iso_of_diag5 (by rw [diag5_comp21, diag5_comp22]; decide)

/-- `comp12` and `comp22` are non-isomorphic (``). -/
theorem comp12_not_iso_comp22 : IsEmpty (comp12 ≃g comp22) :=
  comp_not_iso_of_diag5 (by rw [diag5_comp12, diag5_comp22]; decide)

end Papers.arxiv_2110_04985
