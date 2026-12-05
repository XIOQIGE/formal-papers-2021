module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Lu, Qi Wu, "The rank of a signed graph
   in terms of girth", arXiv:2109.02830 (v1), https://arxiv.org/abs/2109.02830. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02830.Defs
public import Papers.arxiv_2109_02830.GraphFamilies
public import Papers.arxiv_2109_02830.RankFourCatalog

import PaperLib.Combinatorics.SimpleGraph.OddGirth
import PaperLib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Signed Graphs of Small Rank (Lemmas 2.4 and 2.5)

Formalizes the structural characterizations of signed simple graphs of rank $2$, $3$, and
bipartite rank $4$ from Section 2 of Yong Lu and Qi Wu, *"The rank of a signed graph in terms of
girth"* (`arXiv:2109.02830v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2109.02830».lemma_2_4_a`, `lemma_2_4_b`, `lemma_2_4`: connected rank-$2$
  (balanced complete bipartite) and rank-$3$ (signed complete tripartite) characterizations.
* `Papers.«arxiv-2109.02830».figure2_signedRank`, `figure2_isBipartite`,
  `figure2_hasNoIsolatedVertices`, `figure2_isMultipleFree`, `figure2_connected_iff`:
  verification of the $7$ reduced bipartite rank-$4$ signed graphs in Figure 2.
* `Papers.«arxiv-2109.02830».lemma_2_5`, `lemma_2_5_isolated_counterexample`: reduced bipartite
  rank-$4$ classification and necessity of non-isolated vertices ($C_4^- \sqcup K_1$).

## Source correspondence

* Lemma 2.4 (`\label{le:2.4}`, lines 146–154) and Lemma 2.5 (`\label{le:2.5}`, lines 159–162),
  `arXiv:2109.02830v1`. See `README.md` (`## Formalization Notes`) for the isolated-vertex note on
  Lemma 2.5.
-/

public section

namespace Papers.arxiv_2109_02830

open SimpleGraph

/-! ### 1. Matrix, Submatrix, and Bipartite Rank Helpers -/

private def sOfB (b : Bool) : ℤ := if b then 1 else -1
private def uOfB (b : Bool) : ℤˣ := if b then 1 else -1
private def bOfU (z : ℤˣ) : Bool := decide (z = 1)
private def aOfF (t : Fin 3) : ℤ := if t = 0 then 0 else if t = 1 then 1 else -1
private lemma sOfB_sq (b : Bool) : sOfB b * sOfB b = 1 := by cases b <;> decide
private lemma uOfB_coe (b : Bool) : (uOfB b : ℤ) = sOfB b := by cases b <;> rfl
private lemma sOfB_bOfU (z : ℤˣ) : (sOfB (bOfU z) : ℝ) = ((z : ℤ) : ℝ) := by
  rcases Int.units_eq_one_or z with rfl | rfl <;> norm_num [sOfB, bOfU]
private lemma unit_cast_sq (z : ℤˣ) : ((z : ℤ) : ℝ) ^ 2 = 1 := by
  rcases Int.units_eq_one_or z with rfl | rfl <;> norm_num
private lemma unit_cast_ne0 (z : ℤˣ) : ((z : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (Units.ne_zero z)
private lemma signedAdj_ne0 {V : Type*} {G : SimpleGraph V} {σ : Sym2 V → ℤˣ} {x y : V}
    (h : G.Adj x y) : signedAdjMatrix G σ x y ≠ 0 :=
  (signedAdjMatrix_apply_of_adj h).symm ▸ unit_cast_ne0 _
private lemma signedAdj_eq0_iff {V : Type*} (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) (x y : V) :
    signedAdjMatrix G σ x y = 0 ↔ ¬ G.Adj x y :=
  ⟨fun h had ↦ signedAdj_ne0 had h, signedAdjMatrix_apply_of_not_adj⟩
private lemma submat_le_rank {V : Type*} [Fintype V] (G : SimpleGraph V) (σ : Sym2 V → ℤˣ)
    {n : ℕ} (r c : Fin n → V) (hd : ((signedAdjMatrix G σ).submatrix r c).det ≠ 0) :
    n ≤ signedRank G σ := by
  rw [signedRank_def]; have h := Matrix.rank_submatrix_le (signedAdjMatrix G σ) r c
  rwa [Matrix.rank_of_det_ne_zero hd, Fintype.card_fin] at h
private lemma row_rank_le {V W : Type*} [Finite V] [Fintype W] (M : Matrix V W ℝ) {k : ℕ}
    (f : Fin k → V) (hs : Set.range M.row ⊆ Submodule.span ℝ (Set.range fun j ↦ M.row (f j))) :
    M.rank ≤ k := by
  classical
  rw [Matrix.rank_eq_finrank_span_row]
  exact (Submodule.finrank_mono (Submodule.span_le.mpr hs)).trans ((finrank_span_le_card _).trans
    ((Finset.card_le_card (fun _ hx ↦ by simp_all : (Set.range fun j : Fin k ↦
      M.row (f j)).toFinset ⊆ Finset.univ.image fun j : Fin k ↦ M.row (f j))).trans
      (Finset.card_image_le.trans (by simp))))
private lemma tri_det_ne0 {V : Type*} (G : SimpleGraph V) (σ : Sym2 V → ℤˣ) {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    ((signedAdjMatrix G σ).submatrix ![a, b, c] ![a, b, c]).det ≠ 0 := by
  have hm : ((signedAdjMatrix G σ).submatrix ![a, b, c] ![a, b, c]).det = 2 *
      ((σ s(a, b) : ℤ) : ℝ) * ((σ s(a, c) : ℤ) : ℝ) * ((σ s(b, c) : ℤ) : ℝ) := by
    rw [Matrix.det_fin_three]; simp [hab, hab.symm, hac, hac.symm, hbc, hbc.symm, Sym2.eq_swap]
    ring
  rw [hm]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (unit_cast_ne0 _))
    (unit_cast_ne0 _)) (unit_cast_ne0 _)
private lemma bip_mem_other {V : Type*} {G : SimpleGraph V} {X Y : Set V}
    (hBip : G.IsBipartiteWith X Y) (hc : X ∪ Y = Set.univ) {u v : V} (hu : u ∈ X)
    (huv : G.Adj u v) : v ∈ Y := (hc ▸ Set.mem_univ v).resolve_left fun hv ↦
  Set.disjoint_left.mp hBip.disjoint hv (hBip.mem_of_mem_adj hu huv)
private noncomputable def bipEquiv {V : Type*} {G : SimpleGraph V} {X Y : Set V}
    (hBip : G.IsBipartiteWith X Y) (hc : X ∪ Y = Set.univ) : X ⊕ Y ≃ V := by
  classical
  exact ⟨Sum.elim Subtype.val Subtype.val, fun v ↦ if hv : v ∈ X then Sum.inl ⟨v, hv⟩
    else Sum.inr ⟨v, (hc ▸ Set.mem_univ v).resolve_left hv⟩,
    fun x ↦ by rcases x with ⟨v, hv⟩ | ⟨v, hv⟩ <;> simp [hv, Set.disjoint_right.mp hBip.disjoint],
    fun v ↦ by by_cases hv : v ∈ X <;> simp [hv]⟩
private lemma signedRank_two_biadj {V : Type*} [Fintype V] (G : SimpleGraph V) (σ : Sym2 V → ℤˣ)
    {X Y : Set V} [Fintype Y] (hBip : G.IsBipartiteWith X Y) (hc : X ∪ Y = Set.univ) :
    signedRank G σ =
      2 * ((signedAdjMatrix G σ).submatrix (Subtype.val : X → V) (Subtype.val : Y → V)).rank := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let e₁ := bipEquiv hBip hc
  let B : Matrix X Y ℝ := (signedAdjMatrix G σ).submatrix Subtype.val Subtype.val
  have hsub : (signedAdjMatrix G σ).submatrix e₁ ((Equiv.sumComm Y X).trans e₁) =
      Matrix.fromBlocks B 0 0 B.transpose := by
    ext a b; rcases a with ⟨x, hx⟩ | ⟨y, hy⟩ <;> rcases b with ⟨y', hy'⟩ | ⟨x', hx'⟩
    · rfl
    · simpa [e₁, bipEquiv] using signedAdjMatrix_apply_of_not_adj fun h ↦
        Set.disjoint_left.mp hBip.disjoint hx' (hBip.mem_of_mem_adj hx h)
    · simpa [e₁, bipEquiv] using signedAdjMatrix_apply_of_not_adj fun h ↦
        Set.disjoint_right.mp hBip.disjoint hy' (hBip.mem_of_mem_adj' hy h.symm)
    · simpa [B, e₁, bipEquiv] using (isSymm_signedAdjMatrix G σ).apply x' y
  have hrk := (signedAdjMatrix G σ).rank_submatrix e₁ ((Equiv.sumComm Y X).trans e₁)
  rw [signedRank_def, ← hrk, hsub, Matrix.rank_fromBlocks_zero, Matrix.rank_transpose, two_mul]
private lemma isBip_cover {V : Type*} (G : SimpleGraph V) (hBip : G.IsBipartite) :
    ∃ X Y : Set V, G.IsBipartiteWith X Y ∧ X ∪ Y = Set.univ := by
  obtain ⟨X, Y, hXY⟩ := hBip.exists_isBipartiteWith
  refine ⟨X ∪ (X ∪ Y)ᶜ, Y, ⟨Set.disjoint_union_left.mpr ⟨hXY.disjoint,
    Set.disjoint_left.mpr fun _ hz hzy ↦ hz (Or.inr hzy)⟩, fun _ _ huv ↦ ?_⟩,
    Set.eq_univ_of_forall fun z ↦ by simp only [Set.mem_union, Set.mem_compl_iff]; tauto⟩
  rcases hXY.mem_of_adj huv with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
    [exact Or.inl ⟨Or.inl hu, hv⟩; exact Or.inr ⟨hu, Or.inl hv⟩]
private lemma conn_adj_of_ge2 {V : Type*} [Fintype V] (G : SimpleGraph V) (hConn : G.Connected)
    (hn : 2 ≤ Fintype.card V) (v : V) : ∃ w : V, G.Adj v w := by
  classical
  obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
  obtain ⟨w₀, hne⟩ : ∃ w₀ : V, v ≠ w₀ := if h : v = x then ⟨y, h ▸ hxy⟩ else ⟨x, h⟩
  obtain ⟨p⟩ := hConn v w₀
  cases p with | nil => exact absurd rfl hne | @cons _ b _ h _ => exact ⟨b, h⟩

/-! ### 2. Lemma 2.4(a): Connected Signed Graphs of Rank 2 -/

/-- **Lemma 2.4(a)** (`\label{le:2.4}`): a connected signed graph of order at least $2$ has
rank $2$ if and only if it is a balanced complete bipartite graph. -/
theorem lemma_2_4_a {V : Type*} [Fintype V] (G : SimpleGraph V) (σ : Sym2 V → ℤˣ)
    (hConn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    signedRank G σ = 2 ↔ IsCompleteBipartiteGraph G ∧ IsSignedBalanced G σ := by
  classical
  constructor
  · intro hrk
    have hnotri {a b c : V} (h1 : G.Adj a b) (h2 : G.Adj a c) : ¬ G.Adj b c := fun h3 ↦ by
      have := submat_le_rank G σ ![a, b, c] ![a, b, c] (tri_det_ne0 G σ h1 h2 h3); omega
    have hnop4 {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
        (hac : ¬ G.Adj a c) (had : ¬ G.Adj a d) (hbd : ¬ G.Adj b d) : False := by
      have hd : ((signedAdjMatrix G σ).submatrix ![a, b, c, d] ![a, b, c, d]).det =
          ((σ s(a, b) : ℤ) : ℝ) ^ 2 * ((σ s(c, d) : ℤ) : ℝ) ^ 2 := by
        rw [Matrix.det_fin_four]; simp [hab, hab.symm, hbc, hbc.symm, hcd, hcd.symm, hac,
          mt Adj.symm hac, had, mt Adj.symm had, hbd, mt Adj.symm hbd, Sym2.eq_swap]; ring
      have := submat_le_rank G σ ![a, b, c, d] ![a, b, c, d]
        (by rw [hd, unit_cast_sq, unit_cast_sq]; norm_num); omega
    obtain ⟨u₀⟩ := hConn.nonempty; obtain ⟨w₁, hw₁⟩ := conn_adj_of_ge2 G hConn hn u₀
    let V₁ : Set V := G.neighborSet w₁; let V₂ : Set V := G.neighborSet u₀
    have hdisj : Disjoint V₁ V₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ hnotri hw₁ h2 h1
    have hcomp : G.IsCompleteBetween V₁ V₂ := fun x hx y hy ↦ by_contra fun hxy ↦
      hnop4 hx.symm hw₁.symm hy (hnotri hx hw₁.symm) hxy (hnotri hw₁ hy)
    have hcov : V₁ ∪ V₂ = Set.univ := Set.eq_univ_of_forall fun z ↦ by
      obtain ⟨p⟩ := hConn u₀ z
      suffices ∀ {a b : V}, G.Walk a b → a ∈ V₁ ∪ V₂ → b ∈ V₁ ∪ V₂ from this p (Or.inl hw₁.symm)
      intro a b q ha; induction q with | nil => exact ha | @cons a b _ hab _ ih =>
        refine ih (ha.elim (fun h1 ↦ if hb : b ∈ V₂ then Or.inr hb else False.elim <|
          hnop4 hw₁ h1 hab (mt Adj.symm (hnotri h1 hw₁.symm)) hb (hnotri h1 · hab))
          (fun h2 ↦ if hb : b ∈ V₁ then Or.inl hb else False.elim <|
          hnop4 hw₁.symm h2 hab (mt Adj.symm (hnotri h2 hw₁)) hb (hnotri h2 · hab)))
    have hbip : G.IsBipartiteWith V₁ V₂ := ⟨hdisj, fun x y hxy ↦ by
      rcases hcov ▸ Set.mem_univ x with hx | hx <;> rcases hcov ▸ Set.mem_univ y with hy | hy
      exacts [absurd hxy (hnotri hx hy), Or.inl ⟨hx, hy⟩,
        Or.inr ⟨hx, hy⟩, absurd hxy (hnotri hx hy)]⟩
    refine ⟨(isCompleteBipartiteGraph_def G).mpr
      ⟨V₁, V₂, ⟨u₀, hw₁.symm⟩, ⟨w₁, hw₁⟩, hcov, hbip, hcomp⟩, ?_⟩
    rw [isSignedBalanced_iff_exists_coloring]
    refine ⟨fun v ↦ if v ∈ V₁ then σ s(v, w₁) else σ s(u₀, w₁) * σ s(u₀, v), fun x y hxy ↦ ?_⟩
    have hkey (a : V) (ha : a ∈ V₁) (b : V) (hb : b ∈ V₂) :
        σ s(a, b) = σ s(a, w₁) * (σ s(u₀, w₁) * σ s(u₀, b)) := by
      have hw₁a : G.Adj w₁ a := ha; have hu₀b : G.Adj u₀ b := hb
      by_cases hau : a = u₀; · simp [hau, ← mul_assoc]
      by_cases hbw : b = w₁; · simp [hbw]
      have hd4 : ((signedAdjMatrix G σ).submatrix ![a, b, u₀, w₁] ![a, b, u₀, w₁]).det =
          ((σ s(a, b) : ℤ) : ℝ) ^ 2 * ((σ s(u₀, w₁) : ℤ) : ℝ) ^ 2 +
          ((σ s(b, u₀) : ℤ) : ℝ) ^ 2 * ((σ s(w₁, a) : ℤ) : ℝ) ^ 2 - 2 * (((σ s(a, b) : ℤ) : ℝ) *
            ((σ s(b, u₀) : ℤ) : ℝ) * ((σ s(u₀, w₁) : ℤ) : ℝ) * ((σ s(w₁, a) : ℤ) : ℝ)) := by
        rw [Matrix.det_fin_four]; simp [hcomp ha hb, (hcomp ha hb).symm, hu₀b, hu₀b.symm, hw₁,
          hw₁.symm, hw₁a, hw₁a.symm, hnotri ha hw₁.symm, mt Adj.symm (hnotri ha hw₁.symm),
          hnotri hb hw₁, mt Adj.symm (hnotri hb hw₁), Sym2.eq_swap]; ring
      have hp : σ s(a, b) * (σ s(a, w₁) * (σ s(u₀, w₁) * σ s(u₀, b))) = 1 :=
        (Int.units_eq_one_or _).resolve_right fun h ↦ by
          have hc : ((σ s(a, b) : ℤ) : ℝ) * ((σ s(b, u₀) : ℤ) : ℝ) *
              ((σ s(u₀, w₁) : ℤ) : ℝ) * ((σ s(w₁, a) : ℤ) : ℝ) = -1 := by
            simpa [Sym2.eq_swap, mul_assoc, mul_left_comm, mul_comm] using
              congrArg (fun u : ℤˣ ↦ ((u : ℤ) : ℝ)) h
          have := submat_le_rank G σ ![a, b, u₀, w₁] ![a, b, u₀, w₁]
            (by rw [hd4, unit_cast_sq, unit_cast_sq, unit_cast_sq, unit_cast_sq, hc]; norm_num)
          omega
      rcases Int.units_eq_one_or (σ s(a, b)) with h1 | h1 <;>
        rcases Int.units_eq_one_or (σ s(a, w₁) * (σ s(u₀, w₁) * σ s(u₀, b))) with h2 | h2 <;>
        simp_all
    rcases hbip.mem_of_adj hxy with ⟨hx₁, hy₂⟩ | ⟨hx₂, hy₁⟩
    · simp only [hx₁, Set.disjoint_right.mp hdisj hy₂, ↓reduceIte]; exact hkey x hx₁ y hy₂
    · simp only [hy₁, Set.disjoint_right.mp hdisj hx₂, ↓reduceIte]
      rw [Sym2.eq_swap, hkey y hy₁ x hx₂]; ac_rfl
  · rintro ⟨hCB, hBal⟩
    obtain ⟨V₁, V₂, ⟨u₀, hu₀⟩, ⟨v₀, hv₀⟩, hcov, hbip, hcomp⟩ :=
      (isCompleteBipartiteGraph_def G).mp hCB
    obtain ⟨χ, hχ⟩ := (isSignedBalanced_iff_exists_coloring G σ).mp hBal
    have hsw : IsSwitchingEquiv G σ G (fun _ ↦ 1) := (isSwitchingEquiv_def G σ G _).mpr
      ⟨Iso.refl, χ, fun u v huv ↦ by rw [hχ huv]; simp [mul_assoc]⟩
    rw [hsw.signedRank_eq, signedRank_two_biadj G (fun _ ↦ 1) hbip hcov]
    let B : Matrix V₁ V₂ ℝ := (signedAdjMatrix G (fun _ ↦ 1)).submatrix Subtype.val Subtype.val
    have hB : B = Matrix.vecMulVec (fun _ : V₁ ↦ (1 : ℝ)) (fun _ : V₂ ↦ (1 : ℝ)) := by
      ext ⟨x, hx⟩ ⟨y, hy⟩; simp [B, Matrix.vecMulVec_apply, hcomp hx hy]
    have hge := Matrix.rank_submatrix_le B (fun _ : Fin 1 ↦ (⟨u₀, hu₀⟩ : V₁))
      (fun _ : Fin 1 ↦ (⟨v₀, hv₀⟩ : V₂))
    rw [Matrix.rank_of_det_ne_zero (by rw [Matrix.det_fin_one]; simp [B, hcomp hu₀ hv₀]),
      Fintype.card_fin] at hge
    exact congrArg (2 * ·) (le_antisymm (hB ▸ Matrix.rank_vecMulVec_le _ _) hge)

/-! ### 3. Lemma 2.4(b): Connected Signed Graphs of Rank 3 -/

private lemma odd_cycle_nonsing {m : ℕ} (hm : 3 ≤ m) (hodd : Odd m)
    (G : SimpleGraph (Fin m)) (σ : Sym2 (Fin m) → ℤˣ)
    (hadj : ∀ i j : Fin m, G.Adj i j ↔ (i.1 + 1) % m = j.1 ∨ (j.1 + 1) % m = i.1) :
    IsNonsingular G σ := by
  rw [isNonsingular_iff_ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
  rw [LinearMap.mem_ker] at hx; have hm0 : 0 < m := by omega
  let pt (t : ℕ) : Fin m := ⟨t % m, Nat.mod_lt _ hm0⟩
  let eS (t : ℕ) : ℝ := ((σ s(pt t, pt (t + 1)) : ℤ) : ℝ)
  have hsucc (a b : Fin m) (h : (a.1 + 1) % m = (b.1 + 1) % m) : a = b := Fin.ext <| by
    have hm1 (c : Fin m) : (c.1 + 1) % m = if c.1 + 1 < m then c.1 + 1 else 0 := by
      split_ifs with hc <;>
        [exact Nat.mod_eq_of_lt hc; rw [show c.1 + 1 = m by omega, Nat.mod_self]]
    rw [hm1 a, hm1 b] at h; split_ifs at h <;> omega
  have hrel (t : ℕ) : eS (t + 1) * x (pt (t + 2)) = -(eS t * x (pt t)) := by
    have hi := congrFun hx (pt (t + 1)); simp only [signedAdjLin_apply, Pi.zero_apply] at hi
    have hne : pt (t + 2) ≠ pt t := fun h ↦ by
      have hv : (t % m + 2) % m = t % m := by simpa [pt, Nat.mod_add_mod] using congrArg Fin.val h
      have := Nat.mod_lt t hm0; by_cases h2 : t % m + 2 < m <;>
        [rw [Nat.mod_eq_of_lt h2] at hv; rw [Nat.mod_eq_sub_mod (by omega),
          Nat.mod_eq_of_lt (by omega)] at hv] <;> omega
    have hsum : ∑ v : Fin m, signedAdjMatrix G σ (pt (t + 1)) v * x v =
        signedAdjMatrix G σ (pt (t + 1)) (pt (t + 2)) * x (pt (t + 2)) +
        signedAdjMatrix G σ (pt (t + 1)) (pt t) * x (pt t) := by
      rw [← Finset.sum_subset (Finset.subset_univ {pt (t + 2), pt t}), Finset.sum_pair hne]
      intro v _ hv; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      rw [signedAdjMatrix_apply_of_not_adj (fun h ↦ ((hadj _ _).mp h).elim
        (fun h1 ↦ hv.1 (Fin.ext (by dsimp [pt] at h1 ⊢; rw [← h1, Nat.mod_add_mod])))
        (fun h2 ↦ hv.2 (hsucc v (pt t) (by dsimp [pt]; rwa [Nat.mod_add_mod])))), zero_mul]
    have ha1 : G.Adj (pt (t + 1)) (pt (t + 2)) :=
      (hadj _ _).mpr (Or.inl (by dsimp [pt]; simp [Nat.mod_add_mod]))
    have ha2 := (hadj (pt (t + 1)) (pt t)).mpr (Or.inr (by dsimp [pt]; simp [Nat.mod_add_mod]))
    rw [hsum, signedAdjMatrix_apply_of_adj ha1, signedAdjMatrix_apply_of_adj ha2] at hi
    dsimp only [eS] at *; rw [Sym2.eq_swap (a := pt (t + 1)) (b := pt t)] at hi; linarith
  have hprod (k : ℕ) : x (pt (2 * k)) =
      ((-1 : ℝ) ^ k * ∏ t ∈ Finset.range (2 * k), eS t) * x (pt 0) := by
    induction k with | zero => simp | succ k ih =>
      have hr := hrel (2 * k); rw [show 2 * k + 2 = 2 * (k + 1) by omega] at hr
      have hsq : eS (2 * k + 1) ^ 2 = 1 := unit_cast_sq _
      have hst : x (pt (2 * (k + 1))) = -(eS (2 * k) * eS (2 * k + 1)) * x (pt (2 * k)) := by
        linear_combination (-x (pt (2 * (k + 1)))) * hsq + eS (2 * k + 1) * hr
      rw [hst, ih, show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.prod_range_succ,
        Finset.prod_range_succ, pow_succ]; ring
  have hfull := hprod m
  rw [show pt (2 * m) = pt 0 from Fin.ext (by simp [pt]), Odd.neg_one_pow hodd] at hfull
  have hsqprod : ∏ t ∈ Finset.range (2 * m), eS t = 1 := by
    rw [two_mul, Finset.prod_range_add]
    have hsh (t : ℕ) : eS (m + t) = eS t := by dsimp [eS, pt]; simp [Nat.add_assoc]
    simp_rw [hsh, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun t _ ↦ by simpa [sq] using unit_cast_sq (σ s(pt t, pt (t + 1)))
  rw [hsqprod, mul_one] at hfull; have hx0 : x (pt 0) = 0 := by linarith
  funext v; obtain ⟨r, _⟩ := hodd
  have hv : v = pt (2 * ((r + 1) * v.1)) := Fin.ext (by
    dsimp [pt]; rw [← mul_assoc, show 2 * (r + 1) = m + 1 by omega, add_mul, one_mul,
      Nat.mul_add_mod, Nat.mod_eq_of_lt v.2])
  rw [hv, hprod, hx0, mul_zero]; rfl
private lemma exists_tri_of_nonbip_lt5 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Sym2 V → ℤˣ) (hNB : ¬ G.IsBipartite) (hrk : signedRank G σ < 5) :
    ∃ a b c : V, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c := by
  classical
  obtain ⟨u, c, hc, hodd, _⟩ := SimpleGraph.exists_oddGirth_eq_length hNB
  set m := c.length; have hm3 : 3 ≤ m := hc.three_le_length
  by_cases hm3eq : m = 3
  · have h23 := c.adj_getVert_succ (i := 2) (by omega)
    have hc3 : c.getVert 3 = c.getVert 0 := by
      rw [show (3 : ℕ) = m by omega, c.getVert_length, c.getVert_zero]
    rw [show (2 : ℕ) + 1 = 3 by rfl, hc3] at h23
    exact ⟨c.getVert 0, c.getVert 1, c.getVert 2,
      c.adj_getVert_succ (by omega), h23.symm, c.adj_getVert_succ (by omega)⟩
  · exfalso; have hm5 : 5 ≤ m := by obtain ⟨k, _⟩ := hodd; omega
    let f : Fin m → V := fun i ↦ c.getVert i.1
    have hchord (i j : Fin m) :
        G.Adj (f i) (f j) ↔ (i.1 + 1) % m = j.1 ∨ (j.1 + 1) % m = i.1 := by
      constructor
      · intro hadj; by_contra hnot; push Not at hnot
        have hne : i ≠ j := fun h ↦ G.loopless.irrefl (f i) (h ▸ hadj)
        wlog hij : i.1 < j.1 generalizing i j
        · exact this j i hadj.symm ⟨hnot.2, hnot.1⟩ hne.symm (by omega)
        have hd1 : 2 ≤ j.1 - i.1 := by
          have : i.1 + 1 ≠ j.1 := fun h ↦ hnot.1 (by rw [h, Nat.mod_eq_of_lt j.2]); omega
        have hd2 : j.1 - i.1 ≤ m - 2 := by
          have : ¬ (i.1 = 0 ∧ j.1 = m - 1) := fun ⟨hi0, hj1⟩ ↦
            hnot.2 (by rw [hj1, show m - 1 + 1 = m by omega, Nat.mod_self, hi0]); omega
        let cw₁ : G.Walk (f i) (f i) := (((c.drop i.1).take (j.1 - i.1)).copy (by simp [f])
          (by simp only [f, Walk.drop_getVert]; congr 1; omega)).append (.cons hadj.symm .nil)
        let cw₂ : G.Walk (f j) (f j) := (((c.drop j.1).append (c.take i.1)).copy (by simp [f])
          (by simp [f])).append (.cons hadj .nil)
        have hcw1 : cw₁.length = j.1 - i.1 + 1 := by simp [cw₁]; omega
        have hcw2 : cw₂.length = m - j.1 + i.1 + 1 := by simp [cw₂]; omega
        rcases Nat.even_or_odd cw₁.length with ⟨s, _⟩ | hodd1
        · obtain ⟨r, _⟩ := hodd
          have := cw₂.oddGirth_le_length_of_odd ⟨r + 1 - s, by omega⟩; omega
        · have := cw₁.oddGirth_le_length_of_odd hodd1; omega
      · have hstep (a b : Fin m) (hab : (a.1 + 1) % m = b.1) : G.Adj (f a) (f b) := by
          by_cases ha : a.1 + 1 < m
          · have hb : b = ⟨a.1 + 1, ha⟩ := Fin.ext (by rw [← hab, Nat.mod_eq_of_lt ha])
            subst hb; exact c.adj_getVert_succ (by omega)
          · have ha1 : a.1 = m - 1 := by omega
            have hb0 : b.1 = 0 := by rw [← hab, ha1, show m - 1 + 1 = m by omega, Nat.mod_self]
            have hcl : c.getVert (m - 1 + 1) = c.getVert 0 := by
              rw [show m - 1 + 1 = m by omega, c.getVert_length, c.getVert_zero]
            simpa [f, ha1, hb0, hcl] using c.adj_getVert_succ (i := m - 1) (by omega)
        exact fun h ↦ h.elim (hstep i j) fun h2 ↦ (hstep j i h2).symm
    let Gc := G.comap f; let σc : Sym2 (Fin m) → ℤˣ := fun e ↦ σ (e.map f)
    have hns := odd_cycle_nonsing hm3 hodd Gc σc hchord
    have hmat : signedAdjMatrix Gc σc = (signedAdjMatrix G σ).submatrix f f := by
      ext i j; by_cases h : G.Adj (f i) (f j) <;> simp [Gc, σc, h]
    have hdet : ((signedAdjMatrix G σ).submatrix f f).det ≠ 0 := by
      rw [← hmat]; rw [isNonsingular_def] at hns; convert hns
    have := submat_le_rank G σ f f hdet; omega
private def triMat (b12 b13 b23 : Bool) : Fin 3 → Fin 3 → ℤ :=
  ![![0, sOfB b12, sOfB b13], ![sOfB b12, 0, sOfB b23], ![sOfB b13, sOfB b23, 0]]
private lemma tri_det4_eq (b12 b13 b23 : Bool) (a1 a2 a3 b1 b2 b3 d : ℝ) :
    (Matrix.of ![![0, (sOfB b12 : ℝ), sOfB b13, b1], ![sOfB b12, 0, sOfB b23, b2],
        ![sOfB b13, sOfB b23, 0, b3], ![a1, a2, a3, d]] : Matrix (Fin 4) (Fin 4) ℝ).det =
      2 * sOfB b12 * sOfB b13 * sOfB b23 * d +
        a1 * (b1 - sOfB b13 * sOfB b23 * b2 - sOfB b12 * sOfB b23 * b3) +
        a2 * (-sOfB b13 * sOfB b23 * b1 + b2 - sOfB b12 * sOfB b13 * b3) +
        a3 * (-sOfB b12 * sOfB b23 * b1 - sOfB b12 * sOfB b13 * b2 + b3) := by
  rw [Matrix.det_fin_four]; cases b12 <;> cases b13 <;> cases b23 <;> (simp [sOfB]; ring)
private lemma tri_det4_scale_eq (b12 b13 b23 e : Bool) (i : Fin 3) (b0 b1 b2 d : ℝ) :
    (Matrix.of ![![0, (sOfB b12 : ℝ), sOfB b13, b0], ![sOfB b12, 0, sOfB b23, b1],
        ![sOfB b13, sOfB b23, 0, b2], ![(sOfB e : ℝ) * (triMat b12 b13 b23 i 0 : ℤ),
          (sOfB e : ℝ) * (triMat b12 b13 b23 i 1 : ℤ),
          (sOfB e : ℝ) * (triMat b12 b13 b23 i 2 : ℤ), d]] : Matrix (Fin 4) (Fin 4) ℝ).det =
      2 * sOfB b12 * sOfB b13 * sOfB b23 * (d - sOfB e * ![b0, b1, b2] i) := by
  rw [tri_det4_eq]; cases b12 <;> cases b13 <;> cases b23 <;> cases e <;> fin_cases i <;>
    (simp [triMat, sOfB]; ring)
private lemma tri_diag_class (b12 b13 b23 : Bool) (t1 t2 t3 : Fin 3)
    (hdet : (Matrix.of ![![0, (sOfB b12 : ℝ), sOfB b13, aOfF t1],
      ![sOfB b12, 0, sOfB b23, aOfF t2], ![sOfB b13, sOfB b23, 0, aOfF t3],
      ![(aOfF t1 : ℝ), aOfF t2, aOfF t3, 0]] : Matrix (Fin 4) (Fin 4) ℝ).det = 0) :
    (t1 = 0 ∧ t2 = 0 ∧ t3 = 0) ∨ ∃ (i : Fin 3) (e : Bool),
      ![aOfF t1, aOfF t2, aOfF t3] = fun j : Fin 3 ↦ sOfB e * triMat b12 b13 b23 i j := by
  rw [tri_det4_eq] at hdet
  have hdec : ∀ (b12 b13 b23 : Bool) (t1 t2 t3 : Fin 3), let s12 := sOfB b12; let s13 := sOfB b13
      let s23 := sOfB b23; let a1 := aOfF t1; let a2 := aOfF t2; let a3 := aOfF t3
      a1 * (a1 - s13 * s23 * a2 - s12 * s23 * a3) + a2 * (-s13 * s23 * a1 + a2 - s12 * s13 * a3) +
        a3 * (-s12 * s23 * a1 - s12 * s13 * a2 + a3) = 0 →
      (t1 = 0 ∧ t2 = 0 ∧ t3 = 0) ∨ ∃ (i : Fin 3) (e : Bool),
        ![a1, a2, a3] = fun j ↦ sOfB e * triMat b12 b13 b23 i j := by decide
  exact hdec b12 b13 b23 t1 t2 t3 (Int.cast_injective (α := ℝ) (by push_cast; simpa using hdet))
private lemma row_scale_iff_signedNeighbors {V : Type*} (G : SimpleGraph V) (σ : Sym2 V → ℤˣ)
    (u v : V) :
    (∃ k : ℤˣ, ∀ w, signedAdjMatrix G σ v w = ((k : ℤ) : ℝ) * signedAdjMatrix G σ u w) ↔
      (posNeighborSet G σ v = posNeighborSet G σ u ∧
        negNeighborSet G σ v = negNeighborSet G σ u) ∨
      (posNeighborSet G σ v = negNeighborSet G σ u ∧
        negNeighborSet G σ v = posNeighborSet G σ u) := by
  constructor
  · rintro ⟨k, hw⟩
    have had (w : V) : G.Adj v w ↔ G.Adj u w := by
      rw [← not_iff_not, ← signedAdj_eq0_iff, ← signedAdj_eq0_iff, hw w, mul_eq_zero,
        or_iff_right (unit_cast_ne0 k)]
    have hs (s₁ s₂ : ℤˣ) (hse : s₁ = k * s₂) :
        {w : V | G.Adj v w ∧ σ s(v, w) = s₁} = {w : V | G.Adj u w ∧ σ s(u, w) = s₂} :=
      Set.ext fun w ↦ ⟨fun ⟨hv, hsv⟩ ↦ ⟨(had w).mp hv, Units.ext (Int.cast_injective (α := ℝ) <| by
        have hm := hw w; rw [signedAdjMatrix_apply_of_adj hv,
          signedAdjMatrix_apply_of_adj ((had w).mp hv), hsv, hse] at hm
        rcases Int.units_eq_one_or k with rfl | rfl <;> push_cast at hm ⊢ <;> linarith)⟩,
        fun ⟨hu, hsu⟩ ↦ ⟨(had w).mpr hu, Units.ext (Int.cast_injective (α := ℝ) <| by
          have hm := hw w; rw [signedAdjMatrix_apply_of_adj ((had w).mpr hu),
            signedAdjMatrix_apply_of_adj hu, hsu] at hm; rw [hm, hse]; push_cast; rfl)⟩⟩
    rw [posNeighborSet_def, posNeighborSet_def, negNeighborSet_def, negNeighborSet_def]
    rcases Int.units_eq_one_or k with rfl | rfl
    · exact Or.inl ⟨hs 1 1 rfl, hs (-1) (-1) rfl⟩
    · exact Or.inr ⟨hs 1 (-1) rfl, hs (-1) 1 rfl⟩
  · intro hnb
    have ha : G.neighborSet v = G.neighborSet u := by
      rw [← posNeighborSet_union_negNeighborSet G σ v,
        ← posNeighborSet_union_negNeighborSet G σ u]
      rcases hnb with ⟨hp, hn⟩ | ⟨hp, hn⟩ <;> rw [hp, hn]; exact Set.union_comm _ _
    have h1 (k : ℤˣ) (hc : ∀ w, G.Adj v w → σ s(v, w) = k * σ s(u, w)) :
        ∃ k' : ℤˣ, ∀ w, signedAdjMatrix G σ v w = ((k' : ℤ) : ℝ) * signedAdjMatrix G σ u w :=
      ⟨k, fun w ↦ by
        by_cases hvw : G.Adj v w
        · have huw : G.Adj u w := by rwa [← mem_neighborSet, ← ha]
          rw [signedAdjMatrix_apply_of_adj hvw, signedAdjMatrix_apply_of_adj huw, hc w hvw]
          push_cast; rfl
        · have hnu : ¬ G.Adj u w := fun h ↦ hvw (by rwa [← mem_neighborSet, ha])
          rw [signedAdjMatrix_apply_of_not_adj hvw,
            signedAdjMatrix_apply_of_not_adj hnu, mul_zero]⟩
    rcases hnb with ⟨hp, hn⟩ | ⟨hp, hn⟩ <;>
      [refine h1 1 fun w hvw ↦ ?_; refine h1 (-1) fun w hvw ↦ ?_] <;>
      rcases Int.units_eq_one_or (σ s(v, w)) with hs | hs <;>
      [have hw := mem_posNeighborSet_iff.mp (hp ▸ mem_posNeighborSet_iff.mpr ⟨hvw, hs⟩);
       have hw := mem_negNeighborSet_iff.mp (hn ▸ mem_negNeighborSet_iff.mpr ⟨hvw, hs⟩);
       have hw := mem_negNeighborSet_iff.mp (hp ▸ mem_posNeighborSet_iff.mpr ⟨hvw, hs⟩);
       have hw := mem_posNeighborSet_iff.mp (hn ▸ mem_negNeighborSet_iff.mpr ⟨hvw, hs⟩)] <;>
      simp [hs, hw.2]

/-- **Lemma 2.4(b)** (`\label{le:2.4}`): a connected signed graph of order at least $2$ has
rank $3$ if and only if it is a signed complete tripartite graph in which each part has a
representative vertex whose signed neighborhoods match (up to global sign flip) those of every
other vertex in the same part. -/
theorem lemma_2_4_b {V : Type*} [Fintype V] (G : SimpleGraph V) (σ : Sym2 V → ℤˣ)
    (hConn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    signedRank G σ = 3 ↔ IsSignedCompleteTripartite G σ := by
  classical
  let A := signedAdjMatrix G σ; constructor
  · intro hrk
    have hNB : ¬ G.IsBipartite := fun hBip ↦ by
      obtain ⟨X, Y, hXY, hcov⟩ := isBip_cover G hBip; have := signedRank_two_biadj G σ hXY hcov
      omega
    obtain ⟨u₁, u₂, u₃, h12, h13, h23⟩ := exists_tri_of_nonbip_lt5 G σ hNB (by omega)
    let u : Fin 3 → V := ![u₁, u₂, u₃]
    have hadj_u (i j : Fin 3) (hij : i ≠ j) : G.Adj (u i) (u j) := by
      fin_cases i <;> fin_cases j <;>
        simp [u, h12, h13, h23, h12.symm, h13.symm, h23.symm] at hij ⊢
    set b12 := bOfU (σ s(u₁, u₂)); set b13 := bOfU (σ s(u₁, u₃)); set b23 := bOfU (σ s(u₂, u₃))
    set s12 : ℝ := (sOfB b12 : ℝ); set s13 : ℝ := (sOfB b13 : ℝ); set s23 : ℝ := (sOfB b23 : ℝ)
    have h2s : 2 * s12 * s13 * s23 ≠ 0 := by
      simp only [s12, s13, s23]; cases b12 <;> cases b13 <;> cases b23 <;> norm_num [sOfB]
    have hsub4 (v w : V) : A.submatrix ![u₁, u₂, u₃, v] ![u₁, u₂, u₃, w] =
        Matrix.of ![![0, s12, s13, A u₁ w], ![s12, 0, s23, A u₂ w],
          ![s13, s23, 0, A u₃ w], ![A v u₁, A v u₂, A v u₃, A v w]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, s12, s13, s23, b12, b13, b23, sOfB_bOfU,
        h12, h12.symm, h13, h13.symm, h23, h23.symm, Sym2.eq_swap]
    have hdet0 (v w : V) : (A.submatrix ![u₁, u₂, u₃, v] ![u₁, u₂, u₃, w]).det = 0 :=
      by_contra fun h ↦ absurd (submat_le_rank G σ _ _ h) (by omega)
    have hscale (v : V) : ∃ i : Fin 3, ¬ G.Adj v (u i) ∧ ∃ k : ℤˣ,
        ∀ w : V, A v w = ((k : ℤ) : ℝ) * A (u i) w := by
      have hadj_a {x y : V} : ∃ t : Fin 3, A x y = (aOfF t : ℝ) := by
        by_cases h : G.Adj x y
        · rcases Int.units_eq_one_or (σ s(x, y)) with h1 | h1 <;>
            [exact ⟨1, by simp [A, h, h1, aOfF]⟩; exact ⟨2, by norm_num [A, h, h1, aOfF]⟩]
        · exact ⟨0, by simp [A, h, aOfF]⟩
      obtain ⟨t1, ht1⟩ := hadj_a (x := v) (y := u₁)
      obtain ⟨t2, ht2⟩ := hadj_a (x := v) (y := u₂)
      obtain ⟨t3, ht3⟩ := hadj_a (x := v) (y := u₃)
      have hd := hdet0 v v
      rw [hsub4 v v, show A v v = 0 from signedAdjMatrix_diag G σ v,
        show A u₁ v = A v u₁ from (isSymm_signedAdjMatrix G σ).apply v u₁,
        show A u₂ v = A v u₂ from (isSymm_signedAdjMatrix G σ).apply v u₂,
        show A u₃ v = A v u₃ from (isSymm_signedAdjMatrix G σ).apply v u₃,
        show A v u₁ = _ from ht1, show A v u₂ = _ from ht2, show A v u₃ = _ from ht3] at hd
      rcases tri_diag_class b12 b13 b23 t1 t2 t3 hd with ⟨rfl, rfl, rfl⟩ | ⟨i, e, hrow⟩
      · exfalso; obtain ⟨w, hvw⟩ := conn_adj_of_ge2 G hConn hn v; have hdw := hdet0 v w
        rw [hsub4 v w, show A v u₁ = _ from ht1, show A v u₂ = _ from ht2,
          show A v u₃ = _ from ht3, tri_det4_eq b12 b13 b23] at hdw
        simp only [aOfF, ↓reduceIte, Int.cast_zero, zero_mul, add_zero] at hdw
        exact signedAdj_ne0 hvw ((mul_eq_zero.mp hdw).resolve_left h2s)
      · have h0 := congrArg (Int.cast (R := ℝ)) (congrFun hrow 0)
        have h1 := congrArg (Int.cast (R := ℝ)) (congrFun hrow 1)
        have h2 := congrArg (Int.cast (R := ℝ)) (congrFun hrow 2)
        push_cast at h0 h1 h2; rw [← ht1] at h0; rw [← ht2] at h1; rw [← ht3] at h2
        have hvi_self : A v (u i) = 0 := by
          fin_cases i <;>
            [simpa [u, triMat] using h0; simpa [u, triMat] using h1; simpa [u, triMat] using h2]
        refine ⟨i, (signedAdj_eq0_iff G σ v (u i)).mp hvi_self, uOfB e, fun w ↦ ?_⟩
        have hdw := hdet0 v w
        rw [hsub4 v w, show A v u₁ = _ from h0, show A v u₂ = _ from h1,
          show A v u₃ = _ from h2, tri_det4_scale_eq b12 b13 b23 e i] at hdw
        have hdiff := (mul_eq_zero.mp hdw).resolve_left h2s; rw [sub_eq_zero] at hdiff
        rw [hdiff, uOfB_coe]; congr 2; fin_cases i <;> rfl
    let P : Fin 3 → Set V := fun i ↦ {v : V | ¬ G.Adj v (u i)}
    have hP_scale (i : Fin 3) (v : V) (hvi : v ∈ P i) :
        ∃ k : ℤˣ, ∀ w : V, A v w = ((k : ℤ) : ℝ) * A (u i) w := by
      obtain ⟨j, _, k, hw⟩ := hscale v
      by_cases hij : j = i; · subst hij; exact ⟨k, hw⟩
      exfalso; have h0 := (signedAdj_eq0_iff G σ v (u i)).mpr hvi; change A v (u i) = 0 at h0
      rw [hw (u i)] at h0
      exact absurd ((mul_eq_zero.mp h0).resolve_left (unit_cast_ne0 k))
        (signedAdj_ne0 (hadj_u j i hij))
    have hdisj (i j : Fin 3) (hij : i ≠ j) : Disjoint (P i) (P j) :=
      Set.disjoint_left.mpr fun v hvi hvj ↦ by
        obtain ⟨k, hw⟩ := hP_scale i v hvi
        have h0 := (signedAdj_eq0_iff G σ v (u j)).mpr hvj; change A v (u j) = 0 at h0
        rw [hw (u j)] at h0
        exact absurd ((mul_eq_zero.mp h0).resolve_left (unit_cast_ne0 k))
          (signedAdj_ne0 (hadj_u i j hij))
    have hcov : P 0 ∪ P 1 ∪ P 2 = Set.univ := Set.eq_univ_of_forall fun v ↦ by
      obtain ⟨i, hi, _⟩ := hscale v; fin_cases i <;> [exact Or.inl (Or.inl hi);
        exact Or.inl (Or.inr hi); exact Or.inr hi]
    rw [isSignedCompleteTripartite_def]
    refine ⟨P 0, P 1, P 2, ⟨u 0, G.loopless.irrefl _⟩, ⟨u 1, G.loopless.irrefl _⟩,
      ⟨u 2, G.loopless.irrefl _⟩, hdisj 0 1 (by decide), hdisj 0 2 (by decide),
      hdisj 1 2 (by decide), hcov, ?_, ?_⟩
    · intro x y; obtain ⟨i, hxi, k, hw⟩ := hscale x
      have hnb (m : Fin 3) (z : V) (hz : z ∈ P m) (q : Fin 3) : z ∈ P q ↔ q = m :=
        ⟨fun hq ↦ by_contra fun hne ↦ Set.disjoint_left.mp (hdisj _ _ hne) hq hz, fun h ↦ h ▸ hz⟩
      have hne : G.Adj x y ↔ ¬ y ∈ P i := by
        have hy := hw y; refine ⟨fun hxy hyP ↦ ?_, fun hny ↦ by_contra fun hxy ↦ ?_⟩
        · have hy' : ¬ G.Adj (u i) y := by simpa [P, adj_comm] using hyP
          rw [show A (u i) y = 0 from signedAdjMatrix_apply_of_not_adj hy', mul_zero] at hy
          exact signedAdj_ne0 hxy hy
        · rw [show A x y = 0 from signedAdjMatrix_apply_of_not_adj hxy] at hy
          have ha : G.Adj (u i) y := by simpa [P, adj_comm] using hny
          exact signedAdj_ne0 ha ((mul_eq_zero.mp hy.symm).resolve_left (unit_cast_ne0 k))
      rw [hne]; obtain ⟨j, hyj, _⟩ := hscale y
      simp only [Set.mem_union, hnb i x hxi, hnb j y hyj]; fin_cases i <;> fin_cases j <;> decide
    · have hrep (i : Fin 3) : ∃ u_i ∈ P i, ∀ v ∈ P i, v ≠ u_i →
          (posNeighborSet G σ v = posNeighborSet G σ u_i ∧
            negNeighborSet G σ v = negNeighborSet G σ u_i) ∨
          (posNeighborSet G σ v = negNeighborSet G σ u_i ∧
            negNeighborSet G σ v = posNeighborSet G σ u_i) :=
        ⟨u i, G.loopless.irrefl _, fun v hv _ ↦
          (row_scale_iff_signedNeighbors G σ (u i) v).mp (hP_scale i v hv)⟩
      rintro S (rfl | rfl | rfl); exacts [hrep 0, hrep 1, hrep 2]
  · intro hTri
    obtain ⟨V₁, V₂, V₃, _, _, _, _, _, _, hcov, hadj, hreps⟩ :=
      (isSignedCompleteTripartite_def G σ).mp hTri
    obtain ⟨u₁, hu₁, hrep₁⟩ := hreps V₁ (Or.inl rfl)
    obtain ⟨u₂, hu₂, hrep₂⟩ := hreps V₂ (Or.inr (Or.inl rfl))
    obtain ⟨u₃, hu₃, hrep₃⟩ := hreps V₃ (Or.inr (Or.inr rfl))
    have hge : 3 ≤ signedRank G σ := submat_le_rank G σ ![u₁, u₂, u₃] ![u₁, u₂, u₃]
      (tri_det_ne0 G σ ((hadj u₁ u₂).mpr (Or.inl ⟨hu₁, Or.inl hu₂⟩))
        ((hadj u₁ u₃).mpr (Or.inl ⟨hu₁, Or.inr hu₃⟩))
        ((hadj u₂ u₃).mpr (Or.inr (Or.inl ⟨hu₂, Or.inr hu₃⟩))))
    have hle : signedRank G σ ≤ 3 := by
      rw [signedRank_def]; refine row_rank_le (signedAdjMatrix G σ) ![u₁, u₂, u₃] ?_
      rintro _ ⟨v, rfl⟩
      have hm (j : Fin 3) (h : v = ![u₁, u₂, u₃] j ∨
          ∃ k : ℤˣ, ∀ w, A v w = ((k : ℤ) : ℝ) * A (![u₁, u₂, u₃] j) w) :
          A.row v ∈ Submodule.span ℝ (Set.range fun j : Fin 3 ↦ A.row (![u₁, u₂, u₃] j)) :=
        h.elim (fun heq ↦ heq ▸ Submodule.subset_span ⟨j, rfl⟩) fun ⟨k, hk⟩ ↦
          (show A.row v = ((k : ℤ) : ℝ) • A.row (![u₁, u₂, u₃] j) from funext hk) ▸
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      rcases hcov ▸ Set.mem_univ v with (hv1 | hv2) | hv3
      · exact hm 0 (if h : v = u₁ then Or.inl h else
          Or.inr ((row_scale_iff_signedNeighbors G σ u₁ v).mpr (hrep₁ v hv1 h)))
      · exact hm 1 (if h : v = u₂ then Or.inl h else
          Or.inr ((row_scale_iff_signedNeighbors G σ u₂ v).mpr (hrep₂ v hv2 h)))
      · exact hm 2 (if h : v = u₃ then Or.inl h else
          Or.inr ((row_scale_iff_signedNeighbors G σ u₃ v).mpr (hrep₃ v hv3 h)))
    omega

/-- **Lemma 2.4** (`\label{le:2.4}`): bundled rank-$2$ and rank-$3$ characterizations of connected
signed graphs of order at least $2$. -/
theorem lemma_2_4 {V : Type*} [Fintype V] (G : SimpleGraph V) (σ : Sym2 V → ℤˣ)
    (hConn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (signedRank G σ = 2 ↔ IsCompleteBipartiteGraph G ∧ IsSignedBalanced G σ) ∧
    (signedRank G σ = 3 ↔ IsSignedCompleteTripartite G σ) :=
  ⟨lemma_2_4_a G σ hConn hn, lemma_2_4_b G σ hConn hn⟩

/-! ### 4. Figure 2 Catalog Verification -/

private def specMatEntry (ed : List (ℕ × ℕ × Bool)) (u v : ℕ) : ℤ :=
  if u ≠ v ∧ ((u, v, true) ∈ ed ∨ (u, v, false) ∈ ed ∨ (v, u, true) ∈ ed ∨ (v, u, false) ∈ ed)
  then if (min u v, max u v, false) ∈ ed then -1 else 1 else 0
private lemma specMatEntry_ne0_iff (n : ℕ) (ed : List (ℕ × ℕ × Bool)) (u v : Fin n) :
    specMatEntry ed u.1 v.1 ≠ 0 ↔ (specGraph n ed).Adj u v := by
  rw [specGraph_adj]; dsimp only [specMatEntry]
  split_ifs with h1 <;> [exact ⟨fun _ ↦ ⟨Fin.ext_iff.not.mpr h1.1, h1.2⟩, fun _ ↦ by norm_num⟩;
    exact ⟨fun _ ↦ ⟨Fin.ext_iff.not.mpr h1.1, h1.2⟩, fun _ ↦ by norm_num⟩;
    exact ⟨fun h ↦ absurd rfl h, fun ⟨hne, had⟩ ↦ False.elim (h1 ⟨Fin.ext_iff.not.mp hne, had⟩)⟩]
private lemma signedAdj_specGraph (n : ℕ) (ed : List (ℕ × ℕ × Bool)) :
    signedAdjMatrix (specGraph n ed) (specSign n ed) =
      (Matrix.of fun u v : Fin n ↦ specMatEntry ed u.1 v.1).map (Int.cast : ℤ → ℝ) := by
  ext u v; simp only [Matrix.map_apply, Matrix.of_apply, specMatEntry]
  by_cases h : (specGraph n ed).Adj u v
  · have h' := (specGraph_adj n ed u v).mp h; rw [signedAdjMatrix_apply_of_adj h, specSign_mk]
    simp only [Fin.ext_iff.not.mp h'.1, h'.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    split_ifs <;> simp
  · have h' : ¬ (u.1 ≠ v.1 ∧ ((u.1, v.1, true) ∈ ed ∨ (u.1, v.1, false) ∈ ed ∨
        (v.1, u.1, true) ∈ ed ∨ (v.1, u.1, false) ∈ ed)) := fun hc ↦
      h ((specGraph_adj n ed u v).mpr ⟨fun hu ↦ hc.1 (congrArg Fin.val hu), hc.2⟩)
    simp [signedAdjMatrix_apply_of_not_adj h, h']
private lemma spec_rank_eq_four {n : ℕ} (hn : 4 ≤ n) (ed : List (ℕ × ℕ × Bool)) (sc : ℤ)
    (hs : sc ≠ 0) (cf : ℕ → Fin 4 → ℤ) (hdet : ((Matrix.of fun u v : Fin n ↦
      specMatEntry ed u.1 v.1).submatrix (Fin.castLE hn) (Fin.castLE hn)).det ≠ 0)
    (hlin : ∀ v w : Fin n, sc * specMatEntry ed v.1 w.1 =
      ∑ j : Fin 4, cf v.1 j * specMatEntry ed j.1 w.1) :
    signedRank (specGraph n ed) (specSign n ed) = 4 := by
  rw [signedRank_def, signedAdj_specGraph]
  set M : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun u v ↦ specMatEntry ed u.1 v.1
  set f := Fin.castLE hn
  have hdetR : ((M.map (Int.cast : ℤ → ℝ)).submatrix f f).det ≠ 0 := by
    rw [show (M.map (Int.cast : ℤ → ℝ)).submatrix f f =
      (Int.castRingHom ℝ).mapMatrix (M.submatrix f f) from rfl, ← RingHom.map_det]
    exact Int.cast_ne_zero.mpr hdet
  have hge := Matrix.rank_submatrix_le (M.map (Int.cast : ℤ → ℝ)) f f
  rw [Matrix.rank_of_det_ne_zero hdetR, Fintype.card_fin] at hge
  have hle : (M.map (Int.cast : ℤ → ℝ)).rank ≤ 4 := by
    refine row_rank_le _ f ?_; rintro _ ⟨v, rfl⟩
    have hsR : (sc : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hs
    have hcomb : (M.map (Int.cast : ℤ → ℝ)).row v =
        ∑ j : Fin 4, ((cf v.1 j : ℝ) / sc) • (M.map (Int.cast : ℤ → ℝ)).row (f j) := by
      ext w; simp only [Matrix.row_apply, Matrix.map_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, M, Matrix.of_apply, f, Fin.val_castLE]
      have hw := congrArg (Int.cast : ℤ → ℝ) (hlin v w); push_cast at hw
      calc ((specMatEntry ed v.1 w.1 : ℤ) : ℝ)
          = ((sc : ℝ) * (specMatEntry ed v.1 w.1 : ℝ)) / sc := by field_simp
        _ = (∑ j : Fin 4, (cf v.1 j : ℝ) * (specMatEntry ed j.1 w.1 : ℝ)) / sc := by rw [hw]
        _ = ∑ j : Fin 4, (cf v.1 j : ℝ) / sc * (specMatEntry ed j.1 w.1 : ℝ) := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hcomb]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  omega
private lemma isMulFree_specGraph {n : ℕ} {ed : List (ℕ × ℕ × Bool)}
    (h : ∀ x y : Fin n, x ≠ y → (∃ z : Fin n, specMatEntry ed x.1 z.1 ≠ specMatEntry ed y.1 z.1)
      ∧ (∃ z : Fin n, specMatEntry ed x.1 z.1 ≠ -specMatEntry ed y.1 z.1)) :
    IsMultipleFree (specGraph n ed) (specSign n ed) := by
  rw [isMultipleFree_def]; intro x y hm
  rcases (isMultiple_def _ _ x y).mp hm with ⟨hne, hnb, k, hk⟩
  have hrow (z : Fin n) : specMatEntry ed x.1 z.1 = (k : ℤ) * specMatEntry ed y.1 z.1 :=
    Int.cast_injective (α := ℝ) <| by
      have hx := congrFun (congrFun (signedAdj_specGraph n ed) x) z
      have hy := congrFun (congrFun (signedAdj_specGraph n ed) y) z
      simp only [Matrix.map_apply, Matrix.of_apply] at hx hy; push_cast; rw [← hx, ← hy]
      by_cases hxz : (specGraph n ed).Adj x z
      · rw [signedAdjMatrix_apply_of_adj hxz,
          signedAdjMatrix_apply_of_adj ((Set.ext_iff.mp hnb z).mp hxz), hk z hxz]; push_cast; rfl
      · have hyz : ¬ (specGraph n ed).Adj y z := fun hy ↦ hxz ((Set.ext_iff.mp hnb z).mpr hy)
        simp [hxz, hyz]
  rcases h x y hne with ⟨⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩⟩
  rcases Int.units_eq_one_or k with rfl | rfl <;>
    [exact hz₁ (by simpa using hrow z₁); exact hz₂ (by simpa using hrow z₂)]
private lemma fig2_ge4 (i : Fin 7) : 4 ≤ (figure2Spec i).1 := by fin_cases i <;> decide
private def fig2RowScale (i : Fin 7) : ℤ := if i = 4 ∨ i = 5 then 2 else 1
private def fig2RowCoeff (i : Fin 7) (v : ℕ) : Fin 4 → ℤ := match i.1, v with
  | 2, 4 => ![-1, 0, 1, 0] | 4, 4 => ![0, 1, 0, -1] | 5, 4 => ![0, 1, 0, -1]
  | 5, 5 => ![0, 1, 0, 1] | 6, 4 => ![-1, 0, 1, 0] | 6, 5 => ![0, -1, 0, 1]
  | _, k => fun j ↦ if j.1 = k then fig2RowScale i else 0
private def fig2Color (i : Fin 7) (v : ℕ) : Fin 2 :=
  if i.1 = 0 then (if v < 2 then 0 else 1)
  else if i.1 = 4 then (if v = 4 then 1 else ⟨v % 2, Nat.mod_lt _ (by decide)⟩)
  else if i.1 = 5 then (if v ≥ 4 then 1 else ⟨v % 2, Nat.mod_lt _ (by decide)⟩)
  else ⟨v % 2, Nat.mod_lt _ (by decide)⟩
private def fig2Reach0 (ed : List (ℕ × ℕ × Bool)) (n : ℕ) : ℕ → List ℕ → Bool
  | 0, vis => (List.finRange n).all fun u ↦ decide (u.1 ∈ vis)
  | k + 1, vis => fig2Reach0 ed n k (vis ++ ((List.finRange n).filter fun v ↦
      vis.any fun u ↦ decide (specMatEntry ed u v.1 ≠ 0)).map Fin.val)
private lemma fig2Reach0_sound {ed : List (ℕ × ℕ × Bool)} {n : ℕ} (hn : 0 < n)
    (hstep : ∀ u v : Fin n, specMatEntry ed u.1 v.1 ≠ 0 → (specGraph n ed).Adj u v) :
    ∀ k vis, (∀ a ∈ vis, ∃ u : Fin n, u.1 = a ∧ (specGraph n ed).Reachable ⟨0, hn⟩ u) →
      fig2Reach0 ed n k vis = true → ∀ u : Fin n, (specGraph n ed).Reachable ⟨0, hn⟩ u
  | 0, _, hvis, hk, u =>
    let ⟨v, hv, hr⟩ := hvis u.1 (decide_eq_true_eq.mp (List.all_eq_true.mp hk u
      (List.mem_finRange u)))
    Fin.ext hv ▸ hr
  | k + 1, vis, hvis, hk, u => fig2Reach0_sound hn hstep k _ (fun a ha ↦
    (List.mem_append.mp ha).elim (hvis a) fun ha' ↦ by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha'
      obtain ⟨u', hu', huv⟩ := List.any_eq_true.mp (List.mem_filter.mp hv).2
      obtain ⟨w, hw, hrw⟩ := hvis u' hu'
      exact ⟨v, rfl, hrw.trans (Adj.reachable (hstep w v (by simpa [hw] using huv)))⟩) hk u
private def fig2Check (i : Fin 7) : Bool :=
  let n := (figure2Spec i).1; let g u v := specMatEntry (figure2Spec i).2 u v
  ((List.finRange n).all fun v ↦ (List.finRange n).all fun w ↦
    decide (fig2RowScale i * g v.1 w.1 = ∑ j : Fin 4, fig2RowCoeff i v.1 j * g j.1 w.1)) &&
  ((List.finRange n).all fun u ↦ (List.finRange n).all fun v ↦
    decide (g u.1 v.1 = 0) || decide (fig2Color i u.1 ≠ fig2Color i v.1)) &&
  ((List.finRange n).all fun u ↦ (List.finRange n).any fun v ↦ decide (g u.1 v.1 ≠ 0)) &&
  ((List.finRange n).all fun x ↦ (List.finRange n).all fun y ↦ x == y ||
    (((List.finRange n).any fun z ↦ decide (g x.1 z.1 ≠ g y.1 z.1)) &&
      ((List.finRange n).any fun z ↦ decide (g x.1 z.1 ≠ -g y.1 z.1)))) &&
  ((i == 0) || fig2Reach0 (figure2Spec i).2 n 4 [0])
private lemma fig2_ok_parts (i : Fin 7) :
    (∀ v w : Fin (figure2Spec i).1, fig2RowScale i * specMatEntry (figure2Spec i).2 v.1 w.1 =
      ∑ j : Fin 4, fig2RowCoeff i v.1 j * specMatEntry (figure2Spec i).2 j.1 w.1) ∧
    (∀ u v : Fin (figure2Spec i).1,
      specMatEntry (figure2Spec i).2 u.1 v.1 = 0 ∨ fig2Color i u.1 ≠ fig2Color i v.1) ∧
    (∀ u : Fin (figure2Spec i).1, ∃ v : Fin (figure2Spec i).1,
      specMatEntry (figure2Spec i).2 u.1 v.1 ≠ 0) ∧
    (∀ x y : Fin (figure2Spec i).1, x ≠ y →
      (∃ z : Fin (figure2Spec i).1, specMatEntry (figure2Spec i).2 x.1 z.1 ≠
        specMatEntry (figure2Spec i).2 y.1 z.1) ∧
      (∃ z : Fin (figure2Spec i).1, specMatEntry (figure2Spec i).2 x.1 z.1 ≠
        -specMatEntry (figure2Spec i).2 y.1 z.1)) ∧
    (i ≠ 0 → fig2Reach0 (figure2Spec i).2 (figure2Spec i).1 4 [0] = true) := by
  have hok := List.all_eq_true.mp (by decide : (List.finRange 7).all fig2Check = true) i
    (List.mem_finRange i)
  simp only [fig2Check, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true,
    List.any_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  exact ⟨h1, h2, fun u ↦ let ⟨v, _, hv⟩ := h3 u; ⟨v, hv⟩, fun x y hxy ↦
    (h4 x y).elim (fun h ↦ absurd h hxy) fun ⟨⟨z1, _, hz1⟩, ⟨z2, _, hz2⟩⟩ ↦
      ⟨⟨z1, hz1⟩, ⟨z2, hz2⟩⟩, fun hi ↦ h5.resolve_left (by simpa using hi)⟩

/-- Every signed graph in Figure 2 has rank $4$. -/
theorem figure2_signedRank (i : Fin 7) : signedRank (figure2Graph i) (figure2Sign i) = 4 := by
  rw [figure2Graph_def, figure2Sign_def]
  exact spec_rank_eq_four (fig2_ge4 i) _ (fig2RowScale i) (by fin_cases i <;> decide)
    (fig2RowCoeff i) (by fin_cases i <;> (rw [Matrix.det_fin_four]; decide)) (fig2_ok_parts i).1

/-- Every signed graph in Figure 2 is bipartite. -/
theorem figure2_isBipartite (i : Fin 7) : (figure2Graph i).IsBipartite := by
  rw [figure2Graph_def]; exact ⟨SimpleGraph.Coloring.mk (fun v ↦ fig2Color i v.1)
    fun {u v} huv ↦ ((fig2_ok_parts i).2.1 u v).resolve_left
      ((specMatEntry_ne0_iff _ _ u v).mpr huv)⟩

/-- Every signed graph in Figure 2 has no isolated vertices. -/
theorem figure2_hasNoIsolatedVertices (i : Fin 7) : HasNoIsolatedVertices (figure2Graph i) := by
  rw [hasNoIsolatedVertices_def, figure2Graph_def]; intro u
  obtain ⟨v, hv⟩ := (fig2_ok_parts i).2.2.1 u; exact ⟨v, (specMatEntry_ne0_iff _ _ u v).mp hv⟩

/-- Every signed graph in Figure 2 is multiple-free. -/
theorem figure2_isMultipleFree (i : Fin 7) : IsMultipleFree (figure2Graph i) (figure2Sign i) := by
  rw [figure2Graph_def, figure2Sign_def]; exact isMulFree_specGraph (fig2_ok_parts i).2.2.2.1

/-- Index `0` in Figure 2 ($(G_1, \sigma) = 2K_2$) is the unique disconnected graph in
Figure 2. -/
theorem figure2_connected_iff (i : Fin 7) : (figure2Graph i).Connected ↔ i ≠ 0 := by
  by_cases hi : i = 0
  · subst hi; refine ⟨fun hconn ↦ ?_, fun h ↦ absurd rfl h⟩
    obtain ⟨w⟩ := hconn (0 : Fin 4) (1 : Fin 4)
    have hstep : ∀ a b : Fin 4, specMatEntry (figure2Spec 0).2 a.1 b.1 ≠ 0 →
        (a.1 = 0 ∨ a.1 = 2) → (b.1 = 0 ∨ b.1 = 2) := by decide
    have hcomp : ∀ {a b : Fin 4}, (figure2Graph 0).Walk a b →
        (a.1 = 0 ∨ a.1 = 2) → (b.1 = 0 ∨ b.1 = 2) := fun p ha ↦ by
      induction p with | nil => exact ha | @cons a b _ hab _ ih =>
        exact ih (hstep a b ((specMatEntry_ne0_iff _ _ a b).mpr hab) ha)
    have := hcomp w (Or.inl rfl); omega
  · refine ⟨fun _ ↦ hi, fun _ ↦ ?_⟩
    have hn0 : 0 < (figure2Spec i).1 := by have := fig2_ge4 i; omega
    have h0 : ∀ u : Fin (figure2Spec i).1,
        (specGraph (figure2Spec i).1 (figure2Spec i).2).Reachable ⟨0, hn0⟩ u :=
      fig2Reach0_sound hn0 (fun a b h ↦ (specMatEntry_ne0_iff _ _ a b).mp h) 4 [0]
        (fun a ha ↦ ⟨⟨0, hn0⟩, (List.mem_singleton.mp ha).symm, Reachable.refl _⟩)
        ((fig2_ok_parts i).2.2.2.2 hi)
    rw [figure2Graph_def]
    exact { preconnected := fun u v ↦ (h0 u).symm.trans (h0 v), nonempty := ⟨⟨0, hn0⟩⟩ }

/-! ### 5. Reduction Preservation and Lemma 2.5 -/

private lemma rank_le_del_row {V W : Type*} [Finite V] [Fintype W] (A : Matrix V W ℝ)
    {x y : V} (hne : x ≠ y) {c : ℝ} (hr : A.row x = c • A.row y) :
    A.rank ≤ (A.submatrix (Subtype.val : ({x}ᶜ : Set V) → V) id).rank := by
  classical
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  refine Submodule.finrank_mono (Submodule.span_le.mpr ?_); rintro _ ⟨v, rfl⟩
  by_cases hv : v = x
  · rw [hv, hr]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨y, hne.symm⟩, rfl⟩)
  · exact Submodule.subset_span ⟨⟨v, hv⟩, rfl⟩
private lemma rank_del_symm {V : Type*} [Fintype V] (A : Matrix V V ℝ) (hs : A.IsSymm)
    {x y : V} (hne : x ≠ y) {c : ℝ} (hr : A.row x = c • A.row y) [Fintype ({x}ᶜ : Set V)] :
    (A.submatrix (Subtype.val : ({x}ᶜ : Set V) → V) (Subtype.val : ({x}ᶜ : Set V) → V)).rank =
      A.rank := by
  classical
  let A₁ := (A.submatrix (Subtype.val : ({x}ᶜ : Set V) → V) id).transpose
  have hr₁ : A₁.row x = c • A₁.row y := by
    ext ⟨z, _⟩
    simp only [A₁, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Matrix.row_apply,
      Pi.smul_apply, smul_eq_mul, hs.apply x z, hs.apply y z]
    exact congrFun hr z
  exact le_antisymm (Matrix.rank_submatrix_le _ _ _)
    ((rank_le_del_row A hne hr).trans ((Matrix.rank_transpose A₁).trans_le
      ((rank_le_del_row A₁ hne hr₁).trans (Matrix.rank_transpose _).symm.le)))
private lemma reducesTo_preserves {V : Type*} [Fintype V] (G : SimpleGraph V) (σ : Sym2 V → ℤˣ)
    {S : Set V} [Fintype S] (hRed : ReducesTo G σ S) :
    signedRank (G.induce S) (induceSign σ S) = signedRank G σ ∧
    ((G.induce S).IsBipartite ↔ G.IsBipartite) ∧
    (HasNoIsolatedVertices G → HasNoIsolatedVertices (G.induce S)) := by
  classical
  suffices ∀ {T : Set V}, ReducesTo G σ T → ∀ (instT : Fintype T),
      @signedRank T instT (G.induce T) (induceSign σ T) = signedRank G σ ∧
      ((G.induce T).IsBipartite ↔ G.IsBipartite) ∧
      (HasNoIsolatedVertices G → HasNoIsolatedVertices (G.induce T)) from this hRed ‹_›
  intro T h; induction h with
  | refl =>
    intro instT
    have heq : IsSwitchingEquiv (G.induce Set.univ) (induceSign σ Set.univ) G σ :=
      (isSwitchingEquiv_def _ _ _ _).mpr ⟨⟨Equiv.Set.univ V, Iff.rfl⟩, fun _ ↦ 1,
        fun {a b} _ ↦ by simp [induceSign_mk]; rfl⟩
    refine ⟨@IsSwitchingEquiv.signedRank_eq _ _ instT _ _ _ _ _ heq,
      ⟨fun ⟨c⟩ ↦ ⟨c.comp ⟨fun v ↦ ⟨v, trivial⟩, id⟩⟩,
       fun ⟨c⟩ ↦ ⟨c.comp ⟨Subtype.val, id⟩⟩⟩, fun hno ↦ ?_⟩
    rw [hasNoIsolatedVertices_def] at hno ⊢
    intro ⟨v, _⟩; obtain ⟨w, hw⟩ := hno v; exact ⟨⟨w, trivial⟩, hw⟩
  | @step T _ x y hxy ih =>
    intro instT'; let iT : Fintype T := Fintype.ofFinite T; obtain ⟨hrkT, hbipT, hnoT⟩ := ih iT
    let iso : G.induce (T \ {x.1}) ≃g (G.induce T).induce ({x}ᶜ : Set T) :=
      ⟨⟨fun ⟨v, hT, hx⟩ ↦ ⟨⟨v, hT⟩, fun h ↦ hx (congrArg Subtype.val h)⟩,
        fun ⟨⟨v, hT⟩, hx⟩ ↦ ⟨v, hT, fun h ↦ hx (Subtype.ext h)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
    have hsw : IsSwitchingEquiv (G.induce (T \ {x.1})) (induceSign σ (T \ {x.1}))
        ((G.induce T).induce ({x}ᶜ : Set T)) (induceSign (induceSign σ T) ({x}ᶜ : Set T)) :=
      (isSwitchingEquiv_def _ _ _ _).mpr ⟨iso, fun _ ↦ 1, fun {a b} _ ↦ by simp; rfl⟩
    rcases (isMultiple_def _ _ x y).mp hxy with ⟨hne, hnb, k, hk⟩
    have iC : Fintype ({x}ᶜ : Set T) := Fintype.ofFinite _
    have hrow : (signedAdjMatrix (G.induce T) (induceSign σ T)).row x =
        ((k : ℤ) : ℝ) • (signedAdjMatrix (G.induce T) (induceSign σ T)).row y := by
      ext z; simp only [Matrix.row_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hxz : (G.induce T).Adj x z
      · have hyz : (G.induce T).Adj y z := (Set.ext_iff.mp hnb z).mp hxz
        rw [signedAdjMatrix_apply_of_adj hxz, signedAdjMatrix_apply_of_adj hyz, hk z hxz]
        push_cast; ring
      · have hyz : ¬ (G.induce T).Adj y z := fun h ↦ hxz ((Set.ext_iff.mp hnb z).mpr h)
        rw [signedAdjMatrix_apply_of_not_adj hxz, signedAdjMatrix_apply_of_not_adj hyz, mul_zero]
    have hrkDel : @signedRank ({x}ᶜ : Set T) iC ((G.induce T).induce ({x}ᶜ : Set T))
        (induceSign (induceSign σ T) ({x}ᶜ : Set T)) =
        @signedRank T iT (G.induce T) (induceSign σ T) := by
      rw [signedRank_def, signedRank_def, signedAdjMatrix_induce]
      exact rank_del_symm _ (isSymm_signedAdjMatrix _ _) hne hrow
    let f : T → ({x}ᶜ : Set T) := fun v ↦ if hv : v = x then ⟨y, hne.symm⟩ else ⟨v, hv⟩
    refine ⟨(@IsSwitchingEquiv.signedRank_eq _ _ instT' iC _ _ _ _ hsw).trans (hrkDel.trans hrkT),
      ⟨fun ⟨c⟩ ↦ hbipT.mp ⟨SimpleGraph.Coloring.mk (fun v ↦ c (iso.symm (f v))) fun {u v} huv ↦
        c.valid (iso.symm.map_adj_iff.mpr <| by
          by_cases hu : u = x <;> by_cases hv : v = x <;> simp only [f, hu, hv, ↓reduceDIte]
          exacts [absurd (hu ▸ hv ▸ huv) ((G.induce T).loopless.irrefl _),
            (Set.ext_iff.mp hnb v).mp (hu ▸ huv),
            ((Set.ext_iff.mp hnb u).mp (hv ▸ huv.symm)).symm, huv])⟩,
       fun hG ↦ let ⟨c⟩ := hbipT.mpr hG; ⟨c.comp ⟨fun v ↦ ⟨v.1, v.2.1⟩, id⟩⟩⟩,
      fun hno ↦ ?_⟩
    rw [hasNoIsolatedVertices_def] at hno ⊢
    intro ⟨v, hvT, _⟩
    have hno' := (hasNoIsolatedVertices_def _).mp (hnoT ((hasNoIsolatedVertices_def _).mpr hno))
    obtain ⟨w, hw⟩ := hno' ⟨v, hvT⟩
    by_cases hwx : w = x
    · exact ⟨⟨y.1, y.2, fun h ↦ hne (Subtype.ext h.symm)⟩,
        ((Set.ext_iff.mp hnb ⟨v, hvT⟩).mp (hwx ▸ hw.symm)).symm⟩
    · exact ⟨⟨w.1, w.2, fun h ↦ hwx (Subtype.ext h)⟩, hw⟩
private def seedM (k : Fin 3) (i j : Fin 2) : ℤ := match k.1, i.1, j.1 with
  | 0,0,0 | 0,1,1 | 1,0,0 | 1,0,1 | 1,1,1 | 2,0,0 | 2,0,1 | 2,1,0 => 1 | 2,1,1 => -1 | _,_,_ => 0
private def seedD (k : Fin 3) : ℤ := if k = 2 then -2 else 1
private def v4V (i : Fin 4) : ℤ × ℤ :=
  match i.1 with | 0 => (1, 0) | 1 => (0, 1) | 2 => (1, 1) | _ => (1, -1)
private def v4C (u0 u1 : ℤ) : Fin 4 × Bool :=
  if u1 = 0 then (0, decide (u0 = 1)) else if u0 = 0 then (1, decide (u1 = 1))
  else if u0 = u1 then (2, decide (u0 = 1)) else (3, decide (u0 = 1))
private def normSeed (m00 m01 m10 m11 : ℤ) : Fin 3 × Bool × Bool × Bool × Bool × Bool × Bool :=
  let py := decide (m00 = 0)
  let (a00, a01, a10, a11) := if py then (m01, m00, m11, m10) else (m00, m01, m10, m11)
  if a01 = 0 ∧ a10 = 0 then (0, false, py, decide (a00 = 1), decide (a11 = 1), true, true)
  else if a01 = 0 then let s := decide (a11 = 1); let c := if s then a10 else -a10
    (1, true, !py, s, decide (a00 = c), true, decide (c = 1))
  else if a10 = 0 then let s := decide (a00 = 1); let c := if s then a01 else -a01
    (1, false, py, s, decide (a11 = c), true, decide (c = 1))
  else if a11 = 0 then let s := decide (a01 = 1); let c := if s then a00 else -a00
    (1, false, !py, s, decide (a10 = c), true, decide (c = 1))
  else let s := decide (a00 = 1); let c := if s then a01 else -a01
    (2, false, py, s, decide (a10 = 1), true, decide (c = 1))
private def seedBilin (k : Fin 3) (i j : Fin 4) : ℤ :=
  (v4V i).1 * (seedM k 1 1 * (v4V j).1 - seedM k 0 1 * (v4V j).2) +
  (v4V i).2 * (-seedM k 1 0 * (v4V j).1 + seedM k 0 0 * (v4V j).2)
private def mask4 (p : Fin 4 → Bool) : Fin 16 :=
  ⟨∑ i : Fin 4, if p i then 2 ^ i.1 else 0, by
    have h : ∀ b0 b1 b2 b3 : Bool, (if b0 then 1 else 0) + (if b1 then 2 else 0) +
      (if b2 then 4 else 0) + (if b3 then 8 else 0) < 16 := by decide
    simpa [Fin.sum_univ_four] using h (p 0) (p 1) (p 2) (p 3)⟩
private def reqBits (k : Fin 3) : Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  match k.1 with | 0 => (0, 1, 0, 1) | 1 => (2, 1, 0, 2) | _ => (2, 3, 2, 3)
private def fig2E (k : Fin 3) (mx my : ℕ) : Fin 7 × (Fin 4 → ℕ) × (Fin 4 → ℕ) × ℕ × ℕ :=
  match k.1, mx, my with
  | 0,3,3 => (0,![0,1,0,0],![2,3,0,0],12,12) | 0,3,7 => (2,![1,3,0,0],![0,4,2,0],12,8)
  | 0,3,11 => (2,![1,3,0,0],![0,4,0,2],14,6) | 0,3,15 => (5,![0,2,0,0],![4,5,1,3],12,8)
  | 0,7,3 => (2,![0,4,2,0],![1,3,0,0],8,12) | 0,7,11 => (6,![0,2,4,0],![5,3,0,1],14,7)
  | 0,11,3 => (2,![0,4,0,2],![1,3,0,0],6,14) | 0,11,7 => (6,![0,2,0,4],![5,3,1,0],12,9)
  | 0,15,3 => (5,![4,5,1,3],![0,2,0,0],8,12) | 1,6,5 => (1,![0,0,2,0],![3,0,1,0],9,10)
  | 1,6,7 => (2,![0,1,3,0],![4,0,2,0],9,8) | 1,6,13 => (4,![0,2,0,0],![4,0,1,3],9,10)
  | 1,6,15 => (5,![0,0,2,0],![5,4,1,3],9,0) | 1,7,5 => (2,![0,4,2,0],![1,0,3,0],8,10)
  | 1,7,7 => (6,![0,2,4,0],![5,1,3,0],14,15) | 1,14,5 => (4,![0,4,1,3],![2,0,0,0],1,10)
  | 1,15,5 => (5,![4,5,1,3],![0,0,2,0],8,10) | 2,12,12 => (3,![0,0,0,2],![0,0,1,3],3,11)
  | 2,12,13 => (4,![0,0,0,2],![4,0,1,3],3,10) | 2,12,14 => (4,![0,0,2,0],![0,4,1,3],3,1)
  | 2,12,15 => (5,![0,0,0,2],![4,5,1,3],3,8) | 2,13,12 => (4,![4,0,1,3],![0,0,0,2],10,3)
  | 2,14,12 => (4,![0,4,1,3],![0,0,2,0],1,3) | 2,15,12 => (5,![4,5,1,3],![0,0,0,2],8,3)
  | _,_,_ => (0,![0,0,0,0],![0,0,0,0],0,0)
private def sideOk (m : ℕ) (f : Fin 4 → ℕ) (n : ℕ) (ed : List (ℕ × ℕ × Bool)) : Bool :=
  ((List.finRange 4).all fun i ↦ !m.testBit i.1 || decide (f i < n)) &&
  ((List.finRange 4).all fun i₁ ↦ (List.finRange 4).all fun i₂ ↦
    !(m.testBit i₁.1 && m.testBit i₂.1 && decide (f i₁ = f i₂)) || i₁ == i₂) &&
  ((List.finRange 4).all fun i₁ ↦ (List.finRange 4).all fun i₂ ↦
    !(m.testBit i₁.1 && m.testBit i₂.1) || decide (specMatEntry ed (f i₁) (f i₂) = 0))
private def sideProp (m : ℕ) (f : Fin 4 → ℕ) (n : ℕ) (ed : List (ℕ × ℕ × Bool)) : Prop :=
  (∀ i : Fin 4, m.testBit i.1 = true → f i < n) ∧
  (∀ i₁ i₂ : Fin 4, m.testBit i₁.1 = true → m.testBit i₂.1 = true → f i₁ = f i₂ → i₁ = i₂) ∧
  (∀ i₁ i₂ : Fin 4, m.testBit i₁.1 = true → m.testBit i₂.1 = true →
    specMatEntry ed (f i₁) (f i₂) = 0)
private def fig2ECheck (k : Fin 3) (mx my : Fin 16) : Bool :=
  let (fig, fx, fy, sxm, sym) := fig2E k mx.1 my.1; let ed := (figure2Spec fig).2
  !((List.finRange 4).all fun i ↦ (List.finRange 4).all fun j ↦
      !(mx.1.testBit i.1 && my.1.testBit j.1) ||
        decide (seedBilin k i j = 0 ∨ seedBilin k i j = seedD k ∨ seedBilin k i j = -seedD k)) ||
  (sideOk mx.1 fx (figure2Spec fig).1 ed && sideOk my.1 fy (figure2Spec fig).1 ed &&
   ((List.finRange 4).all fun i ↦ (List.finRange 4).all fun j ↦
     !(mx.1.testBit i.1 && my.1.testBit j.1) ||
       (decide (fx i ≠ fy j) && decide (seedD k * specMatEntry ed (fx i) (fy j) =
         sOfB (sxm.testBit i.1) * seedBilin k i j * sOfB (sym.testBit j.1)))) &&
   ((List.finRange (figure2Spec fig).1).all fun w ↦
     ((List.finRange 4).any fun i ↦ mx.1.testBit i.1 && decide (fx i = w.1)) ||
     ((List.finRange 4).any fun j ↦ my.1.testBit j.1 && decide (fy j = w.1))))
private lemma fig2E_ok (k : Fin 3) (mx my : Fin 16)
    (hx0 : mx.1.testBit (reqBits k).1.1 = true) (hx1 : mx.1.testBit (reqBits k).2.1.1 = true)
    (hy0 : my.1.testBit (reqBits k).2.2.1.1 = true)
    (hy1 : my.1.testBit (reqBits k).2.2.2.1 = true)
    (hval : ∀ i j : Fin 4, mx.1.testBit i.1 = true → my.1.testBit j.1 = true →
      seedBilin k i j = 0 ∨ seedBilin k i j = seedD k ∨ seedBilin k i j = -seedD k) :
    let (fig, fx, fy, sxm, sym) := fig2E k mx.1 my.1; let p := figure2Spec fig
    sideProp mx.1 fx p.1 p.2 ∧ sideProp my.1 fy p.1 p.2 ∧
    (∀ i j : Fin 4, mx.1.testBit i.1 = true → my.1.testBit j.1 = true → fx i ≠ fy j ∧
      seedD k * specMatEntry p.2 (fx i) (fy j) =
        sOfB (sxm.testBit i.1) * seedBilin k i j * sOfB (sym.testBit j.1)) ∧
    (∀ w : Fin p.1, (∃ i : Fin 4, mx.1.testBit i.1 = true ∧ fx i = w.1) ∨
      (∃ j : Fin 4, my.1.testBit j.1 = true ∧ fy j = w.1)) := by
  have hall : (List.finRange 3).all (fun k ↦ ((List.finRange 16).filter fun m ↦
      m.1.testBit (reqBits k).1.1 && m.1.testBit (reqBits k).2.1.1).all fun mx ↦
      ((List.finRange 16).filter fun m ↦ m.1.testBit (reqBits k).2.2.1.1 &&
        m.1.testBit (reqBits k).2.2.2.1).all fun my ↦ fig2ECheck k mx my) = true := by decide
  have hok := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hall k
    (List.mem_finRange k)) mx (List.mem_filter.mpr ⟨List.mem_finRange mx, by simp [hx0, hx1]⟩)) my
    (List.mem_filter.mpr ⟨List.mem_finRange my, by simp [hy0, hy1]⟩)
  have hvb : ((List.finRange 4).all fun i ↦ (List.finRange 4).all fun j ↦
      !(mx.1.testBit i.1 && my.1.testBit j.1) || decide (seedBilin k i j = 0 ∨
        seedBilin k i j = seedD k ∨ seedBilin k i j = -seedD k)) = true :=
    List.all_eq_true.mpr fun i _ ↦ List.all_eq_true.mpr fun j _ ↦ by
      by_cases h1 : mx.1.testBit i.1 = true <;> by_cases h2 : my.1.testBit j.1 = true
      · simp only [h1, h2, Bool.and_true, Bool.not_true, Bool.false_or, decide_eq_true_eq]
        exact hval i j h1 h2
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
  have hs {m f n ed} (h : sideOk m f n ed = true) : sideProp m f n ed := by
    simp only [sideOk, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
      Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_eq_eq_false_or_eq_false,
      decide_eq_true_eq, beq_iff_eq] at h; rcases h with ⟨⟨h1, h2⟩, h3⟩
    exact ⟨fun i hi ↦ (h1 i).resolve_left (by simp [hi]), fun i₁ i₂ h1' h2' heq ↦
      (h2 i₁ i₂).resolve_left (by simp [h1', h2', heq]),
      fun i₁ i₂ h1' h2' ↦ (h3 i₁ i₂).resolve_left (by simp [h1', h2'])⟩
  simp only [fig2ECheck, hvb, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true,
    List.any_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_eq_eq_false_or_eq_false, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨hx, hy⟩, hij⟩, hsurj⟩
  exact ⟨hs hx, hs hy, fun i j hi hj ↦ (hij i j).resolve_left (by simp [hi, hj]),
    fun w ↦ (hsurj w).elim (fun ⟨i, _, hi⟩ ↦ Or.inl ⟨i, hi⟩) fun ⟨j, _, hj⟩ ↦ Or.inr ⟨j, hj⟩⟩
private lemma det3_bilin (k : Fin 3) (s00 s01 s10 s11 b : ℤ) (sx0 sx1 sy0 sy1 : Bool)
    (u0 u1 v0 v1 : ℤ)
    (hdetR : (Matrix.of ![![(s00 : ℝ), s01, v0], ![s10, s11, v1], ![u0, u1, b]]).det = 0)
    (h00 : sOfB sx0 * s00 * sOfB sy0 = seedM k 0 0)
    (h01 : sOfB sx0 * s01 * sOfB sy1 = seedM k 0 1)
    (h10 : sOfB sx1 * s10 * sOfB sy0 = seedM k 1 0)
    (h11 : sOfB sx1 * s11 * sOfB sy1 = seedM k 1 1) :
    seedD k * b = (u0 * sOfB sy0) * (seedM k 1 1 * (sOfB sx0 * v0) -
        seedM k 0 1 * (sOfB sx1 * v1)) + (u1 * sOfB sy1) * (-seedM k 1 0 * (sOfB sx0 * v0) +
        seedM k 0 0 * (sOfB sx1 * v1)) := by
  let M : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of
    ![![sOfB sx0 * s00 * sOfB sy0, sOfB sx0 * s01 * sOfB sy1, sOfB sx0 * v0],
      ![sOfB sx1 * s10 * sOfB sy0, sOfB sx1 * s11 * sOfB sy1, sOfB sx1 * v1],
      ![u0 * sOfB sy0, u1 * sOfB sy1, b]]
  have hMR : M.map (Int.cast : ℤ → ℝ) = Matrix.diagonal ![(sOfB sx0 : ℝ), sOfB sx1, 1] *
      Matrix.of ![![(s00 : ℝ), s01, v0], ![s10, s11, v1], ![u0, u1, b]] *
      Matrix.diagonal ![(sOfB sy0 : ℝ), sOfB sy1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, mul_assoc, mul_left_comm, mul_comm]
  have hm0 : M.det = 0 := Int.cast_injective (α := ℝ) (by
    have h1 : (M.map (Int.cast : ℤ → ℝ)).det = 0 := by
      rw [hMR, Matrix.det_mul, Matrix.det_mul, hdetR, mul_zero, zero_mul]
    rw [← show (M.map (Int.cast : ℤ → ℝ)).det = ((M.det : ℤ) : ℝ) from
      by simpa using ((Int.castRingHom ℝ).map_det M).symm, h1, Int.cast_zero])
  rw [Matrix.det_fin_three, show M 0 0 = seedM k 0 0 from h00, show M 0 1 = seedM k 0 1 from h01,
    show M 1 0 = seedM k 1 0 from h10, show M 1 1 = seedM k 1 1 from h11,
    show M 0 2 = sOfB sx0 * v0 from rfl, show M 1 2 = sOfB sx1 * v1 from rfl,
    show M 2 0 = u0 * sOfB sy0 from rfl, show M 2 1 = u1 * sOfB sy1 from rfl,
    show M 2 2 = b from rfl] at hm0
  have hsd : seedM k 0 0 * seedM k 1 1 - seedM k 0 1 * seedM k 1 0 = seedD k := by
    fin_cases k <;> decide
  rw [← hsd]; linarith
private lemma biadj_inj {V : Type*} (H : SimpleGraph V) (τ : Sym2 V → ℤˣ)
    (hMul : IsMultipleFree H τ) {X Y : Set V} (hBip : H.IsBipartiteWith X Y)
    (hc : X ∪ Y = Set.univ) (intB : X → Y → ℤ)
    (hB : ∀ x y, (intB x y : ℝ) = signedAdjMatrix H τ x.1 y.1)
    {x₁ x₂ : X} {s : ℤˣ} (hxy : ∀ y : Y, intB x₁ y = (s : ℤ) * intB x₂ y) : x₁ = x₂ := by
  rw [isMultipleFree_def] at hMul; by_contra hne; apply hMul x₁.1 x₂.1; rw [isMultiple_def]
  have ha (x : X) (z : V) (hz : z ∈ Y) : H.Adj x.1 z ↔ intB x ⟨z, hz⟩ ≠ 0 := by
    rw [← Int.cast_ne_zero (α := ℝ), hB, ne_eq, signedAdj_eq0_iff, not_not]
  refine ⟨fun h ↦ hne (Subtype.ext h), Set.ext fun z ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩, s, fun z hz ↦ ?_⟩
  · have hY := bip_mem_other hBip hc x₁.2 h
    exact (ha x₂ z hY).mpr fun hz2 ↦ (ha x₁ z hY).mp h (by rw [hxy ⟨z, hY⟩, hz2, mul_zero])
  · have hY := bip_mem_other hBip hc x₂.2 h
    exact (ha x₁ z hY).mpr
      (by rw [hxy ⟨z, hY⟩]; exact mul_ne_zero (Units.ne_zero _) ((ha x₂ z hY).mp h))
  · have hz' : H.Adj x₁.1 z := hz; have hY := bip_mem_other hBip hc x₁.2 hz'
    have hx2 : H.Adj x₂.1 z :=
      (ha x₂ z hY).mpr fun hz2 ↦ (ha x₁ z hY).mp hz' (by rw [hxy ⟨z, hY⟩, hz2, mul_zero])
    exact Units.ext (Int.cast_injective (α := ℝ) (by
      have h1 := congrArg (Int.cast : ℤ → ℝ) (hxy ⟨z, hY⟩)
      simpa [hB, signedAdjMatrix_apply_of_adj hz', signedAdjMatrix_apply_of_adj hx2] using h1))
private lemma switch_rank4_biadj {V : Type*} [Finite V] (H : SimpleGraph V) (τ : Sym2 V → ℤˣ)
    (hNoIso : HasNoIsolatedVertices H) (hMul : IsMultipleFree H τ) {X Y : Set V}
    [Fintype Y] (hBip : H.IsBipartiteWith X Y) (hc : X ∪ Y = Set.univ) (hrkB :
      ((signedAdjMatrix H τ).submatrix (Subtype.val : X → V) (Subtype.val : Y → V)).rank = 2) :
    IsSwitchingEquivFigure2 H τ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype X := Fintype.ofFinite X
  let B : Matrix X Y ℝ := (signedAdjMatrix H τ).submatrix Subtype.val Subtype.val
  let intB (x : X) (y : Y) : ℤ := if H.Adj x.1 y.1 then (τ s(x.1, y.1) : ℤ) else 0
  have hintB (x : X) (y : Y) : (intB x y : ℝ) = B x y := by
    by_cases h : H.Adj x.1 y.1 <;> simp [B, intB, h]
  have hint_mem (x : X) (y : Y) : ∃ t : Fin 3, intB x y = aOfF t := by
    by_cases h : H.Adj x.1 y.1
    · rcases Int.units_eq_one_or (τ s(x.1, y.1)) with h1 | h1 <;>
        [exact ⟨1, by simp [intB, h, h1, aOfF]⟩; exact ⟨2, by simp [intB, h, h1, aOfF]⟩]
    · exact ⟨0, by simp [intB, h, aOfF]⟩
  obtain ⟨x₀, x₁, y₀, y₁, hdet2⟩ : ∃ x₀ x₁ y₀ y₁, (B.submatrix ![x₀, x₁] ![y₀, y₁]).det ≠ 0 := by
    by_contra hnone; push Not at hnone
    by_cases hz : ∀ x y, B x y = 0
    · have h0 : B = 0 := Matrix.ext hz; have hrb : B.rank = 2 := hrkB
      rw [h0, Matrix.rank_zero] at hrb; omega
    push Not at hz; obtain ⟨x₀, y₀, _⟩ := hz
    have hB : B = Matrix.vecMulVec (fun x ↦ B x y₀ / B x₀ y₀) (fun y ↦ B x₀ y) := by
      ext x y; have hd := hnone x₀ x y₀ y; rw [Matrix.det_fin_two] at hd
      simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.vecMulVec_apply] at hd ⊢; field_simp; linarith
    have hle := Matrix.rank_vecMulVec_le (fun x ↦ B x y₀ / B x₀ y₀) (fun y ↦ B x₀ y)
    have hrb : B.rank = 2 := hrkB; rw [← hB, hrb] at hle; omega
  obtain ⟨t00, ht00⟩ := hint_mem x₀ y₀; obtain ⟨t01, ht01⟩ := hint_mem x₀ y₁
  obtain ⟨t10, ht10⟩ := hint_mem x₁ y₀; obtain ⟨t11, ht11⟩ := hint_mem x₁ y₁
  have hdet2_int : aOfF t00 * aOfF t11 - aOfF t01 * aOfF t10 ≠ 0 := fun h0 ↦ hdet2 (by
    rw [Matrix.det_fin_two]; simp only [Matrix.submatrix_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, ← hintB, ht00, ht01, ht10, ht11]; exact_mod_cast h0)
  rcases hns : normSeed (aOfF t00) (aOfF t01) (aOfF t10) (aOfF t11) with
    ⟨k, px, py, sx0, sx1, sy0, sy1⟩
  let r (i : Fin 2) : X := ![x₀, x₁] (if px then 1 - i else i)
  let c (j : Fin 2) : Y := ![y₀, y₁] (if py then 1 - j else j)
  let sxB (i : Fin 2) : Bool := if i = 0 then sx0 else sx1
  let syB (j : Fin 2) : Bool := if j = 0 then sy0 else sy1
  have hnorm (i j : Fin 2) : sOfB (sxB i) * intB (r i) (c j) * sOfB (syB j) = seedM k i j := by
    have hnd : ∀ (t00 t01 t10 t11 : Fin 3), aOfF t00 * aOfF t11 - aOfF t01 * aOfF t10 ≠ 0 →
        let (k, px, py, sx0, sx1, sy0, sy1) :=
          normSeed (aOfF t00) (aOfF t01) (aOfF t10) (aOfF t11)
        ∀ i j : Fin 2, sOfB (if i = 0 then sx0 else sx1) * (if (if px then 1 - i else i) = 0 then
          (if (if py then 1 - j else j) = 0 then aOfF t00 else aOfF t01) else
          (if (if py then 1 - j else j) = 0 then aOfF t10 else aOfF t11)) *
          sOfB (if j = 0 then sy0 else sy1) = seedM k i j := by decide
    have hs := hnd t00 t01 t10 t11 hdet2_int; rw [hns] at hs; dsimp only at hs
    have hme : (if (if px then 1 - i else i) = 0 then (if (if py then 1 - j else j) = 0 then
        aOfF t00 else aOfF t01) else (if (if py then 1 - j else j) = 0 then aOfF t10 else
        aOfF t11)) = intB (r i) (c j) := by
      fin_cases i <;> fin_cases j <;> cases px <;> cases py <;>
        simp [r, c, ht00, ht01, ht10, ht11]
    simpa [hme, sxB, syB] using hs i j
  let uX (x : X) : ℤ × ℤ := (intB x (c 0) * sOfB (syB 0), intB x (c 1) * sOfB (syB 1))
  let vY (y : Y) : ℤ × ℤ := (sOfB (sxB 0) * intB (r 0) y, sOfB (sxB 1) * intB (r 1) y)
  have hdne : seedD k ≠ 0 := by fin_cases k <;> decide
  have hbilin (x : X) (y : Y) : seedD k * intB x y = (uX x).1 * (seedM k 1 1 * (vY y).1 -
      seedM k 0 1 * (vY y).2) + (uX x).2 * (-seedM k 1 0 * (vY y).1 +
      seedM k 0 0 * (vY y).2) := by
    have hdet3 : (Matrix.of ![![(intB (r 0) (c 0) : ℝ), intB (r 0) (c 1), intB (r 0) y],
        ![intB (r 1) (c 0), intB (r 1) (c 1), intB (r 1) y],
        ![intB x (c 0), intB x (c 1), intB x y]]).det = 0 := by
      by_contra hne
      have hle : (B.submatrix ![r 0, r 1, x] ![c 0, c 1, y]).rank ≤ 2 := by
        have h := Matrix.rank_submatrix_le B ![r 0, r 1, x] ![c 0, c 1, y]; rwa [hrkB] at h
      rw [Matrix.rank_of_det_ne_zero (by convert hne; ext i j; fin_cases i <;> fin_cases j <;>
        simp [← hintB]), Fintype.card_fin] at hle; omega
    exact det3_bilin k _ _ _ _ (intB x y) sx0 sx1 sy0 sy1 (intB x (c 0)) (intB x (c 1))
      (intB (r 0) y) (intB (r 1) y) hdet3 (hnorm 0 0) (hnorm 0 1) (hnorm 1 0) (hnorm 1 1)
  have hv4C_mul : ∀ (t0 t1 : Fin 3) (b0 b1 : Bool),
      ¬ (aOfF t0 * sOfB b0 = 0 ∧ aOfF t1 * sOfB b1 = 0) → let u0 := aOfF t0 * sOfB b0
      let u1 := aOfF t1 * sOfB b1; sOfB (v4C u0 u1).2 * (v4V (v4C u0 u1).1).1 = u0 ∧
      sOfB (v4C u0 u1).2 * (v4V (v4C u0 u1).1).2 = u1 := by decide
  let ax (x : X) := (v4C (uX x).1 (uX x).2).1; let sx (x : X) := (v4C (uX x).1 (uX x).2).2
  let by_ (y : Y) := (v4C (vY y).1 (vY y).2).1; let sy (y : Y) := (v4C (vY y).1 (vY y).2).2
  have huX_rep (x : X) :
      sOfB (sx x) * (v4V (ax x)).1 = (uX x).1 ∧ sOfB (sx x) * (v4V (ax x)).2 = (uX x).2 := by
    obtain ⟨t0, ht0⟩ := hint_mem x (c 0); obtain ⟨t1, ht1⟩ := hint_mem x (c 1)
    have hnz : ¬ (aOfF t0 * sOfB (syB 0) = 0 ∧ aOfF t1 * sOfB (syB 1) = 0) := by
      rintro ⟨h0, h1⟩; obtain ⟨w, hwx⟩ := (hasNoIsolatedVertices_def H).mp hNoIso x.1
      have hbi := hbilin x ⟨w, bip_mem_other hBip hc x.2 hwx⟩
      have hx0 : (uX x).1 = 0 := by simp [uX, ht0, h0]
      have hx1 : (uX x).2 = 0 := by simp [uX, ht1, h1]
      rw [hx0, hx1] at hbi
      have hz := (mul_eq_zero.mp (by simpa using hbi)).resolve_left hdne
      simp [intB, show H.Adj x.1 w from hwx, Units.ne_zero] at hz
    simpa [uX, ax, sx, ht0, ht1] using hv4C_mul t0 t1 (syB 0) (syB 1) hnz
  have hvY_rep (y : Y) :
      sOfB (sy y) * (v4V (by_ y)).1 = (vY y).1 ∧ sOfB (sy y) * (v4V (by_ y)).2 = (vY y).2 := by
    obtain ⟨t0, ht0⟩ := hint_mem (r 0) y; obtain ⟨t1, ht1⟩ := hint_mem (r 1) y
    have hnz : ¬ (aOfF t0 * sOfB (sxB 0) = 0 ∧ aOfF t1 * sOfB (sxB 1) = 0) := by
      rintro ⟨h0, h1⟩; obtain ⟨w, hw⟩ := (hasNoIsolatedVertices_def H).mp hNoIso y.1
      have hbi := hbilin ⟨w, bip_mem_other hBip.symm (Set.union_comm X Y ▸ hc) y.2 hw⟩ y
      have hy0 : (vY y).1 = 0 := by simp [vY, ht0, mul_comm, h0]
      have hy1 : (vY y).2 = 0 := by simp [vY, ht1, mul_comm, h1]
      rw [hy0, hy1] at hbi
      have hz := (mul_eq_zero.mp (by simpa using hbi)).resolve_left hdne
      simp [intB, SimpleGraph.adj_symm _ hw, Units.ne_zero] at hz
    simpa [vY, by_, sy, ht0, ht1, mul_comm] using hv4C_mul t0 t1 (sxB 0) (sxB 1) hnz
  have hbilin_v4 (x : X) (y : Y) :
      seedD k * intB x y = sOfB (sx x) * seedBilin k (ax x) (by_ y) * sOfB (sy y) := by
    have h1 := hbilin x y
    rw [← (huX_rep x).1, ← (huX_rep x).2, ← (hvY_rep y).1, ← (hvY_rep y).2] at h1
    rw [h1]; simp only [seedBilin]; ring
  have hs_mul : ∀ b₁ b₂ : Bool, sOfB (b₁ == b₂) * sOfB b₂ = sOfB b₁ := by decide
  have hax_inj : Function.Injective ax := fun x₁ x₂ hax ↦ biadj_inj H τ hMul hBip hc intB hintB
    (s := uOfB (sx x₁ == sx x₂)) fun y ↦ Int.eq_of_mul_eq_mul_left hdne <| by
      have h1 := hbilin_v4 x₁ y; have h2 := hbilin_v4 x₂ y
      rw [hax, ← hs_mul (sx x₁) (sx x₂)] at h1; rw [uOfB_coe]
      linear_combination h1 - sOfB (sx x₁ == sx x₂) * h2
  have hby_inj : Function.Injective by_ := fun y₁ y₂ hby ↦
    biadj_inj H τ hMul hBip.symm (Set.union_comm X Y ▸ hc) (fun y x ↦ intB x y)
      (fun y x ↦ (hintB x y).trans (by simpa [B] using (isSymm_signedAdjMatrix H τ).apply y.1 x.1))
      (s := uOfB (sy y₁ == sy y₂)) fun x ↦ Int.eq_of_mul_eq_mul_left hdne <| by
        have h1 := hbilin_v4 x y₁; have h2 := hbilin_v4 x y₂
        rw [hby, ← hs_mul (sy y₁) (sy y₂)] at h1; rw [uOfB_coe]
        linear_combination h1 - sOfB (sy y₁ == sy y₂) * h2
  have hmask4 (p : Fin 4 → Bool) (i : Fin 4) : (mask4 p).1.testBit i.1 = p i := by
    have h : ∀ (b0 b1 b2 b3 : Bool) (j : Fin 4), ((if b0 then 1 else 0) +
      (if b1 then 2 else 0) + (if b2 then 4 else 0) +
      (if b3 then 8 else 0)).testBit j.1 = ![b0, b1, b2, b3] j := by decide
    have hp : ![p 0, p 1, p 2, p 3] i = p i := by fin_cases i <;> rfl
    simpa [mask4, Fin.sum_univ_four, hp] using h (p 0) (p 1) (p 2) (p 3) i
  let mx := mask4 fun i ↦ decide (∃ x : X, ax x = i)
  let my := mask4 fun j ↦ decide (∃ y : Y, by_ y = j)
  have hmx (i : Fin 4) : mx.1.testBit i.1 = true ↔ ∃ x : X, ax x = i := by simp [mx, hmask4]
  have hmy (j : Fin 4) : my.1.testBit j.1 = true ↔ ∃ y : Y, by_ y = j := by simp [my, hmask4]
  have huX_r (i : Fin 2) : uX (r i) = (sOfB (sxB i) * seedM k i 0, sOfB (sxB i) * seedM k i 1) :=
    Prod.ext (by rw [← hnorm i 0]; dsimp [uX]; rw [← mul_assoc, ← mul_assoc, sOfB_sq, one_mul])
      (by rw [← hnorm i 1]; dsimp [uX]; rw [← mul_assoc, ← mul_assoc, sOfB_sq, one_mul])
  have hvY_c (j : Fin 2) : vY (c j) = (sOfB (syB j) * seedM k 0 j, sOfB (syB j) * seedM k 1 j) :=
    Prod.ext (by
        rw [← hnorm 0 j]; dsimp [vY]
        linear_combination (sOfB (sxB 0) * intB (r 0) (c j)) * (-sOfB_sq (syB j)))
      (by
        rw [← hnorm 1 j]; dsimp [vY]
        linear_combination (sOfB (sxB 1) * intB (r 1) (c j)) * (-sOfB_sq (syB j)))
  have hreq : ∀ (k : Fin 3) (b : Bool),
      (v4C (sOfB b * seedM k 0 0) (sOfB b * seedM k 0 1)).1 = (reqBits k).1 ∧
      (v4C (sOfB b * seedM k 1 0) (sOfB b * seedM k 1 1)).1 = (reqBits k).2.1 ∧
      (v4C (sOfB b * seedM k 0 0) (sOfB b * seedM k 1 0)).1 = (reqBits k).2.2.1 ∧
      (v4C (sOfB b * seedM k 0 1) (sOfB b * seedM k 1 1)).1 = (reqBits k).2.2.2 := by decide
  have hval : ∀ i j : Fin 4, mx.1.testBit i.1 = true → my.1.testBit j.1 = true →
      seedBilin k i j = 0 ∨ seedBilin k i j = seedD k ∨ seedBilin k i j = -seedD k := by
    intro i j hi hj; obtain ⟨x, rfl⟩ := (hmx i).mp hi; obtain ⟨y, rfl⟩ := (hmy j).mp hj
    rcases hint_mem x y with ⟨t, ht⟩
    have hsb : seedBilin k (ax x) (by_ y) = sOfB (sx x) * (seedD k * aOfF t) * sOfB (sy y) := by
      have h1 := hbilin_v4 x y; rw [ht] at h1
      calc seedBilin k (ax x) (by_ y) = (sOfB (sx x) * sOfB (sx x)) * seedBilin k (ax x) (by_ y) *
            (sOfB (sy y) * sOfB (sy y)) := by rw [sOfB_sq, sOfB_sq, one_mul, mul_one]
        _ = _ := by linear_combination sOfB (sx x) * sOfB (sy y) * (-h1)
    rw [hsb]; fin_cases t <;> cases sx x <;> cases sy y <;> simp [aOfF, sOfB]
  have hok_all := fig2E_ok k mx my ((hmx _).mpr ⟨r 0, by simp [ax, huX_r 0, (hreq k (sxB 0)).1]⟩)
    ((hmx _).mpr ⟨r 1, by simp [ax, huX_r 1, (hreq k (sxB 1)).2.1]⟩)
    ((hmy _).mpr ⟨c 0, by simp [by_, hvY_c 0, (hreq k (syB 0)).2.2.1]⟩)
    ((hmy _).mpr ⟨c 1, by simp [by_, hvY_c 1, (hreq k (syB 1)).2.2.2]⟩) hval
  rcases hlu : fig2E k mx.1 my.1 with ⟨fig, fx, fy, sxm, sym⟩; rw [hlu] at hok_all
  rcases hok_all with ⟨⟨hbx, hinjX, hzzX⟩, ⟨hby, hinjY, hzzY⟩, hmatch, hsurj⟩
  let eB := bipEquiv hBip hc
  let fSum : X ⊕ Y → Fin (figure2Spec fig).1 := Sum.elim
    (fun x ↦ ⟨fx (ax x), hbx _ ((hmx _).mpr ⟨x, rfl⟩)⟩)
    (fun y ↦ ⟨fy (by_ y), hby _ ((hmy _).mpr ⟨y, rfl⟩)⟩)
  have hfSum_bij : Function.Bijective fSum := ⟨fun u v huv ↦ by
    rcases u with x | y <;> rcases v with x' | y'
    · exact congrArg Sum.inl (hax_inj (hinjX _ _ ((hmx _).mpr ⟨x, rfl⟩) ((hmx _).mpr ⟨x', rfl⟩)
        (congrArg Fin.val huv)))
    · exact absurd (congrArg Fin.val huv)
        (hmatch _ _ ((hmx _).mpr ⟨x, rfl⟩) ((hmy _).mpr ⟨y', rfl⟩)).1
    · exact absurd (congrArg Fin.val huv).symm
        (hmatch _ _ ((hmx _).mpr ⟨x', rfl⟩) ((hmy _).mpr ⟨y, rfl⟩)).1
    · exact congrArg Sum.inr (hby_inj (hinjY _ _ ((hmy _).mpr ⟨y, rfl⟩) ((hmy _).mpr ⟨y', rfl⟩)
        (congrArg Fin.val huv))),
    fun w ↦ (hsurj w).elim (fun ⟨i, hi, hfi⟩ ↦ let ⟨x, hx⟩ := (hmx i).mp hi
        ⟨Sum.inl x, Fin.ext (by simp [fSum, hx, hfi])⟩)
      fun ⟨j, hj, hfj⟩ ↦ let ⟨y, hy⟩ := (hmy j).mp hj
        ⟨Sum.inr y, Fin.ext (by simp [fSum, hy, hfj])⟩⟩
  have hmat_xy (x : X) (y : Y) : specMatEntry (figure2Spec fig).2 (fx (ax x)) (fy (by_ y)) =
      sOfB (sxm.testBit (ax x).1 == sx x) * intB x y * sOfB (sym.testBit (by_ y).1 == sy y) := by
    apply Int.eq_of_mul_eq_mul_left hdne
    have hmn := (hmatch (ax x) (by_ y) ((hmx _).mpr ⟨x, rfl⟩) ((hmy _).mpr ⟨y, rfl⟩)).2
    rw [hmn, ← hs_mul (sxm.testBit (ax x).1) (sx x), ← hs_mul (sym.testBit (by_ y).1) (sy y)]
    linear_combination sOfB (sxm.testBit (ax x).1 == sx x) *
      sOfB (sym.testBit (by_ y).1 == sy y) * (-hbilin_v4 x y)
  have hsne : ∀ b : Bool, sOfB b ≠ 0 := by decide
  have hxy_adj (x : X) (y : Y) :
      H.Adj x.1 y.1 ↔ (figure2Graph fig).Adj (fSum (Sum.inl x)) (fSum (Sum.inr y)) := by
    rw [figure2Graph_def, ← specMatEntry_ne0_iff]; dsimp [fSum]; rw [hmat_xy x y]
    by_cases had : H.Adj x.1 y.1 <;> simp [intB, had, Units.ne_zero, hsne]
  have he_adj (a b : X ⊕ Y) :
      H.Adj (eB a) (eB b) ↔ (figure2Graph fig).Adj (fSum a) (fSum b) := by
    rcases a with x | y <;> rcases b with x' | y'
    · refine iff_of_false (fun h ↦ Set.disjoint_left.mp hBip.disjoint x'.2
        (hBip.mem_of_mem_adj x.2 h)) fun h ↦ ?_
      rw [figure2Graph_def, ← specMatEntry_ne0_iff] at h
      exact h (hzzX _ _ ((hmx _).mpr ⟨x, rfl⟩) ((hmx _).mpr ⟨x', rfl⟩))
    · exact hxy_adj x y'
    · rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (figure2Graph fig)]; exact hxy_adj x' y
    · refine iff_of_false (fun h ↦ Set.disjoint_right.mp hBip.disjoint y'.2
        (hBip.mem_of_mem_adj' y.2 h.symm)) fun h ↦ ?_
      rw [figure2Graph_def, ← specMatEntry_ne0_iff] at h
      exact h (hzzY _ _ ((hmy _).mpr ⟨y, rfl⟩) ((hmy _).mpr ⟨y', rfl⟩))
  let χS : X ⊕ Y → ℤˣ := Sum.elim (fun x ↦ uOfB (sxm.testBit (ax x).1 == sx x))
    fun y ↦ uOfB (sym.testBit (by_ y).1 == sy y)
  have hsw_pair (x : X) (y : Y) (hxy : H.Adj x.1 y.1) :
      figure2Sign fig s(fSum (Sum.inl x), fSum (Sum.inr y)) =
        χS (Sum.inl x) * τ s(x.1, y.1) * χS (Sum.inr y) := by
    have hadf : (specGraph (figure2Spec fig).1 (figure2Spec fig).2).Adj
        (fSum (Sum.inl x)) (fSum (Sum.inr y)) :=
      figure2Graph_def fig ▸ (hxy_adj x y).mp hxy
    have hm := congrFun (congrFun (signedAdj_specGraph (figure2Spec fig).1 (figure2Spec fig).2)
      (fSum (Sum.inl x))) (fSum (Sum.inr y))
    rw [signedAdjMatrix_apply_of_adj hadf] at hm
    have hspec : (figure2Sign fig s(fSum (Sum.inl x), fSum (Sum.inr y)) : ℤ) =
        specMatEntry (figure2Spec fig).2 (fx (ax x)) (fy (by_ y)) := by
      rw [figure2Sign_def]; exact Int.cast_injective (α := ℝ) (by simpa [fSum] using hm)
    apply Units.ext; rw [hspec, hmat_xy x y]; simp [χS, Units.val_mul, uOfB_coe, intB, hxy]
  let eEquiv := eB.symm.trans (Equiv.ofBijective fSum hfSum_bij)
  rw [isSwitchingEquivFigure2_def]; refine ⟨fig, (isSwitchingEquiv_def _ _ _ _).mpr
    ⟨⟨eEquiv, fun {u v} ↦ by simpa [eEquiv] using (he_adj (eB.symm u) (eB.symm v)).symm⟩,
      fun v ↦ χS (eB.symm v), fun u v huv ↦ ?_⟩⟩
  have hsw_sum (a b : X ⊕ Y) (hab : H.Adj (eB a) (eB b)) :
      figure2Sign fig s(fSum a, fSum b) = χS a * τ s(eB a, eB b) * χS b := by
    rcases a with x | y <;> rcases b with x' | y'
    · exact absurd hab fun h ↦ Set.disjoint_left.mp hBip.disjoint x'.2 (hBip.mem_of_mem_adj x.2 h)
    · exact hsw_pair x y' hab
    · rw [Sym2.eq_swap (a := fSum (Sum.inr y)), Sym2.eq_swap (a := eB (Sum.inr y))]
      exact (hsw_pair x' y hab.symm).trans (by ac_rfl)
    · exact absurd hab fun h ↦ Set.disjoint_right.mp hBip.disjoint y'.2
        (hBip.mem_of_mem_adj' y.2 h.symm)
  simpa [eEquiv] using hsw_sum (eB.symm u) (eB.symm v) (by simpa using huv)

/-- **Lemma 2.5** (`\label{le:2.5}`): a reduced bipartite signed graph without isolated vertices
has rank $4$ if and only if it is switching equivalent to one of the $7$ signed graphs in
Figure 2. -/
theorem lemma_2_5 {V : Type*} [Fintype V] (G : SimpleGraph V) (σ : Sym2 V → ℤˣ)
    (hBip : G.IsBipartite) (hNoIso : HasNoIsolatedVertices G) {S : Set V}
    (hRed : IsReducedSubgraph G σ S) :
    signedRank G σ = 4 ↔ IsSwitchingEquivFigure2 (G.induce S) (induceSign σ S) := by
  classical
  rw [isReducedSubgraph_def] at hRed; have instFS : Fintype S := Fintype.ofFinite S
  obtain ⟨hrkS, hbipS, hnoS⟩ := @reducesTo_preserves V _ G σ S instFS hRed.1
  constructor
  · intro hrk4; obtain ⟨X, Y, hXY, hcov⟩ := isBip_cover (G.induce S) (hbipS.mpr hBip)
    have instFY : Fintype Y := Fintype.ofFinite Y
    have h2B :=
      @signedRank_two_biadj S instFS (G.induce S) (induceSign σ S) X Y instFY hXY hcov
    exact @switch_rank4_biadj S _ (G.induce S) (induceSign σ S)
      (hnoS hNoIso) hRed.2 X Y instFY hXY hcov (by omega)
  · rw [isSwitchingEquivFigure2_def]; rintro ⟨i, hi⟩
    rw [← hrkS, @IsSwitchingEquiv.signedRank_eq S (Fin (figure2Spec i).1) instFS _
      (G.induce S) (induceSign σ S) (figure2Graph i) (figure2Sign i) hi, figure2_signedRank]

/-- Non-degenerate counterexample ($C_4^- \sqcup K_1$) showing that the non-isolated vertex
hypothesis in `lemma_2_5` is necessary. -/
theorem lemma_2_5_isolated_counterexample :
    ∃ (G : SimpleGraph (Fin 5)) (σ : Sym2 (Fin 5) → ℤˣ), G.IsBipartite ∧
      ¬ HasNoIsolatedVertices G ∧ IsReducedSubgraph G σ Set.univ ∧ signedRank G σ = 4 ∧
      ¬ IsSwitchingEquivFigure2 (G.induce Set.univ) (induceSign σ Set.univ) := by
  let ed : List (ℕ × ℕ × Bool) := [(0, 1, true), (1, 2, true), (2, 3, true), (0, 3, false)]
  have h0 : ∀ v : Fin 5, specMatEntry ed 4 v.1 = 0 := by decide
  refine ⟨specGraph 5 ed, specSign 5 ed, ?_, ?_, ?_, ?_, ?_⟩
  · have hcol : ∀ u v : Fin 5, specMatEntry ed u.1 v.1 ≠ 0 → u.1 % 2 ≠ v.1 % 2 := by decide
    exact ⟨SimpleGraph.Coloring.mk (fun u ↦ ⟨u.1 % 2, Nat.mod_lt _ (by decide)⟩)
      fun {u v} huv hc ↦ hcol u v ((specMatEntry_ne0_iff 5 ed u v).mpr huv) (congrArg Fin.val hc)⟩
  · intro hno; obtain ⟨w, hw⟩ := (hasNoIsolatedVertices_def _).mp hno 4
    exact (specMatEntry_ne0_iff 5 ed 4 w).mpr hw (h0 w)
  · rw [isReducedSubgraph_def]; refine ⟨ReducesTo.refl, ?_⟩
    have hm : ∀ x y : Fin 5, x ≠ y → (∃ z : Fin 5, specMatEntry ed x.1 z.1 ≠
        specMatEntry ed y.1 z.1) ∧ (∃ z : Fin 5, specMatEntry ed x.1 z.1 ≠
        -specMatEntry ed y.1 z.1) := by decide
    have hmf := isMulFree_specGraph hm; rw [isMultipleFree_def] at hmf ⊢
    rintro ⟨x, _⟩ ⟨y, _⟩ hmul
    rcases (isMultiple_def _ _ (⟨x, trivial⟩ : (Set.univ : Set (Fin 5))) ⟨y, trivial⟩).mp hmul
      with ⟨hne, hnb, k, hk⟩
    refine hmf x y ((isMultiple_def _ _ x y).mpr ⟨fun h ↦ hne (Subtype.ext h),
      Set.ext fun z ↦ by simpa using congrArg (⟨z, trivial⟩ ∈ ·) hnb, k,
      fun z hz ↦ by simpa [induceSign_mk] using hk ⟨z, trivial⟩ hz⟩)
  · exact spec_rank_eq_four (by decide) ed 1 one_ne_zero (fun k j ↦ if j.1 = k then 1 else 0)
      (by rw [Matrix.det_fin_four]; decide) (by decide)
  · rw [isSwitchingEquivFigure2_def]; rintro ⟨i, hi⟩; rw [isSwitchingEquiv_def] at hi
    rcases hi with ⟨e, _, _⟩
    have hni := (hasNoIsolatedVertices_def _).mp (figure2_hasNoIsolatedVertices i)
    obtain ⟨w, hw⟩ := hni (e ⟨4, trivial⟩)
    have h1 := (e.symm.map_adj_iff).mpr hw; rw [RelIso.symm_apply_apply] at h1
    exact (specMatEntry_ne0_iff 5 ed 4 (e.symm w)).mpr h1 (h0 (e.symm w))

end Papers.arxiv_2109_02830
