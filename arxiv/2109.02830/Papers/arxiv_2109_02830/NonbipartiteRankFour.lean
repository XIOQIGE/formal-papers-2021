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
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Reduced Non-Bipartite Signed Graphs of Rank 4 (Lemma 2.6 and Figures 3–4)

Formalizes the characterization of reduced non-bipartite signed graphs of rank $4$ (Lemma 2.6 and
Figures 3–4) from Section 2 of Yong Lu and Qi Wu, *"The rank of a signed graph in terms of girth"*
(`arXiv:2109.02830v1`, citing Zhang–Yu 2017), under standard Lean axioms.

* `Papers.arxiv_2109_02830.nonbipartite_signedRank_four_girth_eq_three`: girth-$3$ bound.
* `Papers.arxiv_2109_02830.figure3And4_signedRank`, `figure3And4_not_isBipartite`,
  `figure3And4_hasNoIsolatedVertices`, `figure3And4_isMultipleFree`: catalog properties.
* `Papers.arxiv_2109_02830.lemma_2_6`: Lemma 2.6 (`\label{le:2.6}`, lines 167–169).
* `Papers.arxiv_2109_02830.lemma_2_6_isolated_counterexample`: witnesses that Lemma 2.6 tacitly
  requires `HasNoIsolatedVertices G` (see `README.md` `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2109_02830

open SimpleGraph

/-! ### 1. Girth 3 Bound for Non-Bipartite Signed Graphs of Rank 4 -/

private lemma shortest_odd_cycle_chordless {V : Type*} {G : SimpleGraph V} {a : V}
    {c : G.Walk a a} (hodd : Odd c.length) (hlen : G.oddGirth = c.length) {i j : ℕ}
    (hij : i < j) (hjm : j < c.length) (hadj : G.Adj (c.getVert i) (c.getVert j)) :
    j = i + 1 ∨ (i = 0 ∧ j = c.length - 1) := by
  by_contra hnot
  let p₁ : G.Walk (c.getVert i) (c.getVert j) := ((c.drop i).take (j - i)).copy rfl (by
    rw [Walk.drop_getVert]; congr 1; omega)
  let w₁ : G.Walk (c.getVert i) (c.getVert i) := p₁.append (Walk.cons hadj.symm Walk.nil)
  let w₂ : G.Walk a a := (c.take i).append (Walk.cons hadj (c.drop j))
  have hw₁ : w₁.length = j - i + 1 := by simp [w₁, p₁]; omega
  have hw₂ : w₂.length = i + 1 + (c.length - j) := by simp [w₂]; omega
  have hsum : Odd (w₁.length + w₂.length) := by obtain ⟨k, _⟩ := hodd; exact ⟨k + 1, by omega⟩
  have hpar : Odd w₁.length ∨ Odd w₂.length := by
    by_contra! hn
    exact (Nat.not_even_iff_odd.mpr hsum) (hn.1.add hn.2)
  rcases hpar with ho | ho <;> [have := w₁.oddGirth_le_length_of_odd ho;
    have := w₂.oddGirth_le_length_of_odd ho] <;> omega

private lemma zmod_val_add_one {m : ℕ} [NeZero m] (i : ZMod m) :
    (i + 1).val = if i.val + 1 = m then 0 else i.val + 1 := by
  rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
  have hlt := ZMod.val_lt i
  by_cases hlast : i.val + 1 = m
  · simp [hlast]
  · simp [hlast, Nat.mod_eq_of_lt (by omega : i.val + 1 < m)]

private lemma odd_chordless_cycle_ker_trivial {V : Type*} {G : SimpleGraph V}
    (σ : Sym2 V → ℤˣ) {a : V} {c : G.Walk a a} (hc : c.IsCycle) (hodd : Odd c.length)
    (hlen : G.oddGirth = c.length) (m : ℕ) [NeZero m] (hm_eq : c.length = m) {x : ZMod m → ℝ}
    (hx : ((signedAdjMatrix G σ).submatrix (fun i : ZMod m ↦ c.getVert i.val)
      (fun i : ZMod m ↦ c.getVert i.val)).mulVec x = 0) : x = 0 := by
  have hm3 : 3 ≤ m := hm_eq ▸ hc.three_le_length
  let f : ZMod m → V := fun i ↦ c.getVert i.val
  let B := (signedAdjMatrix G σ).submatrix f f
  have hadj_succ : ∀ i : ZMod m, G.Adj (f i) (f (i + 1)) := fun i ↦ by
    have hi : i.val < c.length := by rw [hm_eq]; exact ZMod.val_lt i
    have hs := c.adj_getVert_succ hi; dsimp only [f]; rw [zmod_val_add_one]
    split_ifs with hlast
    · rw [hlast.trans hm_eq.symm, Walk.getVert_length] at hs; simpa using hs
    · exact hs
  have hadj_iff : ∀ i j : ZMod m, G.Adj (f i) (f j) ↔ j = i + 1 ∨ j = i - 1 := fun i j ↦ by
    refine ⟨fun hadj ↦ ?_, fun h ↦ h.elim (by rintro rfl; exact hadj_succ i)
      (by rintro rfl; simpa [sub_add_cancel] using (hadj_succ (i - 1)).symm)⟩
    have hne : i.val ≠ j.val := fun heq ↦ by simp [f, heq] at hadj
    have hcast : ∀ p q : ZMod m, p.val < q.val → G.Adj (f p) (f q) → q = p + 1 ∨ p = q + 1 :=
      fun p q hpq had ↦ by
        rcases shortest_odd_cycle_chordless hodd hlen hpq (hm_eq ▸ ZMod.val_lt q) had with
          h1 | ⟨h0, hm1⟩
        · left; apply ZMod.val_injective; rw [zmod_val_add_one, h1]
          have := ZMod.val_lt q; simp [show p.val + 1 ≠ m by omega]
        · right; apply ZMod.val_injective; rw [zmod_val_add_one]
          simp [h0, hm1, hm_eq, Nat.sub_add_cancel (by omega : 1 ≤ m)]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases hcast i j hlt hadj with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (by ring)]
    · rcases hcast j i hgt hadj.symm with rfl | rfl <;> [exact Or.inr (by ring); exact Or.inl rfl]
  let y : ℕ → ℝ := fun t ↦ x (t : ZMod m)
  let e : ℕ → ℝ := fun t ↦ B (t : ZMod m) ((t : ZMod m) + 1)
  have he_sq : ∀ t : ℕ, e t * e t = 1 := fun t ↦ by
    dsimp only [e, B]; rw [Matrix.submatrix_apply, signedAdjMatrix_apply_of_adj (hadj_succ _)]
    rcases Int.units_eq_one_or (σ s(f (t : ZMod m), f ((t : ZMod m) + 1))) with h | h <;> simp [h]
  have hsymm : B.IsSymm := (isSymm_signedAdjMatrix G σ).submatrix f
  have hstep : ∀ t : ℕ, y (t + 2) = -(e t * e (t + 1)) * y t := fun t ↦ by
    let i : ZMod m := (t : ZMod m) + 1
    have hrow : ∑ j : ZMod m, B i j * x j = 0 := by
      simpa [Matrix.mulVec, dotProduct, B] using congrFun hx i
    have hprev : i - 1 = (t : ZMod m) := by simp [i]
    have hsucc : i + 1 = ((t + 2 : ℕ) : ZMod m) := by
      simp only [i]; push_cast; rw [add_assoc, show (1 : ZMod m) + 1 = 2 by ring]
    have hne_ps : ((t + 2 : ℕ) : ZMod m) ≠ (t : ZMod m) := fun h ↦ by
      have hv := congrArg ZMod.val (show ((2 : ℕ) : ZMod m) = 0 by
        rw [← sub_eq_zero.mpr h, ← hsucc, ← hprev]; push_cast; ring)
      rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hsum2 : ∑ j : ZMod m, B i j * x j =
        B i ((t + 2 : ℕ) : ZMod m) * x ((t + 2 : ℕ) : ZMod m) +
          B i (t : ZMod m) * x (t : ZMod m) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ((t + 2 : ℕ) : ZMod m)),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_ps.symm, Finset.mem_univ _⟩)]
      suffices ∑ j ∈ (Finset.univ.erase ((t + 2 : ℕ) : ZMod m)).erase (t : ZMod m),
          B i j * x j = 0 by linarith
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
      have hna : ¬ G.Adj (f i) (f j) := by rw [hadj_iff, hsucc, hprev]; tauto
      simp [B, signedAdjMatrix_apply_of_not_adj hna]
    have hBi_succ : B i ((t + 2 : ℕ) : ZMod m) = e (t + 1) := by
      simp only [e, i, Nat.cast_add, Nat.cast_one, add_assoc, show (1 : ZMod m) + 1 = 2 by ring]
      rfl
    rw [hsymm.apply (t : ZMod m) i, hBi_succ] at hsum2
    have hzero : e (t + 1) * y (t + 2) + e t * y t = 0 := by linarith
    calc y (t + 2) = (e (t + 1) * e (t + 1)) * y (t + 2) := by rw [he_sq, one_mul]
      _ = e (t + 1) * (e (t + 1) * y (t + 2) + e t * y t) - (e t * e (t + 1)) * y t := by ring
      _ = -(e t * e (t + 1)) * y t := by rw [hzero]; ring
  have hiter : ∀ r : ℕ, y (2 * r) = (-1 : ℝ) ^ r * (∏ s ∈ Finset.range (2 * r), e s) * y 0 :=
    fun r ↦ by induction r with
    | zero => simp
    | succ r ih => rw [show 2 * (r + 1) = 2 * r + 2 by omega, hstep (2 * r), ih,
        Finset.prod_range_succ, Finset.prod_range_succ, pow_succ]; ring
  have hprod_2m : ∏ s ∈ Finset.range (2 * m), e s = 1 := by
    rw [show 2 * m = m + m by omega, Finset.prod_range_add,
      Finset.prod_congr rfl (fun s _ ↦ by simp [e] : ∀ s ∈ Finset.range m, e (m + s) = e s),
      ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun s _ ↦ he_sq s
  have hodd_m : Odd m := hm_eq ▸ hodd
  have hy0 : y 0 = 0 := by
    have h := hiter m
    rw [show y (2 * m) = y 0 by simp [y], hprod_2m, hodd_m.neg_one_pow] at h; linarith
  have hy_even : ∀ r : ℕ, y (2 * r) = 0 := fun r ↦ by rw [hiter r, hy0, mul_zero]
  ext k; have hk_cast : (k.val : ZMod m) = k := ZMod.natCast_zmod_val k
  rcases Nat.even_or_odd k.val with ⟨r, hr⟩ | ⟨r, hr⟩
  · rw [← hk_cast, hr, ← two_mul]; exact hy_even r
  · obtain ⟨q, hq⟩ := hodd_m
    have hper : ((k.val + m : ℕ) : ZMod m) = k := by simp [Nat.cast_add, hk_cast]
    have h0 := hy_even (r + q + 1); rw [show 2 * (r + q + 1) = k.val + m by omega] at h0
    simpa [y, hper] using h0

/-- Every finite non-bipartite signed graph of rank `4` contains a cycle and has girth `3`. -/
theorem nonbipartite_signedRank_four_girth_eq_three {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Sym2 V → ℤˣ) (hNB : ¬ G.IsBipartite) (hrk : signedRank G σ = 4) :
    ¬ G.IsAcyclic ∧ G.girth = 3 := by
  have hNA : ¬ G.IsAcyclic := fun hA ↦ hNB hA.isBipartite
  refine ⟨hNA, ?_⟩
  obtain ⟨a, c, hc, hodd, hlen⟩ := SimpleGraph.exists_oddGirth_eq_length hNB
  have hm3 : 3 ≤ c.length := hc.three_le_length
  have : NeZero c.length := ⟨by omega⟩
  let f : ZMod c.length → V := fun i ↦ c.getVert i.val
  let B := (signedAdjMatrix G σ).submatrix f f
  have hker : LinearMap.ker B.mulVecLin = ⊥ :=
    LinearMap.ker_eq_bot'.mpr fun _ hx ↦
      odd_chordless_cycle_ker_trivial σ hc hodd hlen c.length rfl hx
  have hBrk : B.rank = c.length := by
    have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rwa [hker, finrank_bot, add_zero, Module.finrank_pi, ZMod.card] at hrn
  have hle4 : c.length ≤ 4 := by
    rw [← hBrk, ← hrk, signedRank_def]; exact (signedAdjMatrix G σ).rank_submatrix_le f f
  have hc3 : c.length = 3 := by obtain ⟨k, _⟩ := hodd; omega
  exact le_antisymm (hc.girth_le_length.trans_eq hc3) (SimpleGraph.three_le_girth hNA)

/-! ### 2. Explicit `4 × 4` Adjugate/Determinant and Figures 3–4 Catalog Verification -/

private def adj4Symm {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    Matrix (Fin 4) (Fin 4) R :=
  let a := M 0 1; let b := M 0 2; let c := M 0 3
  let d := M 1 2; let e := M 1 3; let f := M 2 3
  !![2*d*e*f, a*f*f - c*d*f - b*e*f, b*e*e - c*d*e - a*e*f, c*d*d - b*d*e - a*d*f;
     a*f*f - c*d*f - b*e*f, 2*b*c*f, c*c*d - b*c*e - a*c*f, b*b*e - b*c*d - a*b*f;
     b*e*e - c*d*e - a*e*f, c*c*d - b*c*e - a*c*f, 2*a*c*e, a*a*f - a*c*d - a*b*e;
     c*d*d - b*d*e - a*d*f, b*b*e - b*c*d - a*b*f, a*a*f - a*c*d - a*b*e, 2*a*b*d]

private def det4Symm {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) : R :=
  let a := M 0 1; let b := M 0 2; let c := M 0 3
  let d := M 1 2; let e := M 1 3; let f := M 2 3
  c*c*d*d - 2*b*c*d*e + b*b*e*e - 2*a*c*d*f - 2*a*b*e*f + a*a*f*f

private lemma mul_adj4Symm {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R)
    (hdiag : ∀ i, M i i = 0) (hsymm : ∀ i j, M i j = M j i) :
    M * adj4Symm M = det4Symm M • (1 : Matrix (Fin 4) (Fin 4) R) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [adj4Symm, det4Symm, Matrix.mul_apply, Fin.sum_univ_four, hdiag, hsymm 1 0, hsymm 2 0,
      hsymm 3 0, hsymm 2 1, hsymm 3 1, hsymm 3 2] <;> ring

private lemma det4Symm_eq_det {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R)
    (hdiag : ∀ i, M i i = 0) (hsymm : ∀ i j, M i j = M j i) : det4Symm M = M.det := by
  rw [Matrix.det_fin_four]
  simp only [det4Symm, hdiag, hsymm 1 0, hsymm 2 0, hsymm 3 0, hsymm 2 1, hsymm 3 1, hsymm 3 2]
  ring

private lemma adj4Symm_map_intCast (M : Matrix (Fin 4) (Fin 4) ℤ) :
    (adj4Symm M).map (Int.cast : ℤ → ℝ) = adj4Symm (M.map (Int.cast : ℤ → ℝ)) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [adj4Symm]

private lemma det4Symm_map_intCast (M : Matrix (Fin 4) (Fin 4) ℤ) :
    ((det4Symm M : ℤ) : ℝ) = det4Symm (M.map (Int.cast : ℤ → ℝ)) := by simp [det4Symm]

private def edgeEntry (edges : List (ℕ × ℕ × Bool)) (u v : ℕ) : ℤ :=
  if u = v then 0
  else if edges.any (fun e ↦ (e.1 == u && e.2.1 == v) || (e.1 == v && e.2.1 == u)) then
    if edges.any (fun e ↦ e.1 == min u v && e.2.1 == max u v && !e.2.2) then -1 else 1
  else 0

private lemma edgeEntry_eq_specAdj (n : ℕ) (edges : List (ℕ × ℕ × Bool)) (u v : Fin n) :
    (edgeEntry edges u.1 v.1 : ℝ) =
      signedAdjMatrix (specGraph n edges) (specSign n edges) u v := by
  have hadj : (specGraph n edges).Adj u v ↔
      u.1 ≠ v.1 ∧ edges.any
        (fun e ↦ (e.1 == u.1 && e.2.1 == v.1) || (e.1 == v.1 && e.2.1 == u.1)) = true := by
    rw [specGraph_adj, ne_eq, Fin.ext_iff, List.any_eq_true]
    refine ⟨fun ⟨hne, h⟩ ↦ ⟨hne, by rcases h with h | h | h | h <;> exact ⟨_, h, by simp⟩⟩,
      fun ⟨hne, ⟨a, b, s⟩, hm, heq⟩ ↦ by
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at heq
        cases s <;> rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto⟩
  have hneg : (min u.1 v.1, max u.1 v.1, false) ∈ edges ↔
      edges.any (fun e ↦ e.1 == min u.1 v.1 && e.2.1 == max u.1 v.1 && !e.2.2) = true := by
    rw [List.any_eq_true]; exact ⟨fun h ↦ ⟨_, h, by simp⟩, fun ⟨⟨a, b, s⟩, hm, heq⟩ ↦ by
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at heq
      rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩; exact hm⟩
  by_cases h : (specGraph n edges).Adj u v
  · rw [signedAdjMatrix_apply_of_adj h, specSign_mk]; obtain ⟨hne, hany⟩ := hadj.mp h
    by_cases hn : (min u.1 v.1, max u.1 v.1, false) ∈ edges <;>
      [simp [edgeEntry, hne, hany, hn, hneg.mp hn];
       simp [edgeEntry, hne, hany, hn, Bool.eq_false_iff.mpr fun hc ↦ hn (hneg.mpr hc)]]
  · rw [signedAdjMatrix_apply_of_not_adj h]; by_cases huv : u.1 = v.1
    · simp [edgeEntry, huv]
    · simp [edgeEntry, huv, Bool.eq_false_iff.mpr fun hc ↦ h (hadj.mpr ⟨huv, hc⟩)]

private lemma specGraph_adj_iff_edgeEntry_ne_zero (n : ℕ) (edges : List (ℕ × ℕ × Bool))
    (u v : Fin n) : (specGraph n edges).Adj u v ↔ edgeEntry edges u.1 v.1 ≠ 0 := by
  constructor
  · intro hadj h0; have hr := edgeEntry_eq_specAdj n edges u v
    rw [h0, Int.cast_zero, signedAdjMatrix_apply_of_adj hadj] at hr
    rcases Int.units_eq_one_or (specSign n edges s(u, v)) with h | h <;> simp [h] at hr
  · intro hne; by_contra hna; have hr := edgeEntry_eq_specAdj n edges u v
    rw [signedAdjMatrix_apply_of_not_adj hna] at hr; exact hne (Int.cast_eq_zero.mp hr)

private def qf4 (B : Matrix (Fin 4) (Fin 4) ℤ) (u v : Fin 4 → ℤ) : ℤ :=
  u 0 * (B 0 0 * v 0 + B 0 1 * v 1 + B 0 2 * v 2 + B 0 3 * v 3) +
  u 1 * (B 1 0 * v 0 + B 1 1 * v 1 + B 1 2 * v 2 + B 1 3 * v 3) +
  u 2 * (B 2 0 * v 0 + B 2 1 * v 1 + B 2 2 * v 2 + B 2 3 * v 3) +
  u 3 * (B 3 0 * v 0 + B 3 1 * v 1 + B 3 2 * v 2 + B 3 3 * v 3)

private lemma qf4_eq_sum (B : Matrix (Fin 4) (Fin 4) ℤ) (u v : Fin 4 → ℤ) :
    qf4 B u v = ∑ a : Fin 4, ∑ b : Fin 4, u a * B a b * v b := by
  simp only [qf4, Fin.sum_univ_four]; ring

private lemma edgeEntry_signedRank_four (n : ℕ) (edges : List (ℕ × ℕ × Bool)) (h4 : 4 ≤ n)
    (hd : det4Symm (Matrix.of fun i j : Fin 4 ↦ edgeEntry edges i.1 j.1) ≠ 0)
    (hfac : ∀ u v : Fin n,
      det4Symm (Matrix.of fun i j : Fin 4 ↦ edgeEntry edges i.1 j.1) * edgeEntry edges u.1 v.1 =
        qf4 (adj4Symm (Matrix.of fun i j : Fin 4 ↦ edgeEntry edges i.1 j.1))
          (fun a ↦ edgeEntry edges u.1 a.1) (fun b ↦ edgeEntry edges b.1 v.1)) :
    signedRank (specGraph n edges) (specSign n edges) = 4 := by
  rw [signedRank_def]; set MR := signedAdjMatrix (specGraph n edges) (specSign n edges)
  set emb : Fin 4 → Fin n := Fin.castLE h4
  set M₀ : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j ↦ edgeEntry edges i.1 j.1
  set M₀R : Matrix (Fin 4) (Fin 4) ℝ := M₀.map (Int.cast : ℤ → ℝ)
  have hMR_eq : ∀ u v : Fin n, MR u v = (edgeEntry edges u.1 v.1 : ℝ) :=
    fun u v ↦ (edgeEntry_eq_specAdj n edges u v).symm
  have hdR : ((det4Symm M₀ : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hUnit : IsUnit M₀R := (Matrix.isUnit_iff_isUnit_det M₀R).mpr <| by
    rw [← det4Symm_eq_det _ (fun i ↦ by simp [M₀R, M₀, edgeEntry])
      (fun i j ↦ by simp [M₀R, M₀, edgeEntry_eq_specAdj, (isSymm_signedAdjMatrix _ _).apply]),
      ← det4Symm_map_intCast]; exact Ne.isUnit hdR
  have hge : 4 ≤ MR.rank := by
    have hsub : M₀R = MR.submatrix emb emb := by ext i j; simp [M₀R, M₀, emb, hMR_eq]
    have hr4 : M₀R.rank = 4 := by simpa using Matrix.rank_of_isUnit M₀R hUnit
    rw [← hr4, hsub]; exact MR.rank_submatrix_le emb emb
  have hfacR : ((det4Symm M₀ : ℤ) : ℝ) • MR =
      (MR.submatrix id emb) * (adj4Symm M₀R * MR.submatrix emb id) := by
    ext u v; have h1 := congrArg (Int.cast : ℤ → ℝ) ((hfac u v).trans (qf4_eq_sum _ _ _))
    simp only [Matrix.smul_apply, smul_eq_mul, hMR_eq, Matrix.mul_apply, Matrix.submatrix_apply,
      id_eq, emb, Fin.val_castLE] at h1 ⊢
    push_cast at h1; rw [h1, ← adj4Symm_map_intCast]
    simp only [Finset.mul_sum, mul_assoc, Matrix.map_apply]
  have hle : MR.rank ≤ 4 := by
    rw [← MR.rank_smul_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hdR), hfacR]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
  exact le_antisymm hle hge

private def all37Rows : Array (Array (Array ℤ)) :=
  Array.ofFn fun k : Fin 37 ↦ Array.ofFn fun u : Fin (figure3And4Spec k).1 ↦
    Array.ofFn fun v : Fin (figure3And4Spec k).1 ↦ edgeEntry (figure3And4Spec k).2 u.1 v.1

private lemma all37Rows_get (k : Fin 37) {u v : ℕ} (hu : u < (figure3And4Spec k).1)
    (hv : v < (figure3And4Spec k).1) :
    (((all37Rows[k.1]!)[u]!)[v]!) = edgeEntry (figure3And4Spec k).2 u v := by
  simp [all37Rows, hu, hv]

private def specCheck (k : Fin 37) : Bool :=
  let n := (figure3And4Spec k).1; let rows := all37Rows[k.1]!
  let M0 : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun a b ↦ (rows[a.1]!)[b.1]!
  let D := det4Symm M0; let A := adj4Symm M0
  decide (4 ≤ n) && decide (D ≠ 0) &&
    decide ((rows[0]!)[1]! ≠ 0) && decide ((rows[1]!)[2]! ≠ 0) && decide ((rows[2]!)[0]! ≠ 0) &&
    (List.finRange n).all (fun u ↦ (List.finRange n).any fun v ↦ decide ((rows[u.1]!)[v.1]! ≠ 0)) &&
    (List.finRange n).all (fun u ↦ (List.finRange n).all fun v ↦
      decide (D * (rows[u.1]!)[v.1]! =
        qf4 A (fun a ↦ (rows[u.1]!)[a.1]!) (fun b ↦ (rows[b.1]!)[v.1]!))) &&
    (List.finRange n).all (fun u ↦ (List.finRange n).all fun v ↦
      u == v || (((List.finRange n).any fun z ↦ decide ((rows[u.1]!)[z.1]! ≠ (rows[v.1]!)[z.1]!)) &&
        ((List.finRange n).any fun z ↦ decide ((rows[u.1]!)[z.1]! ≠ -(rows[v.1]!)[z.1]!))))

private lemma specCheck_all : (List.finRange 37).all specCheck = true := by decide

/-- Every signed graph in Figures 3 and 4 has signed rank `4`. -/
theorem figure3And4_signedRank (i : Fin 37) :
    signedRank (figure3And4Graph i) (figure3And4Sign i) = 4 := by
  have hok := List.all_eq_true.mp specCheck_all i (List.mem_finRange i)
  simp only [specCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, true_implies] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨h4, hd⟩, _⟩, _⟩, _⟩, _⟩, hfac⟩, _⟩
  have hb : ∀ a : Fin 4, a.1 < (figure3And4Spec i).1 := fun a ↦ by omega
  simp only [all37Rows_get i (hb _) (hb _)] at hd
  refine edgeEntry_signedRank_four (figure3And4Spec i).1 (figure3And4Spec i).2 h4 hd fun u v ↦ ?_
  have huv := hfac u v; simpa [all37Rows_get i u.2 (hb _), all37Rows_get i (hb _) v.2,
    all37Rows_get i u.2 v.2, all37Rows_get i (hb _) (hb _)] using huv

private lemma not_isBipartite_of_triangle {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : ¬ G.IsBipartite := by
  rintro ⟨col⟩; have h1 := col.valid hab; have h2 := col.valid hbc; have h3 := col.valid hca
  have ha := (col a).2; have hb := (col b).2; have hc := (col c).2; omega

/-- Every graph in Figures 3 and 4 is non-bipartite. -/
theorem figure3And4_not_isBipartite (i : Fin 37) : ¬ (figure3And4Graph i).IsBipartite := by
  rw [figure3And4Graph_def]
  have hok := List.all_eq_true.mp specCheck_all i (List.mem_finRange i)
  simp only [specCheck, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨h4, _⟩, h01⟩, h12⟩, h20⟩, _⟩, _⟩, _⟩
  rw [all37Rows_get i (by omega) (by omega)] at h01 h12 h20
  have hadj := fun (a b : Fin (figure3And4Spec i).1) ↦
    (specGraph_adj_iff_edgeEntry_ne_zero _ (figure3And4Spec i).2 a b).mpr
  exact not_isBipartite_of_triangle (hadj ⟨0, by omega⟩ ⟨1, by omega⟩ h01)
    (hadj ⟨1, by omega⟩ ⟨2, by omega⟩ h12) (hadj ⟨2, by omega⟩ ⟨0, by omega⟩ h20)

/-- Every graph in Figures 3 and 4 has no isolated vertices. -/
theorem figure3And4_hasNoIsolatedVertices (i : Fin 37) :
    HasNoIsolatedVertices (figure3And4Graph i) := by
  rw [hasNoIsolatedVertices_def, figure3And4Graph_def]; intro v
  have hok := List.all_eq_true.mp specCheck_all i (List.mem_finRange i)
  simp only [specCheck, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    List.mem_finRange, true_implies, decide_eq_true_eq] at hok
  obtain ⟨b, hb⟩ := hok.1.1.2 v; rw [all37Rows_get i v.2 b.2] at hb
  exact ⟨b, (specGraph_adj_iff_edgeEntry_ne_zero _ (figure3And4Spec i).2 v b).mpr hb.2⟩

private lemma isMultiple_row_eq {V : Type*} {G : SimpleGraph V} {σ : Sym2 V → ℤˣ} {x y : V}
    (h : IsMultiple G σ x y) :
    ∃ k : ℤˣ, ∀ z : V, signedAdjMatrix G σ x z = ((k : ℤ) : ℝ) * signedAdjMatrix G σ y z := by
  rw [isMultiple_def] at h; rcases h with ⟨_, hN, k, hk⟩; refine ⟨k, fun z ↦ ?_⟩
  by_cases hxz : G.Adj x z
  · have hyz : G.Adj y z := (hN ▸ hxz : z ∈ G.neighborSet y)
    rw [signedAdjMatrix_apply_of_adj hxz, signedAdjMatrix_apply_of_adj hyz, hk z hxz]
    push_cast; rfl
  · have hyz : ¬ G.Adj y z := fun hy ↦ hxz (hN.symm ▸ hy : z ∈ G.neighborSet x)
    simp [hxz, hyz]

/-- Every signed graph in Figures 3 and 4 is multiple-free. -/
theorem figure3And4_isMultipleFree (i : Fin 37) :
    IsMultipleFree (figure3And4Graph i) (figure3And4Sign i) := by
  rw [isMultipleFree_def]; intro x y hxy; obtain ⟨k, hk⟩ := isMultiple_row_eq hxy
  have hne : x ≠ y := ((isMultiple_def _ _ x y).mp hxy).1
  have hrow : ∀ z : Fin (figure3And4Spec i).1,
      edgeEntry (figure3And4Spec i).2 x.1 z.1 = (k : ℤ) * edgeEntry (figure3And4Spec i).2 y.1 z.1 :=
    fun z ↦ Int.cast_injective (α := ℝ) (by
      simpa [Int.cast_mul, edgeEntry_eq_specAdj, figure3And4Graph_def, figure3And4Sign_def]
        using hk z)
  have hok := List.all_eq_true.mp specCheck_all i (List.mem_finRange i)
  simp only [specCheck, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true,
    List.any_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at hok
  rcases hok.2 x y with rfl | ⟨⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩⟩
  · exact hne rfl
  · rw [all37Rows_get i x.2 z₁.2, all37Rows_get i y.2 z₁.2] at hz₁
    rw [all37Rows_get i x.2 z₂.2, all37Rows_get i y.2 z₂.2] at hz₂
    rcases Int.units_eq_one_or k with rfl | rfl <;> [exact hz₁.2 (by simpa using hrow z₁);
      exact hz₂.2 (by simpa using hrow z₂)]

/-! ### 3. Invariants of Multiple-Vertex Reduction -/

private lemma induce_diff_singleton_rank_eq {V : Type*} (G : SimpleGraph V) (σ : Sym2 V → ℤˣ)
    {S : Set V} [Fintype S] {x y : S} [Fintype ↑(S \ {x.1})]
    (hxy : IsMultiple (G.induce S) (induceSign σ S) x y) :
    signedRank (G.induce (S \ {x.1})) (induceSign σ (S \ {x.1})) =
      signedRank (G.induce S) (induceSign σ S) := by
  classical
  rw [signedRank_def, signedRank_def]
  let H := G.induce S; let τ := induceSign σ S; let U := S \ {x.1}
  let A := signedAdjMatrix H τ; let A' := signedAdjMatrix (G.induce U) (induceSign σ U)
  let emb : U → S := fun u ↦ ⟨u.1, u.2.1⟩
  have hA'_sub : A' = A.submatrix emb emb := by ext u v; simp [A', A, H, τ, emb]
  have hle : A'.rank ≤ A.rank := by rw [hA'_sub]; exact A.rank_submatrix_le emb emb
  obtain ⟨k, hk⟩ := isMultiple_row_eq hxy; have hne : x ≠ y := ((isMultiple_def H τ x y).mp hxy).1
  let yU : U := ⟨y.1, y.2, fun hyx ↦ hne (Subtype.ext hyx.symm)⟩
  let R : Matrix U S ℝ := Matrix.of fun u s ↦
    if s = x then (if u = yU then ((k : ℤ) : ℝ) else 0) else (if u.1 = s.1 then 1 else 0)
  have hAR : ∀ (u : U) (s : S), (A' * R) u s = A (emb u) s := fun u s ↦ by
    rw [Matrix.mul_apply]; by_cases hs : s = x
    · have hcol : A (emb u) s = ((k : ℤ) : ℝ) * A (emb u) y := by
        dsimp only [A]; rw [(isSymm_signedAdjMatrix H τ).apply s _,
          (isSymm_signedAdjMatrix H τ).apply y _, hs, hk (emb u)]
      rw [hcol, Finset.sum_eq_single yU (fun z _ hz ↦ by simp [R, hs, hz])
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      simp [R, hs, hA'_sub, emb, yU, mul_comm]
    · let sU : U := ⟨s.1, s.2, fun hsx ↦ hs (Subtype.ext hsx)⟩
      rw [Finset.sum_eq_single sU (fun z _ hz ↦ by
          have hzv : z.1 ≠ s.1 := fun hv ↦ hz (Subtype.ext hv); simp [R, hs, hzv])
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      simp [R, hs, sU, hA'_sub, emb]
  have hRAR : (R.transpose * A') * R = A := by
    rw [Matrix.mul_assoc]; ext r s; rw [Matrix.mul_apply]; by_cases hr : r = x
    · rw [Finset.sum_eq_single yU (fun z _ hz ↦ by simp [R, hr, hz])
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      simp only [Matrix.transpose_apply, R, hr, hAR, emb, yU]; simpa [A, H, τ] using (hk s).symm
    · let rU : U := ⟨r.1, r.2, fun hrx ↦ hr (Subtype.ext hrx)⟩
      rw [Finset.sum_eq_single rU (fun z _ hz ↦ by
          have hzv : z.1 ≠ r.1 := fun hv ↦ hz (Subtype.ext hv); simp [R, hr, hzv])
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      simp [R, hr, hAR, rU, emb]
  have hge : A.rank ≤ A'.rank := by
    rw [← hRAR]; exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  exact le_antisymm hle hge

private lemma reducesTo_invariants {V : Type*} [Fintype V] {G : SimpleGraph V} {σ : Sym2 V → ℤˣ}
    {S : Set V} (hRed : ReducesTo G σ S) :
    (∀ (_ : Fintype S), signedRank (G.induce S) (induceSign σ S) = signedRank G σ) ∧
      (¬ G.IsBipartite → ¬ (G.induce S).IsBipartite) ∧
      (HasNoIsolatedVertices G → HasNoIsolatedVertices (G.induce S)) := by
  classical
  induction hRed with
  | refl =>
    let eUniv : G.induce Set.univ ≃g G :=
      { toFun := Subtype.val, invFun := fun v ↦ ⟨v, trivial⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
    refine ⟨fun _ ↦ IsSwitchingEquiv.signedRank_eq ?_,
        fun hNB ⟨col⟩ ↦ hNB ⟨col.comp eUniv.symm.toHom⟩, fun hNoIso ↦ ?_⟩
    · rw [isSwitchingEquiv_def]; exact ⟨eUniv, fun _ ↦ 1, fun _ _ _ ↦ by simp; rfl⟩
    · rw [hasNoIsolatedVertices_def] at hNoIso ⊢; rintro ⟨v, _⟩
      obtain ⟨w, hw⟩ := hNoIso v; exact ⟨⟨w, trivial⟩, hw⟩
  | @step S hS x y hxy ih =>
    rcases ih with ⟨ihRk, ihNB, ihIso⟩
    rcases (isMultiple_def _ _ x y).mp hxy with ⟨hne, hN, _⟩
    let U := S \ {x.1}
    let toU : ∀ s : S, s ≠ x → U := fun s hs ↦ ⟨s.1, s.2, fun hsx ↦ hs (Subtype.ext hsx)⟩
    let yU : U := toU y hne.symm
    refine ⟨fun instU ↦ (@induce_diff_singleton_rank_eq V G σ S (Fintype.ofFinite S) x y instU
      hxy).trans (ihRk (Fintype.ofFinite S)), fun hNB ⟨col⟩ ↦ ihNB hNB ?_, fun hNoIso ↦ ?_⟩
    · refine ⟨SimpleGraph.Coloring.mk (fun s ↦ if hs : s = x then col yU else col (toU s hs))
        fun {u v} huv ↦ ?_⟩
      by_cases hux : u = x <;> by_cases hvx : v = x
      · exact False.elim ((G.induce S).loopless.irrefl u (by simp [hux, hvx] at huv))
      · have hvN : v ∈ (G.induce S).neighborSet x := hux ▸ huv; rw [hN] at hvN
        simpa [hux, hvx] using col.valid (v := yU) (w := toU v hvx) hvN
      · have huN : u ∈ (G.induce S).neighborSet x := (hvx ▸ huv).symm; rw [hN] at huN
        simpa [hux, hvx] using col.valid (v := toU u hux) (w := yU) huN.symm
      · simpa [hux, hvx] using col.valid (v := toU u hux) (w := toU v hvx) huv
    · have hIsoS := ihIso hNoIso; rw [hasNoIsolatedVertices_def] at hIsoS ⊢
      rintro ⟨z, hzS, hzx⟩; obtain ⟨w, hw⟩ := hIsoS ⟨z, hzS⟩
      by_cases hwx : w = x
      · have hzN : (⟨z, hzS⟩ : S) ∈ (G.induce S).neighborSet x := hwx ▸ hw.symm
        rw [hN] at hzN; exact ⟨yU, hzN.symm⟩
      · exact ⟨toU w hwx, hw⟩

/-! ### 4. Characterization of Reduced Non-Bipartite Rank-4 Graphs (Lemma 2.6) -/

private noncomputable def sumComplEquiv {S : Type*} {k : ℕ} (F : Fin k → S)
    (hF : Function.Injective F) : Fin k ⊕ {s : S // s ∉ Set.range F} ≃ S :=
  { toFun := Sum.elim F Subtype.val
    invFun := fun s ↦ @dite _ (s ∈ Set.range F) (Classical.propDecidable _)
      (fun h ↦ Sum.inl (Classical.choose h)) (fun h ↦ Sum.inr ⟨s, h⟩)
    left_inv := fun x ↦ by
      rcases x with i | r
      · dsimp only [Sum.elim_inl]; by_cases h : F i ∈ Set.range F
        · simpa [h] using hF (Classical.choose_spec h)
        · exact absurd ⟨i, rfl⟩ h
      · dsimp only [Sum.elim_inr]; simp [r.2]
    right_inv := fun s ↦ by
      dsimp only; by_cases h : s ∈ Set.range F
      · simpa [h] using Classical.choose_spec h
      · simp [h] }

private lemma exists_nonsingular_four {S : Type*} [Fintype S] (H : SimpleGraph S)
    (τ : Sym2 S → ℤˣ) (hNB : ¬ H.IsBipartite) (hrk : signedRank H τ = 4) :
    ∃ F : Fin 4 → S, Function.Injective F ∧ H.Adj (F 0) (F 1) ∧ H.Adj (F 1) (F 2) ∧
      H.Adj (F 2) (F 0) ∧ ((signedAdjMatrix H τ).submatrix F F).det ≠ 0 := by
  classical
  obtain ⟨hNA, hg3⟩ := nonbipartite_signedRank_four_girth_eq_three H τ hNB hrk
  obtain ⟨v₀, c, hc, hlen⟩ := SimpleGraph.exists_girth_eq_length.mpr hNA
  have hc3 : c.length = 3 := by omega
  let v₁ := c.getVert 1; let v₂ := c.getVert 2
  have h01 : H.Adj v₀ v₁ := by simpa using c.adj_getVert_succ (by omega : 0 < c.length)
  have h12 : H.Adj v₁ v₂ := c.adj_getVert_succ (by omega : 1 < c.length)
  have h20 : H.Adj v₂ v₀ := by
    have h := c.adj_getVert_succ (by omega : 2 < c.length)
    rwa [show 2 + 1 = c.length by omega, Walk.getVert_length] at h
  let T : Fin 3 → S := ![v₀, v₁, v₂]
  have hTinj : Function.Injective T := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      dsimp only [T, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hij
    · rfl
    · exact absurd hij (H.ne_of_adj h01)
    · exact absurd hij (H.ne_of_adj h20.symm)
    · exact absurd hij (H.ne_of_adj h01.symm)
    · rfl
    · exact absurd hij (H.ne_of_adj h12)
    · exact absurd hij (H.ne_of_adj h20)
    · exact absurd hij (H.ne_of_adj h12.symm)
    · rfl
  set A := signedAdjMatrix H τ; have hA : A.IsSymm := isSymm_signedAdjMatrix H τ
  let A3 := A.submatrix T T
  have hA3_det : A3.det ≠ 0 := by
    have hpm : ∀ {x y : S}, H.Adj x y → A x y = 1 ∨ A x y = -1 := fun {x y} hadj ↦ by
      dsimp only [A]; rw [signedAdjMatrix_apply_of_adj hadj]
      rcases Int.units_eq_one_or (τ s(x, y)) with h | h <;> simp [h]
    rw [Matrix.det_fin_three, show A3 0 0 = 0 from signedAdjMatrix_diag H τ v₀,
      show A3 1 1 = 0 from signedAdjMatrix_diag H τ v₁,
      show A3 2 2 = 0 from signedAdjMatrix_diag H τ v₂, show A3 1 0 = A3 0 1 from hA.apply v₀ v₁,
      show A3 2 0 = A3 0 2 from hA.apply v₀ v₂, show A3 2 1 = A3 1 2 from hA.apply v₁ v₂]
    have hT01 : A3 0 1 = A v₀ v₁ := rfl; have hT02 : A3 0 2 = A v₀ v₂ := rfl
    have hT12 : A3 1 2 = A v₁ v₂ := rfl; rw [hT01, hT02, hT12]
    rcases hpm h01 with h1 | h1 <;> rcases hpm h20.symm with h2 | h2 <;>
      rcases hpm h12 with h3 | h3 <;> rw [h1, h2, h3] <;> norm_num
  have hA3_unit : IsUnit A3 := (Matrix.isUnit_iff_isUnit_det A3).mpr (Ne.isUnit hA3_det)
  let R3 := {s : S // s ∉ Set.range T}; let B3 := A.submatrix T (Subtype.val : R3 → S)
  let C3 := A.submatrix (Subtype.val : R3 → S) T
  let D3 := A.submatrix (Subtype.val : R3 → S) (Subtype.val : R3 → S)
  have hblk3 : A.submatrix (sumComplEquiv T hTinj) (sumComplEquiv T hTinj) =
      Matrix.fromBlocks A3 B3 C3 D3 := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> rfl
  let S3 := D3 - C3 * A3⁻¹ * B3
  have hS3_rk : S3.rank = 1 := by
    have hr := Matrix.rank_fromBlocks_eq_card_add_of_isUnit₁₁ B3 C3 D3 hA3_unit
    rw [← hblk3, Matrix.rank_submatrix, ← signedRank_def, hrk, Fintype.card_fin] at hr
    dsimp only [S3]; omega
  have hS3_symm : S3.IsSymm := by
    have hA3s : A3.IsSymm := hA.submatrix T; have hD3s : D3.IsSymm := hA.submatrix Subtype.val
    have hC3 : C3 = B3.transpose := by ext i j; exact hA.apply _ _
    ext i j; simp only [Matrix.transpose_apply, S3, Matrix.sub_apply, hD3s.apply]
    rw [hC3, ← Matrix.transpose_apply (B3.transpose * A3⁻¹ * B3), Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hA3s.inv.eq, Matrix.mul_assoc]
  have ⟨v₃, hv₃⟩ : ∃ v₃ : R3, S3 v₃ v₃ ≠ 0 := by
    by_contra! hd0; have hS3_ne : S3 ≠ 0 := fun h0 ↦ by simp [h0] at hS3_rk
    obtain ⟨r₁, r₂, hr12⟩ : ∃ r₁ r₂ : R3, S3 r₁ r₂ ≠ 0 := by
      by_contra! h0; exact hS3_ne (Matrix.ext h0)
    let M2 := S3.submatrix ![r₁, r₂] ![r₁, r₂]
    have hM2_det : M2.det ≠ 0 := by
      rw [Matrix.det_fin_two]; simp only [M2, Matrix.submatrix_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, hd0, zero_mul, zero_sub, hS3_symm.apply r₁ r₂]
      exact neg_ne_zero.mpr (mul_self_ne_zero.mpr hr12)
    have hM2_rk : M2.rank = 2 := by simpa using Matrix.rank_of_det_ne_zero hM2_det
    dsimp only [M2] at hM2_rk; have := S3.rank_submatrix_le ![r₁, r₂] ![r₁, r₂]; omega
  let F : Fin 4 → S := ![v₀, v₁, v₂, v₃.1]
  have hFinj : Function.Injective F := fun i j hij ↦ by
    have hv : ∀ k : Fin 3, T k ≠ v₃.1 := fun k hk ↦ v₃.2 ⟨k, hk⟩
    fin_cases i <;> fin_cases j <;> dsimp only [F] at hij
    · rfl
    · exact absurd hij (H.ne_of_adj h01)
    · exact absurd hij (H.ne_of_adj h20.symm)
    · exact absurd hij (hv 0)
    · exact absurd hij (H.ne_of_adj h01.symm)
    · rfl
    · exact absurd hij (H.ne_of_adj h12)
    · exact absurd hij (hv 1)
    · exact absurd hij (H.ne_of_adj h20)
    · exact absurd hij (H.ne_of_adj h12.symm)
    · rfl
    · exact absurd hij (hv 2)
    · exact absurd hij.symm (hv 0)
    · exact absurd hij.symm (hv 1)
    · exact absurd hij.symm (hv 2)
    · rfl
  let B1 := B3.submatrix id (fun _ : Fin 1 ↦ v₃)
  let C1 := C3.submatrix (fun _ : Fin 1 ↦ v₃) id
  let D1 := D3.submatrix (fun _ : Fin 1 ↦ v₃) (fun _ : Fin 1 ↦ v₃)
  have hblk4 : (A.submatrix F F).submatrix (finSumFinEquiv (m := 3) (n := 1))
      (finSumFinEquiv (m := 3) (n := 1)) = Matrix.fromBlocks A3 B1 C1 D1 := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;> rfl
  have hdet4 : (A.submatrix F F).det ≠ 0 := by
    rw [← Matrix.det_submatrix_equiv_self (finSumFinEquiv (m := 3) (n := 1)) (A.submatrix F F),
      hblk4, Matrix.det_fromBlocks_of_mul_eq_left B1 D1
        (Matrix.nonsing_inv_mul_cancel_right A3 C1 (Ne.isUnit hA3_det)),
      Matrix.det_unique (D1 - C1 * A3⁻¹ * B1)]
    exact mul_ne_zero hA3_det hv₃
  exact ⟨F, hFinj, h01, h12, h20, hdet4⟩

private lemma signedAdj_rank_four_factor {S : Type*} [Fintype S] (H : SimpleGraph S)
    (τ : Sym2 S → ℤˣ) (F : Fin 4 → S) (hF : Function.Injective F) (hrk : signedRank H τ = 4)
    (hdet : ((signedAdjMatrix H τ).submatrix F F).det ≠ 0) :
    ∀ u w : S, det4Symm ((signedAdjMatrix H τ).submatrix F F) * signedAdjMatrix H τ u w =
      ∑ a : Fin 4, ∑ b : Fin 4,
        signedAdjMatrix H τ u (F a) * adj4Symm ((signedAdjMatrix H τ).submatrix F F) a b *
          signedAdjMatrix H τ (F b) w := by
  classical
  set A := signedAdjMatrix H τ; set A₄ := A.submatrix F F
  have hsymm : A.IsSymm := isSymm_signedAdjMatrix H τ
  have hdiag4 : ∀ i, A₄ i i = 0 := fun i ↦ signedAdjMatrix_diag H τ (F i)
  have hsymm4 : ∀ i j, A₄ i j = A₄ j i := fun i j ↦ hsymm.apply (F j) (F i)
  have hUnit : IsUnit A₄ := (Matrix.isUnit_iff_isUnit_det A₄).mpr (Ne.isUnit hdet)
  let R4 := {s : S // s ∉ Set.range F}; let B4 := A.submatrix F (Subtype.val : R4 → S)
  let C4 := A.submatrix (Subtype.val : R4 → S) F
  let D4 := A.submatrix (Subtype.val : R4 → S) (Subtype.val : R4 → S)
  have hblk : A.submatrix (sumComplEquiv F hF) (sumComplEquiv F hF) =
      Matrix.fromBlocks A₄ B4 C4 D4 := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> rfl
  have hD4 : D4 = C4 * A₄⁻¹ * B4 := (Matrix.rank_fromBlocks_eq_rank_iff_of_isUnit₁₁ hUnit).mp <| by
    rw [← hblk, Matrix.rank_submatrix, ← signedRank_def, hrk, Matrix.rank_of_isUnit A₄ hUnit,
      Fintype.card_fin]
  have hadj_inv : adj4Symm A₄ = det4Symm A₄ • A₄⁻¹ := by
    calc adj4Symm A₄ = A₄⁻¹ * A₄ * adj4Symm A₄ := by
          rw [Matrix.nonsing_inv_mul A₄ (Ne.isUnit hdet), Matrix.one_mul]
      _ = A₄⁻¹ * (A₄ * adj4Symm A₄) := Matrix.mul_assoc _ _ _
      _ = det4Symm A₄ • A₄⁻¹ := by
        rw [mul_adj4Symm A₄ hdiag4 hsymm4, Matrix.mul_smul, Matrix.mul_one]
  have hleft : ∀ (i : Fin 4) (w : S), det4Symm A₄ * A (F i) w =
      ∑ a : Fin 4, ∑ b : Fin 4, A (F i) (F a) * adj4Symm A₄ a b * A (F b) w := fun i w ↦ by
    rw [Finset.sum_comm]
    have hstep : ∀ b : Fin 4, (∑ a : Fin 4, A (F i) (F a) * adj4Symm A₄ a b * A (F b) w) =
        (A₄ * adj4Symm A₄) i b * A (F b) w := fun b ↦ by
      rw [← Finset.sum_mul, Matrix.mul_apply]; rfl
    simp_rw [hstep, mul_adj4Symm A₄ hdiag4 hsymm4, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simp
  have hadj_symm : (adj4Symm A₄).IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  intro u w; by_cases hu : u ∈ Set.range F
  · obtain ⟨i, rfl⟩ := hu; exact hleft i w
  · by_cases hw : w ∈ Set.range F
    · obtain ⟨j, rfl⟩ := hw; rw [hsymm.apply (F j) u, hleft j u, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hsymm.apply u (F a), hsymm.apply (F b) (F j), hadj_symm.apply a b]; ring
    · have h := congrArg (det4Symm A₄ * ·) (congrFun (congrFun hD4 ⟨u, hu⟩) ⟨w, hw⟩)
      dsimp only [D4, C4, B4, Matrix.submatrix_apply] at h
      rw [h, Matrix.mul_apply, Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Matrix.mul_apply, ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hinv : det4Symm A₄ * A₄⁻¹ a b = adj4Symm A₄ a b := by
        simpa [Matrix.smul_apply, smul_eq_mul] using (congrFun (congrFun hadj_inv a) b).symm
      rw [← hinv]; simp only [Matrix.submatrix_apply]; ring

private def permAt (pnat i : ℕ) : ℕ := (pnat / 10 ^ i) % 10
private def maskSign (mask i : ℕ) : ℤ := if (mask / 2 ^ i) % 2 = 0 then 1 else -1
private def maskSignUnit (mask i : ℕ) : ℤˣ := if (mask / 2 ^ i) % 2 = 0 then 1 else -1
private def decodeVec (c : ℕ) : Fin 4 → ℤ := fun i ↦ ((c / 3 ^ (3 - i.1)) % 3 : ℤ) - 1
private def firstNZ (v : Fin 4 → ℤ) : ℤ :=
  if v 0 ≠ 0 then v 0 else if v 1 ≠ 0 then v 1 else if v 2 ≠ 0 then v 2 else v 3

private def seedCands (sk : Fin 6) : List ℕ := match sk.1 with
  | 1 => [18, 26] | 2 => [12, 16, 22, 31, 32, 33, 35, 37, 38]
  | 3 => [13, 23, 30, 32, 35, 37] | 4 => [4, 10, 14, 31, 32, 33, 35, 37, 38] | _ => []

private def seedNormTable : List (ℕ × ℕ × ℕ) :=
  [(1, 2130, 5), (3, 2130, 5), (1, 2031, 2), (3, 1230, 5), (4, 3210, 0), (0, 3210, 0),
   (1, 1032, 2), (0, 3210, 0), (5, 3210, 0), (0, 3210, 0), (4, 3201, 4), (3, 231, 1),
   (4, 3102, 4), (0, 3210, 0), (4, 3102, 3), (3, 231, 3), (4, 3201, 3), (0, 3210, 0),
   (5, 3210, 7), (0, 3210, 0), (1, 1032, 0), (0, 3210, 0), (4, 3210, 7), (3, 1230, 7),
   (1, 2031, 0), (3, 2130, 7), (1, 2130, 7), (0, 3210, 0), (0, 3210, 0), (1, 3210, 0),
   (0, 3210, 0), (2, 3210, 0), (3, 3210, 0), (1, 3120, 0), (3, 3120, 0), (1, 3021, 7),
   (0, 3210, 0), (2, 3201, 0), (3, 3201, 0), (2, 3102, 0), (0, 3210, 0), (2, 3102, 7),
   (3, 3201, 7), (2, 3201, 7), (0, 3210, 0), (1, 3021, 0), (3, 3120, 7), (1, 3120, 7),
   (3, 3210, 7), (2, 3210, 7), (0, 3210, 0), (1, 3210, 7), (0, 3210, 0), (0, 3210, 7)]

private def catTableBySeed (sk : Fin 6) : List (ℕ × ℕ × ℕ) := match sk.1 with
  | 0 => [(0, 3210, 0)]
  | 1 => [(1, 3210, 0), (6, 43210, 0), (6, 42310, 12)]
  | 2 =>
    [(2, 3210, 0), (7, 43210, 0), (8, 43210, 0), (8, 43120, 0), (17, 543210, 0), (9, 43210, 0),
     (15, 543210, 0), (18, 543210, 0), (21, 543120, 0), (30, 6543210, 0), (10, 43210, 0),
     (15, 534210, 0), (19, 543210, 0), (15, 435201, 0), (26, 6543210, 0), (27, 4365201, 0),
     (11, 43210, 0), (16, 543210, 0), (20, 543120, 32), (18, 435201, 0), (27, 6543210, 0),
     (30, 4356201, 16), (11, 43120, 16), (16, 534210, 0), (20, 543210, 0), (19, 435201, 0),
     (27, 6534210, 0), (32, 6543210, 0), (9, 43120, 0), (15, 543120, 0), (21, 543210, 0),
     (18, 543120, 0), (30, 6453120, 0), (22, 543210, 0), (28, 6543210, 0), (31, 6543210, 0),
     (31, 5643120, 0), (35, 76543210, 0), (22, 354021, 0), (29, 6534210, 0), (31, 3546012, 16),
     (29, 6435201, 0), (33, 76543210, 0), (34, 74365201, 0), (18, 345021, 16), (27, 5643120, 32),
     (30, 3456021, 48), (31, 3465021, 32), (34, 76534210, 0), (35, 34756021, 80), (10, 43120, 0),
     (15, 534120, 0), (19, 543120, 0), (22, 534201, 0), (29, 6543210, 0), (31, 5346102, 16),
     (23, 543210, 0), (28, 6534210, 0), (28, 6435201, 0), (33, 75634210, 0), (19, 345021, 16),
     (27, 5634120, 32), (32, 5643120, 32), (31, 6435201, 0), (34, 76543210, 0),
     (35, 74356201, 16), (15, 435021, 0), (26, 6543120, 0), (27, 4365021, 0), (29, 4365021, 0),
     (33, 65743120, 0), (34, 43765021, 0), (28, 4365021, 0), (33, 56734120, 0), (33, 56437102, 0),
     (36, 876543210, 0)]
  | 3 =>
    [(3, 3210, 0), (8, 34210, 0), (12, 43210, 0), (17, 534210, 0), (11, 34201, 0),
     (18, 534210, 0), (20, 345102, 24), (30, 6534210, 0), (11, 34102, 8), (19, 534210, 0),
     (16, 435201, 0), (27, 4356201, 0), (12, 34021, 24), (20, 534210, 0), (20, 435201, 0),
     (32, 6534210, 0), (8, 34012, 8), (21, 534210, 0), (20, 354012, 24), (30, 6435120, 0),
     (19, 354012, 8), (31, 6534210, 0), (32, 5346102, 24), (35, 76534210, 0), (18, 354012, 8),
     (31, 3564012, 8), (27, 5346102, 8), (34, 74356201, 0), (17, 345021, 24), (30, 3465021, 40),
     (30, 3564012, 40), (35, 34765021, 72)]
  | 4 =>
    [(4, 3210, 0), (8, 13420, 20), (8, 13240, 18), (17, 423510, 20), (7, 21430, 30),
     (13, 43210, 0), (21, 513420, 20), (18, 513240, 50), (30, 6423510, 20), (15, 512340, 30),
     (14, 43210, 0), (19, 513240, 18), (15, 521340, 30), (15, 125304, 14), (27, 4305261, 50),
     (28, 5621340, 30), (11, 3214, 2), (20, 513420, 52), (16, 521430, 62), (18, 135204, 18),
     (30, 4326501, 16), (27, 6512340, 30), (11, 3124, 20), (20, 513240, 18), (16, 512430, 62),
     (19, 135204, 26), (32, 6513240, 18), (27, 6521340, 30), (13, 43120, 0), (18, 513420, 52),
     (21, 513240, 18), (30, 6513420, 84), (15, 512430, 30), (24, 543210, 0), (31, 5613420, 84),
     (31, 6513240, 50), (35, 76423510, 148), (26, 5612430, 30), (24, 354021, 18),
     (31, 3516042, 16), (29, 5612430, 30), (29, 5216403, 14), (34, 74305261, 50),
     (33, 67512340, 30), (18, 315024, 52), (30, 3426051, 48), (27, 5612430, 62),
     (31, 3165024, 100), (35, 34726051, 80), (34, 56712430, 94), (14, 43120, 0), (19, 513420, 20),
     (15, 521430, 30), (24, 534201, 36), (31, 5316402, 16), (29, 5621430, 30), (25, 543210, 0),
     (26, 5621430, 30), (26, 5126403, 14), (33, 65721340, 30), (19, 315024, 60),
     (32, 5613420, 52), (27, 5621430, 62), (31, 6135204, 18), (35, 74326501, 16),
     (34, 56721430, 94), (15, 125034, 14), (27, 4305621, 52), (28, 5621430, 30),
     (29, 2156043, 14), (34, 43705621, 84), (33, 75612430, 30), (26, 1256043, 14),
     (33, 57621430, 30), (33, 57126403, 14), (36, 576821430, 30)]
  | _ => [(5, 3210, 0)]

private def seedMat54 (idx : ℕ) : Matrix (Fin 4) (Fin 4) ℤ :=
  let s : ℤ := if idx < 27 then -1 else 1
  let c0 : ℤ := ((idx % 27) / 9 : ℤ) - 1; let c1 : ℤ := ((idx % 9) / 3 : ℤ) - 1
  let c2 : ℤ := (idx % 3 : ℤ) - 1
  !![0, 1, 1, c0; 1, 0, s, c1; 1, s, 0, c2; c0, c1, c2, 0]

private def seedNormCheck : Bool :=
  (List.range 54).all fun idx ↦
    let e := seedNormTable.getD idx (0, 0, 0); let sk := e.1; let pnat := e.2.1; let sm := e.2.2
    let M := seedMat54 idx
    decide (sk < 6) && (List.finRange 4).all (fun a ↦ decide (permAt pnat a.1 < 4)) &&
      (List.finRange 4).all (fun a ↦ (List.finRange 4).all fun b ↦
        a == b || decide (permAt pnat a.1 ≠ permAt pnat b.1)) &&
      (decide (det4Symm M = 0) || (List.finRange 4).all (fun a ↦ (List.finRange 4).all fun b ↦
        if hpa : permAt pnat a.1 < 4 then if hpb : permAt pnat b.1 < 4 then
          decide (M ⟨permAt pnat a.1, hpa⟩ ⟨permAt pnat b.1, hpb⟩ =
            maskSign sm a.1 * maskSign sm b.1 * (((all37Rows[sk]!)[a.1]!)[b.1]!))
        else false else false))

private lemma seedNormCheck_ok : seedNormCheck = true := by decide

private def candsCompleteCheck (sk : Fin 6) : Bool :=
  let sRows := all37Rows[sk.1]!
  let M0 : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j ↦ (sRows[i.1]!)[j.1]!
  let A := adj4Symm M0
  (List.range 81).all fun c ↦
    let v := decodeVec c
    (v 0 == 0 && v 1 == 0 && v 2 == 0 && v 3 == 0) || decide (firstNZ v ≠ -1) ||
      decide (qf4 A v v ≠ 0) ||
      (List.finRange 4).any (fun i ↦
        (List.finRange 4).all (fun j ↦ decide (v j = M0 i j)) ||
        (List.finRange 4).all (fun j ↦ decide (v j = -M0 i j))) ||
      (seedCands sk).contains c

private lemma candsCompleteCheck_ok (sk : Fin 6) : candsCompleteCheck sk = true := by
  fin_cases sk <;> decide

private def candCompat (sk : Fin 6) (i j : ℕ) : Bool :=
  let sRows := all37Rows[sk.1]!
  let M0 : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun a b ↦ (sRows[a.1]!)[b.1]!
  let D := det4Symm M0
  let val := qf4 (adj4Symm M0) (decodeVec ((seedCands sk).getD i 0))
    (decodeVec ((seedCands sk).getD j 0))
  val == -D || val == 0 || val == D

private def validSubsetsFrom (sk : Fin 6) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => let prev := validSubsetsFrom sk k
    prev ++ (prev.filter fun sub ↦ sub.all (candCompat sk · k)).map (· ++ [k])

private lemma filter_mem_validSubsetsFrom (sk : Fin 6) (p : ℕ → Bool) :
    ∀ k, (∀ i ∈ (List.range k).filter p, ∀ j ∈ (List.range k).filter p,
      i < j → candCompat sk i j = true) → (List.range k).filter p ∈ validSubsetsFrom sk k
  | 0, _ => by simp [validSubsetsFrom]
  | k + 1, hcompat => by
    rw [List.range_succ, List.filter_append, validSubsetsFrom]
    have ih := filter_mem_validSubsetsFrom sk p k fun i hi j hj hij ↦ hcompat i
      (by rw [List.range_succ, List.filter_append]; exact List.mem_append_left _ hi)
      j (by rw [List.range_succ, List.filter_append]; exact List.mem_append_left _ hj) hij
    cases hp : p k
    · simp [hp, ih]
    · simp only [List.filter_cons_of_pos hp, List.filter_nil, List.mem_append, List.mem_map,
        List.mem_filter, List.all_eq_true]
      right; refine ⟨(List.range k).filter p, ⟨ih, fun i hi ↦ ?_⟩, rfl⟩
      exact hcompat i (by rw [List.range_succ, List.filter_append]; exact List.mem_append_left _ hi)
        k (by rw [List.range_succ, List.filter_append]; simp [hp])
        (List.mem_range.mp (List.mem_of_mem_filter hi))

private def catEntryCheck (sk : Fin 6) (sub : List ℕ) (e : ℕ × ℕ × ℕ) : Bool :=
  let catIdx := e.1; let pnat := e.2.1; let sm := e.2.2
  if hcat : catIdx < 37 then
    let n := (figure3And4Spec ⟨catIdx, hcat⟩).1
    let rows := all37Rows[catIdx]!; let sRows := all37Rows[sk.1]!
    let M0 : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun a b ↦ (sRows[a.1]!)[b.1]!
    let D := det4Symm M0; let A := adj4Symm M0; let cands := seedCands sk
    let getV (u : ℕ) : Fin 4 → ℤ :=
      if u < 4 then fun j ↦ (sRows[u]!)[j.1]! else decodeVec (cands.getD (sub.getD (u - 4) 0) 0)
    decide (4 + sub.length = n) &&
      (List.range n).all (fun a ↦ decide (permAt pnat a < n)) &&
      (List.range n).all (fun a ↦ (List.range n).all fun b ↦
        a == b || decide (permAt pnat a ≠ permAt pnat b)) &&
      (List.range n).all fun u ↦ (List.range n).all fun v ↦
        decide (D * ((rows[permAt pnat u]!)[permAt pnat v]!) =
          maskSign sm u * maskSign sm v * qf4 A (getV u) (getV v))
  else false

private def catTableCheck (sk : Fin 6) : Bool :=
  let subs := validSubsetsFrom sk (seedCands sk).length; let tbl := catTableBySeed sk
  decide (subs.length = tbl.length) && (subs.zip tbl).all fun x ↦ catEntryCheck sk x.1 x.2

private lemma catTableCheck_ok (sk : Fin 6) : catTableCheck sk = true := by
  fin_cases sk <;> decide

private def vecCode (v : Fin 4 → ℤ) : ℕ :=
  (v 0 + 1).toNat * 27 + (v 1 + 1).toNat * 9 + (v 2 + 1).toNat * 3 + (v 3 + 1).toNat

private lemma decodeVec_vecCode_fin3 (a0 a1 a2 a3 : Fin 3) :
    let c := a0.1 * 27 + a1.1 * 9 + a2.1 * 3 + a3.1
    c < 81 ∧ decodeVec c 0 = (a0.1 : ℤ) - 1 ∧ decodeVec c 1 = (a1.1 : ℤ) - 1 ∧
      decodeVec c 2 = (a2.1 : ℤ) - 1 ∧ decodeVec c 3 = (a3.1 : ℤ) - 1 := by
  revert a0 a1 a2 a3; decide

private lemma decodeVec_vecCode {v : Fin 4 → ℤ} (hv : ∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) :
    decodeVec (vecCode v) = v ∧ vecCode v < 81 := by
  have hb : ∀ x : ℤ, x = -1 ∨ x = 0 ∨ x = 1 →
      ∃ a : Fin 3, (x + 1).toNat = a.1 ∧ (a.1 : ℤ) - 1 = x := by
    rintro x (rfl | rfl | rfl)
    · exact ⟨0, rfl, rfl⟩
    · exact ⟨1, rfl, rfl⟩
    · exact ⟨2, rfl, rfl⟩
  obtain ⟨a0, h0, e0⟩ := hb (v 0) (hv 0); obtain ⟨a1, h1, e1⟩ := hb (v 1) (hv 1)
  obtain ⟨a2, h2, e2⟩ := hb (v 2) (hv 2); obtain ⟨a3, h3, e3⟩ := hb (v 3) (hv 3)
  have hd := decodeVec_vecCode_fin3 a0 a1 a2 a3
  have hc : vecCode v = a0.1 * 27 + a1.1 * 9 + a2.1 * 3 + a3.1 := by simp [vecCode, h0, h1, h2, h3]
  rw [hc]; refine ⟨funext fun i ↦ ?_, hd.1⟩
  fin_cases i
  · exact hd.2.1.trans e0
  · exact hd.2.2.1.trans e1
  · exact hd.2.2.2.1.trans e2
  · exact hd.2.2.2.2.trans e3

private def switchSign {S : Type*} (τ : Sym2 S → ℤˣ) (χ : S → ℤˣ) : Sym2 S → ℤˣ :=
  fun e ↦ Sym2.lift ⟨fun u v ↦ χ u * τ s(u, v) * χ v, fun u v ↦ by
    dsimp only; rw [Sym2.eq_swap]; ac_rfl⟩ e

private lemma isMultipleFree_switchSign {S : Type*} {H : SimpleGraph S} {τ : Sym2 S → ℤˣ}
    (hMF : IsMultipleFree H τ) (χ : S → ℤˣ) : IsMultipleFree H (switchSign τ χ) := by
  rw [isMultipleFree_def]; intro x y hxy
  rcases (isMultiple_def _ _ x y).mp hxy with ⟨hne, hN, k, hk⟩
  refine (isMultipleFree_def H τ).mp hMF x y
    ((isMultiple_def _ _ x y).mpr ⟨hne, hN, χ x * k * χ y, fun z hz ↦ ?_⟩)
  have h1 := hk z hz; dsimp only [switchSign, Sym2.lift_mk] at h1
  have hu : ∀ u : ℤˣ, u * u = 1 := fun u ↦ by rcases Int.units_eq_one_or u with rfl | rfl <;> rfl
  calc τ s(x, z) = (χ x * χ x) * τ s(x, z) * (χ z * χ z) := by simp [hu]
    _ = χ x * (χ x * τ s(x, z) * χ z) * χ z := by ac_rfl
    _ = χ x * (k * (χ y * τ s(y, z) * χ z)) * χ z := by rw [h1]
    _ = (χ x * k * χ y) * τ s(y, z) * (χ z * χ z) := by ac_rfl
    _ = (χ x * k * χ y) * τ s(y, z) := by simp [hu]

private lemma isMultiple_of_signedAdj_col {S : Type*} {H : SimpleGraph S} {τ : Sym2 S → ℤˣ}
    {x y : S} (hne : x ≠ y) (k : ℤˣ)
    (hk : ∀ z : S, signedAdjMatrix H τ x z = ((k : ℤ) : ℝ) * signedAdjMatrix H τ y z) :
    IsMultiple H τ x y := by
  rw [isMultiple_def]; have hk0 : ((k : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr k.ne_zero
  have hN : H.neighborSet x = H.neighborSet y := by
    ext z; simp only [SimpleGraph.mem_neighborSet]; constructor
    · intro hxz; by_contra hyz; have h := hk z
      rw [signedAdjMatrix_apply_of_adj hxz, signedAdjMatrix_apply_of_not_adj hyz, mul_zero] at h
      rcases Int.units_eq_one_or (τ s(x, z)) with h1 | h1 <;> simp [h1] at h
    · intro hyz; by_contra hxz; have h := hk z
      rw [signedAdjMatrix_apply_of_not_adj hxz, signedAdjMatrix_apply_of_adj hyz] at h
      rcases Int.units_eq_one_or (τ s(y, z)) with h1 | h1 <;> simp [h1] at h
      exact hk0 (by linarith)
  refine ⟨hne, hN, k, fun z hz ↦ ?_⟩
  have hxz : H.Adj x z := hz; have hyz : H.Adj y z := (hN ▸ hz : z ∈ H.neighborSet y)
  have h := hk z; rw [signedAdjMatrix_apply_of_adj hxz, signedAdjMatrix_apply_of_adj hyz] at h
  exact Units.ext (Int.cast_injective (α := ℝ) (by simpa [Int.cast_mul] using h))

private lemma firstNZ_neg {v : Fin 4 → ℤ} : firstNZ (fun i ↦ -v i) = -firstNZ v := by
  simp only [firstNZ, neg_ne_zero]; split_ifs <;> ring

private lemma firstNZ_ne_zero_of_ne_zero {v : Fin 4 → ℤ} (h : v ≠ 0) : firstNZ v ≠ 0 := by
  by_contra h0; apply h; ext i; simp only [firstNZ] at h0
  split_ifs at h0 <;> fin_cases i <;> simp_all

private lemma seedMat54_fin (b : Bool) (a0 a1 a2 : Fin 3) :
    let idx := (if b then 0 else 27) + a0.1 * 9 + a1.1 * 3 + a2.1
    let s : ℤ := if b then -1 else 1
    idx < 54 ∧ seedMat54 idx = !![0, 1, 1, (a0.1 : ℤ) - 1; 1, 0, s, (a1.1 : ℤ) - 1;
      1, s, 0, (a2.1 : ℤ) - 1; (a0.1 : ℤ) - 1, (a1.1 : ℤ) - 1, (a2.1 : ℤ) - 1, 0] := by
  revert b a0 a1 a2; decide

private lemma seedMat54_of_entries {s c0 c1 c2 : ℤ} (hs : s = -1 ∨ s = 1)
    (h0 : c0 = -1 ∨ c0 = 0 ∨ c0 = 1) (h1 : c1 = -1 ∨ c1 = 0 ∨ c1 = 1)
    (h2 : c2 = -1 ∨ c2 = 0 ∨ c2 = 1) :
    let idx := (if s = -1 then 0 else 27) + (c0 + 1).toNat * 9 +
      (c1 + 1).toNat * 3 + (c2 + 1).toNat
    idx < 54 ∧ seedMat54 idx = !![0, 1, 1, c0; 1, 0, s, c1; 1, s, 0, c2; c0, c1, c2, 0] := by
  have hsB : ∃ b : Bool,
      (if s = -1 then 0 else 27) = (if b then 0 else 27) ∧ (if b then (-1 : ℤ) else 1) = s := by
    rcases hs with rfl | rfl <;> [exact ⟨true, rfl, rfl⟩; exact ⟨false, rfl, rfl⟩]
  have hb : ∀ x : ℤ, x = -1 ∨ x = 0 ∨ x = 1 →
      ∃ a : Fin 3, (x + 1).toNat = a.1 ∧ (a.1 : ℤ) - 1 = x := by
    rintro x (rfl | rfl | rfl)
    · exact ⟨0, rfl, rfl⟩
    · exact ⟨1, rfl, rfl⟩
    · exact ⟨2, rfl, rfl⟩
  obtain ⟨b, hb0, hbs⟩ := hsB; obtain ⟨a0, h0', e0⟩ := hb c0 h0
  obtain ⟨a1, h1', e1⟩ := hb c1 h1; obtain ⟨a2, h2', e2⟩ := hb c2 h2
  have hf := seedMat54_fin b a0 a1 a2
  dsimp only; rw [hb0, h0', h1', h2', hf.2, hbs, e0, e1, e2]; exact ⟨hf.1, rfl⟩

private def edgeInt {S : Type*} (H : SimpleGraph S) [DecidableRel H.Adj]
    (σ' : Sym2 S → ℤˣ) (u v : S) : ℤ :=
  if H.Adj u v then (σ' s(u, v) : ℤ) else 0

private lemma edgeInt_real {S : Type*} (H : SimpleGraph S) [DecidableRel H.Adj]
    (σ' : Sym2 S → ℤˣ) (u v : S) : ((edgeInt H σ' u v : ℤ) : ℝ) = signedAdjMatrix H σ' u v := by
  by_cases h : H.Adj u v <;> simp [edgeInt, h]

private lemma edgeInt_pm {S : Type*} (H : SimpleGraph S) [DecidableRel H.Adj]
    (σ' : Sym2 S → ℤˣ) (u v : S) :
    edgeInt H σ' u v = -1 ∨ edgeInt H σ' u v = 0 ∨ edgeInt H σ' u v = 1 := by
  by_cases h : H.Adj u v
  · rcases Int.units_eq_one_or (σ' s(u, v)) with h1 | h1 <;> simp [edgeInt, h, h1]
  · simp [edgeInt, h]

private lemma submatrix_det_edgeInt {S : Type*} (H : SimpleGraph S) [DecidableRel H.Adj]
    (σ' : Sym2 S → ℤˣ) (G : Fin 4 → S) (M : Matrix (Fin 4) (Fin 4) ℤ)
    (hM : ∀ a b, edgeInt H σ' (G a) (G b) = M a b) :
    ((signedAdjMatrix H σ').submatrix G G).det = ((det4Symm M : ℤ) : ℝ) := by
  have hsub : (signedAdjMatrix H σ').submatrix G G = M.map (Int.cast : ℤ → ℝ) := by
    ext a b; rw [Matrix.submatrix_apply, ← edgeInt_real, hM, Matrix.map_apply]
  have hdiag : ∀ a, (M.map (Int.cast : ℤ → ℝ)) a a = 0 := fun a ↦ by
    simp [← hM, edgeInt]
  have hsymm : ∀ a b,
      (M.map (Int.cast : ℤ → ℝ)) a b = (M.map (Int.cast : ℤ → ℝ)) b a := fun a b ↦ by
    simp [← hM, edgeInt_real, (isSymm_signedAdjMatrix H σ').apply]
  rw [hsub, ← det4Symm_eq_det _ hdiag hsymm, ← det4Symm_map_intCast]

private lemma catalog_match_iso {S : Type*} (H : SimpleGraph S) [DecidableRel H.Adj]
    (τ₁ : Sym2 S → ℤˣ) (catIdx : Fin 37) (pnatC smaskC : ℕ)
    (e : Fin (figure3And4Spec catIdx).1 ≃ S)
    (hperm_lt : ∀ a < (figure3And4Spec catIdx).1, permAt pnatC a < (figure3And4Spec catIdx).1)
    (hperm_inj : ∀ a < (figure3And4Spec catIdx).1, ∀ b < (figure3And4Spec catIdx).1,
      a = b ∨ permAt pnatC a ≠ permAt pnatC b)
    (hedge : ∀ a b : Fin (figure3And4Spec catIdx).1,
      edgeEntry (figure3And4Spec catIdx).2 (permAt pnatC a.1) (permAt pnatC b.1) =
        maskSign smaskC a.1 * maskSign smaskC b.1 * edgeInt H τ₁ (e a) (e b)) :
    IsSwitchingEquiv H τ₁ (figure3And4Graph catIdx) (figure3And4Sign catIdx) := by
  let n := (figure3And4Spec catIdx).1
  let perm : Fin n → Fin n := fun a ↦ ⟨permAt pnatC a.1, hperm_lt a.1 a.2⟩
  have hperm_bij : Function.Bijective perm := Finite.injective_iff_bijective.mp fun a b hab ↦
    (hperm_inj a.1 a.2 b.1 b.2).elim Fin.ext (fun h ↦ absurd (congrArg Fin.val hab) h)
  let eGraph : S ≃ Fin n := e.symm.trans (Equiv.ofBijective perm hperm_bij)
  let χC : S → ℤˣ := fun s ↦ maskSignUnit smaskC (e.symm s).1
  have hadj_iff : ∀ x y : S, (figure3And4Graph catIdx).Adj (eGraph x) (eGraph y) ↔ H.Adj x y := by
    intro x y; obtain ⟨a, rfl⟩ := e.surjective x; obtain ⟨b, rfl⟩ := e.surjective y
    have h1 : eGraph (e a) = perm a := by simp [eGraph]
    have h2 : eGraph (e b) = perm b := by simp [eGraph]
    rw [figure3And4Graph_def, h1, h2, specGraph_adj_iff_edgeEntry_ne_zero]
    change edgeEntry (figure3And4Spec catIdx).2 (permAt pnatC a.1) (permAt pnatC b.1) ≠ 0 ↔ _
    rw [hedge a b]
    have hms1 : maskSign smaskC a.1 ≠ 0 := by unfold maskSign; split_ifs <;> decide
    have hms2 : maskSign smaskC b.1 ≠ 0 := by unfold maskSign; split_ifs <;> decide
    simp only [ne_eq, mul_eq_zero, hms1, hms2, false_or]
    by_cases hxy : H.Adj (e a) (e b)
    · simp only [edgeInt, hxy, ite_true, iff_true]
      rcases Int.units_eq_one_or (τ₁ s(e a, e b)) with h | h <;> simp [h]
    · simp [edgeInt, hxy]
  rw [isSwitchingEquiv_def]; refine ⟨⟨eGraph, fun {x y} ↦ hadj_iff x y⟩, χC, fun x y hxy ↦ ?_⟩
  obtain ⟨a, rfl⟩ := e.surjective x; obtain ⟨b, rfl⟩ := e.surjective y
  have h1 : eGraph (e a) = perm a := by simp [eGraph]
  have h2 : eGraph (e b) = perm b := by simp [eGraph]
  have hadj' : (figure3And4Graph catIdx).Adj (perm a) (perm b) := by
    rw [← h1, ← h2]; exact (hadj_iff (e a) (e b)).mpr hxy
  have hreal := edgeEntry_eq_specAdj n (figure3And4Spec catIdx).2 (perm a) (perm b)
  change (edgeEntry (figure3And4Spec catIdx).2 (permAt pnatC a.1)
    (permAt pnatC b.1) : ℝ) = _ at hreal
  rw [hedge a b,
    signedAdjMatrix_apply_of_adj (by simpa [figure3And4Graph_def] using hadj')] at hreal
  have hms_eq : ∀ m i, ((maskSignUnit m i : ℤˣ) : ℤ) = maskSign m i := fun m i ↦ by
    unfold maskSignUnit maskSign; split_ifs <;> rfl
  have hint : ((maskSignUnit smaskC a.1 * maskSignUnit smaskC b.1 * τ₁ s(e a, e b) : ℤˣ) : ℤ) =
      ((specSign n (figure3And4Spec catIdx).2 s(perm a, perm b) : ℤˣ) : ℤ) :=
    Int.cast_injective (α := ℝ) (by
      simpa [edgeInt, hxy, ← hms_eq, figure3And4Sign_def] using hreal)
  change figure3And4Sign catIdx s(eGraph (e a), eGraph (e b)) = _
  rw [h1, h2]
  exact Units.ext (by rw [figure3And4Sign_def, ← hint]; simp [χC, hms_eq]; ring)

private lemma lemma_2_6_from_seed {S : Type*} [Fintype S] (H : SimpleGraph S)
    [DecidableRel H.Adj] (τ₁ : Sym2 S → ℤˣ) (hNoIso : HasNoIsolatedVertices H)
    (hMF₁ : IsMultipleFree H τ₁) (hrk₁ : signedRank H τ₁ = 4) (sk : Fin 6)
    (F₁ : Fin 4 → S) (hF₁inj : Function.Injective F₁)
    (hM0_match : ∀ a b : Fin 4,
      edgeInt H τ₁ (F₁ a) (F₁ b) = ((all37Rows[sk.1]!)[a.1]!)[b.1]!)
    (hb_fnz : ∀ u : {s : S // s ∉ Set.range F₁},
      firstNZ (fun a ↦ edgeInt H τ₁ u.1 (F₁ a)) = -1) :
    IsSwitchingEquivFigure3Or4 H τ₁ := by
  classical
  let M0 : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun a b ↦ ((all37Rows[sk.1]!)[a.1]!)[b.1]!
  have hdsk : det4Symm M0 ≠ 0 := by
    have hsp := List.all_eq_true.mp specCheck_all ⟨sk.1, by omega⟩ (List.mem_finRange _)
    simp only [specCheck, Bool.and_eq_true, decide_eq_true_eq] at hsp
    simpa [M0] using hsp.1.1.1.1.1.1.2
  have hdet₁ : ((signedAdjMatrix H τ₁).submatrix F₁ F₁).det ≠ 0 := by
    rw [submatrix_det_edgeInt H τ₁ F₁ M0 hM0_match]; exact Int.cast_ne_zero.mpr hdsk
  have hfac₁ := signedAdj_rank_four_factor H τ₁ F₁ hF₁inj hrk₁ hdet₁
  have hfac_int : ∀ u w : S, det4Symm M0 * edgeInt H τ₁ u w =
      qf4 (adj4Symm M0) (fun a ↦ edgeInt H τ₁ u (F₁ a)) (fun b ↦ edgeInt H τ₁ w (F₁ b)) := by
    intro u w; apply Int.cast_injective (α := ℝ); have hr := hfac₁ u w
    have hA4 : (signedAdjMatrix H τ₁).submatrix F₁ F₁ = M0.map (Int.cast : ℤ → ℝ) := by
      ext a b; rw [Matrix.submatrix_apply, ← edgeInt_real, hM0_match, Matrix.map_apply]; rfl
    rw [hA4, ← det4Symm_map_intCast, ← adj4Symm_map_intCast] at hr
    rw [qf4_eq_sum]
    simp only [Int.cast_mul, ← edgeInt_real, Int.cast_sum, Matrix.map_apply] at hr ⊢
    convert hr using 2; rename_i a; refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hsymm1 : edgeInt H τ₁ (F₁ b) w = edgeInt H τ₁ w (F₁ b) := Int.cast_injective (α := ℝ) (by
      rw [edgeInt_real, edgeInt_real]; exact (isSymm_signedAdjMatrix H τ₁).apply w (F₁ b))
    rw [hsymm1]
  have hb_ne0 : ∀ u : S, (fun a ↦ edgeInt H τ₁ u (F₁ a)) ≠ 0 := fun u h0 ↦ by
    obtain ⟨w, hw⟩ := (hasNoIsolatedVertices_def H).mp hNoIso u
    have hfac0 := hfac_int u w; rw [qf4_eq_sum] at hfac0
    simp only [show ∀ a, edgeInt H τ₁ u (F₁ a) = 0 from congrFun h0,
      zero_mul, Finset.sum_const_zero, mul_eq_zero] at hfac0
    rcases hfac0 with hD | he0; · exact hdsk hD
    · have hadj : H.Adj u w := hw
      rcases Int.units_eq_one_or (τ₁ s(u, w)) with h1 | h1 <;> simp [edgeInt, hadj, h1] at he0
  have hb_inj : Function.Injective (fun u : S ↦ fun a ↦ edgeInt H τ₁ u (F₁ a)) := fun u v huv ↦ by
    by_contra hne; refine (isMultipleFree_def H τ₁).mp hMF₁ u v
      (isMultiple_of_signedAdj_col hne 1 fun w ↦ ?_)
    rw [← edgeInt_real, ← edgeInt_real, show (((1 : ℤˣ) : ℤ) : ℝ) = ((1 : ℤ) : ℝ) by rfl,
      ← Int.cast_mul]; apply congrArg (Int.cast : ℤ → ℝ)
    have hdiff := (hfac_int u w).trans (congrArg (qf4 (adj4Symm M0) · _) huv)
    rw [← hfac_int v w] at hdiff; simpa using mul_left_cancel₀ hdsk hdiff
  let R4 := {s : S // s ∉ Set.range F₁}
  have hb_cand : ∀ u : R4, vecCode (fun a ↦ edgeInt H τ₁ u.1 (F₁ a)) ∈ seedCands sk := fun u ↦ by
    have hdec := decodeVec_vecCode (fun a ↦ edgeInt_pm H τ₁ u.1 (F₁ a))
    have hcc := List.all_eq_true.mp (candsCompleteCheck_ok sk) _ (List.mem_range.mpr hdec.2)
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq, List.any_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at hcc
    rw [hdec.1] at hcc
    have hqf0 : qf4 (adj4Symm M0) (fun a ↦ edgeInt H τ₁ u.1 (F₁ a))
        (fun a ↦ edgeInt H τ₁ u.1 (F₁ a)) = 0 := by
      rw [← hfac_int u.1 u.1, show edgeInt H τ₁ u.1 u.1 = 0 by simp [edgeInt], mul_zero]
    have hneM0 : ∀ i : Fin 4, (∃ j, edgeInt H τ₁ u.1 (F₁ j) ≠ M0 i j) ∧
        (∃ j, edgeInt H τ₁ u.1 (F₁ j) ≠ -M0 i j) := fun i ↦ by
      have hne : u.1 ≠ F₁ i := fun heq ↦ u.2 ⟨i, heq.symm⟩; constructor
      · by_contra! hm; exact hne (hb_inj (funext fun j ↦ (hm j).trans (hM0_match i j).symm))
      · by_contra! hm; refine (isMultipleFree_def H τ₁).mp hMF₁ u.1 (F₁ i)
          (isMultiple_of_signedAdj_col hne (-1) fun w ↦ ?_)
        rw [← edgeInt_real, ← edgeInt_real, show ((((-1 : ℤˣ) : ℤ) : ℝ)) = ((-1 : ℤ) : ℝ) by rfl,
          ← Int.cast_mul]; apply congrArg (Int.cast : ℤ → ℝ)
        have hqneg : qf4 (adj4Symm M0) (fun a ↦ edgeInt H τ₁ u.1 (F₁ a))
              (fun b ↦ edgeInt H τ₁ w (F₁ b)) =
            -qf4 (adj4Symm M0) (fun a ↦ edgeInt H τ₁ (F₁ i) (F₁ a))
              (fun b ↦ edgeInt H τ₁ w (F₁ b)) := by
          simp only [qf4_eq_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          have hM0r : M0 i a = ((all37Rows[sk.1]!)[i.1]!)[a.1]! := rfl
          rw [hm a, hM0_match i a, hM0r]; ring
        have hd1 := hfac_int u.1 w; have hd2 := hfac_int (F₁ i) w
        exact mul_left_cancel₀ hdsk (by linarith : det4Symm M0 * edgeInt H τ₁ u.1 w =
          det4Symm M0 * (-1 * edgeInt H τ₁ (F₁ i) w))
    rcases hcc with (((h0 | hfnz) | hq) | ⟨i, hi⟩) | hmem
    · exact absurd (funext fun j ↦ by fin_cases j <;> simp [h0]) (hb_ne0 u.1)
    · exact absurd (hb_fnz u) hfnz
    · exact absurd hqf0 hq
    · rcases hi with ⟨_, h | h⟩
      · obtain ⟨j, hj⟩ := (hneM0 i).1; exact False.elim (hj (by simpa [M0] using h j))
      · obtain ⟨j, hj⟩ := (hneM0 i).2; exact False.elim (hj (by simpa [M0] using h j))
    · exact List.contains_iff_mem.mp hmem
  let pBool : ℕ → Bool := fun j ↦
    decide (∃ u : R4, vecCode (fun a ↦ edgeInt H τ₁ u.1 (F₁ a)) = (seedCands sk).getD j 0)
  let sub := (List.range (seedCands sk).length).filter pBool
  have hsub_mem : sub ∈ validSubsetsFrom sk (seedCands sk).length :=
    filter_mem_validSubsetsFrom sk pBool (seedCands sk).length fun i hi j hj hij ↦ by
      have hi2 : ∃ u : R4, vecCode (fun a ↦ edgeInt H τ₁ u.1 (F₁ a)) = (seedCands sk).getD i 0 := by
        simpa [pBool] using (List.mem_filter.mp hi).2
      have hj2 : ∃ w : R4, vecCode (fun a ↦ edgeInt H τ₁ w.1 (F₁ a)) = (seedCands sk).getD j 0 := by
        simpa [pBool] using (List.mem_filter.mp hj).2
      obtain ⟨u, hu⟩ := hi2; obtain ⟨w, hw⟩ := hj2
      have hdu : decodeVec ((seedCands sk).getD i 0) = fun a ↦ edgeInt H τ₁ u.1 (F₁ a) := by
        rw [← hu]; exact (decodeVec_vecCode (fun a ↦ edgeInt_pm H τ₁ u.1 (F₁ a))).1
      have hdw : decodeVec ((seedCands sk).getD j 0) = fun a ↦ edgeInt H τ₁ w.1 (F₁ a) := by
        rw [← hw]; exact (decodeVec_vecCode (fun a ↦ edgeInt_pm H τ₁ w.1 (F₁ a))).1
      dsimp only [candCompat]; rw [hdu, hdw]; simp only [Bool.or_eq_true, beq_iff_eq]
      have hval := (hfac_int u.1 w.1).symm
      rcases edgeInt_pm H τ₁ u.1 w.1 with he | he | he <;> simp [M0, hval, he]
  have hcat := catTableCheck_ok sk
  simp only [catTableCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcat
  obtain ⟨kidx, hklt, hksub⟩ := List.mem_iff_getElem.mp hsub_mem
  have hklt2 : kidx < (catTableBySeed sk).length := hcat.1 ▸ hklt
  have hkzip :
      kidx < ((validSubsetsFrom sk (seedCands sk).length).zip (catTableBySeed sk)).length := by
    rw [List.length_zip]; omega
  have hce := hcat.2 ((validSubsetsFrom sk (seedCands sk).length).zip (catTableBySeed sk))[kidx]
    (List.getElem_mem hkzip)
  rw [List.getElem_zip, hksub] at hce
  let wc := (catTableBySeed sk)[kidx]'hklt2
  let catIdx := wc.1; let pnatC := wc.2.1; let smaskC := wc.2.2
  dsimp only [catEntryCheck] at hce
  split_ifs at hce with hcatlt
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hce
  rcases hce with ⟨⟨⟨hn_eq, hperm_lt⟩, hperm_inj⟩, hcat_match⟩
  let n := (figure3And4Spec ⟨catIdx, hcatlt⟩).1
  have hn_eq' : 4 + sub.length = n := hn_eq
  have hperm_lt' : ∀ a < n, permAt pnatC a < n := hperm_lt
  have hperm_inj' : ∀ a < n, ∀ b < n, a = b ∨ permAt pnatC a ≠ permAt pnatC b := fun a ha b hb ↦ by
    have := hperm_inj a ha b hb; simpa [Bool.or_eq_true, beq_iff_eq] using this
  have hsub_nodup : sub.Nodup := (List.nodup_range).filter pBool
  have hsub_u : ∀ j ∈ sub, ∃! u : R4,
      vecCode (fun a ↦ edgeInt H τ₁ u.1 (F₁ a)) = (seedCands sk).getD j 0 := fun j hj ↦ by
    simp only [sub, List.mem_filter, List.mem_range, pBool] at hj
    rw [decide_eq_true_eq] at hj
    obtain ⟨u, hu⟩ := hj.2; refine ⟨u, hu, fun v hv ↦ Subtype.ext (hb_inj ?_)⟩
    dsimp only; rw [← (decodeVec_vecCode (fun a ↦ edgeInt_pm H τ₁ v.1 (F₁ a))).1,
      ← (decodeVec_vecCode (fun a ↦ edgeInt_pm H τ₁ u.1 (F₁ a))).1, hv, hu]
  let pickU : Fin sub.length → R4 :=
    fun r ↦ Classical.choose (hsub_u sub[r.1] (List.getElem_mem r.2)).exists
  have hpick_spec : ∀ r : Fin sub.length,
      vecCode (fun a ↦ edgeInt H τ₁ (pickU r).1 (F₁ a)) = (seedCands sk).getD sub[r.1] 0 :=
    fun r ↦ Classical.choose_spec (hsub_u sub[r.1] (List.getElem_mem r.2)).exists
  have hpick_inj : Function.Injective pickU := fun r₁ r₂ hr ↦ by
    have heq : (seedCands sk).getD sub[r₁.1] 0 = (seedCands sk).getD sub[r₂.1] 0 := by
      rw [← hpick_spec r₁, ← hpick_spec r₂, hr]
    have hlt1 : sub[r₁.1] < (seedCands sk).length :=
      List.mem_range.mp (List.mem_of_mem_filter (List.getElem_mem r₁.2))
    have hlt2 : sub[r₂.1] < (seedCands sk).length :=
      List.mem_range.mp (List.mem_of_mem_filter (List.getElem_mem r₂.2))
    have hnd_cands : (seedCands sk).Nodup := by clear * -; revert sk; decide
    have hsub_eq : sub[r₁.1] = sub[r₂.1] := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1,
        List.getElem?_eq_getElem hlt2] at heq
      exact (List.Nodup.getElem_inj_iff hnd_cands).mp heq
    exact Fin.ext ((List.Nodup.getElem_inj_iff hsub_nodup).mp hsub_eq)
  have hpick_surj : Function.Surjective pickU := fun u ↦ by
    have hlt := List.idxOf_lt_length_of_mem (hb_cand u)
    have hmem : (seedCands sk).idxOf (vecCode (fun a ↦ edgeInt H τ₁ u.1 (F₁ a))) ∈ sub := by
      rw [show sub = (List.range (seedCands sk).length).filter pBool from rfl,
        List.mem_filter, List.mem_range]
      refine ⟨hlt, decide_eq_true_eq.mpr ⟨u, ?_⟩⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      exact (List.getElem_idxOf hlt).symm
    obtain ⟨r, hr, hr_eq⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨⟨r, hr⟩, (hsub_u sub[r] (List.getElem_mem hr)).unique (hpick_spec ⟨r, hr⟩) ?_⟩
    rw [hr_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    exact (List.getElem_idxOf hlt).symm
  let eNat : Fin n → S :=
    fun a ↦ if ha : a.1 < 4 then F₁ ⟨a.1, ha⟩ else (pickU ⟨a.1 - 4, by omega⟩).1
  have heNat_bij : Function.Bijective eNat := ⟨fun a b hab ↦ by
    by_cases ha : a.1 < 4 <;> by_cases hb : b.1 < 4
    · simp only [eNat, ha, hb, dite_true] at hab
      exact Fin.ext (Fin.mk.inj (hF₁inj hab))
    · simp only [eNat, ha, hb, dite_true, dite_false] at hab
      exact absurd ⟨⟨a.1, ha⟩, hab⟩ (pickU ⟨b.1 - 4, by omega⟩).2
    · simp only [eNat, ha, hb, dite_true, dite_false] at hab
      exact absurd ⟨⟨b.1, hb⟩, hab.symm⟩ (pickU ⟨a.1 - 4, by omega⟩).2
    · simp only [eNat, ha, hb, dite_false] at hab
      have hpe := hpick_inj (Subtype.ext hab)
      exact Fin.ext (by have := congrArg Fin.val hpe; dsimp at this; omega), fun s ↦ by
    by_cases h : s ∈ Set.range F₁
    · obtain ⟨i, hi⟩ := h; exact ⟨⟨i.1, by omega⟩, by simp [eNat, i.2, hi]⟩
    · obtain ⟨r, hr⟩ := hpick_surj ⟨s, h⟩
      exact ⟨⟨4 + r.1, by omega⟩, by simp [eNat, show ¬ (4 + r.1 < 4) by omega, hr]⟩⟩
  let e : Fin n ≃ S := Equiv.ofBijective eNat heNat_bij
  have heNat_eq : ∀ u : Fin n, e u = eNat u := fun _ ↦ rfl
  have hget : ∀ u : Fin n,
      (if u.1 < 4 then fun j : Fin 4 ↦ ((all37Rows[sk.1]!)[u.1]!)[j.1]!
        else decodeVec ((seedCands sk).getD (sub.getD (u.1 - 4) 0) 0)) =
        fun j ↦ edgeInt H τ₁ (e u) (F₁ j) := fun u ↦ by
    rw [heNat_eq u]; by_cases hu : u.1 < 4
    · have heu : eNat u = F₁ ⟨u.1, hu⟩ := dite_eq_left hu
      rw [ite_eq_left hu, heu]; ext j; exact (hM0_match ⟨u.1, hu⟩ j).symm
    · have hur : u.1 - 4 < sub.length := by omega
      have heu : eNat u = (pickU ⟨u.1 - 4, hur⟩).1 := dite_eq_right hu
      have hsubd : sub.getD (u.1 - 4) 0 = sub[u.1 - 4] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hur]
      rw [ite_eq_right hu, heu, hsubd, ← hpick_spec ⟨u.1 - 4, hur⟩]
      exact (decodeVec_vecCode (fun a ↦ edgeInt_pm H τ₁ (pickU ⟨u.1 - 4, hur⟩).1 (F₁ a))).1
  have hedge_match : ∀ a b : Fin n,
      edgeEntry (figure3And4Spec ⟨catIdx, hcatlt⟩).2 (permAt pnatC a.1) (permAt pnatC b.1) =
        maskSign smaskC a.1 * maskSign smaskC b.1 * edgeInt H τ₁ (e a) (e b) := fun a b ↦ by
    apply mul_left_cancel₀ hdsk
    have hcm : det4Symm M0 * (((all37Rows[catIdx]!)[permAt pnatC a.1]!)[permAt pnatC b.1]!) =
        maskSign smaskC a.1 * maskSign smaskC b.1 * qf4 (adj4Symm M0)
          (if a.1 < 4 then fun j ↦ ((all37Rows[sk.1]!)[a.1]!)[j.1]!
            else decodeVec ((seedCands sk).getD (sub.getD (a.1 - 4) 0) 0))
          (if b.1 < 4 then fun j ↦ ((all37Rows[sk.1]!)[b.1]!)[j.1]!
            else decodeVec ((seedCands sk).getD (sub.getD (b.1 - 4) 0) 0)) :=
      hcat_match a.1 a.2 b.1 b.2
    rw [all37Rows_get ⟨catIdx, hcatlt⟩ (hperm_lt' a.1 a.2) (hperm_lt' b.1 b.2),
      hget a, hget b, ← hfac_int (e a) (e b)] at hcm
    exact hcm.trans (by ring)
  rw [isSwitchingEquivFigure3Or4_def]
  exact ⟨⟨catIdx, hcatlt⟩,
    catalog_match_iso H τ₁ ⟨catIdx, hcatlt⟩ pnatC smaskC e hperm_lt' hperm_inj' hedge_match⟩

private lemma lemma_2_6_forward_aux {S : Type*} [Fintype S] (H : SimpleGraph S)
    (τ : Sym2 S → ℤˣ) (hNB : ¬ H.IsBipartite) (hNoIso : HasNoIsolatedVertices H)
    (hMF : IsMultipleFree H τ) (hrk : signedRank H τ = 4) :
    IsSwitchingEquivFigure3Or4 H τ := by
  classical
  obtain ⟨F₀, hF₀inj, h01, h12, h20, hdet₀⟩ := exists_nonsingular_four H τ hNB hrk
  let χ₀ : S → ℤˣ := fun u ↦
    if u = F₀ 1 then τ s(F₀ 0, F₀ 1) else if u = F₀ 2 then τ s(F₀ 0, F₀ 2) else 1
  let τ₀ := switchSign τ χ₀
  have hsw₀ : IsSwitchingEquiv H τ H τ₀ := by
    rw [isSwitchingEquiv_def]; exact ⟨Iso.refl, χ₀, fun _ _ _ ↦ rfl⟩
  have hdet₀' : ((signedAdjMatrix H τ₀).submatrix F₀ F₀).det ≠ 0 := by
    let D : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal fun a ↦ ((χ₀ (F₀ a) : ℤ) : ℝ)
    have hm : (signedAdjMatrix H τ₀).submatrix F₀ F₀ =
        D * (signedAdjMatrix H τ).submatrix F₀ F₀ * D := by
      ext a b; simp only [Matrix.submatrix_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, D]
      by_cases hab : H.Adj (F₀ a) (F₀ b) <;> simp [hab, τ₀, switchSign]
    have hDd : D.det ≠ 0 := by
      rw [Matrix.det_diagonal]; refine Finset.prod_ne_zero_iff.mpr fun a _ ↦ ?_
      rcases Int.units_eq_one_or (χ₀ (F₀ a)) with h | h <;> simp [h]
    rw [hm, Matrix.det_mul, Matrix.det_mul]; exact mul_ne_zero (mul_ne_zero hDd hdet₀) hDd
  have h01ne : F₀ 0 ≠ F₀ 1 := fun h ↦ absurd (hF₀inj h) (by decide)
  have h02ne : F₀ 0 ≠ F₀ 2 := fun h ↦ absurd (hF₀inj h) (by decide)
  have h21ne : F₀ 2 ≠ F₀ 1 := fun h ↦ absurd (hF₀inj h) (by decide)
  have he01 : edgeInt H τ₀ (F₀ 0) (F₀ 1) = 1 := by
    simp [edgeInt, h01, τ₀, switchSign, χ₀, h01ne, h02ne, Int.units_mul_self]
  have he02 : edgeInt H τ₀ (F₀ 0) (F₀ 2) = 1 := by
    simp [edgeInt, h20.symm, τ₀, switchSign, χ₀, h01ne, h02ne, h21ne, Int.units_mul_self]
  have he12 : edgeInt H τ₀ (F₀ 1) (F₀ 2) = -1 ∨ edgeInt H τ₀ (F₀ 1) (F₀ 2) = 1 := by
    rcases Int.units_eq_one_or (τ₀ s(F₀ 1, F₀ 2)) with h | h <;> simp [edgeInt, h12, h]
  let c0 := edgeInt H τ₀ (F₀ 0) (F₀ 3); let c1 := edgeInt H τ₀ (F₀ 1) (F₀ 3)
  let c2 := edgeInt H τ₀ (F₀ 2) (F₀ 3)
  let idx := (if edgeInt H τ₀ (F₀ 1) (F₀ 2) = -1 then 0 else 27) +
    (c0 + 1).toNat * 9 + (c1 + 1).toNat * 3 + (c2 + 1).toNat
  obtain ⟨hidx54, hseed⟩ := seedMat54_of_entries he12 (edgeInt_pm H τ₀ (F₀ 0) (F₀ 3))
    (edgeInt_pm H τ₀ (F₀ 1) (F₀ 3)) (edgeInt_pm H τ₀ (F₀ 2) (F₀ 3))
  have hMidx : ∀ a b : Fin 4, edgeInt H τ₀ (F₀ a) (F₀ b) = seedMat54 idx a b := fun a b ↦ by
    have hsymm0 : ∀ x y, edgeInt H τ₀ x y = edgeInt H τ₀ y x := fun x y ↦ Int.cast_injective
      (α := ℝ) (by rw [edgeInt_real, edgeInt_real]; exact (isSymm_signedAdjMatrix H τ₀).apply y x)
    rw [hseed]
    have he10 := (hsymm0 (F₀ 1) (F₀ 0)).trans he01
    have he20 := (hsymm0 (F₀ 2) (F₀ 0)).trans he02
    have he21 := hsymm0 (F₀ 2) (F₀ 1)
    have h30 := hsymm0 (F₀ 3) (F₀ 0); have h31 := hsymm0 (F₀ 3) (F₀ 1)
    have h32 := hsymm0 (F₀ 3) (F₀ 2)
    have hdiag0 : ∀ x : S, edgeInt H τ₀ x x = 0 := fun x ↦ by simp [edgeInt]
    fin_cases a <;> fin_cases b
    · exact hdiag0 (F₀ 0)
    · exact he01
    · exact he02
    · rfl
    · exact he10
    · exact hdiag0 (F₀ 1)
    · exact rfl
    · rfl
    · exact he20
    · exact he21
    · exact hdiag0 (F₀ 2)
    · rfl
    · exact h30
    · exact h31
    · exact h32
    · exact hdiag0 (F₀ 3)
  have hdetM : det4Symm (seedMat54 idx) ≠ 0 := fun h0 ↦
    hdet₀' (by rw [submatrix_det_edgeInt H τ₀ F₀ _ hMidx, h0, Int.cast_zero])
  have hnorm := List.all_eq_true.mp seedNormCheck_ok idx (List.mem_range.mpr hidx54)
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_finRange, true_implies] at hnorm
  rcases hnorm with ⟨⟨⟨hsk6, hplt⟩, hpinj⟩, hdet_or⟩
  rcases hdet_or with h0 | hmatch; · exact absurd h0 hdetM
  let w := seedNormTable.getD idx (0, 0, 0); let sk : Fin 6 := ⟨w.1, hsk6⟩
  let pnat := w.2.1; let smask := w.2.2
  let p : Fin 4 → Fin 4 := fun a ↦ ⟨permAt pnat a.1, hplt a⟩
  have hp_inj : Function.Injective p := fun a b hab ↦ by
    rcases hpinj a b with h | h; · exact eq_of_beq h
    · exact absurd (congrArg Fin.val hab) h
  let F₁ : Fin 4 → S := fun a ↦ F₀ (p a); have hF₁inj : Function.Injective F₁ := hF₀inj.comp hp_inj
  let bRaw : S → Fin 4 → ℤ := fun u a ↦ maskSign smask a.1 * edgeInt H τ₀ u (F₁ a)
  let κ : S → ℤˣ := fun u ↦ if h : u ∈ Set.range F₁ then maskSignUnit smask (Classical.choose h).1
    else if firstNZ (bRaw u) = -1 then 1 else -1
  let τ₁ := switchSign τ₀ κ
  have hκF₁ : ∀ a : Fin 4, κ (F₁ a) = maskSignUnit smask a.1 := fun a ↦ by
    have h : F₁ a ∈ Set.range F₁ := ⟨a, rfl⟩
    simp only [κ, h, dite_true, hF₁inj (Classical.choose_spec h)]
  have hms_eq : ∀ m i, ((maskSignUnit m i : ℤˣ) : ℤ) = maskSign m i := fun m i ↦ by
    unfold maskSignUnit maskSign; split_ifs <;> rfl
  have hms_sq : ∀ m i, maskSign m i * maskSign m i = 1 := fun m i ↦ by
    unfold maskSign; split_ifs <;> rfl
  have hsw₁ : IsSwitchingEquiv H τ₀ H τ₁ := by
    rw [isSwitchingEquiv_def]; exact ⟨Iso.refl, κ, fun _ _ _ ↦ rfl⟩
  have hrk₁ : signedRank H τ₁ = 4 :=
    hsw₁.symm.signedRank_eq.trans (hsw₀.symm.signedRank_eq.trans hrk)
  have hMF₁ : IsMultipleFree H τ₁ := isMultipleFree_switchSign (isMultipleFree_switchSign hMF χ₀) κ
  have hM0_match : ∀ a b : Fin 4, edgeInt H τ₁ (F₁ a) (F₁ b) = ((all37Rows[sk.1]!)[a.1]!)[b.1]! :=
    fun a b ↦ by
      have hm := hmatch a b; simp only [hplt a, hplt b, dite_true, decide_eq_true_eq] at hm
      have heq : edgeInt H τ₁ (F₁ a) (F₁ b) =
          maskSign smask a.1 * maskSign smask b.1 * edgeInt H τ₀ (F₀ (p a)) (F₀ (p b)) := by
        by_cases hadj : H.Adj (F₁ a) (F₁ b)
        · have hadj0 : H.Adj (F₀ (p a)) (F₀ (p b)) := hadj
          simp only [edgeInt, hadj, hadj0, ite_true, τ₁, switchSign, Sym2.lift_mk, Units.val_mul,
            hκF₁ a, hκF₁ b, hms_eq]; ring
        · have hadj0 : ¬ H.Adj (F₀ (p a)) (F₀ (p b)) := hadj
          simp [edgeInt, hadj, hadj0]
      rw [heq, hMidx (p a) (p b)]
      have hm' : seedMat54 idx (p a) (p b) =
          maskSign smask a.1 * maskSign smask b.1 * ((all37Rows[sk.1]!)[a.1]!)[b.1]! := hm
      rw [hm', show maskSign smask a.1 * maskSign smask b.1 *
        (maskSign smask a.1 * maskSign smask b.1 * ((all37Rows[sk.1]!)[a.1]!)[b.1]!) =
        (maskSign smask a.1 * maskSign smask a.1) * (maskSign smask b.1 * maskSign smask b.1) *
          ((all37Rows[sk.1]!)[a.1]!)[b.1]! by ring, hms_sq, hms_sq]; ring
  have hb_fnz : ∀ u : {s : S // s ∉ Set.range F₁}, firstNZ (fun a ↦ edgeInt H τ₁ u.1 (F₁ a)) = -1 :=
    fun u ↦ by
      have hu_eq : (fun a ↦ edgeInt H τ₁ u.1 (F₁ a)) = fun a ↦ (κ u.1 : ℤ) * bRaw u.1 a :=
        funext fun a ↦ by
          by_cases hadj : H.Adj u.1 (F₁ a)
          · simp [edgeInt, hadj, τ₁, switchSign, hκF₁ a, hms_eq, bRaw]; ring
          · simp [edgeInt, hadj, bRaw]
      have hraw_ne : bRaw u.1 ≠ 0 := fun h0 ↦ by
        obtain ⟨w, hw⟩ := (hasNoIsolatedVertices_def H).mp hNoIso u.1
        let hM0 : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun a b ↦ ((all37Rows[sk.1]!)[a.1]!)[b.1]!
        have hdsk : det4Symm hM0 ≠ 0 := by
          have hsp := List.all_eq_true.mp specCheck_all ⟨sk.1, by omega⟩ (List.mem_finRange _)
          simp only [specCheck, Bool.and_eq_true, decide_eq_true_eq] at hsp
          simpa [hM0] using hsp.1.1.1.1.1.1.2
        have hM0' : ∀ a b : Fin 4, edgeInt H τ₁ (F₁ a) (F₁ b) = hM0 a b := hM0_match
        have hdet₁ : ((signedAdjMatrix H τ₁).submatrix F₁ F₁).det ≠ 0 := by
          rw [submatrix_det_edgeInt H τ₁ F₁ hM0 hM0']; exact Int.cast_ne_zero.mpr hdsk
        have hfac₁ := signedAdj_rank_four_factor H τ₁ F₁ hF₁inj hrk₁ hdet₁ u.1 w
        have hsum0 : (fun a ↦ edgeInt H τ₁ u.1 (F₁ a)) = 0 := by rw [hu_eq, h0]; ext a; simp
        have hzero : ∀ a, signedAdjMatrix H τ₁ u.1 (F₁ a) = 0 := fun a ↦ by
          rw [← edgeInt_real, congrFun hsum0 a, Pi.zero_apply, Int.cast_zero]
        simp only [hzero, zero_mul, Finset.sum_const_zero, mul_eq_zero] at hfac₁
        rcases hfac₁ with hD | hAw
        · apply hdsk
          have hA4 : (signedAdjMatrix H τ₁).submatrix F₁ F₁ = hM0.map (Int.cast : ℤ → ℝ) := by
            ext a b; rw [Matrix.submatrix_apply, ← edgeInt_real, hM0', Matrix.map_apply]
          rw [hA4, ← det4Symm_map_intCast] at hD
          exact Int.cast_eq_zero.mp hD
        · rw [signedAdjMatrix_apply_of_adj hw] at hAw
          rcases Int.units_eq_one_or (τ₁ s(u.1, w)) with h | h <;> simp [h] at hAw
      have hfnz : firstNZ (bRaw u.1) = -1 ∨ firstNZ (bRaw u.1) = 1 := by
        have hpm : ∀ a, bRaw u.1 a = -1 ∨ bRaw u.1 a = 0 ∨ bRaw u.1 a = 1 := fun a ↦ by
          have hms1 : maskSign smask a.1 = 1 ∨ maskSign smask a.1 = -1 := by
            dsimp only [maskSign]; split_ifs <;> [left; right] <;> rfl
          rcases edgeInt_pm H τ₀ u.1 (F₁ a) with h | h | h <;> rcases hms1 with hm1 | hm1 <;>
            simp [bRaw, h, hm1]
        dsimp only [firstNZ]; split_ifs with h0 h1 h2
        · rcases hpm 0 with h | h | h <;> [exact Or.inl h; exact absurd h h0; exact Or.inr h]
        · rcases hpm 1 with h | h | h <;> [exact Or.inl h; exact absurd h h1; exact Or.inr h]
        · rcases hpm 2 with h | h | h <;> [exact Or.inl h; exact absurd h h2; exact Or.inr h]
        · rcases hpm 3 with h | h | h
          · left; exact h
          · exact absurd (funext fun j ↦ by
              fin_cases j <;> first | exact h | exact (not_not.mp h0) |
                exact (not_not.mp h1) | exact (not_not.mp h2)) hraw_ne
          · right; exact h
      have hκu : κ u.1 = if firstNZ (bRaw u.1) = -1 then 1 else -1 :=
        dite_eq_right (fun h ↦ absurd h u.2)
      rw [hu_eq, hκu]; rcases hfnz with h | h <;> simp [h, firstNZ_neg]
  obtain ⟨i, hi⟩ := (isSwitchingEquivFigure3Or4_def _ _).mp
    (lemma_2_6_from_seed H τ₁ hNoIso hMF₁ hrk₁ sk F₁ hF₁inj hM0_match hb_fnz)
  rw [isSwitchingEquivFigure3Or4_def]; exact ⟨i, hsw₀.trans (hsw₁.trans hi)⟩

/-- **Lemma 2.6** (`\label{le:2.6}`, lines 167–169, citing Zhang–Yu 2017):
for a finite non-bipartite signed graph `(G, σ)` with no isolated vertices and reduced subgraph
`(G[S], σ)` (`S : Set V`), `signedRank G σ = 4` if and only if `(G[S], σ)` is switching
equivalent to one of the 37 signed graphs in Figures 3 and 4. -/
theorem lemma_2_6 {V : Type*} [Fintype V] (G : SimpleGraph V) (σ : Sym2 V → ℤˣ)
    (hNB : ¬ G.IsBipartite) (hNoIso : HasNoIsolatedVertices G) {S : Set V}
    (hRed : IsReducedSubgraph G σ S) :
    signedRank G σ = 4 ↔ IsSwitchingEquivFigure3Or4 (G.induce S) (induceSign σ S) := by
  classical
  let _ : Fintype S := Fintype.ofFinite S; rw [isReducedSubgraph_def] at hRed
  obtain ⟨hRk, hNBS, hIsoS⟩ := reducesTo_invariants hRed.1
  rw [isSwitchingEquivFigure3Or4_def]
  refine ⟨fun hrk ↦ (isSwitchingEquivFigure3Or4_def _ _).mp
    (lemma_2_6_forward_aux (G.induce S) (induceSign σ S) (hNBS hNB) (hIsoS hNoIso) hRed.2
      ((hRk _).trans hrk)),
    fun ⟨i, hsw⟩ ↦ (hRk _).symm.trans (hsw.signedRank_eq.trans (figure3And4_signedRank i))⟩

/-- Isolated-vertex counterexample to the literal statement of Lemma 2.6 without
`HasNoIsolatedVertices G`: taking a triangle with one pendant edge on `{0, 1, 2, 3}` plus an
isolated vertex `4` yields a reduced non-bipartite signed graph of rank `4` that is not
switching equivalent to any graph in Figures 3–4 (see `README.md` `## Formalization Notes`). -/
theorem lemma_2_6_isolated_counterexample :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (σ : Sym2 V → ℤˣ),
      ¬ G.IsBipartite ∧ signedRank G σ = 4 ∧ IsReducedSubgraph G σ Set.univ ∧
        ¬ IsSwitchingEquivFigure3Or4 G σ := by
  let edges : List (ℕ × ℕ × Bool) := [(0, 1, true), (0, 2, true), (0, 3, false), (1, 2, true)]
  let G := specGraph 5 edges; let σ := specSign 5 edges
  refine ⟨Fin 5, inferInstance, G, σ, ?_, ?_, ?_, ?_⟩
  · have hadj := fun a b ↦ (specGraph_adj_iff_edgeEntry_ne_zero 5 edges a b).mpr
    exact not_isBipartite_of_triangle (hadj 0 1 (by decide)) (hadj 1 2 (by decide))
      (hadj 2 0 (by decide))
  · exact edgeEntry_signedRank_four 5 edges (by omega) (by decide) (by decide)
  · rw [isReducedSubgraph_def]; refine ⟨ReducesTo.refl, ?_⟩
    rw [isMultipleFree_def]; intro x y hxy; obtain ⟨k, hk⟩ := isMultiple_row_eq hxy
    have hne : x ≠ y := ((isMultiple_def _ _ x y).mp hxy).1
    have hrow : ∀ z : Fin 5, edgeEntry edges x.1.1 z.1 = (k : ℤ) * edgeEntry edges y.1.1 z.1 :=
      fun z ↦ Int.cast_injective (α := ℝ) (by
        simpa [Int.cast_mul, edgeEntry_eq_specAdj] using hk ⟨z, trivial⟩)
    have hcheck : (List.finRange 5).all (fun u ↦ (List.finRange 5).all fun v ↦
        u == v || (((List.finRange 5).any fun z ↦ decide (edgeEntry edges u.1 z.1 ≠
          edgeEntry edges v.1 z.1)) && ((List.finRange 5).any fun z ↦
            decide (edgeEntry edges u.1 z.1 ≠ -edgeEntry edges v.1 z.1)))) = true := by decide
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, beq_iff_eq,
      Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hcheck
    rcases hcheck x.1 y.1 with hxy' | ⟨⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩⟩
    · exact hne (Subtype.ext hxy')
    · rcases Int.units_eq_one_or k with rfl | rfl <;> [exact hz₁.2 (by simpa using hrow z₁);
        exact hz₂.2 (by simpa using hrow z₂)]
  · rw [isSwitchingEquivFigure3Or4_def]; rintro ⟨i, hsw⟩
    rw [isSwitchingEquiv_def] at hsw; rcases hsw with ⟨e, _, _⟩
    obtain ⟨w, hw⟩ := (hasNoIsolatedVertices_def _).mp (figure3And4_hasNoIsolatedVertices i) (e 4)
    have hadj4 : G.Adj 4 (e.symm w) := (e.map_adj_iff).mp (by simpa using hw)
    have h40 : edgeEntry edges 4 (e.symm w).1 ≠ 0 :=
      (specGraph_adj_iff_edgeEntry_ne_zero 5 edges 4 (e.symm w)).mp hadj4
    have h0 : ∀ z : Fin 5, edgeEntry edges 4 z.1 = 0 := by decide
    exact h40 (h0 (e.symm w))

end Papers.arxiv_2109_02830
