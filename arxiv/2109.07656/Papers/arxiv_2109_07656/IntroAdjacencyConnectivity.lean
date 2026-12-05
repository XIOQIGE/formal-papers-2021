module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng-Li Zhang, Lihua Feng, Weijun Liu,
   Xiao-Dong Zhang, "The Q-index and connectivity of graphs", arXiv:2109.07656 (v1),
   https://arxiv.org/abs/2109.07656. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_07656.ConnectivityCut
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius

import Papers.arxiv_2109_07656.CliqueJoinSpectral
import Papers.arxiv_2109_07656.EdgeConnectivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adjacency Spectral-Radius Criterion for Vertex Connectivity in `arXiv:2109.07656`

This module formalizes the Feng–Zhang–Liu adjacency spectral-radius sufficient condition for
$k$-vertex-connectedness up to isomorphism with $A(n, k, \delta)$ (`th14`, ``,
`main.tex:213-220`) cited in Section 1 of Zhang, Feng, Liu, and Zhang ("The $Q$-index and
connectivity of graphs", `arXiv:2109.07656v1`), proved via strict Collatz–Wielandt upper bounds on
single-edge deletions of $A(n, k, \delta)$ across $Z$, between $Y$ and $Z$, and inside $Y$.

All results hold under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2109_07656

open SimpleGraph
open scoped Matrix

/-! ### Single-edge deletions of `A(n, k, δ)` and proof of `th14` -/

section VertexConnectivityBound

private theorem extGraphA_adjMatrix_mulVec_apply {n k δ : ℕ} (w : ExtVert n k δ → ℝ) :
    let SY : ℝ := ∑ u ∈ vertY n k δ, w u
    let SX : ℝ := ∑ u ∈ vertX n k δ, w u
    let SZ : ℝ := ∑ u ∈ vertZ n k δ, w u
    (∀ v ∈ vertY n k δ, ((extGraphA n k δ).adjMatrix ℝ *ᵥ w) v = SY + SX + SZ - w v) ∧
      (∀ v ∈ vertX n k δ, ((extGraphA n k δ).adjMatrix ℝ *ᵥ w) v = SY + SX - w v) ∧
      (∀ v ∈ vertZ n k δ, ((extGraphA n k δ).adjMatrix ℝ *ᵥ w) v = SY + SZ - w v) := by
  intro SY SX SZ
  have hrow_nb : ∀ v : ExtVert n k δ,
      ((extGraphA n k δ).adjMatrix ℝ *ᵥ w) v = ∑ u ∈ (extGraphA n k δ).neighborFinset v, w u :=
    fun v ↦ by
    simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext u
    simp
  have huniv : ∑ u : ExtVert n k δ, w u = SY + SX + SZ := by
    rw [← vertY_union_vertX_union_vertZ n k δ,
      Finset.sum_union (Finset.disjoint_union_left.mpr
        ⟨disjoint_vertY_vertZ n k δ, disjoint_vertX_vertZ n k δ⟩),
      Finset.sum_union (disjoint_vertY_vertX n k δ)]
  refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · rw [hrow_nb v, neighborFinset_extGraphA_vertY hv]
    have hadd := Finset.add_sum_erase Finset.univ w (Finset.mem_univ v)
    rw [huniv] at hadd
    linarith
  · rw [hrow_nb v, neighborFinset_extGraphA_vertX hv,
      Finset.sum_union (Disjoint.mono_left (Finset.erase_subset v _)
        (disjoint_vertY_vertX n k δ).symm)]
    have hadd := Finset.add_sum_erase (vertX n k δ) w hv
    dsimp only [SX] at hadd ⊢
    linarith
  · rw [hrow_nb v, neighborFinset_extGraphA_vertZ hv,
      Finset.sum_union (Disjoint.mono_left (Finset.erase_subset v _)
        (disjoint_vertY_vertZ n k δ).symm)]
    have hadd := Finset.add_sum_erase (vertZ n k δ) w hv
    dsimp only [SZ] at hadd ⊢
    linarith

private theorem deleteSingleEdge_extGraphA_mulVec_apply {n k δ : ℕ}
    {p₀ q₀ : ExtVert n k δ} {H : SimpleGraph (ExtVert n k δ)} [DecidableRel H.Adj]
    (hH : H = (extGraphA n k δ).deleteEdges ({s(p₀, q₀)} : Set (Sym2 (ExtVert n k δ))))
    (hadj : (extGraphA n k δ).Adj p₀ q₀) (w : ExtVert n k δ → ℝ) (v : ExtVert n k δ) :
    (H.adjMatrix ℝ *ᵥ w) v =
      ((extGraphA n k δ).adjMatrix ℝ *ᵥ w) v -
        if v = p₀ then w q₀ else if v = q₀ then w p₀ else 0 := by
  have hpq : p₀ ≠ q₀ := (extGraphA n k δ).ne_of_adj hadj
  have hterm : ∀ u : ExtVert n k δ,
      (if H.Adj v u then (1 : ℝ) else 0) * w u =
        (if (extGraphA n k δ).Adj v u then (1 : ℝ) else 0) * w u -
          if (v = p₀ ∧ u = q₀) ∨ (v = q₀ ∧ u = p₀) then w u else 0 := fun u ↦ by
    have hadj_iff : H.Adj v u ↔
        ((extGraphA n k δ).deleteEdges
          ({s(p₀, q₀)} : Set (Sym2 (ExtVert n k δ)))).Adj v u := by
      rw [hH]
    simp only [hadj_iff, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    by_cases heq : (v = p₀ ∧ u = q₀) ∨ (v = q₀ ∧ u = p₀)
    · rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [hadj]
      · simp [hadj.symm]
    · simp [heq]
  simp only [Matrix.mulVec, dotProduct, adjMatrix_apply]
  simp_rw [hterm, Finset.sum_sub_distrib]
  congr 1
  rcases eq_or_ne v p₀ with rfl | hvp
  · exact (Fintype.sum_eq_single q₀ fun u huq ↦ by simp [huq, hpq]).trans (by simp)
  · rcases eq_or_ne v q₀ with rfl | hvq
    · exact (Fintype.sum_eq_single p₀ fun u hup ↦ by simp [hup, hvp]).trans (by simp [hvp])
    · exact (Finset.sum_eq_zero fun u _ ↦ by simp [hvp, hvq]).trans (by simp [hvp, hvq])

private theorem deleteSingleEdge_extGraphA_mulVec_of_ne {n k δ : ℕ}
    {p₀ q₀ : ExtVert n k δ} {H : SimpleGraph (ExtVert n k δ)} [DecidableRel H.Adj]
    (hH : H = (extGraphA n k δ).deleteEdges ({s(p₀, q₀)} : Set (Sym2 (ExtVert n k δ))))
    (hadj : (extGraphA n k δ).Adj p₀ q₀) (w : ExtVert n k δ → ℝ) {v : ExtVert n k δ}
    (hvp : v ≠ p₀) (hvq : v ≠ q₀) :
    (H.adjMatrix ℝ *ᵥ w) v = ((extGraphA n k δ).adjMatrix ℝ *ᵥ w) v := by
  rw [deleteSingleEdge_extGraphA_mulVec_apply hH hadj w v]
  simp [hvp, hvq]

private theorem deleteSingleEdge_extGraphA_mulVec_left {n k δ : ℕ}
    {p₀ q₀ : ExtVert n k δ} {H : SimpleGraph (ExtVert n k δ)} [DecidableRel H.Adj]
    (hH : H = (extGraphA n k δ).deleteEdges ({s(p₀, q₀)} : Set (Sym2 (ExtVert n k δ))))
    (hadj : (extGraphA n k δ).Adj p₀ q₀) (w : ExtVert n k δ → ℝ) :
    (H.adjMatrix ℝ *ᵥ w) p₀ = ((extGraphA n k δ).adjMatrix ℝ *ᵥ w) p₀ - w q₀ := by
  rw [deleteSingleEdge_extGraphA_mulVec_apply hH hadj w p₀]
  simp

private theorem deleteSingleEdge_extGraphA_mulVec_right {n k δ : ℕ}
    {p₀ q₀ : ExtVert n k δ} {H : SimpleGraph (ExtVert n k δ)} [DecidableRel H.Adj]
    (hH : H = (extGraphA n k δ).deleteEdges ({s(p₀, q₀)} : Set (Sym2 (ExtVert n k δ))))
    (hadj : (extGraphA n k δ).Adj p₀ q₀) (w : ExtVert n k δ → ℝ) :
    (H.adjMatrix ℝ *ᵥ w) q₀ = ((extGraphA n k δ).adjMatrix ℝ *ᵥ w) q₀ - w p₀ := by
  have hpq : q₀ ≠ p₀ := ((extGraphA n k δ).ne_of_adj hadj).symm
  rw [deleteSingleEdge_extGraphA_mulVec_apply hH hadj w q₀]
  simp [hpq]

private theorem adjSpectralRadius_deleteEdge_zz_lt {n k δ : ℕ}
    (hk : 3 ≤ k) (hkδ : k ≤ δ) (hn : (δ - k + 2) * (k ^ 2 - 2 * k + 4) + 3 ≤ n)
    {p₀ q₀ : ExtVert n k δ} (hp₀ : p₀ ∈ vertZ n k δ) (hq₀ : q₀ ∈ vertZ n k δ)
    (hadj : (extGraphA n k δ).Adj p₀ q₀) :
    let H := (extGraphA n k δ).deleteEdges ({s(p₀, q₀)} : Set (Sym2 (ExtVert n k δ)))
    let _ : DecidableRel H.Adj := Classical.decRel _
    H.adjSpectralRadius < (n : ℝ) - (δ : ℝ) + (k : ℝ) - 3 := by
  intro H _
  have hpq : p₀ ≠ q₀ := (extGraphA n k δ).ne_of_adj hadj
  have hn2 : 2 * δ + 11 ≤ n := nat_bound_of_th14_order hk hkδ hn
  obtain ⟨hc_ge, hk_r, ht_ge, _⟩ := real_params_th14 hk hkδ hn
  set c : ℝ := (δ : ℝ) - (k : ℝ) + 2
  set t : ℝ := (n : ℝ) - (δ : ℝ) + (k : ℝ) - 3
  have hd_pos := d_ZZ_pos_of_bounds hc_ge hk_r ht_ge
  have hne : Nonempty (ExtVert n k δ) := ⟨p₀⟩
  let w0 : ℝ := (t - c) * (t ^ 2 + 4 * t + 2) + 3 * t + 2 + c * (k : ℝ) * (t + 2)
  let w1 : ℝ := (t + 1) * (((k : ℝ) - 1) * t + 2 * (k : ℝ))
  let w2 : ℝ := (t + 1) * (t + 2) * (t - c + 1)
  let w3 : ℝ := (t + 1) ^ 2 * (t - c + 1)
  let pairZ : Finset (ExtVert n k δ) := {p₀, q₀}
  have hpair_sub : pairZ ⊆ vertZ n k δ := by
    intro u hu; simp only [pairZ, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption
  let w : ExtVert n k δ → ℝ
    | .inl _ => w0
    | .inr (.inl _) => w1
    | .inr (.inr z) => if (.inr (.inr z) : ExtVert n k δ) ∈ pairZ then w3 else w2
  have htc : 0 < t - c := by linarith
  have ht0 : 0 < t := by linarith
  have hw0 : 0 < w0 := by
    have hp1 : 0 < (t - c) * (t ^ 2 + 4 * t + 2) := mul_pos htc (by positivity)
    have hp2 : 0 < c * (k : ℝ) * (t + 2) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    dsimp [w0]; linarith
  have hw1 : 0 < w1 := mul_pos (by linarith) (by nlinarith)
  have hw2 : 0 < w2 := mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hw3 : 0 < w3 := mul_pos (by positivity) (by linarith)
  have hcast_k1 : (((k - 1 : ℕ) : ℝ)) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hcast_c : (((δ - k + 2 : ℕ) : ℝ)) = c := by
    have : δ - k + 2 = (δ - k) + 2 := rfl
    rw [this, Nat.cast_add, Nat.cast_sub hkδ]; push_cast; rfl
  have hcast_z2 : (((n - δ - 3 : ℕ) : ℝ)) = t - (k : ℝ) := by
    have : n - δ - 3 = n - (δ + 3) := rfl
    rw [this, Nat.cast_sub (by omega : δ + 3 ≤ n)]; push_cast; dsimp [t]; ring
  have hSY : ∑ u ∈ vertY n k δ, w u = ((k : ℝ) - 1) * w0 := by
    have hcongr : ∀ u ∈ vertY n k δ, w u = w0 := fun u hu ↦ by
      obtain ⟨y, rfl⟩ := mem_vertY_iff.mp hu; rfl
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_vertY, nsmul_eq_mul, hcast_k1]
  have hSX : ∑ u ∈ vertX n k δ, w u = c * w1 := by
    have hcongr : ∀ u ∈ vertX n k δ, w u = w1 := fun u hu ↦ by
      obtain ⟨x, rfl⟩ := mem_vertX_iff.mp hu; rfl
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_vertX, nsmul_eq_mul, hcast_c]
  have hSZ : ∑ u ∈ vertZ n k δ, w u = (t - (k : ℝ)) * w2 + 2 * w3 := by
    rw [← Finset.sdiff_union_of_subset hpair_sub, Finset.sum_union Finset.sdiff_disjoint]
    have hcongr₁ : ∀ u ∈ vertZ n k δ \ pairZ, w u = w2 := fun u hu ↦ by
      obtain ⟨huZ, hnP⟩ := Finset.mem_sdiff.mp hu
      obtain ⟨z, rfl⟩ := mem_vertZ_iff.mp huZ
      simp [w, hnP]
    have hcongr₂ : ∀ u ∈ pairZ, w u = w3 := fun u hu ↦ by
      obtain ⟨z, rfl⟩ := mem_vertZ_iff.mp (hpair_sub hu)
      simp [w, hu]
    have hcard_sdiff : (vertZ n k δ \ pairZ).card = n - δ - 3 := by
      have hs := Finset.card_sdiff_add_card_eq_card hpair_sub
      rw [card_vertZ, Finset.card_pair hpq] at hs; omega
    rw [Finset.sum_congr rfl hcongr₁, Finset.sum_congr rfl hcongr₂, Finset.sum_const,
      Finset.sum_const, hcard_sdiff, Finset.card_pair hpq, nsmul_eq_mul, nsmul_eq_mul, hcast_z2]
    ring
  have hwp : w p₀ = w3 := by
    obtain ⟨z, rfl⟩ := mem_vertZ_iff.mp hp₀
    simp [w, pairZ]
  have hwq : w q₀ = w3 := by
    obtain ⟨z, rfl⟩ := mem_vertZ_iff.mp hq₀
    simp [w, pairZ]
  obtain ⟨hmulY, hmulX, hmulZ⟩ := extGraphA_adjMatrix_mulVec_apply w
  refine adjSpectralRadius_lt_of_mulVec_lt H
    (w := w) (t := t)
    (fun u ↦ by
      rcases u with _ | _ | z
      · exact hw0
      · exact hw1
      · dsimp [w]; split_ifs <;> assumption)
    fun v ↦ ?_
  rcases v with x | x | x
  · have hvY : (Sum.inl x : ExtVert n k δ) ∈ vertY n k δ := mem_vertY_iff.mpr ⟨x, rfl⟩
    have hvp : (Sum.inl x : ExtVert n k δ) ≠ p₀ := fun h ↦
      Finset.disjoint_left.mp (disjoint_vertY_vertZ n k δ) hvY (h ▸ hp₀)
    have hvq : (Sum.inl x : ExtVert n k δ) ≠ q₀ := fun h ↦
      Finset.disjoint_left.mp (disjoint_vertY_vertZ n k δ) hvY (h ▸ hq₀)
    rw [deleteSingleEdge_extGraphA_mulVec_of_ne rfl hadj w hvp hvq, hmulY _ hvY, hSY, hSX, hSZ]
    dsimp only [w]
    have hid : t * w0 - (((k : ℝ) - 1) * w0 + c * w1 + ((t - (k : ℝ)) * w2 + 2 * w3) - w0) =
        t * (2 * t - c * ((k : ℝ) ^ 2 - 2 * (k : ℝ) + 3) + 4) -
          2 * c * ((k : ℝ) ^ 2 - (k : ℝ) + 1) + 2 := by dsimp [w0, w1, w2, w3]; ring
    exact sub_pos.mp (hid ▸ hd_pos)
  · have hvX : (Sum.inr (Sum.inl x) : ExtVert n k δ) ∈ vertX n k δ := mem_vertX_iff.mpr ⟨x, rfl⟩
    have hvp : (Sum.inr (Sum.inl x) : ExtVert n k δ) ≠ p₀ := fun h ↦
      Finset.disjoint_left.mp (disjoint_vertX_vertZ n k δ) hvX (h ▸ hp₀)
    have hvq : (Sum.inr (Sum.inl x) : ExtVert n k δ) ≠ q₀ := fun h ↦
      Finset.disjoint_left.mp (disjoint_vertX_vertZ n k δ) hvX (h ▸ hq₀)
    rw [deleteSingleEdge_extGraphA_mulVec_of_ne rfl hadj w hvp hvq, hmulX _ hvX, hSY, hSX]
    dsimp only [w]
    have hid : t * w1 - (((k : ℝ) - 1) * w0 + c * w1 - w1) =
        t * (2 * t - c * ((k : ℝ) ^ 2 - 2 * (k : ℝ) + 3) + 4) -
          2 * c * ((k : ℝ) ^ 2 - (k : ℝ) + 1) + 2 := by dsimp [w0, w1]; ring
    exact sub_pos.mp (hid ▸ hd_pos)
  · have hvZ : (Sum.inr (Sum.inr x) : ExtVert n k δ) ∈ vertZ n k δ := mem_vertZ_iff.mpr ⟨x, rfl⟩
    by_cases hvP : (Sum.inr (Sum.inr x) : ExtVert n k δ) ∈ pairZ
    · have hwv : w (.inr (.inr x)) = w3 := by simp [w, hvP]
      have hrow_pair : (H.adjMatrix ℝ *ᵥ w) (.inr (.inr x)) =
          ((k : ℝ) - 1) * w0 + ((t - (k : ℝ)) * w2 + 2 * w3) - w3 - w3 := by
        simp only [pairZ, Finset.mem_insert, Finset.mem_singleton] at hvP
        rcases hvP with hEq | hEq
        · rw [hEq, deleteSingleEdge_extGraphA_mulVec_left rfl hadj w, hmulZ _ hp₀, hSY, hSZ, hwp,
            hwq]
        · rw [hEq, deleteSingleEdge_extGraphA_mulVec_right rfl hadj w, hmulZ _ hq₀, hSY, hSZ, hwp,
            hwq]
      rw [hrow_pair, hwv]
      have hid : t * w3 - (((k : ℝ) - 1) * w0 + ((t - (k : ℝ)) * w2 + 2 * w3) - w3 - w3) =
          t * (2 * t - c * ((k : ℝ) ^ 2 - 2 * (k : ℝ) + 3) + 4) -
            2 * c * ((k : ℝ) ^ 2 - (k : ℝ) + 1) + 2 := by dsimp [w0, w2, w3]; ring
      exact sub_pos.mp (hid ▸ hd_pos)
    · have hwv : w (.inr (.inr x)) = w2 := by simp [w, hvP]
      have hvp : (Sum.inr (Sum.inr x) : ExtVert n k δ) ≠ p₀ := fun h ↦ hvP (by simp [pairZ, h])
      have hvq : (Sum.inr (Sum.inr x) : ExtVert n k δ) ≠ q₀ := fun h ↦ hvP (by simp [pairZ, h])
      rw [deleteSingleEdge_extGraphA_mulVec_of_ne rfl hadj w hvp hvq, hmulZ _ hvZ, hSY, hSZ, hwv]
      have hid : t * w2 - (((k : ℝ) - 1) * w0 + ((t - (k : ℝ)) * w2 + 2 * w3) - w2) =
          t * (2 * t - c * ((k : ℝ) ^ 2 - 2 * (k : ℝ) + 3) + 4) -
            2 * c * ((k : ℝ) ^ 2 - (k : ℝ) + 1) + 2 := by dsimp [w0, w2, w3]; ring
      exact sub_pos.mp (hid ▸ hd_pos)

private theorem adjSpectralRadius_deleteEdge_yz_lt {n k δ : ℕ}
    (hk : 3 ≤ k) (hkδ : k ≤ δ) (hn : (δ - k + 2) * (k ^ 2 - 2 * k + 4) + 3 ≤ n)
    {p₀ q₀ : ExtVert n k δ} (hp₀ : p₀ ∈ vertY n k δ) (hq₀ : q₀ ∈ vertZ n k δ)
    (hadj : (extGraphA n k δ).Adj p₀ q₀) :
    let H := (extGraphA n k δ).deleteEdges ({s(p₀, q₀)} : Set (Sym2 (ExtVert n k δ)))
    let _ : DecidableRel H.Adj := Classical.decRel _
    H.adjSpectralRadius < (n : ℝ) - (δ : ℝ) + (k : ℝ) - 3 := by
  intro H _
  have hn2 : 2 * δ + 11 ≤ n := nat_bound_of_th14_order hk hkδ hn
  obtain ⟨hc_ge, hk_r, ht_ge, _⟩ := real_params_th14 hk hkδ hn
  set c : ℝ := (δ : ℝ) - (k : ℝ) + 2
  set t : ℝ := (n : ℝ) - (δ : ℝ) + (k : ℝ) - 3
  have hd_pos := d_YZ_pos_of_bounds hc_ge ht_ge
  have hne : Nonempty (ExtVert n k δ) := ⟨p₀⟩
  let w0 : ℝ :=
    (t - c) * (t ^ 3 + 4 * t ^ 2 + 4 * t + 1) + t ^ 2 + t + c * (k : ℝ) * t * (t + 2)
  let w1 : ℝ := (t + 1) ^ 2 * (t * (t - c + 1) + c * ((k : ℝ) - 1))
  let w2 : ℝ := t * (t + 1) * (((k : ℝ) - 1) * t + 2 * (k : ℝ) - 1)
  let w3 : ℝ := (t + 1) ^ 2 * (t * (t - c + 2) - c)
  let w4 : ℝ := (t + 1) * (t * (t + 1) * (t - c) + t * (t + 1) - c * (k : ℝ))
  let w : ExtVert n k δ → ℝ
    | .inl y => if (.inl y : ExtVert n k δ) = p₀ then w1 else w0
    | .inr (.inl _) => w2
    | .inr (.inr z) => if (.inr (.inr z) : ExtVert n k δ) = q₀ then w4 else w3
  have htc : 0 < t - c := by linarith
  have ht0 : 0 < t := by linarith
  have ht_ck : c * (k : ℝ) ≤ t := by
    have hk_le : (k : ℝ) ≤ (k : ℝ) ^ 2 - 2 * (k : ℝ) + 3 := by
      nlinarith [sq_nonneg ((k : ℝ) - 2)]
    nlinarith [mul_le_mul_of_nonneg_left hk_le (by linarith : 0 ≤ c)]
  have hw0 : 0 < w0 := by
    have hp1 : 0 < (t - c) * (t ^ 3 + 4 * t ^ 2 + 4 * t + 1) := mul_pos htc (by positivity)
    have hp2 : 0 < t ^ 2 := by positivity
    have hp3 : 0 < c * (k : ℝ) * t * (t + 2) :=
      mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) ht0) (by linarith)
    dsimp [w0]; linarith
  have hw1 : 0 < w1 := mul_pos (by positivity)
    (add_pos (mul_pos ht0 (by linarith)) (mul_pos (by linarith) (by linarith)))
  have hw2 : 0 < w2 := mul_pos (mul_pos ht0 (by linarith)) (by nlinarith)
  have hw3 : 0 < w3 := mul_pos (by positivity) (by nlinarith)
  have hw4 : 0 < w4 := by
    have hp1 : 0 < t * (t + 1) * (t - c) := mul_pos (mul_pos ht0 (by linarith)) htc
    have hsub : c * (k : ℝ) < t * (t + 1) := by nlinarith
    dsimp [w4]
    exact mul_pos (by linarith) (by linarith)
  have hwp : w p₀ = w1 := by obtain ⟨y, rfl⟩ := mem_vertY_iff.mp hp₀; simp [w]
  have hwq : w q₀ = w4 := by obtain ⟨z, rfl⟩ := mem_vertZ_iff.mp hq₀; simp [w]
  have hcast_k2 : (((k - 2 : ℕ) : ℝ)) = (k : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_two]
  have hcast_c : (((δ - k + 2 : ℕ) : ℝ)) = c := by
    have : δ - k + 2 = (δ - k) + 2 := rfl
    rw [this, Nat.cast_add, Nat.cast_sub hkδ]; push_cast; rfl
  have hcast_z1 : (((n - δ - 2 : ℕ) : ℝ)) = t - (k : ℝ) + 1 := by
    have : n - δ - 2 = n - (δ + 2) := rfl
    rw [this, Nat.cast_sub (by omega : δ + 2 ≤ n)]; push_cast; dsimp [t]; ring
  have hSY : ∑ u ∈ vertY n k δ, w u = ((k : ℝ) - 2) * w0 + w1 := by
    rw [← Finset.add_sum_erase _ _ hp₀, hwp]
    have hcongr : ∀ u ∈ (vertY n k δ).erase p₀, w u = w0 := fun u hu ↦ by
      obtain ⟨hne_u, huY⟩ := Finset.mem_erase.mp hu
      obtain ⟨y, rfl⟩ := mem_vertY_iff.mp huY
      simp [w, hne_u]
    have hcard_er : ((vertY n k δ).erase p₀).card = k - 2 := by
      rw [Finset.card_erase_of_mem hp₀, card_vertY]; omega
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcard_er, nsmul_eq_mul, hcast_k2, add_comm]
  have hSX : ∑ u ∈ vertX n k δ, w u = c * w2 := by
    have hcongr : ∀ u ∈ vertX n k δ, w u = w2 := fun u hu ↦ by
      obtain ⟨x, rfl⟩ := mem_vertX_iff.mp hu; rfl
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_vertX, nsmul_eq_mul, hcast_c]
  have hSZ : ∑ u ∈ vertZ n k δ, w u = (t - (k : ℝ) + 1) * w3 + w4 := by
    rw [← Finset.add_sum_erase _ _ hq₀, hwq]
    have hcongr : ∀ u ∈ (vertZ n k δ).erase q₀, w u = w3 := fun u hu ↦ by
      obtain ⟨hne_q, huZ⟩ := Finset.mem_erase.mp hu
      obtain ⟨z, rfl⟩ := mem_vertZ_iff.mp huZ
      simp [w, hne_q]
    have hcard_er : ((vertZ n k δ).erase q₀).card = n - δ - 2 := by
      rw [Finset.card_erase_of_mem hq₀, card_vertZ]; omega
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcard_er, nsmul_eq_mul, hcast_z1, add_comm]
  obtain ⟨hmulY, hmulX, hmulZ⟩ := extGraphA_adjMatrix_mulVec_apply w
  refine adjSpectralRadius_lt_of_mulVec_lt H
    (w := w) (t := t)
    (fun u ↦ by
      rcases u with y | _ | z
      · dsimp [w]; split_ifs <;> assumption
      · exact hw2
      · dsimp [w]; split_ifs <;> assumption)
    fun v ↦ ?_
  rcases v with x | x | x
  · have hvY : (Sum.inl x : ExtVert n k δ) ∈ vertY n k δ := mem_vertY_iff.mpr ⟨x, rfl⟩
    have hvq : (Sum.inl x : ExtVert n k δ) ≠ q₀ := fun h ↦
      Finset.disjoint_left.mp (disjoint_vertY_vertZ n k δ) hvY (h ▸ hq₀)
    by_cases hvp : (Sum.inl x : ExtVert n k δ) = p₀
    · rw [hvp, deleteSingleEdge_extGraphA_mulVec_left rfl hadj w, hmulY _ hp₀, hSY, hSX, hSZ, hwp,
        hwq]
      have hid : t * w1 -
          ((((k : ℝ) - 2) * w0 + w1) + c * w2 + ((t - (k : ℝ) + 1) * w3 + w4) - w1 - w4) =
          t ^ 2 * (2 * t - c * ((k : ℝ) ^ 2 - 2 * (k : ℝ) + 3) + 4) -
            2 * t * (c * ((k : ℝ) ^ 2 - 2 * (k : ℝ) + 3)) + 2 * t * (c + 1) - c := by
        dsimp [w0, w1, w2, w3]; ring
      exact sub_pos.mp (hid ▸ hd_pos)
    · have hwv : w (.inl x) = w0 := by simp [w, hvp]
      rw [deleteSingleEdge_extGraphA_mulVec_of_ne rfl hadj w hvp hvq, hmulY _ hvY, hSY, hSX, hSZ,
        hwv]
      have hid : t * w0 -
          ((((k : ℝ) - 2) * w0 + w1) + c * w2 + ((t - (k : ℝ) + 1) * w3 + w4) - w0) =
          t ^ 2 * (2 * t - c * ((k : ℝ) ^ 2 - 2 * (k : ℝ) + 3) + 4) -
            2 * t * (c * ((k : ℝ) ^ 2 - 2 * (k : ℝ) + 3)) + 2 * t * (c + 1) - c := by
        dsimp [w0, w1, w2, w3, w4]; ring
      exact sub_pos.mp (hid ▸ hd_pos)
  · have hvX : (Sum.inr (Sum.inl x) : ExtVert n k δ) ∈ vertX n k δ := mem_vertX_iff.mpr ⟨x, rfl⟩
    have hvp : (Sum.inr (Sum.inl x) : ExtVert n k δ) ≠ p₀ := fun h ↦
      Finset.disjoint_left.mp (disjoint_vertY_vertX n k δ) hp₀ (h ▸ hvX)
    have hvq : (Sum.inr (Sum.inl x) : ExtVert n k δ) ≠ q₀ := fun h ↦
      Finset.disjoint_left.mp (disjoint_vertX_vertZ n k δ) hvX (h ▸ hq₀)
    rw [deleteSingleEdge_extGraphA_mulVec_of_ne rfl hadj w hvp hvq, hmulX _ hvX, hSY, hSX]
    dsimp only [w]
    have hid : t * w2 - ((((k : ℝ) - 2) * w0 + w1) + c * w2 - w2) =
        t ^ 2 * (2 * t - c * ((k : ℝ) ^ 2 - 2 * (k : ℝ) + 3) + 4) -
          2 * t * (c * ((k : ℝ) ^ 2 - 2 * (k : ℝ) + 3)) + 2 * t * (c + 1) - c := by
      dsimp [w0, w1, w2]; ring
    exact sub_pos.mp (hid ▸ hd_pos)
  · have hvZ : (Sum.inr (Sum.inr x) : ExtVert n k δ) ∈ vertZ n k δ := mem_vertZ_iff.mpr ⟨x, rfl⟩
    have hvp : (Sum.inr (Sum.inr x) : ExtVert n k δ) ≠ p₀ := fun h ↦
      Finset.disjoint_left.mp (disjoint_vertY_vertZ n k δ) hp₀ (h ▸ hvZ)
    by_cases hvq : (Sum.inr (Sum.inr x) : ExtVert n k δ) = q₀
    · rw [hvq, deleteSingleEdge_extGraphA_mulVec_right rfl hadj w, hmulZ _ hq₀, hSY, hSZ, hwp,
        hwq]
      have hid : t * w4 -
          ((((k : ℝ) - 2) * w0 + w1) + ((t - (k : ℝ) + 1) * w3 + w4) - w4 - w1) =
          t ^ 2 * (2 * t - c * ((k : ℝ) ^ 2 - 2 * (k : ℝ) + 3) + 4) -
            2 * t * (c * ((k : ℝ) ^ 2 - 2 * (k : ℝ) + 3)) + 2 * t * (c + 1) - c := by
        dsimp [w0, w1, w3, w4]; ring
      exact sub_pos.mp (hid ▸ hd_pos)
    · have hwv : w (.inr (.inr x)) = w3 := by simp [w, hvq]
      rw [deleteSingleEdge_extGraphA_mulVec_of_ne rfl hadj w hvp hvq, hmulZ _ hvZ, hSY, hSZ, hwv]
      have hid : t * w3 - ((((k : ℝ) - 2) * w0 + w1) + ((t - (k : ℝ) + 1) * w3 + w4) - w3) =
          t ^ 2 * (2 * t - c * ((k : ℝ) ^ 2 - 2 * (k : ℝ) + 3) + 4) -
            2 * t * (c * ((k : ℝ) ^ 2 - 2 * (k : ℝ) + 3)) + 2 * t * (c + 1) - c := by
        dsimp [w0, w1, w3, w4]; ring
      exact sub_pos.mp (hid ▸ hd_pos)

private theorem adjSpectralRadius_deleteEdge_yy_lt {n k δ : ℕ}
    (hk : 3 ≤ k) (hkδ : k ≤ δ) (hn : (δ - k + 2) * (k ^ 2 - 2 * k + 4) + 3 ≤ n)
    {p₀ q₀ : ExtVert n k δ} (hp₀ : p₀ ∈ vertY n k δ) (hq₀ : q₀ ∈ vertY n k δ)
    (hadj : (extGraphA n k δ).Adj p₀ q₀) :
    let H := (extGraphA n k δ).deleteEdges ({s(p₀, q₀)} : Set (Sym2 (ExtVert n k δ)))
    let _ : DecidableRel H.Adj := Classical.decRel _
    H.adjSpectralRadius < (n : ℝ) - (δ : ℝ) + (k : ℝ) - 3 := by
  intro H _
  have hpq : p₀ ≠ q₀ := (extGraphA n k δ).ne_of_adj hadj
  have hn2 : 2 * δ + 11 ≤ n := nat_bound_of_th14_order hk hkδ hn
  obtain ⟨hc_ge, hk_r, ht_ge, _⟩ := real_params_th14 hk hkδ hn
  set c : ℝ := (δ : ℝ) - (k : ℝ) + 2
  set t : ℝ := (n : ℝ) - (δ : ℝ) + (k : ℝ) - 3
  have hd_pos := d_YY_pos_of_bounds hc_ge hk_r ht_ge
  have hne : Nonempty (ExtVert n k δ) := ⟨p₀⟩
  let w0 : ℝ := (t + 2) * ((t - c) * (t + 2) + c * (k : ℝ) + 1)
  let w1 : ℝ := (t + 1) * ((t - c) * (t + 2) + c * (k : ℝ) + 1)
  let w2 : ℝ := ((k : ℝ) - 1) * (t + 1) * (t + 2)
  let w3 : ℝ := (t + 1) * (t + 2) * (t - c + 1)
  let pairY : Finset (ExtVert n k δ) := {p₀, q₀}
  have hpair_sub : pairY ⊆ vertY n k δ := by
    intro u hu; simp only [pairY, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption
  let w : ExtVert n k δ → ℝ
    | .inl y => if (.inl y : ExtVert n k δ) ∈ pairY then w1 else w0
    | .inr (.inl _) => w2
    | .inr (.inr _) => w3
  have htc : 0 < t - c := by linarith
  have ht0 : 0 < t := by linarith
  have hcore_pos : 0 < (t - c) * (t + 2) + c * (k : ℝ) + 1 :=
    add_pos (add_pos (mul_pos htc (by linarith)) (mul_pos (by linarith) (by linarith)))
      zero_lt_one
  have hw0 : 0 < w0 := mul_pos (by linarith) hcore_pos
  have hw1 : 0 < w1 := mul_pos (by linarith) hcore_pos
  have hw2 : 0 < w2 := mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hw3 : 0 < w3 := mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hcast_k3 : (((k - 3 : ℕ) : ℝ)) = (k : ℝ) - 3 := by
    rw [Nat.cast_sub hk]; push_cast; rfl
  have hcast_c : (((δ - k + 2 : ℕ) : ℝ)) = c := by
    have : δ - k + 2 = (δ - k) + 2 := rfl
    rw [this, Nat.cast_add, Nat.cast_sub hkδ]; push_cast; rfl
  have hcast_z : (((n - δ - 1 : ℕ) : ℝ)) = t - (k : ℝ) + 2 := by
    have : n - δ - 1 = n - (δ + 1) := rfl
    rw [this, Nat.cast_sub (by omega : δ + 1 ≤ n)]; push_cast; dsimp [t]; ring
  have hSY : ∑ u ∈ vertY n k δ, w u = ((k : ℝ) - 3) * w0 + 2 * w1 := by
    rw [← Finset.sdiff_union_of_subset hpair_sub, Finset.sum_union Finset.sdiff_disjoint]
    have hcongr₁ : ∀ u ∈ vertY n k δ \ pairY, w u = w0 := fun u hu ↦ by
      obtain ⟨huY, hnP⟩ := Finset.mem_sdiff.mp hu
      obtain ⟨y, rfl⟩ := mem_vertY_iff.mp huY
      simp [w, hnP]
    have hcongr₂ : ∀ u ∈ pairY, w u = w1 := fun u hu ↦ by
      obtain ⟨y, rfl⟩ := mem_vertY_iff.mp (hpair_sub hu)
      simp [w, hu]
    have hcard_sdiff : (vertY n k δ \ pairY).card = k - 3 := by
      have hs := Finset.card_sdiff_add_card_eq_card hpair_sub
      rw [card_vertY, Finset.card_pair hpq] at hs; omega
    rw [Finset.sum_congr rfl hcongr₁, Finset.sum_congr rfl hcongr₂, Finset.sum_const,
      Finset.sum_const, hcard_sdiff, Finset.card_pair hpq, nsmul_eq_mul, nsmul_eq_mul, hcast_k3]
    ring
  have hSX : ∑ u ∈ vertX n k δ, w u = c * w2 := by
    have hcongr : ∀ u ∈ vertX n k δ, w u = w2 := fun u hu ↦ by
      obtain ⟨x, rfl⟩ := mem_vertX_iff.mp hu; rfl
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_vertX, nsmul_eq_mul, hcast_c]
  have hSZ : ∑ u ∈ vertZ n k δ, w u = (t - (k : ℝ) + 2) * w3 := by
    have hcongr : ∀ u ∈ vertZ n k δ, w u = w3 := fun u hu ↦ by
      obtain ⟨z, rfl⟩ := mem_vertZ_iff.mp hu; rfl
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_vertZ, nsmul_eq_mul, hcast_z]
  have hwp : w p₀ = w1 := by obtain ⟨y, rfl⟩ := mem_vertY_iff.mp hp₀; simp [w, pairY]
  have hwq : w q₀ = w1 := by obtain ⟨y, rfl⟩ := mem_vertY_iff.mp hq₀; simp [w, pairY]
  obtain ⟨hmulY, hmulX, hmulZ⟩ := extGraphA_adjMatrix_mulVec_apply w
  refine adjSpectralRadius_lt_of_mulVec_lt H
    (w := w) (t := t)
    (fun u ↦ by
      rcases u with y | _ | _
      · dsimp [w]; split_ifs <;> assumption
      · exact hw2
      · exact hw3)
    fun v ↦ ?_
  rcases v with x | x | x
  · have hvY : (Sum.inl x : ExtVert n k δ) ∈ vertY n k δ := mem_vertY_iff.mpr ⟨x, rfl⟩
    by_cases hvP : (Sum.inl x : ExtVert n k δ) ∈ pairY
    · have hwv : w (.inl x) = w1 := by simp [w, hvP]
      have hrow_pair : (H.adjMatrix ℝ *ᵥ w) (.inl x) =
          (((k : ℝ) - 3) * w0 + 2 * w1) + c * w2 + (t - (k : ℝ) + 2) * w3 - w1 - w1 := by
        simp only [pairY, Finset.mem_insert, Finset.mem_singleton] at hvP
        rcases hvP with hEq | hEq
        · rw [hEq, deleteSingleEdge_extGraphA_mulVec_left rfl hadj w, hmulY _ hp₀, hSY, hSX, hSZ,
            hwp, hwq]
        · rw [hEq, deleteSingleEdge_extGraphA_mulVec_right rfl hadj w, hmulY _ hq₀, hSY, hSX, hSZ,
            hwp, hwq]
      rw [hrow_pair, hwv]
      have hid : t * w1 -
          ((((k : ℝ) - 3) * w0 + 2 * w1) + c * w2 + (t - (k : ℝ) + 2) * w3 - w1 - w1) =
          t * (2 * t - c * ((k : ℝ) ^ 2 - 2 * (k : ℝ) + 3) + 4) -
            2 * c * ((k : ℝ) ^ 2 - 3 * (k : ℝ) + 3) + 2 := by dsimp [w0, w1, w2, w3]; ring
      exact sub_pos.mp (hid ▸ hd_pos)
    · have hwv : w (.inl x) = w0 := by simp [w, hvP]
      have hvp : (Sum.inl x : ExtVert n k δ) ≠ p₀ := fun h ↦ hvP (by simp [pairY, h])
      have hvq : (Sum.inl x : ExtVert n k δ) ≠ q₀ := fun h ↦ hvP (by simp [pairY, h])
      rw [deleteSingleEdge_extGraphA_mulVec_of_ne rfl hadj w hvp hvq, hmulY _ hvY, hSY, hSX, hSZ,
        hwv]
      have hid : t * w0 -
          ((((k : ℝ) - 3) * w0 + 2 * w1) + c * w2 + (t - (k : ℝ) + 2) * w3 - w0) =
          t * (2 * t - c * ((k : ℝ) ^ 2 - 2 * (k : ℝ) + 3) + 4) -
            2 * c * ((k : ℝ) ^ 2 - 3 * (k : ℝ) + 3) + 2 := by dsimp [w0, w1, w2, w3]; ring
      exact sub_pos.mp (hid ▸ hd_pos)
  · have hvX : (Sum.inr (Sum.inl x) : ExtVert n k δ) ∈ vertX n k δ := mem_vertX_iff.mpr ⟨x, rfl⟩
    have hvp : (Sum.inr (Sum.inl x) : ExtVert n k δ) ≠ p₀ := fun h ↦
      Finset.disjoint_left.mp (disjoint_vertY_vertX n k δ) hp₀ (h ▸ hvX)
    have hvq : (Sum.inr (Sum.inl x) : ExtVert n k δ) ≠ q₀ := fun h ↦
      Finset.disjoint_left.mp (disjoint_vertY_vertX n k δ) hq₀ (h ▸ hvX)
    rw [deleteSingleEdge_extGraphA_mulVec_of_ne rfl hadj w hvp hvq, hmulX _ hvX, hSY, hSX]
    dsimp only [w]
    have hid : t * w2 - ((((k : ℝ) - 3) * w0 + 2 * w1) + c * w2 - w2) =
        t * (2 * t - c * ((k : ℝ) ^ 2 - 2 * (k : ℝ) + 3) + 4) -
          2 * c * ((k : ℝ) ^ 2 - 3 * (k : ℝ) + 3) + 2 := by dsimp [w0, w1, w2]; ring
    exact sub_pos.mp (hid ▸ hd_pos)
  · have hvZ : (Sum.inr (Sum.inr x) : ExtVert n k δ) ∈ vertZ n k δ := mem_vertZ_iff.mpr ⟨x, rfl⟩
    have hvp : (Sum.inr (Sum.inr x) : ExtVert n k δ) ≠ p₀ := fun h ↦
      Finset.disjoint_left.mp (disjoint_vertY_vertZ n k δ) hp₀ (h ▸ hvZ)
    have hvq : (Sum.inr (Sum.inr x) : ExtVert n k δ) ≠ q₀ := fun h ↦
      Finset.disjoint_left.mp (disjoint_vertY_vertZ n k δ) hq₀ (h ▸ hvZ)
    rw [deleteSingleEdge_extGraphA_mulVec_of_ne rfl hadj w hvp hvq, hmulZ _ hvZ, hSY, hSZ]
    dsimp only [w]
    have hid : t * w3 - ((((k : ℝ) - 3) * w0 + 2 * w1) + (t - (k : ℝ) + 2) * w3 - w3) =
        t * (2 * t - c * ((k : ℝ) ^ 2 - 2 * (k : ℝ) + 3) + 4) -
          2 * c * ((k : ℝ) ^ 2 - 3 * (k : ℝ) + 3) + 2 := by dsimp [w0, w1, w3]; ring
    exact sub_pos.mp (hid ▸ hd_pos)

/-- Adjacency spectral-radius sufficient condition for `k`-vertex-connectedness: if `G` is a
connected graph of order `n ≥ (δ - k + 2)(k² - 2k + 4) + 3` with minimum degree at least `δ`
(`δ ≥ k ≥ 3`) and `adjSpectralRadius G ≥ n - δ + k - 3`, then `G` is `k`-vertex-connected or
isomorphic to `extGraphA n k δ`. -/
theorem th14 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k δ : ℕ} (hG : G.Connected) (hcard : Fintype.card V = n)
    (hk : 3 ≤ k) (hkδ : k ≤ δ) (hn : (δ - k + 2) * (k ^ 2 - 2 * k + 4) + 3 ≤ n)
    (hmin : δ ≤ G.minDegree)
    (hlam : (n : ℝ) - (δ : ℝ) + (k : ℝ) - 3 ≤ G.adjSpectralRadius) :
    G.IsVertexConnected k ∨ Nonempty (G ≃g extGraphA n k δ) := by
  classical
  by_cases hvc : G.IsVertexConnected k
  · exact Or.inl hvc
  · refine Or.inr ?_
    have hn2 : 2 * δ + 11 ≤ n := nat_bound_of_th14_order hk hkδ hn
    have hkn : k < n := by omega
    obtain ⟨a, ha_lo, h2a, _, _, H, hHJ, ⟨e⟩⟩ :=
      exists_le_join_sum_of_not_isVertexConnected hG hcard hkδ hkn hmin hvc
    by_cases ha3 : δ - k + 3 ≤ a
    · exfalso
      have hmono₁ : G.adjSpectralRadius ≤
          (joinCliqueSum (k - 1) a (n - k + 1 - a)).adjSpectralRadius := by
        rw [e.adjSpectralRadius_eq]
        exact adjSpectralRadius_mono hHJ
      have hmono₂ : (joinCliqueSum (k - 1) a (n - k + 1 - a)).adjSpectralRadius ≤
          (joinCliqueSum (k - 1) (δ - k + 3) (n - k + 1 - (δ - k + 3))).adjSpectralRadius :=
        adjSpectralRadius_joinCliqueSum_le_of_le (by omega) ha3 h2a
      have hiso_b : (joinCliqueSum (k - 1) (δ - k + 3)
            (n - k + 1 - (δ - k + 3))).adjSpectralRadius =
          (joinCliqueSum (k - 1) (δ - k + 3) (n - δ - 2)).adjSpectralRadius :=
        (joinCliqueSumIsoOfEq rfl rfl (by omega)).adjSpectralRadius_eq
      have hlt := adjSpectralRadius_joinCliqueSum_succ_lt hk hkδ hn
      linarith
    · have ha_eq : a = δ - k + 2 := by omega
      subst ha_eq
      have hiso_ext : joinCliqueSum (k - 1) (δ - k + 2) (n - k + 1 - (δ - k + 2)) ≃g
          extGraphA n k δ := by
        rw [extGraphA_def]
        exact joinCliqueSumIsoOfEq rfl rfl (by omega)
      let H' : SimpleGraph (ExtVert n k δ) := H.comap hiso_ext.symm.toEquiv
      have hH'_le : H' ≤ extGraphA n k δ := fun u v hadj ↦
        hiso_ext.symm.map_rel_iff.mp (hHJ hadj)
      let e' : G ≃g H' :=
        e.trans { hiso_ext.toEquiv with map_rel_iff' := fun {x y} ↦ by simp [H'] }
      obtain ⟨E', hE'_sub, ⟨e_del⟩⟩ :=
        exists_subset_yzEdges_iso_deleteEdges_of_le_extGraphA (by omega) hkδ hmin
          ⟨H', hH'_le, ⟨e'⟩⟩
      rcases E'.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
      · refine ⟨e_del.trans ?_⟩
        exact { Equiv.refl _ with map_rel_iff' := fun {u v} ↦ by simp }
      · exfalso
        have hdel_mono :
            (extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ))) ≤
              (extGraphA n k δ).deleteEdges ({e₀} : Set (Sym2 (ExtVert n k δ))) :=
          SimpleGraph.deleteEdges_anti (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr he₀))
        have hrad_le : G.adjSpectralRadius ≤
            ((extGraphA n k δ).deleteEdges
              ({e₀} : Set (Sym2 (ExtVert n k δ)))).adjSpectralRadius := by
          rw [e_del.adjSpectralRadius_eq]
          exact adjSpectralRadius_mono hdel_mono
        have he₀_yz : e₀ ∈ yzEdges n k δ := hE'_sub he₀
        induction e₀ using Sym2.ind with | _ p₀ q₀ =>
        obtain ⟨hadjA, hmem_yz⟩ := mem_yzEdges_iff.mp he₀_yz
        rw [mem_edgeFinset, mem_edgeSet] at hadjA
        have hp_yz := mem_vertYZ_iff.mp (hmem_yz p₀ (Sym2.mem_mk_left p₀ q₀))
        have hq_yz := mem_vertYZ_iff.mp (hmem_yz q₀ (Sym2.mem_mk_right p₀ q₀))
        have hlt_e₀ :
            ((extGraphA n k δ).deleteEdges
              ({s(p₀, q₀)} : Set (Sym2 (ExtVert n k δ)))).adjSpectralRadius <
              (n : ℝ) - (δ : ℝ) + (k : ℝ) - 3 := by
          rcases hp_yz with hpY | hpZ <;> rcases hq_yz with hqY | hqZ
          · convert adjSpectralRadius_deleteEdge_yy_lt hk hkδ hn hpY hqY hadjA using 1
            exact adjSpectralRadius_congr _ _
          · convert adjSpectralRadius_deleteEdge_yz_lt hk hkδ hn hpY hqZ hadjA using 1
            exact adjSpectralRadius_congr _ _
          · rw [Sym2.eq_swap]
            convert adjSpectralRadius_deleteEdge_yz_lt hk hkδ hn hqY hpZ hadjA.symm using 1
            exact adjSpectralRadius_congr _ _
          · convert adjSpectralRadius_deleteEdge_zz_lt hk hkδ hn hpZ hqZ hadjA using 1
            exact adjSpectralRadius_congr _ _
        linarith

end VertexConnectivityBound

end Papers.arxiv_2109_07656
