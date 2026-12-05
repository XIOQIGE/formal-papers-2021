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

public import Papers.arxiv_2109_07656.HamiltonianFamilies

import Papers.arxiv_2109_07656.HamiltonianStability
import Papers.arxiv_2109_07656.ThreePartHelpers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adjacency Spectral Radius Condition for Hamiltonicity (`th12`)

This module formalizes Nikiforov's adjacency spectral radius sufficient condition for Hamiltonicity
from Section 1 of Zhang, Feng, Liu, and Zhang ("The $Q$-index and connectivity of graphs",
`arXiv:2109.07656v1`):

- `th12` (Theorem 1.2, ``, `main.tex:170-177`, Nikiforov 2016): for $k > 1$ and
  $n \ge k^3 + k + 4$, every $n$-vertex graph $G$ with $\delta(G) \ge k$ and
  $\lambda(G) \ge n - k - 1$ is Hamiltonian unless $G \cong M_k(n)$ or $G \cong L_k(n)$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2109_07656

open SimpleGraph Finset
open scoped Matrix

/-! ### Local adjacency spectral-radius helpers -/

section LocalHelpers

private lemma exists_leftEmb_pair_of_not_inr_inr {A B C : Type*} {G : SimpleGraph (A ⊕ (B ⊕ C))}
    {e : Sym2 (A ⊕ (B ⊕ C))} (hadj : e ∈ G.edgeSet) (hno : ∀ c : C, .inr (.inr c) ∉ e) :
    ∃ a₁ a₂ : A ⊕ B, a₁ ≠ a₂ ∧ e = s(threePartLeftEmb a₁, threePartLeftEmb a₂) := by
  induction e using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := hadj
  have hne : u ≠ v := G.ne_of_adj huv
  have hu : ∃ a : A ⊕ B, u = threePartLeftEmb a := by
    rcases u with y | z | x
    · exact ⟨.inl y, rfl⟩
    · exact ⟨.inr z, rfl⟩
    · exact (hno x (Sym2.mem_mk_left _ _)).elim
  have hv : ∃ b : A ⊕ B, v = threePartLeftEmb b := by
    rcases v with y | z | x
    · exact ⟨.inl y, rfl⟩
    · exact ⟨.inr z, rfl⟩
    · exact (hno x (Sym2.mem_mk_right _ _)).elim
  obtain ⟨a₁, rfl⟩ := hu
  obtain ⟨a₂, rfl⟩ := hv
  exact ⟨a₁, a₂, fun h ↦ hne (congrArg threePartLeftEmb h), rfl⟩

private lemma sum_ite_mem_pair {α : Type*} [Fintype α] [DecidableEq α] {a₁ a₂ : α}
    (hne : a₁ ≠ a₂) (D : ℝ) :
    (∑ a : α, if a = a₁ ∨ a = a₂ then D else 0) = 2 * D := by
  have hpt : ∀ a : α, (if a = a₁ ∨ a = a₂ then D else 0) =
      (if a = a₁ then D else 0) + (if a = a₂ then D else 0) := fun a ↦ by
    by_cases h1 : a = a₁
    · subst h1; simp [hne]
    · by_cases h2 : a = a₂
      · subst h2; simp [hne.symm]
      · simp [h1, h2]
  simp_rw [hpt, sum_add_distrib, Fintype.sum_ite_eq']
  ring

private lemma sum_clique_delete_pair {α : Type*} [Fintype α] [DecidableEq α] {a₁ a₂ : α}
    (hne : a₁ ≠ a₂) (g : α → ℝ) (a : α) :
    (a ≠ a₁ ∧ a ≠ a₂ →
      (∑ b : α, if a ≠ b ∧ s(a, b) ≠ s(a₁, a₂) then g b else 0) = (∑ b : α, g b) - g a) ∧
    ((a = a₁ ∨ a = a₂) → ∃ b₀ : α,
      (∑ b : α, if a ≠ b ∧ s(a, b) ≠ s(a₁, a₂) then g b else 0) =
        (∑ b : α, g b) - g a - g b₀) := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hor ↦ ?_⟩
  · have hcongr : ∀ b : α, (if a ≠ b ∧ s(a, b) ≠ s(a₁, a₂) then g b else 0) +
        (if b = a then g a else 0) = g b := fun b ↦ by
      by_cases hba : b = a
      · subst hba; simp
      · have hs : s(a, b) ≠ s(a₁, a₂) := by
          rw [ne_eq, Sym2.eq_iff]; rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> contradiction
        simp [hba, Ne.symm hba, hs]
    have hsum := Fintype.sum_congr _ _ hcongr
    rw [sum_add_distrib, Fintype.sum_ite_eq'] at hsum
    linarith
  · rcases hor with ha | ha <;> subst a
    · refine ⟨a₂, ?_⟩
      have hcongr : ∀ b : α, (if a₁ ≠ b ∧ s(a₁, b) ≠ s(a₁, a₂) then g b else 0) +
          (if b = a₁ then g a₁ else 0) + (if b = a₂ then g a₂ else 0) = g b := fun b ↦ by
        by_cases hb1 : b = a₁
        · subst hb1; simp [hne]
        · by_cases hb2 : b = a₂
          · subst hb2; simp [hne.symm]
          · have hs : s(a₁, b) ≠ s(a₁, a₂) := by
              rw [ne_eq, Sym2.eq_iff]; rintro (⟨_, rfl⟩ | ⟨rfl, _⟩) <;> contradiction
            simp [hb1, Ne.symm hb1, hb2, hs]
      have hsum := Fintype.sum_congr _ _ hcongr
      rw [sum_add_distrib, sum_add_distrib, Fintype.sum_ite_eq', Fintype.sum_ite_eq'] at hsum
      linarith
    · refine ⟨a₁, ?_⟩
      have hcongr : ∀ b : α, (if a₂ ≠ b ∧ s(a₂, b) ≠ s(a₁, a₂) then g b else 0) +
          (if b = a₂ then g a₂ else 0) + (if b = a₁ then g a₁ else 0) = g b := fun b ↦ by
        by_cases hb2 : b = a₂
        · subst hb2; simp [hne.symm]
        · by_cases hb1 : b = a₁
          · subst hb1; simp [hne, Sym2.eq_swap]
          · have hs : s(a₂, b) ≠ s(a₁, a₂) := by
              rw [ne_eq, Sym2.eq_iff]; rintro (⟨rfl, _⟩ | ⟨_, rfl⟩) <;> contradiction
            simp [hb2, Ne.symm hb2, hb1, hs]
      have hsum := Fintype.sum_congr _ _ hcongr
      rw [sum_add_distrib, sum_add_distrib, Fintype.sum_ite_eq', Fintype.sum_ite_eq'] at hsum
      linarith

private lemma adjSpectralRadius_lt_of_mulVec_lt_local {W : Type*} [Fintype W] [Nonempty W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {w : W → ℝ} {t : ℝ}
    (hw_pos : ∀ i, 0 < w i) (hw_lt : ∀ i, (H.adjMatrix ℝ *ᵥ w) i < t * w i) :
    H.adjSpectralRadius < t := by
  obtain ⟨v, hv_nn, hv1, heig⟩ := H.exists_unit_nonneg_eigenvector_adjSpectralRadius
  have hex_pos : ∃ i₀ : W, 0 < v i₀ := by
    by_contra hall
    push Not at hall
    have hv0 : ∀ i, v i = 0 := fun i ↦ le_antisymm (hall i) (hv_nn i)
    have : v ⬝ᵥ v = 0 := by simp [dotProduct, hv0]
    linarith
  obtain ⟨i₀, hvi₀⟩ := hex_pos
  have hvw_pos : 0 < v ⬝ᵥ w :=
    sum_pos' (fun i _ ↦ mul_nonneg (hv_nn i) (hw_pos i).le)
      ⟨i₀, mem_univ i₀, mul_pos hvi₀ (hw_pos i₀)⟩
  have hsymm : v ⬝ᵥ (H.adjMatrix ℝ *ᵥ w) = (H.adjMatrix ℝ *ᵥ v) ⬝ᵥ w := by
    simp only [dotProduct, Matrix.mulVec, mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ ?_
    have hij : H.adjMatrix ℝ i j = H.adjMatrix ℝ j i := by simp [adjMatrix_apply, H.adj_comm]
    rw [hij]; ring
  have hlt_dot : v ⬝ᵥ (H.adjMatrix ℝ *ᵥ w) < t * (v ⬝ᵥ w) := by
    simp only [dotProduct, mul_sum]
    refine (sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hw_lt i).le (hv_nn i))
      ⟨i₀, mem_univ i₀, mul_lt_mul_of_pos_left (hw_lt i₀) hvi₀⟩).trans_eq ?_
    exact sum_congr rfl fun i _ ↦ by ring
  rw [hsymm, heig, smul_dotProduct, smul_eq_mul] at hlt_dot
  exact lt_of_mul_lt_mul_right hlt_dot hvw_pos.le

end LocalHelpers

/-! ### Adjacency spectral radius condition (`th12`) -/

section AdjacencyHamiltonicity

private lemma adjSpectralRadius_deleteEdge_graphMk_lt {k n : ℕ} (hk : 1 < k)
    (hn : k ^ 3 + k + 4 ≤ n) {e₀ : Sym2 (ExtVertMk k n)} (he₀ : e₀ ∈ yzEdgesMk k n) :
    ((graphMk k n).deleteEdges ({e₀} : Set (Sym2 (ExtVertMk k n)))).adjSpectralRadius <
      (n : ℝ) - (k : ℝ) - 1 := by
  have hk2 : 2 ≤ k := hk
  have h2k_le : 2 * k ≤ n := by
    have : 2 * k ≤ k * (k * k) := by nlinarith
    linarith [show k * (k * k) = k ^ 3 by ring]
  obtain ⟨he₀_edge, he₀_no⟩ := mem_yzEdgesMk_iff.mp he₀
  obtain ⟨a₁, a₂, ha_ne, rfl⟩ := exists_leftEmb_pair_of_not_inr_inr
    (mem_edgeFinset.mp he₀_edge) he₀_no
  let e₀ : Sym2 (ExtVertMk k n) := s(threePartLeftEmb a₁, threePartLeftEmb a₂)
  let H : SimpleGraph (ExtVertMk k n) :=
    (graphMk k n).deleteEdges (({e₀} : Finset (Sym2 (ExtVertMk k n))) :
      Set (Sym2 (ExtVertMk k n)))
  have : Nonempty (ExtVertMk k n) := ⟨.inl ⟨0, by omega⟩⟩
  set u : ℝ := (k : ℝ) - 2
  set dn : ℝ := (n : ℝ) - ((k : ℝ) ^ 3 + (k : ℝ) + 4)
  have hu : 0 ≤ u := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  have hdn : 0 ≤ dn := by
    dsimp [dn]; have : ((k ^ 3 + k + 4 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast at this; linarith
  have hk_u : (k : ℝ) = u + 2 := by dsimp [u]; ring
  have hn_dn : (n : ℝ) = (u + 2) ^ 3 + (u + 2) + 4 + dn := by dsimp [dn]; rw [hk_u]; ring
  set t : ℝ := (n : ℝ) - (k : ℝ) - 1
  set WZ : ℝ := 6 * (k : ℝ) * t ^ 2
  set WY : ℝ := 6 * (k : ℝ) * t ^ 2 + 7 * t
  set D : ℝ := 4 * (k : ℝ) * t
  set WX : ℝ := 6 * (k : ℝ) ^ 2 * t + 8 * (k : ℝ)
  have ht_pos : 11 ≤ t := by dsimp [t]; rw [hn_dn, hk_u]; nlinarith [pow_nonneg hu 3, sq_nonneg u]
  have hD_nn : 0 ≤ D := by
    have hk_pos : (0 : ℝ) < k := by rw [hk_u]; positivity
    have ht0 : 0 < t := by linarith
    dsimp [D]; positivity
  have hWZD_pos : 0 < WZ - D := by
    have hid : WZ - D = 2 * (k : ℝ) * t * (3 * t - 2) := by dsimp [WZ, D]; ring
    have hk_pos : (0 : ℝ) < k := by rw [hk_u]; positivity
    have ht0 : 0 < t := by linarith
    have ht3 : 0 < 3 * t - 2 := by linarith
    rw [hid]; positivity
  have hWY_ge : WZ ≤ WY := by dsimp [WZ, WY]; linarith
  have hWX_pos : 0 < WX := by
    have hk_pos : (0 : ℝ) < k := by rw [hk_u]; positivity
    have ht0 : 0 < t := by linarith
    dsimp [WX]; positivity
  let w : ExtVertMk k n → ℝ
    | .inl y => if (.inl y : ExtVertMk k n) ∈ e₀ then WY - D else WY
    | .inr (.inl z) => if (.inr (.inl z) : ExtVertMk k n) ∈ e₀ then WZ - D else WZ
    | .inr (.inr _) => WX
  have hw_pos : ∀ v, 0 < w v := by
    rintro (y | z | x) <;> dsimp [w]
    · split_ifs <;> linarith
    · split_ifs <;> linarith
    · exact hWX_pos
  have hw_emb_ge : ∀ b : Fin k ⊕ Fin (n - 2 * k), WZ - D ≤ w (threePartLeftEmb b) := by
    rintro (y | z) <;> simp only [threePartLeftEmb_inl, threePartLeftEmb_inr, w] <;>
      split_ifs <;> linarith
  have hmem_emb : ∀ b : Fin k ⊕ Fin (n - 2 * k),
      threePartLeftEmb b ∈ e₀ ↔ b = a₁ ∨ b = a₂ := fun b ↦ by
    simp [e₀, Sym2.mem_iff, threePartLeftEmb.injective.eq_iff]
  set SYZ : ℝ := (t + 1) * WZ + (k : ℝ) * (WY - WZ) - 2 * D
  have hsum_YZ : (∑ b : Fin k ⊕ Fin (n - 2 * k), w (threePartLeftEmb b)) = SYZ := by
    have hpt : ∀ b : Fin k ⊕ Fin (n - 2 * k), w (threePartLeftEmb b) =
        (match b with | .inl _ => WY | .inr _ => WZ) -
          (if b = a₁ ∨ b = a₂ then D else 0) := by
      rintro (y | z)
      · have hm := hmem_emb (.inl y); simp only [threePartLeftEmb_inl] at hm
        by_cases h2 : (.inl y : Fin k ⊕ Fin (n - 2 * k)) = a₁ ∨ .inl y = a₂
        · simp [w, hm.mpr h2, h2]
        · simp [w, (mt hm.mp) h2, h2]
      · have hm := hmem_emb (.inr z); simp only [threePartLeftEmb_inr] at hm
        by_cases h2 : (.inr z : Fin k ⊕ Fin (n - 2 * k)) = a₁ ∨ .inr z = a₂
        · simp [w, hm.mpr h2, h2]
        · simp [w, (mt hm.mp) h2, h2]
    simp_rw [hpt, sum_sub_distrib, sum_ite_mem_pair ha_ne D]
    simp only [Fintype.sum_sum_type, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hnk : ((n - 2 * k : ℕ) : ℝ) = t + 1 - (k : ℝ) := by
      dsimp [t]; rw [Nat.cast_sub h2k_le, Nat.cast_mul, Nat.cast_ofNat]; ring
    rw [hnk]; dsimp [SYZ]; ring
  have hadj_emb : ∀ a b : Fin k ⊕ Fin (n - 2 * k),
      H.Adj (threePartLeftEmb a) (threePartLeftEmb b) ↔ a ≠ b ∧ s(a, b) ≠ s(a₁, a₂) := fun a b ↦ by
    simp only [H, deleteEdges_adj, coe_singleton, Set.mem_singleton_iff, graphMk_adj_leftEmb, e₀]
    refine and_congr_right fun _ ↦ not_congr ?_
    simp [threePartLeftEmb.injective.eq_iff]
  have hw_lt : ∀ v : ExtVertMk k n, (H.adjMatrix ℝ *ᵥ w) v < t * w v := by
    intro v
    have hmv : (H.adjMatrix ℝ *ᵥ w) v = ∑ x : ExtVertMk k n, if H.Adj v x then w x else 0 := by
      simp [Matrix.mulVec, dotProduct, adjMatrix_apply]
    rw [hmv, sum_threePart]
    rcases v with y | z | x
    · have hX : (∑ c : Fin k, if H.Adj (.inl y) (.inr (.inr c)) then w (.inr (.inr c)) else 0) =
          (k : ℝ) * WX := by
        have h1 : ∀ c : Fin k, H.Adj (.inl y) (.inr (.inr c)) := fun c ↦
          SimpleGraph.deleteEdges_adj.mpr ⟨by simp, fun hm ↦ he₀_no c (by
            have heq : s((.inl y : ExtVertMk k n), .inr (.inr c)) =
                s(threePartLeftEmb a₁, threePartLeftEmb a₂) :=
              Finset.mem_singleton.mp (Finset.mem_coe.mp hm)
            rw [← heq]
            exact Sym2.mem_mk_right _ _)⟩
        simp [h1, w]
      rw [hX]
      change (∑ ab, if H.Adj (threePartLeftEmb (.inl y)) (threePartLeftEmb ab) then
          w (threePartLeftEmb ab) else 0) + (k : ℝ) * WX < t * w (.inl y)
      simp_rw [hadj_emb]
      have hm_y := hmem_emb (.inl y); simp only [threePartLeftEmb_inl] at hm_y
      by_cases hmem : (.inl y : Fin k ⊕ Fin (n - 2 * k)) = a₁ ∨ .inl y = a₂
      · obtain ⟨b₀, hb₀⟩ := (sum_clique_delete_pair ha_ne (fun b ↦ w (threePartLeftEmb b))
          (.inl y)).2 hmem
        have hw_v : w (.inl y) = WY - D := ite_eq_left_iff.mpr fun h ↦ (h (hm_y.mpr hmem)).elim
        rw [hb₀, hsum_YZ, hw_v]
        have hwy : w (threePartLeftEmb (.inl y)) = WY - D := by simp [hw_v]
        have hwb₀ := hw_emb_ge b₀
        have hpoly : 0 < t * (WY - D) - (SYZ - (WY - D) - (WZ - D) + (k : ℝ) * WX) := by
          have hid : t * (WY - D) - (SYZ - (WY - D) - (WZ - D) + (k : ℝ) * WX) =
              2 * dn ^ 2 * u + 11 * dn ^ 2 + 4 * dn * u ^ 4 + 40 * dn * u ^ 3 +
              144 * dn * u ^ 2 + 229 * dn * u + 187 * dn + 2 * u ^ 7 + 29 * u ^ 6 +
              180 * u ^ 5 + 625 * u ^ 4 + 1351 * u ^ 3 + 1882 * u ^ 2 + 1585 * u + 694 := by
            dsimp [SYZ, WY, WZ, D, WX, t]; rw [hn_dn, hk_u]; ring
          rw [hid]; positivity
        linarith
      · have hnot_mem : ¬ ((.inl y : Fin k ⊕ Fin (n - 2 * k)) = a₁ ∨ .inl y = a₂) := hmem
        push Not at hmem
        have hb := (sum_clique_delete_pair ha_ne (fun b ↦ w (threePartLeftEmb b)) (.inl y)).1 hmem
        have hw_v : w (.inl y) = WY := ite_eq_right_iff.mpr fun h ↦ (hnot_mem (hm_y.mp h)).elim
        rw [hb, hsum_YZ, hw_v]
        have hwy : w (threePartLeftEmb (.inl y)) = WY := by simp [hw_v]
        have hpoly : 0 < t * WY - (SYZ - WY + (k : ℝ) * WX) := by
          have hid : t * WY - (SYZ - WY + (k : ℝ) * WX) =
              7 * dn ^ 2 + 8 * dn * u ^ 3 + 48 * dn * u ^ 2 + 97 * dn * u + 115 * dn +
              u ^ 6 + 12 * u ^ 5 + 61 * u ^ 4 + 199 * u ^ 3 + 442 * u ^ 2 + 567 * u + 386 := by
            dsimp [SYZ, WY, WZ, D, WX, t]; rw [hn_dn, hk_u]; ring
          rw [hid]; positivity
        linarith
    · have hX : (∑ c : Fin k,
          if H.Adj (.inr (.inl z)) (.inr (.inr c)) then w (.inr (.inr c)) else 0) = 0 := by
        have h1 : ∀ c : Fin k, ¬ H.Adj (.inr (.inl z)) (.inr (.inr c)) := fun c hc ↦
          not_graphMk_adj_inr_inl_inr_inr z c hc.1
        simp [h1]
      rw [hX, add_zero]
      change (∑ ab, if H.Adj (threePartLeftEmb (.inr z)) (threePartLeftEmb ab) then
          w (threePartLeftEmb ab) else 0) < t * w (.inr (.inl z))
      simp_rw [hadj_emb]
      have hm_z := hmem_emb (.inr z); simp only [threePartLeftEmb_inr] at hm_z
      by_cases hmem : (.inr z : Fin k ⊕ Fin (n - 2 * k)) = a₁ ∨ .inr z = a₂
      · obtain ⟨b₀, hb₀⟩ := (sum_clique_delete_pair ha_ne (fun b ↦ w (threePartLeftEmb b))
          (.inr z)).2 hmem
        have hw_v : w (.inr (.inl z)) = WZ - D :=
          ite_eq_left_iff.mpr fun h ↦ (h (hm_z.mpr hmem)).elim
        rw [hb₀, hsum_YZ, hw_v]
        have hwz : w (threePartLeftEmb (.inr z)) = WZ - D := by simp [hw_v]
        have hwb₀ := hw_emb_ge b₀
        have hpoly : 0 < t * (WZ - D) - (SYZ - 2 * (WZ - D)) := by
          have hid : t * (WZ - D) - (SYZ - 2 * (WZ - D)) =
              2 * dn ^ 2 * u + 4 * dn ^ 2 + 4 * dn * u ^ 4 + 32 * dn * u ^ 3 +
              96 * dn * u ^ 2 + 133 * dn * u + 74 * dn + 2 * u ^ 7 + 28 * u ^ 6 +
              168 * u ^ 5 + 565 * u ^ 4 + 1160 * u ^ 3 + 1464 * u ^ 2 + 1053 * u + 330 := by
            dsimp [SYZ, WY, WZ, D, t]; rw [hn_dn, hk_u]; ring
          rw [hid]; positivity
        linarith
      · have hnot_mem : ¬ ((.inr z : Fin k ⊕ Fin (n - 2 * k)) = a₁ ∨ .inr z = a₂) := hmem
        push Not at hmem
        have hb := (sum_clique_delete_pair ha_ne (fun b ↦ w (threePartLeftEmb b)) (.inr z)).1 hmem
        have hw_v : w (.inr (.inl z)) = WZ :=
          ite_eq_right_iff.mpr fun h ↦ (hnot_mem (hm_z.mp h)).elim
        rw [hb, hsum_YZ, hw_v]
        have hwz : w (threePartLeftEmb (.inr z)) = WZ := by simp [hw_v]
        have hid : t * WZ - (SYZ - WZ) = (k : ℝ) * t := by dsimp [SYZ, WY, WZ, D]; ring
        have hkt_pos : 0 < (k : ℝ) * t := by
          have hk_pos : (0 : ℝ) < k := by rw [hk_u]; positivity
          have ht0 : 0 < t := by linarith
          positivity
        linarith
    · have hX : (∑ c : Fin k,
          if H.Adj (.inr (.inr x)) (.inr (.inr c)) then w (.inr (.inr c)) else 0) = 0 := by
        have h1 : ∀ c : Fin k, ¬ H.Adj (.inr (.inr x)) (.inr (.inr c)) := fun c hc ↦
          not_graphMk_adj_inr_inr_inr_inr x c hc.1
        simp [h1]
      have hYZ : (∑ ab : Fin k ⊕ Fin (n - 2 * k),
          if H.Adj (.inr (.inr x)) (threePartLeftEmb ab) then w (threePartLeftEmb ab) else 0) ≤
          (k : ℝ) * WY := by
        rw [Fintype.sum_sum_type]
        have hZ : (∑ z : Fin (n - 2 * k),
            if H.Adj (.inr (.inr x)) (threePartLeftEmb (.inr z)) then
              w (threePartLeftEmb (.inr z)) else 0) = 0 := by
          have h1 : ∀ z, ¬ H.Adj (.inr (.inr x)) (.inr (.inl z)) := fun z hz ↦
            not_graphMk_adj_inr_inr_inr_inl x z hz.1
          simp [h1]
        rw [hZ, add_zero]
        refine (sum_le_sum fun y (_ : y ∈ univ) ↦ (?_ : _ ≤ WY)).trans_eq (by simp)
        simp only [threePartLeftEmb_inl, w]
        split_ifs <;> linarith
      rw [hX, add_zero]
      have hid : t * WX - (k : ℝ) * WY = (k : ℝ) * t := by dsimp [WX, WY]; ring
      have hkt_pos : 0 < (k : ℝ) * t := by
        have hk_pos : (0 : ℝ) < k := by rw [hk_u]; positivity
        have ht0 : 0 < t := by linarith
        positivity
      dsimp [w]
      linarith
  simpa [H, e₀, t] using adjSpectralRadius_lt_of_mulVec_lt_local hw_pos hw_lt

private lemma adjSpectralRadius_deleteEdge_graphLk_lt {k n : ℕ} (hk : 1 < k)
    (hn : k ^ 3 + k + 4 ≤ n) {e₀ : Sym2 (ExtVertLk k n)} (he₀ : e₀ ∈ yzEdgesLk k n) :
    ((graphLk k n).deleteEdges ({e₀} : Set (Sym2 (ExtVertLk k n)))).adjSpectralRadius <
      (n : ℝ) - (k : ℝ) - 1 := by
  have hk2 : 2 ≤ k := hk
  have h2k_le : 2 * k ≤ n := by
    have : 2 * k ≤ k * (k * k) := by nlinarith
    linarith [show k * (k * k) = k ^ 3 by ring]
  obtain ⟨he₀_edge, he₀_no⟩ := mem_yzEdgesLk_iff.mp he₀
  obtain ⟨a₁, a₂, ha_ne, rfl⟩ := exists_leftEmb_pair_of_not_inr_inr
    (mem_edgeFinset.mp he₀_edge) he₀_no
  let e₀ : Sym2 (ExtVertLk k n) := s(threePartLeftEmb a₁, threePartLeftEmb a₂)
  let H : SimpleGraph (ExtVertLk k n) :=
    (graphLk k n).deleteEdges (({e₀} : Finset (Sym2 (ExtVertLk k n))) :
      Set (Sym2 (ExtVertLk k n)))
  have : Nonempty (ExtVertLk k n) := ⟨.inl 0⟩
  set u : ℝ := (k : ℝ) - 2
  set dn : ℝ := (n : ℝ) - ((k : ℝ) ^ 3 + (k : ℝ) + 4)
  have hu : 0 ≤ u := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  have hdn : 0 ≤ dn := by
    dsimp [dn]; have : ((k ^ 3 + k + 4 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast at this; linarith
  have hk_u : (k : ℝ) = u + 2 := by dsimp [u]; ring
  have hn_dn : (n : ℝ) = (u + 2) ^ 3 + (u + 2) + 4 + dn := by dsimp [dn]; rw [hk_u]; ring
  set t : ℝ := (n : ℝ) - (k : ℝ) - 1
  set r : ℝ := t - (k : ℝ) + 1
  set WZ : ℝ := 6 * t * r
  set WY : ℝ := WZ + 7 * r
  set D : ℝ := 4 * r
  set WX : ℝ := 6 * t + 8
  have ht_pos : 11 ≤ t := by dsimp [t]; rw [hn_dn, hk_u]; nlinarith [pow_nonneg hu 3, sq_nonneg u]
  have hr_ge : 2 * (k : ℝ) + 6 ≤ r := by
    dsimp [r, t]; rw [hn_dn, hk_u]; nlinarith [pow_nonneg hu 3, sq_nonneg u]
  have hr_pos : 10 ≤ r := by rw [hk_u] at hr_ge; linarith
  have hD_nn : 0 ≤ D := by dsimp [D]; linarith
  have hWZD_pos : 0 < WZ - D := by
    have : WZ - D = (6 * t - 4) * r := by dsimp [WZ, D]; ring
    rw [this]; nlinarith
  have hWY_ge : WZ ≤ WY := by dsimp [WY]; linarith
  have hWX_pos : 0 < WX := by dsimp [WX]; linarith
  let w : ExtVertLk k n → ℝ
    | .inl y => if (.inl y : ExtVertLk k n) ∈ e₀ then WY - D else WY
    | .inr (.inl z) => if (.inr (.inl z) : ExtVertLk k n) ∈ e₀ then WZ - D else WZ
    | .inr (.inr _) => WX
  have hw_pos : ∀ v, 0 < w v := by
    rintro (y | z | x) <;> dsimp [w]
    · split_ifs <;> linarith
    · split_ifs <;> linarith
    · exact hWX_pos
  have hw_emb_ge : ∀ b : Fin 1 ⊕ Fin (n - k - 1), WZ - D ≤ w (threePartLeftEmb b) := by
    rintro (y | z) <;> simp only [threePartLeftEmb_inl, threePartLeftEmb_inr, w] <;>
      split_ifs <;> linarith
  have hmem_emb : ∀ b : Fin 1 ⊕ Fin (n - k - 1),
      threePartLeftEmb b ∈ e₀ ↔ b = a₁ ∨ b = a₂ := fun b ↦ by
    simp [e₀, Sym2.mem_iff, threePartLeftEmb.injective.eq_iff]
  set SYZ : ℝ := WY + t * WZ - 2 * D
  have hsum_YZ : (∑ b : Fin 1 ⊕ Fin (n - k - 1), w (threePartLeftEmb b)) = SYZ := by
    have hpt : ∀ b : Fin 1 ⊕ Fin (n - k - 1), w (threePartLeftEmb b) =
        (match b with | .inl _ => WY | .inr _ => WZ) -
          (if b = a₁ ∨ b = a₂ then D else 0) := by
      rintro (y | z)
      · have hm := hmem_emb (.inl y); simp only [threePartLeftEmb_inl] at hm
        by_cases h2 : (.inl y : Fin 1 ⊕ Fin (n - k - 1)) = a₁ ∨ .inl y = a₂
        · simp [w, hm.mpr h2, h2]
        · simp [w, (mt hm.mp) h2, h2]
      · have hm := hmem_emb (.inr z); simp only [threePartLeftEmb_inr] at hm
        by_cases h2 : (.inr z : Fin 1 ⊕ Fin (n - k - 1)) = a₁ ∨ .inr z = a₂
        · simp [w, hm.mpr h2, h2]
        · simp [w, (mt hm.mp) h2, h2]
    simp_rw [hpt, sum_sub_distrib, sum_ite_mem_pair ha_ne D]
    simp only [Fintype.sum_sum_type, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_one, one_mul]
    have hnk : ((n - k - 1 : ℕ) : ℝ) = t := by
      dsimp [t]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [hnk]
  have hadj_emb : ∀ a b : Fin 1 ⊕ Fin (n - k - 1),
      H.Adj (threePartLeftEmb a) (threePartLeftEmb b) ↔ a ≠ b ∧ s(a, b) ≠ s(a₁, a₂) := fun a b ↦ by
    simp only [H, deleteEdges_adj, coe_singleton, Set.mem_singleton_iff, graphLk_adj_leftEmb, e₀]
    refine and_congr_right fun _ ↦ not_congr ?_
    simp [threePartLeftEmb.injective.eq_iff]
  have hw_lt : ∀ v : ExtVertLk k n, (H.adjMatrix ℝ *ᵥ w) v < t * w v := by
    intro v
    have hmv : (H.adjMatrix ℝ *ᵥ w) v = ∑ x : ExtVertLk k n, if H.Adj v x then w x else 0 := by
      simp [Matrix.mulVec, dotProduct, adjMatrix_apply]
    rw [hmv, sum_threePart]
    rcases v with y | z | x
    · have hX : (∑ c : Fin k, if H.Adj (.inl y) (.inr (.inr c)) then w (.inr (.inr c)) else 0) =
          (k : ℝ) * WX := by
        have h1 : ∀ c : Fin k, H.Adj (.inl y) (.inr (.inr c)) := fun c ↦
          SimpleGraph.deleteEdges_adj.mpr ⟨by simp, fun hm ↦ he₀_no c (by
            have heq : s((.inl y : ExtVertLk k n), .inr (.inr c)) =
                s(threePartLeftEmb a₁, threePartLeftEmb a₂) :=
              Finset.mem_singleton.mp (Finset.mem_coe.mp hm)
            rw [← heq]
            exact Sym2.mem_mk_right _ _)⟩
        simp [h1, w]
      rw [hX]
      change (∑ ab, if H.Adj (threePartLeftEmb (.inl y)) (threePartLeftEmb ab) then
          w (threePartLeftEmb ab) else 0) + (k : ℝ) * WX < t * w (.inl y)
      simp_rw [hadj_emb]
      have hm_y := hmem_emb (.inl y); simp only [threePartLeftEmb_inl] at hm_y
      by_cases hmem : (.inl y : Fin 1 ⊕ Fin (n - k - 1)) = a₁ ∨ .inl y = a₂
      · obtain ⟨b₀, hb₀⟩ := (sum_clique_delete_pair ha_ne (fun b ↦ w (threePartLeftEmb b))
          (.inl y)).2 hmem
        have hw_v : w (.inl y) = WY - D := ite_eq_left_iff.mpr fun h ↦ (h (hm_y.mpr hmem)).elim
        rw [hb₀, hsum_YZ, hw_v]
        have hwy : w (threePartLeftEmb (.inl y)) = WY - D := by simp [hw_v]
        have hwb₀ := hw_emb_ge b₀
        have hid : t * (WY - D) - (SYZ - (WY - D) - (WZ - D) + (k : ℝ) * WX) =
            3 * t * (3 * r - 2 * (k : ℝ)) - 8 * (k : ℝ) := by dsimp [SYZ, WY, WZ, D, WX]; ring
        nlinarith
      · have hnot_mem : ¬ ((.inl y : Fin 1 ⊕ Fin (n - k - 1)) = a₁ ∨ .inl y = a₂) := hmem
        push Not at hmem
        have hb := (sum_clique_delete_pair ha_ne (fun b ↦ w (threePartLeftEmb b)) (.inl y)).1 hmem
        have hw_v : w (.inl y) = WY := ite_eq_right_iff.mpr fun h ↦ (hnot_mem (hm_y.mp h)).elim
        rw [hb, hsum_YZ, hw_v]
        have hwy : w (threePartLeftEmb (.inl y)) = WY := by simp [hw_v]
        have hid : t * WY - (SYZ - WY + (k : ℝ) * WX) =
            t * (7 * r - 6 * (k : ℝ)) + 8 * (r - (k : ℝ)) := by dsimp [SYZ, WY, WZ, D, WX]; ring
        nlinarith
    · have hX : (∑ c : Fin k,
          if H.Adj (.inr (.inl z)) (.inr (.inr c)) then w (.inr (.inr c)) else 0) = 0 := by
        have h1 : ∀ c : Fin k, ¬ H.Adj (.inr (.inl z)) (.inr (.inr c)) := fun c hc ↦
          not_graphLk_adj_inr_inl_inr_inr z c hc.1
        simp [h1]
      rw [hX, add_zero]
      change (∑ ab, if H.Adj (threePartLeftEmb (.inr z)) (threePartLeftEmb ab) then
          w (threePartLeftEmb ab) else 0) < t * w (.inr (.inl z))
      simp_rw [hadj_emb]
      have hm_z := hmem_emb (.inr z); simp only [threePartLeftEmb_inr] at hm_z
      by_cases hmem : (.inr z : Fin 1 ⊕ Fin (n - k - 1)) = a₁ ∨ .inr z = a₂
      · obtain ⟨b₀, hb₀⟩ := (sum_clique_delete_pair ha_ne (fun b ↦ w (threePartLeftEmb b))
          (.inr z)).2 hmem
        have hw_v : w (.inr (.inl z)) = WZ - D :=
          ite_eq_left_iff.mpr fun h ↦ (h (hm_z.mpr hmem)).elim
        rw [hb₀, hsum_YZ, hw_v]
        have hwz : w (threePartLeftEmb (.inr z)) = WZ - D := by simp [hw_v]
        have hwb₀ := hw_emb_ge b₀
        have hid : t * (WZ - D) - (SYZ - 2 * (WZ - D)) = (2 * t - 7) * r := by
          dsimp [SYZ, WY, WZ, D]; ring
        nlinarith
      · have hnot_mem : ¬ ((.inr z : Fin 1 ⊕ Fin (n - k - 1)) = a₁ ∨ .inr z = a₂) := hmem
        push Not at hmem
        have hb := (sum_clique_delete_pair ha_ne (fun b ↦ w (threePartLeftEmb b)) (.inr z)).1 hmem
        have hw_v : w (.inr (.inl z)) = WZ :=
          ite_eq_right_iff.mpr fun h ↦ (hnot_mem (hm_z.mp h)).elim
        rw [hb, hsum_YZ, hw_v]
        have hwz : w (threePartLeftEmb (.inr z)) = WZ := by simp [hw_v]
        have hid : t * WZ - (SYZ - WZ) = r := by dsimp [SYZ, WY, WZ, D]; ring
        linarith
    · have hX : (∑ c : Fin k,
          if H.Adj (.inr (.inr x)) (.inr (.inr c)) then w (.inr (.inr c)) else 0) =
          ((k : ℝ) - 1) * WX := by
        have h1 : ∀ c : Fin k, H.Adj (.inr (.inr x)) (.inr (.inr c)) ↔ c ≠ x := fun c ↦
          ⟨fun hc ↦ (graphLk_adj_inr_inr_inr_inr.mp hc.1).symm,
           fun hne ↦ SimpleGraph.deleteEdges_adj.mpr
             ⟨graphLk_adj_inr_inr_inr_inr.mpr hne.symm, fun hm ↦ he₀_no x (by
               have heq : s((.inr (.inr x) : ExtVertLk k n), .inr (.inr c)) =
                   s(threePartLeftEmb a₁, threePartLeftEmb a₂) :=
                 Finset.mem_singleton.mp (Finset.mem_coe.mp hm)
               rw [← heq]
               exact Sym2.mem_mk_left _ _)⟩⟩
        have hsum_ne : (∑ c : Fin k, if c ≠ x then WX else 0) + WX = (k : ℝ) * WX := by
          have hpt : ∀ c : Fin k, (if c ≠ x then WX else 0) + (if c = x then WX else 0) = WX :=
            fun c ↦ by by_cases hcx : c = x <;> simp [hcx]
          have hs := Fintype.sum_congr _ _ hpt
          rw [sum_add_distrib, Fintype.sum_ite_eq'] at hs
          simpa using hs
        simp_rw [h1]
        dsimp [w]
        linarith
      have hYZ : (∑ ab : Fin 1 ⊕ Fin (n - k - 1),
          if H.Adj (.inr (.inr x)) (threePartLeftEmb ab) then w (threePartLeftEmb ab) else 0) ≤
          WY := by
        rw [Fintype.sum_sum_type]
        have hZ : (∑ z : Fin (n - k - 1),
            if H.Adj (.inr (.inr x)) (threePartLeftEmb (.inr z)) then
              w (threePartLeftEmb (.inr z)) else 0) = 0 := by
          have h1 : ∀ z, ¬ H.Adj (.inr (.inr x)) (.inr (.inl z)) := fun z hz ↦
            not_graphLk_adj_inr_inr_inr_inl x z hz.1
          simp [h1]
        rw [hZ, add_zero, Fin.sum_univ_one]
        simp only [threePartLeftEmb_inl, w]
        split_ifs <;> linarith
      rw [hX]
      have hid : t * WX - (WY + ((k : ℝ) - 1) * WX) = r := by dsimp [WX, WY, WZ, r]; ring
      dsimp [w]
      linarith
  simpa [H, e₀, t] using adjSpectralRadius_lt_of_mulVec_lt_local hw_pos hw_lt

/-- Adjacency spectral radius sufficient condition for Hamiltonicity of finite graphs with fixed
minimum degree, up to isomorphism with the extremal graphs $M_k(n)$ and $L_k(n)$. -/
theorem th12 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k : ℕ} (hk : 1 < k) (hn : k ^ 3 + k + 4 ≤ n) (hcard : Fintype.card V = n)
    (hmin : k ≤ G.minDegree)
    (hlam : (n : ℝ) - (k : ℝ) - 1 ≤ G.adjSpectralRadius) :
    G.IsHamiltonian ∨ Nonempty (G ≃g graphMk k n) ∨ Nonempty (G ≃g graphLk k n) := by
  classical
  by_cases hham : G.IsHamiltonian
  · exact .inl hham
  right
  have hk2 : 2 ≤ k := hk
  have h2k_gap : 2 * k ^ 2 < n - 2 * k - 1 := by
    have hk_u : ∃ u : ℕ, k = u + 2 := ⟨k - 2, by omega⟩
    obtain ⟨u, rfl⟩ := hk_u
    have hn_dn : ∃ dn : ℕ, n = (u + 2) ^ 3 + (u + 2) + 4 + dn :=
      ⟨n - ((u + 2) ^ 3 + (u + 2) + 4), by omega⟩
    obtain ⟨dn, rfl⟩ := hn_dn
    have : 2 * (u + 2) + 1 + 2 * (u + 2) ^ 2 < (u + 2) ^ 3 + (u + 2) + 4 + dn := by
      have hid : (u + 2) ^ 3 + (u + 2) + 4 + dn =
          (2 * (u + 2) + 1 + 2 * (u + 2) ^ 2) + (dn + u ^ 3 + 4 * u ^ 2 + 3 * u + 1) := by ring
      rw [hid]; omega
    omega
  have hedge_real :
      ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) - 1) ≤ 2 * (G.edgeFinset.card : ℝ) := by
    have hst := adjSpectralRadius_mul_add_one_le_two_mul_card_edgeFinset G
    have hnn : 0 ≤ (n : ℝ) - (k : ℝ) - 1 := by
      have : (k + 1 : ℕ) ≤ n := by omega
      have : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      push_cast at this; linarith
    nlinarith
  have hedge_nat : (n - k) * (n - k - 1) ≤ 2 * G.edgeFinset.card := by
    have hcast : (((n - k) * (n - k - 1) : ℕ) : ℝ) =
        ((n : ℝ) - (k : ℝ)) * ((n : ℝ) - (k : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
        Nat.cast_sub (by omega), Nat.cast_one]
    exact_mod_cast hcast.trans_le hedge_real
  rcases exists_iso_deleteEdges_graphMk_or_graphLk hk2 hn hcard hmin hham (by omega) with
    ⟨E', hE', ⟨f⟩⟩ | ⟨E', hE', ⟨f⟩⟩
  · by_cases hemp : E' = ∅
    · subst hemp; simp only [coe_empty, deleteEdges_empty] at f; exact .inl ⟨f⟩
    · obtain ⟨e₀, he₀E'⟩ := nonempty_iff_ne_empty.mpr hemp
      have hsub : (graphMk k n).deleteEdges (E' : Set (Sym2 (ExtVertMk k n))) ≤
          (graphMk k n).deleteEdges ({e₀} : Set (Sym2 (ExtVertMk k n))) :=
        SimpleGraph.deleteEdges_anti (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr he₀E'))
      have hlt := adjSpectralRadius_deleteEdge_graphMk_lt hk hn (hE' he₀E')
      have hlt_le : G.adjSpectralRadius < (n : ℝ) - (k : ℝ) - 1 := by
        calc G.adjSpectralRadius
            = ((graphMk k n).deleteEdges (E' : Set (Sym2 (ExtVertMk k n)))).adjSpectralRadius :=
              f.adjSpectralRadius_eq
          _ ≤ ((graphMk k n).deleteEdges ({e₀} : Set (Sym2 (ExtVertMk k n)))).adjSpectralRadius :=
              adjSpectralRadius_mono hsub
          _ = _ := SimpleGraph.adjSpectralRadius_congr _ _
          _ < (n : ℝ) - (k : ℝ) - 1 := hlt
      exact absurd (hlam.trans_lt hlt_le) (lt_irrefl _)
  · by_cases hemp : E' = ∅
    · subst hemp; simp only [coe_empty, deleteEdges_empty] at f; exact .inr ⟨f⟩
    · obtain ⟨e₀, he₀E'⟩ := nonempty_iff_ne_empty.mpr hemp
      have hsub : (graphLk k n).deleteEdges (E' : Set (Sym2 (ExtVertLk k n))) ≤
          (graphLk k n).deleteEdges ({e₀} : Set (Sym2 (ExtVertLk k n))) :=
        SimpleGraph.deleteEdges_anti (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr he₀E'))
      have hlt := adjSpectralRadius_deleteEdge_graphLk_lt hk hn (hE' he₀E')
      have hlt_le : G.adjSpectralRadius < (n : ℝ) - (k : ℝ) - 1 := by
        calc G.adjSpectralRadius
            = ((graphLk k n).deleteEdges (E' : Set (Sym2 (ExtVertLk k n)))).adjSpectralRadius :=
              f.adjSpectralRadius_eq
          _ ≤ ((graphLk k n).deleteEdges ({e₀} : Set (Sym2 (ExtVertLk k n)))).adjSpectralRadius :=
              adjSpectralRadius_mono hsub
          _ = _ := SimpleGraph.adjSpectralRadius_congr _ _
          _ < (n : ℝ) - (k : ℝ) - 1 := hlt
      exact absurd (hlam.trans_lt hlt_le) (lt_irrefl _)

end AdjacencyHamiltonicity

end Papers.arxiv_2109_07656
