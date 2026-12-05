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
public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian

import Papers.arxiv_2109_07656.HamiltonianStability
import Papers.arxiv_2109_07656.IntroSignlessHamiltonMk
import Papers.arxiv_2109_07656.ThreePartHelpers
import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacianEigenvector
import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacianPerron
import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacianSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signless Laplacian Spectral Exclusion for $L_k(n)$ and Theorem 1.3 (`th13`)

This module proves the signless Laplacian spectral exclusion bound on
$L_k(n) = K_1 \vee (K_{n - k - 1} \cup K_k)$ after deleting $\lfloor k^2 / 4 \rfloor + 1$ edges
inside $K_1 \vee K_{n - k - 1}$ and deduces Theorem 1.3 (`th13`, ``,
`main.tex:187-194`, Li–Liu–Peng 2018) of Zhang, Feng, Liu, and Zhang ("The $Q$-index and
connectivity of graphs", `arXiv:2109.07656v1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2109_07656

open SimpleGraph Finset
open scoped Matrix

/-! ### Signless Laplacian spectral exclusion on $L_k(n)$ and Theorem 1.3 -/

section SignlessLaplacianHamiltonicity

private def baseGraphLk (k n : ℕ) : SimpleGraph (ExtVertLk k n) :=
  (((⊤ : SimpleGraph (Fin 1 ⊕ Fin (n - k - 1))) ⊕g (⊤ : SimpleGraph (Fin k)))).comap
    (Equiv.sumAssoc _ _ _).symm

@[simp]
private lemma baseGraphLk_adj {k n : ℕ} {u v : ExtVertLk k n} :
    (baseGraphLk k n).Adj u v ↔
      (((⊤ : SimpleGraph (Fin 1 ⊕ Fin (n - k - 1))) ⊕g (⊤ : SimpleGraph (Fin k)))).Adj
        ((Equiv.sumAssoc _ _ _).symm u) ((Equiv.sumAssoc _ _ _).symm v) := Iff.rfl

private instance instDecidableRelBaseGraphLk (k n : ℕ) :
    DecidableRel (baseGraphLk k n).Adj :=
  fun u v ↦ decidable_of_iff
    ((((⊤ : SimpleGraph (Fin 1 ⊕ Fin (n - k - 1))) ⊕g (⊤ : SimpleGraph (Fin k)))).Adj
      ((Equiv.sumAssoc _ _ _).symm u) ((Equiv.sumAssoc _ _ _).symm v)) Iff.rfl

private def baseGraphLkIso (k n : ℕ) :
    baseGraphLk k n ≃g
      ((⊤ : SimpleGraph (Fin 1 ⊕ Fin (n - k - 1))) ⊕g (⊤ : SimpleGraph (Fin k))) where
  toEquiv := (Equiv.sumAssoc _ _ _).symm
  map_rel_iff' := Iff.rfl

private def isCrossLk {k n : ℕ} : ExtVertLk k n → ExtVertLk k n → Bool
  | .inl _, .inr (.inr _) => true
  | .inr (.inr _), .inl _ => true
  | _, _ => false

private def lkXEmb (k n : ℕ) : Fin k ↪ ExtVertLk k n :=
  ⟨fun c ↦ .inr (.inr c), fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)⟩

@[simp]
private lemma lkXEmb_apply (k n : ℕ) (c : Fin k) : lkXEmb k n c = .inr (.inr c) := rfl

private noncomputable def lkSHi (k : ℕ) : ℝ := ((k : ℝ) ^ 2 + 4) / 4

private noncomputable def lkQ0 (k n : ℕ) : ℝ := 2 * ((n : ℝ) - (k : ℝ) - 1)

private noncomputable def lkNL (k n : ℕ) : ℝ :=
  4 * ((lkQ0 k n - (n : ℝ) + 2 - lkSHi k) * (lkQ0 k n - 2 * (k : ℝ) + 1) - (k : ℝ))

private noncomputable def lkDL (k n : ℕ) : ℝ :=
  4 * (lkQ0 k n - (n : ℝ) + (k : ℝ) + 2 + lkSHi k)

private noncomputable def lkXmin (k n : ℕ) : ℝ :=
  lkNL k n / (lkDL k n * (lkQ0 k n - 2 * (k : ℝ) + 1))

private lemma lk_two_mul_add_two_le {k n : ℕ} (hk : 2 ≤ k)
    (hn : k ^ 4 + k ^ 3 + 4 * k ^ 2 + k + 6 ≤ n) : 2 * k + 2 ≤ n := by
  have : 2 * k ≤ k * (k * k) := by nlinarith
  have : 2 * k ≤ k ^ 3 := by linarith [show k * (k * k) = k ^ 3 by ring]
  omega

private lemma lk_one_lt_den {k n : ℕ} (hk : 2 ≤ k)
    (hn : k ^ 4 + k ^ 3 + 4 * k ^ 2 + k + 6 ≤ n) :
    1 < lkQ0 k n - 2 * (k : ℝ) + 1 := by
  obtain ⟨u, dn, hu, hdn, hk_u, hn_dn⟩ := exists_shift_deg4 hk hn
  have hid : lkQ0 k n - 2 * (k : ℝ) =
      2 * dn + 2 * u ^ 4 + 18 * u ^ 3 + 68 * u ^ 2 + 118 * u + 86 := by
    dsimp [lkQ0]; rw [hn_dn, hk_u]; ring
  linarith [show 0 < 2 * dn + 2 * u ^ 4 + 18 * u ^ 3 + 68 * u ^ 2 + 118 * u + 86 by positivity]

private lemma lk_NL_pos {k n : ℕ} (hk : 2 ≤ k)
    (hn : k ^ 4 + k ^ 3 + 4 * k ^ 2 + k + 6 ≤ n) : 0 < lkNL k n := by
  obtain ⟨u, dn, hu, hdn, hk_u, hn_dn⟩ := exists_shift_deg4 hk hn
  have hid : lkNL k n = 8 * dn ^ 2 + 16 * dn * u ^ 4 + 144 * dn * u ^ 3 + 542 * dn * u ^ 2 +
      936 * dn * u + 684 * dn + 8 * u ^ 8 + 144 * u ^ 7 + 1190 * u ^ 6 + 5814 * u ^ 5 +
      18288 * u ^ 4 + 37862 * u ^ 3 + 50545 * u ^ 2 + 40004 * u + 14608 := by
    dsimp [lkNL, lkSHi, lkQ0]; rw [hn_dn, hk_u]; ring
  rw [hid]; positivity

private lemma lk_DL_pos {k n : ℕ} (hk : 2 ≤ k)
    (hn : k ^ 4 + k ^ 3 + 4 * k ^ 2 + k + 6 ≤ n) : 0 < lkDL k n := by
  obtain ⟨u, dn, hu, hdn, hk_u, hn_dn⟩ := exists_shift_deg4 hk hn
  have hid : lkDL k n = 4 * dn + 4 * u ^ 4 + 36 * u ^ 3 + 137 * u ^ 2 + 244 * u + 192 := by
    dsimp [lkDL, lkSHi, lkQ0]; rw [hn_dn, hk_u]; ring
  rw [hid]; positivity

private lemma lk_eig_X_le {k n : ℕ} (hk : 2 ≤ k)
    (hn : k ^ 4 + k ^ 3 + 4 * k ^ 2 + k + 6 ≤ n) {E₀ : Finset (Sym2 (ExtVertLk k n))}
    (hE₀ : E₀ ⊆ yzEdgesLk k n) {x : ExtVertLk k n → ℝ} (hx_le : ∀ v, x v ≤ 1)
    (hq : lkQ0 k n ≤
      ((graphLk k n).deleteEdges (E₀ : Set (Sym2 (ExtVertLk k n)))).signlessLapSpectralRadius)
    (hx_eig :
      ((graphLk k n).deleteEdges (E₀ : Set (Sym2 (ExtVertLk k n)))).signlessLapMatrix ℝ *ᵥ x =
        ((graphLk k n).deleteEdges
          (E₀ : Set (Sym2 (ExtVertLk k n)))).signlessLapSpectralRadius • x)
    (c : Fin k) :
    x (.inr (.inr c)) ≤ 1 / (lkQ0 k n - 2 * (k : ℝ) + 1) := by
  let H := (graphLk k n).deleteEdges (E₀ : Set (Sym2 (ExtVertLk k n)))
  have hdenL_gt1 : 1 < lkQ0 k n - 2 * (k : ℝ) + 1 := lk_one_lt_den hk hn
  have hne_fin : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨c₀, -, hc₀_max⟩ := exists_max_image Finset.univ (fun c : Fin k ↦ x (.inr (.inr c)))
    hne_fin
  have heq := H.signlessLapMatrix_mulVec_eq_smul_sub_degree_apply hx_eig (.inr (.inr c₀))
  change (H.signlessLapSpectralRadius - (H.degree (.inr (.inr c₀)) : ℝ)) * x (.inr (.inr c₀)) =
    ∑ w ∈ H.neighborFinset (.inr (.inr c₀)), x w at heq
  have hdeg : H.degree (.inr (.inr c₀)) = k := degree_deleteEdges_graphLk_inr_inr hE₀ c₀
  have hnb : H.neighborFinset (.inr (.inr c₀)) =
      insert (.inl 0) ((Finset.univ.erase c₀).map (lkXEmb k n)) := by
    ext w
    rcases w with y | z | c'
    · have hy : y = 0 := Subsingleton.elim y 0
      subst hy
      simp [H, show s(.inr (.inr c₀), .inl 0) ∉ E₀ from
        fun hm ↦ (mem_yzEdgesLk_iff.mp (hE₀ hm)).2 c₀ (Sym2.mem_mk_left _ _)]
    · simp [H]
    · simp [H, ne_comm, show s(.inr (.inr c₀), .inr (.inr c')) ∉ E₀ from
        fun hm ↦ (mem_yzEdgesLk_iff.mp (hE₀ hm)).2 c₀ (Sym2.mem_mk_left _ _)]
  have hnot_mem : (.inl 0 : ExtVertLk k n) ∉ (Finset.univ.erase c₀).map (lkXEmb k n) := by
    intro hm; obtain ⟨_, _, h⟩ := mem_map.mp hm; nomatch h
  rw [hdeg, hnb, sum_insert hnot_mem, sum_map] at heq
  simp only [lkXEmb_apply] at heq
  have hsum_er : (∑ c' ∈ Finset.univ.erase c₀, x (.inr (.inr c'))) ≤
      ((k : ℝ) - 1) * x (.inr (.inr c₀)) := by
    refine (sum_le_sum fun c' _ ↦ hc₀_max c' (mem_univ c')).trans ?_
    simp only [sum_const, card_erase_of_mem (mem_univ c₀), card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have h1 : (H.signlessLapSpectralRadius - 2 * (k : ℝ) + 1) * x (.inr (.inr c₀)) ≤ 1 := by
    linarith [hx_le (.inl 0)]
  have hle_c₀ : x (.inr (.inr c₀)) ≤ 1 / (lkQ0 k n - 2 * (k : ℝ) + 1) := by
    have hle_q : x (.inr (.inr c₀)) ≤ 1 / (H.signlessLapSpectralRadius - 2 * (k : ℝ) + 1) :=
      (le_div_iff₀' (by linarith)).mpr h1
    exact hle_q.trans (div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith))
  exact (hc₀_max c (mem_univ c)).trans hle_c₀

private lemma lk_eig_YZ_sum_ge {k n : ℕ} (hk : 2 ≤ k)
    (hn : k ^ 4 + k ^ 3 + 4 * k ^ 2 + k + 6 ≤ n) {E₀ : Finset (Sym2 (ExtVertLk k n))}
    {x : ExtVertLk k n → ℝ} (hx_pos : ∀ v, 0 < x v)
    (hx_X : ∀ c : Fin k, x (.inr (.inr c)) ≤ 1 / (lkQ0 k n - 2 * (k : ℝ) + 1))
    (hx_eig :
      ((graphLk k n).deleteEdges (E₀ : Set (Sym2 (ExtVertLk k n)))).signlessLapMatrix ℝ *ᵥ x =
        ((graphLk k n).deleteEdges
          (E₀ : Set (Sym2 (ExtVertLk k n)))).signlessLapSpectralRadius • x)
    {a_star : Fin 1 ⊕ Fin (n - k - 1)} (hv_star : x (threePartLeftEmb a_star) = 1) :
    ((graphLk k n).deleteEdges (E₀ : Set (Sym2 (ExtVertLk k n)))).signlessLapSpectralRadius -
        (n : ℝ) + 2 - (k : ℝ) / (lkQ0 k n - 2 * (k : ℝ) + 1) ≤
      ∑ b : Fin 1 ⊕ Fin (n - k - 1), x (threePartLeftEmb b) := by
  let H := (graphLk k n).deleteEdges (E₀ : Set (Sym2 (ExtVertLk k n)))
  have h2k_le : 2 * k + 2 ≤ n := lk_two_mul_add_two_le hk hn
  have heq := H.signlessLapMatrix_mulVec_eq_smul_sub_degree_apply hx_eig
    (threePartLeftEmb a_star)
  change (H.signlessLapSpectralRadius - (H.degree (threePartLeftEmb a_star) : ℝ)) *
    x (threePartLeftEmb a_star) = ∑ w ∈ H.neighborFinset (threePartLeftEmb a_star), x w at heq
  rw [hv_star, mul_one] at heq
  have hdeg_le : (H.degree (threePartLeftEmb a_star) : ℝ) ≤ (n : ℝ) - 1 := by
    have hlt := H.degree_lt_card_verts (threePartLeftEmb a_star)
    rw [card_extVertLk (by omega)] at hlt
    have hle_n : H.degree (threePartLeftEmb a_star) + 1 ≤ n := hlt
    have hcast : ((H.degree (threePartLeftEmb a_star) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hle_n
    push_cast at hcast; linarith
  have hsub : H.neighborFinset (threePartLeftEmb a_star) ⊆
      Finset.univ.erase (threePartLeftEmb a_star) :=
    fun w hw ↦ mem_erase.mpr
      ⟨(H.ne_of_adj ((H.mem_neighborFinset _ _).mp hw)).symm, mem_univ _⟩
  have h1 : ∑ w ∈ H.neighborFinset (threePartLeftEmb a_star), x w ≤
      ∑ w ∈ Finset.univ.erase (threePartLeftEmb a_star), x w :=
    sum_le_sum_of_subset_of_nonneg hsub fun w _ _ ↦ (hx_pos w).le
  have h2 : (∑ w ∈ Finset.univ.erase (threePartLeftEmb a_star), x w) =
      ((∑ b : Fin 1 ⊕ Fin (n - k - 1), x (threePartLeftEmb b)) - 1) +
        ∑ c : Fin k, x (.inr (.inr c)) := by
    have := sum_erase_add Finset.univ x (mem_univ (threePartLeftEmb a_star))
    rw [hv_star, sum_threePart] at this
    linarith
  have h3 : ∑ c : Fin k, x (.inr (.inr c)) ≤ (k : ℝ) / (lkQ0 k n - 2 * (k : ℝ) + 1) := by
    refine (sum_le_sum fun c _ ↦ hx_X c).trans ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
    exact le_rfl
  linarith

private lemma lk_eig_YZ_min_ge {k n : ℕ} (hk : 2 ≤ k)
    (hn : k ^ 4 + k ^ 3 + 4 * k ^ 2 + k + 6 ≤ n) {E₀ : Finset (Sym2 (ExtVertLk k n))}
    (hE₀_card : E₀.card = k ^ 2 / 4 + 1) {x : ExtVertLk k n → ℝ} (hx_pos : ∀ v, 0 < x v)
    (hx_le : ∀ v, x v ≤ 1)
    (hq : lkQ0 k n ≤
      ((graphLk k n).deleteEdges (E₀ : Set (Sym2 (ExtVertLk k n)))).signlessLapSpectralRadius)
    (hx_eig :
      ((graphLk k n).deleteEdges (E₀ : Set (Sym2 (ExtVertLk k n)))).signlessLapMatrix ℝ *ᵥ x =
        ((graphLk k n).deleteEdges
          (E₀ : Set (Sym2 (ExtVertLk k n)))).signlessLapSpectralRadius • x)
    (hS_ge :
      ((graphLk k n).deleteEdges (E₀ : Set (Sym2 (ExtVertLk k n)))).signlessLapSpectralRadius -
          (n : ℝ) + 2 - (k : ℝ) / (lkQ0 k n - 2 * (k : ℝ) + 1) ≤
        ∑ b : Fin 1 ⊕ Fin (n - k - 1), x (threePartLeftEmb b))
    (a : Fin 1 ⊕ Fin (n - k - 1)) :
    lkXmin k n ≤ x (threePartLeftEmb a) := by
  let H := (graphLk k n).deleteEdges (E₀ : Set (Sym2 (ExtVertLk k n)))
  have h2k_le : 2 * k + 2 ≤ n := lk_two_mul_add_two_le hk hn
  have hdenL_gt1 : 1 < lkQ0 k n - 2 * (k : ℝ) + 1 := lk_one_lt_den hk hn
  have hDL_pos : 0 < lkDL k n := lk_DL_pos hk hn
  have hs_hi : (E₀.card : ℝ) ≤ lkSHi k := by
    obtain ⟨_, hs_hi_nat⟩ := four_mul_div_four_add_one_bounds k
    have : ((4 * E₀.card : ℕ) : ℝ) ≤ ((k ^ 2 + 4 : ℕ) : ℝ) := by
      rw [hE₀_card]; exact_mod_cast hs_hi_nat
    push_cast at this
    dsimp [lkSHi]; linarith
  obtain ⟨hdeg_ge, hsum_ge⟩ := yz_degree_and_sum_lower_bound
    (M := graphLk k n) (fun a₁ b₁ hne ↦ (graphLk_adj_leftEmb a₁ b₁).mpr hne)
    E₀ (fun v ↦ (hx_pos v).le) hx_le a
  have hcard_AB : (Fintype.card (Fin 1 ⊕ Fin (n - k - 1)) : ℝ) = (n : ℝ) - (k : ℝ) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      show 1 + (n - k - 1) = n - k by omega, Nat.cast_sub (by omega)]
  rw [hcard_AB] at hdeg_ge
  have heq := H.signlessLapMatrix_mulVec_eq_smul_sub_degree_apply hx_eig (threePartLeftEmb a)
  change (H.signlessLapSpectralRadius - (H.degree (threePartLeftEmb a) : ℝ)) *
    x (threePartLeftEmb a) = ∑ w ∈ H.neighborFinset (threePartLeftEmb a), x w at heq
  have hxa_pos : 0 < x (threePartLeftEmb a) := hx_pos _
  have h1 : (H.signlessLapSpectralRadius - (H.degree (threePartLeftEmb a) : ℝ) + 1) *
      x (threePartLeftEmb a) ≥
      (∑ b : Fin 1 ⊕ Fin (n - k - 1), x (threePartLeftEmb b)) - (E₀.card : ℝ) := by linarith
  have h2 : (H.signlessLapSpectralRadius - (n : ℝ) + (k : ℝ) + 2 + (E₀.card : ℝ)) *
      x (threePartLeftEmb a) ≥
      (H.signlessLapSpectralRadius - (H.degree (threePartLeftEmb a) : ℝ) + 1) *
        x (threePartLeftEmb a) :=
    mul_le_mul_of_nonneg_right (by linarith) hxa_pos.le
  have hmul_q : (H.signlessLapSpectralRadius - lkQ0 k n) * x (threePartLeftEmb a) ≤
      H.signlessLapSpectralRadius - lkQ0 k n := by
    have hq_nn : 0 ≤ H.signlessLapSpectralRadius - lkQ0 k n := sub_nonneg.mpr hq
    simpa using mul_le_mul_of_nonneg_left (hx_le (threePartLeftEmb a)) hq_nn
  have h3 : (lkQ0 k n - (n : ℝ) + (k : ℝ) + 2 + (E₀.card : ℝ)) * x (threePartLeftEmb a) ≥
      lkQ0 k n - (n : ℝ) + 2 - (E₀.card : ℝ) - (k : ℝ) / (lkQ0 k n - 2 * (k : ℝ) + 1) := by
    linarith [h1, h2, hS_ge, hmul_q]
  have hmul_s : (E₀.card : ℝ) * x (threePartLeftEmb a) ≤ lkSHi k * x (threePartLeftEmb a) :=
    mul_le_mul_of_nonneg_right hs_hi hxa_pos.le
  have h4 : (lkQ0 k n - (n : ℝ) + (k : ℝ) + 2 + lkSHi k) * x (threePartLeftEmb a) ≥
      lkQ0 k n - (n : ℝ) + 2 - lkSHi k - (k : ℝ) / (lkQ0 k n - 2 * (k : ℝ) + 1) := by
    linarith [h3, hs_hi, hmul_s]
  dsimp [lkXmin]
  rw [div_le_iff₀ (mul_pos hDL_pos (by linarith))]
  have h5 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ 4 * (lkQ0 k n - 2 * (k : ℝ) + 1) by linarith)
  have hid_lhs : (lkQ0 k n - (n : ℝ) + 2 - lkSHi k - (k : ℝ) / (lkQ0 k n - 2 * (k : ℝ) + 1)) *
      (4 * (lkQ0 k n - 2 * (k : ℝ) + 1)) = lkNL k n := by
    calc (lkQ0 k n - (n : ℝ) + 2 - lkSHi k - (k : ℝ) / (lkQ0 k n - 2 * (k : ℝ) + 1)) *
          (4 * (lkQ0 k n - 2 * (k : ℝ) + 1))
        = 4 * ((lkQ0 k n - (n : ℝ) + 2 - lkSHi k) * (lkQ0 k n - 2 * (k : ℝ) + 1) -
            (k : ℝ) / (lkQ0 k n - 2 * (k : ℝ) + 1) * (lkQ0 k n - 2 * (k : ℝ) + 1)) := by ring
      _ = lkNL k n := by rw [div_mul_cancel₀ _ (by linarith)]; rfl
  have hid_rhs : (lkQ0 k n - (n : ℝ) + (k : ℝ) + 2 + lkSHi k) * x (threePartLeftEmb a) *
      (4 * (lkQ0 k n - 2 * (k : ℝ) + 1)) =
      x (threePartLeftEmb a) * (lkDL k n * (lkQ0 k n - 2 * (k : ℝ) + 1)) := by
    dsimp [lkDL]; ring
  linarith

private lemma lk_baseGraph_q0 {k n : ℕ} (hk : 1 ≤ k) (h2k : 2 * k + 2 ≤ n) :
    (baseGraphLk k n).signlessLapSpectralRadius = lkQ0 k n := by
  have : Nonempty (Fin 1 ⊕ Fin (n - k - 1)) := ⟨.inl 0⟩
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [(baseGraphLkIso k n).signlessLapSpectralRadius_eq, SimpleGraph.signlessLapSpectralRadius_sum,
    SimpleGraph.signlessLapSpectralRadius_top, SimpleGraph.signlessLapSpectralRadius_top]
  have hcard_AB : (Fintype.card (Fin 1 ⊕ Fin (n - k - 1)) : ℝ) = (n : ℝ) - (k : ℝ) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      show 1 + (n - k - 1) = n - k by omega, Nat.cast_sub (by omega)]
  rw [hcard_AB, Fintype.card_fin]
  have h2k_r : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * k ≤ n)
  rw [max_eq_left (by linarith)]
  rfl

private lemma lk_pt_quad {k n : ℕ} {E₀ : Finset (Sym2 (ExtVertLk k n))}
    (hE₀ : E₀ ⊆ yzEdgesLk k n) (x : ExtVertLk k n → ℝ) (i j : ExtVertLk k n) :
    (if ((graphLk k n).deleteEdges (E₀ : Set (Sym2 (ExtVertLk k n)))).Adj i j then
        (x i + x j) ^ 2 else 0) +
      (if s(i, j) ∈ E₀ then (x i + x j) ^ 2 else 0) =
    (if (baseGraphLk k n).Adj i j then (x i + x j) ^ 2 else 0) +
      (if isCrossLk i j = true then (x i + x j) ^ 2 else 0) := by
  rcases i with y₁ | z₁ | c₁ <;> rcases j with y₂ | z₂ | c₂
  · have hy : y₁ = y₂ := Subsingleton.elim y₁ y₂
    subst hy
    have hm : s((.inl y₁ : ExtVertLk k n), .inl y₁) ∉ E₀ := fun h ↦
      not_graphLk_adj_inl y₁ y₁ (mem_edgeFinset.mp (mem_yzEdgesLk_iff.mp (hE₀ h)).1)
    simp [isCrossLk, hm]
  · by_cases hm : s((.inl y₁ : ExtVertLk k n), .inr (.inl z₂)) ∈ E₀ <;>
      simp [isCrossLk, hm]
  · have hm : s((.inl y₁ : ExtVertLk k n), .inr (.inr c₂)) ∉ E₀ :=
      fun h ↦ (mem_yzEdgesLk_iff.mp (hE₀ h)).2 c₂ (Sym2.mem_mk_right _ _)
    simp [isCrossLk, hm]
  · by_cases hm : s((.inr (.inl z₁) : ExtVertLk k n), .inl y₂) ∈ E₀ <;>
      simp [isCrossLk, hm]
  · by_cases hm : s((.inr (.inl z₁) : ExtVertLk k n), .inr (.inl z₂)) ∈ E₀
    · have hadj : (graphLk k n).Adj (.inr (.inl z₁)) (.inr (.inl z₂)) :=
        mem_edgeFinset.mp (mem_yzEdgesLk_iff.mp (hE₀ hm)).1
      have hne : z₁ ≠ z₂ := graphLk_adj_inr_inl_inr_inl.mp hadj
      simp [isCrossLk, hm, hne]
    · simp [isCrossLk, hm]
  · have hm : s((.inr (.inl z₁) : ExtVertLk k n), .inr (.inr c₂)) ∉ E₀ :=
      fun h ↦ (mem_yzEdgesLk_iff.mp (hE₀ h)).2 c₂ (Sym2.mem_mk_right _ _)
    simp [isCrossLk, hm]
  · have hm : s((.inr (.inr c₁) : ExtVertLk k n), .inl y₂) ∉ E₀ :=
      fun h ↦ (mem_yzEdgesLk_iff.mp (hE₀ h)).2 c₁ (Sym2.mem_mk_left _ _)
    simp [isCrossLk, hm]
  · have hm : s((.inr (.inr c₁) : ExtVertLk k n), .inr (.inl z₂)) ∉ E₀ :=
      fun h ↦ (mem_yzEdgesLk_iff.mp (hE₀ h)).2 c₁ (Sym2.mem_mk_left _ _)
    simp [isCrossLk, hm]
  · have hm : s((.inr (.inr c₁) : ExtVertLk k n), .inr (.inr c₂)) ∉ E₀ :=
      fun h ↦ (mem_yzEdgesLk_iff.mp (hE₀ h)).2 c₁ (Sym2.mem_mk_left _ _)
    simp [isCrossLk, hm]

private lemma lk_quad_sum_le_cross {k n : ℕ} (hk : 2 ≤ k)
    (hn : k ^ 4 + k ^ 3 + 4 * k ^ 2 + k + 6 ≤ n) {E₀ : Finset (Sym2 (ExtVertLk k n))}
    (hE₀ : E₀ ⊆ yzEdgesLk k n) {x : ExtVertLk k n → ℝ}
    (hq : lkQ0 k n ≤
      ((graphLk k n).deleteEdges (E₀ : Set (Sym2 (ExtVertLk k n)))).signlessLapSpectralRadius)
    (hx_eig :
      ((graphLk k n).deleteEdges (E₀ : Set (Sym2 (ExtVertLk k n)))).signlessLapMatrix ℝ *ᵥ x =
        ((graphLk k n).deleteEdges
          (E₀ : Set (Sym2 (ExtVertLk k n)))).signlessLapSpectralRadius • x) :
    (∑ i : ExtVertLk k n, ∑ j : ExtVertLk k n, if s(i, j) ∈ E₀ then (x i + x j) ^ 2 else 0) ≤
      ∑ i : ExtVertLk k n, ∑ j : ExtVertLk k n,
        if isCrossLk i j = true then (x i + x j) ^ 2 else 0 := by
  let H := (graphLk k n).deleteEdges (E₀ : Set (Sym2 (ExtVertLk k n)))
  have h2k_le : 2 * k + 2 ≤ n := lk_two_mul_add_two_le hk hn
  have hBL_q : (baseGraphLk k n).signlessLapSpectralRadius = lkQ0 k n :=
    lk_baseGraph_q0 (by omega) h2k_le
  have hrayleigh : x ⬝ᵥ ((baseGraphLk k n).signlessLapMatrix ℝ *ᵥ x) ≤
      x ⬝ᵥ (H.signlessLapMatrix ℝ *ᵥ x) := by
    have hB_le := (baseGraphLk k n).signlessLapSpectralRadius_dotProduct_mulVec_le x
    rw [hBL_q] at hB_le
    have hxx_nn : 0 ≤ x ⬝ᵥ x := sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
    have hH_eq : x ⬝ᵥ (H.signlessLapMatrix ℝ *ᵥ x) = H.signlessLapSpectralRadius * (x ⬝ᵥ x) := by
      rw [hx_eig, dotProduct_smul, smul_eq_mul]
    nlinarith
  have htot : (∑ i, ∑ j, if H.Adj i j then (x i + x j) ^ 2 else 0) +
      (∑ i, ∑ j, if s(i, j) ∈ E₀ then (x i + x j) ^ 2 else 0) =
      (∑ i, ∑ j, if (baseGraphLk k n).Adj i j then (x i + x j) ^ 2 else 0) +
        (∑ i, ∑ j, if isCrossLk i j = true then (x i + x j) ^ 2 else 0) := by
    dsimp only [H]
    simp_rw [← sum_add_distrib, lk_pt_quad hE₀ x]
  have hH_dot := H.dotProduct_signlessLapMatrix_mulVec (R := ℝ) x
  have hB_dot := (baseGraphLk k n).dotProduct_signlessLapMatrix_mulVec (R := ℝ) x
  linarith

private lemma lk_cross_sum_le {k n : ℕ} (hk : 2 ≤ k)
    (hn : k ^ 4 + k ^ 3 + 4 * k ^ 2 + k + 6 ≤ n) {x : ExtVertLk k n → ℝ}
    (hx_pos : ∀ v, 0 < x v) (hx_le : ∀ v, x v ≤ 1)
    (hx_X : ∀ c : Fin k, x (.inr (.inr c)) ≤ 1 / (lkQ0 k n - 2 * (k : ℝ) + 1)) :
    (∑ i : ExtVertLk k n, ∑ j : ExtVertLk k n,
        if isCrossLk i j = true then (x i + x j) ^ 2 else 0) ≤
      2 * (k : ℝ) * ((lkQ0 k n - 2 * (k : ℝ) + 2) / (lkQ0 k n - 2 * (k : ℝ) + 1)) ^ 2 := by
  have hdenL_gt1 : 1 < lkQ0 k n - 2 * (k : ℝ) + 1 := lk_one_lt_den hk hn
  have hval : (∑ i : ExtVertLk k n, ∑ j : ExtVertLk k n,
      if isCrossLk i j = true then (x i + x j) ^ 2 else 0) =
      (∑ y : Fin 1, ∑ c : Fin k, (x (.inl y) + x (.inr (.inr c))) ^ 2) +
        (∑ c : Fin k, ∑ y : Fin 1, (x (.inr (.inr c)) + x (.inl y)) ^ 2) := by
    simp [Fintype.sum_sum_type, isCrossLk]
  have hterm : ∀ (y : Fin 1) (c : Fin k),
      (x (.inl y) + x (.inr (.inr c))) ^ 2 ≤
        ((lkQ0 k n - 2 * (k : ℝ) + 2) / (lkQ0 k n - 2 * (k : ℝ) + 1)) ^ 2 := by
    intro y c
    have hsum_eq : 1 + 1 / (lkQ0 k n - 2 * (k : ℝ) + 1) =
        (lkQ0 k n - 2 * (k : ℝ) + 2) / (lkQ0 k n - 2 * (k : ℝ) + 1) := by
      rw [one_add_div (by linarith)]
      congr 1; ring
    have h1 : x (.inl y) + x (.inr (.inr c)) ≤
        (lkQ0 k n - 2 * (k : ℝ) + 2) / (lkQ0 k n - 2 * (k : ℝ) + 1) := by
      linarith only [hx_le (.inl y), hx_X c, hsum_eq]
    have hnn : 0 ≤ x (.inl y) + x (.inr (.inr c)) := add_nonneg (hx_pos _).le (hx_pos _).le
    nlinarith only [h1, hnn]
  rw [hval]
  have hs1 : (∑ y : Fin 1, ∑ c : Fin k, (x (.inl y) + x (.inr (.inr c))) ^ 2) ≤
      (k : ℝ) * ((lkQ0 k n - 2 * (k : ℝ) + 2) / (lkQ0 k n - 2 * (k : ℝ) + 1)) ^ 2 := by
    refine (sum_le_sum fun y _ ↦ sum_le_sum fun c _ ↦ hterm y c).trans ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_one, one_mul,
      le_rfl]
  have hs2 : (∑ c : Fin k, ∑ y : Fin 1, (x (.inr (.inr c)) + x (.inl y)) ^ 2) =
      (∑ y : Fin 1, ∑ c : Fin k, (x (.inl y) + x (.inr (.inr c))) ^ 2) := by
    rw [sum_comm]; exact sum_congr rfl fun y _ ↦ sum_congr rfl fun c _ ↦ by ring
  linarith

private lemma lk_final_contradiction {k n : ℕ} (hk : 2 ≤ k)
    (hn : k ^ 4 + k ^ 3 + 4 * k ^ 2 + k + 6 ≤ n)
    (hclear : ((k : ℝ) ^ 2 + 3) * (lkNL k n) ^ 2 ≤
      (k : ℝ) * (lkQ0 k n - 2 * (k : ℝ) + 2) ^ 2 * (lkDL k n) ^ 2) :
    False := by
  obtain ⟨u, dn, hu, hdn, hk_u, hn_dn⟩ := exists_shift_deg4 hk hn
  have hNL_pos : 0 < lkNL k n := lk_NL_pos hk hn
  have hDL_pos : 0 < lkDL k n := lk_DL_pos hk hn
  have hdenL_gt1 : 1 < lkQ0 k n - 2 * (k : ℝ) + 1 := lk_one_lt_den hk hn
  have hlin_gt : 2 * (lkQ0 k n - 2 * (k : ℝ) + 2) * lkDL k n < 3 * lkNL k n := by
    have hid : 3 * lkNL k n - 2 * (lkQ0 k n - 2 * (k : ℝ) + 2) * lkDL k n =
        8 * dn ^ 2 + 16 * dn * u ^ 4 + 144 * dn * u ^ 3 + 534 * dn * u ^ 2 + 888 * dn * u +
        580 * dn + 8 * u ^ 8 + 144 * u ^ 7 + 1182 * u ^ 6 + 5694 * u ^ 5 + 17480 * u ^ 4 +
        34822 * u ^ 3 + 43827 * u ^ 2 + 31756 * u + 10032 := by
      dsimp [lkNL, lkDL, lkSHi, lkQ0]; rw [hn_dn, hk_u]; ring
    linarith [show 0 < 8 * dn ^ 2 + 16 * dn * u ^ 4 + 144 * dn * u ^ 3 + 534 * dn * u ^ 2 +
      888 * dn * u + 580 * dn + 8 * u ^ 8 + 144 * u ^ 7 + 1182 * u ^ 6 + 5694 * u ^ 5 +
      17480 * u ^ 4 + 34822 * u ^ 3 + 43827 * u ^ 2 + 31756 * u + 10032 by positivity]
  have hsq_gt : 4 * (lkQ0 k n - 2 * (k : ℝ) + 2) ^ 2 * (lkDL k n) ^ 2 < 9 * (lkNL k n) ^ 2 := by
    have hnn_lhs : 0 ≤ 2 * (lkQ0 k n - 2 * (k : ℝ) + 2) * lkDL k n :=
      mul_nonneg (by linarith) hDL_pos.le
    nlinarith [mul_lt_mul_of_pos_left hlin_gt (by linarith : 0 < 3 * lkNL k n),
      mul_le_mul_of_nonneg_right hlin_gt.le hnn_lhs]
  have hk_pos : 0 < (k : ℝ) := by rw [hk_u]; positivity
  have hk_quad : 9 * (k : ℝ) < 4 * ((k : ℝ) ^ 2 + 3) := by
    have hid : 4 * ((k : ℝ) ^ 2 + 3) - 9 * (k : ℝ) = (2 * (k : ℝ) - 3) ^ 2 + 3 * (k : ℝ) + 3 := by
      ring
    nlinarith [sq_nonneg (2 * (k : ℝ) - 3)]
  nlinarith [mul_lt_mul_of_pos_left hsq_gt hk_pos,
    mul_lt_mul_of_pos_right hk_quad (sq_pos_of_pos hNL_pos)]

private lemma connected_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (hG : G.Connected) : H.Connected := by
  have : Nonempty W := hG.nonempty.map f
  refine ⟨fun u v ↦ ?_⟩
  simpa using (hG (f.symm u) (f.symm v)).map f.toHom

/-- Deleting `k ^ 2 / 4 + 1` edges from the $K_1 \vee K_{n - k - 1}$ part of `graphLk k n` yields
a graph whose signless Laplacian spectral radius is strictly below `2 * (n - k - 1)` whenever it is
connected and `n ≥ k ^ 4 + k ^ 3 + 4 * k ^ 2 + k + 6` (`1 < k`). -/
theorem not_signlessLap_bound_graphLk_of_card_eq {k n : ℕ} (hk : 1 < k)
    (hn : k ^ 4 + k ^ 3 + 4 * k ^ 2 + k + 6 ≤ n) {E₀ : Finset (Sym2 (ExtVertLk k n))}
    (hE₀ : E₀ ⊆ yzEdgesLk k n) (hE₀_card : E₀.card = k ^ 2 / 4 + 1)
    (hH_conn : ((graphLk k n).deleteEdges (E₀ : Set (Sym2 (ExtVertLk k n)))).Connected)
    (hq : 2 * ((n : ℝ) - (k : ℝ) - 1) ≤
      ((graphLk k n).deleteEdges (E₀ : Set (Sym2 (ExtVertLk k n)))).signlessLapSpectralRadius) :
    False := by
  have hk2 : 2 ≤ k := hk
  have hq0 : lkQ0 k n ≤
      ((graphLk k n).deleteEdges (E₀ : Set (Sym2 (ExtVertLk k n)))).signlessLapSpectralRadius :=
    hq
  have hdenL_gt1 : 1 < lkQ0 k n - 2 * (k : ℝ) + 1 := lk_one_lt_den hk2 hn
  obtain ⟨x, hx_pos, hx_le, ⟨v_star, hv_star⟩, hx_eig⟩ :=
    hH_conn.exists_max_one_pos_eigenvector_signlessLapSpectralRadius
  have hx_X : ∀ c : Fin k, x (.inr (.inr c)) ≤ 1 / (lkQ0 k n - 2 * (k : ℝ) + 1) :=
    lk_eig_X_le hk2 hn hE₀ hx_le hq0 hx_eig
  have hv_star_YZ : ∃ a_star : Fin 1 ⊕ Fin (n - k - 1), v_star = threePartLeftEmb a_star := by
    rcases v_star with y | z | c
    · exact ⟨.inl y, (threePartLeftEmb_inl y).symm⟩
    · exact ⟨.inr z, (threePartLeftEmb_inr z).symm⟩
    · have hlt1 : 1 / (lkQ0 k n - 2 * (k : ℝ) + 1) < 1 := (div_lt_one (by linarith)).mpr hdenL_gt1
      linarith [hx_X c]
  obtain ⟨a_star, rfl⟩ := hv_star_YZ
  have hS_ge := lk_eig_YZ_sum_ge hk2 hn hx_pos hx_X hx_eig hv_star
  have hx_YZ : ∀ a : Fin 1 ⊕ Fin (n - k - 1), lkXmin k n ≤ x (threePartLeftEmb a) :=
    lk_eig_YZ_min_ge hk2 hn hE₀_card hx_pos hx_le hq0 hx_eig hS_ge
  have hNL_pos : 0 < lkNL k n := lk_NL_pos hk2 hn
  have hDL_pos : 0 < lkDL k n := lk_DL_pos hk2 hn
  have hxmin_pos : 0 < lkXmin k n := div_pos hNL_pos (mul_pos hDL_pos (by linarith))
  have hsum_quad := lk_quad_sum_le_cross hk2 hn hE₀ hq0 hx_eig
  have hadd_ub := lk_cross_sum_le hk2 hn hx_pos hx_le hx_X
  have hdel_lb := two_mul_card_mul_four_sq_le_sum_deleted
    (M := graphLk k n) (E₀ := E₀)
    (fun e he ↦ ⟨mem_edgeFinset.mp (mem_yzEdgesLk_iff.mp (hE₀ he)).1,
      (mem_yzEdgesLk_iff.mp (hE₀ he)).2⟩)
    hxmin_pos.le hx_YZ
  obtain ⟨hs_lo_nat, _⟩ := four_mul_div_four_add_one_bounds k
  have hs_lo : (k : ℝ) ^ 2 + 3 ≤ 4 * (E₀.card : ℝ) := by
    have : ((k ^ 2 + 3 : ℕ) : ℝ) ≤ ((4 * E₀.card : ℕ) : ℝ) := by
      rw [hE₀_card]; exact_mod_cast hs_lo_nat
    push_cast at this; exact this
  have hcomb : ((k : ℝ) ^ 2 + 3) * (lkXmin k n) ^ 2 ≤
      (k : ℝ) * ((lkQ0 k n - 2 * (k : ℝ) + 2) / (lkQ0 k n - 2 * (k : ℝ) + 1)) ^ 2 := by
    have : ((k : ℝ) ^ 2 + 3) * (lkXmin k n) ^ 2 ≤ 4 * (E₀.card : ℝ) * (lkXmin k n) ^ 2 :=
      mul_le_mul_of_nonneg_right hs_lo (sq_nonneg _)
    linarith
  have hpos_den : 0 < (lkDL k n * (lkQ0 k n - 2 * (k : ℝ) + 1)) ^ 2 :=
    sq_pos_of_pos (mul_pos hDL_pos (by linarith))
  have hm := mul_le_mul_of_nonneg_right hcomb hpos_den.le
  have hlhs : ((k : ℝ) ^ 2 + 3) * (lkXmin k n) ^ 2 *
      (lkDL k n * (lkQ0 k n - 2 * (k : ℝ) + 1)) ^ 2 = ((k : ℝ) ^ 2 + 3) * (lkNL k n) ^ 2 := by
    have hxm : lkXmin k n * (lkDL k n * (lkQ0 k n - 2 * (k : ℝ) + 1)) = lkNL k n :=
      div_mul_cancel₀ (lkNL k n) (mul_pos hDL_pos (by linarith)).ne'
    calc ((k : ℝ) ^ 2 + 3) * (lkXmin k n) ^ 2 *
          (lkDL k n * (lkQ0 k n - 2 * (k : ℝ) + 1)) ^ 2
        = ((k : ℝ) ^ 2 + 3) * (lkXmin k n * (lkDL k n * (lkQ0 k n - 2 * (k : ℝ) + 1))) ^ 2 := by
            ring
      _ = ((k : ℝ) ^ 2 + 3) * (lkNL k n) ^ 2 := by rw [hxm]
  have hrhs : (k : ℝ) * ((lkQ0 k n - 2 * (k : ℝ) + 2) / (lkQ0 k n - 2 * (k : ℝ) + 1)) ^ 2 *
      (lkDL k n * (lkQ0 k n - 2 * (k : ℝ) + 1)) ^ 2 =
      (k : ℝ) * (lkQ0 k n - 2 * (k : ℝ) + 2) ^ 2 * (lkDL k n) ^ 2 := by
    have hq_cancel : (lkQ0 k n - 2 * (k : ℝ) + 2) / (lkQ0 k n - 2 * (k : ℝ) + 1) *
        (lkQ0 k n - 2 * (k : ℝ) + 1) = lkQ0 k n - 2 * (k : ℝ) + 2 :=
      div_mul_cancel₀ _ (by linarith)
    calc (k : ℝ) * ((lkQ0 k n - 2 * (k : ℝ) + 2) / (lkQ0 k n - 2 * (k : ℝ) + 1)) ^ 2 *
          (lkDL k n * (lkQ0 k n - 2 * (k : ℝ) + 1)) ^ 2
        = (k : ℝ) * ((lkQ0 k n - 2 * (k : ℝ) + 2) / (lkQ0 k n - 2 * (k : ℝ) + 1) *
            (lkQ0 k n - 2 * (k : ℝ) + 1)) ^ 2 * (lkDL k n) ^ 2 := by ring
      _ = (k : ℝ) * (lkQ0 k n - 2 * (k : ℝ) + 2) ^ 2 * (lkDL k n) ^ 2 := by rw [hq_cancel]
  exact lk_final_contradiction hk2 hn (by linarith)

/-- Signless Laplacian spectral radius sufficient condition for Hamiltonicity of connected finite
graphs with fixed minimum degree, up to the extremal edge-deletion families $\mathcal{M}_1(n, k)$
and $\mathcal{L}_1(n, k)$. -/
theorem th13 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n k : ℕ} (hk : 1 < k) (hn : k ^ 4 + k ^ 3 + 4 * k ^ 2 + k + 6 ≤ n)
    (hG : G.Connected) (hcard : Fintype.card V = n) (hmin : k ≤ G.minDegree)
    (hq : 2 * ((n : ℝ) - (k : ℝ) - 1) ≤ G.signlessLapSpectralRadius) :
    G.IsHamiltonian ∨ InFamilyM1 n k G ∨ InFamilyL1 n k G := by
  by_cases hham : G.IsHamiltonian
  · exact .inl hham
  right
  have hk2 : 2 ≤ k := hk
  have hn_cube : k ^ 3 + k + 4 ≤ n := by omega
  have h2k_le : 2 * k + 2 ≤ n := lk_two_mul_add_two_le hk2 hn
  have hdas := G.signlessLapSpectralRadius_le_two_mul_card_edgeFinset_div_card_sub_one_add
    (by omega : 2 ≤ Fintype.card V)
  rw [hcard] at hdas
  have hn1_pos : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    linarith
  have hedge_real : ((n : ℝ) - 2 * (k : ℝ)) * ((n : ℝ) - 1) ≤ 2 * (G.edgeFinset.card : ℝ) :=
    (le_div_iff₀ hn1_pos).mp (by linarith)
  have hedge_nat : (n - 2 * k) * (n - 1) ≤ 2 * G.edgeFinset.card := by
    have hcast : (((n - 2 * k) * (n - 1) : ℕ) : ℝ) =
        ((n : ℝ) - 2 * (k : ℝ)) * ((n : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_sub (by omega), Nat.cast_one]
    exact_mod_cast hcast.trans_le hedge_real
  have hgap : (n - k) * (n - k - 1) + 2 * k ^ 2 < (n - 2 * k) * (n - 1) + (n - 2 * k - 1) := by
    zify [(by omega : 2 * k ≤ n), (by omega : 1 ≤ n), (by omega : 1 ≤ n - 2 * k),
      (by omega : k ≤ n), (by omega : 1 ≤ n - k)]
    have hdiff : ((n : ℤ) - 2 * k) * (n - 1) + (n - 2 * k - 1) -
        (((n : ℤ) - k) * (n - k - 1) + 2 * k ^ 2) = n - 3 * k ^ 2 - k - 1 := by ring
    have hn_z : (k : ℤ) ^ 4 + k ^ 3 + 4 * k ^ 2 + k + 6 ≤ n := by exact_mod_cast hn
    have : 0 ≤ (k : ℤ) ^ 4 + k ^ 3 + k ^ 2 := by positivity
    linarith
  classical
  rcases exists_iso_deleteEdges_graphMk_or_graphLk hk2 hn_cube hcard hmin hham (by omega) with
    ⟨E', hE', ⟨f⟩⟩ | ⟨E', hE', ⟨f⟩⟩
  · by_cases hle : E'.card ≤ k ^ 2 / 4
    · exact .inl (inFamilyM1_iff.mpr ⟨E', hE', hle, ⟨f⟩⟩)
    · obtain ⟨E₀, hE₀_sub, hE₀_card⟩ := exists_subset_card_eq (by omega : k ^ 2 / 4 + 1 ≤ E'.card)
      let H := (graphMk k n).deleteEdges (E₀ : Set (Sym2 (ExtVertMk k n)))
      have hsub : (graphMk k n).deleteEdges (E' : Set (Sym2 (ExtVertMk k n))) ≤ H :=
        SimpleGraph.deleteEdges_anti (Finset.coe_subset.mpr hE₀_sub)
      have hH_conn : H.Connected := (connected_of_iso f hG).mono hsub
      have hqH : 2 * ((n : ℝ) - (k : ℝ) - 1) ≤ H.signlessLapSpectralRadius :=
        hq.trans (f.signlessLapSpectralRadius_eq.trans_le (signlessLapSpectralRadius_mono hsub))
      exact (not_signlessLap_bound_graphMk_of_card_eq hk hn (hE₀_sub.trans hE') hE₀_card
        hH_conn hqH).elim
  · by_cases hle : E'.card ≤ k ^ 2 / 4
    · exact .inr (inFamilyL1_iff.mpr ⟨E', hE', hle, ⟨f⟩⟩)
    · obtain ⟨E₀, hE₀_sub, hE₀_card⟩ := exists_subset_card_eq (by omega : k ^ 2 / 4 + 1 ≤ E'.card)
      let H := (graphLk k n).deleteEdges (E₀ : Set (Sym2 (ExtVertLk k n)))
      have hsub : (graphLk k n).deleteEdges (E' : Set (Sym2 (ExtVertLk k n))) ≤ H :=
        SimpleGraph.deleteEdges_anti (Finset.coe_subset.mpr hE₀_sub)
      have hH_conn : H.Connected := (connected_of_iso f hG).mono hsub
      have hqH : 2 * ((n : ℝ) - (k : ℝ) - 1) ≤ H.signlessLapSpectralRadius :=
        hq.trans (f.signlessLapSpectralRadius_eq.trans_le (signlessLapSpectralRadius_mono hsub))
      exact (not_signlessLap_bound_graphLk_of_card_eq hk hn (hE₀_sub.trans hE') hE₀_card
        hH_conn hqH).elim

end SignlessLaplacianHamiltonicity

end Papers.arxiv_2109_07656
