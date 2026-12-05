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
import Papers.arxiv_2109_07656.ThreePartHelpers
import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacianEigenvector
import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacianPerron
import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacianSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signless Laplacian Spectral Exclusion for $M_k(n)$ Edge Deletions

This module proves the signless Laplacian spectral exclusion bound on the extremal graph
$M_k(n) = K_k \vee (K_{n - 2k} \cup \overline{K_k})$ after deleting $\lfloor k^2 / 4 \rfloor + 1$
edges inside $K_k \vee K_{n - 2k}$, supporting Theorem 1.3 (`th13`, ``,
`main.tex:187-194`, Li–Liu–Peng 2018) of Zhang, Feng, Liu, and Zhang ("The $Q$-index and
connectivity of graphs", `arXiv:2109.07656v1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2109_07656

open SimpleGraph Finset
open scoped Matrix

section SignlessExclusionMk

private def baseGraphMk (k n : ℕ) : SimpleGraph (ExtVertMk k n) :=
  (((⊤ : SimpleGraph (Fin k ⊕ Fin (n - 2 * k))) ⊕g (⊥ : SimpleGraph (Fin k)))).comap
    (Equiv.sumAssoc _ _ _).symm

@[simp]
private lemma baseGraphMk_adj {k n : ℕ} {u v : ExtVertMk k n} :
    (baseGraphMk k n).Adj u v ↔
      (((⊤ : SimpleGraph (Fin k ⊕ Fin (n - 2 * k))) ⊕g (⊥ : SimpleGraph (Fin k)))).Adj
        ((Equiv.sumAssoc _ _ _).symm u) ((Equiv.sumAssoc _ _ _).symm v) := Iff.rfl

private instance instDecidableRelBaseGraphMk (k n : ℕ) :
    DecidableRel (baseGraphMk k n).Adj :=
  fun u v ↦ decidable_of_iff
    ((((⊤ : SimpleGraph (Fin k ⊕ Fin (n - 2 * k))) ⊕g (⊥ : SimpleGraph (Fin k)))).Adj
      ((Equiv.sumAssoc _ _ _).symm u) ((Equiv.sumAssoc _ _ _).symm v)) Iff.rfl

private def baseGraphMkIso (k n : ℕ) :
    baseGraphMk k n ≃g
      ((⊤ : SimpleGraph (Fin k ⊕ Fin (n - 2 * k))) ⊕g (⊥ : SimpleGraph (Fin k))) where
  toEquiv := (Equiv.sumAssoc _ _ _).symm
  map_rel_iff' := Iff.rfl

private def isCrossMk {k n : ℕ} : ExtVertMk k n → ExtVertMk k n → Bool
  | .inl _, .inr (.inr _) => true
  | .inr (.inr _), .inl _ => true
  | _, _ => false

private noncomputable def mkSHi (k : ℕ) : ℝ := ((k : ℝ) ^ 2 + 4) / 4

private noncomputable def mkQ0 (k n : ℕ) : ℝ := 2 * ((n : ℝ) - (k : ℝ) - 1)

private noncomputable def mkNM (k n : ℕ) : ℝ :=
  4 * ((mkQ0 k n - (n : ℝ) + 2 - mkSHi k) * (mkQ0 k n - (k : ℝ)) - (k : ℝ) ^ 2)

private noncomputable def mkDM (k n : ℕ) : ℝ :=
  4 * (mkQ0 k n - (n : ℝ) + (k : ℝ) + 2 + mkSHi k)

private noncomputable def mkXmin (k n : ℕ) : ℝ :=
  mkNM k n / (mkDM k n * (mkQ0 k n - (k : ℝ)))

private lemma mk_two_mul_add_two_le {k n : ℕ} (hk : 2 ≤ k)
    (hn : k ^ 4 + k ^ 3 + 4 * k ^ 2 + k + 6 ≤ n) : 2 * k + 2 ≤ n := by
  have : 2 * k ≤ k * (k * k) := by nlinarith
  have : 2 * k ≤ k ^ 3 := by linarith [show k * (k * k) = k ^ 3 by ring]
  omega

private lemma mk_k_lt_q0_sub_k {k n : ℕ} (hk : 2 ≤ k)
    (hn : k ^ 4 + k ^ 3 + 4 * k ^ 2 + k + 6 ≤ n) :
    (k : ℝ) < mkQ0 k n - (k : ℝ) := by
  obtain ⟨u, dn, hu, hdn, hk_u, hn_dn⟩ := exists_shift_deg4 hk hn
  have hid : mkQ0 k n - 2 * (k : ℝ) =
      2 * dn + 2 * u ^ 4 + 18 * u ^ 3 + 68 * u ^ 2 + 118 * u + 86 := by
    dsimp [mkQ0]; rw [hn_dn, hk_u]; ring
  linarith [show 0 < 2 * dn + 2 * u ^ 4 + 18 * u ^ 3 + 68 * u ^ 2 + 118 * u + 86 by positivity]

private lemma mk_NM_pos {k n : ℕ} (hk : 2 ≤ k)
    (hn : k ^ 4 + k ^ 3 + 4 * k ^ 2 + k + 6 ≤ n) : 0 < mkNM k n := by
  obtain ⟨u, dn, hu, hdn, hk_u, hn_dn⟩ := exists_shift_deg4 hk hn
  have hid : mkNM k n = 8 * dn ^ 2 + 16 * dn * u ^ 4 + 144 * dn * u ^ 3 + 542 * dn * u ^ 2 +
      940 * dn * u + 688 * dn + 8 * u ^ 8 + 144 * u ^ 7 + 1190 * u ^ 6 + 5818 * u ^ 5 +
      18328 * u ^ 4 + 38033 * u ^ 3 + 50908 * u ^ 2 + 40392 * u + 14768 := by
    dsimp [mkNM, mkSHi, mkQ0]; rw [hn_dn, hk_u]; ring
  rw [hid]; positivity

private lemma mk_DM_pos {k n : ℕ} (hk : 2 ≤ k)
    (hn : k ^ 4 + k ^ 3 + 4 * k ^ 2 + k + 6 ≤ n) : 0 < mkDM k n := by
  obtain ⟨u, dn, hu, hdn, hk_u, hn_dn⟩ := exists_shift_deg4 hk hn
  have hid : mkDM k n = 4 * dn + 4 * u ^ 4 + 36 * u ^ 3 + 137 * u ^ 2 + 244 * u + 192 := by
    dsimp [mkDM, mkSHi, mkQ0]; rw [hn_dn, hk_u]; ring
  rw [hid]; positivity

private lemma mk_eig_X_le {k n : ℕ} (hk : 2 ≤ k)
    (hn : k ^ 4 + k ^ 3 + 4 * k ^ 2 + k + 6 ≤ n) {E₀ : Finset (Sym2 (ExtVertMk k n))}
    (hE₀ : E₀ ⊆ yzEdgesMk k n) {x : ExtVertMk k n → ℝ} (hx_le : ∀ v, x v ≤ 1)
    (hq : mkQ0 k n ≤
      ((graphMk k n).deleteEdges (E₀ : Set (Sym2 (ExtVertMk k n)))).signlessLapSpectralRadius)
    (hx_eig :
      ((graphMk k n).deleteEdges (E₀ : Set (Sym2 (ExtVertMk k n)))).signlessLapMatrix ℝ *ᵥ x =
        ((graphMk k n).deleteEdges
          (E₀ : Set (Sym2 (ExtVertMk k n)))).signlessLapSpectralRadius • x)
    (c : Fin k) :
    x (.inr (.inr c)) ≤ (k : ℝ) / (mkQ0 k n - (k : ℝ)) := by
  let H := (graphMk k n).deleteEdges (E₀ : Set (Sym2 (ExtVertMk k n)))
  have hq₀k_pos : (k : ℝ) < mkQ0 k n - (k : ℝ) := mk_k_lt_q0_sub_k hk hn
  have hk_pos : (0 : ℝ) < k := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hqk_pos : 0 < H.signlessLapSpectralRadius - (k : ℝ) := by linarith
  have heq := H.signlessLapMatrix_mulVec_eq_smul_sub_degree_apply hx_eig (.inr (.inr c))
  change (H.signlessLapSpectralRadius - (H.degree (.inr (.inr c)) : ℝ)) * x (.inr (.inr c)) =
    ∑ w ∈ H.neighborFinset (.inr (.inr c)), x w at heq
  have hdeg : H.degree (.inr (.inr c)) = k := degree_deleteEdges_graphMk_inr_inr hE₀ c
  have hnb : H.neighborFinset (.inr (.inr c)) = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext w
    rcases w with y | z | c'
    · simp [H, show s(.inr (.inr c), .inl y) ∉ E₀ from
        fun hm ↦ (mem_yzEdgesMk_iff.mp (hE₀ hm)).2 c (Sym2.mem_mk_left _ _)]
    · simp [H]
    · simp [H]
  rw [hdeg, hnb, sum_map] at heq
  change (H.signlessLapSpectralRadius - (k : ℝ)) * x (.inr (.inr c)) =
    ∑ y : Fin k, x (.inl y) at heq
  have hsum_le : ∑ y : Fin k, x (.inl y) ≤ (k : ℝ) :=
    (sum_le_sum fun y _ ↦ hx_le (.inl y)).trans (by simp)
  have hle1 : x (.inr (.inr c)) ≤ (k : ℝ) / (H.signlessLapSpectralRadius - (k : ℝ)) :=
    (le_div_iff₀' hqk_pos).mpr (by linarith)
  exact hle1.trans (div_le_div_of_nonneg_left hk_pos.le (by linarith) (by linarith))

private lemma mk_eig_YZ_sum_ge {k n : ℕ} (hk : 2 ≤ k)
    (hn : k ^ 4 + k ^ 3 + 4 * k ^ 2 + k + 6 ≤ n) {E₀ : Finset (Sym2 (ExtVertMk k n))}
    {x : ExtVertMk k n → ℝ} (hx_pos : ∀ v, 0 < x v)
    (hx_X : ∀ c : Fin k, x (.inr (.inr c)) ≤ (k : ℝ) / (mkQ0 k n - (k : ℝ)))
    (hx_eig :
      ((graphMk k n).deleteEdges (E₀ : Set (Sym2 (ExtVertMk k n)))).signlessLapMatrix ℝ *ᵥ x =
        ((graphMk k n).deleteEdges
          (E₀ : Set (Sym2 (ExtVertMk k n)))).signlessLapSpectralRadius • x)
    {a_star : Fin k ⊕ Fin (n - 2 * k)} (hv_star : x (threePartLeftEmb a_star) = 1) :
    ((graphMk k n).deleteEdges (E₀ : Set (Sym2 (ExtVertMk k n)))).signlessLapSpectralRadius -
        (n : ℝ) + 2 - (k : ℝ) ^ 2 / (mkQ0 k n - (k : ℝ)) ≤
      ∑ b : Fin k ⊕ Fin (n - 2 * k), x (threePartLeftEmb b) := by
  let H := (graphMk k n).deleteEdges (E₀ : Set (Sym2 (ExtVertMk k n)))
  have h2k_le : 2 * k + 2 ≤ n := mk_two_mul_add_two_le hk hn
  have heq := H.signlessLapMatrix_mulVec_eq_smul_sub_degree_apply hx_eig
    (threePartLeftEmb a_star)
  change (H.signlessLapSpectralRadius - (H.degree (threePartLeftEmb a_star) : ℝ)) *
    x (threePartLeftEmb a_star) = ∑ w ∈ H.neighborFinset (threePartLeftEmb a_star), x w at heq
  rw [hv_star, mul_one] at heq
  have hdeg_le : (H.degree (threePartLeftEmb a_star) : ℝ) ≤ (n : ℝ) - 1 := by
    have hlt := H.degree_lt_card_verts (threePartLeftEmb a_star)
    rw [card_extVertMk (by omega)] at hlt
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
      ((∑ b : Fin k ⊕ Fin (n - 2 * k), x (threePartLeftEmb b)) - 1) +
        ∑ c : Fin k, x (.inr (.inr c)) := by
    have := sum_erase_add Finset.univ x (mem_univ (threePartLeftEmb a_star))
    rw [hv_star, sum_threePart] at this
    linarith
  have h3 : ∑ c : Fin k, x (.inr (.inr c)) ≤ (k : ℝ) ^ 2 / (mkQ0 k n - (k : ℝ)) := by
    refine (sum_le_sum fun c _ ↦ hx_X c).trans ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring_nf; exact le_rfl
  linarith

private lemma mk_eig_YZ_min_ge {k n : ℕ} (hk : 2 ≤ k)
    (hn : k ^ 4 + k ^ 3 + 4 * k ^ 2 + k + 6 ≤ n) {E₀ : Finset (Sym2 (ExtVertMk k n))}
    (hE₀_card : E₀.card = k ^ 2 / 4 + 1) {x : ExtVertMk k n → ℝ} (hx_pos : ∀ v, 0 < x v)
    (hx_le : ∀ v, x v ≤ 1)
    (hq : mkQ0 k n ≤
      ((graphMk k n).deleteEdges (E₀ : Set (Sym2 (ExtVertMk k n)))).signlessLapSpectralRadius)
    (hx_eig :
      ((graphMk k n).deleteEdges (E₀ : Set (Sym2 (ExtVertMk k n)))).signlessLapMatrix ℝ *ᵥ x =
        ((graphMk k n).deleteEdges
          (E₀ : Set (Sym2 (ExtVertMk k n)))).signlessLapSpectralRadius • x)
    (hS_ge :
      ((graphMk k n).deleteEdges (E₀ : Set (Sym2 (ExtVertMk k n)))).signlessLapSpectralRadius -
          (n : ℝ) + 2 - (k : ℝ) ^ 2 / (mkQ0 k n - (k : ℝ)) ≤
        ∑ b : Fin k ⊕ Fin (n - 2 * k), x (threePartLeftEmb b))
    (a : Fin k ⊕ Fin (n - 2 * k)) :
    mkXmin k n ≤ x (threePartLeftEmb a) := by
  let H := (graphMk k n).deleteEdges (E₀ : Set (Sym2 (ExtVertMk k n)))
  have h2k_le : 2 * k + 2 ≤ n := mk_two_mul_add_two_le hk hn
  have hq₀k_pos : (k : ℝ) < mkQ0 k n - (k : ℝ) := mk_k_lt_q0_sub_k hk hn
  have hk_pos : (0 : ℝ) < k := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hDM_pos : 0 < mkDM k n := mk_DM_pos hk hn
  have hs_hi : (E₀.card : ℝ) ≤ mkSHi k := by
    obtain ⟨_, hs_hi_nat⟩ := four_mul_div_four_add_one_bounds k
    have : ((4 * E₀.card : ℕ) : ℝ) ≤ ((k ^ 2 + 4 : ℕ) : ℝ) := by
      rw [hE₀_card]; exact_mod_cast hs_hi_nat
    push_cast at this
    dsimp [mkSHi]; linarith
  obtain ⟨hdeg_ge, hsum_ge⟩ := yz_degree_and_sum_lower_bound
    (M := graphMk k n) (fun a₁ b₁ hne ↦ (graphMk_adj_leftEmb a₁ b₁).mpr hne)
    E₀ (fun v ↦ (hx_pos v).le) hx_le a
  have hcard_AB : (Fintype.card (Fin k ⊕ Fin (n - 2 * k)) : ℝ) = (n : ℝ) - (k : ℝ) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      show k + (n - 2 * k) = n - k by omega, Nat.cast_sub (by omega)]
  rw [hcard_AB] at hdeg_ge
  have heq := H.signlessLapMatrix_mulVec_eq_smul_sub_degree_apply hx_eig (threePartLeftEmb a)
  change (H.signlessLapSpectralRadius - (H.degree (threePartLeftEmb a) : ℝ)) *
    x (threePartLeftEmb a) = ∑ w ∈ H.neighborFinset (threePartLeftEmb a), x w at heq
  have hxa_pos : 0 < x (threePartLeftEmb a) := hx_pos _
  have h1 : (H.signlessLapSpectralRadius - (H.degree (threePartLeftEmb a) : ℝ) + 1) *
      x (threePartLeftEmb a) ≥
      (∑ b : Fin k ⊕ Fin (n - 2 * k), x (threePartLeftEmb b)) - (E₀.card : ℝ) := by linarith
  have h2 : (H.signlessLapSpectralRadius - (n : ℝ) + (k : ℝ) + 2 + (E₀.card : ℝ)) *
      x (threePartLeftEmb a) ≥
      (H.signlessLapSpectralRadius - (H.degree (threePartLeftEmb a) : ℝ) + 1) *
        x (threePartLeftEmb a) :=
    mul_le_mul_of_nonneg_right (by linarith) hxa_pos.le
  have hmul_q : (H.signlessLapSpectralRadius - mkQ0 k n) * x (threePartLeftEmb a) ≤
      H.signlessLapSpectralRadius - mkQ0 k n := by
    have hq_nn : 0 ≤ H.signlessLapSpectralRadius - mkQ0 k n := sub_nonneg.mpr hq
    simpa using mul_le_mul_of_nonneg_left (hx_le (threePartLeftEmb a)) hq_nn
  have h3 : (mkQ0 k n - (n : ℝ) + (k : ℝ) + 2 + (E₀.card : ℝ)) * x (threePartLeftEmb a) ≥
      mkQ0 k n - (n : ℝ) + 2 - (E₀.card : ℝ) - (k : ℝ) ^ 2 / (mkQ0 k n - (k : ℝ)) := by
    linarith [h1, h2, hS_ge, hmul_q]
  have hmul_s : (E₀.card : ℝ) * x (threePartLeftEmb a) ≤ mkSHi k * x (threePartLeftEmb a) :=
    mul_le_mul_of_nonneg_right hs_hi hxa_pos.le
  have h4 : (mkQ0 k n - (n : ℝ) + (k : ℝ) + 2 + mkSHi k) * x (threePartLeftEmb a) ≥
      mkQ0 k n - (n : ℝ) + 2 - mkSHi k - (k : ℝ) ^ 2 / (mkQ0 k n - (k : ℝ)) := by
    linarith [h3, hs_hi, hmul_s]
  dsimp [mkXmin]
  rw [div_le_iff₀ (mul_pos hDM_pos (by linarith))]
  have h5 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ 4 * (mkQ0 k n - (k : ℝ)) by linarith)
  have hid_lhs : (mkQ0 k n - (n : ℝ) + 2 - mkSHi k - (k : ℝ) ^ 2 / (mkQ0 k n - (k : ℝ))) *
      (4 * (mkQ0 k n - (k : ℝ))) = mkNM k n := by
    calc (mkQ0 k n - (n : ℝ) + 2 - mkSHi k - (k : ℝ) ^ 2 / (mkQ0 k n - (k : ℝ))) *
          (4 * (mkQ0 k n - (k : ℝ)))
        = 4 * ((mkQ0 k n - (n : ℝ) + 2 - mkSHi k) * (mkQ0 k n - (k : ℝ)) -
            (k : ℝ) ^ 2 / (mkQ0 k n - (k : ℝ)) * (mkQ0 k n - (k : ℝ))) := by ring
      _ = mkNM k n := by rw [div_mul_cancel₀ _ (by linarith)]; rfl
  have hid_rhs : (mkQ0 k n - (n : ℝ) + (k : ℝ) + 2 + mkSHi k) * x (threePartLeftEmb a) *
      (4 * (mkQ0 k n - (k : ℝ))) = x (threePartLeftEmb a) * (mkDM k n * (mkQ0 k n - (k : ℝ))) := by
    dsimp [mkDM]; ring
  linarith

private lemma mk_baseGraph_q0 {k n : ℕ} (hk : 1 ≤ k) (h2k : 2 * k + 2 ≤ n) :
    (baseGraphMk k n).signlessLapSpectralRadius = mkQ0 k n := by
  have : Nonempty (Fin k ⊕ Fin (n - 2 * k)) := ⟨.inl ⟨0, hk⟩⟩
  rw [(baseGraphMkIso k n).signlessLapSpectralRadius_eq,
    SimpleGraph.signlessLapSpectralRadius_sum_top_bot]
  have hcard_AB : (Fintype.card (Fin k ⊕ Fin (n - 2 * k)) : ℝ) = (n : ℝ) - (k : ℝ) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      show k + (n - 2 * k) = n - k by omega, Nat.cast_sub (by omega)]
  rw [hcard_AB]
  rfl

private lemma mk_pt_quad {k n : ℕ} {E₀ : Finset (Sym2 (ExtVertMk k n))}
    (hE₀ : E₀ ⊆ yzEdgesMk k n) (x : ExtVertMk k n → ℝ) (i j : ExtVertMk k n) :
    (if ((graphMk k n).deleteEdges (E₀ : Set (Sym2 (ExtVertMk k n)))).Adj i j then
        (x i + x j) ^ 2 else 0) +
      (if s(i, j) ∈ E₀ then (x i + x j) ^ 2 else 0) =
    (if (baseGraphMk k n).Adj i j then (x i + x j) ^ 2 else 0) +
      (if isCrossMk i j = true then (x i + x j) ^ 2 else 0) := by
  rcases i with y₁ | z₁ | c₁ <;> rcases j with y₂ | z₂ | c₂
  · by_cases hm : s((.inl y₁ : ExtVertMk k n), .inl y₂) ∈ E₀
    · have hadj : (graphMk k n).Adj (.inl y₁) (.inl y₂) :=
        mem_edgeFinset.mp (mem_yzEdgesMk_iff.mp (hE₀ hm)).1
      have hne : y₁ ≠ y₂ := graphMk_adj_inl.mp hadj
      simp [isCrossMk, hm, hne]
    · simp [isCrossMk, hm]
  · by_cases hm : s((.inl y₁ : ExtVertMk k n), .inr (.inl z₂)) ∈ E₀ <;>
      simp [isCrossMk, hm]
  · have hm : s((.inl y₁ : ExtVertMk k n), .inr (.inr c₂)) ∉ E₀ :=
      fun h ↦ (mem_yzEdgesMk_iff.mp (hE₀ h)).2 c₂ (Sym2.mem_mk_right _ _)
    simp [isCrossMk, hm]
  · by_cases hm : s((.inr (.inl z₁) : ExtVertMk k n), .inl y₂) ∈ E₀ <;>
      simp [isCrossMk, hm]
  · by_cases hm : s((.inr (.inl z₁) : ExtVertMk k n), .inr (.inl z₂)) ∈ E₀
    · have hadj : (graphMk k n).Adj (.inr (.inl z₁)) (.inr (.inl z₂)) :=
        mem_edgeFinset.mp (mem_yzEdgesMk_iff.mp (hE₀ hm)).1
      have hne : z₁ ≠ z₂ := graphMk_adj_inr_inl_inr_inl.mp hadj
      simp [isCrossMk, hm, hne]
    · simp [isCrossMk, hm]
  · have hm : s((.inr (.inl z₁) : ExtVertMk k n), .inr (.inr c₂)) ∉ E₀ :=
      fun h ↦ (mem_yzEdgesMk_iff.mp (hE₀ h)).2 c₂ (Sym2.mem_mk_right _ _)
    simp [isCrossMk, hm]
  · have hm : s((.inr (.inr c₁) : ExtVertMk k n), .inl y₂) ∉ E₀ :=
      fun h ↦ (mem_yzEdgesMk_iff.mp (hE₀ h)).2 c₁ (Sym2.mem_mk_left _ _)
    simp [isCrossMk, hm]
  · have hm : s((.inr (.inr c₁) : ExtVertMk k n), .inr (.inl z₂)) ∉ E₀ :=
      fun h ↦ (mem_yzEdgesMk_iff.mp (hE₀ h)).2 c₁ (Sym2.mem_mk_left _ _)
    simp [isCrossMk, hm]
  · have hm : s((.inr (.inr c₁) : ExtVertMk k n), .inr (.inr c₂)) ∉ E₀ :=
      fun h ↦ (mem_yzEdgesMk_iff.mp (hE₀ h)).2 c₁ (Sym2.mem_mk_left _ _)
    simp [isCrossMk, hm]

private lemma mk_quad_sum_le_cross {k n : ℕ} (hk : 2 ≤ k)
    (hn : k ^ 4 + k ^ 3 + 4 * k ^ 2 + k + 6 ≤ n) {E₀ : Finset (Sym2 (ExtVertMk k n))}
    (hE₀ : E₀ ⊆ yzEdgesMk k n) {x : ExtVertMk k n → ℝ}
    (hq : mkQ0 k n ≤
      ((graphMk k n).deleteEdges (E₀ : Set (Sym2 (ExtVertMk k n)))).signlessLapSpectralRadius)
    (hx_eig :
      ((graphMk k n).deleteEdges (E₀ : Set (Sym2 (ExtVertMk k n)))).signlessLapMatrix ℝ *ᵥ x =
        ((graphMk k n).deleteEdges
          (E₀ : Set (Sym2 (ExtVertMk k n)))).signlessLapSpectralRadius • x) :
    (∑ i : ExtVertMk k n, ∑ j : ExtVertMk k n, if s(i, j) ∈ E₀ then (x i + x j) ^ 2 else 0) ≤
      ∑ i : ExtVertMk k n, ∑ j : ExtVertMk k n,
        if isCrossMk i j = true then (x i + x j) ^ 2 else 0 := by
  let H := (graphMk k n).deleteEdges (E₀ : Set (Sym2 (ExtVertMk k n)))
  have h2k_le : 2 * k + 2 ≤ n := mk_two_mul_add_two_le hk hn
  have hBM_q : (baseGraphMk k n).signlessLapSpectralRadius = mkQ0 k n :=
    mk_baseGraph_q0 (by omega) h2k_le
  have hrayleigh : x ⬝ᵥ ((baseGraphMk k n).signlessLapMatrix ℝ *ᵥ x) ≤
      x ⬝ᵥ (H.signlessLapMatrix ℝ *ᵥ x) := by
    have hB_le := (baseGraphMk k n).signlessLapSpectralRadius_dotProduct_mulVec_le x
    rw [hBM_q] at hB_le
    have hxx_nn : 0 ≤ x ⬝ᵥ x := sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
    have hH_eq : x ⬝ᵥ (H.signlessLapMatrix ℝ *ᵥ x) = H.signlessLapSpectralRadius * (x ⬝ᵥ x) := by
      rw [hx_eig, dotProduct_smul, smul_eq_mul]
    nlinarith
  have htot : (∑ i, ∑ j, if H.Adj i j then (x i + x j) ^ 2 else 0) +
      (∑ i, ∑ j, if s(i, j) ∈ E₀ then (x i + x j) ^ 2 else 0) =
      (∑ i, ∑ j, if (baseGraphMk k n).Adj i j then (x i + x j) ^ 2 else 0) +
        (∑ i, ∑ j, if isCrossMk i j = true then (x i + x j) ^ 2 else 0) := by
    dsimp only [H]
    simp_rw [← sum_add_distrib, mk_pt_quad hE₀ x]
  have hH_dot := H.dotProduct_signlessLapMatrix_mulVec (R := ℝ) x
  have hB_dot := (baseGraphMk k n).dotProduct_signlessLapMatrix_mulVec (R := ℝ) x
  linarith

private lemma mk_cross_sum_le {k n : ℕ} (hk : 2 ≤ k)
    (hn : k ^ 4 + k ^ 3 + 4 * k ^ 2 + k + 6 ≤ n) {x : ExtVertMk k n → ℝ}
    (hx_pos : ∀ v, 0 < x v) (hx_le : ∀ v, x v ≤ 1)
    (hx_X : ∀ c : Fin k, x (.inr (.inr c)) ≤ (k : ℝ) / (mkQ0 k n - (k : ℝ))) :
    (∑ i : ExtVertMk k n, ∑ j : ExtVertMk k n,
        if isCrossMk i j = true then (x i + x j) ^ 2 else 0) ≤
      2 * (k : ℝ) ^ 2 * (mkQ0 k n / (mkQ0 k n - (k : ℝ))) ^ 2 := by
  have hq₀k_pos : (k : ℝ) < mkQ0 k n - (k : ℝ) := mk_k_lt_q0_sub_k hk hn
  have hk_pos : (0 : ℝ) < k := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hval : (∑ i : ExtVertMk k n, ∑ j : ExtVertMk k n,
      if isCrossMk i j = true then (x i + x j) ^ 2 else 0) =
      (∑ y : Fin k, ∑ c : Fin k, (x (.inl y) + x (.inr (.inr c))) ^ 2) +
        (∑ c : Fin k, ∑ y : Fin k, (x (.inr (.inr c)) + x (.inl y)) ^ 2) := by
    simp [Fintype.sum_sum_type, isCrossMk]
  have hterm : ∀ y c : Fin k,
      (x (.inl y) + x (.inr (.inr c))) ^ 2 ≤ (mkQ0 k n / (mkQ0 k n - (k : ℝ))) ^ 2 := by
    intro y c
    have hsum_eq : 1 + (k : ℝ) / (mkQ0 k n - (k : ℝ)) = mkQ0 k n / (mkQ0 k n - (k : ℝ)) := by
      rw [one_add_div (by linarith only [hq₀k_pos, hk_pos])]
      congr 1; ring
    have h1 : x (.inl y) + x (.inr (.inr c)) ≤ mkQ0 k n / (mkQ0 k n - (k : ℝ)) := by
      linarith only [hx_le (.inl y), hx_X c, hsum_eq]
    have hnn : 0 ≤ x (.inl y) + x (.inr (.inr c)) := add_nonneg (hx_pos _).le (hx_pos _).le
    nlinarith only [h1, hnn]
  rw [hval]
  have hs1 : (∑ y : Fin k, ∑ c : Fin k, (x (.inl y) + x (.inr (.inr c))) ^ 2) ≤
      (k : ℝ) ^ 2 * (mkQ0 k n / (mkQ0 k n - (k : ℝ))) ^ 2 := by
    refine (sum_le_sum fun y _ ↦ sum_le_sum fun c _ ↦ hterm y c).trans ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, ← sq]
  have hs2 : (∑ c : Fin k, ∑ y : Fin k, (x (.inr (.inr c)) + x (.inl y)) ^ 2) =
      (∑ y : Fin k, ∑ c : Fin k, (x (.inl y) + x (.inr (.inr c))) ^ 2) := by
    rw [sum_comm]; exact sum_congr rfl fun y _ ↦ sum_congr rfl fun c _ ↦ by ring
  linarith

private lemma mk_final_contradiction {k n : ℕ} (hk : 2 ≤ k)
    (hn : k ^ 4 + k ^ 3 + 4 * k ^ 2 + k + 6 ≤ n)
    (hclear : ((k : ℝ) ^ 2 + 3) * (mkNM k n) ^ 2 ≤
      (k : ℝ) ^ 2 * (mkQ0 k n) ^ 2 * (mkDM k n) ^ 2) :
    False := by
  obtain ⟨u, dn, hu, hdn, hk_u, hn_dn⟩ := exists_shift_deg4 hk hn
  have hNM_pos : 0 < mkNM k n := mk_NM_pos hk hn
  have hDM_pos : 0 < mkDM k n := mk_DM_pos hk hn
  have hq0_gt : (k : ℝ) < mkQ0 k n - (k : ℝ) := mk_k_lt_q0_sub_k hk hn
  have hk_pos : (0 : ℝ) < k := by rw [hk_u]; positivity
  have hlin_gt : (k : ℝ) ^ 2 * mkQ0 k n * mkDM k n < ((k : ℝ) ^ 2 + 1) * mkNM k n := by
    have hid : ((k : ℝ) ^ 2 + 1) * mkNM k n - (k : ℝ) ^ 2 * mkQ0 k n * mkDM k n =
        8 * dn ^ 2 + 12 * dn * u ^ 4 + 100 * dn * u ^ 3 + 358 * dn * u ^ 2 + 604 * dn * u +
        464 * dn + 4 * u ^ 8 + 64 * u ^ 7 + 474 * u ^ 6 + 2091 * u ^ 5 + 6014 * u ^ 4 +
        11613 * u ^ 3 + 14932 * u ^ 2 + 11912 * u + 4720 := by
      dsimp [mkNM, mkDM, mkSHi, mkQ0]; rw [hn_dn, hk_u]; ring
    linarith [show 0 < 8 * dn ^ 2 + 12 * dn * u ^ 4 + 100 * dn * u ^ 3 + 358 * dn * u ^ 2 +
      604 * dn * u + 464 * dn + 4 * u ^ 8 + 64 * u ^ 7 + 474 * u ^ 6 + 2091 * u ^ 5 +
      6014 * u ^ 4 + 11613 * u ^ 3 + 14932 * u ^ 2 + 11912 * u + 4720 by positivity]
  have hsq_gt :
      (k : ℝ) ^ 4 * (mkQ0 k n) ^ 2 * (mkDM k n) ^ 2 < ((k : ℝ) ^ 2 + 1) ^ 2 * (mkNM k n) ^ 2 := by
    have hnn_lhs : 0 ≤ (k : ℝ) ^ 2 * mkQ0 k n * mkDM k n := by
      have hq₀_nn : 0 ≤ mkQ0 k n := by linarith
      positivity
    nlinarith [mul_lt_mul_of_pos_left hlin_gt (by positivity : 0 < ((k : ℝ) ^ 2 + 1) * mkNM k n),
      mul_le_mul_of_nonneg_right hlin_gt.le hnn_lhs]
  have hk_sq_gt : ((k : ℝ) ^ 2 + 1) ^ 2 < (k : ℝ) ^ 2 * ((k : ℝ) ^ 2 + 3) := by
    rw [hk_u]; nlinarith [sq_nonneg u]
  have hk_pos_sq : 0 < (k : ℝ) ^ 2 := by positivity
  nlinarith [mul_lt_mul_of_pos_right hk_sq_gt (sq_pos_of_pos hNM_pos),
    mul_le_mul_of_nonneg_left hclear hk_pos_sq.le]

/-- Deleting `k ^ 2 / 4 + 1` edges from the $K_k \vee K_{n - 2k}$ part of `graphMk k n` yields a
graph whose signless Laplacian spectral radius is strictly below `2 * (n - k - 1)` whenever it is
connected and `n ≥ k ^ 4 + k ^ 3 + 4 * k ^ 2 + k + 6` (`1 < k`). -/
theorem not_signlessLap_bound_graphMk_of_card_eq {k n : ℕ} (hk : 1 < k)
    (hn : k ^ 4 + k ^ 3 + 4 * k ^ 2 + k + 6 ≤ n) {E₀ : Finset (Sym2 (ExtVertMk k n))}
    (hE₀ : E₀ ⊆ yzEdgesMk k n) (hE₀_card : E₀.card = k ^ 2 / 4 + 1)
    (hH_conn : ((graphMk k n).deleteEdges (E₀ : Set (Sym2 (ExtVertMk k n)))).Connected)
    (hq : 2 * ((n : ℝ) - (k : ℝ) - 1) ≤
      ((graphMk k n).deleteEdges (E₀ : Set (Sym2 (ExtVertMk k n)))).signlessLapSpectralRadius) :
    False := by
  have hk2 : 2 ≤ k := hk
  have hq0 : mkQ0 k n ≤
      ((graphMk k n).deleteEdges (E₀ : Set (Sym2 (ExtVertMk k n)))).signlessLapSpectralRadius :=
    hq
  have hq0_gt : (k : ℝ) < mkQ0 k n - (k : ℝ) := mk_k_lt_q0_sub_k hk2 hn
  have hk_pos : (0 : ℝ) < k := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  obtain ⟨x, hx_pos, hx_le, ⟨v_star, hv_star⟩, hx_eig⟩ :=
    hH_conn.exists_max_one_pos_eigenvector_signlessLapSpectralRadius
  have hx_X : ∀ c : Fin k, x (.inr (.inr c)) ≤ (k : ℝ) / (mkQ0 k n - (k : ℝ)) :=
    mk_eig_X_le hk2 hn hE₀ hx_le hq0 hx_eig
  have hv_star_YZ : ∃ a_star : Fin k ⊕ Fin (n - 2 * k), v_star = threePartLeftEmb a_star := by
    rcases v_star with y | z | c
    · exact ⟨.inl y, (threePartLeftEmb_inl y).symm⟩
    · exact ⟨.inr z, (threePartLeftEmb_inr z).symm⟩
    · have hlt1 : (k : ℝ) / (mkQ0 k n - (k : ℝ)) < 1 := (div_lt_one (by linarith)).mpr hq0_gt
      linarith [hx_X c]
  obtain ⟨a_star, rfl⟩ := hv_star_YZ
  have hS_ge := mk_eig_YZ_sum_ge hk2 hn hx_pos hx_X hx_eig hv_star
  have hx_YZ : ∀ a : Fin k ⊕ Fin (n - 2 * k), mkXmin k n ≤ x (threePartLeftEmb a) :=
    mk_eig_YZ_min_ge hk2 hn hE₀_card hx_pos hx_le hq0 hx_eig hS_ge
  have hNM_pos : 0 < mkNM k n := mk_NM_pos hk2 hn
  have hDM_pos : 0 < mkDM k n := mk_DM_pos hk2 hn
  have hxmin_pos : 0 < mkXmin k n := div_pos hNM_pos (mul_pos hDM_pos (by linarith))
  have hsum_quad := mk_quad_sum_le_cross hk2 hn hE₀ hq0 hx_eig
  have hadd_ub := mk_cross_sum_le hk2 hn hx_pos hx_le hx_X
  have hdel_lb := two_mul_card_mul_four_sq_le_sum_deleted
    (M := graphMk k n) (E₀ := E₀)
    (fun e he ↦ ⟨mem_edgeFinset.mp (mem_yzEdgesMk_iff.mp (hE₀ he)).1,
      (mem_yzEdgesMk_iff.mp (hE₀ he)).2⟩)
    hxmin_pos.le hx_YZ
  obtain ⟨hs_lo_nat, _⟩ := four_mul_div_four_add_one_bounds k
  have hs_lo : (k : ℝ) ^ 2 + 3 ≤ 4 * (E₀.card : ℝ) := by
    have : ((k ^ 2 + 3 : ℕ) : ℝ) ≤ ((4 * E₀.card : ℕ) : ℝ) := by
      rw [hE₀_card]; exact_mod_cast hs_lo_nat
    push_cast at this; exact this
  have hcomb :
      ((k : ℝ) ^ 2 + 3) * (mkXmin k n) ^ 2 ≤ (k : ℝ) ^ 2 * (mkQ0 k n / (mkQ0 k n - (k : ℝ))) ^ 2 :=
    by
    have : ((k : ℝ) ^ 2 + 3) * (mkXmin k n) ^ 2 ≤ 4 * (E₀.card : ℝ) * (mkXmin k n) ^ 2 :=
      mul_le_mul_of_nonneg_right hs_lo (sq_nonneg _)
    linarith
  have hpos_den : 0 < (mkDM k n * (mkQ0 k n - (k : ℝ))) ^ 2 :=
    sq_pos_of_pos (mul_pos hDM_pos (by linarith))
  have hm := mul_le_mul_of_nonneg_right hcomb hpos_den.le
  have hlhs : ((k : ℝ) ^ 2 + 3) * (mkXmin k n) ^ 2 * (mkDM k n * (mkQ0 k n - (k : ℝ))) ^ 2 =
      ((k : ℝ) ^ 2 + 3) * (mkNM k n) ^ 2 := by
    have hxm : mkXmin k n * (mkDM k n * (mkQ0 k n - (k : ℝ))) = mkNM k n :=
      div_mul_cancel₀ (mkNM k n) (mul_pos hDM_pos (by linarith)).ne'
    calc ((k : ℝ) ^ 2 + 3) * (mkXmin k n) ^ 2 * (mkDM k n * (mkQ0 k n - (k : ℝ))) ^ 2
        = ((k : ℝ) ^ 2 + 3) * (mkXmin k n * (mkDM k n * (mkQ0 k n - (k : ℝ)))) ^ 2 := by ring
      _ = ((k : ℝ) ^ 2 + 3) * (mkNM k n) ^ 2 := by rw [hxm]
  have hrhs : (k : ℝ) ^ 2 * (mkQ0 k n / (mkQ0 k n - (k : ℝ))) ^ 2 *
      (mkDM k n * (mkQ0 k n - (k : ℝ))) ^ 2 =
      (k : ℝ) ^ 2 * (mkQ0 k n) ^ 2 * (mkDM k n) ^ 2 := by
    have hq_cancel : mkQ0 k n / (mkQ0 k n - (k : ℝ)) * (mkQ0 k n - (k : ℝ)) = mkQ0 k n :=
      div_mul_cancel₀ (mkQ0 k n) (by linarith)
    calc (k : ℝ) ^ 2 * (mkQ0 k n / (mkQ0 k n - (k : ℝ))) ^ 2 *
          (mkDM k n * (mkQ0 k n - (k : ℝ))) ^ 2
        = (k : ℝ) ^ 2 * (mkQ0 k n / (mkQ0 k n - (k : ℝ)) * (mkQ0 k n - (k : ℝ))) ^ 2 *
            (mkDM k n) ^ 2 := by ring
      _ = (k : ℝ) ^ 2 * (mkQ0 k n) ^ 2 * (mkDM k n) ^ 2 := by rw [hq_cancel]
  exact mk_final_contradiction hk2 hn (by linarith)

end SignlessExclusionMk

end Papers.arxiv_2109_07656
