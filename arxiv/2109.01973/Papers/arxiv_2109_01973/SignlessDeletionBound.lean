module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongtao Li and Yuejian Peng,
   "Sufficient spectral conditions for graphs being k-edge-Hamiltonian or k-Hamiltonian",
   arXiv:2109.01973 (https://arxiv.org/abs/2109.01973; final revised version 2021-12-20;
   published in Linear and Multilinear Algebra 71 (13) (2023), 2093-2113,
   DOI: 10.1080/03081087.2022.2093321). Original paper copyright (c) 2021 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied.
   See README.md. -/


public import Papers.arxiv_2109_01973.SignlessPerronBounds

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strict Signless Laplacian Spectral Upper Bound on Residual Edge-Deletion Families

This module formalizes Lemma 4.2 of Li and Peng (`arXiv:2109.01973`) with
explicit polynomial thresholds in $n$ (`2 * (δ + 2) ^ 4 + 20 ≤ n` for `k + 2 ≤ δ`): every graph
$G$ in the residual edge-deletion families $\mathcal{H}_{n,k,\delta}^{(2)}$ or
$\mathcal{L}_{n,k,\delta}^{(2)}$ satisfies
$$q(G) < 2(n - \delta + k - 1).$$

## Main declarations (all in `Papers.arxiv_2109_01973`)

- `signlessLapSpectralRadius_HGraph_deleteEdges_lt`,
  `signlessLapSpectralRadius_LGraph_deleteEdges_lt`: strict upper bound
  $q < 2(n - \delta + k - 1)$ on exact-$M$ core deletions of `HGraph` and `LGraph`.
- `signlessLapSpectralRadius_lt_of_isInHFamily2`,
  `signlessLapSpectralRadius_lt_of_isInLFamily2`,
  `signlessLapSpectralRadius_lt_of_isInHFamily2_or_isInLFamily2`: Lemma 4.2
  for $\mathcal{H}_{n,k,\delta}^{(2)}$, $\mathcal{L}_{n,k,\delta}^{(2)}$, and their union.

## Source correspondence

Corresponds to `Final-Revised-Li-Peng-k-Hamiltonian-2021-12-20.tex`
(`arXiv:2109.01973`, Section 4, Lemma 4.2).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_01973

open Finset SimpleGraph
open scoped Matrix

section SharedPerronClaims

private lemma claim4_ratio_le_u {δ k c q n : ℝ} (hk0 : 0 ≤ k) (hkδ : k + 2 ≤ δ)
    (hc_pos : 0 < c) (hc_le_d2 : c ≤ δ ^ 2)
    (hn : 2 * (δ + 2) ^ 4 + 20 ≤ n)
    (hq : 2 * (n - δ + k - 1) - 1 ≤ q) :
    (((δ + 4) * (δ - k) + 6) / (2 * (q - n + 2))) ≤ 1 / (4 * c + 2) := by
  have hδ0 : 0 ≤ δ := by linarith
  have hden1 : 0 < 2 * (q - n + 2) := by nlinarith
  have hden2 : 0 < 4 * c + 2 := by linarith
  rw [div_le_div_iff₀ hden1 hden2, one_mul]
  have h1 : (δ + 4) * (δ - k) + 6 ≤ δ ^ 2 + 4 * δ + 6 := by nlinarith
  have h2 : 4 * c + 2 ≤ 4 * δ ^ 2 + 2 := by linarith
  have h3 : (δ ^ 2 + 4 * δ + 6) * (4 * δ ^ 2 + 2) ≤ 4 * (δ + 2) ^ 4 - 4 * δ + 38 := by nlinarith
  have h4 : ((δ + 4) * (δ - k) + 6) * (4 * c + 2) ≤ (δ ^ 2 + 4 * δ + 6) * (4 * δ ^ 2 + 2) :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  linarith

private lemma claim2_hGraph_ratio_le_u {δ k c q n : ℝ} (hk0 : 0 ≤ k) (hkδ : k + 2 ≤ δ)
    (hc_pos : 0 < c) (hc_le_d2 : c ≤ δ ^ 2)
    (hn : 2 * (δ + 2) ^ 4 + 20 ≤ n)
    (hq : 2 * (n - δ + k - 1) - 1 ≤ q) :
    δ / (q - δ) ≤ 1 / (4 * c + 2) := by
  have hδ0 : 0 ≤ δ := by linarith
  have hq_δ : 0 < q - δ := by nlinarith
  have hden2 : 0 < 4 * c + 2 := by linarith
  rw [div_le_div_iff₀ hq_δ hden2, one_mul]
  have h1 : δ * (4 * c + 2) ≤ δ * (4 * δ ^ 2 + 2) := by nlinarith
  have h2 : δ * (4 * δ ^ 2 + 2) ≤ 4 * (δ + 2) ^ 4 - 3 * δ + 37 := by nlinarith
  linarith

private lemma claim2_lGraph_ratio_le_u {δ k c q n : ℝ} (hk0 : 0 ≤ k) (hkδ : k + 2 ≤ δ)
    (hc_pos : 0 < c) (hc_le_d2 : c ≤ δ ^ 2)
    (hn : 2 * (δ + 2) ^ 4 + 20 ≤ n)
    (hq : 2 * (n - δ + k - 1) - 1 ≤ q) :
    (k + 1) / (q - 2 * δ + k + 1) ≤ 1 / (4 * c + 2) := by
  have hδ0 : 0 ≤ δ := by linarith
  have hq_2δ : 0 < q - 2 * δ + k + 1 := by nlinarith
  have hden2 : 0 < 4 * c + 2 := by linarith
  rw [div_le_div_iff₀ hq_2δ hden2, one_mul]
  have h1 : (k + 1) * (4 * c + 2) ≤ δ * (4 * δ ^ 2 + 2) := by nlinarith
  have h2 : δ * (4 * δ ^ 2 + 2) ≤ 4 * (δ + 2) ^ 4 - 4 * δ + 38 := by nlinarith
  linarith

/-- Perron-eigenvector bounds on `X` and `Y ∪ Z` at an `M`-edge core maximizer `E₀`. -/
private lemma core_deletion_maximizer_eigenvector_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    {Y Z X : Finset V} {core E₀ : Finset (Sym2 V)} {n k δ M c : ℕ}
    [DecidableRel (H.deleteEdges (E₀ : Set (Sym2 V))).Adj]
    (hk : k + 2 ≤ δ) (hn : 2 * (δ + 2) ^ 4 + 20 ≤ n)
    (hcardV : Fintype.card V = n) (hpart : Y ∪ Z ∪ X = Finset.univ)
    (hdisjYZ : Disjoint Y Z) (hdisjZX : Disjoint Z X)
    (hYZ_card : (Y ∪ Z).card = n - δ + k) (hZ_ge : n + k - 2 * δ ≤ Z.card)
    (hX_card : X.card = δ - k)
    (hH_Y : ∀ y ∈ Y, ∀ w : V, w ≠ y → H.Adj y w)
    (hH_deg_Y : ∀ y ∈ Y, H.degree y = n - 1)
    (hH_Z : ∀ z ∈ Z, ∀ w ∈ Y ∪ Z, w ≠ z → H.Adj z w)
    (hH_noZX : ∀ z ∈ Z, ∀ x ∈ X, ¬ H.Adj z x)
    (hH_deg_Z : ∀ z ∈ Z, H.degree z = n - δ + k - 1)
    (hcore_sub : core ⊆ H.edgeFinset) (hcore_card : core.card = (n - δ + k).choose 2)
    (hcore_mk : ∀ u v, H.Adj u v → u ∉ X → v ∉ X → s(u, v) ∈ core)
    (hcore_noX : ∀ e ∈ core, ∀ v ∈ e, v ∉ X)
    (hconn_all : ∀ E' ⊆ core, E'.card = M → (H.deleteEdges (E' : Set (Sym2 V))).Connected)
    (hE₀_sub : E₀ ⊆ core) (hE₀_card : E₀.card = M)
    (hE₀_max : ∀ E' ∈ core.powersetCard M,
      ∀ [DecidableRel (H.deleteEdges (E' : Set (Sym2 V))).Adj],
        (H.deleteEdges (E' : Set (Sym2 V))).signlessLapSpectralRadius ≤
          (H.deleteEdges (E₀ : Set (Sym2 V))).signlessLapSpectralRadius)
    (hc_pos : 1 ≤ c) (hc_le_d2 : c ≤ δ ^ 2)
    (hM_high : 4 * M ≤ δ * (δ - k) + 4)
    (hclaim2 : ∀ {E' : Finset (Sym2 V)}, E' ⊆ core → E'.card = M →
      ∀ [DecidableRel (H.deleteEdges (E' : Set (Sym2 V))).Adj],
      ∀ {f : V → ℝ} {q : ℝ}, (∀ v, 0 < f v) → (∀ v, f v ≤ 1) →
        (H.deleteEdges (E' : Set (Sym2 V))).signlessLapMatrix ℝ *ᵥ f = q • f →
        2 * ((n : ℝ) - (δ : ℝ) + (k : ℝ) - 1) - 1 ≤ q →
        ∀ x ∈ X, f x ≤ 1 / (4 * (c : ℝ) + 2)) :
    ∃ (f : V → ℝ),
      (∀ v, 0 < f v) ∧ (∀ v, f v ≤ 1) ∧
      (H.deleteEdges (E₀ : Set (Sym2 V))).signlessLapMatrix ℝ *ᵥ f =
        (H.deleteEdges (E₀ : Set (Sym2 V))).signlessLapSpectralRadius • f ∧
      (∀ x ∈ X, f x ≤ 1 / (4 * (c : ℝ) + 2)) ∧
      (∀ w ∈ Y ∪ Z, 1 - f w ≤ 1 / (4 * (c : ℝ) + 2)) := by
  classical
  obtain ⟨hpow24, _, hδ_pow⟩ := pow_four_bounds (show 2 ≤ δ by omega)
  have hn_sq : δ ^ 2 + 2 * δ + 4 ≤ n := by nlinarith [hpow24]
  have hdk4 : δ * (δ - k) ≤ (δ + 2) ^ 4 := (mul_sub_le_add_two_sq hk).trans hpow24
  have hconn : (H.deleteEdges (E₀ : Set (Sym2 V))).Connected := hconn_all E₀ hE₀_sub hE₀_card
  obtain ⟨f, hf_pos, hf_le_one, hv₀_ex, heig⟩ := exists_pos_max_one_eigenvector hconn
  have hq_claim1 :
      2 * ((n : ℝ) - (δ : ℝ) + (k : ℝ) - 1) - 1 ≤
        (H.deleteEdges (E₀ : Set (Sym2 V))).signlessLapSpectralRadius :=
    claim1_lower_bound hYZ_card (by omega) hcore_sub hcore_card
      (fun e he v hv ↦ by
        have hvX := hcore_noX e he v hv
        have huniv : v ∈ Y ∪ Z ∪ X := hpart ▸ Finset.mem_univ v
        exact (Finset.mem_union.mp huniv).resolve_right hvX)
      hE₀_sub hE₀_card (by omega)
  obtain ⟨hZ₁_ne, hc3a, hc3b⟩ :=
    claim3_of_partition hk hn_sq hcardV hpart hdisjYZ hdisjZX hZ_ge hH_Y hH_Z hH_noZX
      hH_deg_Z hcore_mk hcore_noX hE₀_sub hE₀_card hM_high
      (fun E' hE' _ ↦
        (signlessLapSpectralRadius_congr _ _).le.trans
          ((hE₀_max E' hE').trans (signlessLapSpectralRadius_congr _ _).le))
      hconn hf_pos heig hq_claim1
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := Nat.one_le_cast.mpr hc_pos
  have hden_pos : 0 < 4 * (c : ℝ) + 2 := by linarith only [hc1]
  have hu_lt : (1 : ℝ) / (4 * (c : ℝ) + 2) < 1 := by
    rw [div_lt_one hden_pos]
    linarith only [hc1]
  have hX_le_u : ∀ x ∈ X, f x ≤ 1 / (4 * (c : ℝ) + 2) :=
    hclaim2 hE₀_sub hE₀_card hf_pos hf_le_one heig hq_claim1
  have hX_lt_one : ∀ x ∈ X, f x < 1 := fun x hx ↦ (hX_le_u x hx).trans_lt hu_lt
  refine ⟨f, hf_pos, hf_le_one, heig, hX_le_u, fun w hw ↦ ?_⟩
  have hcl4 := claim4_one_sub_le hk hpart hX_card hH_deg_Y hH_deg_Z
    (fun u hu v hv huv ↦ by
      rcases Finset.mem_union.mp hu with hy | hz
      · exact hH_Y u hy v huv.symm
      · exact hH_Z u hz v hv huv.symm)
    hE₀_card hM_high hf_pos hf_le_one hv₀_ex heig hq_claim1 hn_sq hX_lt_one hZ₁_ne hc3a hc3b hw
  exact hcl4.trans (claim4_ratio_le_u (Nat.cast_nonneg k) (by exact_mod_cast hk)
    (Nat.cast_pos.mpr hc_pos) (by exact_mod_cast hc_le_d2) (by exact_mod_cast hn) hq_claim1)

/-- Core-deletion bound at an `M`-edge core maximizer `E₀`. -/
private lemma core_deletion_maximizer_lt {V : Type*} [Fintype V] [DecidableEq V]
    {H K₀ : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel K₀.Adj]
    {Y Z X : Finset V} {core E₀ : Finset (Sym2 V)} {n k δ M c : ℕ}
    [DecidableRel (H.deleteEdges (E₀ : Set (Sym2 V))).Adj]
    (hk : k + 2 ≤ δ) (hn : 2 * (δ + 2) ^ 4 + 20 ≤ n)
    (hcardV : Fintype.card V = n) (hpart : Y ∪ Z ∪ X = Finset.univ)
    (hdisjYZ : Disjoint Y Z) (hdisjYX : Disjoint Y X) (hdisjZX : Disjoint Z X)
    (hYZ_card : (Y ∪ Z).card = n - δ + k) (hZ_ge : n + k - 2 * δ ≤ Z.card)
    (hX_card : X.card = δ - k) (hXY_card : X.card * Y.card = c)
    (hH_Y : ∀ y ∈ Y, ∀ w : V, w ≠ y → H.Adj y w)
    (hH_deg_Y : ∀ y ∈ Y, H.degree y = n - 1)
    (hH_Z : ∀ z ∈ Z, ∀ w ∈ Y ∪ Z, w ≠ z → H.Adj z w)
    (hH_noZX : ∀ z ∈ Z, ∀ x ∈ X, ¬ H.Adj z x)
    (hH_deg_Z : ∀ z ∈ Z, H.degree z = n - δ + k - 1)
    (hcore_sub : core ⊆ H.edgeFinset) (hcore_card : core.card = (n - δ + k).choose 2)
    (hcore_mk : ∀ u v, H.Adj u v → u ∉ X → v ∉ X → s(u, v) ∈ core)
    (hcore_noX : ∀ e ∈ core, ∀ v ∈ e, v ∉ X)
    (hconn_all : ∀ E' ⊆ core, E'.card = M → (H.deleteEdges (E' : Set (Sym2 V))).Connected)
    (hE₀_sub : E₀ ⊆ core) (hE₀_card : E₀.card = M)
    (hE₀_max : ∀ E' ∈ core.powersetCard M,
      ∀ [DecidableRel (H.deleteEdges (E' : Set (Sym2 V))).Adj],
        (H.deleteEdges (E' : Set (Sym2 V))).signlessLapSpectralRadius ≤
          (H.deleteEdges (E₀ : Set (Sym2 V))).signlessLapSpectralRadius)
    (hc_pos : 1 ≤ c) (hc_le_d2 : c ≤ δ ^ 2)
    (hM_low : c + 1 ≤ 4 * M) (hM_high : 4 * M ≤ δ * (δ - k) + 4)
    (hclaim2 : ∀ {E' : Finset (Sym2 V)}, E' ⊆ core → E'.card = M →
      ∀ [DecidableRel (H.deleteEdges (E' : Set (Sym2 V))).Adj],
      ∀ {f : V → ℝ} {q : ℝ}, (∀ v, 0 < f v) → (∀ v, f v ≤ 1) →
        (H.deleteEdges (E' : Set (Sym2 V))).signlessLapMatrix ℝ *ᵥ f = q • f →
        2 * ((n : ℝ) - (δ : ℝ) + (k : ℝ) - 1) - 1 ≤ q →
        ∀ x ∈ X, f x ≤ 1 / (4 * (c : ℝ) + 2))
    (hK₀_quad : ∀ f : V → ℝ, f ⬝ᵥ (K₀.signlessLapMatrix ℝ *ᵥ f) ≤
      2 * ((n : ℝ) - (δ : ℝ) + (k : ℝ) - 1) * (f ⬝ᵥ f))
    (hK₀_pos_diff : ∀ {E' : Finset (Sym2 V)}, E' ⊆ core →
      ∀ [DecidableRel (H.deleteEdges (E' : Set (Sym2 V))).Adj],
      (H.deleteEdges (E' : Set (Sym2 V))).edgeFinset \ K₀.edgeFinset =
        (X ×ˢ Y).image fun p ↦ s(p.1, p.2))
    (hK₀_neg_diff : ∀ {E' : Finset (Sym2 V)}, E' ⊆ core →
      ∀ [DecidableRel (H.deleteEdges (E' : Set (Sym2 V))).Adj],
      K₀.edgeFinset \ (H.deleteEdges (E' : Set (Sym2 V))).edgeFinset = E') :
    (H.deleteEdges (E₀ : Set (Sym2 V))).signlessLapSpectralRadius <
      2 * ((n : ℝ) - (δ : ℝ) + (k : ℝ) - 1) := by
  obtain ⟨f, hf_pos, hf_le_one, heig, hX_le_u, hYZ_one_sub⟩ :=
    core_deletion_maximizer_eigenvector_bounds hk hn hcardV hpart hdisjYZ hdisjZX
      hYZ_card hZ_ge hX_card hH_Y hH_deg_Y hH_Z hH_noZX hH_deg_Z
      hcore_sub hcore_card hcore_mk hcore_noX hconn_all hE₀_sub hE₀_card hE₀_max
      hc_pos hc_le_d2 hM_high hclaim2
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := Nat.one_le_cast.mpr hc_pos
  have hden_pos : 0 < 4 * (c : ℝ) + 2 := by linarith only [hc1]
  let u : ℝ := 1 / (4 * (c : ℝ) + 2)
  have hu_le_one : u ≤ 1 := by
    dsimp [u]
    rw [div_le_one hden_pos]
    linarith only [hc1]
  have hdiff_pos_set := hK₀_pos_diff hE₀_sub
  have hdiff_neg_set := hK₀_neg_diff hE₀_sub
  have hpos_card :
      ((H.deleteEdges (E₀ : Set (Sym2 V))).edgeFinset \ K₀.edgeFinset).card = c := by
    rw [hdiff_pos_set, Finset.card_image_of_injOn]
    · rw [Finset.card_product, hXY_card]
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hp₁ hp₂
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨_, h2⟩
      · exact Prod.ext h1 h2
      · exfalso; exact Finset.disjoint_left.mp hdisjYX hp₁.2 (by rw [h2]; exact hp₂.1)
  have hneg_card :
      (K₀.edgeFinset \ (H.deleteEdges (E₀ : Set (Sym2 V))).edgeFinset).card = M := by
    rw [hdiff_neg_set, hE₀_card]
  refine quad_lt_of_edge_diff_bounds hf_pos heig (hK₀_quad f)
    hpos_card ?_ hneg_card ?_ hc_pos hM_low le_rfl
  · intro e he
    rw [hdiff_pos_set, Finset.mem_image] at he
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := he
    rw [Finset.mem_product] at hxy
    simp only [Sym2.lift_mk]
    exact add_sq_le_one_add_u_sq (hf_pos x).le (hf_pos y).le (hX_le_u x hxy.1) (hf_le_one y)
  · intro e he
    rw [hdiff_neg_set] at he
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Sym2.lift_mk]
      have haX := hcore_noX s(a, b) (hE₀_sub he) a (Sym2.mem_mk_left a b)
      have hbX := hcore_noX s(a, b) (hE₀_sub he) b (Sym2.mem_mk_right a b)
      have haYZ : a ∈ Y ∪ Z :=
        (Finset.mem_union.mp (hpart ▸ Finset.mem_univ a)).resolve_right haX
      have hbYZ : b ∈ Y ∪ Z :=
        (Finset.mem_union.mp (hpart ▸ Finset.mem_univ b)).resolve_right hbX
      have ha1 : 1 - u ≤ f a := by
        have h := hYZ_one_sub a haYZ
        dsimp [u] at *
        linarith only [h]
      have hb1 : 1 - u ≤ f b := by
        have h := hYZ_one_sub b hbYZ
        dsimp [u] at *
        linarith only [h]
      exact one_sub_u_sq_le_add_sq (sub_nonneg.mpr hu_le_one) ha1 hb1

private lemma m_le_choose_two {n k δ M : ℕ} (hk : k + 2 ≤ δ)
    (hn : 2 * (δ + 2) ^ 4 + 20 ≤ n) (hM_high : 4 * M ≤ δ * (δ - k) + 4) :
    M ≤ (n - δ + k).choose 2 := by
  obtain ⟨hpow24, _, _⟩ := pow_four_bounds (show 2 ≤ δ by omega)
  have hdk4 : δ * (δ - k) ≤ (δ + 2) ^ 4 := (mul_sub_le_add_two_sq hk).trans hpow24
  have hch : (δ + 2) ^ 2 ≤ (n - δ + k).choose 2 := sq_add_two_le_choose_two (by omega)
  have hdk2 : δ * (δ - k) ≤ (δ + 2) ^ 2 := mul_sub_le_add_two_sq hk
  have hsq_ge : 4 ≤ (δ + 2) ^ 2 := by nlinarith
  omega

private lemma exists_core_maximizer {V : Type*} [Fintype V]
    (H : SimpleGraph V) (core : Finset (Sym2 V)) {M : ℕ} (hM_le : M ≤ core.card) :
    ∃ E₀ ⊆ core, E₀.card = M ∧
      ∀ E' ∈ core.powersetCard M,
        ∀ [DecidableRel (H.deleteEdges (E' : Set (Sym2 V))).Adj],
        ∀ [DecidableRel (H.deleteEdges (E₀ : Set (Sym2 V))).Adj],
          (H.deleteEdges (E' : Set (Sym2 V))).signlessLapSpectralRadius ≤
            (H.deleteEdges (E₀ : Set (Sym2 V))).signlessLapSpectralRadius := by
  classical
  let qOf : Finset (Sym2 V) → ℝ := fun E' ↦
    let _ := Classical.decRel (H.deleteEdges (E' : Set (Sym2 V))).Adj
    (H.deleteEdges (E' : Set (Sym2 V))).signlessLapSpectralRadius
  have hne : (core.powersetCard M).Nonempty := Finset.powersetCard_nonempty.mpr hM_le
  obtain ⟨E₀, hE₀_mem, hE₀_max⟩ := Finset.exists_max_image (core.powersetCard M) qOf hne
  rw [Finset.mem_powersetCard] at hE₀_mem
  refine ⟨E₀, hE₀_mem.1, hE₀_mem.2, fun E' hE' _ _ ↦ ?_⟩
  exact (signlessLapSpectralRadius_congr _ _).le.trans
    ((hE₀_max E' hE').trans (signlessLapSpectralRadius_congr _ _).le)

/-- Shared extremizer + Perron-eigenvector core-deletion bound for `HGraph` and `LGraph`. -/
private lemma core_deletion_bound_of_partition {V : Type*} [Fintype V] [DecidableEq V]
    {H K₀ : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel K₀.Adj]
    {Y Z X : Finset V} {core E₁ : Finset (Sym2 V)} {n k δ M c : ℕ}
    [DecidableRel (H.deleteEdges (E₁ : Set (Sym2 V))).Adj]
    (hk : k + 2 ≤ δ) (hn : 2 * (δ + 2) ^ 4 + 20 ≤ n)
    (hcardV : Fintype.card V = n) (hpart : Y ∪ Z ∪ X = Finset.univ)
    (hdisjYZ : Disjoint Y Z) (hdisjYX : Disjoint Y X) (hdisjZX : Disjoint Z X)
    (hYZ_card : (Y ∪ Z).card = n - δ + k) (hZ_ge : n + k - 2 * δ ≤ Z.card)
    (hX_card : X.card = δ - k) (hXY_card : X.card * Y.card = c)
    (hH_Y : ∀ y ∈ Y, ∀ w : V, w ≠ y → H.Adj y w)
    (hH_deg_Y : ∀ y ∈ Y, H.degree y = n - 1)
    (hH_Z : ∀ z ∈ Z, ∀ w ∈ Y ∪ Z, w ≠ z → H.Adj z w)
    (hH_noZX : ∀ z ∈ Z, ∀ x ∈ X, ¬ H.Adj z x)
    (hH_deg_Z : ∀ z ∈ Z, H.degree z = n - δ + k - 1)
    (hcore_sub : core ⊆ H.edgeFinset) (hcore_card : core.card = (n - δ + k).choose 2)
    (hcore_mk : ∀ u v, H.Adj u v → u ∉ X → v ∉ X → s(u, v) ∈ core)
    (hcore_noX : ∀ e ∈ core, ∀ v ∈ e, v ∉ X)
    (hconn_all : ∀ E' ⊆ core, E'.card = M → (H.deleteEdges (E' : Set (Sym2 V))).Connected)
    (hE₁ : E₁ ⊆ core) (hcard₁ : E₁.card = M)
    (hc_pos : 1 ≤ c) (hc_le_d2 : c ≤ δ ^ 2)
    (hM_low : c + 1 ≤ 4 * M) (hM_high : 4 * M ≤ δ * (δ - k) + 4)
    (hclaim2 : ∀ {E' : Finset (Sym2 V)}, E' ⊆ core → E'.card = M →
      ∀ [DecidableRel (H.deleteEdges (E' : Set (Sym2 V))).Adj],
      ∀ {f : V → ℝ} {q : ℝ}, (∀ v, 0 < f v) → (∀ v, f v ≤ 1) →
        (H.deleteEdges (E' : Set (Sym2 V))).signlessLapMatrix ℝ *ᵥ f = q • f →
        2 * ((n : ℝ) - (δ : ℝ) + (k : ℝ) - 1) - 1 ≤ q →
        ∀ x ∈ X, f x ≤ 1 / (4 * (c : ℝ) + 2))
    (hK₀_quad : ∀ f : V → ℝ, f ⬝ᵥ (K₀.signlessLapMatrix ℝ *ᵥ f) ≤
      2 * ((n : ℝ) - (δ : ℝ) + (k : ℝ) - 1) * (f ⬝ᵥ f))
    (hK₀_pos_diff : ∀ {E' : Finset (Sym2 V)}, E' ⊆ core →
      ∀ [DecidableRel (H.deleteEdges (E' : Set (Sym2 V))).Adj],
      (H.deleteEdges (E' : Set (Sym2 V))).edgeFinset \ K₀.edgeFinset =
        (X ×ˢ Y).image fun p ↦ s(p.1, p.2))
    (hK₀_neg_diff : ∀ {E' : Finset (Sym2 V)}, E' ⊆ core →
      ∀ [DecidableRel (H.deleteEdges (E' : Set (Sym2 V))).Adj],
      K₀.edgeFinset \ (H.deleteEdges (E' : Set (Sym2 V))).edgeFinset = E') :
    (H.deleteEdges (E₁ : Set (Sym2 V))).signlessLapSpectralRadius <
      2 * ((n : ℝ) - (δ : ℝ) + (k : ℝ) - 1) := by
  have hM_le_core : M ≤ core.card :=
    (m_le_choose_two hk hn hM_high).trans_eq hcore_card.symm
  obtain ⟨E₀, hE₀_sub, hE₀_card, hE₀_max⟩ := exists_core_maximizer H core hM_le_core
  let _ := Classical.decRel (H.deleteEdges (E₀ : Set (Sym2 V))).Adj
  have hle_max :
      (H.deleteEdges (E₁ : Set (Sym2 V))).signlessLapSpectralRadius ≤
        (H.deleteEdges (E₀ : Set (Sym2 V))).signlessLapSpectralRadius :=
    hE₀_max E₁ (Finset.mem_powersetCard.mpr ⟨hE₁, hcard₁⟩)
  exact lt_of_le_of_lt hle_max
    (core_deletion_maximizer_lt hk hn hcardV hpart hdisjYZ hdisjYX hdisjZX
      hYZ_card hZ_ge hX_card hXY_card hH_Y hH_deg_Y hH_Z hH_noZX hH_deg_Z
      hcore_sub hcore_card hcore_mk hcore_noX hconn_all hE₀_sub hE₀_card
      (fun E' hE' _ ↦ hE₀_max E' hE')
      hc_pos hc_le_d2 hM_low hM_high hclaim2 hK₀_quad hK₀_pos_diff hK₀_neg_diff)

/-- Two-parameter core-deletion bound for arbitrary `δ ^ 2 + 2 * δ + 4 ≤ n`. -/
private lemma core_deletion_bound_of_partition_two {V : Type*} [Fintype V] [DecidableEq V]
    {H K₀ : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel K₀.Adj]
    {Y Z X : Finset V} {core E₁ : Finset (Sym2 V)} {n k δ M c : ℕ}
    [DecidableRel (H.deleteEdges (E₁ : Set (Sym2 V))).Adj]
    (hk : k + 2 ≤ δ) (hn : δ ^ 2 + 2 * δ + 4 ≤ n)
    (hcardV : Fintype.card V = n) (hpart : Y ∪ Z ∪ X = Finset.univ)
    (hdisjYZ : Disjoint Y Z) (hdisjYX : Disjoint Y X) (hdisjZX : Disjoint Z X)
    (hYZ_card : (Y ∪ Z).card = n - δ + k) (hZ_ge : n + k - 2 * δ ≤ Z.card)
    (hX_card : X.card = δ - k) (hXY_card : X.card * Y.card = c)
    (hH_Y : ∀ y ∈ Y, ∀ w : V, w ≠ y → H.Adj y w)
    (hH_deg_Y : ∀ y ∈ Y, H.degree y = n - 1)
    (hH_Z : ∀ z ∈ Z, ∀ w ∈ Y ∪ Z, w ≠ z → H.Adj z w)
    (hH_noZX : ∀ z ∈ Z, ∀ x ∈ X, ¬ H.Adj z x)
    (hH_deg_Z : ∀ z ∈ Z, H.degree z = n - δ + k - 1)
    (hcore_sub : core ⊆ H.edgeFinset) (hcore_card : core.card = (n - δ + k).choose 2)
    (hcore_mk : ∀ u v, H.Adj u v → u ∉ X → v ∉ X → s(u, v) ∈ core)
    (hcore_noX : ∀ e ∈ core, ∀ v ∈ e, v ∉ X)
    (hconn_all : ∀ E' ⊆ core, E'.card = M → (H.deleteEdges (E' : Set (Sym2 V))).Connected)
    (hE₁ : E₁ ⊆ core) (hcard₁ : E₁.card = M)
    (hM_le_ch : M ≤ (n - δ + k).choose 2) (h4M_le : 4 * M ≤ n - δ + k)
    (hM_high : 4 * M ≤ δ * (δ - k) + 4)
    {uX uYZ : ℝ} (huX_lt_one : uX < 1) (huYZ_le_one : uYZ ≤ 1)
    (hclaim2 : ∀ {E' : Finset (Sym2 V)}, E' ⊆ core → E'.card = M →
      ∀ [DecidableRel (H.deleteEdges (E' : Set (Sym2 V))).Adj],
      ∀ {f : V → ℝ} {q : ℝ}, (∀ v, 0 < f v) → (∀ v, f v ≤ 1) →
        (H.deleteEdges (E' : Set (Sym2 V))).signlessLapMatrix ℝ *ᵥ f = q • f →
        2 * ((n : ℝ) - (δ : ℝ) + (k : ℝ) - 1) - 1 ≤ q →
        ∀ x ∈ X, f x ≤ uX)
    (hclaim4_le : ∀ {q : ℝ}, 2 * ((n : ℝ) - (δ : ℝ) + (k : ℝ) - 1) - 1 ≤ q →
      (((δ : ℝ) + 4) * ((δ : ℝ) - (k : ℝ)) + 6) / (2 * (q - (n : ℝ) + 2)) ≤ uYZ)
    (halg : (c : ℝ) * (1 + uX) ^ 2 < 4 * (M : ℝ) * (1 - uYZ) ^ 2)
    (hK₀_quad : ∀ f : V → ℝ, f ⬝ᵥ (K₀.signlessLapMatrix ℝ *ᵥ f) ≤
      2 * ((n : ℝ) - (δ : ℝ) + (k : ℝ) - 1) * (f ⬝ᵥ f))
    (hK₀_pos_diff : ∀ {E' : Finset (Sym2 V)}, E' ⊆ core →
      ∀ [DecidableRel (H.deleteEdges (E' : Set (Sym2 V))).Adj],
      (H.deleteEdges (E' : Set (Sym2 V))).edgeFinset \ K₀.edgeFinset =
        (X ×ˢ Y).image fun p ↦ s(p.1, p.2))
    (hK₀_neg_diff : ∀ {E' : Finset (Sym2 V)}, E' ⊆ core →
      ∀ [DecidableRel (H.deleteEdges (E' : Set (Sym2 V))).Adj],
      K₀.edgeFinset \ (H.deleteEdges (E' : Set (Sym2 V))).edgeFinset = E') :
    (H.deleteEdges (E₁ : Set (Sym2 V))).signlessLapSpectralRadius <
      2 * ((n : ℝ) - (δ : ℝ) + (k : ℝ) - 1) := by
  obtain ⟨E₀, hE₀_sub, hE₀_card, hE₀_max⟩ :=
    exists_core_maximizer H core (hM_le_ch.trans_eq hcore_card.symm)
  let _ := Classical.decRel (H.deleteEdges (E₀ : Set (Sym2 V))).Adj
  have hle_max :
      (H.deleteEdges (E₁ : Set (Sym2 V))).signlessLapSpectralRadius ≤
        (H.deleteEdges (E₀ : Set (Sym2 V))).signlessLapSpectralRadius :=
    hE₀_max E₁ (Finset.mem_powersetCard.mpr ⟨hE₁, hcard₁⟩)
  refine lt_of_le_of_lt hle_max ?_
  have hconn : (H.deleteEdges (E₀ : Set (Sym2 V))).Connected := hconn_all E₀ hE₀_sub hE₀_card
  obtain ⟨f, hf_pos, hf_le_one, hv₀_ex, heig⟩ := exists_pos_max_one_eigenvector hconn
  have hq_claim1 :
      2 * ((n : ℝ) - (δ : ℝ) + (k : ℝ) - 1) - 1 ≤
        (H.deleteEdges (E₀ : Set (Sym2 V))).signlessLapSpectralRadius :=
    claim1_lower_bound hYZ_card (by omega) hcore_sub hcore_card
      (fun e he v hv ↦ by
        have hvX := hcore_noX e he v hv
        have huniv : v ∈ Y ∪ Z ∪ X := hpart ▸ Finset.mem_univ v
        exact (Finset.mem_union.mp huniv).resolve_right hvX)
      hE₀_sub hE₀_card h4M_le
  obtain ⟨hZ₁_ne, hc3a, hc3b⟩ :=
    claim3_of_partition hk hn hcardV hpart hdisjYZ hdisjZX hZ_ge hH_Y hH_Z hH_noZX
      hH_deg_Z hcore_mk hcore_noX hE₀_sub hE₀_card hM_high
      (fun E' hE' _ ↦
        (signlessLapSpectralRadius_congr _ _).le.trans
          ((hE₀_max E' hE').trans (signlessLapSpectralRadius_congr _ _).le))
      hconn hf_pos heig hq_claim1
  have hX_le_u : ∀ x ∈ X, f x ≤ uX := hclaim2 hE₀_sub hE₀_card hf_pos hf_le_one heig hq_claim1
  have hX_lt_one : ∀ x ∈ X, f x < 1 := fun x hx ↦ (hX_le_u x hx).trans_lt huX_lt_one
  have hYZ_one_sub : ∀ w ∈ Y ∪ Z, 1 - f w ≤ uYZ := fun w hw ↦
    (claim4_one_sub_le hk hpart hX_card hH_deg_Y hH_deg_Z
      (fun u hu v hv huv ↦ by
        rcases Finset.mem_union.mp hu with hy | hz
        · exact hH_Y u hy v huv.symm
        · exact hH_Z u hz v hv huv.symm)
      hE₀_card hM_high hf_pos hf_le_one hv₀_ex heig hq_claim1 hn
      hX_lt_one hZ₁_ne hc3a hc3b hw).trans
      (hclaim4_le hq_claim1)
  have hdiff_pos_set := hK₀_pos_diff hE₀_sub
  have hdiff_neg_set := hK₀_neg_diff hE₀_sub
  have hpos_card :
      ((H.deleteEdges (E₀ : Set (Sym2 V))).edgeFinset \ K₀.edgeFinset).card = c := by
    rw [hdiff_pos_set, Finset.card_image_of_injOn]
    · rw [Finset.card_product, hXY_card]
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hp₁ hp₂
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨_, h2⟩
      · exact Prod.ext h1 h2
      · exfalso; exact Finset.disjoint_left.mp hdisjYX hp₁.2 (by rw [h2]; exact hp₂.1)
  have hneg_card :
      (K₀.edgeFinset \ (H.deleteEdges (E₀ : Set (Sym2 V))).edgeFinset).card = M := by
    rw [hdiff_neg_set, hE₀_card]
  refine quad_lt_of_two_edge_diff_bounds hf_pos heig (hK₀_quad f)
    hpos_card ?_ hneg_card ?_ halg
  · intro e he
    rw [hdiff_pos_set, Finset.mem_image] at he
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := he
    rw [Finset.mem_product] at hxy
    simp only [Sym2.lift_mk]
    exact add_sq_le_one_add_u_sq (hf_pos x).le (hf_pos y).le (hX_le_u x hxy.1) (hf_le_one y)
  · intro e he
    rw [hdiff_neg_set] at he
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Sym2.lift_mk]
      have haX := hcore_noX s(a, b) (hE₀_sub he) a (Sym2.mem_mk_left a b)
      have hbX := hcore_noX s(a, b) (hE₀_sub he) b (Sym2.mem_mk_right a b)
      have haYZ : a ∈ Y ∪ Z :=
        (Finset.mem_union.mp (hpart ▸ Finset.mem_univ a)).resolve_right haX
      have hbYZ : b ∈ Y ∪ Z :=
        (Finset.mem_union.mp (hpart ▸ Finset.mem_univ b)).resolve_right hbX
      exact one_sub_u_sq_le_add_sq (sub_nonneg.mpr huYZ_le_one)
        (by linarith [hYZ_one_sub a haYZ]) (by linarith [hYZ_one_sub b hbYZ])

end SharedPerronClaims

/-! ### 3. Case 1: Residual Deletion Family `IsInHFamily2` (`HGraph`) -/

section HFamilyBound

private def hRefGraph (n k δ : ℕ) : SimpleGraph (HGraphVert n k δ) where
  Adj u v := u ≠ v ∧ u ∉ hPartX n k δ ∧ v ∉ hPartX n k δ
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance instDecidableRelHRefGraphAdj (n k δ : ℕ) :
    DecidableRel (hRefGraph n k δ).Adj :=
  fun _ _ ↦ instDecidableAnd

private lemma hRefGraph_le_HGraph (n k δ : ℕ) : hRefGraph n k δ ≤ HGraph n k δ := by
  intro u v ⟨hne, hu, hv⟩
  rcases u with y₁ | (z₁ | x₁) <;> rcases v with y₂ | (z₂ | x₂) <;> simp_all

private lemma hRefGraph_quad_le {n k δ : ℕ} (_hk : k + 2 ≤ δ) (hn : δ ^ 2 + 2 * δ + 4 ≤ n)
    (f : HGraphVert n k δ → ℝ) :
    f ⬝ᵥ ((hRefGraph n k δ).signlessLapMatrix ℝ *ᵥ f) ≤
      2 * ((n : ℝ) - (δ : ℝ) + (k : ℝ) - 1) * (f ⬝ᵥ f) := by
  let YZ := hPartY n k δ ∪ hPartZ n k δ
  have hYZ_card : YZ.card = n - δ + k := by
    rw [Finset.card_union_of_disjoint (disjoint_hPartY_hPartZ n k δ), card_hPartY, card_hPartZ]
    omega
  have hYZ_pos : 0 < YZ.card := by omega
  have : Nonempty YZ := Finset.nonempty_coe_sort.mpr (Finset.card_pos.mp hYZ_pos)
  let fYZ : YZ → ℝ := fun v ↦ f v.1
  have hdisj_YZX : Disjoint YZ (hPartX n k δ) :=
    Finset.disjoint_union_left.mpr ⟨disjoint_hPartY_hPartX n k δ, disjoint_hPartZ_hPartX n k δ⟩
  have hsplit_edges :
      (hRefGraph n k δ).edgeFinset =
        (⊤ : SimpleGraph YZ).edgeFinset.map
          ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩ := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_edgeFinset, mem_edgeSet, Finset.mem_map]
      simp only [hRefGraph, mem_edgeFinset, ne_eq, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hab, haX, hbX⟩
        have haYZ : a ∈ YZ :=
          (Finset.mem_union.mp
            (hPartY_union_hPartZ_union_hPartX n k δ ▸ Finset.mem_univ a)).resolve_right haX
        have hbYZ : b ∈ YZ :=
          (Finset.mem_union.mp
            (hPartY_union_hPartZ_union_hPartX n k δ ▸ Finset.mem_univ b)).resolve_right hbX
        refine ⟨s(⟨a, haYZ⟩, ⟨b, hbYZ⟩), ?_, rfl⟩
        intro h; exact hab (congrArg Subtype.val h)
      · rintro ⟨e', he', hmap⟩
        induction e' using Sym2.ind with
        | _ u v =>
          simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
          have huv : (u : HGraphVert n k δ) ≠ (v : HGraphVert n k δ) :=
            fun h ↦ he' (Subtype.ext h)
          have huX : (u : HGraphVert n k δ) ∉ hPartX n k δ :=
            Finset.disjoint_left.mp hdisj_YZX u.2
          have hvX : (v : HGraphVert n k δ) ∉ hPartX n k δ :=
            Finset.disjoint_left.mp hdisj_YZX v.2
          rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨huv, huX, hvX⟩
          · exact ⟨huv.symm, hvX, huX⟩
  have hquad_eq :
      f ⬝ᵥ ((hRefGraph n k δ).signlessLapMatrix ℝ *ᵥ f) =
        fYZ ⬝ᵥ ((⊤ : SimpleGraph YZ).signlessLapMatrix ℝ *ᵥ fYZ) := by
    rw [dotProduct_signlessLapMatrix_mulVec_eq_sum_edgeFinset,
      dotProduct_signlessLapMatrix_mulVec_eq_sum_edgeFinset,
      hsplit_edges, Finset.sum_map]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ a b => rfl
  have htop_le := (⊤ : SimpleGraph YZ).signlessLapSpectralRadius_dotProduct_mulVec_le fYZ
  rw [signlessLapSpectralRadius_top, Fintype.card_coe, hYZ_card] at htop_le
  have hcast_YZ : (((n - δ + k : ℕ) : ℝ) - 1) = (n : ℝ) - (δ : ℝ) + (k : ℝ) - 1 := by
    have h1 : δ ≤ n := by omega
    rw [Nat.cast_add, Nat.cast_sub h1]
  rw [hcast_YZ] at htop_le
  have hff_YZ : fYZ ⬝ᵥ fYZ ≤ f ⬝ᵥ f := by
    rw [dotProduct, dotProduct, Finset.sum_coe_sort YZ (fun v ↦ f v * f v)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ YZ)
      fun v _ _ ↦ mul_self_nonneg (f v)
  have hcoef_nn : 0 ≤ 2 * ((n : ℝ) - (δ : ℝ) + (k : ℝ) - 1) := by
    have hc : ((δ + 1 : ℕ) : ℝ) ≤ ((n + k : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    push_cast at hc; linarith
  linarith [mul_le_mul_of_nonneg_left hff_YZ hcoef_nn]

/-- **Claim 2 (for `HGraph`)**: for `x ∈ hPartX`, `f x ≤ δ / (q - δ)`. -/
private lemma claim2_hGraph {n k δ : ℕ} (_hk : k + 2 ≤ δ) (hn : δ ^ 2 + 2 * δ + 4 ≤ n)
    {E₀ : Finset (Sym2 (HGraphVert n k δ))} (hE₀ : E₀ ⊆ hGraphCoreEdges n k δ)
    [DecidableRel ((HGraph n k δ).deleteEdges (E₀ : Set (Sym2 (HGraphVert n k δ)))).Adj]
    {f : HGraphVert n k δ → ℝ} {q : ℝ}
    (hf_le_one : ∀ v, f v ≤ 1)
    (heig :
      ((HGraph n k δ).deleteEdges (E₀ : Set (Sym2 (HGraphVert n k δ)))).signlessLapMatrix ℝ *ᵥ f =
        q • f)
    (hq : 2 * ((n : ℝ) - (δ : ℝ) + (k : ℝ) - 1) - 1 ≤ q)
    {x : HGraphVert n k δ} (hx : x ∈ hPartX n k δ) :
    f x ≤ (δ : ℝ) / (q - (δ : ℝ)) := by
  let G₀ := (HGraph n k δ).deleteEdges (E₀ : Set (Sym2 (HGraphVert n k δ)))
  obtain ⟨ix, rfl⟩ := mem_hPartX.mp hx
  have hdeg : G₀.degree (.inr (.inr ix)) = δ := degree_HGraph_deleteEdges_inr_inr hE₀ ix
  have hrow := signlessLapSpectralRadius_mulVec_apply heig (.inr (.inr ix))
  rw [hdeg] at hrow
  have hsum_le : ∑ w ∈ G₀.neighborFinset (.inr (.inr ix)), f w ≤ (δ : ℝ) := by
    calc ∑ w ∈ G₀.neighborFinset (.inr (.inr ix)), f w
        ≤ ∑ _ ∈ G₀.neighborFinset (.inr (.inr ix)), (1 : ℝ) :=
          Finset.sum_le_sum fun w _ ↦ hf_le_one w
      _ = (G₀.degree (.inr (.inr ix)) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_neighborFinset_eq_degree]
      _ = (δ : ℝ) := by rw [hdeg]
  have hq_δ : 0 < q - (δ : ℝ) := by
    have hc : ((2 * δ + 4 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    push_cast at hc; linarith
  rw [le_div_iff₀ hq_δ]
  linarith

private lemma hGraph_deleteEdges_sdiff_hRefGraph {n k δ : ℕ}
    {E₀ : Finset (Sym2 (HGraphVert n k δ))} (hE₀ : E₀ ⊆ hGraphCoreEdges n k δ)
    [DecidableRel ((HGraph n k δ).deleteEdges (E₀ : Set (Sym2 (HGraphVert n k δ)))).Adj] :
    ((HGraph n k δ).deleteEdges (E₀ : Set (Sym2 (HGraphVert n k δ)))).edgeFinset \
        (hRefGraph n k δ).edgeFinset =
      (hPartX n k δ ×ˢ hPartY n k δ).image fun p ↦ s(p.1, p.2) := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    rw [Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet, mem_edgeFinset, mem_edgeSet,
      deleteEdges_adj, Finset.mem_coe, Finset.mem_image]
    dsimp only [hRefGraph]
    simp only [Finset.mem_product, Sym2.eq_iff]
    constructor
    · rintro ⟨⟨hab, _⟩, hnK⟩
      rcases a with ya | (za | xa) <;> rcases b with yb | (zb | xb)
      · exfalso; exact hnK ⟨fun h ↦ hab (by cases h; rfl), by simp, by simp⟩
      · exfalso; exact hnK ⟨by simp, by simp, by simp⟩
      · exact ⟨(.inr (.inr xb), .inl ya), ⟨by simp, by simp⟩, Or.inr ⟨rfl, rfl⟩⟩
      · exfalso; exact hnK ⟨by simp, by simp, by simp⟩
      · exfalso; exact hnK ⟨fun h ↦ hab (by cases h; rfl), by simp, by simp⟩
      · simp at hab
      · exact ⟨(.inr (.inr xa), .inl yb), ⟨by simp, by simp⟩, Or.inl ⟨rfl, rfl⟩⟩
      · simp at hab
      · simp at hab
    · rintro ⟨⟨x, y⟩, ⟨hxX, hyY⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · obtain ⟨ix, rfl⟩ := mem_hPartX.mp hxX
        obtain ⟨iy, rfl⟩ := mem_hPartY.mp hyY
        refine ⟨⟨by simp, fun hm ↦ ?_⟩, by simp⟩
        exact (mem_hGraphCoreEdges.mp (hE₀ hm)).2 (.inr (.inr ix))
          (Sym2.mem_mk_left _ _) (by simp)
      · obtain ⟨ix, rfl⟩ := mem_hPartX.mp hxX
        obtain ⟨iy, rfl⟩ := mem_hPartY.mp hyY
        refine ⟨⟨by simp, fun hm ↦ ?_⟩, by simp⟩
        exact (mem_hGraphCoreEdges.mp (hE₀ hm)).2 (.inr (.inr ix))
          (Sym2.mem_mk_right _ _) (by simp)

private lemma hRefGraph_sdiff_hGraph_deleteEdges {n k δ : ℕ}
    {E₀ : Finset (Sym2 (HGraphVert n k δ))} (hE₀ : E₀ ⊆ hGraphCoreEdges n k δ)
    [DecidableRel ((HGraph n k δ).deleteEdges (E₀ : Set (Sym2 (HGraphVert n k δ)))).Adj] :
    (hRefGraph n k δ).edgeFinset \
        ((HGraph n k δ).deleteEdges (E₀ : Set (Sym2 (HGraphVert n k δ)))).edgeFinset = E₀ := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    rw [Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet, mem_edgeFinset, mem_edgeSet,
      deleteEdges_adj, Finset.mem_coe]
    constructor
    · rintro ⟨hK, hnG⟩
      by_contra hnot
      exact hnG ⟨hRefGraph_le_HGraph n k δ hK, hnot⟩
    · intro hm
      have hcore := mem_hGraphCoreEdges.mp (hE₀ hm)
      have hadj : (HGraph n k δ).Adj a b := mem_edgeFinset.mp hcore.1
      refine ⟨⟨hadj.ne, hcore.2 a (Sym2.mem_mk_left a b),
        hcore.2 b (Sym2.mem_mk_right a b)⟩, ?_⟩
      intro hG; exact hG.2 hm

/-- Exact-`M₀` core deletion bound for `HGraph n k δ` (`M₀ = δ * (δ - k) / 4 + 1`). -/
theorem signlessLapSpectralRadius_HGraph_deleteEdges_lt {n k δ : ℕ}
    (hk : k + 2 ≤ δ) (hn : 2 * (δ + 2) ^ 4 + 20 ≤ n)
    {E₁ : Finset (Sym2 (HGraphVert n k δ))}
    [DecidableRel ((HGraph n k δ).deleteEdges (E₁ : Set (Sym2 (HGraphVert n k δ)))).Adj]
    (hE₁ : E₁ ⊆ hGraphCoreEdges n k δ) (hcard₁ : E₁.card = δ * (δ - k) / 4 + 1) :
    ((HGraph n k δ).deleteEdges (E₁ : Set (Sym2 (HGraphVert n k δ)))).signlessLapSpectralRadius <
      2 * ((n : ℝ) - (δ : ℝ) + (k : ℝ) - 1) := by
  obtain ⟨hpow24, _, hδ_pow⟩ := pow_four_bounds (show 2 ≤ δ by omega)
  have hn_sq : δ ^ 2 + 2 * δ + 4 ≤ n := by nlinarith [hpow24]
  have hdk4 : δ * (δ - k) ≤ (δ + 2) ^ 4 := (mul_sub_le_add_two_sq hk).trans hpow24
  have hc_pos : 1 ≤ δ * (δ - k) := Nat.mul_pos (by omega) (by omega)
  have hc_le_d2 : δ * (δ - k) ≤ δ ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_left δ (Nat.sub_le δ k)
  refine core_deletion_bound_of_partition
    (H := HGraph n k δ) (K₀ := hRefGraph n k δ) (Y := hPartY n k δ) (Z := hPartZ n k δ)
    (X := hPartX n k δ) (core := hGraphCoreEdges n k δ)
    (M := δ * (δ - k) / 4 + 1) (c := δ * (δ - k))
    hk hn (card_HGraphVert (by omega) (by omega)) (hPartY_union_hPartZ_union_hPartX n k δ)
    (disjoint_hPartY_hPartZ n k δ) (disjoint_hPartY_hPartX n k δ) (disjoint_hPartZ_hPartX n k δ)
    (by rw [Finset.card_union_of_disjoint (disjoint_hPartY_hPartZ n k δ), card_hPartY, card_hPartZ]
        omega)
    (by rw [card_hPartZ])
    (card_hPartX n k δ)
    (by rw [card_hPartX, card_hPartY]; ring)
    (fun y hy w hwy ↦ by
      obtain ⟨iy, rfl⟩ := mem_hPartY.mp hy
      rcases w with iy' | zw
      · exact (HGraph_adj_inl).mpr fun h ↦ hwy (congrArg Sum.inl h.symm)
      · exact HGraph_adj_inl_inr iy zw)
    (fun y hy ↦ by
      obtain ⟨iy, rfl⟩ := mem_hPartY.mp hy
      exact degree_HGraph_inl_of_le (by omega) (by omega) iy)
    (fun z hz w hw hwz ↦ by
      obtain ⟨iz, rfl⟩ := mem_hPartZ.mp hz
      rcases Finset.mem_union.mp hw with hy | hz'
      · obtain ⟨iy, rfl⟩ := mem_hPartY.mp hy; exact HGraph_adj_inr_inl _ iy
      · obtain ⟨iz', rfl⟩ := mem_hPartZ.mp hz'
        exact (HGraph_adj_inr_inl_inr_inl).mpr fun h ↦ hwz (by rw [h]))
    (fun z hz x hx hadj ↦ by
      obtain ⟨iz, rfl⟩ := mem_hPartZ.mp hz
      obtain ⟨ix, rfl⟩ := mem_hPartX.mp hx
      exact (HGraph_adj_inr_inl_inr_inr iz ix).mp hadj)
    (fun z hz ↦ by
      obtain ⟨iz, rfl⟩ := mem_hPartZ.mp hz
      exact degree_HGraph_inr_inl_of_le (by omega) (by omega) iz)
    (hGraphCoreEdges_subset n k δ) (card_hGraphCoreEdges (by omega) (by omega))
    (fun u v hadj huX hvX ↦ mk_mem_hGraphCoreEdges.mpr ⟨hadj, huX, hvX⟩)
    (fun e he v hv ↦ (mem_hGraphCoreEdges.mp he).2 v hv)
    (fun E' hE' hcard' ↦ connected_HGraph_deleteEdges (by omega) (by omega) hE' (by omega))
    hE₁ hcard₁ hc_pos hc_le_d2 (by omega) (by omega)
    (fun {E'} hE' _ _ {f q} _ hf_le_one heig hq_claim1 x hx ↦
      (claim2_hGraph hk hn_sq hE' hf_le_one heig hq_claim1 hx).trans
        (claim2_hGraph_ratio_le_u (Nat.cast_nonneg k) (by exact_mod_cast hk)
          (Nat.cast_pos.mpr hc_pos) (by exact_mod_cast hc_le_d2) (by exact_mod_cast hn) hq_claim1))
    (hRefGraph_quad_le hk hn_sq)
    (fun hE' ↦ hGraph_deleteEdges_sdiff_hRefGraph hE')
    (fun hE' ↦ hRefGraph_sdiff_hGraph_deleteEdges hE')

/-- **Lemma 4.2 (`\label{lem32}`, $\mathcal{H}_{n,k,\delta}^{(2)}$ case)**: for `k + 2 ≤ δ` and
`2 * (δ + 2) ^ 4 + 20 ≤ n`, every graph `G` in `IsInHFamily2 n k δ` satisfies
`G.signlessLapSpectralRadius < 2 * ((n : ℝ) - δ + k - 1)`. -/
theorem signlessLapSpectralRadius_lt_of_isInHFamily2
    {n k δ : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hk : k + 2 ≤ δ) (hn : 2 * (δ + 2) ^ 4 + 20 ≤ n) (hG : IsInHFamily2 n k δ G) :
    G.signlessLapSpectralRadius < 2 * ((n : ℝ) - (δ : ℝ) + (k : ℝ) - 1) := by
  classical
  obtain ⟨hpow24, _, hδ_pow⟩ := pow_four_bounds (show 2 ≤ δ by omega)
  have hdk4 : δ * (δ - k) ≤ (δ + 2) ^ 4 := (mul_sub_le_add_two_sq hk).trans hpow24
  have hM : δ * (δ - k) / 4 + 3 ≤ n - δ + k := by omega
  obtain ⟨E₀, hE₀, hcard, _, hsub⟩ :=
    IsInHFamily2.exists_connected_isSpanningSubgraphOf_exact_deleteEdges
      (by omega) (by omega) hM hG
  exact lt_of_le_of_lt hsub.signlessLapSpectralRadius_le
    (signlessLapSpectralRadius_HGraph_deleteEdges_lt hk hn hE₀ hcard)

end HFamilyBound

/-! ### 4. Case 2: Residual Deletion Family `IsInLFamily2` (`LGraph`) -/

section LFamilyBound

private def lRefGraph (n k δ : ℕ) : SimpleGraph (LGraphVert n k δ) where
  Adj u v := u ≠ v ∧
    ((u ∉ lPartX n k δ ∧ v ∉ lPartX n k δ) ∨ (u ∈ lPartX n k δ ∧ v ∈ lPartX n k δ))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.elim (fun h1 ↦ Or.inl ⟨h1.2, h1.1⟩)
    (fun h2 ↦ Or.inr ⟨h2.2, h2.1⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance instDecidableRelLRefGraphAdj (n k δ : ℕ) :
    DecidableRel (lRefGraph n k δ).Adj :=
  fun _ _ ↦ instDecidableAnd

private lemma lRefGraph_le_LGraph (n k δ : ℕ) : lRefGraph n k δ ≤ LGraph n k δ := by
  intro u v ⟨hne, h⟩
  rcases u with y₁ | (z₁ | x₁) <;> rcases v with y₂ | (z₂ | x₂) <;> simp_all

private lemma lRefGraph_quad_le {n k δ : ℕ} (hk : k + 2 ≤ δ) (hn : δ ^ 2 + 2 * δ + 4 ≤ n)
    (f : LGraphVert n k δ → ℝ) :
    f ⬝ᵥ ((lRefGraph n k δ).signlessLapMatrix ℝ *ᵥ f) ≤
      2 * ((n : ℝ) - (δ : ℝ) + (k : ℝ) - 1) * (f ⬝ᵥ f) := by
  let YZ := lPartY n k δ ∪ lPartZ n k δ
  let X := lPartX n k δ
  have hYZ_card : YZ.card = n - δ + k := by
    rw [Finset.card_union_of_disjoint (disjoint_lPartY_lPartZ n k δ), card_lPartY, card_lPartZ]
    omega
  have hX_card : X.card = δ - k := card_lPartX n k δ
  have hYZ_pos : 0 < YZ.card := by omega
  have hX_pos : 0 < X.card := by omega
  have : Nonempty YZ := Finset.nonempty_coe_sort.mpr (Finset.card_pos.mp hYZ_pos)
  have : Nonempty X := Finset.nonempty_coe_sort.mpr (Finset.card_pos.mp hX_pos)
  let fYZ : YZ → ℝ := fun v ↦ f v.1
  let fX : X → ℝ := fun v ↦ f v.1
  have hdisj_YZX : Disjoint YZ X :=
    Finset.disjoint_union_left.mpr ⟨disjoint_lPartY_lPartX n k δ, disjoint_lPartZ_lPartX n k δ⟩
  have hsplit_edges :
      (lRefGraph n k δ).edgeFinset =
        ((⊤ : SimpleGraph YZ).edgeFinset.map
          ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩) ∪
        ((⊤ : SimpleGraph X).edgeFinset.map
          ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_edgeFinset, mem_edgeSet, Finset.mem_union, Finset.mem_map, Finset.mem_map]
      simp only [lRefGraph, mem_edgeFinset, ne_eq, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hab, ⟨haX, hbX⟩ | ⟨haX, hbX⟩⟩
        · have haYZ : a ∈ YZ :=
            (Finset.mem_union.mp
              (lPartY_union_lPartZ_union_lPartX n k δ ▸ Finset.mem_univ a)).resolve_right haX
          have hbYZ : b ∈ YZ :=
            (Finset.mem_union.mp
              (lPartY_union_lPartZ_union_lPartX n k δ ▸ Finset.mem_univ b)).resolve_right hbX
          left
          refine ⟨s(⟨a, haYZ⟩, ⟨b, hbYZ⟩), ?_, rfl⟩
          intro h; exact hab (congrArg Subtype.val h)
        · right
          refine ⟨s(⟨a, haX⟩, ⟨b, hbX⟩), ?_, rfl⟩
          intro h; exact hab (congrArg Subtype.val h)
      · rintro (⟨e', he', hmap⟩ | ⟨e', he', hmap⟩)
        · induction e' using Sym2.ind with
          | _ u v =>
            simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
            have huv : (u : LGraphVert n k δ) ≠ (v : LGraphVert n k δ) :=
              fun h ↦ he' (Subtype.ext h)
            have huX : (u : LGraphVert n k δ) ∉ X :=
              Finset.disjoint_left.mp hdisj_YZX u.2
            have hvX : (v : LGraphVert n k δ) ∉ X :=
              Finset.disjoint_left.mp hdisj_YZX v.2
            rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨huv, Or.inl ⟨huX, hvX⟩⟩
            · exact ⟨huv.symm, Or.inl ⟨hvX, huX⟩⟩
        · induction e' using Sym2.ind with
          | _ u v =>
            simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
            have huv : (u : LGraphVert n k δ) ≠ (v : LGraphVert n k δ) :=
              fun h ↦ he' (Subtype.ext h)
            rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨huv, Or.inr ⟨u.2, v.2⟩⟩
            · exact ⟨huv.symm, Or.inr ⟨v.2, u.2⟩⟩
  have hdisj_edges :
      Disjoint
        ((⊤ : SimpleGraph YZ).edgeFinset.map
          ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩)
        ((⊤ : SimpleGraph X).edgeFinset.map
          ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨e₁, _, rfl⟩ := Finset.mem_map.mp he1
    obtain ⟨e₂, _, heq⟩ := Finset.mem_map.mp he2
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        simp only [Function.Embedding.coeFn_mk, Sym2.map_mk] at heq
        rw [Sym2.eq_iff] at heq
        have hu1 : (u₁ : LGraphVert n k δ) ∉ X :=
          Finset.disjoint_left.mp hdisj_YZX u₁.2
        rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hu1 (by rw [← h1]; exact u₂.2)
        · exact hu1 (by rw [← h2]; exact v₂.2)
  have hquad_split :
      f ⬝ᵥ ((lRefGraph n k δ).signlessLapMatrix ℝ *ᵥ f) =
        fYZ ⬝ᵥ ((⊤ : SimpleGraph YZ).signlessLapMatrix ℝ *ᵥ fYZ) +
          fX ⬝ᵥ ((⊤ : SimpleGraph X).signlessLapMatrix ℝ *ᵥ fX) := by
    rw [dotProduct_signlessLapMatrix_mulVec_eq_sum_edgeFinset,
      dotProduct_signlessLapMatrix_mulVec_eq_sum_edgeFinset,
      dotProduct_signlessLapMatrix_mulVec_eq_sum_edgeFinset,
      hsplit_edges, Finset.sum_union hdisj_edges, Finset.sum_map, Finset.sum_map]
    congr 1
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with | _ a b => rfl
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with | _ a b => rfl
  have htop_YZ := (⊤ : SimpleGraph YZ).signlessLapSpectralRadius_dotProduct_mulVec_le fYZ
  rw [signlessLapSpectralRadius_top, Fintype.card_coe, hYZ_card] at htop_YZ
  have htop_X := (⊤ : SimpleGraph X).signlessLapSpectralRadius_dotProduct_mulVec_le fX
  rw [signlessLapSpectralRadius_top, Fintype.card_coe, hX_card] at htop_X
  have hcast_YZ : (((n - δ + k : ℕ) : ℝ) - 1) = (n : ℝ) - (δ : ℝ) + (k : ℝ) - 1 := by
    have h1 : δ ≤ n := by omega
    rw [Nat.cast_add, Nat.cast_sub h1]
  have hcast_X : (((δ - k : ℕ) : ℝ) - 1) = (δ : ℝ) - (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
  rw [hcast_YZ] at htop_YZ
  rw [hcast_X] at htop_X
  have hX_le_YZ :
      2 * ((δ : ℝ) - (k : ℝ) - 1) ≤ 2 * ((n : ℝ) - (δ : ℝ) + (k : ℝ) - 1) := by
    have hc : ((2 * δ : ℕ) : ℝ) ≤ ((n + 2 * k : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    push_cast at hc; linarith
  have hff_X_nn : 0 ≤ fX ⬝ᵥ fX := by
    rw [dotProduct]; exact Finset.sum_nonneg fun v _ ↦ mul_self_nonneg (fX v)
  have hff_split : fYZ ⬝ᵥ fYZ + fX ⬝ᵥ fX = f ⬝ᵥ f := by
    rw [dotProduct, dotProduct, dotProduct,
      Finset.sum_coe_sort YZ (fun v ↦ f v * f v),
      Finset.sum_coe_sort X (fun v ↦ f v * f v),
      ← Finset.sum_union hdisj_YZX,
      lPartY_union_lPartZ_union_lPartX]
  calc f ⬝ᵥ ((lRefGraph n k δ).signlessLapMatrix ℝ *ᵥ f)
      = fYZ ⬝ᵥ ((⊤ : SimpleGraph YZ).signlessLapMatrix ℝ *ᵥ fYZ) +
          fX ⬝ᵥ ((⊤ : SimpleGraph X).signlessLapMatrix ℝ *ᵥ fX) := hquad_split
    _ ≤ 2 * ((n : ℝ) - (δ : ℝ) + (k : ℝ) - 1) * (fYZ ⬝ᵥ fYZ) +
          2 * ((δ : ℝ) - (k : ℝ) - 1) * (fX ⬝ᵥ fX) := add_le_add htop_YZ htop_X
    _ ≤ 2 * ((n : ℝ) - (δ : ℝ) + (k : ℝ) - 1) * (fYZ ⬝ᵥ fYZ) +
          2 * ((n : ℝ) - (δ : ℝ) + (k : ℝ) - 1) * (fX ⬝ᵥ fX) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hX_le_YZ hff_X_nn)
    _ = 2 * ((n : ℝ) - (δ : ℝ) + (k : ℝ) - 1) * (f ⬝ᵥ f) := by
        rw [← mul_add, hff_split]

/-- **Claim 2 (for `LGraph`)**: for `x ∈ lPartX`, `f x ≤ (k + 1) / (q - 2 * δ + k + 1)`. -/
private lemma claim2_lGraph {n k δ : ℕ} (hk : k + 2 ≤ δ) (hn : δ ^ 2 + 2 * δ + 4 ≤ n)
    {E₀ : Finset (Sym2 (LGraphVert n k δ))} (hE₀ : E₀ ⊆ lGraphCoreEdges n k δ)
    [DecidableRel ((LGraph n k δ).deleteEdges (E₀ : Set (Sym2 (LGraphVert n k δ)))).Adj]
    {f : LGraphVert n k δ → ℝ} {q : ℝ}
    (hf_nn : ∀ v, 0 ≤ f v) (hf_le_one : ∀ v, f v ≤ 1)
    (heig :
      ((LGraph n k δ).deleteEdges (E₀ : Set (Sym2 (LGraphVert n k δ)))).signlessLapMatrix ℝ *ᵥ f =
        q • f)
    (hq : 2 * ((n : ℝ) - (δ : ℝ) + (k : ℝ) - 1) - 1 ≤ q)
    {x : LGraphVert n k δ} (hx : x ∈ lPartX n k δ) :
    f x ≤ ((k : ℝ) + 1) / (q - 2 * (δ : ℝ) + (k : ℝ) + 1) := by
  let G₀ := (LGraph n k δ).deleteEdges (E₀ : Set (Sym2 (LGraphVert n k δ)))
  have hX_ne : (lPartX n k δ).Nonempty := ⟨x, hx⟩
  obtain ⟨x₀, hx₀, hx₀_max⟩ := Finset.exists_max_image (lPartX n k δ) f hX_ne
  obtain ⟨ix₀, rfl⟩ := mem_lPartX.mp hx₀
  have hdeg : G₀.degree (.inr (.inr ix₀)) = δ := degree_LGraph_deleteEdges_inr_inr hE₀ ix₀
  have hrow := signlessLapSpectralRadius_mulVec_apply heig (.inr (.inr ix₀))
  rw [hdeg] at hrow
  have hnbr_sub :
      G₀.neighborFinset (.inr (.inr ix₀)) ⊆
        lPartY n k δ ∪ (lPartX n k δ).erase (.inr (.inr ix₀)) := by
    intro w hw
    rw [mem_neighborFinset] at hw
    have hadj : (LGraph n k δ).Adj (.inr (.inr ix₀)) w := (deleteEdges_le _) hw
    rcases w with iy | (iz | ix)
    · exact Finset.mem_union_left _ (by simp)
    · simp at hadj
    · refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨?_, by simp⟩)
      intro h; rw [h] at hw; exact G₀.loopless.irrefl _ hw
  have hdisj_YX : Disjoint (lPartY n k δ) ((lPartX n k δ).erase (.inr (.inr ix₀))) :=
    Finset.disjoint_of_subset_right (Finset.erase_subset _ _) (disjoint_lPartY_lPartX n k δ)
  have hsum_le :
      ∑ w ∈ G₀.neighborFinset (.inr (.inr ix₀)), f w ≤
        ((k : ℝ) + 1) + ((δ : ℝ) - (k : ℝ) - 1) * f (.inr (.inr ix₀)) := by
    calc ∑ w ∈ G₀.neighborFinset (.inr (.inr ix₀)), f w
        ≤ ∑ w ∈ lPartY n k δ ∪ (lPartX n k δ).erase (.inr (.inr ix₀)), f w :=
          Finset.sum_le_sum_of_subset_of_nonneg hnbr_sub fun w _ _ ↦ hf_nn w
      _ = (∑ y ∈ lPartY n k δ, f y) +
            ∑ x' ∈ (lPartX n k δ).erase (.inr (.inr ix₀)), f x' :=
          Finset.sum_union hdisj_YX
      _ ≤ (∑ _ ∈ lPartY n k δ, (1 : ℝ)) +
            ∑ _ ∈ (lPartX n k δ).erase (.inr (.inr ix₀)), f (.inr (.inr ix₀)) := by
          refine add_le_add (Finset.sum_le_sum fun y _ ↦ hf_le_one y)
            (Finset.sum_le_sum fun x' hx' ↦ hx₀_max x' (Finset.mem_of_mem_erase hx'))
      _ = ((lPartY n k δ).card : ℝ) +
            (((lPartX n k δ).erase (.inr (.inr ix₀))).card : ℝ) * f (.inr (.inr ix₀)) := by
          simp
      _ = ((k : ℝ) + 1) + ((δ : ℝ) - (k : ℝ) - 1) * f (.inr (.inr ix₀)) := by
          rw [card_lPartY, Finset.card_erase_of_mem hx₀, card_lPartX]
          have hsub : ((δ - k - 1 : ℕ) : ℝ) = (δ : ℝ) - (k : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
          rw [Nat.cast_add, Nat.cast_one, hsub]
  have hden_pos : 0 < q - 2 * (δ : ℝ) + (k : ℝ) + 1 := by
    have hc : ((2 * δ + 4 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    push_cast at hc; linarith
  have hx₀_bound :
      f (.inr (.inr ix₀)) ≤ ((k : ℝ) + 1) / (q - 2 * (δ : ℝ) + (k : ℝ) + 1) := by
    rw [le_div_iff₀ hden_pos]
    linarith
  exact (hx₀_max x hx).trans hx₀_bound

private lemma lGraph_deleteEdges_sdiff_lRefGraph {n k δ : ℕ}
    {E₀ : Finset (Sym2 (LGraphVert n k δ))} (hE₀ : E₀ ⊆ lGraphCoreEdges n k δ)
    [DecidableRel ((LGraph n k δ).deleteEdges (E₀ : Set (Sym2 (LGraphVert n k δ)))).Adj] :
    ((LGraph n k δ).deleteEdges (E₀ : Set (Sym2 (LGraphVert n k δ)))).edgeFinset \
        (lRefGraph n k δ).edgeFinset =
      (lPartX n k δ ×ˢ lPartY n k δ).image fun p ↦ s(p.1, p.2) := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    rw [Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet, mem_edgeFinset, mem_edgeSet,
      deleteEdges_adj, Finset.mem_coe, Finset.mem_image]
    simp only [lRefGraph, Finset.mem_product, Sym2.eq_iff]
    constructor
    · rintro ⟨⟨hab, _⟩, hnK⟩
      have hne : a ≠ b := hab.ne
      have hxor : (a ∈ lPartX n k δ ∧ b ∉ lPartX n k δ) ∨
          (a ∉ lPartX n k δ ∧ b ∈ lPartX n k δ) := by
        by_cases ha : a ∈ lPartX n k δ <;> by_cases hb : b ∈ lPartX n k δ
        · exfalso; exact hnK ⟨hne, Or.inr ⟨ha, hb⟩⟩
        · exact Or.inl ⟨ha, hb⟩
        · exact Or.inr ⟨ha, hb⟩
        · exfalso; exact hnK ⟨hne, Or.inl ⟨ha, hb⟩⟩
      rcases hxor with ⟨haX, hbX⟩ | ⟨haX, hbX⟩
      · have hbY : b ∈ lPartY n k δ := by
          obtain ⟨ixa, rfl⟩ := mem_lPartX.mp haX
          rcases b with iyb | (izb | ixb)
          · exact mem_lPartY.mpr ⟨iyb, rfl⟩
          · exfalso; exact (LGraph_adj_inr_inl_inr_inr izb ixa).mp hab.symm
          · exfalso; exact hbX (mem_lPartX.mpr ⟨ixb, rfl⟩)
        exact ⟨(a, b), ⟨haX, hbY⟩, Or.inl ⟨rfl, rfl⟩⟩
      · have haY : a ∈ lPartY n k δ := by
          obtain ⟨ixb, rfl⟩ := mem_lPartX.mp hbX
          rcases a with iya | (iza | ixa)
          · exact mem_lPartY.mpr ⟨iya, rfl⟩
          · exfalso; exact (LGraph_adj_inr_inl_inr_inr iza ixb).mp hab
          · exfalso; exact haX (mem_lPartX.mpr ⟨ixa, rfl⟩)
        exact ⟨(b, a), ⟨hbX, haY⟩, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨⟨x, y⟩, ⟨hxX, hyY⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · obtain ⟨ix, rfl⟩ := mem_lPartX.mp hxX
        obtain ⟨iy, rfl⟩ := mem_lPartY.mp hyY
        refine ⟨⟨LGraph_adj_inr_inl (.inr ix) iy, fun hm ↦ ?_⟩, by simp⟩
        exact (mem_lGraphCoreEdges.mp (hE₀ hm)).2 (.inr (.inr ix))
          (Sym2.mem_mk_left _ _) (mem_lPartX.mpr ⟨ix, rfl⟩)
      · obtain ⟨ix, rfl⟩ := mem_lPartX.mp hxX
        obtain ⟨iy, rfl⟩ := mem_lPartY.mp hyY
        refine ⟨⟨LGraph_adj_inl_inr iy (.inr ix), fun hm ↦ ?_⟩, by simp⟩
        exact (mem_lGraphCoreEdges.mp (hE₀ hm)).2 (.inr (.inr ix))
          (Sym2.mem_mk_right _ _) (mem_lPartX.mpr ⟨ix, rfl⟩)

private lemma lRefGraph_sdiff_lGraph_deleteEdges {n k δ : ℕ}
    {E₀ : Finset (Sym2 (LGraphVert n k δ))} (hE₀ : E₀ ⊆ lGraphCoreEdges n k δ)
    [DecidableRel ((LGraph n k δ).deleteEdges (E₀ : Set (Sym2 (LGraphVert n k δ)))).Adj] :
    (lRefGraph n k δ).edgeFinset \
        ((LGraph n k δ).deleteEdges (E₀ : Set (Sym2 (LGraphVert n k δ)))).edgeFinset = E₀ := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    rw [Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet, mem_edgeFinset, mem_edgeSet,
      deleteEdges_adj, Finset.mem_coe]
    constructor
    · rintro ⟨hK, hnG⟩
      by_contra hnot
      exact hnG ⟨lRefGraph_le_LGraph n k δ hK, hnot⟩
    · intro hm
      have hcore := mem_lGraphCoreEdges.mp (hE₀ hm)
      have hadj : (LGraph n k δ).Adj a b := mem_edgeFinset.mp hcore.1
      refine ⟨⟨hadj.ne, Or.inl ⟨hcore.2 a (Sym2.mem_mk_left a b),
        hcore.2 b (Sym2.mem_mk_right a b)⟩⟩, ?_⟩
      intro hG; exact hG.2 hm

/-- Exact-`M₁` core deletion bound for `LGraph n k δ` (`M₁ = (k + 1) * (δ - k) / 4 + 1`). -/
theorem signlessLapSpectralRadius_LGraph_deleteEdges_lt {n k δ : ℕ}
    (hk : k + 2 ≤ δ) (hn : 2 * (δ + 2) ^ 4 + 20 ≤ n)
    {E₁ : Finset (Sym2 (LGraphVert n k δ))}
    [DecidableRel ((LGraph n k δ).deleteEdges (E₁ : Set (Sym2 (LGraphVert n k δ)))).Adj]
    (hE₁ : E₁ ⊆ lGraphCoreEdges n k δ) (hcard₁ : E₁.card = (k + 1) * (δ - k) / 4 + 1) :
    ((LGraph n k δ).deleteEdges (E₁ : Set (Sym2 (LGraphVert n k δ)))).signlessLapSpectralRadius <
      2 * ((n : ℝ) - (δ : ℝ) + (k : ℝ) - 1) := by
  obtain ⟨hpow24, _, hδ_pow⟩ := pow_four_bounds (show 2 ≤ δ by omega)
  have hn_sq : δ ^ 2 + 2 * δ + 4 ≤ n := by nlinarith [hpow24]
  have hdk4 : δ * (δ - k) ≤ (δ + 2) ^ 4 := (mul_sub_le_add_two_sq hk).trans hpow24
  have hc_pos : 1 ≤ (k + 1) * (δ - k) := Nat.mul_pos (by omega) (by omega)
  have hc_le_d2 : (k + 1) * (δ - k) ≤ δ ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul (by omega) (Nat.sub_le δ k)
  have hM_high : 4 * ((k + 1) * (δ - k) / 4 + 1) ≤ δ * (δ - k) + 4 := by
    have : (k + 1) * (δ - k) ≤ δ * (δ - k) := Nat.mul_le_mul_right _ (by omega)
    omega
  refine core_deletion_bound_of_partition
    (H := LGraph n k δ) (K₀ := lRefGraph n k δ) (Y := lPartY n k δ) (Z := lPartZ n k δ)
    (X := lPartX n k δ) (core := lGraphCoreEdges n k δ)
    (M := (k + 1) * (δ - k) / 4 + 1) (c := (k + 1) * (δ - k))
    hk hn (card_LGraphVert (by omega) (by omega)) (lPartY_union_lPartZ_union_lPartX n k δ)
    (disjoint_lPartY_lPartZ n k δ) (disjoint_lPartY_lPartX n k δ) (disjoint_lPartZ_lPartX n k δ)
    (by rw [Finset.card_union_of_disjoint (disjoint_lPartY_lPartZ n k δ), card_lPartY, card_lPartZ]
        omega)
    (by rw [card_lPartZ]; omega)
    (card_lPartX n k δ)
    (by rw [card_lPartX, card_lPartY]; ring)
    (fun y hy w hwy ↦ by
      obtain ⟨iy, rfl⟩ := mem_lPartY.mp hy
      rcases w with iy' | zw
      · exact (LGraph_adj_inl).mpr fun h ↦ hwy (congrArg Sum.inl h.symm)
      · exact LGraph_adj_inl_inr iy zw)
    (fun y hy ↦ by
      obtain ⟨iy, rfl⟩ := mem_lPartY.mp hy
      exact degree_LGraph_inl_of_le (by omega) (by omega) iy)
    (fun z hz w hw hwz ↦ by
      obtain ⟨iz, rfl⟩ := mem_lPartZ.mp hz
      rcases Finset.mem_union.mp hw with hy | hz'
      · obtain ⟨iy, rfl⟩ := mem_lPartY.mp hy; exact LGraph_adj_inr_inl _ iy
      · obtain ⟨iz', rfl⟩ := mem_lPartZ.mp hz'
        exact (LGraph_adj_inr_inl_inr_inl).mpr fun h ↦ hwz (by rw [h]))
    (fun z hz x hx hadj ↦ by
      obtain ⟨iz, rfl⟩ := mem_lPartZ.mp hz
      obtain ⟨ix, rfl⟩ := mem_lPartX.mp hx
      exact (LGraph_adj_inr_inl_inr_inr iz ix).mp hadj)
    (fun z hz ↦ by
      obtain ⟨iz, rfl⟩ := mem_lPartZ.mp hz
      exact degree_LGraph_inr_inl n k δ iz)
    (lGraphCoreEdges_subset n k δ) (card_lGraphCoreEdges (by omega))
    (fun u v hadj huX hvX ↦ mk_mem_lGraphCoreEdges.mpr ⟨hadj, huX, hvX⟩)
    (fun e he v hv ↦ (mem_lGraphCoreEdges.mp he).2 v hv)
    (fun E' hE' hcard' ↦ connected_LGraph_deleteEdges hE' (by omega))
    hE₁ hcard₁ hc_pos hc_le_d2 (by omega) hM_high
    (fun {E'} hE' _ _ {f q} hf_pos hf_le_one heig hq_claim1 x hx ↦
      (claim2_lGraph hk hn_sq hE' (fun v ↦ (hf_pos v).le)
        hf_le_one heig hq_claim1 hx).trans
        (claim2_lGraph_ratio_le_u (Nat.cast_nonneg k) (by exact_mod_cast hk)
          (Nat.cast_pos.mpr hc_pos) (by exact_mod_cast hc_le_d2) (by exact_mod_cast hn) hq_claim1))
    (lRefGraph_quad_le hk hn_sq)
    (fun hE' ↦ lGraph_deleteEdges_sdiff_lRefGraph hE')
    (fun hE' ↦ lRefGraph_sdiff_lGraph_deleteEdges hE')

/-- **Lemma 4.2 (`\label{lem32}`, $\mathcal{L}_{n,k,\delta}^{(2)}$ case)**: for `k + 2 ≤ δ` and
`2 * (δ + 2) ^ 4 + 20 ≤ n`, every graph `G` in `IsInLFamily2 n k δ` satisfies
`G.signlessLapSpectralRadius < 2 * ((n : ℝ) - δ + k - 1)`. -/
theorem signlessLapSpectralRadius_lt_of_isInLFamily2
    {n k δ : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hk : k + 2 ≤ δ) (hn : 2 * (δ + 2) ^ 4 + 20 ≤ n) (hG : IsInLFamily2 n k δ G) :
    G.signlessLapSpectralRadius < 2 * ((n : ℝ) - (δ : ℝ) + (k : ℝ) - 1) := by
  classical
  obtain ⟨hpow24, _, hδ_pow⟩ := pow_four_bounds (show 2 ≤ δ by omega)
  have h1 : (k + 1) * (δ - k) ≤ (δ + 2) ^ 4 :=
    (Nat.mul_le_mul_right _ (by omega)).trans ((mul_sub_le_add_two_sq hk).trans hpow24)
  have hM : (k + 1) * (δ - k) / 4 + 3 ≤ n - δ + k := by omega
  obtain ⟨E₀, hE₀, hcard, _, hsub⟩ :=
    IsInLFamily2.exists_connected_isSpanningSubgraphOf_exact_deleteEdges hM hG
  exact lt_of_le_of_lt hsub.signlessLapSpectralRadius_le
    (signlessLapSpectralRadius_LGraph_deleteEdges_lt hk hn hE₀ hcard)

end LFamilyBound

/-! ### 5. Combined Disjunction Form of Lemma 4.2 -/

section CombinedBound

/-- **Lemma 4.2**: for `k + 2 ≤ δ` and `2 * (δ + 2) ^ 4 + 20 ≤ n`, every graph
`G` in `IsInHFamily2 n k δ ∨ IsInLFamily2 n k δ` satisfies
`G.signlessLapSpectralRadius < 2 * ((n : ℝ) - δ + k - 1)`. -/
theorem signlessLapSpectralRadius_lt_of_isInHFamily2_or_isInLFamily2
    {n k δ : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hk : k + 2 ≤ δ) (hn : 2 * (δ + 2) ^ 4 + 20 ≤ n)
    (hG : IsInHFamily2 n k δ G ∨ IsInLFamily2 n k δ G) :
    G.signlessLapSpectralRadius < 2 * ((n : ℝ) - (δ : ℝ) + (k : ℝ) - 1) :=
  hG.elim (signlessLapSpectralRadius_lt_of_isInHFamily2 hk hn)
    (signlessLapSpectralRadius_lt_of_isInLFamily2 hk hn)

end CombinedBound

/-! ### 6. Sharp `k = 0` Li–Liu–Peng Threshold Bounds -/

section LLPZeroBounds

/-- For `2 ≤ δ` and `δ ^ 4 + δ ^ 3 + 4 * δ ^ 2 + δ + 6 ≤ n`, every graph `G` in
`IsInHFamily2 n 0 δ` satisfies `G.signlessLapSpectralRadius < 2 * ((n : ℝ) - δ - 1)`. -/
theorem signlessLapSpectralRadius_lt_of_isInHFamily2_of_two_le_llp
    {n δ : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hδ : 2 ≤ δ) (hn : δ ^ 4 + δ ^ 3 + 4 * δ ^ 2 + δ + 6 ≤ n) (hG : IsInHFamily2 n 0 δ G) :
    G.signlessLapSpectralRadius < 2 * ((n : ℝ) - (δ : ℝ) - 1) := by
  classical
  obtain ⟨hn_sq, hch_ge, h4M_le⟩ := llp_nat_bounds hδ hn
  have hM : δ * (δ - 0) / 4 + 3 ≤ n - δ + 0 := by rw [Nat.sub_zero, ← sq]; omega
  obtain ⟨E₁, hE₁, hcard₁, _, hsub⟩ :=
    IsInHFamily2.exists_connected_isSpanningSubgraphOf_exact_deleteEdges
      (by omega) (by omega) hM hG
  refine lt_of_le_of_lt hsub.signlessLapSpectralRadius_le ?_
  have hgoal_eq : 2 * ((n : ℝ) - (δ : ℝ) - 1) = 2 * ((n : ℝ) - (δ : ℝ) + (0 : ℕ) - 1) := by simp
  rw [hgoal_eq]
  let d : ℝ := (δ : ℝ)
  let D₀ : ℝ := d ^ 4 + d ^ 3 + 4 * d ^ 2 - d + 5
  let uX : ℝ := 1 / (2 * d ^ 3)
  let uYZ : ℝ := (d ^ 2 + 4 * d + 6) / (2 * D₀)
  have hd2 : (2 : ℝ) ≤ d := by dsimp [d]; exact_mod_cast hδ
  set t : ℝ := d - 2
  have ht : 0 ≤ t := by dsimp [t]; linarith only [hd2]
  have hd_eq : d = 2 + t := by dsimp [t]; ring
  have hD₀_pos : 0 < D₀ := by
    have : D₀ = 43 + 59 * t + 34 * t ^ 2 + 9 * t ^ 3 + t ^ 4 := by
      dsimp [D₀]; rw [hd_eq]; ring
    rw [this]; positivity
  have hn_real : d ^ 4 + d ^ 3 + 4 * d ^ 2 + d + 6 ≤ (n : ℝ) := by
    have hc : ((δ ^ 4 + δ ^ 3 + 4 * δ ^ 2 + δ + 6 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    push_cast at hc; simpa [d] using hc
  have hM_ch : δ * (δ - 0) / 4 + 1 ≤ (n - δ + 0).choose 2 := by
    have h1 : δ * (δ - 0) / 4 + 1 ≤ (δ + 2) ^ 2 := by
      rw [Nat.sub_zero]
      have : (δ + 2) ^ 2 = δ * δ + 4 * δ + 4 := by ring
      omega
    exact h1.trans (sq_add_two_le_choose_two (by simpa using hch_ge))
  refine core_deletion_bound_of_partition_two
    (H := HGraph n 0 δ) (K₀ := hRefGraph n 0 δ) (Y := hPartY n 0 δ) (Z := hPartZ n 0 δ)
    (X := hPartX n 0 δ) (core := hGraphCoreEdges n 0 δ)
    (M := δ * (δ - 0) / 4 + 1) (c := δ * (δ - 0))
    (uX := uX) (uYZ := uYZ)
    hδ hn_sq (card_HGraphVert (by omega) (by omega)) (hPartY_union_hPartZ_union_hPartX n 0 δ)
    (disjoint_hPartY_hPartZ n 0 δ) (disjoint_hPartY_hPartX n 0 δ) (disjoint_hPartZ_hPartX n 0 δ)
    (by rw [Finset.card_union_of_disjoint (disjoint_hPartY_hPartZ n 0 δ), card_hPartY, card_hPartZ]
        omega)
    (by rw [card_hPartZ])
    (card_hPartX n 0 δ)
    (by rw [card_hPartX, card_hPartY]; ring)
    (fun y hy w hwy ↦ by
      obtain ⟨iy, rfl⟩ := mem_hPartY.mp hy
      rcases w with iy' | zw
      · exact (HGraph_adj_inl).mpr fun h ↦ hwy (congrArg Sum.inl h.symm)
      · exact HGraph_adj_inl_inr iy zw)
    (fun y hy ↦ by
      obtain ⟨iy, rfl⟩ := mem_hPartY.mp hy
      exact degree_HGraph_inl_of_le (by omega) (by omega) iy)
    (fun z hz w hw hwz ↦ by
      obtain ⟨iz, rfl⟩ := mem_hPartZ.mp hz
      rcases Finset.mem_union.mp hw with hy | hz'
      · obtain ⟨iy, rfl⟩ := mem_hPartY.mp hy; exact HGraph_adj_inr_inl _ iy
      · obtain ⟨iz', rfl⟩ := mem_hPartZ.mp hz'
        exact (HGraph_adj_inr_inl_inr_inl).mpr fun h ↦ hwz (by rw [h]))
    (fun z hz x hx hadj ↦ by
      obtain ⟨iz, rfl⟩ := mem_hPartZ.mp hz
      obtain ⟨ix, rfl⟩ := mem_hPartX.mp hx
      exact (HGraph_adj_inr_inl_inr_inr iz ix).mp hadj)
    (fun z hz ↦ by
      obtain ⟨iz, rfl⟩ := mem_hPartZ.mp hz
      exact degree_HGraph_inr_inl_of_le (by omega) (by omega) iz)
    (hGraphCoreEdges_subset n 0 δ) (card_hGraphCoreEdges (by omega) (by omega))
    (fun u v hadj huX hvX ↦ mk_mem_hGraphCoreEdges.mpr ⟨hadj, huX, hvX⟩)
    (fun e he v hv ↦ (mem_hGraphCoreEdges.mp he).2 v hv)
    (fun E' hE' hcard' ↦ connected_HGraph_deleteEdges (by omega) (by omega) hE' (by omega))
    hE₁ hcard₁ hM_ch (by simpa [sq] using h4M_le) (by omega)
    (by
      dsimp [uX]; rw [div_lt_one (by rw [hd_eq]; positivity)]
      have : 2 * d ^ 3 = 16 + 24 * t + 12 * t ^ 2 + 2 * t ^ 3 := by rw [hd_eq]; ring
      linarith [show 0 ≤ 24 * t + 12 * t ^ 2 + 2 * t ^ 3 by positivity])
    (by
      dsimp [uYZ]; rw [div_le_one (by positivity)]
      have : 2 * D₀ - (d ^ 2 + 4 * d + 6) =
          68 + 110 * t + 67 * t ^ 2 + 18 * t ^ 3 + 2 * t ^ 4 := by
        dsimp [D₀]; rw [hd_eq]; ring
      linarith [show 0 ≤ 68 + 110 * t + 67 * t ^ 2 + 18 * t ^ 3 + 2 * t ^ 4 by positivity])
    (fun {E'} hE' _ _ {f q} _ hf_le_one heig hq_claim1 x hx ↦ by
      refine (claim2_hGraph hδ hn_sq hE' hf_le_one heig hq_claim1 hx).trans ?_
      dsimp [uX]
      have hd_pos : 0 < 2 * d ^ 3 := by rw [hd_eq]; positivity
      have hq_ge : 2 * d ^ 4 ≤ q - d := by
        have hq0 : 2 * ((n : ℝ) - d - 1) - 1 ≤ q := by simpa [d] using hq_claim1
        have hex : 2 * d ^ 3 + 8 * d ^ 2 - d + 9 ≥ 0 := by
          have : 2 * d ^ 3 + 8 * d ^ 2 - d + 9 = 55 + 55 * t + 20 * t ^ 2 + 2 * t ^ 3 := by
            rw [hd_eq]; ring
          rw [this]; positivity
        linarith only [hq0, hn_real, hex]
      have hq_pos : 0 < q - d := lt_of_lt_of_le (by rw [hd_eq]; positivity) hq_ge
      rw [div_le_div_iff₀ hq_pos hd_pos, one_mul, show d * (2 * d ^ 3) = 2 * d ^ 4 by ring]
      exact hq_ge)
    (fun {q} hq_claim1 ↦ by
      dsimp [uYZ]
      have hq0 : 2 * ((n : ℝ) - d - 1) - 1 ≤ q := by simpa [d] using hq_claim1
      have hden_ge : 2 * D₀ ≤ 2 * (q - (n : ℝ) + 2) := by
        dsimp [D₀]; linarith only [hq0, hn_real]
      have hnum_eq : ((d + 4) * (d - (0 : ℕ)) + 6) = d ^ 2 + 4 * d + 6 := by simp; ring
      change ((d + 4) * (d - (0 : ℕ)) + 6) / (2 * (q - (n : ℝ) + 2)) ≤
        (d ^ 2 + 4 * d + 6) / (2 * D₀)
      rw [hnum_eq]
      exact div_le_div_of_nonneg_left (by rw [hd_eq]; positivity) (by positivity) hden_ge)
    (by
      have hM_eq : δ * (δ - 0) / 4 + 1 = δ ^ 2 / 4 + 1 := by rw [Nat.sub_zero, ← sq]
      rw [hM_eq]
      exact llp_quad_ineq_hGraph hδ)
    (hRefGraph_quad_le hδ hn_sq)
    (fun hE' ↦ hGraph_deleteEdges_sdiff_hRefGraph hE')
    (fun hE' ↦ hRefGraph_sdiff_hGraph_deleteEdges hE')

/-- For `2 ≤ δ` and `δ ^ 4 + δ ^ 3 + 4 * δ ^ 2 + δ + 6 ≤ n`, every graph `G` in
`IsInLFamily2 n 0 δ` satisfies `G.signlessLapSpectralRadius < 2 * ((n : ℝ) - δ - 1)`. -/
theorem signlessLapSpectralRadius_lt_of_isInLFamily2_llp
    {n δ : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hδ : 2 ≤ δ) (hn : δ ^ 4 + δ ^ 3 + 4 * δ ^ 2 + δ + 6 ≤ n) (hG : IsInLFamily2 n 0 δ G) :
    G.signlessLapSpectralRadius < 2 * ((n : ℝ) - (δ : ℝ) - 1) := by
  classical
  obtain ⟨hn_sq, hch_ge, h4M_le⟩ := llp_nat_bounds hδ hn
  have hM : (0 + 1) * (δ - 0) / 4 + 3 ≤ n - δ + 0 := by omega
  obtain ⟨E₁, hE₁, hcard₁, _, hsub⟩ :=
    IsInLFamily2.exists_connected_isSpanningSubgraphOf_exact_deleteEdges hM hG
  refine lt_of_le_of_lt hsub.signlessLapSpectralRadius_le ?_
  have hgoal_eq : 2 * ((n : ℝ) - (δ : ℝ) - 1) = 2 * ((n : ℝ) - (δ : ℝ) + (0 : ℕ) - 1) := by simp
  rw [hgoal_eq]
  let d : ℝ := (δ : ℝ)
  let D₀ : ℝ := d ^ 4 + d ^ 3 + 4 * d ^ 2 - d + 5
  let uX : ℝ := 1 / (2 * d ^ 3)
  let uYZ : ℝ := (d ^ 2 + 4 * d + 6) / (2 * D₀)
  have hd2 : (2 : ℝ) ≤ d := by dsimp [d]; exact_mod_cast hδ
  set t : ℝ := d - 2
  have ht : 0 ≤ t := by dsimp [t]; linarith only [hd2]
  have hd_eq : d = 2 + t := by dsimp [t]; ring
  have hD₀_pos : 0 < D₀ := by
    have : D₀ = 43 + 59 * t + 34 * t ^ 2 + 9 * t ^ 3 + t ^ 4 := by
      dsimp [D₀]; rw [hd_eq]; ring
    rw [this]; positivity
  have hn_real : d ^ 4 + d ^ 3 + 4 * d ^ 2 + d + 6 ≤ (n : ℝ) := by
    have hc : ((δ ^ 4 + δ ^ 3 + 4 * δ ^ 2 + δ + 6 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    push_cast at hc; simpa [d] using hc
  have hM_ch : (0 + 1) * (δ - 0) / 4 + 1 ≤ (n - δ + 0).choose 2 := by
    have h1 : (0 + 1) * (δ - 0) / 4 + 1 ≤ (δ + 2) ^ 2 := by
      have : (δ + 2) ^ 2 = δ * δ + 4 * δ + 4 := by ring
      omega
    exact h1.trans (sq_add_two_le_choose_two (by simpa using hch_ge))
  have h4M_L : 4 * ((0 + 1) * (δ - 0) / 4 + 1) ≤ n - δ + 0 := by
    have : δ ≤ δ ^ 2 := Nat.le_self_pow (by decide) δ
    omega
  have hM_high : 4 * ((0 + 1) * (δ - 0) / 4 + 1) ≤ δ * (δ - 0) + 4 := by
    rw [Nat.sub_zero]
    have : δ ≤ δ * δ := Nat.le_mul_self δ
    omega
  refine core_deletion_bound_of_partition_two
    (H := LGraph n 0 δ) (K₀ := lRefGraph n 0 δ) (Y := lPartY n 0 δ) (Z := lPartZ n 0 δ)
    (X := lPartX n 0 δ) (core := lGraphCoreEdges n 0 δ)
    (M := (0 + 1) * (δ - 0) / 4 + 1) (c := (0 + 1) * (δ - 0))
    (uX := uX) (uYZ := uYZ)
    hδ hn_sq (card_LGraphVert (by omega) (by omega)) (lPartY_union_lPartZ_union_lPartX n 0 δ)
    (disjoint_lPartY_lPartZ n 0 δ) (disjoint_lPartY_lPartX n 0 δ) (disjoint_lPartZ_lPartX n 0 δ)
    (by rw [Finset.card_union_of_disjoint (disjoint_lPartY_lPartZ n 0 δ), card_lPartY, card_lPartZ]
        omega)
    (by rw [card_lPartZ]; omega)
    (card_lPartX n 0 δ)
    (by rw [card_lPartX, card_lPartY]; ring)
    (fun y hy w hwy ↦ by
      obtain ⟨iy, rfl⟩ := mem_lPartY.mp hy
      rcases w with iy' | zw
      · exact (LGraph_adj_inl).mpr fun h ↦ hwy (congrArg Sum.inl h.symm)
      · exact LGraph_adj_inl_inr iy zw)
    (fun y hy ↦ by
      obtain ⟨iy, rfl⟩ := mem_lPartY.mp hy
      exact degree_LGraph_inl_of_le (by omega) (by omega) iy)
    (fun z hz w hw hwz ↦ by
      obtain ⟨iz, rfl⟩ := mem_lPartZ.mp hz
      rcases Finset.mem_union.mp hw with hy | hz'
      · obtain ⟨iy, rfl⟩ := mem_lPartY.mp hy; exact LGraph_adj_inr_inl _ iy
      · obtain ⟨iz', rfl⟩ := mem_lPartZ.mp hz'
        exact (LGraph_adj_inr_inl_inr_inl).mpr fun h ↦ hwz (by rw [h]))
    (fun z hz x hx hadj ↦ by
      obtain ⟨iz, rfl⟩ := mem_lPartZ.mp hz
      obtain ⟨ix, rfl⟩ := mem_lPartX.mp hx
      exact (LGraph_adj_inr_inl_inr_inr iz ix).mp hadj)
    (fun z hz ↦ by
      obtain ⟨iz, rfl⟩ := mem_lPartZ.mp hz
      exact degree_LGraph_inr_inl n 0 δ iz)
    (lGraphCoreEdges_subset n 0 δ) (card_lGraphCoreEdges (by omega))
    (fun u v hadj huX hvX ↦ mk_mem_lGraphCoreEdges.mpr ⟨hadj, huX, hvX⟩)
    (fun e he v hv ↦ (mem_lGraphCoreEdges.mp he).2 v hv)
    (fun E' hE' hcard' ↦ connected_LGraph_deleteEdges hE' (by omega))
    hE₁ hcard₁ hM_ch h4M_L hM_high
    (by
      dsimp [uX]; rw [div_lt_one (by rw [hd_eq]; positivity)]
      have : 2 * d ^ 3 = 16 + 24 * t + 12 * t ^ 2 + 2 * t ^ 3 := by rw [hd_eq]; ring
      linarith [show 0 ≤ 24 * t + 12 * t ^ 2 + 2 * t ^ 3 by positivity])
    (by
      dsimp [uYZ]; rw [div_le_one (by positivity)]
      have : 2 * D₀ - (d ^ 2 + 4 * d + 6) =
          68 + 110 * t + 67 * t ^ 2 + 18 * t ^ 3 + 2 * t ^ 4 := by
        dsimp [D₀]; rw [hd_eq]; ring
      linarith [show 0 ≤ 68 + 110 * t + 67 * t ^ 2 + 18 * t ^ 3 + 2 * t ^ 4 by positivity])
    (fun {E'} hE' _ _ {f q} hf_pos hf_le_one heig hq_claim1 x hx ↦ by
      refine (claim2_lGraph hδ hn_sq hE' (fun v ↦ (hf_pos v).le)
        hf_le_one heig hq_claim1 hx).trans ?_
      dsimp [uX]
      have hd_pos : 0 < 2 * d ^ 3 := by rw [hd_eq]; positivity
      have hq0 : 2 * ((n : ℝ) - d - 1) - 1 ≤ q := by simpa [d] using hq_claim1
      have hden_ge : 2 * d ^ 3 ≤ q - 2 * d + 1 := by
        have hex : 2 * d ^ 4 + 8 * d ^ 2 - 2 * d + 10 ≥ 0 := by
          have : 2 * d ^ 4 + 8 * d ^ 2 - 2 * d + 10 =
              70 + 94 * t + 56 * t ^ 2 + 16 * t ^ 3 + 2 * t ^ 4 := by rw [hd_eq]; ring
          rw [this]; positivity
        linarith only [hq0, hn_real, hex]
      change ((0 : ℕ) + 1 : ℝ) / (q - 2 * d + (0 : ℕ) + 1) ≤ 1 / (2 * d ^ 3)
      simp only [Nat.cast_zero, zero_add, add_zero]
      exact div_le_div_of_nonneg_left zero_le_one hd_pos hden_ge)
    (fun {q} hq_claim1 ↦ by
      dsimp [uYZ]
      have hq0 : 2 * ((n : ℝ) - d - 1) - 1 ≤ q := by simpa [d] using hq_claim1
      have hden_ge : 2 * D₀ ≤ 2 * (q - (n : ℝ) + 2) := by
        dsimp [D₀]; linarith only [hq0, hn_real]
      have hnum_eq : ((d + 4) * (d - (0 : ℕ)) + 6) = d ^ 2 + 4 * d + 6 := by simp; ring
      change ((d + 4) * (d - (0 : ℕ)) + 6) / (2 * (q - (n : ℝ) + 2)) ≤
        (d ^ 2 + 4 * d + 6) / (2 * D₀)
      rw [hnum_eq]
      exact div_le_div_of_nonneg_left (by rw [hd_eq]; positivity) (by positivity) hden_ge)
    (llp_quad_ineq_lGraph hδ)
    (lRefGraph_quad_le hδ hn_sq)
    (fun hE' ↦ lGraph_deleteEdges_sdiff_lRefGraph hE')
    (fun hE' ↦ lRefGraph_sdiff_lGraph_deleteEdges hE')

/-- Unified sharp `k = 0` Li–Liu–Peng upper bound on `IsInHFamily2 n 0 δ` for `1 ≤ δ` and
`δ ^ 4 + δ ^ 3 + 4 * δ ^ 2 + δ + 6 ≤ n`. -/
theorem Connected.signlessLapSpectralRadius_lt_of_isInHFamily2_llp
    {n δ : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hδ : 1 ≤ δ) (hn : δ ^ 4 + δ ^ 3 + 4 * δ ^ 2 + δ + 6 ≤ n)
    (hconn : G.Connected) (hG : IsInHFamily2 n 0 δ G) :
    G.signlessLapSpectralRadius < 2 * ((n : ℝ) - (δ : ℝ) - 1) := by
  by_cases hδ2 : 2 ≤ δ
  · exact signlessLapSpectralRadius_lt_of_isInHFamily2_of_two_le_llp hδ2 hn hG
  · have hδ1 : δ = 1 := by omega
    subst hδ1
    simpa using Connected.signlessLapSpectralRadius_lt_of_isInHFamily2_zero_one (by omega) hconn hG

end LLPZeroBounds

end Papers.arxiv_2109_01973
