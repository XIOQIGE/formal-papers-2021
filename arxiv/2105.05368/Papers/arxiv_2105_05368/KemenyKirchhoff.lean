module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jahfar T K, Chithra A V (Chithra A),
   "Normalized Laplacian spectra of central vertex join and central edge join of graphs",
   arXiv:2105.05368 (v1), https://arxiv.org/abs/2105.05368. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05368.CentralSpectrum
public import Papers.arxiv_2105_05368.VertexJoinSpectrum
public import Papers.arxiv_2105_05368.EdgeJoinSpectrum

/-!
# Kemeny's Constant and Degree Kirchhoff Index of Central Operations

This module formalizes the second half of Section 5 of Jahfar T K and Chithra A V,
*"Normalized Laplacian spectra of central vertex join and central edge join of graphs"*
(`arXiv:2105.05368v1`, lines 555–597) under standard Lean axioms, establishing exact spectral
formulas for Kemeny's constant `K` and the degree Kirchhoff index `Kf*` of `centralGraph G`,
`centralVertexJoin G₁ G₂`, and `centralEdgeJoin G₁ G₂`, together with counterexamples to the
printed formulas in Theorems 5.3 and 5.4 and a joint intended-domain witness on `K₄` and `K₃`.

## Main declarations

- **Central graph invariants (`Papers.arxiv_2105_05368`)**: `kemenyConstant_centralGraph`,
  `degreeKirchhoffIndex_centralGraph`.
- **Central vertex join invariants and discrepancy witnesses (`Papers.arxiv_2105_05368`)**:
  `kemenyConstant_centralVertexJoin`, `degreeKirchhoffIndex_centralVertexJoin`,
  `not_kemenyConstant_centralVertexJoin_printed`,
  `not_degreeKirchhoffIndex_centralVertexJoin_printed`.
- **Central edge join invariants and discrepancy witnesses (`Papers.arxiv_2105_05368`)**:
  `kemenyConstant_centralEdgeJoin`, `degreeKirchhoffIndex_centralEdgeJoin`,
  `not_kemenyConstant_centralEdgeJoin_printed`,
  `not_degreeKirchhoffIndex_centralEdgeJoin_printed`.
- **Joint intended-domain witness (`Papers.arxiv_2105_05368`)**:
  `intended_domain_nonvacuity_k4_k3`.

## Source correspondence

Corresponds to Section 5, Part 2 of `normalisedcentralfinal.tex`
(`arXiv:2105.05368v1`, lines 555–597):
- **Theorem 5.2 and companion $Kf^*(C(G))$ display (lines 556–565)**:
  `kemenyConstant_centralGraph`, `degreeKirchhoffIndex_centralGraph`.
- **Theorem 5.3 and companion $Kf^*(G_1 \dot{\vee} G_2)$ display (lines 567–579)**:
  `kemenyConstant_centralVertexJoin`, `degreeKirchhoffIndex_centralVertexJoin`,
  `not_kemenyConstant_centralVertexJoin_printed`,
  `not_degreeKirchhoffIndex_centralVertexJoin_printed`.
- **Theorem 5.4 and companion $Kf^*(G_1 \veebar G_2)$ display (lines 584–596)**:
  `kemenyConstant_centralEdgeJoin`, `degreeKirchhoffIndex_centralEdgeJoin`,
  `not_kemenyConstant_centralEdgeJoin_printed`,
  `not_degreeKirchhoffIndex_centralEdgeJoin_printed`.

## Source discrepancies

1. **Section 5, Theorem 5.3 and companion $Kf^*(G_1 \dot{\vee} G_2)$ display (lines 569,
   578–579)**: In the reduced-quadratic ratio of $K(G_1 \dot{\vee} G_2)$, line 569 prints
   $- r_1 r_2$ in the numerator and $n_1(n_1 + 2 n_2 - 2) + n_2 r_2$ in the denominator, whereas
   Vieta's formulas on the two nonzero roots of the cubic factor from Corollary 4.2 yield
   $+ r_1 r_2$ in the numerator and $n_1(n_1 + 2 n_2 + r_1 - 1) + n_2 r_2$ in the denominator;
   additionally, lines 578–579 omit outer parentheses around the prefactor
   $2 m_1 + 2 m_2 + 2 n_1 n_2 + n_1(n_1 - 1)$. Both discrepancies are witnessed on $K_4$ and
   $K_3$ (`not_kemenyConstant_centralVertexJoin_printed`,
   `not_degreeKirchhoffIndex_centralVertexJoin_printed`).
2. **Section 5, Theorem 5.4 and companion $Kf^*(G_1 \veebar G_2)$ display (lines 586–587,
   595–596)**: Four discrepancies appear in the compiled formulas for $G_1 \veebar G_2$:
   (a) the two fractions across the line break in lines 586–587 lack an intervening `+` sign;
   (b) their common denominator is printed as
   $m_1(2 n_2^2 r_1 + 2 n_1 n_2 + 6 n_2 r_1 + 4 n_1 + 2 n_2) + 2 n_2 r_1 + n_2^2 r_1 r_2$ rather
   than $m_1(2 n_2^2 r_1 + 2 n_1 n_2 + 6 n_2 r_1 + 4 n_1 - 2 n_2 + 4 r_1 - 4) + 2 n_2 r_1 r_2 +
   n_2^2 r_1 r_2$; (c) the denominator of the $G_1$-eigenvalue sum is printed with
   $-3 r_1 \tilde{\mu}_i(G_1)$ instead of $-r_1 \tilde{\mu}_i(G_1)$; and (d) the prefactor in
   lines 595–596 omits outer parentheses and prints $2 m_1 m_2$ instead of $2 m_1 n_2$. These
   are witnessed on $K_4 \veebar K_3$ (`not_kemenyConstant_centralEdgeJoin_printed`) and
   $K_4 \veebar K_4$ (`not_degreeKirchhoffIndex_centralEdgeJoin_printed`).
-/

@[expose] public section

open Finset Polynomial
open scoped Matrix

namespace Papers.arxiv_2105_05368

/-! ### 1. Root-Reciprocal Sums, Vieta Helpers, and Complete-Graph Spectra -/

section Helpers

private lemma kemenyConstant_eq_sum_roots_inv {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH : H.Connected) :
    H.kemenyConstant = (H.normLapMatrix.charpoly.roots.map Inv.inv).sum := by
  have : Nonempty W := hH.nonempty
  have hcard : 0 < Fintype.card W := Fintype.card_pos
  let i₀ : Fin (Fintype.card W) := ⟨0, hcard⟩
  have hfilt : Finset.univ.filter (fun i : Fin (Fintype.card W) ↦ i.val ≠ 0) =
      Finset.univ.erase i₀ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, i₀,
      Fin.ext_iff, and_true]
  rw [kemenyConstant_eq_sum_inv_normLapEigenvalues hH, roots_charpoly_normLapMatrix,
    Multiset.map_map, ← Finset.sum_eq_multiset_sum, hfilt]
  dsimp only [Function.comp_def]
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ (normLapEigenvalues H i)⁻¹)
      (Finset.mem_univ i₀), normLapEigenvalues_zero H hcard, inv_zero, zero_add]

private lemma sum_roots_inv_mul {P Q : ℝ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ((P * Q).roots.map Inv.inv).sum =
      (P.roots.map Inv.inv).sum + (Q.roots.map Inv.inv).sum := by
  rw [Polynomial.roots_mul (mul_ne_zero hP hQ), Multiset.map_add, Multiset.sum_add]

private lemma sum_roots_inv_X_sub_one_pow (k : ℕ) :
    (((Polynomial.X - 1 : ℝ[X]) ^ k).roots.map Inv.inv).sum = (k : ℝ) := by
  rw [show (Polynomial.X - 1 : ℝ[X]) = Polynomial.X - Polynomial.C 1 by simp,
    Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton,
    Multiset.map_replicate, inv_one, Multiset.sum_replicate, nsmul_eq_mul, mul_one]

private lemma sum_roots_inv_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ[X])
    (hf : ∀ i ∈ s, f i ≠ 0) :
    ((∏ i ∈ s, f i).roots.map Inv.inv).sum = ∑ i ∈ s, ((f i).roots.map Inv.inv).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_ne : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs_ne : (∏ i ∈ s, f i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, sum_roots_inv_mul ha_ne hs_ne,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private lemma monic_X_sq_sub_C_mul_X_add_C (s p : ℝ) :
    (Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C p).Monic := by
  have hlt : (Polynomial.C (-s) * Polynomial.X + Polynomial.C p : ℝ[X]).degree < (2 : ℕ) :=
    (Polynomial.degree_add_le _ _).trans_lt (max_lt_iff.mpr
      ⟨(Polynomial.degree_C_mul_X_le _).trans_lt (by decide),
        Polynomial.degree_C_le.trans_lt (by decide)⟩)
  rw [sub_eq_add_neg, add_assoc, ← neg_mul, ← Polynomial.C_neg]
  exact Polynomial.monic_X_pow_add hlt

private lemma natDegree_X_sq_sub_C_mul_X_add_C (s p : ℝ) :
    (Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C p).natDegree = 2 := by
  have hlt : (Polynomial.C (-s) * Polynomial.X + Polynomial.C p : ℝ[X]).degree <
      (Polynomial.X ^ 2 : ℝ[X]).degree := by
    rw [Polynomial.degree_X_pow]
    exact (Polynomial.degree_add_le _ _).trans_lt (max_lt_iff.mpr
      ⟨(Polynomial.degree_C_mul_X_le _).trans_lt (by decide),
        Polynomial.degree_C_le.trans_lt (by decide)⟩)
  rw [sub_eq_add_neg, add_assoc, ← neg_mul, ← Polynomial.C_neg]
  refine Polynomial.natDegree_eq_of_degree_eq_some ?_
  rw [Polynomial.degree_add_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow]

private lemma sum_roots_inv_quad_of_splits {s p : ℝ}
    (hsp : (Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C p).Splits)
    (hp : p ≠ 0) :
    ((Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C p).roots.map Inv.inv).sum =
      s / p := by
  set P : ℝ[X] := Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C p
  have hm : P.Monic := monic_X_sq_sub_C_mul_X_add_C s p
  have hdeg : P.natDegree = 2 := natDegree_X_sq_sub_C_mul_X_add_C s p
  have hcard : P.roots.card = 2 := by rw [← hsp.natDegree_eq_card_roots, hdeg]
  obtain ⟨α, β, hroots⟩ := Multiset.card_eq_two.mp hcard
  have hev0 := hsp.eval_eq_prod_roots_of_monic hm 0
  have hev1 := hsp.eval_eq_prod_roots_of_monic hm 1
  rw [hroots, Multiset.insert_eq_cons] at hev0 hev1
  simp only [P, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton] at hev0 hev1
  have hab : α * β = p := by linarith
  have hsum : α + β = s := by linarith
  have hα : α ≠ 0 := left_ne_zero_of_mul (hab ▸ hp)
  have hβ : β ≠ 0 := right_ne_zero_of_mul (hab ▸ hp)
  have hinv : α⁻¹ + β⁻¹ = (α + β) / (α * β) := by field_simp [hα, hβ]; ring
  rw [hroots, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton, hinv, hab, hsum]

private lemma shifted_quad_eq (b d : ℝ) :
    (Polynomial.X - 1) * ((Polynomial.X - 1) + Polynomial.C b) - Polynomial.C d =
      Polynomial.X ^ 2 - Polynomial.C (2 - b) * Polynomial.X + Polynomial.C (1 - b - d) := by
  refine eq_of_forall_gt_eval_eq 0 fun x _ ↦ ?_
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C]
  ring

private lemma centered_quad_eq (a b : ℝ) :
    (Polynomial.X - 1) ^ 2 + Polynomial.C a * (Polynomial.X - 1) + Polynomial.C b =
      Polynomial.X ^ 2 - Polynomial.C (2 - a) * Polynomial.X + Polynomial.C (1 - a + b) := by
  refine eq_of_forall_gt_eval_eq 0 fun x _ ↦ ?_
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C]
  ring

private lemma card_filter_val_ne_zero {n : ℕ} (hn : 0 < n) :
    (Finset.univ.filter (fun i : Fin n ↦ i.val ≠ 0)).card = n - 1 := by
  have heq : Finset.univ.filter (fun i : Fin n ↦ i.val ≠ 0) = Finset.univ.erase ⟨0, hn⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
      Fin.ext_iff, and_true]
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]

private lemma adjEigenvalues_add_deg_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hG : G.IsRegularOfDegree r)
    (i : Fin (Fintype.card V)) : 0 ≤ G.adjEigenvalues i + (r : ℝ) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hadj0 : G.adjMatrix ℝ = 0 := by
      ext u v
      simp only [SimpleGraph.adjMatrix_apply, Matrix.zero_apply, ite_eq_right_iff]
      intro hadj
      have hpos := hadj.degree_pos_left
      rw [hG.degree_eq u] at hpos
      omega
    have heval := G.eval_charpoly_adjMatrix_adjEigenvalues i
    rw [hadj0, Matrix.charpoly_zero, Polynomial.eval_pow, Polynomial.eval_X] at heval
    have h0 : G.adjEigenvalues i = 0 := by
      by_contra hne
      exact pow_ne_zero _ hne heval
    simp [h0]
  · have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    have hle := normLapEigenvalues_le_two G i
    rw [normLapEigenvalues_of_isRegularOfDegree hG hr i] at hle
    have hmul := mul_le_mul_of_nonneg_right (by linarith : -1 ≤ G.adjEigenvalues i / r) hr_pos.le
    rw [div_mul_cancel₀ _ hr_pos.ne'] at hmul
    linarith

private lemma isRegularOfDegree_top (k : ℕ) :
    (⊤ : SimpleGraph (Fin k)).IsRegularOfDegree (k - 1) := by
  intro v
  rw [(SimpleGraph.degree_eq_card_sub_one (G := ⊤) v).mpr fun _ h ↦ h, Fintype.card_fin]

private lemma card_edgeFinset_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).edgeFinset.card = 6 := by
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]; decide

private lemma card_edgeFinset_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]; decide

private lemma charpoly_normLapMatrix_top {k : ℕ} (hk : 2 ≤ k) :
    (⊤ : SimpleGraph (Fin k)).normLapMatrix.charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C ((k : ℝ) / ((k : ℝ) - 1))) ^ (k - 1) := by
  let G : SimpleGraph (Fin k) := ⊤
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (by omega)
  have hreg := isRegularOfDegree_top k
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1_ne : (k : ℝ) - 1 ≠ 0 := by linarith
  refine eq_of_forall_gt_eval_eq 0 fun x _ ↦ ?_
  have hmat : Matrix.scalar (Fin k) x - G.normLapMatrix =
      (x - (k : ℝ) / ((k : ℝ) - 1)) • (1 : Matrix (Fin k) (Fin k) ℝ) -
        (-((k : ℝ) - 1)⁻¹) • allOnesMatrix (Fin k) := by
    ext u v
    by_cases huv : u = v
    · subst huv
      have hpos : 0 < G.degree u := by rw [hreg.degree_eq u]; omega
      simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
        G.normLapMatrix_apply_self_of_degree_pos hpos, Matrix.smul_apply, Matrix.one_apply_eq,
        allOnesMatrix_apply, smul_eq_mul, mul_one]
      field_simp [hk1_ne]; ring
    · have hadj : G.Adj u v := huv
      have hdu : (G.degree u : ℝ) = (k : ℝ) - 1 := by
        rw [hreg.degree_eq u, Nat.cast_sub (by omega), Nat.cast_one]
      have hdv : (G.degree v : ℝ) = (k : ℝ) - 1 := by
        rw [hreg.degree_eq v, Nat.cast_sub (by omega), Nat.cast_one]
      simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ huv, zero_sub,
        G.normLapMatrix_apply_of_adj hadj, hdu, hdv,
        Real.sqrt_mul_self (by linarith : (0 : ℝ) ≤ (k : ℝ) - 1), neg_neg, Matrix.smul_apply,
        Matrix.one_apply_ne huv, allOnesMatrix_apply, smul_eq_mul, mul_zero, mul_one]
  rw [Matrix.eval_charpoly, hmat, det_smul_one_sub_smul_allOnesMatrix, Fintype.card_fin,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  have hlin : x - (k : ℝ) / ((k : ℝ) - 1) - (k : ℝ) * -((k : ℝ) - 1)⁻¹ = x := by
    field_simp [hk1_ne]; ring
  rw [hlin, mul_comm]

private lemma multiset_normLapEigenvalues_top_filter {k : ℕ} (hk : 2 ≤ k) :
    (Finset.univ.filter (fun i : Fin (Fintype.card (Fin k)) ↦ i.val ≠ 0)).val.map
        (normLapEigenvalues (⊤ : SimpleGraph (Fin k))) =
      Multiset.replicate (k - 1) ((k : ℝ) / ((k : ℝ) - 1)) := by
  let G : SimpleGraph (Fin k) := ⊤
  have hk_pos : 0 < Fintype.card (Fin k) := by rw [Fintype.card_fin]; omega
  let i₀ : Fin (Fintype.card (Fin k)) := ⟨0, hk_pos⟩
  have hi₀ : normLapEigenvalues G i₀ = 0 := normLapEigenvalues_zero G hk_pos
  have hfilt : Finset.univ.filter (fun i : Fin (Fintype.card (Fin k)) ↦ i.val ≠ 0) =
      Finset.univ.erase i₀ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, i₀,
      Fin.ext_iff, and_true]
  have hcp_roots : G.normLapMatrix.charpoly.roots =
      (0 : ℝ) ::ₘ Multiset.replicate (k - 1) ((k : ℝ) / ((k : ℝ) - 1)) := by
    rw [charpoly_normLapMatrix_top hk,
      Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero
        (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))),
      Polynomial.roots_X, Polynomial.roots_pow, Polynomial.roots_X_sub_C,
      Multiset.nsmul_singleton, Multiset.singleton_add]
  have huniv_eq : (Finset.univ : Finset (Fin (Fintype.card (Fin k)))).val =
      i₀ ::ₘ (Finset.univ.erase i₀).val := by
    rw [Finset.erase_val, Multiset.cons_erase (Finset.mem_univ i₀)]
  have hmap_eq : (0 : ℝ) ::ₘ
      (Finset.univ.filter (fun i : Fin (Fintype.card (Fin k)) ↦ i.val ≠ 0)).val.map
        (normLapEigenvalues G) =
      (0 : ℝ) ::ₘ Multiset.replicate (k - 1) ((k : ℝ) / ((k : ℝ) - 1)) := by
    rw [hfilt]
    nth_rw 1 [← hi₀]
    rw [← Multiset.map_cons, ← huniv_eq, ← roots_charpoly_normLapMatrix, hcp_roots]
  exact (Multiset.cons_inj_right (0 : ℝ)).mp hmap_eq

private lemma normLapEigenvalues_top_of_ne_zero {k : ℕ} (hk : 2 ≤ k)
    {i : Fin (Fintype.card (Fin k))} (hi : i.val ≠ 0) :
    normLapEigenvalues (⊤ : SimpleGraph (Fin k)) i = (k : ℝ) / ((k : ℝ) - 1) := by
  have hmem : normLapEigenvalues (⊤ : SimpleGraph (Fin k)) i ∈
      Multiset.replicate (k - 1) ((k : ℝ) / ((k : ℝ) - 1)) := by
    rw [← multiset_normLapEigenvalues_top_filter hk]
    exact Multiset.mem_map_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  exact Multiset.eq_of_mem_replicate hmem

private lemma adjEigenvalues_top_of_ne_zero {k : ℕ} (hk : 2 ≤ k)
    {i : Fin (Fintype.card (Fin k))} (hi : i.val ≠ 0) :
    (⊤ : SimpleGraph (Fin k)).adjEigenvalues i = -1 := by
  have hr : 0 < k - 1 := by omega
  have hμ := normLapEigenvalues_of_isRegularOfDegree (isRegularOfDegree_top k) hr i
  rw [normLapEigenvalues_top_of_ne_zero hk hi, Nat.cast_sub (by omega), Nat.cast_one] at hμ
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1_ne : (k : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hk1_ne] at hμ
  linarith

private lemma sum_filter_const_of_top {k : ℕ} (hk : 2 ≤ k)
    (g : Fin (Fintype.card (Fin k)) → ℝ) (c : ℝ) (hg : ∀ i, i.val ≠ 0 → g i = c) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin k)) ↦ i.val ≠ 0), g i =
      ((k - 1 : ℕ) : ℝ) * c := by
  rw [Finset.sum_congr rfl fun i hi ↦ hg i (Finset.mem_filter.mp hi).2,
    Finset.sum_const, card_filter_val_ne_zero (by rw [Fintype.card_fin]; omega),
    Fintype.card_fin, nsmul_eq_mul]

private lemma prod_filter_const_of_top {k : ℕ} (hk : 2 ≤ k)
    (g : Fin (Fintype.card (Fin k)) → ℝ[X]) (c : ℝ[X]) (hg : ∀ i, i.val ≠ 0 → g i = c) :
    ∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin k)) ↦ i.val ≠ 0), g i =
      c ^ (k - 1) := by
  rw [Finset.prod_congr rfl fun i hi ↦ hg i (Finset.mem_filter.mp hi).2,
    Finset.prod_const, card_filter_val_ne_zero (by rw [Fintype.card_fin]; omega),
    Fintype.card_fin]

end Helpers

/-! ### 2. Kemeny's Constant and Degree Kirchhoff Index of $C(G)$ (Theorem 5.2) -/

section CentralGraphInvariants

/-- **Kemeny's constant of the central graph `centralGraph G`**: for any `r`-regular graph `G`
on `n ≥ 2` vertices with `m = G.edgeFinset.card` edges and adjacency eigenvalues `λᵢ`,
`K(C(G)) = m - n + (n - 1) / (n - 1 + r) + ∑_{i ≠ 0} 2 (2n + λᵢ - 1) / (2n + λᵢ - r)`. -/
theorem kemenyConstant_centralGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hG : G.IsRegularOfDegree r) (hV : 2 ≤ Fintype.card V) :
    (centralGraph G).kemenyConstant =
      (G.edgeFinset.card : ℝ) - Fintype.card V +
        ((Fintype.card V : ℝ) - 1) / ((Fintype.card V : ℝ) - 1 + r) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.val ≠ 0),
          2 * (2 * (Fintype.card V : ℝ) + G.adjEigenvalues i - 1) /
            (2 * (Fintype.card V : ℝ) + G.adjEigenvalues i - r) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hr_le : (r : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
    have hr_lt : r < Fintype.card V := hG.degree_eq v₀ ▸ G.degree_lt_card_verts v₀
    have : (r : ℝ) + 1 ≤ Fintype.card V := by exact_mod_cast hr_lt
    linarith
  have hn_ge : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV
  have hn1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by linarith
  have hnr_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 + r := by positivity
  let baseQuad : ℝ[X] :=
    (Polynomial.X - 1) * ((Polynomial.X - 1) +
        Polynomial.C (((Fintype.card V : ℝ) - 1 - r) / ((Fintype.card V : ℝ) - 1))) -
      Polynomial.C ((r : ℝ) / ((Fintype.card V : ℝ) - 1))
  let eigenQuad : Fin (Fintype.card V) → ℝ[X] := fun i ↦
    (Polynomial.X - 1) * ((Polynomial.X - 1) +
        Polynomial.C ((-1 - G.adjEigenvalues i) / ((Fintype.card V : ℝ) - 1))) -
      Polynomial.C ((G.adjEigenvalues i + r) / (2 * ((Fintype.card V : ℝ) - 1)))
  have hbase_ne : baseQuad ≠ 0 := fun h0 ↦ by
    have hcard := card_roots_centralGraph_baseQuadratic (V := V) r hV
    change baseQuad.roots.card = 2 at hcard
    rw [h0, Polynomial.roots_zero, Multiset.card_zero] at hcard; omega
  have heigen_ne : ∀ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.val ≠ 0),
      eigenQuad i ≠ 0 := fun i _ h0 ↦ by
    have hcard := card_roots_centralGraph_eigenQuadratic hG hV i
    change (eigenQuad i).roots.card = 2 at hcard
    rw [h0, Polynomial.roots_zero, Multiset.card_zero] at hcard; omega
  have hlhs_sum : (((Polynomial.X - 1 : ℝ[X]) ^ Fintype.card V *
      (centralGraph G).normLapMatrix.charpoly).roots.map Inv.inv).sum =
      (Fintype.card V : ℝ) + (centralGraph G).kemenyConstant := by
    rw [sum_roots_inv_mul (pow_ne_zero _ (by simpa using Polynomial.X_sub_C_ne_zero (1 : ℝ)))
      (Matrix.charpoly_monic _).ne_zero, sum_roots_inv_X_sub_one_pow,
      ← kemenyConstant_eq_sum_roots_inv (connected_centralGraph G hV)]
  have hbase_sum : (baseQuad.roots.map Inv.inv).sum =
      ((Fintype.card V : ℝ) - 1) / ((Fintype.card V : ℝ) - 1 + r) := by
    dsimp only [baseQuad]
    rw [roots_centralGraph_baseQuadratic r hV, Multiset.map_add, Multiset.map_singleton,
      Multiset.map_singleton, Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_singleton,
      inv_zero, zero_add, inv_div]
  have heigen_sum : ∀ i : Fin (Fintype.card V), ((eigenQuad i).roots.map Inv.inv).sum =
      2 * (2 * (Fintype.card V : ℝ) + G.adjEigenvalues i - 1) /
        (2 * (Fintype.card V : ℝ) + G.adjEigenvalues i - r) := fun i ↦ by
    let b : ℝ := (-1 - G.adjEigenvalues i) / ((Fintype.card V : ℝ) - 1)
    let d : ℝ := (G.adjEigenvalues i + r) / (2 * ((Fintype.card V : ℝ) - 1))
    let s : ℝ := 2 - b
    let p : ℝ := 1 - b - d
    have hrew : eigenQuad i = Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C p :=
      shifted_quad_eq b d
    have hsp : (Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C p).Splits := by
      rw [Polynomial.splits_iff_card_roots, natDegree_X_sq_sub_C_mul_X_add_C, ← hrew]
      exact card_roots_centralGraph_eigenQuadratic hG hV i
    have hpos_num : 0 < 2 * (Fintype.card V : ℝ) + G.adjEigenvalues i - r := by
      linarith [adjEigenvalues_add_deg_nonneg hG i]
    have hp_eq : p = (2 * (Fintype.card V : ℝ) + G.adjEigenvalues i - r) /
        (2 * ((Fintype.card V : ℝ) - 1)) := by
      dsimp [p, b, d]; field_simp [hn1_pos.ne']; ring
    have hs_eq : s = (2 * (Fintype.card V : ℝ) + G.adjEigenvalues i - 1) /
        ((Fintype.card V : ℝ) - 1) := by
      dsimp [s, b]; field_simp [hn1_pos.ne']; ring
    have hp_ne : p ≠ 0 := by rw [hp_eq]; exact (div_pos hpos_num (by positivity)).ne'
    rw [hrew, sum_roots_inv_quad_of_splits hsp hp_ne, hp_eq, hs_eq]
    field_simp [hn1_pos.ne', hpos_num.ne']
  have heq := congrArg (fun P : ℝ[X] ↦ (P.roots.map Inv.inv).sum)
    (mul_charpoly_normLapMatrix_centralGraph hG hV)
  change (((Polynomial.X - 1 : ℝ[X]) ^ Fintype.card V *
      (centralGraph G).normLapMatrix.charpoly).roots.map Inv.inv).sum =
      (((Polynomial.X - 1 : ℝ[X]) ^ G.edgeFinset.card * baseQuad *
        ∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.val ≠ 0),
          eigenQuad i).roots.map Inv.inv).sum at heq
  rw [hlhs_sum, sum_roots_inv_mul
      (mul_ne_zero (pow_ne_zero _ (by simpa using Polynomial.X_sub_C_ne_zero (1 : ℝ))) hbase_ne)
      (Finset.prod_ne_zero_iff.mpr heigen_ne),
    sum_roots_inv_mul (pow_ne_zero _ (by simpa using Polynomial.X_sub_C_ne_zero (1 : ℝ)))
      hbase_ne,
    sum_roots_inv_X_sub_one_pow, hbase_sum, sum_roots_inv_prod _ _ heigen_ne] at heq
  simp_rw [heigen_sum] at heq
  linarith

/-- **Degree Kirchhoff index of the central graph `centralGraph G`**: for any `r`-regular graph `G`
on `n ≥ 2` vertices with `m = G.edgeFinset.card` edges and adjacency eigenvalues `λᵢ`,
`Kf*(C(G)) = (2 m + n (n - 1)) * K(C(G))`. -/
theorem degreeKirchhoffIndex_centralGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hG : G.IsRegularOfDegree r) (hV : 2 ≤ Fintype.card V) :
    degreeKirchhoffIndex (centralGraph G) =
      (2 * (G.edgeFinset.card : ℝ) +
          (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) *
        ((G.edgeFinset.card : ℝ) - Fintype.card V +
          ((Fintype.card V : ℝ) - 1) / ((Fintype.card V : ℝ) - 1 + r) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.val ≠ 0),
            2 * (2 * (Fintype.card V : ℝ) + G.adjEigenvalues i - 1) /
              (2 * (Fintype.card V : ℝ) + G.adjEigenvalues i - r)) := by
  rw [degreeKirchhoffIndex_eq_two_mul_card_edges_mul_kemenyConstant (connected_centralGraph G hV),
    kemenyConstant_centralGraph hG hV]
  have h2m : 2 * ((centralGraph G).edgeFinset.card : ℝ) =
      2 * (G.edgeFinset.card : ℝ) + (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    have hnat : (2 * (centralGraph G).edgeFinset.card : ℝ) =
        (2 * G.edgeFinset.card + Fintype.card V * (Fintype.card V - 1) : ℕ) := by
      exact_mod_cast two_mul_card_edgeFinset_centralGraph G
    push_cast at hnat
    rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one] at hnat
    exact hnat
  rw [h2m]

end CentralGraphInvariants

/-! ### 3. Kemeny's Constant and Degree Kirchhoff Index of $G_1 \dot{\vee} G_2$ (Theorem 5.3) -/

section CentralVertexJoinInvariants

/-- **Kemeny's constant of the central vertex join `centralVertexJoin G₁ G₂`** (repaired): for any
`r₁`-regular graph `G₁` on `n₁ ≥ 1` vertices with `m₁` edges and any `r₂`-regular graph `G₂` on
`n₂ ≥ 1` vertices, expressing `K(G₁ ∨̇ G₂)` in terms of `normLapEigenvalues G₁` and
`normLapEigenvalues G₂` with the repaired reduced-quadratic numerator sign `+ r₁ * r₂` and
denominator `n₁ * (n₁ + 2 * n₂ + r₁ - 1) + n₂ * r₂`. -/
theorem kemenyConstant_centralVertexJoin {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [Nonempty V₁] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₁ r₂ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂) :
    (centralVertexJoin G₁ G₂).kemenyConstant =
      (G₁.edgeFinset.card : ℝ) - Fintype.card V₁ +
        ((Fintype.card V₁ : ℝ) *
            (2 * (Fintype.card V₁ : ℝ) + 3 * Fintype.card V₂ + r₁ + r₂) +
          2 * (Fintype.card V₂ : ℝ) * r₂ - 2 * Fintype.card V₁ - r₂ +
          (r₁ : ℝ) * r₂) /
          ((Fintype.card V₁ : ℝ) *
              ((Fintype.card V₁ : ℝ) + 2 * Fintype.card V₂ + r₁ - 1) +
            (Fintype.card V₂ : ℝ) * r₂) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₂) ↦ i.val ≠ 0),
          ((r₂ : ℝ) + Fintype.card V₁) /
            ((Fintype.card V₁ : ℝ) + (r₂ : ℝ) * normLapEigenvalues G₂ i)) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₁) ↦ i.val ≠ 0),
          2 * (-(r₁ : ℝ) * normLapEigenvalues G₁ i + 2 * Fintype.card V₁ +
              2 * Fintype.card V₂ + r₁ - 1) /
            (2 * (Fintype.card V₁ : ℝ) + 2 * Fintype.card V₂ -
              (r₁ : ℝ) * normLapEigenvalues G₁ i)) := by
  have hn₁_pos : 0 < Fintype.card V₁ := Fintype.card_pos
  have hn₂_pos : 0 < Fintype.card V₂ := Fintype.card_pos
  have hV₁₂ : 2 ≤ Fintype.card V₁ + Fintype.card V₂ := by omega
  have hn₁ : (1 : ℝ) ≤ Fintype.card V₁ := by exact_mod_cast hn₁_pos
  have hn₂ : (1 : ℝ) ≤ Fintype.card V₂ := by exact_mod_cast hn₂_pos
  have hr₁_nn : (0 : ℝ) ≤ r₁ := Nat.cast_nonneg r₁
  have hr₂_nn : (0 : ℝ) ≤ r₂ := Nat.cast_nonneg r₂
  obtain ⟨v₀⟩ := ‹Nonempty V₁›
  have hr₁_lt : (r₁ : ℝ) < Fintype.card V₁ := by
    exact_mod_cast (hG₁.degree_eq v₀ ▸ G₁.degree_lt_card_verts v₀)
  let P₂ : Fin (Fintype.card V₂) → ℝ[X] := fun i ↦
    Polynomial.X - Polynomial.C (((Fintype.card V₁ : ℝ) + (r₂ : ℝ) * normLapEigenvalues G₂ i) /
      ((r₂ : ℝ) + Fintype.card V₁))
  let cub : ℝ[X] := centralVertexJoinCubic (Fintype.card V₁) (Fintype.card V₂) r₁ r₂
  let rquad : ℝ[X] := centralVertexJoinReducedQuad (Fintype.card V₁) (Fintype.card V₂) r₁ r₂
  let Q₁ : Fin (Fintype.card V₁) → ℝ[X] := fun i ↦
    centralVertexJoinQuad (Fintype.card V₁) (Fintype.card V₂) r₁ (normLapEigenvalues G₁ i)
  have hP₂_ne : ∀ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₂) ↦ i.val ≠ 0),
      P₂ i ≠ 0 := fun i _ ↦ Polynomial.X_sub_C_ne_zero _
  have hcub_ne : cub ≠ 0 := (monic_centralVertexJoinCubic _ _ _ _).ne_zero
  have hQ₁_ne : ∀ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₁) ↦ i.val ≠ 0),
      Q₁ i ≠ 0 := fun i _ ↦ (monic_centralVertexJoinQuad _ _ _ _).ne_zero
  have hlhs_sum : (((Polynomial.X - 1 : ℝ[X]) ^ Fintype.card V₁ *
      (centralVertexJoin G₁ G₂).normLapMatrix.charpoly).roots.map Inv.inv).sum =
      (Fintype.card V₁ : ℝ) + (centralVertexJoin G₁ G₂).kemenyConstant := by
    rw [sum_roots_inv_mul (pow_ne_zero _ (by simpa using Polynomial.X_sub_C_ne_zero (1 : ℝ)))
      (Matrix.charpoly_monic _).ne_zero, sum_roots_inv_X_sub_one_pow,
      ← kemenyConstant_eq_sum_roots_inv (connected_centralVertexJoin G₁ G₂)]
  have hP₂_sum : ∀ i : Fin (Fintype.card V₂), ((P₂ i).roots.map Inv.inv).sum =
      ((r₂ : ℝ) + Fintype.card V₁) /
        ((Fintype.card V₁ : ℝ) + (r₂ : ℝ) * normLapEigenvalues G₂ i) := fun i ↦ by
    dsimp only [P₂]
    rw [Polynomial.roots_X_sub_C, Multiset.map_singleton, Multiset.sum_singleton, inv_div]
  have hrquad_sum : (cub.roots.map Inv.inv).sum =
      ((Fintype.card V₁ : ℝ) *
          (2 * (Fintype.card V₁ : ℝ) + 3 * Fintype.card V₂ + r₁ + r₂) +
        2 * (Fintype.card V₂ : ℝ) * r₂ - 2 * Fintype.card V₁ - r₂ + (r₁ : ℝ) * r₂) /
        ((Fintype.card V₁ : ℝ) *
            ((Fintype.card V₁ : ℝ) + 2 * Fintype.card V₂ + r₁ - 1) +
          (Fintype.card V₂ : ℝ) * r₂) := by
    have hd₁_pos : 0 < (Fintype.card V₁ : ℝ) + Fintype.card V₂ - 1 := by linarith
    have hd₃_pos : 0 < (Fintype.card V₁ : ℝ) + r₂ := by linarith
    have hden_pos : 0 < (Fintype.card V₁ : ℝ) *
        ((Fintype.card V₁ : ℝ) + 2 * Fintype.card V₂ + r₁ - 1) +
        (Fintype.card V₂ : ℝ) * r₂ := by nlinarith
    have hp_pos : 0 < ((Fintype.card V₁ : ℝ) ^ 2 + 2 * Fintype.card V₁ * Fintype.card V₂ +
          Fintype.card V₁ * r₁ - Fintype.card V₁ + Fintype.card V₂ * r₂) /
        (((Fintype.card V₁ : ℝ) + Fintype.card V₂ - 1) * ((Fintype.card V₁ : ℝ) + r₂)) :=
      div_pos (by nlinarith) (mul_pos hd₁_pos hd₃_pos)
    have hsp := splits_centralVertexJoinReducedQuad hG₁ hG₂
    rw [centralVertexJoinReducedQuad_def] at hsp
    have hcub_eq : cub = Polynomial.X * rquad :=
      centralVertexJoinCubic_eq_X_mul r₁ r₂ hn₁_pos hn₂_pos
    rw [hcub_eq, sum_roots_inv_mul Polynomial.X_ne_zero
        (monic_centralVertexJoinReducedQuad _ _ _ _).ne_zero,
      Polynomial.roots_X, Multiset.map_singleton, Multiset.sum_singleton, inv_zero, zero_add]
    change (rquad.roots.map Inv.inv).sum = _
    dsimp only [rquad]
    rw [centralVertexJoinReducedQuad_def, sum_roots_inv_quad_of_splits hsp hp_pos.ne']
    field_simp [hd₁_pos.ne', hd₃_pos.ne', hden_pos.ne']; ring
  have hQ₁_sum : ∀ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₁) ↦ i.val ≠ 0),
      ((Q₁ i).roots.map Inv.inv).sum =
        2 * (-(r₁ : ℝ) * normLapEigenvalues G₁ i + 2 * Fintype.card V₁ +
            2 * Fintype.card V₂ + r₁ - 1) /
          (2 * (Fintype.card V₁ : ℝ) + 2 * Fintype.card V₂ -
            (r₁ : ℝ) * normLapEigenvalues G₁ i) := fun i hi ↦ by
    have hi_ne : i.val ≠ 0 := (Finset.mem_filter.mp hi).2
    have hsp := splits_centralVertexJoinQuad hG₁ hG₂ hi_ne
    rw [centralVertexJoinQuad_eq r₁ _ hV₁₂] at hsp
    have hd₁_pos : 0 < (Fintype.card V₁ : ℝ) + Fintype.card V₂ - 1 := by linarith
    have hμ_le : normLapEigenvalues G₁ i ≤ 2 := normLapEigenvalues_le_two G₁ i
    have hμ_nn : 0 ≤ normLapEigenvalues G₁ i := normLapEigenvalues_nonneg G₁ i
    have hnum_pos : 0 < 2 * (Fintype.card V₁ : ℝ) + 2 * Fintype.card V₂ -
        (r₁ : ℝ) * normLapEigenvalues G₁ i := by nlinarith
    have hp_pos : 0 < (2 * (Fintype.card V₁ : ℝ) + 2 * Fintype.card V₂ -
          (r₁ : ℝ) * normLapEigenvalues G₁ i) /
        (2 * ((Fintype.card V₁ : ℝ) + Fintype.card V₂ - 1)) :=
      div_pos hnum_pos (by linarith)
    dsimp only [Q₁]
    rw [centralVertexJoinQuad_eq r₁ _ hV₁₂, sum_roots_inv_quad_of_splits hsp hp_pos.ne']
    field_simp [hd₁_pos.ne', hnum_pos.ne']; ring
  have heq := congrArg (fun P : ℝ[X] ↦ (P.roots.map Inv.inv).sum)
    (charpoly_normLapMatrix_centralVertexJoin_mul_pow_eq_factors hG₁ hG₂)
  change (((Polynomial.X - 1 : ℝ[X]) ^ Fintype.card V₁ *
      (centralVertexJoin G₁ G₂).normLapMatrix.charpoly).roots.map Inv.inv).sum =
      (((Polynomial.X - 1 : ℝ[X]) ^ G₁.edgeFinset.card * (∏ i ∈ Finset.univ.filter
          (fun i : Fin (Fintype.card V₂) ↦ i.val ≠ 0), P₂ i) * cub *
        ∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₁) ↦ i.val ≠ 0),
          Q₁ i).roots.map Inv.inv).sum at heq
  have hprod₂_ne : (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₂) ↦ i.val ≠ 0),
      P₂ i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hP₂_ne
  have hprod₁_ne : (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₁) ↦ i.val ≠ 0),
      Q₁ i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hQ₁_ne
  rw [hlhs_sum, sum_roots_inv_mul
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _
        (by simpa using Polynomial.X_sub_C_ne_zero (1 : ℝ))) hprod₂_ne) hcub_ne) hprod₁_ne,
    sum_roots_inv_mul (mul_ne_zero (pow_ne_zero _
      (by simpa using Polynomial.X_sub_C_ne_zero (1 : ℝ))) hprod₂_ne) hcub_ne,
    sum_roots_inv_mul (pow_ne_zero _ (by simpa using Polynomial.X_sub_C_ne_zero (1 : ℝ)))
      hprod₂_ne,
    sum_roots_inv_X_sub_one_pow, sum_roots_inv_prod _ _ hP₂_ne,
    sum_roots_inv_prod _ _ hQ₁_ne, hrquad_sum,
    Finset.sum_congr rfl fun i _ ↦ hP₂_sum i, Finset.sum_congr rfl hQ₁_sum] at heq
  linarith

/-- **Degree Kirchhoff index of the central vertex join `centralVertexJoin G₁ G₂`** (repaired):
`Kf*(G₁ ∨̇ G₂) = (2 m₁ + 2 m₂ + 2 n₁ n₂ + n₁ (n₁ - 1)) * K(G₁ ∨̇ G₂)` with outer parentheses
around the edge-count prefactor and the repaired reduced-quadratic ratio. -/
theorem degreeKirchhoffIndex_centralVertexJoin {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [Nonempty V₁] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₁ r₂ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂) :
    degreeKirchhoffIndex (centralVertexJoin G₁ G₂) =
      (2 * (G₁.edgeFinset.card : ℝ) + 2 * (G₂.edgeFinset.card : ℝ) +
          2 * ((Fintype.card V₁ : ℝ) * Fintype.card V₂) +
          (Fintype.card V₁ : ℝ) * ((Fintype.card V₁ : ℝ) - 1)) *
        ((G₁.edgeFinset.card : ℝ) - Fintype.card V₁ +
          ((Fintype.card V₁ : ℝ) *
              (2 * (Fintype.card V₁ : ℝ) + 3 * Fintype.card V₂ + r₁ + r₂) +
            2 * (Fintype.card V₂ : ℝ) * r₂ - 2 * Fintype.card V₁ - r₂ +
            (r₁ : ℝ) * r₂) /
            ((Fintype.card V₁ : ℝ) *
                ((Fintype.card V₁ : ℝ) + 2 * Fintype.card V₂ + r₁ - 1) +
              (Fintype.card V₂ : ℝ) * r₂) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₂) ↦ i.val ≠ 0),
            ((r₂ : ℝ) + Fintype.card V₁) /
              ((Fintype.card V₁ : ℝ) + (r₂ : ℝ) * normLapEigenvalues G₂ i)) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₁) ↦ i.val ≠ 0),
            2 * (-(r₁ : ℝ) * normLapEigenvalues G₁ i + 2 * Fintype.card V₁ +
                2 * Fintype.card V₂ + r₁ - 1) /
              (2 * (Fintype.card V₁ : ℝ) + 2 * Fintype.card V₂ -
                (r₁ : ℝ) * normLapEigenvalues G₁ i))) := by
  rw [degreeKirchhoffIndex_eq_two_mul_card_edges_mul_kemenyConstant
      (connected_centralVertexJoin G₁ G₂),
    kemenyConstant_centralVertexJoin hG₁ hG₂]
  have h2m : 2 * ((centralVertexJoin G₁ G₂).edgeFinset.card : ℝ) =
      2 * (G₁.edgeFinset.card : ℝ) + 2 * (G₂.edgeFinset.card : ℝ) +
        2 * ((Fintype.card V₁ : ℝ) * Fintype.card V₂) +
        (Fintype.card V₁ : ℝ) * ((Fintype.card V₁ : ℝ) - 1) := by
    have hnat : (2 * (centralVertexJoin G₁ G₂).edgeFinset.card : ℝ) =
        (2 * G₁.edgeFinset.card + 2 * G₂.edgeFinset.card +
          2 * (Fintype.card V₁ * Fintype.card V₂) +
          Fintype.card V₁ * (Fintype.card V₁ - 1) : ℕ) := by
      exact_mod_cast two_mul_card_edgeFinset_centralVertexJoin G₁ G₂
    have hn₁ : 1 ≤ Fintype.card V₁ := Fintype.card_pos
    push_cast at hnat
    rw [Nat.cast_sub hn₁, Nat.cast_one] at hnat
    exact hnat
  rw [h2m]

private lemma kemenyConstant_centralVertexJoin_k4_k3 :
    (centralVertexJoin (⊤ : SimpleGraph (Fin 4)) (⊤ : SimpleGraph (Fin 3))).kemenyConstant =
      3998 / 315 := by
  rw [kemenyConstant_centralVertexJoin (isRegularOfDegree_top 4) (isRegularOfDegree_top 3),
    sum_filter_const_of_top (k := 3) (by decide) _ _ (fun i hi ↦ by
      rw [normLapEigenvalues_top_of_ne_zero (by decide) hi]),
    sum_filter_const_of_top (k := 4) (by decide) _ _ (fun i hi ↦ by
      rw [normLapEigenvalues_top_of_ne_zero (by decide) hi]),
    card_edgeFinset_top_fin_four, Fintype.card_fin, Fintype.card_fin]
  norm_num

/-- Counterexample to the printed Kemeny constant formula for the central vertex join on
`G₁ = K₄` (`⊤ : SimpleGraph (Fin 4)`) and `G₂ = K₃` (`⊤ : SimpleGraph (Fin 3)`): the true value
is `3998 / 315`, whereas the printed formula evaluates to `8728 / 665`. -/
theorem not_kemenyConstant_centralVertexJoin_printed :
    let G₁ : SimpleGraph (Fin 4) := ⊤
    let G₂ : SimpleGraph (Fin 3) := ⊤
    (centralVertexJoin G₁ G₂).kemenyConstant = 3998 / 315 ∧
    (centralVertexJoin G₁ G₂).kemenyConstant ≠
      (G₁.edgeFinset.card : ℝ) - Fintype.card (Fin 4) +
        ((Fintype.card (Fin 4) : ℝ) *
            (2 * (Fintype.card (Fin 4) : ℝ) + 3 * Fintype.card (Fin 3) + 3 + 2) +
          2 * (Fintype.card (Fin 3) : ℝ) * 2 - 2 * Fintype.card (Fin 4) - 2 -
          (3 : ℝ) * 2) /
          ((Fintype.card (Fin 4) : ℝ) *
              ((Fintype.card (Fin 4) : ℝ) + 2 * Fintype.card (Fin 3) - 2) +
            (Fintype.card (Fin 3) : ℝ) * 2) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin 3)) ↦ i.val ≠ 0),
          ((2 : ℝ) + Fintype.card (Fin 4)) /
            ((Fintype.card (Fin 4) : ℝ) + (2 : ℝ) * normLapEigenvalues G₂ i)) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin 4)) ↦ i.val ≠ 0),
          2 * (-(3 : ℝ) * normLapEigenvalues G₁ i + 2 * Fintype.card (Fin 4) +
              2 * Fintype.card (Fin 3) + 3 - 1) /
            (2 * (Fintype.card (Fin 4) : ℝ) + 2 * Fintype.card (Fin 3) -
              (3 : ℝ) * normLapEigenvalues G₁ i)) := by
  intro G₁ G₂
  have hval := kemenyConstant_centralVertexJoin_k4_k3
  refine ⟨hval, fun heq ↦ ?_⟩
  rw [hval,
    sum_filter_const_of_top (k := 3) (by decide) _ _ (fun i hi ↦ by
      rw [normLapEigenvalues_top_of_ne_zero (by decide) hi]),
    sum_filter_const_of_top (k := 4) (by decide) _ _ (fun i hi ↦ by
      rw [normLapEigenvalues_top_of_ne_zero (by decide) hi]),
    card_edgeFinset_top_fin_four, Fintype.card_fin, Fintype.card_fin] at heq
  norm_num at heq

/-- Counterexample to the printed degree Kirchhoff index formula for the central vertex join on
`G₁ = K₄` and `G₂ = K₃`: the true value is `23988 / 35`, differing from both the parenthesized
printed expression (`471312 / 665`) and the literal unparenthesized precedence (`132666 / 665`). -/
theorem not_degreeKirchhoffIndex_centralVertexJoin_printed :
    let G₁ : SimpleGraph (Fin 4) := ⊤
    let G₂ : SimpleGraph (Fin 3) := ⊤
    let printedK : ℝ :=
      (G₁.edgeFinset.card : ℝ) - Fintype.card (Fin 4) +
        ((Fintype.card (Fin 4) : ℝ) *
            (2 * (Fintype.card (Fin 4) : ℝ) + 3 * Fintype.card (Fin 3) + 3 + 2) +
          2 * (Fintype.card (Fin 3) : ℝ) * 2 - 2 * Fintype.card (Fin 4) - 2 -
          (3 : ℝ) * 2) /
          ((Fintype.card (Fin 4) : ℝ) *
              ((Fintype.card (Fin 4) : ℝ) + 2 * Fintype.card (Fin 3) - 2) +
            (Fintype.card (Fin 3) : ℝ) * 2) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin 3)) ↦ i.val ≠ 0),
          ((2 : ℝ) + Fintype.card (Fin 4)) /
            ((Fintype.card (Fin 4) : ℝ) + (2 : ℝ) * normLapEigenvalues G₂ i)) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin 4)) ↦ i.val ≠ 0),
          2 * (-(3 : ℝ) * normLapEigenvalues G₁ i + 2 * Fintype.card (Fin 4) +
              2 * Fintype.card (Fin 3) + 3 - 1) /
            (2 * (Fintype.card (Fin 4) : ℝ) + 2 * Fintype.card (Fin 3) -
              (3 : ℝ) * normLapEigenvalues G₁ i))
    degreeKirchhoffIndex (centralVertexJoin G₁ G₂) = 23988 / 35 ∧
    degreeKirchhoffIndex (centralVertexJoin G₁ G₂) ≠
      (2 * (G₁.edgeFinset.card : ℝ) + 2 * (G₂.edgeFinset.card : ℝ) +
        2 * (Fintype.card (Fin 4) : ℝ) * Fintype.card (Fin 3) +
        (Fintype.card (Fin 4) : ℝ) * ((Fintype.card (Fin 4) : ℝ) - 1)) * printedK ∧
    degreeKirchhoffIndex (centralVertexJoin G₁ G₂) ≠
      2 * (G₁.edgeFinset.card : ℝ) + 2 * (G₂.edgeFinset.card : ℝ) +
        2 * (Fintype.card (Fin 4) : ℝ) * Fintype.card (Fin 3) +
        (Fintype.card (Fin 4) : ℝ) * ((Fintype.card (Fin 4) : ℝ) - 1) * printedK := by
  intro G₁ G₂ printedK
  have h2m : 2 * ((centralVertexJoin G₁ G₂).edgeFinset.card : ℝ) = 54 := by
    have hnat : (2 * (centralVertexJoin G₁ G₂).edgeFinset.card : ℝ) =
        (2 * G₁.edgeFinset.card + 2 * G₂.edgeFinset.card +
          2 * (Fintype.card (Fin 4) * Fintype.card (Fin 3)) +
          Fintype.card (Fin 4) * (Fintype.card (Fin 4) - 1) : ℕ) := by
      exact_mod_cast two_mul_card_edgeFinset_centralVertexJoin G₁ G₂
    rw [card_edgeFinset_top_fin_four, card_edgeFinset_top_fin_three,
      Fintype.card_fin, Fintype.card_fin] at hnat
    norm_num at hnat; exact hnat
  have hkf : degreeKirchhoffIndex (centralVertexJoin G₁ G₂) = 23988 / 35 := by
    rw [degreeKirchhoffIndex_eq_two_mul_card_edges_mul_kemenyConstant
        (connected_centralVertexJoin G₁ G₂),
      h2m, kemenyConstant_centralVertexJoin_k4_k3]
    norm_num
  have hpk : printedK = 8728 / 665 := by
    dsimp only [printedK]
    rw [sum_filter_const_of_top (k := 3) (by decide) _ _ (fun i hi ↦ by
        rw [normLapEigenvalues_top_of_ne_zero (by decide) hi]),
      sum_filter_const_of_top (k := 4) (by decide) _ _ (fun i hi ↦ by
        rw [normLapEigenvalues_top_of_ne_zero (by decide) hi]),
      card_edgeFinset_top_fin_four, Fintype.card_fin, Fintype.card_fin]
    norm_num
  refine ⟨hkf, ?_, ?_⟩ <;>
    · rw [hkf, hpk, card_edgeFinset_top_fin_four, card_edgeFinset_top_fin_three,
        Fintype.card_fin, Fintype.card_fin]
      norm_num

end CentralVertexJoinInvariants

/-! ### 4. Kemeny's Constant and Degree Kirchhoff Index of $G_1 \veebar G_2$ (Theorem 5.4) -/

section CentralEdgeJoinInvariants

private lemma eval_zero_centralEdgeJoinQuad_ne_zero {V₁ V₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₁ r₂ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂)
    (hV₁ : 2 ≤ Fintype.card V₁) [Nonempty V₂] (hr₁ : 0 < r₁)
    {i : Fin (Fintype.card V₁)} (hi : i.val ≠ 0) :
    (centralEdgeJoinQuad (Fintype.card V₁) (Fintype.card V₂) r₁
      (normLapEigenvalues G₁ i)).eval 0 ≠ 0 := by
  classical
  have h2m₁ := two_mul_card_edgeFinset_of_isRegularOfDegree hG₁
  have hm₁_pos : 0 < G₁.edgeFinset.card := by nlinarith
  have hmr : 0 < r₂ + G₁.edgeFinset.card := by omega
  have hconn : (centralEdgeJoin G₁ G₂).Connected :=
    connected_centralEdgeJoin_of_edgeFinset_pos G₁ G₂ hm₁_pos
  set H := centralEdgeJoin G₁ G₂
  set L : ℝ[X] := (Polynomial.X - 1) ^ (Fintype.card V₁ + 1) * H.normLapMatrix.charpoly
  have hpow_ne : (Polynomial.X - 1 : ℝ[X]) ^ (Fintype.card V₁ + 1) ≠ 0 :=
    pow_ne_zero _ (by simpa using Polynomial.X_sub_C_ne_zero (1 : ℝ))
  have hcp_ne : H.normLapMatrix.charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hL_ne : L ≠ 0 := mul_ne_zero hpow_ne hcp_ne
  have hcardW : 0 < Fintype.card ((V₁ ⊕ G₁.edgeSet) ⊕ V₂) := by
    have : Nonempty ((V₁ ⊕ G₁.edgeSet) ⊕ V₂) := hconn.nonempty
    exact Fintype.card_pos
  let j₀ : Fin (Fintype.card ((V₁ ⊕ G₁.edgeSet) ⊕ V₂)) := ⟨0, hcardW⟩
  have hcount_cp : H.normLapMatrix.charpoly.roots.count (0 : ℝ) = 1 := by
    rw [roots_charpoly_normLapMatrix, Multiset.count_map]
    have hset : Finset.univ.filter
        (fun j : Fin (Fintype.card ((V₁ ⊕ G₁.edgeSet) ⊕ V₂)) ↦
          (0 : ℝ) = normLapEigenvalues H j) = {j₀} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
      · by_contra hjne
        have hjval : j.val ≠ 0 := fun hv ↦ hjne (Fin.ext hv)
        linarith [normLapEigenvalues_pos_of_connected hconn j hjval]
      · subst hj
        exact (normLapEigenvalues_zero H hcardW).symm
    rw [show Finset.univ.val.filter
        (fun j : Fin (Fintype.card ((V₁ ⊕ G₁.edgeSet) ⊕ V₂)) ↦
          (0 : ℝ) = normLapEigenvalues H j) = {j₀} from congrArg Finset.val hset,
      Multiset.card_singleton]
  have hcount_L : L.roots.count (0 : ℝ) = 1 := by
    have hpow_roots : ((Polynomial.X - 1 : ℝ[X]) ^ (Fintype.card V₁ + 1)).roots.count (0 : ℝ) =
        0 := by
      rw [show (Polynomial.X - 1 : ℝ[X]) = Polynomial.X - Polynomial.C 1 by simp,
        Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton,
        Multiset.count_replicate]
      simp
    rw [show L = (Polynomial.X - 1) ^ (Fintype.card V₁ + 1) * H.normLapMatrix.charpoly from rfl,
      Polynomial.roots_mul hL_ne, Multiset.count_add, hpow_roots, zero_add, hcount_cp]
  intro hev0
  let Q := centralEdgeJoinQuad (Fintype.card V₁) (Fintype.card V₂) r₁ (normLapEigenvalues G₁ i)
  have hQ_ne : Q ≠ 0 := centralEdgeJoinQuad_ne_zero _ _ _ _
  have hdvd_Q : Q ∣ ∏ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card V₁) ↦ j.val ≠ 0),
      centralEdgeJoinQuad (Fintype.card V₁) (Fintype.card V₂) r₁ (normLapEigenvalues G₁ j) :=
    Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  have hdvd_quart : Polynomial.X ∣
      centralEdgeJoinQuartic (Fintype.card V₁) (Fintype.card V₂) r₁ r₂ G₁.edgeFinset.card := by
    rw [centralEdgeJoinQuartic_eq_mul_centralEdgeJoinCubic hV₁ hmr h2m₁,
      centralEdgeJoinCubic_eq_X_mul_centralEdgeJoinReducedQuad]
    exact ⟨(Polynomial.X - 1) *
        centralEdgeJoinReducedQuad (Fintype.card V₁) (Fintype.card V₂) r₁ r₂ G₁.edgeFinset.card,
      by ring⟩
  have hdvd_L : Polynomial.X * Q ∣ L := by
    have hmul : Q * Polynomial.X ∣
        (∏ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card V₁) ↦ j.val ≠ 0),
          centralEdgeJoinQuad (Fintype.card V₁) (Fintype.card V₂) r₁
            (normLapEigenvalues G₁ j)) *
        centralEdgeJoinQuartic (Fintype.card V₁) (Fintype.card V₂) r₁ r₂ G₁.edgeFinset.card :=
      mul_dvd_mul hdvd_Q hdvd_quart
    rw [mul_comm Q Polynomial.X] at hmul
    refine hmul.trans ?_
    rw [show L = (Polynomial.X - 1) ^ (Fintype.card V₁ + 1) * H.normLapMatrix.charpoly from rfl,
      charpoly_normLapMatrix_centralEdgeJoin_mul_pow hG₁ hG₂ hV₁ hmr, mul_assoc]
    exact dvd_mul_left _ _
  have hle := Multiset.count_le_of_le (0 : ℝ) (Polynomial.roots.le_of_dvd hL_ne hdvd_L)
  have hcX : (Polynomial.X : ℝ[X]).roots.count (0 : ℝ) = 1 := by simp
  have hcQ : 1 ≤ Q.roots.count (0 : ℝ) :=
    Multiset.count_pos.mpr ((Polynomial.mem_roots hQ_ne).mpr hev0)
  rw [Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero hQ_ne), Multiset.count_add, hcX,
    hcount_L] at hle
  omega

/-- **Kemeny's constant of the central edge join `centralEdgeJoin G₁ G₂`** (repaired): for any
`r₁`-regular graph `G₁` on `n₁ ≥ 2` vertices with `0 < r₁` and `m₁` edges and any `r₂`-regular
graph `G₂` on `n₂ ≥ 1` vertices, expressing `K(G₁ ⊽ G₂)` in terms of `normLapEigenvalues G₁` and
`normLapEigenvalues G₂` with the repaired reduced-quadratic denominator
`m₁ (2 n₂² r₁ + 2 n₁ n₂ + 6 n₂ r₁ + 4 n₁ - 2 n₂ + 4 r₁ - 4) + 2 n₂ r₁ r₂ + n₂² r₁ r₂` and the
repaired `G₁`-eigenvalue denominator `n₁ n₂ + n₂ r₁ + 2 n₁ - n₂ r₁ μ̃ᵢ(G₁) - r₁ μ̃ᵢ(G₁)`. -/
theorem kemenyConstant_centralEdgeJoin {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₁ r₂ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂)
    (hV₁ : 2 ≤ Fintype.card V₁) (hr₁ : 0 < r₁) :
    (centralEdgeJoin G₁ G₂).kemenyConstant =
      (G₁.edgeFinset.card : ℝ) - Fintype.card V₁ - 1 +
        ((r₂ : ℝ) * (4 * (Fintype.card V₁ : ℝ) * Fintype.card V₂ - (Fintype.card V₂ : ℝ) ^ 2 +
              6 * Fintype.card V₂ * r₁ + 4 * Fintype.card V₁ - 4 * Fintype.card V₂ +
              4 * r₁ - 4) +
            ((Fintype.card V₂ : ℝ) ^ 2 * ((Fintype.card V₁ : ℝ) * r₂ +
                2 * Fintype.card V₁ * G₁.edgeFinset.card + 2 * r₁ * r₂ +
                3 * G₁.edgeFinset.card * r₁) +
              (G₁.edgeFinset.card : ℝ) * (10 * Fintype.card V₁ * Fintype.card V₂ -
                2 * (Fintype.card V₂ : ℝ) ^ 2 + 10 * Fintype.card V₂ * r₁ +
                12 * Fintype.card V₁ - 10 * Fintype.card V₂ + 8 * r₁ - 12))) /
          ((G₁.edgeFinset.card : ℝ) * (2 * (Fintype.card V₂ : ℝ) ^ 2 * r₁ +
              2 * Fintype.card V₁ * Fintype.card V₂ + 6 * Fintype.card V₂ * r₁ +
              4 * Fintype.card V₁ - 2 * Fintype.card V₂ + 4 * r₁ - 4) +
            2 * Fintype.card V₂ * r₁ * r₂ + (Fintype.card V₂ : ℝ) ^ 2 * r₁ * r₂) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₂) ↦ i.val ≠ 0),
          ((r₂ : ℝ) + G₁.edgeFinset.card) /
            ((G₁.edgeFinset.card : ℝ) + (r₂ : ℝ) * normLapEigenvalues G₂ i)) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₁) ↦ i.val ≠ 0),
          (-(Fintype.card V₂ : ℝ) * r₁ * normLapEigenvalues G₁ i -
              2 * r₁ * normLapEigenvalues G₁ i + 2 * Fintype.card V₁ * Fintype.card V₂ +
              Fintype.card V₂ * r₁ + 4 * Fintype.card V₁ - Fintype.card V₂ + 2 * r₁ - 2) /
            ((Fintype.card V₁ : ℝ) * Fintype.card V₂ + Fintype.card V₂ * r₁ +
              2 * Fintype.card V₁ - Fintype.card V₂ * r₁ * normLapEigenvalues G₁ i -
              r₁ * normLapEigenvalues G₁ i)) := by
  have h2m₁ : 2 * G₁.edgeFinset.card = Fintype.card V₁ * r₁ :=
    two_mul_card_edgeFinset_of_isRegularOfDegree hG₁
  have hm₁_pos_nat : 0 < G₁.edgeFinset.card := by nlinarith
  have hmr_nat : 0 < r₂ + G₁.edgeFinset.card := by omega
  have hconn : (centralEdgeJoin G₁ G₂).Connected :=
    connected_centralEdgeJoin_of_edgeFinset_pos G₁ G₂ hm₁_pos_nat
  have hn₁ : (2 : ℝ) ≤ Fintype.card V₁ := by exact_mod_cast hV₁
  have hn₂ : (1 : ℝ) ≤ Fintype.card V₂ := by exact_mod_cast (Fintype.card_pos (α := V₂))
  have hr₁_ge : (1 : ℝ) ≤ r₁ := by exact_mod_cast hr₁
  have hr₂_nn : (0 : ℝ) ≤ r₂ := Nat.cast_nonneg r₂
  have hm₁_ge : (1 : ℝ) ≤ G₁.edgeFinset.card := by exact_mod_cast hm₁_pos_nat
  have hn₁1_pos : (0 : ℝ) < (Fintype.card V₁ : ℝ) - 1 := by linarith
  have hn₂2_pos : (0 : ℝ) < (Fintype.card V₂ : ℝ) + 2 := by linarith
  have hmr_pos : (0 : ℝ) < (r₂ : ℝ) + G₁.edgeFinset.card := by linarith
  let P₂ : Fin (Fintype.card V₂) → ℝ[X] := fun i ↦
    Polynomial.X - C ((G₁.edgeFinset.card : ℝ) / ((r₂ : ℝ) + G₁.edgeFinset.card)) -
      C ((r₂ : ℝ) / ((r₂ : ℝ) + G₁.edgeFinset.card) * normLapEigenvalues G₂ i)
  let Q₁ : Fin (Fintype.card V₁) → ℝ[X] := fun i ↦
    centralEdgeJoinQuad (Fintype.card V₁) (Fintype.card V₂) r₁ (normLapEigenvalues G₁ i)
  let quart : ℝ[X] :=
    centralEdgeJoinQuartic (Fintype.card V₁) (Fintype.card V₂) r₁ r₂ G₁.edgeFinset.card
  let rquad : ℝ[X] :=
    centralEdgeJoinReducedQuad (Fintype.card V₁) (Fintype.card V₂) r₁ r₂ G₁.edgeFinset.card
  have hP₂_eq : ∀ i : Fin (Fintype.card V₂), P₂ i =
      Polynomial.X - C (((G₁.edgeFinset.card : ℝ) + (r₂ : ℝ) * normLapEigenvalues G₂ i) /
        ((r₂ : ℝ) + G₁.edgeFinset.card)) := fun i ↦ by
    dsimp only [P₂]; rw [sub_sub, ← C_add]; congr 2; field_simp [hmr_pos.ne']
  have hP₂_ne : ∀ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₂) ↦ i.val ≠ 0),
      P₂ i ≠ 0 := fun i _ ↦ by rw [hP₂_eq i]; exact Polynomial.X_sub_C_ne_zero _
  have hQ₁_ne : ∀ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₁) ↦ i.val ≠ 0),
      Q₁ i ≠ 0 := fun i _ ↦ centralEdgeJoinQuad_ne_zero _ _ _ _
  have hquart_ne : quart ≠ 0 := centralEdgeJoinQuartic_ne_zero _ _ _ _ _
  have hlhs_sum : (((Polynomial.X - 1 : ℝ[X]) ^ (Fintype.card V₁ + 1) *
      (centralEdgeJoin G₁ G₂).normLapMatrix.charpoly).roots.map Inv.inv).sum =
      (Fintype.card V₁ : ℝ) + 1 + (centralEdgeJoin G₁ G₂).kemenyConstant := by
    rw [sum_roots_inv_mul (pow_ne_zero _ (by simpa using Polynomial.X_sub_C_ne_zero (1 : ℝ)))
      (Matrix.charpoly_monic _).ne_zero, sum_roots_inv_X_sub_one_pow,
      ← kemenyConstant_eq_sum_roots_inv hconn, Nat.cast_add, Nat.cast_one]
  have hP₂_sum : ∀ i : Fin (Fintype.card V₂), ((P₂ i).roots.map Inv.inv).sum =
      ((r₂ : ℝ) + G₁.edgeFinset.card) /
        ((G₁.edgeFinset.card : ℝ) + (r₂ : ℝ) * normLapEigenvalues G₂ i) := fun i ↦ by
    rw [hP₂_eq i, Polynomial.roots_X_sub_C, Multiset.map_singleton, Multiset.sum_singleton, inv_div]
  have hquart_sum : (quart.roots.map Inv.inv).sum =
      ((r₂ : ℝ) * (4 * (Fintype.card V₁ : ℝ) * Fintype.card V₂ - (Fintype.card V₂ : ℝ) ^ 2 +
            6 * Fintype.card V₂ * r₁ + 4 * Fintype.card V₁ - 4 * Fintype.card V₂ +
            4 * r₁ - 4) +
          ((Fintype.card V₂ : ℝ) ^ 2 * ((Fintype.card V₁ : ℝ) * r₂ +
              2 * Fintype.card V₁ * G₁.edgeFinset.card + 2 * r₁ * r₂ +
              3 * G₁.edgeFinset.card * r₁) +
            (G₁.edgeFinset.card : ℝ) * (10 * Fintype.card V₁ * Fintype.card V₂ -
              2 * (Fintype.card V₂ : ℝ) ^ 2 + 10 * Fintype.card V₂ * r₁ +
              12 * Fintype.card V₁ - 10 * Fintype.card V₂ + 8 * r₁ - 12))) /
        ((G₁.edgeFinset.card : ℝ) * (2 * (Fintype.card V₂ : ℝ) ^ 2 * r₁ +
            2 * Fintype.card V₁ * Fintype.card V₂ + 6 * Fintype.card V₂ * r₁ +
            4 * Fintype.card V₁ - 2 * Fintype.card V₂ + 4 * r₁ - 4) +
          2 * Fintype.card V₂ * r₁ * r₂ + (Fintype.card V₂ : ℝ) ^ 2 * r₁ * r₂) := by
    let a : ℝ := 1 - (r₁ : ℝ) / ((Fintype.card V₁ : ℝ) - 1) -
      (G₁.edgeFinset.card : ℝ) / ((r₂ : ℝ) + G₁.edgeFinset.card)
    let b : ℝ := (r₁ : ℝ) * G₁.edgeFinset.card /
        (((Fintype.card V₁ : ℝ) - 1) * ((r₂ : ℝ) + G₁.edgeFinset.card)) -
      2 * (r₁ : ℝ) / (((Fintype.card V₁ : ℝ) - 1) * ((Fintype.card V₂ : ℝ) + 2)) -
      (Fintype.card V₂ : ℝ) * G₁.edgeFinset.card /
        (((Fintype.card V₂ : ℝ) + 2) * ((r₂ : ℝ) + G₁.edgeFinset.card))
    let s : ℝ := 2 - a
    let p : ℝ := 1 - a + b
    have hrew : rquad = Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C p := by
      dsimp only [rquad]
      rw [centralEdgeJoinReducedQuad_def]
      exact centered_quad_eq a b
    have hsp : (Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C p).Splits := by
      rw [← hrew]; exact splits_centralEdgeJoinReducedQuad hG₁ hG₂ hV₁ hmr_nat
    set den : ℝ := (G₁.edgeFinset.card : ℝ) * (2 * (Fintype.card V₂ : ℝ) ^ 2 * r₁ +
          2 * Fintype.card V₁ * Fintype.card V₂ + 6 * Fintype.card V₂ * r₁ +
          4 * Fintype.card V₁ - 2 * Fintype.card V₂ + 4 * r₁ - 4) +
        2 * Fintype.card V₂ * r₁ * r₂ + (Fintype.card V₂ : ℝ) ^ 2 * r₁ * r₂
    have hden_pos : 0 < den := by
      have hmid : 0 < 2 * (Fintype.card V₂ : ℝ) ^ 2 * r₁ + 2 * Fintype.card V₁ * Fintype.card V₂ +
          6 * Fintype.card V₂ * r₁ + 4 * Fintype.card V₁ - 2 * Fintype.card V₂ + 4 * r₁ - 4 := by
        nlinarith
      have h1 : 0 < (G₁.edgeFinset.card : ℝ) * (2 * (Fintype.card V₂ : ℝ) ^ 2 * r₁ +
          2 * Fintype.card V₁ * Fintype.card V₂ + 6 * Fintype.card V₂ * r₁ +
          4 * Fintype.card V₁ - 2 * Fintype.card V₂ + 4 * r₁ - 4) :=
        mul_pos (by linarith) hmid
      have h2 : 0 ≤ 2 * (Fintype.card V₂ : ℝ) * r₁ * r₂ + (Fintype.card V₂ : ℝ) ^ 2 * r₁ * r₂ :=
        by positivity
      dsimp only [den]; linarith
    have hp_eq : p = den /
        (((Fintype.card V₁ : ℝ) - 1) * ((Fintype.card V₂ : ℝ) + 2) ^ 2 *
          ((r₂ : ℝ) + G₁.edgeFinset.card)) := by
      dsimp only [p, a, b, den]
      field_simp [hn₁1_pos.ne', hn₂2_pos.ne', hmr_pos.ne']; ring
    have hp_pos : 0 < p := by
      rw [hp_eq]
      exact div_pos hden_pos (mul_pos (mul_pos hn₁1_pos (sq_pos_of_pos hn₂2_pos)) hmr_pos)
    have hs_eq : s = (1 + (r₁ : ℝ) / ((Fintype.card V₁ : ℝ) - 1) +
        (G₁.edgeFinset.card : ℝ) / ((r₂ : ℝ) + G₁.edgeFinset.card)) := by
      dsimp only [s, a]; ring
    have hquart_fac : quart = (Polynomial.X - 1) * (Polynomial.X * rquad) := by
      dsimp only [quart, rquad]
      rw [centralEdgeJoinQuartic_eq_mul_centralEdgeJoinCubic hV₁ hmr_nat h2m₁,
        centralEdgeJoinCubic_eq_X_mul_centralEdgeJoinReducedQuad]
    dsimp only [rquad] at hrew
    rw [hquart_fac, sum_roots_inv_mul (by simpa using Polynomial.X_sub_C_ne_zero (1 : ℝ))
        (mul_ne_zero Polynomial.X_ne_zero (centralEdgeJoinReducedQuad_ne_zero _ _ _ _ _)),
      sum_roots_inv_mul Polynomial.X_ne_zero (centralEdgeJoinReducedQuad_ne_zero _ _ _ _ _),
      show ((Polynomial.X - 1 : ℝ[X]).roots.map Inv.inv).sum = 1 by
        simpa using sum_roots_inv_X_sub_one_pow 1,
      Polynomial.roots_X, Multiset.map_singleton, Multiset.sum_singleton, inv_zero, zero_add,
      hrew, sum_roots_inv_quad_of_splits hsp hp_pos.ne', hp_eq, hs_eq]
    change _ = _ / den
    field_simp [hn₁1_pos.ne', hn₂2_pos.ne', hmr_pos.ne', hden_pos.ne']
    dsimp only [den]; ring
  have hQ₁_sum : ∀ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₁) ↦ i.val ≠ 0),
      ((Q₁ i).roots.map Inv.inv).sum =
        (-(Fintype.card V₂ : ℝ) * r₁ * normLapEigenvalues G₁ i -
            2 * r₁ * normLapEigenvalues G₁ i + 2 * Fintype.card V₁ * Fintype.card V₂ +
            Fintype.card V₂ * r₁ + 4 * Fintype.card V₁ - Fintype.card V₂ + 2 * r₁ - 2) /
          ((Fintype.card V₁ : ℝ) * Fintype.card V₂ + Fintype.card V₂ * r₁ +
            2 * Fintype.card V₁ - Fintype.card V₂ * r₁ * normLapEigenvalues G₁ i -
            r₁ * normLapEigenvalues G₁ i) := fun i hi ↦ by
    have hi_ne : i.val ≠ 0 := (Finset.mem_filter.mp hi).2
    let a : ℝ := (-1 - (r₁ : ℝ) + r₁ * normLapEigenvalues G₁ i) / ((Fintype.card V₁ : ℝ) - 1)
    let b : ℝ := -((2 * (r₁ : ℝ) - r₁ * normLapEigenvalues G₁ i) /
      (((Fintype.card V₁ : ℝ) - 1) * ((Fintype.card V₂ : ℝ) + 2)))
    let s : ℝ := 2 - a
    let p : ℝ := 1 - a + b
    have hrew : Q₁ i = Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C p := by
      dsimp only [Q₁]
      rw [centralEdgeJoinQuad_def, sub_eq_add_neg _ (C _), ← C_neg]
      exact centered_quad_eq a b
    have hsp : (Polynomial.X ^ 2 - Polynomial.C s * Polynomial.X + Polynomial.C p).Splits := by
      rw [← hrew]; exact splits_centralEdgeJoinQuad hG₁ hG₂ hV₁ hmr_nat hi_ne
    have hev0_ne := eval_zero_centralEdgeJoinQuad_ne_zero hG₁ hG₂ hV₁ hr₁ hi_ne
    have hp_eval : (Q₁ i).eval 0 = p := by rw [hrew]; simp
    have hp_ne : p ≠ 0 := hp_eval ▸ hev0_ne
    have hp_eq : p = ((Fintype.card V₁ : ℝ) * Fintype.card V₂ + Fintype.card V₂ * r₁ +
          2 * Fintype.card V₁ - Fintype.card V₂ * r₁ * normLapEigenvalues G₁ i -
          r₁ * normLapEigenvalues G₁ i) /
        (((Fintype.card V₁ : ℝ) - 1) * ((Fintype.card V₂ : ℝ) + 2)) := by
      dsimp [p, a, b]; field_simp [hn₁1_pos.ne', hn₂2_pos.ne']; ring
    have hs_eq : s = (-(Fintype.card V₂ : ℝ) * r₁ * normLapEigenvalues G₁ i -
          2 * r₁ * normLapEigenvalues G₁ i + 2 * Fintype.card V₁ * Fintype.card V₂ +
          Fintype.card V₂ * r₁ + 4 * Fintype.card V₁ - Fintype.card V₂ + 2 * r₁ - 2) /
        (((Fintype.card V₁ : ℝ) - 1) * ((Fintype.card V₂ : ℝ) + 2)) := by
      dsimp [s, a]; field_simp [hn₁1_pos.ne', hn₂2_pos.ne']; ring
    have hden_ne : (Fintype.card V₁ : ℝ) * Fintype.card V₂ + Fintype.card V₂ * r₁ +
        2 * Fintype.card V₁ - Fintype.card V₂ * r₁ * normLapEigenvalues G₁ i -
        r₁ * normLapEigenvalues G₁ i ≠ 0 := fun hz ↦ by
      rw [hz, zero_div] at hp_eq; exact hp_ne hp_eq
    rw [hrew, sum_roots_inv_quad_of_splits hsp hp_ne, hp_eq, hs_eq]
    field_simp [hn₁1_pos.ne', hn₂2_pos.ne', hden_ne]
  have heq := congrArg (fun P : ℝ[X] ↦ (P.roots.map Inv.inv).sum)
    (charpoly_normLapMatrix_centralEdgeJoin_mul_pow hG₁ hG₂ hV₁ hmr_nat)
  change (((Polynomial.X - 1 : ℝ[X]) ^ (Fintype.card V₁ + 1) *
      (centralEdgeJoin G₁ G₂).normLapMatrix.charpoly).roots.map Inv.inv).sum =
      (((Polynomial.X - 1 : ℝ[X]) ^ G₁.edgeFinset.card * (∏ i ∈ Finset.univ.filter
          (fun i : Fin (Fintype.card V₂) ↦ i.val ≠ 0), P₂ i) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₁) ↦ i.val ≠ 0),
          Q₁ i) * quart).roots.map Inv.inv).sum at heq
  have hprod₂_ne : (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₂) ↦ i.val ≠ 0),
      P₂ i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hP₂_ne
  have hprod₁_ne : (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₁) ↦ i.val ≠ 0),
      Q₁ i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hQ₁_ne
  rw [hlhs_sum, sum_roots_inv_mul
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _
        (by simpa using Polynomial.X_sub_C_ne_zero (1 : ℝ))) hprod₂_ne) hprod₁_ne) hquart_ne,
    sum_roots_inv_mul (mul_ne_zero (pow_ne_zero _
      (by simpa using Polynomial.X_sub_C_ne_zero (1 : ℝ))) hprod₂_ne) hprod₁_ne,
    sum_roots_inv_mul (pow_ne_zero _ (by simpa using Polynomial.X_sub_C_ne_zero (1 : ℝ)))
      hprod₂_ne,
    sum_roots_inv_X_sub_one_pow, sum_roots_inv_prod _ _ hP₂_ne,
    sum_roots_inv_prod _ _ hQ₁_ne, hquart_sum,
    Finset.sum_congr rfl fun i _ ↦ hP₂_sum i, Finset.sum_congr rfl hQ₁_sum] at heq
  linarith

/-- **Degree Kirchhoff index of the central edge join `centralEdgeJoin G₁ G₂`** (repaired):
`Kf*(G₁ ⊽ G₂) = (2 m₁ + 2 m₂ + 2 m₁ n₂ + n₁ (n₁ - 1)) * K(G₁ ⊽ G₂)` with outer parentheses
around the edge-count prefactor `2 m₁ + 2 m₂ + 2 m₁ n₂ + n₁ (n₁ - 1)` (repairing `2 m₁ m₂`). -/
theorem degreeKirchhoffIndex_centralEdgeJoin {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r₁ r₂ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₂)
    (hV₁ : 2 ≤ Fintype.card V₁) (hr₁ : 0 < r₁) :
    degreeKirchhoffIndex (centralEdgeJoin G₁ G₂) =
      (2 * (G₁.edgeFinset.card : ℝ) + 2 * (G₂.edgeFinset.card : ℝ) +
          2 * ((G₁.edgeFinset.card : ℝ) * Fintype.card V₂) +
          (Fintype.card V₁ : ℝ) * ((Fintype.card V₁ : ℝ) - 1)) *
        ((G₁.edgeFinset.card : ℝ) - Fintype.card V₁ - 1 +
          ((r₂ : ℝ) * (4 * (Fintype.card V₁ : ℝ) * Fintype.card V₂ - (Fintype.card V₂ : ℝ) ^ 2 +
                6 * Fintype.card V₂ * r₁ + 4 * Fintype.card V₁ - 4 * Fintype.card V₂ +
                4 * r₁ - 4) +
              ((Fintype.card V₂ : ℝ) ^ 2 * ((Fintype.card V₁ : ℝ) * r₂ +
                  2 * Fintype.card V₁ * G₁.edgeFinset.card + 2 * r₁ * r₂ +
                  3 * G₁.edgeFinset.card * r₁) +
                (G₁.edgeFinset.card : ℝ) * (10 * Fintype.card V₁ * Fintype.card V₂ -
                  2 * (Fintype.card V₂ : ℝ) ^ 2 + 10 * Fintype.card V₂ * r₁ +
                  12 * Fintype.card V₁ - 10 * Fintype.card V₂ + 8 * r₁ - 12))) /
            ((G₁.edgeFinset.card : ℝ) * (2 * (Fintype.card V₂ : ℝ) ^ 2 * r₁ +
                2 * Fintype.card V₁ * Fintype.card V₂ + 6 * Fintype.card V₂ * r₁ +
                4 * Fintype.card V₁ - 2 * Fintype.card V₂ + 4 * r₁ - 4) +
              2 * Fintype.card V₂ * r₁ * r₂ + (Fintype.card V₂ : ℝ) ^ 2 * r₁ * r₂) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₂) ↦ i.val ≠ 0),
            ((r₂ : ℝ) + G₁.edgeFinset.card) /
              ((G₁.edgeFinset.card : ℝ) + (r₂ : ℝ) * normLapEigenvalues G₂ i)) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V₁) ↦ i.val ≠ 0),
            (-(Fintype.card V₂ : ℝ) * r₁ * normLapEigenvalues G₁ i -
                2 * r₁ * normLapEigenvalues G₁ i + 2 * Fintype.card V₁ * Fintype.card V₂ +
                Fintype.card V₂ * r₁ + 4 * Fintype.card V₁ - Fintype.card V₂ + 2 * r₁ - 2) /
              ((Fintype.card V₁ : ℝ) * Fintype.card V₂ + Fintype.card V₂ * r₁ +
                2 * Fintype.card V₁ - Fintype.card V₂ * r₁ * normLapEigenvalues G₁ i -
                r₁ * normLapEigenvalues G₁ i))) := by
  have h2m₁ := two_mul_card_edgeFinset_of_isRegularOfDegree hG₁
  have hm₁_pos : 0 < G₁.edgeFinset.card := by nlinarith
  have hconn := connected_centralEdgeJoin_of_edgeFinset_pos G₁ G₂ hm₁_pos
  rw [degreeKirchhoffIndex_eq_two_mul_card_edges_mul_kemenyConstant hconn,
    kemenyConstant_centralEdgeJoin hG₁ hG₂ hV₁ hr₁]
  have h2m : 2 * ((centralEdgeJoin G₁ G₂).edgeFinset.card : ℝ) =
      2 * (G₁.edgeFinset.card : ℝ) + 2 * (G₂.edgeFinset.card : ℝ) +
        2 * ((G₁.edgeFinset.card : ℝ) * Fintype.card V₂) +
        (Fintype.card V₁ : ℝ) * ((Fintype.card V₁ : ℝ) - 1) := by
    have hnat : (2 * (centralEdgeJoin G₁ G₂).edgeFinset.card : ℝ) =
        (2 * G₁.edgeFinset.card + 2 * G₂.edgeFinset.card +
          2 * (G₁.edgeFinset.card * Fintype.card V₂) +
          Fintype.card V₁ * (Fintype.card V₁ - 1) : ℕ) := by
      exact_mod_cast two_mul_card_edgeFinset_centralEdgeJoin G₁ G₂
    push_cast at hnat
    rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card V₁), Nat.cast_one] at hnat
    exact hnat
  rw [h2m]

private lemma kemenyConstant_centralEdgeJoin_k4_k3 :
    (centralEdgeJoin (⊤ : SimpleGraph (Fin 4)) (⊤ : SimpleGraph (Fin 3))).kemenyConstant =
      1447 / 117 := by
  rw [kemenyConstant_centralEdgeJoin (isRegularOfDegree_top 4) (isRegularOfDegree_top 3)
      (by rw [Fintype.card_fin]; decide) (by decide),
    sum_filter_const_of_top (k := 3) (by decide) _ _ (fun i hi ↦ by
      rw [normLapEigenvalues_top_of_ne_zero (by decide) hi]),
    sum_filter_const_of_top (k := 4) (by decide) _ _ (fun i hi ↦ by
      rw [normLapEigenvalues_top_of_ne_zero (by decide) hi]),
    card_edgeFinset_top_fin_four, Fintype.card_fin, Fintype.card_fin]
  norm_num

/-- Counterexample to the printed Kemeny constant formula for the central edge join on
`G₁ = K₄` and `G₂ = K₃`: the true value is `1447 / 117`, whereas the printed expression differs
both with `+` inserted at the line break (`17501 / 747`) and with literal multiplication `*` across
the line break. -/
theorem not_kemenyConstant_centralEdgeJoin_printed :
    let G₁ : SimpleGraph (Fin 4) := ⊤
    let G₂ : SimpleGraph (Fin 3) := ⊤
    let n₁ : ℝ := Fintype.card (Fin 4)
    let n₂ : ℝ := Fintype.card (Fin 3)
    let m₁ : ℝ := G₁.edgeFinset.card
    let r₁ : ℝ := 3
    let r₂ : ℝ := 2
    let pDen : ℝ := m₁ * (2 * n₂ ^ 2 * r₁ + 2 * n₁ * n₂ + 6 * n₂ * r₁ + 4 * n₁ + 2 * n₂) +
      2 * n₂ * r₁ + n₂ ^ 2 * r₁ * r₂
    let f₁ : ℝ := r₂ * (4 * n₁ * n₂ - n₂ ^ 2 + 6 * n₂ * r₁ + 4 * n₁ - 4 * n₂ + 4 * r₁ - 4) / pDen
    let f₂ : ℝ := (n₂ ^ 2 * (n₁ * r₂ + 2 * n₁ * m₁ + 2 * r₁ * r₂ + 3 * m₁ * r₁) +
      m₁ * (10 * n₁ * n₂ - 2 * n₂ ^ 2 + 10 * n₂ * r₁ + 12 * n₁ - 10 * n₂ + 8 * r₁ - 12)) / pDen
    let tail : ℝ :=
      (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin 3)) ↦ i.val ≠ 0),
        (r₂ + m₁) / (m₁ + r₂ * normLapEigenvalues G₂ i)) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin 4)) ↦ i.val ≠ 0),
        (-n₂ * r₁ * normLapEigenvalues G₁ i - 2 * r₁ * normLapEigenvalues G₁ i +
            2 * n₁ * n₂ + n₂ * r₁ + 4 * n₁ - n₂ + 2 * r₁ - 2) /
          (n₁ * n₂ + n₂ * r₁ + 2 * n₁ - n₂ * r₁ * normLapEigenvalues G₁ i -
            3 * r₁ * normLapEigenvalues G₁ i))
    (centralEdgeJoin G₁ G₂).kemenyConstant = 1447 / 117 ∧
    (centralEdgeJoin G₁ G₂).kemenyConstant ≠ (m₁ - n₁ - 1 + (f₁ + f₂) + tail) ∧
    (centralEdgeJoin G₁ G₂).kemenyConstant ≠ (m₁ - n₁ - 1 + f₁ * f₂ + tail) := by
  intro G₁ G₂ n₁ n₂ m₁ r₁ r₂ pDen f₁ f₂ tail
  have hval := kemenyConstant_centralEdgeJoin_k4_k3
  refine ⟨hval, ?_, ?_⟩ <;>
    · rw [hval]
      dsimp only [f₁, f₂, pDen, tail, n₁, n₂, m₁, r₁, r₂]
      rw [sum_filter_const_of_top (k := 3) (by decide) _ _ (fun i hi ↦ by
          rw [normLapEigenvalues_top_of_ne_zero (by decide) hi]),
        sum_filter_const_of_top (k := 4) (by decide) _ _ (fun i hi ↦ by
          rw [normLapEigenvalues_top_of_ne_zero (by decide) hi]),
        card_edgeFinset_top_fin_four, Fintype.card_fin, Fintype.card_fin]
      norm_num

/-- Counterexample to the printed degree Kirchhoff index formula for the central edge join on
`G₁ = K₄` and `G₂ = K₄` (`n₂ = 4 ≠ 6 = m₂`): `2 * |E(K₄ ⊽ K₄)| = 84 ≠ 108` (refuting the
`2 m₁ m₂` term in the printed prefactor), and `Kf*(K₄ ⊽ K₄) = 5529 / 5` differs from all
interpretations of the printed right-hand side. -/
theorem not_degreeKirchhoffIndex_centralEdgeJoin_printed :
    let G₁ : SimpleGraph (Fin 4) := ⊤
    let G₂ : SimpleGraph (Fin 4) := ⊤
    let n₁ : ℝ := Fintype.card (Fin 4)
    let n₂ : ℝ := Fintype.card (Fin 4)
    let m₁ : ℝ := G₁.edgeFinset.card
    let m₂ : ℝ := G₂.edgeFinset.card
    let r₁ : ℝ := 3
    let r₂ : ℝ := 3
    let pDen : ℝ := m₁ * (2 * n₂ ^ 2 * r₁ + 2 * n₁ * n₂ + 6 * n₂ * r₁ + 4 * n₁ + 2 * n₂) +
      2 * n₂ * r₁ + n₂ ^ 2 * r₁ * r₂
    let f₁ : ℝ := r₂ * (4 * n₁ * n₂ - n₂ ^ 2 + 6 * n₂ * r₁ + 4 * n₁ - 4 * n₂ + 4 * r₁ - 4) / pDen
    let f₂ : ℝ := (n₂ ^ 2 * (n₁ * r₂ + 2 * n₁ * m₁ + 2 * r₁ * r₂ + 3 * m₁ * r₁) +
      m₁ * (10 * n₁ * n₂ - 2 * n₂ ^ 2 + 10 * n₂ * r₁ + 12 * n₁ - 10 * n₂ + 8 * r₁ - 12)) / pDen
    let tail : ℝ :=
      (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin 4)) ↦ i.val ≠ 0),
        (r₂ + m₁) / (m₁ + r₂ * normLapEigenvalues G₂ i)) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin 4)) ↦ i.val ≠ 0),
        (-n₂ * r₁ * normLapEigenvalues G₁ i - 2 * r₁ * normLapEigenvalues G₁ i +
            2 * n₁ * n₂ + n₂ * r₁ + 4 * n₁ - n₂ + 2 * r₁ - 2) /
          (n₁ * n₂ + n₂ * r₁ + 2 * n₁ - n₂ * r₁ * normLapEigenvalues G₁ i -
            3 * r₁ * normLapEigenvalues G₁ i))
    let kPlus : ℝ := m₁ - n₁ - 1 + (f₁ + f₂) + tail
    let kMul : ℝ := m₁ - n₁ - 1 + f₁ * f₂ + tail
    let pref : ℝ := 2 * m₁ + 2 * m₂ + 2 * m₁ * m₂ + n₁ * (n₁ - 1)
    2 * (centralEdgeJoin G₁ G₂).edgeFinset.card = 84 ∧
    2 * (centralEdgeJoin G₁ G₂).edgeFinset.card ≠
      2 * G₁.edgeFinset.card + 2 * G₂.edgeFinset.card +
        2 * G₁.edgeFinset.card * G₂.edgeFinset.card +
        Fintype.card (Fin 4) * (Fintype.card (Fin 4) - 1) ∧
    degreeKirchhoffIndex (centralEdgeJoin G₁ G₂) = 5529 / 5 ∧
    degreeKirchhoffIndex (centralEdgeJoin G₁ G₂) ≠ pref * kPlus ∧
    degreeKirchhoffIndex (centralEdgeJoin G₁ G₂) ≠
      (2 * m₁ + 2 * m₂ + 2 * m₁ * m₂ + n₁ * (n₁ - 1) * kPlus) ∧
    degreeKirchhoffIndex (centralEdgeJoin G₁ G₂) ≠ pref * kMul ∧
    degreeKirchhoffIndex (centralEdgeJoin G₁ G₂) ≠
      (2 * m₁ + 2 * m₂ + 2 * m₁ * m₂ + n₁ * (n₁ - 1) * kMul) := by
  intro G₁ G₂ n₁ n₂ m₁ m₂ r₁ r₂ pDen f₁ f₂ tail kPlus kMul pref
  have h2m_nat : 2 * (centralEdgeJoin G₁ G₂).edgeFinset.card = 84 := by
    rw [two_mul_card_edgeFinset_centralEdgeJoin, card_edgeFinset_top_fin_four, Fintype.card_fin]
  have hk_true : (centralEdgeJoin G₁ G₂).kemenyConstant = 1843 / 140 := by
    rw [kemenyConstant_centralEdgeJoin (isRegularOfDegree_top 4) (isRegularOfDegree_top 4)
        (by rw [Fintype.card_fin]; decide) (by decide),
      sum_filter_const_of_top (k := 4) (by decide) _ _ (fun i hi ↦ by
        rw [normLapEigenvalues_top_of_ne_zero (by decide) hi]),
      sum_filter_const_of_top (k := 4) (by decide) _ _ (fun i hi ↦ by
        rw [normLapEigenvalues_top_of_ne_zero (by decide) hi]),
      card_edgeFinset_top_fin_four, Fintype.card_fin]
    norm_num
  have hkf : degreeKirchhoffIndex (centralEdgeJoin G₁ G₂) = 5529 / 5 := by
    have hconn := connected_centralEdgeJoin_of_edgeFinset_pos G₁ G₂
      (by rw [card_edgeFinset_top_fin_four]; decide)
    rw [degreeKirchhoffIndex_eq_two_mul_card_edges_mul_kemenyConstant hconn]
    have h2m_real : 2 * ((centralEdgeJoin G₁ G₂).edgeFinset.card : ℝ) = 84 := by
      exact_mod_cast h2m_nat
    rw [h2m_real, hk_true]
    norm_num
  refine ⟨h2m_nat, ?_, hkf, ?_, ?_, ?_, ?_⟩
  · rw [h2m_nat, card_edgeFinset_top_fin_four, Fintype.card_fin]; decide
  all_goals
    rw [hkf]
    dsimp only [kPlus, kMul, pref, f₁, f₂, pDen, tail, n₁, n₂, m₁, m₂, r₁, r₂]
    rw [sum_filter_const_of_top (k := 4) (by decide) _ _ (fun i hi ↦ by
        rw [normLapEigenvalues_top_of_ne_zero (by decide) hi]),
      sum_filter_const_of_top (k := 4) (by decide) _ _ (fun i hi ↦ by
        rw [normLapEigenvalues_top_of_ne_zero (by decide) hi]),
      card_edgeFinset_top_fin_four, Fintype.card_fin]
    norm_num

end CentralEdgeJoinInvariants

/-! ### 5. Joint Intended-Domain Non-Vacuity Witness on $K_4$ and $K_3$ -/

section NonVacuity

private lemma charpoly_centralGraph_k4 :
    (centralGraph (⊤ : SimpleGraph (Fin 4))).normLapMatrix.charpoly =
      (Polynomial.X - 1) ^ 2 * (Polynomial.X * (Polynomial.X - 2)) *
        (Polynomial.X ^ 2 - 2 * Polynomial.X + Polynomial.C (2 / 3 : ℝ)) ^ 3 := by
  rw [charpoly_normLapMatrix_centralGraph_of_two_le (isRegularOfDegree_top 4) (by decide)
      (by rw [Fintype.card_fin]; decide),
    prod_filter_const_of_top (k := 4) (by decide) _ _ (fun i hi ↦ by
      rw [adjEigenvalues_top_of_ne_zero (by decide) hi]),
    card_edgeFinset_top_fin_four, Fintype.card_fin]
  refine eq_of_forall_gt_eval_eq 0 fun x _ ↦ ?_
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_ofNat]
  norm_num; ring

private lemma charpoly_centralVertexJoin_k4_k3 :
    (centralVertexJoin (⊤ : SimpleGraph (Fin 4)) (⊤ : SimpleGraph (Fin 3))).normLapMatrix.charpoly
      = (Polynomial.X - 1) ^ 2 * (Polynomial.X - Polynomial.C (7 / 6 : ℝ)) ^ 2 *
        (Polynomial.X * (Polynomial.X ^ 2 - Polynomial.C (8 / 3 : ℝ) * Polynomial.X +
          Polynomial.C (3 / 2 : ℝ))) *
        (Polynomial.X ^ 2 - 2 * Polynomial.X + Polynomial.C (5 / 6 : ℝ)) ^ 3 := by
  rw [charpoly_normLapMatrix_centralVertexJoin_eq_factors (isRegularOfDegree_top 4)
      (isRegularOfDegree_top 3) (by rw [card_edgeFinset_top_fin_four, Fintype.card_fin]; decide),
    prod_filter_const_of_top (k := 3) (by decide) _ _ (fun i hi ↦ by
      rw [normLapEigenvalues_top_of_ne_zero (by decide) hi]),
    prod_filter_const_of_top (k := 4) (by decide) _ _ (fun i hi ↦ by
      rw [normLapEigenvalues_top_of_ne_zero (by decide) hi]),
    card_edgeFinset_top_fin_four, Fintype.card_fin, Fintype.card_fin]
  refine eq_of_forall_gt_eval_eq 0 fun x _ ↦ ?_
  simp only [eval_centralVertexJoinCubic, eval_centralVertexJoinQuad, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_ofNat]
  norm_num; ring

private lemma charpoly_centralEdgeJoin_k4_k3 :
    (centralEdgeJoin (⊤ : SimpleGraph (Fin 4)) (⊤ : SimpleGraph (Fin 3))).normLapMatrix.charpoly =
      (Polynomial.X - 1) ^ 2 * (Polynomial.X - Polynomial.C (9 / 8 : ℝ)) ^ 2 *
        (Polynomial.X ^ 2 - 2 * Polynomial.X + Polynomial.C (13 / 15 : ℝ)) ^ 3 *
        (Polynomial.X * (Polynomial.X ^ 2 - Polynomial.C (11 / 4 : ℝ) * Polynomial.X +
          Polynomial.C (33 / 20 : ℝ))) := by
  rw [charpoly_normLapMatrix_centralEdgeJoin (isRegularOfDegree_top 4) (isRegularOfDegree_top 3)
      (by rw [Fintype.card_fin]; decide)
      (by rw [card_edgeFinset_top_fin_four, Fintype.card_fin]; decide),
    prod_filter_const_of_top (k := 3) (by decide) _ _ (fun i hi ↦ by
      rw [normLapEigenvalues_top_of_ne_zero (by decide) hi]),
    prod_filter_const_of_top (k := 4) (by decide) _ _ (fun i hi ↦ by
      rw [normLapEigenvalues_top_of_ne_zero (by decide) hi]),
    card_edgeFinset_top_fin_four, Fintype.card_fin, Fintype.card_fin]
  refine eq_of_forall_gt_eval_eq 0 fun x _ ↦ ?_
  simp only [eval_centralEdgeJoinQuad, eval_centralEdgeJoinQuartic, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_ofNat]
  norm_num; ring

/-- **Joint intended-domain non-vacuity witness**: the connected regular graphs
`G₁ = K₄` (`3`-regular, `4` vertices, `6` edges) and `G₂ = K₃` (`2`-regular, `3` vertices, `3`
edges) satisfy all standing connectivity, regularity (`2 ≤ r₁, 2 ≤ r₂`), and size
(`n₁ + 1 ≤ m₁`) hypotheses simultaneously, and realize exact closed-form normalized Laplacian
characteristic polynomials, Kemeny constants (`23 / 2`, `3998 / 315`, `1447 / 117`), and degree
Kirchhoff indices (`276`, `23988 / 35`, `31834 / 39`) for `centralGraph`, `centralVertexJoin`, and
`centralEdgeJoin`. -/
theorem intended_domain_nonvacuity_k4_k3 :
    let G₁ : SimpleGraph (Fin 4) := ⊤
    let G₂ : SimpleGraph (Fin 3) := ⊤
    (G₁.Connected ∧ G₁.IsRegularOfDegree 3 ∧
        G₂.Connected ∧ G₂.IsRegularOfDegree 2 ∧
        Fintype.card (Fin 4) + 1 ≤ G₁.edgeFinset.card) ∧
    ((centralGraph G₁).normLapMatrix.charpoly =
        (Polynomial.X - 1) ^ 2 * (Polynomial.X * (Polynomial.X - 2)) *
          (Polynomial.X ^ 2 - 2 * Polynomial.X + Polynomial.C (2 / 3 : ℝ)) ^ 3 ∧
      (centralGraph G₁).kemenyConstant = 23 / 2 ∧
      degreeKirchhoffIndex (centralGraph G₁) = 276) ∧
    ((centralVertexJoin G₁ G₂).normLapMatrix.charpoly =
        (Polynomial.X - 1) ^ 2 * (Polynomial.X - Polynomial.C (7 / 6 : ℝ)) ^ 2 *
          (Polynomial.X * (Polynomial.X ^ 2 - Polynomial.C (8 / 3 : ℝ) * Polynomial.X +
            Polynomial.C (3 / 2 : ℝ))) *
          (Polynomial.X ^ 2 - 2 * Polynomial.X + Polynomial.C (5 / 6 : ℝ)) ^ 3 ∧
      (centralVertexJoin G₁ G₂).kemenyConstant = 3998 / 315 ∧
      degreeKirchhoffIndex (centralVertexJoin G₁ G₂) = 23988 / 35) ∧
    ((centralEdgeJoin G₁ G₂).normLapMatrix.charpoly =
        (Polynomial.X - 1) ^ 2 * (Polynomial.X - Polynomial.C (9 / 8 : ℝ)) ^ 2 *
          (Polynomial.X ^ 2 - 2 * Polynomial.X + Polynomial.C (13 / 15 : ℝ)) ^ 3 *
          (Polynomial.X * (Polynomial.X ^ 2 - Polynomial.C (11 / 4 : ℝ) * Polynomial.X +
            Polynomial.C (33 / 20 : ℝ))) ∧
      (centralEdgeJoin G₁ G₂).kemenyConstant = 1447 / 117 ∧
      degreeKirchhoffIndex (centralEdgeJoin G₁ G₂) = 31834 / 39) := by
  intro G₁ G₂
  have hK_c : (centralGraph G₁).kemenyConstant = 23 / 2 := by
    rw [kemenyConstant_centralGraph (isRegularOfDegree_top 4) (by rw [Fintype.card_fin]; decide),
      sum_filter_const_of_top (k := 4) (by decide) _ _ (fun i hi ↦ by
        rw [adjEigenvalues_top_of_ne_zero (by decide) hi]),
      card_edgeFinset_top_fin_four, Fintype.card_fin]
    norm_num
  have hKf_c : degreeKirchhoffIndex (centralGraph G₁) = 276 := by
    rw [degreeKirchhoffIndex_eq_two_mul_card_edges_mul_kemenyConstant
        (connected_centralGraph G₁ (by rw [Fintype.card_fin]; decide)), hK_c]
    have h2m : 2 * (centralGraph G₁).edgeFinset.card = 24 := by
      rw [two_mul_card_edgeFinset_centralGraph, card_edgeFinset_top_fin_four, Fintype.card_fin]
    have h2m_real : 2 * ((centralGraph G₁).edgeFinset.card : ℝ) = 24 := by exact_mod_cast h2m
    rw [h2m_real]
    norm_num
  have hKf_vj : degreeKirchhoffIndex (centralVertexJoin G₁ G₂) = 23988 / 35 :=
    not_degreeKirchhoffIndex_centralVertexJoin_printed.1
  have hKf_ej : degreeKirchhoffIndex (centralEdgeJoin G₁ G₂) = 31834 / 39 := by
    have hconn := connected_centralEdgeJoin_of_edgeFinset_pos G₁ G₂
      (by rw [card_edgeFinset_top_fin_four]; decide)
    rw [degreeKirchhoffIndex_eq_two_mul_card_edges_mul_kemenyConstant hconn,
      kemenyConstant_centralEdgeJoin_k4_k3]
    have h2m : 2 * (centralEdgeJoin G₁ G₂).edgeFinset.card = 66 := by
      rw [two_mul_card_edgeFinset_centralEdgeJoin, card_edgeFinset_top_fin_four,
        card_edgeFinset_top_fin_three, Fintype.card_fin, Fintype.card_fin]
    have h2m_real : 2 * ((centralEdgeJoin G₁ G₂).edgeFinset.card : ℝ) = 66 := by
      exact_mod_cast h2m
    rw [h2m_real]
    norm_num
  refine ⟨⟨SimpleGraph.connected_top, isRegularOfDegree_top 4,
      SimpleGraph.connected_top, isRegularOfDegree_top 3,
      by rw [card_edgeFinset_top_fin_four, Fintype.card_fin]; decide⟩,
    ⟨charpoly_centralGraph_k4, hK_c, hKf_c⟩,
    ⟨charpoly_centralVertexJoin_k4_k3, kemenyConstant_centralVertexJoin_k4_k3, hKf_vj⟩,
    ⟨charpoly_centralEdgeJoin_k4_k3, kemenyConstant_centralEdgeJoin_k4_k3, hKf_ej⟩⟩

end NonVacuity

end Papers.arxiv_2105_05368
