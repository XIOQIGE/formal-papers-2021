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

public import Papers.arxiv_2105_05368.GraphOperations
public import Papers.arxiv_2105_05368.MatrixCoronal
public import PaperLib.Combinatorics.SpectralGraph.GeneralizedCospectral

/-!
# Normalized Laplacian Spectra of Central Graphs

This module formalizes Section 3 of Jahfar T K and Chithra A V, *"Normalized Laplacian spectra of
central vertex join and central edge join of graphs"* (`arXiv:2105.05368v1`) in Lean with standard
axioms:
1. **Universal characteristic polynomial of $\mathcal{L}(C(G))$**: for every $r$-regular graph $G$
   on $n \ge 2$ vertices with $m = |E(G)|$ edges (connected or disconnected, including $r = 0, 1$),
   the cleared-power identity for $(X - 1)^n \det(X I - \mathcal{L}(C(G)))$ and $(X - 1)^{m - n}$
   factorization when $n \le m$ (in particular when $r \ge 2$).
2. **Hoffman-polynomial formula on connected regular graphs**: the repaired product formula via
   `hoffmanPolynomial G r`, plus a counterexample on $K_{3,3}$ for the printed minus sign.
3. **Normalized Laplacian root multiset of $C(G)$**: explicit decomposition into $1$ (multiplicity
   $m - n$), $0$, $(n - 1 + r)/(n - 1)$, and the $2(n - 1)$ real eigenvalue-quadratic roots.
4. **Complete bipartite examples $C(K_{p,p})$ and $C(K_{3,3})$**: closed-form characteristic
   polynomials and root multisets, plus a negative-root witness for $(4p - 2)x^2 - (8p - 2)x - 3p$.

## Main declarations

- **Characteristic polynomial**: `mul_charpoly_normLapMatrix_centralGraph`,
  `charpoly_normLapMatrix_centralGraph`, `charpoly_normLapMatrix_centralGraph_of_two_le`,
  `mul_charpoly_normLapMatrix_centralGraph_hoffman`, `charpoly_normLapMatrix_centralGraph_hoffman`,
  `not_charpoly_centralGraph_printed_minus_completeBipartite_three`,
  `not_charpoly_centralGraph_hoffman_printed_sign_completeBipartite_three`.
- **Root multiset and $C(K_{p,p})$ examples**: `roots_centralGraph_baseQuadratic`,
  `card_roots_centralGraph_baseQuadratic`, `card_roots_centralGraph_eigenQuadratic`,
  `roots_charpoly_normLapMatrix_centralGraph`, `roots_charpoly_normLapMatrix_centralGraph_explicit`,
  `roots_centralGraph_completeBipartite_firstQuadratic`,
  `card_roots_centralGraph_completeBipartite_secondQuadratic`,
  `charpoly_normLapMatrix_centralGraph_completeBipartite`,
  `roots_charpoly_normLapMatrix_centralGraph_completeBipartite`,
  `charpoly_normLapMatrix_centralGraph_completeBipartite_three`,
  `roots_charpoly_normLapMatrix_centralGraph_completeBipartite_three`,
  `exists_neg_root_printed_quadratic_centralGraph_completeBipartite`,
  `exists_neg_root_printed_quadratic_centralGraph_completeBipartite_three`.

## Source correspondence

Corresponds to Section 3 of `normalisedcentralfinal.tex`
(`arXiv:2105.05368v1`, lines 165–214): Theorem 3.1 (lines 167–201), Corollary 3.2 (lines 203–210),
and Example 3.1 (lines 211–214).

## Source discrepancies

1. **Section 3, Theorem 3.1 (line 170 vs. line 199)**: Line 170 prints
   $(x - 1) - \frac{P(\lambda_i) - 1 - \lambda_i}{n - 1}$, whereas line 199 (and Corollary 3.2)
   derives $(x - 1) + \frac{P(\lambda_i) - 1 - \lambda_i}{n - 1}$, and $P(A(G)) = J_n$ requires $G$
   connected (`not_charpoly_centralGraph_printed_minus_completeBipartite_three`).
2. **Section 3, Example 3.1 (line 212 vs. line 213)**: Line 212 prints
   $(4p - 2)x^2 - (8p - 2)x - 3p = 0$, whereas expanding the $\lambda_i = 0$ factor gives $+3p$
   (matching $10x^2 - 22x + 9 = 0$ on line 213); the $-3p$ polynomial has a negative root for all
   $p \ge 1$ (`exists_neg_root_printed_quadratic_centralGraph_completeBipartite`).
-/

@[expose] public section

open Finset
open scoped Matrix Polynomial

namespace Papers.arxiv_2105_05368

/-! ### 1. Matrix, Polynomial, and Regular-Graph Helpers -/

section Helpers

private lemma isUnit_smul_one_matrix {α : Type*} [Fintype α] [DecidableEq α] {c : ℝ}
    (hc : c ≠ 0) : IsUnit (c • (1 : Matrix α α ℝ)) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one, mul_one]
  exact (pow_ne_zero _ hc).isUnit

private lemma inv_smul_one_matrix {α : Type*} [Fintype α] [DecidableEq α] {c : ℝ}
    (hc : c ≠ 0) : (c • (1 : Matrix α α ℝ))⁻¹ = c⁻¹ • (1 : Matrix α α ℝ) :=
  Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul])

private lemma compl_adjMatrix_eq_allOnes_sub {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Gᶜ.adjMatrix ℝ = allOnesMatrix V - 1 - G.adjMatrix ℝ := by
  ext u v; by_cases huv : u = v <;> by_cases hadj : G.Adj u v <;>
    simp [SimpleGraph.adjMatrix_apply, SimpleGraph.compl_adj, huv, hadj]

private lemma card_verts_le_card_edgeFinset_of_two_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hG : G.IsRegularOfDegree r) (hr : 2 ≤ r) : Fintype.card V ≤ G.edgeFinset.card := by
  have h2 := two_mul_card_edgeFinset_of_isRegularOfDegree hG
  have hle : Fintype.card V * 2 ≤ Fintype.card V * r := Nat.mul_le_mul_left _ hr; omega

private lemma adjEigenvalues_add_deg_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hG : G.IsRegularOfDegree r)
    (i : Fin (Fintype.card V)) : 0 ≤ G.adjEigenvalues i + (r : ℝ) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hadj0 : G.adjMatrix ℝ = 0 := by
      ext u v; simp only [SimpleGraph.adjMatrix_apply, Matrix.zero_apply, ite_eq_right_iff]
      intro hadj; have hpos := hadj.degree_pos_left; rw [hG.degree_eq u] at hpos; omega
    have heval := G.eval_charpoly_adjMatrix_adjEigenvalues i
    rw [hadj0, Matrix.charpoly_zero, Polynomial.eval_pow, Polynomial.eval_X] at heval
    have h0 : G.adjEigenvalues i = 0 := by by_contra hne; exact pow_ne_zero _ hne heval
    simp [h0]
  · have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    have hle := normLapEigenvalues_le_two G i
    rw [normLapEigenvalues_of_isRegularOfDegree hG hr i] at hle
    have hmul := mul_le_mul_of_nonneg_right (by linarith : -1 ≤ G.adjEigenvalues i / r) hr_pos.le
    rw [div_mul_cancel₀ _ hr_pos.ne'] at hmul; linarith

private lemma roots_X_sub_C_pow (a : ℝ) (k : ℕ) :
    ((Polynomial.X - Polynomial.C a) ^ k).roots = Multiset.replicate k a := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk := pow_ne_zero k (Polynomial.X_sub_C_ne_zero a)
    rw [pow_succ, Polynomial.roots_mul (mul_ne_zero hk (Polynomial.X_sub_C_ne_zero a)), ih,
      Polynomial.roots_X_sub_C, add_comm, Multiset.singleton_add, Multiset.replicate_succ]

private lemma roots_X_sub_one_pow (k : ℕ) :
    ((Polynomial.X - 1 : ℝ[X]) ^ k).roots = Multiset.replicate k (1 : ℝ) := by
  simpa using roots_X_sub_C_pow 1 k

private lemma roots_pow_of_ne_zero {P : ℝ[X]} (hP : P ≠ 0) (k : ℕ) :
    (P ^ k).roots = k • P.roots := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Polynomial.roots_mul (mul_ne_zero (pow_ne_zero k hP) hP), ih, succ_nsmul]

private lemma roots_prod_of_ne_zero {ι : Type*} (s : Finset ι) (f : ι → ℝ[X])
    (hf : ∀ i ∈ s, f i ≠ 0) : (∏ i ∈ s, f i).roots = ∑ i ∈ s, (f i).roots := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 := Finset.prod_ne_zero_iff.mpr fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Polynomial.roots_mul (mul_ne_zero ha0 hs0),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private lemma roots_C_mul_of_ne_zero {c : ℝ} (hc : c ≠ 0) {P : ℝ[X]} (hP : P ≠ 0) :
    (Polynomial.C c * P).roots = P.roots := by
  rw [Polynomial.roots_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hP), Polynomial.roots_C,
    zero_add]

private lemma shifted_quadratic_eq_mul_roots {b d : ℝ} (hd : 0 ≤ (b / 2) ^ 2 + d) :
    (Polynomial.X - 1) * ((Polynomial.X - 1) + Polynomial.C b) - Polynomial.C d =
      (Polynomial.X - Polynomial.C (1 - b / 2 - Real.sqrt ((b / 2) ^ 2 + d))) *
        (Polynomial.X - Polynomial.C (1 - b / 2 + Real.sqrt ((b / 2) ^ 2 + d))) := by
  set s : ℝ := Real.sqrt ((b / 2) ^ 2 + d)
  have hs : s ^ 2 = (b / 2) ^ 2 + d := Real.sq_sqrt hd
  refine eq_of_forall_gt_eval_eq 0 fun x _ ↦ ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_C]
  rw [show (x - (1 - b / 2 - s)) * (x - (1 - b / 2 + s)) = (x - 1 + b / 2) ^ 2 - s ^ 2 by ring, hs]
  ring

private lemma shifted_quadratic_ne_zero {b d : ℝ} (hd : 0 ≤ (b / 2) ^ 2 + d) :
    (Polynomial.X - 1) * ((Polynomial.X - 1) + Polynomial.C b) - Polynomial.C d ≠ 0 := by
  rw [shifted_quadratic_eq_mul_roots hd]
  exact mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)

private lemma card_roots_shifted_quadratic {b d : ℝ} (hd : 0 ≤ (b / 2) ^ 2 + d) :
    ((Polynomial.X - 1) * ((Polynomial.X - 1) + Polynomial.C b) - Polynomial.C d).roots.card =
      2 := by
  rw [shifted_quadratic_eq_mul_roots hd,
    Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; simp

end Helpers

/-! ### 2. Characteristic Polynomial of $\mathcal{L}(C(G))$ on Regular Graphs -/

section CentralCharpoly

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Cleared-power normalized Laplacian characteristic polynomial identity for the central graph
`centralGraph G` of any `r`-regular graph `G` (connected or disconnected, including `r = 0` and
`r = 1`) on `2 ≤ Fintype.card V` vertices. -/
theorem mul_charpoly_normLapMatrix_centralGraph {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hG : G.IsRegularOfDegree r) (hV : 2 ≤ Fintype.card V) :
    (Polynomial.X - 1) ^ Fintype.card V * (centralGraph G).normLapMatrix.charpoly =
      (Polynomial.X - 1) ^ G.edgeFinset.card *
        ((Polynomial.X - 1) * ((Polynomial.X - 1) +
            Polynomial.C (((Fintype.card V : ℝ) - 1 - r) / ((Fintype.card V : ℝ) - 1))) -
          Polynomial.C ((r : ℝ) / ((Fintype.card V : ℝ) - 1))) *
        ∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.val ≠ 0),
          ((Polynomial.X - 1) * ((Polynomial.X - 1) +
              Polynomial.C ((-1 - G.adjEigenvalues i) / ((Fintype.card V : ℝ) - 1))) -
            Polynomial.C ((G.adjEigenvalues i + r) / (2 * ((Fintype.card V : ℝ) - 1)))) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let n : ℝ := Fintype.card V
  have hn_ge : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV
  have hn1_ne : n - 1 ≠ 0 := by dsimp [n]; linarith
  have h2n1_pos : 0 < 2 * (n - 1) := by dsimp [n]; linarith
  refine eq_of_forall_gt_eval_eq 2 fun x hx ↦ ?_
  have hx1_ne : x - 1 ≠ 0 := by linarith
  let s : ℝ := (Real.sqrt (2 * (n - 1)))⁻¹
  have hs_sq : s * s = (2 * (n - 1))⁻¹ := by
    dsimp [s]; rw [← mul_inv, Real.mul_self_sqrt h2n1_pos.le]
  let U : Matrix V V ℝ := (x - 1) • 1 + (n - 1)⁻¹ • Gᶜ.adjMatrix ℝ
  let B : Matrix V G.edgeSet ℝ := s • edgeIncMatrix G
  let C : Matrix G.edgeSet V ℝ := s • (edgeIncMatrix G)ᵀ
  let D : Matrix G.edgeSet G.edgeSet ℝ := (x - 1) • 1
  have hshift : Matrix.scalar (V ⊕ G.edgeSet) x - (centralGraph G).normLapMatrix =
      Matrix.fromBlocks U B C D := by
    rw [normLapMatrix_centralGraph G hV]; ext (u | e) (v | f)
    · by_cases huv : u = v <;> simp [U, n, huv, sub_eq_add_neg, add_comm, add_left_comm]
    · simp [B, s, n]
    · simp [C, s, n]
    · by_cases hef : e = f <;> simp [D, hef]
  have hD_det : D.det = (x - 1) ^ G.edgeFinset.card := by
    dsimp [D]; rw [Matrix.det_smul, Matrix.det_one, mul_one, G.card_edgeSet]
  have hBDC : B * D⁻¹ * C = ((x - 1)⁻¹ * (2 * (n - 1))⁻¹) •
      (edgeIncMatrix G * (edgeIncMatrix G)ᵀ) := by
    dsimp [B, C, D]
    simp only [inv_smul_one_matrix hx1_ne, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one,
      smul_smul]; congr 1; rw [mul_left_comm, hs_sq]
  have hschur : (x - 1) • (U - B * D⁻¹ * C) =
      ((x - 1) ^ 2 - (x - 1) / (n - 1) - (r : ℝ) / (2 * (n - 1))) • (1 : Matrix V V ℝ) +
        (-(x - 1) / (n - 1) - 1 / (2 * (n - 1))) • G.adjMatrix ℝ +
        ((x - 1) / (n - 1)) • allOnesMatrix V := by
    rw [hBDC, edgeIncMatrix_mul_transpose_of_isRegularOfDegree hG]
    dsimp [U]; rw [compl_adjMatrix_eq_allOnes_sub]; ext u v
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
    field_simp [hx1_ne, hn1_ne]; ring
  have heval_lhs : ((Polynomial.X - 1) ^ Fintype.card V *
      (centralGraph G).normLapMatrix.charpoly).eval x =
      (x - 1) ^ G.edgeFinset.card * ((x - 1) • (U - B * D⁻¹ * C)).det := by
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, Matrix.eval_charpoly, hshift,
      det_fromBlocks_of_isUnit_right U B C (isUnit_smul_one_matrix hx1_ne), hD_det, Matrix.det_smul]
    ring
  rw [heval_lhs, hschur, det_smul_one_add_smul_adjMatrix_add_smul_allOnes hG]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_prod]
  rw [mul_assoc]; congr 1; congr 1
  · dsimp [n] at hn1_ne ⊢; field_simp [hn1_ne]; ring
  · refine Finset.prod_congr rfl fun i _ ↦ ?_; dsimp [n] at hn1_ne ⊢; field_simp [hn1_ne]; ring

/-- Normalized Laplacian characteristic polynomial of `centralGraph G` for any `r`-regular graph
`G` (connected or disconnected) with `2 ≤ Fintype.card V` and
`Fintype.card V ≤ G.edgeFinset.card`. -/
theorem charpoly_normLapMatrix_centralGraph {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hG : G.IsRegularOfDegree r) (hV : 2 ≤ Fintype.card V)
    (hmn : Fintype.card V ≤ G.edgeFinset.card) :
    (centralGraph G).normLapMatrix.charpoly =
      (Polynomial.X - 1) ^ (G.edgeFinset.card - Fintype.card V) *
        ((Polynomial.X - 1) * ((Polynomial.X - 1) +
            Polynomial.C (((Fintype.card V : ℝ) - 1 - r) / ((Fintype.card V : ℝ) - 1))) -
          Polynomial.C ((r : ℝ) / ((Fintype.card V : ℝ) - 1))) *
        ∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.val ≠ 0),
          ((Polynomial.X - 1) * ((Polynomial.X - 1) +
              Polynomial.C ((-1 - G.adjEigenvalues i) / ((Fintype.card V : ℝ) - 1))) -
            Polynomial.C ((G.adjEigenvalues i + r) / (2 * ((Fintype.card V : ℝ) - 1)))) := by
  have hmul := mul_charpoly_normLapMatrix_centralGraph hG hV
  have hpow : (Polynomial.X - 1 : ℝ[X]) ^ G.edgeFinset.card = (Polynomial.X - 1) ^ Fintype.card V *
      (Polynomial.X - 1) ^ (G.edgeFinset.card - Fintype.card V) := by
    rw [← pow_add, Nat.add_sub_of_le hmn]
  rw [hpow, mul_assoc, mul_assoc] at hmul
  simpa only [mul_assoc] using mul_left_cancel₀
    (pow_ne_zero _ (by simpa using Polynomial.X_sub_C_ne_zero (1 : ℝ))) hmul

/-- Normalized Laplacian characteristic polynomial of `centralGraph G` for any `r`-regular graph
`G` of degree `2 ≤ r` on `2 ≤ Fintype.card V` vertices. -/
theorem charpoly_normLapMatrix_centralGraph_of_two_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hG : G.IsRegularOfDegree r) (hr : 2 ≤ r) (hV : 2 ≤ Fintype.card V) :
    (centralGraph G).normLapMatrix.charpoly =
      (Polynomial.X - 1) ^ (G.edgeFinset.card - Fintype.card V) *
        ((Polynomial.X - 1) * ((Polynomial.X - 1) +
            Polynomial.C (((Fintype.card V : ℝ) - 1 - r) / ((Fintype.card V : ℝ) - 1))) -
          Polynomial.C ((r : ℝ) / ((Fintype.card V : ℝ) - 1))) *
        ∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.val ≠ 0),
          ((Polynomial.X - 1) * ((Polynomial.X - 1) +
              Polynomial.C ((-1 - G.adjEigenvalues i) / ((Fintype.card V : ℝ) - 1))) -
            Polynomial.C ((G.adjEigenvalues i + r) / (2 * ((Fintype.card V : ℝ) - 1)))) :=
  charpoly_normLapMatrix_centralGraph hG hV (card_verts_le_card_edgeFinset_of_two_le hG hr)

end CentralCharpoly

/-! ### 3. Repaired Hoffman-Polynomial Formula and Sign Counterexample -/

section HoffmanFormula

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Cleared-power Hoffman-polynomial identity for the normalized Laplacian characteristic
polynomial of `centralGraph G` when `G` is a connected `r`-regular graph on `2 ≤ Fintype.card V`
vertices. -/
theorem mul_charpoly_normLapMatrix_centralGraph_hoffman {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hconn : G.Connected) (hG : G.IsRegularOfDegree r) (hV : 2 ≤ Fintype.card V) :
    (Polynomial.X - 1) ^ Fintype.card V * (centralGraph G).normLapMatrix.charpoly =
      (Polynomial.X - 1) ^ G.edgeFinset.card * ∏ i : Fin (Fintype.card V),
        ((Polynomial.X - 1) * ((Polynomial.X - 1) + Polynomial.C
            (((hoffmanPolynomial G r).eval (G.adjEigenvalues i) - 1 - G.adjEigenvalues i) /
              ((Fintype.card V : ℝ) - 1))) -
          Polynomial.C ((G.adjEigenvalues i + r) / (2 * ((Fintype.card V : ℝ) - 1)))) := by
  rw [mul_charpoly_normLapMatrix_centralGraph hG hV, mul_assoc]; congr 1
  let i₀ : Fin (Fintype.card V) := ⟨0, by omega⟩
  have hfilt : Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.val ≠ 0) =
      Finset.univ.erase i₀ := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_erase, ne_eq, i₀, Fin.ext_iff, and_true]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), ← hfilt]; congr 1
  · rw [adjEigenvalues_zero_of_isRegularOfDegree hG (by omega), eval_hoffmanPolynomial_self]
    have hn1_ne : (Fintype.card V : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV
      linarith
    rw [show ((r : ℝ) + r) / (2 * ((Fintype.card V : ℝ) - 1)) =
      (r : ℝ) / ((Fintype.card V : ℝ) - 1) by field_simp [hn1_ne]; ring]
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [eval_hoffmanPolynomial_adjEigenvalues_of_ne_zero hconn hG i (Finset.mem_filter.mp hi).2,
      zero_sub]

/-- Hoffman-polynomial product formula for `(centralGraph G).normLapMatrix.charpoly` on a connected
`r`-regular graph `G` with `2 ≤ Fintype.card V` and `Fintype.card V ≤ G.edgeFinset.card`. -/
theorem charpoly_normLapMatrix_centralGraph_hoffman {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hconn : G.Connected) (hG : G.IsRegularOfDegree r) (hV : 2 ≤ Fintype.card V)
    (hmn : Fintype.card V ≤ G.edgeFinset.card) :
    (centralGraph G).normLapMatrix.charpoly =
      (Polynomial.X - 1) ^ (G.edgeFinset.card - Fintype.card V) * ∏ i : Fin (Fintype.card V),
        ((Polynomial.X - 1) * ((Polynomial.X - 1) + Polynomial.C
            (((hoffmanPolynomial G r).eval (G.adjEigenvalues i) - 1 - G.adjEigenvalues i) /
              ((Fintype.card V : ℝ) - 1))) -
          Polynomial.C ((G.adjEigenvalues i + r) / (2 * ((Fintype.card V : ℝ) - 1)))) := by
  have hmul := mul_charpoly_normLapMatrix_centralGraph_hoffman hconn hG hV
  have hpow : (Polynomial.X - 1 : ℝ[X]) ^ G.edgeFinset.card = (Polynomial.X - 1) ^ Fintype.card V *
      (Polynomial.X - 1) ^ (G.edgeFinset.card - Fintype.card V) := by
    rw [← pow_add, Nat.add_sub_of_le hmn]
  rw [hpow, mul_assoc] at hmul
  exact mul_left_cancel₀ (pow_ne_zero _ (by simpa using Polynomial.X_sub_C_ne_zero (1 : ℝ))) hmul

end HoffmanFormula

/-! ### 4. Complete Normalized Laplacian Root Multiset of $C(G)$ -/

section CentralRootMultiset

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- Explicit roots `{0, (n - 1 + r) / (n - 1)}` of the degree quadratic factor in the normalized
Laplacian characteristic polynomial of `centralGraph G` when `2 ≤ Fintype.card V`. -/
theorem roots_centralGraph_baseQuadratic (r : ℕ) (hV : 2 ≤ Fintype.card V) :
    ((Polynomial.X - 1) * ((Polynomial.X - 1) +
        Polynomial.C (((Fintype.card V : ℝ) - 1 - r) / ((Fintype.card V : ℝ) - 1))) -
      Polynomial.C ((r : ℝ) / ((Fintype.card V : ℝ) - 1))).roots =
      {(0 : ℝ)} + {((Fintype.card V : ℝ) - 1 + r) / ((Fintype.card V : ℝ) - 1)} := by
  have hn : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV
  have hn1_ne : (Fintype.card V : ℝ) - 1 ≠ 0 := by linarith
  have hfac : (Polynomial.X - 1) * ((Polynomial.X - 1) +
        Polynomial.C (((Fintype.card V : ℝ) - 1 - r) / ((Fintype.card V : ℝ) - 1))) -
      Polynomial.C ((r : ℝ) / ((Fintype.card V : ℝ) - 1)) =
      (Polynomial.X - Polynomial.C 0) * (Polynomial.X -
        Polynomial.C (((Fintype.card V : ℝ) - 1 + r) / ((Fintype.card V : ℝ) - 1))) := by
    refine eq_of_forall_gt_eval_eq 0 fun x _ ↦ ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_C]; field_simp [hn1_ne]; ring
  rw [hfac, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
    (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]

omit [DecidableEq V] in
/-- The degree quadratic factor in the normalized Laplacian characteristic polynomial of
`centralGraph G` has exactly `2` real roots (counting multiplicity) whenever
`2 ≤ Fintype.card V`. -/
theorem card_roots_centralGraph_baseQuadratic (r : ℕ) (hV : 2 ≤ Fintype.card V) :
    ((Polynomial.X - 1) * ((Polynomial.X - 1) +
        Polynomial.C (((Fintype.card V : ℝ) - 1 - r) / ((Fintype.card V : ℝ) - 1))) -
      Polynomial.C ((r : ℝ) / ((Fintype.card V : ℝ) - 1))).roots.card = 2 := by
  rw [roots_centralGraph_baseQuadratic r hV]; simp

private lemma disc_centralGraph_eigenQuadratic_nonneg {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hG : G.IsRegularOfDegree r) (hV : 2 ≤ Fintype.card V) (i : Fin (Fintype.card V)) :
    0 ≤ (((-1 - G.adjEigenvalues i) / ((Fintype.card V : ℝ) - 1)) / 2) ^ 2 +
      (G.adjEigenvalues i + r) / (2 * ((Fintype.card V : ℝ) - 1)) := by
  have hn : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV
  exact add_nonneg (sq_nonneg _) (div_nonneg (adjEigenvalues_add_deg_nonneg hG i) (by linarith))

/-- Every adjacency-eigenvalue quadratic factor in the normalized Laplacian characteristic
polynomial of `centralGraph G` splits over `ℝ` into `2` real roots (counting multiplicity). -/
theorem card_roots_centralGraph_eigenQuadratic {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hG : G.IsRegularOfDegree r) (hV : 2 ≤ Fintype.card V) (i : Fin (Fintype.card V)) :
    ((Polynomial.X - 1) * ((Polynomial.X - 1) +
        Polynomial.C ((-1 - G.adjEigenvalues i) / ((Fintype.card V : ℝ) - 1))) -
      Polynomial.C ((G.adjEigenvalues i + r) / (2 * ((Fintype.card V : ℝ) - 1)))).roots.card = 2 :=
  card_roots_shifted_quadratic (disc_centralGraph_eigenQuadratic_nonneg hG hV i)

/-- Complete normalized Laplacian eigenvalue multiset of `centralGraph G` for any `r`-regular graph
`G` with `2 ≤ Fintype.card V` and `Fintype.card V ≤ G.edgeFinset.card`: `1` with multiplicity
`m - n`, the two roots of `(X - 1)((X - 1) + (n - 1 - r)/(n - 1)) - r/(n - 1)`, and the two real
roots of `(X - 1)((X - 1) + (-1 - λ_i)/(n - 1)) - (λ_i + r)/(2(n - 1))` for each `i ≠ 0`. -/
theorem roots_charpoly_normLapMatrix_centralGraph {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hG : G.IsRegularOfDegree r) (hV : 2 ≤ Fintype.card V)
    (hmn : Fintype.card V ≤ G.edgeFinset.card) :
    (centralGraph G).normLapMatrix.charpoly.roots =
      Multiset.replicate (G.edgeFinset.card - Fintype.card V) (1 : ℝ) +
        ((Polynomial.X - 1) * ((Polynomial.X - 1) +
            Polynomial.C (((Fintype.card V : ℝ) - 1 - r) / ((Fintype.card V : ℝ) - 1))) -
          Polynomial.C ((r : ℝ) / ((Fintype.card V : ℝ) - 1))).roots +
        ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.val ≠ 0),
          ((Polynomial.X - 1) * ((Polynomial.X - 1) +
              Polynomial.C ((-1 - G.adjEigenvalues i) / ((Fintype.card V : ℝ) - 1))) -
            Polynomial.C ((G.adjEigenvalues i + r) / (2 * ((Fintype.card V : ℝ) - 1)))).roots := by
  have h1_ne : (Polynomial.X - 1 : ℝ[X]) ^ (G.edgeFinset.card - Fintype.card V) ≠ 0 :=
    pow_ne_zero _ (by simpa using Polynomial.X_sub_C_ne_zero (1 : ℝ))
  have hn : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV
  have h2_ne := shifted_quadratic_ne_zero
    (b := ((Fintype.card V : ℝ) - 1 - r) / ((Fintype.card V : ℝ) - 1))
    (d := (r : ℝ) / ((Fintype.card V : ℝ) - 1))
    (add_nonneg (sq_nonneg _) (div_nonneg (Nat.cast_nonneg r) (by linarith)))
  have h3_each : ∀ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.val ≠ 0),
      (Polynomial.X - 1) * ((Polynomial.X - 1) +
          Polynomial.C ((-1 - G.adjEigenvalues i) / ((Fintype.card V : ℝ) - 1))) -
        Polynomial.C ((G.adjEigenvalues i + r) / (2 * ((Fintype.card V : ℝ) - 1))) ≠ 0 :=
    fun i _ ↦ shifted_quadratic_ne_zero (disc_centralGraph_eigenQuadratic_nonneg hG hV i)
  have h3_ne := Finset.prod_ne_zero_iff.mpr h3_each
  rw [charpoly_normLapMatrix_centralGraph hG hV hmn,
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h1_ne h2_ne) h3_ne),
    Polynomial.roots_mul (mul_ne_zero h1_ne h2_ne),
    roots_X_sub_one_pow, roots_prod_of_ne_zero _ _ h3_each]

/-- Explicit form of `roots_charpoly_normLapMatrix_centralGraph` with `{0, (n - 1 + r) / (n - 1)}`
substituted for the degree quadratic factor. -/
theorem roots_charpoly_normLapMatrix_centralGraph_explicit {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hG : G.IsRegularOfDegree r) (hV : 2 ≤ Fintype.card V)
    (hmn : Fintype.card V ≤ G.edgeFinset.card) :
    (centralGraph G).normLapMatrix.charpoly.roots =
      Multiset.replicate (G.edgeFinset.card - Fintype.card V) (1 : ℝ) +
        ({(0 : ℝ)} + {((Fintype.card V : ℝ) - 1 + r) / ((Fintype.card V : ℝ) - 1)}) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.val ≠ 0),
          ((Polynomial.X - 1) * ((Polynomial.X - 1) +
              Polynomial.C ((-1 - G.adjEigenvalues i) / ((Fintype.card V : ℝ) - 1))) -
            Polynomial.C ((G.adjEigenvalues i + r) / (2 * ((Fintype.card V : ℝ) - 1)))).roots := by
  rw [roots_charpoly_normLapMatrix_centralGraph hG hV hmn, roots_centralGraph_baseQuadratic r hV]

end CentralRootMultiset

/-! ### 5. Complete Bipartite Examples $C(K_{p,p})$ and $C(K_{3,3})$ and Source Discrepancy
Witnesses -/

section CompleteBipartiteExamples

private lemma card_verts_completeBipartite (p : ℕ) :
    Fintype.card (Fin p ⊕ Fin p) = 2 * p := by simp [two_mul]

private lemma isRegularOfDegree_completeBipartite (p : ℕ) :
    (completeBipartiteGraph (Fin p) (Fin p)).IsRegularOfDegree p := by
  rintro (a | b) <;>
    rw [← (completeBipartiteGraph (Fin p) (Fin p)).card_neighborFinset_eq_degree,
      SimpleGraph.neighborFinset_eq_filter]
  · have heq : (Finset.univ.filter fun w : Fin p ⊕ Fin p ↦
        (completeBipartiteGraph (Fin p) (Fin p)).Adj (.inl a) w) =
        (Finset.univ : Finset (Fin p)).map Function.Embedding.inr := by ext (_ | _) <;> simp
    rw [heq, Finset.card_map, Finset.card_fin]
  · have heq : (Finset.univ.filter fun w : Fin p ⊕ Fin p ↦
        (completeBipartiteGraph (Fin p) (Fin p)).Adj (.inr b) w) =
        (Finset.univ : Finset (Fin p)).map Function.Embedding.inl := by ext (_ | _) <;> simp
    rw [heq, Finset.card_map, Finset.card_fin]

private lemma card_edgeFinset_completeBipartite (p : ℕ) :
    (completeBipartiteGraph (Fin p) (Fin p)).edgeFinset.card = p ^ 2 := by
  have h2 := two_mul_card_edgeFinset_of_isRegularOfDegree (isRegularOfDegree_completeBipartite p)
  rw [card_verts_completeBipartite] at h2; nlinarith

private lemma charpoly_adjMatrix_completeBipartite_real {p : ℕ} (hp : 1 ≤ p) :
    ((completeBipartiteGraph (Fin p) (Fin p)).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C 0) ^ (2 * p - 2) *
        ((Polynomial.X - Polynomial.C (p : ℝ)) * (Polynomial.X - Polynomial.C (-(p : ℝ)))) := by
  have hmap : ((completeBipartiteGraph (Fin p) (Fin p)).adjMatrix ℝ).charpoly =
      (((completeBipartiteGraph (Fin p) (Fin p)).adjMatrix ℤ).charpoly).map
        (Int.castRingHom ℝ) := by
    rw [← Matrix.charpoly_map]; congr 1; ext i j
    simp only [Matrix.map_apply, SimpleGraph.adjMatrix_apply]; split_ifs <;> simp
  rw [hmap, SimpleGraph.charpoly_adjMatrix_completeBipartiteGraph_int hp hp,
    show p + p - 2 = 2 * p - 2 by omega]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, Int.coe_castRingHom, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
  refine eq_of_forall_gt_eval_eq 0 fun x _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]; ring

private lemma roots_adjMatrix_completeBipartite_real {p : ℕ} (hp : 1 ≤ p) :
    ((completeBipartiteGraph (Fin p) (Fin p)).adjMatrix ℝ).charpoly.roots =
      {(p : ℝ)} + ({-(p : ℝ)} + Multiset.replicate (2 * p - 2) (0 : ℝ)) := by
  rw [charpoly_adjMatrix_completeBipartite_real hp]
  have h0 := pow_ne_zero (2 * p - 2) (Polynomial.X_sub_C_ne_zero (0 : ℝ))
  have hp1 := Polynomial.X_sub_C_ne_zero (p : ℝ)
  have hp2 := Polynomial.X_sub_C_ne_zero (-(p : ℝ))
  rw [Polynomial.roots_mul (mul_ne_zero h0 (mul_ne_zero hp1 hp2)),
    Polynomial.roots_mul (mul_ne_zero hp1 hp2), roots_X_sub_C_pow, Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C, add_comm (Multiset.replicate _ _), add_assoc]

private lemma multiset_adjEigenvalues_completeBipartite_filter_ne_zero {p : ℕ} (hp : 1 ≤ p) :
    Multiset.map (completeBipartiteGraph (Fin p) (Fin p)).adjEigenvalues
        (Finset.univ.filter (fun i : Fin (Fintype.card (Fin p ⊕ Fin p)) ↦ i.val ≠ 0)).val =
      -(p : ℝ) ::ₘ Multiset.replicate (2 * p - 2) (0 : ℝ) := by
  let G := completeBipartiteGraph (Fin p) (Fin p)
  have hcard : 0 < Fintype.card (Fin p ⊕ Fin p) := by rw [card_verts_completeBipartite]; omega
  let i₀ : Fin (Fintype.card (Fin p ⊕ Fin p)) := ⟨0, hcard⟩
  have hfilt : Finset.univ.filter (fun i : Fin (Fintype.card (Fin p ⊕ Fin p)) ↦ i.val ≠ 0) =
      Finset.univ.erase i₀ := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_erase, ne_eq, i₀, Fin.ext_iff, and_true]
  have huniv : (Finset.univ : Finset (Fin (Fintype.card (Fin p ⊕ Fin p)))).val =
      i₀ ::ₘ (Finset.univ.erase i₀).val :=
    (congrArg Finset.val (Finset.insert_erase (Finset.mem_univ i₀)).symm).trans
      ((congrArg Finset.val (Finset.cons_eq_insert i₀ _
        (Finset.notMem_erase i₀ Finset.univ)).symm).trans (Finset.cons_val _))
  have hall : (p : ℝ) ::ₘ Multiset.map G.adjEigenvalues (Finset.univ.erase i₀).val =
      (p : ℝ) ::ₘ (-(p : ℝ) ::ₘ Multiset.replicate (2 * p - 2) (0 : ℝ)) := by
    calc (p : ℝ) ::ₘ Multiset.map G.adjEigenvalues (Finset.univ.erase i₀).val
        = G.adjEigenvalues i₀ ::ₘ Multiset.map G.adjEigenvalues (Finset.univ.erase i₀).val := by
            rw [adjEigenvalues_zero_of_isRegularOfDegree (isRegularOfDegree_completeBipartite p)
              hcard]
      _ = Multiset.map G.adjEigenvalues Finset.univ.val := by rw [huniv, Multiset.map_cons]
      _ = (G.adjMatrix ℝ).charpoly.roots := G.roots_charpoly_adjMatrix_real.symm
      _ = (p : ℝ) ::ₘ (-(p : ℝ) ::ₘ Multiset.replicate (2 * p - 2) (0 : ℝ)) := by
            dsimp [G]; rw [roots_adjMatrix_completeBipartite_real hp, Multiset.singleton_add,
              Multiset.singleton_add]
  rw [hfilt]; exact (Multiset.cons_inj_right (p : ℝ)).mp hall

private lemma prod_adjEigenvalues_completeBipartite_filter {M : Type*} [CommMonoid M]
    {p : ℕ} (hp : 1 ≤ p) (g : ℝ → M) :
    (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin p ⊕ Fin p)) ↦ i.val ≠ 0),
        g ((completeBipartiteGraph (Fin p) (Fin p)).adjEigenvalues i)) =
      g (-(p : ℝ)) * g 0 ^ (2 * p - 2) := by
  rw [Finset.prod_eq_multiset_prod,
    show (fun i ↦ g ((completeBipartiteGraph (Fin p) (Fin p)).adjEigenvalues i)) =
      g ∘ (completeBipartiteGraph (Fin p) (Fin p)).adjEigenvalues from rfl,
    ← Multiset.map_map, multiset_adjEigenvalues_completeBipartite_filter_ne_zero hp]; simp

private lemma prod_adjEigenvalues_completeBipartite_univ {M : Type*} [CommMonoid M]
    {p : ℕ} (hp : 1 ≤ p) (g : ℝ → M) :
    (∏ i : Fin (Fintype.card (Fin p ⊕ Fin p)),
        g ((completeBipartiteGraph (Fin p) (Fin p)).adjEigenvalues i)) =
      g (p : ℝ) * (g (-(p : ℝ)) * g 0 ^ (2 * p - 2)) := by
  have hcard : 0 < Fintype.card (Fin p ⊕ Fin p) := by rw [card_verts_completeBipartite]; omega
  let i₀ : Fin (Fintype.card (Fin p ⊕ Fin p)) := ⟨0, hcard⟩
  have hfilt : Finset.univ.filter (fun i : Fin (Fintype.card (Fin p ⊕ Fin p)) ↦ i.val ≠ 0) =
      Finset.univ.erase i₀ := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_erase, ne_eq, i₀, Fin.ext_iff, and_true]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), ← hfilt,
    adjEigenvalues_zero_of_isRegularOfDegree (isRegularOfDegree_completeBipartite p) hcard,
    prod_adjEigenvalues_completeBipartite_filter hp]

/-- Counterexample to the minus sign in the printed Hoffman-polynomial expression for the central
graph: on the connected `3`-regular graph `G = completeBipartiteGraph (Fin 3) (Fin 3)` (`K_{3,3}`,
`6` vertices and `9` edges), `(centralGraph G).normLapMatrix.charpoly` does not equal
`(X - 1) ^ (9 - 6) * ∏ i, ((X - 1) * ((X - 1) - C ((P(λ_i) - 1 - λ_i) / 5)) - C ((λ_i + 3) / 10))`.
-/
theorem not_charpoly_centralGraph_printed_minus_completeBipartite_three :
    let G := completeBipartiteGraph (Fin 3) (Fin 3)
    (centralGraph G).normLapMatrix.charpoly ≠ (Polynomial.X - 1) ^ (9 - 6) *
      ∏ i : Fin (Fintype.card (Fin 3 ⊕ Fin 3)), ((Polynomial.X - 1) * ((Polynomial.X - 1) -
          Polynomial.C (((hoffmanPolynomial G 3).eval (G.adjEigenvalues i) - 1 -
            G.adjEigenvalues i) / 5)) - Polynomial.C ((G.adjEigenvalues i + 3) / 10)) := by
  intro G heq
  have hcard_cg : 0 < Fintype.card ((Fin 3 ⊕ Fin 3) ⊕ G.edgeSet) := by
    rw [card_verts_centralGraph, card_verts_completeBipartite]; omega
  have hlhs := eval_charpoly_normLapMatrix_normLapEigenvalues (centralGraph G) ⟨0, hcard_cg⟩
  rw [normLapEigenvalues_zero (centralGraph G) hcard_cg] at hlhs
  have hroots := roots_adjMatrix_completeBipartite_real (p := 3) (by omega)
  have hP3 : (hoffmanPolynomial G 3).eval (3 : ℝ) = 6 := by
    simpa [G, card_verts_completeBipartite] using eval_hoffmanPolynomial_self G 3
  have hPm3 : (hoffmanPolynomial G 3).eval (-(3 : ℝ)) = 0 :=
    eval_hoffmanPolynomial_of_mem_roots_of_ne G (by rw [hroots]; simp) (by norm_num)
  have hP0 : (hoffmanPolynomial G 3).eval (0 : ℝ) = 0 :=
    eval_hoffmanPolynomial_of_mem_roots_of_ne G (by rw [hroots]; simp) (by norm_num)
  have heval_eq := congrArg (Polynomial.eval 0) heq; rw [hlhs] at heval_eq
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_prod] at heval_eq
  let g : ℝ → ℝ := fun μ ↦
    (0 - 1) * ((0 - 1) - ((hoffmanPolynomial G 3).eval μ - 1 - μ) / 5) - (μ + 3) / 10
  change (0 : ℝ) = (0 - 1) ^ (9 - 6) *
    ∏ i : Fin (Fintype.card (Fin 3 ⊕ Fin 3)), g (G.adjEigenvalues i) at heval_eq
  rw [prod_adjEigenvalues_completeBipartite_univ (p := 3) (by omega) g] at heval_eq
  dsimp [g] at heval_eq; rw [hP3, hPm3, hP0] at heval_eq; norm_num at heval_eq

/-- Generic-binder form of `not_charpoly_centralGraph_printed_minus_completeBipartite_three` using
`G.edgeFinset.card - Fintype.card _` and `(Fintype.card _ : ℝ) - 1` directly. -/
theorem not_charpoly_centralGraph_hoffman_printed_sign_completeBipartite_three :
    let G := completeBipartiteGraph (Fin 3) (Fin 3)
    (centralGraph G).normLapMatrix.charpoly ≠
      (Polynomial.X - 1) ^ (G.edgeFinset.card - Fintype.card (Fin 3 ⊕ Fin 3)) *
        ∏ i : Fin (Fintype.card (Fin 3 ⊕ Fin 3)), ((Polynomial.X - 1) * ((Polynomial.X - 1) -
            Polynomial.C (((hoffmanPolynomial G 3).eval (G.adjEigenvalues i) - 1 -
              G.adjEigenvalues i) / ((Fintype.card (Fin 3 ⊕ Fin 3) : ℝ) - 1))) -
          Polynomial.C ((G.adjEigenvalues i + (3 : ℕ)) /
            (2 * ((Fintype.card (Fin 3 ⊕ Fin 3) : ℝ) - 1)))) := by
  intro G
  have hsub : G.edgeFinset.card - Fintype.card (Fin 3 ⊕ Fin 3) = 9 - 6 := by
    dsimp [G]; rw [card_edgeFinset_completeBipartite, card_verts_completeBipartite]; rfl
  have hcr : (Fintype.card (Fin 3 ⊕ Fin 3) : ℝ) = 6 := by
    rw [card_verts_completeBipartite]; norm_num
  rw [hsub, hcr]; norm_num; exact not_charpoly_centralGraph_printed_minus_completeBipartite_three

/-- For `1 ≤ p`, the quadratic `(2p - 1) X^2 + (1 - 3p) X + p` has root multiset
`{1, p / (2p - 1)}`. -/
theorem roots_centralGraph_completeBipartite_firstQuadratic {p : ℕ} (hp : 1 ≤ p) :
    (Polynomial.C (2 * (p : ℝ) - 1) * Polynomial.X ^ 2 +
      Polynomial.C (1 - 3 * (p : ℝ)) * Polynomial.X + Polynomial.C (p : ℝ)).roots =
      {(1 : ℝ)} + {(p : ℝ) / (2 * (p : ℝ) - 1)} := by
  have hp_real : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have h2p1_ne : 2 * (p : ℝ) - 1 ≠ 0 := by linarith
  have hfac : Polynomial.C (2 * (p : ℝ) - 1) * Polynomial.X ^ 2 +
      Polynomial.C (1 - 3 * (p : ℝ)) * Polynomial.X + Polynomial.C (p : ℝ) =
      Polynomial.C (2 * (p : ℝ) - 1) * ((Polynomial.X - Polynomial.C 1) *
        (Polynomial.X - Polynomial.C ((p : ℝ) / (2 * (p : ℝ) - 1)))) := by
    refine eq_of_forall_gt_eval_eq 0 fun x _ ↦ ?_
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X]; field_simp [h2p1_ne]; ring
  have hprod_ne := mul_ne_zero (Polynomial.X_sub_C_ne_zero (1 : ℝ))
    (Polynomial.X_sub_C_ne_zero ((p : ℝ) / (2 * (p : ℝ) - 1)))
  rw [hfac, roots_C_mul_of_ne_zero h2p1_ne hprod_ne, Polynomial.roots_mul hprod_ne,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]

/-- For `1 ≤ p`, the quadratic `(4p - 2) X^2 - (8p - 2) X + 3p` splits into `2` distinct real
roots (`roots.card = 2` and `roots.toFinset.card = 2`). -/
theorem card_roots_centralGraph_completeBipartite_secondQuadratic {p : ℕ} (hp : 1 ≤ p) :
    (Polynomial.C (4 * (p : ℝ) - 2) * Polynomial.X ^ 2 - Polynomial.C (8 * (p : ℝ) - 2) *
      Polynomial.X + Polynomial.C (3 * (p : ℝ))).roots.card = 2 ∧
    (Polynomial.C (4 * (p : ℝ) - 2) * Polynomial.X ^ 2 - Polynomial.C (8 * (p : ℝ) - 2) *
      Polynomial.X + Polynomial.C (3 * (p : ℝ))).roots.toFinset.card = 2 := by
  have hp_real : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have h4p2_ne : 4 * (p : ℝ) - 2 ≠ 0 := by linarith
  set Δ : ℝ := 16 * (p : ℝ) ^ 2 - 8 * (p : ℝ) + 4
  have hΔ_pos : 0 < Δ := by
    rw [show Δ = (4 * (p : ℝ) - 1) ^ 2 + 3 by dsimp [Δ]; ring]; positivity
  set s : ℝ := Real.sqrt Δ
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hΔ_pos
  have hs_sq : s ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
  let r₁ : ℝ := (8 * (p : ℝ) - 2 - s) / (2 * (4 * (p : ℝ) - 2))
  let r₂ : ℝ := (8 * (p : ℝ) - 2 + s) / (2 * (4 * (p : ℝ) - 2))
  have hr_ne : r₁ ≠ r₂ := fun heq ↦ by
    have hnum := (div_left_inj₀ (mul_ne_zero two_ne_zero h4p2_ne)).mp heq; linarith
  have hfac : Polynomial.C (4 * (p : ℝ) - 2) * Polynomial.X ^ 2 - Polynomial.C (8 * (p : ℝ) - 2) *
      Polynomial.X + Polynomial.C (3 * (p : ℝ)) = Polynomial.C (4 * (p : ℝ) - 2) *
        ((Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂)) := by
    refine eq_of_forall_gt_eval_eq 0 fun x _ ↦ ?_
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    dsimp [r₁, r₂]; field_simp [h4p2_ne]; ring_nf; rw [hs_sq]; dsimp [Δ]; ring
  have hprod_ne := mul_ne_zero (Polynomial.X_sub_C_ne_zero r₁) (Polynomial.X_sub_C_ne_zero r₂)
  have hroots : (Polynomial.C (4 * (p : ℝ) - 2) * Polynomial.X ^ 2 -
      Polynomial.C (8 * (p : ℝ) - 2) * Polynomial.X + Polynomial.C (3 * (p : ℝ))).roots =
      {r₁} + {r₂} := by
    rw [hfac, roots_C_mul_of_ne_zero h4p2_ne hprod_ne, Polynomial.roots_mul hprod_ne,
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rw [hroots]; refine ⟨by simp, ?_⟩
  rw [Multiset.singleton_add, Multiset.toFinset_cons, Multiset.toFinset_singleton]
  exact Finset.card_pair hr_ne

/-- Closed-form normalized Laplacian characteristic polynomial of
`centralGraph (completeBipartiteGraph (Fin p) (Fin p))` for `2 ≤ p`. -/
theorem charpoly_normLapMatrix_centralGraph_completeBipartite {p : ℕ} (hp : 2 ≤ p) :
    (centralGraph (completeBipartiteGraph (Fin p) (Fin p))).normLapMatrix.charpoly =
      (Polynomial.X - 1) ^ (p ^ 2 - 2 * p) *
        (Polynomial.X * (Polynomial.X - Polynomial.C ((3 * (p : ℝ) - 1) / (2 * (p : ℝ) - 1)))) *
        (Polynomial.C (2 * (p : ℝ) - 1)⁻¹ * (Polynomial.C (2 * (p : ℝ) - 1) * Polynomial.X ^ 2 +
          Polynomial.C (1 - 3 * (p : ℝ)) * Polynomial.X + Polynomial.C (p : ℝ))) *
        (Polynomial.C (4 * (p : ℝ) - 2)⁻¹ * (Polynomial.C (4 * (p : ℝ) - 2) * Polynomial.X ^ 2 -
          Polynomial.C (8 * (p : ℝ) - 2) * Polynomial.X + Polynomial.C (3 * (p : ℝ)))) ^
            (2 * p - 2) := by
  have hV : 2 ≤ Fintype.card (Fin p ⊕ Fin p) := by rw [card_verts_completeBipartite]; omega
  rw [charpoly_normLapMatrix_centralGraph_of_two_le (isRegularOfDegree_completeBipartite p) hp hV]
  have hsub : (completeBipartiteGraph (Fin p) (Fin p)).edgeFinset.card -
      Fintype.card (Fin p ⊕ Fin p) = p ^ 2 - 2 * p := by
    rw [card_edgeFinset_completeBipartite, card_verts_completeBipartite]
  have hcr : (Fintype.card (Fin p ⊕ Fin p) : ℝ) = 2 * (p : ℝ) := by
    rw [card_verts_completeBipartite, Nat.cast_mul, Nat.cast_ofNat]
  rw [hsub, hcr]
  have hp_real : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h2p1_ne : 2 * (p : ℝ) - 1 ≠ 0 := by linarith
  have h4p2_ne : 4 * (p : ℝ) - 2 ≠ 0 := by linarith
  let f : ℝ → ℝ[X] := fun μ ↦
    (Polynomial.X - 1) * ((Polynomial.X - 1) + Polynomial.C ((-1 - μ) / (2 * (p : ℝ) - 1))) -
      Polynomial.C ((μ + (p : ℝ)) / (2 * (2 * (p : ℝ) - 1)))
  change (Polynomial.X - 1) ^ (p ^ 2 - 2 * p) * _ *
    (∏ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin p ⊕ Fin p)) ↦ i.val ≠ 0),
      f ((completeBipartiteGraph (Fin p) (Fin p)).adjEigenvalues i)) = _
  rw [prod_adjEigenvalues_completeBipartite_filter (by omega) f]
  have hf0 : (Polynomial.X - 1) *
      ((Polynomial.X - 1) + Polynomial.C ((2 * (p : ℝ) - 1 - p) / (2 * (p : ℝ) - 1))) -
      Polynomial.C ((p : ℝ) / (2 * (p : ℝ) - 1)) =
      Polynomial.X * (Polynomial.X - Polynomial.C ((3 * (p : ℝ) - 1) / (2 * (p : ℝ) - 1))) := by
    refine eq_of_forall_gt_eval_eq 0 fun x _ ↦ ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_C]; field_simp [h2p1_ne]; ring
  have hfm : f (-(p : ℝ)) =
      Polynomial.C (2 * (p : ℝ) - 1)⁻¹ * (Polynomial.C (2 * (p : ℝ) - 1) * Polynomial.X ^ 2 +
        Polynomial.C (1 - 3 * (p : ℝ)) * Polynomial.X + Polynomial.C (p : ℝ)) := by
    dsimp [f]; refine eq_of_forall_gt_eval_eq 0 fun x _ ↦ mul_left_cancel₀ h2p1_ne ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C, neg_add_cancel, zero_div, sub_zero]
    rw [mul_inv_cancel_left₀ h2p1_ne]; field_simp [h2p1_ne]; ring
  have hfz : f 0 =
      Polynomial.C (4 * (p : ℝ) - 2)⁻¹ * (Polynomial.C (4 * (p : ℝ) - 2) * Polynomial.X ^ 2 -
        Polynomial.C (8 * (p : ℝ) - 2) * Polynomial.X + Polynomial.C (3 * (p : ℝ))) := by
    dsimp [f]; refine eq_of_forall_gt_eval_eq 0 fun x _ ↦ mul_left_cancel₀ h4p2_ne ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C]
    rw [mul_inv_cancel_left₀ h4p2_ne, ← div_div]; field_simp [h2p1_ne]
    have hinv : (2 * (p : ℝ) - 1) * (-1 + (p : ℝ) * 2)⁻¹ = 1 := by
      rw [show (-1 + (p : ℝ) * 2) = 2 * (p : ℝ) - 1 by ring]; exact mul_inv_cancel₀ h2p1_ne
    linear_combination (-4 * x + 4 - 2 * (p : ℝ)) * hinv
  rw [hf0, hfm, hfz]; ring

/-- Complete normalized Laplacian eigenvalue multiset of
`centralGraph (completeBipartiteGraph (Fin p) (Fin p))` for `2 ≤ p`: `0`, `(3p - 1)/(2p - 1)`,
`1` with multiplicity `p^2 - 2p`, the two roots of `(2p - 1) X^2 + (1 - 3p) X + p`, and the two
roots of `(4p - 2) X^2 - (8p - 2) X + 3p` each with multiplicity `2p - 2`. -/
theorem roots_charpoly_normLapMatrix_centralGraph_completeBipartite {p : ℕ} (hp : 2 ≤ p) :
    (centralGraph (completeBipartiteGraph (Fin p) (Fin p))).normLapMatrix.charpoly.roots =
      {(0 : ℝ)} + {(3 * (p : ℝ) - 1) / (2 * (p : ℝ) - 1)} +
        Multiset.replicate (p ^ 2 - 2 * p) (1 : ℝ) +
        (Polynomial.C (2 * (p : ℝ) - 1) * Polynomial.X ^ 2 +
          Polynomial.C (1 - 3 * (p : ℝ)) * Polynomial.X + Polynomial.C (p : ℝ)).roots +
        (2 * p - 2) • (Polynomial.C (4 * (p : ℝ) - 2) * Polynomial.X ^ 2 -
          Polynomial.C (8 * (p : ℝ) - 2) * Polynomial.X + Polynomial.C (3 * (p : ℝ))).roots := by
  have hp1 : 1 ≤ p := by omega
  have hp_real : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h2p1_inv_ne : (2 * (p : ℝ) - 1)⁻¹ ≠ 0 := inv_ne_zero (by linarith)
  have h4p2_inv_ne : (4 * (p : ℝ) - 2)⁻¹ ≠ 0 := inv_ne_zero (by linarith)
  let Q₁ : ℝ[X] := Polynomial.X *
    (Polynomial.X - Polynomial.C ((3 * (p : ℝ) - 1) / (2 * (p : ℝ) - 1)))
  let Q₂ : ℝ[X] := Polynomial.C (2 * (p : ℝ) - 1) * Polynomial.X ^ 2 +
    Polynomial.C (1 - 3 * (p : ℝ)) * Polynomial.X + Polynomial.C (p : ℝ)
  let Q₃ : ℝ[X] := Polynomial.C (4 * (p : ℝ) - 2) * Polynomial.X ^ 2 -
    Polynomial.C (8 * (p : ℝ) - 2) * Polynomial.X + Polynomial.C (3 * (p : ℝ))
  have hpow1_ne := pow_ne_zero (p ^ 2 - 2 * p) (by simpa using Polynomial.X_sub_C_ne_zero (1 : ℝ))
  have hQ₁_ne : Q₁ ≠ 0 := mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero _)
  have hQ₂_ne : Q₂ ≠ 0 := fun h0 ↦ by
    have hc : Q₂.roots = _ := roots_centralGraph_completeBipartite_firstQuadratic hp1
    rw [h0, Polynomial.roots_zero] at hc; exact absurd (congrArg Multiset.card hc) (by simp)
  have hQ₃_ne : Q₃ ≠ 0 := fun h0 ↦ by
    have hc := (card_roots_centralGraph_completeBipartite_secondQuadratic hp1).1
    dsimp [Q₃] at h0; rw [h0, Polynomial.roots_zero, Multiset.card_zero] at hc; omega
  have hcQ₂_ne := mul_ne_zero (Polynomial.C_ne_zero.mpr h2p1_inv_ne) hQ₂_ne
  have hcQ₃_ne := mul_ne_zero (Polynomial.C_ne_zero.mpr h4p2_inv_ne) hQ₃_ne
  have hcQ₃_pow_ne := pow_ne_zero (2 * p - 2) hcQ₃_ne
  have hQ₁_roots : Q₁.roots = {(0 : ℝ)} + {(3 * (p : ℝ) - 1) / (2 * (p : ℝ) - 1)} := by
    have hQ₁_eq : Q₁ = (Polynomial.X - Polynomial.C (0 : ℝ)) *
        (Polynomial.X - Polynomial.C ((3 * (p : ℝ) - 1) / (2 * (p : ℝ) - 1))) := by dsimp [Q₁]; simp
    rw [hQ₁_eq, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero (0 : ℝ))
      (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rw [charpoly_normLapMatrix_centralGraph_completeBipartite hp]
  change ((Polynomial.X - 1) ^ (p ^ 2 - 2 * p) * Q₁ * (Polynomial.C (2 * (p : ℝ) - 1)⁻¹ * Q₂) *
    (Polynomial.C (4 * (p : ℝ) - 2)⁻¹ * Q₃) ^ (2 * p - 2)).roots = _
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hpow1_ne hQ₁_ne) hcQ₂_ne)
      hcQ₃_pow_ne),
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hpow1_ne hQ₁_ne) hcQ₂_ne),
    Polynomial.roots_mul (mul_ne_zero hpow1_ne hQ₁_ne), roots_X_sub_one_pow, hQ₁_roots,
    roots_C_mul_of_ne_zero h2p1_inv_ne hQ₂_ne, roots_pow_of_ne_zero hcQ₃_ne,
    roots_C_mul_of_ne_zero h4p2_inv_ne hQ₃_ne]; abel

/-- Closed-form normalized Laplacian characteristic polynomial of
`centralGraph (completeBipartiteGraph (Fin 3) (Fin 3))` (`C(K_{3,3})`). -/
theorem charpoly_normLapMatrix_centralGraph_completeBipartite_three :
    (centralGraph (completeBipartiteGraph (Fin 3) (Fin 3))).normLapMatrix.charpoly =
      (Polynomial.X - 1) ^ 3 * (Polynomial.X * (Polynomial.X - Polynomial.C (8 / 5 : ℝ))) *
        (Polynomial.C (1 / 5 : ℝ) * (5 * Polynomial.X ^ 2 - 8 * Polynomial.X + 3)) *
        (Polynomial.C (1 / 10 : ℝ) * (10 * Polynomial.X ^ 2 - 22 * Polynomial.X + 9)) ^ 4 := by
  rw [charpoly_normLapMatrix_centralGraph_completeBipartite (p := 3) (by omega)]
  exact eq_of_forall_gt_eval_eq 0 fun _ _ ↦ by simp; ring

/-- Complete normalized Laplacian eigenvalue multiset of
`centralGraph (completeBipartiteGraph (Fin 3) (Fin 3))` (`C(K_{3,3})`): `0`, `8 / 5`, `1` with
multiplicity `3`, the two roots of `5 X^2 - 8 X + 3`, and the two roots of `10 X^2 - 22 X + 9`
each with multiplicity `4`. -/
theorem roots_charpoly_normLapMatrix_centralGraph_completeBipartite_three :
    (centralGraph (completeBipartiteGraph (Fin 3) (Fin 3))).normLapMatrix.charpoly.roots =
      {(0 : ℝ)} + {(8 / 5 : ℝ)} + Multiset.replicate 3 (1 : ℝ) +
        (5 * Polynomial.X ^ 2 - 8 * Polynomial.X + 3 : ℝ[X]).roots +
        4 • (10 * Polynomial.X ^ 2 - 22 * Polynomial.X + 9 : ℝ[X]).roots := by
  rw [roots_charpoly_normLapMatrix_centralGraph_completeBipartite (p := 3) (by omega)]
  have hc : (3 * ((3 : ℕ) : ℝ) - 1) / (2 * ((3 : ℕ) : ℝ) - 1) = 8 / 5 := by norm_num
  have h1 : Polynomial.C (2 * ((3 : ℕ) : ℝ) - 1) * Polynomial.X ^ 2 +
      Polynomial.C (1 - 3 * ((3 : ℕ) : ℝ)) * Polynomial.X + Polynomial.C ((3 : ℕ) : ℝ) =
      (5 * Polynomial.X ^ 2 - 8 * Polynomial.X + 3 : ℝ[X]) :=
    eq_of_forall_gt_eval_eq 0 fun _ _ ↦ by simp; ring
  have h2 : Polynomial.C (4 * ((3 : ℕ) : ℝ) - 2) * Polynomial.X ^ 2 -
      Polynomial.C (8 * ((3 : ℕ) : ℝ) - 2) * Polynomial.X + Polynomial.C (3 * ((3 : ℕ) : ℝ)) =
      (10 * Polynomial.X ^ 2 - 22 * Polynomial.X + 9 : ℝ[X]) :=
    eq_of_forall_gt_eval_eq 0 fun _ _ ↦ by simp; ring
  rw [show (3 ^ 2 - 2 * 3 : ℕ) = 3 from rfl, show (2 * 3 - 2 : ℕ) = 4 from rfl, hc, h1, h2]

/-- Counterexample to the minus sign in the printed quadratic `(4p - 2) X^2 - (8p - 2) X - 3p` for
`centralGraph (completeBipartiteGraph (Fin p) (Fin p))`: for every `1 ≤ p`, this polynomial has a
strictly negative real root `x < 0` that is not a root of
`(centralGraph (completeBipartiteGraph (Fin p) (Fin p))).normLapMatrix.charpoly`. -/
theorem exists_neg_root_printed_quadratic_centralGraph_completeBipartite {p : ℕ} (hp : 1 ≤ p) :
    ∃ x : ℝ, x < 0 ∧
      x ∈ (Polynomial.C (4 * (p : ℝ) - 2) * Polynomial.X ^ 2 -
        Polynomial.C (8 * (p : ℝ) - 2) * Polynomial.X - Polynomial.C (3 * (p : ℝ))).roots ∧
      x ∉ (centralGraph (completeBipartiteGraph (Fin p) (Fin p))).normLapMatrix.charpoly.roots := by
  have hp_real : (1 : ℝ) ≤ p := by exact_mod_cast hp
  set a : ℝ := 4 * (p : ℝ) - 2; set b : ℝ := 8 * (p : ℝ) - 2; set c : ℝ := 3 * (p : ℝ)
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hb_pos : 0 < b := by dsimp [b]; linarith
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hdisc_pos : 0 < b ^ 2 + 4 * a * c := by positivity
  set s : ℝ := Real.sqrt (b ^ 2 + 4 * a * c)
  have hs_sq : s ^ 2 = b ^ 2 + 4 * a * c := Real.sq_sqrt hdisc_pos.le
  have hb_lt_s : b < s := by
    rw [← Real.sqrt_sq hb_pos.le]; exact Real.sqrt_lt_sqrt (sq_nonneg b) (by nlinarith)
  let x₀ : ℝ := (b - s) / (2 * a)
  have hx₀_neg : x₀ < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
  let P : ℝ[X] := Polynomial.C a * Polynomial.X ^ 2 - Polynomial.C b * Polynomial.X - Polynomial.C c
  have hP_eval : P.eval x₀ = 0 := by
    dsimp [P, x₀]; simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]; field_simp [ha_pos.ne']; ring_nf; rw [hs_sq]; ring
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    have hev : P.eval 0 = -c := by simp [P]
    rw [h0, Polynomial.eval_zero] at hev; linarith
  refine ⟨x₀, hx₀_neg, (Polynomial.mem_roots hP_ne).mpr hP_eval, fun hmem ↦ ?_⟩
  rw [roots_charpoly_normLapMatrix] at hmem; obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp hmem
  linarith [hi, normLapEigenvalues_nonneg
    (centralGraph (completeBipartiteGraph (Fin p) (Fin p))) i]

/-- Specialization of `exists_neg_root_printed_quadratic_centralGraph_completeBipartite` to
`p = 3`: the printed `p = 3` quadratic with minus sign `10 X^2 - 22 X - 9` admits a strictly
negative real root absent from `(centralGraph (completeBipartiteGraph (Fin 3) (Fin 3)))`'s
normalized Laplacian spectrum. -/
theorem exists_neg_root_printed_quadratic_centralGraph_completeBipartite_three :
    ∃ x : ℝ, x < 0 ∧
      x ∈ (10 * Polynomial.X ^ 2 - 22 * Polynomial.X - 9 : ℝ[X]).roots ∧
      x ∉ (centralGraph (completeBipartiteGraph (Fin 3) (Fin 3))).normLapMatrix.charpoly.roots := by
  obtain ⟨x, hx_neg, hx_mem, hx_not⟩ :=
    exists_neg_root_printed_quadratic_centralGraph_completeBipartite (p := 3) (by omega)
  have hpoly : Polynomial.C (4 * ((3 : ℕ) : ℝ) - 2) * Polynomial.X ^ 2 -
      Polynomial.C (8 * ((3 : ℕ) : ℝ) - 2) * Polynomial.X - Polynomial.C (3 * ((3 : ℕ) : ℝ)) =
      (10 * Polynomial.X ^ 2 - 22 * Polynomial.X - 9 : ℝ[X]) :=
    eq_of_forall_gt_eval_eq 0 fun _ _ ↦ by simp; ring
  rw [hpoly] at hx_mem; exact ⟨x, hx_neg, hx_mem, hx_not⟩

end CompleteBipartiteExamples

end Papers.arxiv_2105_05368
