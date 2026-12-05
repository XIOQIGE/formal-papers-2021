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

public import Papers.arxiv_2109_01973.ExtremalFamilies
public import Papers.arxiv_2109_01973.SignlessOperations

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

Following the paper's Perron–Frobenius eigenvector proof:
1. Using `IsInHFamily2.exists_connected_isSpanningSubgraphOf_exact_deleteEdges` (respectively,
   `IsInLFamily2.exists_connected_isSpanningSubgraphOf_exact_deleteEdges`), we reduce to a
   connected core edge deletion $G_0 = H_{n,k,\delta} \setminus E_0$ (respectively,
   $L_{n,k,\delta} \setminus E_0$) maximizing $q(G_0)$ over the nonempty finite set of core
   edge subsets $E_0$ of exact cardinality $M_0 = \lfloor \delta(\delta - k)/4 \rfloor + 1$
   (respectively, $M_1 = \lfloor (k + 1)(\delta - k)/4 \rfloor + 1$).
2. Taking a strictly positive eigenvector $\bm{f}$ of $Q(G_0)$ for $q = q(G_0)$ normalized so
   $\max_v f_v = 1$, we establish:
   - **Claim 1**: $q \ge 2(n - \delta + k - 1) - 1$ via the $\{0, 1\}$ test vector supported on
     $Y \cup Z$.
   - **Claim 2**: $f_x \le \delta / (q - \delta)$ on $X$ for $H_{n,k,\delta}$, and
     $f_x \le (k + 1) / (q - 2\delta + k + 1)$ on $X$ for $L_{n,k,\delta}$.
   - **Claim 3**: partitioning $Y = Y_1 \sqcup Y_2$ (full degree $n - 1$ vs. $< n - 1$) and
     $Z = Z_1 \sqcup Z_2$ (full degree $n - \delta + k - 1$ vs. $< n - \delta + k - 1$), we show
     $Z_1 \neq \emptyset$ and prove $f_{y_2} < f_{z_1}$ (via Hong–Zhang edge rotation
     `Connected.signlessLapSpectralRadius_lt_rotateEdges`), $f_{z_2} < f_{z_1}$,
     $f_{y_2} < f_{y_1}$, and $f_{z_1} < f_{y_1}$ (via `signlessLap_eigenvector_sub_identity`).
   - **Claim 4**: $\max_v f_v = 1$ is attained in $Z_1$ when $Y_1 = \emptyset$ and in $Y_1$ when
     $Y_1 \neq \emptyset$, yielding $1 - f_w \le ((\delta + 4)(\delta - k) + 2) / (2(q - n + 2))$
     for every $w \in Y \cup Z$.
3. Comparing $\bm{f}^T Q(G_0) \bm{f}$ with $\bm{f}^T Q(K_0) \bm{f}$ on the clique-union
   reference graph $K_0 = K_{n - \delta + k} \cup I_{\delta - k}$ (respectively,
   $K_{n - \delta + k} \cup K_{\delta - k}$) yields $q(G) \le q(G_0) < 2(n - \delta + k - 1)$.

## Main declarations (all in `Papers.arxiv_2109_01973`)

- `IsSpanningSubgraphOf.signlessLapSpectralRadius_le`, `exists_pos_max_one_eigenvector`:
  spanning-subgraph spectral radius monotonicity and $\ell^\infty$-normalized positive Perron
  eigenvectors.
- `claim1_lower_bound`, `claim2_hGraph_le_u`, `claim2_lGraph_le_u`,
  `claim3a_lt_of_rotateEdges`, `claim3bcd_lt_of_full_neighbor`, `claim3_of_partition`,
  `claim4_one_sub_le`: Claims 1–4 of the Perron–Frobenius proof of Lemma 4.2.
- `quad_lt_of_edge_diff_bounds`, `add_sq_le_one_add_u_sq`, `one_sub_u_sq_le_add_sq`,
  `pow_four_bounds`, `mul_sub_le_add_two_sq`, `sq_add_two_le_choose_two`, `lower_bound_gt_n`:
  quadratic edge-difference comparison and polynomial threshold estimates.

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

/-! ### 1. Spanning-Subgraph Monotonicity and Normalized Perron Eigenvectors -/

section PerronNormalization

/-- Spanning subgraph containment preserves the upper bound on `signlessLapSpectralRadius`. -/
theorem IsSpanningSubgraphOf.signlessLapSpectralRadius_le {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hGH : IsSpanningSubgraphOf G H) :
    G.signlessLapSpectralRadius ≤ H.signlessLapSpectralRadius := by
  obtain ⟨e, he⟩ := hGH
  let φ : G →g H := ⟨e, fun hadj ↦ he hadj⟩
  exact Hom.signlessLapSpectralRadius_le_of_injective φ e.injective

lemma exists_pos_max_one_eigenvector {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    ∃ f : V → ℝ, (∀ v, 0 < f v) ∧ (∀ v, f v ≤ 1) ∧ (∃ v₀, f v₀ = 1) ∧
      G.signlessLapMatrix ℝ *ᵥ f = G.signlessLapSpectralRadius • f := by
  have : Nonempty V := hG.nonempty
  obtain ⟨u, hu_pos, -, heig⟩ := Connected.exists_pos_unit_eigenvector_signlessLapSpectralRadius hG
  let m : ℝ := Finset.univ.sup' Finset.univ_nonempty u
  obtain ⟨v₀, -, hv₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty u
  have hm_pos : 0 < m := by dsimp [m]; rw [hv₀]; exact hu_pos v₀
  let f : V → ℝ := m⁻¹ • u
  refine ⟨f, fun v ↦ mul_pos (inv_pos.mpr hm_pos) (hu_pos v), fun v ↦ ?_, ⟨v₀, ?_⟩, ?_⟩
  · have hle : u v ≤ m := Finset.le_sup' u (Finset.mem_univ v)
    calc m⁻¹ * u v ≤ m⁻¹ * m := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hm_pos.le)
      _ = 1 := inv_mul_cancel₀ hm_pos.ne'
  · simp only [f, Pi.smul_apply, smul_eq_mul, m, hv₀]
    exact inv_mul_cancel₀ (hu_pos v₀).ne'
  · rw [Matrix.mulVec_smul, heig, smul_comm]

lemma Connected.signlessLapSpectralRadius_lt_of_isSpanningSubgraphOf_pos_mulVec_lt
    {V W : Type*} [Fintype V]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [∀ i, Fintype (H.neighborSet i)]
    (hG : G.Connected) (hsub : IsSpanningSubgraphOf G H)
    {w : W → ℝ} (hw : ∀ i, 0 < w i) {M : ℝ}
    (hlt : ∀ i, ((H.neighborFinset i).card : ℝ) * w i + ∑ j ∈ H.neighborFinset i, w j < M * w i) :
    G.signlessLapSpectralRadius < M := by
  let _ : DecidableEq V := Classical.decEq V
  have : Nonempty V := hG.nonempty
  obtain ⟨e, he⟩ := hsub
  let w' : V → ℝ := fun x ↦ w (e x)
  obtain ⟨v, hv_pos, -, heig⟩ := Connected.exists_pos_unit_eigenvector_signlessLapSpectralRadius hG
  have hvw_pos : 0 < v ⬝ᵥ w' := by
    obtain ⟨x₀⟩ := ‹Nonempty V›
    exact Finset.sum_pos' (fun x _ ↦ mul_nonneg (hv_pos x).le (hw (e x)).le)
      ⟨x₀, Finset.mem_univ x₀, mul_pos (hv_pos x₀) (hw (e x₀))⟩
  have hsym : G.signlessLapSpectralRadius * (v ⬝ᵥ w') = v ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ w') := by
    have hcomm : (G.signlessLapMatrix ℝ *ᵥ v) ⬝ᵥ w' = v ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ w') := by
      rw [(G.isSymm_signlessLapMatrix ℝ).dotProduct_mulVec_comm, dotProduct_comm]
    rw [heig, smul_dotProduct, smul_eq_mul] at hcomm
    exact hcomm
  have hrow_lt : ∀ x : V, (G.signlessLapMatrix ℝ *ᵥ w') x < M * w' x := fun x ↦ by
    have hmap_sub : (G.neighborFinset x).map e.toEmbedding ⊆ H.neighborFinset (e x) := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
      exact (mem_neighborFinset H (e x) (e y)).mpr (he ((mem_neighborFinset G x y).mp hy))
    have hdeg_le : (G.degree x : ℝ) ≤ ((H.neighborFinset (e x)).card : ℝ) := by
      exact_mod_cast (by
        rw [← G.card_neighborFinset_eq_degree, ← Finset.card_map e.toEmbedding]
        exact Finset.card_le_card hmap_sub)
    have hsum_le : ∑ y ∈ G.neighborFinset x, w' y ≤ ∑ z ∈ H.neighborFinset (e x), w z := by
      calc ∑ y ∈ G.neighborFinset x, w (e y)
          = ∑ z ∈ (G.neighborFinset x).map e.toEmbedding, w z :=
            (Finset.sum_map (G.neighborFinset x) e.toEmbedding w).symm
        _ ≤ ∑ z ∈ H.neighborFinset (e x), w z :=
            Finset.sum_le_sum_of_subset_of_nonneg hmap_sub fun z _ _ ↦ (hw z).le
    have hGH : (G.signlessLapMatrix ℝ *ᵥ w') x ≤
        ((H.neighborFinset (e x)).card : ℝ) * w (e x) + ∑ z ∈ H.neighborFinset (e x), w z := by
      rw [SimpleGraph.signlessLapMatrix_mulVec_apply]
      exact add_le_add (mul_le_mul_of_nonneg_right hdeg_le (hw (e x)).le) hsum_le
    exact hGH.trans_lt (hlt (e x))
  have hstrict : v ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ w') < M * (v ⬝ᵥ w') := by
    obtain ⟨x₀⟩ := ‹Nonempty V›
    rw [dotProduct, dotProduct, Finset.mul_sum]
    refine Finset.sum_lt_sum (fun x _ ↦ ?_) ⟨x₀, Finset.mem_univ x₀, ?_⟩
    · calc v x * (G.signlessLapMatrix ℝ *ᵥ w') x
          ≤ v x * (M * w' x) := mul_le_mul_of_nonneg_left (hrow_lt x).le (hv_pos x).le
        _ = M * (v x * w' x) := by ring
    · have := mul_lt_mul_of_pos_left (hrow_lt x₀) (hv_pos x₀)
      linarith only [this]
  rw [← hsym] at hstrict
  exact lt_of_mul_lt_mul_right hstrict hvw_pos.le

end PerronNormalization

/-! ### 2. Shared Perron-Eigenvector Claims and Quadratic Comparison Helpers -/

section SharedPerronClaims

private lemma edgeFinset_deleteEdges_eq_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (E₀ : Finset (Sym2 V))
    [DecidableRel (H.deleteEdges (E₀ : Set (Sym2 V))).Adj] :
    (H.deleteEdges (E₀ : Set (Sym2 V))).edgeFinset = H.edgeFinset \ E₀ := by
  ext e
  induction e using Sym2.ind with
  | _ a b => simp

private lemma two_le_of_add_two_le {k δ : ℕ} (hk : k + 2 ≤ δ) : 2 ≤ δ := by omega

private lemma self_mul_le_add_two_sq (δ : ℕ) : δ * δ ≤ (δ + 2) ^ 2 := by nlinarith

private lemma four_mul_le_add_two_sq (δ : ℕ) : 4 * δ ≤ (δ + 2) ^ 2 := by nlinarith

private lemma two_mul_choose_two_nat (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd

lemma pow_four_bounds {δ : ℕ} (hδ : 2 ≤ δ) :
    (δ + 2) ^ 2 ≤ (δ + 2) ^ 4 ∧ 256 ≤ (δ + 2) ^ 4 ∧ δ ≤ (δ + 2) ^ 4 := by
  have h2 : 16 ≤ (δ + 2) ^ 2 := by nlinarith
  have h4 : (δ + 2) ^ 2 ≤ (δ + 2) ^ 4 := by nlinarith
  exact ⟨h4, by nlinarith, by nlinarith⟩

private lemma real_pow_four_ge_256 {δ : ℝ} (hδ : 2 ≤ δ) : (256 : ℝ) ≤ (δ + 2) ^ 4 := by
  have h1 : (4 : ℝ) ≤ δ + 2 := by linarith
  have h2 : (16 : ℝ) ≤ (δ + 2) ^ 2 := by nlinarith
  nlinarith

private lemma claim4_denom_bound {δ k c : ℝ} (hk0 : 0 ≤ k) (hkδ : k + 2 ≤ δ)
    (hc : c ≤ δ ^ 2) :
    (4 * c + 2) * ((δ + 4) * (δ - k) + 6) ≤ 4 * (δ + 2) ^ 4 := by
  have hδ0 : 0 ≤ δ := by linarith
  have h1 : (δ + 4) * (δ - k) + 6 ≤ δ ^ 2 + 4 * δ + 6 := by nlinarith
  have h2 : 4 * c + 2 ≤ 4 * δ ^ 2 + 2 := by linarith
  have h3 : (4 * δ ^ 2 + 2) * (δ ^ 2 + 4 * δ + 6) ≤ 4 * (δ + 2) ^ 4 := by nlinarith
  exact (mul_le_mul h2 h1 (by nlinarith) (by nlinarith)).trans h3

lemma add_sq_le_one_add_u_sq {x y u : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hxu : x ≤ u) (hy1 : y ≤ 1) : (x + y) ^ 2 ≤ (1 + u) ^ 2 := by
  nlinarith

lemma one_sub_u_sq_le_add_sq {a b u : ℝ} (hu1 : 0 ≤ 1 - u)
    (ha : 1 - u ≤ a) (hb : 1 - u ≤ b) : 4 * (1 - u) ^ 2 ≤ (a + b) ^ 2 := by
  nlinarith

private lemma neighborFinset_eq_of_le_of_degree_eq {V : Type*} [Fintype V]
    {G₀ H : SimpleGraph V} [DecidableRel G₀.Adj] [DecidableRel H.Adj]
    (hle : G₀ ≤ H) {v : V} (hdeg : G₀.degree v = H.degree v) :
    G₀.neighborFinset v = H.neighborFinset v := by
  classical
  refine Finset.eq_of_subset_of_card_le (fun u hu ↦ ?_) ?_
  · rw [mem_neighborFinset] at hu ⊢; exact hle hu
  · rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hdeg]

private lemma neighborFinset_sdiff_card_le {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {E₀ : Finset (Sym2 V)}
    [DecidableRel (H.deleteEdges (E₀ : Set (Sym2 V))).Adj]
    {v₀ w : V} {R : Finset V}
    (hsub : H.neighborFinset v₀ ⊆ insert w (H.neighborFinset w ∪ R)) :
    ((H.deleteEdges (E₀ : Set (Sym2 V))).neighborFinset v₀ \
      (H.deleteEdges (E₀ : Set (Sym2 V))).neighborFinset w).card ≤ 1 + E₀.card + R.card := by
  let G₀ := H.deleteEdges (E₀ : Set (Sym2 V))
  let delW : Finset V := E₀.biUnion fun e ↦
    Sym2.lift ⟨fun a b ↦ if a = w then ({b} : Finset V) else if b = w then {a} else ∅,
      fun a b ↦ by
        by_cases haw : a = w <;> by_cases hbw : b = w <;> simp [haw, hbw]⟩ e
  have hdelW_card : delW.card ≤ E₀.card := by
    calc delW.card ≤ ∑ e ∈ E₀, _ := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ E₀, 1 := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          induction e using Sym2.ind with
          | _ a b =>
            simp only [Sym2.lift_mk]
            split_ifs <;> simp
      _ = E₀.card := by simp
  have hcover : G₀.neighborFinset v₀ \ G₀.neighborFinset w ⊆ insert w (delW ∪ R) := by
    intro s hs
    simp only [Finset.mem_sdiff, mem_neighborFinset, G₀, deleteEdges_adj, Finset.mem_coe] at hs
    have hsH : s ∈ H.neighborFinset v₀ := (mem_neighborFinset H v₀ s).mpr hs.1.1
    have hmem := hsub hsH
    simp only [Finset.mem_insert, Finset.mem_union] at hmem ⊢
    rcases hmem with rfl | hHw | hsR
    · exact Or.inl rfl
    · right; left
      have hws : H.Adj w s := (mem_neighborFinset H w s).mp hHw
      have hws_E₀ : s(w, s) ∈ E₀ := by
        by_contra hnot
        exact hs.2 ⟨hws, hnot⟩
      refine Finset.mem_biUnion.mpr ⟨s(w, s), hws_E₀, ?_⟩
      simp only [Sym2.lift_mk, ↓reduceIte, Finset.mem_singleton]
    · exact Or.inr (Or.inr hsR)
  have h1 : (insert w (delW ∪ R)).card ≤ 1 + (delW ∪ R).card := by
    simpa [Nat.add_comm] using Finset.card_insert_le w (delW ∪ R)
  calc (G₀.neighborFinset v₀ \ G₀.neighborFinset w).card
      ≤ (insert w (delW ∪ R)).card := Finset.card_le_card hcover
    _ ≤ 1 + (delW ∪ R).card := h1
    _ ≤ 1 + (delW.card + R.card) := Nat.add_le_add_left (Finset.card_union_le _ _) 1
    _ ≤ 1 + E₀.card + R.card := by omega

/-- **Claim 1**: spectral lower bound `2 * (n - δ + k - 1) - 1 ≤ q(G₀)` obtained from the
`{0, 1}` indicator test vector on `Y ∪ Z`. -/
lemma claim1_lower_bound {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    {YZ : Finset V} {core : Finset (Sym2 V)} {E₀ : Finset (Sym2 V)}
    [DecidableRel (H.deleteEdges (E₀ : Set (Sym2 V))).Adj]
    {n k δ M : ℕ} (hYZ_card : YZ.card = n - δ + k) (hYZ_ge : 4 ≤ n - δ + k)
    (hcore_sub : core ⊆ H.edgeFinset) (hcore_card : core.card = (n - δ + k).choose 2)
    (hcore_YZ : ∀ e ∈ core, ∀ v ∈ e, v ∈ YZ)
    (hE₀_sub : E₀ ⊆ core) (hE₀_card : E₀.card = M) (hM_le : 4 * M ≤ n - δ + k) :
    2 * ((n : ℝ) - (δ : ℝ) + (k : ℝ) - 1) - 1 ≤
      (H.deleteEdges (E₀ : Set (Sym2 V))).signlessLapSpectralRadius := by
  classical
  let G₀ := H.deleteEdges (E₀ : Set (Sym2 V))
  let h : V → ℝ := fun v ↦ if v ∈ YZ then 1 else 0
  have hhh : h ⬝ᵥ h = ((n - δ + k : ℕ) : ℝ) := by
    have hsum : ∑ v : V, h v * h v = (YZ.card : ℝ) := by
      have hterm : ∀ v : V, h v * h v = if v ∈ YZ then (1 : ℝ) else 0 := fun v ↦ by
        dsimp [h]; split_ifs <;> norm_num
      simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [dotProduct, hsum, hYZ_card]
  have hhh_pos : (4 : ℝ) ≤ h ⬝ᵥ h := by
    rw [hhh]; exact_mod_cast hYZ_ge
  have hh_ne : h ≠ 0 := by
    intro h0
    have hdot0 : h ⬝ᵥ h = 0 := by simp [h0]
    linarith
  have hrem_sub : core \ E₀ ⊆ G₀.edgeFinset := by
    rw [edgeFinset_deleteEdges_eq_sdiff]
    exact Finset.sdiff_subset_sdiff hcore_sub (Finset.Subset.refl _)
  have hquad_ge : 4 * (((core \ E₀).card : ℕ) : ℝ) ≤ h ⬝ᵥ (G₀.signlessLapMatrix ℝ *ᵥ h) := by
    rw [dotProduct_signlessLapMatrix_mulVec_eq_sum_edgeFinset]
    have hsum_le :
        ∑ e ∈ core \ E₀, Sym2.lift ⟨fun a b ↦ (h a + h b) ^ 2, fun _ _ ↦ by ring⟩ e ≤
          ∑ e ∈ G₀.edgeFinset, Sym2.lift ⟨fun a b ↦ (h a + h b) ^ 2, fun _ _ ↦ by ring⟩ e := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hrem_sub fun e _ _ ↦ ?_
      induction e using Sym2.ind with
      | _ a b => simp only [Sym2.lift_mk]; exact sq_nonneg _
    have hcore_val :
        ∑ e ∈ core \ E₀, Sym2.lift ⟨fun a b ↦ (h a + h b) ^ 2, fun _ _ ↦ by ring⟩ e =
          4 * (((core \ E₀).card : ℕ) : ℝ) := by
      have heq : ∀ e ∈ core \ E₀,
          Sym2.lift ⟨fun a b ↦ (h a + h b) ^ 2, fun _ _ ↦ by ring⟩ e = (4 : ℝ) := by
        intro e he
        have he_core : e ∈ core := (Finset.mem_sdiff.mp he).1
        induction e using Sym2.ind with
        | _ a b =>
          have ha : a ∈ YZ := hcore_YZ s(a, b) he_core a (Sym2.mem_mk_left a b)
          have hb : b ∈ YZ := hcore_YZ s(a, b) he_core b (Sym2.mem_mk_right a b)
          simp only [Sym2.lift_mk, h, ha, hb, ↓reduceIte]
          norm_num
      rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul, mul_comm]
    linarith
  have hrem_card : 4 * (core \ E₀).card + 4 * M = 2 * (n - δ + k) * (n - δ + k - 1) := by
    have hsub_card : (core \ E₀).card + M = (n - δ + k).choose 2 := by
      rw [Finset.card_sdiff_of_subset hE₀_sub, hcore_card, hE₀_card]
      exact Nat.sub_add_cancel (hE₀_card ▸ hcore_card ▸ Finset.card_le_card hE₀_sub)
    have hch := two_mul_choose_two_nat (n - δ + k)
    linarith
  have hrem_real :
      2 * (h ⬝ᵥ h) * ((n : ℝ) - (δ : ℝ) + (k : ℝ) - 1) - 4 * (M : ℝ) ≤
        4 * (((core \ E₀).card : ℕ) : ℝ) := by
    let mR : ℝ := ((n - δ + k : ℕ) : ℝ)
    have hmR_ge : (n : ℝ) - (δ : ℝ) + (k : ℝ) ≤ mR := by
      by_cases hδn : δ ≤ n
      · simp [mR, Nat.cast_sub hδn]
      · have h0 : n - δ = 0 := Nat.sub_eq_zero_of_le (by omega)
        have hlt : (n : ℝ) < (δ : ℝ) := Nat.cast_lt.mpr (by omega)
        simp only [mR, h0, zero_add, Nat.cast_add, Nat.cast_zero]
        linarith
    have hm1_cast : ((n - δ + k - 1 : ℕ) : ℝ) = mR - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hcast : 4 * (((core \ E₀).card : ℕ) : ℝ) + 4 * (M : ℝ) = 2 * mR * (mR - 1) := by
      have h0 : ((4 * (core \ E₀).card + 4 * M : ℕ) : ℝ) =
          ((2 * (n - δ + k) * (n - δ + k - 1) : ℕ) : ℝ) := congrArg Nat.cast hrem_card
      simp only [Nat.cast_add, Nat.cast_mul, hm1_cast] at h0
      norm_num at h0
      simpa only [mR, Nat.cast_add] using h0
    have hmR_nn : 0 ≤ mR := Nat.cast_nonneg _
    have hmul_ge : 2 * mR * ((n : ℝ) - (δ : ℝ) + (k : ℝ) - 1) ≤ 2 * mR * (mR - 1) := by
      nlinarith
    rw [hhh]
    linarith
  have hM_real : 4 * (M : ℝ) ≤ h ⬝ᵥ h := by
    rw [hhh]; exact_mod_cast hM_le
  refine G₀.le_signlessLapSpectralRadius_of_dotProduct_mulVec hh_ne ?_
  linarith

/-- Since `2 * E₀.card < Z.card`, at least one vertex `z₁ ∈ Z` is incident to no edge of `E₀`. -/
private lemma exists_not_incident_in_part {V : Type*}
    (Z : Finset V) (E₀ : Finset (Sym2 V)) (hcard : 2 * E₀.card < Z.card) :
    ∃ z₁ ∈ Z, ∀ e ∈ E₀, z₁ ∉ e := by
  classical
  let endpoints : Sym2 V → Finset V :=
    Sym2.lift ⟨fun a b ↦ ({a, b} : Finset V), fun a b ↦ Finset.pair_comm a b⟩
  let covered : Finset V := E₀.biUnion endpoints
  have hcov_card : covered.card ≤ 2 * E₀.card := by
    calc covered.card ≤ ∑ e ∈ E₀, (endpoints e).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ E₀, 2 := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          induction e using Sym2.ind with
          | _ a b => exact Finset.card_le_two
      _ = 2 * E₀.card := by simp [mul_comm]
  have hsdiff : (Z \ covered).Nonempty :=
    Finset.sdiff_nonempty.mpr fun hsub ↦ by
      have := Finset.card_le_card hsub
      omega
  obtain ⟨z₁, hz₁⟩ := hsdiff
  rw [Finset.mem_sdiff] at hz₁
  refine ⟨z₁, hz₁.1, fun e he hmem ↦ hz₁.2 (Finset.mem_biUnion.mpr ⟨e, he, ?_⟩)⟩
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Sym2.mem_iff] at hmem
    rcases hmem with rfl | rfl <;> simp [endpoints]

/-- **Claim 3(a)**: if `y₂` misses an edge to `w ∈ Y ∪ Z` while `z₁` is full-degree in `Y ∪ Z`,
then `f y₂ < f z₁` by Hong–Zhang edge rotation and extremality of `E₀`. -/
lemma claim3a_lt_of_rotateEdges {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V}
    {core : Finset (Sym2 V)} {E₀ : Finset (Sym2 V)} {M : ℕ}
    [DecidableRel (H.deleteEdges (E₀ : Set (Sym2 V))).Adj]
    (hE₀_sub : E₀ ⊆ core) (hE₀_card : E₀.card = M)
    (hmax : ∀ E' ∈ core.powersetCard M,
      ∀ [DecidableRel (H.deleteEdges (E' : Set (Sym2 V))).Adj],
        (H.deleteEdges (E' : Set (Sym2 V))).signlessLapSpectralRadius ≤
          (H.deleteEdges (E₀ : Set (Sym2 V))).signlessLapSpectralRadius)
    (hconn : (H.deleteEdges (E₀ : Set (Sym2 V))).Connected)
    {f : V → ℝ} (hf_pos : ∀ v, 0 < f v)
    (heig : (H.deleteEdges (E₀ : Set (Sym2 V))).signlessLapMatrix ℝ *ᵥ f =
      (H.deleteEdges (E₀ : Set (Sym2 V))).signlessLapSpectralRadius • f)
    {y₂ z₁ w : V} (hy₂z₁ : y₂ ≠ z₁) (hwy₂ : w ≠ y₂) (hwz₁ : w ≠ z₁)
    (hHy₂w : H.Adj y₂ w) (hGz₁w : (H.deleteEdges (E₀ : Set (Sym2 V))).Adj z₁ w)
    (hnGy₂w : ¬ (H.deleteEdges (E₀ : Set (Sym2 V))).Adj y₂ w)
    (hz₁w_core : s(z₁, w) ∈ core) :
    f y₂ < f z₁ := by
  classical
  let G₀ := H.deleteEdges (E₀ : Set (Sym2 V))
  by_contra hle
  push Not at hle
  let Gstar := G₀.rotateEdges y₂ z₁ ({w} : Set V)
  have hS_sub : ({w} : Set V) ⊆ G₀.neighborSet z₁ \ insert y₂ (G₀.neighborSet y₂) := by
    intro u hu
    rw [Set.mem_singleton_iff] at hu
    subst hu
    simp only [Set.mem_sdiff, mem_neighborSet, Set.mem_insert_iff, not_or]
    exact ⟨hGz₁w, hwy₂, hnGy₂w⟩
  have hrot_lt : G₀.signlessLapSpectralRadius < Gstar.signlessLapSpectralRadius :=
    Connected.signlessLapSpectralRadius_lt_rotateEdges hconn
      (fun i ↦ (hf_pos i).le) (Function.ne_iff.mpr ⟨y₂, (hf_pos y₂).ne'⟩)
      heig hle hS_sub ⟨w, Set.mem_singleton w⟩
  have hy₂w_mem : s(y₂, w) ∈ E₀ := by
    by_contra hnot
    exact hnGy₂w (deleteEdges_adj.mpr ⟨hHy₂w, Finset.mem_coe.not.mpr hnot⟩)
  have hz₁w_notMem : s(z₁, w) ∉ E₀ := by
    intro hmem
    exact (deleteEdges_adj.mp hGz₁w).2 (Finset.mem_coe.mpr hmem)
  let E' : Finset (Sym2 V) := insert s(z₁, w) (E₀.erase s(y₂, w))
  have hE'_notMem : s(z₁, w) ∉ E₀.erase s(y₂, w) :=
    fun hm ↦ hz₁w_notMem (Finset.mem_of_mem_erase hm)
  have hE'_mem : E' ∈ core.powersetCard M := by
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he_er
      · exact hz₁w_core
      · exact hE₀_sub (Finset.mem_of_mem_erase he_er)
    · rw [Finset.card_insert_of_notMem hE'_notMem, Finset.card_erase_of_mem hy₂w_mem, hE₀_card]
      have hpos : 1 ≤ M := by
        rw [← hE₀_card]; exact Finset.card_pos.mpr ⟨s(y₂, w), hy₂w_mem⟩
      omega
  have hGstar_adj : ∀ a b : V, Gstar.Adj a b ↔ (H.deleteEdges (E' : Set (Sym2 V))).Adj a b := by
    intro a b
    have hGz₁w' : H.Adj z₁ w ∧ s(z₁, w) ∉ E₀ := by
      simpa [deleteEdges_adj] using hGz₁w
    have hnGy₂w' : H.Adj y₂ w → s(y₂, w) ∈ E₀ :=
      fun hadj ↦ by_contra fun hnot ↦ hnGy₂w (deleteEdges_adj.mpr ⟨hadj, hnot⟩)
    simp only [Gstar, G₀, rotateEdges_adj, deleteEdges_adj, Set.mem_singleton_iff,
      Finset.mem_coe, E', Finset.mem_insert, Finset.mem_erase, not_and, not_or, not_not]
    constructor
    · rintro (⟨⟨hab, hna⟩, hndel⟩ | ⟨rfl, rfl, _, _, _⟩ | ⟨rfl, rfl, _, _, _⟩)
      · refine ⟨hab, fun heq ↦ ?_, fun _ hm ↦ hna hm⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hndel.1 rfl rfl hGz₁w' hwy₂ hnGy₂w'
        · exact hndel.2 rfl rfl hGz₁w' hwy₂ hnGy₂w'
      · refine ⟨hHy₂w, fun heq ↦ ?_, fun hne _ ↦ hne rfl⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hy₂z₁ h1
        · exact hwz₁ h2
      · refine ⟨hHy₂w.symm, fun heq ↦ ?_, fun hne _ ↦ hne Sym2.eq_swap⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hwz₁ h1
        · exact hy₂z₁ h2
    · rintro ⟨hab, hne_z₁w, hnot_er⟩
      by_cases heq_y₂w : s(a, b) = s(y₂, w)
      · rw [Sym2.eq_iff] at heq_y₂w
        rcases heq_y₂w with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl, hGz₁w', hwy₂, hnGy₂w'⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl, hGz₁w', hwy₂, hnGy₂w'⟩)
      · refine Or.inl ⟨⟨hab, fun hm ↦ hnot_er heq_y₂w hm⟩, ?_, ?_⟩
        · rintro rfl rfl _ _ _; exact hne_z₁w rfl
        · rintro rfl rfl _ _ _; exact hne_z₁w Sym2.eq_swap
  let iso : Gstar ≃g H.deleteEdges (E' : Set (Sym2 V)) :=
    { toEquiv := Equiv.refl V
      map_rel_iff' := fun {a b} ↦ (hGstar_adj a b).symm }
  have hle_max := hmax E' hE'_mem
  have hcongr : Gstar.signlessLapSpectralRadius =
      (H.deleteEdges (E' : Set (Sym2 V))).signlessLapSpectralRadius :=
    iso.signlessLapSpectralRadius_eq
  linarith

/-- **Claim 3(b)–(d)**: if `u` is adjacent to `v`, `N(v) \ N(u) ⊆ {u}`, `d(u) - 1 < q`, and
`d(v) + 1 ≤ d(u)`, then `f v < f u`. -/
lemma claim3bcd_lt_of_full_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    {G₀ : SimpleGraph V} [DecidableRel G₀.Adj] {f : V → ℝ} {q : ℝ}
    (hf_pos : ∀ v, 0 < f v) (heig : G₀.signlessLapMatrix ℝ *ᵥ f = q • f)
    {u v : V} (_huv : u ≠ v) (huv_adj : G₀.Adj u v)
    (hNv : G₀.neighborFinset v \ G₀.neighborFinset u ⊆ {u})
    (hq_gt : (G₀.degree u : ℝ) - 1 < q)
    (hdeg : G₀.degree v + 1 ≤ G₀.degree u) :
    f v < f u := by
  have hid := signlessLap_eigenvector_sub_identity heig u v
  have hv_mem : v ∈ G₀.neighborFinset u \ G₀.neighborFinset v :=
    Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G₀ u v).mpr huv_adj,
      G₀.notMem_neighborFinset_self v⟩
  have hsum_u_pos : 0 < ∑ s ∈ G₀.neighborFinset u \ G₀.neighborFinset v, f s :=
    lt_of_lt_of_le (hf_pos v)
      (Finset.single_le_sum (fun s _ ↦ (hf_pos s).le) hv_mem)
  have hsum_v_le : ∑ t ∈ G₀.neighborFinset v \ G₀.neighborFinset u, f t ≤ f u := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hNv fun t _ _ ↦ (hf_pos t).le
    simpa using hle
  have hdeg_real : (1 : ℝ) ≤ (G₀.degree u : ℝ) - (G₀.degree v : ℝ) := by
    have hcast : ((G₀.degree v + 1 : ℕ) : ℝ) ≤ (G₀.degree u : ℝ) := Nat.cast_le.mpr hdeg
    rw [Nat.cast_add, Nat.cast_one] at hcast
    linarith
  have hpos_prod : 0 < (q - (G₀.degree u : ℝ) + 1) * (f u - f v) := by
    have hfv_pos : 0 < f v := hf_pos v
    have hmul_nn : 0 ≤ ((G₀.degree u : ℝ) - (G₀.degree v : ℝ) - 1) * f v :=
      mul_nonneg (by linarith) hfv_pos.le
    linarith
  have hq_pos : 0 < q - (G₀.degree u : ℝ) + 1 := by linarith
  have hdiff_pos : 0 < f u - f v := pos_of_mul_pos_right hpos_prod hq_pos.le
  linarith

/-- **Claim 4**: for every `w ∈ Y ∪ Z`, `1 - f w ≤ ((δ + 4) * (δ - k) + 6) / (2 * (q - n + 2))`. -/
lemma claim4_one_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    {Y Z X : Finset V} {E₀ : Finset (Sym2 V)}
    [DecidableRel (H.deleteEdges (E₀ : Set (Sym2 V))).Adj]
    {n k δ M : ℕ} (hk : k + 2 ≤ δ)
    (hpart : Y ∪ Z ∪ X = Finset.univ)
    (hX_card : X.card = δ - k)
    (hH_deg_Y : ∀ y ∈ Y, H.degree y = n - 1)
    (hH_deg_Z : ∀ z ∈ Z, H.degree z = n - δ + k - 1)
    (hH_YZ_clique : ∀ u ∈ Y ∪ Z, ∀ v ∈ Y ∪ Z, u ≠ v → H.Adj u v)
    (hE₀_card : E₀.card = M) (hM_bound : 4 * M ≤ δ * (δ - k) + 4)
    {f : V → ℝ} {q : ℝ}
    (hf_pos : ∀ v, 0 < f v) (hf_le_one : ∀ v, f v ≤ 1) (hv₀_ex : ∃ v₀, f v₀ = 1)
    (heig : (H.deleteEdges (E₀ : Set (Sym2 V))).signlessLapMatrix ℝ *ᵥ f = q • f)
    (hq_bound : 2 * ((n : ℝ) - (δ : ℝ) + (k : ℝ) - 1) - 1 ≤ q)
    (hn_bound : δ ^ 2 + 2 * δ + 4 ≤ n)
    (hX_lt_one : ∀ x ∈ X, f x < 1)
    (hZ₁_ne :
      (Z.filter fun z ↦ (H.deleteEdges (E₀ : Set (Sym2 V))).degree z = n - δ + k - 1).Nonempty)
    (hc3a : ∀ y₂ ∈ Y.filter (fun y ↦ (H.deleteEdges (E₀ : Set (Sym2 V))).degree y < n - 1),
      ∀ z₁ ∈ Z.filter (fun z ↦ (H.deleteEdges (E₀ : Set (Sym2 V))).degree z = n - δ + k - 1),
        f y₂ < f z₁)
    (hc3b : ∀ z₂ ∈ Z.filter (fun z ↦ (H.deleteEdges (E₀ : Set (Sym2 V))).degree z < n - δ + k - 1),
      ∀ z₁ ∈ Z.filter (fun z ↦ (H.deleteEdges (E₀ : Set (Sym2 V))).degree z = n - δ + k - 1),
        f z₂ < f z₁)
    {w : V} (hw : w ∈ Y ∪ Z) :
    1 - f w ≤ (((δ : ℝ) + 4) * ((δ : ℝ) - (k : ℝ)) + 6) / (2 * (q - (n : ℝ) + 2)) := by
  have hM_le_d2 : M ≤ δ ^ 2 := by
    have h1 : δ * (δ - k) ≤ δ ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left δ (Nat.sub_le δ k)
    have h2 : 4 ≤ 3 * δ ^ 2 := by nlinarith [show 2 ≤ δ by omega]
    omega
  let G₀ := H.deleteEdges (E₀ : Set (Sym2 V))
  let Y₁ := Y.filter fun y ↦ G₀.degree y = n - 1
  let Z₁ := Z.filter fun z ↦ G₀.degree z = n - δ + k - 1
  have hq_n2 : 0 < q - (n : ℝ) + 2 := by
    have hn2 : 2 * δ + 4 ≤ n := by omega
    have hnR : (2 * (δ : ℝ) + 4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hnum_nn : 0 ≤ ((δ : ℝ) + 4) * ((δ : ℝ) - (k : ℝ)) + 6 := by
    have hdk : (0 : ℝ) ≤ (δ : ℝ) - (k : ℝ) := by
      have : (k : ℝ) ≤ (δ : ℝ) := Nat.cast_le.mpr (by omega)
      linarith
    have hδ0 : (0 : ℝ) ≤ (δ : ℝ) := Nat.cast_nonneg δ
    positivity
  obtain ⟨v₀, hv₀⟩ := hv₀_ex
  have hv₀_notX : v₀ ∉ X := fun hx ↦ (hX_lt_one v₀ hx).ne hv₀
  have hv₀_YZ : v₀ ∈ Y ∪ Z := by
    have huniv : v₀ ∈ Y ∪ Z ∪ X := hpart ▸ Finset.mem_univ v₀
    exact (Finset.mem_union.mp huniv).resolve_right hv₀_notX
  obtain ⟨z₀, hz₀⟩ := hZ₁_ne
  have hv₀_Y₁Z₁ : v₀ ∈ Y₁ ∪ Z₁ := by
    rcases Finset.mem_union.mp hv₀_YZ with hy | hz
    · by_cases hd : G₀.degree v₀ = n - 1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy, hd⟩)
      · have hd_le : G₀.degree v₀ ≤ n - 1 :=
          (degree_le_of_le (deleteEdges_le _)).trans_eq (hH_deg_Y v₀ hy)
        have hd_lt : (H.deleteEdges (E₀ : Set (Sym2 V))).degree v₀ < n - 1 := by
          convert (show G₀.degree v₀ < n - 1 by omega)
        have hlt := hc3a v₀ (Finset.mem_filter.mpr ⟨hy, hd_lt⟩) z₀ hz₀
        linarith [hf_le_one z₀]
    · by_cases hd : G₀.degree v₀ = n - δ + k - 1
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz, hd⟩)
      · have hd_le : G₀.degree v₀ ≤ n - δ + k - 1 :=
          (degree_le_of_le (deleteEdges_le _)).trans_eq (hH_deg_Z v₀ hz)
        have hd_lt : (H.deleteEdges (E₀ : Set (Sym2 V))).degree v₀ < n - δ + k - 1 := by
          convert (show G₀.degree v₀ < n - δ + k - 1 by omega)
        have hlt := hc3b v₀ (Finset.mem_filter.mpr ⟨hz, hd_lt⟩) z₀ hz₀
        linarith [hf_le_one z₀]
  by_cases hwv₀ : w = v₀
  · subst hwv₀; rw [hv₀, sub_self]
    exact div_nonneg hnum_nn (by linarith)
  have hv₀_nbr_eq : G₀.neighborFinset v₀ = H.neighborFinset v₀ := by
    rcases Finset.mem_union.mp hv₀_Y₁Z₁ with hy₁ | hz₁
    · obtain ⟨hy, hd⟩ := Finset.mem_filter.mp hy₁
      exact neighborFinset_eq_of_le_of_degree_eq (deleteEdges_le _) (hd.trans (hH_deg_Y v₀ hy).symm)
    · obtain ⟨hz, hd⟩ := Finset.mem_filter.mp hz₁
      exact neighborFinset_eq_of_le_of_degree_eq (deleteEdges_le _) (hd.trans (hH_deg_Z v₀ hz).symm)
  have hv₀_adj_w : G₀.Adj v₀ w := by
    rw [← mem_neighborFinset, hv₀_nbr_eq, mem_neighborFinset]
    exact hH_YZ_clique v₀ hv₀_YZ w hw (Ne.symm hwv₀)
  have hv₀_mem_sdiff : v₀ ∈ G₀.neighborFinset w \ G₀.neighborFinset v₀ :=
    Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G₀ w v₀).mpr hv₀_adj_w.symm,
      G₀.notMem_neighborFinset_self v₀⟩
  have hsum_w_ge : 1 ≤ ∑ t ∈ G₀.neighborFinset w \ G₀.neighborFinset v₀, f t := by
    calc 1 = f v₀ := hv₀.symm
      _ ≤ ∑ t ∈ G₀.neighborFinset w \ G₀.neighborFinset v₀, f t :=
          Finset.single_le_sum (fun t _ ↦ (hf_pos t).le) hv₀_mem_sdiff
  have hsdiff_card : (G₀.neighborFinset v₀ \ G₀.neighborFinset w).card ≤ 1 + M + (δ - k) := by
    have hsub : H.neighborFinset v₀ ⊆ insert w (H.neighborFinset w ∪ X) := by
      intro s hs
      by_cases hsw : s = w
      · subst hsw; exact Finset.mem_insert_self s (H.neighborFinset s ∪ X)
      · refine Finset.mem_insert_of_mem ?_
        have huniv : s ∈ Y ∪ Z ∪ X := hpart ▸ Finset.mem_univ s
        rcases Finset.mem_union.mp huniv with hsYZ | hsX
        · exact Finset.mem_union_left _
            ((mem_neighborFinset H w s).mpr (hH_YZ_clique w hw s hsYZ (Ne.symm hsw)))
        · exact Finset.mem_union_right _ hsX
    simpa [hE₀_card, hX_card] using neighborFinset_sdiff_card_le (E₀ := E₀) hsub
  have hsum_v₀_le :
      ∑ s ∈ G₀.neighborFinset v₀ \ G₀.neighborFinset w, f s ≤
        1 + (M : ℝ) + ((δ - k : ℕ) : ℝ) := by
    calc ∑ s ∈ G₀.neighborFinset v₀ \ G₀.neighborFinset w, f s
        ≤ ∑ _ ∈ G₀.neighborFinset v₀ \ G₀.neighborFinset w, (1 : ℝ) :=
          Finset.sum_le_sum fun s _ ↦ hf_le_one s
      _ = ((G₀.neighborFinset v₀ \ G₀.neighborFinset w).card : ℝ) := by simp
      _ ≤ ((1 + M + (δ - k) : ℕ) : ℝ) := Nat.cast_le.mpr hsdiff_card
      _ = 1 + (M : ℝ) + ((δ - k : ℕ) : ℝ) := by simp [add_assoc]
  have hid := signlessLap_eigenvector_sub_identity heig v₀ w
  rw [hv₀] at hid
  dsimp only [G₀] at *
  have hdeg_v₀_le : (H.deleteEdges (E₀ : Set (Sym2 V))).degree v₀ ≤ n - 1 := by
    rcases Finset.mem_union.mp hv₀_YZ with hy | hz
    · exact (degree_le_of_le (deleteEdges_le _)).trans_eq (hH_deg_Y v₀ hy)
    · exact ((degree_le_of_le (deleteEdges_le _)).trans_eq (hH_deg_Z v₀ hz)).trans (by omega)
  have hdeg_w_ge : n - δ + k - 1 - M ≤ (H.deleteEdges (E₀ : Set (Sym2 V))).degree w := by
    have hsub : H.degree w - M ≤ (H.deleteEdges (E₀ : Set (Sym2 V))).degree w := by
      have h0 := sub_card_le_degree_deleteEdges H E₀ w
      rw [hE₀_card] at h0
      convert h0
    have hHw : n - δ + k - 1 ≤ H.degree w := by
      rcases Finset.mem_union.mp hw with hy | hz
      · rw [hH_deg_Y w hy]; omega
      · rw [hH_deg_Z w hz]
    omega
  have hdeg_diff :
      ((H.deleteEdges (E₀ : Set (Sym2 V))).degree v₀ : ℝ) -
        ((H.deleteEdges (E₀ : Set (Sym2 V))).degree w : ℝ) ≤
        ((δ - k : ℕ) : ℝ) + (M : ℝ) := by
    have hnat :
        (H.deleteEdges (E₀ : Set (Sym2 V))).degree v₀ ≤
          (H.deleteEdges (E₀ : Set (Sym2 V))).degree w + (δ - k) + M := by omega
    have hcast :
        ((H.deleteEdges (E₀ : Set (Sym2 V))).degree v₀ : ℝ) ≤
          (((H.deleteEdges (E₀ : Set (Sym2 V))).degree w + (δ - k) + M : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    rw [Nat.cast_add, Nat.cast_add] at hcast
    linarith
  have hM_real : 2 * (M : ℝ) ≤ ((δ : ℝ) * ((δ : ℝ) - (k : ℝ)) + 4) / 2 := by
    have h1 : (4 * (M : ℝ)) ≤ ((δ * (δ - k) + 4 : ℕ) : ℝ) := by exact_mod_cast hM_bound
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega)] at h1
    norm_num at h1
    linarith
  have hdk_real : ((δ - k : ℕ) : ℝ) = (δ : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
  have hfw_nn : 0 ≤ f w := (hf_pos w).le
  have hfw_le : f w ≤ 1 := hf_le_one w
  have hmul_deg :
      (((H.deleteEdges (E₀ : Set (Sym2 V))).degree v₀ : ℝ) -
        ((H.deleteEdges (E₀ : Set (Sym2 V))).degree w : ℝ)) * f w ≤
        ((δ - k : ℕ) : ℝ) + (M : ℝ) := by
    by_cases hsign :
        0 ≤ ((H.deleteEdges (E₀ : Set (Sym2 V))).degree v₀ : ℝ) -
          ((H.deleteEdges (E₀ : Set (Sym2 V))).degree w : ℝ)
    · calc (((H.deleteEdges (E₀ : Set (Sym2 V))).degree v₀ : ℝ) -
              ((H.deleteEdges (E₀ : Set (Sym2 V))).degree w : ℝ)) * f w
          ≤ (((H.deleteEdges (E₀ : Set (Sym2 V))).degree v₀ : ℝ) -
              ((H.deleteEdges (E₀ : Set (Sym2 V))).degree w : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left hfw_le hsign
        _ ≤ ((δ - k : ℕ) : ℝ) + (M : ℝ) := by linarith
    · push Not at hsign
      have hneg :
          (((H.deleteEdges (E₀ : Set (Sym2 V))).degree v₀ : ℝ) -
            ((H.deleteEdges (E₀ : Set (Sym2 V))).degree w : ℝ)) * f w ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hsign.le hfw_nn
      have hrhs_nn : 0 ≤ ((δ - k : ℕ) : ℝ) + (M : ℝ) := by positivity
      linarith
  have hstep :
      (q - ((H.deleteEdges (E₀ : Set (Sym2 V))).degree v₀ : ℝ) + 1) * (1 - f w) ≤
        1 + 2 * (M : ℝ) + 2 * ((δ - k : ℕ) : ℝ) := by
    calc (q - ((H.deleteEdges (E₀ : Set (Sym2 V))).degree v₀ : ℝ) + 1) * (1 - f w)
        = (q - ((H.deleteEdges (E₀ : Set (Sym2 V))).degree v₀ : ℝ)) * (1 - f w) + (1 - f w) := by
          ring
      _ = (((H.deleteEdges (E₀ : Set (Sym2 V))).degree v₀ : ℝ) -
            ((H.deleteEdges (E₀ : Set (Sym2 V))).degree w : ℝ)) * f w +
          ∑ s ∈ (H.deleteEdges (E₀ : Set (Sym2 V))).neighborFinset v₀ \
            (H.deleteEdges (E₀ : Set (Sym2 V))).neighborFinset w, f s -
          ∑ t ∈ (H.deleteEdges (E₀ : Set (Sym2 V))).neighborFinset w \
            (H.deleteEdges (E₀ : Set (Sym2 V))).neighborFinset v₀, f t + (1 - f w) := by
          rw [hid]
      _ ≤ (((δ - k : ℕ) : ℝ) + (M : ℝ)) + (1 + (M : ℝ) + ((δ - k : ℕ) : ℝ)) - 1 + (1 - 0) := by
          gcongr
      _ = 1 + 2 * (M : ℝ) + 2 * ((δ - k : ℕ) : ℝ) := by ring
  have hrhs_bound :
      (q - ((H.deleteEdges (E₀ : Set (Sym2 V))).degree v₀ : ℝ) + 1) * (1 - f w) ≤
        (((δ : ℝ) + 4) * ((δ : ℝ) - (k : ℝ)) + 6) / 2 := by
    calc (q - ((H.deleteEdges (E₀ : Set (Sym2 V))).degree v₀ : ℝ) + 1) * (1 - f w)
        ≤ 1 + 2 * (M : ℝ) + 2 * ((δ - k : ℕ) : ℝ) := hstep
      _ ≤ 1 + ((δ : ℝ) * ((δ : ℝ) - (k : ℝ)) + 4) / 2 + 2 * ((δ : ℝ) - (k : ℝ)) := by
          rw [hdk_real]; linarith
      _ = (((δ : ℝ) + 4) * ((δ : ℝ) - (k : ℝ)) + 6) / 2 := by ring
  have hden_le :
      q - (n : ℝ) + 2 ≤ q - ((H.deleteEdges (E₀ : Set (Sym2 V))).degree v₀ : ℝ) + 1 := by
    have hcast :
        ((H.deleteEdges (E₀ : Set (Sym2 V))).degree v₀ : ℝ) ≤ ((n - 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hdeg_v₀_le
    rw [Nat.cast_sub (by omega), Nat.cast_one] at hcast
    linarith
  have h1fw_nn : 0 ≤ 1 - f w := by linarith
  have hprod_le :
      (q - (n : ℝ) + 2) * (1 - f w) ≤
        (((δ : ℝ) + 4) * ((δ : ℝ) - (k : ℝ)) + 6) / 2 := by
    calc (q - (n : ℝ) + 2) * (1 - f w)
        ≤ (q - ((H.deleteEdges (E₀ : Set (Sym2 V))).degree v₀ : ℝ) + 1) * (1 - f w) :=
          mul_le_mul_of_nonneg_right hden_le h1fw_nn
      _ ≤ (((δ : ℝ) + 4) * ((δ : ℝ) - (k : ℝ)) + 6) / 2 := hrhs_bound
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- Quadratic edge-difference comparison concluding `q(G₀) < 2 * (n - δ + k - 1)`. -/
lemma quad_lt_of_edge_diff_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {G₀ K₀ : SimpleGraph V} [DecidableRel G₀.Adj] [DecidableRel K₀.Adj]
    {f : V → ℝ} {q u : ℝ} {n k δ c M : ℕ}
    (hf_pos : ∀ v, 0 < f v)
    (heig : G₀.signlessLapMatrix ℝ *ᵥ f = q • f)
    (hK₀_ray : f ⬝ᵥ (K₀.signlessLapMatrix ℝ *ᵥ f) ≤
      2 * ((n : ℝ) - (δ : ℝ) + (k : ℝ) - 1) * (f ⬝ᵥ f))
    (hpos_card : (G₀.edgeFinset \ K₀.edgeFinset).card = c)
    (hpos_edge : ∀ e ∈ G₀.edgeFinset \ K₀.edgeFinset,
      Sym2.lift ⟨fun a b ↦ (f a + f b) ^ 2, fun _ _ ↦ by ring⟩ e ≤ (1 + u) ^ 2)
    (hneg_card : (K₀.edgeFinset \ G₀.edgeFinset).card = M)
    (hneg_edge : ∀ e ∈ K₀.edgeFinset \ G₀.edgeFinset,
      4 * (1 - u) ^ 2 ≤ Sym2.lift ⟨fun a b ↦ (f a + f b) ^ 2, fun _ _ ↦ by ring⟩ e)
    (hc_pos : 1 ≤ c) (hM_ge : c + 1 ≤ 4 * M)
    (hu_le : u ≤ 1 / (4 * (c : ℝ) + 2)) :
    q < 2 * ((n : ℝ) - (δ : ℝ) + (k : ℝ) - 1) := by
  have hcR : (1 : ℝ) ≤ (c : ℝ) := Nat.one_le_cast.mpr hc_pos
  have hMR : (c : ℝ) + 1 ≤ 4 * (M : ℝ) := by exact_mod_cast hM_ge
  have hden_pos : 0 < 4 * (c : ℝ) + 2 := by linarith
  have hu_mul : (4 * (c : ℝ) + 2) * u ≤ 1 := by
    calc (4 * (c : ℝ) + 2) * u ≤ (4 * (c : ℝ) + 2) * (1 / (4 * (c : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left hu_le hden_pos.le
      _ = 1 := mul_one_div_cancel hden_pos.ne'
  have halg : (c : ℝ) * (1 + u) ^ 2 < 4 * (M : ℝ) * (1 - u) ^ 2 := by
    have hdiff_id :
        ((c : ℝ) + 1) * (1 - u) ^ 2 - (c : ℝ) * (1 + u) ^ 2 =
          1 - (4 * (c : ℝ) + 2) * u + u ^ 2 := by ring
    have hquad_strict : 0 < 1 - (4 * (c : ℝ) + 2) * u + u ^ 2 := by
      by_cases hu0 : u ≤ 0
      · nlinarith [sq_nonneg u]
      · push Not at hu0
        nlinarith
    have h1mu_nn : 0 ≤ (1 - u) ^ 2 := sq_nonneg _
    have hmono : ((c : ℝ) + 1) * (1 - u) ^ 2 ≤ 4 * (M : ℝ) * (1 - u) ^ 2 :=
      mul_le_mul_of_nonneg_right hMR h1mu_nn
    linarith
  have hpos_sum :
      ∑ e ∈ G₀.edgeFinset \ K₀.edgeFinset,
        Sym2.lift ⟨fun a b ↦ (f a + f b) ^ 2, fun _ _ ↦ by ring⟩ e ≤
      (c : ℝ) * (1 + u) ^ 2 := by
    calc ∑ e ∈ G₀.edgeFinset \ K₀.edgeFinset,
          Sym2.lift ⟨fun a b ↦ (f a + f b) ^ 2, fun _ _ ↦ by ring⟩ e
        ≤ ∑ _ ∈ G₀.edgeFinset \ K₀.edgeFinset, (1 + u) ^ 2 := Finset.sum_le_sum hpos_edge
      _ = ((G₀.edgeFinset \ K₀.edgeFinset).card : ℝ) * (1 + u) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (c : ℝ) * (1 + u) ^ 2 := by rw [hpos_card]
  have hneg_sum :
      4 * (M : ℝ) * (1 - u) ^ 2 ≤
        ∑ e ∈ K₀.edgeFinset \ G₀.edgeFinset,
          Sym2.lift ⟨fun a b ↦ (f a + f b) ^ 2, fun _ _ ↦ by ring⟩ e := by
    calc 4 * (M : ℝ) * (1 - u) ^ 2
        = ((K₀.edgeFinset \ G₀.edgeFinset).card : ℝ) * (4 * (1 - u) ^ 2) := by
          rw [hneg_card]; ring
      _ = ∑ _ ∈ K₀.edgeFinset \ G₀.edgeFinset, (4 * (1 - u) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ e ∈ K₀.edgeFinset \ G₀.edgeFinset,
            Sym2.lift ⟨fun a b ↦ (f a + f b) ^ 2, fun _ _ ↦ by ring⟩ e :=
          Finset.sum_le_sum hneg_edge
  have hsub_neg : f ⬝ᵥ ((G₀.signlessLapMatrix ℝ - K₀.signlessLapMatrix ℝ) *ᵥ f) < 0 := by
    rw [dotProduct_signlessLapMatrix_sub_mulVec_self_eq_sum_sdiff_edgeFinset]
    linarith
  rw [Matrix.sub_mulVec, dotProduct_sub, heig, dotProduct_smul, smul_eq_mul] at hsub_neg
  have hff_pos : 0 < f ⬝ᵥ f := by
    have hv : Nonempty V := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      simp at hsub_neg
    obtain ⟨v₀⟩ := hv
    rw [dotProduct]
    exact lt_of_lt_of_le (mul_pos (hf_pos v₀) (hf_pos v₀))
      (Finset.single_le_sum (fun v _ ↦ mul_nonneg (hf_pos v).le (hf_pos v).le)
        (Finset.mem_univ v₀))
  have hlt_mul : q * (f ⬝ᵥ f) < 2 * ((n : ℝ) - (δ : ℝ) + (k : ℝ) - 1) * (f ⬝ᵥ f) := by
    linarith
  exact lt_of_mul_lt_mul_right hlt_mul hff_pos.le

/-- Two-parameter quadratic edge-difference comparison with separate bounds `uX` on `X` and
`uYZ` on `Y ∪ Z`. -/
lemma quad_lt_of_two_edge_diff_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {G₀ K₀ : SimpleGraph V} [DecidableRel G₀.Adj] [DecidableRel K₀.Adj]
    {f : V → ℝ} {q uX uYZ : ℝ} {n k δ c M : ℕ}
    (hf_pos : ∀ v, 0 < f v)
    (heig : G₀.signlessLapMatrix ℝ *ᵥ f = q • f)
    (hK₀_ray : f ⬝ᵥ (K₀.signlessLapMatrix ℝ *ᵥ f) ≤
      2 * ((n : ℝ) - (δ : ℝ) + (k : ℝ) - 1) * (f ⬝ᵥ f))
    (hpos_card : (G₀.edgeFinset \ K₀.edgeFinset).card = c)
    (hpos_edge : ∀ e ∈ G₀.edgeFinset \ K₀.edgeFinset,
      Sym2.lift ⟨fun a b ↦ (f a + f b) ^ 2, fun _ _ ↦ by ring⟩ e ≤ (1 + uX) ^ 2)
    (hneg_card : (K₀.edgeFinset \ G₀.edgeFinset).card = M)
    (hneg_edge : ∀ e ∈ K₀.edgeFinset \ G₀.edgeFinset,
      4 * (1 - uYZ) ^ 2 ≤ Sym2.lift ⟨fun a b ↦ (f a + f b) ^ 2, fun _ _ ↦ by ring⟩ e)
    (halg : (c : ℝ) * (1 + uX) ^ 2 < 4 * (M : ℝ) * (1 - uYZ) ^ 2) :
    q < 2 * ((n : ℝ) - (δ : ℝ) + (k : ℝ) - 1) := by
  have hpos_sum :
      ∑ e ∈ G₀.edgeFinset \ K₀.edgeFinset,
        Sym2.lift ⟨fun a b ↦ (f a + f b) ^ 2, fun _ _ ↦ by ring⟩ e ≤
      (c : ℝ) * (1 + uX) ^ 2 := by
    calc ∑ e ∈ G₀.edgeFinset \ K₀.edgeFinset,
          Sym2.lift ⟨fun a b ↦ (f a + f b) ^ 2, fun _ _ ↦ by ring⟩ e
        ≤ ∑ _ ∈ G₀.edgeFinset \ K₀.edgeFinset, (1 + uX) ^ 2 := Finset.sum_le_sum hpos_edge
      _ = ((G₀.edgeFinset \ K₀.edgeFinset).card : ℝ) * (1 + uX) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (c : ℝ) * (1 + uX) ^ 2 := by rw [hpos_card]
  have hneg_sum :
      4 * (M : ℝ) * (1 - uYZ) ^ 2 ≤
        ∑ e ∈ K₀.edgeFinset \ G₀.edgeFinset,
          Sym2.lift ⟨fun a b ↦ (f a + f b) ^ 2, fun _ _ ↦ by ring⟩ e := by
    calc 4 * (M : ℝ) * (1 - uYZ) ^ 2
        = ((K₀.edgeFinset \ G₀.edgeFinset).card : ℝ) * (4 * (1 - uYZ) ^ 2) := by
          rw [hneg_card]; ring
      _ = ∑ _ ∈ K₀.edgeFinset \ G₀.edgeFinset, (4 * (1 - uYZ) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ e ∈ K₀.edgeFinset \ G₀.edgeFinset,
            Sym2.lift ⟨fun a b ↦ (f a + f b) ^ 2, fun _ _ ↦ by ring⟩ e :=
          Finset.sum_le_sum hneg_edge
  have hsub_neg : f ⬝ᵥ ((G₀.signlessLapMatrix ℝ - K₀.signlessLapMatrix ℝ) *ᵥ f) < 0 := by
    rw [dotProduct_signlessLapMatrix_sub_mulVec_self_eq_sum_sdiff_edgeFinset]
    linarith
  rw [Matrix.sub_mulVec, dotProduct_sub, heig, dotProduct_smul, smul_eq_mul] at hsub_neg
  have hff_pos : 0 < f ⬝ᵥ f := by
    have hv : Nonempty V := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      simp at hsub_neg
    obtain ⟨v₀⟩ := hv
    rw [dotProduct]
    exact lt_of_lt_of_le (mul_pos (hf_pos v₀) (hf_pos v₀))
      (Finset.single_le_sum (fun v _ ↦ mul_nonneg (hf_pos v).le (hf_pos v).le)
        (Finset.mem_univ v₀))
  have hlt_mul : q * (f ⬝ᵥ f) < 2 * ((n : ℝ) - (δ : ℝ) + (k : ℝ) - 1) * (f ⬝ᵥ f) := by
    linarith
  exact lt_of_mul_lt_mul_right hlt_mul hff_pos.le

lemma mul_sub_le_add_two_sq {k δ : ℕ} (_hk : k + 2 ≤ δ) :
    δ * (δ - k) ≤ (δ + 2) ^ 2 := by
  have h1 : δ * (δ - k) ≤ δ * δ := Nat.mul_le_mul_left δ (Nat.sub_le δ k)
  have h2 : δ * δ ≤ (δ + 2) ^ 2 := by nlinarith
  exact h1.trans h2

lemma sq_add_two_le_choose_two {m δ : ℕ} (hm : (δ + 2) ^ 2 + 4 ≤ m) :
    (δ + 2) ^ 2 ≤ m.choose 2 := by
  have h2 := two_mul_choose_two_nat m
  have hm1 : (δ + 2) ^ 2 + 3 ≤ m - 1 := by omega
  nlinarith

lemma lower_bound_gt_n {n k δ : ℕ} (hk : k + 2 ≤ δ) (hn : 2 * (δ + 2) ^ 4 + 20 ≤ n) :
    ((δ : ℝ) + 2) ^ 4 + (n : ℝ) + 18 ≤ 2 * ((n : ℝ) - (δ : ℝ) + (k : ℝ) - 1) - 1 := by
  have hnR : (2 * ((δ : ℝ) + 2) ^ 4 + 20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hδ2 : (2 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast (show 2 ≤ δ by omega)
  have hpow := real_pow_four_ge_256 hδ2
  have h4δ_powR : 4 * (δ : ℝ) ≤ ((δ : ℝ) + 2) ^ 4 := by
    nlinarith [sq_nonneg (δ : ℝ), sq_nonneg ((δ : ℝ) ^ 2)]
  linarith

lemma claim2_hGraph_le_u {δ k c q _n fx : ℝ} (hk0 : 0 ≤ k) (hkδ : k + 2 ≤ δ)
    (hc_pos : 0 < c) (hc_le_d2 : c ≤ δ ^ 2) (h4pow : 4 * (δ + 2) ^ 4 ≤ q - δ)
    (hq_δ : 0 < q - δ) (hcl2 : fx ≤ δ / (q - δ)) :
    fx ≤ 1 / (4 * c + 2) := by
  have hden_pos : 0 < 4 * c + 2 := by linarith
  have h4 := claim4_denom_bound hk0 hkδ hc_le_d2
  have hδ0 : 0 ≤ δ := by linarith
  have h0_le_num : 0 ≤ (δ + 4) * (δ - k) + 6 := by nlinarith
  have hδ_le_num : δ ≤ (δ + 4) * (δ - k) + 6 := by nlinarith
  have hmul_le : δ * (4 * c + 2) ≤ (4 * c + 2) * ((δ + 4) * (δ - k) + 6) := by nlinarith
  refine hcl2.trans ?_
  rw [div_le_div_iff₀ hq_δ hden_pos, one_mul]
  linarith

lemma claim2_lGraph_le_u {δ k c q _n fx : ℝ} (hk0 : 0 ≤ k) (hkδ : k + 2 ≤ δ)
    (hc_pos : 0 < c) (hc_le_d2 : c ≤ δ ^ 2) (h4pow : 4 * (δ + 2) ^ 4 ≤ q - 2 * δ + k + 1)
    (hq_2δ : 0 < q - 2 * δ + k + 1) (hcl2 : fx ≤ (k + 1) / (q - 2 * δ + k + 1)) :
    fx ≤ 1 / (4 * c + 2) := by
  have hden_pos : 0 < 4 * c + 2 := by linarith
  have h4 := claim4_denom_bound hk0 hkδ hc_le_d2
  have hδ0 : 0 ≤ δ := by linarith
  have h0_le_num : 0 ≤ (δ + 4) * (δ - k) + 6 := by nlinarith
  have hk1_le_num : k + 1 ≤ (δ + 4) * (δ - k) + 6 := by nlinarith
  have hmul_le : (k + 1) * (4 * c + 2) ≤ (4 * c + 2) * ((δ + 4) * (δ - k) + 6) := by nlinarith
  refine hcl2.trans ?_
  rw [div_le_div_iff₀ hq_2δ hden_pos, one_mul]
  linarith

/-- **Claim 3 (partitioned core-deletion form)**: nonemptiness of full-degree `Z₁` and strict
Perron-eigenvector comparisons `f y₂ < f z₁` (`y₂ ∈ Y₂`) and `f z₂ < f z₁` (`z₂ ∈ Z₂`). -/
lemma claim3_of_partition {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    {Y Z X : Finset V} {core : Finset (Sym2 V)} {E₀ : Finset (Sym2 V)} {n k δ M : ℕ}
    [DecidableRel (H.deleteEdges (E₀ : Set (Sym2 V))).Adj]
    (hk : k + 2 ≤ δ) (hn : δ ^ 2 + 2 * δ + 4 ≤ n)
    (hcardV : Fintype.card V = n)
    (hpart : Y ∪ Z ∪ X = Finset.univ)
    (hdisjYZ : Disjoint Y Z) (hdisjZX : Disjoint Z X)
    (hZ_ge : n + k - 2 * δ ≤ Z.card)
    (hH_Y : ∀ y ∈ Y, ∀ w : V, w ≠ y → H.Adj y w)
    (hH_Z : ∀ z ∈ Z, ∀ w ∈ Y ∪ Z, w ≠ z → H.Adj z w)
    (hH_noZX : ∀ z ∈ Z, ∀ x ∈ X, ¬ H.Adj z x)
    (hH_deg_Z : ∀ z ∈ Z, H.degree z = n - δ + k - 1)
    (hcore_mk : ∀ u v, H.Adj u v → u ∉ X → v ∉ X → s(u, v) ∈ core)
    (hcore_noX : ∀ e ∈ core, ∀ v ∈ e, v ∉ X)
    (hE₀_sub : E₀ ⊆ core) (hE₀_card : E₀.card = M) (hM_bound : 4 * M ≤ δ * (δ - k) + 4)
    (hmax : ∀ E' ∈ core.powersetCard M,
      ∀ [DecidableRel (H.deleteEdges (E' : Set (Sym2 V))).Adj],
        (H.deleteEdges (E' : Set (Sym2 V))).signlessLapSpectralRadius ≤
          (H.deleteEdges (E₀ : Set (Sym2 V))).signlessLapSpectralRadius)
    (hconn : (H.deleteEdges (E₀ : Set (Sym2 V))).Connected)
    {f : V → ℝ} (hf_pos : ∀ v, 0 < f v)
    (heig : (H.deleteEdges (E₀ : Set (Sym2 V))).signlessLapMatrix ℝ *ᵥ f =
      (H.deleteEdges (E₀ : Set (Sym2 V))).signlessLapSpectralRadius • f)
    (hq_claim1 : 2 * ((n : ℝ) - (δ : ℝ) + (k : ℝ) - 1) - 1 ≤
      (H.deleteEdges (E₀ : Set (Sym2 V))).signlessLapSpectralRadius) :
    (Z.filter fun z ↦
        (H.deleteEdges (E₀ : Set (Sym2 V))).degree z = n - δ + k - 1).Nonempty ∧
      (∀ y₂ ∈ Y.filter (fun y ↦ (H.deleteEdges (E₀ : Set (Sym2 V))).degree y < n - 1),
        ∀ z₁ ∈ Z.filter (fun z ↦ (H.deleteEdges (E₀ : Set (Sym2 V))).degree z = n - δ + k - 1),
          f y₂ < f z₁) ∧
      (∀ z₂ ∈ Z.filter (fun z ↦ (H.deleteEdges (E₀ : Set (Sym2 V))).degree z < n - δ + k - 1),
        ∀ z₁ ∈ Z.filter (fun z ↦ (H.deleteEdges (E₀ : Set (Sym2 V))).degree z = n - δ + k - 1),
          f z₂ < f z₁) := by
  classical
  let G₀ := H.deleteEdges (E₀ : Set (Sym2 V))
  let YZ := Y ∪ Z
  have h2M_lt_Z : 2 * E₀.card < Z.card := by
    have h1 : δ * (δ - k) ≤ δ ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left δ (Nat.sub_le δ k)
    have h2 : 4 ≤ δ ^ 2 := by nlinarith [show 2 ≤ δ by omega]
    rw [hE₀_card]; omega
  obtain ⟨z₁_ex, hz₁_Z, hz₁_not_inc⟩ := exists_not_incident_in_part Z E₀ h2M_lt_Z
  have hz₁_full : z₁_ex ∈ Z.filter fun z ↦ G₀.degree z = n - δ + k - 1 :=
    Finset.mem_filter.mpr ⟨hz₁_Z,
      (degree_deleteEdges_of_not_incident H hz₁_not_inc).trans (hH_deg_Z z₁_ex hz₁_Z)⟩
  have hZ_nbr_eq : ∀ z₁ ∈ Z.filter (fun z ↦ G₀.degree z = n - δ + k - 1),
      G₀.neighborFinset z₁ = H.neighborFinset z₁ := fun z₁ hz₁ ↦ by
    obtain ⟨hz, hd⟩ := Finset.mem_filter.mp hz₁
    exact neighborFinset_eq_of_le_of_degree_eq (deleteEdges_le _) (hd.trans (hH_deg_Z z₁ hz).symm)
  refine ⟨⟨z₁_ex, hz₁_full⟩, ?_, ?_⟩
  · intro y₂ hy₂ z₁ hz₁
    obtain ⟨hy₂Y, hdeg_lt⟩ := Finset.mem_filter.mp hy₂
    obtain ⟨hz₁Z, _⟩ := Finset.mem_filter.mp hz₁
    have hdeg_lt' : G₀.degree y₂ < n - 1 := by convert hdeg_lt
    have hy₂z₁ : y₂ ≠ z₁ := fun h ↦ Finset.disjoint_left.mp hdisjYZ hy₂Y (h ▸ hz₁Z)
    have hnot_all : ¬ (Finset.univ.erase y₂ ⊆ G₀.neighborFinset y₂) := by
      intro hsub
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ y₂), Finset.card_univ,
        hcardV, card_neighborFinset_eq_degree] at hcard
      omega
    obtain ⟨w, hw_er, hw_notN⟩ := Finset.not_subset.mp hnot_all
    rw [Finset.mem_erase] at hw_er
    have hnGy₂w : ¬ G₀.Adj y₂ w := fun hadj ↦ hw_notN ((mem_neighborFinset G₀ y₂ w).mpr hadj)
    have hHy₂w : H.Adj y₂ w := hH_Y y₂ hy₂Y w hw_er.1
    have hw_notX : w ∉ X := by
      intro hwX
      apply hnGy₂w
      refine deleteEdges_adj.mpr ⟨hHy₂w, Finset.mem_coe.not.mpr fun hm ↦ ?_⟩
      exact hcore_noX s(y₂, w) (hE₀_sub hm) w (Sym2.mem_mk_right y₂ w) hwX
    have hw_YZ : w ∈ YZ := by
      have huniv : w ∈ Y ∪ Z ∪ X := hpart ▸ Finset.mem_univ w
      exact (Finset.mem_union.mp huniv).resolve_right hw_notX
    have hwz₁ : w ≠ z₁ := by
      intro h; subst h
      apply hnGy₂w
      have hadj : w ∈ G₀.neighborFinset y₂ := by
        rw [mem_neighborFinset, adj_comm, ← mem_neighborFinset, hZ_nbr_eq w hz₁, mem_neighborFinset]
        exact hH_Z w hz₁Z y₂ (Finset.mem_union_left _ hy₂Y) hy₂z₁
      exact (mem_neighborFinset G₀ y₂ w).mp hadj
    have hGz₁w : G₀.Adj z₁ w := by
      rw [← mem_neighborFinset, hZ_nbr_eq z₁ hz₁, mem_neighborFinset]
      exact hH_Z z₁ hz₁Z w hw_YZ hwz₁
    have hz₁w_core : s(z₁, w) ∈ core :=
      hcore_mk z₁ w (hH_Z z₁ hz₁Z w hw_YZ hwz₁)
        (fun hz₁X ↦ Finset.disjoint_left.mp hdisjZX hz₁Z hz₁X) hw_notX
    exact claim3a_lt_of_rotateEdges hE₀_sub hE₀_card
      (fun E' hE' _ ↦ by
        have h1 := hmax E' hE'
        have hc := signlessLapSpectralRadius_congr
          (inferInstance : DecidableRel (H.deleteEdges (E' : Set _)).Adj)
          (inferInstance : DecidableRel (H.deleteEdges (E' : Set _)).Adj)
        linarith)
      hconn hf_pos heig hy₂z₁ hw_er.1 hwz₁ hHy₂w hGz₁w hnGy₂w hz₁w_core
  · intro z₂ hz₂ z₁ hz₁
    obtain ⟨hz₂Z, hd₂⟩ := Finset.mem_filter.mp hz₂
    obtain ⟨hz₁Z, hd₁⟩ := Finset.mem_filter.mp hz₁
    have hd₁' : G₀.degree z₁ = n - δ + k - 1 := by convert hd₁
    have hd₂' : G₀.degree z₂ < n - δ + k - 1 := by convert hd₂
    have hne : z₁ ≠ z₂ := fun h ↦ by subst h; omega
    have hadj : G₀.Adj z₁ z₂ := by
      rw [← mem_neighborFinset, hZ_nbr_eq z₁ hz₁, mem_neighborFinset]
      exact hH_Z z₁ hz₁Z z₂ (Finset.mem_union_right _ hz₂Z) hne.symm
    have hsub : G₀.neighborFinset z₂ \ G₀.neighborFinset z₁ ⊆ {z₁} := by
      intro t ht
      simp only [Finset.mem_sdiff, mem_neighborFinset] at ht
      by_cases htz₁ : t = z₁
      · exact Finset.mem_singleton.mpr htz₁
      · exfalso; apply ht.2
        have htH : H.Adj z₂ t := (deleteEdges_le _) ht.1
        have htYZ : t ∈ YZ := by
          have huniv : t ∈ Y ∪ Z ∪ X := hpart ▸ Finset.mem_univ t
          rcases Finset.mem_union.mp huniv with htYZ | htX
          · exact htYZ
          · exfalso; exact hH_noZX z₂ hz₂Z t htX htH
        rw [← mem_neighborFinset, hZ_nbr_eq z₁ hz₁, mem_neighborFinset]
        exact hH_Z z₁ hz₁Z t htYZ htz₁
    have hq_gt : (G₀.degree z₁ : ℝ) - 1 < G₀.signlessLapSpectralRadius := by
      have hcast : ((n - δ + k - 1 : ℕ) : ℝ) = (n : ℝ) - (δ : ℝ) + (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
      have hpos_ndk : (2 : ℝ) ≤ (n : ℝ) - (δ : ℝ) + (k : ℝ) := by
        have hc : ((δ + 2 : ℕ) : ℝ) ≤ ((n + k : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        push_cast at hc; linarith
      have hq_le : 2 * ((n : ℝ) - (δ : ℝ) + (k : ℝ) - 1) - 1 ≤ G₀.signlessLapSpectralRadius :=
        hq_claim1.trans (signlessLapSpectralRadius_congr _ _).le
      have hdegR : (G₀.degree z₁ : ℝ) = ((n - δ + k - 1 : ℕ) : ℝ) := congrArg Nat.cast hd₁'
      linarith
    exact claim3bcd_lt_of_full_neighbor hf_pos heig hne hadj hsub hq_gt (by omega)

end SharedPerronClaims

section LLPZeroHelpers

lemma llp_nat_bounds {n δ : ℕ} (hδ : 2 ≤ δ)
    (hn : δ ^ 4 + δ ^ 3 + 4 * δ ^ 2 + δ + 6 ≤ n) :
    δ ^ 2 + 2 * δ + 4 ≤ n ∧ (δ + 2) ^ 2 + 4 ≤ n - δ ∧ 4 * (δ ^ 2 / 4 + 1) ≤ n - δ := by
  have hsq : 4 ≤ δ ^ 2 := by nlinarith
  have hcub : 8 ≤ δ ^ 3 := by nlinarith
  have hfour : 16 ≤ δ ^ 4 := by nlinarith
  have h1 : δ ^ 2 + 2 * δ + 4 ≤ δ ^ 4 + δ ^ 3 + 4 * δ ^ 2 + δ + 6 := by nlinarith
  have h2 : (δ + 2) ^ 2 + 4 + δ ≤ δ ^ 4 + δ ^ 3 + 4 * δ ^ 2 + δ + 6 := by nlinarith
  have h3 : 4 * (δ ^ 2 / 4 + 1) ≤ δ ^ 2 + 4 := by omega
  exact ⟨by omega, by omega, by omega⟩

lemma llp_quad_ineq_hGraph {δ : ℕ} (hδ : 2 ≤ δ) :
    let d : ℝ := (δ : ℝ)
    let D₀ : ℝ := d ^ 4 + d ^ 3 + 4 * d ^ 2 - d + 5
    let uX : ℝ := 1 / (2 * d ^ 3)
    let uYZ : ℝ := (d ^ 2 + 4 * d + 6) / (2 * D₀)
    ((δ * (δ - 0) : ℕ) : ℝ) * (1 + uX) ^ 2 <
      4 * ((δ ^ 2 / 4 + 1 : ℕ) : ℝ) * (1 - uYZ) ^ 2 := by
  by_cases hδ2 : δ = 2
  · subst hδ2; norm_num
  · have hδ3 : 3 ≤ δ := by omega
    intro d D₀ uX uYZ
    have hd3 : (3 : ℝ) ≤ d := by dsimp [d]; exact_mod_cast hδ3
    set t : ℝ := d - 3
    have ht : 0 ≤ t := by dsimp [t]; linarith only [hd3]
    have hd_eq : d = 3 + t := by dsimp [t]; ring
    have hd_pos : 0 < d := by linarith only [hd3]
    have hD₀_pos : 0 < D₀ := by
      have : D₀ = 146 + 158 * t + 67 * t ^ 2 + 13 * t ^ 3 + t ^ 4 := by
        dsimp [D₀]; rw [hd_eq]; ring
      rw [this]; positivity
    have huX_nn : 0 ≤ uX := by dsimp [uX]; positivity
    have huX_le1 : uX ≤ 1 := by
      dsimp [uX]; rw [div_le_one (by positivity)]
      have : 2 * d ^ 3 = 54 + 54 * t + 18 * t ^ 2 + 2 * t ^ 3 := by rw [hd_eq]; ring
      linarith [show 0 ≤ 54 * t + 18 * t ^ 2 + 2 * t ^ 3 by positivity]
    have h1_sq : (1 + uX) ^ 2 ≤ 1 + 3 * uX := by nlinarith only [huX_nn, huX_le1]
    have h2_sq : 1 - 2 * uYZ ≤ (1 - uYZ) ^ 2 := by nlinarith [sq_nonneg uYZ]
    have hM_ge : d ^ 2 + 3 ≤ 4 * ((δ ^ 2 / 4 + 1 : ℕ) : ℝ) := by
      have hnat : δ ^ 2 + 3 ≤ 4 * (δ ^ 2 / 4 + 1) := by
        rcases Nat.even_or_odd δ with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · have : (m + m) ^ 2 = 4 * m ^ 2 := by ring
          rw [this]; omega
        · have : (2 * m + 1) ^ 2 = 4 * (m ^ 2 + m) + 1 := by ring
          rw [this]; omega
      have hc : ((δ ^ 2 + 3 : ℕ) : ℝ) ≤ ((4 * (δ ^ 2 / 4 + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      push_cast at hc; simpa [d] using hc
    have hc_eq : ((δ * (δ - 0) : ℕ) : ℝ) = d ^ 2 := by
      rw [Nat.sub_zero, Nat.cast_mul]; dsimp [d]; ring
    have hstrict : d ^ 2 * (1 + 3 * uX) < (d ^ 2 + 3) * (1 - 2 * uYZ) := by
      have hden : 0 < 2 * d * D₀ := by positivity
      have hid : 2 * d * D₀ * ((d ^ 2 + 3) * (1 - 2 * uYZ) - d ^ 2 * (1 + 3 * uX)) =
          246 + 906 * t + 795 * t ^ 2 + 303 * t ^ 3 + 55 * t ^ 4 + 4 * t ^ 5 := by
        have hd_ne : d ≠ 0 := hd_pos.ne'
        have hD_ne : D₀ ≠ 0 := hD₀_pos.ne'
        dsimp [uX, uYZ]
        field_simp
        dsimp [D₀]; rw [hd_eq]; ring
      have hpos : 0 < 246 + 906 * t + 795 * t ^ 2 + 303 * t ^ 3 + 55 * t ^ 4 + 4 * t ^ 5 := by
        positivity
      have hprod : 0 < 2 * d * D₀ * ((d ^ 2 + 3) * (1 - 2 * uYZ) - d ^ 2 * (1 + 3 * uX)) := by
        linarith only [hid, hpos]
      have hdiff_pos := pos_of_mul_pos_right hprod hden.le
      linarith only [hdiff_pos]
    calc ((δ * (δ - 0) : ℕ) : ℝ) * (1 + uX) ^ 2
        = d ^ 2 * (1 + uX) ^ 2 := by rw [hc_eq]
      _ ≤ d ^ 2 * (1 + 3 * uX) := mul_le_mul_of_nonneg_left h1_sq (by positivity)
      _ < (d ^ 2 + 3) * (1 - 2 * uYZ) := hstrict
      _ ≤ (d ^ 2 + 3) * (1 - uYZ) ^ 2 := mul_le_mul_of_nonneg_left h2_sq (by positivity)
      _ ≤ 4 * ((δ ^ 2 / 4 + 1 : ℕ) : ℝ) * (1 - uYZ) ^ 2 :=
          mul_le_mul_of_nonneg_right hM_ge (sq_nonneg _)

lemma llp_quad_ineq_lGraph {δ : ℕ} (hδ : 2 ≤ δ) :
    let d : ℝ := (δ : ℝ)
    let D₀ : ℝ := d ^ 4 + d ^ 3 + 4 * d ^ 2 - d + 5
    let uX : ℝ := 1 / (2 * d ^ 3)
    let uYZ : ℝ := (d ^ 2 + 4 * d + 6) / (2 * D₀)
    (((0 + 1) * (δ - 0) : ℕ) : ℝ) * (1 + uX) ^ 2 <
      4 * (((0 + 1) * (δ - 0) / 4 + 1 : ℕ) : ℝ) * (1 - uYZ) ^ 2 := by
  by_cases hδ2 : δ = 2
  · subst hδ2; norm_num
  · have hδ3 : 3 ≤ δ := by omega
    intro d D₀ uX uYZ
    have hd3 : (3 : ℝ) ≤ d := by dsimp [d]; exact_mod_cast hδ3
    set t : ℝ := d - 3
    have ht : 0 ≤ t := by dsimp [t]; linarith only [hd3]
    have hd_eq : d = 3 + t := by dsimp [t]; ring
    have hd_pos : 0 < d := by linarith only [hd3]
    have hD₀_pos : 0 < D₀ := by
      have : D₀ = 146 + 158 * t + 67 * t ^ 2 + 13 * t ^ 3 + t ^ 4 := by
        dsimp [D₀]; rw [hd_eq]; ring
      rw [this]; positivity
    have huX_nn : 0 ≤ uX := by dsimp [uX]; positivity
    have huX_le1 : uX ≤ 1 := by
      dsimp [uX]; rw [div_le_one (by positivity)]
      have : 2 * d ^ 3 = 54 + 54 * t + 18 * t ^ 2 + 2 * t ^ 3 := by rw [hd_eq]; ring
      linarith [show 0 ≤ 54 * t + 18 * t ^ 2 + 2 * t ^ 3 by positivity]
    have h1_sq : (1 + uX) ^ 2 ≤ 1 + 3 * uX := by nlinarith only [huX_nn, huX_le1]
    have h2_sq : 1 - 2 * uYZ ≤ (1 - uYZ) ^ 2 := by nlinarith [sq_nonneg uYZ]
    have hM_ge : d + 1 ≤ 4 * (((0 + 1) * (δ - 0) / 4 + 1 : ℕ) : ℝ) := by
      have hnat : δ + 1 ≤ 4 * ((0 + 1) * (δ - 0) / 4 + 1) := by omega
      have hc : ((δ + 1 : ℕ) : ℝ) ≤ ((4 * ((0 + 1) * (δ - 0) / 4 + 1) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      push_cast at hc; simpa [d] using hc
    have hc_eq : (((0 + 1) * (δ - 0) : ℕ) : ℝ) = d := by simp [d]
    have hstrict : d * (1 + 3 * uX) < (d + 1) * (1 - 2 * uYZ) := by
      have hden : 0 < 2 * d ^ 2 * D₀ := by positivity
      have hid : 2 * d ^ 2 * D₀ * ((d + 1) * (1 - 2 * uYZ) - d * (1 + 3 * uX)) =
          246 + 1620 * t + 1921 * t ^ 2 + 995 * t ^ 3 + 265 * t ^ 4 +
            36 * t ^ 5 + 2 * t ^ 6 := by
        have hd_ne : d ≠ 0 := hd_pos.ne'
        have hD_ne : D₀ ≠ 0 := hD₀_pos.ne'
        dsimp [uX, uYZ]
        field_simp
        dsimp [D₀]; rw [hd_eq]; ring
      have hpos : 0 < 246 + 1620 * t + 1921 * t ^ 2 + 995 * t ^ 3 + 265 * t ^ 4 +
          36 * t ^ 5 + 2 * t ^ 6 := by positivity
      have hprod : 0 < 2 * d ^ 2 * D₀ * ((d + 1) * (1 - 2 * uYZ) - d * (1 + 3 * uX)) := by
        linarith only [hid, hpos]
      have hdiff_pos := pos_of_mul_pos_right hprod hden.le
      linarith only [hdiff_pos]
    calc (((0 + 1) * (δ - 0) : ℕ) : ℝ) * (1 + uX) ^ 2
        = d * (1 + uX) ^ 2 := by rw [hc_eq]
      _ ≤ d * (1 + 3 * uX) := mul_le_mul_of_nonneg_left h1_sq hd_pos.le
      _ < (d + 1) * (1 - 2 * uYZ) := hstrict
      _ ≤ (d + 1) * (1 - uYZ) ^ 2 := mul_le_mul_of_nonneg_left h2_sq (by positivity)
      _ ≤ 4 * (((0 + 1) * (δ - 0) / 4 + 1 : ℕ) : ℝ) * (1 - uYZ) ^ 2 :=
          mul_le_mul_of_nonneg_right hM_ge (sq_nonneg _)

/-- For `δ = 1` and `13 ≤ n`, every connected graph `G` in `IsInHFamily2 n 0 1` satisfies
`G.signlessLapSpectralRadius < 2 * ((n : ℝ) - 1 - 1)`. -/
theorem Connected.signlessLapSpectralRadius_lt_of_isInHFamily2_zero_one
    {n : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hn : 13 ≤ n) (hconn : G.Connected) (hG : IsInHFamily2 n 0 1 G) :
    G.signlessLapSpectralRadius < 2 * ((n : ℝ) - 1 - 1) := by
  classical
  obtain ⟨E₀, hE₀, hcard, hsub⟩ := IsInHFamily2.exists_isSpanningSubgraphOf_exact_deleteEdges hG
  have hcard1 : E₀.card = 1 := by simpa using hcard
  obtain ⟨e₀, rfl⟩ := Finset.card_eq_one.mp hcard1
  induction e₀ using Sym2.ind with
  | h u₀ v₀ =>
    have ⟨hadj0, hu₀X, hv₀X⟩ := mk_mem_hGraphCoreEdges.mp (hE₀ (Finset.mem_singleton_self _))
    have hu₀v₀ : u₀ ≠ v₀ := (HGraph n 0 1).ne_of_adj hadj0
    let H' := (HGraph n 0 1).deleteEdges (({s(u₀, v₀)} : Finset (Sym2 (HGraphVert n 0 1))) : Set _)
    let Y := hPartY n 0 1
    let Z := hPartZ n 0 1
    let X := hPartX n 0 1
    let YZ := Y ∪ Z
    have hYZ : Disjoint Y Z := disjoint_hPartY_hPartZ n 0 1
    have hYX : Disjoint Y X := disjoint_hPartY_hPartX n 0 1
    have hZX : Disjoint Z X := disjoint_hPartZ_hPartX n 0 1
    have hYZX : Disjoint YZ X := Finset.disjoint_union_left.mpr ⟨hYX, hZX⟩
    have huniv : YZ ∪ X = Finset.univ := hPartY_union_hPartZ_union_hPartX n 0 1
    have hmem_YZ : ∀ u : HGraphVert n 0 1, u ∉ X → u ∈ YZ := fun u huX ↦
      (Finset.mem_union.mp (huniv ▸ Finset.mem_univ u)).resolve_right huX
    have hn13 : (13 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    let pen : HGraphVert n 0 1 → ℝ := fun u ↦ if u = u₀ ∨ u = v₀ then 2 else 0
    let w : HGraphVert n 0 1 → ℝ := fun u ↦
      if u ∈ X then 2 else if u ∈ Y then 2 * (n : ℝ) + 3 - pen u else 2 * (n : ℝ) - pen u
    have hw_pos : ∀ i, 0 < w i := fun i ↦ by
      dsimp [w, pen]; split_ifs <;> linarith only [hn13]
    have hpen_sum : ∑ u ∈ YZ, pen u = 4 := by
      have heq : ∑ u ∈ YZ, pen u = ∑ _u ∈ ({u₀, v₀} : Finset _), (2 : ℝ) := by
        rw [← Finset.sum_subset (Finset.insert_subset (hmem_YZ u₀ hu₀X)
          (Finset.singleton_subset_iff.mpr (hmem_YZ v₀ hv₀X)))]
        · refine Finset.sum_congr rfl fun u hu ↦ ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu; simp [pen, hu]
        · intro u _ hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot; simp [pen, hnot]
      rw [heq, Finset.sum_pair hu₀v₀]; norm_num
    have hSYZ : ∑ u ∈ YZ, w u = 2 * (n : ℝ) ^ 2 - 2 * (n : ℝ) - 1 := by
      rw [Finset.sum_union hYZ]
      have hY_sum : ∑ u ∈ Y, w u = (2 * (n : ℝ) + 3) - ∑ u ∈ Y, pen u := by
        have hc : ∑ u ∈ Y, w u = ∑ u ∈ Y, (2 * (n : ℝ) + 3 - pen u) :=
          Finset.sum_congr rfl fun u hu ↦ by simp [w, Finset.disjoint_left.mp hYX hu, hu]
        rw [hc, Finset.sum_sub_distrib, Finset.sum_const, card_hPartY, one_smul]
      have hZ_sum : ∑ u ∈ Z, w u = ((n : ℝ) - 2) * (2 * (n : ℝ)) - ∑ u ∈ Z, pen u := by
        have hc : ∑ u ∈ Z, w u = ∑ u ∈ Z, (2 * (n : ℝ) - pen u) :=
          Finset.sum_congr rfl fun u hu ↦ by
            simp [w, Finset.disjoint_left.mp hZX hu, Finset.disjoint_right.mp hYZ hu]
        have hZc : (Z.card : ℝ) = (n : ℝ) - 2 := by
          rw [card_hPartZ, Nat.add_zero, Nat.mul_one, Nat.cast_sub (by omega), Nat.cast_ofNat]
        rw [hc, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hZc]
      have hp : ∑ u ∈ Y, pen u + ∑ u ∈ Z, pen u = 4 := by rw [← Finset.sum_union hYZ, hpen_sum]
      linarith [show (2 * (n : ℝ) + 3) + ((n : ℝ) - 2) * (2 * (n : ℝ)) - 4 =
        2 * (n : ℝ) ^ 2 - 2 * (n : ℝ) - 1 by ring]
    have hSX : ∑ u ∈ X, w u = 2 := by
      have hc : ∑ u ∈ X, w u = ∑ _u ∈ X, (2 : ℝ) :=
        Finset.sum_congr rfl fun u hu ↦ by simp [w, hu]
      rw [hc, Finset.sum_const, card_hPartX, Nat.sub_zero, one_smul]
    have htot : ∑ u : HGraphVert n 0 1, w u = 2 * (n : ℝ) ^ 2 - 2 * (n : ℝ) + 1 := by
      rw [← huniv, Finset.sum_union hYZX, hSYZ, hSX]; ring
    have hw_notX_ge : ∀ u, u ∉ X → u = u₀ ∨ u = v₀ → 2 * (n : ℝ) - 2 ≤ w u := fun u huX hep ↦ by
      dsimp [w, pen]; split_ifs <;> linarith
    refine Connected.signlessLapSpectralRadius_lt_of_isSpanningSubgraphOf_pos_mulVec_lt
      (H := H') hconn hsub hw_pos fun i ↦ ?_
    by_cases hiX : i ∈ X
    · have hsub_Y : H'.neighborFinset i ⊆ Y := by
        intro j hj
        have hjH : (HGraph n 0 1).Adj i j := deleteEdges_le _ ((mem_neighborFinset H' i j).mp hj)
        rcases mem_hPartX.mp hiX with ⟨_, rfl⟩
        rcases j with _ | (_ | _) <;> simp_all [HGraph_adj, Y]
      have hcard_le : ((H'.neighborFinset i).card : ℝ) ≤ 1 := by
        have : (H'.neighborFinset i).card ≤ Y.card := Finset.card_le_card hsub_Y
        rw [card_hPartY] at this; exact_mod_cast this
      have hsum_le : ∑ j ∈ H'.neighborFinset i, w j ≤ 2 * (n : ℝ) + 3 := by
        calc ∑ j ∈ H'.neighborFinset i, w j
            ≤ ∑ j ∈ Y, w j := Finset.sum_le_sum_of_subset_of_nonneg hsub_Y fun j _ _ ↦ (hw_pos j).le
          _ ≤ ∑ _j ∈ Y, (2 * (n : ℝ) + 3) := Finset.sum_le_sum fun j hj ↦ by
              dsimp [w, pen]
              simp only [Finset.disjoint_left.mp hYX hj, ↓reduceIte, hj]
              split_ifs <;> linarith
          _ = 2 * (n : ℝ) + 3 := by rw [Finset.sum_const, card_hPartY, one_smul]
      have hwi : w i = 2 := by simp [w, hiX]
      rw [hwi]; linarith only [hcard_le, hsum_le, hn13]
    · by_cases hiY : i ∈ Y
      · have hnbrH : (HGraph n 0 1).neighborFinset i = Finset.univ.erase i := by
          rcases mem_hPartY.mp hiY with ⟨_, rfl⟩
          ext j; rcases j with _ | (_ | _) <;> simp [HGraph_adj, eq_comm]
        by_cases hi_ep : i = u₀ ∨ i = v₀
        · have hsub_er : H'.neighborFinset i ⊆ (Finset.univ.erase u₀).erase v₀ := by
            intro j hj
            simp only [H', mem_neighborFinset, deleteEdges_adj, Finset.mem_coe,
              Finset.mem_singleton, Sym2.eq_iff] at hj
            simp only [Finset.mem_erase, Finset.mem_univ, and_true]
            rcases hi_ep with rfl | rfl
            · exact ⟨fun h ↦ hj.2 (.inl ⟨rfl, h⟩), hj.1.ne'⟩
            · exact ⟨hj.1.ne', fun h ↦ hj.2 (.inr ⟨rfl, h⟩)⟩
          have hcard_er : (((Finset.univ.erase u₀).erase v₀).card : ℝ) = (n : ℝ) - 2 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu₀v₀.symm, Finset.mem_univ v₀⟩),
              Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ,
              card_HGraphVert (by omega) (by omega)]
            have : 2 ≤ n := by omega
            rw [Nat.sub_sub, Nat.cast_sub this]; norm_num
          have hcard_le : ((H'.neighborFinset i).card : ℝ) ≤ (n : ℝ) - 2 :=
            (Nat.cast_le.mpr (Finset.card_le_card hsub_er)).trans_eq hcard_er
          have hwi : w i = 2 * (n : ℝ) + 1 := by
            dsimp [w, pen]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hiX,
              ite_eq_left_iff.mpr fun h ↦ absurd hiY h,
              ite_eq_left_iff.mpr fun h ↦ absurd hi_ep h]
            ring
          have hpair : 4 * (n : ℝ) - 1 ≤ w u₀ + w v₀ := by
            rcases hi_ep with rfl | rfl
            · linarith [hwi, hw_notX_ge v₀ hv₀X (.inr rfl)]
            · linarith [hwi, hw_notX_ge u₀ hu₀X (.inl rfl)]
          have hsum_le : ∑ j ∈ H'.neighborFinset i, w j ≤ 2 * (n : ℝ) ^ 2 - 6 * (n : ℝ) + 2 := by
            have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub_er fun j _ _ ↦ (hw_pos j).le
            rw [Finset.sum_erase_eq_sub (Finset.mem_erase.mpr ⟨hu₀v₀.symm, Finset.mem_univ v₀⟩),
              Finset.sum_erase_eq_sub (Finset.mem_univ u₀), htot] at hle
            linarith only [hle, hpair]
          rw [hwi]
          have hmul : ((H'.neighborFinset i).card : ℝ) * (2 * (n : ℝ) + 1) ≤
              ((n : ℝ) - 2) * (2 * (n : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right hcard_le (by linarith only [hn13])
          nlinarith only [hmul, hsum_le, hn13]
        · have hnbr : H'.neighborFinset i = Finset.univ.erase i := by
            ext j; rw [← hnbrH]
            simp only [H', mem_neighborFinset, deleteEdges_adj, Finset.mem_coe,
              Finset.mem_singleton, Sym2.eq_iff, and_iff_left_iff_imp]
            push Not at hi_ep; tauto
          have hcard_eq : ((H'.neighborFinset i).card : ℝ) = (n : ℝ) - 1 := by
            rw [hnbr, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
              card_HGraphVert (by omega) (by omega), Nat.cast_sub (by omega), Nat.cast_one]
          have hwi : w i = 2 * (n : ℝ) + 3 := by
            dsimp [w, pen]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hiX,
              ite_eq_left_iff.mpr fun h ↦ absurd hiY h,
              ite_eq_right_iff.mpr fun h ↦ absurd h hi_ep, sub_zero]
          rw [hcard_eq, hnbr, Finset.sum_erase_eq_sub (Finset.mem_univ i), htot, hwi]
          nlinarith only [hn13]
      · have hiZ : i ∈ Z := (Finset.mem_union.mp (hmem_YZ i hiX)).resolve_left hiY
        have hnbrH : (HGraph n 0 1).neighborFinset i = YZ.erase i := by
          rcases mem_hPartZ.mp hiZ with ⟨_, rfl⟩
          ext j; rcases j with _ | (_ | _) <;> simp [HGraph_adj, YZ, Y, Z, eq_comm]
        have hYZ_card : YZ.card = n - 1 := by
          rw [Finset.card_union_of_disjoint hYZ, card_hPartY, card_hPartZ]; omega
        by_cases hi_ep : i = u₀ ∨ i = v₀
        · have hsub_er : H'.neighborFinset i ⊆ (YZ.erase u₀).erase v₀ := by
            intro j hj
            have hjH : j ∈ (HGraph n 0 1).neighborFinset i := by
              rw [mem_neighborFinset] at hj ⊢; exact hj.1
            rw [hnbrH, Finset.mem_erase] at hjH
            simp only [H', mem_neighborFinset, deleteEdges_adj, Finset.mem_coe,
              Finset.mem_singleton, Sym2.eq_iff] at hj
            simp only [Finset.mem_erase]
            rcases hi_ep with rfl | rfl
            · exact ⟨fun h ↦ hj.2 (.inl ⟨rfl, h⟩), hjH.1, hjH.2⟩
            · exact ⟨hjH.1, fun h ↦ hj.2 (.inr ⟨rfl, h⟩), hjH.2⟩
          have hcard_er : (((YZ.erase u₀).erase v₀).card : ℝ) = (n : ℝ) - 3 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu₀v₀.symm, hmem_YZ v₀ hv₀X⟩),
              Finset.card_erase_of_mem (hmem_YZ u₀ hu₀X), hYZ_card]
            have : 3 ≤ n := by omega
            rw [Nat.sub_sub, Nat.sub_sub, Nat.cast_sub this]; norm_num
          have hcard_le : ((H'.neighborFinset i).card : ℝ) ≤ (n : ℝ) - 3 :=
            (Nat.cast_le.mpr (Finset.card_le_card hsub_er)).trans_eq hcard_er
          have hwi : w i = 2 * (n : ℝ) - 2 := by
            dsimp [w, pen]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hiX,
              ite_eq_right_iff.mpr fun h ↦ absurd h hiY,
              ite_eq_left_iff.mpr fun h ↦ absurd hi_ep h]
          have hpair : 4 * (n : ℝ) - 4 ≤ w u₀ + w v₀ := by
            linarith [hw_notX_ge u₀ hu₀X (.inl rfl), hw_notX_ge v₀ hv₀X (.inr rfl)]
          have hsum_le : ∑ j ∈ H'.neighborFinset i, w j ≤ 2 * (n : ℝ) ^ 2 - 6 * (n : ℝ) + 3 := by
            have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub_er fun j _ _ ↦ (hw_pos j).le
            rw [Finset.sum_erase_eq_sub (Finset.mem_erase.mpr ⟨hu₀v₀.symm, hmem_YZ v₀ hv₀X⟩),
              Finset.sum_erase_eq_sub (hmem_YZ u₀ hu₀X), hSYZ] at hle
            linarith only [hle, hpair]
          rw [hwi]
          have hmul : ((H'.neighborFinset i).card : ℝ) * (2 * (n : ℝ) - 2) ≤
              ((n : ℝ) - 3) * (2 * (n : ℝ) - 2) :=
            mul_le_mul_of_nonneg_right hcard_le (by linarith only [hn13])
          nlinarith only [hmul, hsum_le, hn13]
        · have hnbr : H'.neighborFinset i = YZ.erase i := by
            ext j; rw [← hnbrH]
            simp only [H', mem_neighborFinset, deleteEdges_adj, Finset.mem_coe,
              Finset.mem_singleton, Sym2.eq_iff, and_iff_left_iff_imp]
            push Not at hi_ep; tauto
          have hcard_eq : ((H'.neighborFinset i).card : ℝ) = (n : ℝ) - 2 := by
            rw [hnbr, Finset.card_erase_of_mem (hmem_YZ i hiX), hYZ_card]
            have : 2 ≤ n := by omega
            rw [Nat.sub_sub, Nat.cast_sub this]; norm_num
          have hwi : w i = 2 * (n : ℝ) := by
            dsimp [w, pen]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hiX,
              ite_eq_right_iff.mpr fun h ↦ absurd h hiY,
              ite_eq_right_iff.mpr fun h ↦ absurd h hi_ep, sub_zero]
          rw [hcard_eq, hnbr, Finset.sum_erase_eq_sub (hmem_YZ i hiX), hSYZ, hwi]
          nlinarith only [hn13]

end LLPZeroHelpers

end Papers.arxiv_2109_01973
