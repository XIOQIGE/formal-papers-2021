module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruiling Zheng and Xian'an Jin,
   "Arithmetic-Geometric Spectral Radius of Trees and Unicyclic Graphs", arXiv:2105.03884 (v1),
   https://arxiv.org/abs/2105.03884. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs
public import Papers.arxiv_2105_03884.Defs

import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
import PaperLib.Combinatorics.SpectralGraph.Hofmeister
import PaperLib.Combinatorics.SpectralGraph.SpectralOperations
import PaperLib.LinearAlgebra.Matrix.SymmetricPerron
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Auxiliary Matrix and Graph Spectral Lemmas

This module formalizes Section 2 (Lemmas 2.1–2.7) of Ruiling Zheng and Xian'an Jin,
*Arithmetic-Geometric Spectral Radius of Trees and Unicyclic Graphs* (`arXiv:2105.03884v1`):

1. **Collatz–Wielandt, entrywise monotonicity, and principal submatrix bounds**
   (`realSpectralRadius_le_of_pos_mulVec_le_smul`,
   `le_realSpectralRadius_of_nonneg_smul_le_mulVec`,
   `realSpectralRadius_mono_of_nonneg`,
   `realSpectralRadius_submatrix_le_of_nonneg`).
2. **Adjacency spectral radius of double stars $DT(p, q)$**
   (`adjSpectralRadius_doubleStar`).
3. **Brualdi–Solheid extremal adjacency spectral radius bounds on unicyclic graphs**
   (`two_le_adjSpectralRadius_of_isUnicyclic`,
   `adjSpectralRadius_eq_two_iff_iso_cycleGraph_of_isUnicyclic`,
   `adjSpectralRadius_le_starPlusEdgeGraph_of_isUnicyclic`,
   `adjSpectralRadius_eq_starPlusEdgeGraph_iff_iso_of_isUnicyclic`).
4. **Closed-form Binet/Chebyshev evaluation of the path characteristic polynomial
   $\Phi(P_n; \lambda)$**
   (`eval_charpoly_adjMatrix_pathGraph_eq_sub_pow`,
   `eval_charpoly_adjMatrix_pathGraph_of_two_lt_abs`).
5. **Zheng–Tian–Cui upper bound on $\rho_{ag}(G)$ and star equality characterization**
   (`agSpectralRadius_le_zhengTianCui_of_one_le_degree`,
   `agSpectralRadius_eq_zhengTianCui_iff_iso_starGraph_of_one_le_degree`,
   `connected_agSpectralRadius_le_zhengTianCui`,
   `connected_agSpectralRadius_eq_zhengTianCui_iff_iso_starGraph`,
   together with the isolated-vertex sharpness witnesses
   `exists_not_agSpectralRadius_le_zhengTianCui_with_isolated_vertex` and
   `exists_agSpectralRadius_eq_zhengTianCui_not_iso_starGraph`).

## Main declarations

- **Matrix Perron–Frobenius bounds (`Papers.arxiv_2105_03884`)**:
  `realSpectralRadius_le_of_pos_mulVec_le_smul`,
  `le_realSpectralRadius_of_nonneg_smul_le_mulVec`,
  `realSpectralRadius_mono_of_nonneg`,
  `realSpectralRadius_submatrix_le_of_nonneg`.
- **Graph spectral lemmas**:
  `adjSpectralRadius_doubleStar`,
  `two_le_adjSpectralRadius_of_isUnicyclic`,
  `adjSpectralRadius_eq_two_iff_iso_cycleGraph_of_isUnicyclic`,
  `adjSpectralRadius_le_starPlusEdgeGraph_of_isUnicyclic`,
  `adjSpectralRadius_eq_starPlusEdgeGraph_iff_iso_of_isUnicyclic`,
  `eval_charpoly_adjMatrix_pathGraph_eq_sub_pow`,
  `eval_charpoly_adjMatrix_pathGraph_of_two_lt_abs`,
  `agSpectralRadius_le_zhengTianCui_of_one_le_degree`,
  `agSpectralRadius_eq_zhengTianCui_iff_iso_starGraph_of_one_le_degree`,
  `connected_agSpectralRadius_le_zhengTianCui`,
  `connected_agSpectralRadius_eq_zhengTianCui_iff_iso_starGraph`,
  `exists_not_agSpectralRadius_le_zhengTianCui_with_isolated_vertex`,
  `exists_agSpectralRadius_eq_zhengTianCui_not_iso_starGraph`.

## Source correspondence

Corresponds to Section 2 (`Arithmetic-Geometric_Spectral_Radius_of_Trees_and_Unicyclic_Graphs.tex`,
lines 199–268) of `arXiv:2105.03884v1`:
- Lemma 2.1: `realSpectralRadius_le_of_pos_mulVec_le_smul`.
- Lemma 2.2: `realSpectralRadius_mono_of_nonneg`.
- Lemma 2.3: `realSpectralRadius_submatrix_le_of_nonneg`.
- Lemma 2.4: `adjSpectralRadius_doubleStar`.
- Lemma 2.5: `two_le_adjSpectralRadius_of_isUnicyclic`,
  `adjSpectralRadius_eq_two_iff_iso_cycleGraph_of_isUnicyclic`,
  `adjSpectralRadius_le_starPlusEdgeGraph_of_isUnicyclic`,
  `adjSpectralRadius_eq_starPlusEdgeGraph_iff_iso_of_isUnicyclic`.
- Lemma 2.6: `eval_charpoly_adjMatrix_pathGraph_eq_sub_pow`,
  `eval_charpoly_adjMatrix_pathGraph_of_two_lt_abs`.
- Lemma 2.7: `agSpectralRadius_le_zhengTianCui_of_one_le_degree`,
  `agSpectralRadius_eq_zhengTianCui_iff_iso_starGraph_of_one_le_degree`,
  `connected_agSpectralRadius_le_zhengTianCui`,
  `connected_agSpectralRadius_eq_zhengTianCui_iff_iso_starGraph`.

## Formalization Notes

In `arXiv:2105.03884v1`, Section 2, Lemma 2.7 (lines 261–267) cites Zheng, Tian, and Cui [16] for
the upper bound
$\rho_{ag}(G) \le \frac{1}{2}(\sqrt{n - 1} + \frac{1}{\sqrt{n - 1}})\sqrt{2m - n + 1}$ with
equality iff $G \cong S_n$, omitting the standing hypothesis from [16] that $G$ has no isolated
vertices (`∀ v, 1 ≤ G.degree v`, which holds automatically when $G$ is connected of
order $n \ge 2$). Without excluding isolated vertices, $K_3 \sqcup 2 K_1$ on `Fin 5`
($n = 5, m = 3$, $2m - n + 1 = 2 > 0$) has $\rho_{ag}(G) = 2 > \frac{5\sqrt{2}}{4}$
(`exists_not_agSpectralRadius_le_zhengTianCui_with_isolated_vertex`), and
$K_3 \sqcup K_1$ on `Fin 4` ($n = 4, m = 3$) attains equality while $G \not\cong S_4$
(`exists_agSpectralRadius_eq_zhengTianCui_not_iso_starGraph`). See `README.md#formalization-notes`.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2105_03884

open SimpleGraph Matrix

/-! ### 1. Matrix Spectral Radius Lemmas (Lemmas 2.1, 2.2, 2.3) -/

section PerronBounds

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Collatz–Wielandt upper bound** for a nonnegative finite real matrix: if `M` is entrywise
nonnegative, `x` has strictly positive entries, `0 ≤ k`, and `M *ᵥ x ≤ k • x`, then
`M.realSpectralRadius ≤ k` (including `0 < k` as stated in Section 2). -/
theorem realSpectralRadius_le_of_pos_mulVec_le_smul {M : Matrix ι ι ℝ}
    (hM : ∀ i j, 0 ≤ M i j) {x : ι → ℝ} (hx : ∀ i, 0 < x i) {k : ℝ} (hk : 0 ≤ k)
    (hMx : M *ᵥ x ≤ k • x) :
    M.realSpectralRadius ≤ k := by
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [M.realSpectralRadius_isEmpty]
    exact hk
  · obtain ⟨r, hr0, hρ, v, hv0, hv_ne, hMv⟩ := exists_mulVec_eq_smul_of_nonneg hM
    have hr_eq : M.realSpectralRadius = r := by
      rw [realSpectralRadius_def]
      change (spectralRadius ℂ (M.map (↑) : Matrix ι ι ℂ)).toReal = r
      rw [hρ, ENNReal.toReal_ofReal hr0]
    rw [hr_eq]
    exact le_of_smul_le_mulVec hM hx hMx hv0 hv_ne hMv.ge

/-- **Collatz–Wielandt lower bound** for a nonnegative finite real matrix: if `M` is entrywise
nonnegative, `x` is nonzero and entrywise nonnegative, and `k • x ≤ M *ᵥ x`, then
`k ≤ M.realSpectralRadius`. -/
theorem le_realSpectralRadius_of_nonneg_smul_le_mulVec {M : Matrix ι ι ℝ}
    (hM : ∀ i j, 0 ≤ M i j) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hx0 : x ≠ 0) {k : ℝ}
    (hMx : k • x ≤ M *ᵥ x) :
    k ≤ M.realSpectralRadius := by
  have hle := ofReal_le_spectralRadius_of_smul_le_mulVec hM hx hx0 hMx
  change ENNReal.ofReal k ≤ spectralRadius ℂ (M.map ⇑Complex.ofRealHom) at hle
  rw [← M.ofReal_realSpectralRadius_eq] at hle
  by_cases hk : 0 ≤ k
  · exact (ENNReal.ofReal_le_ofReal_iff M.realSpectralRadius_nonneg).mp hle
  · linarith [M.realSpectralRadius_nonneg]

/-- **Entrywise monotonicity of the real spectral radius** on nonnegative matrices: if
`0 ≤ D i j ≤ B i j` for all `i, j`, then `D.realSpectralRadius ≤ B.realSpectralRadius`. -/
theorem realSpectralRadius_mono_of_nonneg {D B : Matrix ι ι ℝ}
    (hD : ∀ i j, 0 ≤ D i j) (hDB : ∀ i j, D i j ≤ B i j) :
    D.realSpectralRadius ≤ B.realSpectralRadius := by
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [D.realSpectralRadius_isEmpty, B.realSpectralRadius_isEmpty]
  · have hB : ∀ i j, 0 ≤ B i j := fun i j ↦ (hD i j).trans (hDB i j)
    obtain ⟨r, hr0, hρ, v, hv0, hv_ne, hDv⟩ := exists_mulVec_eq_smul_of_nonneg hD
    have hr_eq : D.realSpectralRadius = r := by
      rw [realSpectralRadius_def]
      change (spectralRadius ℂ (D.map (↑) : Matrix ι ι ℂ)).toReal = r
      rw [hρ, ENNReal.toReal_ofReal hr0]
    rw [hr_eq]
    refine le_realSpectralRadius_of_nonneg_smul_le_mulVec hB hv0 hv_ne fun i ↦ ?_
    rw [← hDv]
    simp only [mulVec, dotProduct]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hDB i j) (hv0 j)

/-- **Principal-submatrix monotonicity of the real spectral radius** on nonnegative matrices: for
any entrywise nonnegative matrix `M` and injective index map `f : κ → ι`, the principal submatrix
`M.submatrix f f` satisfies `(M.submatrix f f).realSpectralRadius ≤ M.realSpectralRadius`. -/
theorem realSpectralRadius_submatrix_le_of_nonneg {M : Matrix ι ι ℝ}
    (hM : ∀ i j, 0 ≤ M i j) {f : κ → ι} (hf : Function.Injective f) :
    (M.submatrix f f).realSpectralRadius ≤ M.realSpectralRadius := by
  classical
  rcases isEmpty_or_nonempty κ with _ | _
  · rw [(M.submatrix f f).realSpectralRadius_isEmpty]
    exact M.realSpectralRadius_nonneg
  · have hsub : ∀ a b : κ, 0 ≤ M.submatrix f f a b := fun a b ↦ hM (f a) (f b)
    obtain ⟨r, hr0, hρ, v, hv0, hv_ne, hMv⟩ := exists_mulVec_eq_smul_of_nonneg hsub
    have hr_eq : (M.submatrix f f).realSpectralRadius = r := by
      rw [realSpectralRadius_def]
      change (spectralRadius ℂ ((M.submatrix f f).map (↑) : Matrix κ κ ℂ)).toReal = r
      rw [hρ, ENNReal.toReal_ofReal hr0]
    rw [hr_eq]
    let w : ι → ℝ := fun i ↦ if h : ∃ a : κ, f a = i then v h.choose else 0
    have hw_apply : ∀ a : κ, w (f a) = v a := fun a ↦ by
      have hex : ∃ b : κ, f b = f a := ⟨a, rfl⟩
      simp only [w, hex, ↓reduceDIte]
      exact congrArg v (hf hex.choose_spec)
    have hw_nn : ∀ i : ι, 0 ≤ w i := fun i ↦ by
      dsimp only [w]
      split_ifs with hex
      · exact hv0 hex.choose
      · exact le_rfl
    have hw_ne : w ≠ 0 := by
      obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hv_ne
      exact Function.ne_iff.mpr ⟨f a₀, by simpa [hw_apply a₀] using ha₀⟩
    refine le_realSpectralRadius_of_nonneg_smul_le_mulVec hM hw_nn hw_ne fun i ↦ ?_
    by_cases hex : ∃ a : κ, f a = i
    · obtain ⟨a, rfl⟩ := hex
      rw [Pi.smul_apply, smul_eq_mul, hw_apply a]
      have hrow : r * v a = ∑ b : κ, M (f a) (f b) * v b := by
        simpa [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using (congrFun hMv a).symm
      rw [hrow, mulVec, dotProduct]
      calc ∑ b : κ, M (f a) (f b) * v b
          = ∑ j ∈ Finset.univ.image f, M (f a) j * w j := by
              rw [Finset.sum_image fun _ _ _ _ h ↦ hf h]
              exact Finset.sum_congr rfl fun b _ ↦ by rw [hw_apply b]
        _ ≤ ∑ j : ι, M (f a) j * w j :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun j _ _ ↦ mul_nonneg (hM (f a) j) (hw_nn j)
    · have hw0 : w i = 0 := by simp [w, hex]
      rw [Pi.smul_apply, smul_eq_mul, hw0, mul_zero, mulVec, dotProduct]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hM i j) (hw_nn j)

end PerronBounds

/-! ### 2. Adjacency Spectral Radius of Double Stars $DT(p, q)$ (Lemma 2.4) -/

section DoubleStar

/-- Closed-form adjacency spectral radius of the double star `doubleStar p q` ($DT(p, q)$) for
positive integers `1 ≤ p` and `1 ≤ q` (including `1 ≤ q ≤ p`):
$$\rho(A(DT(p, q))) = \sqrt{\frac{p + q + 1 + \sqrt{(p + q + 1)^2 - 4pq}}{2}}.$$ -/
theorem adjSpectralRadius_doubleStar {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (doubleStar p q).adjSpectralRadius =
      Real.sqrt (((p : ℝ) + (q : ℝ) + 1 +
        Real.sqrt (((p : ℝ) + (q : ℝ) + 1) ^ 2 - 4 * (p : ℝ) * (q : ℝ))) / 2) := by
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  set S : ℝ := (p : ℝ) + (q : ℝ) + 1
  set Δ : ℝ := S ^ 2 - 4 * (p : ℝ) * (q : ℝ)
  have hΔ_eq : Δ = ((p : ℝ) - (q : ℝ)) ^ 2 + 2 * (p : ℝ) + 2 * (q : ℝ) + 1 := by
    dsimp only [Δ, S]; ring
  have hΔ_pos : 0 < Δ := by
    rw [hΔ_eq]
    nlinarith [sq_nonneg ((p : ℝ) - (q : ℝ))]
  set μ : ℝ := (S + Real.sqrt Δ) / 2
  have hμ_gt_p : (p : ℝ) < μ := by
    have h1 : ((p : ℝ) - (q : ℝ) - 1) ^ 2 < Δ := by
      rw [hΔ_eq]; nlinarith
    have hsq : (p : ℝ) - (q : ℝ) - 1 < Real.sqrt Δ := by
      by_cases hnn : 0 ≤ (p : ℝ) - (q : ℝ) - 1
      · exact (Real.sqrt_sq hnn) ▸ Real.sqrt_lt_sqrt (sq_nonneg _) h1
      · linarith [Real.sqrt_pos.mpr hΔ_pos]
    dsimp only [μ, S]
    linarith
  have hμ_pos : 0 < μ := by linarith
  have hμ_quad : μ ^ 2 - S * μ + (p : ℝ) * (q : ℝ) = 0 := by
    dsimp only [μ]
    have hsq : Real.sqrt Δ ^ 2 = S ^ 2 - 4 * (p : ℝ) * (q : ℝ) := Real.sq_sqrt hΔ_pos.le
    nlinarith
  set lam : ℝ := Real.sqrt μ
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr hμ_pos
  have hlam_sq : lam ^ 2 = μ := Real.sq_sqrt hμ_pos.le
  set a : ℝ := lam
  set b : ℝ := μ - (p : ℝ)
  have hb_pos : 0 < b := sub_pos.mpr hμ_gt_p
  let v : Option (Fin p) ⊕ Option (Fin q) → ℝ := fun x ↦
    match x with
    | .inl none => a
    | .inl (some _) => 1
    | .inr none => b
    | .inr (some _) => b / lam
  have hv_pos : ∀ x, 0 < v x := by
    rintro ((_ | _) | (_ | _))
    · exact hlam_pos
    · exact zero_lt_one
    · exact hb_pos
    · exact div_pos hb_pos hlam_pos
  have hv_ne : v ≠ 0 := Function.ne_iff.mpr ⟨.inl none, hlam_pos.ne'⟩
  have heig : (doubleStar p q).adjMatrix ℝ *ᵥ v = lam • v := by
    ext x
    simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, Pi.smul_apply, smul_eq_mul,
      Fintype.sum_sum_type, Fintype.sum_option]
    rcases x with (_ | i) | (_ | j)
    · simp [doubleStar_adj_inl_inl, doubleStar_adj_inl_inr, v, a, b]
      nlinarith [hlam_sq]
    · simp [doubleStar_adj_inl_inl, doubleStar_adj_inl_inr, v, a]
    · simp only [doubleStar_adj_inr_inl, and_self, ↓reduceIte, one_mul, reduceCtorEq, and_false,
        zero_mul, Finset.sum_const_zero, add_zero, SimpleGraph.irrefl, doubleStar_adj_inr_inr,
        ne_eq, not_false_eq_true, not_true_eq_false, or_false, zero_add,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul, v, a, b]
      have hne : lam ≠ 0 := hlam_pos.ne'
      apply mul_right_cancel₀ hne
      calc (lam + (q : ℝ) * ((μ - (p : ℝ)) / lam)) * lam
          = lam ^ 2 + (q : ℝ) * (μ - (p : ℝ)) := by field_simp [hne]
        _ = μ + (q : ℝ) * (μ - (p : ℝ)) := by rw [hlam_sq]
        _ = μ * (μ - (p : ℝ)) := by
            have : S = (p : ℝ) + (q : ℝ) + 1 := rfl
            nlinarith [hμ_quad]
        _ = lam * (μ - (p : ℝ)) * lam := by nlinarith [hlam_sq]
    · simp only [doubleStar_adj_inr_inl, reduceCtorEq, and_true, ↓reduceIte, zero_mul, and_self,
        Finset.sum_const_zero, add_zero, doubleStar_adj_inr_inr, ne_eq, not_true_eq_false,
        not_false_eq_true, or_true, one_mul, and_false, or_self, zero_add, v]
      exact (mul_div_cancel₀ b hlam_pos.ne').symm
  exact ((isTree_doubleStar p q).connected.eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul
    (fun i ↦ (hv_pos i).le) hv_ne heig).symm

end DoubleStar

/-! ### 3. Brualdi–Solheid Bounds for Unicyclic Graphs (Lemma 2.5) -/

section BrualdiSolheid

private lemma card_edgeFinset_starGraph {V : Type*} [Fintype V] (r : V)
    [DecidableRel (starGraph r).Adj] :
    (starGraph r).edgeFinset.card = Fintype.card V - 1 := by
  classical
  have hdeg_r : (starGraph r).degree r = Fintype.card V - 1 := by
    rw [← card_neighborFinset_eq_degree]
    have hnbr : (starGraph r).neighborFinset r = ({r} : Finset V)ᶜ := by
      ext v
      simp [mem_neighborFinset, starGraph_adj, ne_comm]
    rw [hnbr, Finset.card_compl, Finset.card_singleton]
  have hdeg_ne : ∀ v : V, v ≠ r → (starGraph r).degree v = 1 := by
    intro v hv
    rw [← card_neighborFinset_eq_degree]
    have hnbr : (starGraph r).neighborFinset v = {r} := by
      ext w
      simp only [mem_neighborFinset, starGraph_adj, Finset.mem_singleton]
      exact ⟨fun ⟨hvw, hor⟩ ↦ hor.resolve_left hv, fun hwr ↦ ⟨hwr ▸ hv, Or.inr hwr⟩⟩
    rw [hnbr, Finset.card_singleton]
  have hsum := (starGraph r).sum_degrees_eq_twice_card_edges
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)] at hsum
  have hrest : ∑ v ∈ Finset.univ.erase r, (starGraph r).degree v = Fintype.card V - 1 := by
    rw [Finset.sum_congr rfl fun v hv ↦ hdeg_ne v (Finset.ne_of_mem_erase hv),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ,
      smul_eq_mul, mul_one]
  rw [hdeg_r, hrest] at hsum
  omega

/-- Every finite simple graph that is `2`-regular and connected is isomorphic to
`cycleGraph (Fintype.card V)` (with `3 ≤ Fintype.card V`). -/
theorem exists_iso_cycleGraph_of_connected_of_isRegularOfDegree_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hreg : G.IsRegularOfDegree 2) :
    3 ≤ Fintype.card V ∧ Nonempty (G ≃g cycleGraph (Fintype.card V)) := by
  classical
  have hcard_edges : G.edgeFinset.card = Fintype.card V := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    simp only [hreg.degree_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
    omega
  have huni : G.IsUnicyclic := ⟨hconn, hcard_edges⟩
  have hn3 : 3 ≤ Fintype.card V := three_le_card_of_not_isAcyclic huni.not_isAcyclic
  refine ⟨hn3, ?_⟩
  have hnotAcyc := huni.not_isAcyclic
  rw [isAcyclic_iff_forall_not_isCycle] at hnotAcyc
  push Not at hnotAcyc
  obtain ⟨v₀, c, hc⟩ := hnotAcyc
  have hk3 : 3 ≤ c.length := hc.three_le_length
  have hcopy : cycleGraph c.length ⊑ G :=
    (cycleGraph_isContained_iff (by omega : 2 < c.length)).mpr ⟨v₀, c, hc, rfl⟩
  rcases hcopy with ⟨f⟩
  let S : Finset V := Finset.univ.image f
  have hS_closed : ∀ a ∈ S, ∀ b : V, G.Adj a b → b ∈ S := by
    intro a ha b hab
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
    let Ncyc : Finset V := ((cycleGraph c.length).neighborFinset i).image f.toHom
    have hsub : Ncyc ⊆ G.neighborFinset (f i) := by
      intro w hw
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
      exact (G.mem_neighborFinset _ _).mpr (f.toHom.map_adj ((mem_neighborFinset _ _ _).mp hj))
    have hcard_Ncyc : Ncyc.card = 2 := by
      rw [Finset.card_image_of_injective _ f.injective, card_neighborFinset_eq_degree,
        (isRegularOfDegree_cycleGraph hk3).degree_eq i]
    have hcard_G : (G.neighborFinset (f i)).card = 2 := by
      rw [card_neighborFinset_eq_degree, hreg (f i)]
    have heq_nbr : Ncyc = G.neighborFinset (f i) :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hb_mem : b ∈ Ncyc := heq_nbr ▸ (G.mem_neighborFinset _ _).mpr hab
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb_mem
    exact Finset.mem_image_of_mem f.toHom (Finset.mem_univ j)
  have hS_univ : ∀ w : V, w ∈ S := by
    intro w
    obtain ⟨p⟩ := hconn (f ⟨0, by omega⟩) w
    have hwalk : ∀ {x y : V}, G.Walk x y → x ∈ S → y ∈ S := by
      intro x y q
      induction q with
      | nil => exact id
      | cons hxy _ ih => exact fun hx ↦ ih (hS_closed _ hx _ hxy)
    exact hwalk p (Finset.mem_image_of_mem f (Finset.mem_univ _))
  have hf_bij : Function.Bijective f :=
    ⟨f.injective, fun w ↦ by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (hS_univ w)
      exact ⟨i, hi⟩⟩
  let eV : Fin c.length ≃ V := Equiv.ofBijective f hf_bij
  have hlen_eq : c.length = Fintype.card V := by
    simpa using Fintype.card_congr eV
  have hmap_iff : ∀ i j : Fin c.length,
      (cycleGraph c.length).Adj i j ↔ G.Adj (eV i) (eV j) := by
    intro i j
    refine ⟨fun hij ↦ f.toHom.map_adj hij, fun hij ↦ ?_⟩
    let Ncyc : Finset V := ((cycleGraph c.length).neighborFinset i).image f.toHom
    have hsub : Ncyc ⊆ G.neighborFinset (f i) := by
      intro w hw
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
      exact (G.mem_neighborFinset _ _).mpr (f.toHom.map_adj ((mem_neighborFinset _ _ _).mp ha))
    have heq_nbr : Ncyc = G.neighborFinset (f i) :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_image_of_injective _ f.injective,
          (cycleGraph c.length).card_neighborFinset_eq_degree,
          (isRegularOfDegree_cycleGraph hk3).degree_eq i,
          G.card_neighborFinset_eq_degree, hreg (f i)])
    have hj_mem : f j ∈ Ncyc := heq_nbr ▸ (G.mem_neighborFinset _ _).mpr hij
    obtain ⟨a, ha, hfa⟩ := Finset.mem_image.mp hj_mem
    obtain rfl : a = j := f.injective hfa
    exact (mem_neighborFinset _ _ _).mp ha
  let iso1 : cycleGraph c.length ≃g G :=
    { toEquiv := eV
      map_rel_iff' := fun {i j} ↦ (hmap_iff i j).symm }
  refine ⟨iso1.symm.trans ?_⟩
  rw [hlen_eq]

/-- **Brualdi–Solheid lower bound**: every unicyclic graph `G` satisfies
`2 ≤ G.adjSpectralRadius`. -/
theorem two_le_adjSpectralRadius_of_isUnicyclic {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) :
    2 ≤ G.adjSpectralRadius := by
  have hn3 : 3 ≤ Fintype.card V := three_le_card_of_not_isAcyclic hG.not_isAcyclic
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let u : V → ℝ := Function.const V 1
  have hu_ne : u ≠ 0 := Function.ne_iff.mpr ⟨Classical.arbitrary V, one_ne_zero⟩
  refine G.le_adjSpectralRadius_of_dotProduct_mulVec hu_ne ?_
  have huu : u ⬝ᵥ u = (Fintype.card V : ℝ) := by
    simp [u, dotProduct, Finset.sum_const, nsmul_eq_mul]
  have hAu : u ⬝ᵥ (G.adjMatrix ℝ *ᵥ u) = 2 * (Fintype.card V : ℝ) := by
    have hmul : G.adjMatrix ℝ *ᵥ u = G.degreeVec := G.adjMatrix_mulVec_one
    rw [hmul]
    simp only [u, dotProduct, Function.const_apply, one_mul, degreeVec_apply]
    have hsum : (∑ v : V, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    rw [hsum, hG.2]
  rw [huu, hAu]

/-- **Brualdi–Solheid lower-bound equality characterization**: for a unicyclic graph `G` of order
`n`, `G.adjSpectralRadius = 2` holds if and only if `G` is isomorphic to `cycleGraph n`. -/
theorem adjSpectralRadius_eq_two_iff_iso_cycleGraph_of_isUnicyclic {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic) :
    G.adjSpectralRadius = 2 ↔ Nonempty (G ≃g cycleGraph (Fintype.card V)) := by
  have hn3 : 3 ≤ Fintype.card V := three_le_card_of_not_isAcyclic hG.not_isAcyclic
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ e.adjSpectralRadius_eq.trans (adjSpectralRadius_cycleGraph hn3)⟩
  let u : V → ℝ := Function.const V 1
  have huu : u ⬝ᵥ u = (Fintype.card V : ℝ) := by
    simp [u, dotProduct, Finset.sum_const, nsmul_eq_mul]
  have hAu : u ⬝ᵥ (G.adjMatrix ℝ *ᵥ u) = 2 * (Fintype.card V : ℝ) := by
    have hmul : G.adjMatrix ℝ *ᵥ u = G.degreeVec := G.adjMatrix_mulVec_one
    rw [hmul]
    simp only [u, dotProduct, Function.const_apply, one_mul, degreeVec_apply]
    have hsum : (∑ v : V, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    rw [hsum, hG.2]
  have hatt : u ⬝ᵥ (G.adjMatrix ℝ *ᵥ u) =
      (G.isSymm_adjMatrix (α := ℝ)).maxEigenvalue * (u ⬝ᵥ u) := by
    rw [← G.adjSpectralRadius_eq_maxEigenvalue, heq, huu, hAu]
  have heig : G.adjMatrix ℝ *ᵥ u = (2 : ℝ) • u := by
    have h := (G.isSymm_adjMatrix (α := ℝ)).mulVec_eq_maxEigenvalue_smul_of_dotProduct hatt
    rwa [← G.adjSpectralRadius_eq_maxEigenvalue, heq] at h
  have hreg : G.IsRegularOfDegree 2 := fun v ↦ by
    have hv := congrFun heig v
    have hu1 : u = 1 := rfl
    rw [hu1, G.adjMatrix_mulVec_one, G.degreeVec_apply, Pi.smul_apply, smul_eq_mul,
      Pi.one_apply, mul_one] at hv
    exact_mod_cast hv
  exact (exists_iso_cycleGraph_of_connected_of_isRegularOfDegree_two hG.1 hreg).2

/-- Structural characterization of `starPlusEdgeGraph n` ($S_n + e$) among unicyclic graphs: a
unicyclic graph `G` is isomorphic to `starPlusEdgeGraph (Fintype.card V)` if and only if `G` has a
universal vertex (a vertex of degree `Fintype.card V - 1`). -/
theorem isUnicyclic_iso_starPlusEdgeGraph_iff_exists_degree_eq_card_sub_one {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic) :
    Nonempty (G ≃g starPlusEdgeGraph (Fintype.card V)) ↔
      ∃ u : V, G.degree u = Fintype.card V - 1 := by
  classical
  set n := Fintype.card V
  have hn3 : 3 ≤ n := three_le_card_of_not_isAcyclic hG.not_isAcyclic
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨u₀, hu₀⟩ ↦ ?_⟩
  · refine ⟨e.symm ⟨0, by omega⟩, ?_⟩
    rw [e.symm.degree_eq, degree_starPlusEdgeGraph_zero (by omega)]
  · have huniv : G.IsUniversal u₀ := by
      have hcompl : G.neighborFinset u₀ = ({u₀} : Finset V)ᶜ :=
        Finset.eq_of_subset_of_card_le
          (fun w hw ↦ Finset.mem_compl.mpr (Finset.notMem_singleton.mpr
            (G.ne_of_adj ((G.mem_neighborFinset u₀ w).mp hw)).symm))
          (by rw [Finset.card_compl, Finset.card_singleton, card_neighborFinset_eq_degree, hu₀])
      intro w hwu
      exact (G.mem_neighborFinset u₀ w).mp
        (hcompl ▸ Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hwu.symm))
    have hstar_le : starGraph u₀ ≤ G := starGraph_le_iff.mpr huniv
    have hcard_star : (starGraph u₀).edgeFinset.card = n - 1 :=
      card_edgeFinset_starGraph u₀
    have hsub_edges : (starGraph u₀).edgeFinset ⊆ G.edgeFinset :=
      edgeFinset_mono hstar_le
    have hsdiff_card : (G.edgeFinset \ (starGraph u₀).edgeFinset).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub_edges, hG.2, hcard_star]
      omega
    obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hsdiff_card
    have he₀_mem : e₀ ∈ G.edgeFinset \ (starGraph u₀).edgeFinset :=
      he₀ ▸ Finset.mem_singleton_self _
    obtain ⟨he₀G, he₀_nstar⟩ := Finset.mem_sdiff.mp he₀_mem
    induction e₀ using Sym2.ind with
    | _ v₁ v₂ =>
      have hv12_adj : G.Adj v₁ v₂ := G.mem_edgeFinset.mp he₀G
      have hv12_ne : v₁ ≠ v₂ := G.ne_of_adj hv12_adj
      have hnstar_adj : ¬ (starGraph u₀).Adj v₁ v₂ := fun h ↦
        he₀_nstar ((starGraph u₀).mem_edgeFinset.mpr h)
      have hv₁_ne : v₁ ≠ u₀ := fun h ↦ hnstar_adj (by rw [starGraph_adj]; exact ⟨hv12_ne, Or.inl h⟩)
      have hv₂_ne : v₂ ≠ u₀ := fun h ↦ hnstar_adj (by rw [starGraph_adj]; exact ⟨hv12_ne, Or.inr h⟩)
      let S3 : Finset V := {u₀, v₁, v₂}
      have hcard_S3 : S3.card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hv₁_ne.symm, hv₂_ne.symm]),
          Finset.card_pair hv12_ne]
      have hcard_compl : S3ᶜ.card = n - 3 := by
        rw [Finset.card_compl, hcard_S3]
      let eRest : {x : V // x ∈ S3ᶜ} ≃ Fin (n - 3) :=
        Fintype.equivOfCardEq (by rw [Fintype.card_coe, hcard_compl, Fintype.card_fin])
      let toFin : V → Fin n := fun x ↦
        if hx0 : x = u₀ then ⟨0, by omega⟩
        else if hx1 : x = v₁ then ⟨1, by omega⟩
        else if hx2 : x = v₂ then ⟨2, by omega⟩
        else
          have hx : x ∈ S3ᶜ := by
            simp only [S3, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
            tauto
          ⟨(eRest ⟨x, hx⟩).val + 3, by have := (eRest ⟨x, hx⟩).isLt; have := hn3; omega⟩
      let fromFin : Fin n → V := fun i ↦
        if hi0 : i.val = 0 then u₀
        else if hi1 : i.val = 1 then v₁
        else if hi2 : i.val = 2 then v₂
        else (eRest.symm ⟨i.val - 3, by have := i.isLt; have := hn3; omega⟩).val
      have hleft : Function.LeftInverse fromFin toFin := fun x ↦ by
        by_cases hx0 : x = u₀
        · subst hx0; simp [toFin, fromFin]
        · by_cases hx1 : x = v₁
          · subst hx1; simp [toFin, fromFin, hv₁_ne]
          · by_cases hx2 : x = v₂
            · subst hx2; simp [toFin, fromFin, hv₂_ne, hv12_ne.symm]
            · have hxS : x ∈ S3ᶜ := by
                simp [S3, hx0, hx1, hx2]
              simp only [toFin, hx0, hx1, hx2, ↓reduceDIte, fromFin]
              have hgt0 : (eRest ⟨x, hxS⟩).val + 3 ≠ 0 := by omega
              have hgt1 : (eRest ⟨x, hxS⟩).val + 3 ≠ 1 := by omega
              have hgt2 : (eRest ⟨x, hxS⟩).val + 3 ≠ 2 := by omega
              simp only [hgt0, hgt1, hgt2, ↓reduceDIte, Nat.add_sub_cancel]
              exact congrArg Subtype.val (eRest.symm_apply_apply ⟨x, hxS⟩)
      have hright : Function.RightInverse fromFin toFin := fun i ↦ by
        rcases i with ⟨k, hk⟩
        by_cases hk0 : k = 0
        · subst hk0; simp [fromFin, toFin]
        · by_cases hk1 : k = 1
          · subst hk1; simp [fromFin, toFin, hv₁_ne]
          · by_cases hk2 : k = 2
            · subst hk2; simp [fromFin, toFin, hv₂_ne, hv12_ne.symm]
            · simp only [fromFin, hk0, hk1, hk2, ↓reduceDIte]
              set y := eRest.symm ⟨k - 3, by omega⟩
              have hyS : y.val ∈ S3ᶜ := y.2
              have hy0 : y.val ≠ u₀ := by simp [S3] at hyS; tauto
              have hy1 : y.val ≠ v₁ := by simp [S3] at hyS; tauto
              have hy2 : y.val ≠ v₂ := by simp [S3] at hyS; tauto
              simp only [toFin, hy0, hy1, hy2, ↓reduceDIte]
              ext
              have heq : (eRest y).val = k - 3 :=
                congrArg Fin.val (eRest.apply_symm_apply ⟨k - 3, by omega⟩)
              change (eRest y).val + 3 = k
              omega
      have hG_edges : ∀ a b : V,
          G.Adj a b ↔ a ≠ b ∧ (a = u₀ ∨ b = u₀ ∨ (a = v₁ ∧ b = v₂) ∨ (a = v₂ ∧ b = v₁)) := by
        intro a b
        refine ⟨fun hab ↦ ⟨G.ne_of_adj hab, ?_⟩, fun ⟨hne, hor⟩ ↦ ?_⟩
        · by_cases hstar : (starGraph u₀).Adj a b
          · rw [starGraph_adj] at hstar
            exact hstar.2.elim Or.inl (Or.inr ∘ Or.inl)
          · have hmem_sdiff : s(a, b) ∈ G.edgeFinset \ (starGraph u₀).edgeFinset :=
              Finset.mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr hab,
                fun hm ↦ hstar ((starGraph u₀).mem_edgeFinset.mp hm)⟩
            rw [he₀, Finset.mem_singleton, Sym2.eq_iff] at hmem_sdiff
            exact Or.inr (Or.inr hmem_sdiff)
        · rcases hor with rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact huniv hne
          · exact (huniv hne.symm).symm
          · exact hv12_adj
          · exact hv12_adj.symm
      refine ⟨{
        toFun := toFin
        invFun := fromFin
        left_inv := hleft
        right_inv := hright
        map_rel_iff' := fun {a b} ↦ by
          have hinj : Function.Injective toFin := hleft.injective
          rw [starPlusEdgeGraph_adj, Equiv.coe_fn_mk, hG_edges, hinj.ne_iff]
          have h0 : ∀ z : V, (toFin z).val = 0 ↔ z = u₀ := fun z ↦ by
            by_cases hz0 : z = u₀
            · subst hz0; simp [toFin]
            · by_cases hz1 : z = v₁
              · subst hz1; simp [toFin, hv₁_ne]
              · by_cases hz2 : z = v₂
                · subst hz2; simp [toFin, hv₂_ne, hv12_ne.symm]
                · simp [toFin, hz0, hz1, hz2]
          have h1 : ∀ z : V, (toFin z).val = 1 ↔ z = v₁ := fun z ↦ by
            by_cases hz0 : z = u₀
            · subst hz0; simp [toFin, hv₁_ne.symm]
            · by_cases hz1 : z = v₁
              · subst hz1; simp [toFin, hv₁_ne]
              · by_cases hz2 : z = v₂
                · subst hz2; simp [toFin, hv₂_ne, hv12_ne.symm]
                · simp only [toFin, hz0, hz1, hz2, ↓reduceDIte]
                  exact ⟨fun h ↦ by omega, False.elim⟩
          have h2 : ∀ z : V, (toFin z).val = 2 ↔ z = v₂ := fun z ↦ by
            by_cases hz0 : z = u₀
            · subst hz0; simp [toFin, hv₂_ne.symm]
            · by_cases hz1 : z = v₁
              · subst hz1; simp [toFin, hv₁_ne, hv12_ne]
              · by_cases hz2 : z = v₂
                · subst hz2; simp [toFin, hv₂_ne, hv12_ne.symm]
                · simp only [toFin, hz0, hz1, hz2, ↓reduceDIte]
                  exact ⟨fun h ↦ by omega, False.elim⟩
          simp only [h0, h1, h2]
      }⟩

private lemma isUnicyclic_congr {V : Type*} [Fintype V] {K : SimpleGraph V}
    (d₁ d₂ : DecidableRel K.Adj) :
    @IsUnicyclic V _ K d₁ ↔ @IsUnicyclic V _ K d₂ := by
  have hd : d₁ = d₂ := Subsingleton.elim d₁ d₂
  subst hd
  rfl

private lemma exists_StrictIncrease_of_isUnicyclic_of_max_degree_lt {n : ℕ} (hn3 : 3 ≤ n)
    {H : SimpleGraph (Fin n)} [DecidableRel H.Adj] (hH : H.IsUnicyclic)
    (hdeg : ∀ u : Fin n, H.degree u < n - 1) :
    ∃ (H' : SimpleGraph (Fin n)) (_ : DecidableRel H'.Adj),
      H'.IsUnicyclic ∧ H.adjSpectralRadius < H'.adjSpectralRadius := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨x, hx_pos, -, hx_eig⟩ := hH.1.exists_pos_unit_eigenvector_adjSpectralRadius
  obtain ⟨u, -, hu_max⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  have hlt_deg : (H.neighborFinset u).card < (({u} : Finset (Fin n))ᶜ).card := by
    rw [card_neighborFinset_eq_degree, Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
    exact hdeg u
  obtain ⟨z, hz_compl, hz_nnbr⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_deg
  have hzu : z ≠ u := Finset.notMem_singleton.mp (Finset.mem_compl.mp hz_compl)
  obtain ⟨p⟩ := hH.1 u z
  have hex_edge : ∃ v w : Fin n, H.Adj u v ∧ H.Adj v w ∧ w ≠ u ∧ ¬ H.Adj u w := by
    let rec hstep : ∀ {a b : Fin n}, H.Walk a b → (a = u ∨ H.Adj u a) → b ≠ u → ¬ H.Adj u b →
        ∃ v w : Fin n, H.Adj u v ∧ H.Adj v w ∧ w ≠ u ∧ ¬ H.Adj u w
      | _, _, .nil, ha, hbu, hnub => by
          rcases ha with rfl | hua
          · exact absurd rfl hbu
          · exact absurd hua hnub
      | a, _, .cons (v := c) hac q, ha, hbu, hnub => by
          by_cases hcu : c = u
          · exact hstep q (Or.inl hcu) hbu hnub
          · by_cases huc : H.Adj u c
            · exact hstep q (Or.inr huc) hbu hnub
            · rcases ha with rfl | hua
              · exact absurd hac huc
              · exact ⟨a, c, hua, hac, hcu, huc⟩
    exact hstep p (Or.inl rfl) hzu fun huz ↦ hz_nnbr ((H.mem_neighborFinset u z).mpr huz)
  obtain ⟨v, w, huv, hvw, hwu, hnuw⟩ := hex_edge
  let H' : SimpleGraph (Fin n) := H.rotateEdges u v {w}
  have hS_sub : ({w} : Set (Fin n)) ⊆ H.neighborSet v \ insert u (H.neighborSet u) := by
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨hvw, fun h ↦ h.elim hwu hnuw⟩
  have hlt_spec : H.adjSpectralRadius < H'.adjSpectralRadius :=
    adjSpectralRadius_lt_rotateEdges hx_pos hx_eig
      (hu_max v (Finset.mem_univ v)) hS_sub (Set.singleton_nonempty w)
  have hcard_H' : H'.edgeFinset.card = Fintype.card (Fin n) :=
    (H.rotateEdges_card_edgeFinset u v {w}).trans hH.2
  have hconn_H' : H'.Connected := by
    have hadj_uw : H'.Adj u w := by
      rw [rotateEdges_adj]
      exact Or.inr (Or.inl ⟨rfl, rfl, hvw, hwu, hnuw⟩)
    have hadj_uv : H'.Adj u v := by
      rw [rotateEdges_adj]
      refine Or.inl ⟨huv, ?_⟩
      rintro (⟨huv_eq, _, hvv, _, _⟩ | ⟨_, hwu_eq, _, _, _⟩)
      · exact H.loopless.irrefl v hvv
      · rw [Set.mem_singleton_iff] at hwu_eq
        exact hwu hwu_eq.symm
    have hreach : ∀ a b : Fin n, H.Walk a b → H'.Reachable a b := by
      intro a b q
      induction q with
      | nil => exact .refl _
      | @cons a c b hac q ih =>
        have hstep' : H'.Reachable a c := by
          by_cases hkeep : H'.Adj a c
          · exact hkeep.reachable
          · rw [rotateEdges_adj] at hkeep
            push Not at hkeep
            have hdel := hkeep.1 hac
            rcases hdel with ⟨rfl, hcw, _, _, _⟩ | ⟨rfl, haw, _, _, _⟩
            · rw [Set.mem_singleton_iff] at hcw; subst hcw
              exact hadj_uv.symm.reachable.trans hadj_uw.reachable
            · rw [Set.mem_singleton_iff] at haw; subst haw
              exact hadj_uw.symm.reachable.trans hadj_uv.reachable
        exact hstep'.trans ih
    exact ⟨fun a b ↦ hreach a b (hH.1 a b).some⟩
  exact ⟨H', inferInstance, ⟨hconn_H', hcard_H'⟩, hlt_spec⟩

/-- **Brualdi–Solheid upper bound**: every unicyclic graph `G` of order `n` satisfies
`G.adjSpectralRadius ≤ (starPlusEdgeGraph n).adjSpectralRadius`. -/
theorem adjSpectralRadius_le_starPlusEdgeGraph_of_isUnicyclic {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic) :
    G.adjSpectralRadius ≤ (starPlusEdgeGraph (Fintype.card V)).adjSpectralRadius := by
  classical
  set n := Fintype.card V
  have hn3 : 3 ≤ n := three_le_card_of_not_isAcyclic hG.not_isAcyclic
  obtain ⟨eFin⟩ := Fintype.truncEquivFin V
  obtain ⟨G₀, ⟨isoG⟩⟩ : ∃ G₀ : SimpleGraph (Fin n), Nonempty (G ≃g G₀) :=
    ⟨G.map eFin.toEmbedding, ⟨Iso.map eFin G⟩⟩
  have hG₀ : G₀.IsUnicyclic := isoG.isUnicyclic_iff.mp hG
  let U : Finset (SimpleGraph (Fin n)) := Finset.univ.filter fun H ↦ H.IsUnicyclic
  have hG₀_mem : G₀ ∈ U := by
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hG₀
  obtain ⟨Hmax, hHmax_mem, hHmax_ge⟩ :=
    Finset.exists_max_image U (fun H ↦ H.adjSpectralRadius) ⟨G₀, hG₀_mem⟩
  have hHmax_uni : Hmax.IsUnicyclic := (Finset.mem_filter.mp hHmax_mem).2
  have hex_deg : ∃ u : Fin n, Hmax.degree u = n - 1 := by
    by_contra hnot
    push Not at hnot
    have hlt_all : ∀ u : Fin n, Hmax.degree u < n - 1 := fun u ↦ by
      have hle : Hmax.degree u ≤ n - 1 := by
        have := Hmax.degree_lt_card_verts u
        rw [Fintype.card_fin] at this
        omega
      exact lt_of_le_of_ne hle (hnot u)
    obtain ⟨H', hdecH', hH'_uni, hlt⟩ :=
      exists_StrictIncrease_of_isUnicyclic_of_max_degree_lt hn3 hHmax_uni hlt_all
    let dCl : DecidableRel H'.Adj := fun a b ↦ Classical.propDecidable (H'.Adj a b)
    have hH'_uni' : @IsUnicyclic (Fin n) _ H' dCl := (isUnicyclic_congr hdecH' dCl).mp hH'_uni
    have hlt' : Hmax.adjSpectralRadius < @adjSpectralRadius (Fin n) _ H' dCl :=
      hlt.trans_eq (adjSpectralRadius_congr hdecH' dCl)
    have hH'_mem : H' ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ H', hH'_uni'⟩
    have hH'_le_Hmax : @adjSpectralRadius (Fin n) _ H' dCl ≤ Hmax.adjSpectralRadius :=
      hHmax_ge H' hH'_mem
    exact not_le_of_gt hlt' hH'_le_Hmax
  obtain ⟨isoStar⟩ :=
    (isUnicyclic_iso_starPlusEdgeGraph_iff_exists_degree_eq_card_sub_one hHmax_uni).mpr
      (by simpa [Fintype.card_fin] using hex_deg)
  have hiso_spec :
      Hmax.adjSpectralRadius = (starPlusEdgeGraph (Fintype.card (Fin n))).adjSpectralRadius :=
    isoStar.adjSpectralRadius_eq
  have hstar_congr :
      (starPlusEdgeGraph (Fintype.card (Fin n))).adjSpectralRadius =
        (starPlusEdgeGraph (Fintype.card V)).adjSpectralRadius := by
    rw [Fintype.card_fin]
  calc G.adjSpectralRadius
      = G₀.adjSpectralRadius := isoG.adjSpectralRadius_eq
    _ ≤ Hmax.adjSpectralRadius := hHmax_ge G₀ hG₀_mem
    _ = (starPlusEdgeGraph (Fintype.card (Fin n))).adjSpectralRadius := hiso_spec
    _ = (starPlusEdgeGraph (Fintype.card V)).adjSpectralRadius := hstar_congr

/-- **Brualdi–Solheid upper-bound equality characterization**: for a unicyclic graph `G` of order
`n`, `G.adjSpectralRadius = (starPlusEdgeGraph n).adjSpectralRadius` holds if and only if `G` is
isomorphic to `starPlusEdgeGraph n`. -/
theorem adjSpectralRadius_eq_starPlusEdgeGraph_iff_iso_of_isUnicyclic {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic) :
    G.adjSpectralRadius = (starPlusEdgeGraph (Fintype.card V)).adjSpectralRadius ↔
      Nonempty (G ≃g starPlusEdgeGraph (Fintype.card V)) := by
  classical
  set n := Fintype.card V
  have hn3 : 3 ≤ n := three_le_card_of_not_isAcyclic hG.not_isAcyclic
  refine ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ e.adjSpectralRadius_eq⟩
  rw [isUnicyclic_iso_starPlusEdgeGraph_iff_exists_degree_eq_card_sub_one hG]
  by_contra hnot
  push Not at hnot
  obtain ⟨eFin⟩ := Fintype.truncEquivFin V
  obtain ⟨G₀, ⟨isoG⟩⟩ : ∃ G₀ : SimpleGraph (Fin n), Nonempty (G ≃g G₀) :=
    ⟨G.map eFin.toEmbedding, ⟨Iso.map eFin G⟩⟩
  have hG₀ : G₀.IsUnicyclic := isoG.isUnicyclic_iff.mp hG
  have hdeg₀ : ∀ u : Fin n, G₀.degree u < n - 1 := fun u ↦ by
    have hle : G₀.degree u ≤ n - 1 := by
      have := G₀.degree_lt_card_verts u
      rw [Fintype.card_fin] at this
      omega
    refine lt_of_le_of_ne hle fun heq_deg ↦ hnot (isoG.symm u) ?_
    rw [isoG.symm.degree_eq u]
    exact heq_deg
  obtain ⟨H', hdecH', hH'_uni, hlt⟩ :=
    exists_StrictIncrease_of_isUnicyclic_of_max_degree_lt hn3 hG₀ hdeg₀
  have hH'_le :
      @adjSpectralRadius (Fin n) _ H' hdecH' ≤
        (starPlusEdgeGraph (Fintype.card (Fin n))).adjSpectralRadius :=
    @adjSpectralRadius_le_starPlusEdgeGraph_of_isUnicyclic (Fin n) _ H' hdecH' hH'_uni
  have hstar_eq :
      (starPlusEdgeGraph (Fintype.card (Fin n))).adjSpectralRadius =
        (starPlusEdgeGraph (Fintype.card V)).adjSpectralRadius := by
    rw [Fintype.card_fin]
  have hG_eq : G.adjSpectralRadius = G₀.adjSpectralRadius := isoG.adjSpectralRadius_eq
  have hlt_strict :
      (starPlusEdgeGraph (Fintype.card V)).adjSpectralRadius <
        (starPlusEdgeGraph (Fintype.card V)).adjSpectralRadius :=
    calc (starPlusEdgeGraph (Fintype.card V)).adjSpectralRadius
        = G.adjSpectralRadius := heq.symm
      _ = G₀.adjSpectralRadius := hG_eq
      _ < @adjSpectralRadius (Fin n) _ H' hdecH' := hlt
      _ ≤ (starPlusEdgeGraph (Fintype.card (Fin n))).adjSpectralRadius := hH'_le
      _ = (starPlusEdgeGraph (Fintype.card V)).adjSpectralRadius := hstar_eq
  exact lt_irrefl _ hlt_strict

/-- **Combined Brualdi–Solheid extremal characterization for unicyclic graphs**: every unicyclic
graph `G` of order `n` satisfies
`2 = (cycleGraph n).adjSpectralRadius ≤ G.adjSpectralRadius ≤`
`(starPlusEdgeGraph n).adjSpectralRadius`,
with lower equality iff `G ≅ cycleGraph n` and upper equality iff `G ≅ starPlusEdgeGraph n`. -/
theorem adjSpectralRadius_bounds_of_isUnicyclic {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) :
    (cycleGraph (Fintype.card V)).adjSpectralRadius = 2 ∧
      2 ≤ G.adjSpectralRadius ∧
      G.adjSpectralRadius ≤ (starPlusEdgeGraph (Fintype.card V)).adjSpectralRadius ∧
      (G.adjSpectralRadius = 2 ↔ Nonempty (G ≃g cycleGraph (Fintype.card V))) ∧
      (G.adjSpectralRadius = (starPlusEdgeGraph (Fintype.card V)).adjSpectralRadius ↔
        Nonempty (G ≃g starPlusEdgeGraph (Fintype.card V))) :=
  ⟨adjSpectralRadius_cycleGraph (three_le_card_of_not_isAcyclic hG.not_isAcyclic),
    two_le_adjSpectralRadius_of_isUnicyclic hG,
    adjSpectralRadius_le_starPlusEdgeGraph_of_isUnicyclic hG,
    adjSpectralRadius_eq_two_iff_iso_cycleGraph_of_isUnicyclic hG,
    adjSpectralRadius_eq_starPlusEdgeGraph_iff_iso_of_isUnicyclic hG⟩

end BrualdiSolheid

/-! ### 4. Characteristic Polynomial of Path Graphs $\Phi(P_n; \lambda)$ (Lemma 2.6) -/

section PathCharpoly

/-- Exact polynomial-root Binet identity for the monic adjacency characteristic polynomial
$\Phi(P_n; \lambda) = \det(\lambda I - A(P_n))$ over any commutative ring `R`: whenever
$x_1 + x_2 = \lambda$ and $x_1 x_2 = 1$ (the Vieta relations of $x^2 - \lambda x + 1 = 0$),
$$(x_1 - x_2) \Phi(P_n; \lambda) = x_1^{n + 1} - x_2^{n + 1}.$$ -/
theorem eval_charpoly_adjMatrix_pathGraph_eq_sub_pow {R : Type*} [CommRing R] (n : ℕ)
    {lam x₁ x₂ : R} (hsum : x₁ + x₂ = lam) (hprod : x₁ * x₂ = 1) :
    (x₁ - x₂) * ((pathGraph n).adjMatrix R).charpoly.eval lam =
      x₁ ^ (n + 1) - x₂ ^ (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    have h0 : ((pathGraph 0).adjMatrix R).charpoly = 1 := charpoly_adjMatrix_pathGraph_zero R
    rw [h0]
    simp
  | one =>
    have h1 : ((pathGraph 1).adjMatrix R).charpoly = Polynomial.X := by
      rw [charpoly_adjMatrix_pathGraph_eq_chebyshev_S]
      simp
    rw [h1, Polynomial.eval_X, ← hsum]
    ring
  | more k ih0 ih1 =>
    rw [charpoly_adjMatrix_pathGraph_add_two, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_X]
    calc (x₁ - x₂) * (lam * ((pathGraph (k + 1)).adjMatrix R).charpoly.eval lam -
            ((pathGraph k).adjMatrix R).charpoly.eval lam)
        = (x₁ + x₂) * ((x₁ - x₂) * ((pathGraph (k + 1)).adjMatrix R).charpoly.eval lam) -
            (x₁ * x₂) * ((x₁ - x₂) * ((pathGraph k).adjMatrix R).charpoly.eval lam) := by
            rw [hsum, hprod]; ring
      _ = (x₁ + x₂) * (x₁ ^ (k + 2) - x₂ ^ (k + 2)) -
            (x₁ * x₂) * (x₁ ^ (k + 1) - x₂ ^ (k + 1)) := by rw [ih1, ih0]
      _ = x₁ ^ (k + 3) - x₂ ^ (k + 3) := by ring

/-- Closed-form quotient Binet identity for $\Phi(P_n; \lambda) = \det(\lambda I - A(P_n))$ over
any field `K` of characteristic zero (in particular `ℂ` for all $\lambda \ne \pm 2$): for any
nonzero square root $s \in K$ satisfying $s^2 = \lambda^2 - 4$, the quadratic roots
$x_1 = (\lambda + s) / 2$ and $x_2 = (\lambda - s) / 2$ satisfy $x^2 - \lambda x + 1 = 0$ and
$$\Phi(P_n; \lambda) = \frac{x_1^{n + 1} - x_2^{n + 1}}{s}.$$ -/
theorem eval_charpoly_adjMatrix_pathGraph_eq_div {K : Type*} [Field K] [CharZero K] (n : ℕ)
    {lam s : K} (hs : s ^ 2 = lam ^ 2 - 4) (hs0 : s ≠ 0) :
    let x₁ := (lam + s) / 2
    let x₂ := (lam - s) / 2
    x₁ ^ 2 - lam * x₁ + 1 = 0 ∧
      x₂ ^ 2 - lam * x₂ + 1 = 0 ∧
      ((pathGraph n).adjMatrix K).charpoly.eval lam = (x₁ ^ (n + 1) - x₂ ^ (n + 1)) / s := by
  intro x₁ x₂
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have h4 : (4 : K) ≠ 0 := by norm_num
  have hsum : x₁ + x₂ = lam := by
    dsimp [x₁, x₂]; field_simp [h2]; ring
  have hdiff : x₁ - x₂ = s := by
    dsimp [x₁, x₂]; field_simp [h2]; ring
  have hprod : x₁ * x₂ = 1 := by
    dsimp [x₁, x₂]
    apply mul_right_cancel₀ h4
    calc (lam + s) / 2 * ((lam - s) / 2) * 4
        = lam ^ 2 - s ^ 2 := by field_simp [h2]; ring
      _ = 1 * 4 := by rw [hs]; ring
  have hroot1 : x₁ ^ 2 - lam * x₁ + 1 = 0 := by
    dsimp [x₁]
    apply mul_right_cancel₀ h4
    calc (((lam + s) / 2) ^ 2 - lam * ((lam + s) / 2) + 1) * 4
        = s ^ 2 - (lam ^ 2 - 4) := by field_simp [h2]; ring
      _ = 0 * 4 := by rw [hs]; ring
  have hroot2 : x₂ ^ 2 - lam * x₂ + 1 = 0 := by
    dsimp [x₂]
    apply mul_right_cancel₀ h4
    calc (((lam - s) / 2) ^ 2 - lam * ((lam - s) / 2) + 1) * 4
        = s ^ 2 - (lam ^ 2 - 4) := by field_simp [h2]; ring
      _ = 0 * 4 := by rw [hs]; ring
  refine ⟨hroot1, hroot2, ?_⟩
  have hbinet := eval_charpoly_adjMatrix_pathGraph_eq_sub_pow n hsum hprod
  rw [hdiff, mul_comm] at hbinet
  exact eq_div_of_mul_eq hs0 hbinet

/-- Closed-form real evaluation of $\Phi(P_n; \lambda) = \det(\lambda I - A(P_n))$ in the real-root
regime $|\lambda| > 2$ ($\lambda^2 - 4 > 0$):
$$\Phi(P_n; \lambda) = \frac{1}{\sqrt{\lambda^2 - 4}} (x_1^{n + 1} - x_2^{n + 1}),$$
where $x_1 = \frac{1}{2}(\lambda + \sqrt{\lambda^2 - 4})$ and
$x_2 = \frac{1}{2}(\lambda - \sqrt{\lambda^2 - 4})$ satisfy $x^2 - \lambda x + 1 = 0$. -/
theorem eval_charpoly_adjMatrix_pathGraph_of_two_lt_abs (n : ℕ) {lam : ℝ} (hlam : 2 < |lam|) :
    let s := Real.sqrt (lam ^ 2 - 4)
    let x₁ := (lam + s) / 2
    let x₂ := (lam - s) / 2
    x₁ ^ 2 - lam * x₁ + 1 = 0 ∧
      x₂ ^ 2 - lam * x₂ + 1 = 0 ∧
      ((pathGraph n).adjMatrix ℝ).charpoly.eval lam = (x₁ ^ (n + 1) - x₂ ^ (n + 1)) / s := by
  have hdisc : 0 < lam ^ 2 - 4 := by
    have hsq : 4 < |lam| ^ 2 := by nlinarith
    rw [sq_abs] at hsq
    linarith
  exact eval_charpoly_adjMatrix_pathGraph_eq_div n (Real.sq_sqrt hdisc.le)
    (Real.sqrt_pos.mpr hdisc).ne'

end PathCharpoly

/-! ### 5. Zheng–Tian–Cui Upper Bound on $\rho_{ag}(G)$ and Isolated-Vertex Sharpness (Lemma 2.7) -/

section ZhengTianCui

/-- The Zheng–Tian–Cui upper-bound expression
$\frac{1}{2}\left(\sqrt{n - 1} + \frac{1}{\sqrt{n - 1}}\right)\sqrt{2m - n + 1}$ for a graph of
order $n$ and size $m$. -/
noncomputable def zhengTianCuiBound (n m : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (Real.sqrt ((n : ℝ) - 1) + 1 / Real.sqrt ((n : ℝ) - 1)) *
    Real.sqrt (2 * (m : ℝ) - (n : ℝ) + 1)

/-- Definitional unfolding of `zhengTianCuiBound`. -/
theorem zhengTianCuiBound_def (n m : ℕ) :
    zhengTianCuiBound n m =
      (1 / 2 : ℝ) * (Real.sqrt ((n : ℝ) - 1) + 1 / Real.sqrt ((n : ℝ) - 1)) *
        Real.sqrt (2 * (m : ℝ) - (n : ℝ) + 1) := rfl

private lemma agWeight_le_max_degree_bound {n d₁ d₂ : ℕ} (hn : 2 ≤ n)
    (hd₁ : 1 ≤ d₁) (hd₁_ub : d₁ ≤ n - 1) (hd₂ : 1 ≤ d₂) (hd₂_ub : d₂ ≤ n - 1) :
    agWeight (d₁ : ℝ) (d₂ : ℝ) ≤
      (1 / 2 : ℝ) * (Real.sqrt ((n : ℝ) - 1) + 1 / Real.sqrt ((n : ℝ) - 1)) ∧
      (agWeight (d₁ : ℝ) (d₂ : ℝ) =
        (1 / 2 : ℝ) * (Real.sqrt ((n : ℝ) - 1) + 1 / Real.sqrt ((n : ℝ) - 1)) ↔
          (d₁ = 1 ∧ d₂ = n - 1) ∨ (d₁ = n - 1 ∧ d₂ = 1)) := by
  set x : ℝ := (d₁ : ℝ)
  set y : ℝ := (d₂ : ℝ)
  set M : ℝ := (n : ℝ) - 1
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast hd₁
  have hy1 : 1 ≤ y := by dsimp [y]; exact_mod_cast hd₂
  have hxM : x ≤ M := by
    have : (d₁ : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hd₁_ub
    rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at this
  have hyM : y ≤ M := by
    have : (d₂ : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hd₂_ub
    rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at this
  have hM1 : 1 ≤ M := by
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp [M]; linarith
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := by linarith
  have hM_pos : 0 < M := by linarith
  have hsM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
  have hsxy_pos : 0 < Real.sqrt (x * y) := Real.sqrt_pos.mpr (mul_pos hx_pos hy_pos)
  have hrhs_eq :
      (1 / 2 : ℝ) * (Real.sqrt M + 1 / Real.sqrt M) = (M + 1) / (2 * Real.sqrt M) := by
    field_simp [hsM_pos.ne']
    rw [Real.sq_sqrt hM_pos.le]
  have hfactor :
      (M + 1) ^ 2 * (x * y) - M * (x + y) ^ 2 = (M * x - y) * (M * y - x) := by ring
  have hprod_nonneg : 0 ≤ (M * x - y) * (M * y - x) :=
    mul_nonneg (by nlinarith) (by nlinarith)
  have hle : agWeight x y ≤ (1 / 2 : ℝ) * (Real.sqrt M + 1 / Real.sqrt M) := by
    rw [hrhs_eq, agWeight_def]
    have hsq_le : ((x + y) / (2 * Real.sqrt (x * y))) ^ 2 ≤
        ((M + 1) / (2 * Real.sqrt M)) ^ 2 := by
      rw [div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_pos hx_pos hy_pos).le,
        Real.sq_sqrt hM_pos.le, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hfactor, hprod_nonneg]
    exact le_of_sq_le_sq hsq_le (by positivity)
  refine ⟨hle, ?_⟩
  rw [hrhs_eq, agWeight_def]
  constructor
  · intro heq
    have hsq_eq : ((x + y) / (2 * Real.sqrt (x * y))) ^ 2 =
        ((M + 1) / (2 * Real.sqrt M)) ^ 2 := congrArg (· ^ 2) heq
    rw [div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_pos hx_pos hy_pos).le,
      Real.sq_sqrt hM_pos.le, div_eq_div_iff (by positivity) (by positivity)] at hsq_eq
    have hzero : (M * x - y) * (M * y - x) = 0 := by nlinarith [hfactor, hsq_eq]
    rcases mul_eq_zero.mp hzero with h1 | h2
    · left
      have hx_eq_1 : x = 1 ∧ y = M := by
        by_cases hM_eq_1 : M = 1
        · exact ⟨by linarith, by linarith⟩
        · have hM_gt : 1 < M := lt_of_le_of_ne hM1 (Ne.symm hM_eq_1)
          exact ⟨by nlinarith, by nlinarith⟩
      have hd₁_eq : d₁ = 1 := by
        have h : (d₁ : ℝ) = (1 : ℕ) := by simpa [x] using hx_eq_1.1
        exact Nat.cast_injective h
      have hd₂_eq : d₂ = n - 1 := by
        have : (d₂ : ℝ) = ((n - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; exact hx_eq_1.2
        exact Nat.cast_injective this
      exact ⟨hd₁_eq, hd₂_eq⟩
    · right
      have hy_eq_1 : y = 1 ∧ x = M := by
        by_cases hM_eq_1 : M = 1
        · exact ⟨by linarith, by linarith⟩
        · have hM_gt : 1 < M := lt_of_le_of_ne hM1 (Ne.symm hM_eq_1)
          exact ⟨by nlinarith, by nlinarith⟩
      have hd₂_eq : d₂ = 1 := by
        have h : (d₂ : ℝ) = (1 : ℕ) := by simpa [y] using hy_eq_1.1
        exact Nat.cast_injective h
      have hd₁_eq : d₁ = n - 1 := by
        have : (d₁ : ℝ) = ((n - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; exact hy_eq_1.2
        exact Nat.cast_injective this
      exact ⟨hd₁_eq, hd₂_eq⟩
  · intro hor
    have hprod_zero : (M * x - y) * (M * y - x) = 0 := by
      rcases hor with ⟨rfl, hd₂_eq⟩ | ⟨hd₁_eq, rfl⟩
      · have hx_eq : x = 1 := by simp [x]
        have hy_eq : y = M := by
          dsimp [y, M]; rw [hd₂_eq, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        rw [hx_eq, hy_eq]; ring
      · have hx_eq : x = M := by
          dsimp [x, M]; rw [hd₁_eq, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        have hy_eq : y = 1 := by simp [y]
        rw [hx_eq, hy_eq]; ring
    have hsq_eq : ((x + y) / (2 * Real.sqrt (x * y))) ^ 2 =
        ((M + 1) / (2 * Real.sqrt M)) ^ 2 := by
      rw [div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_pos hx_pos hy_pos).le,
        Real.sq_sqrt hM_pos.le, div_eq_div_iff (by positivity) (by positivity)]
      nlinarith [hfactor, hprod_zero]
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq_eq

/-- For any finite simple graph `G` with no isolated vertices (`∀ v, 1 ≤ G.degree v`),
`G.adjSpectralRadius ≤ √(2 |E(G)| - |V| + 1)`. -/
theorem adjSpectralRadius_le_sqrt_two_mul_card_edges_sub {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v : V, 1 ≤ G.degree v) :
    G.adjSpectralRadius ≤ Real.sqrt (2 * (G.edgeFinset.card : ℝ) - (Fintype.card V : ℝ) + 1) := by
  have hsq := G.adjSpectralRadius_sq_sub_le_of_forall_le_degree hdeg
  simp only [Nat.cast_one, sub_self, zero_mul, sub_zero, mul_one] at hsq
  have hsub : 2 * (G.edgeFinset.card : ℝ) - ((Fintype.card V : ℝ) - 1) =
      2 * (G.edgeFinset.card : ℝ) - (Fintype.card V : ℝ) + 1 := by ring
  rw [hsub] at hsq
  exact Real.le_sqrt_of_sq_le hsq

/-- **Zheng–Tian–Cui upper bound on $\rho_{ag}(G)$** (repaired statement with the standing
no-isolated-vertices hypothesis `∀ v, 1 ≤ G.degree v` from Zheng, Tian, and Cui): for any finite
simple graph `G` of order `n ≥ 2` and size `m = G.edgeFinset.card` with no isolated vertices,
$$\rho_{ag}(G) \le
  \frac{1}{2}\left(\sqrt{n - 1} + \frac{1}{\sqrt{n - 1}}\right)\sqrt{2m - n + 1}.$$ -/
theorem agSpectralRadius_le_zhengTianCui_of_one_le_degree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V)
    (hdeg : ∀ v : V, 1 ≤ G.degree v) :
    agSpectralRadius G ≤ zhengTianCuiBound (Fintype.card V) G.edgeFinset.card := by
  set n := Fintype.card V
  set C : ℝ := (1 / 2 : ℝ) * (Real.sqrt ((n : ℝ) - 1) + 1 / Real.sqrt ((n : ℝ) - 1))
  have hC_nonneg : 0 ≤ C := by
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
    dsimp [C]; positivity
  have hdeg_ub : ∀ v : V, G.degree v ≤ n - 1 := fun v ↦ by
    have := G.degree_lt_card_verts v
    omega
  have hentry : ∀ u v : V, agMatrix G u v ≤ C * G.adjMatrix ℝ u v := fun u v ↦ by
    by_cases huv : G.Adj u v
    · simp only [agMatrix_apply, adjMatrix_apply, huv, ↓reduceIte, mul_one]
      exact (agWeight_le_max_degree_bound hn (hdeg u) (hdeg_ub u) (hdeg v) (hdeg_ub v)).1
    · simp [agMatrix_apply, adjMatrix_apply, huv]
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨y, hy_nn, hy1, hy_eig⟩ := exists_unit_nonneg_eigenvector_agSpectralRadius G
  have hray_ag : agSpectralRadius G = y ⬝ᵥ (agMatrix G *ᵥ y) := by
    rw [hy_eig, dotProduct_smul, smul_eq_mul, hy1, mul_one]
  have hdom : y ⬝ᵥ (agMatrix G *ᵥ y) ≤ C * (y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y)) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
    calc y u * (agMatrix G u v * y v)
        ≤ y u * ((C * G.adjMatrix ℝ u v) * y v) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hentry u v) (hy_nn v)) (hy_nn u)
      _ = C * (y u * (G.adjMatrix ℝ u v * y v)) := by ring
  have hray_adj : y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) ≤ G.adjSpectralRadius := by
    simpa [hy1] using G.adjSpectralRadius_dotProduct_mulVec_le y
  calc agSpectralRadius G
      ≤ C * G.adjSpectralRadius := by
        rw [hray_ag]
        exact hdom.trans (mul_le_mul_of_nonneg_left hray_adj hC_nonneg)
    _ ≤ C * Real.sqrt (2 * (G.edgeFinset.card : ℝ) - (n : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (adjSpectralRadius_le_sqrt_two_mul_card_edges_sub hdeg) hC_nonneg
    _ = zhengTianCuiBound n G.edgeFinset.card := rfl

private lemma agSpectralRadius_pos_of_one_le_degree {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v : V, 1 ≤ G.degree v) :
    0 < agSpectralRadius G := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨w₀, hvw₀⟩ := Finset.card_pos.mp (G.card_neighborFinset_eq_degree v₀ ▸ hdeg v₀)
  have hadj₀ : G.Adj v₀ w₀ := (G.mem_neighborFinset v₀ w₀).mp hvw₀
  let z : V → ℝ := fun x ↦ if x = v₀ ∨ x = w₀ then 1 else 0
  have hz_ne : z ≠ 0 := Function.ne_iff.mpr ⟨v₀, by simp [z]⟩
  have h1_le : (1 : ℝ) ≤ G.adjSpectralRadius := by
    refine G.le_adjSpectralRadius_of_dotProduct_mulVec hz_ne ?_
    have hne : v₀ ≠ w₀ := G.ne_of_adj hadj₀
    have hzz : z ⬝ᵥ z = 2 := by
      have hsub : ∑ x : V, z x * z x = ∑ x ∈ ({v₀, w₀} : Finset V), z x * z x :=
        (Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          simp [z, hx]).symm
      rw [dotProduct, hsub, Finset.sum_pair hne]
      simp [z]
      norm_num
    have hnn : ∀ a b : V, 0 ≤ z a * (G.adjMatrix ℝ a b * z b) := fun a b ↦ by
      have h1 : 0 ≤ z a := by dsimp [z]; split_ifs <;> norm_num
      have h2 : 0 ≤ z b := by dsimp [z]; split_ifs <;> norm_num
      have h3 : 0 ≤ G.adjMatrix ℝ a b := by simp only [adjMatrix_apply]; split_ifs <;> norm_num
      positivity
    have hzAz : 2 ≤ z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      calc (2 : ℝ)
          = z v₀ * (G.adjMatrix ℝ v₀ w₀ * z w₀) + z w₀ * (G.adjMatrix ℝ w₀ v₀ * z v₀) := by
            simp [z, adjMatrix_apply, hadj₀, hadj₀.symm]
            norm_num
        _ ≤ (∑ b : V, z v₀ * (G.adjMatrix ℝ v₀ b * z b)) +
              ∑ b : V, z w₀ * (G.adjMatrix ℝ w₀ b * z b) :=
            add_le_add
              (Finset.single_le_sum (fun b _ ↦ hnn v₀ b) (Finset.mem_univ w₀))
              (Finset.single_le_sum (fun b _ ↦ hnn w₀ b) (Finset.mem_univ v₀))
        _ = ∑ a ∈ ({v₀, w₀} : Finset V), ∑ b : V, z a * (G.adjMatrix ℝ a b * z b) := by
            rw [Finset.sum_pair hne]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun a _ _ ↦ Finset.sum_nonneg fun b _ ↦ hnn a b
    linarith
  exact zero_lt_one.trans_le (h1_le.trans (adjSpectralRadius_le_agSpectralRadius G))

/-- **Zheng–Tian–Cui equality characterization (center-vertex form)**: for any finite simple graph
`G` of order `n ≥ 2` with no isolated vertices (`∀ v, 1 ≤ G.degree v`),
`agSpectralRadius G = zhengTianCuiBound n G.edgeFinset.card` holds if and only if `G` equals
`starGraph r` for some center `r : V`. -/
theorem agSpectralRadius_eq_zhengTianCui_iff_exists_starGraph_of_one_le_degree {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V)
    (hdeg : ∀ v : V, 1 ≤ G.degree v) :
    agSpectralRadius G = zhengTianCuiBound (Fintype.card V) G.edgeFinset.card ↔
      ∃ r : V, G = starGraph r := by
  classical
  set n := Fintype.card V
  set C : ℝ := (1 / 2 : ℝ) * (Real.sqrt ((n : ℝ) - 1) + 1 / Real.sqrt ((n : ℝ) - 1))
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hsM_pos : 0 < Real.sqrt ((n : ℝ) - 1) := Real.sqrt_pos.mpr hn1_pos
  have hC_eq : C = (n : ℝ) / (2 * Real.sqrt ((n : ℝ) - 1)) := by
    dsimp [C]
    field_simp [hsM_pos.ne']
    have hsq := Real.sq_sqrt hn1_pos.le
    linarith
  have hC_pos : 0 < C := by rw [hC_eq]; positivity
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hdeg_ub : ∀ v : V, G.degree v ≤ n - 1 := fun v ↦ by
      have := G.degree_lt_card_verts v; omega
    have hentry : ∀ u v : V, agMatrix G u v ≤ C * G.adjMatrix ℝ u v := fun u v ↦ by
      by_cases huv : G.Adj u v
      · simp only [agMatrix_apply, adjMatrix_apply, huv, ↓reduceIte, mul_one]
        exact (agWeight_le_max_degree_bound hn (hdeg u) (hdeg_ub u) (hdeg v) (hdeg_ub v)).1
      · simp [agMatrix_apply, adjMatrix_apply, huv]
    obtain ⟨y, hy_nn, hy1, hy_eig⟩ := exists_unit_nonneg_eigenvector_agSpectralRadius G
    have hy_ne : y ≠ 0 := fun h0 ↦ by simp [h0] at hy1
    have hray_ag : agSpectralRadius G = y ⬝ᵥ (agMatrix G *ᵥ y) := by
      rw [hy_eig, dotProduct_smul, smul_eq_mul, hy1, mul_one]
    have hdom : y ⬝ᵥ (agMatrix G *ᵥ y) ≤ C * (y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y)) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
      calc y u * (agMatrix G u v * y v)
          ≤ y u * ((C * G.adjMatrix ℝ u v) * y v) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hentry u v) (hy_nn v)) (hy_nn u)
        _ = C * (y u * (G.adjMatrix ℝ u v * y v)) := by ring
    have hray_adj : y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) ≤ G.adjSpectralRadius := by
      simpa [hy1] using G.adjSpectralRadius_dotProduct_mulVec_le y
    have hhong := adjSpectralRadius_le_sqrt_two_mul_card_edges_sub hdeg
    have h2m_pos : 0 < agSpectralRadius G := agSpectralRadius_pos_of_one_le_degree hdeg
    have hdom_eq : y ⬝ᵥ (agMatrix G *ᵥ y) = C * (y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y)) := by
      have hchain : C * (y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y)) ≤ zhengTianCuiBound n G.edgeFinset.card :=
        mul_le_mul_of_nonneg_left (hray_adj.trans hhong) hC_pos.le
      linarith [hray_ag, heq, hdom]
    have hex_pos_edge : ∃ u₀ v₀ : V, G.Adj u₀ v₀ ∧ 0 < y u₀ ∧ 0 < y v₀ := by
      by_contra hall
      push Not at hall
      have hzero : y ⬝ᵥ (agMatrix G *ᵥ y) = 0 := by
        simp only [dotProduct, Matrix.mulVec]
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        by_cases huv : G.Adj u v
        · by_cases hyu : 0 < y u
          · have hyv0 : y v = 0 := le_antisymm (hall u v huv hyu) (hy_nn v)
            simp [hyv0]
          · have hyu0 : y u = 0 := le_antisymm (not_lt.mp hyu) (hy_nn u)
            simp [hyu0]
        · simp [agMatrix_apply, huv]
      linarith [hray_ag, h2m_pos]
    obtain ⟨u₀, v₀, huv₀, hyu₀, hyv₀⟩ := hex_pos_edge
    have hdiff_zero :
        ∑ u : V, ∑ v : V, y u * (C * G.adjMatrix ℝ u v - agMatrix G u v) * y v = 0 := by
      have h1 : ∑ u : V, ∑ v : V, y u * (C * G.adjMatrix ℝ u v - agMatrix G u v) * y v =
          C * (y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y)) - y ⬝ᵥ (agMatrix G *ᵥ y) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
      rw [h1, hdom_eq, sub_self]
    have hterm_nn : ∀ u v : V, 0 ≤ y u * (C * G.adjMatrix ℝ u v - agMatrix G u v) * y v :=
      fun u v ↦ mul_nonneg (mul_nonneg (hy_nn u) (sub_nonneg.mpr (hentry u v))) (hy_nn v)
    have hrow0 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
      Finset.sum_nonneg fun v _ ↦ hterm_nn u v).mp hdiff_zero
    have hterm_eq : ∀ u v : V, G.Adj u v → 0 < y u → 0 < y v →
        (G.degree u = 1 ∧ G.degree v = n - 1) ∨ (G.degree u = n - 1 ∧ G.degree v = 1) := by
      intro u v huv hyu hyv
      have hc0 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ hterm_nn u w).mp
        (hrow0 u (Finset.mem_univ u)) v (Finset.mem_univ v)
      have hmid : C * G.adjMatrix ℝ u v - agMatrix G u v = 0 := by
        have h1 := (mul_eq_zero.mp hc0).resolve_right hyv.ne'
        exact (mul_eq_zero.mp h1).resolve_left hyu.ne'
      have hag_eq : agWeight (G.degree u : ℝ) (G.degree v : ℝ) = C := by
        simp only [adjMatrix_apply, agMatrix_apply, huv, ↓reduceIte, mul_one] at hmid
        linarith
      exact (agWeight_le_max_degree_bound hn (hdeg u) (hdeg_ub u) (hdeg v) (hdeg_ub v)).2.mp hag_eq
    obtain ⟨r, hr_deg⟩ : ∃ r : V, G.degree r = n - 1 := by
      rcases hterm_eq u₀ v₀ huv₀ hyu₀ hyv₀ with ⟨_, hv⟩ | ⟨hu, _⟩
      · exact ⟨v₀, hv⟩
      · exact ⟨u₀, hu⟩
    have huniv : G.IsUniversal r := by
      have hcompl : G.neighborFinset r = ({r} : Finset V)ᶜ :=
        Finset.eq_of_subset_of_card_le
          (fun w hw ↦ Finset.mem_compl.mpr (Finset.notMem_singleton.mpr
            (G.ne_of_adj ((G.mem_neighborFinset r w).mp hw)).symm))
          (by rw [Finset.card_compl, Finset.card_singleton, card_neighborFinset_eq_degree, hr_deg])
      intro w hwr
      exact (G.mem_neighborFinset r w).mp
        (hcompl ▸ Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hwr.symm))
    have hconn : G.Connected := .of_isUniversal huniv
    have hy_pos : ∀ x : V, 0 < y x := by
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      exact (connected_isIrreducible_agMatrix hconn).pos_of_mulVec_eq_smul hy_nn hy_ne hy_eig
    refine ⟨r, ?_⟩
    ext a b
    refine ⟨fun hab ↦ ?_, fun hab ↦ (starGraph_le_iff.mpr huniv) hab⟩
    rw [starGraph_adj]
    refine ⟨G.ne_of_adj hab, ?_⟩
    by_contra hnr
    push Not at hnr
    obtain ⟨har, hbr⟩ := hnr
    have hara : G.Adj r a := huniv har.symm
    have hdeg_a : G.degree a = 1 := by
      rcases hterm_eq r a hara (hy_pos r) (hy_pos a) with ⟨hr1, _⟩ | ⟨_, ha1⟩
      · omega
      · exact ha1
    obtain ⟨w, _, hw_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg_a
    exact hbr ((hw_uniq b hab).trans (hw_uniq r hara.symm).symm)
  · rintro ⟨r, rfl⟩
    rw [agSpectralRadius_starGraph hn r]
    have hcard_edges : (starGraph r).edgeFinset.card = n - 1 := card_edgeFinset_starGraph r
    rw [zhengTianCuiBound_def, hcard_edges]
    dsimp [n]
    have hrad : 2 * ((Fintype.card V - 1 : ℕ) : ℝ) - (Fintype.card V : ℝ) + 1 =
        (Fintype.card V : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]; ring
    have hC_unfold :
        (1 / 2 : ℝ) * (Real.sqrt ((Fintype.card V : ℝ) - 1) +
          1 / Real.sqrt ((Fintype.card V : ℝ) - 1)) = C := rfl
    rw [hrad, hC_unfold, hC_eq]
    dsimp [n]
    field_simp [hsM_pos.ne']
    rw [mul_div_cancel_right₀ _ hsM_pos.ne']

/-- **Zheng–Tian–Cui equality characterization**: for any finite simple graph `G` of order
`n ≥ 2` with no isolated vertices (`∀ v, 1 ≤ G.degree v`),
`agSpectralRadius G = zhengTianCuiBound n G.edgeFinset.card` holds if and only if `G` is
isomorphic to `starGraph (0 : Fin n)`. -/
theorem agSpectralRadius_eq_zhengTianCui_iff_iso_starGraph_of_one_le_degree {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V)
    (hdeg : ∀ v : V, 1 ≤ G.degree v) :
    agSpectralRadius G = zhengTianCuiBound (Fintype.card V) G.edgeFinset.card ↔
      Nonempty (G ≃g starGraph (⟨0, by omega⟩ : Fin (Fintype.card V))) := by
  classical
  rw [agSpectralRadius_eq_zhengTianCui_iff_exists_starGraph_of_one_le_degree hn hdeg]
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · subst hr
    let eFin : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let perm : Equiv.Perm (Fin (Fintype.card V)) := Equiv.swap (eFin r) ⟨0, by omega⟩
    let eqv : V ≃ Fin (Fintype.card V) := eFin.trans perm
    have heqv_r : eqv r = ⟨0, by omega⟩ := by simp [eqv, perm]
    refine ⟨{
      toEquiv := eqv
      map_rel_iff' := fun {a b} ↦ by
        rw [starGraph_adj, starGraph_adj, eqv.injective.ne_iff, ← heqv_r,
          eqv.injective.eq_iff, eqv.injective.eq_iff]
    }⟩
  · refine ⟨e.symm ⟨0, by omega⟩, ?_⟩
    ext a b
    rw [e.map_adj_iff.symm, starGraph_adj, starGraph_adj, e.injective.ne_iff]
    simp only [← e.eq_symm_apply]

/-- **Connected corollary of the Zheng–Tian–Cui upper bound**: every connected finite simple graph
`G` of order `n ≥ 2` and size `m` satisfies `agSpectralRadius G ≤ zhengTianCuiBound n m`. -/
theorem connected_agSpectralRadius_le_zhengTianCui {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    agSpectralRadius G ≤ zhengTianCuiBound (Fintype.card V) G.edgeFinset.card := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact agSpectralRadius_le_zhengTianCui_of_one_le_degree hn fun v ↦
    hG.preconnected.degree_pos_of_nontrivial v

/-- **Connected equality characterization of the Zheng–Tian–Cui bound**: for a connected finite
simple graph `G` of order `n ≥ 2`, `agSpectralRadius G = zhengTianCuiBound n G.edgeFinset.card`
holds if and only if `G` is isomorphic to `starGraph (0 : Fin n)`. -/
theorem connected_agSpectralRadius_eq_zhengTianCui_iff_iso_starGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    agSpectralRadius G = zhengTianCuiBound (Fintype.card V) G.edgeFinset.card ↔
      Nonempty (G ≃g starGraph (⟨0, by omega⟩ : Fin (Fintype.card V))) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact agSpectralRadius_eq_zhengTianCui_iff_iso_starGraph_of_one_le_degree hn fun v ↦
    hG.preconnected.degree_pos_of_nontrivial v

/-- **Sharpness counterexample to the unguarded inequality** (when isolated vertices are
permitted): on `Fin 5` (`n = 5 ≥ 2`), the graph $G = K_3 \sqcup 2 K_1$ has size `m = 3` (with
`2m - n + 1 = 2 > 0`), yet
$\rho_{ag}(G) = 2 > \frac{5\sqrt{2}}{4} = \mathrm{zhengTianCuiBound}(5, 3)$. -/
theorem exists_not_agSpectralRadius_le_zhengTianCui_with_isolated_vertex :
    ∃ (G : SimpleGraph (Fin 5)) (_ : DecidableRel G.Adj),
      G.edgeFinset.card = 3 ∧
        0 < 2 * (G.edgeFinset.card : ℝ) - (Fintype.card (Fin 5) : ℝ) + 1 ∧
        zhengTianCuiBound (Fintype.card (Fin 5)) G.edgeFinset.card < agSpectralRadius G := by
  let G : SimpleGraph (Fin 5) :=
    { Adj := fun u v ↦ u ≠ v ∧ u.val < 3 ∧ v.val < 3
      symm := ⟨fun _ _ ⟨hne, hu, hv⟩ ↦ ⟨hne.symm, hv, hu⟩⟩
      loopless := ⟨fun _ ⟨hne, _, _⟩ ↦ hne rfl⟩ }
  let _ : DecidableRel G.Adj := fun u v ↦
    inferInstanceAs (Decidable (u ≠ v ∧ u.val < 3 ∧ v.val < 3))
  have hcard_e : G.edgeFinset.card = 3 := by decide
  refine ⟨G, inferInstance, hcard_e, by rw [hcard_e, Fintype.card_fin]; norm_num, ?_⟩
  rw [hcard_e, Fintype.card_fin]
  have hdeg0 : G.degree 0 = 2 := by decide
  have hdeg1 : G.degree 1 = 2 := by decide
  have hdeg2 : G.degree 2 = 2 := by decide
  let x : Fin 5 → ℝ := ![1, 1, 1, 0, 0]
  have hx_nn : ∀ i, 0 ≤ x i := fun i ↦ by fin_cases i <;> norm_num [x]
  have hx_ne : x ≠ 0 := Function.ne_iff.mpr ⟨0, by norm_num [x]⟩
  have h2_le : (2 : ℝ) ≤ agSpectralRadius G := by
    refine le_realSpectralRadius_of_nonneg_smul_le_mulVec (agMatrix_nonneg G) hx_nn hx_ne
      fun i ↦ ?_
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, agMatrix_apply, G, x,
        hdeg0, hdeg1, hdeg2] <;> norm_num
  have hbound_lt : zhengTianCuiBound 5 3 < 2 := by
    rw [zhengTianCuiBound_def]
    have h4 : Real.sqrt (((5 : ℕ) : ℝ) - 1) = 2 := by
      rw [show ((5 : ℕ) : ℝ) - 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hrad : 2 * ((3 : ℕ) : ℝ) - ((5 : ℕ) : ℝ) + 1 = 2 := by norm_num
    rw [h4, hrad]
    have hsq2 : Real.sqrt 2 < 8 / 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8 / 5)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  exact hbound_lt.trans_le h2_le

/-- **Sharpness counterexample to the equality characterization** (when isolated vertices are
permitted): on `Fin 4` (`n = 4, m = 3`), $G = K_3 \sqcup K_1$ satisfies
$\rho_{ag}(G) = 2 = \mathrm{zhengTianCuiBound}(4, 3)$ while $G$ is not isomorphic to $S_4$. -/
theorem exists_agSpectralRadius_eq_zhengTianCui_not_iso_starGraph :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj),
      G.edgeFinset.card = 3 ∧
        agSpectralRadius G = zhengTianCuiBound (Fintype.card (Fin 4)) G.edgeFinset.card ∧
        ¬ Nonempty (G ≃g starGraph (0 : Fin 4)) := by
  let G : SimpleGraph (Fin 4) :=
    { Adj := fun u v ↦ u ≠ v ∧ u.val < 3 ∧ v.val < 3
      symm := ⟨fun _ _ ⟨hne, hu, hv⟩ ↦ ⟨hne.symm, hv, hu⟩⟩
      loopless := ⟨fun _ ⟨hne, _, _⟩ ↦ hne rfl⟩ }
  let _ : DecidableRel G.Adj := fun u v ↦
    inferInstanceAs (Decidable (u ≠ v ∧ u.val < 3 ∧ v.val < 3))
  have hcard_e : G.edgeFinset.card = 3 := by decide
  have hdeg0 : G.degree 0 = 2 := by decide
  have hdeg1 : G.degree 1 = 2 := by decide
  have hdeg2 : G.degree 2 = 2 := by decide
  have hdeg3 : G.degree 3 = 0 := by decide
  refine ⟨G, inferInstance, hcard_e, ?_, ?_⟩
  · rw [hcard_e, Fintype.card_fin]
    have hztc : zhengTianCuiBound 4 3 = 2 := by
      rw [zhengTianCuiBound_def]
      have h1 : ((4 : ℕ) : ℝ) - 1 = 3 := by norm_num
      have h2 : 2 * ((3 : ℕ) : ℝ) - ((4 : ℕ) : ℝ) + 1 = 3 := by norm_num
      rw [h1, h2]
      have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      field_simp [hs3.ne']
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    rw [hztc]
    apply le_antisymm
    · let w : Fin 4 → ℝ := ![1, 1, 1, 1]
      have hw_pos : ∀ i, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
      refine realSpectralRadius_le_of_pos_mulVec_le_smul (agMatrix_nonneg G) hw_pos
        (by norm_num) fun i ↦ ?_
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, agMatrix_apply, G, w,
          hdeg0, hdeg1, hdeg2] <;> norm_num
    · let x : Fin 4 → ℝ := ![1, 1, 1, 0]
      have hx_nn : ∀ i, 0 ≤ x i := fun i ↦ by fin_cases i <;> norm_num [x]
      have hx_ne : x ≠ 0 := Function.ne_iff.mpr ⟨0, by norm_num [x]⟩
      refine le_realSpectralRadius_of_nonneg_smul_le_mulVec (agMatrix_nonneg G) hx_nn hx_ne
        fun i ↦ ?_
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, agMatrix_apply, G, x,
          hdeg0, hdeg1, hdeg2] <;> norm_num
  · rintro ⟨e⟩
    have hconn := e.symm.connected_iff.mp (connected_starGraph (0 : Fin 4))
    have hdeg_pos : 0 < G.degree 3 := hconn.preconnected.degree_pos_of_nontrivial 3
    omega

end ZhengTianCui

end Papers.arxiv_2105_03884
