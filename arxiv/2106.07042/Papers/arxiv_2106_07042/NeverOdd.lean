module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kauê Cardoso, Renata Del-Vecchio, Lucas
   Portugal, Vilmar Trevisan, "Adjacency energy of hypergraphs", arXiv:2106.07042v1,
   https://arxiv.org/abs/2106.07042, DOI: https://doi.org/10.1016/j.laa.2022.04.018. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.CartesianProduct
public import Papers.arxiv_2106_07042.Energy

/-!
# Hypergraph Sum and Product Spectra, and Why Hypergraph Energy Is Never Odd

This module formalizes Section 4 ("The energy of a hypergraph is never odd") of Cardoso,
Del-Vecchio, Portugal, and Trevisan, *Adjacency energy of hypergraphs* (`arXiv:2106.07042v1`),
under standard Lean axioms: hypergraph sum (`boxProd`) and ordered product (`orderedProd`)
spectra, repaired multiplicity and `(k - 2)!` scaling laws with counterexamples, and parity and
radical obstructions for `Hypergraph.energy`.

## Main declarations

- **Sum (`boxProd`) & complete single-edge spectra**: `Hypergraph.boxProdVertEquiv`,
  `Hypergraph.boxProd_setDegree_pair_left`, `Hypergraph.boxProd_setDegree_pair_right`,
  `Hypergraph.boxProd_setDegree_pair_of_ne_of_ne`, `Hypergraph.reindex_boxProd_adjMatrix`,
  `Hypergraph.roots_charpoly_boxProd`, `Hypergraph.rootMultiplicity_add_le_boxProd`,
  `Hypergraph.eval_charpoly_boxProd_add_eq_zero`, `Hypergraph.completeUniform_self_charpoly`,
  `Hypergraph.roots_charpoly_completeUniform_self`, `Hypergraph.completeUniform_self_energy`,
  `Hypergraph.not_forall_boxProd_rootMultiplicity_eq_mul`.
- **Ordered product (`orderedProd`) & spectrum**: `Hypergraph.orderedEdges`,
  `Hypergraph.mem_orderedEdges_iff_injective`, `Hypergraph.orderedEdgeProd`,
  `Hypergraph.orderedProd`, `Hypergraph.IsUniform.orderedProd`, `Hypergraph.orderedProdVertEquiv`,
  `Hypergraph.orderedProd_setDegree_pair_of_ne_of_ne`, `Hypergraph.reindex_orderedProd_adjMatrix`,
  `Hypergraph.roots_charpoly_orderedProd`, `Hypergraph.rootMultiplicity_mul_le_orderedProd`,
  `Hypergraph.eval_charpoly_orderedProd_eq_zero`,
  `Hypergraph.rootMultiplicity_mul_le_orderedProd_of_le_three`,
  `Hypergraph.not_forall_orderedProd_eval_charpoly_mul_eq_zero`,
  `Hypergraph.not_forall_orderedProd_two_rootMultiplicity_eq_mul`.
- **Parity & radical obstructions for energy**: `Hypergraph.isIntegral_half_energy`,
  `Hypergraph.exists_even_int_of_energy_eq_rat`, `Hypergraph.even_of_energy_eq_int`,
  `Hypergraph.pow_energy_ne_two_pow_mul_odd`, `Hypergraph.energy_ne_of_pow_eq_two_pow_mul_odd`,
  `Hypergraph.energy_ne_two_pow_mul_odd_rpow`, `Hypergraph.energy_ne_odd_int`,
  `Hypergraph.completeUniform_three_energy_witness`.
- **Concrete `3`-graph sum & product examples**: `Hypergraph.twoEdgeThreeGraph`,
  `Hypergraph.singleEdgeThreeGraph`, `Hypergraph.isUniform_twoEdgeThreeGraph`,
  `Hypergraph.isUniform_singleEdgeThreeGraph`, `Hypergraph.isUniform_twoEdgeThreeGraph_boxProd`,
  `Hypergraph.twoEdgeThreeGraph_boxProd_order`, `Hypergraph.twoEdgeThreeGraph_boxProd_size`,
  `Hypergraph.isUniform_orderedProd_twoEdgeThreeGraph`,
  `Hypergraph.orderedProd_twoEdgeThreeGraph_order`, `Hypergraph.orderedProd_twoEdgeThreeGraph_size`.

## Source correspondence

`Energia_hipergrafos.tex`, `\label{odd}` (ll. 293–399):
`\mathcal{H} \oplus \mathcal{G}` & sum example (`boxProd`, `twoEdgeThreeGraph`,
`singleEdgeThreeGraph`, ll. 299–316); `\label{prop:sum}` (ll. 318–329); `S_{\mathcal{H}}(e)`,
`\mathcal{H} \otimes \mathcal{G}` & product example (`orderedEdges`, `orderedProd`, ll. 331–358);
`\label{prop:prod}` (ll. 360–372); `\label{lem}` & `\label{obs}` (in `Energy` and `Defs`,
ll. 374–382); `\label{teo:even}` (ll. 384–389); `\label{teo:neverodd}` (ll. 392–398).

## Formalization Notes

1. **`\label{prop:sum}` (ll. 318–322)**: distinct `(\mu', \lambda')` share `\mu + \lambda`, giving
   multiplicity `\ge m_1 m_2` (`not_forall_boxProd_rootMultiplicity_eq_mul`).
2. **`\label{prop:prod}` (ll. 360–365)**: fixing two pairs in `k`-edges leaves `(k - 2)!` maps, so
   `A(\mathcal{G} \otimes \mathcal{H}) = (k - 2)! (A(\mathcal{G}) \otimes_K A(\mathcal{H}))` with
   roots `(k - 2)! \mu_i \lambda_j`; unscaled `\mu \lambda` fails at `k = 4`
   (`not_forall_orderedProd_eval_charpoly_mul_eq_zero`) and exact `m_1 m_2` fails at `k = 2`
   (`not_forall_orderedProd_two_rootMultiplicity_eq_mul`). Both `\label{teo:even}` and
   `\label{teo:neverodd}` hold unconditionally via `IsIntegral ℤ` closure under sums and powers.
-/

@[expose] public section

namespace Papers.arxiv_2106_07042

open scoped _root_.Hypergraph Finset Polynomial Matrix Kronecker

namespace Hypergraph

open _root_.Hypergraph

/-! ### 1. Kronecker Diagonalization Helpers -/

section KroneckerSpectrumHelpers

private lemma count_product {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Multiset α) (t : Multiset β) (a : α) (b : β) :
    (Multiset.product s t).count (a, b) = s.count a * t.count b := by
  induction s using Multiset.induction_on with
  | empty => simp [Multiset.product]
  | cons x s ih =>
    rw [show Multiset.product (x ::ₘ s) t = Multiset.map (Prod.mk x) t + Multiset.product s t by
      simp [Multiset.product], Multiset.count_add, ih]
    by_cases hxa : x = a
    · subst hxa
      have hinj : Function.Injective (Prod.mk x : β → α × β) := fun _ _ h ↦ (Prod.mk.inj h).2
      rw [Multiset.count_cons_self, Multiset.count_map_eq_count' _ t hinj, Nat.succ_mul, add_comm]
    · have h0 : (Multiset.map (Prod.mk x) t).count (a, b) = 0 := Multiset.count_eq_zero.mpr
        fun hm ↦ by obtain ⟨_, _, hy⟩ := Multiset.mem_map.mp hm; exact hxa (Prod.mk.inj hy).1
      rw [Multiset.count_cons_of_ne (Ne.symm hxa), h0, zero_add]
private lemma count_le_count_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (m : Multiset α) (f : α → β) (x : α) : m.count x ≤ (m.map f).count (f x) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons y m ih =>
    by_cases hxy : y = x
    · subst hxy; simp only [Multiset.map_cons, Multiset.count_cons_self]; exact Nat.succ_le_succ ih
    · rw [Multiset.count_cons_of_ne (Ne.symm hxy), Multiset.map_cons]
      exact ih.trans (Multiset.count_le_of_le _ (Multiset.le_cons_self _ _))
private lemma product_map_univ {m n : Type*} [Fintype m] [Fintype n] (f : m → ℝ) (g : n → ℝ) :
    Multiset.product (Multiset.map f Finset.univ.val) (Multiset.map g Finset.univ.val) =
      Multiset.map (fun p : m × n ↦ (f p.1, g p.2)) (Finset.univ : Finset (m × n)).val := by
  rw [← Finset.univ_product_univ]
  change Multiset.product (Multiset.map f Finset.univ.val) (Multiset.map g Finset.univ.val) =
    Multiset.map (fun p : m × n ↦ (f p.1, g p.2)) (Multiset.product Finset.univ.val Finset.univ.val)
  simp [Multiset.product, Multiset.bind_map, Multiset.map_bind]
private lemma spectral_decomp {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℝ}
    (hA : A.IsHermitian) : A = (hA.eigenvectorUnitary : Matrix m m ℝ) *
      Matrix.diagonal hA.eigenvalues * star (hA.eigenvectorUnitary : Matrix m m ℝ) := by
  simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp] using
    hA.spectral_theorem
private lemma roots_charpoly_conj_diagonal {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {M : Matrix (m × n) (m × n) ℝ}
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (Φ : ℝ × ℝ → ℝ)
    (hM : M = ((hA.eigenvectorUnitary : Matrix m m ℝ) ⊗ₖ (hB.eigenvectorUnitary : Matrix n n ℝ)) *
      Matrix.diagonal (fun p : m × n ↦ Φ (hA.eigenvalues p.1, hB.eigenvalues p.2)) *
      (star (hA.eigenvectorUnitary : Matrix m m ℝ) ⊗ₖ
        star (hB.eigenvectorUnitary : Matrix n n ℝ))) :
    M.charpoly.roots = (Multiset.product A.charpoly.roots B.charpoly.roots).map Φ := by
  have horth : (star (hA.eigenvectorUnitary : Matrix m m ℝ) ⊗ₖ
      star (hB.eigenvectorUnitary : Matrix n n ℝ)) *
      ((hA.eigenvectorUnitary : Matrix m m ℝ) ⊗ₖ (hB.eigenvectorUnitary : Matrix n n ℝ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Unitary.coe_star_mul_self, Unitary.coe_star_mul_self,
      Matrix.one_kronecker_one]
  have hnez : (∏ p : m × n,
      (Polynomial.X - Polynomial.C (Φ (hA.eigenvalues p.1, hB.eigenvalues p.2)))) ≠ 0 := by
    simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  rw [hM, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, horth, Matrix.one_mul,
    Matrix.charpoly_diagonal, Polynomial.roots_prod _ _ hnez]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, hA.roots_charpoly_eq_eigenvalues,
    hB.roots_charpoly_eq_eigenvalues, RCLike.ofReal_real_eq_id, Function.id_comp]
  rw [product_map_univ, Multiset.map_map]; rfl
private lemma roots_charpoly_kronecker_sum {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A ⊗ₖ (1 : Matrix n n ℝ) + (1 : Matrix m m ℝ) ⊗ₖ B).charpoly.roots =
      (Multiset.product A.charpoly.roots B.charpoly.roots).map fun p ↦ p.1 + p.2 := by
  let U : Matrix m m ℝ := hA.eigenvectorUnitary; let V : Matrix n n ℝ := hB.eigenvectorUnitary
  have h1m : (1 : Matrix m m ℝ) = U * Matrix.diagonal (fun _ ↦ 1) * star U := by
    rw [Matrix.diagonal_one, Matrix.mul_one]; exact (Unitary.coe_mul_star_self _).symm
  have h1n : (1 : Matrix n n ℝ) = V * Matrix.diagonal (fun _ ↦ 1) * star V := by
    rw [Matrix.diagonal_one, Matrix.mul_one]; exact (Unitary.coe_mul_star_self _).symm
  have hleft : A ⊗ₖ (1 : Matrix n n ℝ) =
      (U ⊗ₖ V) * Matrix.diagonal (fun p : m × n ↦ hA.eigenvalues p.1) * (star U ⊗ₖ star V) := by
    conv_lhs => rw [spectral_decomp hA, h1n]
    rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul, Matrix.diagonal_kronecker_diagonal]
    simp only [mul_one]; rfl
  have hright : (1 : Matrix m m ℝ) ⊗ₖ B =
      (U ⊗ₖ V) * Matrix.diagonal (fun p : m × n ↦ hB.eigenvalues p.2) * (star U ⊗ₖ star V) := by
    conv_lhs => rw [h1m, spectral_decomp hB]
    rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul, Matrix.diagonal_kronecker_diagonal]
    simp only [one_mul]; rfl
  refine roots_charpoly_conj_diagonal hA hB (fun p ↦ p.1 + p.2) ?_
  rw [hleft, hright, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.diagonal_add]
private lemma roots_charpoly_smul_kronecker {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (c : ℝ) :
    (c • (A ⊗ₖ B)).charpoly.roots =
      (Multiset.product A.charpoly.roots B.charpoly.roots).map fun p ↦ c * (p.1 * p.2) := by
  refine roots_charpoly_conj_diagonal hA hB (fun p ↦ c * (p.1 * p.2)) ?_
  conv_lhs => rw [spectral_decomp hA, spectral_decomp hB]
  rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul, Matrix.diagonal_kronecker_diagonal,
    ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]; rfl
end KroneckerSpectrumHelpers

/-! ### 2. Hypergraph Sum (`boxProd`) Adjacency Matrix & Spectrum -/

section BoxProdSpectrum

variable {V W : Type*}

/-- Canonical vertex-type equivalence `V(G.boxProd H) ≃ V(G) × V(H)`. -/
def boxProdVertEquiv (G : Hypergraph V) (H : Hypergraph W) : V(G.boxProd H) ≃ V(G) × V(H) :=
  ⟨fun p ↦ (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩), fun q ↦ ⟨(q.1.1, q.2.1), ⟨q.1.2, q.2.2⟩⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩
lemma boxProdVertEquiv_def (G : Hypergraph V) (H : Hypergraph W) :
    boxProdVertEquiv G H = ⟨fun p ↦ (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩),
      fun q ↦ ⟨(q.1.1, q.2.1), ⟨q.1.2, q.2.2⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl
theorem boxProdVertEquiv_apply (G : Hypergraph V) (H : Hypergraph W) (p : V(G.boxProd H)) :
    boxProdVertEquiv G H p = (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩) := rfl
theorem boxProdVertEquiv_symm_apply (G : Hypergraph V) (H : Hypergraph W)
    (q : V(G) × V(H)) : (boxProdVertEquiv G H).symm q = ⟨(q.1.1, q.2.1), ⟨q.1.2, q.2.2⟩⟩ := rfl

/-- Pair degree in `G.boxProd H` along a fixed second coordinate `w ∈ V(H)` with `v₁ ≠ v₂`. -/
theorem boxProd_setDegree_pair_left (G : Hypergraph V) (H : Hypergraph W)
    {v₁ v₂ : V} {w : W} (hv : v₁ ≠ v₂) (hw : w ∈ V(H)) :
    setDegree (G.boxProd H) {(v₁, w), (v₂, w)} = setDegree G {v₁, v₂} := by
  symm; rw [setDegree_def, setDegree_def]; refine Set.ncard_congr (fun e _ ↦ e ×ˢ {w}) ?_ ?_ ?_
  · rintro e ⟨heE, hsub⟩
    exact ⟨Or.inl ⟨e, heE, w, hw, rfl⟩, Set.insert_subset ⟨hsub (Set.mem_insert v₁ {v₂}), rfl⟩
      (Set.singleton_subset_iff.mpr ⟨hsub (Set.mem_insert_of_mem v₁ rfl), rfl⟩)⟩
  · rintro e₁ e₂ _ _ hprod; ext x; simpa using Set.ext_iff.mp hprod (x, w)
  · rintro f ⟨hfE, hfsub⟩
    have hp₁ := hfsub (Set.mem_insert _ _); have hp₂ := hfsub (Set.mem_insert_of_mem _ rfl)
    rcases mem_boxProd_edgeSet_iff.mp hfE with ⟨e, heE, w', _, rfl⟩ | ⟨_, _, _, _, rfl⟩
    · exact hp₁.2 ▸ ⟨e, ⟨heE, Set.insert_subset hp₁.1 (Set.singleton_subset_iff.mpr hp₂.1)⟩, rfl⟩
    · exact False.elim (hv (hp₁.1.trans hp₂.1.symm))

/-- Pair degree in `G.boxProd H` along a fixed first coordinate `v ∈ V(G)` with `w₁ ≠ w₂`. -/
theorem boxProd_setDegree_pair_right (G : Hypergraph V) (H : Hypergraph W)
    {v : V} {w₁ w₂ : W} (hv : v ∈ V(G)) (hw : w₁ ≠ w₂) :
    setDegree (G.boxProd H) {(v, w₁), (v, w₂)} = setDegree H {w₁, w₂} := by
  symm; rw [setDegree_def, setDegree_def]; refine Set.ncard_congr (fun e' _ ↦ {v} ×ˢ e') ?_ ?_ ?_
  · rintro e' ⟨he'E, hsub⟩
    exact ⟨Or.inr ⟨v, hv, e', he'E, rfl⟩, Set.insert_subset ⟨rfl, hsub (Set.mem_insert w₁ {w₂})⟩
      (Set.singleton_subset_iff.mpr ⟨rfl, hsub (Set.mem_insert_of_mem w₁ rfl)⟩)⟩
  · rintro e₁' e₂' _ _ hprod; ext y; simpa using Set.ext_iff.mp hprod (v, y)
  · rintro f ⟨hfE, hfsub⟩
    have hp₁ := hfsub (Set.mem_insert _ _); have hp₂ := hfsub (Set.mem_insert_of_mem _ rfl)
    rcases mem_boxProd_edgeSet_iff.mp hfE with ⟨_, _, _, _, rfl⟩ | ⟨v', _, e', he'E, rfl⟩
    · exact False.elim (hw (hp₁.2.trans hp₂.2.symm))
    · exact hp₁.1 ▸ ⟨e', ⟨he'E, Set.insert_subset hp₁.2 (Set.singleton_subset_iff.mpr hp₂.2)⟩, rfl⟩

/-- Pair degree in `G.boxProd H` vanishes when both coordinates differ (`v₁ ≠ v₂` and `w₁ ≠ w₂`). -/
theorem boxProd_setDegree_pair_of_ne_of_ne (G : Hypergraph V) (H : Hypergraph W)
    {v₁ v₂ : V} {w₁ w₂ : W} (hv : v₁ ≠ v₂) (hw : w₁ ≠ w₂) :
    setDegree (G.boxProd H) {(v₁, w₁), (v₂, w₂)} = 0 := by
  have hemp : {f ∈ E(G.boxProd H) | {(v₁, w₁), (v₂, w₂)} ⊆ f} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun f ⟨hfE, hfsub⟩ ↦ by
      have hp₁ := hfsub (Set.mem_insert _ _); have hp₂ := hfsub (Set.mem_insert_of_mem _ rfl)
      rcases mem_boxProd_edgeSet_iff.mp hfE with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
      · exact hw (hp₁.2.trans hp₂.2.symm)
      · exact hv (hp₁.1.trans hp₂.1.symm)
  rw [setDegree_def, hemp, Set.ncard_empty]

/-- Kronecker-sum decomposition `A(G.boxProd H) = A(G) ⊗ₖ I + I ⊗ₖ A(H)` via `boxProdVertEquiv`. -/
theorem reindex_boxProd_adjMatrix (G : Hypergraph V) (H : Hypergraph W)
    [DecidableEq V(G)] [DecidableEq V(H)] :
    Matrix.reindex (boxProdVertEquiv G H) (boxProdVertEquiv G H) (adjMatrix (G.boxProd H)) =
      Matrix.kroneckerMap (· * ·) (adjMatrix G) 1 +
        Matrix.kroneckerMap (· * ·) 1 (adjMatrix H) := by
  ext ⟨v₁, w₁⟩ ⟨v₂, w₂⟩
  change adjMatrix (G.boxProd H) ((boxProdVertEquiv G H).symm (v₁, w₁))
      ((boxProdVertEquiv G H).symm (v₂, w₂)) =
    adjMatrix G v₁ v₂ * (1 : Matrix V(H) V(H) ℝ) w₁ w₂ +
      (1 : Matrix V(G) V(G) ℝ) v₁ v₂ * adjMatrix H w₁ w₂
  by_cases hv : v₁ = v₂ <;> by_cases hw : w₁ = w₂
  · subst hv hw
    rw [adjMatrix_apply_self (G.boxProd H), adjMatrix_apply_self G, adjMatrix_apply_self H]; ring
  · subst hv
    rw [adjMatrix_apply_of_ne (G.boxProd H)
        (fun h ↦ hw (Prod.mk.inj ((boxProdVertEquiv G H).symm.injective h)).2),
      adjMatrix_apply_of_ne H hw, adjMatrix_apply_self G, Matrix.one_apply_ne hw,
      Matrix.one_apply_eq]
    change (setDegree (G.boxProd H) {(v₁.1, w₁.1), (v₁.1, w₂.1)} : ℝ) = _
    rw [boxProd_setDegree_pair_right G H v₁.2 (fun h ↦ hw (Subtype.ext h))]; ring
  · subst hw
    rw [adjMatrix_apply_of_ne (G.boxProd H)
        (fun h ↦ hv (Prod.mk.inj ((boxProdVertEquiv G H).symm.injective h)).1),
      adjMatrix_apply_of_ne G hv, adjMatrix_apply_self H, Matrix.one_apply_eq,
      Matrix.one_apply_ne hv]
    change (setDegree (G.boxProd H) {(v₁.1, w₁.1), (v₂.1, w₁.1)} : ℝ) = _
    rw [boxProd_setDegree_pair_left G H (fun h ↦ hv (Subtype.ext h)) w₁.2]; ring
  · rw [adjMatrix_apply_of_ne (G.boxProd H)
        (fun h ↦ hv (Prod.mk.inj ((boxProdVertEquiv G H).symm.injective h)).1),
      Matrix.one_apply_ne hw, Matrix.one_apply_ne hv]
    change (setDegree (G.boxProd H) {(v₁.1, w₁.1), (v₂.1, w₂.1)} : ℝ) = _
    rw [boxProd_setDegree_pair_of_ne_of_ne G H (fun h ↦ hv (Subtype.ext h))
      (fun h ↦ hw (Subtype.ext h))]; ring
private lemma roots_charpoly_boxProd_of_not_finite_right {U₁ U₂ : Type*}
    (G : Hypergraph U₁) {H : Hypergraph U₂} (hVH : ¬ V(H).Finite) :
    (charpoly (G.boxProd H)).roots = 0 := by
  rcases V(G).eq_empty_or_nonempty with hemp | ⟨v, hv⟩
  · have hempty : IsEmpty (Fin (G.boxProd H).order) := by
      rw [show (G.boxProd H).order = 0 by simp [order_def, hemp]]; infer_instance
    rw [charpoly_eq_prod_adjEigenvalues (G.boxProd H),
      Finset.prod_eq_one fun i _ ↦ False.elim (hempty.false i)]; simp
  · have hinfGH : ¬ V(G.boxProd H).Finite := fun hfin ↦ hVH <|
      (show Prod.snd '' V(G.boxProd H) = V(H) by
        ext w; exact ⟨fun ⟨⟨_, _⟩, ⟨_, hw⟩, rfl⟩ ↦ hw, fun hw ↦ ⟨(v, w), ⟨hv, hw⟩, rfl⟩⟩) ▸
        hfin.image Prod.snd
    rw [charpoly_def (G.boxProd H), dite_eq_right hinfGH]; simp

/-- Exact eigenvalue multiset of `G.boxProd H`: pairwise sums `μ + ν` of the characteristic roots
of `G` and `H`, counted with multiplicity. -/
theorem roots_charpoly_boxProd (G : Hypergraph V) (H : Hypergraph W) :
    (charpoly (G.boxProd H)).roots =
      (Multiset.product (charpoly G).roots (charpoly H).roots).map fun p ↦ p.1 + p.2 := by
  by_cases hVG : V(G).Finite
  · by_cases hVH : V(H).Finite
    · classical
      let _ : Fintype V(G) := hVG.fintype
      let _ : Fintype V(H) := hVH.fintype
      let _ : Fintype V(G.boxProd H) := (hVG.prod hVH).fintype
      have hcp : charpoly (G.boxProd H) =
          (adjMatrix G ⊗ₖ (1 : Matrix V(H) V(H) ℝ) +
            (1 : Matrix V(G) V(G) ℝ) ⊗ₖ adjMatrix H).charpoly := by
        rw [charpoly_eq_adjMatrix_charpoly (G.boxProd H),
          ← reindex_boxProd_adjMatrix G H, Matrix.charpoly_reindex]
      rw [hcp, charpoly_eq_adjMatrix_charpoly G, charpoly_eq_adjMatrix_charpoly H]
      exact roots_charpoly_kronecker_sum (isHermitian_adjMatrix G) (isHermitian_adjMatrix H)
    · rw [roots_charpoly_boxProd_of_not_finite_right G hVH, charpoly_def H, dite_eq_right hVH]
      simp [Multiset.product]
  · rw [Iso.charpoly_eq (boxProdComm G H), roots_charpoly_boxProd_of_not_finite_right H hVG,
      charpoly_def G, dite_eq_right hVG]
    simp [Multiset.product]

/-- Sharp multiplicity lower bound for `G.boxProd H`: the multiplicity of `μ + ν` in
`(G.boxProd H).charpoly` is at least the product of the multiplicities of `μ` and `ν`. -/
theorem rootMultiplicity_add_le_boxProd (G : Hypergraph V) (H : Hypergraph W) (μ ν : ℝ) :
    (charpoly G).rootMultiplicity μ * (charpoly H).rootMultiplicity ν ≤
      (charpoly (G.boxProd H)).rootMultiplicity (μ + ν) := by
  classical
  rw [← Polynomial.count_roots, ← Polynomial.count_roots, ← Polynomial.count_roots,
    roots_charpoly_boxProd, ← count_product]
  exact count_le_count_map _ (fun p ↦ p.1 + p.2) (μ, ν)

/-- Every sum `μ + ν` of roots of `G.charpoly` and `H.charpoly` is a root of
`(G.boxProd H).charpoly`. -/
theorem eval_charpoly_boxProd_add_eq_zero {G : Hypergraph V} {H : Hypergraph W} {μ ν : ℝ}
    (hμ : (charpoly G).eval μ = 0) (hν : (charpoly H).eval ν = 0) :
    (charpoly (G.boxProd H)).eval (μ + ν) = 0 := by
  have hmG := (Polynomial.rootMultiplicity_pos (monic_charpoly G).ne_zero).mpr hμ
  have hmH := (Polynomial.rootMultiplicity_pos (monic_charpoly H).ne_zero).mpr hν
  exact (Polynomial.rootMultiplicity_pos (monic_charpoly (G.boxProd H)).ne_zero).mp
    ((Nat.mul_pos hmG hmH).trans_le (rootMultiplicity_add_le_boxProd G H μ ν))

end BoxProdSpectrum

/-! ### 3. Single-Edge Complete Uniform Hypergraph `completeUniform n n` & Sum Counterexample -/

section CompleteUniformSelf

/-- Characteristic polynomial of `completeUniform n n` (`1 ≤ n`):
`(X - (n - 1)) * (X + 1) ^ (n - 1)`. -/
theorem completeUniform_self_charpoly {n : ℕ} (hn : 1 ≤ n) :
    charpoly (completeUniform n n) =
      (Polynomial.X - Polynomial.C ((n : ℝ) - 1)) * (Polynomial.X + 1) ^ (n - 1) := by
  classical
  let e : V(completeUniform n n) ≃ Fin n :=
    ⟨Subtype.val, fun i ↦ ⟨i, trivial⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  have hre : Matrix.reindex e e (adjMatrix (completeUniform n n)) =
      Matrix.vecMulVec (fun _ : Fin n ↦ (1 : ℝ)) (fun _ : Fin n ↦ (1 : ℝ)) -
        Matrix.scalar (Fin n) 1 := by
    ext i j; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply,
      Matrix.vecMulVec_apply, Matrix.scalar_apply]
    by_cases hij : i = j
    · subst hij; rw [adjMatrix_apply_self (completeUniform n n)]; simp
    · rw [adjMatrix_apply_of_ne (completeUniform n n) (fun h ↦ hij (e.symm.injective h)),
        Matrix.diagonal_apply_ne _ hij]
      have hset : {s ∈ E(completeUniform n n) | {i, j} ⊆ s} = {Set.univ} := by
        ext s; simp only [mem_completeUniform_edgeSet_iff, Set.mem_singleton_iff]
        exact ⟨fun ⟨hc, _⟩ ↦ Set.eq_of_subset_of_ncard_le (Set.subset_univ s) (by simp [hc]),
          fun hs ↦ by subst hs; simp⟩
      change (setDegree (completeUniform n n) {i, j} : ℝ) = _
      rw [setDegree_def, hset, Set.ncard_singleton]; norm_num
  rw [charpoly_eq_adjMatrix_charpoly (completeUniform n n),
    ← Matrix.charpoly_reindex e (adjMatrix (completeUniform n n)), hre,
    Matrix.charpoly_sub_scalar, Matrix.charpoly_vecMulVec, Fintype.card_fin,
    show ((fun _ : Fin n ↦ (1 : ℝ)) ⬝ᵥ (fun _ : Fin n ↦ (1 : ℝ))) = (n : ℝ) by simp [dotProduct],
    Polynomial.smul_eq_C_mul]
  simp only [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.mul_comp, Polynomial.X_comp,
    Polynomial.C_comp, Polynomial.C_1]
  rw [show (Polynomial.X + 1 : ℝ[X]) ^ n = (Polynomial.X + 1) ^ (n - 1) * (Polynomial.X + 1) by
      rw [← pow_succ, Nat.sub_add_cancel hn],
    show Polynomial.C (n : ℝ) = Polynomial.C ((n : ℝ) - 1) + 1 by
      rw [← Polynomial.C_1, ← map_add]; congr 1; ring]; ring

/-- Eigenvalue multiset of `completeUniform n n` (`1 ≤ n`): `n - 1` and `(n - 1)` copies of `-1`. -/
theorem roots_charpoly_completeUniform_self {n : ℕ} (hn : 1 ≤ n) :
    (charpoly (completeUniform n n)).roots =
      ((n : ℝ) - 1) ::ₘ Multiset.replicate (n - 1) (-1 : ℝ) := by
  rw [completeUniform_self_charpoly hn, show (Polynomial.X + 1 : ℝ[X]) =
    Polynomial.X - Polynomial.C (-1 : ℝ) by rw [map_neg, map_one, sub_neg_eq_add],
    Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))),
    Polynomial.roots_X_sub_C, Polynomial.roots_pow, Polynomial.roots_X_sub_C,
    Multiset.nsmul_singleton, Multiset.singleton_add]

/-- Adjacency energy of `completeUniform n n` (`1 ≤ n`): `E(K_n^[n]) = 2 (n - 1)`. -/
theorem completeUniform_self_energy {n : ℕ} (hn : 1 ≤ n) :
    energy (completeUniform n n) = 2 * ((n : ℝ) - 1) := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  rw [energy_eq_sum_abs_roots_charpoly (completeUniform n n),
    roots_charpoly_completeUniform_self hn, Multiset.map_cons, Multiset.sum_cons,
    Multiset.map_replicate, Multiset.sum_replicate, abs_of_nonneg hn0, nsmul_eq_mul, hcast]
  norm_num; ring
private lemma completeUniform_two_spec :
    (charpoly (completeUniform 2 2)).roots = (1 : ℝ) ::ₘ (-1 : ℝ) ::ₘ 0 ∧
      (charpoly (completeUniform 2 2)).rootMultiplicity 1 = 1 ∧
      (charpoly (completeUniform 2 2)).rootMultiplicity (-1) = 1 ∧
      (charpoly (completeUniform 2 2)).eval 1 = 0 ∧
      (charpoly (completeUniform 2 2)).eval (-1) = 0 := by
  classical
  have hr : (charpoly (completeUniform 2 2)).roots = (1 : ℝ) ::ₘ (-1 : ℝ) ::ₘ 0 := by
    simpa [show (2 : ℝ) - 1 = 1 by norm_num] using
      roots_charpoly_completeUniform_self (n := 2) (by omega)
  refine ⟨hr, ?_, ?_, by rw [completeUniform_self_charpoly (by omega)]; norm_num,
    by rw [completeUniform_self_charpoly (by omega)]; norm_num⟩ <;>
  · rw [← Polynomial.count_roots, hr]; norm_num [Multiset.count_cons]

/-- Disproof of the literal exact multiplicity `m_1 * m_2` claim for `boxProd` (witnessed on
`G = H = completeUniform 2 2`, where `1 + (-1) = 0` has multiplicity `2 ≠ 1 * 1`). -/
theorem not_forall_boxProd_rootMultiplicity_eq_mul :
    ¬ ∀ (n k : ℕ), 2 ≤ k → ∀ (G H : Hypergraph (Fin n)),
      G.IsUniform k → H.IsUniform k →
      ∀ μ ν : ℝ, (charpoly G).eval μ = 0 → (charpoly H).eval ν = 0 →
        (charpoly (G.boxProd H)).rootMultiplicity (μ + ν) =
          (charpoly G).rootMultiplicity μ * (charpoly H).rootMultiplicity ν := by
  classical intro hall
  obtain ⟨hroots, hm1, hm2, hev1, hev2⟩ := completeUniform_two_spec
  have hm12 :
      (charpoly ((completeUniform 2 2).boxProd (completeUniform 2 2))).rootMultiplicity
        (1 + (-1)) = 2 := by
    rw [← Polynomial.count_roots, roots_charpoly_boxProd, hroots]
    simp only [Multiset.product, Multiset.cons_bind, Multiset.zero_bind, Multiset.map_cons,
      Multiset.map_zero, Multiset.map_add, Multiset.count_add, Multiset.count_cons,
      Multiset.count_zero]; norm_num
  have heq := hall 2 2 le_rfl (completeUniform 2 2) (completeUniform 2 2)
    (isUniform_completeUniform 2 2) (isUniform_completeUniform 2 2) 1 (-1) hev1 hev2
  rw [hm1, hm2, hm12] at heq; omega

end CompleteUniformSelf

/-! ### 4. Ordered Hyperedges & Ordered Hypergraph Product (`orderedProd`) -/

section OrderedProd

variable {V W : Type*}

/-- The set `S_H(e)` of *ordered `k`-edges* of `e : Set V` (`Set.range α = e`). -/
def orderedEdges (k : ℕ) (e : Set V) : Set (Fin k → V) := {α | Set.range α = e}
lemma orderedEdges_def (k : ℕ) (e : Set V) : orderedEdges k e = {α | Set.range α = e} := rfl
@[simp, grind =] theorem mem_orderedEdges_iff {k : ℕ} {e : Set V} {α : Fin k → V} :
    α ∈ orderedEdges k e ↔ Set.range α = e := Iff.rfl

/-- For finite `e : Set V` with `e.ncard = k`, every `α ∈ orderedEdges k e` is injective. -/
theorem mem_orderedEdges_iff_injective {k : ℕ} {e : Set V} (he_fin : e.Finite)
    (he_card : e.ncard = k) {α : Fin k → V} :
    α ∈ orderedEdges k e ↔ Function.Injective α ∧ Set.range α = e := by
  rw [mem_orderedEdges_iff]; refine ⟨fun hrange ↦ ⟨?_, hrange⟩, fun h ↦ h.2⟩
  let _ : Fintype e := he_fin.fintype
  let α' : Fin k → e := fun i ↦ ⟨α i, hrange ▸ Set.mem_range_self i⟩
  have hsurj : Function.Surjective α' := fun ⟨x, hx⟩ ↦ by
    rw [← hrange] at hx; obtain ⟨i, rfl⟩ := hx; exact ⟨i, rfl⟩
  have hcard : Fintype.card (Fin k) = Fintype.card e := by
    rw [Fintype.card_fin, ← he_card, Set.ncard_eq_toFinset_card e he_fin]
    exact (Fintype.card_of_finset' _ fun _ ↦ he_fin.mem_toFinset).symm
  exact fun _ _ hij ↦ ((Fintype.bijective_iff_surjective_and_card α').mpr ⟨hsurj, hcard⟩).1
    (Subtype.ext hij)

/-- The *product* `α ⊗ β = {(α_1, β_1), …, (α_k, β_k)}` of two ordered `k`-tuples. -/
def orderedEdgeProd {k : ℕ} (α : Fin k → V) (β : Fin k → W) : Set (V × W) :=
  Set.range fun i ↦ (α i, β i)
lemma orderedEdgeProd_def {k : ℕ} (α : Fin k → V) (β : Fin k → W) :
    orderedEdgeProd α β = Set.range fun i ↦ (α i, β i) := rfl
@[simp, grind =] theorem mem_orderedEdgeProd_iff {k : ℕ} {α : Fin k → V} {β : Fin k → W}
    {p : V × W} : p ∈ orderedEdgeProd α β ↔ ∃ i : Fin k, α i = p.1 ∧ β i = p.2 := by
  rw [orderedEdgeProd_def, Set.mem_range]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, congrArg Prod.fst hi, congrArg Prod.snd hi⟩,
    fun ⟨i, h1, h2⟩ ↦ ⟨i, Prod.ext h1 h2⟩⟩
@[simp] theorem fst_image_orderedEdgeProd {k : ℕ} (α : Fin k → V) (β : Fin k → W) :
    Prod.fst '' orderedEdgeProd α β = Set.range α := by ext x; simp [orderedEdgeProd_def]
@[simp] theorem snd_image_orderedEdgeProd {k : ℕ} (α : Fin k → V) (β : Fin k → W) :
    Prod.snd '' orderedEdgeProd α β = Set.range β := by ext y; simp [orderedEdgeProd_def]

/-- The *ordered hypergraph product* `orderedProd k H G` (`H ⊗ G`) on vertex set `V(H) ×ˢ V(G)`
with hyperedges `orderedEdgeProd α β` (`α ∈ orderedEdges k e`, `β ∈ orderedEdges k e'`). -/
def orderedProd (k : ℕ) (H : Hypergraph V) (G : Hypergraph W) : Hypergraph (V × W) where
  vertexSet := V(H) ×ˢ V(G)
  edgeSet := {f | ∃ e ∈ E(H), ∃ e' ∈ E(G), ∃ α ∈ orderedEdges k e, ∃ β ∈ orderedEdges k e',
    f = orderedEdgeProd α β}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro f ⟨e, he, e', he', α, hα, β, hβ, rfl⟩ p hp
    obtain ⟨i, hi1, hi2⟩ := mem_orderedEdgeProd_iff.mp hp
    exact ⟨H.mem_vertexSet_of_mem_edgeSet he (by rw [← mem_orderedEdges_iff.mp hα]; exact ⟨i, hi1⟩),
      G.mem_vertexSet_of_mem_edgeSet he' (by rw [← mem_orderedEdges_iff.mp hβ]; exact ⟨i, hi2⟩)⟩
lemma orderedProd_def (k : ℕ) (H : Hypergraph V) (G : Hypergraph W) :
    orderedProd k H G = ⟨V(H) ×ˢ V(G),
      {f | ∃ e ∈ E(H), ∃ e' ∈ E(G), ∃ α ∈ orderedEdges k e, ∃ β ∈ orderedEdges k e',
        f = orderedEdgeProd α β},
      fun _ hf ↦ (orderedProd k H G).subset_vertexSet_of_mem_edgeSet hf⟩ := rfl
@[simp] theorem orderedProd_vertexSet (k : ℕ) (H : Hypergraph V) (G : Hypergraph W) :
    V(orderedProd k H G) = V(H) ×ˢ V(G) := rfl
@[grind =] theorem mem_orderedProd_vertexSet_iff {k : ℕ} {H : Hypergraph V} {G : Hypergraph W}
    {p : V × W} : p ∈ V(orderedProd k H G) ↔ p.1 ∈ V(H) ∧ p.2 ∈ V(G) := Iff.rfl
@[simp, grind =] theorem mem_orderedProd_edgeSet_iff {k : ℕ} {H : Hypergraph V} {G : Hypergraph W}
    {f : Set (V × W)} : f ∈ E(orderedProd k H G) ↔ ∃ e ∈ E(H), ∃ e' ∈ E(G),
      ∃ α ∈ orderedEdges k e, ∃ β ∈ orderedEdges k e', f = orderedEdgeProd α β := Iff.rfl

/-- If `H` is `k`-uniform, then `orderedProd k H G` is `k`-uniform for every `G`. -/
theorem IsUniform.orderedProd {H : Hypergraph V} {G : Hypergraph W} {k : ℕ}
    (hH : H.IsUniform k) : (orderedProd k H G).IsUniform k := by
  rintro f ⟨e, he, _, _, α, hα, β, _, rfl⟩
  have hα := ((mem_orderedEdges_iff_injective (hH.finite_of_mem he) (hH.ncard_eq he)).mp hα).1
  exact ⟨Set.finite_range _, by
    rw [orderedEdgeProd_def, Set.ncard_range_of_injective
      (fun _ _ hij ↦ hα (congrArg Prod.fst hij)), Nat.card_fin]⟩

/-- Canonical vertex-type equivalence `V(orderedProd k G H) ≃ V(G) × V(H)`. -/
def orderedProdVertEquiv (k : ℕ) (G : Hypergraph V) (H : Hypergraph W) :
    V(orderedProd k G H) ≃ V(G) × V(H) :=
  ⟨fun p ↦ (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩), fun q ↦ ⟨(q.1.1, q.2.1), ⟨q.1.2, q.2.2⟩⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩
lemma orderedProdVertEquiv_def (k : ℕ) (G : Hypergraph V) (H : Hypergraph W) :
    orderedProdVertEquiv k G H = ⟨fun p ↦ (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩),
      fun q ↦ ⟨(q.1.1, q.2.1), ⟨q.1.2, q.2.2⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl
theorem orderedProdVertEquiv_apply (k : ℕ) (G : Hypergraph V) (H : Hypergraph W)
    (p : V(orderedProd k G H)) :
    orderedProdVertEquiv k G H p = (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩) := rfl
theorem orderedProdVertEquiv_symm_apply (k : ℕ) (G : Hypergraph V) (H : Hypergraph W)
    (q : V(G) × V(H)) :
    (orderedProdVertEquiv k G H).symm q = ⟨(q.1.1, q.2.1), ⟨q.1.2, q.2.2⟩⟩ := rfl

private def pinTuple {U : Type*} {k : ℕ} (hk : 2 ≤ k) (x₁ x₂ : U)
    (γ : Fin (k - 2) → U) (i : Fin k) : U :=
  if _ : i.1 = 0 then x₁ else if _ : i.1 = 1 then x₂ else γ ⟨i.1 - 2, by omega⟩
private lemma pinTuple_zero {U : Type*} {k : ℕ} (hk : 2 ≤ k) (x₁ x₂ : U) (γ : Fin (k - 2) → U) :
    pinTuple hk x₁ x₂ γ ⟨0, by omega⟩ = x₁ := by simp [pinTuple]
private lemma pinTuple_one {U : Type*} {k : ℕ} (hk : 2 ≤ k) (x₁ x₂ : U) (γ : Fin (k - 2) → U) :
    pinTuple hk x₁ x₂ γ ⟨1, by omega⟩ = x₂ := by simp [pinTuple]
private lemma pinTuple_add_two {U : Type*} {k : ℕ} (hk : 2 ≤ k) (x₁ x₂ : U)
    (γ : Fin (k - 2) → U) (m : Fin (k - 2)) :
    pinTuple hk x₁ x₂ γ ⟨m.1 + 2, by omega⟩ = γ m := by simp [pinTuple]
private lemma range_pinTuple {U : Type*} {k : ℕ} (hk : 2 ≤ k) {s : Set U} {x₁ x₂ : U}
    (hsub : {x₁, x₂} ⊆ s) {γ : Fin (k - 2) → U} (hγ : Set.range γ = s \ {x₁, x₂}) :
    Set.range (pinTuple hk x₁ x₂ γ) = s := by
  ext x; refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨i, rfl⟩; by_cases h0 : i.1 = 0
    · simp only [pinTuple, h0, ↓reduceDIte]; exact hsub (Set.mem_insert x₁ {x₂})
    · by_cases h1 : i.1 = 1
      · simp only [pinTuple, h1, ↓reduceDIte]; exact hsub (Set.mem_insert_of_mem x₁ rfl)
      · simp only [pinTuple, h0, h1, ↓reduceDIte]
        exact (hγ ▸ Set.mem_range_self (⟨i.1 - 2, by omega⟩ : Fin (k - 2))).1
  · by_cases hx1 : x = x₁
    · subst hx1; exact ⟨⟨0, by omega⟩, pinTuple_zero hk _ _ _⟩
    · by_cases hx2 : x = x₂
      · subst hx2; exact ⟨⟨1, by omega⟩, pinTuple_one hk _ _ _⟩
      · obtain ⟨m, rfl⟩ : x ∈ Set.range γ := by rw [hγ]; exact ⟨hx, by simp [hx1, hx2]⟩
        exact ⟨⟨m.1 + 2, by omega⟩, pinTuple_add_two hk x₁ x₂ γ m⟩
private noncomputable def equivSdiffPair {U : Type*} {k : ℕ} {s : Set U}
    (hs_fin : s.Finite) (hs_card : s.ncard = k) {x₁ x₂ : U}
    (hsub : {x₁, x₂} ⊆ s) (hne : x₁ ≠ x₂) : Fin (k - 2) ≃ ↥(s \ {x₁, x₂}) := by
  have : Finite ↥(s \ {x₁, x₂}) := hs_fin.sdiff.to_subtype
  have hx1 : x₁ ∈ s := hsub (Set.mem_insert x₁ {x₂})
  have hx2 : x₂ ∈ s \ {x₁} := ⟨hsub (Set.mem_insert_of_mem x₁ rfl), by simp [hne.symm]⟩
  have hdiff : s \ {x₁, x₂} = (s \ {x₁}) \ {x₂} := by ext z; simp [and_assoc]
  exact (Finite.equivFinOfCardEq (by
    rw [Nat.card_coe_set_eq, hdiff, Set.ncard_sdiff_singleton_of_mem hx2,
      Set.ncard_sdiff_singleton_of_mem hx1, hs_card]; omega)).symm
private lemma orderedProd_fiber_ncard {k : ℕ} (hk : 2 ≤ k)
    {e : Set V} {e' : Set W} (he_fin : e.Finite) (he_card : e.ncard = k)
    (he'_fin : e'.Finite) (he'_card : e'.ncard = k)
    {v₁ v₂ : V} {u₁ u₂ : W} (hv_sub : {v₁, v₂} ⊆ e) (hu_sub : {u₁, u₂} ⊆ e')
    (hv : v₁ ≠ v₂) (hu : u₁ ≠ u₂) :
    let F : Set (Set (V × W)) :=
      {f | (∃ α ∈ orderedEdges k e, ∃ β ∈ orderedEdges k e', f = orderedEdgeProd α β) ∧
        {(v₁, u₁), (v₂, u₂)} ⊆ f}
    F.Finite ∧ F.ncard = (k - 2).factorial := by
  intro F
  let eqE := equivSdiffPair he_fin he_card hv_sub hv
  let eqE' := equivSdiffPair he'_fin he'_card hu_sub hu
  let α₀ : Fin k → V := pinTuple hk v₁ v₂ (fun m ↦ (eqE m).1)
  have hα₀_mem : α₀ ∈ orderedEdges k e := range_pinTuple hk hv_sub (by
    ext x; exact ⟨fun ⟨m, hm⟩ ↦ hm ▸ (eqE m).2, fun hx ↦ ⟨eqE.symm ⟨x, hx⟩, by simp⟩⟩)
  have hα₀_inj := ((mem_orderedEdges_iff_injective he_fin he_card).mp hα₀_mem).1
  let β_of : Equiv.Perm (Fin (k - 2)) → (Fin k → W) :=
    fun π ↦ pinTuple hk u₁ u₂ (fun m ↦ (eqE' (π m)).1)
  have hβ_mem : ∀ π : Equiv.Perm (Fin (k - 2)), β_of π ∈ orderedEdges k e' := fun π ↦
    range_pinTuple hk hu_sub (by ext y; exact ⟨fun ⟨m, hm⟩ ↦ hm ▸ (eqE' (π m)).2,
      fun hy ↦ ⟨π.symm (eqE'.symm ⟨y, hy⟩), by simp⟩⟩)
  let φ : Equiv.Perm (Fin (k - 2)) → Set (V × W) := fun π ↦ orderedEdgeProd α₀ (β_of π)
  have hφ_inj : Function.Injective φ := fun π₁ π₂ hφ ↦ Equiv.ext fun m ↦ by
    let idx : Fin k := ⟨m.1 + 2, by omega⟩
    have hmem : (α₀ idx, β_of π₁ idx) ∈ φ π₂ := hφ ▸ ⟨idx, rfl⟩
    obtain ⟨j, hj1, hj2⟩ := mem_orderedEdgeProd_iff.mp hmem
    obtain rfl : j = idx := hα₀_inj hj1
    simp only [β_of, idx, pinTuple_add_two] at hj2; exact eqE'.injective (Subtype.ext hj2.symm)
  have hF_eq : F = Set.range φ := by
    ext f; constructor
    · rintro ⟨⟨α, hα, β, hβ, rfl⟩, hfsub⟩
      have hβ_inj := ((mem_orderedEdges_iff_injective he'_fin he'_card).mp hβ).1
      have hsub_r : ∀ i : Fin k, ∃ j : Fin k, α j = α₀ i := fun i ↦ by
        rw [← Set.mem_range, mem_orderedEdges_iff.mp hα, ← mem_orderedEdges_iff.mp hα₀_mem]
        exact Set.mem_range_self i
      choose τ hτ using hsub_r
      have hτ_inj : Function.Injective τ := fun i₁ i₂ h ↦
        hα₀_inj ((hτ i₁).symm.trans ((congrArg α h).trans (hτ i₂)))
      let τE : Fin k ≃ Fin k := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ_inj)
      let β' : Fin k → W := fun i ↦ β (τ i)
      have hf_re : orderedEdgeProd α β = orderedEdgeProd α₀ β' := by
        rw [orderedEdgeProd_def, orderedEdgeProd_def, ← τE.surjective.range_comp]
        exact congrArg Set.range (funext fun i ↦ Prod.ext (hτ i) rfl)
      have hβ'_inj : Function.Injective β' := hβ_inj.comp hτ_inj
      obtain ⟨j₀, hj₀1, hj₀2⟩ := mem_orderedEdgeProd_iff.mp (hf_re ▸ hfsub (Set.mem_insert _ _))
      obtain rfl : j₀ = ⟨0, by omega⟩ := hα₀_inj (hj₀1.trans (pinTuple_zero hk v₁ v₂ _).symm)
      obtain ⟨j₁, hj₁1, hj₁2⟩ :=
        mem_orderedEdgeProd_iff.mp (hf_re ▸ hfsub (Set.mem_insert_of_mem _ rfl))
      obtain rfl : j₁ = ⟨1, by omega⟩ := hα₀_inj (hj₁1.trans (pinTuple_one hk v₁ v₂ _).symm)
      have hrem : ∀ m : Fin (k - 2), β' ⟨m.1 + 2, by omega⟩ ∈ e' \ {u₁, u₂} := fun m ↦
        ⟨(mem_orderedEdges_iff.mp hβ).subset (Set.mem_range_self _), by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; rintro (h1 | h2)
          · exact absurd (congrArg Fin.val (hβ'_inj (h1.trans hj₀2.symm))) (by simp)
          · exact absurd (congrArg Fin.val (hβ'_inj (h2.trans hj₁2.symm))) (by simp)⟩
      let g : Fin (k - 2) → Fin (k - 2) := fun m ↦ eqE'.symm ⟨β' ⟨m.1 + 2, by omega⟩, hrem m⟩
      have hg_inj : Function.Injective g := fun m₁ m₂ hg ↦ by
        have : m₁.1 + 2 = m₂.1 + 2 :=
          congrArg Fin.val (hβ'_inj (congrArg Subtype.val (eqE'.symm.injective hg)))
        exact Fin.ext (by omega)
      refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj), ?_⟩
      dsimp only [φ]; rw [hf_re]; congr 1; funext i
      by_cases hi0 : i.1 = 0
      · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]; simpa [β_of, pinTuple_zero] using hj₀2.symm
      · by_cases hi1 : i.1 = 1
        · rw [show i = ⟨1, by omega⟩ from Fin.ext hi1]; simpa [β_of, pinTuple_one] using hj₁2.symm
        · let m : Fin (k - 2) := ⟨i.1 - 2, by omega⟩
          rw [show i = ⟨m.1 + 2, by omega⟩ from Fin.ext (by dsimp [m]; omega)]
          simp only [β_of, pinTuple_add_two]; change (eqE' (g m)).1 = _; simp [g]
    · rintro ⟨π, rfl⟩
      exact ⟨⟨α₀, hα₀_mem, β_of π, hβ_mem π, rfl⟩, Set.insert_subset (mem_orderedEdgeProd_iff.mpr
        ⟨⟨0, by omega⟩, pinTuple_zero hk v₁ v₂ _, pinTuple_zero hk u₁ u₂ _⟩)
        (Set.singleton_subset_iff.mpr (mem_orderedEdgeProd_iff.mpr
          ⟨⟨1, by omega⟩, pinTuple_one hk v₁ v₂ _, pinTuple_one hk u₁ u₂ _⟩))⟩
  rw [hF_eq]; exact ⟨Set.finite_range φ, by
    rw [Set.ncard_range_of_injective hφ_inj, Nat.card_perm, Nat.card_fin]⟩

/-- Exact off-diagonal pair degree in `orderedProd k G H` when `v₁ ≠ v₂` and `u₁ ≠ u₂`. -/
theorem orderedProd_setDegree_pair_of_ne_of_ne {G : Hypergraph V} {H : Hypergraph W} {k : ℕ}
    (hk : 2 ≤ k) (hVG : V(G).Finite) (hVH : V(H).Finite)
    (hG : G.IsUniform k) (hH : H.IsUniform k)
    {v₁ v₂ : V} {u₁ u₂ : W} (hv : v₁ ≠ v₂) (hu : u₁ ≠ u₂) :
    setDegree (orderedProd k G H) {(v₁, u₁), (v₂, u₂)} =
      (k - 2).factorial * (setDegree G {v₁, v₂} * setDegree H {u₁, u₂}) := by
  classical
  let hSG := finite_edges_superset (H := G) hVG {v₁, v₂}
  let hSH := finite_edges_superset (H := H) hVH {u₁, u₂}
  let hSGH := finite_edges_superset (H := orderedProd k G H) (hVG.prod hVH) {(v₁, u₁), (v₂, u₂)}
  let F : Set V × Set W → Set (Set (V × W)) := fun p ↦
    {f | (∃ α ∈ orderedEdges k p.1, ∃ β ∈ orderedEdges k p.2, f = orderedEdgeProd α β) ∧
      {(v₁, u₁), (v₂, u₂)} ⊆ f}
  have hF : ∀ p ∈ hSG.toFinset ×ˢ hSH.toFinset, (F p).Finite ∧ (F p).ncard = (k - 2).factorial := by
    rintro ⟨e, e'⟩ hp; obtain ⟨he_m, he'_m⟩ := Finset.mem_product.mp hp
    obtain ⟨heE, hv_s⟩ := hSG.mem_toFinset.mp he_m; obtain ⟨he'E, hu_s⟩ := hSH.mem_toFinset.mp he'_m
    exact orderedProd_fiber_ncard hk (hG.finite_of_mem heE) (hG.ncard_eq heE)
      (hH.finite_of_mem he'E) (hH.ncard_eq he'E) hv_s hu_s hv hu
  let Ffin : Set V × Set W → Finset (Set (V × W)) := fun p ↦
    if hp : p ∈ hSG.toFinset ×ˢ hSH.toFinset then (hF p hp).1.toFinset else ∅
  have hbiUnion : hSGH.toFinset = (hSG.toFinset ×ˢ hSH.toFinset).biUnion Ffin := by
    ext f; rw [hSGH.mem_toFinset, Finset.mem_biUnion]; constructor
    · rintro ⟨hfE, hfsub⟩
      rcases mem_orderedProd_edgeSet_iff.mp hfE with ⟨e, heE, e', he'E, α, hα, β, hβ, rfl⟩
      have hp1 := hfsub (Set.mem_insert _ _); have hp2 := hfsub (Set.mem_insert_of_mem _ rfl)
      have hv_sub : {v₁, v₂} ⊆ e := by
        rw [← mem_orderedEdges_iff.mp hα, ← fst_image_orderedEdgeProd α β]
        exact Set.insert_subset ⟨_, hp1, rfl⟩ (Set.singleton_subset_iff.mpr ⟨_, hp2, rfl⟩)
      have hu_sub : {u₁, u₂} ⊆ e' := by
        rw [← mem_orderedEdges_iff.mp hβ, ← snd_image_orderedEdgeProd α β]
        exact Set.insert_subset ⟨_, hp1, rfl⟩ (Set.singleton_subset_iff.mpr ⟨_, hp2, rfl⟩)
      have hp_in : (e, e') ∈ hSG.toFinset ×ˢ hSH.toFinset := Finset.mem_product.mpr
        ⟨hSG.mem_toFinset.mpr ⟨heE, hv_sub⟩, hSH.mem_toFinset.mpr ⟨he'E, hu_sub⟩⟩
      exact ⟨(e, e'), hp_in, by
        simp only [Ffin, dite_eq_left hp_in, Set.Finite.mem_toFinset]
        exact ⟨⟨α, hα, β, hβ, rfl⟩, hfsub⟩⟩
    · rintro ⟨⟨e, e'⟩, hp_in, hfin_mem⟩
      simp only [Ffin, dite_eq_left hp_in, Set.Finite.mem_toFinset] at hfin_mem
      obtain ⟨he_in, he'_in⟩ := Finset.mem_product.mp hp_in
      obtain ⟨⟨α, hα, β, hβ, rfl⟩, hfsub⟩ := hfin_mem
      exact ⟨⟨e, (hSG.mem_toFinset.mp he_in).1, e', (hSH.mem_toFinset.mp he'_in).1,
        α, hα, β, hβ, rfl⟩, hfsub⟩
  have hdisj : Set.PairwiseDisjoint (↑(hSG.toFinset ×ˢ hSH.toFinset) : Set (Set V × Set W)) Ffin :=
    fun ⟨e₁, e₁'⟩ hp₁ ⟨e₂, e₂'⟩ hp₂ hne ↦ Finset.disjoint_left.mpr fun f hf₁ hf₂ ↦ by
      simp only [Finset.mem_coe] at hp₁ hp₂
      simp only [Ffin, dite_eq_left hp₁, dite_eq_left hp₂, Set.Finite.mem_toFinset] at hf₁ hf₂
      obtain ⟨⟨α₁, hα₁, β₁, hβ₁, rfl⟩, -⟩ := hf₁; obtain ⟨⟨α₂, hα₂, β₂, hβ₂, heq⟩, -⟩ := hf₂
      exact hne (Prod.ext
        (by simpa [mem_orderedEdges_iff.mp hα₁, mem_orderedEdges_iff.mp hα₂] using
          congrArg (Prod.fst '' ·) heq)
        (by simpa [mem_orderedEdges_iff.mp hβ₁, mem_orderedEdges_iff.mp hβ₂] using
          congrArg (Prod.snd '' ·) heq))
  rw [setDegree_def, setDegree_def, setDegree_def,
    Set.ncard_eq_toFinset_card _ hSGH, Set.ncard_eq_toFinset_card _ hSG,
    Set.ncard_eq_toFinset_card _ hSH, hbiUnion, Finset.card_biUnion hdisj]
  have hcard_each : ∀ p ∈ hSG.toFinset ×ˢ hSH.toFinset, #(Ffin p) = (k - 2).factorial := by
    intro p hp; simp only [Ffin, dite_eq_left hp, ← Set.ncard_eq_toFinset_card _ (hF p hp).1]
    exact (hF p hp).2
  rw [Finset.sum_congr rfl hcard_each, Finset.sum_const, Finset.card_product, smul_eq_mul, mul_comm]

private lemma orderedProd_setDegree_eq_zero_of_coord_eq {G : Hypergraph V} {H : Hypergraph W}
    {k : ℕ} (hG : G.IsUniform k) (hH : H.IsUniform k) {p q : V × W} (hpq : p ≠ q)
    (hc : p.1 = q.1 ∨ p.2 = q.2) : setDegree (orderedProd k G H) {p, q} = 0 := by
  have hemp : {f ∈ E(orderedProd k G H) | {p, q} ⊆ f} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun f ⟨hfE, hfsub⟩ ↦ hpq <| by
      rcases mem_orderedProd_edgeSet_iff.mp hfE with ⟨e, heE, e', he'E, α, hα, β, hβ, rfl⟩
      obtain ⟨i, hi1, hi2⟩ := mem_orderedEdgeProd_iff.mp (hfsub (Set.mem_insert _ _))
      obtain ⟨j, hj1, hj2⟩ := mem_orderedEdgeProd_iff.mp (hfsub (Set.mem_insert_of_mem _ rfl))
      have hij : i = j := hc.elim
        (fun h1 ↦ ((mem_orderedEdges_iff_injective (hG.finite_of_mem heE)
          (hG.ncard_eq heE)).mp hα).1 ((hi1.trans h1).trans hj1.symm))
        (fun h2 ↦ ((mem_orderedEdges_iff_injective (hH.finite_of_mem he'E)
          (hH.ncard_eq he'E)).mp hβ).1 ((hi2.trans h2).trans hj2.symm))
      subst hij; exact Prod.ext (hi1.symm.trans hj1) (hi2.symm.trans hj2)
  rw [setDegree_def, hemp, Set.ncard_empty]

/-- Scaled Kronecker-product identity for `A(orderedProd k G H)` under `orderedProdVertEquiv`:
`A(orderedProd k G H) = (k - 2)! • (A(G) ⊗ₖ A(H))` for finite `k`-uniform `G, H` (`2 ≤ k`). -/
theorem reindex_orderedProd_adjMatrix {G : Hypergraph V} {H : Hypergraph W} {k : ℕ}
    (hk : 2 ≤ k) (hVG : V(G).Finite) (hVH : V(H).Finite)
    (hG : G.IsUniform k) (hH : H.IsUniform k) :
    Matrix.reindex (orderedProdVertEquiv k G H) (orderedProdVertEquiv k G H)
      (adjMatrix (orderedProd k G H)) =
      ((k - 2).factorial : ℝ) • Matrix.kroneckerMap (· * ·) (adjMatrix G) (adjMatrix H) := by
  ext ⟨v₁, u₁⟩ ⟨v₂, u₂⟩
  change adjMatrix (orderedProd k G H) ((orderedProdVertEquiv k G H).symm (v₁, u₁))
      ((orderedProdVertEquiv k G H).symm (v₂, u₂)) =
    ((k - 2).factorial : ℝ) * (adjMatrix G v₁ v₂ * adjMatrix H u₁ u₂)
  by_cases hp : (v₁, u₁) = (v₂, u₂)
  · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    rw [adjMatrix_apply_self (orderedProd k G H), adjMatrix_apply_self G, zero_mul, mul_zero]
  · rw [adjMatrix_apply_of_ne (orderedProd k G H)
      (fun h ↦ hp ((orderedProdVertEquiv k G H).symm.injective h))]
    change (setDegree (orderedProd k G H) {(v₁.1, u₁.1), (v₂.1, u₂.1)} : ℝ) = _
    by_cases hv : v₁ = v₂
    · subst hv; rw [adjMatrix_apply_self G, zero_mul, mul_zero,
        orderedProd_setDegree_eq_zero_of_coord_eq hG hH
          (fun h ↦ hp (Prod.ext rfl (Subtype.ext (Prod.mk.inj h).2))) (Or.inl rfl), Nat.cast_zero]
    · by_cases hu : u₁ = u₂
      · subst hu; rw [adjMatrix_apply_self H, mul_zero, mul_zero,
          orderedProd_setDegree_eq_zero_of_coord_eq hG hH
            (fun h ↦ hp (Prod.ext (Subtype.ext (Prod.mk.inj h).1) rfl)) (Or.inr rfl), Nat.cast_zero]
      · rw [adjMatrix_apply_of_ne G hv, adjMatrix_apply_of_ne H hu,
          orderedProd_setDegree_pair_of_ne_of_ne hk hVG hVH hG hH
            (fun h ↦ hv (Subtype.ext h)) (fun h ↦ hu (Subtype.ext h))]
        push_cast; rfl

/-! ### 5. Spectrum of `orderedProd k G H` & Sharpness Counterexamples -/

/-- Exact eigenvalue multiset of `orderedProd k G H` for finite `k`-uniform `G, H` (`2 ≤ k`):
scaled products `(k - 2)! * (μ * ν)` of the characteristic roots of `G` and `H`. -/
theorem roots_charpoly_orderedProd {G : Hypergraph V} {H : Hypergraph W} {k : ℕ}
    (hk : 2 ≤ k) (hVG : V(G).Finite) (hVH : V(H).Finite)
    (hG : G.IsUniform k) (hH : H.IsUniform k) :
    (charpoly (orderedProd k G H)).roots =
      (Multiset.product (charpoly G).roots (charpoly H).roots).map
        fun p ↦ ((k - 2).factorial : ℝ) * (p.1 * p.2) := by
  classical
  let _ : Fintype V(G) := hVG.fintype
  let _ : Fintype V(H) := hVH.fintype
  let _ : Fintype V(orderedProd k G H) := (hVG.prod hVH).fintype
  have hcp : charpoly (orderedProd k G H) =
      (((k - 2).factorial : ℝ) • (adjMatrix G ⊗ₖ adjMatrix H)).charpoly := by
    rw [charpoly_eq_adjMatrix_charpoly (orderedProd k G H),
      ← reindex_orderedProd_adjMatrix hk hVG hVH hG hH, Matrix.charpoly_reindex]
  rw [hcp, charpoly_eq_adjMatrix_charpoly G, charpoly_eq_adjMatrix_charpoly H]
  exact roots_charpoly_smul_kronecker (isHermitian_adjMatrix G) (isHermitian_adjMatrix H) _

/-- Sharp multiplicity lower bound for `(k - 2)! * (μ * ν)` in `(orderedProd k G H).charpoly`. -/
theorem rootMultiplicity_mul_le_orderedProd {G : Hypergraph V} {H : Hypergraph W} {k : ℕ}
    (hk : 2 ≤ k) (hVG : V(G).Finite) (hVH : V(H).Finite)
    (hG : G.IsUniform k) (hH : H.IsUniform k) (μ ν : ℝ) :
    (charpoly G).rootMultiplicity μ * (charpoly H).rootMultiplicity ν ≤
      (charpoly (orderedProd k G H)).rootMultiplicity (((k - 2).factorial : ℝ) * (μ * ν)) := by
  classical
  rw [← Polynomial.count_roots, ← Polynomial.count_roots, ← Polynomial.count_roots,
    roots_charpoly_orderedProd hk hVG hVH hG hH, ← count_product]
  exact count_le_count_map _ (fun p ↦ ((k - 2).factorial : ℝ) * (p.1 * p.2)) (μ, ν)

/-- For finite `k`-uniform `G, H` (`2 ≤ k`), `(k - 2)! * (μ * ν)` is a root of
`(orderedProd k G H).charpoly` whenever `μ` and `ν` are roots of `G.charpoly` and `H.charpoly`. -/
theorem eval_charpoly_orderedProd_eq_zero {G : Hypergraph V} {H : Hypergraph W} {k : ℕ}
    (hk : 2 ≤ k) (hVG : V(G).Finite) (hVH : V(H).Finite)
    (hG : G.IsUniform k) (hH : H.IsUniform k) {μ ν : ℝ}
    (hμ : (charpoly G).eval μ = 0) (hν : (charpoly H).eval ν = 0) :
    (charpoly (orderedProd k G H)).eval (((k - 2).factorial : ℝ) * (μ * ν)) = 0 := by
  have hmG := (Polynomial.rootMultiplicity_pos (monic_charpoly G).ne_zero).mpr hμ
  have hmH := (Polynomial.rootMultiplicity_pos (monic_charpoly H).ne_zero).mpr hν
  exact (Polynomial.rootMultiplicity_pos (monic_charpoly (orderedProd k G H)).ne_zero).mp
    ((Nat.mul_pos hmG hmH).trans_le (rootMultiplicity_mul_le_orderedProd hk hVG hVH hG hH μ ν))

/-- Unscaled multiplicity lower bound for `orderedProd k G H` when `2 ≤ k ≤ 3`. -/
theorem rootMultiplicity_mul_le_orderedProd_of_le_three {G : Hypergraph V} {H : Hypergraph W}
    {k : ℕ} (hk₂ : 2 ≤ k) (hk₃ : k ≤ 3) (hVG : V(G).Finite) (hVH : V(H).Finite)
    (hG : G.IsUniform k) (hH : H.IsUniform k) (μ ν : ℝ) :
    (charpoly G).rootMultiplicity μ * (charpoly H).rootMultiplicity ν ≤
      (charpoly (orderedProd k G H)).rootMultiplicity (μ * ν) := by
  have hfac : (k - 2).factorial = 1 := by
    rcases (by omega : k - 2 = 0 ∨ k - 2 = 1) with h | h <;> simp [h]
  simpa [hfac] using rootMultiplicity_mul_le_orderedProd hk₂ hVG hVH hG hH μ ν

/-- Disproof of the literal unscaled eigenvalue claim `μ * ν` for `orderedProd k G H` (witnessed at
`k = 4` on `completeUniform 4 4`, where `3` is an eigenvalue yet `3 * 3 = 9` is not). -/
theorem not_forall_orderedProd_eval_charpoly_mul_eq_zero :
    ¬ ∀ (n k : ℕ), 2 ≤ k → ∀ (G H : Hypergraph (Fin n)),
      G.IsUniform k → H.IsUniform k →
      ∀ μ ν : ℝ, (charpoly G).eval μ = 0 → (charpoly H).eval ν = 0 →
        (charpoly (orderedProd k G H)).eval (μ * ν) = 0 := by
  intro hall
  have hroots : (charpoly (completeUniform 4 4)).roots =
      (3 : ℝ) ::ₘ Multiset.replicate 3 (-1 : ℝ) := by
    simpa [show (4 : ℝ) - 1 = 3 by norm_num] using
      roots_charpoly_completeUniform_self (n := 4) (by omega)
  have hev3 : (charpoly (completeUniform 4 4)).eval 3 = 0 := by
    rw [completeUniform_self_charpoly (by omega)]; norm_num
  have hu := isUniform_completeUniform 4 4; have hV := Set.toFinite V(completeUniform 4 4)
  have heval := hall 4 4 (by omega) (completeUniform 4 4) (completeUniform 4 4) hu hu 3 3 hev3 hev3
  have hmem := (Polynomial.mem_roots
    (monic_charpoly (orderedProd 4 (completeUniform 4 4) (completeUniform 4 4))).ne_zero).mpr
    heval
  rw [roots_charpoly_orderedProd (by omega : 2 ≤ 4) hV hV hu hu, hroots] at hmem
  obtain ⟨⟨a, b⟩, hab, hmul⟩ := Multiset.mem_map.mp hmem
  obtain ⟨ha, hb⟩ := Multiset.mem_product.mp hab
  simp only [Multiset.mem_cons, Multiset.mem_replicate] at ha hb
  rw [show ((4 - 2 : ℕ).factorial : ℝ) = 2 by norm_num [Nat.factorial]] at hmul
  rcases ha with rfl | ⟨-, rfl⟩ <;> rcases hb with rfl | ⟨-, rfl⟩ <;> norm_num at hmul

/-- Disproof of the literal exact multiplicity `m_1 * m_2` claim for `orderedProd 2` (witnessed on
`completeUniform 2 2`, where `1 * 1 = (-1) * (-1) = 1` has multiplicity `2 ≠ 1 * 1`). -/
theorem not_forall_orderedProd_two_rootMultiplicity_eq_mul :
    ¬ ∀ (n : ℕ) (G H : Hypergraph (Fin n)),
      G.IsUniform 2 → H.IsUniform 2 →
      ∀ μ ν : ℝ, (charpoly G).eval μ = 0 → (charpoly H).eval ν = 0 →
        (charpoly (orderedProd 2 G H)).rootMultiplicity (μ * ν) =
          (charpoly G).rootMultiplicity μ * (charpoly H).rootMultiplicity ν := by
  classical intro hall
  obtain ⟨hroots, hm1, -, hev1, -⟩ := completeUniform_two_spec
  have hu := isUniform_completeUniform 2 2; have hV := Set.toFinite V(completeUniform 2 2)
  have hm11 :
      (charpoly (orderedProd 2 (completeUniform 2 2) (completeUniform 2 2))).rootMultiplicity
        (1 * 1) = 2 := by
    rw [← Polynomial.count_roots, roots_charpoly_orderedProd le_rfl hV hV hu hu, hroots]
    simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_mul, Multiset.product,
      Multiset.cons_bind, Multiset.zero_bind, Multiset.map_cons, Multiset.map_zero,
      Multiset.map_add, Multiset.count_add, Multiset.count_cons, Multiset.count_zero]; norm_num
  have heq := hall 2 (completeUniform 2 2) (completeUniform 2 2) hu hu 1 1 hev1 hev1
  rw [hm1, hm11] at heq; omega

end OrderedProd

/-! ### 6. Evenness of Rational Hypergraph Energy & Radical Obstructions -/

section EnergyParityAndRadicals

variable {V : Type*}

/-- Half the adjacency energy `H.energy / 2` equals the sum of positive adjacency eigenvalues and
is therefore an algebraic integer (`IsIntegral ℤ`). -/
theorem isIntegral_half_energy (H : Hypergraph V) : IsIntegral ℤ (energy H / 2) := by
  classical
  have h2 := energy_eq_two_mul_sum_pos_eigenvalues H
  rw [show energy H / 2 = ∑ i : Fin H.order,
    if 0 < adjEigenvalues H i then adjEigenvalues H i else 0 by linarith]
  refine IsIntegral.sum _ fun i _ ↦ ?_
  by_cases h : 0 < adjEigenvalues H i <;> simp [h, isIntegral_adjEigenvalues H i, isIntegral_zero]

/-- If `H.energy` is rational (`H.energy = (q : ℝ)`), then `q` is an even integer. -/
theorem exists_even_int_of_energy_eq_rat {H : Hypergraph V} {q : ℚ} (hq : energy H = (q : ℝ)) :
    ∃ m : ℤ, Even m ∧ (m : ℚ) = q := by
  have hint : IsIntegral ℤ (((q / 2 : ℚ) : ℝ)) :=
    (show ((q / 2 : ℚ) : ℝ) = energy H / 2 by push_cast; rw [hq]) ▸ isIntegral_half_energy H
  obtain ⟨k, hk⟩ := hint.mem_range_ratCast_iff.mp ⟨q / 2, rfl⟩
  have hkq : (k : ℚ) = q / 2 := Rat.cast_injective (α := ℝ) (by exact_mod_cast hk)
  refine ⟨2 * k, ⟨k, two_mul k⟩, ?_⟩; push_cast; linarith

/-- If `H.energy` equals an integer `m`, then `m` is even. -/
theorem even_of_energy_eq_int {H : Hypergraph V} {m : ℤ} (hm : energy H = (m : ℝ)) : Even m := by
  obtain ⟨m', heven, hm'⟩ := exists_even_int_of_energy_eq_rat (H := H) (q := (m : ℚ))
    (by simpa using hm)
  exact Int.cast_injective hm' ▸ heven

/-- For every hypergraph `H`, `1 ≤ p`, `q ≤ p - 1`, and odd `t`, `H.energy ^ p ≠ 2 ^ q * t`. -/
theorem pow_energy_ne_two_pow_mul_odd (H : Hypergraph V) {p q : ℕ} {t : ℤ}
    (hp : 1 ≤ p) (hq : q ≤ p - 1) (ht : Odd t) : energy H ^ p ≠ (2 : ℝ) ^ q * (t : ℝ) := by
  intro heq; set s : ℝ := energy H / 2; set d : ℕ := p - q
  have hs_pow : IsIntegral ℤ (s ^ p) := (isIntegral_half_energy H).pow p
  rw [show energy H = 2 * s by ring, mul_pow] at heq
  have h2p : (2 : ℝ) ^ p = (2 : ℝ) ^ q * (2 : ℝ) ^ d := by rw [show p = q + d by omega, pow_add]
  have hcancel : (2 : ℝ) ^ d * s ^ p = (t : ℝ) :=
    mul_left_cancel₀ (pow_ne_zero q (by norm_num : (2 : ℝ) ≠ 0))
      (by rw [← mul_assoc, ← h2p, heq])
  have hs_rat : s ^ p = (((t : ℚ) / (2 : ℚ) ^ d : ℚ) : ℝ) := by
    push_cast; exact eq_div_of_mul_eq (pow_ne_zero d (by norm_num : (2 : ℝ) ≠ 0)) (by linarith)
  obtain ⟨z, hz⟩ := (hs_rat ▸ hs_pow).mem_range_ratCast_iff.mp ⟨(t : ℚ) / (2 : ℚ) ^ d, rfl⟩
  have hzr : (z : ℝ) = s ^ p := (by exact_mod_cast hz : (z : ℝ) = _).trans hs_rat.symm
  have htz : (2 : ℤ) ^ d * z = t := Int.cast_injective (α := ℝ) (by push_cast; rw [hzr, hcancel])
  exact Int.not_even_iff_odd.mpr ht ⟨(2 : ℤ) ^ (d - 1) * z, by
    calc t = (2 : ℤ) ^ ((d - 1) + 1) * z := by rw [← show d = (d - 1) + 1 by omega, htz]
      _ = (2 : ℤ) ^ (d - 1) * z + (2 : ℤ) ^ (d - 1) * z := by ring⟩

/-- Radical-equation form: if `r ^ p = 2 ^ q * t` with `1 ≤ p`, `q ≤ p - 1`, and `Odd t`, then
`H.energy ≠ r`. -/
theorem energy_ne_of_pow_eq_two_pow_mul_odd (H : Hypergraph V) {p q : ℕ} {t : ℤ} {r : ℝ}
    (hp : 1 ≤ p) (hq : q ≤ p - 1) (ht : Odd t) (hr : r ^ p = (2 : ℝ) ^ q * (t : ℝ)) :
    energy H ≠ r := fun heq ↦ pow_energy_ne_two_pow_mul_odd H hp hq ht (heq ▸ hr)

/-- Real `p`-th root form: for `1 ≤ p`, `q ≤ p - 1`, and `0 ≤ t` odd,
`H.energy ≠ (2 ^ q * t) ^ (1 / p)`. -/
theorem energy_ne_two_pow_mul_odd_rpow (H : Hypergraph V) {p q : ℕ} {t : ℤ}
    (hp : 1 ≤ p) (hq : q ≤ p - 1) (ht0 : 0 ≤ t) (ht : Odd t) :
    energy H ≠ ((2 : ℝ) ^ q * (t : ℝ)) ^ ((1 : ℝ) / (p : ℝ)) := by
  have ha0 : 0 ≤ (2 : ℝ) ^ q * (t : ℝ) := mul_nonneg (by positivity) (by exact_mod_cast ht0)
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact energy_ne_of_pow_eq_two_pow_mul_odd H hp hq ht (by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha0, div_mul_cancel₀ 1 hp_ne, Real.rpow_one])

/-- The adjacency energy of a hypergraph is never an odd integer. -/
theorem energy_ne_odd_int (H : Hypergraph V) {t : ℤ} (ht : Odd t) : energy H ≠ (t : ℝ) := by
  simpa using pow_energy_ne_two_pow_mul_odd H (p := 1) (q := 0) le_rfl le_rfl ht

/-- Concrete evaluation on `completeUniform 3 3`: `3`-uniform of order `3` with integer energy `4`
(`Even (4 : ℤ)`), avoiding dyadic-odd radicals such as `√6`. -/
theorem completeUniform_three_energy_witness :
    (completeUniform 3 3).IsUniform 3 ∧ (completeUniform 3 3).order = 3 ∧
      energy (completeUniform 3 3) = ((4 : ℤ) : ℝ) ∧ Even (4 : ℤ) ∧
      energy (completeUniform 3 3) ≠
        ((2 : ℝ) ^ (1 : ℕ) * ((3 : ℤ) : ℝ)) ^ ((1 : ℝ) / (2 : ℝ)) := by
  have henergy : energy (completeUniform 3 3) = ((4 : ℤ) : ℝ) := by
    rw [completeUniform_self_energy (by omega)]; norm_num
  exact ⟨isUniform_completeUniform 3 3, completeUniform_order 3 3, henergy,
    even_of_energy_eq_int henergy,
    energy_ne_two_pow_mul_odd_rpow (completeUniform 3 3) (p := 2) (q := 1) (t := 3)
      (by omega) (by omega) (by omega) ⟨1, by ring⟩⟩

end EnergyParityAndRadicals

/-! ### 7. Concrete `3`-Graph Sum and Ordered-Product Examples -/

section ConcreteThreeGraphExamples

/-- Two-edge `3`-uniform hypergraph on `Fin 4` with `E = {{0, 1, 2}, {1, 2, 3}}`. -/
def twoEdgeThreeGraph : Hypergraph (Fin 4) :=
  ⟨Set.univ, {{0, 1, 2}, {1, 2, 3}}, fun _ _ ↦ Set.subset_univ _⟩
lemma twoEdgeThreeGraph_def :
    twoEdgeThreeGraph = ⟨Set.univ, {{0, 1, 2}, {1, 2, 3}}, fun _ _ ↦ Set.subset_univ _⟩ := rfl
@[simp] theorem twoEdgeThreeGraph_vertexSet : V(twoEdgeThreeGraph) = Set.univ := rfl
@[simp] theorem twoEdgeThreeGraph_edgeSet : E(twoEdgeThreeGraph) = {{0, 1, 2}, {1, 2, 3}} := rfl
/-- Single-edge `3`-uniform hypergraph on `Fin 3` with `E = {{0, 1, 2}}`. -/
def singleEdgeThreeGraph : Hypergraph (Fin 3) := ⟨Set.univ, {{0, 1, 2}}, fun _ _ _ _ ↦ trivial⟩
lemma singleEdgeThreeGraph_def :
    singleEdgeThreeGraph = ⟨Set.univ, {{0, 1, 2}}, fun _ _ _ _ ↦ trivial⟩ := rfl
@[simp] theorem singleEdgeThreeGraph_vertexSet : V(singleEdgeThreeGraph) = Set.univ := rfl
@[simp] theorem singleEdgeThreeGraph_edgeSet : E(singleEdgeThreeGraph) = {{0, 1, 2}} := rfl

private lemma ncard_triple_eq_three {α : Type*} {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Set α).ncard = 3 := by
  rw [Set.ncard_insert_of_notMem (by simp [hab, hac]), Set.ncard_pair hbc]
private lemma orderedEdgeProd_perm_spec (a b c : Fin 4)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({f | ∃ α ∈ orderedEdges 3 ({a, b, c} : Set (Fin 4)),
      ∃ β ∈ orderedEdges 3 ({0, 1, 2} : Set (Fin 3)), f = orderedEdgeProd α β} =
      Set.range fun π : Equiv.Perm (Fin 3) ↦ orderedEdgeProd (![a, b, c] : Fin 3 → Fin 4) π) ∧
    Function.Injective
      (fun π : Equiv.Perm (Fin 3) ↦ orderedEdgeProd (![a, b, c] : Fin 3 → Fin 4) π) := by
  let u : Fin 3 → Fin 4 := ![a, b, c]
  have hu : u ∈ orderedEdges 3 {a, b, c} := Set.ext fun x ↦
    ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [u, hi.symm], fun hx ↦ by
      rcases hx with rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, by simp [u]⟩, ⟨2, by simp [u]⟩]⟩
  have hu_inj := ((mem_orderedEdges_iff_injective (Set.toFinite _)
    (ncard_triple_eq_three hab hac hbc)).mp hu).1
  have hv_univ : ({0, 1, 2} : Set (Fin 3)) = Set.univ := by ext y; fin_cases y <;> simp
  refine ⟨Set.ext fun f ↦ ⟨?_, fun ⟨π, hf⟩ ↦ ⟨u, hu, π, ?_, hf.symm⟩⟩, fun π₁ π₂ h ↦ ?_⟩
  · rintro ⟨α, hα, β, hβ, rfl⟩
    have hsub : ∀ i, ∃ j, α j = u i := fun i ↦ by
      rw [← Set.mem_range, mem_orderedEdges_iff.mp hα, ← mem_orderedEdges_iff.mp hu]; exact ⟨i, rfl⟩
    choose τ hτ_eq using hsub
    have hτ : Function.Bijective τ := Finite.injective_iff_bijective.mp fun _ _ h ↦
      hu_inj ((hτ_eq _).symm.trans ((congrArg α h).trans (hτ_eq _)))
    have hβ_bij : Function.Bijective β := Finite.surjective_iff_bijective.mp
      (Set.range_eq_univ.mp ((mem_orderedEdges_iff.mp hβ).trans hv_univ))
    refine ⟨(Equiv.ofBijective τ hτ).trans (Equiv.ofBijective β hβ_bij), ?_⟩; dsimp only
    rw [orderedEdgeProd_def, orderedEdgeProd_def]
    conv_rhs => rw [← (Equiv.ofBijective τ hτ).surjective.range_comp]
    exact congrArg Set.range (funext fun i ↦ Prod.ext (hτ_eq i).symm rfl)
  · rw [mem_orderedEdges_iff, hv_univ]; exact π.surjective.range_eq
  · refine Equiv.ext fun i ↦ ?_
    obtain ⟨j, hj1, hj2⟩ := mem_orderedEdgeProd_iff.mp ((Set.ext_iff.mp h (u i, π₁ i)).mp ⟨i, rfl⟩)
    exact (hu_inj hj1 ▸ hj2).symm

/-- `twoEdgeThreeGraph` is `3`-uniform. -/
theorem isUniform_twoEdgeThreeGraph : twoEdgeThreeGraph.IsUniform 3 := by
  rintro e (rfl | rfl) <;>
    exact ⟨Set.toFinite _, ncard_triple_eq_three (by decide) (by decide) (by decide)⟩

/-- `singleEdgeThreeGraph` is `3`-uniform. -/
theorem isUniform_singleEdgeThreeGraph : singleEdgeThreeGraph.IsUniform 3 := by
  rintro e rfl; exact ⟨Set.toFinite _, ncard_triple_eq_three (by decide) (by decide) (by decide)⟩

/-- The sum `twoEdgeThreeGraph.boxProd singleEdgeThreeGraph` is `3`-uniform. -/
theorem isUniform_twoEdgeThreeGraph_boxProd :
    (twoEdgeThreeGraph.boxProd singleEdgeThreeGraph).IsUniform 3 :=
  isUniform_twoEdgeThreeGraph.boxProd isUniform_singleEdgeThreeGraph

/-- The sum `twoEdgeThreeGraph.boxProd singleEdgeThreeGraph` has order `12`. -/
theorem twoEdgeThreeGraph_boxProd_order :
    (twoEdgeThreeGraph.boxProd singleEdgeThreeGraph).order = 12 := by simp [order_def]

/-- The sum `twoEdgeThreeGraph.boxProd singleEdgeThreeGraph` has `10` hyperedges. -/
theorem twoEdgeThreeGraph_boxProd_size :
    (twoEdgeThreeGraph.boxProd singleEdgeThreeGraph).size = 10 := by
  let gL : Bool × Fin 3 → Set (Fin 4 × Fin 3) :=
    fun p ↦ (if p.1 then ({0, 1, 2} : Set (Fin 4)) else {1, 2, 3}) ×ˢ {p.2}
  let gR : Fin 4 → Set (Fin 4 × Fin 3) := fun v ↦ {v} ×ˢ {0, 1, 2}
  have h012 : ({0, 1, 2} : Set (Fin 3)) = Set.univ := by ext w; fin_cases w <;> simp
  have hE : E(twoEdgeThreeGraph.boxProd singleEdgeThreeGraph) = Set.range gL ∪ Set.range gR := by
    ext f; simp only [mem_boxProd_edgeSet_iff, twoEdgeThreeGraph_edgeSet,
      singleEdgeThreeGraph_edgeSet, twoEdgeThreeGraph_vertexSet, singleEdgeThreeGraph_vertexSet,
      Set.mem_univ, true_and, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
      exists_eq_left, Set.mem_union, Set.mem_range, gL, gR]
    constructor
    · rintro ((⟨w, rfl⟩ | ⟨w, rfl⟩) | ⟨v, rfl⟩)
      exacts [.inl ⟨(true, w), rfl⟩, .inl ⟨(false, w), rfl⟩, .inr ⟨v, rfl⟩]
    · rintro (⟨⟨b, w⟩, rfl⟩ | ⟨v, rfl⟩)
      exacts [by cases b <;> [exact .inl (.inr ⟨w, rfl⟩); exact .inl (.inl ⟨w, rfl⟩)],
        .inr ⟨v, rfl⟩]
  have hgL : Function.Injective gL := fun ⟨b₁, w₁⟩ ⟨b₂, w₂⟩ h ↦ by
    have h1 := (Set.ext_iff.mp h ((1 : Fin 4), w₁)).mp ⟨by cases b₁ <;> simp, rfl⟩
    obtain rfl : w₁ = w₂ := h1.2
    have h0 (b : Bool) : ((0 : Fin 4), w₁) ∈ gL (b, w₁) ↔ b = true := by cases b <;> simp [gL]
    exact Prod.ext (Bool.eq_iff_iff.mpr ((h0 b₁).symm.trans ((Set.ext_iff.mp h _).trans (h0 b₂))))
      rfl
  have hgR : Function.Injective gR := fun v₁ v₂ h ↦
    ((Set.ext_iff.mp h (v₁, (0 : Fin 3))).mp ⟨rfl, by simp⟩).1
  have hdisj : Disjoint (Set.range gL) (Set.range gR) :=
    Set.disjoint_left.mpr fun _ ⟨⟨b, w⟩, hf₁⟩ ⟨v, hf₂⟩ ↦
      (by fin_cases w <;> decide : w + 1 ≠ w)
        ((Set.ext_iff.mp (hf₂.trans hf₁.symm) (v, w + 1)).mp ⟨rfl, by rw [h012]; trivial⟩).2
  rw [size_def, hE, Set.ncard_union_eq hdisj (Set.finite_range gL) (Set.finite_range gR),
    Set.ncard_range_of_injective hgL, Set.ncard_range_of_injective hgR, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]; decide

/-- The ordered product `orderedProd 3 twoEdgeThreeGraph singleEdgeThreeGraph` is `3`-uniform. -/
theorem isUniform_orderedProd_twoEdgeThreeGraph :
    (orderedProd 3 twoEdgeThreeGraph singleEdgeThreeGraph).IsUniform 3 :=
  IsUniform.orderedProd isUniform_twoEdgeThreeGraph

/-- The ordered product `orderedProd 3 twoEdgeThreeGraph singleEdgeThreeGraph` has order `12`. -/
theorem orderedProd_twoEdgeThreeGraph_order :
    (orderedProd 3 twoEdgeThreeGraph singleEdgeThreeGraph).order = 12 := by simp [order_def]

/-- The ordered product `orderedProd 3 twoEdgeThreeGraph singleEdgeThreeGraph` has `12` edges. -/
theorem orderedProd_twoEdgeThreeGraph_size :
    (orderedProd 3 twoEdgeThreeGraph singleEdgeThreeGraph).size = 12 := by
  obtain ⟨hr₀, hinj₀⟩ := orderedEdgeProd_perm_spec 0 1 2 (by decide) (by decide) (by decide)
  obtain ⟨hr₁, hinj₁⟩ := orderedEdgeProd_perm_spec 1 2 3 (by decide) (by decide) (by decide)
  let f₀ : Equiv.Perm (Fin 3) → Set (Fin 4 × Fin 3) :=
    fun π ↦ orderedEdgeProd (![0, 1, 2] : Fin 3 → Fin 4) π
  let f₁ : Equiv.Perm (Fin 3) → Set (Fin 4 × Fin 3) :=
    fun π ↦ orderedEdgeProd (![1, 2, 3] : Fin 3 → Fin 4) π
  have hE : E(orderedProd 3 twoEdgeThreeGraph singleEdgeThreeGraph) =
      Set.range f₀ ∪ Set.range f₁ := by
    ext f; simp only [mem_orderedProd_edgeSet_iff, twoEdgeThreeGraph_edgeSet,
      singleEdgeThreeGraph_edgeSet, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
      exists_eq_left, Set.mem_union]
    exact or_congr (Set.ext_iff.mp hr₀ f) (Set.ext_iff.mp hr₁ f)
  have hdisj : Disjoint (Set.range f₀) (Set.range f₁) :=
    Set.disjoint_left.mpr fun _ ⟨π, hf₀⟩ ⟨σ, hf₁⟩ ↦ by
      obtain ⟨j, hj, -⟩ := mem_orderedEdgeProd_iff.mp
        ((Set.ext_iff.mp (hf₀.trans hf₁.symm) (0, π 0)).mp ⟨0, rfl⟩)
      fin_cases j <;> simp at hj
  rw [size_def, hE, Set.ncard_union_eq hdisj (Set.finite_range f₀) (Set.finite_range f₁),
    Set.ncard_range_of_injective hinj₀, Set.ncard_range_of_injective hinj₁, Nat.card_perm,
    Nat.card_fin]
  norm_num [Nat.factorial]

end ConcreteThreeGraphExamples

end Hypergraph

end Papers.arxiv_2106_07042
