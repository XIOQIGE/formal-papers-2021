module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng-Li Zhang, Xiao-Dong Zhang, "Lower
   bounds for the $\mathcal{A}_{\alpha}$-spectral radius of uniform hypergraphs",
   arXiv:2109.03507, https://arxiv.org/abs/2109.03507. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03507.Defs
public import Papers.arxiv_2109_03507.Preliminaries

/-!
# Strong Independent Set Spectral Lower Bounds for Uniform Hypergraphs

Formalization under standard Lean axioms of the average-degree bound and the three strong
independent set $\mathcal{A}_{\alpha}$-spectral radius lower bounds in Section 4 of Peng-Li Zhang
and Xiao-Dong Zhang, *Lower bounds for the $\mathcal{A}_{\alpha}$-spectral radius of uniform
hypergraphs* (`arXiv:2109.03507v1`).

## Main declarations

- **Average degree bound and regularity characterization**:
  `avg_degree_le_alphaSpectralRadius`, `alphaSpectralRadius_eq_avg_degree_iff_isRegular`.
- **Degree-power denominator positivity and Hölder test-vector API**:
  `sum_rpow_degree_pos_of_exists_pos_degree`, `sum_rpow_degree_pos_of_isConnected`,
  `sum_rpow_degree_pos_of_isMaxStrongIndepSet`, `holderTestVec`, `holderTestVec_def`,
  `holderTestVec_apply_of_mem`, `holderTestVec_apply_of_notMem`,
  `holderTestVec_mem_unitSphereNonneg`, `eval_alphaTensor_zero_holderTestVec_of_sum_degree_eq`.
- **First strong independent set bound and maximum strong independent set specialization**:
  `alphaSpectralRadius_sub_avg_ge_of_isStrongIndepSet`,
  `alphaSpectralRadius_sub_avg_ge_of_isMaxStrongIndepSet`.
- **Quadratic square-root AM–GM strong independent set bound**:
  `alphaSpectralRadius_sub_avg_ge_sq_of_isStrongIndepSet`.
- **$k$-th power Jensen strong independent set bound**:
  `alphaSpectralRadius_sub_avg_ge_kpow_of_isStrongIndepSet`.

## Source correspondence

- `main.tex` (`arXiv:2109.03507v1`), Section 4:
  - Lemma 4.1 (`\label{average degree}`, lines 672–677): `avg_degree_le_alphaSpectralRadius` and
    `alphaSpectralRadius_eq_avg_degree_iff_isRegular` (the regularity characterization holds for
    arbitrary `G` without assuming connectedness, generalizing `\label{average degree}`).
  - Lemma 4.2 (`\label{main lemma1}`, lines 685–741): `holderTestVec`,
    `holderTestVec_mem_unitSphereNonneg`, `eval_alphaTensor_zero_holderTestVec_of_sum_degree_eq`,
    and `alphaSpectralRadius_sub_avg_ge_of_isStrongIndepSet`.
  - Corollary 4.3 (lines 744–750): `alphaSpectralRadius_sub_avg_ge_of_isMaxStrongIndepSet` and
    `sum_rpow_degree_pos_of_isMaxStrongIndepSet`.
  - Lemma 4.14 (`\label{square lemma}`, lines 956–994):
    `alphaSpectralRadius_sub_avg_ge_sq_of_isStrongIndepSet`.
  - Lemma 4.19 (`\label{k square lemma}`, lines 1059–1095):
    `alphaSpectralRadius_sub_avg_ge_kpow_of_isStrongIndepSet` (proved for all `2 ≤ k`,
    generalizing the `3 ≤ k` assumption in line 1061).

## Formalization Notes

None in the results formalized in this module.
-/

@[expose] public section

open scoped Finset Hypergraph

namespace Papers.arxiv_2109_03507

/-! ### 1. Average Degree Lower Bound and Regularity Characterization -/

section AverageDegree

variable {k : ℕ} {V : Type*}

private lemma eval_alphaTensor_one [Fintype V] (hk : 1 ≤ k) (α : ℝ)
    (G : TauCeti.UniformHypergraph k V) :
    Hypermatrix.eval (alphaTensor α G) (1 : V → ℝ) = (k : ℝ) * (G.edges.card : ℝ) := by
  rw [eval_alphaTensor hk]
  have hdeg : (∑ i : V, (G.toHypergraph.degree i : ℝ)) = (k : ℝ) * (G.edges.card : ℝ) := by
    exact_mod_cast sum_degree_toHypergraph G
  simp only [Pi.one_apply, one_pow, mul_one, Finset.prod_const_one, Finset.sum_const,
    nsmul_eq_mul, hdeg]
  ring

private lemma eval_alphaTensor_uniformVec [Fintype V] [Nonempty V] (hk : 1 ≤ k) (α : ℝ)
    (G : TauCeti.UniformHypergraph k V) :
    Hypermatrix.eval (alphaTensor α G) (Hypermatrix.uniformVec k V) =
      ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) := by
  have hsmul : Hypermatrix.uniformVec k V =
      ((Fintype.card V : ℝ) ^ (-(1 : ℝ) / (k : ℝ))) • (1 : V → ℝ) := by
    funext i; simp [Hypermatrix.uniformVec_apply]
  rw [hsmul, Hypermatrix.eval_smul_right, eval_alphaTensor_one hk]
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hcard.le, div_mul_cancel₀ (-1) hk_ne,
    Real.rpow_neg_one, inv_mul_eq_div]

/-- For every `k`-uniform hypergraph `G` (`2 ≤ k`) on a nonempty finite vertex type `V` and every
`α ∈ [0, 1]`, the $\mathcal{A}_{\alpha}$-spectral radius is at least the average vertex degree
`k * #G.edges / |V|`. -/
theorem avg_degree_le_alphaSpectralRadius [Fintype V] [Nonempty V] (hk : 2 ≤ k) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (G : TauCeti.UniformHypergraph k V) :
    ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) ≤ alphaSpectralRadius α G := by
  rw [← eval_alphaTensor_uniformVec (by omega) α G]
  exact eval_le_alphaSpectralRadius hk hα₀ hα₁ G
    (Hypermatrix.uniformVec_mem_unitSphereNonneg (by omega))

/-- For `2 ≤ k` and `α ∈ [0, 1]` on a nonempty finite vertex type `V`, equality
`alphaSpectralRadius α G = k * #G.edges / |V|` holds if and only if `G.toHypergraph` is regular. -/
theorem alphaSpectralRadius_eq_avg_degree_iff_isRegular [Fintype V] [Nonempty V] (hk : 2 ≤ k)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (G : TauCeti.UniformHypergraph k V) :
    alphaSpectralRadius α G = ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) ↔
      G.toHypergraph.IsRegular := by
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · intro hEq
    have heval : Hypermatrix.eval (alphaTensor α G) (Hypermatrix.uniformVec k V) =
        alphaSpectralRadius α G :=
      (eval_alphaTensor_uniformVec (by omega) α G).trans hEq.symm
    have heig := (eval_eq_alphaSpectralRadius_iff_isEigenvector hk hα₀ hα₁ G
      (Hypermatrix.uniformVec_mem_unitSphereNonneg (by omega))).mp heval
    have hc : (Fintype.card V : ℝ) ^ (-(1 : ℝ) / (k : ℝ)) ≠ 0 :=
      (Real.rpow_pos_of_pos hcard_pos _).ne'
    have hconst : Hypermatrix.uniformVec k V =
        fun _ : V ↦ (Fintype.card V : ℝ) ^ (-(1 : ℝ) / (k : ℝ)) :=
      funext fun i ↦ Hypermatrix.uniformVec_apply k V i
    rw [hconst] at heig
    exact isRegular_of_isEigenvector_alphaTensor_const (by omega) hc heig
  · intro hReg
    rcases Hypergraph.isRegular_iff _ |>.mp hReg with ⟨d, hd⟩
    rw [alphaSpectralRadius_eq_of_isRegularOfDegree hk hα₀ hα₁ hd]
    have hdeg_all := (G.toHypergraph.isRegularOfDegree_iff_of_vertexSet_eq_univ
      G.toHypergraph_vertexSet d).mp hd
    have hsum_nat : Fintype.card V * d = k * G.edges.card := by
      have h1 : ∑ v : V, G.toHypergraph.degree v = Fintype.card V * d := by
        simp [hdeg_all]
      exact h1.symm.trans (sum_degree_toHypergraph G)
    have hsum_real : (Fintype.card V : ℝ) * (d : ℝ) = (k : ℝ) * (G.edges.card : ℝ) := by
      exact_mod_cast hsum_nat
    exact (eq_div_iff hcard_pos.ne').mpr (mul_comm (d : ℝ) (Fintype.card V : ℝ) |>.trans hsum_real)

end AverageDegree

/-! ### 2. Degree-Power Denominator Positivity and Canonical Hölder Test Vector -/

section HolderTestVec

variable {k : ℕ} {V : Type*}

/-- If `2 ≤ k` and `S` contains a vertex of positive degree in `G.toHypergraph`, then the Hölder
degree-power sum `∑_{i ∈ S} d_G(i)^{k / (k - 1)}` is strictly positive. -/
theorem sum_rpow_degree_pos_of_exists_pos_degree {G : TauCeti.UniformHypergraph k V} {S : Finset V}
    (hk : 2 ≤ k) (hex : ∃ i ∈ S, 0 < G.toHypergraph.degree i) :
    0 < ∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) := by
  rcases hex with ⟨i₀, hi₀S, hdi₀⟩
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hp_pos : 0 < (k : ℝ) / ((k : ℝ) - 1) := div_pos (by linarith) (by linarith)
  have hterm_pos : 0 < (G.toHypergraph.degree i₀ : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) := by
    rw [← Real.zero_rpow hp_pos.ne']
    exact Real.rpow_lt_rpow le_rfl (Nat.cast_pos.mpr hdi₀) hp_pos
  exact lt_of_lt_of_le hterm_pos
    (Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) hi₀S)

/-- In a connected `k`-uniform hypergraph (`2 ≤ k`) with at least one hyperedge, every nonempty
vertex subset `S` has strictly positive degree-power sum `∑_{i ∈ S} d_G(i)^{k / (k - 1)}`. -/
theorem sum_rpow_degree_pos_of_isConnected [Finite V] (hk : 2 ≤ k)
    {G : TauCeti.UniformHypergraph k V} (hConn : G.toHypergraph.IsConnected)
    (hne : G.edges.Nonempty) {S : Finset V} (hS : S.Nonempty) :
    0 < ∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) := by
  rcases hS with ⟨i₀, hi₀S⟩
  exact sum_rpow_degree_pos_of_exists_pos_degree hk
    ⟨i₀, hi₀S, degree_pos_of_isConnected_of_edges_nonempty hk hConn hne i₀⟩

/-- In a `k`-uniform hypergraph (`2 ≤ k`) on a finite vertex type with at least one hyperedge,
every maximum strong independent set `S` has strictly positive degree-power sum
`∑_{i ∈ S} d_G(i)^{k / (k - 1)}`. -/
theorem sum_rpow_degree_pos_of_isMaxStrongIndepSet [Finite V] (hk : 2 ≤ k)
    {G : TauCeti.UniformHypergraph k V} (hne : G.edges.Nonempty) {S : Finset V}
    (hS : IsMaxStrongIndepSet G S) :
    0 < ∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) :=
  sum_rpow_degree_pos_of_exists_pos_degree hk
    (exists_pos_degree_of_isMaxStrongIndepSet (by omega) hne hS)

/-- Canonical Hölder-extremal nonnegative test vector on `V` associated with a vertex subset `S` of
`G`: equal to `(|S| d_i^{k / (k - 1)} / ∑_{j ∈ S} d_j^{k / (k - 1)})^{1 / k} / |V|^{1 / k}` for
`i ∈ S`, and `1 / |V|^{1 / k}` for `i ∉ S`. -/
noncomputable def holderTestVec [Fintype V] (G : TauCeti.UniformHypergraph k V) (S : Finset V) :
    V → ℝ :=
  fun i ↦ by
    classical
    exact if i ∈ S then
      (((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) /
          (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)))) ^
        ((1 : ℝ) / (k : ℝ))) / (Fintype.card V : ℝ) ^ ((1 : ℝ) / (k : ℝ))
    else 1 / (Fintype.card V : ℝ) ^ ((1 : ℝ) / (k : ℝ))

/-- Definitional unfolding of `holderTestVec G S`. -/
lemma holderTestVec_def [Fintype V] (G : TauCeti.UniformHypergraph k V) (S : Finset V) :
    holderTestVec G S = fun i ↦ by
      classical
      exact if i ∈ S then
        (((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) /
            (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)))) ^
          ((1 : ℝ) / (k : ℝ))) / (Fintype.card V : ℝ) ^ ((1 : ℝ) / (k : ℝ))
      else 1 / (Fintype.card V : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := rfl

/-- Coordinate value of `holderTestVec G S` at a vertex `i ∈ S`. -/
@[simp, grind =]
theorem holderTestVec_apply_of_mem [Fintype V] {G : TauCeti.UniformHypergraph k V} {S : Finset V}
    {i : V} (hi : i ∈ S) :
    holderTestVec G S i =
      (((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) /
          (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)))) ^
        ((1 : ℝ) / (k : ℝ))) / (Fintype.card V : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
  classical rw [holderTestVec_def]; dsimp only; exact ite_eq_left hi

/-- Coordinate value of `holderTestVec G S` at a vertex `i ∉ S`. -/
@[simp, grind =]
theorem holderTestVec_apply_of_notMem [Fintype V] {G : TauCeti.UniformHypergraph k V}
    {S : Finset V} {i : V} (hi : i ∉ S) :
    holderTestVec G S i = 1 / (Fintype.card V : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
  classical rw [holderTestVec_def]; dsimp only; exact ite_eq_right hi

private lemma rpow_inv_k_pow_k (hk : 2 ≤ k) {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / (k : ℝ))) ^ k = x := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_cancel hk_ne, Real.rpow_one]

private lemma card_rpow_inv_k_pos [Fintype V] [Nonempty V] (k : ℕ) :
    0 < (Fintype.card V : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos) _

private lemma holderTestVec_pow_k_of_mem [Fintype V] (hk : 2 ≤ k)
    {G : TauCeti.UniformHypergraph k V} {S : Finset V} {i : V} (hi : i ∈ S) :
    holderTestVec G S i ^ k =
      ((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) /
          (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)))) /
        (Fintype.card V : ℝ) := by
  have hD_nonneg : 0 ≤ ∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hq_nonneg : 0 ≤ (S.card : ℝ) *
      (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) /
      (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hD_nonneg
  have hn_nonneg : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  rw [holderTestVec_apply_of_mem hi, div_pow, rpow_inv_k_pow_k hk hq_nonneg,
    rpow_inv_k_pow_k hk hn_nonneg]

private lemma holderTestVec_pow_k_of_notMem [Fintype V] (hk : 2 ≤ k)
    {G : TauCeti.UniformHypergraph k V} {S : Finset V} {i : V} (hi : i ∉ S) :
    holderTestVec G S i ^ k = 1 / (Fintype.card V : ℝ) := by
  rw [holderTestVec_apply_of_notMem hi, div_pow, one_pow,
    rpow_inv_k_pow_k hk (Nat.cast_nonneg _)]

/-- When `2 ≤ k` and `0 < ∑_{j ∈ S} d_G(j)^{k / (k - 1)}`, the Hölder test vector
`holderTestVec G S` lies on the nonnegative `ℓ_k` unit sphere `Hypermatrix.unitSphereNonneg k V`. -/
theorem holderTestVec_mem_unitSphereNonneg [Fintype V] [Nonempty V] (hk : 2 ≤ k)
    {G : TauCeti.UniformHypergraph k V} {S : Finset V}
    (hD : 0 < ∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) :
    holderTestVec G S ∈ Hypermatrix.unitSphereNonneg k V := by
  classical
  rw [Hypermatrix.mem_unitSphereNonneg]
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hnr_pos : 0 < (Fintype.card V : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := card_rpow_inv_k_pos k
  refine ⟨fun i ↦ ?_, ?_⟩
  · by_cases hi : i ∈ S
    · rw [holderTestVec_apply_of_mem hi]
      exact div_nonneg (Real.rpow_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hD.le) _) hnr_pos.le
    · rw [holderTestVec_apply_of_notMem hi]
      exact div_nonneg zero_le_one hnr_pos.le
  · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
    have hfilt_mem : Finset.univ.filter (· ∈ S) = S := by ext x; simp
    have hfilt_not : Finset.univ.filter (fun x ↦ x ∉ S) = Finset.univ \ S := by ext x; simp
    rw [hfilt_mem, hfilt_not]
    have hsum_mem : (∑ i ∈ S, holderTestVec G S i ^ k) =
        (S.card : ℝ) / (Fintype.card V : ℝ) := by
      rw [Finset.sum_congr rfl fun i hi ↦ holderTestVec_pow_k_of_mem hk hi]
      simp only [← Finset.sum_div, ← Finset.mul_sum]
      rw [mul_div_cancel_right₀ _ hD.ne']
    have hsum_not : (∑ i ∈ Finset.univ \ S, holderTestVec G S i ^ k) =
        ((Finset.univ \ S).card : ℝ) / (Fintype.card V : ℝ) := by
      rw [Finset.sum_congr rfl fun i hi ↦
        holderTestVec_pow_k_of_notMem hk (Finset.mem_sdiff.mp hi).2]
      simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    have hcards_nat : S.card + (Finset.univ \ S).card = Fintype.card V :=
      (add_comm S.card _).trans
        (by simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S))
    have hcards : (S.card : ℝ) + ((Finset.univ \ S).card : ℝ) = (Fintype.card V : ℝ) := by
      exact_mod_cast hcards_nat
    rw [hsum_mem, hsum_not, ← add_div, hcards, div_self hn_pos.ne']

private lemma notMem_of_mem_erase_of_isStrongIndepSet [Fintype V]
    {G : TauCeti.UniformHypergraph k V} {S e : Finset V} (hS : IsStrongIndepSet G S) {i v : V}
    (hi : i ∈ S) (he : e ∈ G.toHypergraph.incEdgeFinset i)
    (hv : v ∈ (by classical exact e.erase i)) : v ∉ S := by
  classical
  rcases Finset.mem_erase.mp hv with ⟨hvi, hve⟩
  rcases Hypergraph.mem_incEdgeFinset.mp he with ⟨heE, hie⟩
  exact fun hvS ↦ isStrongIndepSet_iff_pairwise_not_adj.mp hS i hi v hvS hvi.symm
    ⟨(e : Set V), heE, hie, hve⟩

private lemma prod_holderTestVec_of_mem_incEdgeFinset [Fintype V] (hk : 2 ≤ k)
    {G : TauCeti.UniformHypergraph k V} {S e : Finset V} (hS : IsStrongIndepSet G S) {i : V}
    (hi : i ∈ S) (he : e ∈ G.toHypergraph.incEdgeFinset i) :
    ∏ v ∈ e, holderTestVec G S v =
      (((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) /
          (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)))) ^
        ((1 : ℝ) / (k : ℝ))) / (Fintype.card V : ℝ) := by
  classical
  rcases Hypergraph.mem_incEdgeFinset.mp he with ⟨heE, hie⟩
  have heG : e ∈ G.edges := G.coe_mem_toHypergraph_edgeSet.mp heE
  have hcard_erase : (e.erase i).card = k - 1 := by
    rw [Finset.card_erase_of_mem hie, G.edge_card e heG]
  rw [← Finset.mul_prod_erase e _ hie, holderTestVec_apply_of_mem hi,
    Finset.prod_congr rfl fun v hv ↦
      holderTestVec_apply_of_notMem (notMem_of_mem_erase_of_isStrongIndepSet hS hi he hv),
    Finset.prod_const, hcard_erase]
  set c : ℝ := (Fintype.card V : ℝ) ^ ((1 : ℝ) / (k : ℝ))
  set a : ℝ := (((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) /
      (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)))) ^
    ((1 : ℝ) / (k : ℝ)))
  have hck : c ^ k = (Fintype.card V : ℝ) := rpow_inv_k_pow_k hk (Nat.cast_nonneg _)
  calc (a / c) * (1 / c) ^ (k - 1)
      = a * ((1 / c) * (1 / c) ^ (k - 1)) := by ring
    _ = a * (1 / c) ^ (k - 1 + 1) := by rw [pow_succ']
    _ = a * (1 / c) ^ k := by rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
    _ = a / (Fintype.card V : ℝ) := by rw [one_div_pow, hck]; ring

private lemma prod_holderTestVec_of_disjoint [Fintype V] (hk : 2 ≤ k)
    {G : TauCeti.UniformHypergraph k V} {S e : Finset V} (he : e ∈ G.edges) (hdisj : Disjoint e S) :
    ∏ v ∈ e, holderTestVec G S v = 1 / (Fintype.card V : ℝ) := by
  rw [Finset.prod_congr rfl fun v hv ↦
      holderTestVec_apply_of_notMem (Finset.disjoint_left.mp hdisj hv),
    Finset.prod_const, G.edge_card e he, one_div_pow,
    rpow_inv_k_pow_k hk (Nat.cast_nonneg _)]

private lemma sum_degree_mul_holderWeight (hk : 2 ≤ k)
    {G : TauCeti.UniformHypergraph k V} {S : Finset V}
    (hD : 0 < ∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) :
    ∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
        (((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) /
            (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)))) ^
          ((1 : ℝ) / (k : ℝ))) =
      (S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
        (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
          (((k : ℝ) - 1) / (k : ℝ)) := by
  set p : ℝ := (k : ℝ) / ((k : ℝ) - 1)
  set D : ℝ := ∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ p
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hp_pos : 0 < p := div_pos hk_pos hkm1_pos
  have hterm : ∀ i ∈ S,
      (G.toHypergraph.degree i : ℝ) *
          (((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^ ((1 : ℝ) / (k : ℝ))) =
        ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) / D ^ ((1 : ℝ) / (k : ℝ))) *
          (G.toHypergraph.degree i : ℝ) ^ p := fun i _ ↦ by
    set d : ℝ := (G.toHypergraph.degree i : ℝ)
    have hd_nonneg : 0 ≤ d := Nat.cast_nonneg _
    have hdp_nonneg : 0 ≤ d ^ p := Real.rpow_nonneg hd_nonneg p
    have hs_nonneg : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    rw [Real.div_rpow (mul_nonneg hs_nonneg hdp_nonneg) hD.le, Real.mul_rpow hs_nonneg hdp_nonneg]
    have hd_combine : d * (d ^ p) ^ ((1 : ℝ) / (k : ℝ)) = d ^ p := by
      rcases hd_nonneg.eq_or_lt with hd0 | hd_pos
      · rw [← hd0, zero_mul, Real.zero_rpow hp_pos.ne']
      · rw [← Real.rpow_mul hd_pos.le]
        calc d * d ^ (p * ((1 : ℝ) / (k : ℝ)))
            = d ^ (1 : ℝ) * d ^ (p * ((1 : ℝ) / (k : ℝ))) := by rw [Real.rpow_one]
          _ = d ^ (1 + p * ((1 : ℝ) / (k : ℝ))) := (Real.rpow_add hd_pos _ _).symm
          _ = d ^ p := by congr 1; dsimp only [p]; field_simp; ring
    calc d * ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (d ^ p) ^ ((1 : ℝ) / (k : ℝ)) /
            D ^ ((1 : ℝ) / (k : ℝ)))
        = ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) / D ^ ((1 : ℝ) / (k : ℝ))) *
            (d * (d ^ p) ^ ((1 : ℝ) / (k : ℝ))) := by ring
      _ = ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) / D ^ ((1 : ℝ) / (k : ℝ))) * d ^ p := by
            rw [hd_combine]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  change ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) / D ^ ((1 : ℝ) / (k : ℝ))) * D = _
  have hD_cancel : D / D ^ ((1 : ℝ) / (k : ℝ)) = D ^ (((k : ℝ) - 1) / (k : ℝ)) := by
    calc D / D ^ ((1 : ℝ) / (k : ℝ))
        = D ^ (1 : ℝ) / D ^ ((1 : ℝ) / (k : ℝ)) := by rw [Real.rpow_one]
      _ = D ^ (1 - (1 : ℝ) / (k : ℝ)) := (Real.rpow_sub hD 1 ((1 : ℝ) / (k : ℝ))).symm
      _ = D ^ (((k : ℝ) - 1) / (k : ℝ)) := by congr 1; field_simp
  calc ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) / D ^ ((1 : ℝ) / (k : ℝ))) * D
      = (S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * (D / D ^ ((1 : ℝ) / (k : ℝ))) := by ring
    _ = (S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * D ^ (((k : ℝ) - 1) / (k : ℝ)) := by rw [hD_cancel]

private lemma sum_edges_prod_holderTestVec [Fintype V] (hk : 2 ≤ k)
    {G : TauCeti.UniformHypergraph k V} {S : Finset V} (hS : IsStrongIndepSet G S)
    (hD : 0 < ∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) :
    ∑ e ∈ G.edges, ∏ v ∈ e, holderTestVec G S v =
      (1 / (Fintype.card V : ℝ)) *
        ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
              (((k : ℝ) - 1) / (k : ℝ)) +
          ((G.edges.card : ℝ) - ∑ i ∈ S, (G.toHypergraph.degree i : ℝ))) := by
  classical
  rw [sum_edges_eq_add_filter_disjoint_of_isStrongIndepSet hS]
  have hinc : ∀ i ∈ S,
      (∑ e ∈ G.toHypergraph.incEdgeFinset i, ∏ v ∈ e, holderTestVec G S v) =
        (1 / (Fintype.card V : ℝ)) * ((G.toHypergraph.degree i : ℝ) *
          (((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) /
              (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)))) ^
            ((1 : ℝ) / (k : ℝ)))) := fun i hi ↦ by
    rw [Finset.sum_congr rfl fun e he ↦ prod_holderTestVec_of_mem_incEdgeFinset hk hS hi he,
      Finset.sum_const, Hypergraph.card_incEdgeFinset, nsmul_eq_mul]
    ring
  have hdisj :
      (∑ e ∈ G.edges.filter (fun e ↦ Disjoint e S), ∏ v ∈ e, holderTestVec G S v) =
        (1 / (Fintype.card V : ℝ)) *
          ((G.edges.card : ℝ) - ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) := by
    rw [Finset.sum_congr rfl fun e he ↦
        prod_holderTestVec_of_disjoint hk (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2,
      Finset.sum_const, nsmul_eq_mul]
    have hcard_nat := card_filter_disjoint_add_sum_degree_of_isStrongIndepSet hS
    have hcard_real : ((G.edges.filter (fun e ↦ Disjoint e S)).card : ℝ) +
        (∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) = (G.edges.card : ℝ) := by
      exact_mod_cast hcard_nat
    have hsub : ((G.edges.filter (fun e ↦ Disjoint e S)).card : ℝ) =
        (G.edges.card : ℝ) - ∑ i ∈ S, (G.toHypergraph.degree i : ℝ) := by linarith
    rw [hsub, mul_comm]
  rw [Finset.sum_congr rfl hinc, ← Finset.mul_sum, sum_degree_mul_holderWeight hk hD, hdisj,
    ← mul_add]

/-- When `S` is a strong independent set of `G` (`2 ≤ k`) that intersects every hyperedge of `G`
(`∑_{i ∈ S} d_G(i) = #G.edges`) and satisfies `0 < ∑_{j ∈ S} d_G(j)^{k / (k - 1)}`, evaluating the
adjacency tensor `alphaTensor 0 G` at `holderTestVec G S` gives
`(k / |V|) * |S|^{1 / k} * (∑_{i ∈ S} d_G(i)^{k / (k - 1)})^{(k - 1) / k}`. -/
theorem eval_alphaTensor_zero_holderTestVec_of_sum_degree_eq [Fintype V] (hk : 2 ≤ k)
    {G : TauCeti.UniformHypergraph k V} {S : Finset V} (hS : IsStrongIndepSet G S)
    (hD : 0 < ∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)))
    (hdeg : ∑ i ∈ S, G.toHypergraph.degree i = G.edges.card) :
    Hypermatrix.eval (alphaTensor 0 G) (holderTestVec G S) =
      ((k : ℝ) / (Fintype.card V : ℝ)) * (S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
        (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
          (((k : ℝ) - 1) / (k : ℝ)) := by
  rw [eval_alphaTensor (by omega) 0 G, sum_edges_prod_holderTestVec hk hS hD]
  have hdeg_real : (∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) = (G.edges.card : ℝ) := by
    exact_mod_cast hdeg
  rw [hdeg_real, sub_self, add_zero]
  ring

end HolderTestVec

/-! ### 3. Strong Independent Set Lower Bounds on `ρ_α(G) - km / n` -/

section StrongIndepBounds

variable {k : ℕ} {V : Type*}

private lemma degree_eq_zero_of_sum_rpow_eq_zero {G : TauCeti.UniformHypergraph k V} {S : Finset V}
    (hk : 2 ≤ k)
    (hD0 : ∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) = 0) :
    ∀ i ∈ S, (G.toHypergraph.degree i : ℝ) = 0 := fun i hi ↦ by
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hp_pos : 0 < (k : ℝ) / ((k : ℝ) - 1) := div_pos (by linarith) (by linarith)
  exact (Real.rpow_eq_zero (Nat.cast_nonneg _) hp_pos.ne').mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _).mp
      hD0 i hi)

private lemma zero_rpow_k_sub_one_div_k (hk : 2 ≤ k) :
    (0 : ℝ) ^ (((k : ℝ) - 1) / (k : ℝ)) = 0 := by
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  exact Real.zero_rpow (div_pos (by linarith) (by linarith)).ne'

private lemma rpow_degree_mul_self (hk : 2 ≤ k) {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((k : ℝ) / ((k : ℝ) - 1)) * x = x ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1)) := by
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hcast : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_mul, Nat.cast_two, Nat.cast_one]
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [mul_zero, hcast, Real.zero_rpow (div_pos (by linarith) hkm1_pos).ne']
  · calc x ^ ((k : ℝ) / ((k : ℝ) - 1)) * x
        = x ^ ((k : ℝ) / ((k : ℝ) - 1)) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = x ^ ((k : ℝ) / ((k : ℝ) - 1) + 1) := (Real.rpow_add hx_pos _ _).symm
      _ = x ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1)) := by
            congr 1; rw [hcast]; field_simp; ring

/-- **First strong independent set spectral lower bound**: for any `k`-uniform hypergraph `G`
(`2 ≤ k`) on a nonempty finite vertex type `V`, any `α ∈ [0, 1]`, and any strong independent set
`S` of `G`,
`ρ_α(G) - km / n ≥ (1 / n) * (α * (|S| * (∑_{i ∈ S} d_i^{(2k - 1)/(k - 1)}) /
(∑_{i ∈ S} d_i^{k/(k - 1)}) - ∑_{i ∈ S} d_i) + (1 - α) * k *
(|S|^{1/k} * (∑_{i ∈ S} d_i^{k/(k - 1)})^{(k - 1)/k} - ∑_{i ∈ S} d_i))`. -/
theorem alphaSpectralRadius_sub_avg_ge_of_isStrongIndepSet [Fintype V] [Nonempty V] (hk : 2 ≤ k)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {G : TauCeti.UniformHypergraph k V} {S : Finset V}
    (hS : IsStrongIndepSet G S) :
    (1 / (Fintype.card V : ℝ)) *
        (α * ((S.card : ℝ) *
              (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
              (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) -
            ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) +
          (1 - α) * (k : ℝ) *
            ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
                (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
                  (((k : ℝ) - 1) / (k : ℝ)) -
              ∑ i ∈ S, (G.toHypergraph.degree i : ℝ))) ≤
      alphaSpectralRadius α G - ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) := by
  set p : ℝ := (k : ℝ) / ((k : ℝ) - 1)
  set D : ℝ := ∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ p
  have hD_nonneg : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  rcases hD_nonneg.eq_or_lt with hD0 | hD_pos
  · have hd0 := degree_eq_zero_of_sum_rpow_eq_zero hk hD0.symm
    have hsum0 : ∑ i ∈ S, (G.toHypergraph.degree i : ℝ) = 0 := Finset.sum_eq_zero hd0
    rw [← hD0, div_zero, zero_rpow_k_sub_one_div_k hk, hsum0]
    simpa using sub_nonneg.mpr (avg_degree_le_alphaSpectralRadius hk hα₀ hα₁ G)
  · classical
    have hx := holderTestVec_mem_unitSphereNonneg hk hD_pos
    have hray := eval_le_alphaSpectralRadius hk hα₀ hα₁ G hx
    have hdeg_split : (∑ i : V, (G.toHypergraph.degree i : ℝ) * holderTestVec G S i ^ k) =
        (1 / (Fintype.card V : ℝ)) *
          ((S.card : ℝ) *
              (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
              D +
            ((k : ℝ) * (G.edges.card : ℝ) - ∑ i ∈ S, (G.toHypergraph.degree i : ℝ))) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
      have hfilt_mem : Finset.univ.filter (· ∈ S) = S := by ext x; simp
      have hfilt_not : Finset.univ.filter (fun x ↦ x ∉ S) = Finset.univ \ S := by ext x; simp
      rw [hfilt_mem, hfilt_not]
      have hmem : (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) * holderTestVec G S i ^ k) =
          (1 / (Fintype.card V : ℝ)) * ((S.card : ℝ) *
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
            D) := by
        have ht : ∀ i ∈ S, (G.toHypergraph.degree i : ℝ) * holderTestVec G S i ^ k =
            (1 / (Fintype.card V : ℝ)) * ((S.card : ℝ) *
              (G.toHypergraph.degree i : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1)) / D) :=
          fun i hi ↦ by
            rw [holderTestVec_pow_k_of_mem hk hi,
              ← rpow_degree_mul_self hk (Nat.cast_nonneg _)]
            ring
        rw [Finset.sum_congr rfl ht, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum]
      have hnot : (∑ i ∈ Finset.univ \ S,
            (G.toHypergraph.degree i : ℝ) * holderTestVec G S i ^ k) =
          (1 / (Fintype.card V : ℝ)) *
            ((k : ℝ) * (G.edges.card : ℝ) - ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) := by
        rw [Finset.sum_congr rfl fun i hi ↦ by
            rw [holderTestVec_pow_k_of_notMem hk (Finset.mem_sdiff.mp hi).2],
          ← Finset.sum_mul]
        have htot_nat := sum_degree_toHypergraph G
        have htot_real : (∑ i : V, (G.toHypergraph.degree i : ℝ)) =
            (k : ℝ) * (G.edges.card : ℝ) := by exact_mod_cast htot_nat
        have hpart := Finset.sum_sdiff_eq_sub (f := fun i : V ↦ (G.toHypergraph.degree i : ℝ))
          (Finset.subset_univ S)
        rw [hpart, htot_real, mul_comm]
      rw [hmem, hnot, ← mul_add]
    have heval : Hypermatrix.eval (alphaTensor α G) (holderTestVec G S) =
        (1 / (Fintype.card V : ℝ)) *
          (α * ((S.card : ℝ) *
                (∑ i ∈ S,
                    (G.toHypergraph.degree i : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
                D -
              ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) +
            (1 - α) * (k : ℝ) *
              ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * D ^ (((k : ℝ) - 1) / (k : ℝ)) -
                ∑ i ∈ S, (G.toHypergraph.degree i : ℝ))) +
          ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) := by
      rw [eval_alphaTensor (by omega) α G, hdeg_split, sum_edges_prod_holderTestVec hk hS hD_pos]
      ring
    linarith

/-- **Maximum strong independent set spectral lower bound**: specializing the strong independent
set bound to a maximum strong independent set `S` (`S.card = strongIndepNum G`) yields a lower
bound on `ρ_α(G) - km / n` in terms of the strong independence number `strongIndepNum G`. -/
theorem alphaSpectralRadius_sub_avg_ge_of_isMaxStrongIndepSet [Fintype V] [Nonempty V] (hk : 2 ≤ k)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {G : TauCeti.UniformHypergraph k V} {S : Finset V}
    (hS : IsMaxStrongIndepSet G S) :
    (1 / (Fintype.card V : ℝ)) *
        (α * ((strongIndepNum G : ℝ) *
              (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ (((2 * k - 1 : ℕ) : ℝ) / ((k : ℝ) - 1))) /
              (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) -
            ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) +
          (1 - α) * (k : ℝ) *
            ((strongIndepNum G : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
                (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
                  (((k : ℝ) - 1) / (k : ℝ)) -
              ∑ i ∈ S, (G.toHypergraph.degree i : ℝ))) ≤
      alphaSpectralRadius α G - ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) := by
  rcases isMaxStrongIndepSet_iff.mp hS with ⟨hS_ind, hS_card⟩
  rw [← hS_card]
  exact alphaSpectralRadius_sub_avg_ge_of_isStrongIndepSet hk hα₀ hα₁ hS_ind

private lemma sq_rpow_half_diff_holderTestVec [Fintype V] [Nonempty V] (hk : 2 ≤ k)
    {G : TauCeti.UniformHypergraph k V} {S : Finset V}
    (hD : 0 < ∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)))
    {i v : V} (hi : i ∈ S) (hv : v ∉ S) :
    (holderTestVec G S i ^ ((k : ℝ) / 2) - holderTestVec G S v ^ ((k : ℝ) / 2)) ^ 2 =
      ((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) /
          (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)))) ^
        ((1 : ℝ) / 2)) - 1) ^ 2 / (Fintype.card V : ℝ) := by
  set q : ℝ := (S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) /
      (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)))
  set n : ℝ := (Fintype.card V : ℝ)
  have hq_nonneg : 0 ≤ q := div_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hD.le
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : ((1 : ℝ) / (k : ℝ)) * ((k : ℝ) / 2) = (1 : ℝ) / 2 := by field_simp
  have hi_rpow : holderTestVec G S i ^ ((k : ℝ) / 2) =
      q ^ ((1 : ℝ) / 2) / n ^ ((1 : ℝ) / 2) := by
    rw [holderTestVec_apply_of_mem hi]
    change (q ^ ((1 : ℝ) / (k : ℝ)) / n ^ ((1 : ℝ) / (k : ℝ))) ^ ((k : ℝ) / 2) = _
    rw [Real.div_rpow (Real.rpow_nonneg hq_nonneg _) (Real.rpow_nonneg hn_pos.le _),
      ← Real.rpow_mul hq_nonneg, ← Real.rpow_mul hn_pos.le, hexp]
  have hv_rpow : holderTestVec G S v ^ ((k : ℝ) / 2) = 1 / n ^ ((1 : ℝ) / 2) := by
    rw [holderTestVec_apply_of_notMem hv]
    change (1 / n ^ ((1 : ℝ) / (k : ℝ))) ^ ((k : ℝ) / 2) = _
    rw [Real.div_rpow zero_le_one (Real.rpow_nonneg hn_pos.le _), Real.one_rpow,
      ← Real.rpow_mul hn_pos.le, hexp]
  have hn_sq : (n ^ ((1 : ℝ) / 2)) ^ 2 = n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
    norm_num
  rw [hi_rpow, hv_rpow, ← sub_div, div_pow, hn_sq]

/-- **Quadratic square-root AM–GM strong independent set spectral lower bound**: for any `k`-uniform
hypergraph `G` (`2 ≤ k`) on a nonempty finite vertex type `V`, any `α ∈ [0, 1]`, and any strong
independent set `S` of `G`,
`ρ_α(G) - km / n ≥ (1 / n) * (α * ∑_{i ∈ S} d_i * (((|S| * d_i^{k/(k - 1)} /
∑_{j ∈ S} d_j^{k/(k - 1)})^{1/2} - 1)^2) + k * (|S|^{1/k} *
(∑_{i ∈ S} d_i^{k/(k - 1)})^{(k - 1)/k} - ∑_{i ∈ S} d_i))`. -/
theorem alphaSpectralRadius_sub_avg_ge_sq_of_isStrongIndepSet [Fintype V] [Nonempty V] (hk : 2 ≤ k)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {G : TauCeti.UniformHypergraph k V} {S : Finset V}
    (hS : IsStrongIndepSet G S) :
    (1 / (Fintype.card V : ℝ)) *
        (α * (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
              ((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) /
                  (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)))) ^
                ((1 : ℝ) / 2)) - 1) ^ 2) +
          (k : ℝ) *
            ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
                (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
                  (((k : ℝ) - 1) / (k : ℝ)) -
              ∑ i ∈ S, (G.toHypergraph.degree i : ℝ))) ≤
      alphaSpectralRadius α G - ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) := by
  set p : ℝ := (k : ℝ) / ((k : ℝ) - 1)
  set D : ℝ := ∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ p
  have hD_nonneg : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  rcases hD_nonneg.eq_or_lt with hD0 | hD_pos
  · have hd0 := degree_eq_zero_of_sum_rpow_eq_zero hk hD0.symm
    have hsum_sq0 : (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
        ((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^ ((1 : ℝ) / 2)) - 1) ^ 2) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hd0 i hi, zero_mul]
    have hsum0 : ∑ i ∈ S, (G.toHypergraph.degree i : ℝ) = 0 := Finset.sum_eq_zero hd0
    rw [hsum_sq0, ← hD0, zero_rpow_k_sub_one_div_k hk, hsum0]
    simpa using sub_nonneg.mpr (avg_degree_le_alphaSpectralRadius hk hα₀ hα₁ G)
  · classical
    have hx := holderTestVec_mem_unitSphereNonneg hk hD_pos
    have hx_nonneg : ∀ i : V, 0 ≤ holderTestVec G S i := (Hypermatrix.mem_unitSphereNonneg.mp hx).1
    have hray := eval_le_alphaSpectralRadius hk hα₀ hα₁ G hx
    let g : V → V → ℝ := fun u v ↦
      (holderTestVec G S u ^ ((k : ℝ) / 2) - holderTestVec G S v ^ ((k : ℝ) / 2)) ^ 2
    have hedge_lb : ∀ e ∈ G.edges,
        α * ((1 / (2 * ((k : ℝ) - 1))) * ∑ u ∈ e, ∑ v ∈ e, g u v) +
            (k : ℝ) * ∏ v ∈ e, holderTestVec G S v ≤
          α * (∑ i ∈ e, holderTestVec G S i ^ k) +
            (1 - α) * (k : ℝ) * ∏ v ∈ e, holderTestVec G S v := fun e he ↦ by
      have hsq := sum_pow_sub_card_mul_prod_ge_sum_sq_rpow_finset hk (G.edge_card e he)
        (fun i _ ↦ hx_nonneg i)
      have hmul := mul_le_mul_of_nonneg_left hsq hα₀
      linarith
    have hsum_lb := Finset.sum_le_sum hedge_lb
    rw [← eval_alphaTensor_eq_sum_edges (by omega) α G (holderTestVec G S), Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_lb
    have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hinc_edge : ∀ i ∈ S, ∀ e ∈ G.toHypergraph.incEdgeFinset i,
        (∑ u ∈ e, ∑ v ∈ e, g u v) =
          2 * ((k : ℝ) - 1) *
            (((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^
              ((1 : ℝ) / 2)) - 1) ^ 2 / (Fintype.card V : ℝ)) := fun i hi e he ↦ by
      rcases Hypergraph.mem_incEdgeFinset.mp he with ⟨heE, hie⟩
      have heG : e ∈ G.edges := G.coe_mem_toHypergraph_edgeSet.mp heE
      have hcard_erase : ((e.erase i).card : ℝ) = (k : ℝ) - 1 := by
        have hc : (e.erase i).card = k - 1 := by
          rw [Finset.card_erase_of_mem hie, G.edge_card e heG]
        rw [hc, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      rw [← Finset.add_sum_erase e _ hie, ← Finset.add_sum_erase e _ hie]
      have hgii : g i i = 0 := by simp [g]
      have hrow : (∑ v ∈ e.erase i, g i v) =
          ((k : ℝ) - 1) * (((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^
            ((1 : ℝ) / 2)) - 1) ^ 2 / (Fintype.card V : ℝ)) := by
        rw [Finset.sum_congr rfl fun v hv ↦ sq_rpow_half_diff_holderTestVec hk hD_pos hi
            (notMem_of_mem_erase_of_isStrongIndepSet hS hi he hv),
          Finset.sum_const, nsmul_eq_mul, hcard_erase]
      have hcol : ∀ u ∈ e.erase i, (∑ v ∈ e, g u v) =
          ((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^
            ((1 : ℝ) / 2)) - 1) ^ 2 / (Fintype.card V : ℝ) := fun u hu ↦ by
        rw [← Finset.add_sum_erase e _ hie]
        have hgui : g u i = g i u := by dsimp only [g]; ring
        have hrest : (∑ v ∈ e.erase i, g u v) = 0 :=
          Finset.sum_eq_zero fun v hv ↦ by
            have huS := notMem_of_mem_erase_of_isStrongIndepSet hS hi he hu
            have hvS := notMem_of_mem_erase_of_isStrongIndepSet hS hi he hv
            dsimp only [g]
            rw [holderTestVec_apply_of_notMem huS, holderTestVec_apply_of_notMem hvS,
              sub_self, sq, mul_zero]
        rw [hgui, hrest, add_zero]
        exact sq_rpow_half_diff_holderTestVec hk hD_pos hi
          (notMem_of_mem_erase_of_isStrongIndepSet hS hi he hu)
      rw [hgii, zero_add, hrow, Finset.sum_congr rfl hcol, Finset.sum_const, nsmul_eq_mul,
        hcard_erase]
      ring
    have hdisj_nonneg :
        0 ≤ ∑ e ∈ G.edges.filter (fun e ↦ Disjoint e S), ∑ u ∈ e, ∑ v ∈ e, g u v :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsum_g_ge :
        2 * ((k : ℝ) - 1) * (1 / (Fintype.card V : ℝ)) *
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
              ((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^
                ((1 : ℝ) / 2)) - 1) ^ 2) ≤
          ∑ e ∈ G.edges, ∑ u ∈ e, ∑ v ∈ e, g u v := by
      rw [sum_edges_eq_add_filter_disjoint_of_isStrongIndepSet hS]
      have hinc_sum :
          (∑ i ∈ S, ∑ e ∈ G.toHypergraph.incEdgeFinset i, ∑ u ∈ e, ∑ v ∈ e, g u v) =
            2 * ((k : ℝ) - 1) * (1 / (Fintype.card V : ℝ)) *
              (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
                ((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^
                  ((1 : ℝ) / 2)) - 1) ^ 2) := by
        have hi_eq : ∀ i ∈ S,
            (∑ e ∈ G.toHypergraph.incEdgeFinset i, ∑ u ∈ e, ∑ v ∈ e, g u v) =
              2 * ((k : ℝ) - 1) * (1 / (Fintype.card V : ℝ)) *
                ((G.toHypergraph.degree i : ℝ) *
                  ((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^
                    ((1 : ℝ) / 2)) - 1) ^ 2) := fun i hi ↦ by
          rw [Finset.sum_congr rfl (hinc_edge i hi), Finset.sum_const,
            Hypergraph.card_incEdgeFinset, nsmul_eq_mul]
          ring
        rw [Finset.sum_congr rfl hi_eq, ← Finset.mul_sum]
      linarith
    have hα_term :
        (1 / (Fintype.card V : ℝ)) * (α *
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
              ((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^
                ((1 : ℝ) / 2)) - 1) ^ 2)) ≤
          α * ((1 / (2 * ((k : ℝ) - 1))) * ∑ e ∈ G.edges, ∑ u ∈ e, ∑ v ∈ e, g u v) := by
      have hcoef_nonneg : 0 ≤ α * (1 / (2 * ((k : ℝ) - 1))) :=
        mul_nonneg hα₀ (div_nonneg zero_le_one (by positivity))
      have hmul := mul_le_mul_of_nonneg_left hsum_g_ge hcoef_nonneg
      have h2km1_ne : 2 * ((k : ℝ) - 1) ≠ 0 := by positivity
      have hcancel : α * (1 / (2 * ((k : ℝ) - 1))) *
          (2 * ((k : ℝ) - 1) * (1 / (Fintype.card V : ℝ)) *
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
              ((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^
                ((1 : ℝ) / 2)) - 1) ^ 2)) =
          (1 / (Fintype.card V : ℝ)) * (α *
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
              ((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^
                ((1 : ℝ) / 2)) - 1) ^ 2)) := by
        field_simp [h2km1_ne]
      rw [hcancel] at hmul
      simpa only [mul_assoc] using hmul
    rw [sum_edges_prod_holderTestVec hk hS hD_pos] at hsum_lb
    have hrearr :
        (1 / (Fintype.card V : ℝ)) *
            (α * (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
                  ((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^
                    ((1 : ℝ) / 2)) - 1) ^ 2) +
              (k : ℝ) * ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * D ^ (((k : ℝ) - 1) / (k : ℝ)) -
                ∑ i ∈ S, (G.toHypergraph.degree i : ℝ))) +
          ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) =
        (1 / (Fintype.card V : ℝ)) * (α *
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
              ((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^
                ((1 : ℝ) / 2)) - 1) ^ 2)) +
          (k : ℝ) * ((1 / (Fintype.card V : ℝ)) *
            ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * D ^ (((k : ℝ) - 1) / (k : ℝ)) +
              ((G.edges.card : ℝ) - ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)))) := by
      ring
    linarith

/-- **$k$-th power Jensen strong independent set spectral lower bound**: for any `k`-uniform
hypergraph `G` (`2 ≤ k`) on a nonempty finite vertex type `V`, any `α ∈ [0, 1]`, and any strong
independent set `S` of `G`,
`ρ_α(G) - km / n ≥ (α / (n * k^{k - 1})) * ∑_{i ∈ S} d_i *
((((|S| * d_i^{k/(k - 1)} / ∑_{j ∈ S} d_j^{k/(k - 1)})^{1/k}) + (k - 1))^k - k^k) +
((1 - α) * k / n) * (|S|^{1/k} * (∑_{i ∈ S} d_i^{k/(k - 1)})^{(k - 1)/k} - ∑_{i ∈ S} d_i)`. -/
theorem alphaSpectralRadius_sub_avg_ge_kpow_of_isStrongIndepSet [Fintype V] [Nonempty V]
    (hk : 2 ≤ k) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {G : TauCeti.UniformHypergraph k V}
    {S : Finset V} (hS : IsStrongIndepSet G S) :
    (α / ((Fintype.card V : ℝ) * (k : ℝ) ^ (k - 1))) *
        (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
          (((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)) /
                (∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1)))) ^
              ((1 : ℝ) / (k : ℝ))) + ((k : ℝ) - 1)) ^ k - (k : ℝ) ^ k)) +
      ((1 - α) * (k : ℝ) / (Fintype.card V : ℝ)) *
        ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) ^ ((k : ℝ) / ((k : ℝ) - 1))) ^
              (((k : ℝ) - 1) / (k : ℝ)) -
          ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) ≤
      alphaSpectralRadius α G - ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) := by
  set p : ℝ := (k : ℝ) / ((k : ℝ) - 1)
  set D : ℝ := ∑ j ∈ S, (G.toHypergraph.degree j : ℝ) ^ p
  have hD_nonneg : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  rcases hD_nonneg.eq_or_lt with hD0 | hD_pos
  · have hd0 := degree_eq_zero_of_sum_rpow_eq_zero hk hD0.symm
    have hsum_k0 : (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
        (((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^
            ((1 : ℝ) / (k : ℝ))) + ((k : ℝ) - 1)) ^ k - (k : ℝ) ^ k)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hd0 i hi, zero_mul]
    have hsum0 : ∑ i ∈ S, (G.toHypergraph.degree i : ℝ) = 0 := Finset.sum_eq_zero hd0
    rw [hsum_k0, ← hD0, zero_rpow_k_sub_one_div_k hk, hsum0]
    simpa using sub_nonneg.mpr (avg_degree_le_alphaSpectralRadius hk hα₀ hα₁ G)
  · classical
    set x := holderTestVec G S
    have hx := holderTestVec_mem_unitSphereNonneg hk hD_pos
    have hx_nonneg : ∀ i : V, 0 ≤ x i := (Hypermatrix.mem_unitSphereNonneg.mp hx).1
    have hray := eval_le_alphaSpectralRadius hk hα₀ hα₁ G hx
    have hedge_lb : ∀ e ∈ G.edges,
        (α / (k : ℝ) ^ (k - 1)) * (∑ v ∈ e, x v) ^ k +
            (1 - α) * (k : ℝ) * ∏ v ∈ e, x v ≤
          α * (∑ i ∈ e, x i ^ k) + (1 - α) * (k : ℝ) * ∏ v ∈ e, x v := fun e he ↦ by
      have hj := sum_pow_ge_pow_sum_div_pow_finset (by omega : 1 ≤ k) (G.edge_card e he)
        (fun i _ ↦ hx_nonneg i)
      have hmul := mul_le_mul_of_nonneg_left hj hα₀
      have hdiv : α * ((∑ i ∈ e, x i) ^ k / (k : ℝ) ^ (k - 1)) =
          (α / (k : ℝ) ^ (k - 1)) * (∑ i ∈ e, x i) ^ k := by ring
      linarith
    have hsum_lb := Finset.sum_le_sum hedge_lb
    rw [← eval_alphaTensor_eq_sum_edges (by omega) α G x, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum] at hsum_lb
    have hinc_pow : ∀ i ∈ S, ∀ e ∈ G.toHypergraph.incEdgeFinset i,
        (∑ v ∈ e, x v) ^ k =
          (((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^
            ((1 : ℝ) / (k : ℝ))) + ((k : ℝ) - 1)) ^ k) /
            (Fintype.card V : ℝ) := fun i hi e he ↦ by
      rcases Hypergraph.mem_incEdgeFinset.mp he with ⟨heE, hie⟩
      have heG : e ∈ G.edges := G.coe_mem_toHypergraph_edgeSet.mp heE
      have hcard_erase : ((e.erase i).card : ℝ) = (k : ℝ) - 1 := by
        have hc : (e.erase i).card = k - 1 := by
          rw [Finset.card_erase_of_mem hie, G.edge_card e heG]
        rw [hc, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      have hsum_e : (∑ v ∈ e, x v) =
          ((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^
            ((1 : ℝ) / (k : ℝ))) + ((k : ℝ) - 1)) /
            (Fintype.card V : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
        dsimp only [x]
        rw [← Finset.add_sum_erase e _ hie, holderTestVec_apply_of_mem hi,
          Finset.sum_congr rfl fun v hv ↦
            holderTestVec_apply_of_notMem (notMem_of_mem_erase_of_isStrongIndepSet hS hi he hv),
          Finset.sum_const, nsmul_eq_mul, hcard_erase]
        ring
      rw [hsum_e, div_pow, rpow_inv_k_pow_k hk (Nat.cast_nonneg _)]
    have hdisj_pow : ∀ e ∈ G.edges.filter (fun e ↦ Disjoint e S),
        (∑ v ∈ e, x v) ^ k = (k : ℝ) ^ k / (Fintype.card V : ℝ) := fun e he ↦ by
      rcases Finset.mem_filter.mp he with ⟨heG, hdisj⟩
      have hsum_e : (∑ v ∈ e, x v) =
          (k : ℝ) / (Fintype.card V : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
        dsimp only [x]
        rw [Finset.sum_congr rfl fun v hv ↦
            holderTestVec_apply_of_notMem (Finset.disjoint_left.mp hdisj hv),
          Finset.sum_const, G.edge_card e heG, nsmul_eq_mul, mul_one_div]
      rw [hsum_e, div_pow, rpow_inv_k_pow_k hk (Nat.cast_nonneg _)]
    have hsum_kpow :
        (∑ e ∈ G.edges, (∑ v ∈ e, x v) ^ k) =
          (1 / (Fintype.card V : ℝ)) *
            ((∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
                (((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^
                    ((1 : ℝ) / (k : ℝ))) + ((k : ℝ) - 1)) ^ k - (k : ℝ) ^ k)) +
              (G.edges.card : ℝ) * (k : ℝ) ^ k) := by
      rw [sum_edges_eq_add_filter_disjoint_of_isStrongIndepSet hS]
      have h1 : (∑ i ∈ S, ∑ e ∈ G.toHypergraph.incEdgeFinset i, (∑ v ∈ e, x v) ^ k) =
          (1 / (Fintype.card V : ℝ)) *
            ∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
              ((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^
                  ((1 : ℝ) / (k : ℝ))) + ((k : ℝ) - 1)) ^ k := by
        have hi_eq : ∀ i ∈ S,
            (∑ e ∈ G.toHypergraph.incEdgeFinset i, (∑ v ∈ e, x v) ^ k) =
              (1 / (Fintype.card V : ℝ)) *
                ((G.toHypergraph.degree i : ℝ) *
                  ((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^
                      ((1 : ℝ) / (k : ℝ))) + ((k : ℝ) - 1)) ^ k) := fun i hi ↦ by
          rw [Finset.sum_congr rfl (hinc_pow i hi), Finset.sum_const,
            Hypergraph.card_incEdgeFinset, nsmul_eq_mul]
          ring
        rw [Finset.sum_congr rfl hi_eq, ← Finset.mul_sum]
      have h2 : (∑ e ∈ G.edges.filter (fun e ↦ Disjoint e S), (∑ v ∈ e, x v) ^ k) =
          (1 / (Fintype.card V : ℝ)) *
            (((G.edges.card : ℝ) - ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) * (k : ℝ) ^ k) := by
        rw [Finset.sum_congr rfl hdisj_pow, Finset.sum_const, nsmul_eq_mul]
        have hcard_nat := card_filter_disjoint_add_sum_degree_of_isStrongIndepSet hS
        have hcard_real : ((G.edges.filter (fun e ↦ Disjoint e S)).card : ℝ) +
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) = (G.edges.card : ℝ) := by
          exact_mod_cast hcard_nat
        have hsub : ((G.edges.filter (fun e ↦ Disjoint e S)).card : ℝ) =
            (G.edges.card : ℝ) - ∑ i ∈ S, (G.toHypergraph.degree i : ℝ) := by linarith
        rw [hsub]; ring
      rw [h1, h2, ← mul_add]
      congr 1
      have hsplit : (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
            (((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^
                ((1 : ℝ) / (k : ℝ))) + ((k : ℝ) - 1)) ^ k - (k : ℝ) ^ k)) =
          (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
              ((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^
                  ((1 : ℝ) / (k : ℝ))) + ((k : ℝ) - 1)) ^ k) -
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) * (k : ℝ) ^ k := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_sub _ _ _
      rw [hsplit]; ring
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hkpow_ne : (k : ℝ) ^ (k - 1) ≠ 0 := (pow_pos hk_pos _).ne'
    have hk_split : (k : ℝ) ^ k = (k : ℝ) * (k : ℝ) ^ (k - 1) := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
      simp [pow_succ, mul_comm]
    rw [hsum_kpow, sum_edges_prod_holderTestVec hk hS hD_pos] at hsum_lb
    have hcomb :
        (α / (k : ℝ) ^ (k - 1)) * ((1 / (Fintype.card V : ℝ)) *
            ((∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
                (((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^
                    ((1 : ℝ) / (k : ℝ))) + ((k : ℝ) - 1)) ^ k - (k : ℝ) ^ k)) +
              (G.edges.card : ℝ) * (k : ℝ) ^ k)) +
          (1 - α) * (k : ℝ) * ((1 / (Fintype.card V : ℝ)) *
            ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * D ^ (((k : ℝ) - 1) / (k : ℝ)) +
              ((G.edges.card : ℝ) - ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)))) =
        (α / ((Fintype.card V : ℝ) * (k : ℝ) ^ (k - 1))) *
            (∑ i ∈ S, (G.toHypergraph.degree i : ℝ) *
              (((((S.card : ℝ) * (G.toHypergraph.degree i : ℝ) ^ p / D) ^
                  ((1 : ℝ) / (k : ℝ))) + ((k : ℝ) - 1)) ^ k - (k : ℝ) ^ k)) +
          ((1 - α) * (k : ℝ) / (Fintype.card V : ℝ)) *
            ((S.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * D ^ (((k : ℝ) - 1) / (k : ℝ)) -
              ∑ i ∈ S, (G.toHypergraph.degree i : ℝ)) +
          ((k : ℝ) * (G.edges.card : ℝ)) / (Fintype.card V : ℝ) := by
      have hn_ne : (Fintype.card V : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
      rw [hk_split]
      field_simp [hkpow_ne, hn_ne]
      ring
    rw [hcomb] at hsum_lb
    linarith

end StrongIndepBounds

end Papers.arxiv_2109_03507
