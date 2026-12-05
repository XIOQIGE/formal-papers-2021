module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T K Jahfar, A V Chithra, "Construction of
   equienergetic and Randic' equienergetic graphs", arXiv:2105.06819,
   https://arxiv.org/abs/2105.06819. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_06819.ShadowTwistOne
public import Papers.arxiv_2105_06819.ShadowTwistTwo

/-!
# Equienergetic and Randić Equienergetic Graph Families

Formalizes Section 4 (Propositions 4.1–4.4) of T K Jahfar and A V Chithra,
*"Construction of equienergetic and Randić equienergetic graphs"* (`arXiv:2105.06819v1`):

1. **Proposition 4.1 (`prop_4_1_*`)**: `F_1^m(G)` and `F_2^m(G)` have equal adjacency energy for
   all `2 ≤ m`, and for connected `G` with `4 ≤ m` they are non-cospectral (and hence
   equienergetic) if and only if `G` is non-bipartite.
2. **Randić spectral symmetry (`randicSpectrumMultiset_map_neg_iff_isBipartite`)**: for any finite
   graph `G`, every Randić eigenvalue satisfies `|ρ| ≤ 1`; for connected `G` on a nontrivial
   vertex set, `1 ∈ randicSpectrumMultiset G` and `-1 ∈ randicSpectrumMultiset G ↔ G.IsBipartite`,
   whence `randicSpectrumMultiset G = (randicSpectrumMultiset G).map (-·) ↔ G.IsBipartite`.
3. **Proposition 4.2 (`prop_4_2_*`)**: `F_1^m(G)` and `F_2^m(G)` have equal Randić energy for all
   `2 ≤ m`, and for connected `G` with `4 ≤ m` they are Randić non-cospectral (and hence Randić
   equienergetic) if and only if `G` is non-bipartite.
4. **Proposition 4.3 (`prop_4_3_*`)**: iterated line graphs `L^k(G₁)` and `L^k(G₂)` of regular
   non-cospectral graphs of equal order and degree `3 ≤ r₁` are `(iteratedLineDegree k r₁)`-regular,
   non-cospectral, Randić non-cospectral, and Randić equienergetic for all `2 ≤ k`.
5. **Proposition 4.4 (`prop_4_4_*`)**: direct (tensor) products `H.tensorProd G₁` and
   `H.tensorProd G₂` preserve Randić energy equality, non-cospectrality, and Randić
   non-cospectrality when `H` is connected and non-bipartite.

## Source correspondence

Corresponds to `subdivision_final.tex` (`arXiv:2105.06819v1`),
Section 4 (L1992–L2020):
- Proposition 4.1 (L1993–L1998) → `prop_4_1_energy_eq`, `prop_4_1_not_areCospectral_iff`,
  `prop_4_1_areEquienergetic`.
- Proposition 4.2 (L1999–L2004) → `prop_4_2_randicEnergy_eq`,
  `prop_4_2_not_areRandicCospectral_iff`, `prop_4_2_areRandicEquienergetic`.
- Proposition 4.3 (L2007–L2013) → `prop_4_3_iteratedLineGraph_randicEquienergetic`,
  `prop_4_3_iteratedLineGraph_randicEquienergetic_of_areRandicEquienergetic`.
- Proposition 4.4 (L2015–L2020) → `prop_4_4_tensorProd_randicEquienergetic`,
  `prop_4_4_tensorProd_not_areRandicCospectral`,
  `prop_4_4_tensorProd_randicEquienergetic_of_areRandicEquienergetic`.

## Formalization Notes

In `subdivision_final.tex` (L1993–L2020), Propositions 4.1–4.4 omit side conditions needed for
truth:
- Propositions 4.1 and 4.2 assert non-cospectrality of `F_1^m(G)` and `F_2^m(G)` for every `G`
  and `m`, whereas `F_1^m(G)` and `F_2^m(G)` are cospectral (and Randić cospectral) when `m ∈
  {2, 3}` or when `G` is bipartite.
- Proposition 4.3 omits the Ramane–Walikar bounds `3 ≤ r₁` and `2 ≤ k`.
- Proposition 4.4 allows `H` to be an arbitrary graph, whereas if `H` is edgeless (`⊥`) or
  bipartite (e.g. `K₂`), `H.tensorProd G₁` and `H.tensorProd G₂` can be cospectral and even
  isomorphic (for example `K₂ × C₆ ≃ K₂ × (C₃ ⊕ C₃)`). Connected non-bipartite `H` suffices.
-/

public section

open scoped Matrix Polynomial Kronecker

namespace Papers.arxiv_2105_06819

/-! ### 1. Proposition 4.1: Equienergetic Non-Cospectral Pair `F_1^m(G)` and `F_2^m(G)` -/

section Proposition41

private lemma multiset_nsmul_eq_iff {α : Type*} {k : ℕ} (hk : 0 < k)
    (S₁ S₂ : Multiset α) : k • S₁ = k • S₂ ↔ S₁ = S₂ := by
  classical
  refine ⟨fun h ↦ Multiset.ext.mpr fun x ↦ ?_, fun h ↦ congrArg (k • ·) h⟩
  have hx := congrArg (Multiset.count x) h
  rw [Multiset.count_nsmul, Multiset.count_nsmul] at hx
  exact Nat.eq_of_mul_eq_mul_left hk hx

private lemma shadowTwistOneAlphaPos_eq_two (m : ℕ) :
    shadowTwistOneAlphaPos m = shadowTwistTwoAlphaPos m := by
  rw [shadowTwistOneAlphaPos_apply, shadowTwistTwoAlphaPos_apply]

private lemma shadowTwistOneAlphaNeg_eq_two (m : ℕ) :
    shadowTwistOneAlphaNeg m = shadowTwistTwoAlphaNeg m := by
  rw [shadowTwistOneAlphaNeg_apply, shadowTwistTwoAlphaNeg_apply]

/-- For a connected finite simple graph `G`, its real adjacency spectrum multiset is invariant
under negation if and only if `G` is bipartite. -/
theorem spectrumMultiset_map_neg_iff_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    G.spectrumMultiset.map (- ·) = G.spectrumMultiset ↔ G.IsBipartite := by
  refine ⟨fun hsymm ↦ ?_, fun hbip ↦ hbip.spectrumMultiset_map_neg⟩
  have : Nonempty V := hG.nonempty
  have h0 : G.adjSpectralRadius ∈ G.spectrumMultiset := by
    rw [G.adjSpectralRadius_eq_adjEigenvalues_zero, G.spectrumMultiset_eq_map_adjEigenvalues]
    exact Multiset.mem_map.mpr
      ⟨⟨0, Fintype.card_pos⟩, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
  have hneg : -G.adjSpectralRadius ∈ G.spectrumMultiset := by
    rw [← hsymm]
    exact Multiset.mem_map.mpr ⟨G.adjSpectralRadius, h0, rfl⟩
  rw [G.spectrumMultiset_eq_map_adjEigenvalues, Multiset.mem_map] at hneg
  obtain ⟨i, _, hi⟩ := hneg
  by_contra hnb
  exact (hG.neg_adjSpectralRadius_lt_adjEigenvalues hnb i).ne' hi

/-- **Proposition 4.1 (energy equality, valid for `2 ≤ m`)**: `F_1^m(G)` and `F_2^m(G)` have
equal adjacency energy. -/
theorem prop_4_1_energy_eq {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} (hm : 2 ≤ m)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (shadowTwistOne m G).energy = (shadowTwistTwo m G).energy := by
  rw [thm_4_1_energy_shadowTwistOne hm G, thm_4_3_energy_shadowTwistTwo hm G]

/-- For `2 ≤ m` and connected `G`, `F_1^m(G)` and `F_2^m(G)` are adjacency cospectral if and only
if `m ≤ 3` or `G` is bipartite. -/
theorem areCospectral_shadowTwistOne_shadowTwistTwo_iff {V : Type*} [Fintype V] [DecidableEq V]
    {m : ℕ} (hm : 2 ≤ m) {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    (shadowTwistOne m G).AreCospectral (shadowTwistTwo m G) ↔ m ≤ 3 ∨ G.IsBipartite := by
  rw [SimpleGraph.areCospectral_iff_spectrumMultiset_eq,
    spectrumMultiset_shadowTwistOne hm G, spectrumMultiset_shadowTwistTwo hm G,
    shadowTwistOneAlphaPos_eq_two, shadowTwistOneAlphaNeg_eq_two]
  have hsplit : (m - 2) • G.spectrumMultiset.map (- ·) =
      ((m - 2) / 2) • G.spectrumMultiset.map (- ·) +
        ((m - 1) / 2) • G.spectrumMultiset.map (- ·) := by
    rw [← add_nsmul, show (m - 2) / 2 + (m - 1) / 2 = m - 2 by omega]
  rw [hsplit, add_assoc, add_right_inj, add_left_inj]
  by_cases hm3 : m ≤ 3
  · have hzero : (m - 2) / 2 = 0 := by omega
    simp [hm3, hzero]
  · have hk : 0 < (m - 2) / 2 := by omega
    rw [multiset_nsmul_eq_iff hk, eq_comm, spectrumMultiset_map_neg_iff_isBipartite hG]
    exact ⟨Or.inr, fun h ↦ h.resolve_left hm3⟩

/-- **Proposition 4.1 (non-cospectrality characterization, sharp for `4 ≤ m`)**: for `4 ≤ m` and
connected `G`, `F_1^m(G)` and `F_2^m(G)` are non-cospectral if and only if `G` is non-bipartite.
-/
theorem prop_4_1_not_areCospectral_iff {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (hm : 4 ≤ m) {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    ¬ (shadowTwistOne m G).AreCospectral (shadowTwistTwo m G) ↔ ¬ G.IsBipartite := by
  rw [areCospectral_shadowTwistOne_shadowTwistTwo_iff (by omega) hG]
  have hm3 : ¬ m ≤ 3 := by omega
  simp [hm3]

/-- **Proposition 4.1 (equienergetic family, sharp for `4 ≤ m`)**: if `4 ≤ m` and `G` is
connected and non-bipartite, then `F_1^m(G)` and `F_2^m(G)` are equienergetic. -/
theorem prop_4_1_areEquienergetic {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (hm : 4 ≤ m) {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (hnb : ¬ G.IsBipartite) :
    AreEquienergetic (shadowTwistOne m G) (shadowTwistTwo m G) := by
  rw [areEquienergetic_iff]
  refine ⟨rfl, ⟨fun φ ↦ ?_⟩, prop_4_1_energy_eq (by omega) G⟩
  exact (prop_4_1_not_areCospectral_iff hm hG).mpr hnb φ.areCospectral

end Proposition41

/-! ### 2. Randić Spectral Bounds and Symmetry for Connected Graphs -/

section RandicSymmetry

private lemma degree_pos_of_connected {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (u : V) : 0 < G.degree u := by
  obtain ⟨w, hwu⟩ := exists_ne u
  cases (hG.preconnected u w).some with
  | nil => exact False.elim (hwu rfl)
  | @cons _ v _ huv _ =>
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩

private lemma mem_roots_of_mulVec_eq_smul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {θ : ℝ} {v : n → ℝ} (hv0 : v ≠ 0)
    (heig : A *ᵥ v = θ • v) : θ ∈ A.charpoly.roots := by
  rw [← Multiset.count_pos]
  have hvker : v ∈ LinearMap.ker (A.toLin' - θ • LinearMap.id) := by
    simp [LinearMap.mem_ker, heig]
  have hpos : 0 < Module.finrank ℝ (LinearMap.ker (A.toLin' - θ • LinearMap.id)) :=
    Module.finrank_pos_iff.mpr
      (nontrivial_iff.mpr ⟨⟨v, hvker⟩, 0, fun h ↦ hv0 (congrArg Subtype.val h)⟩)
  exact hpos.trans_le (finrank_ker_toLin'_sub_smul_le_count_roots hA θ)

private lemma exists_eigenvector_of_mem_roots {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {θ : ℝ} (hθ : θ ∈ A.charpoly.roots) :
    ∃ v : n → ℝ, v ≠ 0 ∧ A *ᵥ v = θ • v := by
  have hroots : A.charpoly.roots = Multiset.map hA.eigenvalues Finset.univ.val := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hA.roots_charpoly_eq_eigenvalues
  rw [hroots, Multiset.mem_map] at hθ
  obtain ⟨i, _, hi⟩ := hθ
  refine ⟨⇑(hA.eigenvectorBasis i), ?_, ?_⟩
  · exact (WithLp.ofLp_eq_zero 2).ne.2 (hA.eigenvectorBasis.orthonormal.ne_zero i)
  · simpa [hi] using hA.mulVec_eigenvectorBasis i

/-- For a connected finite graph `G` on a nontrivial vertex type, `1` is always a Randić
eigenvalue (with eigenvector `v ↦ √(G.degree v)`). -/
theorem one_mem_randicSpectrumMultiset_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    (1 : ℝ) ∈ randicSpectrumMultiset G := by
  let x : V → ℝ := fun v ↦ Real.sqrt (G.degree v : ℝ)
  have hx0 : x ≠ 0 := by
    obtain ⟨v₀⟩ := hG.nonempty
    intro h0
    have hpos : 0 < (G.degree v₀ : ℝ) := Nat.cast_pos.mpr (degree_pos_of_connected hG v₀)
    have hv := congrFun h0 v₀
    exact (Real.sqrt_pos.mpr hpos).ne' hv
  have heig : randicMatrix G *ᵥ x = (1 : ℝ) • x := by
    ext u
    have hdu : 0 < (G.degree u : ℝ) := Nat.cast_pos.mpr (degree_pos_of_connected hG u)
    have hsu_ne : Real.sqrt (G.degree u : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hdu).ne'
    simp only [Matrix.mulVec, dotProduct, one_smul]
    calc
      ∑ v : V, randicMatrix G u v * x v
          = ∑ v : V, if G.Adj u v then 1 / Real.sqrt (G.degree u : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            by_cases huv : G.Adj u v
            · have hdv : 0 < (G.degree v : ℝ) := Nat.cast_pos.mpr (degree_pos_of_connected hG v)
              have hsv_ne : Real.sqrt (G.degree v : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hdv).ne'
              simp only [randicMatrix_apply, huv, ite_true, x,
                Real.sqrt_mul (Nat.cast_nonneg _)]
              field_simp [hsu_ne, hsv_ne]
            · simp [randicMatrix_apply, huv]
      _ = ∑ v ∈ G.neighborFinset u, (1 / Real.sqrt (G.degree u : ℝ)) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext v
            simp
      _ = (G.degree u : ℝ) * (1 / Real.sqrt (G.degree u : ℝ)) := by
            rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
      _ = (Real.sqrt (G.degree u : ℝ) * Real.sqrt (G.degree u : ℝ)) *
            (1 / Real.sqrt (G.degree u : ℝ)) := by rw [Real.mul_self_sqrt hdu.le]
      _ = x u := by
            dsimp only [x]
            field_simp [hsu_ne]
  rw [randicSpectrumMultiset_def]
  exact mem_roots_of_mulVec_eq_smul (isHermitian_randicMatrix G) hx0 heig

private lemma sum_if_adj_mul_const {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) (c : ℝ) :
    (∑ v : V, if G.Adj u v then c else 0) = (G.degree u : ℝ) * c := by
  have hf : (∑ v : V, if G.Adj u v then c else 0) = ∑ _v ∈ G.neighborFinset u, c := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext v
    simp
  rw [hf, Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]

private lemma randic_quadratic_identity {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → ℝ) {s : ℝ} (hs : s ^ 2 = 1) :
    let w : V → ℝ := fun u ↦ if G.degree u = 0 then 0 else x u / Real.sqrt (G.degree u : ℝ)
    (∑ u : V, if G.degree u = 0 then 0 else x u ^ 2) + s * (x ⬝ᵥ (randicMatrix G *ᵥ x)) =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, if G.Adj u v then (w u + s * w v) ^ 2 else 0 := by
  intro w
  have hdeg_sq (u : V) :
      (G.degree u : ℝ) * w u ^ 2 = if G.degree u = 0 then 0 else x u ^ 2 := by
    by_cases hu : G.degree u = 0
    · simp [w, hu]
    · have hpos : (0 : ℝ) < G.degree u := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hu)
      simp only [w, hu, ite_false, div_pow, Real.sq_sqrt hpos.le]
      field_simp [hpos.ne']
  have hw_ne (z : V) (hz : G.degree z ≠ 0) : w z = x z / Real.sqrt (G.degree z : ℝ) := by
    simp [w, hz]
  have hterm (u v : V) :
      (if G.Adj u v then (w u + s * w v) ^ 2 else 0) =
        (if G.Adj u v then w u ^ 2 else 0) + (if G.Adj u v then w v ^ 2 else 0) +
          2 * s * (x u * (randicMatrix G u v * x v)) := by
    by_cases huv : G.Adj u v
    · have hu0 : G.degree u ≠ 0 := by
        rw [← G.card_neighborFinset_eq_degree]
        exact (Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩).ne'
      have hv0 : G.degree v ≠ 0 := by
        rw [← G.card_neighborFinset_eq_degree]
        exact (Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr huv.symm⟩).ne'
      simp only [huv, ite_true, randicMatrix_apply, hw_ne u hu0, hw_ne v hv0,
        Real.sqrt_mul (Nat.cast_nonneg _)]
      linear_combination (x v / Real.sqrt (G.degree v : ℝ)) ^ 2 * hs
    · simp [randicMatrix_apply, huv]
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 : (∑ u : V, ∑ v : V, if G.Adj u v then w u ^ 2 else 0) =
      ∑ u : V, if G.degree u = 0 then 0 else x u ^ 2 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [sum_if_adj_mul_const, hdeg_sq]
  have h2 : (∑ u : V, ∑ v : V, if G.Adj u v then w v ^ 2 else 0) =
      ∑ v : V, if G.degree v = 0 then 0 else x v ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hcomm : (∑ u : V, if G.Adj u v then w v ^ 2 else 0) =
        ∑ u : V, if G.Adj v u then w v ^ 2 else 0 :=
      Finset.sum_congr rfl fun u _ ↦ by simp only [G.adj_comm]
    rw [hcomm, sum_if_adj_mul_const, hdeg_sq]
  have h3 : (∑ u : V, ∑ v : V, 2 * s * (x u * (randicMatrix G u v * x v))) =
      2 * s * (x ⬝ᵥ (randicMatrix G *ᵥ x)) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [h1, h2, h3]
  ring

private lemma abs_dotProduct_randicMatrix_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → ℝ) :
    |x ⬝ᵥ (randicMatrix G *ᵥ x)| ≤ x ⬝ᵥ x := by
  have hnz_le : (∑ u : V, if G.degree u = 0 then 0 else x u ^ 2) ≤ x ⬝ᵥ x := by
    refine Finset.sum_le_sum fun u _ ↦ ?_
    by_cases hu : G.degree u = 0
    · simp [hu, mul_self_nonneg]
    · simp [hu, sq]
  have hnn (s : ℝ) : 0 ≤ (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
      if G.Adj u v then
        ((if G.degree u = 0 then 0 else x u / Real.sqrt (G.degree u : ℝ)) +
          s * (if G.degree v = 0 then 0 else x v / Real.sqrt (G.degree v : ℝ))) ^ 2
      else 0 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ by
      by_cases h : G.Adj u v <;> simp [h, sq_nonneg])
  have hs1 := randic_quadratic_identity G x (s := 1) (by norm_num)
  have hsn1 := randic_quadratic_identity G x (s := -1) (by norm_num)
  have hnn1 := hnn 1
  have hnnn1 := hnn (-1)
  rw [abs_le]
  constructor <;> linarith

/-- Every Randić eigenvalue `ρ ∈ randicSpectrumMultiset G` of any finite simple graph `G`
satisfies `|ρ| ≤ 1`. -/
theorem abs_le_one_of_mem_randicSpectrumMultiset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ρ : ℝ} (hρ : ρ ∈ randicSpectrumMultiset G) :
    |ρ| ≤ 1 := by
  rw [randicSpectrumMultiset_def] at hρ
  obtain ⟨x, hx0, heig⟩ := exists_eigenvector_of_mem_roots (isHermitian_randicMatrix G) hρ
  have hxx : 0 < x ⬝ᵥ x := by
    obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hx0
    have hle : x v₀ * x v₀ ≤ ∑ v : V, x v * x v :=
      Finset.single_le_sum (fun v _ ↦ mul_self_nonneg (x v)) (Finset.mem_univ v₀)
    exact (mul_self_pos.mpr hv₀).trans_le hle
  have hmul : |ρ| * (x ⬝ᵥ x) ≤ 1 * (x ⬝ᵥ x) := by
    calc
      |ρ| * (x ⬝ᵥ x) = |ρ * (x ⬝ᵥ x)| := by rw [abs_mul, abs_of_pos hxx]
      _ = |x ⬝ᵥ (randicMatrix G *ᵥ x)| := by rw [heig, dotProduct_smul, smul_eq_mul]
      _ ≤ x ⬝ᵥ x := abs_dotProduct_randicMatrix_le G x
      _ = 1 * (x ⬝ᵥ x) := (one_mul _).symm
  exact le_of_mul_le_mul_right hmul hxx

private lemma walk_abs_eq_of_adj_sum_zero {V : Type*} {G : SimpleGraph V} {w : V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → w a + w b = 0) :
    ∀ {u v : V} (_ : G.Walk u v), |w u| = |w v|
  | _, _, .nil => rfl
  | _, _, .cons huv p => by
    rw [eq_neg_of_add_eq_zero_left (hw huv), abs_neg, walk_abs_eq_of_adj_sum_zero hw p]

/-- For a connected finite graph `G` on a nontrivial vertex type, `-1` is a Randić eigenvalue
if and only if `G` is bipartite. -/
theorem neg_one_mem_randicSpectrumMultiset_iff_isBipartite {V : Type*} [Fintype V]
    [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    (-1 : ℝ) ∈ randicSpectrumMultiset G ↔ G.IsBipartite := by
  refine ⟨fun hmem ↦ ?_, fun hbip ↦ ?_⟩
  · rw [randicSpectrumMultiset_def] at hmem
    obtain ⟨x, hx0, heig⟩ := exists_eigenvector_of_mem_roots (isHermitian_randicMatrix G) hmem
    have hdeg_ne : ∀ u : V, G.degree u ≠ 0 := fun u ↦ (degree_pos_of_connected hG u).ne'
    let w : V → ℝ := fun u ↦ if G.degree u = 0 then 0 else x u / Real.sqrt (G.degree u : ℝ)
    have hid := randic_quadratic_identity G x (s := 1) (by norm_num)
    have hnz : (∑ u : V, if G.degree u = 0 then 0 else x u ^ 2) = x ⬝ᵥ x := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp [hdeg_ne u, sq]
    have hdot : x ⬝ᵥ (randicMatrix G *ᵥ x) = -(x ⬝ᵥ x) := by
      rw [heig, dotProduct_smul, smul_eq_mul]; ring
    rw [hnz, hdot] at hid
    have hsum0 : ∑ u : V, ∑ v : V, (if G.Adj u v then (w u + 1 * w v) ^ 2 else 0) = 0 := by
      dsimp only [w] at hid ⊢
      linarith
    have hnn_u : ∀ u ∈ (Finset.univ : Finset V),
        0 ≤ ∑ v : V, if G.Adj u v then (w u + 1 * w v) ^ 2 else 0 := fun u _ ↦
      Finset.sum_nonneg fun v _ ↦ by by_cases h : G.Adj u v <;> simp [h, sq_nonneg]
    have hadj_sum : ∀ ⦃u v : V⦄, G.Adj u v → w u + w v = 0 := by
      intro u v huv
      have hu0 := (Finset.sum_eq_zero_iff_of_nonneg hnn_u).mp hsum0 u (Finset.mem_univ u)
      have hv0 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ by
        by_cases h : G.Adj u z <;> simp [h, sq_nonneg]).mp hu0 v (Finset.mem_univ v)
      simp only [huv, ite_true, one_mul, sq_eq_zero_iff] at hv0
      exact hv0
    obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hx0
    have hw0_v₀ : w v₀ ≠ 0 := by
      have hpos : 0 < (G.degree v₀ : ℝ) := Nat.cast_pos.mpr (degree_pos_of_connected hG v₀)
      simp only [w, hdeg_ne v₀, ite_false]
      exact div_ne_zero hv₀ (Real.sqrt_pos.mpr hpos).ne'
    have hw_ne : ∀ v : V, w v ≠ 0 := fun v ↦
      abs_ne_zero.mp ((walk_abs_eq_of_adj_sum_zero hadj_sum (hG.preconnected v v₀).some).trans_ne
        (abs_ne_zero.mpr hw0_v₀))
    refine ⟨SimpleGraph.Coloring.mk (fun v ↦ if 0 < w v then (0 : Fin 2) else 1) ?_⟩
    intro u v huv
    have hsum := hadj_sum huv
    have hu_ne := hw_ne u
    split_ifs with hu hv
    · linarith
    · decide
    · decide
    · have hu_neg : w u < 0 := lt_of_le_of_ne (not_lt.mp hu) hu_ne
      linarith
  · obtain ⟨c⟩ := hbip
    let s : V → ℝ := fun v ↦ if c v = 0 then 1 else -1
    let y : V → ℝ := fun v ↦ s v * Real.sqrt (G.degree v : ℝ)
    have hy0 : y ≠ 0 := by
      obtain ⟨v₀⟩ := hG.nonempty
      have hdu : 0 < (G.degree v₀ : ℝ) := Nat.cast_pos.mpr (degree_pos_of_connected hG v₀)
      have hs0 : s v₀ ≠ 0 := by dsimp only [s]; split_ifs <;> norm_num
      intro h0
      have hv := congrFun h0 v₀
      exact (mul_ne_zero hs0 (Real.sqrt_pos.mpr hdu).ne') hv
    have heig : randicMatrix G *ᵥ y = (-1 : ℝ) • y := by
      ext u
      have hdu : 0 < (G.degree u : ℝ) := Nat.cast_pos.mpr (degree_pos_of_connected hG u)
      have hsu_ne : Real.sqrt (G.degree u : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hdu).ne'
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, neg_one_mul]
      calc
        ∑ v : V, randicMatrix G u v * y v
            = ∑ v : V, if G.Adj u v then (-s u) / Real.sqrt (G.degree u : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              by_cases huv : G.Adj u v
              · have hdv : 0 < (G.degree v : ℝ) :=
                  Nat.cast_pos.mpr (degree_pos_of_connected hG v)
                have hsv_ne : Real.sqrt (G.degree v : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hdv).ne'
                have hne : c u ≠ c v := c.valid huv
                have hsv_eq : s v = -s u := by
                  dsimp only [s]
                  rcases eq_or_ne (c u) 0 with h1 | h1 <;> rcases eq_or_ne (c v) 0 with h2 | h2
                  · exact absurd (h1.trans h2.symm) hne
                  · simp [h1, h2]
                  · simp [h1, h2]
                  · exact absurd (by omega : c u = c v) hne
                simp only [randicMatrix_apply, huv, ite_true, y, hsv_eq,
                  Real.sqrt_mul (Nat.cast_nonneg _)]
                field_simp [hsu_ne, hsv_ne]
              · simp [randicMatrix_apply, huv]
        _ = ∑ v ∈ G.neighborFinset u, ((-s u) / Real.sqrt (G.degree u : ℝ)) := by
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ ↦ rfl
              ext v
              simp
        _ = (G.degree u : ℝ) * ((-s u) / Real.sqrt (G.degree u : ℝ)) := by
              rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
        _ = (Real.sqrt (G.degree u : ℝ) * Real.sqrt (G.degree u : ℝ)) *
              ((-s u) / Real.sqrt (G.degree u : ℝ)) := by rw [Real.mul_self_sqrt hdu.le]
        _ = -y u := by
              dsimp only [y]
              field_simp [hsu_ne]
    rw [randicSpectrumMultiset_def]
    exact mem_roots_of_mulVec_eq_smul (isHermitian_randicMatrix G) hy0 heig

/-- For any finite bipartite graph `G`, `randicSpectrumMultiset G` is invariant under negation. -/
theorem randicSpectrumMultiset_map_neg_of_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hbip : G.IsBipartite) :
    (randicSpectrumMultiset G).map (- ·) = randicSpectrumMultiset G := by
  obtain ⟨c⟩ := hbip
  let s : V → ℝ := fun v ↦ if c v = 0 then 1 else -1
  have hs : ∀ v, s v = 1 ∨ s v = -1 := fun v ↦ by dsimp only [s]; split_ifs <;> simp
  have hconj : -(Matrix.diagonal s * randicMatrix G * Matrix.diagonal s) = randicMatrix G := by
    ext u v
    simp only [Matrix.neg_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases huv : G.Adj u v
    · have hne : c u ≠ c v := c.valid huv
      have hss : s u * s v = -1 := by
        dsimp only [s]
        rcases eq_or_ne (c u) 0 with h1 | h1 <;> rcases eq_or_ne (c v) 0 with h2 | h2
        · exact absurd (h1.trans h2.symm) hne
        · simp [h1, h2]
        · simp [h1, h2]
        · exact absurd (by omega : c u = c v) hne
      calc
        -(s u * randicMatrix G u v * s v)
            = -(s u * s v) * randicMatrix G u v := by ring
        _ = randicMatrix G u v := by rw [hss]; ring
    · simp [randicMatrix_apply, huv]
  have hR := isHermitian_randicMatrix G
  have hev : ∀ i : Fin (Fintype.card V), hR.eigenvalues₀ (Fin.rev i) = -hR.eigenvalues₀ i := by
    intro i
    have hneg := hR.eigenvalues₀_neg_conj_diagonal_sign hs (Fin.rev i)
    have heq : (hR.conj_diagonal s).neg.eigenvalues₀ (Fin.rev i) =
        hR.eigenvalues₀ (Fin.rev i) := by
      congr 1
    rw [← heq, hneg, Fin.rev_rev]
  have hroots : randicSpectrumMultiset G = Multiset.map hR.eigenvalues₀ Finset.univ.val := by
    simpa only [randicSpectrumMultiset_def, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hR.roots_charpoly_eq_eigenvalues₀
  have hcomp : ((- ·) ∘ hR.eigenvalues₀) = hR.eigenvalues₀ ∘ Fin.revPerm := funext fun i ↦ by
    simp [hev i]
  have hval : Multiset.map (Fin.revPerm (n := Fintype.card V)) Finset.univ.val = Finset.univ.val :=
    congrArg Finset.val (Finset.map_univ_equiv (Fin.revPerm (n := Fintype.card V)))
  calc
    (randicSpectrumMultiset G).map (- ·)
        = Multiset.map ((- ·) ∘ hR.eigenvalues₀) Finset.univ.val := by
            rw [hroots, Multiset.map_map]
    _ = Multiset.map (hR.eigenvalues₀ ∘ Fin.revPerm) Finset.univ.val := by rw [hcomp]
    _ = Multiset.map hR.eigenvalues₀
          (Multiset.map (Fin.revPerm (n := Fintype.card V)) Finset.univ.val) := by
            rw [← Multiset.map_map]
    _ = randicSpectrumMultiset G := by rw [hval, hroots]

/-- For a connected finite graph `G`, its Randić spectrum multiset is invariant under negation
if and only if `G` is bipartite. -/
theorem randicSpectrumMultiset_map_neg_iff_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    randicSpectrumMultiset G = (randicSpectrumMultiset G).map (- ·) ↔ G.IsBipartite := by
  refine ⟨fun hsymm ↦ ?_, fun hbip ↦ (randicSpectrumMultiset_map_neg_of_isBipartite hbip).symm⟩
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · exact ⟨SimpleGraph.Coloring.mk (fun _ ↦ 0) fun {u v} huv ↦
      absurd (Subsingleton.elim u v) huv.ne⟩
  · have h1 := one_mem_randicSpectrumMultiset_of_connected hG
    have hn1 : (-1 : ℝ) ∈ randicSpectrumMultiset G := by
      rw [hsymm]
      exact Multiset.mem_map.mpr ⟨1, h1, by norm_num⟩
    exact (neg_one_mem_randicSpectrumMultiset_iff_isBipartite hG).mp hn1

end RandicSymmetry

/-! ### 3. Proposition 4.2: Randić Equienergetic Non-Cospectral Pair `F_1^m(G)` and `F_2^m(G)` -/

section Proposition42

/-- **Proposition 4.2 (Randić energy equality, valid for `2 ≤ m`)**: `F_1^m(G)` and `F_2^m(G)`
have equal Randić energy. -/
theorem prop_4_2_randicEnergy_eq {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} (hm : 2 ≤ m)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    randicEnergy (shadowTwistOne m G) = randicEnergy (shadowTwistTwo m G) := by
  rw [thm_4_2_randicEnergy_shadowTwistOne hm G, thm_4_4_randicEnergy_shadowTwistTwo hm G]

/-- For `2 ≤ m` and connected `G`, `F_1^m(G)` and `F_2^m(G)` are Randić cospectral if and only if
`m ≤ 3` or `G` is bipartite. -/
theorem areRandicCospectral_shadowTwistOne_shadowTwistTwo_iff {V : Type*} [Fintype V]
    [DecidableEq V] {m : ℕ} (hm : 2 ≤ m) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    AreRandicCospectral (shadowTwistOne m G) (shadowTwistTwo m G) ↔ m ≤ 3 ∨ G.IsBipartite := by
  rw [areRandicCospectral_iff_randicSpectrumMultiset_eq,
    randicSpectrumMultiset_shadowTwistOne hm G, randicSpectrumMultiset_shadowTwistTwo hm G]
  have hneg_mul : (-(1 / ((m : ℝ) * ((m : ℝ) - 1)))) = (-1 / ((m : ℝ) * ((m : ℝ) - 1))) := by
    ring
  have hneg_m1 : (-(1 / ((m : ℝ) - 1))) = (-1 / ((m : ℝ) - 1)) := by ring
  have hsplit : (m - 2) • (randicSpectrumMultiset G).map ((-1 / ((m : ℝ) - 1)) * ·) =
      ((m - 2) / 2) • (randicSpectrumMultiset G).map ((-1 / ((m : ℝ) - 1)) * ·) +
        ((m - 1) / 2) • (randicSpectrumMultiset G).map ((-1 / ((m : ℝ) - 1)) * ·) := by
    rw [← add_nsmul, show (m - 2) / 2 + (m - 1) / 2 = m - 2 by omega]
  rw [hneg_mul, hneg_m1, hsplit, add_assoc, add_right_inj, add_left_inj]
  by_cases hm3 : m ≤ 3
  · have hzero : (m - 2) / 2 = 0 := by omega
    simp [hm3, hzero]
  · have hk : 0 < (m - 2) / 2 := by omega
    have hm1 : (1 / ((m : ℝ) - 1)) ≠ 0 := by
      have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
      exact one_div_ne_zero (by linarith)
    rw [multiset_nsmul_eq_iff hk]
    have hmap : (randicSpectrumMultiset G).map ((-1 / ((m : ℝ) - 1)) * ·) =
        ((randicSpectrumMultiset G).map (- ·)).map ((1 / ((m : ℝ) - 1)) * ·) := by
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun r _ ↦ ?_
      simp only [Function.comp_apply]
      ring
    rw [hmap, (Multiset.map_injective (mul_right_injective₀ hm1)).eq_iff,
      randicSpectrumMultiset_map_neg_iff_isBipartite hG]
    exact ⟨Or.inr, fun h ↦ h.resolve_left hm3⟩

/-- **Proposition 4.2 (Randić non-cospectrality characterization, sharp for `4 ≤ m`)**: for `4 ≤ m`
and connected `G`, `F_1^m(G)` and `F_2^m(G)` are Randić non-cospectral if and only if `G` is
non-bipartite. -/
theorem prop_4_2_not_areRandicCospectral_iff {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (hm : 4 ≤ m) {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    ¬ AreRandicCospectral (shadowTwistOne m G) (shadowTwistTwo m G) ↔ ¬ G.IsBipartite := by
  rw [areRandicCospectral_shadowTwistOne_shadowTwistTwo_iff (by omega) hG]
  have hm3 : ¬ m ≤ 3 := by omega
  simp [hm3]

/-- **Proposition 4.2 (Randić equienergetic family, sharp for `4 ≤ m`)**: if `4 ≤ m` and `G` is
connected and non-bipartite, then `F_1^m(G)` and `F_2^m(G)` are Randić equienergetic,
adjacency non-cospectral, and Randić non-cospectral. -/
theorem prop_4_2_areRandicEquienergetic {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (hm : 4 ≤ m) {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (hnb : ¬ G.IsBipartite) :
    AreRandicEquienergetic (shadowTwistOne m G) (shadowTwistTwo m G) ∧
      ¬ (shadowTwistOne m G).AreCospectral (shadowTwistTwo m G) ∧
      ¬ AreRandicCospectral (shadowTwistOne m G) (shadowTwistTwo m G) := by
  have hncos := (prop_4_1_not_areCospectral_iff hm hG).mpr hnb
  have hnrcos := (prop_4_2_not_areRandicCospectral_iff hm hG).mpr hnb
  refine ⟨?_, hncos, hnrcos⟩
  rw [areRandicEquienergetic_iff]
  exact ⟨rfl, ⟨fun φ ↦ hncos φ.areCospectral⟩, prop_4_2_randicEnergy_eq (by omega) G⟩

end Proposition42

/-! ### 4. Proposition 4.3: Iterated Line Graphs of Regular Graphs -/

section Proposition43

private lemma three_le_iteratedLineDegree {r : ℕ} (hr : 3 ≤ r) :
    ∀ k : ℕ, 3 ≤ SimpleGraph.iteratedLineDegree k r
  | 0 => by rw [SimpleGraph.iteratedLineDegree_zero]; exact hr
  | k + 1 => by
    have hk := three_le_iteratedLineDegree hr k
    rw [SimpleGraph.iteratedLineDegree_succ]
    omega

private lemma roots_charpoly_smul_hermitian {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) (c : ℝ) :
    (c • M).charpoly.roots = M.charpoly.roots.map (c * ·) := by
  rw [hM.charpoly_smul_eq c, Polynomial.roots_prod]
  · have hMroots : M.charpoly.roots = Multiset.map hM.eigenvalues Finset.univ.val := by
      simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hM.roots_charpoly_eq_eigenvalues
    rw [hMroots, Multiset.map_map]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    rfl
  · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _

private lemma charpoly_eq_prod_roots_hermitian {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    M.charpoly = (M.charpoly.roots.map fun r : ℝ ↦ Polynomial.X - Polynomial.C r).prod := by
  have hMroots : M.charpoly.roots = Multiset.map hM.eigenvalues Finset.univ.val := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hM.roots_charpoly_eq_eigenvalues
  rw [hMroots, Multiset.map_map, hM.charpoly_eq, Finset.prod_eq_multiset_prod]
  rfl

private lemma charpoly_smul_eq_iff {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
    [DecidableEq V₂] {A : Matrix V₁ V₁ ℝ} {B : Matrix V₂ V₂ ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) {c : ℝ} (hc : c ≠ 0) :
    (c • A).charpoly = (c • B).charpoly ↔ A.charpoly = B.charpoly := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hr := congrArg Polynomial.roots h
    rw [roots_charpoly_smul_hermitian hA c, roots_charpoly_smul_hermitian hB c] at hr
    have hroots_eq := Multiset.map_injective (mul_right_injective₀ hc) hr
    rw [charpoly_eq_prod_roots_hermitian hA, charpoly_eq_prod_roots_hermitian hB, hroots_eq]
  · have hroots_eq := congrArg Polynomial.roots h
    rw [charpoly_eq_prod_roots_hermitian (hA.smul (IsSelfAdjoint.all c)),
      charpoly_eq_prod_roots_hermitian (hB.smul (IsSelfAdjoint.all c)),
      roots_charpoly_smul_hermitian hA c, roots_charpoly_smul_hermitian hB c, hroots_eq]

/-- For two `r`-regular finite graphs of equal positive degree `1 ≤ r`, Randić cospectrality
coincides with adjacency cospectrality. -/
theorem areRandicCospectral_iff_areCospectral_of_isRegularOfDegree {V₁ V₂ : Type*} [Fintype V₁]
    [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {r : ℕ} (hr : 1 ≤ r)
    (hG₁ : G₁.IsRegularOfDegree r) (hG₂ : G₂.IsRegularOfDegree r) :
    AreRandicCospectral G₁ G₂ ↔ G₁.AreCospectral G₂ := by
  have hc : (1 / (r : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  rw [areRandicCospectral_iff, SimpleGraph.areCospectral_def,
    randicMatrix_eq_smul_adjMatrix_of_isRegularOfDegree hr hG₁,
    randicMatrix_eq_smul_adjMatrix_of_isRegularOfDegree hr hG₂]
  exact charpoly_smul_eq_iff G₁.isHermitian_adjMatrix_real G₂.isHermitian_adjMatrix_real hc

/-- **Proposition 4.3 (iterated line graphs, sharp for `3 ≤ r₁` and `2 ≤ k`)**: if `G₁` and `G₂`
are non-cospectral `r₁`-regular graphs on equal-sized vertex sets with `3 ≤ r₁`, then for every
`2 ≤ k`, `G₁.iteratedLineGraph k` and `G₂.iteratedLineGraph k` are
`(iteratedLineDegree k r₁)`-regular, non-cospectral, Randić non-cospectral, and Randić
equienergetic. -/
theorem prop_4_3_iteratedLineGraph_randicEquienergetic {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {r₁ k : ℕ}
    (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₁) (hr : 3 ≤ r₁)
    (hcard : Fintype.card V₁ = Fintype.card V₂) (hncos : ¬ G₁.AreCospectral G₂) (hk : 2 ≤ k) :
    (G₁.iteratedLineGraph k).IsRegularOfDegree (SimpleGraph.iteratedLineDegree k r₁) ∧
      (G₂.iteratedLineGraph k).IsRegularOfDegree (SimpleGraph.iteratedLineDegree k r₁) ∧
      ¬ (G₁.iteratedLineGraph k).AreCospectral (G₂.iteratedLineGraph k) ∧
      ¬ AreRandicCospectral (G₁.iteratedLineGraph k) (G₂.iteratedLineGraph k) ∧
      AreRandicEquienergetic (G₁.iteratedLineGraph k) (G₂.iteratedLineGraph k) := by
  obtain ⟨hL₁, hL₂, hLncos, hLeq⟩ :=
    thm_2_1_ramane_walikar hG₁ hG₂ hr hcard hncos hk
  rw [areEquienergetic_iff] at hLeq
  obtain ⟨hLcard, hLiso, hLeq_e⟩ := hLeq
  have hd : 1 ≤ SimpleGraph.iteratedLineDegree k r₁ :=
    le_trans (by omega) (three_le_iteratedLineDegree hr k)
  have hLnrcos : ¬ AreRandicCospectral (G₁.iteratedLineGraph k) (G₂.iteratedLineGraph k) := by
    rwa [areRandicCospectral_iff_areCospectral_of_isRegularOfDegree hd hL₁ hL₂]
  have hLre : randicEnergy (G₁.iteratedLineGraph k) = randicEnergy (G₂.iteratedLineGraph k) := by
    rw [prop_2_3_randicEnergy_of_isRegularOfDegree hd hL₁,
      prop_2_3_randicEnergy_of_isRegularOfDegree hd hL₂, hLeq_e]
  refine ⟨hL₁, hL₂, hLncos, hLnrcos, ?_⟩
  rw [areRandicEquienergetic_iff]
  exact ⟨hLcard, hLiso, hLre⟩

/-- Corollary of `prop_4_3_iteratedLineGraph_randicEquienergetic` phrased directly in terms of
`AreRandicEquienergetic G₁ G₂`. -/
theorem prop_4_3_iteratedLineGraph_randicEquienergetic_of_areRandicEquienergetic {V₁ V₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {r₁ k : ℕ}
    (hG₁ : G₁.IsRegularOfDegree r₁) (hG₂ : G₂.IsRegularOfDegree r₁) (hr : 3 ≤ r₁) (hk : 2 ≤ k)
    (hre : AreRandicEquienergetic G₁ G₂) (hncos : ¬ G₁.AreCospectral G₂) :
    (G₁.iteratedLineGraph k).IsRegularOfDegree (SimpleGraph.iteratedLineDegree k r₁) ∧
      (G₂.iteratedLineGraph k).IsRegularOfDegree (SimpleGraph.iteratedLineDegree k r₁) ∧
      ¬ (G₁.iteratedLineGraph k).AreCospectral (G₂.iteratedLineGraph k) ∧
      ¬ AreRandicCospectral (G₁.iteratedLineGraph k) (G₂.iteratedLineGraph k) ∧
      AreRandicEquienergetic (G₁.iteratedLineGraph k) (G₂.iteratedLineGraph k) := by
  rw [areRandicEquienergetic_iff] at hre
  exact prop_4_3_iteratedLineGraph_randicEquienergetic hG₁ hG₂ hr hre.1 hncos hk

end Proposition43

/-! ### 5. Proposition 4.4: Direct (Tensor) Products with Connected Non-Bipartite Graphs -/

section Proposition44

private lemma nontrivial_of_not_isBipartite {V : Type*} {G : SimpleGraph V}
    (hnb : ¬ G.IsBipartite) : Nontrivial V := by
  by_contra hnot
  have hsub : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnot
  exact hnb ⟨SimpleGraph.Coloring.mk (fun _ ↦ 0) fun {u v} huv ↦
    absurd (Subsingleton.elim u v) huv.ne⟩

private lemma adjSpectralRadius_pos_of_connected_nontrivial {V : Type*} [Fintype V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    0 < G.adjSpectralRadius := by
  classical
  obtain ⟨u⟩ := hG.nonempty
  obtain ⟨v, hvu⟩ := exists_ne u
  have hedge : 0 < G.edgeFinset.card := by
    cases (hG.preconnected u v).some with
    | nil => exact False.elim (hvu rfl)
    | @cons _ w _ huw _ =>
      exact Finset.card_pos.mpr ⟨s(u, w), G.mem_edgeFinset.mpr huw⟩
  refine lt_of_le_of_ne G.adjSpectralRadius_nonneg ?_
  intro h0
  have hsq := G.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset
  have hzero : ∀ i : Fin (Fintype.card V), G.adjEigenvalues i ^ 2 = 0 := fun i ↦ by
    have habs := G.abs_adjEigenvalues_le_adjSpectralRadius i
    rw [← h0, abs_nonpos_iff] at habs
    simp [habs]
  simp only [hzero, Finset.sum_const_zero] at hsq
  have hedge_pos : (0 : ℝ) < 2 * (G.edgeFinset.card : ℝ) := by positivity
  linarith

/-- **Proposition 4.4 (tensor product Randić equienergetic family, sharp for connected
non-bipartite `H`)**: if `H` is connected and non-bipartite, and `G₁, G₂` are non-cospectral graphs
of equal order and equal Randić energy, then `H.tensorProd G₁` and `H.tensorProd G₂` are
non-cospectral and Randić equienergetic. -/
theorem prop_4_4_tensorProd_randicEquienergetic {V_H V₁ V₂ : Type*} [Fintype V_H] [DecidableEq V_H]
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] {H : SimpleGraph V_H}
    [DecidableRel H.Adj] (hH : H.Connected) (hHnb : ¬ H.IsBipartite) {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hcard : Fintype.card V₁ = Fintype.card V₂) (hre : randicEnergy G₁ = randicEnergy G₂)
    (hncos : ¬ G₁.AreCospectral G₂) :
    ¬ (H.tensorProd G₁).AreCospectral (H.tensorProd G₂) ∧
      AreRandicEquienergetic (H.tensorProd G₁) (H.tensorProd G₂) := by
  have : Nontrivial V_H := nontrivial_of_not_isBipartite hHnb
  have : Nonempty V_H := hH.nonempty
  have hμ_mem : H.adjSpectralRadius ∈ (H.adjMatrix ℝ).charpoly.roots := by
    rw [H.adjSpectralRadius_eq_adjEigenvalues_zero, H.roots_charpoly_adjMatrix_real]
    exact Multiset.mem_map.mpr
      ⟨⟨0, Fintype.card_pos⟩, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
  have hμ_pos : 0 < H.adjSpectralRadius := adjSpectralRadius_pos_of_connected_nontrivial hH
  have hμ_max : ∀ x ∈ (H.adjMatrix ℝ).charpoly.roots, |x| ≤ H.adjSpectralRadius := by
    intro x hx
    rw [H.roots_charpoly_adjMatrix_real, Multiset.mem_map] at hx
    obtain ⟨i, _, rfl⟩ := hx
    exact H.abs_adjEigenvalues_le_adjSpectralRadius i
  have hμ_neg : -H.adjSpectralRadius ∉ (H.adjMatrix ℝ).charpoly.roots := by
    intro hx
    rw [H.roots_charpoly_adjMatrix_real, Multiset.mem_map] at hx
    obtain ⟨i, _, hi⟩ := hx
    exact (hH.neg_adjSpectralRadius_lt_adjEigenvalues hHnb i).ne' hi
  have hncos_prod : ¬ (H.tensorProd G₁).AreCospectral (H.tensorProd G₂) := by
    intro hcos
    rw [SimpleGraph.areCospectral_def, adjMatrix_tensorProd, adjMatrix_tensorProd] at hcos
    exact hncos <| (SimpleGraph.areCospectral_def G₁ G₂).mpr <|
      H.isHermitian_adjMatrix_real.charpoly_eq_of_charpoly_kronecker_eq
        G₁.isHermitian_adjMatrix_real G₂.isHermitian_adjMatrix_real hcos
        hμ_mem hμ_pos hμ_max hμ_neg
  refine ⟨hncos_prod, ?_⟩
  rw [areRandicEquienergetic_iff]
  refine ⟨by simp [hcard], ⟨fun φ ↦ hncos_prod φ.areCospectral⟩, ?_⟩
  rw [randicEnergy_tensorProd, randicEnergy_tensorProd, hre]

/-- **Proposition 4.4 (Randić non-cospectrality under tensor product, sharp for connected
non-bipartite `H`)**: if `H` is connected and non-bipartite and `G₁, G₂` are Randić
non-cospectral, then `H.tensorProd G₁` and `H.tensorProd G₂` are Randić non-cospectral. -/
theorem prop_4_4_tensorProd_not_areRandicCospectral {V_H V₁ V₂ : Type*} [Fintype V_H]
    [DecidableEq V_H] [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {H : SimpleGraph V_H} [DecidableRel H.Adj] (hH : H.Connected) (hHnb : ¬ H.IsBipartite)
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hnrcos : ¬ AreRandicCospectral G₁ G₂) :
    ¬ AreRandicCospectral (H.tensorProd G₁) (H.tensorProd G₂) := by
  have : Nontrivial V_H := nontrivial_of_not_isBipartite hHnb
  have hμ_mem : (1 : ℝ) ∈ (randicMatrix H).charpoly.roots := by
    rw [← randicSpectrumMultiset_def]
    exact one_mem_randicSpectrumMultiset_of_connected hH
  have hμ_max : ∀ x ∈ (randicMatrix H).charpoly.roots, |x| ≤ 1 := fun x hx ↦ by
    rw [← randicSpectrumMultiset_def] at hx
    exact abs_le_one_of_mem_randicSpectrumMultiset H hx
  have hμ_neg : (-1 : ℝ) ∉ (randicMatrix H).charpoly.roots := by
    rw [← randicSpectrumMultiset_def]
    exact mt (neg_one_mem_randicSpectrumMultiset_iff_isBipartite hH).mp hHnb
  intro hrcos
  rw [areRandicCospectral_iff, randicMatrix_tensorProd, randicMatrix_tensorProd] at hrcos
  exact hnrcos <| (areRandicCospectral_iff G₁ G₂).mpr <|
    (isHermitian_randicMatrix H).charpoly_eq_of_charpoly_kronecker_eq
      (isHermitian_randicMatrix G₁) (isHermitian_randicMatrix G₂) hrcos
      hμ_mem one_pos hμ_max hμ_neg

/-- Corollary of `prop_4_4_tensorProd_randicEquienergetic` phrased directly in terms of
`AreRandicEquienergetic G₁ G₂`. -/
theorem prop_4_4_tensorProd_randicEquienergetic_of_areRandicEquienergetic {V_H V₁ V₂ : Type*}
    [Fintype V_H] [DecidableEq V_H] [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {H : SimpleGraph V_H} [DecidableRel H.Adj] (hH : H.Connected) (hHnb : ¬ H.IsBipartite)
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (hre : AreRandicEquienergetic G₁ G₂) (hncos : ¬ G₁.AreCospectral G₂) :
    ¬ (H.tensorProd G₁).AreCospectral (H.tensorProd G₂) ∧
      AreRandicEquienergetic (H.tensorProd G₁) (H.tensorProd G₂) := by
  rw [areRandicEquienergetic_iff] at hre
  exact prop_4_4_tensorProd_randicEquienergetic hH hHnb hre.1 hre.2.2 hncos

end Proposition44

/-! ### 6. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- For `m ∈ {2, 3}`, `F_1^m(G)` and `F_2^m(G)` are both adjacency cospectral and Randić
cospectral for every finite simple graph `G`, showing that `4 ≤ m` in Propositions 4.1 and 4.2
is sharp. -/
theorem areCospectral_shadowTwistOne_shadowTwistTwo_of_le_three {V : Type*} [Fintype V]
    [DecidableEq V] {m : ℕ} (hm : 2 ≤ m) (hm3 : m ≤ 3) (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (shadowTwistOne m G).AreCospectral (shadowTwistTwo m G) ∧
      AreRandicCospectral (shadowTwistOne m G) (shadowTwistTwo m G) := by
  have h0 : (m - 2) / 2 = 0 := by omega
  have h1 : (m - 1) / 2 = m - 2 := by omega
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.areCospectral_iff_spectrumMultiset_eq,
      spectrumMultiset_shadowTwistOne hm G, spectrumMultiset_shadowTwistTwo hm G,
      shadowTwistOneAlphaPos_eq_two, shadowTwistOneAlphaNeg_eq_two, h0, h1]
    simp
  · rw [areRandicCospectral_iff_randicSpectrumMultiset_eq,
      randicSpectrumMultiset_shadowTwistOne hm G, randicSpectrumMultiset_shadowTwistTwo hm G,
      h0, h1]
    have hneg_mul : (-(1 / ((m : ℝ) * ((m : ℝ) - 1)))) = (-1 / ((m : ℝ) * ((m : ℝ) - 1))) := by
      ring
    have hneg_m1 : (-(1 / ((m : ℝ) - 1))) = (-1 / ((m : ℝ) - 1)) := by ring
    rw [hneg_mul, hneg_m1]
    simp

private lemma not_isBipartite_completeGraph_fin_three :
    ¬ (SimpleGraph.completeGraph (Fin 3)).IsBipartite := by
  rintro ⟨c⟩
  have h01 : c 0 ≠ c 1 := c.valid (by decide)
  have h02 : c 0 ≠ c 2 := c.valid (by decide)
  have h12 : c 1 ≠ c 2 := c.valid (by decide)
  omega

/-- Concrete non-vacuity witness for Propositions 4.1, 4.2, and 4.4 on `K₃`: `F_1^4(K₃)` and
`F_2^4(K₃)` are equienergetic and Randić equienergetic (while adjacency and Randić
non-cospectral), and tensoring with `K₃` preserves all three properties. -/
theorem witness_completeGraph_fin_three_families :
    let G₁ := shadowTwistOne 4 (SimpleGraph.completeGraph (Fin 3))
    let G₂ := shadowTwistTwo 4 (SimpleGraph.completeGraph (Fin 3))
    let K₃ := SimpleGraph.completeGraph (Fin 3)
    AreEquienergetic G₁ G₂ ∧ AreRandicEquienergetic G₁ G₂ ∧
      ¬ (K₃.tensorProd G₁).AreCospectral (K₃.tensorProd G₂) ∧
      ¬ AreRandicCospectral (K₃.tensorProd G₁) (K₃.tensorProd G₂) ∧
      AreRandicEquienergetic (K₃.tensorProd G₁) (K₃.tensorProd G₂) := by
  have hconn : (SimpleGraph.completeGraph (Fin 3)).Connected := SimpleGraph.connected_top
  have hnb := not_isBipartite_completeGraph_fin_three
  have heq := prop_4_1_areEquienergetic (m := 4) le_rfl hconn hnb
  obtain ⟨hre, hncos, hnrcos⟩ := prop_4_2_areRandicEquienergetic (m := 4) le_rfl hconn hnb
  obtain ⟨hncos', hre'⟩ :=
    prop_4_4_tensorProd_randicEquienergetic_of_areRandicEquienergetic hconn hnb hre hncos
  have hnrcos' := prop_4_4_tensorProd_not_areRandicCospectral hconn hnb hnrcos
  exact ⟨heq, hre, hncos', hnrcos', hre'⟩

end Witnesses

end Papers.arxiv_2105_06819
