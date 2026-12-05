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

public import Papers.arxiv_2105_06819.Defs

/-!
# Shadow-Twist Operation `F_1^m(G)`, Spectra, Energies, and Nonsingularity

Formalizes Operation 4.1 (`shadowTwistOne`) and Theorems 4.1–4.2 of T K Jahfar and A V Chithra,
*"Construction of equienergetic and Randić equienergetic graphs"* (`arXiv:2105.06819v1`) for
all `2 ≤ m` (extending `m > 3`).

## Source correspondence
`subdivision_final.tex`, L1530–L1692: Op. 4.1 (``),
Thm. 4.1 (``), and Thm. 4.2 (``) → `shadowTwistOne`,
`card_verts_shadowTwistOne`, `degree_shadowTwistOne_lt`, `degree_shadowTwistOne_last`,
`card_edgeFinset_shadowTwistOne`, `Iso.shadowTwistOne`, `Connected.shadowTwistOne`,
`shadowTwistOneBaseMatrix`, `shadowTwistOneRandicFactor`, Kronecker decompositions, factor roots,
spectra, energies, and `isNonsingular_shadowTwistOne_iff`.

## Formalization Notes
None for theorem statements in L1530–L1692 (L1629/L1643 print `(tD)^{-1/2}` for `(mD)^{-1/2}`,
while `C` at L1648 and Theorem 4.2 are exact).
-/

public section

open scoped Matrix Polynomial Kronecker

namespace Papers.arxiv_2105_06819

/-! ### 1. Operation 4.1: The Shadow-Twist Graph `F_1^m(G)` (`shadowTwistOne`) -/

section Operation41

/-- **Operation 4.1**: the shadow-twist graph `F_1^m(G)` on `Fin m × V`. -/
def shadowTwistOne (m : ℕ) {V : Type*} (G : SimpleGraph V) : SimpleGraph (Fin m × V) where
  Adj x y := G.Adj x.2 y.2 ∧ ¬(x.1.val = 0 ∧ y.1.val = 0) ∧
    ¬(1 ≤ x.1.val ∧ x.1.val ≤ m - 2 ∧ x.1.val + y.1.val = m - 1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun h0 ↦ h.2.1 ⟨h0.2, h0.1⟩, fun h1 ↦ h.2.2 (by omega)⟩⟩
  loopless := ⟨fun x h ↦ G.loopless.irrefl x.2 h.1⟩

/-- Definitional expansion of `shadowTwistOne`. -/
theorem shadowTwistOne_def (m : ℕ) {V : Type*} (G : SimpleGraph V) : shadowTwistOne m G =
    { Adj := fun x y ↦ G.Adj x.2 y.2 ∧ ¬(x.1.val = 0 ∧ y.1.val = 0) ∧
        ¬(1 ≤ x.1.val ∧ x.1.val ≤ m - 2 ∧ x.1.val + y.1.val = m - 1)
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun h0 ↦ h.2.1 ⟨h0.2, h0.1⟩, fun h1 ↦ h.2.2 (by omega)⟩⟩
      loopless := ⟨fun x h ↦ G.loopless.irrefl x.2 h.1⟩ } := by rfl

/-- Adjacency characterization of `shadowTwistOne`. -/
@[simp, grind =] theorem shadowTwistOne_adj (m : ℕ) {V : Type*} (G : SimpleGraph V)
    (x y : Fin m × V) : (shadowTwistOne m G).Adj x y ↔ G.Adj x.2 y.2 ∧
      ¬(x.1.val = 0 ∧ y.1.val = 0) ∧
      ¬(1 ≤ x.1.val ∧ x.1.val ≤ m - 2 ∧ x.1.val + y.1.val = m - 1) := by rfl

/-- Decidable adjacency in `shadowTwistOne m G`. -/
instance instDecidableRelShadowTwistOneAdj (m : ℕ) {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel (shadowTwistOne m G).Adj :=
  fun x y ↦ decidable_of_iff _ (shadowTwistOne_adj m G x y).symm

/-- Vertex count of `shadowTwistOne m G`: `|Fin m × V| = m * |V|`. -/
theorem card_verts_shadowTwistOne (m : ℕ) (V : Type*) [Fintype V] :
    Fintype.card (Fin m × V) = m * Fintype.card V := by simp

/-- Every vertex `(i, u)` with `i.val < m - 1` has degree `(m - 1) * G.degree u`. -/
theorem degree_shadowTwistOne_lt {V : Type*} [Fintype V] {m : ℕ} (G : SimpleGraph V)
    [DecidableRel G.Adj] {i : Fin m} (hi : i.val < m - 1) (u : V) :
    (shadowTwistOne m G).degree (i, u) = (m - 1) * G.degree u := by
  classical
  let bad : Fin m := ⟨if i.val = 0 then 0 else m - 1 - i.val, by split_ifs <;> omega⟩
  have hnb : (shadowTwistOne m G).neighborFinset (i, u) =
      Finset.univ.erase bad ×ˢ G.neighborFinset u := by
    ext ⟨j, v⟩; simp only [SimpleGraph.mem_neighborFinset, shadowTwistOne_adj, Finset.mem_product,
      Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff, bad]
    split_ifs <;> exact ⟨fun h ↦ ⟨by omega, h.1⟩, fun ⟨_, huv⟩ ↦ ⟨huv, by omega, by omega⟩⟩
  rw [← G.card_neighborFinset_eq_degree,
    ← (shadowTwistOne m G).card_neighborFinset_eq_degree, hnb, Finset.card_product,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- For `2 ≤ m`, every vertex `(i, u)` with `i.val = m - 1` has degree `m * G.degree u`. -/
theorem degree_shadowTwistOne_last {V : Type*} [Fintype V] {m : ℕ} (hm : 2 ≤ m)
    (G : SimpleGraph V) [DecidableRel G.Adj] {i : Fin m} (hi : i.val = m - 1) (u : V) :
    (shadowTwistOne m G).degree (i, u) = m * G.degree u := by
  classical
  have hnb : (shadowTwistOne m G).neighborFinset (i, u) = Finset.univ ×ˢ G.neighborFinset u := by
    ext ⟨j, v⟩
    simp only [SimpleGraph.mem_neighborFinset, shadowTwistOne_adj, Finset.mem_product,
      Finset.mem_univ, true_and, hi]
    exact ⟨fun h ↦ h.1, fun huv ↦ ⟨huv, by omega, by omega⟩⟩
  rw [← G.card_neighborFinset_eq_degree,
    ← (shadowTwistOne m G).card_neighborFinset_eq_degree, hnb, Finset.card_product,
    Finset.card_univ, Fintype.card_fin]

/-- For `2 ≤ m`, the edge count of `shadowTwistOne m G` equals `(m ^ 2 - m + 1) * |E(G)|`. -/
@[simp, grind =] theorem card_edgeFinset_shadowTwistOne {V : Type*} [Fintype V]
    {m : ℕ} (hm : 2 ≤ m) (G : SimpleGraph V) [DecidableRel G.Adj] :
    (shadowTwistOne m G).edgeFinset.card = (m ^ 2 - m + 1) * G.edgeFinset.card := by
  classical
  have hsum := (shadowTwistOne m G).sum_degrees_eq_twice_card_edges
  have hG := G.sum_degrees_eq_twice_card_edges; let last : Fin m := ⟨m - 1, by omega⟩
  rw [Fintype.sum_prod_type, ← Finset.add_sum_erase _ _ (Finset.mem_univ last)] at hsum
  have hterm : ∀ i ∈ Finset.univ.erase last, ∑ u : V, (shadowTwistOne m G).degree (i, u) =
      (m - 1) * (2 * G.edgeFinset.card) := fun i hi ↦ by
    simp_rw [degree_shadowTwistOne_lt G (Nat.lt_of_le_of_ne (Nat.le_pred_of_lt i.isLt)
      fun h ↦ Finset.ne_of_mem_erase hi (Fin.ext h)), ← Finset.mul_sum, hG]
  simp_rw [degree_shadowTwistOne_last hm G (rfl : last.val = m - 1), ← Finset.mul_sum, hG] at hsum
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  have hpoly : m + (m - 1) * (m - 1) = m ^ 2 - m + 1 := by
    zify [show m ≤ m ^ 2 by nlinarith, show 1 ≤ m by omega]; ring
  nlinarith [hpoly, hsum]

/-- A graph isomorphism `G ≃g H` induces `shadowTwistOne m G ≃g shadowTwistOne m H`. -/
def Iso.shadowTwistOne {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (m : ℕ) : shadowTwistOne m G ≃g shadowTwistOne m H where
  toEquiv := Equiv.prodCongr (Equiv.refl (Fin m)) φ.toEquiv
  map_rel_iff' := by rintro ⟨i, u⟩ ⟨j, v⟩; simp [φ.map_rel_iff]

/-- For `2 ≤ m` and nontrivial `V`, `shadowTwistOne m G` preserves connectedness. -/
theorem Connected.shadowTwistOne {V : Type*} [Nontrivial V] {m : ℕ} (hm : 2 ≤ m)
    {G : SimpleGraph V} (hG : G.Connected) :
    (_root_.Papers.arxiv_2105_06819.shadowTwistOne m G).Connected where
  nonempty := ⟨(⟨0, by omega⟩, hG.nonempty.some)⟩
  preconnected := by
    let F := _root_.Papers.arxiv_2105_06819.shadowTwistOne m G
    let last : Fin m := ⟨m - 1, by omega⟩
    have hadj : ∀ {a b : V} (i : Fin m), G.Adj a b → F.Adj (i, a) (last, b) :=
      fun i h ↦ by simp [F, last, h]; omega
    have htolast (i : Fin m) (u : V) : F.Reachable (i, u) (last, u) := by
      obtain ⟨w, hwu⟩ := exists_ne u; cases (hG.preconnected u w).some with
      | nil => exact False.elim (hwu rfl)
      | @cons _ u' _ h _ => exact (hadj i h).reachable.trans (hadj last h.symm).reachable
    have hwalk {u v : V} (p : G.Walk u v) : F.Reachable (last, u) (last, v) := by
      induction p with | nil => exact .refl _ | cons h _ ih =>
        exact (hadj last h).reachable.trans ih
    exact fun ⟨i, u⟩ ⟨j, v⟩ ↦
      ((htolast i u).trans (hwalk (hG.preconnected u v).some)).trans (htolast j v).symm

end Operation41

/-! ### 2. Kronecker Block Decomposition of Adjacency and Randić Matrices -/

section KroneckerMatrices

/-- The `m × m` Kronecker base matrix `B₁` for `shadowTwistOne m G`. -/
def shadowTwistOneBaseMatrix (m : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦ if ¬(i.val = 0 ∧ j.val = 0) ∧
    ¬(1 ≤ i.val ∧ i.val ≤ m - 2 ∧ i.val + j.val = m - 1) then 1 else 0

/-- Definitional expansion of `shadowTwistOneBaseMatrix`. -/
theorem shadowTwistOneBaseMatrix_def (m : ℕ) (R : Type*) [Zero R] [One R] :
    shadowTwistOneBaseMatrix m R = Matrix.of fun i j ↦ if ¬(i.val = 0 ∧ j.val = 0) ∧
      ¬(1 ≤ i.val ∧ i.val ≤ m - 2 ∧ i.val + j.val = m - 1) then 1 else 0 := by rfl

/-- Entrywise evaluation of `shadowTwistOneBaseMatrix`. -/
@[simp, grind =] theorem shadowTwistOneBaseMatrix_apply (m : ℕ) (R : Type*) [Zero R] [One R]
    (i j : Fin m) : shadowTwistOneBaseMatrix m R i j = if ¬(i.val = 0 ∧ j.val = 0) ∧
      ¬(1 ≤ i.val ∧ i.val ≤ m - 2 ∧ i.val + j.val = m - 1) then 1 else 0 := by rfl

private lemma shadowTwistOneCond_symm {m : ℕ} (i j : Fin m) :
    (¬(j.val = 0 ∧ i.val = 0) ∧ ¬(1 ≤ j.val ∧ j.val ≤ m - 2 ∧ j.val + i.val = m - 1)) ↔
      (¬(i.val = 0 ∧ j.val = 0) ∧ ¬(1 ≤ i.val ∧ i.val ≤ m - 2 ∧ i.val + j.val = m - 1)) := by
  omega

/-- `shadowTwistOneBaseMatrix m R` is symmetric. -/
theorem isSymm_shadowTwistOneBaseMatrix (m : ℕ) (R : Type*) [Zero R] [One R] :
    (shadowTwistOneBaseMatrix m R).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, shadowTwistOneBaseMatrix_apply,
    shadowTwistOneCond_symm]

/-- `shadowTwistOneBaseMatrix m ℝ` is real Hermitian. -/
theorem isHermitian_shadowTwistOneBaseMatrix (m : ℕ) :
    (shadowTwistOneBaseMatrix m ℝ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_shadowTwistOneBaseMatrix m ℝ)

/-- Over any semiring `R`, `(shadowTwistOne m G).adjMatrix R = B₁ ⊗ₖ G.adjMatrix R`. -/
theorem adjMatrix_shadowTwistOne {V : Type*} (m : ℕ) (G : SimpleGraph V) (R : Type*) [Semiring R]
    [DecidableRel G.Adj] :
    (shadowTwistOne m G).adjMatrix R = shadowTwistOneBaseMatrix m R ⊗ₖ G.adjMatrix R := by
  ext ⟨i, u⟩ ⟨j, v⟩; by_cases huv : G.Adj u v <;> simp [SimpleGraph.adjMatrix_apply, huv]

/-- The `m × m` Kronecker Randić factor matrix `C` for `shadowTwistOne m G`. -/
noncomputable def shadowTwistOneRandicFactor (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    if ¬(i.val = 0 ∧ j.val = 0) ∧ ¬(1 ≤ i.val ∧ i.val ≤ m - 2 ∧ i.val + j.val = m - 1) then
      if i.val < m - 1 then
        if j.val < m - 1 then 1 / ((m : ℝ) - 1) else 1 / Real.sqrt ((m : ℝ) * ((m : ℝ) - 1))
      else if j.val < m - 1 then 1 / Real.sqrt ((m : ℝ) * ((m : ℝ) - 1)) else 1 / (m : ℝ)
    else 0

/-- Definitional expansion of `shadowTwistOneRandicFactor`. -/
theorem shadowTwistOneRandicFactor_def (m : ℕ) :
    shadowTwistOneRandicFactor m = Matrix.of fun i j ↦
    if ¬(i.val = 0 ∧ j.val = 0) ∧ ¬(1 ≤ i.val ∧ i.val ≤ m - 2 ∧ i.val + j.val = m - 1) then
      if i.val < m - 1 then
        if j.val < m - 1 then 1 / ((m : ℝ) - 1) else 1 / Real.sqrt ((m : ℝ) * ((m : ℝ) - 1))
      else if j.val < m - 1 then 1 / Real.sqrt ((m : ℝ) * ((m : ℝ) - 1)) else 1 / (m : ℝ)
    else 0 := by rfl

/-- Entrywise evaluation of `shadowTwistOneRandicFactor`. -/
@[simp, grind =] theorem shadowTwistOneRandicFactor_apply (m : ℕ) (i j : Fin m) :
    shadowTwistOneRandicFactor m i j =
      if ¬(i.val = 0 ∧ j.val = 0) ∧ ¬(1 ≤ i.val ∧ i.val ≤ m - 2 ∧ i.val + j.val = m - 1) then
        if i.val < m - 1 then
          if j.val < m - 1 then 1 / ((m : ℝ) - 1) else 1 / Real.sqrt ((m : ℝ) * ((m : ℝ) - 1))
        else if j.val < m - 1 then 1 / Real.sqrt ((m : ℝ) * ((m : ℝ) - 1)) else 1 / (m : ℝ)
      else 0 := by rfl

/-- `shadowTwistOneRandicFactor m` is symmetric. -/
theorem isSymm_shadowTwistOneRandicFactor (m : ℕ) : (shadowTwistOneRandicFactor m).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, shadowTwistOneRandicFactor_apply,
    shadowTwistOneCond_symm]; split_ifs <;> rfl

/-- `shadowTwistOneRandicFactor m` is real Hermitian. -/
theorem isHermitian_shadowTwistOneRandicFactor (m : ℕ) :
    (shadowTwistOneRandicFactor m).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_shadowTwistOneRandicFactor m)

private noncomputable def shadowTwistOneDegSqrt (m : ℕ) (i : Fin m) : ℝ :=
  if i.val < m - 1 then Real.sqrt ((m : ℝ) - 1) else Real.sqrt (m : ℝ)

private lemma shadowTwistOneDegSqrt_pos {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    0 < shadowTwistOneDegSqrt m i := by
  have : (2 : ℝ) ≤ m := by exact_mod_cast hm
  dsimp only [shadowTwistOneDegSqrt]; split_ifs <;> exact Real.sqrt_pos.mpr (by linarith)

private lemma shadowTwistOneRandicFactor_eq_div {m : ℕ} (hm : 2 ≤ m) (i j : Fin m) :
    shadowTwistOneRandicFactor m i j = shadowTwistOneBaseMatrix m ℝ i j /
      (shadowTwistOneDegSqrt m i * shadowTwistOneDegSqrt m j) := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  simp only [shadowTwistOneRandicFactor_apply, shadowTwistOneBaseMatrix_apply]
  split_ifs with hB hi hj hj' <;> dsimp only [shadowTwistOneDegSqrt]
  · simp only [hi, hj, ite_true]; rw [Real.mul_self_sqrt (by linarith)]
  · simp only [hi, hj, ite_true, ite_false]; rw [Real.sqrt_mul (by linarith), mul_comm]
  · simp only [hi, hj', ite_true, ite_false]; rw [Real.sqrt_mul (by linarith)]
  · simp only [hi, hj', ite_false]; rw [Real.mul_self_sqrt (by linarith)]
  · rw [zero_div]

private lemma sqrt_degree_shadowTwistOne {V : Type*} [Fintype V] {m : ℕ} (hm : 2 ≤ m)
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin m) (u : V) :
    Real.sqrt ((shadowTwistOne m G).degree (i, u) : ℝ) =
      shadowTwistOneDegSqrt m i * Real.sqrt (G.degree u : ℝ) := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  dsimp only [shadowTwistOneDegSqrt]; split_ifs with hi
  · rw [degree_shadowTwistOne_lt G hi, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    exact Real.sqrt_mul (by linarith) _
  · rw [degree_shadowTwistOne_last hm G (by have := i.isLt; omega), Nat.cast_mul]
    exact Real.sqrt_mul (by linarith) _

/-- For `2 ≤ m`, `randicMatrix (shadowTwistOne m G) = C ⊗ₖ randicMatrix G`. -/
theorem randicMatrix_shadowTwistOne {V : Type*} [Fintype V] {m : ℕ} (hm : 2 ≤ m)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    randicMatrix (shadowTwistOne m G) = shadowTwistOneRandicFactor m ⊗ₖ randicMatrix G := by
  ext ⟨i, u⟩ ⟨j, v⟩
  simp only [randicMatrix_apply, shadowTwistOne_adj, Matrix.kroneckerMap_apply,
    shadowTwistOneRandicFactor_eq_div hm, shadowTwistOneBaseMatrix_apply]
  split_ifs with hadj hB hG
  · simp only [Real.sqrt_mul (Nat.cast_nonneg _), sqrt_degree_shadowTwistOne hm]; ring
  all_goals first | (simp; done) | exact False.elim (by tauto)

end KroneckerMatrices

/-! ### 3. Hermitian Eigenspace Lower Bounds and Factor Root Multisets -/

section FactorSpectra

/-- For any real Hermitian matrix `A`, `finrank (ker (A.toLin' - θ • id)) ≤ count θ roots`. -/
theorem finrank_ker_toLin'_sub_smul_le_count_roots {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (θ : ℝ) :
    Module.finrank ℝ (LinearMap.ker (A.toLin' - θ • LinearMap.id)) ≤
      A.charpoly.roots.count θ := by
  let f : LinearMap.ker (A.toLin' - θ • LinearMap.id) →ₗ[ℝ]
      Module.End.eigenspace (Matrix.toEuclideanLin A) θ :=
    { toFun := fun u ↦ ⟨WithLp.toLp 2 u.1, Module.End.mem_eigenspace_iff.mpr <|
        WithLp.ofLp_injective 2 <| by
          simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using sub_eq_zero.mp u.2⟩
      map_add' := fun _ _ ↦ by ext; rfl, map_smul' := fun _ _ ↦ by ext; rfl }
  have hf : Function.Injective f := fun _ _ h ↦ Subtype.ext <| funext fun i ↦
    congrArg (fun z : Module.End.eigenspace (Matrix.toEuclideanLin A) θ ↦ z.1.ofLp i) h
  have hcard := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).card_filter_eigenvalues_eq
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := n)) θ
  rw [hA.roots_charpoly_eq_eigenvalues₀, Multiset.count_map]
  refine (f.finrank_le_finrank_of_injective hf).trans_eq ?_
  rw [← hcard, Finset.card_def, Finset.filter_val]; simp only [RCLike.ofReal_real_eq_id,
    Function.id_comp]; exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)

private lemma le_count_roots_of_basis {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {θ : ℝ} {k : ℕ} (b : Fin k → (n → ℝ))
    (hinj : ∀ w : Fin k → ℝ, (∑ t, w t • b t) = 0 → w = 0) (heig : ∀ t, A *ᵥ b t = θ • b t) :
    k ≤ A.charpoly.roots.count θ := by
  let φ : (Fin k → ℝ) →ₗ[ℝ] LinearMap.ker (A.toLin' - θ • LinearMap.id) :=
    { toFun := fun w ↦ ⟨∑ t, w t • b t, by simp [heig]⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ Subtype.ext <| by simp [Finset.smul_sum, smul_smul] }
  have hφ : Function.Injective φ := fun u v h ↦ funext fun t ↦ sub_eq_zero.mp <| congrFun
    (hinj (u - v) <| by
      simpa [φ, sub_smul, Finset.sum_sub_distrib, sub_eq_zero] using congrArg Subtype.val h) t
  exact (Module.finrank_fin_fun ℝ (n := k)).symm.trans_le <|
    (φ.finrank_le_finrank_of_injective hφ).trans (finrank_ker_toLin'_sub_smul_le_count_roots hA θ)

private lemma one_le_count_roots_of_eigenvector {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {θ : ℝ} {v : n → ℝ} (hv0 : v ≠ 0)
    (heig : A *ᵥ v = θ • v) : 1 ≤ A.charpoly.roots.count θ :=
  le_count_roots_of_basis hA (fun _ : Fin 1 ↦ v) (fun _ hw ↦ funext fun i ↦ by
    rw [Fin.sum_univ_one] at hw; rw [Fin.eq_zero i]
    exact (smul_eq_zero.mp hw).resolve_right hv0) fun _ ↦ heig

/-- Larger quadratic eigenvalue `((m - 1) + √(m^2 - 2m + 5)) / 2` of `B₁`. -/
noncomputable def shadowTwistOneAlphaPos (m : ℕ) : ℝ :=
  ((m : ℝ) - 1 + Real.sqrt ((m : ℝ) ^ 2 - 2 * m + 5)) / 2

/-- Definitional expansion of `shadowTwistOneAlphaPos`. -/
theorem shadowTwistOneAlphaPos_def : shadowTwistOneAlphaPos =
    fun m : ℕ ↦ ((m : ℝ) - 1 + Real.sqrt ((m : ℝ) ^ 2 - 2 * m + 5)) / 2 := by rfl

/-- Application lemma for `shadowTwistOneAlphaPos`. -/
@[simp, grind =] theorem shadowTwistOneAlphaPos_apply (m : ℕ) : shadowTwistOneAlphaPos m =
    ((m : ℝ) - 1 + Real.sqrt ((m : ℝ) ^ 2 - 2 * m + 5)) / 2 := by rfl

/-- Smaller quadratic eigenvalue `((m - 1) - √(m^2 - 2m + 5)) / 2` of `B₁`. -/
noncomputable def shadowTwistOneAlphaNeg (m : ℕ) : ℝ :=
  ((m : ℝ) - 1 - Real.sqrt ((m : ℝ) ^ 2 - 2 * m + 5)) / 2

/-- Definitional expansion of `shadowTwistOneAlphaNeg`. -/
theorem shadowTwistOneAlphaNeg_def : shadowTwistOneAlphaNeg =
    fun m : ℕ ↦ ((m : ℝ) - 1 - Real.sqrt ((m : ℝ) ^ 2 - 2 * m + 5)) / 2 := by rfl

/-- Application lemma for `shadowTwistOneAlphaNeg`. -/
@[simp, grind =] theorem shadowTwistOneAlphaNeg_apply (m : ℕ) : shadowTwistOneAlphaNeg m =
    ((m : ℝ) - 1 - Real.sqrt ((m : ℝ) ^ 2 - 2 * m + 5)) / 2 := by rfl

/-- The quadratic eigenvalues satisfy `α₊ + α₋ = m - 1`. -/
theorem shadowTwistOneAlphaPos_add_shadowTwistOneAlphaNeg (m : ℕ) :
    shadowTwistOneAlphaPos m + shadowTwistOneAlphaNeg m = (m : ℝ) - 1 := by
  simp only [shadowTwistOneAlphaPos_apply, shadowTwistOneAlphaNeg_apply]; ring

/-- The quadratic eigenvalues satisfy `α₊ * α₋ = -1`. -/
theorem shadowTwistOneAlphaPos_mul_shadowTwistOneAlphaNeg (m : ℕ) :
    shadowTwistOneAlphaPos m * shadowTwistOneAlphaNeg m = -1 := by
  simp only [shadowTwistOneAlphaPos_apply, shadowTwistOneAlphaNeg_apply]
  nlinarith [Real.sq_sqrt (by nlinarith : 0 ≤ (m : ℝ) ^ 2 - 2 * m + 5)]

/-- For `2 ≤ m`, `1 < shadowTwistOneAlphaPos m`. -/
theorem one_lt_shadowTwistOneAlphaPos {m : ℕ} (hm : 2 ≤ m) : 1 < shadowTwistOneAlphaPos m := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have := Real.sqrt_lt_sqrt (by norm_num) (by nlinarith : (2 : ℝ) ^ 2 < (m : ℝ) ^ 2 - 2 * m + 5)
  rw [Real.sqrt_sq (by norm_num)] at this; rw [shadowTwistOneAlphaPos_apply]; linarith

/-- For `2 ≤ m`, `-1 < shadowTwistOneAlphaNeg m`. -/
theorem neg_one_lt_shadowTwistOneAlphaNeg {m : ℕ} (hm : 2 ≤ m) :
    -1 < shadowTwistOneAlphaNeg m := by
  nlinarith [one_lt_shadowTwistOneAlphaPos hm,
    shadowTwistOneAlphaPos_mul_shadowTwistOneAlphaNeg m]

/-- For all `m : ℕ`, `shadowTwistOneAlphaNeg m < 0`. -/
theorem shadowTwistOneAlphaNeg_neg (m : ℕ) : shadowTwistOneAlphaNeg m < 0 := by
  have hlt : |(m : ℝ) - 1| < Real.sqrt ((m : ℝ) ^ 2 - 2 * m + 5) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  rw [shadowTwistOneAlphaNeg_apply]; linarith [le_abs_self ((m : ℝ) - 1)]

/-- Reciprocal relation `- (α₊)⁻¹ = α₋`. -/
theorem neg_inv_shadowTwistOneAlphaPos (m : ℕ) :
    -(shadowTwistOneAlphaPos m)⁻¹ = shadowTwistOneAlphaNeg m := by
  rw [eq_comm, ← neg_eq_iff_eq_neg]
  exact eq_inv_of_mul_eq_one_right
    (by linarith [shadowTwistOneAlphaPos_mul_shadowTwistOneAlphaNeg m])

/-- Reciprocal relation `- (α₋)⁻¹ = α₊`. -/
theorem neg_inv_shadowTwistOneAlphaNeg (m : ℕ) :
    -(shadowTwistOneAlphaNeg m)⁻¹ = shadowTwistOneAlphaPos m := by
  rw [← neg_inv_shadowTwistOneAlphaPos m, inv_neg, neg_neg, inv_inv]

private lemma sum_fin_const_init {m : ℕ} (hm : 2 ≤ m) (v : Fin m → ℝ) (c : ℝ)
    (hc : ∀ j : Fin m, j.val < m - 1 → v j = c) :
    ∑ j : Fin m, v j = ((m : ℝ) - 1) * c + v ⟨m - 1, by omega⟩ := by
  rw [← Finset.add_sum_erase Finset.univ v (Finset.mem_univ ⟨m - 1, by omega⟩), add_comm,
    Finset.sum_congr rfl fun j hj ↦ hc j (Nat.lt_of_le_of_ne (Nat.le_pred_of_lt j.isLt)
      fun h ↦ Finset.ne_of_mem_erase hj (Fin.ext h))]
  simp [Finset.card_erase_of_mem, Nat.cast_sub (by omega : 1 ≤ m)]

private lemma shadowTwistOneBaseMatrix_mulVec_apply {m : ℕ} (hm : 2 ≤ m) (v : Fin m → ℝ)
    (i : Fin m) : (shadowTwistOneBaseMatrix m ℝ *ᵥ v) i =
      if i.val = 0 then (∑ j : Fin m, v j) - v ⟨0, by omega⟩
      else if i.val < m - 1 then (∑ j : Fin m, v j) - v ⟨m - 1 - i.val, by omega⟩
      else ∑ j : Fin m, v j := by
  have := i.isLt; rw [Matrix.mulVec, dotProduct]
  have hsub (bad : Fin m) (hb : ∀ j : Fin m, shadowTwistOneBaseMatrix m ℝ i j =
      if j = bad then 0 else 1) :
      ∑ j : Fin m, shadowTwistOneBaseMatrix m ℝ i j * v j = (∑ j : Fin m, v j) - v bad := by
    simp_rw [hb, ite_mul, zero_mul, one_mul, show ∀ j : Fin m, (if j = bad then (0 : ℝ) else
      v j) = v j - if j = bad then v j else 0 from fun j ↦ by split_ifs <;> ring,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  split_ifs with h0 hi
  · exact hsub ⟨0, by omega⟩ fun j ↦ by
      simp only [shadowTwistOneBaseMatrix_apply]; split_ifs <;> simp_all [Fin.ext_iff]
  · exact hsub ⟨m - 1 - i.val, by omega⟩ fun j ↦ by
      simp only [shadowTwistOneBaseMatrix_apply]; split_ifs <;> simp_all [Fin.ext_iff] <;> omega
  · exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [shadowTwistOneBaseMatrix_apply]; split_ifs
      · simp
      · exfalso; omega

private lemma shadowTwistOne_quad_eigenvector {m : ℕ} (hm : 2 ≤ m) (α : ℝ)
    (hα : α ^ 2 = ((m : ℝ) - 1) * α + 1) :
    let v : Fin m → ℝ := fun i ↦ if i.val < m - 1 then α - 1 else (m : ℝ) - 1
    v ≠ 0 ∧ shadowTwistOneBaseMatrix m ℝ *ᵥ v = α • v := by
  intro v; have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨fun h0 ↦ by have h := congrFun h0 ⟨m - 1, by omega⟩; simp [v] at h; linarith,
    funext fun i ↦ ?_⟩
  have hsum : ∑ j : Fin m, v j = ((m : ℝ) - 1) * α := by
    rw [sum_fin_const_init hm v (α - 1) fun j hj ↦ by simp [v, hj]]; simp [v]; ring
  rw [shadowTwistOneBaseMatrix_mulVec_apply hm v i, hsum, Pi.smul_apply, smul_eq_mul]
  split_ifs with h0 hi <;> [simp only [v, (by omega : 0 < m - 1), h0, ite_true];
    simp only [v, hi, (by omega : m - 1 - i.val < m - 1), ite_true];
    simp only [v, hi, ite_false]] <;> nlinarith

private def shadowTwistOneSymmVec (m : ℕ) (s : ℝ) {k : ℕ} (t : Fin k) (i : Fin m) : ℝ :=
  (if i.val = t.val + 1 then 1 else 0) + s * (if i.val = m - 2 - t.val then 1 else 0) -
    (if i.val = 0 then 1 + s else 0)

private lemma shadowTwistOneSymmVec_last {m k : ℕ} (hm : 2 ≤ m) (hk : k ≤ (m - 1) / 2) (s : ℝ)
    (t : Fin k) : shadowTwistOneSymmVec m s t ⟨m - 1, by omega⟩ = 0 := by
  have := t.isLt; simp [shadowTwistOneSymmVec, show m - 1 ≠ t.val + 1 by omega,
    show m - 1 ≠ m - 2 - t.val by omega, show m - 1 ≠ 0 by omega]

private lemma shadowTwistOneSymmVec_indep {m k : ℕ} (hm : 2 ≤ m) (hk : k ≤ (m - 1) / 2)
    {s : ℝ} (hs : s = 1 ∨ k ≤ (m - 2) / 2) (w : Fin k → ℝ)
    (hw : ∑ t, w t • shadowTwistOneSymmVec m s t = 0) : w = 0 := by
  ext r; have := r.isLt; have hr := congrFun hw ⟨r.val + 1, by omega⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    shadowTwistOneSymmVec] at hr
  rw [Finset.sum_eq_single r (fun t _ htr ↦ by
    have := t.isLt
    simp [(Fin.val_ne_of_ne htr).symm, show r.val + 1 ≠ m - 2 - t.val by omega]) (by simp)] at hr
  simp only [ite_true, show r.val + 1 ≠ 0 by omega, ite_false, sub_zero] at hr
  rcases mul_eq_zero.mp hr with h | h
  · exact h
  · exfalso; split_ifs at h <;>
      [rcases hs with rfl | _; skip] <;> first | (norm_num at h; done) | omega

private lemma shadowTwistOneSymmVec_mulVec {m k : ℕ} (hm : 2 ≤ m) (hk : k ≤ (m - 1) / 2)
    {s : ℝ} (hs2 : s ^ 2 = 1) (t : Fin k) : shadowTwistOneBaseMatrix m ℝ *ᵥ
      shadowTwistOneSymmVec m s t = (-s) • shadowTwistOneSymmVec m s t := by
  have := t.isLt
  have hval (a : ℕ) (ha : a < m) (c : ℝ) : (∑ j : Fin m, if j.val = a then c else 0) = c := by
    simpa [Fin.ext_iff, eq_comm] using Finset.sum_ite_eq' Finset.univ (⟨a, ha⟩ : Fin m) fun _ ↦ c
  have hsum : ∑ j : Fin m, shadowTwistOneSymmVec m s t j = 0 := by
    simp only [shadowTwistOneSymmVec, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hval _ (by omega : t.val + 1 < m) 1,
      hval _ (by omega : m - 2 - t.val < m) 1, hval 0 (by omega) (1 + s)]; ring
  ext i; have := i.isLt
  rw [shadowTwistOneBaseMatrix_mulVec_apply hm _ i, hsum, Pi.smul_apply, smul_eq_mul]
  dsimp only [shadowTwistOneSymmVec]; by_cases h0 : i.val = 0
  · simp only [h0, ite_true, zero_sub, show (0 : ℕ) ≠ t.val + 1 by omega,
      show (0 : ℕ) ≠ m - 2 - t.val by omega, ite_false]; nlinarith [hs2]
  · by_cases hi : i.val < m - 1
    · simp only [h0, hi, ite_false, ite_true, zero_sub, show m - 1 - i.val ≠ 0 by omega,
        show (m - 1 - i.val = t.val + 1) = (i.val = m - 2 - t.val) from propext (by omega),
        show (m - 1 - i.val = m - 2 - t.val) = (i.val = t.val + 1) from propext (by omega)]
      split_ifs <;> nlinarith [hs2]
    · simp only [h0, hi, ite_false, show i.val ≠ t.val + 1 by omega,
        show i.val ≠ m - 2 - t.val by omega]; ring

private lemma shadowTwistOneRandicFactor_mulVec_apply {m : ℕ} (hm : 2 ≤ m) (v : Fin m → ℝ)
    (i : Fin m) : (shadowTwistOneRandicFactor m *ᵥ v) i = (1 / shadowTwistOneDegSqrt m i) *
      (shadowTwistOneBaseMatrix m ℝ *ᵥ fun j ↦ v j / shadowTwistOneDegSqrt m j) i := by
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [shadowTwistOneRandicFactor_eq_div hm i j]; ring

private lemma shadowTwistOneRandicFactor_mulVec_of_last_zero {m : ℕ} (hm : 2 ≤ m) {v : Fin m → ℝ}
    (hvlast : v ⟨m - 1, by omega⟩ = 0) (μ : ℝ)
    (hBv : shadowTwistOneBaseMatrix m ℝ *ᵥ v = μ • v) :
    shadowTwistOneRandicFactor m *ᵥ v = (μ / ((m : ℝ) - 1)) • v := by
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ m from by exact_mod_cast hm]
  have hv0 : ∀ j : Fin m, ¬ j.val < m - 1 → v j = 0 := fun j hj ↦ by
    have := j.isLt; rwa [show j = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
  have hfn : (fun j : Fin m ↦ v j / shadowTwistOneDegSqrt m j) =
      (1 / Real.sqrt ((m : ℝ) - 1)) • v := by
    ext j; simp only [shadowTwistOneDegSqrt, Pi.smul_apply, smul_eq_mul]
    split_ifs with h <;> [ring; simp [hv0 j h]]
  ext i; rw [shadowTwistOneRandicFactor_mulVec_apply hm v i, hfn, Matrix.mulVec_smul, hBv]
  simp only [Pi.smul_apply, smul_eq_mul, shadowTwistOneDegSqrt]; split_ifs with h
  · field_simp [(Real.sqrt_pos.mpr hm1).ne']; rw [Real.sq_sqrt hm1.le]
  · simp [hv0 i h]

private lemma shadowTwistOneRandicFactor_eigenvector_one {m : ℕ} (hm : 2 ≤ m) :
    shadowTwistOneDegSqrt m ≠ 0 ∧ shadowTwistOneRandicFactor m *ᵥ shadowTwistOneDegSqrt m =
      (1 : ℝ) • shadowTwistOneDegSqrt m := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have ⟨hm1, hm0⟩ : (0 : ℝ) < m - 1 ∧ (0 : ℝ) < m := ⟨by linarith, by linarith⟩
  refine ⟨fun h0 ↦ (shadowTwistOneDegSqrt_pos hm ⟨0, by omega⟩).ne' (congrFun h0 _),
    funext fun i ↦ ?_⟩
  have hB1 : (shadowTwistOneBaseMatrix m ℝ *ᵥ fun _ ↦ (1 : ℝ)) i =
      if i.val < m - 1 then (m : ℝ) - 1 else (m : ℝ) := by
    rw [shadowTwistOneBaseMatrix_mulVec_apply hm _ i]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    split_ifs <;> first | rfl | omega
  rw [shadowTwistOneRandicFactor_mulVec_apply hm _ i,
    show (fun j : Fin m ↦ shadowTwistOneDegSqrt m j / shadowTwistOneDegSqrt m j) = fun _ ↦ 1 from
      funext fun j ↦ div_self (shadowTwistOneDegSqrt_pos hm j).ne', hB1, Pi.smul_apply, one_smul]
  dsimp only [shadowTwistOneDegSqrt]; split_ifs <;>
    [field_simp [(Real.sqrt_pos.mpr hm1).ne']; field_simp [(Real.sqrt_pos.mpr hm0).ne']] <;>
    exact (Real.sq_sqrt (by linarith)).symm

private lemma shadowTwistOneRandicFactor_eigenvector_neg {m : ℕ} (hm : 2 ≤ m) :
    let y : Fin m → ℝ := fun i ↦
      if i.val < m - 1 then Real.sqrt m else -((m : ℝ) - 1) * Real.sqrt ((m : ℝ) - 1)
    y ≠ 0 ∧ shadowTwistOneRandicFactor m *ᵥ y = (-1 / ((m : ℝ) * ((m : ℝ) - 1))) • y := by
  intro y; have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have ⟨hm1, hm0⟩ : (0 : ℝ) < m - 1 ∧ (0 : ℝ) < m := ⟨by linarith, by linarith⟩
  have hsq1 := Real.sq_sqrt hm1.le; have hsq0 := Real.sq_sqrt hm0.le
  refine ⟨fun h0 ↦ by have hz := congrFun h0 ⟨0, by omega⟩; simp [y, (by omega : 0 < m - 1),
    (Real.sqrt_pos.mpr hm0).ne'] at hz, funext fun i ↦ ?_⟩
  let w : Fin m → ℝ := fun j ↦ y j / shadowTwistOneDegSqrt m j
  have hw_lt : ∀ {j : Fin m}, j.val < m - 1 → w j = Real.sqrt m / Real.sqrt ((m : ℝ) - 1) :=
    fun hj ↦ by simp [w, y, shadowTwistOneDegSqrt, hj]
  have hsum : ∑ j : Fin m, w j = Real.sqrt ((m : ℝ) - 1) / Real.sqrt m := by
    rw [sum_fin_const_init hm w _ fun _ ↦ hw_lt]; simp [w, y, shadowTwistOneDegSqrt]
    field_simp [hm0.ne', hm1.ne']; nlinarith [hsq1, hsq0]
  rw [shadowTwistOneRandicFactor_mulVec_apply hm y i,
    shadowTwistOneBaseMatrix_mulVec_apply hm w i, hsum, Pi.smul_apply, smul_eq_mul]
  by_cases hi : i.val < m - 1
  · by_cases h0 : i.val = 0 <;> simp only [h0, hi, (by omega : 0 < m - 1), ite_true, ite_false,
      y, shadowTwistOneDegSqrt] <;> rw [hw_lt (by dsimp; omega)] <;>
      field_simp [hm0.ne', hm1.ne'] <;> rw [hsq1, hsq0] <;> ring
  · simp only [show i.val ≠ 0 by omega, hi, ite_false, y, shadowTwistOneDegSqrt]
    field_simp [hm0.ne', hm1.ne']; rw [hsq0]

private lemma eq_multiset_four_of_hermitian {m : ℕ} (hm : 2 ≤ m) {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) {a b c d : ℝ}
    (ha : 1 ≤ A.charpoly.roots.count a) (hb : 1 ≤ A.charpoly.roots.count b)
    (hc : (m - 2) / 2 ≤ A.charpoly.roots.count c) (hd : (m - 1) / 2 ≤ A.charpoly.roots.count d)
    (hab : a ≠ b) (hac : (m - 2) / 2 = 0 ∨ a ≠ c) (had : (m - 1) / 2 = 0 ∨ a ≠ d)
    (hbc : (m - 2) / 2 = 0 ∨ b ≠ c) (hbd : (m - 1) / 2 = 0 ∨ b ≠ d)
    (hcd : (m - 2) / 2 = 0 ∨ (m - 1) / 2 = 0 ∨ c ≠ d) :
    A.charpoly.roots = ({a, b} : Multiset ℝ) + Multiset.replicate ((m - 2) / 2) c +
      Multiset.replicate ((m - 1) / 2) d := by
  refine (Multiset.eq_of_le_of_card_le ?_ ?_).symm
  · rw [Multiset.le_iff_count]; intro r; simp only [Multiset.count_add, Multiset.insert_eq_cons,
      Multiset.count_cons, Multiset.count_singleton, Multiset.count_replicate]
    by_cases h1 : (m - 2) / 2 = 0 <;> by_cases h2 : (m - 1) / 2 = 0 <;>
      split_ifs <;> subst_vars <;> simp_all <;> omega
  · have hroots : A.charpoly.roots.card = m := by
      simpa [RCLike.ofReal_real_eq_id] using
        congrArg Multiset.card hA.roots_charpoly_eq_eigenvalues
    simp only [Multiset.card_add, Multiset.insert_eq_cons, Multiset.card_cons,
      Multiset.card_singleton, Multiset.card_replicate] at hroots ⊢; omega

/-- Exact characteristic root multiset of `shadowTwistOneBaseMatrix m ℝ` for all `2 ≤ m`. -/
theorem roots_charpoly_shadowTwistOneBaseMatrix {m : ℕ} (hm : 2 ≤ m) :
    (shadowTwistOneBaseMatrix m ℝ).charpoly.roots =
      ({shadowTwistOneAlphaPos m, shadowTwistOneAlphaNeg m} : Multiset ℝ) +
        Multiset.replicate ((m - 2) / 2) 1 + Multiset.replicate ((m - 1) / 2) (-1) := by
  have hHerm := isHermitian_shadowTwistOneBaseMatrix m
  have hsq := Real.sq_sqrt (by nlinarith : 0 ≤ (m : ℝ) ^ 2 - 2 * m + 5)
  obtain ⟨vp0, hvp⟩ := shadowTwistOne_quad_eigenvector hm (shadowTwistOneAlphaPos m)
    (by simp only [shadowTwistOneAlphaPos_apply]; nlinarith)
  obtain ⟨vn0, hvn⟩ := shadowTwistOne_quad_eigenvector hm (shadowTwistOneAlphaNeg m)
    (by simp only [shadowTwistOneAlphaNeg_apply]; nlinarith)
  have hc1 := le_count_roots_of_basis hHerm (shadowTwistOneSymmVec m (-1))
    (shadowTwistOneSymmVec_indep hm (by omega) (.inr le_rfl)) fun t ↦ by
      simpa only [neg_neg] using
        shadowTwistOneSymmVec_mulVec hm (by omega) (s := -1) (by norm_num) t
  have hcneg1 := le_count_roots_of_basis hHerm (shadowTwistOneSymmVec m 1)
    (shadowTwistOneSymmVec_indep hm le_rfl (.inl rfl)) fun t ↦
      shadowTwistOneSymmVec_mulVec hm le_rfl (s := 1) (by norm_num) t
  have h1 := one_lt_shadowTwistOneAlphaPos hm; have h2 := neg_one_lt_shadowTwistOneAlphaNeg hm
  have h3 := shadowTwistOneAlphaNeg_neg m
  exact eq_multiset_four_of_hermitian hm hHerm (one_le_count_roots_of_eigenvector hHerm vp0 hvp)
    (one_le_count_roots_of_eigenvector hHerm vn0 hvn) hc1 hcneg1 (by linarith)
    (.inr (by linarith)) (.inr (by linarith)) (.inr (by linarith))
    (.inr (by linarith)) (.inr (.inr (by norm_num)))

private lemma count_symmVec_randicFactor {m k : ℕ} (hm : 2 ≤ m) (hk : k ≤ (m - 1) / 2)
    {s : ℝ} (hs : s = 1 ∨ k ≤ (m - 2) / 2) (hs2 : s ^ 2 = 1) :
    k ≤ (shadowTwistOneRandicFactor m).charpoly.roots.count (-s / ((m : ℝ) - 1)) :=
  le_count_roots_of_basis (isHermitian_shadowTwistOneRandicFactor m)
    (shadowTwistOneSymmVec m s) (shadowTwistOneSymmVec_indep hm hk hs) fun t ↦
      shadowTwistOneRandicFactor_mulVec_of_last_zero hm (shadowTwistOneSymmVec_last hm hk s t)
        (-s) (shadowTwistOneSymmVec_mulVec hm hk hs2 t)

/-- Exact characteristic root multiset of `shadowTwistOneRandicFactor m` for all `2 ≤ m`. -/
theorem roots_charpoly_shadowTwistOneRandicFactor {m : ℕ} (hm : 2 ≤ m) :
    (shadowTwistOneRandicFactor m).charpoly.roots =
      ({(1 : ℝ), -1 / ((m : ℝ) * ((m : ℝ) - 1))} : Multiset ℝ) +
        Multiset.replicate ((m - 2) / 2) (1 / ((m : ℝ) - 1)) +
        Multiset.replicate ((m - 1) / 2) (-1 / ((m : ℝ) - 1)) := by
  have hHerm := isHermitian_shadowTwistOneRandicFactor m
  obtain ⟨hx0, hx⟩ := shadowTwistOneRandicFactor_eigenvector_one hm
  obtain ⟨hy0, hy⟩ := shadowTwistOneRandicFactor_eigenvector_neg hm
  have hcp : (m - 2) / 2 ≤
      (shadowTwistOneRandicFactor m).charpoly.roots.count (1 / ((m : ℝ) - 1)) := by
    simpa using count_symmVec_randicFactor hm (by omega) (s := -1) (.inr le_rfl) (by norm_num)
  have hcn := count_symmVec_randicFactor hm le_rfl (s := 1) (.inl rfl) (by norm_num)
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have ⟨hm0, hm1⟩ : (0 : ℝ) < m ∧ (0 : ℝ) < m - 1 := ⟨by linarith, by linarith⟩
  have hneg := div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) (mul_pos hm0 hm1)
  have hposm := div_pos one_pos hm1
  have hnegm := div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) hm1
  have hac : (m - 2) / 2 = 0 ∨ (1 : ℝ) ≠ 1 / ((m : ℝ) - 1) :=
    if hm2' : m = 2 then .inl (by subst hm2'; rfl) else .inr fun h ↦ by
      have : (2 : ℝ) < m := by exact_mod_cast (by omega : 2 < m)
      field_simp [hm1.ne'] at h; linarith
  have hbd : -1 / ((m : ℝ) * ((m : ℝ) - 1)) ≠ -1 / ((m : ℝ) - 1) := fun h ↦ by
    field_simp [hm0.ne', hm1.ne'] at h; linarith
  exact eq_multiset_four_of_hermitian hm hHerm (one_le_count_roots_of_eigenvector hHerm hx0 hx)
    (one_le_count_roots_of_eigenvector hHerm hy0 hy) hcp hcn (by linarith) hac
    (.inr (by linarith)) (.inr (by linarith)) (.inr hbd) (.inr (.inr (by linarith)))

end FactorSpectra

/-! ### 4. Spectra, Energies, and Nonsingularity of `F_1^m(G)` (Theorems 4.1 & 4.2) -/

section SpectraAndEnergies

private lemma multiset_map_product_mul_four (a b c d : ℝ) (k₁ k₂ : ℕ) (S : Multiset ℝ) :
    ((({a, b} + Multiset.replicate k₁ c + Multiset.replicate k₂ d) ×ˢ S).map
        fun p : ℝ × ℝ ↦ p.1 * p.2) =
      S.map (a * ·) + S.map (b * ·) + k₁ • S.map (c * ·) + k₂ • S.map (d * ·) := by
  have hr (k : ℕ) (x : ℝ) : ((Multiset.replicate k x ×ˢ S).map fun p : ℝ × ℝ ↦ p.1 * p.2) =
      k • S.map (x * ·) := by induction k with | zero => simp | succ k ih =>
    rw [Multiset.replicate_succ, Multiset.cons_product, Multiset.map_add, Multiset.map_map,
      ih, succ_nsmul']; rfl
  rw [Multiset.add_product, Multiset.add_product, Multiset.map_add, Multiset.map_add,
    Multiset.insert_eq_cons, Multiset.cons_product, Multiset.map_add, Multiset.map_map,
    show ({b} : Multiset ℝ) = b ::ₘ 0 from rfl, Multiset.cons_product, Multiset.zero_product,
    add_zero, Multiset.map_map, hr, hr]; rfl

private lemma charpolyEnergy_four {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
    {a b c d : ℝ} {k₁ k₂ : ℕ} (hr : M.charpoly.roots = ({a, b} : Multiset ℝ) +
      Multiset.replicate k₁ c + Multiset.replicate k₂ d) :
    M.charpolyEnergy = |a| + |b| + (k₁ : ℝ) * |c| + (k₂ : ℝ) * |d| := by
  rw [Matrix.charpolyEnergy_def, hr]; simp [Multiset.insert_eq_cons, add_assoc]

private lemma multiset_count_map_mul_left (S : Multiset ℝ) {c : ℝ} (hc : c ≠ 0) (μ : ℝ) :
    (S.map (c * ·)).count μ = S.count (μ / c) := by
  induction S using Multiset.induction_on with | empty => simp | cons a S ih =>
    simp [Multiset.map_cons, Multiset.count_cons, ih, mul_comm c a, eq_div_iff hc, eq_comm]

private lemma cast_div_two_add {m : ℕ} (hm : 2 ≤ m) :
    (((m - 2) / 2 : ℕ) : ℝ) + (((m - 1) / 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
  rw [← Nat.cast_add, show (m - 2) / 2 + (m - 1) / 2 = m - 2 by omega, Nat.cast_sub hm]; norm_num

/-- Kronecker-product formula for `(shadowTwistOne m G).spectrumMultiset`. -/
theorem spectrumMultiset_shadowTwistOne_eq_product {V : Type*} [Fintype V] [DecidableEq V]
    (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] : (shadowTwistOne m G).spectrumMultiset =
      ((shadowTwistOneBaseMatrix m ℝ).charpoly.roots ×ˢ G.spectrumMultiset).map
        (fun p : ℝ × ℝ ↦ p.1 * p.2) := by
  rw [SimpleGraph.spectrumMultiset_def, adjMatrix_shadowTwistOne,
    (isHermitian_shadowTwistOneBaseMatrix m).roots_charpoly_kronecker
      G.isHermitian_adjMatrix_real, SimpleGraph.spectrumMultiset_def]

/-- Explicit decomposition of `(shadowTwistOne m G).spectrumMultiset` for `2 ≤ m`. -/
theorem spectrumMultiset_shadowTwistOne {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (hm : 2 ≤ m) (G : SimpleGraph V) [DecidableRel G.Adj] :
    (shadowTwistOne m G).spectrumMultiset =
      G.spectrumMultiset.map (shadowTwistOneAlphaPos m * ·) +
        G.spectrumMultiset.map (shadowTwistOneAlphaNeg m * ·) +
        ((m - 2) / 2) • G.spectrumMultiset + ((m - 1) / 2) • G.spectrumMultiset.map (-·) := by
  rw [spectrumMultiset_shadowTwistOne_eq_product, roots_charpoly_shadowTwistOneBaseMatrix hm,
    multiset_map_product_mul_four]; simp only [one_mul, Multiset.map_id', neg_one_mul]

/-- Explicit eigenvalue multiplicity formula for `shadowTwistOne m G` when `2 ≤ m`. -/
theorem eigenvalueMultiplicity_shadowTwistOne {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (hm : 2 ≤ m) (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) :
    (shadowTwistOne m G).eigenvalueMultiplicity μ =
      G.eigenvalueMultiplicity (μ / shadowTwistOneAlphaPos m) +
        G.eigenvalueMultiplicity (μ / shadowTwistOneAlphaNeg m) +
        ((m - 2) / 2) * G.eigenvalueMultiplicity μ +
        ((m - 1) / 2) * G.eigenvalueMultiplicity (-μ) := by
  have hp := (zero_lt_one.trans (one_lt_shadowTwistOneAlphaPos hm)).ne'
  rw [SimpleGraph.eigenvalueMultiplicity_def, spectrumMultiset_shadowTwistOne hm G,
    show (-· : ℝ → ℝ) = ((-1 : ℝ) * ·) from funext fun _ ↦ neg_eq_neg_one_mul _]
  simp only [Multiset.count_add, Multiset.count_nsmul, multiset_count_map_mul_left _ hp,
    multiset_count_map_mul_left _ (shadowTwistOneAlphaNeg_neg m).ne,
    multiset_count_map_mul_left _ (by norm_num : (-1 : ℝ) ≠ 0), div_neg, div_one,
    SimpleGraph.count_spectrumMultiset_eq_eigenvalueMultiplicity]

/-- **Theorem 4.1**: `(shadowTwistOne m G).energy = ((m - 2) + √(m^2 - 2m + 5)) * G.energy`. -/
theorem thm_4_1_energy_shadowTwistOne {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (hm : 2 ≤ m) (G : SimpleGraph V) [DecidableRel G.Adj] : (shadowTwistOne m G).energy =
      ((m : ℝ) - 2 + Real.sqrt ((m : ℝ) ^ 2 - 2 * m + 5)) * G.energy := by
  rw [SimpleGraph.energy_eq_charpolyEnergy, adjMatrix_shadowTwistOne,
    (isHermitian_shadowTwistOneBaseMatrix m).charpolyEnergy_kronecker
      G.isHermitian_adjMatrix_real, ← SimpleGraph.energy_eq_charpolyEnergy,
    charpolyEnergy_four (roots_charpoly_shadowTwistOneBaseMatrix hm), abs_one, abs_neg, abs_one,
    mul_one, mul_one, abs_of_pos (zero_lt_one.trans (one_lt_shadowTwistOneAlphaPos hm)),
    abs_of_neg (shadowTwistOneAlphaNeg_neg m)]
  have := cast_div_two_add hm
  simp only [shadowTwistOneAlphaPos_apply, shadowTwistOneAlphaNeg_apply]; congr 1; linarith

/-- Kronecker-product formula for `randicSpectrumMultiset (shadowTwistOne m G)` (`2 ≤ m`). -/
theorem randicSpectrumMultiset_shadowTwistOne_eq_product {V : Type*} [Fintype V] [DecidableEq V]
    {m : ℕ} (hm : 2 ≤ m) (G : SimpleGraph V) [DecidableRel G.Adj] :
    randicSpectrumMultiset (shadowTwistOne m G) = ((shadowTwistOneRandicFactor m).charpoly.roots
      ×ˢ randicSpectrumMultiset G).map (fun p : ℝ × ℝ ↦ p.1 * p.2) := by
  rw [randicSpectrumMultiset_def, randicMatrix_shadowTwistOne hm G,
    (isHermitian_shadowTwistOneRandicFactor m).roots_charpoly_kronecker
      (isHermitian_randicMatrix G), randicSpectrumMultiset_def]

/-- Explicit decomposition of `randicSpectrumMultiset (shadowTwistOne m G)` for `2 ≤ m`. -/
theorem randicSpectrumMultiset_shadowTwistOne {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (hm : 2 ≤ m) (G : SimpleGraph V) [DecidableRel G.Adj] :
    randicSpectrumMultiset (shadowTwistOne m G) = randicSpectrumMultiset G +
      (randicSpectrumMultiset G).map ((-1 / ((m : ℝ) * ((m : ℝ) - 1))) * ·) +
      ((m - 2) / 2) • (randicSpectrumMultiset G).map ((1 / ((m : ℝ) - 1)) * ·) +
      ((m - 1) / 2) • (randicSpectrumMultiset G).map ((-1 / ((m : ℝ) - 1)) * ·) := by
  rw [randicSpectrumMultiset_shadowTwistOne_eq_product hm,
    roots_charpoly_shadowTwistOneRandicFactor hm, multiset_map_product_mul_four]
  simp only [one_mul, Multiset.map_id']

/-- **Theorem 4.2**: `randicEnergy (shadowTwistOne m G) = ε_R(G) + (m - 1) * ε_R(G) / m`. -/
theorem thm_4_2_randicEnergy_shadowTwistOne {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (hm : 2 ≤ m) (G : SimpleGraph V) [DecidableRel G.Adj] : randicEnergy (shadowTwistOne m G) =
      randicEnergy G + ((m : ℝ) - 1) * randicEnergy G / (m : ℝ) := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have ⟨hm0, hm1⟩ : (0 : ℝ) < m ∧ (0 : ℝ) < m - 1 := ⟨by linarith, by linarith⟩
  rw [randicEnergy_eq_charpolyEnergy, randicMatrix_shadowTwistOne hm G,
    (isHermitian_shadowTwistOneRandicFactor m).charpolyEnergy_kronecker
      (isHermitian_randicMatrix G), ← randicEnergy_eq_charpolyEnergy,
    charpolyEnergy_four (roots_charpoly_shadowTwistOneRandicFactor hm), abs_one,
    abs_of_neg (div_neg_of_neg_of_pos (by norm_num) (mul_pos hm0 hm1)),
    abs_of_pos (div_pos one_pos hm1), abs_of_neg (div_neg_of_neg_of_pos (by norm_num) hm1)]
  simp only [neg_div, neg_neg]
  rw [add_assoc, ← add_mul, cast_div_two_add hm]; field_simp [hm0.ne', hm1.ne']; ring

/-- For `2 ≤ m`, `shadowTwistOne m G` is nonsingular if and only if `G` is nonsingular. -/
theorem isNonsingular_shadowTwistOne_iff {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (hm : 2 ≤ m) (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsNonsingular (shadowTwistOne m G) ↔ IsNonsingular G := by
  rw [isNonsingular_iff_zero_notMem, isNonsingular_iff_zero_notMem,
    spectrumMultiset_shadowTwistOne hm G]
  have hp := (zero_lt_one.trans (one_lt_shadowTwistOneAlphaPos hm)).ne'
  simp only [Multiset.mem_add, Multiset.mem_map, Multiset.mem_nsmul, not_or, not_exists, not_and]
  exact ⟨fun h h0 ↦ h.1.1.1 0 h0 (mul_zero _), fun h0 ↦ ⟨⟨⟨fun _ hx h ↦ h0
    ((mul_eq_zero.mp h).resolve_left hp ▸ hx), fun _ hx h ↦ h0 ((mul_eq_zero.mp h).resolve_left
      (shadowTwistOneAlphaNeg_neg m).ne ▸ hx)⟩, fun _ h ↦ h0 h⟩,
    fun _ _ hx h ↦ h0 ((by linarith : _ = (0 : ℝ)) ▸ hx)⟩⟩

end SpectraAndEnergies

end Papers.arxiv_2105_06819
