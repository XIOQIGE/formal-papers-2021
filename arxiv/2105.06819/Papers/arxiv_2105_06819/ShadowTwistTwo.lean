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
# Shadow-Twist Operation `F_2^m(G)`, Spectra, and Energies

Formalizes Operation 4.2, Theorem 4.3, and Theorem 4.4 of T K Jahfar and A V Chithra,
*"Construction of equienergetic and Randić equienergetic graphs"* (`arXiv:2105.06819v1`):

1. **Operation 4.2 (`shadowTwistTwo`, `F_2^m(G)`)**: `D_m(G)` minus internal edges of copies
   `2, …, m` (`1 ≤ i.val`), with vertex/edge counts, degrees, `Iso`, and connectedness (`2 ≤ m`).
2. **Kronecker decompositions**: `shadowTwistTwoBaseMatrix` (`H`) and
   `shadowTwistTwoRandicFactor` (`L`) giving `A(F_2^m(G)) = H ⊗ₖ A(G)` and
   `R(F_2^m(G)) = L ⊗ₖ R(G)` (`2 ≤ m`).
3. **Spectra, energies, and nonsingularity (`2 ≤ m`)**: `roots_charpoly_shadowTwistTwoBaseMatrix`,
   `roots_charpoly_shadowTwistTwoRandicFactor`, `spectrumMultiset_shadowTwistTwo`,
   `thm_4_3_energy_shadowTwistTwo`, `randicSpectrumMultiset_shadowTwistTwo`,
   `thm_4_4_randicEnergy_shadowTwistTwo`, and `isNonsingular_shadowTwistTwo_iff`.

## Source correspondence

Corresponds to `subdivision_final.tex` (`arXiv:2105.06819v1`),
Section 4 (L1694–L1809): Operation 4.2 (``, L1694–L1697) → `shadowTwistTwo`,
`card_verts_shadowTwistTwo`, `degree_shadowTwistTwo_zero`, `degree_shadowTwistTwo_pos`,
`card_edgeFinset_shadowTwistTwo`, `Iso.shadowTwistTwo`, `Connected.shadowTwistTwo`; Theorem 4.3
(``, L1699–L1750) → `shadowTwistTwoBaseMatrix`, `adjMatrix_shadowTwistTwo`,
`shadowTwistTwoAlphaPos`, `shadowTwistTwoAlphaNeg`, `spectrumMultiset_shadowTwistTwo`,
`thm_4_3_energy_shadowTwistTwo`; Theorem 4.4 (``, L1751–L1809) →
`shadowTwistTwoRandicFactor`, `randicMatrix_shadowTwistTwo`,
`randicSpectrumMultiset_shadowTwistTwo`, `thm_4_4_randicEnergy_shadowTwistTwo`.

## Formalization Notes

In the displayed block product for `R(F_2^m(G))` (`subdivision_final.tex` L1757 and L1769), the
top-left diagonal block prints `(tD)^{-1/2}` instead of `(mD)^{-1/2}`; the resulting Kronecker
factor `L` (L1775) and Theorem 4.4 (L1752) are exact and hold for all `2 ≤ m`.
-/

public section

namespace Papers.arxiv_2105_06819

open scoped Matrix Polynomial Kronecker

/-! ### 1. Operation 4.2: The Shadow-Twist Graph `F_2^m(G)` -/

section Operation42

/-- **Operation 4.2**: the shadow-twist graph `F_2^m(G)` on `Fin m × V`, obtained from the
`m`-shadow graph `D_m(G)` by deleting internal edges in copies `i` with `1 ≤ i.val`. -/
def shadowTwistTwo (m : ℕ) {V : Type*} (G : SimpleGraph V) : SimpleGraph (Fin m × V) where
  Adj x y := G.Adj x.2 y.2 ∧ ¬(x.1 = y.1 ∧ 1 ≤ x.1.val)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun ⟨h1, h2⟩ ↦ h.2 ⟨h1.symm, h1 ▸ h2⟩⟩⟩
  loopless := ⟨fun x h ↦ G.loopless.irrefl x.2 h.1⟩

/-- Definitional expansion of `shadowTwistTwo`. -/
theorem shadowTwistTwo_def (m : ℕ) {V : Type*} (G : SimpleGraph V) :
    shadowTwistTwo m G =
      { Adj := fun x y ↦ G.Adj x.2 y.2 ∧ ¬(x.1 = y.1 ∧ 1 ≤ x.1.val)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun ⟨h1, h2⟩ ↦ h.2 ⟨h1.symm, h1 ▸ h2⟩⟩⟩
        loopless := ⟨fun x h ↦ G.loopless.irrefl x.2 h.1⟩ } := by rfl

/-- Adjacency characterization of `shadowTwistTwo`. -/
@[simp, grind =]
theorem shadowTwistTwo_adj (m : ℕ) {V : Type*} (G : SimpleGraph V) (x y : Fin m × V) :
    (shadowTwistTwo m G).Adj x y ↔ G.Adj x.2 y.2 ∧ ¬(x.1 = y.1 ∧ 1 ≤ x.1.val) := by rfl

/-- Decidable adjacency in `shadowTwistTwo m G`. -/
instance instDecidableRelShadowTwistTwoAdj (m : ℕ) {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel (shadowTwistTwo m G).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (G.Adj x.2 y.2 ∧ ¬(x.1 = y.1 ∧ 1 ≤ x.1.val)))

/-- Vertex count of `F_2^m(G)`: `m * |V|`. -/
theorem card_verts_shadowTwistTwo (m : ℕ) {V : Type*} [Fintype V] :
    Fintype.card (Fin m × V) = m * Fintype.card V := by rw [Fintype.card_prod, Fintype.card_fin]

/-- Every vertex `(i, u)` in copy `0` (`i.val = 0`) of `F_2^m(G)` has degree `m * G.degree u`.
-/
theorem degree_shadowTwistTwo_zero {V : Type*} [Fintype V] (m : ℕ) (G : SimpleGraph V)
    [DecidableRel G.Adj] {i : Fin m} (hi : i.val = 0) (u : V) :
    (shadowTwistTwo m G).degree (i, u) = m * G.degree u := by
  classical
  have hnb : (shadowTwistTwo m G).neighborFinset (i, u) =
      Finset.univ ×ˢ G.neighborFinset u := by ext ⟨j, v⟩; simp [hi]
  rw [← G.card_neighborFinset_eq_degree, ← (shadowTwistTwo m G).card_neighborFinset_eq_degree,
    hnb, Finset.card_product, Finset.card_univ, Fintype.card_fin]

/-- Every vertex `(i, u)` in copy `i` with `1 ≤ i.val` of `F_2^m(G)` has degree
`(m - 1) * G.degree u`. -/
theorem degree_shadowTwistTwo_pos {V : Type*} [Fintype V] (m : ℕ) (G : SimpleGraph V)
    [DecidableRel G.Adj] {i : Fin m} (hi : 1 ≤ i.val) (u : V) :
    (shadowTwistTwo m G).degree (i, u) = (m - 1) * G.degree u := by
  classical
  have hnb : (shadowTwistTwo m G).neighborFinset (i, u) =
      Finset.univ.erase i ×ˢ G.neighborFinset u := by
    ext ⟨j, v⟩
    simp only [SimpleGraph.mem_neighborFinset, shadowTwistTwo_adj, Finset.mem_product,
      Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ⟨h, hn⟩ ↦ ⟨fun he ↦ hn ⟨he.symm, hi⟩, h⟩,
      fun ⟨hn, h⟩ ↦ ⟨h, fun ⟨he, _⟩ ↦ hn he.symm⟩⟩
  rw [← G.card_neighborFinset_eq_degree, ← (shadowTwistTwo m G).card_neighborFinset_eq_degree,
    hnb, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin]

/-- Edge count of `F_2^m(G)` for `1 ≤ m`: `(m ^ 2 - m + 1) * |E(G)|`. -/
theorem card_edgeFinset_shadowTwistTwo {V : Type*} [Fintype V] {m : ℕ} (hm : 1 ≤ m)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (shadowTwistTwo m G).edgeFinset.card = (m ^ 2 - m + 1) * G.edgeFinset.card := by
  classical
  have h1 := (shadowTwistTwo m G).sum_degrees_eq_twice_card_edges
  have h2 := G.sum_degrees_eq_twice_card_edges
  let z₀ : Fin m := ⟨0, hm⟩
  rw [Fintype.sum_prod_type, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z₀)] at h1
  have hzero : ∑ u : V, (shadowTwistTwo m G).degree (z₀, u) = m * (2 * G.edgeFinset.card) := by
    simp_rw [degree_shadowTwistTwo_zero m G (rfl : z₀.val = 0), ← Finset.mul_sum, h2]
  have hcopy : ∀ i ∈ Finset.univ.erase z₀, ∑ u : V, (shadowTwistTwo m G).degree (i, u) =
      (m - 1) * (2 * G.edgeFinset.card) := fun i hi ↦ by
    simp_rw [degree_shadowTwistTwo_pos m G (Nat.pos_of_ne_zero fun h0 ↦
      Finset.ne_of_mem_erase hi (Fin.ext h0)), ← Finset.mul_sum, h2]
  rw [hzero, Finset.sum_congr rfl hcopy, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ z₀), Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h1
  have hcoeff : m + (m - 1) * (m - 1) = m ^ 2 - m + 1 := by
    zify [hm, Nat.le_self_pow two_ne_zero m]; ring
  have hmul : 2 * (shadowTwistTwo m G).edgeFinset.card =
      2 * ((m ^ 2 - m + 1) * G.edgeFinset.card) := by rw [← hcoeff]; linear_combination -h1
  omega

/-- A graph isomorphism `G ≃g H` induces an isomorphism `F_2^m(G) ≃g F_2^m(H)`. -/
def Iso.shadowTwistTwo {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (m : ℕ) : shadowTwistTwo m G ≃g shadowTwistTwo m H where
  toEquiv := Equiv.prodCongr (Equiv.refl (Fin m)) φ.toEquiv
  map_rel_iff' := by intro ⟨i, u⟩ ⟨j, v⟩; simp [shadowTwistTwo_adj, φ.map_rel_iff]

private def liftWalkShadowTwistTwoZero {V : Type*} {G : SimpleGraph V} {m : ℕ} (hm : 1 ≤ m) :
    ∀ {u v : V}, G.Walk u v → (shadowTwistTwo m G).Walk (⟨0, hm⟩, u) (⟨0, hm⟩, v)
  | _, _, .nil => .nil
  | _, _, .cons huw p =>
    .cons ((shadowTwistTwo_adj m G _ _).mpr ⟨huw, by simp⟩) (liftWalkShadowTwistTwoZero hm p)

/-- For `2 ≤ m`, `shadowTwistTwo m G` preserves connectedness when `V` is nontrivial. -/
theorem Connected.shadowTwistTwo {V : Type*} [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {m : ℕ} (hm : 2 ≤ m) :
    (_root_.Papers.arxiv_2105_06819.shadowTwistTwo m G).Connected where
  nonempty := ⟨(⟨0, by omega⟩, hG.nonempty.some)⟩
  preconnected := by
    have hm1 : 1 ≤ m := by omega
    let z₀ : Fin m := ⟨0, hm1⟩
    have hto0 : ∀ (i : Fin m) (u : V), ∃ w : V,
        (_root_.Papers.arxiv_2105_06819.shadowTwistTwo m G).Reachable (i, u) (z₀, w) := by
      intro i u; obtain ⟨v, huv⟩ := exists_ne u; obtain ⟨p⟩ := hG.preconnected u v
      cases p with
      | nil => exact absurd rfl huv
      | cons huw _ =>
        refine ⟨_, SimpleGraph.Adj.reachable ((shadowTwistTwo_adj m G _ _).mpr ⟨huw, ?_⟩)⟩
        rintro ⟨hiz, hi1⟩; dsimp only at hiz hi1
        have h0 : i.val = 0 := by simpa [z₀] using congrArg Fin.val hiz
        omega
    intro ⟨i, u⟩ ⟨j, v⟩
    obtain ⟨w₁, hw₁⟩ := hto0 i u; obtain ⟨w₂, hw₂⟩ := hto0 j v
    exact (hw₁.trans (liftWalkShadowTwistTwoZero hm1
      (hG.preconnected w₁ w₂).some).reachable).trans hw₂.symm

end Operation42

/-! ### 2. Kronecker Block Decompositions for `A(F_2^m(G))` and `R(F_2^m(G))` -/

section KroneckerDecomposition

/-- The `m × m` Kronecker factor `H` for the adjacency matrix of `F_2^m(G)`, with `0` on
diagonal entries `(i, i)` (`1 ≤ i.val`) and `1` elsewhere. -/
def shadowTwistTwoBaseMatrix (m : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦ if ¬(i = j ∧ 1 ≤ i.val) then 1 else 0

/-- Definitional expansion of `shadowTwistTwoBaseMatrix`. -/
theorem shadowTwistTwoBaseMatrix_def (m : ℕ) (R : Type*) [Zero R] [One R] :
    shadowTwistTwoBaseMatrix m R =
      Matrix.of fun i j ↦ if ¬(i = j ∧ 1 ≤ i.val) then (1 : R) else 0 := by rfl

/-- Entrywise evaluation of `shadowTwistTwoBaseMatrix`. -/
@[simp, grind =]
theorem shadowTwistTwoBaseMatrix_apply (m : ℕ) (R : Type*) [Zero R] [One R] (i j : Fin m) :
    shadowTwistTwoBaseMatrix m R i j = if ¬(i = j ∧ 1 ≤ i.val) then (1 : R) else 0 := by rfl

/-- `shadowTwistTwoBaseMatrix m R` is symmetric. -/
theorem isSymm_shadowTwistTwoBaseMatrix (m : ℕ) (R : Type*) [Zero R] [One R] :
    (shadowTwistTwoBaseMatrix m R).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, shadowTwistTwoBaseMatrix_apply]
  by_cases hij : i = j <;> simp [hij, eq_comm]

/-- `shadowTwistTwoBaseMatrix m ℝ` is real Hermitian. -/
theorem isHermitian_shadowTwistTwoBaseMatrix (m : ℕ) :
    (shadowTwistTwoBaseMatrix m ℝ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_shadowTwistTwoBaseMatrix m ℝ

/-- Over any semiring `R`, the adjacency matrix of `F_2^m(G)` is `H ⊗ₖ A(G)`. -/
theorem adjMatrix_shadowTwistTwo {V : Type*} (m : ℕ) (G : SimpleGraph V) (R : Type*) [Semiring R]
    [DecidableRel G.Adj] :
    (shadowTwistTwo m G).adjMatrix R = shadowTwistTwoBaseMatrix m R ⊗ₖ G.adjMatrix R := by
  ext ⟨i, u⟩ ⟨j, v⟩
  by_cases huv : G.Adj u v <;> by_cases hcond : ¬(i = j ∧ 1 ≤ i.val) <;>
    simp [SimpleGraph.adjMatrix_apply, shadowTwistTwo_adj, huv, hcond]

/-- The `m × m` Kronecker factor `L` for the Randić matrix of `F_2^m(G)`. -/
noncomputable def shadowTwistTwoRandicFactor (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    if i.val = 0 then if j.val = 0 then 1 / (m : ℝ) else 1 / Real.sqrt ((m : ℝ) * ((m : ℝ) - 1))
    else if j.val = 0 then 1 / Real.sqrt ((m : ℝ) * ((m : ℝ) - 1))
    else if i = j then 0 else 1 / ((m : ℝ) - 1)

/-- Definitional expansion of `shadowTwistTwoRandicFactor`. -/
theorem shadowTwistTwoRandicFactor_def (m : ℕ) :
    shadowTwistTwoRandicFactor m = Matrix.of fun i j ↦
      if i.val = 0 then if j.val = 0 then 1 / (m : ℝ) else 1 / Real.sqrt ((m : ℝ) * ((m : ℝ) - 1))
      else if j.val = 0 then 1 / Real.sqrt ((m : ℝ) * ((m : ℝ) - 1))
      else if i = j then 0 else 1 / ((m : ℝ) - 1) := by rfl

/-- Entrywise evaluation of `shadowTwistTwoRandicFactor`. -/
@[simp, grind =]
theorem shadowTwistTwoRandicFactor_apply (m : ℕ) (i j : Fin m) :
    shadowTwistTwoRandicFactor m i j =
      if i.val = 0 then if j.val = 0 then 1 / (m : ℝ) else 1 / Real.sqrt ((m : ℝ) * ((m : ℝ) - 1))
      else if j.val = 0 then 1 / Real.sqrt ((m : ℝ) * ((m : ℝ) - 1))
      else if i = j then 0 else 1 / ((m : ℝ) - 1) := by rfl

/-- `shadowTwistTwoRandicFactor m` is symmetric. -/
theorem isSymm_shadowTwistTwoRandicFactor (m : ℕ) :
    (shadowTwistTwoRandicFactor m).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, shadowTwistTwoRandicFactor_apply]
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp [hi, hj, eq_comm]

/-- `shadowTwistTwoRandicFactor m` is real Hermitian. -/
theorem isHermitian_shadowTwistTwoRandicFactor (m : ℕ) :
    (shadowTwistTwoRandicFactor m).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_shadowTwistTwoRandicFactor m

private lemma one_div_sqrt_mul_mul {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1 / Real.sqrt ((a * x) * (b * y)) = (1 / Real.sqrt (a * b)) * (1 / Real.sqrt (x * y)) := by
  rw [show (a * x) * (b * y) = (a * b) * (x * y) by ring, Real.sqrt_mul (mul_nonneg ha hb)]
  ring

/-- For `2 ≤ m`, the Randić matrix of `F_2^m(G)` equals `L ⊗ₖ R(G)`. -/
theorem randicMatrix_shadowTwistTwo {V : Type*} [Fintype V] {m : ℕ} (hm : 2 ≤ m)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    randicMatrix (shadowTwistTwo m G) = shadowTwistTwoRandicFactor m ⊗ₖ randicMatrix G := by
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hm1_nn : (0 : ℝ) ≤ (m : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ m))
  have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hnot1 : ¬(1 ≤ (0 : ℕ)) := by decide
  ext ⟨i, u⟩ ⟨j, v⟩
  simp only [randicMatrix_apply, shadowTwistTwo_adj, Matrix.kroneckerMap_apply,
    shadowTwistTwoRandicFactor_apply]
  by_cases huv : G.Adj u v
  · by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · simp only [huv, hi, hnot1, and_false, not_false_eq_true, and_self, ite_true, hj,
        degree_shadowTwistTwo_zero m G hi u, degree_shadowTwistTwo_zero m G hj v,
        Nat.cast_mul, one_div_sqrt_mul_mul hm0 hm0, Real.sqrt_mul_self hm0]
    · simp only [huv, hi, hnot1, and_false, not_false_eq_true, and_self, ite_true, hj, ite_false,
        degree_shadowTwistTwo_zero m G hi u,
        degree_shadowTwistTwo_pos m G (Nat.pos_of_ne_zero hj) v, Nat.cast_mul, hm1_cast,
        one_div_sqrt_mul_mul hm0 hm1_nn]
    · have hcond : ¬(i = j ∧ 1 ≤ i.val) := fun ⟨h, _⟩ ↦ hi (h ▸ hj)
      simp only [huv, hcond, not_false_eq_true, and_self, ite_true, hi, hj, ite_false,
        degree_shadowTwistTwo_pos m G (Nat.pos_of_ne_zero hi) u,
        degree_shadowTwistTwo_zero m G hj v, Nat.cast_mul, hm1_cast,
        one_div_sqrt_mul_mul hm1_nn hm0, mul_comm ((m : ℝ) - 1) (m : ℝ)]
    · by_cases hij : i = j
      · simp [huv, hij, hj]
      · simp only [huv, hij, false_and, not_false_eq_true, and_self, ite_true, hi, hj, ite_false,
          degree_shadowTwistTwo_pos m G (Nat.pos_of_ne_zero hi) u,
          degree_shadowTwistTwo_pos m G (Nat.pos_of_ne_zero hj) v, Nat.cast_mul, hm1_cast,
          one_div_sqrt_mul_mul hm1_nn hm1_nn, Real.sqrt_mul_self hm1_nn]
  · simp [huv]

end KroneckerDecomposition

/-! ### 3. Spectra, Energies, and Nonsingularity (Theorems 4.3 & 4.4) -/

section EigenvaluesAndSpectra

/-- Larger quadratic eigenvalue `((m - 1) + √(m² - 2m + 5)) / 2` of `H`. -/
noncomputable def shadowTwistTwoAlphaPos (m : ℕ) : ℝ :=
  ((m : ℝ) - 1 + Real.sqrt ((m : ℝ) ^ 2 - 2 * m + 5)) / 2

/-- Definitional expansion of `shadowTwistTwoAlphaPos`. -/
theorem shadowTwistTwoAlphaPos_def :
    shadowTwistTwoAlphaPos =
      fun m : ℕ ↦ ((m : ℝ) - 1 + Real.sqrt ((m : ℝ) ^ 2 - 2 * m + 5)) / 2 := by rfl

/-- Entrywise evaluation of `shadowTwistTwoAlphaPos`. -/
@[simp, grind =]
theorem shadowTwistTwoAlphaPos_apply (m : ℕ) :
    shadowTwistTwoAlphaPos m = ((m : ℝ) - 1 + Real.sqrt ((m : ℝ) ^ 2 - 2 * m + 5)) / 2 := by rfl

/-- Smaller quadratic eigenvalue `((m - 1) - √(m² - 2m + 5)) / 2` of `H`. -/
noncomputable def shadowTwistTwoAlphaNeg (m : ℕ) : ℝ :=
  ((m : ℝ) - 1 - Real.sqrt ((m : ℝ) ^ 2 - 2 * m + 5)) / 2

/-- Definitional expansion of `shadowTwistTwoAlphaNeg`. -/
theorem shadowTwistTwoAlphaNeg_def :
    shadowTwistTwoAlphaNeg =
      fun m : ℕ ↦ ((m : ℝ) - 1 - Real.sqrt ((m : ℝ) ^ 2 - 2 * m + 5)) / 2 := by rfl

/-- Entrywise evaluation of `shadowTwistTwoAlphaNeg`. -/
@[simp, grind =]
theorem shadowTwistTwoAlphaNeg_apply (m : ℕ) :
    shadowTwistTwoAlphaNeg m = ((m : ℝ) - 1 - Real.sqrt ((m : ℝ) ^ 2 - 2 * m + 5)) / 2 := by rfl

private lemma abs_sub_one_lt_sqrt_quad (m : ℕ) :
    |(m : ℝ) - 1| < Real.sqrt ((m : ℝ) ^ 2 - 2 * m + 5) := by
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)

/-- For every `m : ℕ`, `0 < shadowTwistTwoAlphaPos m`. -/
theorem shadowTwistTwoAlphaPos_pos (m : ℕ) : 0 < shadowTwistTwoAlphaPos m := by
  rw [shadowTwistTwoAlphaPos_apply]
  linarith [abs_sub_one_lt_sqrt_quad m, neg_abs_le ((m : ℝ) - 1)]

/-- For every `m : ℕ`, `shadowTwistTwoAlphaNeg m < 0`. -/
theorem shadowTwistTwoAlphaNeg_neg (m : ℕ) : shadowTwistTwoAlphaNeg m < 0 := by
  rw [shadowTwistTwoAlphaNeg_apply]
  linarith [abs_sub_one_lt_sqrt_quad m, le_abs_self ((m : ℝ) - 1)]

/-- For `2 ≤ m`, `-1 < shadowTwistTwoAlphaNeg m`. -/
theorem neg_one_lt_shadowTwistTwoAlphaNeg {m : ℕ} (hm : 2 ≤ m) :
    -1 < shadowTwistTwoAlphaNeg m := by
  rw [shadowTwistTwoAlphaNeg_apply]
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlt : Real.sqrt ((m : ℝ) ^ 2 - 2 * m + 5) < (m : ℝ) + 1 := by
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (m : ℝ) + 1)]
    exact Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
  linarith

/-- Sum of `shadowTwistTwoAlphaPos m` and `shadowTwistTwoAlphaNeg m`. -/
theorem shadowTwistTwoAlphaPos_add_neg (m : ℕ) :
    shadowTwistTwoAlphaPos m + shadowTwistTwoAlphaNeg m = (m : ℝ) - 1 := by
  rw [shadowTwistTwoAlphaPos_apply, shadowTwistTwoAlphaNeg_apply]; ring

/-- Difference of `shadowTwistTwoAlphaPos m` and `shadowTwistTwoAlphaNeg m`. -/
theorem shadowTwistTwoAlphaPos_sub_neg (m : ℕ) :
    shadowTwistTwoAlphaPos m - shadowTwistTwoAlphaNeg m =
      Real.sqrt ((m : ℝ) ^ 2 - 2 * m + 5) := by
  rw [shadowTwistTwoAlphaPos_apply, shadowTwistTwoAlphaNeg_apply]; ring

/-- Product identity `shadowTwistTwoAlphaPos m * shadowTwistTwoAlphaNeg m = -1`. -/
theorem shadowTwistTwoAlphaPos_mul_neg (m : ℕ) :
    shadowTwistTwoAlphaPos m * shadowTwistTwoAlphaNeg m = -1 := by
  rw [shadowTwistTwoAlphaPos_apply, shadowTwistTwoAlphaNeg_apply]
  have hsq : Real.sqrt ((m : ℝ) ^ 2 - 2 * m + 5) ^ 2 = (m : ℝ) ^ 2 - 2 * m + 5 :=
    Real.sq_sqrt (by nlinarith [sq_nonneg ((m : ℝ) - 1)])
  nlinarith

/-- Reciprocal relation `(shadowTwistTwoAlphaPos m)⁻¹ = -shadowTwistTwoAlphaNeg m`. -/
theorem inv_shadowTwistTwoAlphaPos (m : ℕ) :
    (shadowTwistTwoAlphaPos m)⁻¹ = -shadowTwistTwoAlphaNeg m :=
  (eq_inv_of_mul_eq_one_right <| by rw [mul_neg, shadowTwistTwoAlphaPos_mul_neg, neg_neg]).symm

/-- Reciprocal relation `(shadowTwistTwoAlphaNeg m)⁻¹ = -shadowTwistTwoAlphaPos m`. -/
theorem inv_shadowTwistTwoAlphaNeg (m : ℕ) :
    (shadowTwistTwoAlphaNeg m)⁻¹ = -shadowTwistTwoAlphaPos m :=
  (eq_inv_of_mul_eq_one_right <| by
    rw [mul_neg, mul_comm, shadowTwistTwoAlphaPos_mul_neg]; ring).symm

private lemma finrank_sub_le_count_roots_charpoly {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) (μ : ℝ) (W : Submodule ℝ (n → ℝ))
    (hW : ∀ v ∈ W, M *ᵥ v = μ • v) : Module.finrank ℝ W ≤ M.charpoly.roots.count μ := by
  let f : W →ₗ[ℝ] Module.End.eigenspace (Matrix.toEuclideanLin M) μ :=
    { toFun := fun v ↦ ⟨WithLp.toLp 2 v.1, Module.End.mem_eigenspace_iff.mpr <|
        WithLp.ofLp_injective 2 (by
          simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hW v.1 v.2)⟩
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
  have hf_inj : Function.Injective f := fun _ _ huv ↦ Subtype.ext <| funext fun i ↦
    congrArg (fun z : Module.End.eigenspace (Matrix.toEuclideanLin M) μ ↦ z.1.ofLp i) huv
  rw [show M.charpoly.roots = Multiset.map hM.eigenvalues₀ Finset.univ.val from by
      simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using
        hM.roots_charpoly_eq_eigenvalues₀,
    Multiset.count_map]
  refine (LinearMap.finrank_le_finrank_of_injective hf_inj).trans_eq ?_
  rw [← (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).card_filter_eigenvalues_eq
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := n)) μ, Finset.card_def, Finset.filter_val]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)

private lemma roots_charpoly_of_two_vecs_zeroSum {m : ℕ} (hm : 2 ≤ m)
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian) {a b c : ℝ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {v₁ v₂ : Fin m → ℝ} (hv₁₀ : v₁ ≠ 0) (hv₁ : M *ᵥ v₁ = a • v₁)
    (hv₂₀ : v₂ ≠ 0) (hv₂ : M *ᵥ v₂ = b • v₂)
    (hsub : ∀ v ∈ SimpleGraph.zeroSumSubspace (Finset.univ.erase (⟨0, by omega⟩ : Fin m)),
      M *ᵥ v = c • v) :
    M.charpoly.roots = ({a, b} : Multiset ℝ) + Multiset.replicate (m - 2) c := by
  have hvec : ∀ {μ : ℝ} {v : Fin m → ℝ}, v ≠ 0 → M *ᵥ v = μ • v →
      1 ≤ M.charpoly.roots.count μ := fun {μ v} hv0 hv ↦ by
    have hle := finrank_sub_le_count_roots_charpoly hM μ (Submodule.span ℝ {v}) fun w hw ↦ by
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [Matrix.mulVec_smul, hv, smul_comm]
    rwa [finrank_span_singleton hv0] at hle
  have ha := hvec hv₁₀ hv₁; have hb := hvec hv₂₀ hv₂
  have hc : m - 2 ≤ M.charpoly.roots.count c := by
    have hfin := finrank_sub_le_count_roots_charpoly hM c _ hsub
    rwa [SimpleGraph.finrank_zeroSumSubspace, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin] at hfin
  let T : Multiset ℝ := ({a, b} : Multiset ℝ) + Multiset.replicate (m - 2) c
  have hle : T ≤ M.charpoly.roots := by
    rw [Multiset.le_iff_count]; intro x
    simp only [T, Multiset.count_add, Multiset.insert_eq_cons, Multiset.count_cons,
      Multiset.count_singleton, Multiset.count_replicate]
    split_ifs <;> simp_all
  have hcardR : M.charpoly.roots.card = m := by
    simpa [RCLike.ofReal_real_eq_id] using congrArg Multiset.card hM.roots_charpoly_eq_eigenvalues
  refine (Multiset.eq_of_le_of_card_le hle ?_).symm
  simp only [T, Multiset.card_add, Multiset.insert_eq_cons, Multiset.card_cons,
    Multiset.card_singleton, Multiset.card_replicate]; omega

private lemma baseMatrix_mulVec_apply (m : ℕ) (v : Fin m → ℝ) (i : Fin m) :
    (shadowTwistTwoBaseMatrix m ℝ *ᵥ v) i =
      if i.val = 0 then ∑ j : Fin m, v j else (∑ j : Fin m, v j) - v i := by
  simp only [Matrix.mulVec, dotProduct]
  by_cases hi : i.val = 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [shadowTwistTwoBaseMatrix_apply, hi]
  · have hi1 : 1 ≤ i.val := Nat.pos_of_ne_zero hi
    have hrow : ∀ j : Fin m, shadowTwistTwoBaseMatrix m ℝ i j * v j =
        v j - (if j = i then v j else 0) := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp [shadowTwistTwoBaseMatrix_apply, hi1]
      · simp [shadowTwistTwoBaseMatrix_apply, hji, Ne.symm hji]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), Finset.sum_congr rfl fun j _ ↦ hrow j,
      Finset.sum_sub_distrib, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ i) h)]

private lemma finVec_ne_zero_of_tail_eq_one {m : ℕ} (hm : 2 ≤ m) (v : Fin m → ℝ)
    (hv : ∀ i : Fin m, i.val ≠ 0 → v i = 1) : v ≠ 0 := fun h0 ↦
  one_ne_zero ((hv ⟨1, by omega⟩ Nat.one_ne_zero).symm.trans (congrFun h0 ⟨1, by omega⟩))

private lemma sum_erase_zero_of_tail_eq_one {m : ℕ} (hm : 2 ≤ m) (v : Fin m → ℝ)
    (hv : ∀ i : Fin m, i.val ≠ 0 → v i = 1) :
    ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), v j = (m : ℝ) - 1 := by
  have hc : ∀ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin m), v j = 1 :=
    fun j hj ↦ hv j (fun h0 ↦ Finset.ne_of_mem_erase hj (Fin.ext h0))
  rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega),
    Nat.cast_one]

private lemma baseMatrix_mulVec_signed_eigenvec {m : ℕ} (hm : 2 ≤ m) {s : ℝ} (hs : s ^ 2 = 1) :
    let v : Fin m → ℝ := fun i ↦
      if i.val = 0 then ((3 - (m : ℝ)) + s * Real.sqrt ((m : ℝ) ^ 2 - 2 * m + 5)) / 2 else 1
    let α : ℝ := ((m : ℝ) - 1 + s * Real.sqrt ((m : ℝ) ^ 2 - 2 * m + 5)) / 2
    v ≠ 0 ∧ shadowTwistTwoBaseMatrix m ℝ *ᵥ v = α • v := by
  intro v α; let z₀ : Fin m := ⟨0, by omega⟩
  have hv : ∀ i : Fin m, i.val ≠ 0 → v i = 1 := fun i hi ↦ by simp [v, hi]
  have hsum : ∑ j : Fin m, v j = v z₀ + ((m : ℝ) - 1) := by
    rw [← Finset.add_sum_erase Finset.univ v (Finset.mem_univ z₀),
      sum_erase_zero_of_tail_eq_one hm v hv]
  have hsq : (s * Real.sqrt ((m : ℝ) ^ 2 - 2 * m + 5)) ^ 2 = (m : ℝ) ^ 2 - 2 * m + 5 := by
    rw [mul_pow, hs, one_mul, Real.sq_sqrt (by nlinarith [sq_nonneg ((m : ℝ) - 1)])]
  refine ⟨finVec_ne_zero_of_tail_eq_one hm v hv, funext fun i ↦ ?_⟩
  rw [baseMatrix_mulVec_apply, hsum, Pi.smul_apply, smul_eq_mul]
  by_cases hi : i.val = 0
  · simp only [hi, ↓reduceIte, v, z₀, α]; nlinarith
  · simp only [hi, ↓reduceIte, v, z₀, α, mul_one]; ring

/-- Characteristic root multiset of `shadowTwistTwoBaseMatrix m ℝ` for `2 ≤ m`. -/
theorem roots_charpoly_shadowTwistTwoBaseMatrix {m : ℕ} (hm : 2 ≤ m) :
    (shadowTwistTwoBaseMatrix m ℝ).charpoly.roots =
      ({shadowTwistTwoAlphaPos m, shadowTwistTwoAlphaNeg m} : Multiset ℝ) +
        Multiset.replicate (m - 2) (-1) := by
  let z₀ : Fin m := ⟨0, by omega⟩
  obtain ⟨hp0, hp⟩ := baseMatrix_mulVec_signed_eigenvec hm (s := 1) (by ring)
  obtain ⟨hn0, hn⟩ := baseMatrix_mulVec_signed_eigenvec hm (s := -1) (by ring)
  have hpos_eq : ((m : ℝ) - 1 + 1 * Real.sqrt ((m : ℝ) ^ 2 - 2 * m + 5)) / 2 =
      shadowTwistTwoAlphaPos m := by rw [shadowTwistTwoAlphaPos_apply]; ring
  have hneg_eq : ((m : ℝ) - 1 + (-1 : ℝ) * Real.sqrt ((m : ℝ) ^ 2 - 2 * m + 5)) / 2 =
      shadowTwistTwoAlphaNeg m := by rw [shadowTwistTwoAlphaNeg_apply]; ring
  refine roots_charpoly_of_two_vecs_zeroSum hm (isHermitian_shadowTwistTwoBaseMatrix m)
    ((shadowTwistTwoAlphaNeg_neg m).trans (shadowTwistTwoAlphaPos_pos m)).ne'
    (by linarith [shadowTwistTwoAlphaPos_pos m])
    (neg_one_lt_shadowTwistTwoAlphaNeg hm).ne' hp0 (hpos_eq ▸ hp) hn0 (hneg_eq ▸ hn)
    fun v hv ↦ ?_
  have hv0 : v z₀ = 0 := hv.1 z₀ (Finset.notMem_erase z₀ Finset.univ)
  have hsum : ∑ j : Fin m, v j = 0 := by
    rw [← Finset.add_sum_erase Finset.univ v (Finset.mem_univ z₀), hv0, zero_add]; exact hv.2
  ext i; rw [baseMatrix_mulVec_apply, hsum, Pi.smul_apply, smul_eq_mul]
  by_cases hi : i.val = 0
  · have hiz : i = z₀ := Fin.ext hi; simp [hiz, hv0]
  · simp [hi]

private lemma randicFactor_mulVec_apply {m : ℕ} (hm : 2 ≤ m) (v : Fin m → ℝ) (i : Fin m) :
    let z₀ : Fin m := ⟨0, by omega⟩
    let S : Finset (Fin m) := Finset.univ.erase z₀
    (shadowTwistTwoRandicFactor m *ᵥ v) i =
      if i.val = 0 then
        (1 / (m : ℝ)) * v z₀ + (1 / Real.sqrt ((m : ℝ) * ((m : ℝ) - 1))) * ∑ j ∈ S, v j
      else
        (1 / Real.sqrt ((m : ℝ) * ((m : ℝ) - 1))) * v z₀ +
          (1 / ((m : ℝ) - 1)) * ((∑ j ∈ S, v j) - v i) := by
  intro z₀ S; simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z₀)]
  by_cases hi : i.val = 0
  · have hterm : ∀ j ∈ S, shadowTwistTwoRandicFactor m i j * v j =
        (1 / Real.sqrt ((m : ℝ) * ((m : ℝ) - 1))) * v j := fun j hj ↦ by
      have hj0 : j.val ≠ 0 := fun h0 ↦ Finset.ne_of_mem_erase hj (Fin.ext h0)
      simp [shadowTwistTwoRandicFactor_apply, hi, hj0]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h), Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    simp [z₀, hi]
  · have hiS : i ∈ S := Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne hi, Finset.mem_univ _⟩
    have hterm : ∀ j ∈ S, shadowTwistTwoRandicFactor m i j * v j =
        (1 / ((m : ℝ) - 1)) * v j - (if j = i then (1 / ((m : ℝ) - 1)) * v j else 0) :=
      fun j hj ↦ by
        have hj0 : j.val ≠ 0 := fun h0 ↦ Finset.ne_of_mem_erase hj (Fin.ext h0)
        by_cases hji : j = i
        · subst hji; simp [shadowTwistTwoRandicFactor_apply, hi]
        · simp [shadowTwistTwoRandicFactor_apply, hi, hj0, hji, Ne.symm hji]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), Finset.sum_congr rfl hterm,
      Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr (fun h ↦ absurd hiS h)]
    simp only [shadowTwistTwoRandicFactor_apply, hi, ite_false, z₀, ite_true]; ring

private lemma randicFactor_mulVec_randicVecs {m : ℕ} (hm : 2 ≤ m) :
    let p : Fin m → ℝ := fun i ↦ if i.val = 0 then Real.sqrt ((m : ℝ) / ((m : ℝ) - 1)) else 1
    let q : Fin m → ℝ :=
      fun i ↦ if i.val = 0 then -((m : ℝ) - 1) * Real.sqrt (((m : ℝ) - 1) / (m : ℝ)) else 1
    (p ≠ 0 ∧ shadowTwistTwoRandicFactor m *ᵥ p = (1 : ℝ) • p) ∧
    (q ≠ 0 ∧ shadowTwistTwoRandicFactor m *ᵥ q = (-(1 / ((m : ℝ) * ((m : ℝ) - 1)))) • q) := by
  intro p q
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < m))
  have hprod := Real.sqrt_mul hm_pos.le ((m : ℝ) - 1)
  have hdiv1 := Real.sqrt_div hm_pos.le ((m : ℝ) - 1)
  have hdiv2 := Real.sqrt_div hm1_pos.le (m : ℝ)
  have hsm := Real.sq_sqrt hm_pos.le; have hsm1 := Real.sq_sqrt hm1_pos.le
  have hsm_ne := (Real.sqrt_pos.mpr hm_pos).ne'; have hsm1_ne := (Real.sqrt_pos.mpr hm1_pos).ne'
  have hp_tail : ∀ i : Fin m, i.val ≠ 0 → p i = 1 := fun i hi ↦ by simp [p, hi]
  have hq_tail : ∀ i : Fin m, i.val ≠ 0 → q i = 1 := fun i hi ↦ by simp [q, hi]
  refine ⟨⟨finVec_ne_zero_of_tail_eq_one hm p hp_tail, funext fun i ↦ ?_⟩,
      ⟨finVec_ne_zero_of_tail_eq_one hm q hq_tail, funext fun i ↦ ?_⟩⟩
  · rw [randicFactor_mulVec_apply hm p i, sum_erase_zero_of_tail_eq_one hm p hp_tail, one_smul]
    by_cases hi : i.val = 0 <;> simp only [hi, ↓reduceIte, p, hprod, hdiv1] <;>
      field_simp <;> nlinarith
  · rw [randicFactor_mulVec_apply hm q i, sum_erase_zero_of_tail_eq_one hm q hq_tail,
      Pi.smul_apply, smul_eq_mul]
    by_cases hi : i.val = 0 <;> simp only [hi, ↓reduceIte, q, hprod, hdiv2, mul_one] <;>
      field_simp <;> nlinarith

/-- Characteristic root multiset of `shadowTwistTwoRandicFactor m` for `2 ≤ m`. -/
theorem roots_charpoly_shadowTwistTwoRandicFactor {m : ℕ} (hm : 2 ≤ m) :
    (shadowTwistTwoRandicFactor m).charpoly.roots =
      ({(1 : ℝ), -(1 / ((m : ℝ) * ((m : ℝ) - 1)))} : Multiset ℝ) +
        Multiset.replicate (m - 2) (-(1 / ((m : ℝ) - 1))) := by
  let z₀ : Fin m := ⟨0, by omega⟩
  obtain ⟨⟨hp0, hp⟩, ⟨hq0, hq⟩⟩ := randicFactor_mulVec_randicVecs hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < m))
  have h23 : -(1 / ((m : ℝ) * ((m : ℝ) - 1))) ≠ -(1 / ((m : ℝ) - 1)) := by
    have := one_div_lt_one_div_of_lt hm1_pos
      (by nlinarith : (m : ℝ) - 1 < (m : ℝ) * ((m : ℝ) - 1))
    linarith
  refine roots_charpoly_of_two_vecs_zeroSum hm (isHermitian_shadowTwistTwoRandicFactor m)
    (by linarith [div_pos one_pos (mul_pos hm_pos hm1_pos)])
    (by linarith [div_pos one_pos hm1_pos]) h23 hp0 hp hq0 hq fun v hv ↦ ?_
  have hv0 : v z₀ = 0 := hv.1 z₀ (Finset.notMem_erase z₀ Finset.univ)
  ext i; rw [randicFactor_mulVec_apply hm v i, hv0, hv.2, Pi.smul_apply, smul_eq_mul]
  by_cases hi : i.val = 0
  · have hiz : i = z₀ := Fin.ext hi; simp [hiz, hv0]
  · simp only [hi, ↓reduceIte, mul_zero, zero_add, zero_sub]; ring

private lemma map_product_mul_two_add_replicate (a b c : ℝ) (k : ℕ) (S : Multiset ℝ) :
    ((({a, b} + Multiset.replicate k c) ×ˢ S).map fun p : ℝ × ℝ ↦ p.1 * p.2) =
      S.map (a * ·) + S.map (b * ·) + k • S.map (c * ·) := by
  rw [Multiset.add_product, Multiset.map_add, show ({a, b} : Multiset ℝ) = a ::ₘ b ::ₘ 0 from rfl,
    Multiset.cons_product, Multiset.cons_product, Multiset.zero_product, Multiset.add_zero,
    Multiset.map_add, Multiset.map_map, Multiset.map_map]
  congr 1; induction k with
  | zero => simp
  | succ n ih =>
    rw [Multiset.replicate_succ, Multiset.cons_product, Multiset.map_add, Multiset.map_map, ih,
      add_nsmul, one_nsmul, add_comm]; rfl

private lemma charpolyEnergy_two_add_replicate {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} {a b c : ℝ} (k : ℕ)
    (hr : M.charpoly.roots = ({a, b} : Multiset ℝ) + Multiset.replicate k c) :
    M.charpolyEnergy = |a| + |b| + (k : ℝ) * |c| := by
  rw [Matrix.charpolyEnergy_def, hr]; simp [Multiset.insert_eq_cons, add_assoc]

/-- **Theorem 4.3 (spectrum multiset, valid for `2 ≤ m`)**: the adjacency spectrum of `F_2^m(G)`
consists of `α₊ • λ`, `α₋ • λ`, and `m - 2` copies of `-λ` for each `λ ∈ G.spectrumMultiset`. -/
theorem spectrumMultiset_shadowTwistTwo {V : Type*} [Fintype V] [DecidableEq V]
    {m : ℕ} (hm : 2 ≤ m) (G : SimpleGraph V) [DecidableRel G.Adj] :
    (shadowTwistTwo m G).spectrumMultiset =
      G.spectrumMultiset.map (shadowTwistTwoAlphaPos m * ·) +
        G.spectrumMultiset.map (shadowTwistTwoAlphaNeg m * ·) +
        (m - 2) • G.spectrumMultiset.map (- ·) := by
  rw [SimpleGraph.spectrumMultiset_def, adjMatrix_shadowTwistTwo,
    (isHermitian_shadowTwistTwoBaseMatrix m).roots_charpoly_kronecker
      G.isHermitian_adjMatrix_real, roots_charpoly_shadowTwistTwoBaseMatrix hm,
    ← SimpleGraph.spectrumMultiset_def, map_product_mul_two_add_replicate]
  congr 1; congr 1; ext x; simp

/-- **Theorem 4.3 (adjacency energy, valid for `2 ≤ m`)**:
`ε(F_2^m(G)) = (m - 2 + √(m² - 2m + 5)) * ε(G)`. -/
theorem thm_4_3_energy_shadowTwistTwo {V : Type*} [Fintype V] [DecidableEq V]
    {m : ℕ} (hm : 2 ≤ m) (G : SimpleGraph V) [DecidableRel G.Adj] :
    (shadowTwistTwo m G).energy =
      ((m : ℝ) - 2 + Real.sqrt ((m : ℝ) ^ 2 - 2 * m + 5)) * G.energy := by
  have hE : (shadowTwistTwoBaseMatrix m ℝ).charpolyEnergy =
      (m : ℝ) - 2 + Real.sqrt ((m : ℝ) ^ 2 - 2 * m + 5) := by
    rw [charpolyEnergy_two_add_replicate _ (roots_charpoly_shadowTwistTwoBaseMatrix hm),
      abs_of_pos (shadowTwistTwoAlphaPos_pos m), abs_of_neg (shadowTwistTwoAlphaNeg_neg m),
      abs_neg, abs_one, mul_one, Nat.cast_sub hm, Nat.cast_ofNat]
    linarith [shadowTwistTwoAlphaPos_sub_neg m]
  rw [SimpleGraph.energy_eq_charpolyEnergy, adjMatrix_shadowTwistTwo,
    (isHermitian_shadowTwistTwoBaseMatrix m).charpolyEnergy_kronecker
      G.isHermitian_adjMatrix_real, hE, ← SimpleGraph.energy_eq_charpolyEnergy]

/-- **Theorem 4.4 (Randić spectrum multiset, valid for `2 ≤ m`)**: the Randić spectrum of
`F_2^m(G)` consists of `ρ`, `-(1 / (m(m - 1))) * ρ`, and `m - 2` copies of `-(1 / (m - 1)) * ρ`
for each `ρ ∈ randicSpectrumMultiset G`. -/
theorem randicSpectrumMultiset_shadowTwistTwo {V : Type*} [Fintype V] [DecidableEq V]
    {m : ℕ} (hm : 2 ≤ m) (G : SimpleGraph V) [DecidableRel G.Adj] :
    randicSpectrumMultiset (shadowTwistTwo m G) =
      randicSpectrumMultiset G +
        (randicSpectrumMultiset G).map (-(1 / ((m : ℝ) * ((m : ℝ) - 1))) * ·) +
        (m - 2) • (randicSpectrumMultiset G).map (-(1 / ((m : ℝ) - 1)) * ·) := by
  rw [randicSpectrumMultiset_def, randicMatrix_shadowTwistTwo hm,
    (isHermitian_shadowTwistTwoRandicFactor m).roots_charpoly_kronecker
      (isHermitian_randicMatrix G), roots_charpoly_shadowTwistTwoRandicFactor hm,
    ← randicSpectrumMultiset_def, map_product_mul_two_add_replicate]
  simp

/-- **Theorem 4.4 (Randić energy, valid for `2 ≤ m`)**:
`ε_R(F_2^m(G)) = ε_R(G) + ((m - 1) * ε_R(G)) / m`. -/
theorem thm_4_4_randicEnergy_shadowTwistTwo {V : Type*} [Fintype V] [DecidableEq V]
    {m : ℕ} (hm : 2 ≤ m) (G : SimpleGraph V) [DecidableRel G.Adj] :
    randicEnergy (shadowTwistTwo m G) =
      randicEnergy G + ((m : ℝ) - 1) * randicEnergy G / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < m))
  have hE : (shadowTwistTwoRandicFactor m).charpolyEnergy = 1 + ((m : ℝ) - 1) / (m : ℝ) := by
    rw [charpolyEnergy_two_add_replicate _ (roots_charpoly_shadowTwistTwoRandicFactor hm),
      abs_one, abs_neg, abs_of_pos (div_pos one_pos (mul_pos hm_pos hm1_pos)),
      abs_neg, abs_of_pos (div_pos one_pos hm1_pos), Nat.cast_sub hm, Nat.cast_ofNat]
    field_simp; ring
  rw [randicEnergy_eq_charpolyEnergy, randicMatrix_shadowTwistTwo hm,
    (isHermitian_shadowTwistTwoRandicFactor m).charpolyEnergy_kronecker
      (isHermitian_randicMatrix G), hE, ← randicEnergy_eq_charpolyEnergy]
  ring

/-- For `2 ≤ m`, `F_2^m(G)` is nonsingular if and only if `G` is nonsingular. -/
theorem isNonsingular_shadowTwistTwo_iff {V : Type*} [Fintype V] [DecidableEq V]
    {m : ℕ} (hm : 2 ≤ m) (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsNonsingular (shadowTwistTwo m G) ↔ IsNonsingular G := by
  rw [isNonsingular_iff_zero_notMem, isNonsingular_iff_zero_notMem,
    spectrumMultiset_shadowTwistTwo hm G]
  have hp := (shadowTwistTwoAlphaPos_pos m).ne'; have hn := (shadowTwistTwoAlphaNeg_neg m).ne
  simp only [Multiset.mem_add, Multiset.mem_map, Multiset.mem_nsmul, not_or, not_exists, not_and]
  exact ⟨fun ⟨⟨h1, _⟩, _⟩ h0 ↦ h1 0 h0 (mul_zero _), fun h0 ↦
    ⟨⟨fun _ hx h ↦ h0 ((mul_eq_zero.mp h).resolve_left hp ▸ hx),
      fun _ hx h ↦ h0 ((mul_eq_zero.mp h).resolve_left hn ▸ hx)⟩,
    fun _ x hx hneg ↦ h0 ((by linarith : x = 0) ▸ hx)⟩⟩

end EigenvaluesAndSpectra

end Papers.arxiv_2105_06819
