module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marston Conder, Jeroen Schillewaert,
   Gabriel Verret, "Parameters for certain locally-regular graphs", arXiv:2112.00276 (v1),
   https://arxiv.org/abs/2112.00276. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2112_00276.SymmetricSporadic

/-!
# Abelian Cayley Complement Sporadic `(15, 8)`-Regular Graph

This module formalizes the sporadic arc-transitive construction of a `(15, 8)`-regular simple graph
of order `24` as the complement of an `8`-valent Cayley graph on `C_2 × C_{12}` from Conder,
Schillewaert, and Verret, *Parameters for certain locally-regular graphs* (`arXiv:2112.00276v1`),
proved under standard Lean axioms.

For generators `a, b` of orders `2` and `12` of `C_2 × C_{12}` (modeled concretely on `c2ProdC12`
and transferred to any group `D` isomorphic to `c2ProdC12`), the Cayley graph on the generating set
`{a, b^3, b^4, b^6, a * b^4}` is `8`-regular and isomorphic via an explicit Chinese Remainder
Theorem bijection to the Cartesian product `completeGraph (Fin 6) □ completeGraph (Fin 4)`. Its
complement `c2c12SporadicGraph` is isomorphic to
`(completeGraph (Fin 6)).tensorProd (completeGraph (Fin 4))`, connected, arc-transitive,
`(15, 8)`-regular, and has full automorphism group isomorphic to
`Equiv.Perm (Fin 6) × Equiv.Perm (Fin 4)` of order `17280`.

## Main declarations

- `Papers.arxiv_2112_00276.c2ProdC12`, `Papers.arxiv_2112_00276.c2Gen`,
  `Papers.arxiv_2112_00276.c12Gen`, `Papers.arxiv_2112_00276.cayleyEightGenSet`,
  `Papers.arxiv_2112_00276.c2c12SporadicGraph`: canonical group `C_2 × C_{12}`, generators of
  orders `2` and `12`, `5`-element generating set, and complement Cayley graph.
- `Papers.arxiv_2112_00276.mulCayleyEightIsoBoxProd`,
  `Papers.arxiv_2112_00276.isRegularOfDegree_mulCayley_cayleyEightGenSet`,
  `Papers.arxiv_2112_00276.c2c12SporadicIsoTensorProd`: explicit Chinese Remainder Theorem graph
  isomorphisms to `K_6 □ K_4` and `K_6 × K_4`, and `8`-regularity of the Cayley graph.
- `Papers.arxiv_2112_00276.connected_c2c12SporadicGraph`,
  `Papers.arxiv_2112_00276.isKTRegular_c2c12SporadicGraph`,
  `Papers.arxiv_2112_00276.existsKTRegular_fifteen_eight`,
  `Papers.arxiv_2112_00276.isArcTransitive_c2c12SporadicGraph`,
  `Papers.arxiv_2112_00276.isVertexTransitive_c2c12SporadicGraph`: connectivity,
  `(15, 8)`-regularity, and arc- and vertex-transitivity.
- `Papers.arxiv_2112_00276.c2c12SporadicAutMulEquiv`,
  `Papers.arxiv_2112_00276.card_aut_c2c12SporadicGraph`,
  `Papers.arxiv_2112_00276.mulEquivC2ProdC12OfGenerators`,
  `Papers.arxiv_2112_00276.c2c12CayleyCompl_properties_of_mulEquiv`: full automorphism group of
  order `17280` and general group-isomorphic transfer theorem.

## Source correspondence

`main.tex` (Section 5, ):
-  (lines 403--407): `c2ProdC12`, `c2Gen`, `c12Gen`, `cayleyEightGenSet`,
  `c2c12SporadicGraph`, `isRegularOfDegree_mulCayley_cayleyEightGenSet`,
  `mulCayleyEightIsoBoxProd`, `c2c12SporadicIsoTensorProd`, `connected_c2c12SporadicGraph`,
  `isArcTransitive_c2c12SporadicGraph`, `isKTRegular_c2c12SporadicGraph`,
  `existsKTRegular_fifteen_eight`, `c2c12SporadicAutMulEquiv`, `card_aut_c2c12SporadicGraph`,
  `mulEquivC2ProdC12OfGenerators`, `c2c12CayleyCompl_properties_of_mulEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_00276

open SimpleGraph

/-! ### Complement of the `8`-Valent Cayley Graph on `C_2 × C_{12}` -/

section C2C12SporadicGraph

/-- Multiplicative group `C_2 × C_{12}`, modeled on `Multiplicative (ZMod 2 × ZMod 12)`. -/
abbrev c2ProdC12 : Type := Multiplicative (ZMod 2 × ZMod 12)

/-- Order-`2` generator `(1, 0)` of `c2ProdC12`. -/
def c2Gen : c2ProdC12 := Multiplicative.ofAdd (1, 0)

/-- Order-`12` generator `(0, 1)` of `c2ProdC12`. -/
def c12Gen : c2ProdC12 := Multiplicative.ofAdd (0, 1)

/-- Definitional unfolding of `c2Gen`. -/
theorem c2Gen_def : c2Gen = Multiplicative.ofAdd (1, 0) := rfl
/-- Definitional unfolding of `c12Gen`. -/
theorem c12Gen_def : c12Gen = Multiplicative.ofAdd (0, 1) := rfl

/-- `c2ProdC12` has `24` elements. -/
theorem card_c2ProdC12 : Fintype.card c2ProdC12 = 24 := by decide

/-- `c2Gen` has order `2`. -/
theorem orderOf_c2Gen : orderOf c2Gen = 2 := orderOf_eq_prime (by decide) (by decide)

/-- `c12Gen` has order `12`. -/
theorem orderOf_c12Gen : orderOf c12Gen = 12 := by
  have hlt : ∀ k : Fin 12, k.1 ≠ 0 → c12Gen ^ k.1 ≠ 1 := by decide
  exact (orderOf_eq_iff (by omega)).mpr
    ⟨by decide, fun m hm1 hm0 ↦ hlt ⟨m, hm1⟩ (Nat.pos_iff_ne_zero.mp hm0)⟩

/-- `c2Gen` and `c12Gen` generate `c2ProdC12`. -/
theorem closure_c2Gen_c12Gen : Subgroup.closure ({c2Gen, c12Gen} : Set c2ProdC12) = ⊤ := by
  rw [eq_top_iff]; intro g _
  obtain ⟨⟨x, y⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
  have hdecomp : Multiplicative.ofAdd (x, y) = c2Gen ^ x.val * c12Gen ^ y.val := by
    apply Multiplicative.toAdd.injective; simp [c2Gen, c12Gen, toAdd_mul, toAdd_pow]
  rw [hdecomp]
  exact Subgroup.mul_mem _
    (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)
    (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)

/-- The `5`-element Cayley generating set `{a, b^3, b^4, b^6, a * b^4}` in `c2ProdC12`. -/
def cayleyEightGenSet : Set c2ProdC12 :=
  {c2Gen, c12Gen ^ 3, c12Gen ^ 4, c12Gen ^ 6, c2Gen * c12Gen ^ 4}

/-- Definitional unfolding of `cayleyEightGenSet`. -/
theorem cayleyEightGenSet_def :
    cayleyEightGenSet = {c2Gen, c12Gen ^ 3, c12Gen ^ 4, c12Gen ^ 6, c2Gen * c12Gen ^ 4} := rfl

/-- Explicit `Finset` form of `cayleyEightGenSet`. -/
def cayleyEightGenFinset : Finset c2ProdC12 :=
  {c2Gen, c12Gen ^ 3, c12Gen ^ 4, c12Gen ^ 6, c2Gen * c12Gen ^ 4}

@[simp]
theorem coe_cayleyEightGenFinset :
    (cayleyEightGenFinset : Set c2ProdC12) = cayleyEightGenSet := by
  simp [cayleyEightGenFinset, cayleyEightGenSet]

/-- Decidable membership in `cayleyEightGenSet`. -/
instance instDecidablePredMemCayleyEightGenSet : DecidablePred (· ∈ cayleyEightGenSet) :=
  fun g ↦ decidable_of_iff (g ∈ cayleyEightGenFinset)
    (Finset.mem_coe.symm.trans (Set.ext_iff.mp coe_cayleyEightGenFinset g))

/-- Complement of the `8`-valent Cayley graph on `c2ProdC12`. -/
def c2c12SporadicGraph : SimpleGraph c2ProdC12 :=
  (SimpleGraph.mulCayley cayleyEightGenSet)ᶜ

/-- Definitional unfolding of `c2c12SporadicGraph`. -/
theorem c2c12SporadicGraph_def :
    c2c12SporadicGraph = (SimpleGraph.mulCayley cayleyEightGenSet)ᶜ := rfl

/-- Explicit Chinese Remainder Theorem bijection `c2ProdC12 ≃ Fin 6 × Fin 4`. -/
def c2ProdC12EquivFin6ProdFin4 : c2ProdC12 ≃ Fin 6 × Fin 4 where
  toFun g :=
    let p := Multiplicative.toAdd g
    (⟨3 * p.1.val + p.2.val % 3, by
        have hx : p.1.val < 2 := p.1.val_lt
        have hy : p.2.val % 3 < 3 := Nat.mod_lt _ (by omega)
        omega⟩,
      ⟨p.2.val % 4, by exact Nat.mod_lt _ (by omega)⟩)
  invFun ij :=
    Multiplicative.ofAdd
      (((ij.1.val / 3 : ℕ) : ZMod 2),
        (((4 * (ij.1.val % 3) + 9 * ij.2.val) % 12 : ℕ) : ZMod 12))
  left_inv g := by
    obtain ⟨⟨x, y⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
    apply Multiplicative.toAdd.injective
    have hx : x.val < 2 := x.val_lt
    have hy : y.val < 12 := y.val_lt
    ext <;> apply ZMod.val_injective <;> simp only [toAdd_ofAdd, ZMod.val_natCast] <;> omega
  right_inv := fun ⟨i, j⟩ ↦ by
    have hi : i.val < 6 := i.isLt
    have hj : j.val < 4 := j.isLt
    have hx_lt : i.val / 3 < 2 := by omega
    have hy_lt : (4 * (i.val % 3) + 9 * j.val) % 12 < 12 := Nat.mod_lt _ (by omega)
    ext
    · simp only [toAdd_ofAdd, ZMod.val_natCast, Nat.mod_eq_of_lt hx_lt, Nat.mod_eq_of_lt hy_lt]
      omega
    · simp only [toAdd_ofAdd, ZMod.val_natCast, Nat.mod_eq_of_lt hy_lt]; omega

private lemma mulCayleyEight_diff_iff (d : c2ProdC12) :
    (d ≠ 1 ∧ (d ∈ cayleyEightGenFinset ∨ d⁻¹ ∈ cayleyEightGenFinset)) ↔
      let p := Multiplicative.toAdd d
      ((p.1 ≠ 0 ∨ p.2.val % 3 ≠ 0) ∧ p.2.val % 4 = 0) ∨
        (p.2.val % 4 ≠ 0 ∧ p.1 = 0 ∧ p.2.val % 3 = 0) := by revert d; decide

/-- Explicit CRT graph isomorphism between `SimpleGraph.mulCayley cayleyEightGenSet` and
`completeGraph (Fin 6) □ completeGraph (Fin 4)`. -/
def mulCayleyEightIsoBoxProd :
    SimpleGraph.mulCayley cayleyEightGenSet ≃g
      completeGraph (Fin 6) □ completeGraph (Fin 4) where
  toEquiv := c2ProdC12EquivFin6ProdFin4
  map_rel_iff' := by
    intro u v
    rw [SimpleGraph.mulCayley_adj]
    have hd_ne : u ≠ v ↔ u⁻¹ * v ≠ 1 := by rw [ne_eq, ne_eq, inv_mul_eq_one]
    have hd_inv : (v⁻¹ * u ∈ cayleyEightGenSet) ↔ (u⁻¹ * v)⁻¹ ∈ cayleyEightGenSet := by
      rw [mul_inv_rev, inv_inv]
    rw [hd_ne, hd_inv, ← coe_cayleyEightGenFinset]; simp only [Finset.mem_coe]
    rw [mulCayleyEight_diff_iff (u⁻¹ * v)]
    obtain ⟨⟨x₁, y₁⟩, rfl⟩ := Multiplicative.ofAdd.surjective u
    obtain ⟨⟨x₂, y₂⟩, rfl⟩ := Multiplicative.ofAdd.surjective v
    have hdx_eq : (Multiplicative.toAdd
        ((Multiplicative.ofAdd (x₁, y₁))⁻¹ * Multiplicative.ofAdd (x₂, y₂))).1 = x₂ - x₁ := by
      simp [toAdd_mul, toAdd_inv, sub_eq_neg_add, add_comm]
    have hdy_eq : (Multiplicative.toAdd
        ((Multiplicative.ofAdd (x₁, y₁))⁻¹ * Multiplicative.ofAdd (x₂, y₂))).2 = y₂ - y₁ := by
      simp [toAdd_mul, toAdd_inv, sub_eq_neg_add, add_comm]
    have hdx_zero : ∀ a b : ZMod 2, (b - a = 0) ↔ a.val = b.val := by decide
    have hmod3 : ∀ a b : ZMod 12, (b - a).val % 3 = 0 ↔ a.val % 3 = b.val % 3 := by decide
    have hmod4 : ∀ a b : ZMod 12, (b - a).val % 4 = 0 ↔ a.val % 4 = b.val % 4 := by decide
    have hfst_eq : (c2ProdC12EquivFin6ProdFin4 (Multiplicative.ofAdd (x₁, y₁))).1 =
        (c2ProdC12EquivFin6ProdFin4 (Multiplicative.ofAdd (x₂, y₂))).1 ↔
          x₁.val = x₂.val ∧ y₁.val % 3 = y₂.val % 3 := by
      simp only [c2ProdC12EquivFin6ProdFin4, Equiv.coe_fn_mk, toAdd_ofAdd, Fin.ext_iff]; omega
    have hsnd_eq : (c2ProdC12EquivFin6ProdFin4 (Multiplicative.ofAdd (x₁, y₁))).2 =
        (c2ProdC12EquivFin6ProdFin4 (Multiplicative.ofAdd (x₂, y₂))).2 ↔
          y₁.val % 4 = y₂.val % 4 := by simp [c2ProdC12EquivFin6ProdFin4, Fin.ext_iff]
    simp only [boxProd_adj, top_adj, ne_eq, hfst_eq, hsnd_eq, hdx_eq, hdy_eq,
      ← not_and_or, hdx_zero, hmod3, hmod4]

/-- The Cayley graph `SimpleGraph.mulCayley cayleyEightGenSet` is `8`-regular. -/
theorem isRegularOfDegree_mulCayley_cayleyEightGenSet :
    (SimpleGraph.mulCayley cayleyEightGenSet).IsRegularOfDegree 8 := by
  have hK6 : IsKTRegular (completeGraph (Fin 6)) 5 4 := isKTRegular_completeGraph_fin (by omega)
  have hK4 : IsKTRegular (completeGraph (Fin 4)) 3 2 := isKTRegular_completeGraph_fin (by omega)
  have hbox : IsValencyRegular (completeGraph (Fin 6) □ completeGraph (Fin 4)) 8 := by
    intro p; rw [neighborSet_boxProd]
    have hA : ((completeGraph (Fin 6)).neighborSet p.1 ×ˢ ({p.2} : Set (Fin 4))).Finite :=
      Set.toFinite _
    have hB : (({p.1} : Set (Fin 6)) ×ˢ (completeGraph (Fin 4)).neighborSet p.2).Finite :=
      Set.toFinite _
    have hdisj : Disjoint ((completeGraph (Fin 6)).neighborSet p.1 ×ˢ ({p.2} : Set (Fin 4)))
        (({p.1} : Set (Fin 6)) ×ˢ (completeGraph (Fin 4)).neighborSet p.2) := by
      rw [Set.disjoint_left]; rintro ⟨i, j⟩ ⟨hi, _⟩ ⟨hp1 : i = p.1, _⟩
      exact (completeGraph (Fin 6)).loopless.irrefl p.1 (hp1 ▸ hi)
    refine ⟨hA.union hB, ?_⟩
    rw [Set.ncard_union_eq hdisj hA hB, Set.ncard_prod, Set.ncard_prod, Set.ncard_singleton,
      Set.ncard_singleton, hK6.isValencyRegular.ncard_neighborSet p.1,
      hK4.isValencyRegular.ncard_neighborSet p.2]
  exact isValencyRegular_iff_isRegularOfDegree.mp
    ((Iso.isValencyRegular_iff mulCayleyEightIsoBoxProd).mpr hbox)

/-- Explicit CRT graph isomorphism between `c2c12SporadicGraph` and
`(completeGraph (Fin 6)).tensorProd (completeGraph (Fin 4))`. -/
def c2c12SporadicIsoTensorProd :
    c2c12SporadicGraph ≃g (completeGraph (Fin 6)).tensorProd (completeGraph (Fin 4)) where
  toEquiv := c2ProdC12EquivFin6ProdFin4
  map_rel_iff' := by
    intro u v
    rw [← compl_completeGraph_boxProd_completeGraph (Fin 6) (Fin 4), c2c12SporadicGraph_def]
    change (completeGraph (Fin 6) □ completeGraph (Fin 4))ᶜ.Adj
        (mulCayleyEightIsoBoxProd u) (mulCayleyEightIsoBoxProd v) ↔
      (SimpleGraph.mulCayley cayleyEightGenSet)ᶜ.Adj u v
    rw [compl_adj, compl_adj]
    exact and_congr mulCayleyEightIsoBoxProd.injective.ne_iff
      (not_congr mulCayleyEightIsoBoxProd.map_adj_iff)

/-- `c2c12SporadicGraph` is connected. -/
theorem connected_c2c12SporadicGraph : c2c12SporadicGraph.Connected := by
  have h6 : ∀ a b : Fin 6, ∃ c : Fin 6, a ≠ c ∧ c ≠ b := by decide
  have h4 : ∀ a b : Fin 4, ∃ c : Fin 4, a ≠ c ∧ c ≠ b := by decide
  have hT : ((completeGraph (Fin 6)).tensorProd (completeGraph (Fin 4))).Connected := by
    refine ⟨fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ↦ ?_⟩
    obtain ⟨i₃, hi₁, hi₂⟩ := h6 i₁ i₂
    obtain ⟨j₃, hj₁, hj₂⟩ := h4 j₁ j₂
    have hadj₁ : ((completeGraph (Fin 6)).tensorProd (completeGraph (Fin 4))).Adj
        (i₁, j₁) (i₃, j₃) := ⟨hi₁, hj₁⟩
    have hadj₂ : ((completeGraph (Fin 6)).tensorProd (completeGraph (Fin 4))).Adj
        (i₃, j₃) (i₂, j₂) := ⟨hi₂, hj₂⟩
    exact hadj₁.reachable.trans hadj₂.reachable
  refine ⟨fun u v ↦ ?_⟩
  have hr := hT.preconnected (c2c12SporadicIsoTensorProd u) (c2c12SporadicIsoTensorProd v)
  simpa using hr.map c2c12SporadicIsoTensorProd.symm.toHom

/-- `c2c12SporadicGraph` is `(15, 8)`-regular. -/
theorem isKTRegular_c2c12SporadicGraph : IsKTRegular c2c12SporadicGraph 15 8 := by
  have h6 : IsKTRegular (completeGraph (Fin 6)) 5 4 := isKTRegular_completeGraph_fin (by omega)
  have h4 : IsKTRegular (completeGraph (Fin 4)) 3 2 := isKTRegular_completeGraph_fin (by omega)
  exact (Iso.isKTRegular_iff c2c12SporadicIsoTensorProd).mpr (by simpa using h6.tensorProd h4)

/-- Existence of a `(15, 8)`-regular simple graph. -/
theorem existsKTRegular_fifteen_eight : ExistsKTRegular 15 8 :=
  ExistsKTRegular.of_isKTRegular isKTRegular_c2c12SporadicGraph

private lemma exists_perm_apply_eq_of_ne {α : Type*} {a₁ a₂ b₁ b₂ : α}
    (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) :
    ∃ σ : Equiv.Perm α, σ a₁ = b₁ ∧ σ a₂ = b₂ := by
  classical
  let σ₁ : Equiv.Perm α := Equiv.swap a₁ b₁
  have h1 : σ₁ a₁ = b₁ := Equiv.swap_apply_left a₁ b₁
  have hne : σ₁ a₂ ≠ b₁ := h1 ▸ σ₁.injective.ne ha.symm
  let σ₂ : Equiv.Perm α := Equiv.swap (σ₁ a₂) b₂
  exact ⟨σ₂ * σ₁, by simp [σ₂, h1, Equiv.swap_apply_of_ne_of_ne hne.symm hb], by simp [σ₂]⟩

/-- `c2c12SporadicGraph` is arc-transitive. -/
theorem isArcTransitive_c2c12SporadicGraph : IsArcTransitive c2c12SporadicGraph := by
  rw [Iso.isArcTransitive_iff c2c12SporadicIsoTensorProd, isArcTransitive_iff]
  rintro ⟨i₁, j₁⟩ ⟨i₁', j₁'⟩ ⟨i₂, j₂⟩ ⟨i₂', j₂'⟩ ⟨hi₁, hj₁⟩ ⟨hi₂, hj₂⟩
  obtain ⟨σ, hσ₁, hσ₂⟩ := exists_perm_apply_eq_of_ne hi₁ hi₂
  obtain ⟨τ, hτ₁, hτ₂⟩ := exists_perm_apply_eq_of_ne hj₁ hj₂
  exact ⟨Iso.tensorProdCongr (Iso.completeGraph σ) (Iso.completeGraph τ),
    Prod.ext hσ₁ hτ₁, Prod.ext hσ₂ hτ₂⟩

/-- `c2c12SporadicGraph` is vertex-transitive. -/
theorem isVertexTransitive_c2c12SporadicGraph : c2c12SporadicGraph.IsVertexTransitive :=
  isArcTransitive_c2c12SporadicGraph.isVertexTransitive connected_c2c12SporadicGraph

/-- Rook's graph `completeGraph (Fin 6) □ completeGraph (Fin 4)`. -/
abbrev rook64Graph : SimpleGraph (Fin 6 × Fin 4) :=
  completeGraph (Fin 6) □ completeGraph (Fin 4)

private lemma ncard_commonNeighbors_rook64_row {i₁ i₂ : Fin 6} (hi : i₁ ≠ i₂) (j : Fin 4) :
    (rook64Graph.commonNeighbors (i₁, j) (i₂, j)).ncard = 4 := by
  have hcn : rook64Graph.commonNeighbors (i₁, j) (i₂, j) =
      (completeGraph (Fin 6)).commonNeighbors i₁ i₂ ×ˢ {j} := by
    ext ⟨u, w⟩
    simp only [rook64Graph, mem_commonNeighbors, boxProd_adj, top_adj, Set.mem_prod,
      Set.mem_singleton_iff]
    refine ⟨?_, fun ⟨⟨hu1, hu2⟩, hw⟩ ↦ hw ▸ ⟨Or.inl ⟨hu1, rfl⟩, Or.inl ⟨hu2, rfl⟩⟩⟩
    rintro ⟨⟨hu1, h1⟩ | ⟨hw1, _⟩, ⟨hu2, _⟩ | ⟨hw2, h2⟩⟩
    · exact ⟨⟨hu1, hu2⟩, h1.symm⟩
    · omega
    · omega
    · omega
  rw [hcn, Set.ncard_prod, Set.ncard_singleton, mul_one, ← Set.fintypeCard_eq_ncard,
    card_commonNeighbors_top hi, Fintype.card_fin]

private lemma ncard_commonNeighbors_rook64_col (i : Fin 6) {j₁ j₂ : Fin 4} (hj : j₁ ≠ j₂) :
    (rook64Graph.commonNeighbors (i, j₁) (i, j₂)).ncard = 2 := by
  have hcn : rook64Graph.commonNeighbors (i, j₁) (i, j₂) =
      {i} ×ˢ (completeGraph (Fin 4)).commonNeighbors j₁ j₂ := by
    ext ⟨u, w⟩
    simp only [rook64Graph, mem_commonNeighbors, boxProd_adj, top_adj, Set.mem_prod,
      Set.mem_singleton_iff]
    refine ⟨?_, fun ⟨hu, hw1, hw2⟩ ↦ hu ▸ ⟨Or.inr ⟨hw1, rfl⟩, Or.inr ⟨hw2, rfl⟩⟩⟩
    rintro ⟨⟨hu1, h1⟩ | ⟨hw1, h1⟩, ⟨hu2, h2⟩ | ⟨hw2, h2⟩⟩
    · omega
    · omega
    · omega
    · exact ⟨h1.symm, hw1, hw2⟩
  rw [hcn, Set.ncard_prod, Set.ncard_singleton, one_mul, ← Set.fintypeCard_eq_ncard,
    card_commonNeighbors_top hj, Fintype.card_fin]

private lemma rook64_snd_eq_iff (p q : Fin 6 × Fin 4) :
    p.2 = q.2 ↔ p = q ∨ (rook64Graph.Adj p q ∧ (rook64Graph.commonNeighbors p q).ncard = 4) := by
  rcases p with ⟨i₁, j₁⟩; rcases q with ⟨i₂, j₂⟩
  refine ⟨fun hj ↦ ?_, ?_⟩
  · subst hj
    by_cases hi : i₁ = i₂
    · subst hi; exact Or.inl rfl
    · exact Or.inr ⟨Or.inl ⟨hi, rfl⟩, ncard_commonNeighbors_rook64_row hi j₁⟩
  · rintro (heq | ⟨⟨_, hj⟩ | ⟨hj, hi⟩, hcn⟩)
    · exact congrArg Prod.snd heq
    · exact hj
    · subst hi; rw [ncard_commonNeighbors_rook64_col i₁ hj] at hcn; omega

private lemma rook64_fst_eq_iff (p q : Fin 6 × Fin 4) :
    p.1 = q.1 ↔ p = q ∨ (rook64Graph.Adj p q ∧ (rook64Graph.commonNeighbors p q).ncard = 2) := by
  rcases p with ⟨i₁, j₁⟩; rcases q with ⟨i₂, j₂⟩
  refine ⟨fun hi ↦ ?_, ?_⟩
  · subst hi
    by_cases hj : j₁ = j₂
    · subst hj; exact Or.inl rfl
    · exact Or.inr ⟨Or.inr ⟨hj, rfl⟩, ncard_commonNeighbors_rook64_col i₁ hj⟩
  · rintro (heq | ⟨⟨hi, hj⟩ | ⟨_, hi⟩, hcn⟩)
    · exact congrArg Prod.fst heq
    · subst hj; rw [ncard_commonNeighbors_rook64_row hi j₁] at hcn; omega
    · exact hi

/-- Canonical product action homomorphism on `rook64Graph`. -/
def rook64AutHom : (Equiv.Perm (Fin 6) × Equiv.Perm (Fin 4)) →* (rook64Graph ≃g rook64Graph) where
  toFun := fun ⟨σ, τ⟩ ↦
    { toEquiv := σ.prodCongr τ
      map_rel_iff' := by
        intro p q; simp [rook64Graph, boxProd_adj, σ.injective.eq_iff, τ.injective.eq_iff] }
  map_one' := by ext ⟨i, j⟩ : 1; rfl
  map_mul' _ _ := by ext ⟨i, j⟩ : 1; rfl

private lemma bijective_rook64AutHom : Function.Bijective rook64AutHom := by
  refine ⟨?_, fun φ ↦ ?_⟩
  · rintro ⟨σ₁, τ₁⟩ ⟨σ₂, τ₂⟩ h
    apply Prod.ext
    · ext i : 1
      exact congrArg Prod.fst (congrArg (fun ψ : rook64Graph ≃g rook64Graph ↦ ψ (i, 0)) h)
    · ext j : 1
      exact congrArg Prod.snd (congrArg (fun ψ : rook64Graph ≃g rook64Graph ↦ ψ (0, j)) h)
  · have hfst_pres : ∀ (ψ : rook64Graph ≃g rook64Graph) (p q : Fin 6 × Fin 4),
        (ψ p).1 = (ψ q).1 ↔ p.1 = q.1 := fun ψ p q ↦ by
      rw [rook64_fst_eq_iff, rook64_fst_eq_iff, ψ.injective.eq_iff, ψ.map_adj_iff,
        Iso.ncard_commonNeighbors_eq ψ]
    have hsnd_pres : ∀ (ψ : rook64Graph ≃g rook64Graph) (p q : Fin 6 × Fin 4),
        (ψ p).2 = (ψ q).2 ↔ p.2 = q.2 := fun ψ p q ↦ by
      rw [rook64_snd_eq_iff, rook64_snd_eq_iff, ψ.injective.eq_iff, ψ.map_adj_iff,
        Iso.ncard_commonNeighbors_eq ψ]
    let σ : Equiv.Perm (Fin 6) :=
      { toFun := fun i ↦ (φ (i, 0)).1
        invFun := fun i ↦ (φ.symm (i, 0)).1
        left_inv := fun i ↦ by
          simpa using (hfst_pres φ.symm ((φ (i, 0)).1, 0) (φ (i, 0))).mpr rfl
        right_inv := fun i ↦ by
          simpa using (hfst_pres φ ((φ.symm (i, 0)).1, 0) (φ.symm (i, 0))).mpr rfl }
    let τ : Equiv.Perm (Fin 4) :=
      { toFun := fun j ↦ (φ (0, j)).2
        invFun := fun j ↦ (φ.symm (0, j)).2
        left_inv := fun j ↦ by
          simpa using (hsnd_pres φ.symm (0, (φ (0, j)).2) (φ (0, j))).mpr rfl
        right_inv := fun j ↦ by
          simpa using (hsnd_pres φ (0, (φ.symm (0, j)).2) (φ.symm (0, j))).mpr rfl }
    refine ⟨(σ, τ), ?_⟩
    ext ⟨i, j⟩ : 1
    exact Prod.ext ((hfst_pres φ (i, j) (i, 0)).mpr rfl).symm
      ((hsnd_pres φ (i, j) (0, j)).mpr rfl).symm

/-- Explicit group isomorphism `(Equiv.Perm (Fin 6) × Equiv.Perm (Fin 4)) ≃*
(c2c12SporadicGraph ≃g c2c12SporadicGraph)`. -/
noncomputable def c2c12SporadicAutMulEquiv :
    (Equiv.Perm (Fin 6) × Equiv.Perm (Fin 4)) ≃*
      (c2c12SporadicGraph ≃g c2c12SporadicGraph) :=
  (MulEquiv.ofBijective rook64AutHom (by exact bijective_rook64AutHom)).trans
    ((mulCayleyEightIsoBoxProd.symm.autCongr).trans
      (autComplMulEquiv (SimpleGraph.mulCayley cayleyEightGenSet)))

/-- The automorphism group of `c2c12SporadicGraph` has order `17280`. -/
theorem card_aut_c2c12SporadicGraph :
    Nat.card (c2c12SporadicGraph ≃g c2c12SporadicGraph) = 17280 := by
  rw [← Nat.card_congr c2c12SporadicAutMulEquiv.toEquiv, Nat.card_prod,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_perm,
    Fintype.card_fin, Fintype.card_fin]
  decide

private def mulCayleyIsoOfMulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (s : Set G₁) :
    SimpleGraph.mulCayley s ≃g SimpleGraph.mulCayley (e '' s) where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v
    change (SimpleGraph.mulCayley (e '' s)).Adj (e u) (e v) ↔ (SimpleGraph.mulCayley s).Adj u v
    rw [SimpleGraph.mulCayley_adj, SimpleGraph.mulCayley_adj]
    refine and_congr e.injective.ne_iff (or_congr ?_ ?_) <;>
      · rw [← map_inv, ← map_mul]
        exact ⟨fun ⟨x, hx, heq⟩ ↦ e.injective heq ▸ hx, fun h ↦ ⟨_, h, rfl⟩⟩

/-- Group homomorphism `c2ProdC12 →* D` sending `c2Gen` to `a` and `c12Gen` to `b` for commuting
elements `a, b` of orders `2` and `12`. -/
def homC2ProdC12OfGenerators {D : Type*} [Group D]
    {a b : D} (hcomm : Commute a b) (ha : orderOf a = 2) (hb : orderOf b = 12) :
    c2ProdC12 →* D where
  toFun g :=
    let p := Multiplicative.toAdd g
    a ^ p.1.val * b ^ p.2.val
  map_one' := by simp
  map_mul' := by
    intro g₁ g₂
    have ha2 : a ^ 2 = 1 := ha ▸ pow_orderOf_eq_one a
    have hb12 : b ^ 12 = 1 := hb ▸ pow_orderOf_eq_one b
    have hpow_a : ∀ m : ℕ, a ^ (m % 2) = a ^ m := fun m ↦ by
      conv_rhs => rw [← Nat.div_add_mod m 2]
      rw [pow_add, pow_mul, ha2, one_pow, one_mul]
    have hpow_b : ∀ m : ℕ, b ^ (m % 12) = b ^ m := fun m ↦ by
      conv_rhs => rw [← Nat.div_add_mod m 12]
      rw [pow_add, pow_mul, hb12, one_pow, one_mul]
    obtain ⟨⟨x₁, y₁⟩, rfl⟩ := Multiplicative.ofAdd.surjective g₁
    obtain ⟨⟨x₂, y₂⟩, rfl⟩ := Multiplicative.ofAdd.surjective g₂
    simp only [← ofAdd_add, toAdd_ofAdd, Prod.fst_add, Prod.snd_add, ZMod.val_add, hpow_a,
      hpow_b, pow_add]
    calc a ^ x₁.val * a ^ x₂.val * (b ^ y₁.val * b ^ y₂.val)
        = a ^ x₁.val * (a ^ x₂.val * b ^ y₁.val) * b ^ y₂.val := by simp [mul_assoc]
      _ = a ^ x₁.val * (b ^ y₁.val * a ^ x₂.val) * b ^ y₂.val := by
          rw [(hcomm.pow_pow x₂.val y₁.val).eq]
      _ = a ^ x₁.val * b ^ y₁.val * (a ^ x₂.val * b ^ y₂.val) := by simp [mul_assoc]

/-- Group isomorphism `c2ProdC12 ≃* D` sending `c2Gen` to `a` and `c12Gen` to `b` for commuting
generators `a, b` of orders `2` and `12` in a group `D` of order `24`. -/
noncomputable def mulEquivC2ProdC12OfGenerators {D : Type*} [Group D]
    {a b : D} (hcomm : Commute a b) (ha : orderOf a = 2) (hb : orderOf b = 12)
    (hgen : Subgroup.closure ({a, b} : Set D) = ⊤) (hcard : Nat.card D = 24) :
    c2ProdC12 ≃* D :=
  MulEquiv.ofBijective (homC2ProdC12OfGenerators hcomm ha hb) <| by
    have h1_2 : (1 : ZMod 2).val = 1 := by decide
    have h1_12 : (1 : ZMod 12).val = 1 := by decide
    let φ := homC2ProdC12OfGenerators hcomm ha hb
    have hsurj : Function.Surjective φ := fun d ↦ by
      have hd : d ∈ Subgroup.closure ({a, b} : Set D) := hgen.symm ▸ Subgroup.mem_top d
      refine (Subgroup.closure_le (K := φ.range)).mpr ?_ hd
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx'
      · exact ⟨c2Gen, by simp [φ, homC2ProdC12OfGenerators, c2Gen, h1_2]⟩
      · rw [Set.mem_singleton_iff.mp hx']
        exact ⟨c12Gen, by simp [φ, homC2ProdC12OfGenerators, c12Gen, h1_12]⟩
    have _ : Finite D := Nat.finite_of_card_ne_zero (by omega)
    let _ : Fintype D := Fintype.ofFinite D
    rw [Fintype.bijective_iff_surjective_and_card]
    exact ⟨hsurj, by rw [card_c2ProdC12, ← Nat.card_eq_fintype_card, hcard]⟩

@[simp]
theorem mulEquivC2ProdC12OfGenerators_c2Gen {D : Type*} [Group D]
    {a b : D} (hcomm : Commute a b) (ha : orderOf a = 2) (hb : orderOf b = 12)
    (hgen : Subgroup.closure ({a, b} : Set D) = ⊤) (hcard : Nat.card D = 24) :
    mulEquivC2ProdC12OfGenerators hcomm ha hb hgen hcard c2Gen = a := by
  have h1_2 : (1 : ZMod 2).val = 1 := by decide
  simp [mulEquivC2ProdC12OfGenerators, homC2ProdC12OfGenerators, c2Gen, h1_2]

@[simp]
theorem mulEquivC2ProdC12OfGenerators_c12Gen {D : Type*} [Group D]
    {a b : D} (hcomm : Commute a b) (ha : orderOf a = 2) (hb : orderOf b = 12)
    (hgen : Subgroup.closure ({a, b} : Set D) = ⊤) (hcard : Nat.card D = 24) :
    mulEquivC2ProdC12OfGenerators hcomm ha hb hgen hcard c12Gen = b := by
  have h1_12 : (1 : ZMod 12).val = 1 := by decide
  simp [mulEquivC2ProdC12OfGenerators, homC2ProdC12OfGenerators, c12Gen, h1_12]

/-- General group version for any group `D` isomorphic to `C_2 × C_{12}` and any generators `a, b`
of orders `2` and `12`: the Cayley graph on `{a, b^3, b^4, b^6, a * b^4}` is `8`-valent, and its
complement is connected, arc-transitive, `(15, 8)`-regular, with automorphism group of order
`17280`. -/
theorem c2c12CayleyCompl_properties_of_mulEquiv {D : Type*} [Group D]
    (hD : Nonempty (D ≃* c2ProdC12)) {a b : D}
    (ha : orderOf a = 2) (hb : orderOf b = 12)
    (hgen : Subgroup.closure ({a, b} : Set D) = ⊤) :
    let S : Set D := {a, b ^ 3, b ^ 4, b ^ 6, a * b ^ 4}
    IsValencyRegular (SimpleGraph.mulCayley S) 8 ∧
      (SimpleGraph.mulCayley S)ᶜ.Connected ∧
      IsArcTransitive (SimpleGraph.mulCayley S)ᶜ ∧
      IsKTRegular (SimpleGraph.mulCayley S)ᶜ 15 8 ∧
      Nat.card ((SimpleGraph.mulCayley S)ᶜ ≃g (SimpleGraph.mulCayley S)ᶜ) = 17280 := by
  intro S
  obtain ⟨e₀⟩ := hD
  have hcomm : Commute a b := by
    change a * b = b * a
    exact e₀.injective (by rw [map_mul, map_mul, mul_comm])
  have hcard : Nat.card D = 24 := by
    rw [Nat.card_congr e₀.toEquiv, Nat.card_eq_fintype_card, card_c2ProdC12]
  let e : c2ProdC12 ≃* D := mulEquivC2ProdC12OfGenerators hcomm ha hb hgen hcard
  have he_a : e c2Gen = a := mulEquivC2ProdC12OfGenerators_c2Gen hcomm ha hb hgen hcard
  have he_b : e c12Gen = b := mulEquivC2ProdC12OfGenerators_c12Gen hcomm ha hb hgen hcard
  have himg : e '' cayleyEightGenSet = S := by
    ext x
    simp [cayleyEightGenSet_def, S, map_pow, map_mul, he_a, he_b]
  let isoCayley : SimpleGraph.mulCayley cayleyEightGenSet ≃g SimpleGraph.mulCayley S :=
    himg ▸ mulCayleyIsoOfMulEquiv e cayleyEightGenSet
  let isoCompl : c2c12SporadicGraph ≃g (SimpleGraph.mulCayley S)ᶜ :=
    { toEquiv := isoCayley.toEquiv
      map_rel_iff' := by
        intro u v
        simp [c2c12SporadicGraph_def, compl_adj, isoCayley.injective.eq_iff,
          isoCayley.map_adj_iff] }
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (Iso.isValencyRegular_iff isoCayley).mp
      (isValencyRegular_of_isRegularOfDegree isRegularOfDegree_mulCayley_cayleyEightGenSet)
  · have _ : Nonempty D := Nonempty.map isoCompl connected_c2c12SporadicGraph.nonempty
    exact ⟨connected_c2c12SporadicGraph.preconnected.map isoCompl.toHom isoCompl.surjective⟩
  · exact (Iso.isArcTransitive_iff isoCompl).mp isArcTransitive_c2c12SporadicGraph
  · exact (Iso.isKTRegular_iff isoCompl).mp isKTRegular_c2c12SporadicGraph
  · rw [← Nat.card_congr isoCompl.autCongr.toEquiv, card_aut_c2c12SporadicGraph]

end C2C12SporadicGraph

end Papers.arxiv_2112_00276

end
