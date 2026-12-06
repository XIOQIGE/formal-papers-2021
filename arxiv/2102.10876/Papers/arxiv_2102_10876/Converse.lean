module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behnam Khosravi, Cheryl E. Praeger, "Normal
   edge-transitive Cayley graphs and Frattini-like subgroups", arXiv:2102.10876 (v1),
   https://arxiv.org/abs/2102.10876, DOI: https://doi.org/10.1016/j.jalgebra.2021.03.035.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_10876.Decomposition
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.GroupTheory.Complement
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Counterexample to the Decomposition Theorem Without Normal Edge-Transitivity

Complete formalization of Section 5 (Example 5.1 and Proposition 5.2) of Behnam Khosravi and
Cheryl E. Praeger, *Normal edge-transitive Cayley graphs and Frattini-like subgroups*
(`arXiv:2102.10876v1`), under standard Lean axioms.

On the elementary abelian $2$-group $G = \mathbb{Z}_2^4$ (`ConverseGroup`), Section 5 constructs a
$5$-element inverse-closed generating set $C = A \cup B$ (`converseConnSet`) whose Cayley graph
$\Gamma = \mathrm{Cay}(G; C)$ is **not** normal edge-transitive, yet possesses maximal
$\mathrm{Aut}(G; C)$-invariant normal subgroups $M, N \in \mathcal{A}_{\max}(G; C)$ whose normal
quotients $\Gamma_M \cong K_4$ and $\Gamma_N \cong K_2$ belong to $\mathsf{NormCayCS}$ and satisfy
$\Phi(G; C) = M \cap N \cong \mathbb{Z}_2$. Although the canonical quotient homomorphism
$g \mapsto (gM, gN)$ induces a group isomorphism $G / \Phi(G; C) \cong G / M \times G / N$, the
normal quotient $\Gamma_\Phi$ is the $4$-regular complement of the $3$-cube $Q_3$ and admits no
subgraph isomorphism into the $3$-regular direct product graph $\Gamma_M \times \Gamma_N$.

## Main declarations

* **Group, connection set, and automorphism group** (Example 5.1):
  `Papers.arxiv_2102_10876.ConverseGroup`, `Papers.arxiv_2102_10876.converseGroupAutEquivGL`,
  `Papers.arxiv_2102_10876.converseA1`–`Papers.arxiv_2102_10876.converseB3`,
  `Papers.arxiv_2102_10876.converseSetA`, `Papers.arxiv_2102_10876.converseSetB`,
  `Papers.arxiv_2102_10876.converseConnSet`,
  `Papers.arxiv_2102_10876.converseTau1`–`Papers.arxiv_2102_10876.converseTau3`.
* **Stabilizer structure and non-transitivity** (Proposition 5.2(a)):
  `Papers.arxiv_2102_10876.isInvClosedGenSet_converseConnSet`,
  `Papers.arxiv_2102_10876.card_converseConnSet`,
  `Papers.arxiv_2102_10876.image_converseSetA_of_mem_autSetStab`,
  `Papers.arxiv_2102_10876.image_converseSetB_of_mem_autSetStab`,
  `Papers.arxiv_2102_10876.converseAutSetStab_eq_sup`,
  `Papers.arxiv_2102_10876.converseAutSetStab_commute_factors`,
  `Papers.arxiv_2102_10876.converseAutSetStab_isComplement`,
  `Papers.arxiv_2102_10876.converseAutSetStabEquivPermAB`,
  `Papers.arxiv_2102_10876.converseAutSetStabEquivPermFin`,
  `Papers.arxiv_2102_10876.card_converseAutSetStab`,
  `Papers.arxiv_2102_10876.not_isTransitiveGenSet_converseConnSet`,
  `Papers.arxiv_2102_10876.not_mem_transitiveGenSets_converseConnSet`.
* **Maximal invariant subgroups and relative Frattini subgroup** (Proposition 5.2(b)):
  `Papers.arxiv_2102_10876.converseSubgroupM`, `Papers.arxiv_2102_10876.converseSubgroupMEquiv`,
  `Papers.arxiv_2102_10876.converseSubgroupM_mem_maxInvNormalProperSubgroups`,
  `Papers.arxiv_2102_10876.converseSubgroupN`, `Papers.arxiv_2102_10876.converseSubgroupNEquiv`,
  `Papers.arxiv_2102_10876.converseSubgroupN_mem_maxInvNormalProperSubgroups`,
  `Papers.arxiv_2102_10876.converseA1_mul_converseA2_mem_relFrattini`,
  `Papers.arxiv_2102_10876.converseRelFrattini_eq_inf`,
  `Papers.arxiv_2102_10876.converseRelFrattini_eq_zpowers`,
  `Papers.arxiv_2102_10876.converseRelFrattiniEquiv`.
* **Normal quotients, $K_4$, $K_2$, and the complement of $Q_3$** (Proposition 5.2(c)):
  `Papers.arxiv_2102_10876.not_isNormalEdgeTransitiveCayley_converseConnSet`,
  `Papers.arxiv_2102_10876.isNormCayCS_quotient_converseSubgroupM`,
  `Papers.arxiv_2102_10876.isNormCayCS_quotient_converseSubgroupN`,
  `Papers.arxiv_2102_10876.converseQuotGraphMIsoTop`,
  `Papers.arxiv_2102_10876.converseQuotGraphNIsoTop`,
  `Papers.arxiv_2102_10876.converseQuotGraphPhiIsoComplHypercube`,
  `Papers.arxiv_2102_10876.isRegularOfDegree_converseQuotGraphPhi`.
* **Failure of the subdirect graph isomorphism** (Proposition 5.2(d)):
  `Papers.arxiv_2102_10876.converseQuotPhiEquivProd`,
  `Papers.arxiv_2102_10876.adj_converseQuotGraphPhi_one_converseB3`,
  `Papers.arxiv_2102_10876.not_adj_tensorProd_converseQuotPhiEquivProd_converseB3`,
  `Papers.arxiv_2102_10876.isRegularOfDegree_tensorProd_converseQuotGraphs`,
  `Papers.arxiv_2102_10876.isEmpty_embedding_converseQuotGraphPhi_tensorProd`,
  `Papers.arxiv_2102_10876.not_exists_subgraph_iso_converseQuotGraphPhi`.

## Source correspondence

Corresponds to `main.tex` (Section 5, lines 864–923):
* Example 5.1 (``, lines 868–879) and Proposition 5.2
  (``, lines 881–923).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_10876

/-! ### 1. Group $G = \mathbb{Z}_2^4$, $\mathrm{Aut}(G) \cong \mathrm{GL}(4, 2)$, and Example 5.1 -/

/-- The elementary abelian $2$-group $G = \mathbb{Z}_2^4$ in multiplicative group notation. -/
abbrev ConverseGroup : Type := Multiplicative (Fin 4 → ZMod 2)

/-- Decidable equality on `ConverseGroup`. -/
local instance instDecidableEqConverseGroup : DecidableEq ConverseGroup :=
  fun x y ↦ decidable_of_iff (x.toAdd = y.toAdd) Multiplicative.toAdd.injective.eq_iff

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by revert x; decide
private lemma zmod2_neg_eq_self (x : ZMod 2) : -x = x := by revert x; decide

private lemma converseGroup_ext {x y : ConverseGroup}
    (h : ∀ i : Fin 4, x.toAdd i = y.toAdd i) : x = y :=
  Multiplicative.toAdd.injective (funext h)

@[local simp] theorem converseGroup_mul_self (x : ConverseGroup) : x * x = 1 :=
  converseGroup_ext fun i ↦ zmod2_add_self (x.toAdd i)

@[local simp] theorem converseGroup_inv_eq_self (x : ConverseGroup) : x⁻¹ = x :=
  converseGroup_ext fun i ↦ zmod2_neg_eq_self (x.toAdd i)

private def converseGroupAutEquivLinearEquiv :
    MulAut ConverseGroup ≃* ((Fin 4 → ZMod 2) ≃ₗ[ZMod 2] (Fin 4 → ZMod 2)) where
  toFun σ :=
    { toFun := fun v ↦ (σ (Multiplicative.ofAdd v)).toAdd
      invFun := fun v ↦ (σ.symm (Multiplicative.ofAdd v)).toAdd
      map_add' := fun u v ↦ by
        change (σ (Multiplicative.ofAdd u * Multiplicative.ofAdd v)).toAdd = _
        rw [map_mul, toAdd_mul]
      map_smul' := fun c v ↦ by
        rcases (by revert c; decide : c = 0 ∨ c = 1) with rfl | rfl <;> simp
      left_inv := fun _ ↦ by simp
      right_inv := fun _ ↦ by simp }
  invFun e :=
    { toFun := fun x ↦ Multiplicative.ofAdd (e x.toAdd)
      invFun := fun x ↦ Multiplicative.ofAdd (e.symm x.toAdd)
      left_inv := fun _ ↦ by simp
      right_inv := fun _ ↦ by simp
      map_mul' := fun _ _ ↦ by simp [map_add] }
  left_inv _ := MulEquiv.ext fun _ ↦ by simp
  right_inv _ := LinearEquiv.ext fun _ ↦ by simp
  map_mul' _ _ := LinearEquiv.ext fun _ ↦ rfl

/-- Group isomorphism $\mathrm{Aut}(G) \simeq^* \mathrm{GL}(4, 2)$ for
$G = \mathrm{Multiplicative}(\mathrm{Fin}\, 4 \to \mathbb{Z}/2\mathbb{Z})$. -/
def converseGroupAutEquivGL :
    MulAut ConverseGroup ≃* Matrix.GeneralLinearGroup (Fin 4) (ZMod 2) :=
  converseGroupAutEquivLinearEquiv.trans
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) (Fin 4 → ZMod 2)).symm.trans
      Matrix.GeneralLinearGroup.toLin.symm)

@[simp]
theorem mulVec_converseGroupAutEquivGL (σ : MulAut ConverseGroup) (v : Fin 4 → ZMod 2) :
    (converseGroupAutEquivGL σ : Matrix (Fin 4) (Fin 4) (ZMod 2)).mulVec v =
      (σ (Multiplicative.ofAdd v)).toAdd := by
  change (Matrix.GeneralLinearGroup.toLin (converseGroupAutEquivGL σ) :
    _ → (Fin 4 → ZMod 2)) v = _
  simp only [converseGroupAutEquivGL, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]; rfl

/-- Generator $a_1 = (1, 0, 1, 1)$ of `ConverseGroup`. -/
@[expose] def converseA1 : ConverseGroup := Multiplicative.ofAdd ![1, 0, 1, 1]

/-- Generator $a_2 = (0, 1, 1, 1)$ of `ConverseGroup`. -/
@[expose] def converseA2 : ConverseGroup := Multiplicative.ofAdd ![0, 1, 1, 1]

/-- Generator $b_1 = (1, 0, 1, 0)$ of `ConverseGroup`. -/
@[expose] def converseB1 : ConverseGroup := Multiplicative.ofAdd ![1, 0, 1, 0]

/-- Generator $b_2 = (0, 1, 0, 1)$ of `ConverseGroup`. -/
@[expose] def converseB2 : ConverseGroup := Multiplicative.ofAdd ![0, 1, 0, 1]

/-- Generator $b_3 = (1, 1, 1, 1)$ of `ConverseGroup`. -/
@[expose] def converseB3 : ConverseGroup := Multiplicative.ofAdd ![1, 1, 1, 1]

/-- Two-element subset $A = \{a_1, a_2\} \subseteq G$. -/
@[expose] def converseSetA : Set ConverseGroup := {converseA1, converseA2}

/-- Three-element subset $B = \{b_1, b_2, b_3\} \subseteq G$. -/
@[expose] def converseSetB : Set ConverseGroup := {converseB1, converseB2, converseB3}

/-- Five-element connection set $C = A \cup B = \{a_1, a_2, b_1, b_2, b_3\} \subseteq G$. -/
@[expose] def converseConnSet : Set ConverseGroup := converseSetA ∪ converseSetB

theorem converseSetA_def : converseSetA = {converseA1, converseA2} := rfl
theorem converseSetB_def : converseSetB = {converseB1, converseB2, converseB3} := rfl
theorem converseConnSet_def : converseConnSet = converseSetA ∪ converseSetB := rfl

theorem mem_converseConnSet_iff {x : ConverseGroup} :
    x ∈ converseConnSet ↔
      x = converseA1 ∨ x = converseA2 ∨ x = converseB1 ∨ x = converseB2 ∨ x = converseB3 := by
  simp only [converseConnSet, converseSetA, converseSetB, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  tauto

/-- Automorphism $\tau_1 : (x, y, z, w) \mapsto (y + z + w, x + z + w, z, w)$ of
`ConverseGroup`. -/
def converseTau1 : MulAut ConverseGroup where
  toFun g := Multiplicative.ofAdd ![g.toAdd 1 + g.toAdd 2 + g.toAdd 3,
    g.toAdd 0 + g.toAdd 2 + g.toAdd 3, g.toAdd 2, g.toAdd 3]
  invFun g := Multiplicative.ofAdd ![g.toAdd 1 + g.toAdd 2 + g.toAdd 3,
    g.toAdd 0 + g.toAdd 2 + g.toAdd 3, g.toAdd 2, g.toAdd 3]
  left_inv := by decide
  right_inv := by decide
  map_mul' g h := converseGroup_ext fun i ↦ by fin_cases i <;> simp [toAdd_mul] <;> abel

/-- Automorphism $\tau_2 : (x, y, z, w) \mapsto (x + z + w, x + w, w, x + y)$ of
`ConverseGroup`. -/
def converseTau2 : MulAut ConverseGroup where
  toFun g := Multiplicative.ofAdd ![g.toAdd 0 + g.toAdd 2 + g.toAdd 3,
    g.toAdd 0 + g.toAdd 3, g.toAdd 3, g.toAdd 0 + g.toAdd 1]
  invFun g := Multiplicative.ofAdd ![g.toAdd 1 + g.toAdd 2,
    g.toAdd 1 + g.toAdd 2 + g.toAdd 3, g.toAdd 0 + g.toAdd 1, g.toAdd 2]
  left_inv := by decide
  right_inv := by decide
  map_mul' g h := converseGroup_ext fun i ↦ by fin_cases i <;> simp [toAdd_mul] <;> abel

/-- Automorphism $\tau_3 : (x, y, z, w) \mapsto (y, x, w, z)$ of `ConverseGroup`. -/
def converseTau3 : MulAut ConverseGroup where
  toFun g := Multiplicative.ofAdd ![g.toAdd 1, g.toAdd 0, g.toAdd 3, g.toAdd 2]
  invFun g := Multiplicative.ofAdd ![g.toAdd 1, g.toAdd 0, g.toAdd 3, g.toAdd 2]
  left_inv := by decide
  right_inv := by decide
  map_mul' g h := converseGroup_ext fun i ↦ by fin_cases i <;> rfl

/-! ### 2. Stabilizer Decomposition and Non-Transitivity (Proposition 5.2(a)) -/

private def converseConnFinset : Finset ConverseGroup :=
  {converseA1, converseA2, converseB1, converseB2, converseB3}

private lemma mem_converseConnFinset_iff {x : ConverseGroup} :
    x ∈ converseConnFinset ↔ x ∈ converseConnSet := by
  simp only [converseConnFinset, Finset.mem_insert, Finset.mem_singleton, mem_converseConnSet_iff]

theorem disjoint_converseSetA_converseSetB : Disjoint converseSetA converseSetB := by
  rw [Set.disjoint_left]
  intro x hxA hxB
  have hcheck : ∀ y : ConverseGroup, y ∈ ({converseA1, converseA2} : Finset ConverseGroup) →
      y ∉ ({converseB1, converseB2, converseB3} : Finset ConverseGroup) := by decide
  exact hcheck x (by simpa [converseSetA] using hxA) (by simpa [converseSetB] using hxB)

theorem converseB1_mul_converseB2 : converseB1 * converseB2 = converseB3 := by decide

theorem converseA1_mul_converseA2 :
    converseA1 * converseA2 = Multiplicative.ofAdd ![1, 1, 0, 0] := by decide

private lemma closure_converseConnSet_eq_top : Subgroup.closure converseConnSet = ⊤ := by
  rw [eq_top_iff]
  intro g _
  let K := Subgroup.closure converseConnSet
  have ha1 : converseA1 ∈ K := Subgroup.subset_closure (Or.inl (Or.inl rfl))
  have ha2 : converseA2 ∈ K := Subgroup.subset_closure (Or.inl (Or.inr rfl))
  have hb1 : converseB1 ∈ K := Subgroup.subset_closure (Or.inr (Or.inl rfl))
  have hb2 : converseB2 ∈ K := Subgroup.subset_closure (Or.inr (Or.inr (Or.inl rfl)))
  have hb3 : converseB3 ∈ K := Subgroup.subset_closure (Or.inr (Or.inr (Or.inr rfl)))
  have he0 : Multiplicative.ofAdd ![1, 0, 0, 0] ∈ K :=
    (by decide : Multiplicative.ofAdd ![1, 0, 0, 0] = converseA2 * converseB3) ▸ K.mul_mem ha2 hb3
  have he1 : Multiplicative.ofAdd ![0, 1, 0, 0] ∈ K :=
    (by decide : Multiplicative.ofAdd ![0, 1, 0, 0] = converseA1 * converseB3) ▸ K.mul_mem ha1 hb3
  have he2 : Multiplicative.ofAdd ![0, 0, 1, 0] ∈ K :=
    (by decide : Multiplicative.ofAdd ![0, 0, 1, 0] = converseA2 * converseB2) ▸ K.mul_mem ha2 hb2
  have he3 : Multiplicative.ofAdd ![0, 0, 0, 1] ∈ K :=
    (by decide : Multiplicative.ofAdd ![0, 0, 0, 1] = converseA1 * converseB1) ▸ K.mul_mem ha1 hb1
  have hdecomp : ∀ x : ConverseGroup,
      x = (if x.toAdd 0 = 1 then Multiplicative.ofAdd ![1, 0, 0, 0] else 1) *
          (if x.toAdd 1 = 1 then Multiplicative.ofAdd ![0, 1, 0, 0] else 1) *
          (if x.toAdd 2 = 1 then Multiplicative.ofAdd ![0, 0, 1, 0] else 1) *
          (if x.toAdd 3 = 1 then Multiplicative.ofAdd ![0, 0, 0, 1] else 1) := by decide
  rw [hdecomp g]
  refine K.mul_mem (K.mul_mem (K.mul_mem ?_ ?_) ?_) ?_
  · split_ifs <;> [exact he0; exact K.one_mem]
  · split_ifs <;> [exact he1; exact K.one_mem]
  · split_ifs <;> [exact he2; exact K.one_mem]
  · split_ifs <;> [exact he3; exact K.one_mem]

/-- The connection set $C = A \cup B$ is an inverse-closed generating set of `ConverseGroup`. -/
theorem isInvClosedGenSet_converseConnSet : IsInvClosedGenSet converseConnSet := by
  refine ⟨⟨⟨converseA1, Or.inl (Or.inl rfl)⟩, ?_, fun _ hc ↦ by simpa using hc⟩,
    closure_converseConnSet_eq_top⟩
  rw [← mem_converseConnFinset_iff]; decide

/-- The connection set $C$ has cardinality $5$. -/
theorem card_converseConnSet : Nat.card ↥converseConnSet = 5 := by
  have heq : (converseConnFinset : Set ConverseGroup) = converseConnSet :=
    Set.ext fun _ ↦ mem_converseConnFinset_iff
  rw [← heq, Nat.card_coe_set_eq, Set.ncard_coe_finset]; decide

@[simp] theorem converseTau1_a1 : converseTau1 converseA1 = converseA2 := by decide
@[simp] theorem converseTau1_a2 : converseTau1 converseA2 = converseA1 := by decide
@[simp] theorem converseTau1_b1 : converseTau1 converseB1 = converseB1 := by decide
@[simp] theorem converseTau1_b2 : converseTau1 converseB2 = converseB2 := by decide
@[simp] theorem converseTau1_b3 : converseTau1 converseB3 = converseB3 := by decide
@[simp] theorem converseTau2_a1 : converseTau2 converseA1 = converseA1 := by decide
@[simp] theorem converseTau2_a2 : converseTau2 converseA2 = converseA2 := by decide
@[simp] theorem converseTau2_b1 : converseTau2 converseB1 = converseB2 := by decide
@[simp] theorem converseTau2_b2 : converseTau2 converseB2 = converseB3 := by decide
@[simp] theorem converseTau2_b3 : converseTau2 converseB3 = converseB1 := by decide
@[simp] theorem converseTau3_a1 : converseTau3 converseA1 = converseA2 := by decide
@[simp] theorem converseTau3_a2 : converseTau3 converseA2 = converseA1 := by decide
@[simp] theorem converseTau3_b1 : converseTau3 converseB1 = converseB2 := by decide
@[simp] theorem converseTau3_b2 : converseTau3 converseB2 = converseB1 := by decide
@[simp] theorem converseTau3_b3 : converseTau3 converseB3 = converseB3 := by decide

private lemma mulAut_ext_on_converseConnSet {σ τ : MulAut ConverseGroup}
    (h : ∀ c ∈ converseConnSet, σ c = τ c) : σ = τ := by
  have htop : σ.toMonoidHom.eqLocus τ.toMonoidHom = ⊤ :=
    top_le_iff.mp (closure_converseConnSet_eq_top ▸ (Subgroup.closure_le _).mpr fun c hc ↦ h c hc)
  exact MulEquiv.ext fun x ↦ (SetLike.ext_iff.mp htop x).mpr (Subgroup.mem_top x)

private lemma mem_autSetStab_of_maps {σ : MulAut ConverseGroup}
    (h1 : ∀ c ∈ converseConnFinset, σ c ∈ converseConnFinset)
    (h2 : ∀ c ∈ converseConnFinset, σ⁻¹ c ∈ converseConnFinset) :
    σ ∈ autSetStab ConverseGroup converseConnSet := by
  rw [mem_autSetStab_iff]; ext x; simp only [Set.mem_image, ← mem_converseConnFinset_iff]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ h1 y hy, fun hx ↦ ⟨σ⁻¹ x, h2 x hx, by simp⟩⟩

theorem converseTau1_mem_autSetStab : converseTau1 ∈ autSetStab ConverseGroup converseConnSet :=
  mem_autSetStab_of_maps (by decide) (by decide)
theorem converseTau2_mem_autSetStab : converseTau2 ∈ autSetStab ConverseGroup converseConnSet :=
  mem_autSetStab_of_maps (by decide) (by decide)
theorem converseTau3_mem_autSetStab : converseTau3 ∈ autSetStab ConverseGroup converseConnSet :=
  mem_autSetStab_of_maps (by decide) (by decide)

/-- Linearity obstruction in $\mathrm{GL}(4, 2)$: no automorphism $\varphi \in \mathrm{Aut}(G)$
can fix $b_1$ and $b_2$ while mapping $b_3$ to $a_1$, because $b_3 = b_1 b_2$. -/
theorem not_exists_mulAut_fixing_b1_b2_sending_b3_to_a1 :
    ¬ ∃ φ : MulAut ConverseGroup,
      φ converseB1 = converseB1 ∧ φ converseB2 = converseB2 ∧ φ converseB3 = converseA1 := by
  rintro ⟨φ, hb1, hb2, hb3⟩
  have hlin : φ converseB3 = converseB3 := by
    rw [← converseB1_mul_converseB2, map_mul, hb1, hb2, converseB1_mul_converseB2]
  exact (by decide : converseA1 ≠ converseB3) (hb3.symm.trans hlin)

private lemma mem_converseSetB_iff_exists_mul_mem {c : ConverseGroup} (hc : c ∈ converseConnSet) :
    c ∈ converseSetB ↔ ∃ d ∈ converseConnSet, c * d ∈ converseConnSet := by
  have hfin : ∀ x ∈ converseConnFinset,
      x ∈ ({converseB1, converseB2, converseB3} : Finset ConverseGroup) ↔
        ∃ d ∈ converseConnFinset, x * d ∈ converseConnFinset := by decide
  simpa only [Finset.mem_insert, Finset.mem_singleton, mem_converseConnFinset_iff,
    converseSetB_def, Set.mem_insert_iff, Set.mem_singleton_iff] using
    hfin c (mem_converseConnFinset_iff.mpr hc)

/-- Every $\sigma \in \mathrm{Aut}(G; C)$ stabilizes $B = \{b_1, b_2, b_3\}$ setwise. -/
theorem image_converseSetB_of_mem_autSetStab {σ : MulAut ConverseGroup}
    (hσ : σ ∈ autSetStab ConverseGroup converseConnSet) :
    σ '' converseSetB = converseSetB := by
  have hmaps : ∀ τ ∈ autSetStab ConverseGroup converseConnSet,
      ∀ b ∈ converseSetB, τ b ∈ converseSetB := fun τ hτ b hb ↦ by
    have hbC : b ∈ converseConnSet := Or.inr hb
    obtain ⟨d, hd, hbd⟩ := (mem_converseSetB_iff_exists_mul_mem hbC).mp hb
    refine (mem_converseSetB_iff_exists_mul_mem (apply_mem_of_mem_autSetStab hτ hbC)).mpr
      ⟨τ d, apply_mem_of_mem_autSetStab hτ hd, ?_⟩
    rw [← map_mul]; exact apply_mem_of_mem_autSetStab hτ hbd
  ext y
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hmaps σ hσ x hx,
    fun hy ↦ ⟨σ⁻¹ y, hmaps σ⁻¹ ((autSetStab _ _).inv_mem hσ) y hy, by simp⟩⟩

/-- Every $\sigma \in \mathrm{Aut}(G; C)$ stabilizes $A = \{a_1, a_2\}$ setwise. -/
theorem image_converseSetA_of_mem_autSetStab {σ : MulAut ConverseGroup}
    (hσ : σ ∈ autSetStab ConverseGroup converseConnSet) :
    σ '' converseSetA = converseSetA := by
  have hmaps : ∀ τ ∈ autSetStab ConverseGroup converseConnSet,
      ∀ a ∈ converseSetA, τ a ∈ converseSetA := fun τ hτ a ha ↦ by
    rcases apply_mem_of_mem_autSetStab hτ (Or.inl ha) with ha' | hb'
    · exact ha'
    · exfalso
      have haB : a ∈ converseSetB := by
        rw [← image_converseSetB_of_mem_autSetStab ((autSetStab _ _).inv_mem hτ)]
        exact ⟨τ a, hb', by simp⟩
      exact Set.disjoint_left.mp disjoint_converseSetA_converseSetB ha haB
  ext y
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hmaps σ hσ x hx,
    fun hy ↦ ⟨σ⁻¹ y, hmaps σ⁻¹ ((autSetStab _ _).inv_mem hσ) y hy, by simp⟩⟩

private lemma apply_mem_converseSetA_of_mem_autSetStab {σ : MulAut ConverseGroup}
    (hσ : σ ∈ autSetStab ConverseGroup converseConnSet) {a : ConverseGroup}
    (ha : a ∈ converseSetA) : σ a ∈ converseSetA := by
  rw [← image_converseSetA_of_mem_autSetStab hσ]; exact ⟨a, ha, rfl⟩

private lemma apply_mem_converseSetB_of_mem_autSetStab {σ : MulAut ConverseGroup}
    (hσ : σ ∈ autSetStab ConverseGroup converseConnSet) {b : ConverseGroup}
    (hb : b ∈ converseSetB) : σ b ∈ converseSetB := by
  rw [← image_converseSetB_of_mem_autSetStab hσ]; exact ⟨b, hb, rfl⟩

private def converseSetAEquivFin2 : ↥converseSetA ≃ Fin 2 where
  toFun a := if a.1 = converseA1 then 0 else 1
  invFun := ![⟨converseA1, Or.inl rfl⟩, ⟨converseA2, Or.inr rfl⟩]
  left_inv := fun ⟨_, hx⟩ ↦ by
    rcases hx with rfl | rfl <;> [simp; simp [(by decide : converseA2 ≠ converseA1)]]
  right_inv i := by fin_cases i <;> [simp; simp [(by decide : converseA2 ≠ converseA1)]]

private def converseSetBEquivFin3 : ↥converseSetB ≃ Fin 3 where
  toFun b := if b.1 = converseB1 then 0 else if b.1 = converseB2 then 1 else 2
  invFun := ![⟨converseB1, Or.inl rfl⟩, ⟨converseB2, Or.inr (Or.inl rfl)⟩,
    ⟨converseB3, Or.inr (Or.inr rfl)⟩]
  left_inv := fun ⟨_, hx⟩ ↦ by
    rcases hx with rfl | rfl | rfl
    · simp
    · simp [(by decide : converseB2 ≠ converseB1)]
    · simp [(by decide : converseB3 ≠ converseB1), (by decide : converseB3 ≠ converseB2)]
  right_inv i := by
    fin_cases i
    · simp
    · simp [(by decide : converseB2 ≠ converseB1)]
    · simp [(by decide : converseB3 ≠ converseB1), (by decide : converseB3 ≠ converseB2)]

private def permCongrMulEquiv {α β : Type*} (e : α ≃ β) : Equiv.Perm α ≃* Equiv.Perm β where
  toEquiv := Equiv.permCongr e
  map_mul' _ _ := Equiv.ext fun _ ↦ by simp [Equiv.permCongr_apply]

private def converseAutRestrictHom :
    autSetStab ConverseGroup converseConnSet →*
      Equiv.Perm ↥converseSetA × Equiv.Perm ↥converseSetB where
  toFun σ :=
    ( { toFun := fun a ↦ ⟨σ.1 a.1, apply_mem_converseSetA_of_mem_autSetStab σ.2 a.2⟩
        invFun := fun a ↦
          ⟨σ.1⁻¹ a.1, apply_mem_converseSetA_of_mem_autSetStab ((autSetStab _ _).inv_mem σ.2) a.2⟩
        left_inv := fun _ ↦ Subtype.ext (by simp)
        right_inv := fun _ ↦ Subtype.ext (by simp) },
      { toFun := fun b ↦ ⟨σ.1 b.1, apply_mem_converseSetB_of_mem_autSetStab σ.2 b.2⟩
        invFun := fun b ↦
          ⟨σ.1⁻¹ b.1, apply_mem_converseSetB_of_mem_autSetStab ((autSetStab _ _).inv_mem σ.2) b.2⟩
        left_inv := fun _ ↦ Subtype.ext (by simp)
        right_inv := fun _ ↦ Subtype.ext (by simp) } )
  map_one' := Prod.ext (Equiv.ext fun _ ↦ rfl) (Equiv.ext fun _ ↦ rfl)
  map_mul' _ _ := Prod.ext (Equiv.ext fun _ ↦ rfl) (Equiv.ext fun _ ↦ rfl)

private lemma converseAutRestrictHom_injective : Function.Injective converseAutRestrictHom := by
  intro σ τ h
  have h1 := Prod.mk.inj h
  refine Subtype.ext (mulAut_ext_on_converseConnSet fun c hc ↦ ?_)
  exact hc.elim (fun ha ↦ congrArg Subtype.val (Equiv.congr_fun h1.1 ⟨c, ha⟩))
    (fun hb ↦ congrArg Subtype.val (Equiv.congr_fun h1.2 ⟨c, hb⟩))

private def converseAutRestrictFinHom :
    autSetStab ConverseGroup converseConnSet →* Equiv.Perm (Fin 2) × Equiv.Perm (Fin 3) :=
  (MulEquiv.prodCongr (permCongrMulEquiv converseSetAEquivFin2)
    (permCongrMulEquiv converseSetBEquivFin3)).toMonoidHom.comp converseAutRestrictHom

private lemma converseAutRestrictFinHom_injective :
    Function.Injective converseAutRestrictFinHom := fun _ _ h ↦ by
  let e := MulEquiv.prodCongr (permCongrMulEquiv converseSetAEquivFin2)
    (permCongrMulEquiv converseSetBEquivFin3)
  exact converseAutRestrictHom_injective (e.injective h)

private def tau1Stab : autSetStab ConverseGroup converseConnSet :=
  ⟨converseTau1, converseTau1_mem_autSetStab⟩

private def tau2Stab : autSetStab ConverseGroup converseConnSet :=
  ⟨converseTau2, converseTau2_mem_autSetStab⟩

private def tau13Stab : autSetStab ConverseGroup converseConnSet :=
  ⟨converseTau1 * converseTau3,
    (autSetStab _ _).mul_mem converseTau1_mem_autSetStab converseTau3_mem_autSetStab⟩

private lemma exists_factorA_fin (p : Equiv.Perm (Fin 2)) :
    ∃ x ∈ Subgroup.zpowers tau1Stab, converseAutRestrictFinHom x = (p, 1) := by
  have hfin : ∀ r : Equiv.Perm (Fin 2), r = 1 ∨ r = Equiv.swap 0 1 := by decide
  rcases hfin p with rfl | rfl
  · exact ⟨1, Subgroup.one_mem _, map_one _⟩
  · exact ⟨tau1Stab, Subgroup.mem_zpowers tau1Stab, by decide⟩

private lemma exists_factorB_fin (q : Equiv.Perm (Fin 3)) :
    ∃ y ∈ Subgroup.closure ({tau2Stab, tau13Stab} :
      Set (autSetStab ConverseGroup converseConnSet)),
      converseAutRestrictFinHom y = (1, q) := by
  let K := Subgroup.closure ({tau2Stab, tau13Stab} :
    Set (autSetStab ConverseGroup converseConnSet))
  have hc_mem : tau2Stab ∈ K := Subgroup.subset_closure (Or.inl rfl)
  have hs_mem : tau13Stab ∈ K := Subgroup.subset_closure (Or.inr rfl)
  have hc_img : converseAutRestrictFinHom tau2Stab = (1, Equiv.swap 0 1 * Equiv.swap 1 2) := by
    decide
  have hs_img : converseAutRestrictFinHom tau13Stab = (1, Equiv.swap 0 1) := by decide
  have hgen_S3 : ∀ r : Equiv.Perm (Fin 3),
      ∃ k : Fin 3, r = (Equiv.swap 0 1 * Equiv.swap 1 2) ^ k.val ∨
        r = (Equiv.swap 0 1 * Equiv.swap 1 2) ^ k.val * Equiv.swap 0 1 := by decide
  obtain ⟨k, hq | hq⟩ := hgen_S3 q
  · exact ⟨tau2Stab ^ k.val, K.pow_mem hc_mem k.val, by rw [map_pow, hc_img, hq]; simp⟩
  · exact ⟨tau2Stab ^ k.val * tau13Stab, K.mul_mem (K.pow_mem hc_mem k.val) hs_mem,
      by rw [map_mul, map_pow, hc_img, hs_img, hq]; simp⟩

private lemma converseAutRestrictFinHom_surjective :
    Function.Surjective converseAutRestrictFinHom := fun ⟨p, q⟩ ↦ by
  obtain ⟨x, _, hx⟩ := exists_factorA_fin p
  obtain ⟨y, _, hy⟩ := exists_factorB_fin q
  exact ⟨x * y, by rw [map_mul, hx, hy]; simp⟩

/-- Explicit multiplicative isomorphism
$\mathrm{Aut}(G; C) \simeq^* \mathrm{Sym}(A) \times \mathrm{Sym}(B)$. -/
noncomputable def converseAutSetStabEquivPermAB :
    autSetStab ConverseGroup converseConnSet ≃*
      Equiv.Perm ↥converseSetA × Equiv.Perm ↥converseSetB :=
  MulEquiv.ofBijective converseAutRestrictHom
    ⟨converseAutRestrictHom_injective, fun pq ↦ by
      let e := MulEquiv.prodCongr (permCongrMulEquiv converseSetAEquivFin2)
        (permCongrMulEquiv converseSetBEquivFin3)
      obtain ⟨σ, hσ⟩ := converseAutRestrictFinHom_surjective (e pq)
      exact ⟨σ, e.injective hσ⟩⟩

/-- Explicit multiplicative isomorphism
$\mathrm{Aut}(G; C) \simeq^* \mathrm{Sym}(\mathrm{Fin}\, 2) \times
\mathrm{Sym}(\mathrm{Fin}\, 3)$. -/
noncomputable def converseAutSetStabEquivPermFin :
    autSetStab ConverseGroup converseConnSet ≃* Equiv.Perm (Fin 2) × Equiv.Perm (Fin 3) :=
  MulEquiv.ofBijective converseAutRestrictFinHom
    ⟨converseAutRestrictFinHom_injective, converseAutRestrictFinHom_surjective⟩

/-- The setwise stabilizer $\mathrm{Aut}(G; C)$ has order $12$. -/
theorem card_converseAutSetStab :
    Nat.card ↥(autSetStab ConverseGroup converseConnSet) = 12 := by
  rw [Nat.card_congr converseAutSetStabEquivPermFin.toEquiv, Nat.card_prod,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_perm,
    Fintype.card_fin, Fintype.card_fin]
  decide

private lemma exists_mul_factors_autSetStab
    (σ : autSetStab ConverseGroup converseConnSet) :
    ∃ (x y : autSetStab ConverseGroup converseConnSet),
      x.1 ∈ Subgroup.zpowers converseTau1 ∧
      y.1 ∈ Subgroup.closure {converseTau2, converseTau1 * converseTau3} ∧
      x * y = σ := by
  let pq := converseAutRestrictFinHom σ
  obtain ⟨x, hx, hxp⟩ := exists_factorA_fin pq.1
  obtain ⟨y, hy, hyq⟩ := exists_factorB_fin pq.2
  have hx' : x.1 ∈ Subgroup.zpowers converseTau1 := by
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    exact Subgroup.mem_zpowers_iff.mpr ⟨m, rfl⟩
  have hy' : y.1 ∈ Subgroup.closure {converseTau2, converseTau1 * converseTau3} := by
    have hmap : y.1 ∈ (Subgroup.closure ({tau2Stab, tau13Stab} :
        Set (autSetStab ConverseGroup converseConnSet))).map
        (autSetStab ConverseGroup converseConnSet).subtype :=
      Subgroup.mem_map_of_mem _ hy
    rw [MonoidHom.map_closure] at hmap
    refine Subgroup.closure_mono ?_ hmap
    rintro _ ⟨_, rfl | rfl, rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
  exact ⟨x, y, hx', hy',
    converseAutRestrictFinHom_injective (by rw [map_mul, hxp, hyq]; simp [pq])⟩

/-- Exact internal factorization
$\mathrm{Aut}(G; C) = \langle \tau_1 \rangle \sqcup \langle \tau_2, \tau_1 \tau_3 \rangle$ inside
$\mathrm{Aut}(G)$. -/
theorem converseAutSetStab_eq_sup :
    autSetStab ConverseGroup converseConnSet =
      Subgroup.zpowers converseTau1 ⊔
        Subgroup.closure {converseTau2, converseTau1 * converseTau3} := by
  refine le_antisymm (fun σ hσ ↦ ?_) (sup_le (Subgroup.zpowers_le.mpr converseTau1_mem_autSetStab)
    ((Subgroup.closure_le _).mpr ?_))
  · obtain ⟨x, y, hx, hy, hxy⟩ := exists_mul_factors_autSetStab ⟨σ, hσ⟩
    have hxy' : x.1 * y.1 = σ := congrArg Subtype.val hxy
    exact hxy' ▸ Subgroup.mul_mem _ (Subgroup.mem_sup_left hx) (Subgroup.mem_sup_right hy)
  · rintro _ (rfl | rfl)
    · exact converseTau2_mem_autSetStab
    · exact (autSetStab _ _).mul_mem converseTau1_mem_autSetStab converseTau3_mem_autSetStab

/-- Every element of $\langle \tau_1 \rangle$ commutes with every element of
$\langle \tau_2, \tau_1 \tau_3 \rangle$. -/
theorem converseAutSetStab_commute_factors :
    ∀ x ∈ Subgroup.zpowers converseTau1,
      ∀ y ∈ Subgroup.closure {converseTau2, converseTau1 * converseTau3}, Commute x y := by
  have hcomm2 : Commute converseTau1 converseTau2 :=
    mulAut_ext_on_converseConnSet fun c hc ↦ by
      rcases mem_converseConnSet_iff.mp hc with rfl | rfl | rfl | rfl | rfl <;>
        simp [MulAut.mul_apply]
  have hcomm13 : Commute converseTau1 (converseTau1 * converseTau3) :=
    mulAut_ext_on_converseConnSet fun c hc ↦ by
      rcases mem_converseConnSet_iff.mp hc with rfl | rfl | rfl | rfl | rfl <;>
        simp [MulAut.mul_apply]
  intro x hx y hy; obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  have hbase : Commute converseTau1 y := by
    induction hy using Subgroup.closure_induction with
    | mem _ hz => exact hz.elim (fun h ↦ h ▸ hcomm2) (fun h ↦ h ▸ hcomm13)
    | one => exact Commute.one_right _
    | mul _ _ _ _ ha hb => exact ha.mul_right hb
    | inv _ _ ha => exact ha.inv_right
  exact hbase.zpow_left m

private lemma fix_converseSetA_of_mem_closure_B {g : MulAut ConverseGroup}
    (hg : g ∈ Subgroup.closure {converseTau2, converseTau1 * converseTau3})
    {a : ConverseGroup} (ha : a ∈ converseSetA) : g a = a := by
  induction hg using Subgroup.closure_induction with
  | mem _ hz => rcases hz with rfl | rfl <;> rcases ha with rfl | rfl <;> simp [MulAut.mul_apply]
  | one => rfl
  | mul _ _ _ _ hu hv => rw [MulAut.mul_apply, hv, hu]
  | inv u _ hu => exact u.injective (by rw [MulAut.apply_inv_self, hu])

/-- Inside $\mathrm{Aut}(G)$, the factors $\langle \tau_1 \rangle$ and
$\langle \tau_2, \tau_1 \tau_3 \rangle$ have trivial intersection. -/
theorem converseAutSetStab_inf_factors_eq_bot :
    Subgroup.zpowers converseTau1 ⊓
      Subgroup.closure {converseTau2, converseTau1 * converseTau3} = ⊥ := by
  rw [eq_bot_iff]; intro g ⟨hg1, hg2⟩
  have hfixB : ∀ b ∈ converseSetB, g b = b := fun b hb ↦ by
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg1
    have hmem : converseTau1 ∈ MulAction.stabilizer (MulAut ConverseGroup) b := by
      rcases hb with rfl | rfl | rfl <;> simp [MulAction.mem_stabilizer_iff]
    exact Subgroup.zpow_mem _ hmem m
  exact Subgroup.mem_bot.mpr (mulAut_ext_on_converseConnSet fun c hc ↦
    hc.elim (fun ha ↦ fix_converseSetA_of_mem_closure_B hg2 ha) (fun hb ↦ hfixB c hb))

/-- Inside $\mathrm{Aut}(G; C)$, the factors $\langle \tau_1 \rangle$ and
$\langle \tau_2, \tau_1 \tau_3 \rangle$ form complementary subgroups (`Subgroup.IsComplement'`). -/
theorem converseAutSetStab_isComplement :
    ((Subgroup.zpowers converseTau1).subgroupOf
      (autSetStab ConverseGroup converseConnSet)).IsComplement'
      ((Subgroup.closure {converseTau2, converseTau1 * converseTau3}).subgroupOf
        (autSetStab ConverseGroup converseConnSet)) := by
  rw [Subgroup.isComplement'_def, Subgroup.isComplement_iff_bijective]
  refine ⟨?_, fun σ ↦ ?_⟩
  · rintro ⟨⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩⟩ ⟨⟨x₂, hx₂⟩, ⟨y₂, hy₂⟩⟩ hmul
    have hval : x₁.1 * y₁.1 = x₂.1 * y₂.1 := congrArg Subtype.val hmul
    have hmem1 := Subgroup.mul_mem _ (Subgroup.inv_mem _ hx₂) hx₁
    have hmem2 := Subgroup.mul_mem _ hy₂ (Subgroup.inv_mem _ hy₁)
    have heq : x₂.1⁻¹ * x₁.1 = y₂.1 * y₁.1⁻¹ := by
      calc x₂.1⁻¹ * x₁.1 = x₂.1⁻¹ * (x₁.1 * y₁.1) * y₁.1⁻¹ := by group
        _ = x₂.1⁻¹ * (x₂.1 * y₂.1) * y₁.1⁻¹ := by rw [hval]
        _ = y₂.1 * y₁.1⁻¹ := by group
    have hbot : x₂.1⁻¹ * x₁.1 = 1 :=
      Subgroup.mem_bot.mp (converseAutSetStab_inf_factors_eq_bot ▸ ⟨hmem1, heq ▸ hmem2⟩)
    have hx_eq : x₁ = x₂ := Subtype.ext (inv_mul_eq_one.mp hbot).symm
    subst hx_eq; have hy_eq : y₁ = y₂ := mul_left_cancel hmul; subst hy_eq; rfl
  · obtain ⟨x, y, hx, hy, hxy⟩ := exists_mul_factors_autSetStab σ
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), hxy⟩

/-- The generating set $C$ is not transitive (`¬ IsTransitiveGenSet converseConnSet`). -/
theorem not_isTransitiveGenSet_converseConnSet : ¬ IsTransitiveGenSet converseConnSet := by
  intro hT
  obtain ⟨σ, hσ, hEq⟩ := (isTransitiveGenSet_iff_forall_exists_eq_or_inv.mp hT).2
    converseB1 (Or.inr (Or.inl rfl)) converseA1 (Or.inl (Or.inl rfl))
  rw [converseGroup_inv_eq_self, or_self] at hEq
  exact Set.disjoint_left.mp disjoint_converseSetA_converseSetB
    (hEq ▸ apply_mem_converseSetA_of_mem_autSetStab hσ (Or.inl rfl)) (Or.inl rfl)

/-- The generating set $C$ does not belong to $\mathcal{T}(G)$. -/
theorem not_mem_transitiveGenSets_converseConnSet :
    converseConnSet ∉ transitiveGenSets ConverseGroup :=
  not_isTransitiveGenSet_converseConnSet

/-! ### 3. Maximal Invariant Subgroups $M$, $N$ and $\Phi(G; C)$ (Proposition 5.2(b)) -/

/-- Subgroup $M := \langle A \rangle = \langle a_1, a_2 \rangle \le G$. -/
@[expose] def converseSubgroupM : Subgroup ConverseGroup := Subgroup.closure converseSetA

/-- Subgroup $N := \langle b_1, b_2, a_1 a_2 \rangle \le G$. -/
@[expose] def converseSubgroupN : Subgroup ConverseGroup :=
  Subgroup.closure {converseB1, converseB2, converseA1 * converseA2}

theorem converseSubgroupM_def : converseSubgroupM = Subgroup.closure converseSetA := rfl
theorem converseSubgroupN_def :
    converseSubgroupN = Subgroup.closure {converseB1, converseB2, converseA1 * converseA2} := rfl

theorem mem_converseSubgroupM_iff {g : ConverseGroup} :
    g ∈ converseSubgroupM ↔
      g.toAdd 2 = g.toAdd 0 + g.toAdd 1 ∧ g.toAdd 3 = g.toAdd 0 + g.toAdd 1 := by
  let S : Subgroup ConverseGroup :=
    { carrier := {x | x.toAdd 2 = x.toAdd 0 + x.toAdd 1 ∧ x.toAdd 3 = x.toAdd 0 + x.toAdd 1}
      one_mem' := by simp
      mul_mem' := fun {x y} hx hy ↦ by
        change (x * y).toAdd 2 = _ ∧ (x * y).toAdd 3 = _
        simp only [toAdd_mul, Pi.add_apply, hx.1, hy.1, hx.2, hy.2]; exact ⟨by abel, by abel⟩
      inv_mem' := fun {_} hx ↦ by rwa [converseGroup_inv_eq_self] }
  have hEq : converseSubgroupM = S := by
    refine le_antisymm ((Subgroup.closure_le S).mpr ?_) ?_
    · rintro x (rfl | rfl) <;> exact ⟨by decide, by decide⟩
    · intro x hx
      have hcases : ∀ y : ConverseGroup,
          (y.toAdd 2 = y.toAdd 0 + y.toAdd 1 ∧ y.toAdd 3 = y.toAdd 0 + y.toAdd 1) →
          y = 1 ∨ y = converseA1 ∨ y = converseA2 ∨ y = converseA1 * converseA2 := by decide
      have ha1 : converseA1 ∈ converseSubgroupM := Subgroup.subset_closure (Or.inl rfl)
      have ha2 : converseA2 ∈ converseSubgroupM := Subgroup.subset_closure (Or.inr rfl)
      rcases hcases x hx with rfl | rfl | rfl | rfl
      · exact converseSubgroupM.one_mem
      · exact ha1
      · exact ha2
      · exact converseSubgroupM.mul_mem ha1 ha2
  exact SetLike.ext_iff.mp hEq g

/-- Decidable membership in `converseSubgroupM`. -/
local instance instDecidableMemConverseSubgroupM : DecidablePred (· ∈ converseSubgroupM) :=
  fun _ ↦ decidable_of_iff _ mem_converseSubgroupM_iff.symm

/-- Explicit group isomorphism $M \simeq^* \mathrm{Multiplicative}(\mathrm{Fin}\, 2 \to
\mathbb{Z}/2\mathbb{Z})$. -/
def converseSubgroupMEquiv :
    converseSubgroupM ≃* Multiplicative (Fin 2 → ZMod 2) where
  toFun m := Multiplicative.ofAdd ![m.1.toAdd 0, m.1.toAdd 1]
  invFun u :=
    ⟨Multiplicative.ofAdd ![u.toAdd 0, u.toAdd 1, u.toAdd 0 + u.toAdd 1, u.toAdd 0 + u.toAdd 1],
      mem_converseSubgroupM_iff.mpr ⟨rfl, rfl⟩⟩
  left_inv := fun ⟨g, hg⟩ ↦ Subtype.ext <| by
    obtain ⟨h2, h3⟩ := mem_converseSubgroupM_iff.mp hg
    exact converseGroup_ext fun i ↦ by fin_cases i <;> simp [h2, h3]
  right_inv u := Multiplicative.toAdd.injective (funext fun i ↦ by fin_cases i <;> rfl)
  map_mul' _ _ := Multiplicative.toAdd.injective (funext fun i ↦ by fin_cases i <;> rfl)

/-- The subgroup $M = \langle A \rangle$ belongs to $\mathcal{A}_{\max}(G; C)$. -/
theorem converseSubgroupM_mem_maxInvNormalProperSubgroups :
    converseSubgroupM ∈ maxInvNormalProperSubgroups ConverseGroup converseConnSet := by
  have hM_ne_top : converseSubgroupM ≠ ⊤ := fun htop ↦
    absurd ((mem_converseSubgroupM_iff.mp (htop ▸ Subgroup.mem_top converseB1)).2) (by decide)
  have hM_inv : IsAutSetStabInvariant converseConnSet converseSubgroupM := fun σ hσ ↦ by
    rw [converseSubgroupM_def, MonoidHom.map_closure]
    exact congrArg Subgroup.closure (image_converseSetA_of_mem_autSetStab hσ)
  rw [mem_maxInvNormalProperSubgroups_iff_forall_eq]
  refine ⟨⟨inferInstance, hM_ne_top, hM_inv⟩, fun K hK hMK ↦ ?_⟩
  by_contra hKM_ne
  obtain ⟨k, hkK, hkM⟩ : ∃ k ∈ K, k ∉ converseSubgroupM := by
    by_contra! hall; exact hKM_ne (le_antisymm hall hMK)
  have hcoset : ∀ x : ConverseGroup, x ∉ converseSubgroupM →
      ∃ m ∈ ({1, converseA1, converseA2, converseA1 * converseA2} : Finset ConverseGroup),
        x * m = converseB1 ∨ x * m = converseB2 ∨ x * m = converseB3 := by decide
  obtain ⟨m, hmFin, hbm⟩ := hcoset k hkM
  have hmM : m ∈ converseSubgroupM := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmFin
    rcases hmFin with rfl | rfl | rfl | rfl <;> decide
  have hbK : k * m ∈ K := K.mul_mem hkK (hMK hmM)
  have hK_tau2 : ∀ x ∈ K, converseTau2 x ∈ K :=
    isAutSetStabInvariant_iff_forall_imp.mp hK.2.2 converseTau2 converseTau2_mem_autSetStab
  have hB_sub_K : converseSetB ⊆ (K : Set ConverseGroup) := by
    rcases hbm with h | h | h <;> rw [h] at hbK
    · have hb2K : converseB2 ∈ K := by simpa using hK_tau2 converseB1 hbK
      have hb3K : converseB3 ∈ K := by simpa using hK_tau2 converseB2 hb2K
      rintro x (rfl | rfl | rfl) <;> assumption
    · have hb3K : converseB3 ∈ K := by simpa using hK_tau2 converseB2 hbK
      have hb1K : converseB1 ∈ K := by simpa using hK_tau2 converseB3 hb3K
      rintro x (rfl | rfl | rfl) <;> assumption
    · have hb1K : converseB1 ∈ K := by simpa using hK_tau2 converseB3 hbK
      have hb2K : converseB2 ∈ K := by simpa using hK_tau2 converseB1 hb1K
      rintro x (rfl | rfl | rfl) <;> assumption
  exact (hK.2.1 (top_le_iff.mp (closure_converseConnSet_eq_top ▸ (Subgroup.closure_le K).mpr
    (Set.union_subset (Subgroup.subset_closure.trans hMK) hB_sub_K)))).elim

private def converseParityHom : ConverseGroup →* Multiplicative (ZMod 2) where
  toFun g := Multiplicative.ofAdd (g.toAdd 0 + g.toAdd 1 + g.toAdd 2 + g.toAdd 3)
  map_one' := by simp
  map_mul' g h := Multiplicative.toAdd.injective
    (by simp only [toAdd_mul, toAdd_ofAdd, Pi.add_apply]; abel)

theorem mem_converseSubgroupN_iff {g : ConverseGroup} :
    g ∈ converseSubgroupN ↔ g.toAdd 0 + g.toAdd 1 + g.toAdd 2 + g.toAdd 3 = 0 := by
  have hEq : converseSubgroupN = converseParityHom.ker := by
    refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ?_
    · rintro x (rfl | rfl | rfl) <;> exact Multiplicative.toAdd.injective (by decide)
    · intro g hg
      have hsum : g.toAdd 0 + g.toAdd 1 + g.toAdd 2 + g.toAdd 3 = 0 :=
        congrArg Multiplicative.toAdd hg
      have hgen : ∀ x : ConverseGroup,
          x.toAdd 0 + x.toAdd 1 + x.toAdd 2 + x.toAdd 3 = 0 →
          x = (if x.toAdd 2 = 1 then converseB1 else 1) *
              (if x.toAdd 3 = 1 then converseB2 else 1) *
              (if x.toAdd 0 + x.toAdd 2 = 1 then converseA1 * converseA2 else 1) := by decide
      have hb1 : converseB1 ∈ converseSubgroupN := Subgroup.subset_closure (Or.inl rfl)
      have hb2 : converseB2 ∈ converseSubgroupN := Subgroup.subset_closure (Or.inr (Or.inl rfl))
      have ha : converseA1 * converseA2 ∈ converseSubgroupN :=
        Subgroup.subset_closure (Or.inr (Or.inr rfl))
      rw [hgen g hsum]
      refine converseSubgroupN.mul_mem (converseSubgroupN.mul_mem ?_ ?_) ?_
      · split_ifs <;> [exact hb1; exact converseSubgroupN.one_mem]
      · split_ifs <;> [exact hb2; exact converseSubgroupN.one_mem]
      · split_ifs <;> [exact ha; exact converseSubgroupN.one_mem]
  rw [hEq, MonoidHom.mem_ker]
  exact Multiplicative.toAdd.injective.eq_iff.symm

/-- Decidable membership in `converseSubgroupN`. -/
local instance instDecidableMemConverseSubgroupN : DecidablePred (· ∈ converseSubgroupN) :=
  fun _ ↦ decidable_of_iff _ mem_converseSubgroupN_iff.symm

/-- Explicit group isomorphism $N \simeq^* \mathrm{Multiplicative}(\mathrm{Fin}\, 3 \to
\mathbb{Z}/2\mathbb{Z})$. -/
def converseSubgroupNEquiv :
    converseSubgroupN ≃* Multiplicative (Fin 3 → ZMod 2) where
  toFun n := Multiplicative.ofAdd ![n.1.toAdd 2, n.1.toAdd 3, n.1.toAdd 0 + n.1.toAdd 2]
  invFun u :=
    ⟨Multiplicative.ofAdd ![u.toAdd 0 + u.toAdd 2, u.toAdd 1 + u.toAdd 2, u.toAdd 0, u.toAdd 1],
      mem_converseSubgroupN_iff.mpr (by
        dsimp
        calc (u.toAdd 0 + u.toAdd 2) + (u.toAdd 1 + u.toAdd 2) + u.toAdd 0 + u.toAdd 1
            = (u.toAdd 0 + u.toAdd 0) + (u.toAdd 1 + u.toAdd 1) + (u.toAdd 2 + u.toAdd 2) := by
              abel
          _ = 0 := by simp [zmod2_add_self])⟩
  left_inv := fun ⟨g, hg⟩ ↦ Subtype.ext <| by
    have hback : ∀ x : ConverseGroup,
        x.toAdd 0 + x.toAdd 1 + x.toAdd 2 + x.toAdd 3 = 0 →
        Multiplicative.ofAdd ![x.toAdd 2 + (x.toAdd 0 + x.toAdd 2),
          x.toAdd 3 + (x.toAdd 0 + x.toAdd 2), x.toAdd 2, x.toAdd 3] = x := by decide
    exact hback g (mem_converseSubgroupN_iff.mp hg)
  right_inv := by decide
  map_mul' _ _ := Multiplicative.toAdd.injective (funext fun i ↦ by
    fin_cases i <;> simp [toAdd_mul]; abel)

/-- Every $\sigma \in \mathrm{Aut}(G; C)$ fixes $a_1 a_2 = (1, 1, 0, 0)$. -/
theorem apply_converseA1_mul_converseA2_of_mem_autSetStab {σ : MulAut ConverseGroup}
    (hσ : σ ∈ autSetStab ConverseGroup converseConnSet) :
    σ (converseA1 * converseA2) = converseA1 * converseA2 := by
  have h1 := apply_mem_converseSetA_of_mem_autSetStab hσ (Or.inl rfl)
  have h2 := apply_mem_converseSetA_of_mem_autSetStab hσ (Or.inr rfl)
  have hne : σ converseA1 ≠ σ converseA2 := σ.injective.ne (by decide)
  rw [map_mul]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact (hne (h1.trans h2.symm)).elim
  · rw [h1, h2]
  · rw [h1, h2, mul_comm]
  · exact (hne (h1.trans h2.symm)).elim

private lemma isCoatom_converseSubgroupN : IsCoatom converseSubgroupN := by
  have ha1_not : converseA1 ∉ converseSubgroupN := by decide
  refine ⟨fun htop ↦ ha1_not (htop ▸ Subgroup.mem_top converseA1), fun K hNK ↦ ?_⟩
  obtain ⟨k, hkK, hkN⟩ : ∃ k ∈ K, k ∉ converseSubgroupN := by
    by_contra! hall; exact hNK.ne' (le_antisymm hall hNK.le)
  rw [eq_top_iff]
  intro g _
  by_cases hgN : g ∈ converseSubgroupN
  · exact hNK.le hgN
  · have hz2 : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a + b = 0 := by decide
    have hgkN : g * k ∈ converseSubgroupN := by
      rw [mem_converseSubgroupN_iff] at hgN hkN ⊢
      simpa only [toAdd_mul, Pi.add_apply,
        show ∀ u v : Fin 4 → ZMod 2, (u 0 + v 0) + (u 1 + v 1) + (u 2 + v 2) + (u 3 + v 3) =
          (u 0 + u 1 + u 2 + u 3) + (v 0 + v 1 + v 2 + v 3) by intro _ _; abel]
        using hz2 _ _ hgN hkN
    have hg_eq : g = (g * k) * k := by rw [mul_assoc, converseGroup_mul_self, mul_one]
    exact hg_eq ▸ K.mul_mem (hNK.le hgkN) hkK

/-- The subgroup $N = \langle b_1, b_2, a_1 a_2 \rangle$ belongs to $\mathcal{A}_{\max}(G; C)$. -/
theorem converseSubgroupN_mem_maxInvNormalProperSubgroups :
    converseSubgroupN ∈ maxInvNormalProperSubgroups ConverseGroup converseConnSet := by
  have hB_sub_N : converseSetB ⊆ (converseSubgroupN : Set ConverseGroup) := by
    rintro x (rfl | rfl | rfl) <;> (simp only [SetLike.mem_coe]; decide)
  have hN_inv : IsAutSetStabInvariant converseConnSet converseSubgroupN := by
    rw [isAutSetStabInvariant_iff_forall_imp]
    intro σ hσ
    have hle : converseSubgroupN ≤ converseSubgroupN.comap σ.toMonoidHom := by
      rw [converseSubgroupN_def, Subgroup.closure_le]
      rintro x (rfl | rfl | rfl)
      · exact hB_sub_N (apply_mem_converseSetB_of_mem_autSetStab hσ (Or.inl rfl))
      · exact hB_sub_N (apply_mem_converseSetB_of_mem_autSetStab hσ (Or.inr (Or.inl rfl)))
      · change σ (converseA1 * converseA2) ∈ converseSubgroupN
        rw [apply_converseA1_mul_converseA2_of_mem_autSetStab hσ]
        exact Subgroup.subset_closure (Or.inr (Or.inr rfl))
    exact fun x hx ↦ hle hx
  rw [mem_maxInvNormalProperSubgroups_iff_forall_eq]
  refine ⟨⟨inferInstance, isCoatom_converseSubgroupN.1, hN_inv⟩, fun K hK hNK ↦ ?_⟩
  by_contra hKN_ne
  exact hK.2.1 (isCoatom_converseSubgroupN.2 K (lt_of_le_of_ne hNK (Ne.symm hKN_ne)))

theorem converseSubgroupM_inf_N_eq_zpowers :
    converseSubgroupM ⊓ converseSubgroupN = Subgroup.zpowers (converseA1 * converseA2) := by
  refine le_antisymm (fun g hg ↦ ?_) (Subgroup.zpowers_le.mpr ?_)
  · have hcases : ∀ x : ConverseGroup, x ∈ converseSubgroupM → x ∈ converseSubgroupN →
        x = 1 ∨ x = converseA1 * converseA2 := by decide
    rcases hcases g hg.1 hg.2 with rfl | rfl <;> [exact Subgroup.one_mem _;
      exact Subgroup.mem_zpowers _]
  · exact ⟨converseSubgroupM.mul_mem (Subgroup.subset_closure (Or.inl rfl))
        (Subgroup.subset_closure (Or.inr rfl)), Subgroup.subset_closure (Or.inr (Or.inr rfl))⟩

/-- Verification via the normal-$C$-closure non-generation criterion
(`mem_relFrattini_iff_nongenerating`) that $a_1 a_2 \in \Phi(G; C)$. -/
theorem converseA1_mul_converseA2_mem_relFrattini :
    converseA1 * converseA2 ∈ relFrattini ConverseGroup converseConnSet := by
  let a : ConverseGroup := converseA1 * converseA2
  rw [mem_relFrattini_iff_nongenerating]
  intro X hgen
  let Y : Set ConverseGroup := normalCClosure converseConnSet X
  let W : Subgroup ConverseGroup := Subgroup.closure Y
  have hcl_union : normalCClosure converseConnSet (X ∪ {a}) ⊆ Y ∪ {a} := by
    rintro z ⟨x, hxX | rfl, g, σ, hσ, rfl⟩
    · exact Or.inl ⟨x, hxX, g, σ, hσ, rfl⟩
    · right
      have hcomm : g⁻¹ * a * g = a := by rw [mul_comm g⁻¹ a, mul_assoc, inv_mul_cancel, mul_one]
      rw [hcomm]
      exact apply_converseA1_mul_converseA2_of_mem_autSetStab hσ
  have hYa_top : Subgroup.closure (Y ∪ {a}) = ⊤ :=
    top_le_iff.mp (hgen ▸ Subgroup.closure_mono hcl_union)
  have hcosets : ∀ z ∈ Subgroup.closure (Y ∪ {a}), z ∈ W ∨ z * a ∈ W := by
    intro z hz
    induction hz using Subgroup.closure_induction with
    | mem u hu =>
      rcases hu with huY | rfl
      · exact Or.inl (Subgroup.subset_closure huY)
      · exact Or.inr (by rw [converseGroup_mul_self]; exact W.one_mem)
    | one => exact Or.inl W.one_mem
    | mul u v _ _ hu hv =>
      rcases hu with hu | hu <;> rcases hv with hv | hv
      · exact Or.inl (W.mul_mem hu hv)
      · exact Or.inr (by rw [mul_assoc]; exact W.mul_mem hu hv)
      · exact Or.inr (by rw [mul_right_comm]; exact W.mul_mem hu hv)
      · left
        have heq : (u * a) * (v * a) = u * v := by
          rw [mul_mul_mul_comm, converseGroup_mul_self, mul_one]
        exact heq ▸ W.mul_mem hu hv
    | inv u _ hu => rwa [converseGroup_inv_eq_self]
  have hW_tau1 : ∀ w ∈ W, converseTau1 w ∈ W :=
    isAutSetStabInvariant_iff_forall_imp.mp
      (isAutSetStabInvariant_closure_of_isNormalCClosed
        (isNormalCClosed_normalCClosure converseConnSet X))
      converseTau1 converseTau1_mem_autSetStab
  have haW : a ∈ W := by
    rcases hcosets converseA1 (hYa_top ▸ Subgroup.mem_top converseA1) with ha1W | ha1aW
    · exact W.mul_mem ha1W (by simpa using hW_tau1 converseA1 ha1W)
    · have ha1a_eq : converseA1 * a = converseA2 := by
        dsimp [a]; rw [← mul_assoc, converseGroup_mul_self, one_mul]
      have ha2W : converseA2 ∈ W := ha1a_eq ▸ ha1aW
      exact W.mul_mem (by simpa using hW_tau1 converseA2 ha2W) ha2W
  have hYa_sub_W : Y ∪ {a} ⊆ (W : Set ConverseGroup) := by
    rintro z (hzY | rfl) <;> [exact Subgroup.subset_closure hzY; exact haW]
  exact top_le_iff.mp (hYa_top ▸ (Subgroup.closure_le W).mpr hYa_sub_W)

/-- The relative Frattini subgroup satisfies $\Phi(G; C) = M \cap N$. -/
theorem converseRelFrattini_eq_inf :
    relFrattini ConverseGroup converseConnSet = converseSubgroupM ⊓ converseSubgroupN := by
  refine le_antisymm
    (le_inf (relFrattini_le_of_mem_maxInvNormalProperSubgroups
        converseSubgroupM_mem_maxInvNormalProperSubgroups)
      (relFrattini_le_of_mem_maxInvNormalProperSubgroups
        converseSubgroupN_mem_maxInvNormalProperSubgroups)) ?_
  rw [converseSubgroupM_inf_N_eq_zpowers, Subgroup.zpowers_le]
  exact converseA1_mul_converseA2_mem_relFrattini

/-- Decidable membership in `relFrattini ConverseGroup converseConnSet`. -/
local instance instDecidableMemConverseRelFrattini :
    DecidablePred (· ∈ relFrattini ConverseGroup converseConnSet) :=
  fun g ↦ decidable_of_iff (g ∈ converseSubgroupM ∧ g ∈ converseSubgroupN)
    (by rw [converseRelFrattini_eq_inf]; rfl)

/-- The relative Frattini subgroup is generated by $a_1 a_2 = (1, 1, 0, 0)$. -/
theorem converseRelFrattini_eq_zpowers :
    relFrattini ConverseGroup converseConnSet = Subgroup.zpowers (converseA1 * converseA2) :=
  converseRelFrattini_eq_inf.trans converseSubgroupM_inf_N_eq_zpowers

/-- Explicit group isomorphism
$\Phi(G; C) \simeq^* \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$. -/
def converseRelFrattiniEquiv :
    relFrattini ConverseGroup converseConnSet ≃* Multiplicative (ZMod 2) where
  toFun x := Multiplicative.ofAdd (x.1.toAdd 0)
  invFun z :=
    ⟨if z.toAdd = 0 then 1 else converseA1 * converseA2, by
      split_ifs <;> [exact (relFrattini _ _).one_mem;
        exact converseA1_mul_converseA2_mem_relFrattini]⟩
  left_inv := fun ⟨g, hg⟩ ↦ Subtype.ext <| by
    have hcases : ∀ x : ConverseGroup, x ∈ converseSubgroupM → x ∈ converseSubgroupN →
        (if x.toAdd 0 = 0 then (1 : ConverseGroup) else converseA1 * converseA2) = x := by decide
    have hgMN : g ∈ converseSubgroupM ⊓ converseSubgroupN := converseRelFrattini_eq_inf ▸ hg
    exact hcases g hgMN.1 hgMN.2
  right_inv := by decide
  map_mul' _ _ := Multiplicative.toAdd.injective (by simp [toAdd_mul])

/-! ### 4. Normal Quotients $\Gamma_M$, $\Gamma_N$, and $\Gamma_\Phi$ (Proposition 5.2(c)) -/

/-- The Cayley graph $\Gamma = \mathrm{Cay}(G; C)$ is not normal edge-transitive. -/
theorem not_isNormalEdgeTransitiveCayley_converseConnSet :
    ¬ IsNormalEdgeTransitiveCayley converseConnSet := by
  rw [isNormalEdgeTransitiveCayley_iff_isTransitiveGenSet isInvClosedGenSet_converseConnSet]
  exact not_isTransitiveGenSet_converseConnSet

/-- Normal quotient Cayley graph $\Gamma_M := \mathrm{Cay}(G / M; (C + M) / M)$. -/
abbrev converseQuotGraphM : SimpleGraph (ConverseGroup ⧸ converseSubgroupM) :=
  cayleyGraph (ConverseGroup ⧸ converseSubgroupM)
    (quotientConnSet converseConnSet converseSubgroupM)

/-- Normal quotient Cayley graph $\Gamma_N := \mathrm{Cay}(G / N; (C + N) / N)$. -/
abbrev converseQuotGraphN : SimpleGraph (ConverseGroup ⧸ converseSubgroupN) :=
  cayleyGraph (ConverseGroup ⧸ converseSubgroupN)
    (quotientConnSet converseConnSet converseSubgroupN)

/-- Normal quotient Cayley graph
$\Gamma_\Phi := \mathrm{Cay}(G / \Phi(G; C); (C + \Phi) / \Phi)$. -/
abbrev converseQuotGraphPhi :
    SimpleGraph (ConverseGroup ⧸ relFrattini ConverseGroup converseConnSet) :=
  cayleyGraph (ConverseGroup ⧸ relFrattini ConverseGroup converseConnSet)
    (quotientConnSet converseConnSet (relFrattini ConverseGroup converseConnSet))

private lemma quotientConnSet_converseSubgroupM_eq_image_B :
    quotientConnSet converseConnSet converseSubgroupM =
      QuotientGroup.mk' converseSubgroupM '' converseSetB := by
  have hB_notMem : ∀ b ∈ converseSetB, b ∉ converseSubgroupM := by
    rintro b (rfl | rfl | rfl) <;> decide
  ext q
  simp only [mem_quotientConnSet_iff, Set.mem_image, QuotientGroup.mk'_apply]
  constructor
  · rintro ⟨⟨c, hcA | hcB, rfl⟩, hne1⟩
    · exact (hne1 ((QuotientGroup.eq_one_iff c).mpr (Subgroup.subset_closure hcA))).elim
    · exact ⟨c, hcB, rfl⟩
  · rintro ⟨b, hbB, rfl⟩
    exact ⟨⟨b, Or.inr hbB, rfl⟩, fun h1 ↦ hB_notMem b hbB ((QuotientGroup.eq_one_iff b).mp h1)⟩

private lemma quotientConnSet_converseSubgroupN_eq_image_A :
    quotientConnSet converseConnSet converseSubgroupN =
      QuotientGroup.mk' converseSubgroupN '' converseSetA := by
  have hA_notMem : ∀ a ∈ converseSetA, a ∉ converseSubgroupN := by
    rintro a (rfl | rfl) <;> decide
  have hB_mem : ∀ b ∈ converseSetB, b ∈ converseSubgroupN := by
    rintro b (rfl | rfl | rfl) <;> decide
  ext q
  simp only [mem_quotientConnSet_iff, Set.mem_image, QuotientGroup.mk'_apply]
  constructor
  · rintro ⟨⟨c, hcA | hcB, rfl⟩, hne1⟩
    · exact ⟨c, hcA, rfl⟩
    · exact (hne1 ((QuotientGroup.eq_one_iff c).mpr (hB_mem c hcB))).elim
  · rintro ⟨a, haA, rfl⟩
    exact ⟨⟨a, Or.inl haA, rfl⟩, fun h1 ↦ hA_notMem a haA ((QuotientGroup.eq_one_iff a).mp h1)⟩

/-- The normal quotient $\Gamma_M = \mathrm{Cay}(G / M; (C + M) / M)$ belongs to
$\mathsf{NormCayCS}$. -/
theorem isNormCayCS_quotient_converseSubgroupM :
    IsNormCayCS (quotientConnSet converseConnSet converseSubgroupM) := by
  have hM := converseSubgroupM_mem_maxInvNormalProperSubgroups
  have hCS := isCharacteristicallySimple_quotient_of_mem_maxInvNormalProperSubgroups hM
  have hInvGen :=
    isInvClosedGenSet_quotientConnSet isInvClosedGenSet_converseConnSet hM.prop.2.1
  refine ⟨inferInstance, hCS.toNontrivial, hCS, hInvGen,
    (isNormalEdgeTransitiveCayley_iff_isTransitiveGenSet hInvGen).mpr ⟨hInvGen,
      Or.inl fun q hq q' hq' ↦ ?_⟩⟩
  rw [quotientConnSet_converseSubgroupM_eq_image_B] at hq hq'
  obtain ⟨b, hb, rfl⟩ := hq
  obtain ⟨b', hb', rfl⟩ := hq'
  have htransB : ∃ σ : autSetStab ConverseGroup converseConnSet, σ.1 b = b' := by
    rcases hb with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;>
      [exact ⟨1, rfl⟩; exact ⟨tau2Stab, by simp [tau2Stab]⟩;
        exact ⟨tau2Stab ^ 2, by simp [tau2Stab, pow_two, MulAut.mul_apply]⟩;
        exact ⟨tau2Stab ^ 2, by simp [tau2Stab, pow_two, MulAut.mul_apply]⟩; exact ⟨1, rfl⟩;
        exact ⟨tau2Stab, by simp [tau2Stab]⟩; exact ⟨tau2Stab, by simp [tau2Stab]⟩;
        exact ⟨tau2Stab ^ 2, by simp [tau2Stab, pow_two, MulAut.mul_apply]⟩; exact ⟨1, rfl⟩]
  obtain ⟨σ, hσ⟩ := htransB
  exact ⟨quotientMulAut hM.prop.2.2 σ, quotientMulAut_mem_autSetStab hM.prop.2.2 σ,
    by rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, quotientMulAut_apply_mk, hσ]⟩

/-- The normal quotient $\Gamma_N = \mathrm{Cay}(G / N; (C + N) / N)$ belongs to
$\mathsf{NormCayCS}$. -/
theorem isNormCayCS_quotient_converseSubgroupN :
    IsNormCayCS (quotientConnSet converseConnSet converseSubgroupN) := by
  have hN := converseSubgroupN_mem_maxInvNormalProperSubgroups
  have hCS := isCharacteristicallySimple_quotient_of_mem_maxInvNormalProperSubgroups hN
  have hInvGen :=
    isInvClosedGenSet_quotientConnSet isInvClosedGenSet_converseConnSet hN.prop.2.1
  refine ⟨inferInstance, hCS.toNontrivial, hCS, hInvGen,
    (isNormalEdgeTransitiveCayley_iff_isTransitiveGenSet hInvGen).mpr ⟨hInvGen,
      Or.inl fun q hq q' hq' ↦ ?_⟩⟩
  rw [quotientConnSet_converseSubgroupN_eq_image_A] at hq hq'
  obtain ⟨a, ha, rfl⟩ := hq
  obtain ⟨a', ha', rfl⟩ := hq'
  have htransA : ∃ σ : autSetStab ConverseGroup converseConnSet, σ.1 a = a' := by
    rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl <;>
      [exact ⟨1, rfl⟩; exact ⟨tau1Stab, by simp [tau1Stab]⟩;
        exact ⟨tau1Stab, by simp [tau1Stab]⟩; exact ⟨1, rfl⟩]
  obtain ⟨σ, hσ⟩ := htransA
  exact ⟨quotientMulAut hN.prop.2.2 σ, quotientMulAut_mem_autSetStab hN.prop.2.2 σ,
    by rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, quotientMulAut_apply_mk, hσ]⟩

private def quotMProjHom : ConverseGroup →* Multiplicative (Fin 2 → ZMod 2) where
  toFun g :=
    Multiplicative.ofAdd ![g.toAdd 0 + g.toAdd 1 + g.toAdd 3, g.toAdd 0 + g.toAdd 1 + g.toAdd 2]
  map_one' := by decide
  map_mul' _ _ := Multiplicative.toAdd.injective (funext fun i ↦ by
    fin_cases i <;> simp [toAdd_mul] <;> abel)

private lemma quotMProjHom_eq_one_of_mem {g : ConverseGroup} (hg : g ∈ converseSubgroupM) :
    quotMProjHom g = 1 := by
  obtain ⟨h2, h3⟩ := mem_converseSubgroupM_iff.mp hg
  exact Multiplicative.toAdd.injective
    (funext fun i ↦ by fin_cases i <;> simp [quotMProjHom, h2, h3, zmod2_add_self])

private def quotMMulEquiv :
    ConverseGroup ⧸ converseSubgroupM ≃* Multiplicative (Fin 2 → ZMod 2) where
  toFun := QuotientGroup.lift converseSubgroupM quotMProjHom fun _ hg ↦
    quotMProjHom_eq_one_of_mem hg
  invFun u := QuotientGroup.mk (Multiplicative.ofAdd ![u.toAdd 0, u.toAdd 1, u.toAdd 0, u.toAdd 1])
  left_inv q := Quotient.inductionOn' q fun g ↦ by
    change QuotientGroup.mk (Multiplicative.ofAdd ![(quotMProjHom g).toAdd 0,
      (quotMProjHom g).toAdd 1, (quotMProjHom g).toAdd 0, (quotMProjHom g).toAdd 1]) =
      QuotientGroup.mk g
    rw [QuotientGroup.eq]
    exact (by decide : ∀ x : ConverseGroup, (Multiplicative.ofAdd
      ![(quotMProjHom x).toAdd 0, (quotMProjHom x).toAdd 1,
        (quotMProjHom x).toAdd 0, (quotMProjHom x).toAdd 1])⁻¹ * x ∈ converseSubgroupM) g
  right_inv u := by change quotMProjHom _ = u; revert u; decide
  map_mul' := map_mul _

theorem converseQuotGraphM_eq_top : converseQuotGraphM = ⊤ := by
  have hInv := isNormCayCS_quotient_converseSubgroupM.2.2.2.1.isInvClosedSet
  have hall : ∀ q : ConverseGroup ⧸ converseSubgroupM,
      q ∈ quotientConnSet converseConnSet converseSubgroupM ↔ q ≠ 1 := fun q ↦ by
    refine ⟨fun h ↦ h.2, fun hne ↦ ?_⟩
    rw [quotientConnSet_converseSubgroupM_eq_image_B]
    have hhit : ∀ u : Multiplicative (Fin 2 → ZMod 2), u ≠ 1 →
        u = quotMProjHom converseB1 ∨ u = quotMProjHom converseB2 ∨
          u = quotMProjHom converseB3 := by decide
    have hu_ne : quotMMulEquiv q ≠ 1 :=
      fun h1 ↦ hne (quotMMulEquiv.injective (h1.trans (map_one _).symm))
    rcases hhit (quotMMulEquiv q) hu_ne with h | h | h
    · exact ⟨converseB1, Or.inl rfl, quotMMulEquiv.injective h.symm⟩
    · exact ⟨converseB2, Or.inr (Or.inl rfl), quotMMulEquiv.injective h.symm⟩
    · exact ⟨converseB3, Or.inr (Or.inr rfl), quotMMulEquiv.injective h.symm⟩
  ext x y
  rw [cayleyGraph_adj_iff_mul_inv_mem hInv, hall, SimpleGraph.top_adj, ne_eq, mul_inv_eq_one]

/-- Decidable adjacency on `converseQuotGraphM`. -/
local instance instDecidableRelConverseQuotGraphM : DecidableRel converseQuotGraphM.Adj :=
  fun x y ↦ decidable_of_iff (x ≠ y) (by rw [converseQuotGraphM_eq_top, SimpleGraph.top_adj])

/-- Graph isomorphism $\Gamma_M \simeq_g K_4$ (`⊤ : SimpleGraph (Fin 4)`). -/
def converseQuotGraphMIsoTop : converseQuotGraphM ≃g (⊤ : SimpleGraph (Fin 4)) := by
  let eFin4 : Multiplicative (Fin 2 → ZMod 2) ≃ Fin 4 :=
    { toFun := fun u ↦ ⟨(u.toAdd 0).val + 2 * (u.toAdd 1).val, by
        have h0 := ZMod.val_lt (u.toAdd 0); have h1 := ZMod.val_lt (u.toAdd 1); omega⟩
      invFun := ![Multiplicative.ofAdd ![0, 0], Multiplicative.ofAdd ![1, 0],
        Multiplicative.ofAdd ![0, 1], Multiplicative.ofAdd ![1, 1]]
      left_inv := by decide
      right_inv := by decide }
  refine { toEquiv := quotMMulEquiv.toEquiv.trans eFin4, map_rel_iff' := fun {x y} ↦ ?_ }
  rw [converseQuotGraphM_eq_top, SimpleGraph.top_adj, SimpleGraph.top_adj]
  exact (Equiv.injective _).ne_iff

private lemma converseParityHom_eq_one_of_mem {g : ConverseGroup} (hg : g ∈ converseSubgroupN) :
    converseParityHom g = 1 :=
  Multiplicative.toAdd.injective (mem_converseSubgroupN_iff.mp hg)

private def quotNMulEquiv :
    ConverseGroup ⧸ converseSubgroupN ≃* Multiplicative (ZMod 2) where
  toFun := QuotientGroup.lift converseSubgroupN converseParityHom
    fun _ hg ↦ converseParityHom_eq_one_of_mem hg
  invFun z := if z.toAdd = 0 then 1 else QuotientGroup.mk converseA1
  left_inv q := Quotient.inductionOn' q fun g ↦ by
    change (if (converseParityHom g).toAdd = 0 then 1 else QuotientGroup.mk converseA1) =
      QuotientGroup.mk g
    split_ifs with h0
    · symm; rw [QuotientGroup.eq_one_iff, mem_converseSubgroupN_iff]; exact h0
    · rw [QuotientGroup.eq]
      exact (by decide : ∀ x : ConverseGroup, (converseParityHom x).toAdd ≠ 0 →
        converseA1⁻¹ * x ∈ converseSubgroupN) g h0
  right_inv z := by
    dsimp only; split_ifs with h0
    · rw [map_one]; exact Multiplicative.toAdd.injective h0.symm
    · change converseParityHom converseA1 = z
      exact (by decide : ∀ w : Multiplicative (ZMod 2),
        w.toAdd ≠ 0 → converseParityHom converseA1 = w) z h0
  map_mul' := map_mul _

theorem converseQuotGraphN_eq_top : converseQuotGraphN = ⊤ := by
  have hInv := isNormCayCS_quotient_converseSubgroupN.2.2.2.1.isInvClosedSet
  have hall : ∀ q : ConverseGroup ⧸ converseSubgroupN,
      q ∈ quotientConnSet converseConnSet converseSubgroupN ↔ q ≠ 1 := fun q ↦ by
    refine ⟨fun h ↦ h.2, fun hne ↦ ?_⟩
    rw [quotientConnSet_converseSubgroupN_eq_image_A]
    have hhit : ∀ z : Multiplicative (ZMod 2), z ≠ 1 → z = converseParityHom converseA1 := by
      decide
    have hz_ne : quotNMulEquiv q ≠ 1 :=
      fun h1 ↦ hne (quotNMulEquiv.injective (h1.trans (map_one _).symm))
    exact ⟨converseA1, Or.inl rfl, quotNMulEquiv.injective (hhit _ hz_ne).symm⟩
  ext x y
  rw [cayleyGraph_adj_iff_mul_inv_mem hInv, hall, SimpleGraph.top_adj, ne_eq, mul_inv_eq_one]

/-- Decidable adjacency on `converseQuotGraphN`. -/
local instance instDecidableRelConverseQuotGraphN : DecidableRel converseQuotGraphN.Adj :=
  fun x y ↦ decidable_of_iff (x ≠ y) (by rw [converseQuotGraphN_eq_top, SimpleGraph.top_adj])

/-- Graph isomorphism $\Gamma_N \simeq_g K_2$ (`⊤ : SimpleGraph (Fin 2)`). -/
def converseQuotGraphNIsoTop : converseQuotGraphN ≃g (⊤ : SimpleGraph (Fin 2)) := by
  let eFin2 : Multiplicative (ZMod 2) ≃ Fin 2 :=
    { toFun := fun z ↦ ⟨z.toAdd.val, ZMod.val_lt z.toAdd⟩
      invFun := ![Multiplicative.ofAdd 0, Multiplicative.ofAdd 1]
      left_inv := by decide
      right_inv := by decide }
  refine { toEquiv := quotNMulEquiv.toEquiv.trans eFin2, map_rel_iff' := fun {x y} ↦ ?_ }
  rw [converseQuotGraphN_eq_top, SimpleGraph.top_adj, SimpleGraph.top_adj]
  exact (Equiv.injective _).ne_iff

private def quotPhiProjHom : ConverseGroup →* Multiplicative (Fin 3 → ZMod 2) where
  toFun g := Multiplicative.ofAdd ![g.toAdd 0 + g.toAdd 1, g.toAdd 2, g.toAdd 3]
  map_one' := by decide
  map_mul' _ _ := Multiplicative.toAdd.injective (funext fun i ↦ by
    fin_cases i <;> simp [toAdd_mul]; abel)

private lemma quotPhiProjHom_eq_one_of_mem {g : ConverseGroup}
    (hg : g ∈ relFrattini ConverseGroup converseConnSet) : quotPhiProjHom g = 1 := by
  have hgMN : g ∈ converseSubgroupM ⊓ converseSubgroupN := converseRelFrattini_eq_inf ▸ hg
  exact (by decide : ∀ x : ConverseGroup, x ∈ converseSubgroupM → x ∈ converseSubgroupN →
    quotPhiProjHom x = 1) g hgMN.1 hgMN.2

private def quotPhiMulEquiv :
    ConverseGroup ⧸ relFrattini ConverseGroup converseConnSet ≃*
      Multiplicative (Fin 3 → ZMod 2) where
  toFun := QuotientGroup.lift (relFrattini ConverseGroup converseConnSet) quotPhiProjHom
    fun _ hg ↦ quotPhiProjHom_eq_one_of_mem hg
  invFun w := QuotientGroup.mk (Multiplicative.ofAdd ![w.toAdd 0, 0, w.toAdd 1, w.toAdd 2])
  left_inv q := Quotient.inductionOn' q fun g ↦ by
    change QuotientGroup.mk (Multiplicative.ofAdd ![(quotPhiProjHom g).toAdd 0, 0,
      (quotPhiProjHom g).toAdd 1, (quotPhiProjHom g).toAdd 2]) = QuotientGroup.mk g
    rw [QuotientGroup.eq, converseRelFrattini_eq_inf, Subgroup.mem_inf]
    exact (by decide : ∀ x : ConverseGroup,
      (Multiplicative.ofAdd ![(quotPhiProjHom x).toAdd 0, 0, (quotPhiProjHom x).toAdd 1,
        (quotPhiProjHom x).toAdd 2])⁻¹ * x ∈ converseSubgroupM ∧
      (Multiplicative.ofAdd ![(quotPhiProjHom x).toAdd 0, 0, (quotPhiProjHom x).toAdd 1,
        (quotPhiProjHom x).toAdd 2])⁻¹ * x ∈ converseSubgroupN) g
  right_inv w := by change quotPhiProjHom _ = w; revert w; decide
  map_mul' := map_mul _

private def zmod2EquivBool : ZMod 2 ≃ Bool where
  toFun z := decide (z = 1)
  invFun b := if b then 1 else 0
  left_inv := by decide
  right_inv := by decide

private lemma image_quotPhiMulEquiv_quotientConnSet :
    quotPhiMulEquiv '' quotientConnSet converseConnSet
        (relFrattini ConverseGroup converseConnSet) =
      {Multiplicative.ofAdd ![1, 1, 1], Multiplicative.ofAdd ![1, 1, 0],
        Multiplicative.ofAdd ![1, 0, 1], Multiplicative.ofAdd ![0, 1, 1]} := by
  have hmk : ∀ g : ConverseGroup,
      quotPhiMulEquiv (g : ConverseGroup ⧸ relFrattini ConverseGroup converseConnSet) =
        quotPhiProjHom g := fun _ ↦ rfl
  ext u
  simp only [Set.mem_image, mem_quotientConnSet_iff, QuotientGroup.mk'_apply,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, ⟨⟨c, hc, rfl⟩, _⟩, rfl⟩
    rw [hmk]; rcases mem_converseConnSet_iff.mp hc with rfl | rfl | rfl | rfl | rfl <;> decide
  · have hcheck : ∀ c ∈ converseConnSet, quotPhiProjHom c ≠ 1 →
        quotPhiProjHom c ∈ quotPhiMulEquiv ''
          quotientConnSet converseConnSet (relFrattini ConverseGroup converseConnSet) :=
      fun c hc hne ↦ ⟨(c : ConverseGroup ⧸ relFrattini ConverseGroup converseConnSet),
        ⟨⟨c, hc, rfl⟩, fun h1 ↦ hne (by rw [← hmk c, h1, map_one])⟩, hmk c⟩
    rintro (rfl | rfl | rfl | rfl)
    · exact (by decide : quotPhiProjHom converseA1 = Multiplicative.ofAdd ![1, 1, 1]) ▸
        hcheck converseA1 (Or.inl (Or.inl rfl)) (by decide)
    · exact (by decide : quotPhiProjHom converseB1 = Multiplicative.ofAdd ![1, 1, 0]) ▸
        hcheck converseB1 (Or.inr (Or.inl rfl)) (by decide)
    · exact (by decide : quotPhiProjHom converseB2 = Multiplicative.ofAdd ![1, 0, 1]) ▸
        hcheck converseB2 (Or.inr (Or.inr (Or.inl rfl))) (by decide)
    · exact (by decide : quotPhiProjHom converseB3 = Multiplicative.ofAdd ![0, 1, 1]) ▸
        hcheck converseB3 (Or.inr (Or.inr (Or.inr rfl))) (by decide)

/-- Graph isomorphism $\Gamma_\Phi \simeq_g Q_3^c$ identifying $\Gamma_\Phi$ with the complement
of the $3$-dimensional cube graph `SimpleGraph.hypercubeGraph 3`. -/
def converseQuotGraphPhiIsoComplHypercube :
    converseQuotGraphPhi ≃g (SimpleGraph.hypercubeGraph 3)ᶜ := by
  have hPhi_ne_top := (relFrattini_mem_invNormalProperSubgroups converseConnSet).2.1
  have hInv :=
    (isInvClosedGenSet_quotientConnSet isInvClosedGenSet_converseConnSet hPhi_ne_top).isInvClosedSet
  let eBit : Multiplicative (Fin 3 → ZMod 2) ≃ (Fin 3 → Bool) :=
    Multiplicative.toAdd.trans (Equiv.piCongrRight fun _ ↦ zmod2EquivBool)
  let eTot : ConverseGroup ⧸ relFrattini ConverseGroup converseConnSet ≃ (Fin 3 → Bool) :=
    quotPhiMulEquiv.toEquiv.trans eBit
  refine { toEquiv := eTot, map_rel_iff' := fun {x y} ↦ ?_ }
  rw [SimpleGraph.compl_adj, SimpleGraph.hypercubeGraph_adj, cayleyGraph_adj_iff_mul_inv_mem hInv]
  let u : Fin 3 → ZMod 2 := (quotPhiMulEquiv x).toAdd
  let v : Fin 3 → ZMod 2 := (quotPhiMulEquiv y).toAdd
  have huv_mem : x * y⁻¹ ∈
      quotientConnSet converseConnSet (relFrattini ConverseGroup converseConnSet) ↔
      Multiplicative.ofAdd (u + v) ∈
        ({Multiplicative.ofAdd ![1, 1, 1], Multiplicative.ofAdd ![1, 1, 0],
          Multiplicative.ofAdd ![1, 0, 1], Multiplicative.ofAdd ![0, 1, 1]} :
          Set (Multiplicative (Fin 3 → ZMod 2))) := by
    have h1 : x * y⁻¹ ∈
        quotientConnSet converseConnSet (relFrattini ConverseGroup converseConnSet) ↔
        quotPhiMulEquiv (x * y⁻¹) ∈
          quotPhiMulEquiv '' quotientConnSet converseConnSet
            (relFrattini ConverseGroup converseConnSet) :=
      ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, hz, hzeq⟩ ↦ quotPhiMulEquiv.injective hzeq ▸ hz⟩
    rw [h1, image_quotPhiMulEquiv_quotientConnSet, map_mul, map_inv]
    have hinv_eq : (quotPhiMulEquiv y)⁻¹ = quotPhiMulEquiv y :=
      Multiplicative.toAdd.injective (funext fun i ↦ zmod2_neg_eq_self (v i))
    rw [hinv_eq]; rfl
  have hne_iff : eTot x ≠ eTot y ↔ u ≠ v :=
    eTot.injective.ne_iff.trans
      (quotPhiMulEquiv.injective.ne_iff.symm.trans Multiplicative.toAdd.injective.ne_iff.symm)
  have hbit_eq : ∀ i : Fin 3, eTot x i = eTot y i ↔ u i = v i := fun _ ↦
    zmod2EquivBool.injective.eq_iff
  have hbit_ne : ∀ i : Fin 3, eTot x i ≠ eTot y i ↔ u i ≠ v i := fun _ ↦
    zmod2EquivBool.injective.ne_iff
  simp only [hne_iff, hbit_eq, hbit_ne, huv_mem]
  let d : Fin 3 → ZMod 2 := u + v
  have hd_zero : ∀ i : Fin 3, u i = v i ↔ d i = 0 := fun i ↦ by
    dsimp [d]; generalize u i = a; generalize v i = b; revert a b; decide
  have hd_ne : ∀ i : Fin 3, u i ≠ v i ↔ d i = 1 := fun i ↦ by
    dsimp [d]; generalize u i = a; generalize v i = b; revert a b; decide
  have huv_ne : u ≠ v ↔ d ≠ 0 := by simp [funext_iff, hd_zero]
  simp only [huv_ne, hd_zero, hd_ne]
  have hcube : ∀ w : Fin 3 → ZMod 2,
      (w ≠ 0 ∧ ¬ ∃ i : Fin 3, w i = 1 ∧ ∀ j : Fin 3, j ≠ i → w j = 0) ↔
        w = ![1, 1, 1] ∨ w = ![1, 1, 0] ∨ w = ![1, 0, 1] ∨ w = ![0, 1, 1] := by decide
  change (d ≠ 0 ∧ ¬ ∃ i, d i = 1 ∧ ∀ j, j ≠ i → d j = 0) ↔ Multiplicative.ofAdd d ∈ _
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, Multiplicative.ofAdd.injective.eq_iff]
    using hcube d

/-- Decidable adjacency on `converseQuotGraphPhi`. -/
local instance instDecidableRelConverseQuotGraphPhi : DecidableRel converseQuotGraphPhi.Adj :=
  fun x y ↦ decidable_of_iff
    ((SimpleGraph.hypercubeGraph 3)ᶜ.Adj
      (converseQuotGraphPhiIsoComplHypercube x) (converseQuotGraphPhiIsoComplHypercube y))
    converseQuotGraphPhiIsoComplHypercube.map_adj_iff

/-- The normal quotient graph $\Gamma_\Phi$ is regular of degree $4$. -/
theorem isRegularOfDegree_converseQuotGraphPhi :
    converseQuotGraphPhi.IsRegularOfDegree 4 := fun v ↦ by
  rw [← converseQuotGraphPhiIsoComplHypercube.degree_eq v, SimpleGraph.degree_compl,
    SimpleGraph.degree_hypercubeGraph]; simp

/-! ### 5. Failure of the Subdirect Graph Isomorphism (Proposition 5.2(d)) -/

theorem converseSubgroupM_sup_N_eq_top : converseSubgroupM ⊔ converseSubgroupN = ⊤ := by
  have ha1_notN : converseA1 ∉ converseSubgroupN := by decide
  have ha1_sup : converseA1 ∈ converseSubgroupM ⊔ converseSubgroupN :=
    Subgroup.mem_sup_left (Subgroup.subset_closure (Or.inl rfl))
  exact isCoatom_converseSubgroupN.2 _
    (lt_of_le_of_ne le_sup_right fun heq ↦ ha1_notN (heq ▸ ha1_sup))

/-- Canonical quotient group isomorphism
$G / \Phi(G; C) \simeq^* (G / M) \times (G / N)$ induced by $g \mapsto (gM, gN)$. -/
noncomputable def converseQuotPhiEquivProd :
    ConverseGroup ⧸ relFrattini ConverseGroup converseConnSet ≃*
      (ConverseGroup ⧸ converseSubgroupM) × (ConverseGroup ⧸ converseSubgroupN) :=
  (QuotientGroup.quotientMulEquivOfEq converseRelFrattini_eq_inf).trans
    (QuotientGroup.quotientInfMulEquivProdOfSupEqTop converseSubgroupM_sup_N_eq_top)

@[simp, grind =]
theorem converseQuotPhiEquivProd_mk (g : ConverseGroup) :
    converseQuotPhiEquivProd
        (g : ConverseGroup ⧸ relFrattini ConverseGroup converseConnSet) =
      ((g : ConverseGroup ⧸ converseSubgroupM), (g : ConverseGroup ⧸ converseSubgroupN)) := by
  simp [converseQuotPhiEquivProd, QuotientGroup.quotientInfMulEquivProdOfSupEqTop_mk]

/-- The `$b_3$-type` pair $\{1, b_3 \Phi\}$ is an edge of $\Gamma_\Phi$. -/
theorem adj_converseQuotGraphPhi_one_converseB3 :
    converseQuotGraphPhi.Adj 1
      (converseB3 : ConverseGroup ⧸ relFrattini ConverseGroup converseConnSet) := by
  have hPhi_ne_top : relFrattini ConverseGroup converseConnSet ≠ ⊤ :=
    (relFrattini_mem_invNormalProperSubgroups converseConnSet).2.1
  have hInv : IsInvClosedSet
      (quotientConnSet converseConnSet (relFrattini ConverseGroup converseConnSet)) :=
    (isInvClosedGenSet_quotientConnSet isInvClosedGenSet_converseConnSet hPhi_ne_top).isInvClosedSet
  rw [cayleyGraph_adj_iff_rev_mul_inv_mem hInv, inv_one, mul_one, mem_quotientConnSet_iff]
  exact ⟨⟨converseB3, Or.inr (Or.inr (Or.inr rfl)), rfl⟩,
    fun h1 ↦ absurd ((QuotientGroup.eq_one_iff converseB3).mp h1) (by decide)⟩

/-- Because $b_3 \in N$, the coset $b_3 N$ is the identity in $G / N$. -/
theorem converseB3_mk_converseSubgroupN_eq_one :
    (converseB3 : ConverseGroup ⧸ converseSubgroupN) = 1 :=
  (QuotientGroup.eq_one_iff converseB3).mpr (by decide)

/-- The group isomorphism `converseQuotPhiEquivProd` fails to map the edge $\{1, b_3 \Phi\}$ of
$\Gamma_\Phi$ to an edge of $\Gamma_M \times \Gamma_N$, because its second coordinate projects to a
loop in $\Gamma_N$. -/
theorem not_adj_tensorProd_converseQuotPhiEquivProd_converseB3 :
    ¬ (converseQuotGraphM.tensorProd converseQuotGraphN).Adj
        (converseQuotPhiEquivProd 1)
        (converseQuotPhiEquivProd
          (converseB3 : ConverseGroup ⧸ relFrattini ConverseGroup converseConnSet)) := by
  intro hadj
  rw [map_one, converseQuotPhiEquivProd_mk, converseB3_mk_converseSubgroupN_eq_one,
    SimpleGraph.tensorProd_adj] at hadj
  exact converseQuotGraphN.loopless.irrefl 1 hadj.2

/-- The direct product graph $\Gamma_M \times \Gamma_N \cong K_4 \times K_2$ is regular of
degree $3$. -/
theorem isRegularOfDegree_tensorProd_converseQuotGraphs :
    (converseQuotGraphM.tensorProd converseQuotGraphN).IsRegularOfDegree 3 := by
  have hdegM : ∀ u : ConverseGroup ⧸ converseSubgroupM, converseQuotGraphM.degree u = 3 :=
    fun u ↦ (converseQuotGraphMIsoTop.degree_eq u).symm.trans
      ((by decide : ∀ k : Fin 4, (⊤ : SimpleGraph (Fin 4)).degree k = 3) _)
  have hdegN : ∀ v : ConverseGroup ⧸ converseSubgroupN, converseQuotGraphN.degree v = 1 :=
    fun v ↦ (converseQuotGraphNIsoTop.degree_eq v).symm.trans
      ((by decide : ∀ k : Fin 2, (⊤ : SimpleGraph (Fin 2)).degree k = 1) _)
  rintro ⟨u, v⟩
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  have hEquiv : (converseQuotGraphM.tensorProd converseQuotGraphN).neighborSet (u, v) ≃
      converseQuotGraphM.neighborSet u × converseQuotGraphN.neighborSet v :=
    { toFun := fun w ↦ ⟨⟨w.1.1, (SimpleGraph.tensorProd_adj.mp w.2).1⟩,
        ⟨w.1.2, (SimpleGraph.tensorProd_adj.mp w.2).2⟩⟩
      invFun := fun pq ↦ ⟨(pq.1.1, pq.2.1), SimpleGraph.tensorProd_adj.mpr ⟨pq.1.2, pq.2.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr hEquiv, Fintype.card_prod, SimpleGraph.card_neighborSet_eq_degree,
    SimpleGraph.card_neighborSet_eq_degree, hdegM u, hdegN v]

private lemma not_exists_injective_hom_converseQuotGraphPhi_tensorProd :
    ¬ ∃ f : converseQuotGraphPhi →g converseQuotGraphM.tensorProd converseQuotGraphN,
      Function.Injective f := by
  rintro ⟨f, hf⟩
  have hdeg4 := isRegularOfDegree_converseQuotGraphPhi 1
  have hdeg3 := isRegularOfDegree_tensorProd_converseQuotGraphs (f 1)
  have hle : converseQuotGraphPhi.degree 1 ≤
      (converseQuotGraphM.tensorProd converseQuotGraphN).degree (f 1) := by
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
    exact Fintype.card_le_of_injective (fun y ↦ ⟨f y.1, f.map_adj y.2⟩)
      fun a b hab ↦ Subtype.ext (hf (Subtype.ext_iff.mp hab))
  omega

/-- No graph embedding exists from $\Gamma_\Phi$ into $\Gamma_M \times \Gamma_N$. -/
theorem isEmpty_embedding_converseQuotGraphPhi_tensorProd :
    IsEmpty (converseQuotGraphPhi ↪g converseQuotGraphM.tensorProd converseQuotGraphN) :=
  ⟨fun f ↦ not_exists_injective_hom_converseQuotGraphPhi_tensorProd ⟨f.toHom, f.injective⟩⟩

/-- No subgraph $H$ of the direct product $\Gamma_M \times \Gamma_N$ is isomorphic as a graph to
$\Gamma_\Phi$. -/
theorem not_exists_subgraph_iso_converseQuotGraphPhi :
    ¬ ∃ H : (converseQuotGraphM.tensorProd converseQuotGraphN).Subgraph,
      Nonempty (converseQuotGraphPhi ≃g H.coe) := by
  rintro ⟨H, ⟨e⟩⟩
  let incl : H.coe →g converseQuotGraphM.tensorProd converseQuotGraphN :=
    { toFun := Subtype.val, map_rel' := H.coe_adj_sub _ _ }
  exact not_exists_injective_hom_converseQuotGraphPhi_tensorProd
    ⟨incl.comp e.toHom, Subtype.val_injective.comp e.injective⟩

end Papers.arxiv_2102_10876

end
