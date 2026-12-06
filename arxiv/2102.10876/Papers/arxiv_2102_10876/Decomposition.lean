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

public import Papers.arxiv_2102_10876.Defs
public import PaperLib.Combinatorics.SimpleGraph.TensorPower
public import PaperLib.GroupTheory.QuotientGroup.Subdirect
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Normalizer Structure, Full Subdirect Graph Decompositions, and Transitive Generating Sets

Formalization of Godsil's Cayley normalizer property, Section 3, and Theorem 1.2 of Behnam
Khosravi and Cheryl E. Praeger, *Normal edge-transitive Cayley graphs and Frattini-like
subgroups* (`arXiv:2102.10876v1`), under standard Lean axioms.

## Main declarations

* **Cayley normalizer and regularity**:
  `Papers.arxiv_2102_10876.rightRegSubgroup_transitive`,
  `Papers.arxiv_2102_10876.eq_one_of_mem_rightRegSubgroup_of_apply_eq`,
  `Papers.arxiv_2102_10876.rightRegSubgroup_regular`,
  `Papers.arxiv_2102_10876.normalizer_rightRegSubgroup_eq_cayleyNormalizer`,
  `Papers.arxiv_2102_10876.cayleyNormalizerSemidirectEquiv`,
  `Papers.arxiv_2102_10876.isRegularOfDegree_cayleyGraph`.
* **Graph epimorphisms, full subdirect products, and Cayley products**:
  `Papers.arxiv_2102_10876.IsGraphEpimorphism`,
  `Papers.arxiv_2102_10876.IsFullGraphHom`,
  `Papers.arxiv_2102_10876.IsFullGraphEpimorphism`,
  `Papers.arxiv_2102_10876.isFullGraphHom_and_bijective_iff_exists_iso`,
  `Papers.arxiv_2102_10876.subgraphPiProj`,
  `Papers.arxiv_2102_10876.IsSubdirectProductGraph`,
  `Papers.arxiv_2102_10876.IsFullSubdirectProductGraph`,
  `Papers.arxiv_2102_10876.cayleyGraph_pi_eq_piTensorProd`,
  `Papers.arxiv_2102_10876.cayleyGraph_fin_eq_piTensorProd`,
  `Papers.arxiv_2102_10876.cayleyGraph_prod_eq_tensorProd`.
* **Full subdirect product decomposition and quotient valency modulo $\Phi(G; C)$**:
  `Papers.arxiv_2102_10876.IsMaxQuotientSubdirectDecomp`,
  `Papers.arxiv_2102_10876.exists_maxQuotientSubdirectDecomp_and_isLeast_relFrattini`,
  `Papers.arxiv_2102_10876.isLeast_maxQuotientSubdirectDecomp_iff_eq_relFrattini`,
  `Papers.arxiv_2102_10876.relFrattini_subdirect_decomposition`,
  `Papers.arxiv_2102_10876.cayleyGraph_subdirect_decomposition_of_relFrattini_eq_bot`,
  `Papers.arxiv_2102_10876.exists_card_quotientConnSet_relFrattini_mul_eq`.
* **Transitive generating sets, product-generation criterion, counterexample, and repair**:
  `Papers.arxiv_2102_10876.transitiveGenSets`,
  `Papers.arxiv_2102_10876.image_mem_transitiveGenSets`,
  `Papers.arxiv_2102_10876.image_image_transitiveGenSets`,
  `Papers.arxiv_2102_10876.not_mem_transitiveGenSets_prod_zmod_two`,
  `Papers.arxiv_2102_10876.isBipartite_cayleyGraph_iff_closure_mul_self_ne_top`,
  `Papers.arxiv_2102_10876.closure_prod_eq_top_iff_closure_mul_self_eq_top`,
  `Papers.arxiv_2102_10876.closure_prod_eq_top_iff_not_isBipartite`,
  `Papers.arxiv_2102_10876.mem_transitiveGenSets_prod_of_closure_mul_self_eq_top`,
  `Papers.arxiv_2102_10876.mem_transitiveGenSets_prod_iff_of_transitive_left_or_right`.

## Source correspondence

Corresponds to `main.tex` (Section 1 lines 171–226 and Section 3
lines 398–540):
* Section 1 (lines 176–180): vertex regularity of $G_R$ (`rightRegSubgroup_transitive`,
  `eq_one_of_mem_rightRegSubgroup_of_apply_eq`, `rightRegSubgroup_regular`), Godsil's normalizer
  theorem (`normalizer_rightRegSubgroup_eq_cayleyNormalizer`), the semidirect product
  description $N(G; C) \cong G \rtimes \mathrm{Aut}(G; C)$ (`cayleyNormalizerSemidirectEquiv`),
  and Cayley valency (`isRegularOfDegree_cayleyGraph`).
* Subsection 3.1 (``, lines 403–415): `IsGraphEpimorphism`,
  `IsFullGraphHom`, `IsFullGraphEpimorphism`, `isFullGraphHom_and_bijective_iff_exists_iso`,
  `subgraphPiProj`, `IsSubdirectProductGraph`, `IsFullSubdirectProductGraph`.
* Lemma 3.1 (``, lines 419–431): `cayleyGraph_pi_eq_piTensorProd`,
  `cayleyGraph_fin_eq_piTensorProd`, `cayleyGraph_prod_eq_tensorProd`.
* Theorem 3.2 (``, lines 436–504): `IsMaxQuotientSubdirectDecomp`,
  `exists_maxQuotientSubdirectDecomp_and_isLeast_relFrattini`,
  `isLeast_maxQuotientSubdirectDecomp_iff_eq_relFrattini`.
* Theorem 1.2 (``, lines 190–197, 508–512), Remark 1.3 (lines
  200–204), and Remark 1.5(b) (lines 224–225): `relFrattini_subdirect_decomposition`,
  `cayleyGraph_subdirect_decomposition_of_relFrattini_eq_bot`,
  `exists_card_quotientConnSet_relFrattini_mul_eq`.
* Subsection 3.3 and Lemma 3.3 (``, lines 514–535): `transitiveGenSets`,
  `image_mem_transitiveGenSets`, `image_image_transitiveGenSets` (part (a)), and the
  counterexample and sharp repair for part (b) below.

## Formalization Notes

In Lemma 3.3(b) (``, lines 522–523 and proof line 531 of `arXiv:2102.10876v1`), the
paper claims that for nontrivial finite groups $G, H$ with $C \in \mathcal{T}(G)$ and
$D \in \mathcal{T}(H)$ such that $\mathrm{Aut}(G; C)$ is transitive on $C$ or $\mathrm{Aut}(H; D)$
is transitive on $D$, the Cartesian product $C \times D$ generates $G \times H$ and therefore
lies in $\mathcal{T}(G \times H)$. This fails whenever both $\mathrm{Cay}(G; C)$ and
$\mathrm{Cay}(H; D)$ are bipartite (equivalently $\langle C \cdot C \rangle \neq G$ and
$\langle D \cdot D \rangle \neq H$), since $C \times D$ then lies inside an index-2 parity
subgroup of $G \times H$. We formalize the concrete counterexample
`not_mem_transitiveGenSets_prod_zmod_two` on
$G = H = \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$
with $C = D = \{\mathrm{ofAdd}\, 1\}$, prove the exact generation criterion
`closure_prod_eq_top_iff_closure_mul_self_eq_top` (and its bipartiteness form
`closure_prod_eq_top_iff_not_isBipartite`), and establish the sharp repaired product theorem
`mem_transitiveGenSets_prod_of_closure_mul_self_eq_top` and
`mem_transitiveGenSets_prod_iff_of_transitive_left_or_right`.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2102_10876

/-! ### 1. Vertex Regularity of $G_R$ and Godsil's Cayley Normalizer Theorem -/

section CayleyNormalizer

variable {G : Type*} [Group G]

/-- The right regular representation $G_R \le \mathrm{Aut}(\mathrm{Cay}(G; C))$ acts transitively
on the vertex set $G$. -/
theorem rightRegSubgroup_transitive (C : Set G) (u v : G) :
    ∃ φ ∈ rightRegSubgroup G C, φ u = v := by
  refine ⟨SimpleGraph.rightCayleyMulRightIso C (u⁻¹ * v),
    mem_rightRegSubgroup_iff.mpr ⟨u⁻¹ * v, rfl⟩, ?_⟩
  change u * (u⁻¹ * v) = v
  rw [mul_inv_cancel_left]

/-- Every element of $G_R$ fixing a vertex $u \in G$ is the identity automorphism. -/
theorem eq_one_of_mem_rightRegSubgroup_of_apply_eq {C : Set G}
    {φ : cayleyGraph G C ≃g cayleyGraph G C} (hφ : φ ∈ rightRegSubgroup G C) {u : G}
    (hu : φ u = u) : φ = 1 := by
  obtain ⟨g, rfl⟩ := mem_rightRegSubgroup_iff.mp hφ
  have hg : u * g = u := hu
  have hg1 : g = 1 := mul_left_cancel (hg.trans (mul_one u).symm)
  subst hg1
  ext x
  change x * 1 = x
  exact mul_one x

/-- The right regular representation $G_R$ acts regularly on $G$: for any $u, v \in G$, there is a
unique element of $G_R$ mapping $u$ to $v$. -/
theorem rightRegSubgroup_regular (C : Set G) (u v : G) :
    ∃! φ : rightRegSubgroup G C, φ.1 u = v := by
  obtain ⟨φ, hφ, hφu⟩ := rightRegSubgroup_transitive C u v
  refine ⟨⟨φ, hφ⟩, hφu, fun ψ hψu ↦ Subtype.ext ?_⟩
  have hfix : (φ⁻¹ * ψ.1) u = u := by
    change φ.symm (ψ.1 u) = u
    rw [hψu, ← hφu]
    exact φ.symm_apply_apply u
  have h1 : φ⁻¹ * ψ.1 = 1 :=
    eq_one_of_mem_rightRegSubgroup_of_apply_eq
      ((rightRegSubgroup G C).mul_mem ((rightRegSubgroup G C).inv_mem hφ) ψ.2) hfix
  exact (inv_mul_eq_one.mp h1).symm

private theorem cayleyNormalizer_le_normalizer_rightRegSubgroup (C : Set G) :
    cayleyNormalizer G C ≤ Subgroup.normalizer (rightRegSubgroup G C) := by
  rw [cayleyNormalizer_def]
  refine sup_le Subgroup.le_normalizer ?_
  rintro φ hφ
  obtain ⟨σ, rfl⟩ := mem_autStabGraphSubgroup_iff.mp hφ
  rw [Subgroup.mem_normalizer_iff]
  intro h
  refine ⟨fun hh ↦ ?_, fun hh ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := mem_rightRegSubgroup_iff.mp hh
    rw [autStabGraphHom_conj_rightCayleyMulRightIso]
    exact mem_rightRegSubgroup_iff.mpr ⟨σ.1 g, rfl⟩
  · obtain ⟨g, hg⟩ := mem_rightRegSubgroup_iff.mp hh
    have hconj := autStabGraphHom_conj_rightCayleyMulRightIso C σ⁻¹ g
    have hinv : autStabGraphHom G C σ⁻¹ = (autStabGraphHom G C σ)⁻¹ := map_inv _ σ
    rw [hinv, inv_inv] at hconj
    have heq : h = SimpleGraph.rightCayleyMulRightIso C (σ⁻¹.1 g) := by
      calc h = (autStabGraphHom G C σ)⁻¹ * (autStabGraphHom G C σ * h *
                (autStabGraphHom G C σ)⁻¹) * autStabGraphHom G C σ := by group
        _ = (autStabGraphHom G C σ)⁻¹ * SimpleGraph.rightCayleyMulRightIso C g *
              autStabGraphHom G C σ := by rw [← hg]
        _ = SimpleGraph.rightCayleyMulRightIso C (σ⁻¹.1 g) := hconj
    exact mem_rightRegSubgroup_iff.mpr ⟨σ⁻¹.1 g, heq.symm⟩

/-- **Godsil's normalizer property**: for any group $G$ and inverse-closed subset
$C \subseteq G \setminus \{1\}$, the normalizer of the right regular representation $G_R$ in
$\mathrm{Aut}(\mathrm{Cay}(G; C))$ is precisely $N(G; C) = G_R \rtimes \mathrm{Aut}(G; C)$. -/
theorem normalizer_rightRegSubgroup_eq_cayleyNormalizer {C : Set G} (hC : IsInvClosedSet C) :
    Subgroup.normalizer (rightRegSubgroup G C) = cayleyNormalizer G C := by
  refine le_antisymm ?_ (cayleyNormalizer_le_normalizer_rightRegSubgroup C)
  intro φ hφ
  let g : G := φ 1
  let ρ : cayleyGraph G C ≃g cayleyGraph G C := SimpleGraph.rightCayleyMulRightIso C g
  have hρ_mem : ρ ∈ rightRegSubgroup G C := mem_rightRegSubgroup_iff.mpr ⟨g, rfl⟩
  let ψ : cayleyGraph G C ≃g cayleyGraph G C := ρ⁻¹ * φ
  have hψ_norm : ψ ∈ Subgroup.normalizer (rightRegSubgroup G C) :=
    mul_mem (Subgroup.le_normalizer ((rightRegSubgroup G C).inv_mem hρ_mem)) hφ
  have hψ1 : ψ 1 = 1 := by
    change ρ.symm (φ 1) = 1
    change g * g⁻¹ = 1
    exact mul_inv_cancel g
  have hψ_inv1 : ψ⁻¹ 1 = 1 := by
    change ψ.symm 1 = 1
    have h := ψ.symm_apply_apply 1
    rwa [hψ1] at h
  have hψ_mul : ∀ x y : G, ψ (x * y) = ψ x * ψ y := by
    intro x y
    have hconj : ψ * SimpleGraph.rightCayleyMulRightIso C y * ψ⁻¹ ∈ rightRegSubgroup G C :=
      (Subgroup.mem_normalizer_iff.mp hψ_norm _).mp (mem_rightRegSubgroup_iff.mpr ⟨y, rfl⟩)
    obtain ⟨y', hy'⟩ := mem_rightRegSubgroup_iff.mp hconj
    have hy'_eq : y' = ψ y := by
      have h1 := congrArg (fun θ : cayleyGraph G C ≃g cayleyGraph G C ↦ θ 1) hy'
      change 1 * y' = ψ ((ψ⁻¹ 1) * y) at h1
      rw [one_mul, hψ_inv1, one_mul] at h1
      exact h1
    have hx := congrArg (fun θ : cayleyGraph G C ≃g cayleyGraph G C ↦ θ (ψ x)) hy'
    change ψ x * y' = ψ ((ψ.symm (ψ x)) * y) at hx
    rw [ψ.symm_apply_apply, hy'_eq] at hx
    exact hx.symm
  let σ : MulAut G :=
    { toEquiv := ψ.toEquiv
      map_mul' := hψ_mul }
  have hσ_mem_iff : ∀ x : G, σ x ∈ C ↔ x ∈ C := fun x ↦ by
    have hadj_iff : ∀ z : G, (cayleyGraph G C).Adj 1 z ↔ z ∈ C := fun z ↦ by
      rw [cayleyGraph_adj_iff_rev_mul_inv_mem hC, inv_one, mul_one]
    rw [← hadj_iff (σ x), ← hadj_iff x]
    have h1 : (cayleyGraph G C).Adj 1 (σ x) ↔ (cayleyGraph G C).Adj (ψ 1) (ψ x) := by
      rw [hψ1]; rfl
    rw [h1, ψ.map_rel_iff]
  have hσ_stab : σ ∈ autSetStab G C := by
    rw [mem_autSetStab_iff]
    ext y
    refine ⟨?_, fun hy ↦ ⟨σ⁻¹ y, (hσ_mem_iff (σ⁻¹ y)).mp (by simpa using hy), by simp⟩⟩
    rintro ⟨x, hx, rfl⟩
    exact (hσ_mem_iff x).mpr hx
  have hψ_eq : autStabGraphHom G C ⟨σ, hσ_stab⟩ = ψ := by
    ext x
    rfl
  refine mem_cayleyNormalizer_iff.mpr ⟨g, ⟨σ, hσ_stab⟩, ?_⟩
  rw [hψ_eq]
  change ρ * (ρ⁻¹ * φ) = φ
  rw [← mul_assoc, mul_inv_cancel, one_mul]

/-- The right regular representation $G_R$ is a normal subgroup of $N(G; C)$ (viewed inside
$N(G; C)$ via subgroup comap). -/
theorem normal_rightRegSubgroup_in_cayleyNormalizer (C : Set G) :
    ((rightRegSubgroup G C).subgroupOf (cayleyNormalizer G C)).Normal := by
  refine ⟨fun x hx y ↦ ?_⟩
  have hy_norm : y.1 ∈ Subgroup.normalizer (rightRegSubgroup G C) :=
    cayleyNormalizer_le_normalizer_rightRegSubgroup C y.2
  exact (Subgroup.mem_normalizer_iff.mp hy_norm x.1).mp hx

variable (G) in
/-- Semidirect product homomorphism
$G \rtimes \mathrm{Aut}(G; C) \to \mathrm{Aut}(\mathrm{Cay}(G; C))$ sending $(g, \sigma)$ to
$\rho_{g^{-1}} \circ \sigma$. -/
def cayleyNormalizerSemidirectHom (C : Set G) :
    (G ⋊[(autSetStab G C).subtype] autSetStab G C) →* (cayleyGraph G C ≃g cayleyGraph G C) where
  toFun p := rightRegHom G C p.left * autStabGraphHom G C p.right
  map_one' := by simp
  map_mul' p q := by
    ext x
    change (p.right * q.right).1 x * (p.left * p.right.1 q.left)⁻¹ =
      p.right.1 (q.right.1 x * q.left⁻¹) * p.left⁻¹
    simp only [Subgroup.coe_mul, MulAut.mul_apply, map_mul, map_inv, mul_inv_rev, mul_assoc]

variable (G) in
theorem cayleyNormalizerSemidirectHom_def (C : Set G)
    (p : G ⋊[(autSetStab G C).subtype] autSetStab G C) :
    cayleyNormalizerSemidirectHom G C p =
      rightRegHom G C p.left * autStabGraphHom G C p.right := rfl

@[simp, grind =]
theorem cayleyNormalizerSemidirectHom_apply_apply (C : Set G)
    (p : G ⋊[(autSetStab G C).subtype] autSetStab G C) (x : G) :
    cayleyNormalizerSemidirectHom G C p x = p.right.1 x * p.left⁻¹ := rfl

theorem cayleyNormalizerSemidirectHom_injective (C : Set G) :
    Function.Injective (cayleyNormalizerSemidirectHom G C) := by
  intro p q h
  have h1 := congrArg (fun φ : cayleyGraph G C ≃g cayleyGraph G C ↦ φ 1) h
  simp only [cayleyNormalizerSemidirectHom_apply_apply, map_one, one_mul, inv_inj] at h1
  refine SemidirectProduct.ext h1 (Subtype.ext (MulEquiv.ext fun x ↦ ?_))
  have hx := congrArg (fun φ : cayleyGraph G C ≃g cayleyGraph G C ↦ φ x) h
  simp only [cayleyNormalizerSemidirectHom_apply_apply, h1] at hx
  exact mul_right_cancel hx

theorem cayleyNormalizerSemidirectHom_range (C : Set G) :
    (cayleyNormalizerSemidirectHom G C).range = cayleyNormalizer G C := by
  ext φ
  rw [MonoidHom.mem_range, mem_cayleyNormalizer_iff]
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨p.left⁻¹, p.right, hp⟩, fun ⟨g, σ, h⟩ ↦ ⟨⟨g⁻¹, σ⟩, ?_⟩⟩
  simpa [cayleyNormalizerSemidirectHom_def, rightRegHom_def] using h

variable (G) in
/-- Canonical semidirect product isomorphism $G \rtimes \mathrm{Aut}(G; C) \simeq^* N(G; C)$. -/
noncomputable def cayleyNormalizerSemidirectEquiv (C : Set G) :
    (G ⋊[(autSetStab G C).subtype] autSetStab G C) ≃* cayleyNormalizer G C :=
  (MonoidHom.ofInjective (cayleyNormalizerSemidirectHom_injective C)).trans
    (MulEquiv.subgroupCongr (cayleyNormalizerSemidirectHom_range C))

variable (G) in
theorem cayleyNormalizerSemidirectEquiv_def (C : Set G) :
    cayleyNormalizerSemidirectEquiv G C =
      (MonoidHom.ofInjective (cayleyNormalizerSemidirectHom_injective C)).trans
        (MulEquiv.subgroupCongr (cayleyNormalizerSemidirectHom_range C)) := rfl

@[simp, grind =]
theorem coe_cayleyNormalizerSemidirectEquiv_apply (C : Set G)
    (p : G ⋊[(autSetStab G C).subtype] autSetStab G C) :
    (cayleyNormalizerSemidirectEquiv G C p : cayleyGraph G C ≃g cayleyGraph G C) =
      rightRegHom G C p.left * autStabGraphHom G C p.right := rfl

/-- For any inverse-closed subset $C \subseteq G \setminus \{1\}$ such that $\mathrm{Cay}(G; C)$ is
locally finite, $\mathrm{Cay}(G; C)$ is regular of valency $|C|$. -/
theorem isRegularOfDegree_cayleyGraph {C : Set G} (hC : IsInvClosedSet C)
    [(cayleyGraph G C).LocallyFinite] :
    (cayleyGraph G C).IsRegularOfDegree (Nat.card ↥C) := by
  intro u
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun v ↦ ⟨v.1 * u⁻¹, (cayleyGraph_adj_iff_rev_mul_inv_mem hC).mp v.2⟩
      invFun := fun c ↦
        ⟨c.1 * u, (cayleyGraph_adj_iff_rev_mul_inv_mem hC).mpr
          (by rw [mul_inv_cancel_right]; exact c.2)⟩
      left_inv := fun v ↦ Subtype.ext (inv_mul_cancel_right v.1 u)
      right_inv := fun c ↦ Subtype.ext (mul_inv_cancel_right c.1 u) }

end CayleyNormalizer

/-! ### 2. Graph Epimorphisms, Full Subdirect Products, and Products of Cayley Graphs -/

section GraphConcepts

variable {V₁ V₂ : Type*} {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂}

/-- A graph homomorphism $f : \Gamma_1 \to \Gamma_2$ is an *epimorphism* if it is surjective on
vertices. -/
def IsGraphEpimorphism (f : Γ₁ →g Γ₂) : Prop :=
  Function.Surjective f

theorem isGraphEpimorphism_def (f : Γ₁ →g Γ₂) :
    IsGraphEpimorphism f = Function.Surjective f := rfl

@[simp, grind =]
theorem isGraphEpimorphism_iff {f : Γ₁ →g Γ₂} :
    IsGraphEpimorphism f ↔ Function.Surjective f := Iff.rfl

/-- A graph homomorphism $f : \Gamma_1 \to \Gamma_2$ is a *full homomorphism* if the induced map
$E(\Gamma_1) \to E(\Gamma_2)$ on edge sets is surjective. -/
def IsFullGraphHom (f : Γ₁ →g Γ₂) : Prop :=
  ∀ e ∈ Γ₂.edgeSet, ∃ e₁ ∈ Γ₁.edgeSet, Sym2.map f e₁ = e

theorem isFullGraphHom_def (f : Γ₁ →g Γ₂) :
    IsFullGraphHom f = (∀ e ∈ Γ₂.edgeSet, ∃ e₁ ∈ Γ₁.edgeSet, Sym2.map f e₁ = e) := rfl

@[simp, grind =]
theorem isFullGraphHom_iff {f : Γ₁ →g Γ₂} :
    IsFullGraphHom f ↔ ∀ e ∈ Γ₂.edgeSet, ∃ e₁ ∈ Γ₁.edgeSet, Sym2.map f e₁ = e := Iff.rfl

/-- Adjacency characterization of `IsFullGraphHom`: every ordered adjacent pair in $\Gamma_2$ lifts
to an adjacent pair in $\Gamma_1$. -/
theorem isFullGraphHom_iff_adj {f : Γ₁ →g Γ₂} :
    IsFullGraphHom f ↔
      ∀ ⦃u₂ v₂ : V₂⦄, Γ₂.Adj u₂ v₂ → ∃ u₁ v₁ : V₁, Γ₁.Adj u₁ v₁ ∧ f u₁ = u₂ ∧ f v₁ = v₂ := by
  refine ⟨fun hfull u₂ v₂ hadj ↦ ?_, fun hadj e he ↦ ?_⟩
  · obtain ⟨e₁, he₁, hmap⟩ := hfull s(u₂, v₂) (Γ₂.mem_edgeSet.mpr hadj)
    refine Sym2.ind (fun u₁ v₁ hu₁v₁ hmap' ↦ ?_) e₁ he₁ hmap
    rw [SimpleGraph.mem_edgeSet] at hu₁v₁
    rw [Sym2.map_mk, Sym2.eq_iff] at hmap'
    rcases hmap' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨u₁, v₁, hu₁v₁, h1, h2⟩
    · exact ⟨v₁, u₁, hu₁v₁.symm, h2, h1⟩
  · refine Sym2.ind (fun u₂ v₂ hu₂v₂ ↦ ?_) e he
    rw [SimpleGraph.mem_edgeSet] at hu₂v₂
    obtain ⟨u₁, v₁, hu₁v₁, hu, hv⟩ := hadj hu₂v₂
    exact ⟨s(u₁, v₁), Γ₁.mem_edgeSet.mpr hu₁v₁, by simp [hu, hv]⟩

/-- A graph homomorphism $f : \Gamma_1 \to \Gamma_2$ is a *full epimorphism* if it is both
surjective on vertices and surjective on edges. -/
def IsFullGraphEpimorphism (f : Γ₁ →g Γ₂) : Prop :=
  IsGraphEpimorphism f ∧ IsFullGraphHom f

theorem isFullGraphEpimorphism_def (f : Γ₁ →g Γ₂) :
    IsFullGraphEpimorphism f = (IsGraphEpimorphism f ∧ IsFullGraphHom f) := rfl

@[simp, grind =]
theorem isFullGraphEpimorphism_iff {f : Γ₁ →g Γ₂} :
    IsFullGraphEpimorphism f ↔ IsGraphEpimorphism f ∧ IsFullGraphHom f := Iff.rfl

/-- A graph homomorphism $f : \Gamma_1 \to \Gamma_2$ is a full homomorphism and a bijection on
vertices if and only if it is the underlying homomorphism of a graph isomorphism
$\Gamma_1 \simeq_g \Gamma_2$. -/
theorem isFullGraphHom_and_bijective_iff_exists_iso {f : Γ₁ →g Γ₂} :
    (IsFullGraphHom f ∧ Function.Bijective f) ↔ ∃ e : Γ₁ ≃g Γ₂, e.toHom = f := by
  refine ⟨fun ⟨hfull, hbij⟩ ↦ ?_, ?_⟩
  · refine ⟨{ toEquiv := Equiv.ofBijective f hbij
              map_rel_iff' := fun {u v} ↦ ⟨fun hadj ↦ ?_, fun hadj ↦ f.map_adj hadj⟩ }, ?_⟩
    · obtain ⟨u₁, v₁, hu₁v₁, hu, hv⟩ := isFullGraphHom_iff_adj.mp hfull hadj
      rw [← hbij.1 hu, ← hbij.1 hv]
      exact hu₁v₁
    · ext x
      rfl
  · rintro ⟨e, rfl⟩
    refine ⟨isFullGraphHom_iff_adj.mpr fun u₂ v₂ hadj ↦
      ⟨e.symm u₂, e.symm v₂, (e.map_rel_iff).mp (by simpa using hadj),
        e.apply_symm_apply u₂, e.apply_symm_apply v₂⟩,
      e.bijective⟩

/-- Natural coordinate projection homomorphism from a subgraph $H$ of the indexed direct product
$\prod_i \Gamma_i$ to the $i$-th factor $\Gamma_i$. -/
def subgraphPiProj {ι : Type*} {V : ι → Type*} (Γ : ∀ i, SimpleGraph (V i))
    (H : (SimpleGraph.piTensorProd Γ).Subgraph) (i : ι) : H.coe →g Γ i :=
  (SimpleGraph.piTensorProdProj Γ i).comp H.hom

theorem subgraphPiProj_def {ι : Type*} {V : ι → Type*} (Γ : ∀ i, SimpleGraph (V i))
    (H : (SimpleGraph.piTensorProd Γ).Subgraph) (i : ι) :
    subgraphPiProj Γ H i = (SimpleGraph.piTensorProdProj Γ i).comp H.hom := rfl

@[simp, grind =]
theorem subgraphPiProj_apply {ι : Type*} {V : ι → Type*} (Γ : ∀ i, SimpleGraph (V i))
    (H : (SimpleGraph.piTensorProd Γ).Subgraph) (i : ι) (v : H.verts) :
    subgraphPiProj Γ H i v = v.1 i := rfl

/-- A subgraph $H$ of the direct product $\prod_i \Gamma_i$ is a *subdirect product* if every
coordinate projection $\pi_i : H \to \Gamma_i$ is a graph epimorphism. -/
def IsSubdirectProductGraph {ι : Type*} {V : ι → Type*} (Γ : ∀ i, SimpleGraph (V i))
    (H : (SimpleGraph.piTensorProd Γ).Subgraph) : Prop :=
  ∀ i : ι, IsGraphEpimorphism (subgraphPiProj Γ H i)

theorem isSubdirectProductGraph_def {ι : Type*} {V : ι → Type*} (Γ : ∀ i, SimpleGraph (V i))
    (H : (SimpleGraph.piTensorProd Γ).Subgraph) :
    IsSubdirectProductGraph Γ H = (∀ i : ι, IsGraphEpimorphism (subgraphPiProj Γ H i)) := rfl

@[simp, grind =]
theorem isSubdirectProductGraph_iff {ι : Type*} {V : ι → Type*} {Γ : ∀ i, SimpleGraph (V i)}
    {H : (SimpleGraph.piTensorProd Γ).Subgraph} :
    IsSubdirectProductGraph Γ H ↔ ∀ i : ι, IsGraphEpimorphism (subgraphPiProj Γ H i) := Iff.rfl

/-- A subgraph $H$ of the direct product $\prod_i \Gamma_i$ is a *full subdirect product* if every
coordinate projection $\pi_i : H \to \Gamma_i$ is a full graph epimorphism. -/
def IsFullSubdirectProductGraph {ι : Type*} {V : ι → Type*} (Γ : ∀ i, SimpleGraph (V i))
    (H : (SimpleGraph.piTensorProd Γ).Subgraph) : Prop :=
  ∀ i : ι, IsFullGraphEpimorphism (subgraphPiProj Γ H i)

theorem isFullSubdirectProductGraph_def {ι : Type*} {V : ι → Type*} (Γ : ∀ i, SimpleGraph (V i))
    (H : (SimpleGraph.piTensorProd Γ).Subgraph) :
    IsFullSubdirectProductGraph Γ H =
      (∀ i : ι, IsFullGraphEpimorphism (subgraphPiProj Γ H i)) := rfl

@[simp, grind =]
theorem isFullSubdirectProductGraph_iff {ι : Type*} {V : ι → Type*} {Γ : ∀ i, SimpleGraph (V i)}
    {H : (SimpleGraph.piTensorProd Γ).Subgraph} :
    IsFullSubdirectProductGraph Γ H ↔
      ∀ i : ι, IsFullGraphEpimorphism (subgraphPiProj Γ H i) := Iff.rfl

theorem IsFullSubdirectProductGraph.isSubdirectProductGraph {ι : Type*} {V : ι → Type*}
    {Γ : ∀ i, SimpleGraph (V i)} {H : (SimpleGraph.piTensorProd Γ).Subgraph}
    (hH : IsFullSubdirectProductGraph Γ H) : IsSubdirectProductGraph Γ H :=
  fun i ↦ (hH i).1

end GraphConcepts

section CayleyProducts

/-- A nonempty indexed Cartesian product of inverse-closed subsets of $G_i \setminus \{1\}$ is an
inverse-closed subset of $(\prod_i G_i) \setminus \{1\}$. -/
theorem isInvClosedSet_pi {ι : Type*} [hι : Nonempty ι] {G : ι → Type*} [∀ i, Group (G i)]
    {C : ∀ i, Set (G i)} (hC : ∀ i, IsInvClosedSet (C i)) :
    IsInvClosedSet (Set.pi Set.univ C) := by
  refine ⟨?_, ?_, ?_⟩
  · choose c hc using fun i ↦ (hC i).nonempty
    exact ⟨c, fun i _ ↦ hc i⟩
  · intro h1
    obtain ⟨i₀⟩ := hι
    exact (hC i₀).one_notMem (h1 i₀ (Set.mem_univ i₀))
  · intro c hc i hi
    exact (hC i).inv_mem (hc i hi)

/-- A binary Cartesian product of inverse-closed subsets is an inverse-closed subset of the
direct product group. -/
theorem isInvClosedSet_prod {G H : Type*} [Group G] [Group H] {C : Set G} {D : Set H}
    (hC : IsInvClosedSet C) (hD : IsInvClosedSet D) :
    IsInvClosedSet (C ×ˢ D) :=
  ⟨hC.nonempty.prod hD.nonempty, fun h1 ↦ hC.one_notMem h1.1,
    fun _ h ↦ ⟨hC.inv_mem h.1, hD.inv_mem h.2⟩⟩

/-- For any nonempty indexed family of groups $G_i$ with inverse-closed subsets
$C_i \subseteq G_i \setminus \{1\}$, the Cayley graph
$\mathrm{Cay}(\prod_i G_i; \prod_i C_i)$ equals the graph direct product
$\prod_i \mathrm{Cay}(G_i; C_i)$. -/
theorem cayleyGraph_pi_eq_piTensorProd {ι : Type*} [Nonempty ι] {G : ι → Type*}
    [∀ i, Group (G i)] {C : ∀ i, Set (G i)} (hC : ∀ i, IsInvClosedSet (C i)) :
    cayleyGraph (∀ i, G i) (Set.pi Set.univ C) =
      SimpleGraph.piTensorProd (fun i ↦ cayleyGraph (G i) (C i)) := by
  ext u v
  rw [cayleyGraph_adj_iff_rev_mul_inv_mem (isInvClosedSet_pi hC),
    SimpleGraph.piTensorProd_adj_of_nonempty]
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Pi.mul_apply, Pi.inv_apply,
    cayleyGraph_adj_iff_rev_mul_inv_mem (hC _)]

/-- Finite indexed product of Cayley graphs for $n \ge 2$ groups with inverse-closed generating
sets $C_i$. -/
theorem cayleyGraph_fin_eq_piTensorProd {n : ℕ} (hn : 2 ≤ n) {G : Fin n → Type*}
    [∀ i, Group (G i)] {C : ∀ i, Set (G i)} (hC : ∀ i, IsInvClosedGenSet (C i)) :
    cayleyGraph (∀ i, G i) (Set.pi Set.univ C) =
      SimpleGraph.piTensorProd (fun i ↦ cayleyGraph (G i) (C i)) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact cayleyGraph_pi_eq_piTensorProd fun i ↦ (hC i).isInvClosedSet

/-- Binary product of Cayley graphs: $\mathrm{Cay}(G \times H; C \times D)$ equals the graph
tensor product $\mathrm{Cay}(G; C) \times \mathrm{Cay}(H; D)$. -/
theorem cayleyGraph_prod_eq_tensorProd {G H : Type*} [Group G] [Group H] {C : Set G} {D : Set H}
    (hC : IsInvClosedSet C) (hD : IsInvClosedSet D) :
    cayleyGraph (G × H) (C ×ˢ D) = (cayleyGraph G C).tensorProd (cayleyGraph H D) := by
  ext u v
  rw [cayleyGraph_adj_iff_rev_mul_inv_mem (isInvClosedSet_prod hC hD), SimpleGraph.tensorProd_adj,
    cayleyGraph_adj_iff_rev_mul_inv_mem hC, cayleyGraph_adj_iff_rev_mul_inv_mem hD]
  rfl

end CayleyProducts

/-! ### 3. Full Subdirect Product Decomposition of Normal Edge-Transitive Cayley Graphs -/

section SubdirectDecomposition

variable {G : Type*} [Group G]

/-- Predicate asserting that a finite family $N : \mathrm{Fin}\, k \to \mathrm{Subgroup}\, G$
($k \ge 1$) of subgroups in $\mathcal{A}_{\max}(G; C)$ with intersection $X = \bigcap_i N_i$
satisfies:
(i) $X \in \mathcal{A}(G; C)$ and the canonical map $\zeta : G / X \to \prod_i G / N_i$ is a
group isomorphism;
(ii) each normal quotient $\Gamma_i = \mathrm{Cay}(G / N_i; CN_i / N_i)$ lies in
$\mathsf{NormCayCS}$, and $\zeta$ induces a graph isomorphism from
$\mathrm{Cay}(G / X; CX / X)$ onto a full subdirect product of $\prod_i \Gamma_i$. -/
def IsMaxQuotientSubdirectDecomp (C : Set G) {k : ℕ} (N : Fin k → Subgroup G) : Prop :=
  1 ≤ k ∧
  ∃ (hN : ∀ i, N i ∈ maxInvNormalProperSubgroups G C),
    have : ∀ i, (N i).Normal := fun i ↦ (hN i).prop.1
    let X : Subgroup G := ⨅ i, N i
    let Γ : ∀ i, SimpleGraph (G ⧸ N i) :=
      fun i ↦ cayleyGraph (G ⧸ N i) (quotientConnSet C (N i))
    (X ∈ invNormalProperSubgroups G C ∧ Function.Bijective (QuotientGroup.piLiftMk N)) ∧
    ((∀ i, IsNormCayCS (quotientConnSet C (N i))) ∧
      ∃ (H : (SimpleGraph.piTensorProd Γ).Subgraph)
        (e : cayleyGraph (G ⧸ X) (quotientConnSet C X) ≃g H.coe),
        IsFullSubdirectProductGraph Γ H ∧
        ∀ x : G ⧸ X, (e x : ∀ i, G ⧸ N i) = QuotientGroup.piLiftMk N x)

theorem isMaxQuotientSubdirectDecomp_def (C : Set G) {k : ℕ} (N : Fin k → Subgroup G) :
    IsMaxQuotientSubdirectDecomp C N =
      (1 ≤ k ∧
        ∃ (hN : ∀ i, N i ∈ maxInvNormalProperSubgroups G C),
          have : ∀ i, (N i).Normal := fun i ↦ (hN i).prop.1
          let X : Subgroup G := ⨅ i, N i
          let Γ : ∀ i, SimpleGraph (G ⧸ N i) :=
            fun i ↦ cayleyGraph (G ⧸ N i) (quotientConnSet C (N i))
          (X ∈ invNormalProperSubgroups G C ∧ Function.Bijective (QuotientGroup.piLiftMk N)) ∧
          ((∀ i, IsNormCayCS (quotientConnSet C (N i))) ∧
            ∃ (H : (SimpleGraph.piTensorProd Γ).Subgraph)
              (e : cayleyGraph (G ⧸ X) (quotientConnSet C X) ≃g H.coe),
              IsFullSubdirectProductGraph Γ H ∧
              ∀ x : G ⧸ X, (e x : ∀ i, G ⧸ N i) = QuotientGroup.piLiftMk N x)) := rfl

@[simp, grind =]
theorem isMaxQuotientSubdirectDecomp_iff {C : Set G} {k : ℕ} {N : Fin k → Subgroup G} :
    IsMaxQuotientSubdirectDecomp C N ↔
      1 ≤ k ∧
      ∃ (hN : ∀ i, N i ∈ maxInvNormalProperSubgroups G C),
        have : ∀ i, (N i).Normal := fun i ↦ (hN i).prop.1
        let X : Subgroup G := ⨅ i, N i
        let Γ : ∀ i, SimpleGraph (G ⧸ N i) :=
          fun i ↦ cayleyGraph (G ⧸ N i) (quotientConnSet C (N i))
        (X ∈ invNormalProperSubgroups G C ∧ Function.Bijective (QuotientGroup.piLiftMk N)) ∧
        ((∀ i, IsNormCayCS (quotientConnSet C (N i))) ∧
          ∃ (H : (SimpleGraph.piTensorProd Γ).Subgraph)
            (e : cayleyGraph (G ⧸ X) (quotientConnSet C X) ≃g H.coe),
            IsFullSubdirectProductGraph Γ H ∧
            ∀ x : G ⧸ X, (e x : ∀ i, G ⧸ N i) = QuotientGroup.piLiftMk N x) := Iff.rfl

private lemma isAutSetStabInvariant_sup {C : Set G} {M N : Subgroup G}
    (hM : IsAutSetStabInvariant C M) (hN : IsAutSetStabInvariant C N) :
    IsAutSetStabInvariant C (M ⊔ N) := by
  intro σ hσ
  rw [Subgroup.map_sup, hM σ hσ, hN σ hσ]

private lemma isAutSetStabInvariant_iInf {ι : Type*} {C : Set G} {F : ι → Subgroup G}
    (hF : ∀ i, IsAutSetStabInvariant C (F i)) :
    IsAutSetStabInvariant C (⨅ i, F i) := by
  rw [isAutSetStabInvariant_iff_forall_imp]
  intro σ hσ x hx
  simp only [Subgroup.mem_iInf] at hx ⊢
  exact fun i ↦ isAutSetStabInvariant_iff_forall_imp.mp (hF i) σ hσ x (hx i)

private lemma bijective_piLiftMk_iff_surjective_piMk' {ι : Type*} (N : ι → Subgroup G)
    [∀ i, (N i).Normal] :
    Function.Bijective (QuotientGroup.piLiftMk N) ↔
      Function.Surjective (QuotientGroup.piMk' N) := by
  refine ⟨fun ⟨_, hsurj⟩ t ↦ ?_, fun hsurj ↦ ⟨QuotientGroup.piLiftMk_injective N, fun t ↦ ?_⟩⟩
  · obtain ⟨q, rfl⟩ := hsurj t
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨g, rfl⟩
  · obtain ⟨g, rfl⟩ := hsurj t
    exact ⟨(g : G ⧸ (⨅ i, N i)), rfl⟩

private lemma isMaxQuotientSubdirectDecomp_of_surjective_piMk' [Finite G] {C : Set G}
    (hC : IsInvClosedGenSet C) (hNET : IsNormalEdgeTransitiveCayley C) {k : ℕ} (hk : 1 ≤ k)
    {N : Fin k → Subgroup G} (hN : ∀ i, N i ∈ maxInvNormalProperSubgroups G C)
    (hsurj : have : ∀ i, (N i).Normal := fun i ↦ (hN i).prop.1
      Function.Surjective (QuotientGroup.piMk' N)) :
    IsMaxQuotientSubdirectDecomp C N := by
  have hNorm : ∀ i, (N i).Normal := fun i ↦ (hN i).prop.1
  have hTrans : IsTransitiveGenSet C :=
    (isNormalEdgeTransitiveCayley_iff_isTransitiveGenSet hC).mp hNET
  have hNonempty : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  let X : Subgroup G := ⨅ i, N i
  let Γ : ∀ i, SimpleGraph (G ⧸ N i) :=
    fun i ↦ cayleyGraph (G ⧸ N i) (quotientConnSet C (N i))
  have hX_ne_top : X ≠ ⊤ := fun htop ↦ by
    let i₀ : Fin k := ⟨0, by omega⟩
    exact (hN i₀).prop.2.1 (top_le_iff.mp (htop ▸ iInf_le N i₀))
  have hX_mem : X ∈ invNormalProperSubgroups G C :=
    ⟨inferInstance, hX_ne_top, isAutSetStabInvariant_iInf fun i ↦ (hN i).prop.2.2⟩
  have hbij : Function.Bijective (QuotientGroup.piLiftMk N) :=
    (bijective_piLiftMk_iff_surjective_piMk' N).mpr hsurj
  let ζ : G ⧸ X ≃* ∀ i, G ⧸ N i := MulEquiv.ofBijective (QuotientGroup.piLiftMk N) hbij
  have hζ_apply : ∀ x : G ⧸ X, ζ x = QuotientGroup.piLiftMk N x := fun _ ↦ rfl
  have hCX_eq : quotientConnSet C X = QuotientGroup.mk' X '' C :=
    quotientConnSet_eq_image_of_disjoint
      (disjoint_of_isTransitiveGenSet_of_mem_invNormalProperSubgroups hTrans hX_mem)
  have hCN_eq : ∀ i, quotientConnSet C (N i) = QuotientGroup.mk' (N i) '' C := fun i ↦
    quotientConnSet_eq_image_of_disjoint
      (disjoint_of_isTransitiveGenSet_of_mem_invNormalProperSubgroups hTrans (hN i).prop)
  have himg_sub : ζ '' quotientConnSet C X ⊆ Set.pi Set.univ (fun i ↦ quotientConnSet C (N i)) := by
    rintro _ ⟨q, hq, rfl⟩ i _
    rw [hCX_eq] at hq
    obtain ⟨c, hc, rfl⟩ := hq
    dsimp only
    rw [hCN_eq i]
    exact ⟨c, hc, rfl⟩
  have hle : cayleyGraph (∀ i, G ⧸ N i) (ζ '' quotientConnSet C X) ≤ SimpleGraph.piTensorProd Γ :=
    (SimpleGraph.rightCayley_mono himg_sub).trans_eq
      (cayleyGraph_pi_eq_piTensorProd fun i ↦
        (isInvClosedGenSet_quotientConnSet hC (hN i).prop.2.1).isInvClosedSet)
  let H : (SimpleGraph.piTensorProd Γ).Subgraph :=
    SimpleGraph.toSubgraph (cayleyGraph (∀ i, G ⧸ N i) (ζ '' quotientConnSet C X)) hle
  let e₀ := ζ.rightCayleyIso (quotientConnSet C X)
  let e : cayleyGraph (G ⧸ X) (quotientConnSet C X) ≃g H.coe :=
    { toFun := fun x ↦ ⟨ζ x, Set.mem_univ _⟩
      invFun := fun y ↦ ζ.symm y.1
      left_inv := fun x ↦ ζ.symm_apply_apply x
      right_inv := fun y ↦ Subtype.ext (ζ.apply_symm_apply y.1)
      map_rel_iff' := fun {u v} ↦ e₀.map_rel_iff }
  have hFull : IsFullSubdirectProductGraph Γ H := by
    intro j
    refine ⟨fun v ↦ ?_, isFullGraphHom_iff_adj.mpr fun u₂ v₂ hadj ↦ ?_⟩
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective v
      exact ⟨e (g : G ⧸ X), rfl⟩
    · have hC_inv := (isInvClosedGenSet_quotientConnSet hC (hN j).prop.2.1).isInvClosedSet
      rw [cayleyGraph_adj_iff_rev_mul_inv_mem hC_inv, hCN_eq j] at hadj
      obtain ⟨c, hcC, hc_eq⟩ := hadj
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective u₂
      have hv₂ : ((c * g : G) : G ⧸ N j) = v₂ := by
        rw [QuotientGroup.mk_mul]
        change QuotientGroup.mk' (N j) c * (g : G ⧸ N j) = v₂
        rw [hc_eq, inv_mul_cancel_right]
      refine ⟨e (g : G ⧸ X), e ((c * g : G) : G ⧸ X), ?_, rfl, hv₂⟩
      rw [e.map_rel_iff,
        cayleyGraph_adj_iff_rev_mul_inv_mem
          (isInvClosedGenSet_quotientConnSet hC hX_ne_top).isInvClosedSet,
        hCX_eq]
      refine ⟨c, hcC, ?_⟩
      change (c : G ⧸ X) = ((c * g : G) : G ⧸ X) * (g : G ⧸ X)⁻¹
      rw [QuotientGroup.mk_mul, mul_inv_cancel_right]
  exact ⟨hk, hN, ⟨hX_mem, hbij⟩,
    ⟨fun i ↦ isNormCayCS_quotientConnSet hC hNET (hN i), H, e, hFull, hζ_apply⟩⟩

private lemma exists_snoc_surjective_piMk' {C : Set G} {k : ℕ}
    {N : Fin k → Subgroup G} (hN : ∀ i, N i ∈ maxInvNormalProperSubgroups G C)
    (hsurj : have : ∀ i, (N i).Normal := fun i ↦ (hN i).prop.1
      Function.Surjective (QuotientGroup.piMk' N))
    {M : Subgroup G} (hM : M ∈ maxInvNormalProperSubgroups G C)
    (hnot_le : ¬ (⨅ i, N i) ≤ M) :
    let N' : Fin (k + 1) → Subgroup G := Fin.snoc (α := fun _ ↦ Subgroup G) N M
    have hN' : ∀ i : Fin (k + 1), N' i ∈ maxInvNormalProperSubgroups G C :=
      Fin.lastCases (by simp [N', hM]) (fun i ↦ by simp [N', hN i])
    have : ∀ i : Fin (k + 1), (N' i).Normal := fun i ↦ (hN' i).prop.1
    Function.Surjective (QuotientGroup.piMk' N') := by
  let N' : Fin (k + 1) → Subgroup G := Fin.snoc (α := fun _ ↦ Subgroup G) N M
  have hNorm : ∀ i, (N i).Normal := fun i ↦ (hN i).prop.1
  have hM_norm : M.Normal := hM.prop.1
  have hN' : ∀ i : Fin (k + 1), N' i ∈ maxInvNormalProperSubgroups G C :=
    Fin.lastCases (by simp [N', hM]) (fun i ↦ by simp [N', hN i])
  have hNorm' : ∀ i : Fin (k + 1), (N' i).Normal := fun i ↦ (hN' i).prop.1
  let X : Subgroup G := ⨅ i, N i
  have hX_inv : IsAutSetStabInvariant C X := isAutSetStabInvariant_iInf fun i ↦ (hN i).prop.2.2
  have hXM_top : X ⊔ M = ⊤ := by
    by_contra hne
    have hmem : M ⊔ X ∈ invNormalProperSubgroups G C :=
      ⟨inferInstance, by rwa [sup_comm], isAutSetStabInvariant_sup hM.prop.2.2 hX_inv⟩
    have hEq : M ⊔ X = M :=
      (mem_maxInvNormalProperSubgroups_iff_forall_eq.mp hM).2 hmem le_sup_left
    exact hnot_le (le_sup_right.trans hEq.le)
  have hprod_surj :=
    (QuotientGroup.surjective_prodMk'_iff_sup_eq_top (M := X) (N := M)).mpr hXM_top
  dsimp only
  intro t
  obtain ⟨g₁, hg₁⟩ := hsurj fun i : Fin k ↦ by
    have heq : N' i.castSucc = N i := by simp [N']
    exact QuotientGroup.quotientMulEquivOfEq heq (t i.castSucc)
  have hlast_eq : N' (Fin.last k) = M := by simp [N']
  obtain ⟨g₂, hg₂⟩ := QuotientGroup.mk_surjective
    (QuotientGroup.quotientMulEquivOfEq hlast_eq (t (Fin.last k)))
  obtain ⟨g, hg⟩ := hprod_surj ((g₁ : G ⧸ X), (g₂ : G ⧸ M))
  rw [MonoidHom.prod_apply, Prod.mk.injEq] at hg
  refine ⟨g, funext fun j ↦ ?_⟩
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · apply (QuotientGroup.quotientMulEquivOfEq hlast_eq).injective
    have hgM : (g : G ⧸ M) = (g₂ : G ⧸ M) := hg.2
    rw [← hg₂, ← hgM]
    rfl
  · have hcast : N' i.castSucc = N i := by simp [N']
    apply (QuotientGroup.quotientMulEquivOfEq hcast).injective
    have hg1_i : (g₁ : G ⧸ N i) = QuotientGroup.quotientMulEquivOfEq hcast (t i.castSucc) :=
      congrFun hg₁ i
    have hgX : g⁻¹ * g₁ ∈ X := QuotientGroup.eq.mp hg.1
    have hgi : (g : G ⧸ N i) = (g₁ : G ⧸ N i) :=
      QuotientGroup.eq.mpr (Subgroup.mem_iInf.mp hgX i)
    rw [← hg1_i, ← hgi]
    rfl

private lemma natCard_subgroup_lt_of_lt [Finite G] {K L : Subgroup G} (hKL : K < L) :
    Nat.card K < Nat.card L := by
  have : Fintype G := Fintype.ofFinite G
  have : Fintype K := Fintype.ofFinite K
  have : Fintype L := Fintype.ofFinite L
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  obtain ⟨x, hxL, hxK⟩ := IsConcreteLE.exists_of_lt hKL
  refine Fintype.card_lt_of_injective_of_notMem (Subgroup.inclusion hKL.le)
    (Subgroup.inclusion_injective hKL.le) (b := ⟨x, hxL⟩) ?_
  rintro ⟨⟨y, hyK⟩, hyx⟩
  have hy_eq : y = x := congrArg Subtype.val hyx
  exact hxK (hy_eq ▸ hyK)

/-- Full subdirect product decomposition theorem for normal edge-transitive Cayley graphs: the
relative Frattini subgroup $\Phi(G; C)$ is the unique smallest intersection
$X = \bigcap_{i=1}^k N_i$ ($N_i \in \mathcal{A}_{\max}(G; C)$) for which
$G / X \cong \prod_i G / N_i$ canonically and induces a graph isomorphism from
$\mathrm{Cay}(G / X; CX / X)$ onto a full subdirect product of
$\prod_i \mathrm{Cay}(G / N_i; CN_i / N_i)$ with factors in $\mathsf{NormCayCS}$. -/
theorem exists_maxQuotientSubdirectDecomp_and_isLeast_relFrattini [Finite G] {C : Set G}
    (hC : IsInvClosedGenSet C) (hNET : IsNormalEdgeTransitiveCayley C) :
    IsLeast
      {X : Subgroup G | ∃ (k : ℕ) (N : Fin k → Subgroup G),
        X = ⨅ i, N i ∧ IsMaxQuotientSubdirectDecomp C N}
      (relFrattini G C) := by
  classical
  have : Nontrivial G := hC.nontrivial
  let P : ℕ → Prop := fun n ↦
    ∃ (k : ℕ) (N : Fin k → Subgroup G),
      IsMaxQuotientSubdirectDecomp C N ∧ Nat.card ↥(⨅ i, N i) = n
  have hP_ex : ∃ n, P n := by
    obtain ⟨N₁, hN₁⟩ := maxInvNormalProperSubgroups_nonempty (G := G) C
    let N : Fin 1 → Subgroup G := fun _ ↦ N₁
    have hN : ∀ i, N i ∈ maxInvNormalProperSubgroups G C := fun _ ↦ hN₁
    have : N₁.Normal := hN₁.prop.1
    have hNorm : ∀ i, (N i).Normal := fun _ ↦ hN₁.prop.1
    have hsurj : Function.Surjective (QuotientGroup.piMk' N) := fun t ↦ by
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (t 0)
      exact ⟨g, funext fun i ↦ by fin_cases i; exact hg⟩
    exact ⟨Nat.card ↥(⨅ i, N i), 1, N,
      isMaxQuotientSubdirectDecomp_of_surjective_piMk' hC hNET le_rfl hN hsurj, rfl⟩
  let n₀ : ℕ := Nat.find hP_ex
  obtain ⟨k, N, hDecomp, hcard⟩ := Nat.find_spec hP_ex
  rcases id hDecomp with ⟨hk, hN, ⟨_, hbij⟩, _⟩
  have hNorm : ∀ i, (N i).Normal := fun i ↦ (hN i).prop.1
  let X : Subgroup G := ⨅ i, N i
  have hΦ_le_X : relFrattini G C ≤ X :=
    le_iInf fun i ↦ relFrattini_le_of_mem_maxInvNormalProperSubgroups (hN i)
  have hX_le_Φ : X ≤ relFrattini G C := by
    rw [relFrattini_def]
    refine le_iInf₂ fun M hM ↦ ?_
    by_contra hnot_le
    have hsurj := (bijective_piLiftMk_iff_surjective_piMk' N).mp hbij
    let N' : Fin (k + 1) → Subgroup G := Fin.snoc (α := fun _ ↦ Subgroup G) N M
    have hN' : ∀ i : Fin (k + 1), N' i ∈ maxInvNormalProperSubgroups G C :=
      Fin.lastCases (by simp [N', hM]) (fun i ↦ by simp [N', hN i])
    have hsurj' := exists_snoc_surjective_piMk' hN hsurj hM hnot_le
    have hDecomp' : IsMaxQuotientSubdirectDecomp C N' :=
      isMaxQuotientSubdirectDecomp_of_surjective_piMk' hC hNET (by omega) hN' hsurj'
    have hY_eq : (⨅ i : Fin (k + 1), N' i) = X ⊓ M := by
      ext g
      simp only [N', X, Subgroup.mem_iInf, Subgroup.mem_inf, Fin.forall_fin_succ',
        Fin.snoc_castSucc, Fin.snoc_last]
    have hY_lt : (⨅ i : Fin (k + 1), N' i) < X := by
      rw [hY_eq]
      exact lt_of_le_of_ne inf_le_left fun heq ↦ hnot_le (heq ▸ inf_le_right)
    have hlt : Nat.card ↥(⨅ i : Fin (k + 1), N' i) < n₀ :=
      (natCard_subgroup_lt_of_lt hY_lt).trans_eq hcard
    exact Nat.find_min hP_ex hlt ⟨k + 1, N', hDecomp', rfl⟩
  have hX_eq_Φ : relFrattini G C = X := le_antisymm hΦ_le_X hX_le_Φ
  refine ⟨⟨k, N, hX_eq_Φ, hDecomp⟩, ?_⟩
  rintro Y ⟨k', N', rfl, _, hN', _⟩
  exact le_iInf fun i ↦ relFrattini_le_of_mem_maxInvNormalProperSubgroups (hN' i)

/-- Uniqueness of the minimal intersection $X = \Phi(G; C)$ admitting a maximal-quotient full
subdirect product decomposition. -/
theorem isLeast_maxQuotientSubdirectDecomp_iff_eq_relFrattini [Finite G] {C : Set G}
    (hC : IsInvClosedGenSet C) (hNET : IsNormalEdgeTransitiveCayley C) (X : Subgroup G) :
    IsLeast
      {Y : Subgroup G | ∃ (k : ℕ) (N : Fin k → Subgroup G),
        Y = ⨅ i, N i ∧ IsMaxQuotientSubdirectDecomp C N} X ↔ X = relFrattini G C :=
  let hLeast := exists_maxQuotientSubdirectDecomp_and_isLeast_relFrattini hC hNET
  ⟨fun hX ↦ hX.unique hLeast, fun h ↦ h ▸ hLeast⟩

/-- Main decomposition of a normal edge-transitive Cayley graph modulo $\Phi(G; C)$: there exist
$k \ge 1$ and $N_1, \dots, N_k \in \mathcal{A}_{\max}(G; C)$ such that
$\Phi(G; C) = \bigcap_{i=1}^k N_i$, the natural map
$\zeta : G / \Phi(G; C) \simeq^* \prod_{i=1}^k G / N_i$ is a group isomorphism, each
$\Gamma_i = \mathrm{Cay}(G / N_i; CN_i / N_i)$ lies in $\mathsf{NormCayCS}$ with
$\mathcal{A}(G / N_i; CN_i / N_i) = \{\bot\}$, and $\zeta$ induces a graph isomorphism from
$\mathrm{Cay}(G / \Phi(G; C); C\Phi(G; C) / \Phi(G; C))$ onto a full subdirect product of
$\prod_{i=1}^k \Gamma_i$. -/
theorem relFrattini_subdirect_decomposition [Finite G] {C : Set G}
    (hC : IsInvClosedGenSet C) (hNET : IsNormalEdgeTransitiveCayley C) :
    ∃ (k : ℕ) (_ : 1 ≤ k) (N : Fin k → Subgroup G)
      (hN : ∀ i, N i ∈ maxInvNormalProperSubgroups G C),
      have : ∀ i, (N i).Normal := fun i ↦ (hN i).prop.1
      let Γ : ∀ i, SimpleGraph (G ⧸ N i) :=
        fun i ↦ cayleyGraph (G ⧸ N i) (quotientConnSet C (N i))
      relFrattini G C = ⨅ i, N i ∧
      ∃ (ζ : G ⧸ relFrattini G C ≃* ∀ i, G ⧸ N i),
        (∀ (g : G) (i : Fin k), ζ (g : G ⧸ relFrattini G C) i = (g : G ⧸ N i)) ∧
        (∀ i, IsNormCayCS (quotientConnSet C (N i))) ∧
        (∀ i, invNormalProperSubgroups (G ⧸ N i) (quotientConnSet C (N i)) = {⊥}) ∧
        ∃ (H : (SimpleGraph.piTensorProd Γ).Subgraph)
          (e : cayleyGraph (G ⧸ relFrattini G C) (quotientConnSet C (relFrattini G C)) ≃g H.coe),
          IsFullSubdirectProductGraph Γ H ∧
          ∀ x : G ⧸ relFrattini G C, (e x : ∀ i, G ⧸ N i) = ζ x := by
  obtain ⟨k, N, hΦ_eq, hk, hN, ⟨_, hbij⟩, ⟨hCS, H, e₀, hFull, he₀⟩⟩ :=
    (exists_maxQuotientSubdirectDecomp_and_isLeast_relFrattini hC hNET).1
  have hNorm : ∀ i, (N i).Normal := fun i ↦ (hN i).prop.1
  let qEquiv : G ⧸ relFrattini G C ≃* G ⧸ (⨅ i, N i) :=
    QuotientGroup.quotientMulEquivOfEq hΦ_eq
  let ζ₀ : G ⧸ (⨅ i, N i) ≃* ∀ i, G ⧸ N i :=
    MulEquiv.ofBijective (QuotientGroup.piLiftMk N) hbij
  let ζ : G ⧸ relFrattini G C ≃* ∀ i, G ⧸ N i := qEquiv.trans ζ₀
  have hq_img : qEquiv '' quotientConnSet C (relFrattini G C) =
      quotientConnSet C (⨅ i, N i) := by
    ext q
    simp only [Set.mem_image, mem_quotientConnSet_iff, QuotientGroup.mk'_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨⟨c, hc, rfl⟩, hne1⟩, rfl⟩
      exact ⟨⟨c, hc, rfl⟩,
        fun h1 ↦ hne1 (qEquiv.injective (h1.trans (map_one qEquiv).symm))⟩
    · rintro ⟨⟨c, hc, rfl⟩, hne1⟩
      exact ⟨(c : G ⧸ relFrattini G C),
        ⟨⟨c, hc, rfl⟩, fun h1 ↦ hne1 (by simpa [qEquiv] using congrArg qEquiv h1)⟩, rfl⟩
  let eGraph : cayleyGraph (G ⧸ relFrattini G C) (quotientConnSet C (relFrattini G C)) ≃g
      cayleyGraph (G ⧸ (⨅ i, N i)) (quotientConnSet C (⨅ i, N i)) :=
    (qEquiv.rightCayleyIso (quotientConnSet C (relFrattini G C))).trans
      { toEquiv := Equiv.refl _
        map_rel_iff' := by rw [hq_img]; intro _ _; exact Iff.rfl }
  let e : cayleyGraph (G ⧸ relFrattini G C) (quotientConnSet C (relFrattini G C)) ≃g H.coe :=
    eGraph.trans e₀
  refine ⟨k, hk, N, hN, hΦ_eq, ζ, fun g i ↦ rfl, hCS,
    fun i ↦ invNormalProperSubgroups_quotient_eq_singleton_bot (hN i), H, e, hFull, fun x ↦ ?_⟩
  exact he₀ (qEquiv x)

/-- Specialization when $\Phi(G; C) = \bot$: the original Cayley graph $\mathrm{Cay}(G; C)$ is
directly isomorphic, via the canonical group isomorphism $G \simeq^* \prod_{i=1}^k G / N_i$, to a
full subdirect product of its $\mathsf{NormCayCS}$ normal quotients
$\mathrm{Cay}(G / N_i; CN_i / N_i)$. -/
theorem cayleyGraph_subdirect_decomposition_of_relFrattini_eq_bot [Finite G] {C : Set G}
    (hC : IsInvClosedGenSet C) (hNET : IsNormalEdgeTransitiveCayley C)
    (hPhi : relFrattini G C = ⊥) :
    ∃ (k : ℕ) (_ : 1 ≤ k) (N : Fin k → Subgroup G)
      (hN : ∀ i, N i ∈ maxInvNormalProperSubgroups G C),
      have : ∀ i, (N i).Normal := fun i ↦ (hN i).prop.1
      let Γ : ∀ i, SimpleGraph (G ⧸ N i) :=
        fun i ↦ cayleyGraph (G ⧸ N i) (quotientConnSet C (N i))
      (⨅ i, N i) = ⊥ ∧
      ∃ (ζ : G ≃* ∀ i, G ⧸ N i),
        (∀ (g : G) (i : Fin k), ζ g i = (g : G ⧸ N i)) ∧
        (∀ i, IsNormCayCS (quotientConnSet C (N i))) ∧
        (∀ i, invNormalProperSubgroups (G ⧸ N i) (quotientConnSet C (N i)) = {⊥}) ∧
        ∃ (H : (SimpleGraph.piTensorProd Γ).Subgraph) (e : cayleyGraph G C ≃g H.coe),
          IsFullSubdirectProductGraph Γ H ∧ ∀ g : G, (e g : ∀ i, G ⧸ N i) = ζ g := by
  obtain ⟨k, hk, N, hN, hΦ_eq, ζΦ, hζΦ, hCS, hA, H, eΦ, hFull, heΦ⟩ :=
    relFrattini_subdirect_decomposition hC hNET
  have hNorm : ∀ i, (N i).Normal := fun i ↦ (hN i).prop.1
  let eBot : G ≃* G ⧸ relFrattini G C :=
    QuotientGroup.quotientBot.symm.trans (QuotientGroup.quotientMulEquivOfEq hPhi.symm)
  have heBot_apply : ∀ g : G, eBot g = (g : G ⧸ relFrattini G C) := fun _ ↦ rfl
  have hC_img : eBot '' C = quotientConnSet C (relFrattini G C) := by
    have hTrans := (isNormalEdgeTransitiveCayley_iff_isTransitiveGenSet hC).mp hNET
    rw [quotientConnSet_eq_image_of_disjoint (disjoint_relFrattini_of_isTransitiveGenSet hTrans)]
    rfl
  let ζ : G ≃* ∀ i, G ⧸ N i := eBot.trans ζΦ
  let eGraph : cayleyGraph G C ≃g
      cayleyGraph (G ⧸ relFrattini G C) (quotientConnSet C (relFrattini G C)) :=
    (eBot.rightCayleyIso C).trans
      { toEquiv := Equiv.refl _
        map_rel_iff' := by rw [hC_img]; intro _ _; exact Iff.rfl }
  let e : cayleyGraph G C ≃g H.coe := eGraph.trans eΦ
  refine ⟨k, hk, N, hN, hΦ_eq.symm.trans hPhi, ζ, fun g i ↦ hζΦ g i, hCS, hA, H, e, hFull,
    fun g ↦ ?_⟩
  exact heΦ (eBot g)

/-- Valency relation between $\mathrm{Cay}(G; C)$ and its relative Frattini quotient
$\mathrm{Cay}(G / \Phi(G; C); C\Phi(G; C) / \Phi(G; C))$ for a finite group $G$ and transitive
inverse-closed generating set $C$: there exists $\ell > 0$ such that every left coset of
$\Phi(G; C)$ meets $C$ in $0$ or $\ell$ elements and
$|C\Phi(G; C) / \Phi(G; C)| = |C| / \ell$. -/
theorem exists_card_quotientConnSet_relFrattini_mul_eq [Finite G] {C : Set G}
    (hC : IsTransitiveGenSet C) :
    ∃ ℓ : ℕ, 0 < ℓ ∧
      (∀ y : G,
        Nat.card ↥(C ∩ ((y * ·) '' (relFrattini G C : Set G))) ∈ ({0, ℓ} : Set ℕ)) ∧
      Nat.card ↥(quotientConnSet C (relFrattini G C)) * ℓ = Nat.card ↥C ∧
      Nat.card ↥(quotientConnSet C (relFrattini G C)) = Nat.card ↥C / ℓ := by
  classical
  have : Fintype G := Fintype.ofFinite G
  let Φ : Subgroup G := relFrattini G C
  obtain ⟨ℓ, hℓ_pos, hℓ_mem⟩ := exists_pos_card_inter_leftCoset_relFrattini hC
  have hQ_eq : quotientConnSet C Φ = QuotientGroup.mk' Φ '' C :=
    quotientConnSet_eq_image_of_disjoint (disjoint_relFrattini_of_isTransitiveGenSet hC)
  let f : ↥C → ↥(quotientConnSet C Φ) := fun c ↦
    ⟨QuotientGroup.mk' Φ c.1, hQ_eq ▸ ⟨c.1, c.2, rfl⟩⟩
  have hfib_card : ∀ q : ↥(quotientConnSet C Φ), Fintype.card {c : ↥C // f c = q} = ℓ := by
    rintro ⟨q, hq⟩
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    have hq' : (y : G ⧸ Φ) ∈ QuotientGroup.mk' Φ '' C := hQ_eq ▸ hq
    obtain ⟨c₀, hc₀C, hc₀_eq⟩ := hq'
    have hc₀_cos : c₀ ∈ C ∩ ((y * ·) '' (Φ : Set G)) :=
      ⟨hc₀C, y⁻¹ * c₀, QuotientGroup.eq.mp hc₀_eq.symm, by group⟩
    let S : Set G := C ∩ ((y * ·) '' (Φ : Set G))
    have hEquiv : {c : ↥C // f c = ⟨(y : G ⧸ Φ), hq⟩} ≃ ↥S :=
      { toFun := fun ⟨⟨c, hcC⟩, hfc⟩ ↦
          ⟨c, hcC, y⁻¹ * c, QuotientGroup.eq.mp (Subtype.ext_iff.mp hfc).symm, by group⟩
        invFun := fun s ↦ ⟨⟨s.1, s.2.1⟩, Subtype.ext <| by
          obtain ⟨n, hnΦ, hyn⟩ := s.2.2
          change (s.1 : G ⧸ Φ) = (y : G ⧸ Φ)
          exact eq_comm.mp (QuotientGroup.eq.mpr (by rw [← hyn]; simpa using hnΦ))⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hS_pos : 0 < Nat.card ↥S := by
      have : Nonempty ↥S := ⟨⟨c₀, hc₀_cos⟩⟩
      exact Nat.card_pos
    have hS_eq : Nat.card ↥S = ℓ := by
      have hmem := hℓ_mem y
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      change Nat.card ↥S = 0 ∨ Nat.card ↥S = ℓ at hmem
      omega
    rw [← Nat.card_eq_fintype_card, Nat.card_congr hEquiv, hS_eq]
  have hmul : Nat.card ↥(quotientConnSet C Φ) * ℓ = Nat.card ↥C := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      ← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma]
    simp [hfib_card]
  exact ⟨ℓ, hℓ_pos, hℓ_mem, hmul, by rw [← hmul, Nat.mul_div_cancel _ hℓ_pos]⟩

end SubdirectDecomposition

/-! ### 4. Transitive Generating Sets, Product Generation, Counterexample, and Sharp Repair -/

/-- The set $\mathcal{T}(G)$ of all transitive inverse-closed generating sets of $G$. -/
def transitiveGenSets (G : Type*) [Group G] : Set (Set G) :=
  {C : Set G | IsTransitiveGenSet C}

theorem transitiveGenSets_def (G : Type*) [Group G] :
    transitiveGenSets G = {C : Set G | IsTransitiveGenSet C} := rfl

section TransitiveGenSetsSection

variable {G H : Type*} [Group G] [Group H]

@[simp, grind =]
theorem mem_transitiveGenSets_iff {C : Set G} :
    C ∈ transitiveGenSets G ↔ IsTransitiveGenSet C := Iff.rfl

/-- Every group automorphism $\sigma \in \mathrm{Aut}(G)$ maps any $C \in \mathcal{T}(G)$ into
$\mathcal{T}(G)$. -/
theorem image_mem_transitiveGenSets {C : Set G} (hC : C ∈ transitiveGenSets G) (σ : MulAut G) :
    σ '' C ∈ transitiveGenSets G :=
  hC.image_mulEquiv σ

/-- The collection $\mathcal{T}(G)$ is $\mathrm{Aut}(G)$-invariant as a set of subsets of $G$. -/
theorem image_image_transitiveGenSets (σ : MulAut G) :
    (fun C : Set G ↦ σ '' C) '' transitiveGenSets G = transitiveGenSets G := by
  ext C
  let τ : MulAut G := σ⁻¹
  refine ⟨?_, fun hC ↦ ⟨τ '' C, image_mem_transitiveGenSets hC τ, ?_⟩⟩
  · rintro ⟨D, hD, rfl⟩
    exact image_mem_transitiveGenSets hD σ
  · ext x
    simp only [Set.mem_image]
    refine ⟨?_, fun hx ↦ ⟨τ x, ⟨x, hx, rfl⟩, by simp [τ]⟩⟩
    rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    simpa [τ] using hy

/-- Concrete counterexample to the literal product-closure claim for transitive inverse-closed
generating sets: on $G = \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ with
$C = \{\mathrm{ofAdd}\, 1\}$, $G$ is nontrivial and finite, $C \in \mathcal{T}(G)$, and
$\mathrm{Aut}(G; C)$ acts transitively on $C$, yet $C \times C \notin \mathcal{T}(G \times G)$
because $\langle C \times C \rangle$ is the proper diagonal subgroup. -/
theorem not_mem_transitiveGenSets_prod_zmod_two :
    let G := Multiplicative (ZMod 2)
    let C : Set G := {Multiplicative.ofAdd (1 : ZMod 2)}
    Nontrivial G ∧ Finite G ∧ C ∈ transitiveGenSets G ∧
      (∀ c ∈ C, ∀ c' ∈ C, ∃ σ ∈ autSetStab G C, σ c = c') ∧
      C ×ˢ C ∉ transitiveGenSets (G × G) := by
  let G := Multiplicative (ZMod 2)
  let a : G := Multiplicative.ofAdd (1 : ZMod 2)
  let C : Set G := {a}
  have ha_ne : a ≠ 1 := by decide
  have ha_inv : a⁻¹ = a := by decide
  have hC_inv : IsInvClosedSet C := by
    refine ⟨⟨a, rfl⟩, fun h1 ↦ ha_ne h1.symm, ?_⟩
    rintro c rfl
    exact ha_inv
  have hC_gen : Subgroup.closure C = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = 1 ∨ x = a := by
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (Multiplicative.toAdd x) with h0 | h1
      · exact Or.inl (Multiplicative.toAdd.injective h0)
      · exact Or.inr (Multiplicative.toAdd.injective h1)
    rcases hx with rfl | rfl
    · exact (Subgroup.closure C).one_mem
    · exact Subgroup.subset_closure rfl
  have hTrans : ∀ c ∈ C, ∀ c' ∈ C, ∃ σ ∈ autSetStab G C, σ c = c' := by
    rintro c rfl c' rfl
    exact ⟨1, (autSetStab G C).one_mem, rfl⟩
  have hC_mem : C ∈ transitiveGenSets G := ⟨⟨hC_inv, hC_gen⟩, Or.inl hTrans⟩
  have hNot : C ×ˢ C ∉ transitiveGenSets (G × G) := by
    intro hprod
    let Δ : Subgroup (G × G) := (MonoidHom.fst G G).eqLocus (MonoidHom.snd G G)
    have hle : Subgroup.closure (C ×ˢ C) ≤ Δ := by
      rw [Subgroup.closure_le]
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      rw [Set.mem_singleton_iff] at hx hy
      exact hx.trans hy.symm
    have ha1_mem : (a, (1 : G)) ∈ Δ := hle (hprod.closure_eq_top ▸ Subgroup.mem_top (a, 1))
    exact ha_ne ha1_mem
  exact ⟨⟨a, 1, ha_ne⟩, inferInstance, hC_mem, hTrans, hNot⟩

private lemma normal_closure_mul_self_of_isInvClosedGenSet {C : Set G} (hC : IsInvClosedGenSet C) :
    (Subgroup.closure (C * C)).Normal := by
  let K : Subgroup G := Subgroup.closure (C * C)
  have hconj_C : ∀ c ∈ C, ∀ x ∈ K, c * x * c⁻¹ ∈ K := by
    intro c hc x hx
    induction hx using Subgroup.closure_induction with
    | mem _ hmem =>
      rcases hmem with ⟨a, ha, b, hb, rfl⟩
      have heq : c * (a * b) * c⁻¹ = (c * a) * (b * c⁻¹) := by group
      rw [heq]
      exact K.mul_mem
        (Subgroup.subset_closure ⟨c, hc, a, ha, rfl⟩)
        (Subgroup.subset_closure ⟨b, hb, c⁻¹, hC.inv_mem hc, rfl⟩)
    | one => simp [K.one_mem]
    | mul x y _ _ hxm hym =>
      have heq : c * (x * y) * c⁻¹ = (c * x * c⁻¹) * (c * y * c⁻¹) := by group
      rw [heq]
      exact K.mul_mem hxm hym
    | inv x _ hxm =>
      have heq : c * x⁻¹ * c⁻¹ = (c * x * c⁻¹)⁻¹ := by group
      rw [heq]
      exact K.inv_mem hxm
  have hC_sub_norm : C ⊆ (Subgroup.normalizer (K : Set G) : Set G) := fun c hc ↦
    Subgroup.mem_normalizer_iff.mpr fun x ↦
      ⟨hconj_C c hc x, fun hx ↦ by
        have hback := hconj_C c⁻¹ (hC.inv_mem hc) (c * x * c⁻¹) hx
        have heq : c⁻¹ * (c * x * c⁻¹) * (c⁻¹)⁻¹ = x := by group
        rwa [heq] at hback⟩
  have hnorm_top : Subgroup.normalizer (K : Set G) = ⊤ :=
    top_le_iff.mp
      (hC.closure_eq_top ▸ (Subgroup.closure_le (Subgroup.normalizer (K : Set G))).mpr hC_sub_norm)
  exact ⟨fun x hx g ↦ (Subgroup.mem_normalizer_iff.mp (hnorm_top ▸ Subgroup.mem_top g) x).mp hx⟩

private lemma quotient_closure_mul_self_eq_one_or {C : Set G} (hC : IsInvClosedGenSet C)
    {c₀ : G} (hc₀ : c₀ ∈ C) :
    have := normal_closure_mul_self_of_isInvClosedGenSet hC
    let K : Subgroup G := Subgroup.closure (C * C)
    (∀ c ∈ C, (c : G ⧸ K) = (c₀ : G ⧸ K)) ∧
      ((c₀ : G ⧸ K) * (c₀ : G ⧸ K) = 1) ∧
      (∀ g : G, (g : G ⧸ K) = 1 ∨ (g : G ⧸ K) = (c₀ : G ⧸ K)) := by
  have := normal_closure_mul_self_of_isInvClosedGenSet hC
  let K : Subgroup G := Subgroup.closure (C * C)
  have hC_eq : ∀ c ∈ C, (c : G ⧸ K) = (c₀ : G ⧸ K) := fun c hc ↦
    QuotientGroup.eq.mpr (Subgroup.subset_closure ⟨c⁻¹, hC.inv_mem hc, c₀, hc₀, rfl⟩)
  have hc₀_sq : (c₀ : G ⧸ K) * (c₀ : G ⧸ K) = 1 := by
    rw [← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
    exact Subgroup.subset_closure ⟨c₀, hc₀, c₀, hc₀, rfl⟩
  refine ⟨hC_eq, hc₀_sq, fun g ↦ ?_⟩
  have hg : g ∈ Subgroup.closure C := hC.closure_eq_top ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem c hc => exact Or.inr (hC_eq c hc)
  | one => exact Or.inl rfl
  | mul x y _ _ hx hy =>
    rw [QuotientGroup.mk_mul]
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Or.inl (by rw [hx, hy, one_mul])
    · exact Or.inr (by rw [hx, hy, one_mul])
    · exact Or.inr (by rw [hx, hy, mul_one])
    · exact Or.inl (by rw [hx, hy, hc₀_sq])
  | inv x _ hx =>
    rw [QuotientGroup.mk_inv]
    rcases hx with hx | hx
    · exact Or.inl (by rw [hx, inv_one])
    · exact Or.inr (by rw [hx, eq_comm, eq_inv_iff_mul_eq_one, hc₀_sq])

private lemma mul_mem_closure_mul_self_iff {C : Set G} (hC : IsInvClosedGenSet C) (x y : G) :
    x * y ∈ Subgroup.closure (C * C) ↔
      (x ∈ Subgroup.closure (C * C) ↔ y ∈ Subgroup.closure (C * C)) := by
  have := normal_closure_mul_self_of_isInvClosedGenSet hC
  let K : Subgroup G := Subgroup.closure (C * C)
  obtain ⟨c₀, hc₀⟩ := hC.nonempty
  obtain ⟨_, hc₀_sq, hall⟩ := quotient_closure_mul_self_eq_one_or hC hc₀
  have hmem_iff : ∀ g : G, g ∈ K ↔ (g : G ⧸ K) = 1 := fun g ↦
    (QuotientGroup.eq_one_iff g).symm
  change x * y ∈ K ↔ (x ∈ K ↔ y ∈ K)
  rw [hmem_iff (x * y), hmem_iff x, hmem_iff y, QuotientGroup.mk_mul]
  rcases hall x with hx | hx <;> rcases hall y with hy | hy <;> rw [hx, hy]
  · simp
  · simp
  · simp
  · simp [hc₀_sq]

/-- A connected Cayley graph $\mathrm{Cay}(G; C)$ (with $C$ an inverse-closed generating set) is
bipartite if and only if the even-word subgroup $\langle C \cdot C \rangle$ is a proper subgroup
of $G$. -/
theorem isBipartite_cayleyGraph_iff_closure_mul_self_ne_top {C : Set G}
    (hC : IsInvClosedGenSet C) :
    (cayleyGraph G C).IsBipartite ↔ Subgroup.closure (C * C) ≠ ⊤ := by
  have := normal_closure_mul_self_of_isInvClosedGenSet hC
  let K : Subgroup G := Subgroup.closure (C * C)
  obtain ⟨c₀, hc₀⟩ := hC.nonempty
  obtain ⟨hC_eq, hc₀_sq, hall⟩ := quotient_closure_mul_self_eq_one_or hC hc₀
  rw [SimpleGraph.isBipartite_iff_exists_isBipartiteWith]
  refine ⟨fun ⟨s, t, hst⟩ htop ↦ ?_, fun hne ↦ ?_⟩
  · have hadj1 : (cayleyGraph G C).Adj 1 c₀ :=
      (cayleyGraph_adj_iff_rev_mul_inv_mem hC.isInvClosedSet).mpr (by simpa using hc₀)
    have hstep :
        ∀ {A B : Set G}, (cayleyGraph G C).IsBipartiteWith A B → (1 : G) ∈ A → False := by
      intro A B hAB h1A
      have hmul_two : ∀ {a b : G}, a ∈ C → b ∈ C → ∀ u ∈ A, (a * b) * u ∈ A := by
        intro a b ha hb u huA
        have hbu : b * u ∈ B := hAB.mem_of_mem_adj huA
          ((cayleyGraph_adj_iff_rev_mul_inv_mem hC.isInvClosedSet).mpr
            (by rwa [mul_inv_cancel_right]))
        have habu : a * (b * u) ∈ A := hAB.mem_of_mem_adj' hbu
          ((cayleyGraph_adj_iff_mul_inv_mem hC.isInvClosedSet).mpr
            (by rwa [mul_inv_cancel_right]))
        rwa [← mul_assoc] at habu
      have hK_act : ∀ x ∈ K, (∀ u ∈ A, x * u ∈ A) ∧ (∀ u ∈ A, x⁻¹ * u ∈ A) := by
        intro x hx
        induction hx using Subgroup.closure_induction with
        | mem _ hmem =>
          rcases hmem with ⟨a, ha, b, hb, rfl⟩
          refine ⟨hmul_two ha hb, fun u huA ↦ ?_⟩
          rw [mul_inv_rev]
          exact hmul_two (hC.inv_mem hb) (hC.inv_mem ha) u huA
        | one => exact ⟨fun u hu ↦ by simpa using hu, fun u hu ↦ by simpa using hu⟩
        | mul x y _ _ hx' hy' =>
          refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
          · rw [mul_assoc]; exact hx'.1 _ (hy'.1 u hu)
          · rw [mul_inv_rev, mul_assoc]; exact hy'.2 _ (hx'.2 u hu)
        | inv x _ hx' =>
          exact ⟨hx'.2, fun u hu ↦ by simpa using hx'.1 u hu⟩
      have hc₀K : c₀ ∈ K := by
        change c₀ ∈ Subgroup.closure (C * C)
        rw [htop]
        exact Subgroup.mem_top c₀
      have hc₀A : c₀ ∈ A := by
        simpa using (hK_act c₀ hc₀K).1 1 h1A
      have hc₀B : c₀ ∈ B := hAB.mem_of_mem_adj h1A hadj1
      exact Set.disjoint_left.mp hAB.disjoint hc₀A hc₀B
    rcases hst.mem_of_adj hadj1 with ⟨h1s, _⟩ | ⟨h1t, _⟩
    · exact hstep hst h1s
    · exact hstep hst.symm h1t
  · refine ⟨(K : Set G), (K : Set G)ᶜ, disjoint_compl_right, fun u v hadj ↦ ?_⟩
    rw [cayleyGraph_adj_iff_rev_mul_inv_mem hC.isInvClosedSet] at hadj
    have hvu_ne : v * u⁻¹ ∉ K := fun hmem ↦ by
      have hc₀_K : (c₀ : G ⧸ K) = 1 :=
        (hC_eq (v * u⁻¹) hadj).symm.trans ((QuotientGroup.eq_one_iff _).mpr hmem)
      have hsub : C ⊆ (K : Set G) := fun c hc ↦
        (QuotientGroup.eq_one_iff c).mp ((hC_eq c hc).trans hc₀_K)
      exact hne (top_le_iff.mp (hC.closure_eq_top ▸ (Subgroup.closure_le K).mpr hsub))
    have hpar := mul_mem_closure_mul_self_iff hC (v * u⁻¹) u
    rw [inv_mul_cancel_right] at hpar
    by_cases hu : u ∈ K
    · left
      exact ⟨hu, fun hv ↦ hvu_ne ((hpar.mp hv).mpr hu)⟩
    · right
      exact ⟨hu, hpar.mpr ⟨fun h ↦ (hvu_ne h).elim, fun h ↦ (hu h).elim⟩⟩

private lemma closure_prod_eq_top_of_left_closure_mul_self_eq_top {C : Set G} {D : Set H}
    (hC : IsInvClosedGenSet C) (hD : IsInvClosedGenSet D) (hCC : Subgroup.closure (C * C) = ⊤) :
    Subgroup.closure (C ×ˢ D) = ⊤ := by
  let K : Subgroup (G × H) := Subgroup.closure (C ×ˢ D)
  obtain ⟨c₀, hc₀⟩ := hC.nonempty
  obtain ⟨d₀, hd₀⟩ := hD.nonempty
  have hCC_le : Subgroup.closure (C * C) ≤ K.comap (MonoidHom.inl G H) := by
    rw [Subgroup.closure_le]
    rintro _ ⟨c₁, hc₁, c₂, hc₂, rfl⟩
    have h1 : (c₁, d₀) ∈ K := Subgroup.subset_closure ⟨hc₁, hd₀⟩
    have h2 : (c₂⁻¹, d₀) ∈ K := Subgroup.subset_closure ⟨hC.inv_mem hc₂, hd₀⟩
    have hmul : (c₁, d₀) * (c₂⁻¹, d₀)⁻¹ ∈ K := K.mul_mem h1 (K.inv_mem h2)
    simpa [Prod.mul_def] using hmul
  have hinl : ∀ g : G, (g, (1 : H)) ∈ K := fun g ↦
    hCC_le (hCC ▸ Subgroup.mem_top g)
  have hD_le : Subgroup.closure D ≤ K.comap (MonoidHom.inr G H) := by
    rw [Subgroup.closure_le]
    intro d hd
    have h1 : (c₀⁻¹, (1 : H)) ∈ K := hinl c₀⁻¹
    have h2 : (c₀, d) ∈ K := Subgroup.subset_closure ⟨hc₀, hd⟩
    have hmul : (c₀⁻¹, (1 : H)) * (c₀, d) ∈ K := K.mul_mem h1 h2
    simpa [Prod.mul_def] using hmul
  have hinr : ∀ h : H, ((1 : G), h) ∈ K := fun h ↦
    hD_le (hD.closure_eq_top ▸ Subgroup.mem_top h)
  rw [eq_top_iff]
  rintro ⟨g, h⟩ _
  have heq : (g, h) = (g, (1 : H)) * ((1 : G), h) := by simp
  rw [heq]
  exact K.mul_mem (hinl g) (hinr h)

/-- Exact necessary and sufficient condition for the Cartesian product $C \times D$ of two
inverse-closed generating sets $C \subseteq G$ and $D \subseteq H$ to generate $G \times H$:
$\langle C \times D \rangle = G \times H$ if and only if $\langle C \cdot C \rangle = G$ or
$\langle D \cdot D \rangle = H$. -/
theorem closure_prod_eq_top_iff_closure_mul_self_eq_top {C : Set G} {D : Set H}
    (hC : IsInvClosedGenSet C) (hD : IsInvClosedGenSet D) :
    Subgroup.closure (C ×ˢ D) = ⊤ ↔
      Subgroup.closure (C * C) = ⊤ ∨ Subgroup.closure (D * D) = ⊤ := by
  refine ⟨fun htop ↦ ?_, fun hor ↦ ?_⟩
  · by_contra hboth
    push Not at hboth
    obtain ⟨hCC_ne, hDD_ne⟩ := hboth
    let KG : Subgroup G := Subgroup.closure (C * C)
    let KH : Subgroup H := Subgroup.closure (D * D)
    let M : Subgroup (G × H) :=
      { carrier := {p : G × H | p.1 ∈ KG ↔ p.2 ∈ KH}
        one_mem' := by simp
        mul_mem' := fun {p q} hp hq ↦ by
          change p.1 * q.1 ∈ KG ↔ p.2 * q.2 ∈ KH
          rw [mul_mem_closure_mul_self_iff hC, mul_mem_closure_mul_self_iff hD]
          exact iff_congr hp hq
        inv_mem' := fun {p} hp ↦ by
          change p.1⁻¹ ∈ KG ↔ p.2⁻¹ ∈ KH
          simpa using hp }
    obtain ⟨c₀, hc₀⟩ := hC.nonempty
    obtain ⟨d₀, hd₀⟩ := hD.nonempty
    have := normal_closure_mul_self_of_isInvClosedGenSet hC
    have := normal_closure_mul_self_of_isInvClosedGenSet hD
    obtain ⟨hC_eq, _, _⟩ := quotient_closure_mul_self_eq_one_or hC hc₀
    obtain ⟨hD_eq, _, _⟩ := quotient_closure_mul_self_eq_one_or hD hd₀
    have hC_not : ∀ c ∈ C, c ∉ KG := fun c hc hcK ↦ by
      have hc₀_K : (c₀ : G ⧸ KG) = 1 :=
        (hC_eq c hc).symm.trans ((QuotientGroup.eq_one_iff c).mpr hcK)
      have hsub : C ⊆ (KG : Set G) := fun c' hc' ↦
        (QuotientGroup.eq_one_iff c').mp ((hC_eq c' hc').trans hc₀_K)
      exact hCC_ne (top_le_iff.mp (hC.closure_eq_top ▸ (Subgroup.closure_le KG).mpr hsub))
    have hD_not : ∀ d ∈ D, d ∉ KH := fun d hd hdK ↦ by
      have hd₀_K : (d₀ : H ⧸ KH) = 1 :=
        (hD_eq d hd).symm.trans ((QuotientGroup.eq_one_iff d).mpr hdK)
      have hsub : D ⊆ (KH : Set H) := fun d' hd' ↦
        (QuotientGroup.eq_one_iff d').mp ((hD_eq d' hd').trans hd₀_K)
      exact hDD_ne (top_le_iff.mp (hD.closure_eq_top ▸ (Subgroup.closure_le KH).mpr hsub))
    have hle : Subgroup.closure (C ×ˢ D) ≤ M := by
      rw [Subgroup.closure_le]
      rintro ⟨c, d⟩ ⟨hc, hd⟩
      exact iff_of_false (hC_not c hc) (hD_not d hd)
    have hc₀1 : (c₀, (1 : H)) ∈ M := hle (htop ▸ Subgroup.mem_top (c₀, 1))
    exact hC_not c₀ hc₀ (hc₀1.mpr KH.one_mem)
  · rcases hor with hCC | hDD
    · exact closure_prod_eq_top_of_left_closure_mul_self_eq_top hC hD hCC
    · have hswap : Subgroup.closure (D ×ˢ C) = ⊤ :=
        closure_prod_eq_top_of_left_closure_mul_self_eq_top hD hC hDD
      let eSwap : H × G ≃* G × H := MulEquiv.prodComm
      have himg : (eSwap : H × G → G × H) '' (D ×ˢ C) = C ×ˢ D := by
        ext ⟨g, h⟩
        simp only [eSwap, Set.mem_image, Set.mem_prod, MulEquiv.coe_prodComm, Prod.exists,
          Prod.swap_prod_mk, Prod.mk.injEq]
        exact ⟨fun ⟨h', g', ⟨hh', hg'⟩, heq1, heq2⟩ ↦ ⟨heq1 ▸ hg', heq2 ▸ hh'⟩,
          fun ⟨hg, hh⟩ ↦ ⟨h, g, ⟨hh, hg⟩, rfl, rfl⟩⟩
      rw [← himg]
      have hmap : (eSwap : H × G → G × H) '' (D ×ˢ C) = eSwap.toMonoidHom '' (D ×ˢ C) := rfl
      rw [hmap, ← MonoidHom.map_closure, hswap]
      exact Subgroup.map_top_of_surjective _ eSwap.surjective

/-- Graph-theoretic form of the exact product-generation criterion: $\langle C \times D \rangle =
G \times H$ if and only if at least one of $\mathrm{Cay}(G; C)$ or $\mathrm{Cay}(H; D)$ is
non-bipartite. -/
theorem closure_prod_eq_top_iff_not_isBipartite {C : Set G} {D : Set H}
    (hC : IsInvClosedGenSet C) (hD : IsInvClosedGenSet D) :
    Subgroup.closure (C ×ˢ D) = ⊤ ↔
      ¬ (cayleyGraph G C).IsBipartite ∨ ¬ (cayleyGraph H D).IsBipartite := by
  rw [closure_prod_eq_top_iff_closure_mul_self_eq_top hC hD,
    isBipartite_cayleyGraph_iff_closure_mul_self_ne_top hC,
    isBipartite_cayleyGraph_iff_closure_mul_self_ne_top hD,
    not_not, not_not]

private lemma prodCongr_mem_autSetStab {C : Set G} {D : Set H} {σ : MulAut G} {τ : MulAut H}
    (hσ : σ ∈ autSetStab G C) (hτ : τ ∈ autSetStab H D) :
    σ.prodCongr τ ∈ autSetStab (G × H) (C ×ˢ D) := by
  rw [mem_autSetStab_iff]
  ext ⟨g, h⟩
  refine ⟨?_, fun ⟨hg, hh⟩ ↦ ⟨(σ⁻¹ g, τ⁻¹ h),
    ⟨(apply_mem_iff_of_mem_autSetStab hσ).mp (by simpa using hg),
      (apply_mem_iff_of_mem_autSetStab hτ).mp (by simpa using hh)⟩,
    Prod.ext (σ.apply_symm_apply g) (τ.apply_symm_apply h)⟩⟩
  rintro ⟨⟨g', h'⟩, ⟨hg', hh'⟩, hEq⟩
  change (σ g', τ h') = (g, h) at hEq
  cases hEq
  exact ⟨apply_mem_of_mem_autSetStab hσ hg', apply_mem_of_mem_autSetStab hτ hh'⟩

/-- Sharp repaired product theorem for transitive inverse-closed generating sets: if
$C \in \mathcal{T}(G)$, $D \in \mathcal{T}(H)$, at least one of $\mathrm{Aut}(G; C)$ on $C$ or
$\mathrm{Aut}(H; D)$ on $D$ is transitive, and $\langle C \cdot C \rangle = G$ or
$\langle D \cdot D \rangle = H$, then $C \times D \in \mathcal{T}(G \times H)$. -/
theorem mem_transitiveGenSets_prod_of_closure_mul_self_eq_top {C : Set G} {D : Set H}
    (hC : C ∈ transitiveGenSets G) (hD : D ∈ transitiveGenSets H)
    (hGen : Subgroup.closure (C * C) = ⊤ ∨ Subgroup.closure (D * D) = ⊤)
    (hTrans : (∀ c ∈ C, ∀ c' ∈ C, ∃ σ ∈ autSetStab G C, σ c = c') ∨
      (∀ d ∈ D, ∀ d' ∈ D, ∃ τ ∈ autSetStab H D, τ d = d')) :
    C ×ˢ D ∈ transitiveGenSets (G × H) := by
  rw [mem_transitiveGenSets_iff, isTransitiveGenSet_iff_forall_exists_eq_or_inv]
  refine ⟨⟨isInvClosedSet_prod hC.isInvClosedSet hD.isInvClosedSet,
    (closure_prod_eq_top_iff_closure_mul_self_eq_top hC.isInvClosedGenSet
      hD.isInvClosedGenSet).mpr hGen⟩, ?_⟩
  rintro ⟨c, d⟩ ⟨hc, hd⟩ ⟨c', d'⟩ ⟨hc', hd'⟩
  rcases hTrans with hTransG | hTransH
  · obtain ⟨τ, hτ, hτeq | hτeq⟩ :=
      (isTransitiveGenSet_iff_forall_exists_eq_or_inv.mp hD).2 d hd d' hd'
    · obtain ⟨σ, hσ, hσeq⟩ := hTransG c' hc' c hc
      exact ⟨σ.prodCongr τ, prodCongr_mem_autSetStab hσ hτ,
        Or.inl (Prod.ext hσeq hτeq)⟩
    · obtain ⟨σ, hσ, hσeq⟩ := hTransG c' hc' c⁻¹ (hC.isInvClosedSet.inv_mem hc)
      exact ⟨σ.prodCongr τ, prodCongr_mem_autSetStab hσ hτ,
        Or.inr (Prod.ext hσeq hτeq)⟩
  · obtain ⟨σ, hσ, hσeq | hσeq⟩ :=
      (isTransitiveGenSet_iff_forall_exists_eq_or_inv.mp hC).2 c hc c' hc'
    · obtain ⟨τ, hτ, hτeq⟩ := hTransH d' hd' d hd
      exact ⟨σ.prodCongr τ, prodCongr_mem_autSetStab hσ hτ,
        Or.inl (Prod.ext hσeq hτeq)⟩
    · obtain ⟨τ, hτ, hτeq⟩ := hTransH d' hd' d⁻¹ (hD.isInvClosedSet.inv_mem hd)
      exact ⟨σ.prodCongr τ, prodCongr_mem_autSetStab hσ hτ,
        Or.inr (Prod.ext hσeq hτeq)⟩

/-- Exact necessary and sufficient characterization for $C \times D \in \mathcal{T}(G \times H)$
when $C \in \mathcal{T}(G)$, $D \in \mathcal{T}(H)$, and $\mathrm{Aut}(G; C)$ is transitive on $C$
or $\mathrm{Aut}(H; D)$ is transitive on $D$. -/
theorem mem_transitiveGenSets_prod_iff_of_transitive_left_or_right {C : Set G} {D : Set H}
    (hC : C ∈ transitiveGenSets G) (hD : D ∈ transitiveGenSets H)
    (hTrans : (∀ c ∈ C, ∀ c' ∈ C, ∃ σ ∈ autSetStab G C, σ c = c') ∨
      (∀ d ∈ D, ∀ d' ∈ D, ∃ τ ∈ autSetStab H D, τ d = d')) :
    C ×ˢ D ∈ transitiveGenSets (G × H) ↔
      Subgroup.closure (C * C) = ⊤ ∨ Subgroup.closure (D * D) = ⊤ :=
  ⟨fun hprod ↦
      (closure_prod_eq_top_iff_closure_mul_self_eq_top hC.isInvClosedGenSet
        hD.isInvClosedGenSet).mp hprod.closure_eq_top,
    fun hGen ↦ mem_transitiveGenSets_prod_of_closure_mul_self_eq_top hC hD hGen hTrans⟩

end TransitiveGenSetsSection

end Papers.arxiv_2102_10876

end
