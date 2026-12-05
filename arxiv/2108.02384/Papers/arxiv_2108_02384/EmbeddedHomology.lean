module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shiquan Ren, Chong Wang, Chengyuan Wu, and
Jie Wu, "On The Discrete Morse Functions for Hypergraphs", arXiv:2108.02384 (v1),
https://arxiv.org/abs/2108.02384. Original paper copyright (c) 2021 Shiquan Ren, Chong Wang,
Chengyuan Wu, and Jie Wu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.AlgebraicTopology.SimplicialComplex.EmbeddedHomology
public import Papers.arxiv_2108_02384.HypergraphComplexes

/-!
# Embedded Homology of Hypergraphs and Functoriality

This module formalizes chain complexes and embedded homology groups of hypergraphs, the canonical
homomorphisms connecting $H_*(\delta\mathcal{H}; R)$, $H_*(\mathcal{H}; R)$, and
$H_*(\Delta\mathcal{H}; R)$, and their functoriality and naturality under hypergraph morphisms
(with coincidence for simplicial complexes).

## Main declarations

- **Hypergraph chain complexes and embedded homology**:
  `FinHypergraph.lowerComplex_inclusion_chainMap_injective`,
  `FinHypergraph.boundary_comp_lowerComplex_inclusion_chainMap`,
  `FinHypergraph.isSubchainComplex_range_lowerComplex_inclusion`,
  `FinHypergraph.upperComplex_infChainSubmodule_zero`,
  `FinHypergraph.upperComplex_infChainSubmodule_succ`,
  `FinHypergraph.upperComplex_supChainSubmodule_eq`,
  `FinHypergraph.upperComplex_inf_sup_subchain_inclusions`,
  `FinHypergraph.upperComplex_bijective_inf_sup_homologyMap`,
  `FinHypergraph.upperComplex_infToSupHomologyEquiv`, `FinHypergraph.upperChainSubmodule`,
  `FinHypergraph.mem_upperChainSubmodule_iff`, `FinHypergraph.infChain`, `FinHypergraph.supChain`,
  `FinHypergraph.EmbeddedHomology`, `FinHypergraph.infToSupHomologyEquiv`,
  `FinHypergraph.embeddedHomologyToSimplicialEquiv`.
- **Homomorphisms and functoriality**:
  `FinHypergraph.range_lowerComplex_inclusion_le_infChain`, `FinHypergraph.infChain_le_supChain`,
  `FinHypergraph.lowerToEmbeddedHomology`, `FinHypergraph.supToUpperHomology`,
  `FinHypergraph.embeddedToUpperHomology`,
  `FinHypergraph.embeddedToUpperHomology_eq_supToUpperHomology_comp`,
  `FinHypergraph.Hom.map_upperChainSubmodule_le`, `FinHypergraph.Hom.lowerHomologyMap`,
  `FinHypergraph.Hom.upperHomologyMap`, `FinHypergraph.Hom.embeddedHomologyMap`,
  `FinHypergraph.lowerToEmbeddedHomology_naturality`,
  `FinHypergraph.embeddedToUpperHomology_naturality`,
  `FinHypergraph.IsSimplicialComplex.lowerToEmbeddedEquiv`,
  `FinHypergraph.IsSimplicialComplex.embeddedToUpperEquiv`,
  `FinHypergraph.IsSimplicialComplex.homologyMaps_eq_simplicialHomologyMap`,
  `FinHypergraph.Hom.ofPreComplex_homologyMaps_eq_simplicialHomologyMap`.

## Source correspondence

Coverage of Sections 2.2 and 2.3 (`lines 461–729`) of
`main.tex` (`arXiv:2108.02384v1`):
- Chain complexes and embedded homology (`lines 461–604`, `\label{eq-2.99}`, `\label{le-rev8}`,
  `\label{eq-0.1}`, `\label{def-rev321}`): `PreAbstractSimplicialComplex.infChainSubmodule`,
  `PreAbstractSimplicialComplex.supChainSubmodule`,
  `PreAbstractSimplicialComplex.bijective_subchainInclusionHomologyMap_inf_sup`,
  `PreAbstractSimplicialComplex.infToSupHomologyEquiv`,
  `PreAbstractSimplicialComplex.EmbeddedHomology`,
  `FinHypergraph.lowerComplex_inclusion_chainMap_injective`,
  `FinHypergraph.boundary_comp_lowerComplex_inclusion_chainMap`,
  `FinHypergraph.isSubchainComplex_range_lowerComplex_inclusion`,
  `FinHypergraph.upperComplex_infChainSubmodule_zero`,
  `FinHypergraph.upperComplex_infChainSubmodule_succ`,
  `FinHypergraph.upperComplex_supChainSubmodule_eq`,
  `FinHypergraph.upperComplex_inf_sup_subchain_inclusions`,
  `FinHypergraph.upperComplex_bijective_inf_sup_homologyMap`,
  `FinHypergraph.upperComplex_infToSupHomologyEquiv`, `FinHypergraph.upperChainSubmodule`,
  `FinHypergraph.infChain`, `FinHypergraph.supChain`, `FinHypergraph.EmbeddedHomology`,
  `FinHypergraph.infToSupHomologyEquiv`, `FinHypergraph.embeddedHomologyToSimplicialEquiv`.
- Homomorphisms among homology groups (`lines 608–723`, `\label{le-rev-aza}`, `\label{pr-rev-axz}`,
  `\label{e88-1}`, `\label{e88-2}`, `\label{e88-3}`):
  `FinHypergraph.range_lowerComplex_inclusion_le_infChain`, `FinHypergraph.infChain_le_supChain`,
  `FinHypergraph.lowerToEmbeddedHomology`, `FinHypergraph.supToUpperHomology`,
  `FinHypergraph.embeddedToUpperHomology`,
  `FinHypergraph.embeddedToUpperHomology_eq_supToUpperHomology_comp`,
  `FinHypergraph.Hom.lowerHomologyMap`, `FinHypergraph.Hom.upperHomologyMap`,
  `FinHypergraph.Hom.embeddedHomologyMap`, `FinHypergraph.lowerToEmbeddedHomology_naturality`,
  `FinHypergraph.embeddedToUpperHomology_naturality`,
  `FinHypergraph.IsSimplicialComplex.lowerToEmbeddedEquiv`,
  `FinHypergraph.IsSimplicialComplex.embeddedToUpperEquiv`,
  `FinHypergraph.IsSimplicialComplex.homologyMaps_eq_simplicialHomologyMap`,
  `FinHypergraph.Hom.ofPreComplex_homologyMaps_eq_simplicialHomologyMap`.

-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2108_02384

universe u u₁ u₂ u₃ v

namespace FinHypergraph

open PreAbstractSimplicialComplex (OrderedCell OrderedChain SimplicialMap simplicialHomologyMap
  simplicialHomologyMap_id simplicialHomologyMap_comp subchainInclusionHomologyMap)

/-! ### 1. Chain complexes and embedded homology for hypergraphs -/

section LowerSubchain
variable {V : Type u} [LinearOrder V] (H : FinHypergraph V) (R : Type v) [Ring R]

/-- The subcomplex inclusion `H.lowerComplex ≤ H.upperComplex` induces an injective chain map
$C_n(\delta\mathcal{H}; R) \to C_n(\Delta\mathcal{H}; R)$ in every degree `n`. -/
theorem lowerComplex_inclusion_chainMap_injective (n : ℕ) :
    Function.Injective
      (OrderedChain.map R (SimplicialMap.inclusion H.lowerComplex_le_upperComplex) n) :=
  OrderedChain.map_inclusion_injective R H.lowerComplex_le_upperComplex n
/-- The inclusion chain map $C_*(\delta\mathcal{H}; R) \to C_*(\Delta\mathcal{H}; R)$ commutes with
the ordered simplicial boundary `OrderedChain.boundary` in every degree `n`. -/
theorem boundary_comp_lowerComplex_inclusion_chainMap (n : ℕ) :
    (OrderedChain.boundary H.upperComplex R n).comp
      (OrderedChain.map R (SimplicialMap.inclusion H.lowerComplex_le_upperComplex) (n + 1)) =
    (OrderedChain.map R (SimplicialMap.inclusion H.lowerComplex_le_upperComplex) n).comp
      (OrderedChain.boundary H.lowerComplex R n) :=
  OrderedChain.boundary_comp_map R (SimplicialMap.inclusion H.lowerComplex_le_upperComplex) n
/-- The embedded image of $C_*(\delta\mathcal{H}; R)$ inside $C_*(\Delta\mathcal{H}; R)$ forms a
sub-chain complex of `H.upperComplex.OrderedChain R`. -/
theorem isSubchainComplex_range_lowerComplex_inclusion :
    H.upperComplex.IsSubchainComplex (fun n ↦ LinearMap.range
      (OrderedChain.map R (SimplicialMap.inclusion H.lowerComplex_le_upperComplex) n)) := by
  rw [H.upperComplex.isSubchainComplex_def]; rintro n _ ⟨x, rfl⟩
  exact ⟨OrderedChain.boundary H.lowerComplex R n x, (OrderedChain.boundary_map_apply R
    (SimplicialMap.inclusion H.lowerComplex_le_upperComplex) n x).symm⟩
end LowerSubchain

section GradedUpperSubmodule
variable {V : Type u} [LinearOrder V] (H : FinHypergraph V) {R : Type v} [Ring R]
variable (D : ∀ n : ℕ, Submodule R (H.upperComplex.OrderedChain R n))

/-- In degree `0`, $\mathrm{Inf}_0(D_*, C_*(\Delta\mathcal{H}; R)) = D_0$. -/
theorem upperComplex_infChainSubmodule_zero : H.upperComplex.infChainSubmodule D 0 = D 0 :=
  H.upperComplex.infChainSubmodule_zero D
/-- In degree `n + 1`, $\mathrm{Inf}_{n + 1}(D_*, C_*(\Delta\mathcal{H}; R)) =
D_{n + 1} \cap \partial^{-1}(D_n)$. -/
theorem upperComplex_infChainSubmodule_succ (n : ℕ) :
    H.upperComplex.infChainSubmodule D (n + 1) =
      D (n + 1) ⊓ (D n).comap (OrderedChain.boundary H.upperComplex R n) :=
  H.upperComplex.infChainSubmodule_succ D n
/-- In degree `n`, $\mathrm{Sup}_n(D_*, C_*(\Delta\mathcal{H}; R)) = D_n + \partial(D_{n + 1})$. -/
theorem upperComplex_supChainSubmodule_eq (n : ℕ) :
    H.upperComplex.supChainSubmodule D n =
      D n ⊔ (D (n + 1)).map (OrderedChain.boundary H.upperComplex R n) :=
  H.upperComplex.supChainSubmodule_eq D n
/-- Chain of sub-chain complex inclusions
$\mathrm{Inf}_*(D_*) \subseteq \mathrm{Sup}_*(D_*) \subseteq C_*(\Delta\mathcal{H}; R)$ on
`H.upperComplex`. -/
theorem upperComplex_inf_sup_subchain_inclusions :
    H.upperComplex.IsSubchainComplex (H.upperComplex.infChainSubmodule D) ∧
    H.upperComplex.IsSubchainComplex (H.upperComplex.supChainSubmodule D) ∧
    (∀ n : ℕ, H.upperComplex.infChainSubmodule D n ≤ H.upperComplex.supChainSubmodule D n) ∧
    (∀ n : ℕ, H.upperComplex.supChainSubmodule D n ≤ ⊤) :=
  ⟨H.upperComplex.isSubchainComplex_infChainSubmodule D,
    H.upperComplex.isSubchainComplex_supChainSubmodule D,
    H.upperComplex.infChainSubmodule_le_supChainSubmodule D, fun _ ↦ le_top⟩
/-- The canonical inclusion $\mathrm{Inf}_*(D_*) \hookrightarrow \mathrm{Sup}_*(D_*)$ on
`H.upperComplex` induces a bijection on homology in every degree `n`. -/
theorem upperComplex_bijective_inf_sup_homologyMap (n : ℕ) :
    Function.Bijective
      (subchainInclusionHomologyMap (H.upperComplex.infChainSubmodule_le_supChainSubmodule D) n) :=
  H.upperComplex.bijective_subchainInclusionHomologyMap_inf_sup D n
/-- Canonical `R`-linear isomorphism
$H_n(\mathrm{Inf}_*(D_*, C_*(\Delta\mathcal{H}; R))) \simeq_R
H_n(\mathrm{Sup}_*(D_*, C_*(\Delta\mathcal{H}; R)))$ induced by inclusion on `H.upperComplex`. -/
def upperComplex_infToSupHomologyEquiv (n : ℕ) :
    H.upperComplex.EmbeddedHomology D n ≃ₗ[R] H.upperComplex.SupHomology D n :=
  H.upperComplex.infToSupHomologyEquiv D n
theorem upperComplex_infToSupHomologyEquiv_def (n : ℕ) :
    H.upperComplex_infToSupHomologyEquiv D n = H.upperComplex.infToSupHomologyEquiv D n := rfl
end GradedUpperSubmodule

section UpperChainSubmodule
variable {V : Type u}

/-- The graded `R`-submodule $R(\mathcal{H})_n \le C_n(\Delta\mathcal{H}; R)$ spanned by the
`n`-hyperedges of `H` inside the ordered `n`-chains of `H.upperComplex`. -/
def upperChainSubmodule (H : FinHypergraph V) (R : Type v) [Semiring R] (n : ℕ) :
    Submodule R (H.upperComplex.OrderedChain R n) :=
  Submodule.span R {Finsupp.single c 1 | (c : H.upperComplex.OrderedCell n) (_ : c.1.1 ∈ H)}
theorem upperChainSubmodule_def (H : FinHypergraph V) (R : Type v) [Semiring R] (n : ℕ) :
    H.upperChainSubmodule R n = Submodule.span R
      {Finsupp.single c 1 | (c : H.upperComplex.OrderedCell n) (_ : c.1.1 ∈ H)} := rfl
/-- Support characterization of $R(\mathcal{H})_n$: an ordered `n`-chain of `H.upperComplex` lies in
`H.upperChainSubmodule R n` if and only if every cell in its support is a hyperedge of `H`. -/
@[simp, grind =] theorem mem_upperChainSubmodule_iff {H : FinHypergraph V} {R : Type v} [Semiring R]
    {n : ℕ} {x : H.upperComplex.OrderedChain R n} :
    x ∈ H.upperChainSubmodule R n ↔ ∀ c ∈ x.support, c.1.1 ∈ H := by
  classical
  rw [upperChainSubmodule_def]
  refine ⟨fun hx ↦ Submodule.span_induction (by
      rintro _ ⟨d, hd, rfl⟩ c hc
      exact (Finset.mem_singleton.mp (Finsupp.support_single_subset hc)) ▸ hd) (by simp)
    (fun _ _ _ _ hy hz c hc ↦ (Finset.mem_union.mp (Finsupp.support_add hc)).elim (hy c) (hz c))
    (fun _ _ _ hy c hc ↦ hy c (Finsupp.support_smul hc)) hx, fun hx ↦ ?_⟩
  rw [← Finsupp.sum_single x]; refine Submodule.sum_mem _ fun c hc ↦ ?_
  rw [show Finsupp.single c (x c) = (x c) • Finsupp.single c (1 : R) by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, hx c hc, rfl⟩)
/-- A basis multiple `Finsupp.single c r` belongs to `H.upperChainSubmodule R n` whenever
`c.1.1 ∈ H`. -/
theorem single_mem_upperChainSubmodule {H : FinHypergraph V} {R : Type v} [Semiring R] {n : ℕ}
    {c : H.upperComplex.OrderedCell n} (hc : c.1.1 ∈ H) (r : R) :
    Finsupp.single c r ∈ H.upperChainSubmodule R n := by
  classical
  exact mem_upperChainSubmodule_iff.mpr fun _ hd ↦
    (Finset.mem_singleton.mp (Finsupp.support_single_subset hd)) ▸ hc
/-- When `H` is a simplicial complex, `H.upperChainSubmodule R n = ⊤` in every degree `n`. -/
theorem IsSimplicialComplex.upperChainSubmodule_eq_top {H : FinHypergraph V}
    (hH : H.IsSimplicialComplex) (R : Type v) [Semiring R] (n : ℕ) :
    H.upperChainSubmodule R n = ⊤ := by
  rw [eq_top_iff]; intro x _; rw [mem_upperChainSubmodule_iff]; intro c _
  have hmem : c.1.1 ∈ (H.upperComplex : FinHypergraph V) := c.1.2
  rwa [H.upperComplex_eq_self_iff.mpr hH] at hmem
@[simp] theorem upperChainSubmodule_ofPreComplex (K : PreAbstractSimplicialComplex V)
    (R : Type v) [Semiring R] (n : ℕ) : (K : FinHypergraph V).upperChainSubmodule R n = ⊤ :=
  (isSimplicialComplex_ofPreComplex K).upperChainSubmodule_eq_top R n
end UpperChainSubmodule

section HypergraphEmbeddedHomology
variable {V : Type u} [LinearOrder V]

/-- The infimum chain complex $\mathrm{Inf}_n(R(\mathcal{H})_*, C_*(\Delta\mathcal{H}; R))$ of a
hypergraph `H` over `R`. -/
def infChain (H : FinHypergraph V) (R : Type v) [Ring R] (n : ℕ) :
    Submodule R (H.upperComplex.OrderedChain R n) :=
  H.upperComplex.infChainSubmodule (H.upperChainSubmodule R) n
theorem infChain_def (H : FinHypergraph V) (R : Type v) [Ring R] (n : ℕ) :
    H.infChain R n = H.upperComplex.infChainSubmodule (H.upperChainSubmodule R) n := rfl
/-- `H.infChain R` is a sub-chain complex of `H.upperComplex.OrderedChain R`. -/
theorem isSubchainComplex_infChain (H : FinHypergraph V) (R : Type v) [Ring R] :
    H.upperComplex.IsSubchainComplex (H.infChain R) :=
  H.upperComplex.isSubchainComplex_infChainSubmodule (H.upperChainSubmodule R)
@[simp, grind =] theorem infChain_zero (H : FinHypergraph V) (R : Type v) [Ring R] :
    H.infChain R 0 = H.upperChainSubmodule R 0 :=
  H.upperComplex.infChainSubmodule_zero (H.upperChainSubmodule R)
@[simp, grind =] theorem infChain_succ (H : FinHypergraph V) (R : Type v) [Ring R] (n : ℕ) :
    H.infChain R (n + 1) = H.upperChainSubmodule R (n + 1) ⊓
      (H.upperChainSubmodule R n).comap (OrderedChain.boundary H.upperComplex R n) :=
  H.upperComplex.infChainSubmodule_succ (H.upperChainSubmodule R) n
/-- The supremum chain complex $\mathrm{Sup}_n(R(\mathcal{H})_*, C_*(\Delta\mathcal{H}; R))$ of a
hypergraph `H` over `R`. -/
def supChain (H : FinHypergraph V) (R : Type v) [Ring R] (n : ℕ) :
    Submodule R (H.upperComplex.OrderedChain R n) :=
  H.upperComplex.supChainSubmodule (H.upperChainSubmodule R) n
theorem supChain_def (H : FinHypergraph V) (R : Type v) [Ring R] (n : ℕ) :
    H.supChain R n = H.upperComplex.supChainSubmodule (H.upperChainSubmodule R) n := rfl
/-- `H.supChain R` is a sub-chain complex of `H.upperComplex.OrderedChain R`. -/
theorem isSubchainComplex_supChain (H : FinHypergraph V) (R : Type v) [Ring R] :
    H.upperComplex.IsSubchainComplex (H.supChain R) :=
  H.upperComplex.isSubchainComplex_supChainSubmodule (H.upperChainSubmodule R)
@[simp, grind =] theorem supChain_eq (H : FinHypergraph V) (R : Type v) [Ring R] (n : ℕ) :
    H.supChain R n = H.upperChainSubmodule R n ⊔
      (H.upperChainSubmodule R (n + 1)).map (OrderedChain.boundary H.upperComplex R n) :=
  H.upperComplex.supChainSubmodule_eq (H.upperChainSubmodule R) n
/-- In degree `0`, cycles of `H.infChain R` are precisely `H.upperChainSubmodule R 0`. -/
theorem mem_subchainCycles_infChain_zero_iff {H : FinHypergraph V} {R : Type v} [Ring R]
    {z : H.upperComplex.OrderedChain R 0} :
    z ∈ H.upperComplex.SubchainCycles (H.infChain R) 0 ↔ z ∈ H.upperChainSubmodule R 0 := by simp
/-- In degree `m + 1`, cycles of `H.infChain R` are chains in `H.upperChainSubmodule R (m + 1)`
with vanishing boundary in `H.upperComplex`. -/
theorem mem_subchainCycles_infChain_succ_iff {H : FinHypergraph V} {R : Type v} [Ring R]
    {m : ℕ} {z : H.upperComplex.OrderedChain R (m + 1)} :
    z ∈ H.upperComplex.SubchainCycles (H.infChain R) (m + 1) ↔
      z ∈ H.upperChainSubmodule R (m + 1) ∧ OrderedChain.boundary H.upperComplex R m z = 0 := by
  rw [PreAbstractSimplicialComplex.mem_subchainCycles_iff, infChain_succ, Submodule.mem_inf,
    Submodule.mem_comap, OrderedChain.outBoundary_succ]
  exact ⟨fun ⟨⟨hz, _⟩, hb⟩ ↦ ⟨hz, hb⟩, fun ⟨hz, hb⟩ ↦ ⟨⟨hz, hb.symm ▸ zero_mem _⟩, hb⟩⟩
/-- The `n`-th *embedded homology* module $H_n(\mathcal{H}; R) :=
H_n(R(\mathcal{H})_*, C_*(\Delta\mathcal{H}; R))$ of a hypergraph `H` with coefficients in `R`. -/
abbrev EmbeddedHomology (H : FinHypergraph V) (R : Type v) [Ring R] (n : ℕ) : Type (max u v) :=
  H.upperComplex.EmbeddedHomology (H.upperChainSubmodule R) n
/-- Canonical `R`-linear isomorphism between `H.EmbeddedHomology R n` and
`H.upperComplex.SupHomology (H.upperChainSubmodule R) n`. -/
def infToSupHomologyEquiv (H : FinHypergraph V) (R : Type v) [Ring R] (n : ℕ) :
    H.EmbeddedHomology R n ≃ₗ[R] H.upperComplex.SupHomology (H.upperChainSubmodule R) n :=
  H.upperComplex.infToSupHomologyEquiv (H.upperChainSubmodule R) n
theorem infToSupHomologyEquiv_def (H : FinHypergraph V) (R : Type v) [Ring R] (n : ℕ) :
    H.infToSupHomologyEquiv R n =
      H.upperComplex.infToSupHomologyEquiv (H.upperChainSubmodule R) n := rfl
@[simp] theorem infToSupHomologyEquiv_toLinearMap (H : FinHypergraph V) (R : Type v) [Ring R]
    (n : ℕ) : (H.infToSupHomologyEquiv R n).toLinearMap =
      subchainInclusionHomologyMap
        (H.upperComplex.infChainSubmodule_le_supChainSubmodule (H.upperChainSubmodule R)) n := rfl
/-- Canonical `R`-linear isomorphism on `SimplicialHomology` induced by complex equality `K = L`. -/
def eqSimplicialHomologyEquiv {K L : PreAbstractSimplicialComplex V} (h : K = L)
    (R : Type v) [Ring R] (n : ℕ) :
    K.SimplicialHomology R n ≃ₗ[R] L.SimplicialHomology R n :=
  LinearEquiv.ofLinearMap
    (simplicialHomologyMap R (SimplicialMap.inclusion h.le) n)
    (simplicialHomologyMap R (SimplicialMap.inclusion h.ge) n)
    (by rw [← simplicialHomologyMap_comp,
      show (SimplicialMap.inclusion h.le).comp (SimplicialMap.inclusion h.ge) =
        SimplicialMap.id L from DFunLike.ext _ _ fun _ ↦ by simp, simplicialHomologyMap_id])
    (by rw [← simplicialHomologyMap_comp,
      show (SimplicialMap.inclusion h.ge).comp (SimplicialMap.inclusion h.le) =
        SimplicialMap.id K from DFunLike.ext _ _ fun _ ↦ by simp, simplicialHomologyMap_id])
@[simp] theorem eqSimplicialHomologyEquiv_toLinearMap {K L : PreAbstractSimplicialComplex V}
    (h : K = L) (R : Type v) [Ring R] (n : ℕ) :
    (eqSimplicialHomologyEquiv h R n).toLinearMap =
      simplicialHomologyMap R (SimplicialMap.inclusion h.le) n := rfl
@[simp] theorem eqSimplicialHomologyEquiv_symm_toLinearMap {K L : PreAbstractSimplicialComplex V}
    (h : K = L) (R : Type v) [Ring R] (n : ℕ) :
    (eqSimplicialHomologyEquiv h R n).symm.toLinearMap =
      simplicialHomologyMap R (SimplicialMap.inclusion h.ge) n := rfl
end HypergraphEmbeddedHomology

/-! ### 2. Homomorphisms among homology groups and functoriality -/

section CanonicalHomomorphisms
variable {V : Type u} [LinearOrder V] (H : FinHypergraph V) (R : Type v) [Ring R]

private theorem range_lowerComplex_inclusion_le_upperChainSubmodule (n : ℕ) :
    LinearMap.range
      (OrderedChain.map R (SimplicialMap.inclusion H.lowerComplex_le_upperComplex) n) ≤
      H.upperChainSubmodule R n := by
  rintro _ ⟨x, rfl⟩
  refine Finsupp.induction_linear x (by rw [map_zero]; exact zero_mem _)
    (fun _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy) fun c r ↦ ?_
  rw [mem_upperChainSubmodule_iff]; intro d hd
  rw [OrderedChain.support_map_single_subset R
    (SimplicialMap.inclusion H.lowerComplex_le_upperComplex) c r hd,
    show c.1.1.image (SimplicialMap.inclusion H.lowerComplex_le_upperComplex) = c.1.1 by simp]
  exact H.lowerComplex_le_self c.1.2
/-- The chain-complex image of $C_n(\delta\mathcal{H}; R)$ inside $C_n(\Delta\mathcal{H}; R)$ lies
in `H.infChain R n` in every degree `n`. -/
theorem range_lowerComplex_inclusion_le_infChain (n : ℕ) :
    LinearMap.range
      (OrderedChain.map R (SimplicialMap.inclusion H.lowerComplex_le_upperComplex) n) ≤
      H.infChain R n :=
  H.upperComplex.le_infChainSubmodule_of_isSubchainComplex
    (H.isSubchainComplex_range_lowerComplex_inclusion R)
    (H.range_lowerComplex_inclusion_le_upperChainSubmodule R) n
/-- In every degree `n`, `H.infChain R n` is contained in `H.supChain R n`. -/
theorem infChain_le_supChain (n : ℕ) : H.infChain R n ≤ H.supChain R n :=
  H.upperComplex.infChainSubmodule_le_supChainSubmodule (H.upperChainSubmodule R) n
/-- Canonical `R`-linear homomorphism $(\iota^\delta)_* : H_n(\delta\mathcal{H}; R) \to
H_n(\mathcal{H}; R)$ induced by the inclusion $\delta\mathcal{H} \subseteq \mathcal{H}$. -/
def lowerToEmbeddedHomology (n : ℕ) :
    H.lowerComplex.SimplicialHomology R n →ₗ[R] H.EmbeddedHomology R n :=
  Submodule.mapQ _ _
    (((OrderedChain.map R (SimplicialMap.inclusion H.lowerComplex_le_upperComplex) n).comp
      (LinearMap.ker (OrderedChain.outBoundary H.lowerComplex R n)).subtype).codRestrict
      (H.upperComplex.SubchainCycles (H.infChain R) n) fun z ↦
        ⟨H.range_lowerComplex_inclusion_le_infChain R n ⟨z.1, rfl⟩, by
          cases n with
          | zero => rfl
          | succ m =>
            have hz : OrderedChain.boundary H.lowerComplex R m z.1 = 0 := LinearMap.mem_ker.mp z.2
            change OrderedChain.boundary H.upperComplex R m
              (OrderedChain.map R (SimplicialMap.inclusion H.lowerComplex_le_upperComplex)
                (m + 1) z.1) = 0
            rw [OrderedChain.boundary_map_apply, hz, map_zero]⟩)
    (by rintro ⟨z, hz⟩ ⟨w, rfl⟩
        exact ⟨OrderedChain.map R (SimplicialMap.inclusion H.lowerComplex_le_upperComplex)
          (n + 1) w, H.range_lowerComplex_inclusion_le_infChain R (n + 1) ⟨w, rfl⟩,
          OrderedChain.boundary_map_apply R _ n w⟩)
@[simp, grind =] theorem lowerToEmbeddedHomology_mk (n : ℕ)
    (z : LinearMap.ker (OrderedChain.outBoundary H.lowerComplex R n)) :
    H.lowerToEmbeddedHomology R n (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk
        ⟨OrderedChain.map R (SimplicialMap.inclusion H.lowerComplex_le_upperComplex) n z.1,
          H.range_lowerComplex_inclusion_le_infChain R n ⟨z.1, rfl⟩, by
            cases n with
            | zero => rfl
            | succ m =>
              have hz : OrderedChain.boundary H.lowerComplex R m z.1 = 0 :=
                LinearMap.mem_ker.mp z.2
              change OrderedChain.boundary H.upperComplex R m
                (OrderedChain.map R (SimplicialMap.inclusion H.lowerComplex_le_upperComplex)
                  (m + 1) z.1) = 0
              rw [OrderedChain.boundary_map_apply, hz, map_zero]⟩ := rfl
/-- Canonical `R`-linear homomorphism
$H_n(\mathrm{Sup}_*(R(\mathcal{H})_*)) \to H_n(\Delta\mathcal{H}; R)$ induced by the chain
inclusion $\mathrm{Sup}_*(R(\mathcal{H})_*) \subseteq C_*(\Delta\mathcal{H}; R)$. -/
def supToUpperHomology (n : ℕ) :
    H.upperComplex.SupHomology (H.upperChainSubmodule R) n →ₗ[R]
      H.upperComplex.SimplicialHomology R n :=
  Submodule.mapQ _ _ ((H.upperComplex.SubchainCycles (H.supChain R) n).subtype.codRestrict
    (LinearMap.ker (OrderedChain.outBoundary H.upperComplex R n)) fun z ↦ z.2.2)
    (by rintro ⟨z, hz⟩ ⟨w, -, rfl⟩; exact ⟨w, rfl⟩)
@[simp, grind =] theorem supToUpperHomology_mk (n : ℕ)
    (z : H.upperComplex.SubchainCycles (H.supChain R) n) :
    H.supToUpperHomology R n (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨z.1, z.2.2⟩ := rfl
/-- Canonical `R`-linear homomorphism $(\iota^\Delta)_* : H_n(\mathcal{H}; R) \to
H_n(\Delta\mathcal{H}; R)$ induced by the inclusion $\mathcal{H} \subseteq \Delta\mathcal{H}$. -/
def embeddedToUpperHomology (n : ℕ) :
    H.EmbeddedHomology R n →ₗ[R] H.upperComplex.SimplicialHomology R n :=
  Submodule.mapQ _ _ ((H.upperComplex.SubchainCycles (H.infChain R) n).subtype.codRestrict
    (LinearMap.ker (OrderedChain.outBoundary H.upperComplex R n)) fun z ↦ z.2.2)
    (by rintro ⟨z, hz⟩ ⟨w, -, rfl⟩; exact ⟨w, rfl⟩)
@[simp, grind =] theorem embeddedToUpperHomology_mk (n : ℕ)
    (z : H.upperComplex.SubchainCycles (H.infChain R) n) :
    H.embeddedToUpperHomology R n (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨z.1, z.2.2⟩ := rfl
/-- The canonical map $(\iota^\Delta)_* : H_n(\mathcal{H}; R) \to H_n(\Delta\mathcal{H}; R)$
factors as `H.infToSupHomologyEquiv R n` followed by `H.supToUpperHomology R n`. -/
theorem embeddedToUpperHomology_eq_supToUpperHomology_comp (n : ℕ) :
    H.embeddedToUpperHomology R n =
      (H.supToUpperHomology R n).comp (H.infToSupHomologyEquiv R n).toLinearMap :=
  LinearMap.ext fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl
/-- Composing `lowerToEmbeddedHomology` with `embeddedToUpperHomology` yields the simplicial
homology map induced by `H.lowerComplex ≤ H.upperComplex`. -/
theorem embeddedToUpperHomology_comp_lowerToEmbeddedHomology (n : ℕ) :
    (H.embeddedToUpperHomology R n).comp (H.lowerToEmbeddedHomology R n) =
      simplicialHomologyMap R (SimplicialMap.inclusion H.lowerComplex_le_upperComplex) n :=
  LinearMap.ext fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl
end CanonicalHomomorphisms

namespace Hom
section ToSimplicialMapOfIsSimplicialComplex
variable {V : Type u₁} {W : Type u₂} [DecidableEq W] {H : FinHypergraph V} {H' : FinHypergraph W}
/-- View a hypergraph morphism `φ : H.Hom H'` between simplicial-complex hypergraphs as a
`PreAbstractSimplicialComplex.SimplicialMap`. -/
def toSimplicialMapOfIsSimplicialComplex (hH : H.IsSimplicialComplex)
    (hH' : H'.IsSimplicialComplex) (φ : H.Hom H') :
    SimplicialMap hH.toPreAbstractSimplicialComplex hH'.toPreAbstractSimplicialComplex :=
  Hom.toSimplicialMap (K := hH.toPreAbstractSimplicialComplex)
    (L := hH'.toPreAbstractSimplicialComplex) φ
@[simp] theorem coe_toSimplicialMapOfIsSimplicialComplex (hH : H.IsSimplicialComplex)
    (hH' : H'.IsSimplicialComplex) (φ : H.Hom H') :
    ⇑(φ.toSimplicialMapOfIsSimplicialComplex hH hH') = ⇑φ := rfl
end ToSimplicialMapOfIsSimplicialComplex

section InducedHomologyMaps
variable {V : Type u₁} {W : Type u₂} {U : Type u₃} [LinearOrder V] [LinearOrder W] [LinearOrder U]
variable {H : FinHypergraph V} {H' : FinHypergraph W} {H'' : FinHypergraph U}
/-- For every `φ : H.Hom H'`, the chain map induced by `φ.upperSimplicialMap` carries
`H.upperChainSubmodule R n` into `H'.upperChainSubmodule R n`. -/
theorem map_upperChainSubmodule_le (R : Type v) [Ring R] (φ : H.Hom H') (n : ℕ) :
    (H.upperChainSubmodule R n).map (OrderedChain.map R φ.upperSimplicialMap n) ≤
      H'.upperChainSubmodule R n := by
  rw [Submodule.map_le_iff_le_comap, upperChainSubmodule_def, Submodule.span_le]
  rintro _ ⟨c, hc, rfl⟩; rw [SetLike.mem_coe, Submodule.mem_comap, mem_upperChainSubmodule_iff]
  intro d hd
  rw [OrderedChain.support_map_single_subset R φ.upperSimplicialMap c (1 : R) hd,
    φ.upperSimplicialMap_image_eq]
  exact φ.map_edge hc
/-- Homomorphism $(\delta\varphi)_* : H_n(\delta\mathcal{H}; R) \to H_n(\delta\mathcal{H}'; R)$
induced by a hypergraph morphism `φ : H.Hom H'`. -/
def lowerHomologyMap (R : Type v) [Ring R] (φ : H.Hom H') (n : ℕ) :
    H.lowerComplex.SimplicialHomology R n →ₗ[R] H'.lowerComplex.SimplicialHomology R n :=
  simplicialHomologyMap R φ.lowerSimplicialMap n
theorem lowerHomologyMap_def (R : Type v) [Ring R] (φ : H.Hom H') (n : ℕ) :
    φ.lowerHomologyMap R n = simplicialHomologyMap R φ.lowerSimplicialMap n := rfl
@[simp] theorem lowerHomologyMap_id (R : Type v) [Ring R] (H : FinHypergraph V) (n : ℕ) :
    (Hom.id H).lowerHomologyMap R n = LinearMap.id := by
  rw [lowerHomologyMap_def, lowerSimplicialMap_id, simplicialHomologyMap_id]
theorem lowerHomologyMap_comp (R : Type v) [Ring R] (ψ : H'.Hom H'') (φ : H.Hom H') (n : ℕ) :
    (ψ.comp φ).lowerHomologyMap R n = (ψ.lowerHomologyMap R n).comp (φ.lowerHomologyMap R n) := by
  rw [lowerHomologyMap_def, lowerHomologyMap_def, lowerHomologyMap_def, lowerSimplicialMap_comp,
    simplicialHomologyMap_comp]
/-- Homomorphism $(\Delta\varphi)_* : H_n(\Delta\mathcal{H}; R) \to H_n(\Delta\mathcal{H}'; R)$
induced by a hypergraph morphism `φ : H.Hom H'`. -/
def upperHomologyMap (R : Type v) [Ring R] (φ : H.Hom H') (n : ℕ) :
    H.upperComplex.SimplicialHomology R n →ₗ[R] H'.upperComplex.SimplicialHomology R n :=
  simplicialHomologyMap R φ.upperSimplicialMap n
theorem upperHomologyMap_def (R : Type v) [Ring R] (φ : H.Hom H') (n : ℕ) :
    φ.upperHomologyMap R n = simplicialHomologyMap R φ.upperSimplicialMap n := rfl
@[simp] theorem upperHomologyMap_id (R : Type v) [Ring R] (H : FinHypergraph V) (n : ℕ) :
    (Hom.id H).upperHomologyMap R n = LinearMap.id := by
  rw [upperHomologyMap_def, upperSimplicialMap_id, simplicialHomologyMap_id]
theorem upperHomologyMap_comp (R : Type v) [Ring R] (ψ : H'.Hom H'') (φ : H.Hom H') (n : ℕ) :
    (ψ.comp φ).upperHomologyMap R n = (ψ.upperHomologyMap R n).comp (φ.upperHomologyMap R n) := by
  rw [upperHomologyMap_def, upperHomologyMap_def, upperHomologyMap_def, upperSimplicialMap_comp,
    simplicialHomologyMap_comp]
/-- Homomorphism $\varphi_* : H_n(\mathcal{H}; R) \to H_n(\mathcal{H}'; R)$ on hypergraph embedded
homology induced by a hypergraph morphism `φ : H.Hom H'`. -/
def embeddedHomologyMap (R : Type v) [Ring R] (φ : H.Hom H') (n : ℕ) :
    H.EmbeddedHomology R n →ₗ[R] H'.EmbeddedHomology R n :=
  PreAbstractSimplicialComplex.embeddedHomologyMap φ.upperSimplicialMap
    (φ.map_upperChainSubmodule_le R) n
theorem embeddedHomologyMap_def (R : Type v) [Ring R] (φ : H.Hom H') (n : ℕ) :
    φ.embeddedHomologyMap R n =
      PreAbstractSimplicialComplex.embeddedHomologyMap φ.upperSimplicialMap
        (φ.map_upperChainSubmodule_le R) n := rfl
@[simp] theorem embeddedHomologyMap_id (R : Type v) [Ring R] (H : FinHypergraph V) (n : ℕ) :
    (Hom.id H).embeddedHomologyMap R n = LinearMap.id := by
  refine LinearMap.ext fun q ↦ Quotient.inductionOn' q fun z ↦ ?_
  have hmap : OrderedChain.map R (Hom.id H).upperSimplicialMap n z.1 = z.1 := by
    rw [upperSimplicialMap_id, OrderedChain.map_id, LinearMap.id_apply]
  exact congrArg Submodule.Quotient.mk (Subtype.ext hmap)
theorem embeddedHomologyMap_comp (R : Type v) [Ring R] (ψ : H'.Hom H'') (φ : H.Hom H') (n : ℕ) :
    (ψ.comp φ).embeddedHomologyMap R n =
      (ψ.embeddedHomologyMap R n).comp (φ.embeddedHomologyMap R n) := by
  refine LinearMap.ext fun q ↦ Quotient.inductionOn' q fun z ↦ ?_
  have hmap : OrderedChain.map R (ψ.comp φ).upperSimplicialMap n z.1 =
      OrderedChain.map R ψ.upperSimplicialMap n
        (OrderedChain.map R φ.upperSimplicialMap n z.1) := by
    rw [upperSimplicialMap_comp, OrderedChain.map_comp_apply]
  exact congrArg Submodule.Quotient.mk (Subtype.ext hmap)
end InducedHomologyMaps
end Hom

namespace IsSimplicialComplex
section ComplexEqualities
variable {V : Type u} {H : FinHypergraph V}
/-- When `H` is a simplicial complex, `H.lowerComplex = hH.toPreAbstractSimplicialComplex`. -/
theorem lowerComplex_eq_toPreAbstractSimplicialComplex (hH : H.IsSimplicialComplex) :
    H.lowerComplex = hH.toPreAbstractSimplicialComplex :=
  lowerComplex_ofPreComplex hH.toPreAbstractSimplicialComplex
/-- When `H` is a simplicial complex, `H.upperComplex = hH.toPreAbstractSimplicialComplex`. -/
theorem upperComplex_eq_toPreAbstractSimplicialComplex (hH : H.IsSimplicialComplex) :
    H.upperComplex = hH.toPreAbstractSimplicialComplex :=
  upperComplex_ofPreComplex hH.toPreAbstractSimplicialComplex
/-- When `H` is a simplicial complex, `H.lowerComplex` and `H.upperComplex` coincide. -/
theorem lowerComplex_eq_upperComplex (hH : H.IsSimplicialComplex) :
    H.lowerComplex = H.upperComplex :=
  hH.lowerComplex_eq_toPreAbstractSimplicialComplex.trans
    hH.upperComplex_eq_toPreAbstractSimplicialComplex.symm
end ComplexEqualities

section SingleComplexHomology
variable {V : Type u} [LinearOrder V] {H : FinHypergraph V}
/-- When `H` is a simplicial complex, `H.infChain R n = ⊤` in every degree `n`. -/
theorem infChain_eq_top (hH : H.IsSimplicialComplex) (R : Type v) [Ring R] (n : ℕ) :
    H.infChain R n = ⊤ := by
  cases n with
  | zero => rw [infChain_zero, hH.upperChainSubmodule_eq_top]
  | succ _ =>
    rw [infChain_succ, hH.upperChainSubmodule_eq_top, hH.upperChainSubmodule_eq_top,
      Submodule.comap_top, top_inf_eq]
/-- When `H` is a simplicial complex, `H.embeddedToUpperHomology R n` is bijective. -/
theorem bijective_embeddedToUpperHomology (hH : H.IsSimplicialComplex)
    (R : Type v) [Ring R] (n : ℕ) : Function.Bijective (H.embeddedToUpperHomology R n) := by
  have hmem : ∀ (k : ℕ) (x : H.upperComplex.OrderedChain R k), x ∈ H.infChain R k := fun k _ ↦ by
    rw [hH.infChain_eq_top R k]; exact Submodule.mem_top
  let inv : H.upperComplex.SimplicialHomology R n →ₗ[R] H.EmbeddedHomology R n :=
    Submodule.mapQ _ _ ((LinearMap.ker (OrderedChain.outBoundary H.upperComplex R n)).subtype
      |>.codRestrict (H.upperComplex.SubchainCycles (H.infChain R) n) fun z ↦ ⟨hmem n z.1, z.2⟩)
      (by rintro ⟨z, hz⟩ ⟨w, rfl⟩; exact ⟨w, hmem (n + 1) w, rfl⟩)
  exact Function.bijective_iff_has_inverse.mpr
    ⟨inv, fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl, fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl⟩
/-- When `H` is a simplicial complex, `H.lowerToEmbeddedHomology R n` is bijective. -/
theorem bijective_lowerToEmbeddedHomology (hH : H.IsSimplicialComplex)
    (R : Type v) [Ring R] (n : ℕ) : Function.Bijective (H.lowerToEmbeddedHomology R n) := by
  have hcomp_bij : Function.Bijective
      ((H.embeddedToUpperHomology R n).comp (H.lowerToEmbeddedHomology R n)) := by
    rw [H.embeddedToUpperHomology_comp_lowerToEmbeddedHomology R n]
    exact (eqSimplicialHomologyEquiv hH.lowerComplex_eq_upperComplex R n).bijective
  refine ⟨fun x y hxy ↦ hcomp_bij.1 (by rw [LinearMap.comp_apply, LinearMap.comp_apply, hxy]),
    fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := hcomp_bij.2 (H.embeddedToUpperHomology R n y)
  exact ⟨x, (hH.bijective_embeddedToUpperHomology R n).1 hx⟩
/-- Canonical `R`-linear isomorphism $H_n(\delta\mathcal{H}; R) \simeq_R H_n(\mathcal{H}; R)$ when
`H` is a simplicial complex. -/
def lowerToEmbeddedEquiv (hH : H.IsSimplicialComplex) (R : Type v) [Ring R] (n : ℕ) :
    H.lowerComplex.SimplicialHomology R n ≃ₗ[R] H.EmbeddedHomology R n :=
  LinearEquiv.ofBijective (H.lowerToEmbeddedHomology R n) (hH.bijective_lowerToEmbeddedHomology R n)
@[simp] theorem lowerToEmbeddedEquiv_toLinearMap (hH : H.IsSimplicialComplex)
    (R : Type v) [Ring R] (n : ℕ) :
    (hH.lowerToEmbeddedEquiv R n).toLinearMap = H.lowerToEmbeddedHomology R n := rfl
/-- Canonical `R`-linear isomorphism $H_n(\mathcal{H}; R) \simeq_R H_n(\Delta\mathcal{H}; R)$ when
`H` is a simplicial complex. -/
def embeddedToUpperEquiv (hH : H.IsSimplicialComplex) (R : Type v) [Ring R] (n : ℕ) :
    H.EmbeddedHomology R n ≃ₗ[R] H.upperComplex.SimplicialHomology R n :=
  LinearEquiv.ofBijective (H.embeddedToUpperHomology R n)
    (hH.bijective_embeddedToUpperHomology R n)
@[simp] theorem embeddedToUpperEquiv_toLinearMap (hH : H.IsSimplicialComplex)
    (R : Type v) [Ring R] (n : ℕ) :
    (hH.embeddedToUpperEquiv R n).toLinearMap = H.embeddedToUpperHomology R n := rfl
/-- Canonical `R`-linear isomorphism identifying `H.lowerComplex.SimplicialHomology R n` with
`hH.toPreAbstractSimplicialComplex.SimplicialHomology R n`. -/
def lowerHomologyEquiv (hH : H.IsSimplicialComplex) (R : Type v) [Ring R] (n : ℕ) :
    H.lowerComplex.SimplicialHomology R n ≃ₗ[R]
      hH.toPreAbstractSimplicialComplex.SimplicialHomology R n :=
  eqSimplicialHomologyEquiv hH.lowerComplex_eq_toPreAbstractSimplicialComplex R n
/-- Canonical `R`-linear isomorphism identifying `H.upperComplex.SimplicialHomology R n` with
`hH.toPreAbstractSimplicialComplex.SimplicialHomology R n`. -/
def upperHomologyEquiv (hH : H.IsSimplicialComplex) (R : Type v) [Ring R] (n : ℕ) :
    H.upperComplex.SimplicialHomology R n ≃ₗ[R]
      hH.toPreAbstractSimplicialComplex.SimplicialHomology R n :=
  eqSimplicialHomologyEquiv hH.upperComplex_eq_toPreAbstractSimplicialComplex R n
/-- Canonical `R`-linear isomorphism identifying `H.EmbeddedHomology R n` with
`hH.toPreAbstractSimplicialComplex.SimplicialHomology R n`. -/
def embeddedHomologyEquiv (hH : H.IsSimplicialComplex) (R : Type v) [Ring R] (n : ℕ) :
    H.EmbeddedHomology R n ≃ₗ[R]
      hH.toPreAbstractSimplicialComplex.SimplicialHomology R n :=
  (hH.embeddedToUpperEquiv R n).trans (hH.upperHomologyEquiv R n)
end SingleComplexHomology
end IsSimplicialComplex

/-- Canonical `R`-linear isomorphism identifying the hypergraph embedded homology of a pre-abstract
simplicial complex `(K : FinHypergraph V)` with its simplicial homology `K.SimplicialHomology R n`.
-/
def embeddedHomologyToSimplicialEquiv {V : Type u} [LinearOrder V]
    (K : PreAbstractSimplicialComplex V) (R : Type v) [Ring R] (n : ℕ) :
    (K : FinHypergraph V).EmbeddedHomology R n ≃ₗ[R] K.SimplicialHomology R n :=
  (isSimplicialComplex_ofPreComplex K).embeddedHomologyEquiv R n
theorem embeddedHomologyToSimplicialEquiv_def {V : Type u} [LinearOrder V]
    (K : PreAbstractSimplicialComplex V) (R : Type v) [Ring R] (n : ℕ) :
    embeddedHomologyToSimplicialEquiv K R n =
      (isSimplicialComplex_ofPreComplex K).embeddedHomologyEquiv R n := rfl

section NaturalityAndSimplicialCoincidence
variable {V : Type u₁} {W : Type u₂} [LinearOrder V] [LinearOrder W]
variable {H : FinHypergraph V} {H' : FinHypergraph W}
/-- Left square of the naturality diagram: $(\iota'^\delta)_* \circ (\delta\varphi)_* =
\varphi_* \circ (\iota^\delta)_*$. -/
theorem lowerToEmbeddedHomology_naturality (R : Type v) [Ring R] (φ : H.Hom H') (n : ℕ) :
    (H'.lowerToEmbeddedHomology R n).comp (φ.lowerHomologyMap R n) =
      (φ.embeddedHomologyMap R n).comp (H.lowerToEmbeddedHomology R n) := by
  refine LinearMap.ext fun q ↦ Quotient.inductionOn' q fun z ↦ ?_
  have hcomm :
      (SimplicialMap.inclusion H'.lowerComplex_le_upperComplex).comp φ.lowerSimplicialMap =
        φ.upperSimplicialMap.comp (SimplicialMap.inclusion H.lowerComplex_le_upperComplex) :=
    DFunLike.ext _ _ fun _ ↦ by simp
  have hmap : OrderedChain.map R (SimplicialMap.inclusion H'.lowerComplex_le_upperComplex) n
        (OrderedChain.map R φ.lowerSimplicialMap n z.1) =
      OrderedChain.map R φ.upperSimplicialMap n
        (OrderedChain.map R (SimplicialMap.inclusion H.lowerComplex_le_upperComplex) n z.1) := by
    rw [← OrderedChain.map_comp_apply, hcomm, OrderedChain.map_comp_apply]
  exact congrArg Submodule.Quotient.mk (Subtype.ext hmap)
/-- Right square of the naturality diagram: $(\iota'^\Delta)_* \circ \varphi_* =
(\Delta\varphi)_* \circ (\iota^\Delta)_*$. -/
theorem embeddedToUpperHomology_naturality (R : Type v) [Ring R] (φ : H.Hom H') (n : ℕ) :
    (H'.embeddedToUpperHomology R n).comp (φ.embeddedHomologyMap R n) =
      (φ.upperHomologyMap R n).comp (H.embeddedToUpperHomology R n) :=
  LinearMap.ext fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl
/-- When both `H` and `H'` are simplicial complexes, all three induced homology homomorphisms
`φ.lowerHomologyMap R n`, `φ.upperHomologyMap R n`, and `φ.embeddedHomologyMap R n` coincide with
`simplicialHomologyMap R (φ.toSimplicialMapOfIsSimplicialComplex hH hH') n` under the canonical
identifications. -/
theorem IsSimplicialComplex.homologyMaps_eq_simplicialHomologyMap (hH : H.IsSimplicialComplex)
    (hH' : H'.IsSimplicialComplex) (R : Type v) [Ring R] (φ : H.Hom H') (n : ℕ) :
    (hH'.lowerHomologyEquiv R n).toLinearMap.comp
      ((φ.lowerHomologyMap R n).comp (hH.lowerHomologyEquiv R n).symm.toLinearMap) =
        simplicialHomologyMap R (φ.toSimplicialMapOfIsSimplicialComplex hH hH') n ∧
    (hH'.upperHomologyEquiv R n).toLinearMap.comp
      ((φ.upperHomologyMap R n).comp (hH.upperHomologyEquiv R n).symm.toLinearMap) =
        simplicialHomologyMap R (φ.toSimplicialMapOfIsSimplicialComplex hH hH') n ∧
    (hH'.embeddedHomologyEquiv R n).toLinearMap.comp
      ((φ.embeddedHomologyMap R n).comp (hH.embeddedHomologyEquiv R n).symm.toLinearMap) =
        simplicialHomologyMap R (φ.toSimplicialMapOfIsSimplicialComplex hH hH') n := by
  have hLow : (hH'.lowerHomologyEquiv R n).toLinearMap.comp
      ((φ.lowerHomologyMap R n).comp (hH.lowerHomologyEquiv R n).symm.toLinearMap) =
        simplicialHomologyMap R (φ.toSimplicialMapOfIsSimplicialComplex hH hH') n := by
    rw [IsSimplicialComplex.lowerHomologyEquiv, IsSimplicialComplex.lowerHomologyEquiv,
      eqSimplicialHomologyEquiv_toLinearMap, eqSimplicialHomologyEquiv_symm_toLinearMap,
      Hom.lowerHomologyMap_def, ← simplicialHomologyMap_comp, ← simplicialHomologyMap_comp]
    congr 1; exact DFunLike.ext _ _ fun _ ↦ by simp
  have hUp : (hH'.upperHomologyEquiv R n).toLinearMap.comp
      ((φ.upperHomologyMap R n).comp (hH.upperHomologyEquiv R n).symm.toLinearMap) =
        simplicialHomologyMap R (φ.toSimplicialMapOfIsSimplicialComplex hH hH') n := by
    rw [IsSimplicialComplex.upperHomologyEquiv, IsSimplicialComplex.upperHomologyEquiv,
      eqSimplicialHomologyEquiv_toLinearMap, eqSimplicialHomologyEquiv_symm_toLinearMap,
      Hom.upperHomologyMap_def, ← simplicialHomologyMap_comp, ← simplicialHomologyMap_comp]
    congr 1; exact DFunLike.ext _ _ fun _ ↦ by simp
  refine ⟨hLow, hUp, LinearMap.ext fun x ↦ ?_⟩
  have hnat := DFunLike.congr_fun (embeddedToUpperHomology_naturality R φ n)
    ((hH.embeddedHomologyEquiv R n).symm x)
  change (hH'.upperHomologyEquiv R n)
      (H'.embeddedToUpperHomology R n
        (φ.embeddedHomologyMap R n ((hH.embeddedHomologyEquiv R n).symm x))) =
    simplicialHomologyMap R (φ.toSimplicialMapOfIsSimplicialComplex hH hH') n x
  rw [show H'.embeddedToUpperHomology R n
        (φ.embeddedHomologyMap R n ((hH.embeddedHomologyEquiv R n).symm x)) =
      φ.upperHomologyMap R n
        (H.embeddedToUpperHomology R n ((hH.embeddedHomologyEquiv R n).symm x)) from hnat,
    show H.embeddedToUpperHomology R n ((hH.embeddedHomologyEquiv R n).symm x) =
      (hH.upperHomologyEquiv R n).symm x from (hH.embeddedToUpperEquiv R n).apply_symm_apply _,
    ← hUp]
  rfl
/-- Direct simplicial-precomplex specialization: for `K : PreAbstractSimplicialComplex V`,
`L : PreAbstractSimplicialComplex W`, and `φ : (K : FinHypergraph V).Hom (L : FinHypergraph W)`,
all three hypergraph homology maps induced by `φ` coincide with
`simplicialHomologyMap R φ.toSimplicialMap n` under the canonical isomorphisms. -/
theorem Hom.ofPreComplex_homologyMaps_eq_simplicialHomologyMap
    {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
    (R : Type v) [Ring R] (φ : (K : FinHypergraph V).Hom (L : FinHypergraph W)) (n : ℕ) :
    ((isSimplicialComplex_ofPreComplex L).lowerHomologyEquiv R n).toLinearMap.comp
      ((φ.lowerHomologyMap R n).comp
        ((isSimplicialComplex_ofPreComplex K).lowerHomologyEquiv R n).symm.toLinearMap) =
        simplicialHomologyMap R φ.toSimplicialMap n ∧
    ((isSimplicialComplex_ofPreComplex L).upperHomologyEquiv R n).toLinearMap.comp
      ((φ.upperHomologyMap R n).comp
        ((isSimplicialComplex_ofPreComplex K).upperHomologyEquiv R n).symm.toLinearMap) =
        simplicialHomologyMap R φ.toSimplicialMap n ∧
    (embeddedHomologyToSimplicialEquiv L R n).toLinearMap.comp
      ((φ.embeddedHomologyMap R n).comp
        (embeddedHomologyToSimplicialEquiv K R n).symm.toLinearMap) =
        simplicialHomologyMap R φ.toSimplicialMap n :=
  (isSimplicialComplex_ofPreComplex K).homologyMaps_eq_simplicialHomologyMap
    (isSimplicialComplex_ofPreComplex L) R φ n
end NaturalityAndSimplicialCoincidence

end FinHypergraph

end Papers.arxiv_2108_02384
