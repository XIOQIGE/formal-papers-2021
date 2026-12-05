module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan North, Semyon Tsynkov, Eli Turkel,
   "Non-iterative domain decomposition for the Helmholtz equation using the method of difference
   potentials", arXiv:2103.12172 (v1), https://arxiv.org/abs/2103.12172. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2103_12172.GridPotentialDefs

/-!
# Multi-Domain Method of Difference Potentials: Assembly, Elimination, and Reuse

This module formalizes the multi-subdomain linear algebra, elimination, reconstruction, and
factorization/RHS reuse theory of North, Tsynkov, and Turkel (`arXiv:2103.12172v1`) under standard
Lean axioms:

1. **Tile Base Operators and Wavenumber-Sharing Matrix Reuse (``)**:
   `tileSubdomainBaseMatrix` ($Q^{(i,*,*)}$) and `tileSubdomainBaseRHS` ($F^{(i)}$), translation
   invariance `tileSubdomainBaseMatrix_eq_origin`, wavenumber-sharing reuse
   `tileSubdomainBaseMatrix_eq_of_wavenumber_eq`, and cardinality bounds on
   `distinctTileBaseMatrices`.
2. **General $N$-Subdomain Block-Diagonal, Augmented, and Eliminated Systems
   (``)**:
   block-diagonal assembly (`multiDomainBlockMatrix`, `multiDomainBlockRHS`), edgewise Robin
   boundary and interface continuity equations (`supplementalMultiDomainMatrix`,
   `supplementalMultiDomainRHS`), the augmented system (`augmentedMultiDomainMatrix`,
   `augmentedMultiDomainRHS`), and exact affine elimination (`ReducedColIdx`,
   `liftMultiDomainCoeffs`, `reducedMultiDomainMatrix`, `reducedMultiDomainRHS`).
3. **Complete Non-Iterative MDP Reconstruction, QR/RHS Reuse, and Least-Squares Residual Bound
   (``, ``)**:
   subdomain reconstruction `mdpSubdomainGridSol`, interior discrete Helmholtz satisfaction,
   exact boundary trace recovery on $\gamma$, QR/RHS reuse, and $\mathcal{O}(h^4)$ QR residual
   bounds.

## Main declarations

* `Papers.arxiv_2103_12172.tileSubdomainBaseMatrix`, `tileSubdomainBaseRHS`,
  `tileSubdomainBaseMatrix_eq_origin`, `tileSubdomainBaseMatrix_eq_of_wavenumber_eq`,
  `distinctWavenumbers`, `distinctTileBaseMatrices`,
  `card_distinctTileBaseMatrices_le_wavenumbers`,
  `card_distinctTileBaseMatrices_eq_one_of_uniform`.
* `Papers.arxiv_2103_12172.AugmentedColIdx`, `card_augmentedColIdx`, `multiDomainBlockMatrix`,
  `multiDomainBlockRHS`, `supplementalMultiDomainMatrix`, `supplementalMultiDomainRHS`,
  `augmentedMultiDomainMatrix`, `augmentedMultiDomainRHS`, `augmentedMultiDomain_dims`,
  `augmentedMultiDomainMatrix_mulVec_eq_iff`, `ReducedColIdx`, `card_reducedColIdx`,
  `liftMultiDomainCoeffs`, `reducedMultiDomainMatrix`, `reducedMultiDomainRHS`,
  `augmentedMultiDomain_iff_reducedMultiDomain`.
* `Papers.arxiv_2103_12172.mdpSubdomainGridSol`, `compactHelmholtzLHS_mdpSubdomainGridSol`,
  `traceGamma_mdpSubdomainGridSol_of_block_eq`, `augmentedMultiDomain_qr_reuse_across_rhs`,
  `reducedMultiDomain_qr_reuse_across_rhs`, `multiDomainBlockRHS_invariant_of_boundary_change`,
  `reducedMultiDomain_qr_residual_le`, `augmentedMultiDomain_qr_residual_le`.

## Source correspondence

* `EvanNorth-elsevier.tex` (`arXiv:2103.12172v1`):
  `` (lines 807--826), ``
  (lines 834--858), `` (lines 866--895), and ``
  (lines 903--911).

## Formalization Notes

None.
-/

@[expose] public section

open Set
open scoped ContDiff Matrix

namespace Papers.arxiv_2103_12172

open SquareSide

/-! ### 1. Tile Base Operators and Wavenumber-Sharing Reuse -/
/-- Base linear system matrix $Q^{(i,*,*)}$ on tile `i` of `T : SquareTiling numTiles` with
auxiliary half-width `L`, step `h`, grid sets `G`, and wavenumber `ki ≠ 0`. -/
noncomputable def tileSubdomainBaseMatrix {numTiles M N : ℕ} (T : SquareTiling numTiles)
    (i : Fin numTiles) (G : SubdomainGridSets M N) (L h ki : ℝ) (hh : 0 < h) (hki : ki ≠ 0)
    (ψ : ℕ → ℝ → ℂ) (Mstar : ℕ) : Matrix ↥G.gamma (SquareSide × Fin 2 × Fin Mstar) ℂ :=
  subdomainBaseMatrix G h ki hh hki (tileCenter T i) 1 (tileAuxNodeCoord T i L h)
    (fun q ↦ closestSquareSide (baseAuxNodeCoord L h q)) ψ Mstar
/-- Definitional unfolding of `tileSubdomainBaseMatrix`. -/
theorem tileSubdomainBaseMatrix_def {numTiles M N : ℕ} (T : SquareTiling numTiles)
    (i : Fin numTiles) (G : SubdomainGridSets M N) (L h ki : ℝ) (hh : 0 < h) (hki : ki ≠ 0)
    (ψ : ℕ → ℝ → ℂ) (Mstar : ℕ) :
    tileSubdomainBaseMatrix T i G L h ki hh hki ψ Mstar =
      subdomainBaseMatrix G h ki hh hki (tileCenter T i) 1 (tileAuxNodeCoord T i L h)
        (fun q ↦ closestSquareSide (baseAuxNodeCoord L h q)) ψ Mstar := rfl

/-- Base right-hand side vector $F^{(i)}$ on tile `i` of `T : SquareTiling numTiles` for Helmholtz
source `f : EuclideanSpace ℝ (Fin 2) → ℂ`. -/
noncomputable def tileSubdomainBaseRHS {numTiles M N : ℕ} (T : SquareTiling numTiles)
    (i : Fin numTiles) (G : SubdomainGridSets M N) (L h ki : ℝ) (hh : 0 < h) (hki : ki ≠ 0)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) : ↥G.gamma → ℂ :=
  subdomainBaseRHS G h ki hh hki (tileCenter T i) 1
    (2 * ((T.centerGrid i).1 : ℝ) - L) (2 * ((T.centerGrid i).2 : ℝ) - L)
    (tileAuxNodeCoord T i L h) (fun q ↦ closestSquareSide (baseAuxNodeCoord L h q)) f
/-- Definitional unfolding of `tileSubdomainBaseRHS`. -/
theorem tileSubdomainBaseRHS_def {numTiles M N : ℕ} (T : SquareTiling numTiles)
    (i : Fin numTiles) (G : SubdomainGridSets M N) (L h ki : ℝ) (hh : 0 < h) (hki : ki ≠ 0)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) :
    tileSubdomainBaseRHS T i G L h ki hh hki f =
      subdomainBaseRHS G h ki hh hki (tileCenter T i) 1
        (2 * ((T.centerGrid i).1 : ℝ) - L) (2 * ((T.centerGrid i).2 : ℝ) - L)
        (tileAuxNodeCoord T i L h) (fun q ↦ closestSquareSide (baseAuxNodeCoord L h q)) f := rfl

/-- **Translation Reduction to Origin**: for every tile `i`, `tileSubdomainBaseMatrix` equals the
origin-centered `subdomainBaseMatrix` at the same wavenumber `ki`. -/
theorem tileSubdomainBaseMatrix_eq_origin {numTiles M N : ℕ} (T : SquareTiling numTiles)
    (i : Fin numTiles) (G : SubdomainGridSets M N) (L h ki : ℝ) (hh : 0 < h) (hki : ki ≠ 0)
    (ψ : ℕ → ℝ → ℂ) (Mstar : ℕ) :
    tileSubdomainBaseMatrix T i G L h ki hh hki ψ Mstar =
      subdomainBaseMatrix G h ki hh hki 0 1 (baseAuxNodeCoord L h)
        (fun q ↦ closestSquareSide (baseAuxNodeCoord L h q)) ψ Mstar := by
  ext q idx; rw [tileSubdomainBaseMatrix_def, subdomainBaseMatrix_apply, subdomainBaseMatrix_apply]
  have hcoord : tileAuxNodeCoord (M := M) (N := N) T i L h =
      fun p ↦ baseAuxNodeCoord L h p + tileCenter T i := funext (tileAuxNodeCoord_def T i L h)
  have htr := extOpHom_translate (ki : ℂ) 0 (tileCenter T i) 1
    (baseAuxNodeCoord (M := M) (N := N) L h) (fun q ↦ closestSquareSide (baseAuxNodeCoord L h q))
    G.gamma (fourSideCauchyBasis ψ idx.1 idx.2.1 idx.2.2.1)
  rw [zero_add, ← hcoord] at htr; rw [htr]

/-- **Wavenumber-Sharing Matrix Reuse**: any two congruent square tiles `i` and `j` (even across
different tilings `T₁` and `T₂`) with `k₁ i = k₂ j` have identical base matrices $Q^{(i,*,*)}$. -/
theorem tileSubdomainBaseMatrix_eq_of_wavenumber_eq {numTiles₁ numTiles₂ M N : ℕ}
    (T₁ : SquareTiling numTiles₁) (i : Fin numTiles₁) (T₂ : SquareTiling numTiles₂)
    (j : Fin numTiles₂) (G : SubdomainGridSets M N) (L h ki kj : ℝ) (hh : 0 < h)
    (hki : ki ≠ 0) (hkj : kj ≠ 0) (ψ : ℕ → ℝ → ℂ) (Mstar : ℕ) (hk : ki = kj) :
    tileSubdomainBaseMatrix T₁ i G L h ki hh hki ψ Mstar =
      tileSubdomainBaseMatrix T₂ j G L h kj hh hkj ψ Mstar := by
  rw [tileSubdomainBaseMatrix_eq_origin, tileSubdomainBaseMatrix_eq_origin]; subst hk; rfl

/-- Set of distinct wavenumbers `{k i | i : Fin numTiles}` across a tiling. -/
noncomputable def distinctWavenumbers {numTiles : ℕ} (k : Fin numTiles → ℝ) : Finset ℝ := by
  classical exact Finset.univ.image k
/-- Membership in `distinctWavenumbers k`. -/
@[simp, grind =]
theorem mem_distinctWavenumbers {numTiles : ℕ} (k : Fin numTiles → ℝ) {x : ℝ} :
    x ∈ distinctWavenumbers k ↔ ∃ i : Fin numTiles, k i = x := by
  classical simp [distinctWavenumbers]
/-- When `k` is injective, all `numTiles` tile wavenumbers are distinct. -/
theorem card_distinctWavenumbers_of_injective {numTiles : ℕ} {k : Fin numTiles → ℝ}
    (hk : Function.Injective k) : (distinctWavenumbers k).card = numTiles := by
  classical simpa [distinctWavenumbers] using Finset.card_image_of_injective Finset.univ hk
/-- Set of distinct base matrices `{Q^{(i,*,*)} | i : Fin numTiles}` across a tiling. -/
noncomputable def distinctTileBaseMatrices {numTiles M N : ℕ} (T : SquareTiling numTiles)
    (G : SubdomainGridSets M N) (L h : ℝ) (k : Fin numTiles → ℝ) (hh : 0 < h)
    (hk : ∀ i, k i ≠ 0) (ψ : ℕ → ℝ → ℂ) (Mstar : ℕ) :
    Finset (Matrix ↥G.gamma (SquareSide × Fin 2 × Fin Mstar) ℂ) := by
  classical
  exact Finset.univ.image fun i ↦ tileSubdomainBaseMatrix T i G L h (k i) hh (hk i) ψ Mstar
/-- Cardinality of `distinctWavenumbers k` agrees with `Finset.univ.image k` for any
`DecidableEq ℝ` instance. -/
theorem card_distinctWavenumbers_eq_image {numTiles : ℕ} [DecidableEq ℝ]
    (k : Fin numTiles → ℝ) : (distinctWavenumbers k).card = (Finset.univ.image k).card := by
  congr 1; ext x; simp

/-- **Upper Bound by Unique Wavenumber Count**: the number of distinct subdomain matrices
$Q^{(i,*,*)}$ across `numTiles` tiles is at most the number of unique wavenumbers, and hence at
most `numTiles`. -/
theorem card_distinctTileBaseMatrices_le_wavenumbers {numTiles M N : ℕ} (T : SquareTiling numTiles)
    (G : SubdomainGridSets M N) (L h : ℝ) (k : Fin numTiles → ℝ) (hh : 0 < h)
    (hk : ∀ i, k i ≠ 0) (ψ : ℕ → ℝ → ℂ) (Mstar : ℕ) :
    (distinctTileBaseMatrices T G L h k hh hk ψ Mstar).card ≤ (distinctWavenumbers k).card ∧
      (distinctWavenumbers k).card ≤ numTiles := by
  classical
  let build : ℝ → Matrix ↥G.gamma (SquareSide × Fin 2 × Fin Mstar) ℂ := fun κ ↦
    if hκ : κ ≠ 0 then
      subdomainBaseMatrix G h κ hh hκ 0 1 (baseAuxNodeCoord L h)
        (fun q ↦ closestSquareSide (baseAuxNodeCoord L h q)) ψ Mstar
    else 0
  have hsub : distinctTileBaseMatrices T G L h k hh hk ψ Mstar ⊆
      (distinctWavenumbers k).image build := by
    intro Q hQ; simp only [distinctTileBaseMatrices, distinctWavenumbers, Finset.mem_image,
      Finset.mem_univ, true_and] at hQ ⊢; obtain ⟨i, rfl⟩ := hQ; refine ⟨k i, ⟨i, rfl⟩, ?_⟩
    dsimp only [build]; split_ifs with hκ
    · exact (tileSubdomainBaseMatrix_eq_origin T i G L h (k i) hh (hk i) ψ Mstar).symm
    · exact absurd (hk i) hκ
  refine ⟨(Finset.card_le_card hsub).trans Finset.card_image_le, ?_⟩
  simpa [distinctWavenumbers] using Finset.card_image_le (f := k) (s := Finset.univ)

/-- **Uniform-Wavenumber Single-Matrix Reuse**: when `1 ≤ numTiles` and `k` is uniform across all
subdomains (`∀ i j, k i = k j`), only a single base matrix $Q^{(1,*,*)}$ needs to be built. -/
theorem card_distinctTileBaseMatrices_eq_one_of_uniform {numTiles M N : ℕ}
    (hN : 1 ≤ numTiles) (T : SquareTiling numTiles) (G : SubdomainGridSets M N)
    (L h : ℝ) (k : Fin numTiles → ℝ) (hh : 0 < h) (hk : ∀ i, k i ≠ 0)
    (ψ : ℕ → ℝ → ℂ) (Mstar : ℕ) (hunif : ∀ i j, k i = k j) :
    (distinctTileBaseMatrices T G L h k hh hk ψ Mstar).card = 1 := by
  classical
  let i₀ : Fin numTiles := ⟨0, hN⟩
  have heq : distinctTileBaseMatrices T G L h k hh hk ψ Mstar =
      {tileSubdomainBaseMatrix T i₀ G L h (k i₀) hh (hk i₀) ψ Mstar} := by
    ext Q; simp only [distinctTileBaseMatrices, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    exact ⟨fun ⟨i, hQ⟩ ↦ hQ ▸ tileSubdomainBaseMatrix_eq_of_wavenumber_eq T i T i₀ G L h
      (k i) (k i₀) hh (hk i) (hk i₀) ψ Mstar (hunif i i₀), fun hQ ↦ ⟨i₀, hQ.symm⟩⟩
  rw [heq, Finset.card_singleton]

/-! ### 2. General $N$-Subdomain Block-Diagonal, Augmented, and Eliminated Systems -/

/-- Canonical uneliminated column index `(tile, side, kind, mode)` of cardinality
`8 * numTiles * Mstar` for the $N$-subdomain MDP system (``), equipped
with canonical `Fintype`, `DecidableEq`, and `LinearOrder` instances. -/
@[ext]
structure AugmentedColIdx (numTiles Mstar : ℕ) : Type where
  /-- Subdomain tile index `0 ≤ tile < numTiles`. -/
  tile : Fin numTiles
  /-- Boundary side of tile (`bottom`, `right`, `top`, `left`). -/
  side : SquareSide
  /-- Cauchy trace component (`0` for Dirichlet `ξ₀`, `1` for Neumann `ξ₁`). -/
  kind : Fin 2
  /-- Boundary basis mode index `0 ≤ mode < Mstar`. -/
  mode : Fin Mstar
  deriving DecidableEq

/-- Product decomposition equivalence for `AugmentedColIdx numTiles Mstar`. -/
def AugmentedColIdx.toProdEquiv (numTiles Mstar : ℕ) :
    AugmentedColIdx numTiles Mstar ≃ Fin numTiles × SquareSide × Fin 2 × Fin Mstar where
  toFun c := (c.tile, c.side, c.kind, c.mode)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv c := by cases c; rfl
  right_inv p := by rcases p with ⟨_, _, _, _⟩; rfl

/-- Canonical flattened equivalence between `AugmentedColIdx numTiles Mstar` and
`Fin (numTiles * (4 * (2 * Mstar)))`. -/
def AugmentedColIdx.toFinEquiv (numTiles Mstar : ℕ) :
    AugmentedColIdx numTiles Mstar ≃ Fin (numTiles * (4 * (2 * Mstar))) :=
  (AugmentedColIdx.toProdEquiv numTiles Mstar).trans
    ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr SquareSide.toFin4Equiv (Equiv.refl _))).trans
      ((Equiv.prodCongr (Equiv.refl _)
        ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)).trans
        finProdFinEquiv))

/-- Finite type instance for `AugmentedColIdx`. -/
scoped instance instFintypeAugmentedColIdx (numTiles Mstar : ℕ) :
    Fintype (AugmentedColIdx numTiles Mstar) :=
  Fintype.ofEquiv _ (AugmentedColIdx.toFinEquiv numTiles Mstar).symm

/-- Linear order instance for `AugmentedColIdx`. -/
noncomputable scoped instance instLinearOrderAugmentedColIdx (numTiles Mstar : ℕ) :
    LinearOrder (AugmentedColIdx numTiles Mstar) :=
  LinearOrder.lift' (fun x ↦ (AugmentedColIdx.toFinEquiv numTiles Mstar x).1)
    (fun _ _ h ↦ (AugmentedColIdx.toFinEquiv numTiles Mstar).injective (Fin.ext h))

/-- Total uneliminated column count `8 * numTiles * Mstar`. -/
@[simp, grind =]
theorem card_augmentedColIdx (numTiles Mstar : ℕ) :
    Fintype.card (AugmentedColIdx numTiles Mstar) = 8 * numTiles * Mstar := by
  rw [Fintype.card_congr (AugmentedColIdx.toFinEquiv numTiles Mstar), Fintype.card_fin]; ring

/-- Block-diagonal matrix $\mathrm{diag}(Q^{(1,*,*)}, \dots, Q^{(N,*,*)})$ of the uncoupled
$N$-subdomain BEP system. -/
noncomputable def multiDomainBlockMatrix {numTiles M N : ℕ} (T : SquareTiling numTiles)
    (G : SubdomainGridSets M N) (L h : ℝ) (k : Fin numTiles → ℝ) (hh : 0 < h)
    (hk : ∀ i, k i ≠ 0) (ψ : ℕ → ℝ → ℂ) (Mstar : ℕ) :
    Matrix (Fin numTiles × ↥G.gamma) (AugmentedColIdx numTiles Mstar) ℂ :=
  Matrix.of fun row col ↦ if row.1 = col.tile then
    tileSubdomainBaseMatrix T row.1 G L h (k row.1) hh (hk row.1) ψ Mstar
      row.2 (col.side, col.kind, col.mode) else 0
/-- Concatenated right-hand side vector $[F^{(1)}; \dots; F^{(N)}]$ of the $N$-subdomain BEP. -/
noncomputable def multiDomainBlockRHS {numTiles M N : ℕ} (T : SquareTiling numTiles)
    (G : SubdomainGridSets M N) (L h : ℝ) (k : Fin numTiles → ℝ) (hh : 0 < h)
    (hk : ∀ i, k i ≠ 0) (f : EuclideanSpace ℝ (Fin 2) → ℂ) : Fin numTiles × ↥G.gamma → ℂ :=
  fun row ↦ tileSubdomainBaseRHS T row.1 G L h (k row.1) hh (hk row.1) f row.2
/-- Block-diagonal action of `multiDomainBlockMatrix` on each subdomain's slice of `c`. -/
theorem multiDomainBlockMatrix_mulVec_apply {numTiles M N : ℕ} (T : SquareTiling numTiles)
    (G : SubdomainGridSets M N) (L h : ℝ) (k : Fin numTiles → ℝ) (hh : 0 < h)
    (hk : ∀ i, k i ≠ 0) (ψ : ℕ → ℝ → ℂ) (Mstar : ℕ)
    (c : AugmentedColIdx numTiles Mstar → ℂ) (i : Fin numTiles) (q : ↥G.gamma) :
    (multiDomainBlockMatrix T G L h k hh hk ψ Mstar *ᵥ c) (i, q) =
      (tileSubdomainBaseMatrix T i G L h (k i) hh (hk i) ψ Mstar *ᵥ
        fun idx ↦ c ⟨i, idx.1, idx.2.1, idx.2.2⟩) q := by
  simp only [Matrix.mulVec, dotProduct, multiDomainBlockMatrix, Matrix.of_apply]
  rw [← (AugmentedColIdx.toProdEquiv numTiles Mstar).symm.sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · simp [AugmentedColIdx.toProdEquiv]
  · intro j _ hji; simp [AugmentedColIdx.toProdEquiv, Ne.symm hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi
/-- Equivalence between the block-diagonal matrix-vector equation and the `numTiles`
subdomain base equations $Q^{(i,*,*)} c^{(i,*,*)} = F^{(i)}$. -/
theorem multiDomainBlockMatrix_mulVec_eq_iff {numTiles M N : ℕ} (T : SquareTiling numTiles)
    (G : SubdomainGridSets M N) (L h : ℝ) (k : Fin numTiles → ℝ) (hh : 0 < h)
    (hk : ∀ i, k i ≠ 0) (ψ : ℕ → ℝ → ℂ) (Mstar : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (c : AugmentedColIdx numTiles Mstar → ℂ) :
    multiDomainBlockMatrix T G L h k hh hk ψ Mstar *ᵥ c = multiDomainBlockRHS T G L h k hh hk f ↔
      ∀ i : Fin numTiles,
        tileSubdomainBaseMatrix T i G L h (k i) hh (hk i) ψ Mstar *ᵥ
          (fun idx ↦ c ⟨i, idx.1, idx.2.1, idx.2.2⟩) =
          tileSubdomainBaseRHS T i G L h (k i) hh (hk i) f := by
  rw [funext_iff, Prod.forall]
  refine ⟨fun h i ↦ funext fun q ↦ ?_, fun h i q ↦ ?_⟩
  · simpa only [multiDomainBlockMatrix_mulVec_apply, multiDomainBlockRHS] using h i q
  · rw [multiDomainBlockMatrix_mulVec_apply, multiDomainBlockRHS]; exact congr_fun (h i) q

private lemma interfacePartnerEquiv_fst_ne {numTiles : ℕ} (T : SquareTiling numTiles)
    (e : ↥(interfaceEdges T)) : (interfacePartnerEquiv T e).1.1 ≠ e.1.1 := by
  intro heq
  have hs_ne : (interfacePartnerEquiv T e).1.2 ≠ e.1.2 := fun hs ↦
    interfacePartnerEquiv_ne T e (Subtype.ext (Prod.ext heq hs))
  have hseg := tileEdgeSeg_interfacePartnerEquiv T e; rw [heq] at hseg
  generalize e.1.1 = i at hseg
  generalize e.1.2 = s₁ at hs_ne hseg
  generalize (interfacePartnerEquiv T e).1.2 = s₂ at hs_ne hseg
  have hmem : ∀ s : SquareSide,
      point2D (2 * ((T.centerGrid i).1 : ℝ) + (sideStep s).1)
        (2 * ((T.centerGrid i).2 : ℝ) + (sideStep s).2) ∈ tileEdgeSeg T i s := by
    intro s; cases s <;> simp [tileEdgeSeg_def, sideStep_def] <;> linarith
  have hp := hseg ▸ hmem s₁
  cases s₁ <;> cases s₂
  all_goals first
    | exact hs_ne rfl
    | (simp [tileEdgeSeg_def, sideStep_def] at hp; done)
    | (simp [tileEdgeSeg_def, sideStep_def] at hp; linarith)

/-- Supplemental `4 * numTiles * Mstar` boundary and interface constraint matrix enforcing Robin
boundary conditions on `exteriorEdges T` and Dirichlet / outward normal flux continuity across
`interfaceEdges T`. -/
noncomputable def supplementalMultiDomainMatrix {numTiles : ℕ} (T : SquareTiling numTiles)
    (α β : Fin numTiles × SquareSide → ℂ) (Mstar : ℕ) :
    Matrix ((Fin numTiles × SquareSide) × Fin Mstar) (AugmentedColIdx numTiles Mstar) ℂ := by
  classical
  exact Matrix.of fun row col ↦
    let e := row.1; let m := row.2
    if hext : e ∈ exteriorEdges T then
      if col = ⟨e.1, e.2, 0, m⟩ then α e else if col = ⟨e.1, e.2, 1, m⟩ then β e else 0
    else
      have hint : e ∈ interfaceEdges T :=
        (mem_interfaceEdges_iff_notMem_exteriorEdges T e).mpr hext
      let partner := (interfacePartnerEquiv T ⟨e, hint⟩).1
      if e.1 < partner.1 then
        if col = ⟨e.1, e.2, 0, m⟩ then 1 else if col = ⟨partner.1, partner.2, 0, m⟩ then -1 else 0
      else
        if col = ⟨partner.1, partner.2, 1, m⟩ then 1 else if col = ⟨e.1, e.2, 1, m⟩ then 1 else 0

/-- Right-hand side vector of the `4 * numTiles * Mstar` supplemental equations (`d e m` on
exterior Robin edges and `0` on interface continuity equations). -/
noncomputable def supplementalMultiDomainRHS {numTiles Mstar : ℕ} (T : SquareTiling numTiles)
    (d : Fin numTiles × SquareSide → Fin Mstar → ℂ) :
    (Fin numTiles × SquareSide) × Fin Mstar → ℂ := by
  classical exact fun row ↦ if row.1 ∈ exteriorEdges T then d row.1 row.2 else 0

private lemma two_term_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {idx0 idx1 : ι}
    (hne : idx0 ≠ idx1) (a b : ℂ) (c : ι → ℂ) :
    (∑ col : ι, (if col = idx0 then a else if col = idx1 then b else 0) * c col) =
      a * c idx0 + b * c idx1 := by
  have hrew : ∀ col : ι, (if col = idx0 then a else if col = idx1 then b else 0) * c col =
      (if col = idx0 then a * c idx0 else 0) + (if col = idx1 then b * c idx1 else 0) :=
    fun col ↦ by
      by_cases h0 : col = idx0
      · subst h0; simp [hne]
      · by_cases h1 : col = idx1 <;> simp_all
  rw [Finset.sum_congr rfl fun col _ ↦ hrew col]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
private lemma supplementalMultiDomainMatrix_mulVec_of_mem_exterior {numTiles : ℕ}
    (T : SquareTiling numTiles) (α β : Fin numTiles × SquareSide → ℂ) (Mstar : ℕ)
    (c : AugmentedColIdx numTiles Mstar → ℂ)
    {e : Fin numTiles × SquareSide} (he : e ∈ exteriorEdges T) (m : Fin Mstar) :
    (supplementalMultiDomainMatrix T α β Mstar *ᵥ c) (e, m) =
      α e * c ⟨e.1, e.2, 0, m⟩ + β e * c ⟨e.1, e.2, 1, m⟩ := by
  classical
  simp only [Matrix.mulVec, dotProduct, supplementalMultiDomainMatrix, Matrix.of_apply, he,
    ↓reduceDIte]
  exact two_term_sum (fun h ↦ by have := congrArg AugmentedColIdx.kind h; simp at this)
    (α e) (β e) c
private lemma supplementalMultiDomainMatrix_mulVec_of_mem_interface {numTiles : ℕ}
    (T : SquareTiling numTiles) (α β : Fin numTiles × SquareSide → ℂ) (Mstar : ℕ)
    (c : AugmentedColIdx numTiles Mstar → ℂ)
    {e : Fin numTiles × SquareSide} (he : e ∈ interfaceEdges T) (m : Fin Mstar) :
    let partner := (interfacePartnerEquiv T ⟨e, he⟩).1
    (supplementalMultiDomainMatrix T α β Mstar *ᵥ c) (e, m) =
      if e.1 < partner.1 then c ⟨e.1, e.2, 0, m⟩ - c ⟨partner.1, partner.2, 0, m⟩
      else c ⟨partner.1, partner.2, 1, m⟩ + c ⟨e.1, e.2, 1, m⟩ := by
  classical
  have hnot_ext : e ∉ exteriorEdges T := (mem_interfaceEdges_iff_notMem_exteriorEdges T e).mp he
  simp only [Matrix.mulVec, dotProduct, supplementalMultiDomainMatrix, Matrix.of_apply, hnot_ext,
    ↓reduceDIte]
  have hne_tile := interfacePartnerEquiv_fst_ne T ⟨e, he⟩
  by_cases hlt : e.1 < (interfacePartnerEquiv T ⟨e, he⟩).1.1
  · simp only [hlt, ↓reduceIte]
    rw [two_term_sum (ι := AugmentedColIdx numTiles Mstar)
      (fun h ↦ hne_tile (congrArg AugmentedColIdx.tile h).symm) 1 (-1) c]; ring
  · simp only [hlt, ↓reduceIte]
    rw [two_term_sum (ι := AugmentedColIdx numTiles Mstar)
      (fun h ↦ hne_tile (congrArg AugmentedColIdx.tile h)) 1 1 c]; ring

/-- Equivalence between the supplemental matrix equation and the edgewise Robin boundary
equations together with paired interface Dirichlet and Neumann continuity equations. -/
theorem supplementalMultiDomainMatrix_mulVec_eq_iff {numTiles Mstar : ℕ}
    (T : SquareTiling numTiles) (α β : Fin numTiles × SquareSide → ℂ)
    (d : Fin numTiles × SquareSide → Fin Mstar → ℂ)
    (c : AugmentedColIdx numTiles Mstar → ℂ) :
    supplementalMultiDomainMatrix T α β Mstar *ᵥ c = supplementalMultiDomainRHS T d ↔
      (∀ e ∈ exteriorEdges T, ∀ m : Fin Mstar,
        α e * c ⟨e.1, e.2, 0, m⟩ + β e * c ⟨e.1, e.2, 1, m⟩ = d e m) ∧
      (∀ (e : Fin numTiles × SquareSide) (he : e ∈ interfaceEdges T) (m : Fin Mstar),
        let partner := (interfacePartnerEquiv T ⟨e, he⟩).1
        c ⟨e.1, e.2, 0, m⟩ = c ⟨partner.1, partner.2, 0, m⟩ ∧
          c ⟨e.1, e.2, 1, m⟩ + c ⟨partner.1, partner.2, 1, m⟩ = 0) := by
  classical
  rw [funext_iff, Prod.forall]
  constructor
  · intro h; refine ⟨fun e he m ↦ ?_, fun e he m ↦ ?_⟩
    · have hrow := h e m
      rw [supplementalMultiDomainMatrix_mulVec_of_mem_exterior T α β Mstar c he m] at hrow
      simpa [supplementalMultiDomainRHS, he] using hrow
    · set eSub : ↥(interfaceEdges T) := ⟨e, he⟩
      set pSub : ↥(interfaceEdges T) := interfacePartnerEquiv T eSub
      have hp_inv : interfacePartnerEquiv T pSub = eSub := interfacePartnerEquiv_involutive T eSub
      have hnot_e : e ∉ exteriorEdges T := (mem_interfaceEdges_iff_notMem_exteriorEdges T e).mp he
      have hnot_p : pSub.1 ∉ exteriorEdges T :=
        (mem_interfaceEdges_iff_notMem_exteriorEdges T pSub.1).mp pSub.2
      have hrow_e := h e m; have hrow_p := h pSub.1 m
      rw [supplementalMultiDomainMatrix_mulVec_of_mem_interface T α β Mstar c he m] at hrow_e
      rw [supplementalMultiDomainMatrix_mulVec_of_mem_interface T α β Mstar c pSub.2 m] at hrow_p
      simp only [supplementalMultiDomainRHS, hnot_e, hnot_p, ↓reduceIte] at hrow_e hrow_p
      change (if e.1 < pSub.1.1 then _ else _) = 0 at hrow_e
      rw [hp_inv] at hrow_p; change (if pSub.1.1 < e.1 then _ else _) = 0 at hrow_p
      have hne_ep : e.1 ≠ pSub.1.1 := (interfacePartnerEquiv_fst_ne T eSub).symm
      rcases lt_or_gt_of_ne hne_ep with hlt | hgt
      · simp only [hlt, ↓reduceIte] at hrow_e; simp only [not_lt.mpr hlt.le, ↓reduceIte] at hrow_p
        exact ⟨sub_eq_zero.mp hrow_e, hrow_p⟩
      · simp only [not_lt.mpr hgt.le, ↓reduceIte] at hrow_e; simp only [hgt, ↓reduceIte] at hrow_p
        exact ⟨(sub_eq_zero.mp hrow_p).symm, by linear_combination hrow_e⟩
  · rintro ⟨hext, hint⟩ e m
    by_cases he : e ∈ exteriorEdges T
    · rw [supplementalMultiDomainMatrix_mulVec_of_mem_exterior T α β Mstar c he m]
      simpa [supplementalMultiDomainRHS, he] using hext e he m
    · have hei : e ∈ interfaceEdges T := (mem_interfaceEdges_iff_notMem_exteriorEdges T e).mpr he
      rw [supplementalMultiDomainMatrix_mulVec_of_mem_interface T α β Mstar c hei m]
      simp only [supplementalMultiDomainRHS, he, ↓reduceIte]
      obtain ⟨hD, hN⟩ := hint e hei m
      split_ifs
      · exact sub_eq_zero.mpr hD
      · linear_combination hN

/-- Complete augmented $N$-subdomain matrix $\overline{Q}_N$ of size
`(numTiles * |γ| + 4 * numTiles * Mstar) × (8 * numTiles * Mstar)`. -/
noncomputable def augmentedMultiDomainMatrix {numTiles M N : ℕ} (T : SquareTiling numTiles)
    (G : SubdomainGridSets M N) (L h : ℝ) (k : Fin numTiles → ℝ) (hh : 0 < h)
    (hk : ∀ i, k i ≠ 0) (ψ : ℕ → ℝ → ℂ) (α β : Fin numTiles × SquareSide → ℂ) (Mstar : ℕ) :
    Matrix ((Fin numTiles × ↥G.gamma) ⊕ ((Fin numTiles × SquareSide) × Fin Mstar))
      (AugmentedColIdx numTiles Mstar) ℂ :=
  Matrix.fromRows (multiDomainBlockMatrix T G L h k hh hk ψ Mstar)
    (supplementalMultiDomainMatrix T α β Mstar)

/-- Complete augmented $N$-subdomain right-hand side vector $\overline{F}_N$. -/
noncomputable def augmentedMultiDomainRHS {numTiles M N Mstar : ℕ} (T : SquareTiling numTiles)
    (G : SubdomainGridSets M N) (L h : ℝ) (k : Fin numTiles → ℝ) (hh : 0 < h)
    (hk : ∀ i, k i ≠ 0) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (d : Fin numTiles × SquareSide → Fin Mstar → ℂ) :
    (Fin numTiles × ↥G.gamma) ⊕ ((Fin numTiles × SquareSide) × Fin Mstar) → ℂ :=
  Sum.elim (multiDomainBlockRHS T G L h k hh hk f) (supplementalMultiDomainRHS T d)

/-- Exact row and column counts of `augmentedMultiDomainMatrix`:
`numTiles * |γ| + 4 * numTiles * Mstar` rows and `8 * numTiles * Mstar` columns regardless of
domain geometry. -/
theorem augmentedMultiDomain_dims {numTiles M N : ℕ} (G : SubdomainGridSets M N) (Mstar : ℕ) :
    Fintype.card ((Fin numTiles × ↥G.gamma) ⊕ ((Fin numTiles × SquareSide) × Fin Mstar)) =
      numTiles * G.gamma.card + 4 * numTiles * Mstar ∧
    Fintype.card (AugmentedColIdx numTiles Mstar) = 8 * numTiles * Mstar := by
  refine ⟨?_, card_augmentedColIdx numTiles Mstar⟩
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe,
    SquareSide.card_squareSide]; ring

/-- **Complete Augmented $N$-Subdomain Linear System Characterization**:
$\overline{Q}_N c^{(*,*,*)} = \overline{F}_N$ holds if and only if every subdomain's base BEP
system $Q^{(i,*,*)} c^{(i,*,*)} = F^{(i)}$ holds together with all exterior Robin boundary
equations and all interior interface Dirichlet and Neumann continuity equations. -/
theorem augmentedMultiDomainMatrix_mulVec_eq_iff {numTiles M N Mstar : ℕ}
    (T : SquareTiling numTiles) (G : SubdomainGridSets M N) (L h : ℝ)
    (k : Fin numTiles → ℝ) (hh : 0 < h) (hk : ∀ i, k i ≠ 0) (ψ : ℕ → ℝ → ℂ)
    (α β : Fin numTiles × SquareSide → ℂ) (d : Fin numTiles × SquareSide → Fin Mstar → ℂ)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (c : AugmentedColIdx numTiles Mstar → ℂ) :
    augmentedMultiDomainMatrix T G L h k hh hk ψ α β Mstar *ᵥ c =
        augmentedMultiDomainRHS T G L h k hh hk f d ↔
      (∀ i : Fin numTiles,
        tileSubdomainBaseMatrix T i G L h (k i) hh (hk i) ψ Mstar *ᵥ
          (fun idx ↦ c ⟨i, idx.1, idx.2.1, idx.2.2⟩) =
          tileSubdomainBaseRHS T i G L h (k i) hh (hk i) f) ∧
      (∀ e ∈ exteriorEdges T, ∀ m : Fin Mstar,
        α e * c ⟨e.1, e.2, 0, m⟩ + β e * c ⟨e.1, e.2, 1, m⟩ = d e m) ∧
      (∀ (e : Fin numTiles × SquareSide) (he : e ∈ interfaceEdges T) (m : Fin Mstar),
        let partner := (interfacePartnerEquiv T ⟨e, he⟩).1
        c ⟨e.1, e.2, 0, m⟩ = c ⟨partner.1, partner.2, 0, m⟩ ∧
          c ⟨e.1, e.2, 1, m⟩ + c ⟨partner.1, partner.2, 1, m⟩ = 0) := by
  rw [augmentedMultiDomainMatrix, augmentedMultiDomainRHS, Matrix.fromRows_mulVec]
  have hsum : Sum.elim (multiDomainBlockMatrix T G L h k hh hk ψ Mstar *ᵥ c)
      (supplementalMultiDomainMatrix T α β Mstar *ᵥ c) =
    Sum.elim (multiDomainBlockRHS T G L h k hh hk f) (supplementalMultiDomainRHS T d) ↔
    multiDomainBlockMatrix T G L h k hh hk ψ Mstar *ᵥ c = multiDomainBlockRHS T G L h k hh hk f ∧
      supplementalMultiDomainMatrix T α β Mstar *ᵥ c = supplementalMultiDomainRHS T d :=
    ⟨fun h ↦ ⟨funext fun x ↦ by simpa using congr_fun h (Sum.inl x),
      funext fun y ↦ by simpa using congr_fun h (Sum.inr y)⟩,
      fun ⟨h1, h2⟩ ↦ by ext z; cases z <;> simp [h1, h2]⟩
  rw [hsum, multiDomainBlockMatrix_mulVec_eq_iff, supplementalMultiDomainMatrix_mulVec_eq_iff]

/-! #### General $N$-Subdomain Elimination to `(numTiles * |γ|) × (4 * numTiles * Mstar)` -/

/-- Active uneliminated column predicate for the general $N$-subdomain elimination:
on each exterior edge `e`, keep `kind = 0` when `β e ≠ 0` and `kind = 1` when `β e = 0`;
on each interface edge `e`, keep both `kind ∈ {0, 1}` on the smaller-index side `e.tile < partner.1`
and eliminate both on `partner.1 < e.tile`. -/
def IsReducedCol {numTiles : ℕ} (T : SquareTiling numTiles)
    (β : Fin numTiles × SquareSide → ℂ) (Mstar : ℕ)
    (idx : AugmentedColIdx numTiles Mstar) : Prop :=
  let e := (idx.tile, idx.side)
  if e ∈ exteriorEdges T then (β e ≠ 0 ∧ idx.kind = 0) ∨ (β e = 0 ∧ idx.kind = 1)
  else ∃ h : e ∈ interfaceEdges T, idx.tile < (interfacePartnerEquiv T ⟨e, h⟩).1.1

/-- Characterization of `IsReducedCol` on exterior boundary edges `e ∈ exteriorEdges T`. -/
theorem isReducedCol_of_mem_exterior {numTiles : ℕ} {T : SquareTiling numTiles}
    {β : Fin numTiles × SquareSide → ℂ} {Mstar : ℕ} {e : Fin numTiles × SquareSide}
    (he : e ∈ exteriorEdges T) (kind : Fin 2) (m : Fin Mstar) :
    IsReducedCol T β Mstar ⟨e.1, e.2, kind, m⟩ ↔ (β e ≠ 0 ∧ kind = 0) ∨ (β e = 0 ∧ kind = 1) := by
  simp only [IsReducedCol, he, ↓reduceIte]

/-- Characterization of `IsReducedCol` on interior interface edges `e ∈ interfaceEdges T`. -/
theorem isReducedCol_of_mem_interface {numTiles : ℕ} {T : SquareTiling numTiles}
    {β : Fin numTiles × SquareSide → ℂ} {Mstar : ℕ} {e : Fin numTiles × SquareSide}
    (he : e ∈ interfaceEdges T) (kind : Fin 2) (m : Fin Mstar) :
    IsReducedCol T β Mstar ⟨e.1, e.2, kind, m⟩ ↔ e.1 < (interfacePartnerEquiv T ⟨e, he⟩).1.1 := by
  have hnot_ext : e ∉ exteriorEdges T := (mem_interfaceEdges_iff_notMem_exteriorEdges T e).mp he
  simp only [IsReducedCol, hnot_ext, ↓reduceIte]; exact ⟨fun ⟨_, hlt⟩ ↦ hlt, fun hlt ↦ ⟨he, hlt⟩⟩

/-- Uneliminated column index subtype of size `4 * numTiles * Mstar`. -/
abbrev ReducedColIdx {numTiles : ℕ} (T : SquareTiling numTiles)
    (β : Fin numTiles × SquareSide → ℂ) (Mstar : ℕ) : Type :=
  { idx : AugmentedColIdx numTiles Mstar // IsReducedCol T β Mstar idx }

/-- Finite type instance for `ReducedColIdx`. -/
noncomputable scoped instance instFintypeReducedColIdx {numTiles : ℕ} (T : SquareTiling numTiles)
    (β : Fin numTiles × SquareSide → ℂ) (Mstar : ℕ) :
    Fintype (ReducedColIdx T β Mstar) := by
  classical
  exact Subtype.fintype (IsReducedCol T β Mstar)

/-- Linear order instance for `ReducedColIdx`. -/
noncomputable scoped instance instLinearOrderReducedColIdx {numTiles : ℕ}
    (T : SquareTiling numTiles)
    (β : Fin numTiles × SquareSide → ℂ) (Mstar : ℕ) : LinearOrder (ReducedColIdx T β Mstar) :=
  LinearOrder.lift' (fun x ↦ (AugmentedColIdx.toFinEquiv numTiles Mstar x.1).1)
    (fun _ _ h ↦ Subtype.ext ((AugmentedColIdx.toFinEquiv numTiles Mstar).injective (Fin.ext h)))

/-- **Eliminated Unknown Count**: for every square tiling `T`, every Robin coefficient profile `β`,
and every `Mstar`, `Fintype.card (ReducedColIdx T β Mstar) = 4 * numTiles * Mstar`. -/
theorem card_reducedColIdx {numTiles : ℕ} (T : SquareTiling numTiles)
    (β : Fin numTiles × SquareSide → ℂ) (Mstar : ℕ) :
    Fintype.card (ReducedColIdx T β Mstar) = 4 * numTiles * Mstar := by
  classical
  have hcard : Fintype.card (ReducedColIdx T β Mstar) =
      (Finset.univ.filter (IsReducedCol T β Mstar)).card := by simp [Fintype.card_subtype]
  rw [hcard]
  let equiv : AugmentedColIdx numTiles Mstar ≃
      (_ : Fin numTiles × SquareSide) × (Fin 2 × Fin Mstar) :=
    ⟨fun idx ↦ ⟨(idx.tile, idx.side), (idx.kind, idx.mode)⟩,
      fun p ↦ ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let S : (Fin numTiles × SquareSide) → Finset (Fin 2 × Fin Mstar) := fun e ↦
    Finset.univ.filter fun km ↦ IsReducedCol T β Mstar ⟨e.1, e.2, km.1, km.2⟩
  have hmap : (Finset.univ.filter (IsReducedCol T β Mstar)).map equiv.toEmbedding =
      (Finset.univ : Finset (Fin numTiles × SquareSide)).sigma S := by
    ext ⟨e, km⟩; simp [S, equiv, Finset.mem_sigma]
  rw [← Finset.card_map equiv.toEmbedding, hmap, Finset.card_sigma]
  have hsplit : (Finset.univ : Finset (Fin numTiles × SquareSide)) =
      exteriorEdges T ∪ interfaceEdges T := by rw [interfaceEdges_def, Finset.union_compl]
  have hdisj : Disjoint (exteriorEdges T) (interfaceEdges T) := by
    rw [interfaceEdges_def]; exact disjoint_compl_right
  rw [hsplit, Finset.sum_union hdisj]
  have hext_sum : ∑ e ∈ exteriorEdges T, (S e).card = (exteriorEdges T).card * Mstar := by
    have heach : ∀ e ∈ exteriorEdges T, (S e).card = Mstar := fun e he ↦ by
      by_cases hβ : β e = 0
      · have hSe : S e = (Finset.univ : Finset (Fin Mstar)).map
            ⟨fun m ↦ ((1 : Fin 2), m), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩ := by
          ext ⟨kind, m⟩
          simp only [S, isReducedCol_of_mem_exterior he, hβ, ne_eq, not_true_eq_false, false_and,
            true_and, false_or, Finset.mem_filter, Finset.mem_univ, Finset.mem_map]
          exact ⟨fun h ↦ ⟨m, Prod.ext h.symm rfl⟩, fun ⟨_, ha⟩ ↦ (Prod.ext_iff.mp ha).1.symm⟩
        rw [hSe, Finset.card_map, Finset.card_fin]
      · have hSe : S e = (Finset.univ : Finset (Fin Mstar)).map
            ⟨fun m ↦ ((0 : Fin 2), m), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩ := by
          ext ⟨kind, m⟩
          simp only [S, isReducedCol_of_mem_exterior he, hβ, ne_eq, not_false_eq_true, true_and,
            false_and, or_false, Finset.mem_filter, Finset.mem_univ, Finset.mem_map]
          exact ⟨fun h ↦ ⟨m, Prod.ext h.symm rfl⟩, fun ⟨_, ha⟩ ↦ (Prod.ext_iff.mp ha).1.symm⟩
        rw [hSe, Finset.card_map, Finset.card_fin]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul]
  have hint_sum : ∑ e ∈ interfaceEdges T, (S e).card = (interfaceEdges T).card * Mstar := by
    have heach : ∀ e : ↥(interfaceEdges T),
        (S e.1).card = if e.1.1 < (interfacePartnerEquiv T e).1.1 then 2 * Mstar else 0 :=
      fun e ↦ by
        by_cases hlt : e.1.1 < (interfacePartnerEquiv T e).1.1
        · have hSe : S e.1 = Finset.univ := by
            ext ⟨kind, m⟩; simp [S, isReducedCol_of_mem_interface e.2, hlt]
          simp only [hlt, ↓reduceIte, hSe, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
        · have hSe : S e.1 = ∅ := by
            ext ⟨kind, m⟩; simp [S, isReducedCol_of_mem_interface e.2, hlt]
          simp only [hlt, ↓reduceIte, hSe, Finset.card_empty]
    rw [← Finset.sum_attach (interfaceEdges T) (fun e ↦ (S e).card)]
    have hσ := Equiv.sum_comp (interfacePartnerEquiv T) (fun e : ↥(interfaceEdges T) ↦ (S e.1).card)
    have htwice : 2 * ∑ e : ↥(interfaceEdges T), (S e.1).card =
        2 * ((interfaceEdges T).card * Mstar) := by
      calc 2 * ∑ e : ↥(interfaceEdges T), (S e.1).card
          = ∑ e : ↥(interfaceEdges T), ((S e.1).card + (S (interfacePartnerEquiv T e).1).card) := by
              rw [two_mul, Finset.sum_add_distrib, hσ]
        _ = ∑ _e : ↥(interfaceEdges T), 2 * Mstar := by
              refine Finset.sum_congr rfl fun e _ ↦ ?_
              rw [heach e, heach (interfacePartnerEquiv T e), interfacePartnerEquiv_involutive T e]
              rcases lt_or_gt_of_ne (interfacePartnerEquiv_fst_ne T e).symm with hlt | hgt
              · simp [hlt, not_lt.mpr hlt.le]
              · simp [hgt, not_lt.mpr hgt.le]
        _ = 2 * ((interfaceEdges T).card * Mstar) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]; ring
    rw [← Finset.univ_eq_attach]
    exact Nat.eq_of_mul_eq_mul_left (by positivity) htwice
  rw [hext_sum, hint_sum, ← add_mul, card_exteriorEdges_add_interfaceEdges T]

/-- Linear homogeneous lifting from uneliminated coefficients `c_red : ReducedColIdx T β Mstar → ℂ`
to the full `8 * numTiles * Mstar` coefficient vector. -/
noncomputable def homLiftMultiDomain {numTiles : ℕ} (T : SquareTiling numTiles)
    (α β : Fin numTiles × SquareSide → ℂ) (Mstar : ℕ) (c_red : ReducedColIdx T β Mstar → ℂ)
    (idx : AugmentedColIdx numTiles Mstar) : ℂ := by
  classical
  exact
    let e := (idx.tile, idx.side); let kind := idx.kind; let m := idx.mode
    if hred : IsReducedCol T β Mstar idx then c_red ⟨idx, hred⟩
    else if hext : e ∈ exteriorEdges T then
      if hβ : β e ≠ 0 then
        -(α e / β e) *
          c_red ⟨⟨e.1, e.2, 0, m⟩, (isReducedCol_of_mem_exterior hext 0 m).mpr (Or.inl ⟨hβ, rfl⟩)⟩
      else 0
    else
      let hint : e ∈ interfaceEdges T :=
        (mem_interfaceEdges_iff_notMem_exteriorEdges T e).mpr hext
      let pSub := interfacePartnerEquiv T ⟨e, hint⟩
      if hlt : pSub.1.1 < e.1 then
        let hpred : ∀ k : Fin 2, IsReducedCol T β Mstar ⟨pSub.1.1, pSub.1.2, k, m⟩ := fun k ↦
          (isReducedCol_of_mem_interface pSub.2 k m).mpr
            (by rw [interfacePartnerEquiv_involutive T ⟨e, hint⟩]; exact hlt)
        if kind = 0 then c_red ⟨⟨pSub.1.1, pSub.1.2, 0, m⟩, hpred 0⟩
        else -c_red ⟨⟨pSub.1.1, pSub.1.2, 1, m⟩, hpred 1⟩
      else 0

/-- Inhomogeneous boundary-data offset vector for the general $N$-subdomain affine elimination
(`(1 / β e) * d e m` when `β e ≠ 0`, and `(1 / α e) * d e m` when `β e = 0`). -/
noncomputable def inhomLiftMultiDomain {numTiles Mstar : ℕ} (T : SquareTiling numTiles)
    (α β : Fin numTiles × SquareSide → ℂ) (d : Fin numTiles × SquareSide → Fin Mstar → ℂ)
    (idx : AugmentedColIdx numTiles Mstar) : ℂ := by
  classical
  exact
    let e := (idx.tile, idx.side); let kind := idx.kind; let m := idx.mode
    if e ∈ exteriorEdges T then
      if β e ≠ 0 then if kind = 1 then d e m / β e else 0
      else if kind = 0 then d e m / α e else 0
    else 0

/-- Affine lifting `c = homLiftMultiDomain c_red + inhomLiftMultiDomain` reconstructing the full
`8 * numTiles * Mstar` unknown vector from the `4 * numTiles * Mstar` eliminated unknowns. -/
noncomputable def liftMultiDomainCoeffs {numTiles Mstar : ℕ} (T : SquareTiling numTiles)
    (α β : Fin numTiles × SquareSide → ℂ) (d : Fin numTiles × SquareSide → Fin Mstar → ℂ)
    (c_red : ReducedColIdx T β Mstar → ℂ) : AugmentedColIdx numTiles Mstar → ℂ :=
  homLiftMultiDomain T α β Mstar c_red + inhomLiftMultiDomain T α β d

/-- Eliminated $N$-subdomain matrix of size `(numTiles * |γ|) × (4 * numTiles * Mstar)` obtained
by substituting the Robin boundary and interface continuity equations into
`multiDomainBlockMatrix`. -/
noncomputable def reducedMultiDomainMatrix {numTiles M N : ℕ} (T : SquareTiling numTiles)
    (G : SubdomainGridSets M N) (L h : ℝ) (k : Fin numTiles → ℝ) (hh : 0 < h)
    (hk : ∀ i, k i ≠ 0) (ψ : ℕ → ℝ → ℂ) (α β : Fin numTiles × SquareSide → ℂ) (Mstar : ℕ) :
    Matrix (Fin numTiles × ↥G.gamma) (ReducedColIdx T β Mstar) ℂ :=
  Matrix.of fun row rcol ↦
    (multiDomainBlockMatrix T G L h k hh hk ψ Mstar *ᵥ
      homLiftMultiDomain T α β Mstar (Pi.single rcol 1)) row

/-- Eliminated $N$-subdomain right-hand side vector `F_red : Fin numTiles × ↥G.gamma → ℂ`
after subtracting the inhomogeneous Robin boundary lift. -/
noncomputable def reducedMultiDomainRHS {numTiles M N Mstar : ℕ} (T : SquareTiling numTiles)
    (G : SubdomainGridSets M N) (L h : ℝ) (k : Fin numTiles → ℝ) (hh : 0 < h)
    (hk : ∀ i, k i ≠ 0) (ψ : ℕ → ℝ → ℂ) (α β : Fin numTiles × SquareSide → ℂ)
    (d : Fin numTiles × SquareSide → Fin Mstar → ℂ) (f : EuclideanSpace ℝ (Fin 2) → ℂ) :
    Fin numTiles × ↥G.gamma → ℂ :=
  multiDomainBlockRHS T G L h k hh hk f -
    multiDomainBlockMatrix T G L h k hh hk ψ Mstar *ᵥ inhomLiftMultiDomain T α β d

private lemma homLiftMultiDomain_linear (numTiles : ℕ) (T : SquareTiling numTiles)
    (α β : Fin numTiles × SquareSide → ℂ) (Mstar : ℕ) (c_red : ReducedColIdx T β Mstar → ℂ) :
    homLiftMultiDomain T α β Mstar c_red =
      ∑ rcol : ReducedColIdx T β Mstar,
        c_red rcol • homLiftMultiDomain T α β Mstar (Pi.single rcol 1) := by
  classical
  ext idx; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  dsimp only [homLiftMultiDomain]; split_ifs with hred hext hβ hlt hk0
  · simp [Pi.single_apply, eq_comm]
  · simp [Pi.single_apply, eq_comm]; ring
  · simp
  · simp [Pi.single_apply, eq_comm]
  · simp [Pi.single_apply, eq_comm]
  · simp
private lemma reducedMultiDomainMatrix_mulVec {numTiles M N : ℕ} (T : SquareTiling numTiles)
    (G : SubdomainGridSets M N) (L h : ℝ) (k : Fin numTiles → ℝ) (hh : 0 < h)
    (hk : ∀ i, k i ≠ 0) (ψ : ℕ → ℝ → ℂ) (α β : Fin numTiles × SquareSide → ℂ) (Mstar : ℕ)
    (c_red : ReducedColIdx T β Mstar → ℂ) :
    reducedMultiDomainMatrix T G L h k hh hk ψ α β Mstar *ᵥ c_red =
      multiDomainBlockMatrix T G L h k hh hk ψ Mstar *ᵥ homLiftMultiDomain T α β Mstar c_red := by
  ext row; rw [homLiftMultiDomain_linear, Matrix.mulVec_sum, Finset.sum_apply]
  change ∑ rcol, (multiDomainBlockMatrix T G L h k hh hk ψ Mstar *ᵥ
      homLiftMultiDomain T α β Mstar (Pi.single rcol 1)) row * c_red rcol = _
  refine Finset.sum_congr rfl fun rcol _ ↦ ?_
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
private lemma liftMultiDomainCoeffs_apply_reduced {numTiles Mstar : ℕ}
    (T : SquareTiling numTiles) (α β : Fin numTiles × SquareSide → ℂ)
    (d : Fin numTiles × SquareSide → Fin Mstar → ℂ)
    (c_red : ReducedColIdx T β Mstar → ℂ) (rcol : ReducedColIdx T β Mstar) :
    liftMultiDomainCoeffs T α β d c_red rcol.1 = c_red rcol := by
  classical
  have hr := rcol.2
  simp only [liftMultiDomainCoeffs, Pi.add_apply, homLiftMultiDomain, inhomLiftMultiDomain, hr,
    ↓reduceDIte]
  dsimp only [IsReducedCol] at hr; split_ifs at hr with hext
  · simp only [hext, ↓reduceIte]; rcases hr with ⟨hβ, hk0⟩ | ⟨hβ, hk1⟩ <;> simp [*]
  · simp [hext]
private lemma liftMultiDomainCoeffs_of_interface_gt {numTiles Mstar : ℕ}
    (T : SquareTiling numTiles) (α β : Fin numTiles × SquareSide → ℂ)
    (d : Fin numTiles × SquareSide → Fin Mstar → ℂ) (c_red : ReducedColIdx T β Mstar → ℂ)
    {i : Fin numTiles} {s : SquareSide} (hei : (i, s) ∈ interfaceEdges T)
    (hgt : (interfacePartnerEquiv T ⟨(i, s), hei⟩).1.1 < i) (m : Fin Mstar) :
    let pSub := interfacePartnerEquiv T ⟨(i, s), hei⟩
    have hp_red : ∀ k : Fin 2, IsReducedCol T β Mstar ⟨pSub.1.1, pSub.1.2, k, m⟩ := fun k ↦
      (isReducedCol_of_mem_interface pSub.2 k m).mpr
        (by rw [interfacePartnerEquiv_involutive T ⟨(i, s), hei⟩]; exact hgt)
    liftMultiDomainCoeffs T α β d c_red ⟨i, s, 0, m⟩ =
      c_red ⟨⟨pSub.1.1, pSub.1.2, 0, m⟩, hp_red 0⟩ ∧
    liftMultiDomainCoeffs T α β d c_red ⟨i, s, 1, m⟩ =
      -c_red ⟨⟨pSub.1.1, pSub.1.2, 1, m⟩, hp_red 1⟩ := by
  classical
  have hnot_ext := (mem_interfaceEdges_iff_notMem_exteriorEdges T (i, s)).mp hei
  have h0_not : ¬ IsReducedCol T β Mstar ⟨i, s, 0, m⟩ := by
    rw [isReducedCol_of_mem_interface hei]; exact not_lt.mpr hgt.le
  have h1_not : ¬ IsReducedCol T β Mstar ⟨i, s, 1, m⟩ := by
    rw [isReducedCol_of_mem_interface hei]; exact not_lt.mpr hgt.le
  exact ⟨by simp only [liftMultiDomainCoeffs, Pi.add_apply, inhomLiftMultiDomain,
      homLiftMultiDomain, h0_not, hnot_ext, hgt, ↓reduceDIte, ↓reduceIte, add_zero],
    by simp only [liftMultiDomainCoeffs, Pi.add_apply, inhomLiftMultiDomain, homLiftMultiDomain,
      h1_not, hnot_ext, hgt, one_ne_zero, ↓reduceDIte, ↓reduceIte, add_zero]⟩
private lemma supplementalMultiDomainMatrix_mulVec_liftMultiDomainCoeffs {numTiles Mstar : ℕ}
    (T : SquareTiling numTiles) (α β : Fin numTiles × SquareSide → ℂ)
    (d : Fin numTiles × SquareSide → Fin Mstar → ℂ)
    (hrobin : ∀ e ∈ exteriorEdges T, (α e, β e) ≠ (0, 0))
    (c_red : ReducedColIdx T β Mstar → ℂ) :
    supplementalMultiDomainMatrix T α β Mstar *ᵥ liftMultiDomainCoeffs T α β d c_red =
      supplementalMultiDomainRHS T d := by
  classical
  rw [supplementalMultiDomainMatrix_mulVec_eq_iff]
  refine ⟨fun e he m ↦ ?_, fun ⟨i, s⟩ he m ↦ ?_⟩
  · by_cases hβ : β e = 0
    · have hα : α e ≠ 0 := fun h0 ↦ hrobin e he (Prod.ext h0 hβ)
      have h0_not : ¬ IsReducedCol T β Mstar ⟨e.1, e.2, 0, m⟩ := by
        simp [isReducedCol_of_mem_exterior he, hβ]
      have h1_red := (isReducedCol_of_mem_exterior he 1 m).mpr (Or.inr ⟨hβ, rfl⟩)
      have hc0 : liftMultiDomainCoeffs T α β d c_red ⟨e.1, e.2, 0, m⟩ = d e m / α e := by
        simp only [liftMultiDomainCoeffs, Pi.add_apply, homLiftMultiDomain, inhomLiftMultiDomain,
          h0_not, ↓reduceDIte, he, ↓reduceIte, hβ, ne_eq, not_true_eq_false, zero_add]
      have hc1 := liftMultiDomainCoeffs_apply_reduced T α β d c_red ⟨⟨e.1, e.2, 1, m⟩, h1_red⟩
      rw [hc0, hc1, hβ, zero_mul, add_zero, mul_div_cancel₀ _ hα]
    · have h0_red := (isReducedCol_of_mem_exterior he 0 m).mpr (Or.inl ⟨hβ, rfl⟩)
      have h1_not : ¬ IsReducedCol T β Mstar ⟨e.1, e.2, 1, m⟩ := by
        simp [isReducedCol_of_mem_exterior he, hβ]
      have hc0 := liftMultiDomainCoeffs_apply_reduced T α β d c_red ⟨⟨e.1, e.2, 0, m⟩, h0_red⟩
      have hc1 : liftMultiDomainCoeffs T α β d c_red ⟨e.1, e.2, 1, m⟩ =
          -(α e / β e) * c_red ⟨⟨e.1, e.2, 0, m⟩, h0_red⟩ + d e m / β e := by
        simp only [liftMultiDomainCoeffs, Pi.add_apply, homLiftMultiDomain, inhomLiftMultiDomain,
          h1_not, ↓reduceDIte, he, ↓reduceIte, hβ, ne_eq, not_false_eq_true]
      rw [hc0, hc1]; field_simp [hβ]; ring
  · let eSub : ↥(interfaceEdges T) := ⟨(i, s), he⟩
    rcases hp : interfacePartnerEquiv T eSub with ⟨⟨pi, ps⟩, hp_mem⟩
    have hp_inv : interfacePartnerEquiv T ⟨(pi, ps), hp_mem⟩ = eSub := by
      rw [← hp, interfacePartnerEquiv_involutive T eSub]
    have hne : pi ≠ i := by have := interfacePartnerEquiv_fst_ne T eSub; rwa [hp] at this
    rcases lt_or_gt_of_ne hne.symm with hlt | hgt
    · have hlt' : i < (interfacePartnerEquiv T eSub).1.1 := by rw [hp]; exact hlt
      have he0_red := (isReducedCol_of_mem_interface (β := β) he 0 m).mpr hlt'
      have he1_red := (isReducedCol_of_mem_interface (β := β) he 1 m).mpr hlt'
      have hce0 := liftMultiDomainCoeffs_apply_reduced T α β d c_red ⟨⟨i, s, 0, m⟩, he0_red⟩
      have hce1 := liftMultiDomainCoeffs_apply_reduced T α β d c_red ⟨⟨i, s, 1, m⟩, he1_red⟩
      have hlt_p : (interfacePartnerEquiv T ⟨(pi, ps), hp_mem⟩).1.1 < pi := by
        rw [hp_inv]; exact hlt
      obtain ⟨hcp0, hcp1⟩ := liftMultiDomainCoeffs_of_interface_gt T α β d c_red hp_mem hlt_p m
      dsimp only [eSub] at hce0 hce1 hp ⊢
      have heq : (interfacePartnerEquiv T ⟨(pi, ps), hp_mem⟩).1 = (i, s) :=
        congrArg Subtype.val hp_inv
      exact ⟨by rw [hce0, hcp0]; congr 1; rw [Subtype.mk.injEq, AugmentedColIdx.mk.injEq]
                exact ⟨(congrArg Prod.fst heq).symm, (congrArg Prod.snd heq).symm, rfl, rfl⟩,
             by rw [hce1, hcp1, add_neg_eq_zero]; congr 1
                rw [Subtype.mk.injEq, AugmentedColIdx.mk.injEq]
                exact ⟨(congrArg Prod.fst heq).symm, (congrArg Prod.snd heq).symm, rfl, rfl⟩⟩
    · have hgt' : (interfacePartnerEquiv T eSub).1.1 < i := by rw [hp]; exact hgt
      obtain ⟨hce0, hce1⟩ := liftMultiDomainCoeffs_of_interface_gt T α β d c_red he hgt' m
      have hp0_red :=
        (isReducedCol_of_mem_interface (β := β) hp_mem 0 m).mpr (by rw [hp_inv]; exact hgt)
      have hp1_red :=
        (isReducedCol_of_mem_interface (β := β) hp_mem 1 m).mpr (by rw [hp_inv]; exact hgt)
      have hcp0 := liftMultiDomainCoeffs_apply_reduced T α β d c_red ⟨⟨pi, ps, 0, m⟩, hp0_red⟩
      have hcp1 := liftMultiDomainCoeffs_apply_reduced T α β d c_red ⟨⟨pi, ps, 1, m⟩, hp1_red⟩
      dsimp only [eSub] at hp ⊢
      have heq : (interfacePartnerEquiv T ⟨(i, s), he⟩).1 = (pi, ps) := congrArg Subtype.val hp
      exact ⟨by rw [hce0, hcp0]; congr 1; rw [Subtype.mk.injEq, AugmentedColIdx.mk.injEq]
                exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq, rfl, rfl⟩,
             by rw [hce1, hcp1, neg_add_eq_zero]; congr 1
                rw [Subtype.mk.injEq, AugmentedColIdx.mk.injEq]
                exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq, rfl, rfl⟩⟩

/-- **Exact Elimination Equivalence Theorem**: when `(α e, β e) ≠ (0, 0)` for every exterior edge
`e ∈ exteriorEdges T`, solving the `(numTiles * |γ| + 4 * numTiles * Mstar) ×
(8 * numTiles * Mstar)` augmented system is equivalent to solving the `(numTiles * |γ|) ×
(4 * numTiles * Mstar)` eliminated system and applying `liftMultiDomainCoeffs`. -/
theorem augmentedMultiDomain_iff_reducedMultiDomain {numTiles M N Mstar : ℕ}
    (T : SquareTiling numTiles) (G : SubdomainGridSets M N) (L h : ℝ)
    (k : Fin numTiles → ℝ) (hh : 0 < h) (hk : ∀ i, k i ≠ 0) (ψ : ℕ → ℝ → ℂ)
    (α β : Fin numTiles × SquareSide → ℂ) (d : Fin numTiles × SquareSide → Fin Mstar → ℂ)
    (hrobin : ∀ e ∈ exteriorEdges T, (α e, β e) ≠ (0, 0))
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (c : AugmentedColIdx numTiles Mstar → ℂ) :
    augmentedMultiDomainMatrix T G L h k hh hk ψ α β Mstar *ᵥ c =
        augmentedMultiDomainRHS T G L h k hh hk f d ↔
      ∃ c_red : ReducedColIdx T β Mstar → ℂ,
        c = liftMultiDomainCoeffs T α β d c_red ∧
          reducedMultiDomainMatrix T G L h k hh hk ψ α β Mstar *ᵥ c_red =
            reducedMultiDomainRHS T G L h k hh hk ψ α β d f := by
  constructor
  · intro haug
    have hsplit : multiDomainBlockMatrix T G L h k hh hk ψ Mstar *ᵥ c =
        multiDomainBlockRHS T G L h k hh hk f ∧
      supplementalMultiDomainMatrix T α β Mstar *ᵥ c = supplementalMultiDomainRHS T d := by
      rw [augmentedMultiDomainMatrix, augmentedMultiDomainRHS, Matrix.fromRows_mulVec] at haug
      exact ⟨funext fun x ↦ by simpa using congr_fun haug (Sum.inl x),
        funext fun y ↦ by simpa using congr_fun haug (Sum.inr y)⟩
    let c_red : ReducedColIdx T β Mstar → ℂ := fun rcol ↦ c rcol.1
    have hlift : c = liftMultiDomainCoeffs T α β d c_red := by
      obtain ⟨hext, hint⟩ := (supplementalMultiDomainMatrix_mulVec_eq_iff T α β d c).mp hsplit.2
      classical funext ⟨i, s, kind, m⟩
      by_cases hred : IsReducedCol T β Mstar ⟨i, s, kind, m⟩
      · exact (liftMultiDomainCoeffs_apply_reduced T α β d c_red ⟨⟨i, s, kind, m⟩, hred⟩).symm
      · by_cases he : (i, s) ∈ exteriorEdges T
        · by_cases hβ : β (i, s) = 0
          · have hα : α (i, s) ≠ 0 := fun h0 ↦ hrobin (i, s) he (Prod.ext h0 hβ)
            have hk0 : kind = 0 := by
              fin_cases kind
              · rfl
              · exact absurd ((isReducedCol_of_mem_exterior he 1 m).mpr (Or.inr ⟨hβ, rfl⟩)) hred
            subst hk0; have hrob := hext (i, s) he m; rw [hβ, zero_mul, add_zero] at hrob
            have hc0 : c ⟨i, s, 0, m⟩ = d (i, s) m / α (i, s) :=
              eq_div_of_mul_eq hα (by linear_combination hrob)
            simp only [liftMultiDomainCoeffs, Pi.add_apply, homLiftMultiDomain,
              inhomLiftMultiDomain, hred, he, hβ, ne_eq, not_true_eq_false, ↓reduceDIte,
              ↓reduceIte, zero_add, hc0]
          · have hk1 : kind = 1 := by
              fin_cases kind
              · exact absurd ((isReducedCol_of_mem_exterior he 0 m).mpr (Or.inl ⟨hβ, rfl⟩)) hred
              · rfl
            subst hk1; have hrob := hext (i, s) he m
            have hc1 : c ⟨i, s, 1, m⟩ =
                -(α (i, s) / β (i, s)) * c ⟨i, s, 0, m⟩ + d (i, s) m / β (i, s) := by
              apply eq_of_sub_eq_zero; apply mul_left_cancel₀ hβ
              field_simp [hβ]; linear_combination hrob
            simp only [liftMultiDomainCoeffs, Pi.add_apply, homLiftMultiDomain,
              inhomLiftMultiDomain, hred, he, hβ, ne_eq, not_false_eq_true, ↓reduceDIte,
              ↓reduceIte, hc1, c_red]
        · have hei := (mem_interfaceEdges_iff_notMem_exteriorEdges T (i, s)).mpr he
          have hgt : (interfacePartnerEquiv T ⟨(i, s), hei⟩).1.1 < i := by
            rcases lt_or_gt_of_ne (interfacePartnerEquiv_fst_ne T ⟨(i, s), hei⟩) with hlt | hgt
            · exact hlt
            · exact absurd ((isReducedCol_of_mem_interface hei kind m).mpr hgt) hred
          obtain ⟨hD, hN⟩ := hint (i, s) hei m
          obtain ⟨hl0, hl1⟩ := liftMultiDomainCoeffs_of_interface_gt T α β d c_red hei hgt m
          fin_cases kind
          · exact hD.trans hl0.symm
          · exact (eq_neg_of_add_eq_zero_left hN).trans hl1.symm
    refine ⟨c_red, hlift, ?_⟩
    rw [reducedMultiDomainMatrix_mulVec, reducedMultiDomainRHS, eq_sub_iff_add_eq,
      ← Matrix.mulVec_add]
    change multiDomainBlockMatrix T G L h k hh hk ψ Mstar *ᵥ
      liftMultiDomainCoeffs T α β d c_red = multiDomainBlockRHS T G L h k hh hk f
    rw [← hlift]; exact hsplit.1
  · rintro ⟨c_red, rfl, hred⟩
    rw [augmentedMultiDomainMatrix, augmentedMultiDomainRHS, Matrix.fromRows_mulVec]
    have h1 : multiDomainBlockMatrix T G L h k hh hk ψ Mstar *ᵥ
        liftMultiDomainCoeffs T α β d c_red = multiDomainBlockRHS T G L h k hh hk f := by
      change multiDomainBlockMatrix T G L h k hh hk ψ Mstar *ᵥ
        (homLiftMultiDomain T α β Mstar c_red + inhomLiftMultiDomain T α β d) =
        multiDomainBlockRHS T G L h k hh hk f
      rw [Matrix.mulVec_add, ← reducedMultiDomainMatrix_mulVec, hred, reducedMultiDomainRHS,
        sub_add_cancel]
    have h2 := supplementalMultiDomainMatrix_mulVec_liftMultiDomainCoeffs T α β d hrobin c_red
    ext z; cases z <;> simp [h1, h2]

/-! ### 3. Complete Non-Iterative MDP Algorithm, Reuse, and Least-Squares Bound -/

/-- Local subdomain solution reconstruction `u_i^{(h)}` on tile `i`:
$u_i^{(h)} = P_{\mathbb{N}^+} \mathbf{Ex}(\xi_{\Gamma^{(i)}}, f) +
\mathcal{G}^{(h)}\big((\mathcal{B}^{(h)} f)|_{\mathbb{M}^+}\big)$. -/
noncomputable def mdpSubdomainGridSol {numTiles M N : ℕ} (T : SquareTiling numTiles)
    (G : SubdomainGridSets M N) (L h : ℝ) (k : Fin numTiles → ℝ) (hh : 0 < h)
    (hk : ∀ i, k i ≠ 0) (ψ : ℕ → ℝ → ℂ) (Mstar : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (c : AugmentedColIdx numTiles Mstar → ℂ) (i : Fin numTiles) :
    Fin (M + 2) × Fin (N + 2) → ℂ :=
  let x₀ := 2 * ((T.centerGrid i).1 : ℝ) - L; let y₀ := 2 * ((T.centerGrid i).2 : ℝ) - L
  let ξ_Γ := cauchySeriesReconstruct ψ Mstar (fun idx ↦ c ⟨i, idx.1, idx.2.1, idx.2.2⟩)
  let ξ_γ := extOp (k i : ℂ) (tileCenter T i) 1 (tileAuxNodeCoord T i L h)
    (fun q ↦ closestSquareSide (baseAuxNodeCoord L h q)) G.gamma ξ_Γ f
  diffPotential G h (k i) hh (hk i) ξ_γ +
    auxGreenOp M N h (k i) hh (hk i)
      (truncInt G.Mplus (compactHelmholtzRHS (sampleGrid x₀ y₀ h f)))

/-- **Interior Discrete Helmholtz Satisfaction on Every Subdomain**: for every coefficient vector
`c`, every subdomain `i : Fin numTiles`, and every interior node `p ∈ G.Mplus`, the reconstructed
grid function `mdpSubdomainGridSol` satisfies the fourth-order compact Helmholtz equation
$\mathcal{L}^{(h)} u_i^{(h)} = \mathcal{B}^{(h)} f$ identically on `G.Mplus`. -/
theorem compactHelmholtzLHS_mdpSubdomainGridSol {numTiles M N : ℕ} (T : SquareTiling numTiles)
    (G : SubdomainGridSets M N) (L h : ℝ) (k : Fin numTiles → ℝ) (hh : 0 < h)
    (hk : ∀ i, k i ≠ 0) (ψ : ℕ → ℝ → ℂ) (Mstar : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (c : AugmentedColIdx numTiles Mstar → ℂ) (i : Fin numTiles)
    {p : Fin M × Fin N} (hp : p ∈ G.Mplus) :
    compactHelmholtzLHS h (k i : ℂ) (mdpSubdomainGridSol T G L h k hh hk ψ Mstar f c i) p =
      compactHelmholtzRHS
        (sampleGrid (2 * ((T.centerGrid i).1 : ℝ) - L)
          (2 * ((T.centerGrid i).2 : ℝ) - L) h f) p := by
  dsimp only [mdpSubdomainGridSol]
  rw [compactHelmholtzLHS_add, diffPotential_def, compactHelmholtzLHS_sub,
    compactHelmholtzLHS_auxGreenOp, compactHelmholtzLHS_auxGreenOp, Pi.add_apply, Pi.sub_apply,
    truncInt_of_mem G.Mplus _ hp, truncInt_of_mem G.Mplus _ hp, sub_self, zero_add]

/-- **Exact Discrete Boundary Trace Recovery on $\gamma$**: whenever `c` satisfies the
block-diagonal base BEP equations `multiDomainBlockMatrix *ᵥ c = multiDomainBlockRHS f` and the
basis functions `ψ m` are `C⁴`, the discrete boundary trace of `mdpSubdomainGridSol` on `G.gamma`
equals the equation-based boundary extension `ξ_γ`. -/
theorem traceGamma_mdpSubdomainGridSol_of_block_eq {numTiles M N : ℕ} (T : SquareTiling numTiles)
    (G : SubdomainGridSets M N) (L h : ℝ) (k : Fin numTiles → ℝ) (hh : 0 < h)
    (hk : ∀ i, k i ≠ 0) (ψ : ℕ → ℝ → ℂ) (Mstar : ℕ) (hψ : ∀ m < Mstar, ContDiff ℝ 4 (ψ m))
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (c : AugmentedColIdx numTiles Mstar → ℂ)
    (hblock : multiDomainBlockMatrix T G L h k hh hk ψ Mstar *ᵥ c =
      multiDomainBlockRHS T G L h k hh hk f) (i : Fin numTiles) :
    traceGamma G.gamma (mdpSubdomainGridSol T G L h k hh hk ψ Mstar f c i) =
      extOp (k i : ℂ) (tileCenter T i) 1 (tileAuxNodeCoord T i L h)
        (fun q ↦ closestSquareSide (baseAuxNodeCoord L h q)) G.gamma
        (cauchySeriesReconstruct ψ Mstar (fun idx ↦ c ⟨i, idx.1, idx.2.1, idx.2.2⟩)) f := by
  have hi := (multiDomainBlockMatrix_mulVec_eq_iff T G L h k hh hk ψ Mstar f c).mp hblock i
  have hhom_sum : extOpHom (k i : ℂ) (tileCenter T i) 1 (tileAuxNodeCoord T i L h)
      (fun q ↦ closestSquareSide (baseAuxNodeCoord L h q)) G.gamma
      (cauchySeriesReconstruct ψ Mstar (fun idx ↦ c ⟨i, idx.1, idx.2.1, idx.2.2⟩)) =
      ∑ idx : SquareSide × Fin 2 × Fin Mstar,
        c ⟨i, idx.1, idx.2.1, idx.2.2⟩ • extOpHom (k i : ℂ) (tileCenter T i) 1
          (tileAuxNodeCoord T i L h) (fun q ↦ closestSquareSide (baseAuxNodeCoord L h q)) G.gamma
          (fourSideCauchyBasis ψ idx.1 idx.2.1 idx.2.2.1) := by
    rw [cauchySeriesReconstruct_def]
    exact extOpHom_sum _ _ _ _ _ _ _ _ _ fun idx _ ↦
      (mem_smoothCauchySubmodule.mp
        (fourSideCauchyBasis_mem_smoothCauchySubmodule idx.1 idx.2.1 (hψ idx.2.2.1 idx.2.2.2)))
  have hmat_eq : tileSubdomainBaseMatrix T i G L h (k i) hh (hk i) ψ Mstar *ᵥ
      (fun idx ↦ c ⟨i, idx.1, idx.2.1, idx.2.2⟩) = bepResidualOp G h (k i) hh (hk i)
        (extOpHom (k i : ℂ) (tileCenter T i) 1 (tileAuxNodeCoord T i L h)
          (fun q ↦ closestSquareSide (baseAuxNodeCoord L h q)) G.gamma
          (cauchySeriesReconstruct ψ Mstar (fun idx ↦ c ⟨i, idx.1, idx.2.1, idx.2.2⟩))) := by
    ext q; rw [hhom_sum, map_sum, Finset.sum_apply]
    simp only [Matrix.mulVec, dotProduct, tileSubdomainBaseMatrix_def, subdomainBaseMatrix_apply,
      map_smul, Pi.smul_apply, smul_eq_mul, mul_comm (c ⟨i, _, _, _⟩)]
  rw [hmat_eq, tileSubdomainBaseRHS_def, subdomainBaseRHS_def] at hi
  have hbep : bepResidualOp G h (k i) hh (hk i)
      (extOp (k i : ℂ) (tileCenter T i) 1 (tileAuxNodeCoord T i L h)
        (fun q ↦ closestSquareSide (baseAuxNodeCoord L h q)) G.gamma
        (cauchySeriesReconstruct ψ Mstar (fun idx ↦ c ⟨i, idx.1, idx.2.1, idx.2.2⟩)) f) =
      -traceGamma G.gamma (auxGreenOp M N h (k i) hh (hk i) (truncInt G.Mplus
        (compactHelmholtzRHS (sampleGrid (2 * ((T.centerGrid i).1 : ℝ) - L)
          (2 * ((T.centerGrid i).2 : ℝ) - L) h f)))) := by
    rw [extOp_eq_extOpHom_add_extOpInhom, map_add, hi]; abel
  ext q; have hq := congr_fun hbep q
  rw [bepResidualOp_apply, Pi.sub_apply, calderonProj_apply, Pi.neg_apply, traceGamma_apply] at hq
  dsimp only [mdpSubdomainGridSol]; rw [traceGamma_apply, Pi.add_apply]; linear_combination hq

/-- **QR Factorization Reuse Across Varying `(f, d)`**: since `augmentedMultiDomainMatrix` is
independent of both the interior Helmholtz source `f` and the boundary data `d`, a single economy
QR factorization `(Q, R)` solves the least-squares problem for every right-hand side `(f, d)` via
`qrLeastSquaresSolve Q R`. -/
theorem augmentedMultiDomain_qr_reuse_across_rhs {numTiles M N : ℕ} (T : SquareTiling numTiles)
    (G : SubdomainGridSets M N) (L h : ℝ) (k : Fin numTiles → ℝ) (hh : 0 < h)
    (hk : ∀ i, k i ≠ 0) (ψ : ℕ → ℝ → ℂ) (α β : Fin numTiles × SquareSide → ℂ) (Mstar : ℕ)
    {Q : Matrix ((Fin numTiles × ↥G.gamma) ⊕ ((Fin numTiles × SquareSide) × Fin Mstar))
      (AugmentedColIdx numTiles Mstar) ℂ}
    {R : Matrix (AugmentedColIdx numTiles Mstar) (AugmentedColIdx numTiles Mstar) ℂ}
    (hQR : IsEconomyQR (augmentedMultiDomainMatrix T G L h k hh hk ψ α β Mstar) Q R)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (d : Fin numTiles × SquareSide → Fin Mstar → ℂ) :
    Matrix.IsLeastSquaresSol (augmentedMultiDomainMatrix T G L h k hh hk ψ α β Mstar)
      (WithLp.toLp 2 (augmentedMultiDomainRHS T G L h k hh hk f d))
      (WithLp.toLp 2 (qrLeastSquaresSolve Q R (augmentedMultiDomainRHS T G L h k hh hk f d))) :=
  isLeastSquaresSol_qrLeastSquaresSolve hQR _

/-- **Eliminated QR Factorization Reuse Across Varying `(f, d)`**: for the reduced
`(numTiles * |γ|) × (4 * numTiles * Mstar)` system, a single economy QR factorization `(Q, R)`
yields the unique Euclidean least-squares minimizer for every `(f, d)` via
`qrLeastSquaresSolve Q R`. -/
theorem reducedMultiDomain_qr_reuse_across_rhs {numTiles M N : ℕ} (T : SquareTiling numTiles)
    (G : SubdomainGridSets M N) (L h : ℝ) (k : Fin numTiles → ℝ) (hh : 0 < h)
    (hk : ∀ i, k i ≠ 0) (ψ : ℕ → ℝ → ℂ) (α β : Fin numTiles × SquareSide → ℂ) (Mstar : ℕ)
    {Q : Matrix (Fin numTiles × ↥G.gamma) (ReducedColIdx T β Mstar) ℂ}
    {R : Matrix (ReducedColIdx T β Mstar) (ReducedColIdx T β Mstar) ℂ}
    (hQR : IsEconomyQR (reducedMultiDomainMatrix T G L h k hh hk ψ α β Mstar) Q R)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (d : Fin numTiles × SquareSide → Fin Mstar → ℂ) :
    Matrix.IsLeastSquaresSol (reducedMultiDomainMatrix T G L h k hh hk ψ α β Mstar)
      (WithLp.toLp 2 (reducedMultiDomainRHS T G L h k hh hk ψ α β d f))
      (WithLp.toLp 2
        (qrLeastSquaresSolve Q R (reducedMultiDomainRHS T G L h k hh hk ψ α β d f))) :=
  isLeastSquaresSol_qrLeastSquaresSolve hQR _

/-- **Right-Hand Side Reuse Across Varying Boundary Conditions**: `multiDomainBlockRHS` depends
only on `(T, G, L, h, k, f)` and is completely invariant when boundary data `d` vary while `f` is
held fixed, saving all `2 * numTiles` applications of `auxGreenOp`. -/
theorem multiDomainBlockRHS_invariant_of_boundary_change {numTiles M N Mstar : ℕ}
    (T : SquareTiling numTiles) (G : SubdomainGridSets M N) (L h : ℝ) (k : Fin numTiles → ℝ)
    (hh : 0 < h) (hk : ∀ i, k i ≠ 0) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (d₁ d₂ : Fin numTiles × SquareSide → Fin Mstar → ℂ) :
    Sum.inl ⁻¹' {z | augmentedMultiDomainRHS T G L h k hh hk f d₁ z =
      augmentedMultiDomainRHS T G L h k hh hk f d₂ z} = Set.univ := by
  ext row; simp [augmentedMultiDomainRHS]

/-- **QR Least-Squares $\mathcal{O}(h^4)$ Residual Bound**: if there exists a reference coefficient
vector `c_ref` whose residual in the eliminated linear system is bounded by `C * h ^ 4`, then the
economy QR least-squares solution `c_qr = qrLeastSquaresSolve Q R b` automatically satisfies
`‖A.toEuclideanLin (WithLp.toLp 2 c_qr) - WithLp.toLp 2 b‖ ≤ C * h ^ 4`. -/
theorem reducedMultiDomain_qr_residual_le {numTiles M N Mstar : ℕ} (T : SquareTiling numTiles)
    (G : SubdomainGridSets M N) (L h : ℝ) (k : Fin numTiles → ℝ) (hh : 0 < h)
    (hk : ∀ i, k i ≠ 0) (ψ : ℕ → ℝ → ℂ) (α β : Fin numTiles × SquareSide → ℂ)
    (d : Fin numTiles × SquareSide → Fin Mstar → ℂ) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    {Q : Matrix (Fin numTiles × ↥G.gamma) (ReducedColIdx T β Mstar) ℂ}
    {R : Matrix (ReducedColIdx T β Mstar) (ReducedColIdx T β Mstar) ℂ}
    (hQR : IsEconomyQR (reducedMultiDomainMatrix T G L h k hh hk ψ α β Mstar) Q R) {C : ℝ}
    (hex : ∃ c_ref : ReducedColIdx T β Mstar → ℂ,
      ‖(reducedMultiDomainMatrix T G L h k hh hk ψ α β Mstar).toEuclideanLin (WithLp.toLp 2 c_ref) -
        (WithLp.toLp 2 (reducedMultiDomainRHS T G L h k hh hk ψ α β d f) :
          EuclideanSpace ℂ (Fin numTiles × ↥G.gamma))‖ ≤ C * h ^ 4) :
    ‖(reducedMultiDomainMatrix T G L h k hh hk ψ α β Mstar).toEuclideanLin
      (WithLp.toLp 2 (qrLeastSquaresSolve Q R (reducedMultiDomainRHS T G L h k hh hk ψ α β d f))) -
      (WithLp.toLp 2 (reducedMultiDomainRHS T G L h k hh hk ψ α β d f) :
        EuclideanSpace ℂ (Fin numTiles × ↥G.gamma))‖ ≤ C * h ^ 4 := by
  obtain ⟨c_ref, hc_ref⟩ := hex
  have hmin := reducedMultiDomain_qr_reuse_across_rhs T G L h k hh hk ψ α β Mstar hQR f d
  exact (Matrix.isLeastSquaresSol_iff.mp hmin (WithLp.toLp 2 c_ref)).trans hc_ref

/-- **Augmented QR Least-Squares $\mathcal{O}(h^4)$ Residual Bound**: same `C * h ^ 4` residual
guarantee for any economy QR factorization of `augmentedMultiDomainMatrix`. -/
theorem augmentedMultiDomain_qr_residual_le {numTiles M N Mstar : ℕ} (T : SquareTiling numTiles)
    (G : SubdomainGridSets M N) (L h : ℝ) (k : Fin numTiles → ℝ) (hh : 0 < h)
    (hk : ∀ i, k i ≠ 0) (ψ : ℕ → ℝ → ℂ) (α β : Fin numTiles × SquareSide → ℂ)
    (d : Fin numTiles × SquareSide → Fin Mstar → ℂ) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    {Q : Matrix ((Fin numTiles × ↥G.gamma) ⊕ ((Fin numTiles × SquareSide) × Fin Mstar))
      (AugmentedColIdx numTiles Mstar) ℂ}
    {R : Matrix (AugmentedColIdx numTiles Mstar) (AugmentedColIdx numTiles Mstar) ℂ}
    (hQR : IsEconomyQR (augmentedMultiDomainMatrix T G L h k hh hk ψ α β Mstar) Q R) {C : ℝ}
    (hex : ∃ c_ref : AugmentedColIdx numTiles Mstar → ℂ,
      ‖(augmentedMultiDomainMatrix T G L h k hh hk ψ α β Mstar).toEuclideanLin
        (WithLp.toLp 2 c_ref) - (WithLp.toLp 2 (augmentedMultiDomainRHS T G L h k hh hk f d) :
          EuclideanSpace ℂ
            ((Fin numTiles × ↥G.gamma) ⊕ ((Fin numTiles × SquareSide) × Fin Mstar)))‖ ≤
        C * h ^ 4) :
    ‖(augmentedMultiDomainMatrix T G L h k hh hk ψ α β Mstar).toEuclideanLin
      (WithLp.toLp 2 (qrLeastSquaresSolve Q R (augmentedMultiDomainRHS T G L h k hh hk f d))) -
      (WithLp.toLp 2 (augmentedMultiDomainRHS T G L h k hh hk f d) :
        EuclideanSpace ℂ
          ((Fin numTiles × ↥G.gamma) ⊕ ((Fin numTiles × SquareSide) × Fin Mstar)))‖ ≤
      C * h ^ 4 := by
  obtain ⟨c_ref, hc_ref⟩ := hex
  have hmin := augmentedMultiDomain_qr_reuse_across_rhs T G L h k hh hk ψ α β Mstar hQR f d
  exact (Matrix.isLeastSquaresSol_iff.mp hmin (WithLp.toLp 2 c_ref)).trans hc_ref

end Papers.arxiv_2103_12172
