module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Kumar Paul, Debasis Sen, "Simplicial
   and combinatorial versions of higher symmetric topological complexity", arXiv:2104.03038,
   https://arxiv.org/abs/2104.03038. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03038.ENR
public import Papers.arxiv_2104_03038.SimplicialComplexity

import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite

/-!
# Symmetric Simplicial Complexity and Theorem A

Formalizes Section 3.4 and Theorem A of Amit Kumar Paul and Debasis Sen, *Simplicial and
combinatorial versions of higher symmetric topological complexity* (`arXiv:2104.03038`, v1),
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2104.03038».symmetricSCStageWith`, `symmetricSCStage`,
  `symmetricSCStageBySteps`, `symmetricSCStageWith_eq_of_isSimplicialApprox`,
  `symmetricSCStageBySteps_swap_eq`: $r$-th stage symmetric simplicial complexity
  $\mathsf{SC}^{\Sigma, r}_n(K)$ and independence of equivariant identity approximation
  (Definition 3.14 and Lemma 3.15).
- `Papers.«arxiv-2104.03038».symmetricTC_le_symmetricSCStage`,
  `Papers.«arxiv-2104.03038».symmetricTC_le_symmetricSCStage_of_finite`: unconditional and finite
  ENR lower bounds $\mathsf{TC}^\Sigma_n(|K|) \le \mathsf{SC}^{\Sigma, r}_n(K)$ (Lemma 3.16).
- `Papers.«arxiv-2104.03038».symmetricSCStage_succ_le`, `one_le_symmetricSCStage`,
  `symmetricSC`, `symmetricSC_eq_symmetricTC`, `symmetricSC_ofLinearOrder_eq_symmetricTC`:
  stage monotonicity, stabilized $\mathsf{SC}^\Sigma_n(K)$, and equality
  $\mathsf{SC}^\Sigma_n(K) = \mathsf{TC}^\Sigma_n(|K|)$ (Lemma 3.17, Definition 3.18,
  Theorem 3.19 / Theorem A).

## Source correspondence & errata

- `main.tex` (`arXiv:2104.03038v1`), Section 3.4 (`\label{lemma tc
  sc}`, `\label{thm sym sc sym tc equal}`) and Theorem A. No new errata beyond `SymmetricTC.lean`
  and `SimplicialContiguity.lean`.
-/

public section

open Set Finset Topology Filter TauCeti TauCeti.SetLike
open AbstractSimplicialComplex PreAbstractSimplicialComplex

namespace Papers.arxiv_2104_03038

local notation:25 K:26 " →ₛ " L:25 => PreAbstractSimplicialComplex.SimplicialMap
  (AbstractSimplicialComplex.toPreAbstractSimplicialComplex K)
  (AbstractSimplicialComplex.toPreAbstractSimplicialComplex L)
local notation "sd(" K ")" => TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
  (AbstractSimplicialComplex.toPreAbstractSimplicialComplex K)

/-! ### Symmetric Simplicial Complexity and Theorem A -/

section SymmetricSC

private lemma isEquivariantSimplicialMap_comp {G α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    {actA : G → α → α} {actB : G → β → β} {actC : G → γ → γ} {A : PreAbstractSimplicialComplex α}
    {B : PreAbstractSimplicialComplex β} {C : PreAbstractSimplicialComplex γ}
    {g : B.SimplicialMap C} {f : A.SimplicialMap B} (hg : IsEquivariantSimplicialMap G actB actC g)
    (hf : IsEquivariantSimplicialMap G actA actB f) : IsEquivariantSimplicialMap G actA actC
      (g.comp f) := (isEquivariantSimplicialMap_iff _ _ _ _).mpr fun x v ↦ by
  rw [SimplicialMap.comp_apply, SimplicialMap.comp_apply,
    (isEquivariantSimplicialMap_iff _ _ _ _).mp hf x v,
    (isEquivariantSimplicialMap_iff _ _ _ _).mp hg x _]

private lemma orderedPowerProj_approx_equivariant {V : Type*} [PartialOrder V] [DecidableEq V]
    (K : OrderedSimplicialComplex V) (n r : ℕ)
    {L : PreAbstractSimplicialComplex (IterSubdivVertex (K.orderedPower n).toComplex r)}
    (hL : L ≤ (iterSubdiv (K.orderedPower n).toComplex r).toPreAbstractSimplicialComplex)
    (hLinv : ∀ (g : Equiv.Perm (Fin n)) ⦃σ⦄, σ ∈ L → σ.image ((iterSubdivAction
      (isOrderedSimplicialComplexAction_orderedPower K n).toSimplicial r).1 g) ∈ L)
    {ι : iterSubdiv (K.orderedPower n).toComplex r →ₛ (K.orderedPower n).toComplex}
    (hιeq : IsEquivariantSimplicialMap (Equiv.Perm (Fin n)) (iterSubdivAction
      (isOrderedSimplicialComplexAction_orderedPower K n).toSimplicial r).1
      (permActTuple (X := V) (n := n)) ι) (g : Equiv.Perm (Fin n)) (j : Fin n) (v : L.vertices) :
    (((K.orderedPowerProj n (g j)).comp ι).comp (vertexComplexInclusion _ hL))
      (vertexSubAction hLinv g v) = (((K.orderedPowerProj n j).comp ι).comp
      (vertexComplexInclusion _ hL)) v := by
  simp only [SimplicialMap.comp_apply, vertexComplexInclusion_apply,
    OrderedSimplicialComplex.orderedPowerProj_apply, vertexSubAction_coe]
  rw [(isEquivariantSimplicialMap_iff _ _ _ _).mp hιeq g v.1, permActTuple_apply_self]

/-- The $r$-th stage symmetric simplicial complexity $\mathsf{SC}^{\Sigma, r}_n(K)$
parameterized by an arbitrary $\Sigma_n$-approximation $\iota : \mathrm{sd}^r(K^n) \to K^n$ of the
identity. -/
noncomputable def symmetricSCStageWith {V : Type*} [PartialOrder V] [DecidableEq V]
    (K : OrderedSimplicialComplex V) (n r : ℕ)
    (ι : iterSubdiv (K.orderedPower n).toComplex r →ₛ (K.orderedPower n).toComplex) : ℕ∞ :=
  let S := iterSubdiv (K.orderedPower n).toComplex r
  let hactR := iterSubdivAction (isOrderedSimplicialComplexAction_orderedPower K n).toSimplicial r
  sInf {k : ℕ∞ | ∃ (m : ℕ) (L : Fin m → PreAbstractSimplicialComplex _)
    (hL : ∀ i, L i ≤ S.toPreAbstractSimplicialComplex)
    (hLinv : ∀ (i : Fin m) (g : Equiv.Perm (Fin n)) ⦃σ⦄, σ ∈ L i → σ.image (hactR.1 g) ∈ L i),
    (k : ℕ∞) = m ∧ (∀ σ ∈ S, ∃ i, σ ∈ L i) ∧ (∀ i : Fin m, SymmetricallyContiguous
      (vertexSubAction (hLinv i))
      (fun j ↦ ((K.orderedPowerProj n j).comp ι).comp (vertexComplexInclusion S (hL i))))}

theorem symmetricSCStageWith_def {V : Type*} [PartialOrder V] [DecidableEq V]
    (K : OrderedSimplicialComplex V) (n r : ℕ)
    (ι : iterSubdiv (K.orderedPower n).toComplex r →ₛ (K.orderedPower n).toComplex) :
    symmetricSCStageWith K n r ι = let S := iterSubdiv (K.orderedPower n).toComplex r
      let hactR := iterSubdivAction
        (isOrderedSimplicialComplexAction_orderedPower K n).toSimplicial r
      sInf {k : ℕ∞ | ∃ (m : ℕ) (L : Fin m → PreAbstractSimplicialComplex _)
        (hL : ∀ i, L i ≤ S.toPreAbstractSimplicialComplex)
        (hLinv : ∀ (i : Fin m) (g : Equiv.Perm (Fin n)) ⦃σ⦄, σ ∈ L i → σ.image (hactR.1 g) ∈ L i),
        (k : ℕ∞) = m ∧ (∀ σ ∈ S, ∃ i, σ ∈ L i) ∧ (∀ i : Fin m, SymmetricallyContiguous
          (vertexSubAction (hLinv i)) (fun j ↦ ((K.orderedPowerProj n j).comp ι).comp
            (vertexComplexInclusion S (hL i))))} := by rfl

/-- The $r$-th stage symmetric simplicial complexity $\mathsf{SC}^{\Sigma, r}_n(K)$ using the
canonical $\Sigma_n$-equivariant identity approximation $\iota^r_{K^n}$. -/
noncomputable def symmetricSCStage {V : Type*} [PartialOrder V]
    (K : OrderedSimplicialComplex V) (n r : ℕ) : ℕ∞ :=
  let _ := Classical.decEq V
  symmetricSCStageWith K n r (iterOrderedApproxId (K.orderedPower n) r)

theorem symmetricSCStage_def {V : Type*} [PartialOrder V] (K : OrderedSimplicialComplex V)
    (n r : ℕ) : symmetricSCStage K n r = let _ := Classical.decEq V
      symmetricSCStageWith K n r (iterOrderedApproxId (K.orderedPower n) r) := by rfl

/-- Equality of `symmetricSCStage K n r` with `symmetricSCStageWith` for an arbitrary
`[DecidableEq V]` instance. -/
theorem symmetricSCStage_eq_with {V : Type*} [PartialOrder V] [DecidableEq V]
    (K : OrderedSimplicialComplex V) (n r : ℕ) : symmetricSCStage K n r =
      symmetricSCStageWith K n r (iterOrderedApproxId (K.orderedPower n) r) := by
  obtain rfl := Subsingleton.elim ‹DecidableEq V› (Classical.decEq V); rfl

/-- Step-factored version of $\mathsf{SC}^{\Sigma, r}_n(K)$ decomposing $\iota^r_{K^n}$ at
intermediate subdivision stage $r'$ ($1 \le r' \le r$). -/
noncomputable def symmetricSCStageBySteps {V : Type*} [PartialOrder V] [DecidableEq V]
    (K : OrderedSimplicialComplex V) (n r r' : ℕ)
    (ιLower : iterSubdiv (K.orderedPower n).toComplex (r' - 1) →ₛ (K.orderedPower n).toComplex)
    (ιMid : iterSubdiv (K.orderedPower n).toComplex r' →ₛ
      iterSubdiv (K.orderedPower n).toComplex (r' - 1))
    (ιUpper : iterSubdiv (K.orderedPower n).toComplex r →ₛ
      iterSubdiv (K.orderedPower n).toComplex r') : ℕ∞ :=
  symmetricSCStageWith K n r ((ιLower.comp ιMid).comp ιUpper)

theorem symmetricSCStageBySteps_def {V : Type*} [PartialOrder V] [DecidableEq V]
    (K : OrderedSimplicialComplex V) (n r r' : ℕ)
    (ιLower : iterSubdiv (K.orderedPower n).toComplex (r' - 1) →ₛ (K.orderedPower n).toComplex)
    (ιMid : iterSubdiv (K.orderedPower n).toComplex r' →ₛ
      iterSubdiv (K.orderedPower n).toComplex (r' - 1))
    (ιUpper : iterSubdiv (K.orderedPower n).toComplex r →ₛ
      iterSubdiv (K.orderedPower n).toComplex r') :
    symmetricSCStageBySteps K n r r' ιLower ιMid ιUpper =
      symmetricSCStageWith K n r ((ιLower.comp ιMid).comp ιUpper) := by rfl

private lemma symmetricallyContiguous_snoc {V' W : Type*} [DecidableEq W] {n : ℕ}
    {A : AbstractSimplicialComplex V'} {B : AbstractSimplicialComplex W}
    {act : Equiv.Perm (Fin n) → V' → V'} {φ ψ : Fin n → (A →ₛ B)}
    (hφ : SymmetricallyContiguous act φ) (hcont : ∀ j : Fin n, AreContiguous (φ j) (ψ j))
    (hψeq : ∀ (g : Equiv.Perm (Fin n)) (j : Fin n) (v : V'), ψ (g j) (act g v) = ψ j v) :
    SymmetricallyContiguous act ψ := by
  rw [symmetricallyContiguous_def] at hφ ⊢
  rcases hφ with ⟨_, c, hc, φ_star, chain, hstar, h0, hlast, hstep, hcheq⟩
  have : NeZero c := ⟨hc.ne'⟩
  refine ⟨hψeq, c + 1, Nat.succ_pos c, φ_star, Fin.snoc (α := fun _ ↦ Fin n → (A →ₛ B)) chain ψ,
    hstar, fun j ↦ (congrFun (Fin.snoc_apply_zero _ _) j).trans (h0 j),
    fun j ↦ congrFun (Fin.snoc_last _ _) j, Fin.lastCases (fun j ↦ by
      rw [show (Fin.last c).succ = Fin.last (c + 1) from rfl, Fin.snoc_castSucc, Fin.snoc_last,
        hlast j]; exact hcont j) (fun k j ↦ by
      rw [Fin.snoc_castSucc, show k.castSucc.succ = k.succ.castSucc from Fin.ext rfl,
        Fin.snoc_castSucc]; exact hstep k j),
    Fin.lastCases (fun g j v ↦ by rw [Fin.snoc_last]; exact hψeq g j v)
      (fun k g j v ↦ by rw [Fin.snoc_castSucc]; exact hcheq k g j v)⟩

private lemma symmetricSCStageWith_le_of_areContiguous {V : Type*} [PartialOrder V]
    [DecidableEq V] (K : OrderedSimplicialComplex V) (n r : ℕ)
    {ι₁ ι₂ : iterSubdiv (K.orderedPower n).toComplex r →ₛ (K.orderedPower n).toComplex}
    (hcont : AreContiguous ι₁ ι₂) (hι₂eq : IsEquivariantSimplicialMap (Equiv.Perm (Fin n))
      (iterSubdivAction (isOrderedSimplicialComplexAction_orderedPower K n).toSimplicial r).1
      (permActTuple (X := V) (n := n)) ι₂) :
    symmetricSCStageWith K n r ι₂ ≤ symmetricSCStageWith K n r ι₁ := by
  rw [symmetricSCStageWith_def, symmetricSCStageWith_def]; refine sInf_le_sInf ?_
  rintro k ⟨m, L, hL, hLinv, hk, hcov, hsc⟩
  exact ⟨m, L, hL, hLinv, hk, hcov, fun i ↦ symmetricallyContiguous_snoc (hsc i) (fun j ↦
    (hcont.comp_left (K.orderedPowerProj n j)).comp_right (vertexComplexInclusion _ (hL i)))
    (orderedPowerProj_approx_equivariant K n r (hL i) (hLinv i) hι₂eq)⟩

/-- Independence of $\mathsf{SC}^{\Sigma, r}_n(K)$ from the choice of $\Sigma_n$-equivariant
simplicial approximation $\iota : \mathrm{sd}^r(K^n) \to K^n$ of the identity on $|K|^n$. -/
theorem symmetricSCStageWith_eq_of_isSimplicialApprox {V : Type*} [PartialOrder V] [DecidableEq V]
    (K : OrderedSimplicialComplex V) (n r : ℕ)
    {ι₁ ι₂ : iterSubdiv (K.orderedPower n).toComplex r →ₛ (K.orderedPower n).toComplex}
    (h₁ : IsSimplicialApprox (iterSubdiv (K.orderedPower n).toComplex r)
      (K.orderedPower n).toComplex (iterSubdivRealizationHomeomorph _ r) ι₁)
    (h₂ : IsSimplicialApprox (iterSubdiv (K.orderedPower n).toComplex r)
      (K.orderedPower n).toComplex (iterSubdivRealizationHomeomorph _ r) ι₂)
    (h₁eq : IsEquivariantSimplicialMap (Equiv.Perm (Fin n)) (iterSubdivAction
      (isOrderedSimplicialComplexAction_orderedPower K n).toSimplicial r).1
      (permActTuple (X := V) (n := n)) ι₁)
    (h₂eq : IsEquivariantSimplicialMap (Equiv.Perm (Fin n)) (iterSubdivAction
      (isOrderedSimplicialComplexAction_orderedPower K n).toSimplicial r).1
      (permActTuple (X := V) (n := n)) ι₂) :
    symmetricSCStageWith K n r ι₁ = symmetricSCStageWith K n r ι₂ :=
  let hc := areContiguous_of_isSimplicialApprox h₁ h₂
  le_antisymm (symmetricSCStageWith_le_of_areContiguous K n r hc.symm h₁eq)
    (symmetricSCStageWith_le_of_areContiguous K n r hc h₂eq)

/-- Single-step replacement invariance: replacing a single $\Sigma_n$-equivariant approximation
of the identity $\iota_{\mathrm{sd}^{r'-1}(K^n)}$ at step $r'$ leaves $\mathsf{SC}^{\Sigma, r}_n(K)$
unchanged. -/
theorem symmetricSCStageBySteps_swap_eq {V : Type*} [PartialOrder V] [DecidableEq V]
    (K : OrderedSimplicialComplex V) (n r r' : ℕ)
    (ιLower : iterSubdiv (K.orderedPower n).toComplex (r' - 1) →ₛ (K.orderedPower n).toComplex)
    (ιMid₁ ιMid₂ : iterSubdiv (K.orderedPower n).toComplex r' →ₛ
      iterSubdiv (K.orderedPower n).toComplex (r' - 1))
    (ιUpper : iterSubdiv (K.orderedPower n).toComplex r →ₛ
      iterSubdiv (K.orderedPower n).toComplex r')
    (hMid₁ : IsSimplicialApprox (iterSubdiv (K.orderedPower n).toComplex r')
      (iterSubdiv (K.orderedPower n).toComplex (r' - 1)) ((iterSubdivRealizationHomeomorph
      (K.orderedPower n).toComplex (r' - 1)).symm ∘ iterSubdivRealizationHomeomorph
      (K.orderedPower n).toComplex r') ιMid₁)
    (hMid₂ : IsSimplicialApprox (iterSubdiv (K.orderedPower n).toComplex r')
      (iterSubdiv (K.orderedPower n).toComplex (r' - 1)) ((iterSubdivRealizationHomeomorph
      (K.orderedPower n).toComplex (r' - 1)).symm ∘ iterSubdivRealizationHomeomorph
      (K.orderedPower n).toComplex r') ιMid₂)
    (hLowEq : IsEquivariantSimplicialMap (Equiv.Perm (Fin n)) (iterSubdivAction
      (isOrderedSimplicialComplexAction_orderedPower K n).toSimplicial (r' - 1)).1
      (permActTuple (X := V) (n := n)) ιLower)
    (hMid₁Eq : IsEquivariantSimplicialMap (Equiv.Perm (Fin n)) (iterSubdivAction
      (isOrderedSimplicialComplexAction_orderedPower K n).toSimplicial r').1 (iterSubdivAction
      (isOrderedSimplicialComplexAction_orderedPower K n).toSimplicial (r' - 1)).1 ιMid₁)
    (hMid₂Eq : IsEquivariantSimplicialMap (Equiv.Perm (Fin n)) (iterSubdivAction
      (isOrderedSimplicialComplexAction_orderedPower K n).toSimplicial r').1 (iterSubdivAction
      (isOrderedSimplicialComplexAction_orderedPower K n).toSimplicial (r' - 1)).1 ιMid₂)
    (hUpEq : IsEquivariantSimplicialMap (Equiv.Perm (Fin n)) (iterSubdivAction
      (isOrderedSimplicialComplexAction_orderedPower K n).toSimplicial r).1 (iterSubdivAction
      (isOrderedSimplicialComplexAction_orderedPower K n).toSimplicial r').1 ιUpper) :
    symmetricSCStageBySteps K n r r' ιLower ιMid₁ ιUpper =
      symmetricSCStageBySteps K n r r' ιLower ιMid₂ ιUpper :=
  let hc := ((areContiguous_of_isSimplicialApprox hMid₁ hMid₂).comp_left ιLower).comp_right ιUpper
  le_antisymm (symmetricSCStageWith_le_of_areContiguous K n r hc.symm
      (isEquivariantSimplicialMap_comp (isEquivariantSimplicialMap_comp hLowEq hMid₁Eq) hUpEq))
    (symmetricSCStageWith_le_of_areContiguous K n r hc
      (isEquivariantSimplicialMap_comp (isEquivariantSimplicialMap_comp hLowEq hMid₂Eq) hUpEq))

/-- Unconditional lower bound: for every ordered simplicial complex $K$ (finite or infinite) and
$n, r \ge 0$, $\mathsf{TC}^\Sigma_n(|K|) \le \mathsf{SC}^{\Sigma, r}_n(K)$. -/
theorem symmetricTC_le_symmetricSCStage {V : Type*} [PartialOrder V]
    (K : OrderedSimplicialComplex V) (n r : ℕ) :
    symmetricTC K.toComplex.Realization n ≤ symmetricSCStage K n r := by
  let _ := Classical.decEq V
  rw [symmetricTC_eq_sInf_symmetricallyHomotopic, symmetricSCStage_eq_with,
    symmetricSCStageWith_def]; refine sInf_le_sInf ?_; rintro k ⟨m, L, hL, hLinv, hk, hcov, hsc⟩
  let hact0 := (isOrderedSimplicialComplexAction_orderedPower K n).toSimplicial
  let hactR := iterSubdivAction hact0 r; let S := iterSubdiv (K.orderedPower n).toComplex r
  let U i := powerToSubdiv K n r ⁻¹' S.openSimplicialNeighborhood (L i)
  have hUinv i : IsActionInvariant (permActTuple (X := K.toComplex.Realization) (n := n))
      (U i) := fun g y hy ↦ by
    change powerToSubdiv K n r (permActTuple g y) ∈ S.openSimplicialNeighborhood (L i)
    rw [powerToSubdiv_equivariant]
    exact isActionInvariant_openSimplicialNeighborhood hactR.2 (hLinv i) g _ hy
  refine ⟨m, U, hUinv, hk, fun i ↦ (S.isOpen_openSimplicialNeighborhood (L i)).preimage
    (powerToSubdiv K n r).continuous, eq_univ_of_forall fun y ↦ (by
      let ⟨i, hi⟩ := hcov _ (support_mem S (powerToSubdiv K n r y))
      exact mem_iUnion.mpr ⟨i, S.setOf_support_mem_subset_openSimplicialNeighborhood (L i) hi⟩),
    fun i ↦ ?_⟩
  obtain ⟨_, H₁, hH₁1, hH₁eq⟩ := (symmetricallyHomotopic_def _ _).mp
    (symmetricallyHomotopic_realizationMap_of_symmetricallyContiguous
      (isSimplicialComplexAction_vertexSubAction hactR.2 (hLinv i)) (hsc i))
  obtain ⟨H, hH1, hHeq⟩ := concatWedgeHomotopyOfSubcomplex K n r (hL i) H₁ hH₁1
  exact (symmetricallyHomotopic_def _ _).mpr ⟨fun g j y ↦ by simp, H, fun y j ↦ by
    rw [hH1, subsetProj_apply], hHeq (hLinv i) (hUinv i) (fun g j v ↦ by
      simpa only [← simplicialProj_def] using simplicialProj_equivariant K n r g j v) hH₁eq⟩

/-- Finite ENR lower bound: for a finite ordered simplicial complex $K$,
$\mathsf{TC}^\Sigma_n(|K|) \le \mathsf{SC}^{\Sigma, r}_n(K)$ via the locally compact
$\Sigma_n$-invariant partition characterization. -/
theorem symmetricTC_le_symmetricSCStage_of_finite {V : Type*} [Finite V] [PartialOrder V]
    (K : OrderedSimplicialComplex V) (n r : ℕ) :
    symmetricTC K.toComplex.Realization n ≤ symmetricSCStage K n r := by
  let _ := Classical.decEq V
  rw [symmetricTC_eq_sInf_locallyCompact_symmetricallyHomotopic
    (IsENR.of_finite_realization K.toComplex) n, symmetricSCStage_eq_with, symmetricSCStageWith_def]
  refine sInf_le_sInf ?_; rintro k ⟨m, L, hL, hLinv, hk, hcov, hsc⟩
  let S := iterSubdiv (K.orderedPower n).toComplex r
  let h_r := iterSubdivRealizationHomeomorph (K.orderedPower n).toComplex r
  let Φ := orderedPowerRealizationHomeomorph K n; let Ψ := h_r.trans Φ
  let hact0 := (isOrderedSimplicialComplexAction_orderedPower K n).toSimplicial
  let hactR := iterSubdivAction hact0 r; let F i := Ψ '' {z : S.Realization | z.1.support ∈ L i}
  have hFc i : IsClosed (F i) := Ψ.isClosedMap _ (S.isClosed_setOf_support_mem (hL i))
  have hFinv i : IsActionInvariant (permActTuple (X := K.toComplex.Realization) (n := n))
      (F i) := fun g _ ⟨z, hz, hzx⟩ ↦ hzx ▸ ⟨_, actionSimplicialMap_support_mem hactR.2
    (hLinv i) g hz, orderedPowerHomeomorph_equivariant K n r g z⟩
  let G i := F i \ ⋃ (j : Fin m) (_ : j < i), F j
  have hGinv i : IsActionInvariant (permActTuple (X := K.toComplex.Realization) (n := n))
      (G i) := fun g x hx ↦ ⟨hFinv i g x hx.1, fun hb ↦ hx.2 (by
    obtain ⟨j, hji, hxj⟩ := mem_iUnion₂.mp hb
    exact mem_iUnion₂.mpr ⟨j, hji, inv_permActTuple_self g x ▸ hFinv j g⁻¹ _ hxj⟩)⟩
  have h_fin_K := Set.toFinite K.toComplex.faces
  have : CompactSpace K.toComplex.Realization :=
    K.toComplex.compactSpace_realization_of_finite_faces h_fin_K
  have : T2Space K.toComplex.Realization :=
    (K.toComplex.isClosedEmbedding_realization_coe h_fin_K).isEmbedding.t2Space
  have hGlc i : LocallyCompactSpace (G i) :=
    ((hFc i).isLocallyClosed.inter (isClosed_iUnion_of_finite fun j ↦
      isClosed_iUnion_of_finite fun _ ↦ hFc j).isOpen_compl.isLocallyClosed).locallyCompactSpace
  have hGdisj : Pairwise (Function.onFun Disjoint G) := fun i₁ i₂ hne ↦ Set.disjoint_left.mpr
    fun x h₁ h₂ ↦ (lt_trichotomy i₁ i₂).elim (fun h ↦ h₂.2 (mem_iUnion₂.mpr ⟨i₁, h, h₁.1⟩))
      (fun h ↦ h.elim hne fun h ↦ h₁.2 (mem_iUnion₂.mpr ⟨i₂, h, h₂.1⟩))
  have hGcov : (⋃ i, G i) = Set.univ := eq_univ_of_forall fun y ↦ by
    classical
    obtain ⟨i₀, hi₀⟩ := hcov (Ψ.symm y).1.support (support_mem S (Ψ.symm y))
    have hex : ∃ k : ℕ, ∃ hk : k < m, y ∈ F ⟨k, hk⟩ :=
      ⟨i₀.1, i₀.2, Ψ.symm y, hi₀, Ψ.apply_symm_apply y⟩
    obtain ⟨hlt, hyF⟩ := Nat.find_spec hex
    exact mem_iUnion.mpr ⟨⟨Nat.find hex, hlt⟩, hyF, fun hb ↦
      let ⟨j, hji, hyj⟩ := mem_iUnion₂.mp hb; Nat.find_min hex hji ⟨j.2, hyj⟩⟩
  refine ⟨m, G, hGinv, hk, hGlc, hGdisj, hGcov, fun i ↦ ?_⟩
  let hsub := isSimplicialComplexAction_vertexSubAction hactR.2 (hLinv i)
  obtain ⟨_, H₁, hH₁1, hH₁eq⟩ := (symmetricallyHomotopic_def _ _).mp
    (symmetricallyHomotopic_realizationMap_of_symmetricallyContiguous hsub (hsc i))
  let H₃ := approxToHomeoHomotopy (K.orderedPower n) r
  have hsi (y : G i) : (Ψ.symm y.1).1.support ∈ L i := by
    obtain ⟨_, hz, hzy⟩ := y.2.1; rwa [← hzy, Ψ.symm_apply_apply]
  let ψS : C(G i, S.Realization) := (Ψ.symm : C(_, _)).comp (ContinuousMap.subtypeVal _)
  let e_sub : C(G i, (L i).vertexComplex.Realization) :=
    ⟨fun y ↦ (S.subcomplexPolyhedronHomeomorph (hL i)).symm ⟨ψS y, hsi y⟩,
      (S.subcomplexPolyhedronHomeomorph (hL i)).symm.continuous.comp
        (ψS.continuous.subtype_mk _)⟩
  let piece (j : Fin n) := glueUnit (1 / 2)
    (H₁.comp ((e_sub.comp ContinuousMap.fst).prodMk ((wedgeMkMap n j).comp (clampMap 2 0))))
    ((K.orderedPowerProj n j).realizationMap.comp
      ((H₃ : C(_, _)).comp ((clampMap 2 (-1)).prodMk (ψS.comp ContinuousMap.fst))))
    fun y t ht ↦ by
      simp only [e_sub, ψS, ContinuousMap.comp_apply, ContinuousMap.prod_eval,
        ContinuousMap.fst_apply, ContinuousMap.subtypeVal_apply, ContinuousMap.coe_mk,
        clampMap_apply, wedgeMkMap_apply]
      rw [clampUnit_eq_one (by linarith), clampUnit_eq_zero (by linarith), hH₁1,
        SimplicialMap.realizationMap_comp, ContinuousMap.comp_apply,
        ← subcomplexPolyhedronHomeomorph_apply_val (hL i),
        (S.subcomplexPolyhedronHomeomorph (hL i)).apply_symm_apply, H₃.apply_zero,
        SimplicialMap.realizationMap_comp, ContinuousMap.comp_apply]
  have hp0 (y : G i) (j₁ j₂ : Fin n) : piece j₁ (y, 0) = piece j₂ (y, 0) := by
    dsimp only [piece]; rw [glueUnit_of_le y (by norm_num), glueUnit_of_le y (by norm_num)]
    simp only [ContinuousMap.comp_apply, ContinuousMap.prod_eval, clampMap_apply, wedgeMkMap_apply]
    rw [clampUnit_eq_zero (by norm_num), wedgeMk_zero]
  refine (symmetricallyHomotopic_def _ _).mpr ⟨fun g j y ↦ by simp, wedgeParamLift piece hp0,
    fun y j ↦ ?_, fun g y w ↦ Quotient.inductionOn w fun ⟨t, j⟩ ↦ ?_⟩
  · rw [wedgeParamLift_apply]; dsimp only [piece]; rw [glueUnit_of_gt y (by norm_num)]
    simp only [ContinuousMap.comp_apply, ContinuousMap.prod_eval, ContinuousMap.fst_apply,
      ψS, ContinuousMap.subtypeVal_apply, ContinuousMap.coe_ofClass, clampMap_apply]
    rw [clampUnit_eq_one (by norm_num), H₃.apply_one, subsetProj_apply]
    change (K.orderedPowerProj n j).realizationMap (h_r (h_r.symm (Φ.symm y.1))) = _
    rw [h_r.apply_symm_apply, ← orderedPowerRealizationHomeomorph_apply_proj]
    exact congrFun (Φ.apply_symm_apply y.1) j
  · let gy := subsetPermAct (hGinv i) g y
    change wedgeParamLift piece hp0 (gy, g • wedgeMk n t j) =
      wedgeParamLift piece hp0 (y, wedgeMk n t j)
    rw [perm_smul_wedgeMk, wedgeParamLift_apply, wedgeParamLift_apply]
    have hψs : Ψ.symm gy.1 = (actionSimplicialMap hactR.2 g).realizationMap (Ψ.symm y.1) :=
      Ψ.injective <| by
        rw [Ψ.apply_symm_apply]; dsimp only [Ψ, Homeomorph.trans_apply]
        rw [orderedPowerHomeomorph_equivariant, ← Homeomorph.trans_apply h_r Φ,
          Ψ.apply_symm_apply, subsetPermAct_coe]
    simp only [piece, glueUnit_apply, ContinuousMap.comp_apply, ContinuousMap.prod_eval,
      ContinuousMap.fst_apply, ψS, ContinuousMap.subtypeVal_apply, ContinuousMap.coe_ofClass,
      clampMap_apply, wedgeMkMap_apply]
    split_ifs
    · have hm := actionSimplicialMap_support_mem hactR.2 (hLinv i) g (hsi y)
      let zy : {z : S.Realization // z.1.support ∈ L i} := ⟨Ψ.symm y.1, hsi y⟩
      have he : e_sub gy = (actionSimplicialMap hsub g).realizationMap (e_sub y) := by
        change (S.subcomplexPolyhedronHomeomorph (hL i)).symm ⟨Ψ.symm gy.1, hsi gy⟩ = _
        rw [show (⟨Ψ.symm gy.1, hsi gy⟩ : {z : S.Realization // z.1.support ∈ L i}) =
          ⟨(actionSimplicialMap hactR.2 g).realizationMap zy.1, hm⟩ from Subtype.ext hψs]
        exact subcomplexPolyhedronHomeomorph_symm_equivariant hactR.2 (hL i) (hLinv i) g zy hm
      rw [he, ← perm_smul_wedgeMk]; exact hH₁eq g (e_sub y) _
    · rw [hψs, approxToHomeoHomotopy_equivariant
        (isOrderedSimplicialComplexAction_orderedPower K n) r]
      exact equivariantFamily_realizationMap_action hact0 (K.orderedPowerProj n)
        (fun g j u ↦ by simp) g j _

/-- Monotonicity of symmetric simplicial complexity in the subdivision stage:
$\mathsf{SC}^{\Sigma, r+1}_n(K) \le \mathsf{SC}^{\Sigma, r}_n(K)$. -/
theorem symmetricSCStage_succ_le {V : Type*} [PartialOrder V]
    (K : OrderedSimplicialComplex V) (n r : ℕ) :
    symmetricSCStage K n (r + 1) ≤ symmetricSCStage K n r := by
  let _ := Classical.decEq V
  rw [symmetricSCStage_eq_with, symmetricSCStage_eq_with, symmetricSCStageWith_def,
    symmetricSCStageWith_def]; refine sInf_le_sInf ?_; rintro k ⟨m, L, hL, hLinv, hk, hcov, hsc⟩
  let S := iterSubdiv (K.orderedPower n).toComplex r
  let hact0 := isOrderedSimplicialComplexAction_orderedPower K n
  let L' : Fin m → PreAbstractSimplicialComplex (IterSubdivVertex (K.orderedPower n).toComplex
    (r + 1)) := fun i ↦ S.subdivisionSubcomplex (L i)
  have hL'inv (i : Fin m) (g : Equiv.Perm (Fin n)) ⦃ρ⦄ (hρ : ρ ∈ L' i) :
      ρ.image ((iterSubdivAction hact0.toSimplicial (r + 1)).1 g) ∈ L' i := by
    rw [iterSubdivAction_succ_fst]
    exact subdivisionSubcomplex_invariant (iterSubdivAction hact0.toSimplicial r).2 (hLinv i) g hρ
  refine ⟨m, L', fun i ↦ subdivisionSubcomplex_le S (L i), hL'inv, hk,
    subdivisionSubcomplex_cover S hcov, fun i ↦ ?_⟩
  let χ : (L' i).vertexComplex →ₛ (L i).vertexComplex :=
    subdivSubcomplexApproxRestrict (iterOrderedSubdiv (K.orderedPower n) r) (L i)
  have hχeq : IsEquivariantSimplicialMap (Equiv.Perm (Fin n)) (vertexSubAction (hL'inv i))
      (vertexSubAction (hLinv i)) χ := (isEquivariantSimplicialMap_iff _ _ _ _).mpr fun g v ↦
    Subtype.ext <| by
      have hχv (x : (L' i).vertices) :
          (χ x : IterSubdivVertex (K.orderedPower n).toComplex r) =
            orderedApproxId (iterOrderedSubdiv (K.orderedPower n) r) x.1 :=
        subdivSubcomplexApproxRestrict_coe (iterOrderedSubdiv (K.orderedPower n) r) (L i) x
      rw [hχv, vertexSubAction_coe, vertexSubAction_coe, hχv, iterSubdivAction_succ_fst]
      exact (isEquivariantSimplicialMap_iff _ _ _ _).mp
        (orderedApproxId_equivariant (iterSubdivAction_ordered hact0 r)) g v.1
  have heq (j : Fin n) : ((K.orderedPowerProj n j).comp (iterOrderedApproxId (K.orderedPower n)
      (r + 1))).comp (vertexComplexInclusion _ (subdivisionSubcomplex_le S (L i))) =
      (((K.orderedPowerProj n j).comp (iterOrderedApproxId (K.orderedPower n) r)).comp
        (vertexComplexInclusion S (hL i))).comp χ := DFunLike.ext _ _ fun x ↦ by
    have hv : vertexComplexInclusion (iterSubdiv (K.orderedPower n).toComplex (r + 1))
        (subdivisionSubcomplex_le S (L i)) x = x.1 :=
      vertexComplexInclusion_apply (iterSubdiv (K.orderedPower n).toComplex (r + 1)) _ x
    simp only [SimplicialMap.comp_apply, vertexComplexInclusion_apply,
      OrderedSimplicialComplex.orderedPowerProj_apply, iterOrderedApproxId_succ_apply]
    rw [hv]
    exact congrArg (fun u ↦ iterOrderedApproxId (K.orderedPower n) r u j)
      (subdivSubcomplexApproxRestrict_coe (iterOrderedSubdiv (K.orderedPower n) r) (L i) x).symm
  simp_rw [heq]; exact (hsc i).comp_right χ hχeq

/-- The **$n$-th symmetric simplicial complexity**
$\mathsf{SC}^\Sigma_n(K) := \min_{r \ge 0} \mathsf{SC}^{\Sigma, r}_n(K)$. -/
noncomputable def symmetricSC {V : Type*} [PartialOrder V] (K : OrderedSimplicialComplex V)
    (n : ℕ) : ℕ∞ := ⨅ r : ℕ, symmetricSCStage K n r

theorem symmetricSC_def {V : Type*} [PartialOrder V] (K : OrderedSimplicialComplex V) (n : ℕ) :
    symmetricSC K n = ⨅ r : ℕ, symmetricSCStage K n r := by rfl

/-- Stage upper bound $\mathsf{SC}^\Sigma_n(K) \le \mathsf{SC}^{\Sigma, r}_n(K)$. -/
theorem symmetricSC_le_stage {V : Type*} [PartialOrder V] (K : OrderedSimplicialComplex V)
    (n r : ℕ) : symmetricSC K n ≤ symmetricSCStage K n r := iInf_le _ r

/-- Unconditional lower bound $\mathsf{TC}^\Sigma_n(|K|) \le \mathsf{SC}^\Sigma_n(K)$. -/
theorem symmetricTC_le_symmetricSC {V : Type*} [PartialOrder V] (K : OrderedSimplicialComplex V)
    (n : ℕ) : symmetricTC K.toComplex.Realization n ≤ symmetricSC K n :=
  le_iInf fun r ↦ symmetricTC_le_symmetricSCStage K n r

/-- Non-symmetric comparison $\mathsf{SC}^r_n(K) \le \mathsf{SC}^{\Sigma, r}_n(K)$. -/
theorem simplicialComplexityStage_le_symmetricSCStage {V : Type*} [PartialOrder V]
    (K : OrderedSimplicialComplex V) (n r : ℕ) :
    simplicialComplexityStage K n r ≤ symmetricSCStage K n r := by
  let _ := Classical.decEq V
  rw [simplicialComplexityStage_eq_sInf, symmetricSCStage_eq_with, symmetricSCStageWith_def]
  refine sInf_le_sInf ?_; rintro k ⟨m, L, hL, _, hk, hcov, hsc⟩
  refine ⟨m, L, hL, hk, hcov, fun i j₁ j₂ ↦ ?_⟩
  rcases (symmetricallyContiguous_def _ _).mp (hsc i) with
    ⟨_, c, hc, φ_star, chain, _, h0, hlast, hstep, _⟩
  have hr j : SameContiguityClass φ_star ((simplicialProj K n r j).comp
      (vertexComplexInclusion _ (hL i))) := sameContiguityClass_iff_exists_cContiguous.mpr
    ⟨c, (cContiguous_def _ _ _).mpr ⟨hc, fun l ↦ chain l j, h0 j,
      by rw [simplicialProj_def]; exact hlast j, fun l ↦ hstep l j⟩⟩
  exact (hr j₁).symm.trans (hr j₂)

/-- Non-symmetric comparison $\mathsf{SC}_n(K) \le \mathsf{SC}^\Sigma_n(K)$. -/
theorem simplicialComplexity_le_symmetricSC {V : Type*} [PartialOrder V]
    (K : OrderedSimplicialComplex V) (n : ℕ) : simplicialComplexity K n ≤ symmetricSC K n := by
  rw [simplicialComplexity_def, symmetricSC_def]
  exact iInf_mono fun r ↦ simplicialComplexityStage_le_symmetricSCStage K n r

/-- For a nonempty ordered simplicial complex $K$, every stage satisfies
$\mathsf{SC}^{\Sigma, r}_n(K) \ge 1$. -/
theorem one_le_symmetricSCStage {V : Type*} [PartialOrder V] [Nonempty V]
    (K : OrderedSimplicialComplex V) (n r : ℕ) :
    1 ≤ symmetricSCStage K n r :=
  (one_le_simplicialComplexityStage K n r).trans
    (simplicialComplexityStage_le_symmetricSCStage K n r)

/-- For any finite ordered simplicial complex $K$ and $n > 0$,
$\mathsf{SC}^\Sigma_n(K) = \mathsf{TC}^\Sigma_n(|K|)$. -/
theorem symmetricSC_eq_symmetricTC {V : Type*} [Finite V] [PartialOrder V]
    (K : OrderedSimplicialComplex V) {n : ℕ} (hn : 0 < n) :
    symmetricSC K n = symmetricTC K.toComplex.Realization n := by
  let _ := Classical.decEq V
  apply le_antisymm _ (symmetricTC_le_symmetricSC K n)
  rw [symmetricTC_eq_sInf_symmetricallyHomotopic]; refine le_sInf ?_
  rintro k ⟨m, U, hUinv, rfl, hUopen, hUcov, hUsym⟩
  obtain ⟨r, hMcov⟩ := exists_subordSubcomplex_cover K U hUopen hUcov
  let KO := K.orderedPower n; let hact0 := isOrderedSimplicialComplexAction_orderedPower K n
  let hactR := iterSubdivAction hact0.toSimplicial r
  let M i := subordSubcomplex K n r (U i); have hM i := subordSubcomplex_le K n r (U i)
  have hMinv i := subordSubcomplex_invariant K n r (hUinv i)
  let incl i := subordinateIncl K n r (U i)
  have hincl (i : Fin m) (g : Equiv.Perm (Fin n)) (x : (M i).vertexComplex.Realization) :
      incl i ((actionSimplicialMap (isSimplicialComplexAction_vertexSubAction hactR.2
        (hMinv i)) g).realizationMap x) = subsetPermAct (hUinv i) g (incl i x) :=
    subordinateIncl_equivariant K n r (hUinv i) g x
  have hf_sym (i : Fin m) : SymmetricallyHomotopic (fun g x ↦ (actionSimplicialMap
      (isSimplicialComplexAction_vertexSubAction hactR.2 (hMinv i)) g).realizationMap x)
      (fun j : Fin n ↦ (subsetProj (U i) j).comp (incl i)) := by
    obtain ⟨_, HU, hHU1, hHUeq⟩ := (symmetricallyHomotopic_def _ _).mp (hUsym i)
    exact (symmetricallyHomotopic_def _ _).mpr ⟨fun g j x ↦ by simp [hincl],
      HU.comp ((incl i).prodMap (ContinuousMap.id _)), fun x j ↦ hHU1 (incl i x) j,
      fun g x w ↦ by simpa [ContinuousMap.comp_apply, hincl] using hHUeq g (incl i x) w⟩
  choose r₀ φ_raw hφ_approx hφ_sc using fun i : Fin m ↦
    have _ : Finite (M i).vertices := @Subtype.finite _ (finite_iterSubdivVertex KO.toComplex r) _
    exists_iterSubdiv_symmetricallyContiguous_of_symmetricallyHomotopic hn (M i).vertexComplex
      K.toComplex (isSimplicialComplexAction_vertexSubAction hactR.2 (hMinv i))
      (fun j ↦ (subsetProj (U i) j).comp (incl i)) (hf_sym i)
  let R₀ : ℕ := Finset.univ.sup r₀
  refine (symmetricSC_le_stage K n (r + R₀)).trans ?_
  rw [symmetricSCStage_eq_with, symmetricSCStageWith_def]
  refine sInf_le ⟨m, fun i ↦ subdivLift KO.toComplex r (M i) R₀,
    fun i ↦ subdivLift_le KO.toComplex r (hM i) R₀,
    fun i ↦ subdivLift_invariant KO.toComplex r hact0.toSimplicial (hMinv i) R₀, rfl,
    subdivLift_cover KO.toComplex r hMcov R₀, fun i ↦ ?_⟩
  have hd : r₀ i + (R₀ - r₀ i) = R₀ := Nat.add_sub_of_le (Finset.le_sup (Finset.mem_univ i))
  obtain ⟨rest, hresteq, hcont⟩ := exists_liftedCoverRestrict K n r (hM i) hd (φ_raw i)
    fun j ↦ isSimplicialApprox_subordinateIncl_proj K n r (r₀ i) (U i) (hφ_approx i j)
  exact symmetricallyContiguous_snoc ((hφ_sc i).comp_right rest (hresteq (hMinv i))) hcont
    fun g j v ↦ orderedPowerProj_approx_equivariant K n (r + R₀) (subdivLift_le KO.toComplex r
      (hM i) R₀) (subdivLift_invariant KO.toComplex r hact0.toSimplicial (hMinv i) R₀)
      (iterOrderedApproxId_equivariant hact0 (r + R₀)) g j v

/-- Linear-order convenience form: for any finite abstract simplicial complex $K$ with a linear
order on its vertices and any $n > 0$,
$\mathsf{SC}^\Sigma_n(\mathrm{ofLinearOrder}(K)) = \mathsf{TC}^\Sigma_n(|K|)$. -/
theorem symmetricSC_ofLinearOrder_eq_symmetricTC {V : Type*} [Finite V] [LinearOrder V]
    (K : AbstractSimplicialComplex V) {n : ℕ} (hn : 0 < n) :
    symmetricSC (OrderedSimplicialComplex.ofLinearOrder K) n = symmetricTC K.Realization n := by
  have h := symmetricSC_eq_symmetricTC (OrderedSimplicialComplex.ofLinearOrder K) hn
  rwa [OrderedSimplicialComplex.ofLinearOrder_toComplex] at h

end SymmetricSC

end Papers.arxiv_2104_03038
