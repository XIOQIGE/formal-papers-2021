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

public import Papers.arxiv_2104_03038.SimplicialSubdivision

import TauCeti.Order.Chain

/-!
# Piecewise Realization Homotopies and Non-Symmetric Simplicial Complexity

This module builds equivariant piecewise wedge homotopies on subdivision open neighborhoods
(supporting both the non-symmetric and symmetric lower bounds) and formalizes non-symmetric
higher simplicial complexity $\mathsf{SC}_n(K)$ from Subsection 3.11 of Amit Kumar Paul and Debasis
Sen, *Simplicial and combinatorial versions of higher symmetric topological complexity*
(`arXiv:2104.03038v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2104_03038.approxToHomeoHomotopy`,
  `Papers.arxiv_2104_03038.powerToSubdiv`,
  `Papers.arxiv_2104_03038.concatWedgeHomotopyOfSubcomplex`: equivariant homotopy from
  `iterOrderedApproxId` to `iterSubdivRealizationHomeomorph` and piecewise concatenation of wedge
  homotopies on `openSimplicialNeighborhood`.
- `Papers.arxiv_2104_03038.simplicialProj`,
  `Papers.arxiv_2104_03038.simplicialComplexityStage`,
  `Papers.arxiv_2104_03038.simplicialComplexity`: $r$-th stage and stabilized non-symmetric
  simplicial complexity $\mathsf{SC}_n(K)$.
- `Papers.arxiv_2104_03038.simplicialComplexity_eq_topologicalComplexity`: equality
  $\mathsf{SC}_n(K) = \mathsf{TC}_n(|K|)$ for finite ordered simplicial complexes (Theorem 3.12).

## Source correspondence

- `main.tex` (`arXiv:2104.03038v1`), Subsection 3.11 (Paul 2019,
  Theorem 3.12) and Lemma 3.16 piecewise homotopy construction.
-/

public section

open Set Finset Topology Filter TauCeti TauCeti.SetLike
open AbstractSimplicialComplex PreAbstractSimplicialComplex
open TauCeti.PreAbstractSimplicialComplex.SimplicialMap (support_realizationMap)

namespace Papers.arxiv_2104_03038

local notation:25 K:26 " →ₛ " L:25 => PreAbstractSimplicialComplex.SimplicialMap
  (AbstractSimplicialComplex.toPreAbstractSimplicialComplex K)
  (AbstractSimplicialComplex.toPreAbstractSimplicialComplex L)
local notation "sd(" K ")" => TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
  (AbstractSimplicialComplex.toPreAbstractSimplicialComplex K)
local notation "𝒳(" K ")" => TauCeti.SetLike.Face
  (AbstractSimplicialComplex.toPreAbstractSimplicialComplex K)

/-! ### 1. Piecewise Homotopies and Unconditional Realization Homotopy Bridge -/

section PiecewiseHomotopy

/-- Clamp a real parameter to the unit interval $[0, 1]$. -/
def clampUnit (t : ℝ) : unitInterval :=
  ⟨max 0 (min 1 t), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩

theorem continuous_clampUnit : Continuous clampUnit :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

theorem clampUnit_eq_zero {x : ℝ} (hx : x ≤ 0) : clampUnit x = 0 := by
  ext; simp [clampUnit, hx]

theorem clampUnit_eq_one {x : ℝ} (hx : 1 ≤ x) : clampUnit x = 1 := by
  ext; simp [clampUnit, hx]

/-- Affine clamped parameter map $(z, t) \mapsto \mathrm{clamp}(a t + b)$ into $[0, 1]$. -/
noncomputable def clampMap {Z : Type*} [TopologicalSpace Z] (a b : ℝ) :
    C(Z × unitInterval, unitInterval) :=
  ⟨fun p ↦ clampUnit (a * p.2 + b), continuous_clampUnit.comp
    ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).add continuous_const)⟩

@[simp] theorem clampMap_apply {Z : Type*} [TopologicalSpace Z] (a b : ℝ) (p : Z × unitInterval) :
    clampMap a b p = clampUnit (a * p.2 + b) := by rfl

/-- Continuous $j$-th branch inclusion $[0, 1] \to I_n$. -/
noncomputable def wedgeMkMap (n : ℕ) (j : Fin n) : C(unitInterval, WedgeIntervals n) :=
  ⟨fun t ↦ wedgeMk n t j, continuous_wedgeMk n j⟩

@[simp] theorem wedgeMkMap_apply (n : ℕ) (j : Fin n) (t : unitInterval) :
    wedgeMkMap n j t = wedgeMk n t j := by rfl

/-- Glue two continuous homotopies on $Z \times [0, 1]$ along the threshold $t = a$. -/
noncomputable def glueUnit {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    (a : ℝ) (f₁ f₂ : C(Z × unitInterval, Y))
    (hm : ∀ (z : Z) (t : unitInterval), (t : ℝ) = a → f₁ (z, t) = f₂ (z, t)) :
    C(Z × unitInterval, Y) :=
  ⟨fun p ↦ if (p.2 : ℝ) ≤ a then f₁ p else f₂ p, Continuous.if (fun p hp ↦ hm p.1 p.2 <|
    le_antisymm ((isClosed_le (continuous_subtype_val.comp continuous_snd)
      continuous_const).closure_subset hp.1) (not_lt.mp fun hlt ↦ hp.2 <| mem_interior.mpr ⟨_,
      fun _ ↦ le_of_lt, isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const,
      hlt⟩)) f₁.continuous f₂.continuous⟩

theorem glueUnit_apply {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y] (a : ℝ)
    (f₁ f₂ : C(Z × unitInterval, Y))
    (hm : ∀ (z : Z) (t : unitInterval), (t : ℝ) = a → f₁ (z, t) = f₂ (z, t))
    (z : Z) (t : unitInterval) :
    glueUnit a f₁ f₂ hm (z, t) = if (t : ℝ) ≤ a then f₁ (z, t) else f₂ (z, t) := by rfl

theorem glueUnit_of_le {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y] {a : ℝ}
    {f₁ f₂ : C(Z × unitInterval, Y)}
    {hm : ∀ (z : Z) (t : unitInterval), (t : ℝ) = a → f₁ (z, t) = f₂ (z, t)}
    (z : Z) {t : unitInterval} (ht : (t : ℝ) ≤ a) :
    glueUnit a f₁ f₂ hm (z, t) = f₁ (z, t) := ite_eq_left_iff.mpr fun h ↦ absurd ht h

theorem glueUnit_of_gt {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y] {a : ℝ}
    {f₁ f₂ : C(Z × unitInterval, Y)}
    {hm : ∀ (z : Z) (t : unitInterval), (t : ℝ) = a → f₁ (z, t) = f₂ (z, t)}
    (z : Z) {t : unitInterval} (ht : a < (t : ℝ)) :
    glueUnit a f₁ f₂ hm (z, t) = f₂ (z, t) := ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht)

private lemma exists_face_iterSubdivRealizationHomeomorph_support_subset {V : Type*}
    (K : AbstractSimplicialComplex V) : ∀ (r : ℕ) (σ : 𝒳(iterSubdiv K r)), ∃ τ : 𝒳(K),
      ∀ x : (iterSubdiv K r).Realization, x.1.support ⊆ σ.1 →
        (iterSubdivRealizationHomeomorph K r x).1.support ⊆ τ.1
  | 0, σ => ⟨σ, fun x hx ↦ by
      let x' : K.Realization := x; change x'.1.support ⊆ σ.1 at hx
      rwa [iterSubdivRealizationHomeomorph_zero K x']⟩
  | r + 1, σ => by
      classical
      have hσ := TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp σ.2
      obtain ⟨σmax, _, hσmax⟩ := hσ.2.exists_isGreatest σ.1.finite_toSet hσ.1
      obtain ⟨τ, hτ⟩ := exists_face_iterSubdivRealizationHomeomorph_support_subset K r σmax
      refine ⟨τ, fun x hx ↦ ?_⟩; let x' : sd(iterSubdiv K r).Realization := x
      have hxs := TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp
        (support_mem (iterSubdiv K (r + 1)) x)
      obtain ⟨ρmax, hρm, hρ⟩ := hxs.2.exists_isGreatest x.1.support.finite_toSet hxs.1
      have hsupp : (barycentricSubdivisionRealizationHomeomorph (iterSubdiv K r) x').1.support =
          ρmax.1 := barycentricSubdivisionRealizationHomeomorph_apply _ _ ▸
        barycentricSubdivisionRealizationMap_val _ _ ▸
        support_barycentricSubdivisionLinearMap_eq_greatest _ (Realization.nonneg _ x') hρm hρ
      rw [iterSubdivRealizationHomeomorph_succ]; exact hτ _ (hsupp ▸ hσmax (hx hρm))

/-- Straight-line homotopy in $|M|$ from `|(iterOrderedApproxId M r)|` to
`iterSubdivRealizationHomeomorph M.toComplex r`. -/
noncomputable def approxToHomeoHomotopy {W : Type*} [PartialOrder W] [DecidableEq W]
    (M : OrderedSimplicialComplex W) (r : ℕ) : (iterOrderedApproxId M r).realizationMap.Homotopy
      (iterSubdivRealizationHomeomorph M.toComplex r : C(_, _)) :=
  let S := iterSubdiv M.toComplex r; let ι := iterOrderedApproxId M r
  let h_r : C(S.Realization, M.toComplex.Realization) :=
    iterSubdivRealizationHomeomorph M.toComplex r
  homotopyOfFaces S (fun σ ↦
    let hτ := exists_face_iterSubdivRealizationHomeomorph_support_subset M.toComplex r σ
    let τ := hτ.choose
    { toFun := fun p ↦ faceInclusion M.toComplex τ ⟨AffineMap.lineMap
        (ι.realizationMap (faceInclusion S σ p.2)).1 (h_r (faceInclusion S σ p.2)).1 (p.1 : ℝ),
        by
          have hm (z : M.toComplex.Realization) (hz : z.1.support ⊆ τ.1) : z.1 ∈ convexHull ℝ
              ((fun v ↦ Finsupp.single v (1 : ℝ)) '' (τ.1 : Set W)) := by
            simpa only [Finset.coe_image] using (mem_standardSimplex_iff (σ := τ.1)).mpr
              ⟨Realization.nonneg _ _, Realization.sum_eq_one _ _, hz⟩
          have hsub2 : (h_r (faceInclusion S σ p.2)).1.support ⊆ τ.1 := hτ.choose_spec _
            (by simpa only [faceInclusion_val] using StandardSimplex.support_subset p.2)
          convert (convex_convexHull ℝ _).lineMap_mem (hm _ ((
            support_realizationMap_subset_of_isSimplicialApprox
              (isSimplicialApprox_iterOrderedApproxId M r) _).trans hsub2)) (hm _ hsub2) p.1.2
            using 2
          exact @Finset.coe_image W (W →₀ ℝ) (@Finsupp.instDecidableEq W ℝ _ (Classical.decEq W) _)
            _ τ.1⟩
      continuous_toFun := (continuous_faceInclusion M.toComplex τ).comp <|
        continuous_induced_rng.mpr (continuous_pi fun w ↦
          let ht := continuous_subtype_val.comp continuous_fst
          let ev (φ : C(S.Realization, M.toComplex.Realization)) := (continuous_apply w).comp
            ((continuous_realization_coe M.toComplex).comp (φ.continuous.comp
              ((continuous_faceInclusion S σ).comp continuous_snd)))
          (((continuous_const.sub ht).mul (ev ι.realizationMap)).add (ht.mul (ev h_r))).congr
            fun _ ↦ by simp only [AffineMap.lineMap_apply_module]; rfl)
      map_zero_left := fun _ ↦ Subtype.ext <| by
        rw [faceInclusion_val]; exact AffineMap.lineMap_apply_zero _ _
      map_one_left := fun _ ↦ Subtype.ext <| by
        rw [faceInclusion_val]; exact AffineMap.lineMap_apply_one _ _ })
    (fun _ _ _ _ hxy _ ↦ Subtype.ext <| by
      have hval : faceInclusion S _ _ = faceInclusion S _ _ :=
        Subtype.ext (by simpa only [faceInclusion_val] using congrArg Subtype.val hxy)
      change (faceInclusion M.toComplex _ _ : W →₀ ℝ) = (faceInclusion M.toComplex _ _ : W →₀ ℝ)
      simp only [faceInclusion_val, hval])

/-- Explicit barycentric coordinate formula for `approxToHomeoHomotopy`. -/
theorem approxToHomeoHomotopy_val {W : Type*} [PartialOrder W] [DecidableEq W]
    (M : OrderedSimplicialComplex W) (r : ℕ) (t : unitInterval)
    (x : (iterSubdiv M.toComplex r).Realization) :
    ((approxToHomeoHomotopy M r (t, x) : M.toComplex.Realization) : W →₀ ℝ) =
      AffineMap.lineMap ((iterOrderedApproxId M r).realizationMap x).1
        (iterSubdivRealizationHomeomorph M.toComplex r x).1 (t : ℝ) := by
  let S := iterSubdiv M.toComplex r
  let x₀ : StandardSimplex (S.carrier x).1 := ⟨x.1, S.mem_convexHull_carrier x⟩
  have hx₀ : S.faceInclusion (S.carrier x) x₀ = x := Subtype.ext (faceInclusion_val S _ x₀)
  rw [show approxToHomeoHomotopy M r (t, x) = approxToHomeoHomotopy M r (t, S.faceInclusion _ x₀)
    from congrArg (fun z ↦ approxToHomeoHomotopy M r (t, z)) hx₀.symm,
    approxToHomeoHomotopy, homotopyOfFaces_apply_faceInclusion]
  change (M.toComplex.faceInclusion _ _).1 = _; rw [faceInclusion_val]; dsimp only; rw [hx₀]; rfl

/-- Equivariance of `approxToHomeoHomotopy` under an ordered simplicial group action. -/
theorem approxToHomeoHomotopy_equivariant {G W : Type*} [Group G] [PartialOrder W]
    [DecidableEq W] {act : G → W → W} {M : OrderedSimplicialComplex W}
    (hact : IsOrderedSimplicialComplexAction G act M) (r : ℕ) (g : G) (t : unitInterval)
    (x : (iterSubdiv M.toComplex r).Realization) :
    approxToHomeoHomotopy M r (t, (actionSimplicialMap
        (iterSubdivAction hact.toSimplicial r).2 g).realizationMap x) =
      (actionSimplicialMap hact.toSimplicial g).realizationMap
        (approxToHomeoHomotopy M r (t, x)) :=
  Subtype.ext <| by
    have hact_eq : ⇑(actionSimplicialMap hact.toSimplicial g) = act g :=
      funext fun v ↦ actionSimplicialMap_apply hact.toSimplicial g v
    have hι : (iterOrderedApproxId M r).realizationMap ((actionSimplicialMap
        (iterSubdivAction hact.toSimplicial r).2 g).realizationMap x) =
        (actionSimplicialMap hact.toSimplicial g).realizationMap
          ((iterOrderedApproxId M r).realizationMap x) := by
      rw [← ContinuousMap.comp_apply, ← SimplicialMap.realizationMap_comp,
        ← ContinuousMap.comp_apply, ← SimplicialMap.realizationMap_comp]
      refine congrArg (fun φ : iterSubdiv M.toComplex r →ₛ M.toComplex ↦ φ.realizationMap x)
        (DFunLike.ext _ _ fun v ↦ ?_)
      simpa [actionSimplicialMap_apply] using
        (isEquivariantSimplicialMap_iff _ _ _ _).mp (iterOrderedApproxId_equivariant hact r) g v
    rw [approxToHomeoHomotopy_val,
      SimplicialMap.realizationMap_val (f := actionSimplicialMap hact.toSimplicial g),
      approxToHomeoHomotopy_val, AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module,
      hact_eq, Finsupp.mapDomain_add, Finsupp.mapDomain_smul, Finsupp.mapDomain_smul, hι,
      iterSubdivRealizationHomeomorph_actionSimplicialMap]
    simp only [SimplicialMap.realizationMap_val, hact_eq]

/-- Equivariance of realizations of an equivariant family of simplicial maps `Fin n → (A →ₛ B)`. -/
theorem equivariantFamily_realizationMap_action {V' W : Type*} [DecidableEq V']
    [DecidableEq W] {n : ℕ} {act : Equiv.Perm (Fin n) → V' → V'}
    {A : AbstractSimplicialComplex V'} {B : AbstractSimplicialComplex W}
    (hact : IsSimplicialComplexAction (Equiv.Perm (Fin n)) act A) (φ : Fin n → (A →ₛ B))
    (hφ : ∀ g j v, φ (g j) (act g v) = φ j v) (g : Equiv.Perm (Fin n)) (j : Fin n)
    (x : A.Realization) :
    (φ (g j)).realizationMap ((actionSimplicialMap hact g).realizationMap x) =
      (φ j).realizationMap x := by
  rw [← ContinuousMap.comp_apply, ← SimplicialMap.realizationMap_comp]
  exact congrArg (fun ψ : A →ₛ B ↦ ψ.realizationMap x) <| DFunLike.ext _ _ fun v ↦ by
    rw [SimplicialMap.comp_apply, actionSimplicialMap_apply, hφ]

/-- Continuous equivariant splitting $|K|^n \to |\mathrm{sd}^r(K^n)|$ combining
`orderedPowerSplitMap` and `iterSubdivRealizationHomeomorph`. -/
noncomputable def powerToSubdiv {V : Type*} [PartialOrder V]
    (K : OrderedSimplicialComplex V) (n r : ℕ) :
    C(Fin n → K.toComplex.Realization, (iterSubdiv (K.orderedPower n).toComplex r).Realization) :=
  ((iterSubdivRealizationHomeomorph (K.orderedPower n).toComplex r).symm : C(_, _)).comp
    (orderedPowerSplitMap K n)

/-- Equivariance of `powerToSubdiv` with respect to `permActTuple` and `iterSubdivAction`. -/
theorem powerToSubdiv_equivariant {V : Type*} [PartialOrder V] [DecidableEq V]
    (K : OrderedSimplicialComplex V) (n r : ℕ) (g : Equiv.Perm (Fin n))
    (y : Fin n → K.toComplex.Realization) :
    powerToSubdiv K n r (permActTuple g y) = (actionSimplicialMap (iterSubdivAction
      (isOrderedSimplicialComplexAction_orderedPower K n).toSimplicial r).2 g).realizationMap
      (powerToSubdiv K n r y) := by
  dsimp [powerToSubdiv]; rw [orderedPowerSplitMap_equivariant]
  apply (iterSubdivRealizationHomeomorph (K.orderedPower n).toComplex r).injective
  rw [Homeomorph.apply_symm_apply, iterSubdivRealizationHomeomorph_actionSimplicialMap,
    Homeomorph.apply_symm_apply]

/-- Concatenate a wedge homotopy on `|L|` with the simplicial neighborhood deformation, the
`approxToHomeoHomotopy` bridge, and `straightLineOrderedPowerSplitMap` over the preimage open set
`powerToSubdiv K n r ⁻¹' S.openSimplicialNeighborhood L`. -/
noncomputable def concatWedgeHomotopyOfSubcomplex {V : Type*} [PartialOrder V]
    [DecidableEq V] (K : OrderedSimplicialComplex V) (n r : ℕ)
    {L : PreAbstractSimplicialComplex (IterSubdivVertex (K.orderedPower n).toComplex r)}
    (hL : L ≤ (iterSubdiv (K.orderedPower n).toComplex r).toPreAbstractSimplicialComplex)
    (H₁ : C(L.vertexComplex.Realization × WedgeIntervals n, K.toComplex.Realization))
    (hH₁ : ∀ (x : L.vertexComplex.Realization) (j : Fin n), H₁ (x, wedgeMk n 1 j) =
      (((K.orderedPowerProj n j).comp (iterOrderedApproxId (K.orderedPower n) r)).comp
        (vertexComplexInclusion _ hL)).realizationMap x) :
    let S := iterSubdiv (K.orderedPower n).toComplex r
    let hactR := iterSubdivAction (isOrderedSimplicialComplexAction_orderedPower K n).toSimplicial r
    let U : Set (Fin n → K.toComplex.Realization) :=
      powerToSubdiv K n r ⁻¹' S.openSimplicialNeighborhood L
    { H : C(U × WedgeIntervals n, K.toComplex.Realization) //
      (∀ (y : U) (j : Fin n), H (y, wedgeMk n 1 j) = y.1 j) ∧
      ∀ (hLinv : ∀ (g : Equiv.Perm (Fin n)) ⦃σ⦄, σ ∈ L → σ.image (hactR.1 g) ∈ L)
        (hUinv : IsActionInvariant (permActTuple (X := K.toComplex.Realization) (n := n)) U),
        (∀ (g : Equiv.Perm (Fin n)) (j : Fin n) (v : IterSubdivVertex _ r),
          ((K.orderedPowerProj n (g j)).comp (iterOrderedApproxId (K.orderedPower n) r))
            (hactR.1 g v) =
          ((K.orderedPowerProj n j).comp (iterOrderedApproxId (K.orderedPower n) r)) v) →
        (∀ (g : Equiv.Perm (Fin n)) (x : L.vertexComplex.Realization) (w : WedgeIntervals n),
          H₁ ((actionSimplicialMap (isSimplicialComplexAction_vertexSubAction hactR.2 hLinv)
            g).realizationMap x, g • w) = H₁ (x, w)) →
        ∀ (g : Equiv.Perm (Fin n)) (y : U) (w : WedgeIntervals n),
          H (subsetPermAct hUinv g y, g • w) = H (y, w) } := by
  intro S hactR U; let hact0 := (isOrderedSimplicialComplexAction_orderedPower K n).toSimplicial
  let toSubdiv := powerToSubdiv K n r; let H₃ := approxToHomeoHomotopy (K.orderedPower n) r
  let ret := S.openSimplicialNeighborhoodRetraction L
  let defm := S.openSimplicialNeighborhoodDeformation L
  let pFam (j : Fin n) := (K.orderedPowerProj n j).comp (iterOrderedApproxId (K.orderedPower n) r)
  let hy : C(U × unitInterval, Fin n → K.toComplex.Realization) :=
    ⟨fun p ↦ p.1.1, continuous_subtype_val.comp continuous_fst⟩
  let hto : C(U × unitInterval, S.openSimplicialNeighborhood L) :=
    ⟨fun p ↦ ⟨toSubdiv p.1.1, p.1.2⟩, (toSubdiv.continuous.comp hy.continuous).subtype_mk _⟩
  let defmMap : C(unitInterval × S.openSimplicialNeighborhood L, S.Realization) :=
    ⟨fun p ↦ (defm p).1, continuous_subtype_val.comp defm.continuous⟩
  let sl (j : Fin n) : C(unitInterval × (Fin n → K.toComplex.Realization), _) :=
    ⟨straightLineOrderedPowerSplitMap K n j, continuous_straightLine_orderedPowerSplitMap K n j⟩
  let seg1 (j : Fin n) := H₁.comp (((((S.subcomplexPolyhedronHomeomorph hL).symm : C(_, _)).comp
    ret).comp hto).prodMk ((wedgeMkMap n j).comp (clampMap 4 0)))
  let seg2 (j : Fin n) := (pFam j).realizationMap.comp
    (defmMap.comp ((clampMap (-4) 2).prodMk hto))
  let seg3 (j : Fin n) := (K.orderedPowerProj n j).realizationMap.comp
    ((H₃ : C(_, _)).comp ((clampMap 4 (-2)).prodMk (toSubdiv.comp hy)))
  let seg4 (j : Fin n) := (sl j).comp ((clampMap 4 (-3)).prodMk hy)
  let seg12 (j : Fin n) := glueUnit (1 / 4) (seg1 j) (seg2 j) fun y t ht ↦ by
    simp only [seg1, seg2, defmMap, hto, ContinuousMap.comp_apply, ContinuousMap.prod_eval,
      ContinuousMap.coe_mk, clampMap_apply, wedgeMkMap_apply]
    rw [clampUnit_eq_one (by linarith), clampUnit_eq_one (by linarith), hH₁,
      SimplicialMap.realizationMap_comp, ContinuousMap.comp_apply,
      ← subcomplexPolyhedronHomeomorph_apply_val hL,
      (S.subcomplexPolyhedronHomeomorph hL).apply_symm_apply]
    exact congrArg (pFam j).realizationMap (congrArg Subtype.val
      (defm.apply_one ⟨toSubdiv y.1, y.2⟩).symm)
  let seg34 (j : Fin n) := glueUnit (3 / 4) (seg3 j) (seg4 j) fun y t ht ↦ by
    simp only [seg3, seg4, hy, sl, ContinuousMap.comp_apply, ContinuousMap.prod_eval,
      ContinuousMap.coe_mk, clampMap_apply]
    rw [clampUnit_eq_one (by linarith), clampUnit_eq_zero (by linarith), H₃.apply_one]
    change (K.orderedPowerProj n j).realizationMap ((iterSubdivRealizationHomeomorph
      (K.orderedPower n).toComplex r) ((iterSubdivRealizationHomeomorph (K.orderedPower
      n).toComplex r).symm (orderedPowerSplitMap K n y.1))) = _
    rw [Homeomorph.apply_symm_apply, ← straightLineOrderedPowerSplitMap_zero_proj]
  let piece (j : Fin n) := glueUnit (1 / 2) (seg12 j) (seg34 j) fun y t ht ↦ by
    rw [glueUnit_of_gt y (by linarith), glueUnit_of_le y (by linarith)]
    simp only [seg2, seg3, defmMap, hto, hy, ContinuousMap.comp_apply, ContinuousMap.prod_eval,
      ContinuousMap.coe_mk, clampMap_apply]
    rw [clampUnit_eq_zero (by linarith), clampUnit_eq_zero (by linarith),
      SimplicialMap.realizationMap_comp, ContinuousMap.comp_apply, show (defm (0, ⟨toSubdiv y.1,
      y.2⟩) : S.Realization) = toSubdiv y.1 from congrArg Subtype.val (defm.apply_zero _)]
    exact congrArg (K.orderedPowerProj n j).realizationMap (H₃.apply_zero (toSubdiv y.1)).symm
  have hp0 (y : U) (j₁ j₂ : Fin n) : piece j₁ (y, 0) = piece j₂ (y, 0) := by
    dsimp only [piece, seg12]
    rw [glueUnit_of_le y (by norm_num), glueUnit_of_le y (by norm_num),
      glueUnit_of_le y (by norm_num), glueUnit_of_le y (by norm_num)]
    simp only [seg1, ContinuousMap.comp_apply, ContinuousMap.prod_eval, clampMap_apply,
      wedgeMkMap_apply]
    rw [clampUnit_eq_zero (by norm_num), wedgeMk_zero]
  refine ⟨wedgeParamLift piece hp0, fun y j ↦ ?_, fun hLinv hUinv hproj hH₁eq g y w ↦
      Quotient.inductionOn w fun ⟨t, j⟩ ↦ ?_⟩
  · rw [wedgeParamLift_apply]; dsimp only [piece, seg34]
    rw [glueUnit_of_gt y (by norm_num), glueUnit_of_gt y (by norm_num)]
    simp only [seg4, sl, hy, ContinuousMap.comp_apply, ContinuousMap.prod_eval,
      ContinuousMap.coe_mk, clampMap_apply]
    rw [clampUnit_eq_one (by norm_num), straightLineOrderedPowerSplitMap_one]
  · let gy := subsetPermAct hUinv g y
    let yS : S.openSimplicialNeighborhood L := ⟨toSubdiv y.1, y.2⟩
    have hyS : toSubdiv gy.1 = (actionSimplicialMap hactR.2 g).realizationMap (toSubdiv y.1) := by
      simpa [gy, toSubdiv, subsetPermAct_coe] using powerToSubdiv_equivariant K n r g y.1
    have hpt : (⟨toSubdiv gy.1, gy.2⟩ : S.openSimplicialNeighborhood L) =
        ⟨(actionSimplicialMap hactR.2 g).realizationMap (toSubdiv y.1),
          actionSimplicialMap_realizationMap_mem_openSimplicialNeighborhood hactR.2 hLinv g
            y.2⟩ := Subtype.ext hyS
    change wedgeParamLift piece hp0 (gy, g • wedgeMk n t j) =
      wedgeParamLift piece hp0 (y, wedgeMk n t j)
    rw [perm_smul_wedgeMk, wedgeParamLift_apply, wedgeParamLift_apply]
    simp only [piece, seg12, seg34, glueUnit_apply, seg1, seg2, seg3, seg4, defmMap, hto, hy, sl,
      ContinuousMap.comp_apply, ContinuousMap.prod_eval, ContinuousMap.coe_mk, clampMap_apply,
      wedgeMkMap_apply]
    split_ifs
    · have hr : ret ⟨toSubdiv gy.1, gy.2⟩ = ⟨(actionSimplicialMap hactR.2 g).realizationMap
          (ret yS).1, actionSimplicialMap_support_mem hactR.2 hLinv g (ret yS).2⟩ := Subtype.ext
        ((congrArg (fun x ↦ (ret x).1) hpt).trans
          (openSimplicialNeighborhoodRetraction_equivariant hactR.2 hLinv g yS))
      rw [hr, subcomplexPolyhedronHomeomorph_symm_equivariant hactR.2 hL hLinv,
        ← perm_smul_wedgeMk]; exact hH₁eq g _ _
    · rw [(congrArg (fun x ↦ (defm (clampUnit (-4 * (t : ℝ) + 2), x)).1) hpt).trans
        (openSimplicialNeighborhoodDeformation_equivariant hactR.2 hLinv g _ yS)]
      exact equivariantFamily_realizationMap_action hactR.2 pFam hproj g j _
    · rw [hyS, approxToHomeoHomotopy_equivariant
        (isOrderedSimplicialComplexAction_orderedPower K n) r]
      exact equivariantFamily_realizationMap_action hact0 (K.orderedPowerProj n)
        (fun g j u ↦ by simp) g j _
    · dsimp [gy]; rw [subsetPermAct_coe, straightLineOrderedPowerSplitMap_equivariant]

end PiecewiseHomotopy

/-! ### 2. Non-Symmetric Simplicial Complexity -/

section NonSymmetricSC

/-- The $j$-th simplicial projection
$\pi_j = p_j \circ \iota^r_{K^n} : \mathrm{sd}^r(K^n) \to K$. -/
noncomputable def simplicialProj {V : Type*} [PartialOrder V] [DecidableEq V]
    (K : OrderedSimplicialComplex V) (n r : ℕ) (j : Fin n) :
    iterSubdiv (K.orderedPower n).toComplex r →ₛ K.toComplex :=
  (K.orderedPowerProj n j).comp (iterOrderedApproxId (K.orderedPower n) r)

theorem simplicialProj_def {V : Type*} [PartialOrder V] [DecidableEq V]
    (K : OrderedSimplicialComplex V) (n r : ℕ) (j : Fin n) :
    simplicialProj K n r j =
      (K.orderedPowerProj n j).comp (iterOrderedApproxId (K.orderedPower n) r) := by rfl

@[simp] theorem simplicialProj_apply {V : Type*} [PartialOrder V] [DecidableEq V]
    (K : OrderedSimplicialComplex V) (n r : ℕ) (j : Fin n)
    (v : IterSubdivVertex (K.orderedPower n).toComplex r) :
    simplicialProj K n r j v = iterOrderedApproxId (K.orderedPower n) r v j := by
  rw [simplicialProj_def, SimplicialMap.comp_apply]
  exact OrderedSimplicialComplex.orderedPowerProj_apply K n j _

/-- Equivariance of the simplicial projection $\pi_j$ under `iterSubdivAction`. -/
theorem simplicialProj_equivariant {V : Type*} [PartialOrder V] [DecidableEq V]
    (K : OrderedSimplicialComplex V) (n r : ℕ) (g : Equiv.Perm (Fin n)) (j : Fin n)
    (v : IterSubdivVertex (K.orderedPower n).toComplex r) :
    simplicialProj K n r (g j) ((iterSubdivAction
        (isOrderedSimplicialComplexAction_orderedPower K n).toSimplicial r).1 g v) =
      simplicialProj K n r j v := by
  rw [simplicialProj_apply, simplicialProj_apply,
    (isEquivariantSimplicialMap_iff _ _ _ _).mp (iterOrderedApproxId_equivariant
      (isOrderedSimplicialComplexAction_orderedPower K n) r) g v, permActTuple_apply_self]

/-- The $r$-th stage non-symmetric simplicial complexity $\mathsf{SC}^r_n(K)$. -/
noncomputable def simplicialComplexityStage {V : Type*} [PartialOrder V]
    (K : OrderedSimplicialComplex V) (n r : ℕ) : ℕ∞ :=
  let _ := Classical.decEq V; let S := iterSubdiv (K.orderedPower n).toComplex r
  sInf {k : ℕ∞ | ∃ (m : ℕ) (L : Fin m → PreAbstractSimplicialComplex _)
    (hL : ∀ i, L i ≤ S.toPreAbstractSimplicialComplex),
    (k : ℕ∞) = m ∧ (∀ σ ∈ S, ∃ i, σ ∈ L i) ∧ (∀ (i : Fin m) (j₁ j₂ : Fin n),
      SameContiguityClass ((simplicialProj K n r j₁).comp (vertexComplexInclusion S (hL i)))
        ((simplicialProj K n r j₂).comp (vertexComplexInclusion S (hL i))))}

theorem simplicialComplexityStage_def {V : Type*} [PartialOrder V]
    (K : OrderedSimplicialComplex V) (n r : ℕ) :
    simplicialComplexityStage K n r =
      let _ := Classical.decEq V; let S := iterSubdiv (K.orderedPower n).toComplex r
      sInf {k : ℕ∞ | ∃ (m : ℕ) (L : Fin m → PreAbstractSimplicialComplex _)
        (hL : ∀ i, L i ≤ S.toPreAbstractSimplicialComplex),
        (k : ℕ∞) = m ∧ (∀ σ ∈ S, ∃ i, σ ∈ L i) ∧ (∀ (i : Fin m) (j₁ j₂ : Fin n),
          SameContiguityClass ((simplicialProj K n r j₁).comp (vertexComplexInclusion S (hL i)))
            ((simplicialProj K n r j₂).comp (vertexComplexInclusion S (hL i))))} := by rfl

/-- Characterization of `simplicialComplexityStage` using an explicit `[DecidableEq V]`
instance. -/
theorem simplicialComplexityStage_eq_sInf {V : Type*} [PartialOrder V] [DecidableEq V]
    (K : OrderedSimplicialComplex V) (n r : ℕ) :
    simplicialComplexityStage K n r =
      let S := iterSubdiv (K.orderedPower n).toComplex r
      sInf {k : ℕ∞ | ∃ (m : ℕ) (L : Fin m → PreAbstractSimplicialComplex _)
        (hL : ∀ i, L i ≤ S.toPreAbstractSimplicialComplex),
        (k : ℕ∞) = m ∧ (∀ σ ∈ S, ∃ i, σ ∈ L i) ∧ (∀ (i : Fin m) (j₁ j₂ : Fin n),
          SameContiguityClass ((simplicialProj K n r j₁).comp (vertexComplexInclusion S (hL i)))
            ((simplicialProj K n r j₂).comp (vertexComplexInclusion S (hL i))))} := by
  obtain rfl := Subsingleton.elim ‹DecidableEq V› (Classical.decEq V); rfl

private lemma nonempty_iterSubdivVertex_of_nonempty {W : Type*} [Nonempty W]
    (A : AbstractSimplicialComplex W) : ∀ r : ℕ, Nonempty (IterSubdivVertex A r)
  | 0 => ‹Nonempty W›
  | r + 1 =>
    let ⟨v⟩ := nonempty_iterSubdivVertex_of_nonempty A r
    ⟨⟨{v}, (iterSubdiv A r).singleton_mem v⟩⟩

/-- For a nonempty ordered simplicial complex $K$, every stage satisfies
$\mathsf{SC}^r_n(K) \ge 1$. -/
theorem one_le_simplicialComplexityStage {V : Type*} [PartialOrder V] [Nonempty V]
    (K : OrderedSimplicialComplex V) (n r : ℕ) :
    1 ≤ simplicialComplexityStage K n r := by
  let _ := Classical.decEq V
  rw [simplicialComplexityStage_eq_sInf]
  refine le_sInf ?_
  rintro k ⟨m, L, _, rfl, hcov, _⟩
  by_contra hlt
  obtain rfl : m = 0 := Nat.lt_one_iff.mp (ENat.natCast_lt_natCast.mp (lt_of_not_ge hlt))
  obtain ⟨v⟩ := nonempty_iterSubdivVertex_of_nonempty (K.orderedPower n).toComplex r
  obtain ⟨i, _⟩ := hcov {v} ((iterSubdiv (K.orderedPower n).toComplex r).singleton_mem v)
  exact Fin.elim0 i

/-- Monotonicity of non-symmetric simplicial complexity in the subdivision stage:
$\mathsf{SC}^{r+1}_n(K) \le \mathsf{SC}^r_n(K)$. -/
theorem simplicialComplexityStage_succ_le {V : Type*} [PartialOrder V]
    (K : OrderedSimplicialComplex V) (n r : ℕ) :
    simplicialComplexityStage K n (r + 1) ≤ simplicialComplexityStage K n r := by
  let _ := Classical.decEq V
  rw [simplicialComplexityStage_eq_sInf, simplicialComplexityStage_eq_sInf]
  refine sInf_le_sInf ?_; rintro k ⟨m, L, hL, hk, hcov, hsc⟩
  let KO := K.orderedPower n; let S := iterSubdiv KO.toComplex r
  let L' : Fin m → PreAbstractSimplicialComplex (IterSubdivVertex KO.toComplex (r + 1)) :=
    fun i ↦ S.subdivisionSubcomplex (L i)
  refine ⟨m, L', fun i ↦ subdivisionSubcomplex_le S (L i), hk,
    subdivisionSubcomplex_cover S hcov, fun i j₁ j₂ ↦ ?_⟩
  let χ : (L' i).vertexComplex →ₛ (L i).vertexComplex :=
    subdivSubcomplexApproxRestrict (iterOrderedSubdiv KO r) (L i)
  have heq (j : Fin n) : (simplicialProj K n (r + 1) j).comp (vertexComplexInclusion _
      (subdivisionSubcomplex_le S (L i))) =
      ((simplicialProj K n r j).comp (vertexComplexInclusion S (hL i))).comp χ :=
    DFunLike.ext _ _ fun x ↦ by
      have hv : vertexComplexInclusion (iterSubdiv KO.toComplex (r + 1))
          (subdivisionSubcomplex_le S (L i)) x = x.1 :=
        vertexComplexInclusion_apply (iterSubdiv KO.toComplex (r + 1)) _ x
      simp only [SimplicialMap.comp_apply, vertexComplexInclusion_apply,
        simplicialProj_apply, iterOrderedApproxId_succ_apply]
      rw [hv]
      exact congrArg (fun u ↦ iterOrderedApproxId KO r u j)
        (subdivSubcomplexApproxRestrict_coe (iterOrderedSubdiv KO r) (L i) x).symm
  rw [heq j₁, heq j₂]; exact (hsc i j₁ j₂).comp_right χ

/-- The **$n$-th simplicial complexity**
$\mathsf{SC}_n(K) := \min_{r \ge 0} \mathsf{SC}^r_n(K)$. -/
noncomputable def simplicialComplexity {V : Type*} [PartialOrder V]
    (K : OrderedSimplicialComplex V) (n : ℕ) : ℕ∞ := ⨅ r : ℕ, simplicialComplexityStage K n r

theorem simplicialComplexity_def {V : Type*} [PartialOrder V]
    (K : OrderedSimplicialComplex V) (n : ℕ) :
    simplicialComplexity K n = ⨅ r : ℕ, simplicialComplexityStage K n r := by rfl

/-- Stage upper bound $\mathsf{SC}_n(K) \le \mathsf{SC}^r_n(K)$. -/
theorem simplicialComplexity_le_stage {V : Type*} [PartialOrder V]
    (K : OrderedSimplicialComplex V) (n r : ℕ) :
    simplicialComplexity K n ≤ simplicialComplexityStage K n r := iInf_le _ r

/-- Unconditional lower bound $\mathsf{TC}_n(|K|) \le \mathsf{SC}^r_n(K)$. -/
theorem topologicalComplexity_le_simplicialComplexityStage {V : Type*} [PartialOrder V]
    (K : OrderedSimplicialComplex V) (n r : ℕ) :
    topologicalComplexity K.toComplex.Realization n ≤ simplicialComplexityStage K n r := by
  let _ := Classical.decEq V
  rw [topologicalComplexity_eq_sInf_homotopic, simplicialComplexityStage_eq_sInf]
  refine sInf_le_sInf ?_; rintro k ⟨m, L, hL, hk, hcov, hsc⟩
  let S := iterSubdiv (K.orderedPower n).toComplex r
  refine ⟨m, fun i ↦ powerToSubdiv K n r ⁻¹' S.openSimplicialNeighborhood (L i), hk,
    fun i ↦ (S.isOpen_openSimplicialNeighborhood (L i)).preimage
      (powerToSubdiv K n r).continuous,
    eq_univ_of_forall fun y ↦ let ⟨i, hi⟩ := hcov _ (support_mem S (powerToSubdiv K n r y))
      mem_iUnion.mpr ⟨i, S.setOf_support_mem_subset_openSimplicialNeighborhood (L i) hi⟩,
    fun i ↦ ?_⟩
  obtain ⟨H₁, hH₁⟩ := (homotopicFamily_iff_exists_wedgeHomotopy _).mp
    (homotopicFamily_realizationMap_of_sameContiguityClass (hsc i))
  obtain ⟨H, hH1, _⟩ := concatWedgeHomotopyOfSubcomplex K n r (hL i) H₁ hH₁
  exact (homotopicFamily_iff_exists_wedgeHomotopy _).mpr
    ⟨H, fun y j ↦ by rw [hH1, subsetProj_apply]⟩

/-- Unconditional lower bound $\mathsf{TC}_n(|K|) \le \mathsf{SC}_n(K)$. -/
theorem topologicalComplexity_le_simplicialComplexity {V : Type*} [PartialOrder V]
    (K : OrderedSimplicialComplex V) (n : ℕ) :
    topologicalComplexity K.toComplex.Realization n ≤ simplicialComplexity K n :=
  le_iInf fun r ↦ topologicalComplexity_le_simplicialComplexityStage K n r

/-- For any finite ordered simplicial complex $K$ and $n \ge 0$,
$\mathsf{SC}_n(K) = \mathsf{TC}_n(|K|)$. -/
theorem simplicialComplexity_eq_topologicalComplexity {V : Type*} [Finite V] [PartialOrder V]
    (K : OrderedSimplicialComplex V) (n : ℕ) :
    simplicialComplexity K n = topologicalComplexity K.toComplex.Realization n := by
  let _ := Classical.decEq V
  apply le_antisymm _ (topologicalComplexity_le_simplicialComplexity K n)
  by_cases hn : n = 0
  · subst hn
    have h1 : simplicialComplexity K 0 ≤ 1 := (simplicialComplexity_le_stage K 0 0).trans <| by
      rw [simplicialComplexityStage_eq_sInf]
      exact sInf_le ⟨1, fun _ ↦
        (iterSubdiv (K.orderedPower 0).toComplex 0).toPreAbstractSimplicialComplex,
        fun _ ↦ le_rfl, rfl, fun σ hσ ↦ ⟨0, hσ⟩, fun _ j₁ _ ↦ Fin.elim0 j₁⟩
    have h2 : (1 : ℕ∞) ≤ topologicalComplexity K.toComplex.Realization 0 := by
      rw [topologicalComplexity_def, sectionalCategory_def]; refine le_sInf ?_
      rintro k ⟨m, U, _, rfl, _, hcov, _⟩; rcases m with _ | m
      · exact Fin.elim0
          (Set.mem_iUnion.mp (hcov.ge (Set.mem_univ (Fin.elim0 : Fin 0 → _)))).choose
      · exact_mod_cast Nat.succ_pos m
    exact h1.trans h2
  · rw [topologicalComplexity_eq_sInf_homotopic]; refine le_sInf ?_
    rintro k ⟨m, U, rfl, hUopen, hUcov, hUhom⟩
    obtain ⟨r, hMcov⟩ := exists_subordSubcomplex_cover K U hUopen hUcov
    let KO := K.orderedPower n; let M i := subordSubcomplex K n r (U i)
    have hM i := subordSubcomplex_le K n r (U i); let incl i := subordinateIncl K n r (U i)
    choose r₀ φ_raw hφ_approx hφ_sc using fun i : Fin m ↦
      have _ : Finite (M i).vertices := @Subtype.finite _ (finite_iterSubdivVertex KO.toComplex r) _
      exists_iterSubdiv_sameContiguityClass_of_homotopicFamily (M i).vertexComplex K.toComplex
        (fun j ↦ (subsetProj (U i) j).comp (incl i)) ((homotopicFamily_iff _).mpr fun j₁ j₂ ↦
          (((homotopicFamily_iff _).mp (hUhom i)) j₁ j₂).comp (.refl (incl i)))
    let R₀ : ℕ := Finset.univ.sup r₀
    refine (simplicialComplexity_le_stage K n (r + R₀)).trans ?_
    rw [simplicialComplexityStage_eq_sInf]
    refine sInf_le ⟨m, fun i ↦ subdivLift KO.toComplex r (M i) R₀,
      fun i ↦ subdivLift_le KO.toComplex r (hM i) R₀, rfl,
      subdivLift_cover KO.toComplex r hMcov R₀, fun i j₁ j₂ ↦ ?_⟩
    have hd : r₀ i + (R₀ - r₀ i) = R₀ := Nat.add_sub_of_le (Finset.le_sup (Finset.mem_univ i))
    obtain ⟨rest, _, hcont⟩ := exists_liftedCoverRestrict K n r (hM i) hd (φ_raw i)
      fun j ↦ isSimplicialApprox_subordinateIncl_proj K n r (r₀ i) (U i) (hφ_approx i j)
    simp_rw [← simplicialProj_def] at hcont
    exact (SameContiguityClass.of_areContiguous (hcont j₁)).symm.trans
      (((hφ_sc i j₁ j₂).comp_right rest).trans (SameContiguityClass.of_areContiguous (hcont j₂)))

end NonSymmetricSC

end Papers.arxiv_2104_03038
