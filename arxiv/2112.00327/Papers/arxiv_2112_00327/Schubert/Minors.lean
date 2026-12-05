module

/- Source paper attribution (adapted work):
   Adapted from: Nathaniel Gallup, "Well-Ordered Flag Spaces as Functors of Points",
   arXiv:2112.00327 (v1), https://arxiv.org/abs/2112.00327. Copyright (c) 2021
   Nathaniel Gallup, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization; no endorsement by the
   original author is implied.
-/

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Papers.arxiv_2112_00327.Background.Descent
public import Papers.arxiv_2112_00327.Background.Quotients
public import TauCeti.LinearAlgebra.ExteriorPower.Basic

import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Order.Hom.PowersetCard
import Mathlib.RingTheory.RingHom.Flat
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Exterior-Power Minors, Flat Pullback Closures, and Coface Ideal Descent

Formalizes the commutative-algebraic, functorial, and exterior-power foundations for Section 10
(`AG_Paper.tex`, lines 2438, 2519--2550, 2639--2647, 2682--2691, 2703--2709, 2734) of Nathaniel
Gallup, *Well-Ordered Flag Spaces as Functors of Points* (`arXiv:2112.00327v1`), under standard
Lean axioms.

* **Main declarations**: `subfunctorClosure_basicOpenSubfunctor_span_singleton_of_isDomain`,
  `IsClosedSubfunctor.preimage_eq_top_of_basicOpenSubfunctor_le`, `IsFlatCoyonedaHom`,
  `isFlatCoyonedaHom_coyonedaAlgMap_iff`, `vanishingIdeal_range_coyonedaAlgMap`,
  `subfunctorClosure_range_coyonedaAlgMap`, `subfunctorClosure_range_coyonedaAlgMap_pushoutInl`,
  `subfunctorClosure_range_stable_of_prod_right`, `subfunctorClosure_range_stable_of_prod_left`,
  `LinearMap.finsuppMinor`, `LinearMap.finsuppMinorIdeal`,
  `LinearMap.exteriorPower_repr_map_eq_finsuppMinor`,
  `LinearMap.finsuppMinor_eq_zero_iff_exteriorPower_map_eq_zero`, `LinearMap.finToNatMinor`,
  `LinearMap.finToNatMinor_eq_zero_iff_exteriorPower_map_eq_zero`,
  `LinearMap.finsuppMinorIdeal_comp_linearEquiv`,
  `LinearMap.exteriorPower_map_comp_linearEquiv_eq_zero_iff`, `LinearMap.finsuppMapRingHom`,
  `LinearMap.finsuppMinor_finsuppMapRingHom`, `LinearMap.finsuppMinorIdeal_finsuppMapRingHom`,
  `map_comap_eq_of_pushout_map_eq`, `exists_ideal_zeroLocus_iff_of_coface_eq`.
* **Source correspondence**: `\label{lem: closure of basic affine open is the whole spectrum for`
  `domains}` (2639--2647), Demazure--Gabriel I.2.6.15 flat pullback closure and action stability
  (2519--2550), minor ideals $\mathfrak{d}_\ell(x)$ and `\label{prop: minors vs wedge}` (2438,
  2682--2691, 2703--2709), and coface ideal descent for `\label{ref: quotient of y subfunctor is`
  `closed}` (2734).
* **Source discrepancies**: None.
-/

@[expose] public section

namespace Papers.arxiv_2112_00327
open scoped _root_.TensorProduct

namespace AlgebraicGeometry
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
universe u

/-! ### 1. Density of Nonzero Basic Affine Opens on Domains -/

section DomainBasicOpenClosure
variable {k : Type u} [CommRing k]

private theorem eq_bot_of_basicOpen_le_zeroLocus (R : CommAlgCat.{u} k) [IsDomain R] {f : R}
    (hf : f ≠ 0) {𝔞 : Ideal R}
    (hle : basicOpenSubfunctor R (Ideal.span {f}) ≤ zeroLocusSubfunctor R 𝔞) : 𝔞 = ⊥ := by
  refine eq_bot_iff.mpr fun a ha ↦ ?_
  have hloc : locAwayMap R f ∈ (basicOpenSubfunctor R (Ideal.span {f})).obj (locAwayAlg R f) :=
    (mem_basicOpenSubfunctor_span_singleton_iff f (locAwayMap R f)).mpr
      (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away f) f)
  obtain ⟨⟨_, n, rfl⟩, hna⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f)
    (Localization.Away f) a).mp (hle (locAwayAlg R f) hloc ha)
  exact (mul_eq_zero.mp hna).resolve_left (pow_ne_zero n hf)

/-- Over an integral domain $R$, $\overline{\mathcal{D}(f)} = h^R$ for every nonzero $f \in R$. -/
theorem subfunctorClosure_basicOpenSubfunctor_span_singleton_of_isDomain (R : CommAlgCat.{u} k)
    [IsDomain R] {f : R} (hf : f ≠ 0) :
    subfunctorClosure (basicOpenSubfunctor R (Ideal.span {f})) = ⊤ := by
  refine top_unique (le_sInf ?_); rintro Z ⟨hDZ, hZ⟩
  obtain ⟨𝔞, rfl⟩ := isClosedSubfunctor_coyonedaAlg_iff.mp hZ
  rw [eq_bot_of_basicOpen_le_zeroLocus R hf hDZ, zeroLocusSubfunctor_bot]

/-- If $Z \subseteq X$ is closed, $R$ is a domain, $f \neq 0$, and $\eta^{-1}(Z) \supseteq
\mathcal{D}(f)$ along $\eta : h^R \to X$, then $\eta^{-1}(Z) = h^R$. -/
theorem IsClosedSubfunctor.preimage_eq_top_of_basicOpenSubfunctor_le {X : KFunctor k}
    {Z : Subfunctor X} (hZ : IsClosedSubfunctor Z) (R : CommAlgCat.{u} k) [IsDomain R] {f : R}
    (hf : f ≠ 0) {η : coyonedaAlg R ⟶ X}
    (hle : basicOpenSubfunctor R (Ideal.span {f}) ≤ Z.preimage η) : Z.preimage η = ⊤ :=
  top_unique <| subfunctorClosure_basicOpenSubfunctor_span_singleton_of_isDomain R hf ▸
    subfunctorClosure_minimal hle (hZ.preimage η)

end DomainBasicOpenClosure

/-! ### 2. Flat Representable Morphisms and Closure of Pullback Images -/

section FlatPullbackClosure
variable {k : Type u} [CommRing k]

theorem coyonedaAlgMap_app_id {R S : CommAlgCat.{u} k} (η : coyonedaAlg S ⟶ coyonedaAlg R) :
    coyonedaAlgMap (η.app S (𝟙 S)) = η :=
  NatTrans.ext (funext fun A ↦ ConcreteCategory.hom_ext _ _ fun (ψ : S ⟶ A) ↦
    (coyonedaAlg_natTrans_app η A ψ).symm)

/-- A morphism $\eta : h^S \to h^R$ of representable $k$-functors is *flat* if its corresponding
$k$-algebra homomorphism $R \to S$ under the Yoneda embedding is flat. -/
def IsFlatCoyonedaHom {R S : CommAlgCat.{u} k} (η : coyonedaAlg S ⟶ coyonedaAlg R) : Prop :=
  (η.app S (𝟙 S)).hom.toRingHom.Flat
@[simp, grind =] theorem isFlatCoyonedaHom_coyonedaAlgMap_iff {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    IsFlatCoyonedaHom (coyonedaAlgMap f) ↔ f.hom.toRingHom.Flat := by simp [IsFlatCoyonedaHom]

/-- Existential characterization of `IsFlatCoyonedaHom` via `coyonedaAlgMap`. -/
theorem isFlatCoyonedaHom_iff_exists {R S : CommAlgCat.{u} k}
    (η : coyonedaAlg S ⟶ coyonedaAlg R) :
    IsFlatCoyonedaHom η ↔ ∃ f : R ⟶ S, coyonedaAlgMap f = η ∧ f.hom.toRingHom.Flat :=
  ⟨fun h ↦ ⟨η.app S (𝟙 S), coyonedaAlgMap_app_id η, h⟩,
    by rintro ⟨f, rfl, hf⟩; exact (isFlatCoyonedaHom_coyonedaAlgMap_iff f).mpr hf⟩

/-- For $\gamma : S \to C$ in `CommAlgCat.{u} k`, the vanishing ideal of $\mathrm{im}(h^\gamma)$ in
$S$ equals $\ker \gamma$. -/
theorem vanishingIdeal_range_coyonedaAlgMap {S C : CommAlgCat.{u} k} (γ : S ⟶ C) :
    vanishingIdeal S (Subfunctor.range (coyonedaAlgMap γ)) = RingHom.ker γ.hom.toRingHom := by
  ext s; rw [mem_vanishingIdeal_iff, RingHom.mem_ker]
  refine ⟨fun h ↦ h C γ ⟨𝟙 C, Category.comp_id γ⟩, fun hs A φ hφ ↦ ?_⟩
  obtain ⟨ψ : C ⟶ A, rfl⟩ := hφ; have hs0 : γ.hom s = 0 := hs
  change ψ.hom (γ.hom s) = 0; rw [hs0, map_zero]

/-- For $\gamma : S \to C$ in `CommAlgCat.{u} k`, $\overline{\mathrm{im}(h^\gamma)} =
\mathcal{V}(\ker \gamma)$. -/
theorem subfunctorClosure_range_coyonedaAlgMap {S C : CommAlgCat.{u} k} (γ : S ⟶ C) :
    subfunctorClosure (Subfunctor.range (coyonedaAlgMap γ)) =
      zeroLocusSubfunctor S (RingHom.ker γ.hom.toRingHom) := by
  rw [subfunctorClosure_coyonedaAlg, vanishingIdeal_range_coyonedaAlgMap]

/-- Along flat $\pi : S \to S'$ and $\gamma : S \to C$, $\ker(\mathrm{pushoutInl}\,\pi\,\gamma) =
\pi(\ker \gamma) S'$. -/
theorem ker_pushoutInl_of_flat {S S' C : CommAlgCat.{u} k} {π : S ⟶ S'}
    (hπ : π.hom.toRingHom.Flat) (γ : S ⟶ C) :
    RingHom.ker (pushoutInl π γ).hom.toRingHom =
      Ideal.map π.hom.toRingHom (RingHom.ker γ.hom.toRingHom) := by
  refine le_antisymm ?_ (Ideal.map_le_iff_le_comap.mpr fun s hs ↦ ?_)
  · let _ : Algebra S S' := π.hom.toRingHom.toAlgebra
    let _ : Algebra S C := γ.hom.toRingHom.toAlgebra
    have : Module.Flat S S' := hπ; let I : Ideal S := RingHom.ker γ.hom.toRingHom
    have hexact : Function.Exact I.subtype (Algebra.linearMap S C) := fun s ↦
      ⟨fun hs ↦ ⟨⟨s, hs⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.2⟩
    let μ : S' ⊗[S] S →ₗ[S] S' := (TensorProduct.rid S S').toLinearMap
    have hmem : ∀ w : S' ⊗[S] I, μ (I.subtype.lTensor S' w) ∈ Ideal.map π.hom.toRingHom I :=
      fun w ↦ by
        induction w using TensorProduct.inductionOn with
        | tmul u x =>
          change π.hom x.1 * u ∈ Ideal.map π.hom.toRingHom I
          exact Ideal.mul_mem_right u _ (Ideal.mem_map_of_mem π.hom.toRingHom x.2)
        | add w₁ w₂ hw₁ hw₂ => rw [map_add, map_add]; exact add_mem hw₁ hw₂
    intro s' hs'
    have hker : (Algebra.linearMap S C).lTensor S' (s' ⊗ₜ[S] (1 : S)) = 0 := by
      rw [LinearMap.lTensor_tmul, Algebra.linearMap_apply, map_one]; exact hs'
    obtain ⟨w, hw⟩ := (Module.Flat.lTensor_exact S' hexact (s' ⊗ₜ[S] (1 : S))).mp hker
    have hμ : μ (I.subtype.lTensor S' w) = s' := by
      rw [hw]; exact (TensorProduct.rid_tmul s' (1 : S)).trans (one_smul S s')
    exact hμ ▸ hmem w
  · have hcomm := congrArg (fun f : S ⟶ pushoutAlg π γ ↦ f.hom s) (pushout_condition π γ)
    change (π ≫ pushoutInl π γ).hom s = 0; rw [hcomm]
    change (pushoutInr π γ).hom (γ.hom s) = 0; have hs0 : γ.hom s = 0 := hs; rw [hs0, map_zero]

/-- **Demazure--Gabriel I.2.6.15 (flat pullback closure on affinely representable functors)**:
for flat $\pi : S \to S'$ and $\gamma : S \to C$, the closure of
$\mathrm{im}(h^{\mathrm{pushoutInl}\,\pi\,\gamma})$ in $h^{S'}$ equals
$(h^\pi)^{-1}(\overline{\mathrm{im}(h^\gamma)})$. -/
theorem subfunctorClosure_range_coyonedaAlgMap_pushoutInl {S S' C : CommAlgCat.{u} k}
    {π : S ⟶ S'} (hπ : π.hom.toRingHom.Flat) (γ : S ⟶ C) :
    subfunctorClosure (Subfunctor.range (coyonedaAlgMap (pushoutInl π γ))) =
      (subfunctorClosure (Subfunctor.range (coyonedaAlgMap γ))).preimage (coyonedaAlgMap π) := by
  rw [subfunctorClosure_range_coyonedaAlgMap, subfunctorClosure_range_coyonedaAlgMap,
    preimage_zeroLocusSubfunctor_coyonedaAlgMap, ker_pushoutInl_of_flat hπ γ]

/-- Zariski closure commutes with preimage along any natural isomorphism of $k$-functors. -/
theorem preimage_subfunctorClosure_of_iso {X Y : KFunctor k} (e : X ≅ Y) (W : Subfunctor Y) :
    (subfunctorClosure W).preimage e.hom = subfunctorClosure (W.preimage e.hom) := by
  have hle : ∀ {A B : KFunctor k} (i : A ≅ B) (U : Subfunctor B),
      subfunctorClosure (U.preimage i.hom) ≤ (subfunctorClosure U).preimage i.hom :=
    fun i U ↦ subfunctorClosure_minimal (fun _ _ hx ↦ le_subfunctorClosure U _ hx)
      ((isClosedSubfunctor_subfunctorClosure U).preimage i.hom)
  refine le_antisymm (fun R x hx ↦ ?_) (hle e W)
  have hsymm := hle e.symm (W.preimage e.hom)
  rw [← Subfunctor.preimage_comp, Iso.symm_hom, e.inv_hom_id, Subfunctor.preimage_id] at hsymm
  have hmem : e.inv.app R (e.hom.app R x) ∈ (subfunctorClosure (W.preimage e.hom)).obj R :=
    hsymm R hx
  have hid : e.inv.app R (e.hom.app R x) = x := types_congr_hom (e.hom_inv_id_app R) x
  rwa [hid] at hmem

private def prodFstNatTrans (X H : KFunctor k) : prodKFunctor X H ⟶ X where app _ := ↾fun p ↦ p.1
private def prodSwapIso (X H : KFunctor k) : prodKFunctor X H ≅ prodKFunctor H X :=
  NatIso.ofComponents (fun R ↦ Equiv.toIso (Equiv.prodComm (X.obj R) (H.obj R))) (fun _ ↦ rfl)

private noncomputable def coyonedaAlgTensorIsoProd {S T : CommAlgCat.{u} k} {X H : KFunctor k}
    (ιS : CommAlgCat.of k k ⟶ S) (ιT : CommAlgCat.of k k ⟶ T)
    (eX : coyonedaAlg S ≅ X) (eH : coyonedaAlg T ≅ H) :
    coyonedaAlg (pushoutAlg ιS ιT) ≅ prodKFunctor X H :=
  have hinit : ∀ {A : CommAlgCat.{u} k} (α : S ⟶ A) (β : T ⟶ A), ιS ≫ α = ιT ≫ β :=
    fun α β ↦ CommAlgCat.hom_ext (AlgHom.ext fun c ↦
      ((ιS ≫ α).hom.commutes c).trans ((ιT ≫ β).hom.commutes c).symm)
  NatIso.ofComponents
    (fun A ↦
      { hom := ↾fun ψ ↦ (eX.hom.app A (pushoutInl ιS ιT ≫ ψ),
          eH.hom.app A (pushoutInr ιS ιT ≫ ψ))
        inv := ↾fun p ↦ pushoutDesc (eX.inv.app A p.1) (eH.inv.app A p.2) (hinit _ _)
        hom_inv_id := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ψ ↦ pushout_hom_ext
          (by refine (pushoutInl_desc _ _ (hinit _ _)).trans ?_
              exact types_congr_hom (eX.hom_inv_id_app A) (pushoutInl ιS ιT ≫ ψ))
          (by refine (pushoutInr_desc _ _ (hinit _ _)).trans ?_
              exact types_congr_hom (eH.hom_inv_id_app A) (pushoutInr ιS ιT ≫ ψ))
        inv_hom_id := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun p ↦ Prod.ext
          (by refine (congrArg (eX.hom.app A) (pushoutInl_desc _ _ (hinit _ _))).trans ?_
              exact types_congr_hom (eX.inv_hom_id_app A) p.1)
          (by refine (congrArg (eH.hom.app A) (pushoutInr_desc _ _ (hinit _ _))).trans ?_
              exact types_congr_hom (eH.inv_hom_id_app A) p.2) })
    (fun {A B} φ ↦ TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun ψ ↦ Prod.ext
      (by refine (congrArg (eX.hom.app B) (Category.assoc (pushoutInl ιS ιT) ψ φ).symm).trans ?_
          exact types_congr_hom (eX.hom.naturality φ) (pushoutInl ιS ιT ≫ ψ))
      (by refine (congrArg (eH.hom.app B) (Category.assoc (pushoutInr ιS ιT) ψ φ).symm).trans ?_
          exact types_congr_hom (eH.hom.naturality φ) (pushoutInr ιS ιT ≫ ψ)))

/-- **Right-multiplication closure stability (`AG_Paper.tex`, lines 2528--2549)**: if $X, H, Z$ are
affinely representable with $T$ flat over $k$ (`coyonedaAlg T ≅ H`), $m_0 : Z \to X$ has image $W$,
and $\mathrm{act} : X \times H \to X$ carries $W \times H$ into $W$, then $\mathrm{act}$ carries
$\overline{W} \times H$ into $\overline{W}$. -/
theorem subfunctorClosure_range_stable_of_prod_right {S T C : CommAlgCat.{u} k}
    {X H Z : KFunctor k} (eX : coyonedaAlg S ≅ X) (eH : coyonedaAlg T ≅ H) [Module.Flat k T]
    (eZ : coyonedaAlg C ≅ Z) (m₀ : Z ⟶ X) (act : prodKFunctor X H ⟶ X)
    (hact : ∀ (R : CommAlgCat.{u} k) {x : X.obj R},
      x ∈ (Subfunctor.range m₀).obj R → ∀ h : H.obj R,
        act.app R (x, h) ∈ (Subfunctor.range m₀).obj R)
    (R : CommAlgCat.{u} k) {x : X.obj R}
    (hx : x ∈ (subfunctorClosure (Subfunctor.range m₀)).obj R) (h : H.obj R) :
    act.app R (x, h) ∈ (subfunctorClosure (Subfunctor.range m₀)).obj R := by
  let W : Subfunctor X := Subfunctor.range m₀
  let ιS : CommAlgCat.of k k ⟶ S := CommAlgCat.ofHom (Algebra.ofId k S)
  let ιT : CommAlgCat.of k k ⟶ T := CommAlgCat.ofHom (Algebra.ofId k T)
  let π : S ⟶ pushoutAlg ιS ιT := pushoutInl ιS ιT
  let eXH := coyonedaAlgTensorIsoProd ιS ιT eX eH
  have hπ_flat : π.hom.toRingHom.Flat := RingHom.Flat.includeLeft_tensorProduct ιS.hom.toRingHom
    ((RingHom.flat_algebraMap_iff (R := k) (S := T)).mpr inferInstance)
  let η : coyonedaAlg C ⟶ coyonedaAlg S := eZ.hom ≫ m₀ ≫ eX.inv; let γ : S ⟶ C := η.app C (𝟙 C)
  have hW_pre : W.preimage eX.hom = Subfunctor.range (coyonedaAlgMap γ) := by
    rw [coyonedaAlgMap_app_id η]
    refine Subfunctor.ext (funext fun A ↦ Set.ext fun (φ : S ⟶ A) ↦ ⟨?_, ?_⟩)
    · rintro ⟨z, hz⟩; refine ⟨eZ.inv.app A z, ?_⟩
      have hz' : eZ.hom.app A (eZ.inv.app A z) = z := types_congr_hom (eZ.inv_hom_id_app A) z
      have hφ' : eX.inv.app A (eX.hom.app A φ) = φ := types_congr_hom (eX.hom_inv_id_app A) φ
      change eX.inv.app A (m₀.app A (eZ.hom.app A (eZ.inv.app A z))) = φ; rw [hz', hz, hφ']
    · rintro ⟨ψ, rfl⟩; exact ⟨eZ.hom.app A ψ, (types_congr_hom (eX.inv_hom_id_app A) _).symm⟩
  let proj₁ : prodKFunctor X H ⟶ X := prodFstNatTrans X H
  have hproj_comm : eXH.hom ≫ proj₁ = coyonedaAlgMap π ≫ eX.hom :=
    NatTrans.ext (funext fun _ ↦ TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun _ ↦ rfl)))
  have hW_prod_pre : (W.preimage proj₁).preimage eXH.hom =
      Subfunctor.range (coyonedaAlgMap (pushoutInl π γ)) := by
    rw [← Subfunctor.preimage_comp, hproj_comm, Subfunctor.preimage_comp, hW_pre]
    refine Subfunctor.ext (funext fun A ↦ Set.ext fun (ψ : pushoutAlg ιS ιT ⟶ A) ↦ ⟨?_, ?_⟩)
    · rintro ⟨χ : C ⟶ A, hχ : γ ≫ χ = π ≫ ψ⟩
      exact ⟨pushoutDesc ψ χ hχ.symm, pushoutInl_desc ψ χ hχ.symm⟩
    · rintro ⟨ω : pushoutAlg π γ ⟶ A, rfl⟩; refine ⟨pushoutInr π γ ≫ ω, ?_⟩
      change γ ≫ (pushoutInr π γ ≫ ω) = π ≫ (pushoutInl π γ ≫ ω)
      rw [← Category.assoc, ← Category.assoc, pushout_condition]
  have hclos_eq : (subfunctorClosure (W.preimage proj₁)).preimage eXH.hom =
      ((subfunctorClosure W).preimage proj₁).preimage eXH.hom := by
    rw [preimage_subfunctorClosure_of_iso eXH, hW_prod_pre,
      subfunctorClosure_range_coyonedaAlgMap_pushoutInl hπ_flat γ, ← hW_pre,
      ← preimage_subfunctorClosure_of_iso eX, ← Subfunctor.preimage_comp, ← hproj_comm,
      Subfunctor.preimage_comp]
  have hclos_prod :
      (subfunctorClosure W).preimage proj₁ ≤ subfunctorClosure (W.preimage proj₁) := by
    intro A p hp; let ψ : pushoutAlg ιS ιT ⟶ A := eXH.inv.app A p
    have hp' : eXH.hom.app A ψ = p := types_congr_hom (eXH.inv_hom_id_app A) p
    have hψ : ψ ∈ (((subfunctorClosure W).preimage proj₁).preimage eXH.hom).obj A := by
      change proj₁.app A (eXH.hom.app A ψ) ∈ (subfunctorClosure W).obj A; rwa [hp']
    rw [← hclos_eq] at hψ
    have hmem : eXH.hom.app A ψ ∈ (subfunctorClosure (W.preimage proj₁)).obj A := hψ
    rwa [hp'] at hmem
  have hclos_act : subfunctorClosure (W.preimage proj₁) ≤ (subfunctorClosure W).preimage act :=
    subfunctorClosure_minimal (fun A p hp ↦ le_subfunctorClosure W A (hact A hp p.2))
      ((isClosedSubfunctor_subfunctorClosure W).preimage act)
  exact hclos_act R (hclos_prod R hx)

/-- **Left-multiplication closure stability**: symmetric twin of
`subfunctorClosure_range_stable_of_prod_right` for $\mathrm{act} : H \times X \to X$. -/
theorem subfunctorClosure_range_stable_of_prod_left {S T C : CommAlgCat.{u} k}
    {X H Z : KFunctor k} (eX : coyonedaAlg S ≅ X) (eH : coyonedaAlg T ≅ H) [Module.Flat k T]
    (eZ : coyonedaAlg C ≅ Z) (m₀ : Z ⟶ X) (act : prodKFunctor H X ⟶ X)
    (hact : ∀ (R : CommAlgCat.{u} k) (h : H.obj R) {x : X.obj R},
      x ∈ (Subfunctor.range m₀).obj R → act.app R (h, x) ∈ (Subfunctor.range m₀).obj R)
    (R : CommAlgCat.{u} k) (h : H.obj R) {x : X.obj R}
    (hx : x ∈ (subfunctorClosure (Subfunctor.range m₀)).obj R) :
    act.app R (h, x) ∈ (subfunctorClosure (Subfunctor.range m₀)).obj R :=
  subfunctorClosure_range_stable_of_prod_right eX eH eZ m₀ ((prodSwapIso X H).hom ≫ act)
    (fun R' {_} hx' h' ↦ hact R' h' hx') R hx h

end FlatPullbackClosure
end AlgebraicGeometry

/-! ### 3. Minors, Minor Ideals, and Exterior Powers -/

namespace LinearMap
open _root_.LinearMap

section FinsuppMinors
variable {R : Type*} [CommRing R] {I J : Type*} [LinearOrder I] [LinearOrder J]

/-- Ordered $\ell \times \ell$ minor $\det(f_{P, Q}) \in R$ of $f : (I \to_0 R) \to_R (J \to_0 R)$
for $P \subseteq J$ and $Q \subseteq I$ with $|P| = |Q| = \ell$. -/
noncomputable def finsuppMinor {ℓ : ℕ} (f : (I →₀ R) →ₗ[R] (J →₀ R))
    (P : Finset J) (Q : Finset I) (hP : P.card = ℓ) (hQ : Q.card = ℓ) : R :=
  Matrix.det (Matrix.of fun a b : Fin ℓ ↦
    f (Finsupp.single (Q.orderEmbOfFin hQ b) 1) (P.orderEmbOfFin hP a))

/-- Ideal $\mathfrak{d}_\ell(f) \subseteq R$ generated by all $\ell \times \ell$ minors of $f$. -/
noncomputable def finsuppMinorIdeal (ℓ : ℕ) (f : (I →₀ R) →ₗ[R] (J →₀ R)) : Ideal R :=
  Ideal.span { r : R | ∃ (P : Finset J) (Q : Finset I) (hP : P.card = ℓ) (hQ : Q.card = ℓ),
    finsuppMinor f P Q hP hQ = r }
theorem finsuppMinor_mem_finsuppMinorIdeal {ℓ : ℕ} (f : (I →₀ R) →ₗ[R] (J →₀ R))
    (P : Finset J) (Q : Finset I) (hP : P.card = ℓ) (hQ : Q.card = ℓ) :
    finsuppMinor f P Q hP hQ ∈ finsuppMinorIdeal ℓ f :=
  Ideal.subset_span ⟨P, Q, hP, hQ, rfl⟩
@[simp] theorem finsuppMinorIdeal_le_iff {ℓ : ℕ} {f : (I →₀ R) →ₗ[R] (J →₀ R)} {𝔞 : Ideal R} :
    finsuppMinorIdeal ℓ f ≤ 𝔞 ↔
      ∀ (P : Finset J) (Q : Finset I) (hP : P.card = ℓ) (hQ : Q.card = ℓ),
        finsuppMinor f P Q hP hQ ∈ 𝔞 := by
  rw [finsuppMinorIdeal, Ideal.span_le]
  exact ⟨fun h P Q hP hQ ↦ h ⟨P, Q, hP, hQ, rfl⟩,
    by rintro h _ ⟨P, Q, hP, hQ, rfl⟩; exact h P Q hP hQ⟩

/-- The coordinate of $(\bigwedge^\ell f)(e_{Q'})$ along the standard exterior-power basis vector
$e_{P'}$ of $\bigwedge^\ell(J \to_0 R)$ equals `finsuppMinor f P Q hP hQ`. -/
theorem exteriorPower_repr_map_eq_finsuppMinor {ℓ : ℕ} (f : (I →₀ R) →ₗ[R] (J →₀ R))
    (P : Finset J) (Q : Finset I) (hP : P.card = ℓ) (hQ : Q.card = ℓ) :
    ((Finsupp.basisSingleOne (R := R) (ι := J)).exteriorPower ℓ).repr
        ((_root_.exteriorPower.map ℓ f)
          (((Finsupp.basisSingleOne (R := R) (ι := I)).exteriorPower ℓ)
            (Set.powersetCard.ofCard hQ)))
        (Set.powersetCard.ofCard hP) =
      finsuppMinor f P Q hP hQ := by
  rw [_root_.exteriorPower.basis_apply, _root_.exteriorPower.map_apply_ιMulti_family,
    _root_.exteriorPower.basis_repr_apply, _root_.exteriorPower.ιMulti_family,
    _root_.exteriorPower.ιMultiDual_apply_ιMulti]
  let A : Matrix (Fin ℓ) (Fin ℓ) R := Matrix.of fun a b : Fin ℓ ↦
    f (Finsupp.single (Q.orderEmbOfFin hQ b) 1) (P.orderEmbOfFin hP a)
  have hmat :
      (Matrix.of fun i j : Fin ℓ ↦
        (Finsupp.basisSingleOne (R := R) (ι := J)).coord
          (Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofCard hP) j)
          (((f ∘ Finsupp.basisSingleOne (R := R) (ι := I)) ∘
            Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofCard hQ)) i)) =
        A.transpose := by
    ext i j; simp [A, Set.powersetCard.ofFinEmbEquiv_symm_apply]
  rw [hmat, Matrix.det_transpose]; rfl

/-- All $\ell \times \ell$ minors of $f : (I \to_0 R) \to_R (J \to_0 R)$ vanish iff
$\bigwedge^\ell f = 0$. -/
theorem finsuppMinor_eq_zero_iff_exteriorPower_map_eq_zero {ℓ : ℕ}
    (f : (I →₀ R) →ₗ[R] (J →₀ R)) :
    (∀ (P : Finset J) (Q : Finset I) (hP : P.card = ℓ) (hQ : Q.card = ℓ),
        finsuppMinor f P Q hP hQ = 0) ↔
      _root_.exteriorPower.map ℓ f = 0 := by
  let bI := (Finsupp.basisSingleOne (R := R) (ι := I)).exteriorPower ℓ
  let bJ := (Finsupp.basisSingleOne (R := R) (ι := J)).exteriorPower ℓ
  refine ⟨fun h ↦ bI.ext fun ⟨Q, hQ⟩ ↦ bJ.repr.injective ?_, fun hf P Q hP hQ ↦ ?_⟩
  · ext ⟨P, hP⟩
    simp only [_root_.LinearMap.zero_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply]
    exact (exteriorPower_repr_map_eq_finsuppMinor f P Q hP hQ).trans (h P Q hP hQ)
  · rw [← exteriorPower_repr_map_eq_finsuppMinor f P Q hP hQ, hf]; simp

/-- The minor ideal $\mathfrak{d}_\ell(f)$ vanishes iff $\bigwedge^\ell f = 0$. -/
theorem finsuppMinorIdeal_eq_bot_iff_exteriorPower_map_eq_zero {ℓ : ℕ}
    (f : (I →₀ R) →ₗ[R] (J →₀ R)) :
    finsuppMinorIdeal ℓ f = ⊥ ↔ _root_.exteriorPower.map ℓ f = 0 := by
  rw [← le_bot_iff, finsuppMinorIdeal_le_iff]; simp only [Ideal.mem_bot]
  exact finsuppMinor_eq_zero_iff_exteriorPower_map_eq_zero f

/-- Vanishing of $\bigwedge^\ell$ is invariant under pre- and post-composition with arbitrary
$R$-linear equivalences (`AG_Paper.tex`, lines 2687--2690). -/
theorem exteriorPower_map_comp_linearEquiv_eq_zero_iff {M₁ M₂ N₁ N₂ : Type*}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₁]
    [Module R N₁] [AddCommGroup N₂] [Module R N₂] (ℓ : ℕ) (f : M₂ →ₗ[R] N₁) (e₁ : M₁ ≃ₗ[R] M₂)
    (e₂ : N₁ ≃ₗ[R] N₂) :
    _root_.exteriorPower.map ℓ (e₂.toLinearMap ∘ₗ f ∘ₗ e₁.toLinearMap) = 0 ↔
      _root_.exteriorPower.map ℓ f = 0 := by
  rw [_root_.exteriorPower.map_comp, _root_.exteriorPower.map_comp]
  refine ⟨fun h ↦ _root_.LinearMap.ext fun x ↦ ?_,
    fun hf ↦ by rw [hf, _root_.LinearMap.zero_comp, _root_.LinearMap.comp_zero]⟩
  have hx : (e₂.exteriorPower ℓ) ((_root_.exteriorPower.map ℓ f)
      ((e₁.exteriorPower ℓ) ((e₁.exteriorPower ℓ).symm x))) = 0 :=
    DFunLike.congr_fun h ((e₁.exteriorPower ℓ).symm x)
  rw [LinearEquiv.apply_symm_apply] at hx
  exact (e₂.exteriorPower ℓ).injective (hx.trans (map_zero _).symm)

/-- Ordered $\ell \times \ell$ minor of $f : R^n \to R^{\oplus \mathbb{N}}$
(`(Fin n → R) →ₗ[R] (ℕ →₀ R)`) for $P \subseteq \mathbb{N}$, $Q \subseteq \mathrm{Fin}\,n$ with
$|P| = |Q| = \ell$. -/
noncomputable def finToNatMinor {n ℓ : ℕ} (f : (Fin n → R) →ₗ[R] (ℕ →₀ R))
    (P : Finset ℕ) (Q : Finset (Fin n)) (hP : P.card = ℓ) (hQ : Q.card = ℓ) : R :=
  Matrix.det (Matrix.of fun a b : Fin ℓ ↦
    f (Pi.single (Q.orderEmbOfFin hQ b) 1) (P.orderEmbOfFin hP a))
theorem finToNatMinor_eq_finsuppMinor {n ℓ : ℕ} (f : (Fin n → R) →ₗ[R] (ℕ →₀ R))
    (P : Finset ℕ) (Q : Finset (Fin n)) (hP : P.card = ℓ) (hQ : Q.card = ℓ) :
    finToNatMinor f P Q hP hQ =
      finsuppMinor (f ∘ₗ (Finsupp.linearEquivFunOnFinite R R (Fin n)).toLinearMap) P Q hP hQ := by
  refine congrArg Matrix.det (Matrix.ext fun a b ↦ congrArg (fun v ↦ f v _) ?_)
  ext i; by_cases hi : i = Q.orderEmbOfFin hQ b <;> simp [hi]

/-- **Proposition (`\label{prop: minors vs wedge}`, `AG_Paper.tex`, lines 2703--2709)**: all
$\ell \times \ell$ minors of $f : R^n \to R^{\oplus \mathbb{N}}$ vanish iff
$\bigwedge^\ell f = 0$. -/
theorem finToNatMinor_eq_zero_iff_exteriorPower_map_eq_zero {n ℓ : ℕ}
    (f : (Fin n → R) →ₗ[R] (ℕ →₀ R)) :
    (∀ (P : Finset ℕ) (Q : Finset (Fin n)) (hP : P.card = ℓ) (hQ : Q.card = ℓ),
        finToNatMinor f P Q hP hQ = 0) ↔
      _root_.exteriorPower.map ℓ f = 0 := by
  let e : (Fin n →₀ R) ≃ₗ[R] (Fin n → R) := Finsupp.linearEquivFunOnFinite R R (Fin n)
  simp_rw [finToNatMinor_eq_finsuppMinor]
  rw [finsuppMinor_eq_zero_iff_exteriorPower_map_eq_zero]
  simpa using exteriorPower_map_comp_linearEquiv_eq_zero_iff ℓ f e (LinearEquiv.refl R (ℕ →₀ R))

/-- Basis-independent description of $\mathfrak{d}_\ell(f)$ via dual pairings on
$\bigwedge^\ell$. -/
theorem finsuppMinorIdeal_eq_span_dual_apply (ℓ : ℕ) (f : (I →₀ R) →ₗ[R] (J →₀ R)) :
    finsuppMinorIdeal ℓ f =
      Ideal.span { r : R | ∃ (x : ⋀[R]^ℓ (I →₀ R)) (φ : Module.Dual R (⋀[R]^ℓ (J →₀ R))),
        φ ((_root_.exteriorPower.map ℓ f) x) = r } := by
  let bI := (Finsupp.basisSingleOne (R := R) (ι := I)).exteriorPower ℓ
  let bJ := (Finsupp.basisSingleOne (R := R) (ι := J)).exteriorPower ℓ
  let F := _root_.exteriorPower.map ℓ f
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · refine finsuppMinorIdeal_le_iff.mpr fun P Q hP hQ ↦ ?_
    rw [← exteriorPower_repr_map_eq_finsuppMinor f P Q hP hQ]
    exact Ideal.subset_span
      ⟨bI (Set.powersetCard.ofCard hQ), bJ.coord (Set.powersetCard.ofCard hP), rfl⟩
  · rintro _ ⟨x, φ, rfl⟩
    have hbasis : ∀ q : Set.powersetCard I ℓ, φ (F (bI q)) ∈ finsuppMinorIdeal ℓ f := fun q ↦ by
      rw [← bJ.linearCombination_repr (F (bI q)), Finsupp.linearCombination_apply, Finsupp.sum,
        map_sum]
      refine sum_mem fun ⟨P, hP⟩ _ ↦ ?_
      rw [map_smul, smul_eq_mul]; refine Ideal.mul_mem_right (φ (bJ ⟨P, hP⟩)) _ ?_
      rcases q with ⟨Q, hQ⟩
      rw [show bJ.repr (F (bI ⟨Q, hQ⟩)) ⟨P, hP⟩ = finsuppMinor f P Q hP hQ from
        exteriorPower_repr_map_eq_finsuppMinor f P Q hP hQ]
      exact finsuppMinor_mem_finsuppMinorIdeal f P Q hP hQ
    rw [← bI.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
      map_sum]
    refine sum_mem fun q _ ↦ ?_
    rw [map_smul, map_smul, smul_eq_mul]; exact Ideal.mul_mem_left _ (bI.repr x q) (hbasis q)

/-- Pre- and post-composing $f$ with arbitrary linear maps can only shrink $\mathfrak{d}_\ell$. -/
theorem finsuppMinorIdeal_comp_le {I' J' : Type*} [LinearOrder I'] [LinearOrder J'] (ℓ : ℕ)
    (f : (I →₀ R) →ₗ[R] (J →₀ R)) (gI : (I' →₀ R) →ₗ[R] (I →₀ R))
    (gJ : (J →₀ R) →ₗ[R] (J' →₀ R)) :
    finsuppMinorIdeal ℓ (gJ ∘ₗ f ∘ₗ gI) ≤ finsuppMinorIdeal ℓ f := by
  rw [finsuppMinorIdeal_eq_span_dual_apply, finsuppMinorIdeal_eq_span_dual_apply, Ideal.span_le]
  rintro _ ⟨x, φ, rfl⟩
  exact Ideal.subset_span ⟨(_root_.exteriorPower.map ℓ gI) x, φ ∘ₗ _root_.exteriorPower.map ℓ gJ,
    by simp [_root_.exteriorPower.map_comp]⟩

/-- Invariance of the minor ideal $\mathfrak{d}_\ell(f)$ under source and target linear
equivalences. -/
@[simp] theorem finsuppMinorIdeal_comp_linearEquiv {I' J' : Type*} [LinearOrder I'] [LinearOrder J']
    (ℓ : ℕ) (f : (I →₀ R) →ₗ[R] (J →₀ R)) (eI : (I' →₀ R) ≃ₗ[R] (I →₀ R))
    (eJ : (J →₀ R) ≃ₗ[R] (J' →₀ R)) :
    finsuppMinorIdeal ℓ (eJ.toLinearMap ∘ₗ f ∘ₗ eI.toLinearMap) = finsuppMinorIdeal ℓ f := by
  refine le_antisymm (finsuppMinorIdeal_comp_le ℓ f eI.toLinearMap eJ.toLinearMap) ?_
  have hback := finsuppMinorIdeal_comp_le ℓ (eJ.toLinearMap ∘ₗ f ∘ₗ eI.toLinearMap)
    eI.symm.toLinearMap eJ.symm.toLinearMap
  have hcancel : eJ.symm.toLinearMap ∘ₗ (eJ.toLinearMap ∘ₗ f ∘ₗ eI.toLinearMap) ∘ₗ
      eI.symm.toLinearMap = f := by ext x j; simp
  rwa [hcancel] at hback

end FinsuppMinors

section FinsuppBaseChange
variable {R S : Type*} [CommRing R] [CommRing S] {I J : Type*}

/-- Pushforward of $f : (I \to_0 R) \to_R (J \to_0 R)$ along $\varphi : R \to S$ acting entrywise by
$\varphi$ on standard basis vectors. -/
noncomputable def finsuppMapRingHom (φ : R →+* S) (f : (I →₀ R) →ₗ[R] (J →₀ R)) :
    (I →₀ S) →ₗ[S] (J →₀ S) :=
  Finsupp.lsum S fun i : I ↦
    LinearMap.toSpanSingleton S (J →₀ S) (Finsupp.mapRange φ φ.map_zero (f (Finsupp.single i 1)))
@[simp, grind =] theorem finsuppMapRingHom_single (φ : R →+* S) (f : (I →₀ R) →ₗ[R] (J →₀ R))
    (i : I) (s : S) :
    finsuppMapRingHom φ f (Finsupp.single i s) =
      s • Finsupp.mapRange φ φ.map_zero (f (Finsupp.single i 1)) := by simp [finsuppMapRingHom]
@[grind =] theorem finsuppMapRingHom_single_one_apply (φ : R →+* S)
    (f : (I →₀ R) →ₗ[R] (J →₀ R)) (i : I) (j : J) :
    finsuppMapRingHom φ f (Finsupp.single i 1) j = φ (f (Finsupp.single i 1) j) := by
  simp [finsuppMapRingHom]

/-- Uniqueness of `finsuppMapRingHom φ f` from its standard-basis matrix entries. -/
theorem eq_finsuppMapRingHom_of_apply_single (φ : R →+* S) (f : (I →₀ R) →ₗ[R] (J →₀ R))
    {f' : (I →₀ S) →ₗ[S] (J →₀ S)}
    (hf' : ∀ (i : I) (j : J), f' (Finsupp.single i 1) j = φ (f (Finsupp.single i 1) j)) :
    f' = finsuppMapRingHom φ f := by
  refine Finsupp.lhom_ext fun i s ↦ Finsupp.ext fun j ↦ ?_
  rw [← Finsupp.smul_single_one i s, map_smul, map_smul, finsuppMapRingHom_single, one_smul,
    Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.mapRange_apply, hf' i j]

/-- Over an $R$-algebra $S$, `finsuppMapRingHom (algebraMap R S) f` agrees with `f.baseChange S`
conjugated by `Finsupp.baseChangeEquiv`. -/
theorem finsuppMapRingHom_algebraMap_eq_baseChange [Algebra R S] (f : (I →₀ R) →ₗ[R] (J →₀ R)) :
    finsuppMapRingHom (algebraMap R S) f =
      (Finsupp.baseChangeEquiv R S J).toLinearMap ∘ₗ
        f.baseChange S ∘ₗ (Finsupp.baseChangeEquiv R S I).symm.toLinearMap :=
  (eq_finsuppMapRingHom_of_apply_single (algebraMap R S) f fun i j ↦ by simp).symm
@[simp] theorem finsuppMapRingHom_id (f : (I →₀ R) →ₗ[R] (J →₀ R)) :
    finsuppMapRingHom (RingHom.id R) f = f :=
  (eq_finsuppMapRingHom_of_apply_single (RingHom.id R) f fun _ _ ↦ rfl).symm
theorem finsuppMapRingHom_comp {T : Type*} [CommRing T] (ψ : S →+* T) (φ : R →+* S)
    (f : (I →₀ R) →ₗ[R] (J →₀ R)) :
    finsuppMapRingHom (ψ.comp φ) f = finsuppMapRingHom ψ (finsuppMapRingHom φ f) :=
  (eq_finsuppMapRingHom_of_apply_single (ψ.comp φ) f fun i j ↦ by simp).symm

/-- `finsuppMapRingHom` commutes with composition of linear maps between free `Finsupp` modules. -/
theorem finsuppMapRingHom_comp_linearMap {K : Type*} (φ : R →+* S)
    (g : (J →₀ R) →ₗ[R] (K →₀ R)) (f : (I →₀ R) →ₗ[R] (J →₀ R)) :
    finsuppMapRingHom φ (g ∘ₗ f) = finsuppMapRingHom φ g ∘ₗ finsuppMapRingHom φ f := by
  have hsum : ∀ v : J →₀ R, (finsuppMapRingHom φ g) (Finsupp.mapRange φ φ.map_zero v) =
      Finsupp.mapRange φ φ.map_zero (g v) := fun v ↦ by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u w hu hw =>
      rw [Finsupp.mapRange_add φ.map_add, map_add, hu, hw, map_add,
        Finsupp.mapRange_add φ.map_add]
    | single j r =>
      rw [Finsupp.mapRange_single, finsuppMapRingHom_single, ← Finsupp.smul_single_one j r,
        map_smul]; ext k'; simp [smul_eq_mul]
  refine (eq_finsuppMapRingHom_of_apply_single φ (g ∘ₗ f) fun i k ↦ ?_).symm
  rw [_root_.LinearMap.comp_apply, _root_.LinearMap.comp_apply, finsuppMapRingHom_single, one_smul,
    hsum, Finsupp.mapRange_apply]

variable [LinearOrder I] [LinearOrder J]

/-- Pushing forward $f$ along $\varphi : R \to S$ maps every ordered $\ell \times \ell$ minor via
$\varphi$. -/
@[simp, grind =] theorem finsuppMinor_finsuppMapRingHom {ℓ : ℕ} (φ : R →+* S)
    (f : (I →₀ R) →ₗ[R] (J →₀ R)) (P : Finset J) (Q : Finset I) (hP : P.card = ℓ)
    (hQ : Q.card = ℓ) :
    finsuppMinor (finsuppMapRingHom φ f) P Q hP hQ = φ (finsuppMinor f P Q hP hQ) := by
  rw [finsuppMinor, finsuppMinor, RingHom.map_det]; congr 1; ext a b; simp

/-- Pushing forward $f$ along $\varphi : R \to S$ maps $\mathfrak{d}_\ell(f)$ to
$\varphi(\mathfrak{d}_\ell(f)) S$. -/
@[simp, grind =] theorem finsuppMinorIdeal_finsuppMapRingHom (ℓ : ℕ) (φ : R →+* S)
    (f : (I →₀ R) →ₗ[R] (J →₀ R)) :
    finsuppMinorIdeal ℓ (finsuppMapRingHom φ f) = Ideal.map φ (finsuppMinorIdeal ℓ f) := by
  rw [finsuppMinorIdeal, finsuppMinorIdeal, Ideal.map_span]; congr 1; ext s
  exact ⟨by rintro ⟨P, Q, hP, hQ, rfl⟩; exact ⟨_, ⟨P, Q, hP, hQ, rfl⟩,
      (finsuppMinor_finsuppMapRingHom φ f P Q hP hQ).symm⟩,
    by rintro ⟨_, ⟨P, Q, hP, hQ, rfl⟩, rfl⟩; exact ⟨P, Q, hP, hQ,
      finsuppMinor_finsuppMapRingHom φ f P Q hP hQ⟩⟩

/-- Entrywise form of `finsuppMinor_finsuppMapRingHom`. -/
theorem finsuppMinor_of_apply_single {ℓ : ℕ} (φ : R →+* S) (f : (I →₀ R) →ₗ[R] (J →₀ R))
    {f' : (I →₀ S) →ₗ[S] (J →₀ S)}
    (hf' : ∀ (i : I) (j : J), f' (Finsupp.single i 1) j = φ (f (Finsupp.single i 1) j))
    (P : Finset J) (Q : Finset I) (hP : P.card = ℓ) (hQ : Q.card = ℓ) :
    finsuppMinor f' P Q hP hQ = φ (finsuppMinor f P Q hP hQ) := by
  rw [eq_finsuppMapRingHom_of_apply_single φ f hf', finsuppMinor_finsuppMapRingHom]

/-- Entrywise form of `finsuppMinorIdeal_finsuppMapRingHom`. -/
theorem finsuppMinorIdeal_of_apply_single (ℓ : ℕ) (φ : R →+* S) (f : (I →₀ R) →ₗ[R] (J →₀ R))
    {f' : (I →₀ S) →ₗ[S] (J →₀ S)}
    (hf' : ∀ (i : I) (j : J), f' (Finsupp.single i 1) j = φ (f (Finsupp.single i 1) j)) :
    finsuppMinorIdeal ℓ f' = Ideal.map φ (finsuppMinorIdeal ℓ f) := by
  rw [eq_finsuppMapRingHom_of_apply_single φ f hf', finsuppMinorIdeal_finsuppMapRingHom]

end FinsuppBaseChange
end LinearMap

/-! ### 4. Faithfully Flat Descent of Coface-Invariant Ideals -/

namespace AlgebraicGeometry
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
universe u

section CofaceIdealDescent

private noncomputable def idealMapEquivOfFlat {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Module.Flat A B] (I : Ideal A) {K : Ideal B}
    (hK : Ideal.map (algebraMap A B) I = K) : B ⊗[A] I ≃ₗ[B] K := by
  let ψ : B ⊗[A] I →ₗ[B] B :=
    (Algebra.TensorProduct.rid A B B).toLinearMap ∘ₗ I.subtype.baseChange B
  have hψ_inj : Function.Injective ψ :=
    (Algebra.TensorProduct.rid A B B).injective.comp
      (Module.Flat.lTensor_preserves_injective_linearMap I.subtype I.subtype_injective)
  have hψ_tmul : ∀ (b : B) (x : I), ψ (b ⊗ₜ[A] x) = b * algebraMap A B x.1 := fun b x ↦ by
    change (Algebra.TensorProduct.rid A B B) (b ⊗ₜ[A] (x : A)) = b * algebraMap A B x.1
    rw [Algebra.TensorProduct.rid_tmul, Algebra.smul_def, mul_comm]
  have hrange : LinearMap.range ψ = K := by
    rw [← hK, Ideal.map, le_antisymm_iff]; refine ⟨?_, Ideal.span_le.mpr ?_⟩
    · rintro _ ⟨w, rfl⟩
      induction w using TensorProduct.inductionOn with
      | tmul b x => rw [hψ_tmul]; exact Ideal.mul_mem_left _ b (Ideal.subset_span ⟨x.1, x.2, rfl⟩)
      | add u v hu hv => rw [map_add]; exact add_mem hu hv
    · rintro _ ⟨a, ha, rfl⟩; exact ⟨1 ⊗ₜ[A] ⟨a, ha⟩, (hψ_tmul 1 ⟨a, ha⟩).trans (one_mul _)⟩
  exact (LinearEquiv.ofInjective ψ hψ_inj).trans (LinearEquiv.ofEq _ _ hrange)

private def idealMapLinear {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Module R A] [IsScalarTower R A A] [Module R B] [IsScalarTower R B B] (θ : A →+* B)
    (hθR : ∀ (r : R) (a : A), θ (r • a) = r • θ a) (I : Ideal A) {K : Ideal B}
    (hK : Ideal.map θ I = K) : I →ₗ[R] K where
  toFun x := ⟨θ x.1, hK ▸ Ideal.mem_map_of_mem θ x.2⟩
  map_add' x y := Subtype.ext (map_add θ x.1 y.1)
  map_smul' r x := Subtype.ext (hθR r x.1)

private theorem isAdapted_idealMapLinear_of_flat {R A B : Type*} [CommRing R] [CommRing A]
    [CommRing B] [Module R A] [IsScalarTower R A A] [Module R B] [IsScalarTower R B B]
    {θ : A →+* B} (hθR : ∀ (r : R) (a : A), θ (r • a) = r • θ a) (hθ : θ.Flat)
    (I : Ideal A) {K : Ideal B} (hK : Ideal.map θ I = K) :
    RingHom.IsAdapted θ (idealMapLinear θ hθR I hK) := by
  let _ : Algebra A B := θ.toAlgebra; have : Module.Flat A B := hθ
  let fA : I →ₗ[A] K :=
    { toFun := fun x : I ↦ ⟨θ x.1, hK ▸ Ideal.mem_map_of_mem θ x.2⟩
      map_add' := fun x y ↦ Subtype.ext (map_add θ x.1 y.1)
      map_smul' := fun a x ↦ Subtype.ext (map_mul θ a x.1) }
  have hbc : IsBaseChange B fA :=
    IsBaseChange.of_equiv (idealMapEquivOfFlat I hK) fun x ↦ Subtype.ext <| by
      change ((Algebra.TensorProduct.rid A B B) ((1 : B) ⊗ₜ[A] (x : A))) = θ x.1
      rw [Algebra.TensorProduct.rid_tmul, Algebra.smul_def, mul_one]; rfl
  exact (RingHom.isAdapted_algebraMap_iff (A := A) (B := B) fA).mpr hbc

private theorem flat_of_algEquiv_comp {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B]
    [CommRing C] [Algebra R A] [Algebra R B] [Algebra R C] {f : A →ₐ[R] B} {g : A →ₐ[R] C}
    (e : B ≃ₐ[R] C) (he : g = e.toAlgHom.comp f) (hf : f.toRingHom.Flat) : g.toRingHom.Flat := by
  rw [congrArg AlgHom.toRingHom he]
  exact (RingHom.Flat.comp_iff_of_bijective_left (g := e.toRingEquiv.toRingHom)
    e.bijective).mpr hf

private theorem flat_cofaceRight (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] : (Algebra.TensorProduct.cofaceRight R S).toRingHom.Flat :=
  flat_of_algEquiv_comp (Algebra.TensorProduct.comm R S S)
    (AlgHom.ext fun _ ↦ rfl) (Algebra.TensorProduct.includeLeft_flat R S S)

private theorem flat_cofaceThree₂ (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] : (Algebra.TensorProduct.cofaceThree₂ R S).toRingHom.Flat :=
  flat_of_algEquiv_comp
    ((Algebra.TensorProduct.assoc R R R S S S).trans
      ((Algebra.TensorProduct.congr AlgEquiv.refl (Algebra.TensorProduct.comm R S S)).trans
        (Algebra.TensorProduct.assoc R R R S S S).symm))
    (Algebra.TensorProduct.ext (AlgHom.ext fun s ↦ by simp) (AlgHom.ext fun t ↦ by simp))
    (Algebra.TensorProduct.includeLeft_flat R (S ⊗[R] S) S)

private theorem flat_cofaceThree₃ (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] : (Algebra.TensorProduct.cofaceThree₃ R S).toRingHom.Flat :=
  flat_of_algEquiv_comp
    ((Algebra.TensorProduct.comm R (S ⊗[R] S) S).trans
      (Algebra.TensorProduct.assoc R R R S S S).symm)
    (Algebra.TensorProduct.ext (AlgHom.ext fun s ↦ by simp) (AlgHom.ext fun t ↦ by simp))
    (Algebra.TensorProduct.includeLeft_flat R (S ⊗[R] S) S)

private theorem map_comap_eq_of_coface_eq_aux {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] {J : Ideal S}
    (hJ : Ideal.map (Algebra.TensorProduct.cofaceLeft R S).toRingHom J =
      Ideal.map (Algebra.TensorProduct.cofaceRight R S).toRingHom J) :
    Ideal.map (algebraMap R S) (Ideal.comap (algebraMap R S) J) = J := by
  refine le_antisymm Ideal.map_comap_le ?_
  let δ := Algebra.TensorProduct.cofaceLeft R S; let ε := Algebra.TensorProduct.cofaceRight R S
  let α := Algebra.TensorProduct.cofaceThree₁ R S; let β := Algebra.TensorProduct.cofaceThree₂ R S
  let γ := Algebra.TensorProduct.cofaceThree₃ R S
  let J₂ : Ideal (S ⊗[R] S) := Ideal.map δ.toRingHom J
  let J₃ : Ideal ((S ⊗[R] S) ⊗[R] S) := Ideal.map α.toRingHom J₂
  have hαδ : α.comp δ = β.comp δ := AlgHom.ext fun s ↦ by simp [α, β, δ]
  have hαε : α.comp ε = γ.comp δ := AlgHom.ext fun s ↦ by simp [α, γ, δ, ε]
  have hβε : β.comp ε = γ.comp ε := AlgHom.ext fun s ↦ by simp [β, γ, ε]
  have hJ₃_β : Ideal.map β.toRingHom J₂ = J₃ := by
    dsimp only [J₂, J₃]; rw [Ideal.map_map, Ideal.map_map,
      show β.toRingHom.comp δ.toRingHom = (β.comp δ).toRingHom from rfl, ← hαδ]; rfl
  have hJ₃_γ : Ideal.map γ.toRingHom J₂ = J₃ := by
    dsimp only [J₂, J₃]; rw [Ideal.map_map, show γ.toRingHom.comp δ.toRingHom = (γ.comp δ).toRingHom
      from rfl, ← hαε, show (α.comp ε).toRingHom = α.toRingHom.comp ε.toRingHom from rfl,
      ← Ideal.map_map, hJ.symm]
  let d := idealMapLinear (R := R) δ.toRingHom δ.toLinearMap.map_smul J (K := J₂) rfl
  let e := idealMapLinear (R := R) ε.toRingHom ε.toLinearMap.map_smul J (K := J₂) hJ.symm
  have hbc : IsBaseChange S (LinearMap.ker (d - e)).subtype :=
    @Module.FaithfullyFlat.isBaseChange_ker_sub_of_isAdapted R S J J₂ J₃ _ _ _ _ _ _ _
      ⟨fun r u x ↦ Subtype.ext (smul_mul_assoc r u x.1)⟩ _ _ _
      ⟨fun r u x ↦ Subtype.ext (smul_mul_assoc r u x.1)⟩ _ _ _
      ⟨fun r u x ↦ Subtype.ext (smul_mul_assoc r u x.1)⟩ d e _ _ _
      (isAdapted_idealMapLinear_of_flat δ.toLinearMap.map_smul
        (Algebra.TensorProduct.includeLeft_flat R S S) J rfl)
      (isAdapted_idealMapLinear_of_flat ε.toLinearMap.map_smul (flat_cofaceRight R S) J hJ.symm)
      (isAdapted_idealMapLinear_of_flat α.toLinearMap.map_smul
        (Algebra.TensorProduct.includeLeft_flat R (S ⊗[R] S) S) J₂ rfl)
      (isAdapted_idealMapLinear_of_flat β.toLinearMap.map_smul (flat_cofaceThree₂ R S) J₂ hJ₃_β)
      (isAdapted_idealMapLinear_of_flat γ.toLinearMap.map_smul (flat_cofaceThree₃ R S) J₂ hJ₃_γ)
      (LinearMap.ext fun x ↦ Subtype.ext (AlgHom.congr_fun hαδ x.1))
      (LinearMap.ext fun x ↦ Subtype.ext (AlgHom.congr_fun hαε x.1))
      (LinearMap.ext fun x ↦ Subtype.ext (AlgHom.congr_fun hβε x.1))
  have hmem : ∀ w : S ⊗[R] LinearMap.ker (d - e),
      ((LinearMap.ker (d - e)).subtype.liftBaseChange S w : S) ∈
        Ideal.map (algebraMap R S) (Ideal.comap (algebraMap R S) J) := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | tmul s x =>
      obtain ⟨r, hr⟩ :=
        (Module.FaithfullyFlat.mem_range_algebraMap_iff_tmul_one_eq_one_tmul R S (x.1 : S)).mpr
          (congrArg Subtype.val (sub_eq_zero.mp x.2))
      have hr_comap : r ∈ Ideal.comap (algebraMap R S) J := by
        change algebraMap R S r ∈ J; rw [hr]; exact x.1.2
      change s * (x.1 : S) ∈ Ideal.map (algebraMap R S) (Ideal.comap (algebraMap R S) J)
      rw [← hr]; exact Ideal.mul_mem_left _ s (Ideal.mem_map_of_mem (algebraMap R S) hr_comap)
    | add u v hu hv => rw [map_add, Submodule.coe_add]; exact add_mem hu hv
  intro y hy; obtain ⟨w, hw⟩ := (IsBaseChange.iff_liftBaseChange_bijective.mp hbc).2 ⟨y, hy⟩
  rw [← show ((LinearMap.ker (d - e)).subtype.liftBaseChange S w : S) = y from
    congrArg Subtype.val hw]
  exact hmem w

variable {k : Type u} [CommRing k]

/-- **Faithfully flat descent of coface-invariant ideals**: if $\varphi : R \to S$ in
`CommAlgCat.{u} k` is faithfully flat and $\mathrm{pushoutInl}(J) = \mathrm{pushoutInr}(J)$ in
$S \otimes_R S$, then $\varphi(\varphi^{-1}(J)) S = J$. -/
theorem map_comap_eq_of_pushout_map_eq {R S : CommAlgCat.{u} k} {φ : R ⟶ S}
    (hφ : φ.hom.toRingHom.FaithfullyFlat) {J : Ideal S}
    (hJ : Ideal.map (pushoutInl φ φ).hom.toRingHom J =
      Ideal.map (pushoutInr φ φ).hom.toRingHom J) :
    Ideal.map φ.hom.toRingHom (Ideal.comap φ.hom.toRingHom J) = J := by
  let _ : Algebra R S := φ.hom.toRingHom.toAlgebra; have : Module.FaithfullyFlat R S := hφ
  exact map_comap_eq_of_coface_eq_aux hJ

/-- For faithfully flat $\varphi : R \to S$ and coface-invariant $J \subseteq S$ with
$\mathfrak{r} = \varphi^{-1}(J)$, $\psi \in \mathcal{V}(\mathfrak{r})(A)$ iff
$\mathrm{pushoutInr}\,\psi\,\varphi \in \mathcal{V}(J)(A \otimes_R S)$. -/
theorem mem_zeroLocusSubfunctor_comap_iff_pushoutInr {R S : CommAlgCat.{u} k} {φ : R ⟶ S}
    (hφ : φ.hom.toRingHom.FaithfullyFlat) {J : Ideal S}
    (hJ : Ideal.map (pushoutInl φ φ).hom.toRingHom J =
      Ideal.map (pushoutInr φ φ).hom.toRingHom J) (A : CommAlgCat.{u} k) (ψ : R ⟶ A) :
    ψ ∈ (zeroLocusSubfunctor R (Ideal.comap φ.hom.toRingHom J)).obj A ↔
      pushoutInr ψ φ ∈ (zeroLocusSubfunctor S J).obj (pushoutAlg ψ φ) := by
  refine ⟨fun hψ ↦ ?_, fun hpush r hr ↦ ?_⟩
  · rw [mem_zeroLocusSubfunctor_iff, ← map_comap_eq_of_pushout_map_eq hφ hJ,
      Ideal.map_le_iff_le_comap]; intro r hr
    have hcomm := congrArg (fun f : R ⟶ pushoutAlg ψ φ ↦ f.hom r) (pushout_condition ψ φ).symm
    change (φ ≫ pushoutInr ψ φ).hom r = 0; rw [hcomm]; change (pushoutInl ψ φ).hom (ψ.hom r) = 0
    have hr0 : ψ.hom r = 0 := hψ hr; rw [hr0, map_zero]
  · apply (RingHom.FaithfullyFlat.includeLeft_tensorProduct ψ.hom.toRingHom hφ).injective
    rw [map_zero]
    have hcomm := congrArg (fun f : R ⟶ pushoutAlg ψ φ ↦ f.hom r) (pushout_condition ψ φ)
    change (ψ ≫ pushoutInl ψ φ).hom r = 0; rw [hcomm]; exact hpush hr

/-- Symmetric twin of `mem_zeroLocusSubfunctor_comap_iff_pushoutInr` for
$\mathrm{pushoutInl}\,\varphi\,\psi : S \to S \otimes_R A$. -/
theorem mem_zeroLocusSubfunctor_comap_iff_pushoutInl {R S : CommAlgCat.{u} k} {φ : R ⟶ S}
    (hφ : φ.hom.toRingHom.FaithfullyFlat) {J : Ideal S}
    (hJ : Ideal.map (pushoutInl φ φ).hom.toRingHom J =
      Ideal.map (pushoutInr φ φ).hom.toRingHom J) (A : CommAlgCat.{u} k) (ψ : R ⟶ A) :
    ψ ∈ (zeroLocusSubfunctor R (Ideal.comap φ.hom.toRingHom J)).obj A ↔
      pushoutInl φ ψ ∈ (zeroLocusSubfunctor S J).obj (pushoutAlg φ ψ) := by
  rw [mem_zeroLocusSubfunctor_comap_iff_pushoutInr hφ hJ A ψ]
  let _ : Algebra R S := φ.hom.toRingHom.toAlgebra; let _ : Algebra R A := ψ.hom.toRingHom.toAlgebra
  let _ : IsScalarTower k R S := .of_algHom φ.hom; let _ : IsScalarTower k R A := .of_algHom ψ.hom
  let e : pushoutAlg ψ φ ≅ pushoutAlg φ ψ :=
    CommAlgCat.isoMk ((Algebra.TensorProduct.comm R A S).restrictScalars k)
  have he : pushoutInr ψ φ ≫ e.hom = pushoutInl φ ψ := CommAlgCat.hom_ext (AlgHom.ext fun _ ↦ rfl)
  refine ⟨fun h ↦ he ▸ (zeroLocusSubfunctor S J).map e.hom h, fun h ↦ ?_⟩
  have h' : (pushoutInr ψ φ ≫ e.hom) ≫ e.inv = pushoutInr ψ φ := by simp
  rw [← h', he]; exact (zeroLocusSubfunctor S J).map e.inv h

/-- Packaged faithfully flat descent of a coface-invariant ideal $J \subseteq S$ along faithfully
flat $\varphi : R \to S$, setting $\mathfrak{r} = \varphi^{-1}(J)$. -/
theorem exists_ideal_zeroLocus_iff_of_coface_eq {R S : CommAlgCat.{u} k} {φ : R ⟶ S}
    (hφ : φ.hom.toRingHom.FaithfullyFlat) {J : Ideal S}
    (hJ : Ideal.map (pushoutInl φ φ).hom.toRingHom J =
      Ideal.map (pushoutInr φ φ).hom.toRingHom J) :
    Ideal.map φ.hom.toRingHom (Ideal.comap φ.hom.toRingHom J) = J ∧
      (∀ A ψ, ψ ∈ (zeroLocusSubfunctor R (Ideal.comap φ.hom.toRingHom J)).obj A ↔
        pushoutInl φ ψ ∈ (zeroLocusSubfunctor S J).obj (pushoutAlg φ ψ)) ∧
      (∀ A ψ, ψ ∈ (zeroLocusSubfunctor R (Ideal.comap φ.hom.toRingHom J)).obj A ↔
        pushoutInr ψ φ ∈ (zeroLocusSubfunctor S J).obj (pushoutAlg ψ φ)) :=
  ⟨map_comap_eq_of_pushout_map_eq hφ hJ, mem_zeroLocusSubfunctor_comap_iff_pushoutInl hφ hJ,
    mem_zeroLocusSubfunctor_comap_iff_pushoutInr hφ hJ⟩

/-- `IsFppfHom` specialization of `exists_ideal_zeroLocus_iff_of_coface_eq`. -/
theorem IsFppfHom.exists_ideal_zeroLocus_iff_of_coface_eq {R S : CommAlgCat.{u} k} {φ : R ⟶ S}
    (hφ : IsFppfHom φ) {J : Ideal S}
    (hJ : Ideal.map (pushoutInl φ φ).hom.toRingHom J =
      Ideal.map (pushoutInr φ φ).hom.toRingHom J) :
    Ideal.map φ.hom.toRingHom (Ideal.comap φ.hom.toRingHom J) = J ∧
      (∀ A ψ, ψ ∈ (zeroLocusSubfunctor R (Ideal.comap φ.hom.toRingHom J)).obj A ↔
        pushoutInl φ ψ ∈ (zeroLocusSubfunctor S J).obj (pushoutAlg φ ψ)) ∧
      (∀ A ψ, ψ ∈ (zeroLocusSubfunctor R (Ideal.comap φ.hom.toRingHom J)).obj A ↔
        pushoutInr ψ φ ∈ (zeroLocusSubfunctor S J).obj (pushoutAlg ψ φ)) :=
  AlgebraicGeometry.exists_ideal_zeroLocus_iff_of_coface_eq hφ.1 hJ

end CofaceIdealDescent
end AlgebraicGeometry
end Papers.arxiv_2112_00327
end
