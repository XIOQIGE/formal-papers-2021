module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahima Tounkara, "Simplicial Burnside
   ring", arXiv:2109.12620, https://arxiv.org/abs/2109.12620. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Localization.PrimeInt
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.RingTheory.TensorProduct.Basic
public import Papers.arxiv_2109_12620.RingStructure

import PaperLib.RingTheory.KrullDimension.Product
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.RingTheory.KrullDimension.Integral

/-!
# Ghost Maps, Ring Properties, Rational Isomorphism, and Congruence Exact Sequences

This module formalizes Section 3 (Proposition 3.1 ``, Remark 3.2, Corollary 3.3,
Notation 3.4, and Proposition 3.5, lines 627–763) of Ibrahima Tounkara, *Simplicial Burnside ring*
(`arXiv:2109.12620v1`), under standard Lean axioms.

## Main declarations

In `Papers.arxiv_2109_12620`:
- Prop. 3.1 & Remark 3.2: `Papers.arxiv_2109_12620.simplexMarkRingHom`,
  `Papers.arxiv_2109_12620.ghostMap`, `Papers.arxiv_2109_12620.ghostMap_injective`,
  `Papers.arxiv_2109_12620.exists_unique_minimal_ringHom_eq_mark`,
  `Papers.arxiv_2109_12620.ringHom_eq_iff_ker_eq`, `simplexMark_prodSimplex`,
  `sliceOrbitBasis`, `finite_quotient_ghostMap_range`, `isIntegral_ghostMap`,
  `surjective_primeSpectrum_comap_ghostMap`, and `ringKrullDim_simplicialBurnside_eq_one`.
- Corollary 3.3 & Prop. 3.5: `Papers.arxiv_2109_12620.ghostMapRatAlgEquiv`,
  `exists_unique_ratAlgHom_eq_simplexMarkOrbit`, `simplexMarkOrbitRatAlgHom_eq_iff`,
  `simplexMarkOrbitRatAlgHom_mk_eq_iff`, `ghostDualBasis`, `weylOrbitSlice`, `obsMapInf`,
  `Papers.arxiv_2109_12620.exact_ghostMap_obsMapInf`, `ghostMapAtPrime`, `obsMapAtPrime`,
  `Papers.arxiv_2109_12620.exact_ghostMapAtPrime_obsMapAtPrime`, and cokernel equivalences.

## Source correspondence

- `Simplicial_Burnside.tex` (`arXiv:2109.12620v1`, §3, L627–763):
  Prop. 3.1 `` (L629–663), Remark 3.2 & Cor. 3.3 (L665–685), Notation 3.4 &
  Prop. 3.5 (L687–763).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2109_12620

open CategoryTheory
open scoped TensorProduct Pointwise Papers.arxiv_2109_12620

universe u

private lemma sliceOrbit_mk_out {n : ℕ} {G : Type u} [Group G] (o : SliceOrbit n G) :
    SliceOrbit.mk o.out = o := Quotient.out_eq o

/-! ### Mark ring homomorphisms and the ghost map -/

section GhostMapProp

variable {n : ℕ} {G : Type u} [Group G] [Finite G]

/-- Scoped finiteness of the Weyl group $W_G(\bar{\mathcal{S}}) = N_G(\bar{\mathcal{S}})/S_0$. -/
noncomputable scoped instance instFiniteSliceWeylGroup {S : Slice n G} :
    Finite (SliceWeylGroup S) := Quotient.finite _

/-- Simplicial marks are multiplicative with respect to the binary product of $(n, G)$-simplices:
$\phi_{\bar{\mathcal{S}}}(X \times Y) = \phi_{\bar{\mathcal{S}}}(X) \cdot
\phi_{\bar{\mathcal{S}}}(Y)$. -/
@[simp] theorem simplexMark_prodSimplex (S : Slice n G) (X Y : SimplicialGSet n G) :
    simplexMark S (prodSimplex X Y) = simplexMark S X * simplexMark S Y := by
  simp_rw [simplexMark_eq_card_invSet]; rw [← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun ⟨⟨x, y⟩, h⟩ ↦
        (⟨x, mem_invSet_iff.mpr fun i s ↦ congrArg Prod.fst ((mem_invSet_iff.mp h i) s)⟩,
         ⟨y, mem_invSet_iff.mpr fun i s ↦ congrArg Prod.snd ((mem_invSet_iff.mp h i) s)⟩)
      invFun := fun ⟨x, y⟩ ↦ ⟨(x.1, y.1), mem_invSet_iff.mpr fun i s ↦
        Prod.ext ((mem_invSet_iff.mp x.2 i) s) ((mem_invSet_iff.mp y.2 i) s)⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- The mark ring homomorphism $\phi_{\bar{\mathcal{S}}} : B_n(G) \to+* \mathbb{Z}$ associated to
an $n$-slice $\bar{\mathcal{S}} \in \Pi_n(G)$. -/
noncomputable def simplexMarkRingHom (S : Slice n G) : SimplicialBurnside n G →+* ℤ where
  toAddMonoidHom := simplexMarkAddHom S
  map_one' := by
    change simplexMarkAddHom S 1 = 1
    rw [one_eq_pi_unitSimplex, simplexMarkAddHom_pi, simplexMark_unitSimplex]; rfl
  map_mul' a b := by
    change simplexMarkAddHom S (a * b) = simplexMarkAddHom S a * simplexMarkAddHom S b
    induction a using SimplicialBurnside.induction_on with
    | zero => simp | neg _ ha => simp [ha] | add _ _ ha hb => simp [add_mul, ha, hb]
    | pi_mem X => induction b using SimplicialBurnside.induction_on with
      | zero => simp | neg _ hb => simp [hb] | add _ _ hb₁ hb₂ => simp [mul_add, hb₁, hb₂]
      | pi_mem Y => simp [← pi_prodSimplex]

@[simp] lemma simplexMarkRingHom_toAddMonoidHom (S : Slice n G) :
    (simplexMarkRingHom S : SimplicialBurnside n G →+ ℤ) = simplexMarkAddHom S := by rfl

lemma simplexMarkRingHom_apply (S : Slice n G) (x : SimplicialBurnside n G) :
    simplexMarkRingHom S x = simplexMarkAddHom S x := by rfl

@[simp] lemma simplexMarkRingHom_pi (S : Slice n G) (X : SimplicialGSet n G) :
    simplexMarkRingHom S (pi X) = (simplexMark S X : ℤ) := simplexMarkAddHom_pi S X

@[simp] lemma simplexMarkRingHom_sliceGen (S T : Slice n G) :
    simplexMarkRingHom S (sliceGen T) = (simplexMark S (quotientSimplex T) : ℤ) :=
  simplexMarkAddHom_sliceGen S T

@[simp] lemma simplexMarkRingHom_smul (g : G) (S : Slice n G) :
    simplexMarkRingHom (g • S) = simplexMarkRingHom S :=
  RingHom.toAddMonoidHom_injective (simplexMarkAddHom_smul g S)

lemma simplexMarkRingHom_eq_of_isConjSlice {S T : Slice n G} (h : IsConjSlice S T) :
    simplexMarkRingHom S = simplexMarkRingHom T :=
  RingHom.toAddMonoidHom_injective (simplexMarkAddHom_eq_of_isConjSlice h)

/-- The mark ring homomorphism $\phi_o : B_n(G) \to+* \mathbb{Z}$ associated to a slice orbit
$o \in [\Pi_n(G)]$. -/
noncomputable def simplexMarkOrbitRingHom (o : SliceOrbit n G) : SimplicialBurnside n G →+* ℤ :=
  simplexMarkRingHom o.out

lemma simplexMarkOrbitRingHom_def (o : SliceOrbit n G) :
    simplexMarkOrbitRingHom o = simplexMarkRingHom o.out := by rfl

@[simp] lemma simplexMarkOrbitRingHom_mk (S : Slice n G) :
    simplexMarkOrbitRingHom (SliceOrbit.mk S) = simplexMarkRingHom S :=
  simplexMarkRingHom_eq_of_isConjSlice (SliceOrbit.mk_eq_mk_iff.mp (sliceOrbit_mk_out _))

private lemma sliceOrbitGen_eq_sliceGen_out (o : SliceOrbit n G) :
    sliceOrbitGen o = sliceGen o.out := by rw [← sliceOrbitGen_mk o.out, sliceOrbit_mk_out]

@[simp] lemma simplexMarkOrbitRingHom_sliceOrbitGen (o₁ o₂ : SliceOrbit n G) :
    simplexMarkOrbitRingHom o₁ (sliceOrbitGen o₂) =
      (simplexMark o₁.out (quotientSimplex o₂.out) : ℤ) := by
  rw [sliceOrbitGen_eq_sliceGen_out, simplexMarkOrbitRingHom_def, simplexMarkRingHom_sliceGen]

end GhostMapProp

/-- The ghost homomorphism $\Phi_n^G : B_n(G) \to+* \prod_{o \in [\Pi_n(G)]} \mathbb{Z}$ given by
the product of all mark ring homomorphisms. -/
noncomputable def ghostMap (n : ℕ) (G : Type u) [Group G] [Finite G] :
    SimplicialBurnside n G →+* (SliceOrbit n G → ℤ) :=
  RingHom.pi (simplexMarkOrbitRingHom (n := n) (G := G))

section GhostMapBasis

variable {n : ℕ} {G : Type u} [Group G] [Finite G]

lemma ghostMap_def :
    ghostMap n G = RingHom.pi (simplexMarkOrbitRingHom (n := n) (G := G)) := by rfl

@[simp] lemma ghostMap_apply (x : SimplicialBurnside n G) (o : SliceOrbit n G) :
    ghostMap n G x o = simplexMarkOrbitRingHom o x := by rfl

private lemma weylGroup_card_pos (S : Slice n G) : 0 < Nat.card (SliceWeylGroup S) :=
  @Nat.card_pos _ ⟨1⟩ (Quotient.finite _)

private lemma simplexMark_self_pos (S : Slice n G) : 0 < simplexMark S (quotientSimplex S) := by
  rw [simplexMark_self_eq_card_weylGroup]; exact weylGroup_card_pos S

private lemma le_of_simplexMark_quotientSimplex_ne_zero {S T : Slice n G}
    (h : simplexMark S (quotientSimplex T) ≠ 0) : SliceOrbit.mk S ≤ SliceOrbit.mk T := by
  have _ := Finite.of_equiv _ (homQuotientSimplexEquivInvSet S (quotientSimplex T)).symm
  rw [simplexMark_def] at h; exact SliceOrbit.mk_le_mk_iff.mpr
    (nonempty_hom_quotientSimplex_iff.mp (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero h)).1)

private lemma le_of_simplexMark_out_ne_zero {o₁ o₂ : SliceOrbit n G}
    (h : simplexMark o₁.out (quotientSimplex o₂.out) ≠ 0) : o₁ ≤ o₂ :=
  sliceOrbit_mk_out o₁ ▸ sliceOrbit_mk_out o₂ ▸ le_of_simplexMark_quotientSimplex_ne_zero h

private lemma eq_of_le_of_sum_card_ge {o₁ o₂ : SliceOrbit n G} (hle : o₁ ≤ o₂)
    (hge : ∑ i, Nat.card (o₂.out i) ≤ ∑ i, Nat.card (o₁.out i)) : o₁ = o₂ := by
  obtain ⟨g, hg⟩ := isSubconjSlice_iff.mp (SliceOrbit.mk_le_mk_iff.mp
    (sliceOrbit_mk_out o₁ ▸ sliceOrbit_mk_out o₂ ▸ hle))
  have hle_i : ∀ i ∈ Finset.univ, Nat.card ((g • o₁.out) i) ≤ Nat.card (o₂.out i) :=
    fun i _ ↦ Subgroup.card_le_of_le (hg i)
  have h1 : ∑ i, Nat.card ((g • o₁.out) i) = ∑ i, Nat.card (o₁.out i) := Finset.sum_congr rfl
    fun i _ ↦ Nat.card_congr (Subgroup.equivSMul (MulAut.conj g) (o₁.out i)).symm.toEquiv
  have heq := (Finset.sum_eq_sum_iff_of_le hle_i).mp
    (le_antisymm (Finset.sum_le_sum hle_i) (h1.symm ▸ hge))
  rw [← sliceOrbit_mk_out o₁, ← sliceOrbit_mk_out o₂]
  exact SliceOrbit.mk_eq_mk_iff.mpr <| isConjSlice_iff.mpr ⟨g, DFunLike.ext _ _ fun i ↦
    Subgroup.eq_of_le_of_card_ge (hg i) (heq i (Finset.mem_univ i)).ge⟩

private lemma exists_maximal_sliceOrbit (P : SliceOrbit n G → Prop) (hne : ∃ o, P o) :
    ∃ o₀ : SliceOrbit n G, P o₀ ∧ ∀ o : SliceOrbit n G, P o → o₀ ≤ o → o = o₀ := by
  classical
  obtain ⟨o₀, ho₀, hmax⟩ := (Finset.univ.filter P).exists_max_image
    (fun o : SliceOrbit n G ↦ ∑ i, Nat.card (o.out i))
    ⟨hne.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.choose_spec⟩⟩
  exact ⟨o₀, (Finset.mem_filter.mp ho₀).2, fun o ho hle ↦
    (eq_of_le_of_sum_card_ge hle (hmax o (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩))).symm⟩

private lemma exists_minimal_sliceOrbit (P : SliceOrbit n G → Prop) (hne : ∃ o, P o) :
    ∃ o₀ : SliceOrbit n G, Minimal P o₀ := by
  classical
  obtain ⟨o₀, ho₀, hmin⟩ := (Finset.univ.filter P).exists_min_image
    (fun o : SliceOrbit n G ↦ ∑ i, Nat.card (o.out i))
    ⟨hne.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.choose_spec⟩⟩
  exact ⟨o₀, (Finset.mem_filter.mp ho₀).2, fun o ho hle ↦
    (eq_of_le_of_sum_card_ge hle (hmin o (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩))).ge⟩

private lemma coeffs_zero_of_forall_simplexMarkOrbitRingHom_eq_zero {c : SliceOrbit n G → ℤ}
    (h : ∀ o' : SliceOrbit n G,
      simplexMarkOrbitRingHom o' (∑ o : SliceOrbit n G, c o • sliceOrbitGen o) = 0) : c = 0 := by
  classical
  by_contra hc
  obtain ⟨o₀, hco₀, hmax⟩ := exists_maximal_sliceOrbit (c · ≠ 0) (Function.ne_iff.mp hc)
  have heval := h o₀
  rw [map_sum, Finset.sum_eq_single o₀ (fun o _ hne' ↦ if hco : c o = 0 then by simp [hco] else
      have hm : simplexMark o₀.out (quotientSimplex o.out) = 0 :=
        by_contra fun hmnz ↦ hne' (hmax o hco (le_of_simplexMark_out_ne_zero hmnz))
      by simp [simplexMarkOrbitRingHom_sliceOrbitGen, hm])
    (fun h' ↦ (h' (Finset.mem_univ o₀)).elim),
    map_zsmul, zsmul_eq_mul, simplexMarkOrbitRingHom_sliceOrbitGen] at heval
  exact hco₀ ((mul_eq_zero.mp heval).resolve_right
    (Int.natCast_ne_zero.mpr (simplexMark_self_pos o₀.out).ne'))

/-- The orbit slice generators $\langle o \rangle_G$ indexed by $[\Pi_n(G)]$ are
$\mathbb{Z}$-linearly independent in $B_n(G)$. -/
theorem linearIndependent_sliceOrbitGen :
    LinearIndependent ℤ (sliceOrbitGen (n := n) (G := G)) :=
  Fintype.linearIndependent_iff.mpr fun _ hc ↦
    congrFun (coeffs_zero_of_forall_simplexMarkOrbitRingHom_eq_zero fun o' ↦ by rw [hc, map_zero])

end GhostMapBasis

/-- The canonical $\mathbb{Z}$-basis of $B_n(G)$ indexed by slice orbits $o \in [\Pi_n(G)]$. -/
noncomputable def sliceOrbitBasis (n : ℕ) (G : Type u) [Group G] [Finite G] :
    Module.Basis (SliceOrbit n G) ℤ (SimplicialBurnside n G) :=
  Module.Basis.mk linearIndependent_sliceOrbitGen <| by
    rw [← AddSubgroup.toIntSubmodule_closure, closure_range_sliceOrbitGen_eq_top]; exact le_rfl

section GhostMapResults

variable {n : ℕ} {G : Type u} [Group G] [Finite G]

@[simp] theorem sliceOrbitBasis_apply (o : SliceOrbit n G) :
    sliceOrbitBasis n G o = sliceOrbitGen o := Module.Basis.mk_apply _ _ o

/-- Burnside's theorem for simplicial Burnside rings: the ghost homomorphism
$\Phi_n^G : B_n(G) \to+* \prod_{o \in [\Pi_n(G)]} \mathbb{Z}$ is injective. -/
theorem ghostMap_injective : Function.Injective (ghostMap n G) := by
  refine (RingHom.injective_iff_ker_eq_bot (ghostMap n G)).mpr (eq_bot_iff.mpr fun x hx ↦ ?_)
  have hrepr : ∑ o, (sliceOrbitBasis n G).repr x o • sliceOrbitGen o = x := by
    simpa only [sliceOrbitBasis_apply] using (sliceOrbitBasis n G).sum_repr x
  have hc0 := coeffs_zero_of_forall_simplexMarkOrbitRingHom_eq_zero fun o' ↦ by
    rw [hrepr, ← ghostMap_apply]; exact congrFun (RingHom.mem_ker.mp hx) o'
  rw [← hrepr, hc0]; simp

private lemma prod_weylCard_smul_mem_range_of_lowerSet (s : Finset (SliceOrbit n G))
    (hs : IsLowerSet (s : Set (SliceOrbit n G))) (y : SliceOrbit n G → ℤ)
    (hy : ∀ o ∉ s, y o = 0) :
    ((∏ o ∈ s, Nat.card (SliceWeylGroup o.out) : ℕ) : ℤ) • y ∈
      (ghostMap n G).toAddMonoidHom.range := by
  classical
  induction s using Finset.strongInduction generalizing y with | H s ih =>
  by_cases hs0 : s = ∅
  · subst hs0; simp [show y = 0 from funext fun o ↦ hy o (Finset.notMem_empty o)]
  · obtain ⟨o₀, ho₀, hmax⟩ := exists_maximal_sliceOrbit (· ∈ s)
      (Finset.nonempty_iff_ne_empty.mpr hs0)
    let d₀ : ℤ := Nat.card (SliceWeylGroup o₀.out); let s' := s.erase o₀
    let y' : SliceOrbit n G → ℤ := d₀ • y - y o₀ • ghostMap n G (sliceOrbitGen o₀)
    have hs' : IsLowerSet (s' : Set (SliceOrbit n G)) := fun x _ hzx hx ↦ by
      rw [Finset.mem_coe, Finset.mem_erase] at hx ⊢
      exact ⟨fun hz0 ↦ hx.1 (hmax x hx.2 (by rwa [← hz0])), hs hzx hx.2⟩
    have hy' : ∀ o ∉ s', y' o = 0 := fun o ho ↦
      if hoo : o = o₀ then by subst hoo; simp [y', d₀, simplexMark_self_eq_card_weylGroup]; ring
      else
        have hos : o ∉ s := fun hmem ↦ ho (Finset.mem_erase.mpr ⟨hoo, hmem⟩)
        by simp [y', d₀, hy o hos, show simplexMark o.out (quotientSimplex o₀.out) = 0 from
          by_contra fun hnz ↦ hos (hs (le_of_simplexMark_out_ne_zero hnz) ho₀)]
    let P' : ℤ := (∏ o ∈ s', Nat.card (SliceWeylGroup o.out) : ℕ)
    have hprod : ((∏ o ∈ s, Nat.card (SliceWeylGroup o.out) : ℕ) : ℤ) = P' * d₀ := by
      simp only [P', d₀, s']; rw [← Finset.mul_prod_erase s _ ho₀, mul_comm]; push_cast; rfl
    rw [hprod, show (P' * d₀) • y = P' • y' + (P' * y o₀) • ghostMap n G (sliceOrbitGen o₀) by
      ext o; simp only [y', Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring]
    exact AddSubgroup.add_mem _ (ih s' (Finset.erase_ssubset ho₀) hs' y' hy')
      ⟨(P' * y o₀) • sliceOrbitGen o₀, map_zsmul (ghostMap n G) _ _⟩

/-- The cokernel $(C_n(G) / \mathrm{im}(\Phi_n^G))$ of the ghost map is finite as an abelian
group. -/
theorem finite_quotient_ghostMap_range :
    Finite ((SliceOrbit n G → ℤ) ⧸ (ghostMap n G).toAddMonoidHom.range) := by
  classical
  let N : ℕ := ∏ o : SliceOrbit n G, Nat.card (SliceWeylGroup o.out)
  let _ : NeZero N := ⟨(Finset.prod_pos fun o _ ↦ weylGroup_card_pos o.out).ne'⟩
  refine Finite.of_surjective (fun z : SliceOrbit n G → ZMod N ↦
    QuotientAddGroup.mk' _ fun o ↦ ((z o).val : ℤ)) fun q ↦ ?_
  induction q using QuotientAddGroup.induction_on with | _ y =>
  have hkill : (N : ℤ) • (fun o ↦ (y o - ((y o : ZMod N).val : ℤ)) / (N : ℤ)) ∈
      (ghostMap n G).toAddMonoidHom.range :=
    prod_weylCard_smul_mem_range_of_lowerSet Finset.univ (fun _ _ _ _ ↦ Finset.mem_univ _)
      _ (fun _ h ↦ (h (Finset.mem_univ _)).elim)
  refine ⟨fun o ↦ (y o : ZMod N), (QuotientAddGroup.mk'_eq_mk' _).mpr ⟨_, hkill, funext fun o ↦ ?_⟩⟩
  have hdvd : (N : ℤ) ∣ (y o - ((y o : ZMod N).val : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Int.mul_ediv_cancel' hdvd]; ring

private lemma sliceGen_const_top_eq_one :
    sliceGen (OrderHom.const (Fin (n + 1)) (⊤ : Subgroup G)) = 1 := by
  rw [sliceGen_def, one_eq_pi_unitSimplex]
  exact pi_congr (Iso.symm
    { hom :=
        { app := fun _ ↦
            { hom := FintypeCat.homMk (fun _ ↦ ((1 : G) : G ⧸ (⊤ : Subgroup G)))
              comm := fun _ ↦ FintypeCat.hom_ext _ _ fun _ ↦
                Quotient.sound ((QuotientGroup.leftRel_apply).mpr (Subgroup.mem_top _)) }
          naturality := fun _ _ _ ↦ Action.hom_ext _ _ (FintypeCat.hom_ext _ _ fun _ ↦ rfl) }
      inv :=
        { app := fun _ ↦ { hom := FintypeCat.homMk (fun _ ↦ PUnit.unit), comm := fun _ ↦ rfl }
          naturality := fun _ _ _ ↦ Action.hom_ext _ _ (FintypeCat.hom_ext _ _ fun _ ↦ rfl) }
      hom_inv_id := NatTrans.ext <| funext fun _ ↦ Action.hom_ext _ _ <|
        FintypeCat.hom_ext _ _ fun _ ↦ rfl
      inv_hom_id := NatTrans.ext <| funext fun _ ↦ Action.hom_ext _ _ <|
        FintypeCat.hom_ext _ _ fun q ↦ Quotient.inductionOn q fun _ ↦
          Quotient.sound ((QuotientGroup.leftRel_apply).mpr (Subgroup.mem_top _)) })

omit [Finite G] in
private lemma doubleCoset_eq_of_le_smul {S T : Slice n G} {g₁ g₂ : G} (hle : S ≤ g₁ • T)
    (heq : DoubleCoset.mk (S 0) (T 0) g₁ = DoubleCoset.mk (S 0) (T 0) g₂) :
    (g₁ : G ⧸ T 0) = (g₂ : G ⧸ T 0) ∧ g₁ • T = g₂ • T := by
  obtain ⟨s, hs, t, ht, hg⟩ := DoubleCoset.eq.mp heq
  have hs_conj : g₁⁻¹ * s * g₁ ∈ T 0 := by
    simpa [smul_slice_apply, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
      MulAut.conj_inv_apply] using hle 0 hs
  refine ⟨QuotientGroup.eq.mpr <| hg ▸ (show g₁⁻¹ * (s * g₁ * t) = (g₁⁻¹ * s * g₁) * t by group) ▸
      (T 0).mul_mem hs_conj ht,
    by rw [hg, mul_smul, mul_smul, smul_slice_eq_self_of_mem_bot ht,
      smul_slice_eq_self_of_mem_bot (hle 0 hs)]⟩

/-- For any integral domain $R$ and any ring homomorphism $\varphi : B_n(G) \to+* R$, there exists a
unique slice orbit $\bar{\mathcal{K}} \in [\Pi_n(G)]$ minimal with respect to $\preceq_G$ among
those with $\varphi(\langle \bar{\mathcal{K}} \rangle_G) \neq 0$, and $\varphi(x) =
\phi_{\bar{\mathcal{K}}}(x) \cdot 1_R$ for every $x \in B_n(G)$. -/
theorem exists_unique_minimal_ringHom_eq_mark {R : Type*} [CommRing R] [IsDomain R]
    (φ : SimplicialBurnside n G →+* R) :
    (∃! oK : SliceOrbit n G, Minimal (fun o ↦ φ (sliceOrbitGen o) ≠ 0) oK) ∧
      ∀ oK : SliceOrbit n G, Minimal (fun o ↦ φ (sliceOrbitGen o) ≠ 0) oK →
        ∀ x : SimplicialBurnside n G,
          φ x = Int.castRingHom R (simplexMarkOrbitRingHom oK x) := by
  classical
  have hfac : ∀ oK : SliceOrbit n G, Minimal (fun o ↦ φ (sliceOrbitGen o) ≠ 0) oK →
      ∀ x : SimplicialBurnside n G,
        φ x = Int.castRingHom R (simplexMarkOrbitRingHom oK x) := by
    intro oK hmin
    have hgen : ∀ T : Slice n G,
        φ (sliceGen T) = Int.castRingHom R (simplexMarkRingHom oK.out (sliceGen T)) := fun T ↦ by
      let S := oK.out
      have hS_ne : φ (sliceGen S) ≠ 0 := by rw [← sliceOrbitGen_eq_sliceGen_out]; exact hmin.1
      have hmul : φ (sliceGen S) * φ (sliceGen T) = ∑ d : DoubleCoset.Quotient (S 0 : Set G)
          (T 0 : Set G), φ (sliceGen (infSlice S (d.out • T))) := by
        rw [← map_mul, sliceGen_mul_sliceGen_eq_sum_doubleCoset_out, map_sum]
      have hterm : ∀ d : DoubleCoset.Quotient (S 0 : Set G) (T 0 : Set G),
          φ (sliceGen (infSlice S (d.out • T))) =
            if S ≤ d.out • T then φ (sliceGen S) else 0 := fun d ↦ by
        let I := infSlice S (d.out • T)
        by_cases hle : S ≤ d.out • T
        · have hinf : I = S :=
            DFunLike.ext _ _ fun i ↦ (infSlice_apply S _ i).trans (inf_eq_left.mpr (hle i))
          simp [I, hle, hinf]
        · simp only [hle, ↓reduceIte]; by_contra hnz
          have hle_inf : I ≤ S := fun i ↦ (infSlice_apply S _ i).symm ▸ inf_le_left
          have hle_orb : SliceOrbit.mk I ≤ oK := sliceOrbit_mk_out oK ▸ SliceOrbit.mk_le_mk_iff.mpr
            (isSubconjSlice_iff.mpr ⟨1, by simpa using hle_inf⟩)
          obtain ⟨g, hg⟩ := isConjSlice_iff.mp (SliceOrbit.mk_eq_mk_iff.mp ((le_antisymm hle_orb
            (hmin.2 (by dsimp only; rw [sliceOrbitGen_mk]; exact hnz) hle_orb)).trans
            (sliceOrbit_mk_out oK).symm))
          have heq_inf : I = S := DFunLike.ext _ _ fun i ↦ Subgroup.eq_of_le_of_card_ge (hle_inf i)
            (by rw [← Nat.card_congr (Subgroup.equivSMul (MulAut.conj g) (I i)).symm.toEquiv,
              ← smul_slice_apply g, hg])
          exact hle fun i x hx ↦ ((infSlice_apply S _ i).symm ▸
            (heq_inf ▸ hx : x ∈ I i) : x ∈ S i ⊓ (d.out • T) i).2
      simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul] at hmul
      let eDC : { d : DoubleCoset.Quotient (S 0 : Set G) (T 0 : Set G) // S ≤ d.out • T } ≃
          { q : G ⧸ T 0 // ∀ g : G, (g : G ⧸ T 0) = q → S ≤ g • T } :=
        { toFun := fun ⟨d, hd⟩ ↦ ⟨(d.out : G ⧸ T 0), fun g hg ↦ calc
            S ≤ d.out • T := hd
            _ = d.out • ((d.out⁻¹ * g) • T) := by
              rw [smul_slice_eq_self_of_mem_bot (QuotientGroup.eq.mp hg.symm)]
            _ = g • T := by simp [← mul_smul]⟩
          invFun := fun ⟨q, hq⟩ ↦ let d := DoubleCoset.mk (S 0) (T 0) q.out
            let hqout := hq q.out (Quotient.out_eq q)
            ⟨d, (doubleCoset_eq_of_le_smul hqout (Quotient.out_eq d).symm).2 ▸ hqout⟩
          left_inv := fun ⟨d, _⟩ ↦ Subtype.ext <| (DoubleCoset.eq.mpr ⟨1, (S 0).one_mem, _, by
              simpa [mul_inv_rev, inv_inv] using (T 0).inv_mem
                (QuotientGroup.eq.mp (Quotient.out_eq (d.out : G ⧸ T 0)).symm),
              by rw [one_mul, mul_inv_cancel_left]⟩).trans (Quotient.out_eq d)
          right_inv := fun ⟨q, hq⟩ ↦ Subtype.ext <| (doubleCoset_eq_of_le_smul
            (hq q.out (Quotient.out_eq q))
            (Quotient.out_eq (DoubleCoset.mk (S 0) (T 0) q.out)).symm).1.symm.trans
            (Quotient.out_eq q) }
      let _ : Fintype { q : G ⧸ T 0 // ∀ g : G, (g : G ⧸ T 0) = q → S ≤ g • T } :=
        Fintype.ofFinite _
      rw [show (Finset.univ.filter fun d : DoubleCoset.Quotient (S 0 : Set G) (T 0 : Set G) ↦
            S ≤ d.out • T).card = simplexMark S (quotientSimplex T) by
        rw [simplexMark_quotientSimplex_eq_card_forall, Nat.card_eq_fintype_card,
          ← Fintype.card_subtype]; exact Fintype.card_congr eDC] at hmul
      exact mul_right_cancel₀ hS_ne (by simpa [mul_comm, simplexMarkRingHom_sliceGen] using hmul)
    intro x; obtain ⟨c, rfl⟩ := exists_sum_sliceOrbitGen x
    simp [sliceOrbitGen_eq_sliceGen_out, simplexMarkOrbitRingHom_def, hgen]
  obtain ⟨oK, hmin⟩ := exists_minimal_sliceOrbit (fun o ↦ φ (sliceOrbitGen o) ≠ 0)
    ⟨SliceOrbit.mk (OrderHom.const (Fin (n + 1)) (⊤ : Subgroup G)), by
      rw [sliceOrbitGen_mk, sliceGen_const_top_eq_one, map_one]; exact one_ne_zero⟩
  refine ⟨⟨oK, hmin, fun o₂ hmin₂ ↦ le_antisymm
    (le_of_simplexMark_out_ne_zero fun h0 ↦ hmin.1 (by simp [hfac o₂ hmin₂, h0]))
    (le_of_simplexMark_out_ne_zero fun h0 ↦ hmin₂.1 (by simp [hfac oK hmin, h0]))⟩, hfac⟩

/-- Two ring homomorphisms $\varphi, \varphi' : B_n(G) \to+* R$ into an integral domain $R$
coincide if and only if they have the same kernel (Remark 3.2(1)). -/
theorem ringHom_eq_iff_ker_eq {R : Type*} [CommRing R] [IsDomain R]
    (φ φ' : SimplicialBurnside n G →+* R) :
    φ = φ' ↔ RingHom.ker φ = RingHom.ker φ' := by
  refine ⟨fun h ↦ h ▸ rfl, fun hker ↦ ?_⟩
  obtain ⟨⟨o₁, hmin₁, _⟩, hfac₁_all⟩ := exists_unique_minimal_ringHom_eq_mark φ
  obtain ⟨⟨o₂, hmin₂, _⟩, hfac₂_all⟩ := exists_unique_minimal_ringHom_eq_mark φ'
  have hfac₁ := hfac₁_all o₁ hmin₁
  have hfac₂ := hfac₂_all o₂ hmin₂
  have h12 : φ (sliceOrbitGen o₂) ≠ 0 := fun h0 ↦ hmin₂.1 <| by
    have hm : sliceOrbitGen o₂ ∈ RingHom.ker φ' := hker ▸ RingHom.mem_ker.mpr h0
    exact RingHom.mem_ker.mp hm
  have h21 : φ' (sliceOrbitGen o₁) ≠ 0 := fun h0 ↦ hmin₁.1 <| by
    have hm : sliceOrbitGen o₁ ∈ RingHom.ker φ := hker.symm ▸ RingHom.mem_ker.mpr h0
    exact RingHom.mem_ker.mp hm
  have hle₁ : o₁ ≤ o₂ := le_of_simplexMark_out_ne_zero fun h0 ↦ h12 <| by
    simpa [simplexMarkOrbitRingHom_sliceOrbitGen, h0] using hfac₁ (sliceOrbitGen o₂)
  have hle₂ : o₂ ≤ o₁ := le_of_simplexMark_out_ne_zero fun h0 ↦ h21 <| by
    simpa [simplexMarkOrbitRingHom_sliceOrbitGen, h0] using hfac₂ (sliceOrbitGen o₁)
  have ho : o₁ = o₂ := le_antisymm hle₁ hle₂
  subst ho
  ext x
  rw [hfac₁ x, hfac₂ x]

/-! ### Ring-theoretic consequences (finiteness, reducedness, Krull dimension) -/

/-- As a $\mathbb{Z}$-module, $B_n(G)$ is finitely generated. -/
instance instModuleFiniteSimplicialBurnside : Module.Finite ℤ (SimplicialBurnside n G) :=
  Module.Finite.of_basis (sliceOrbitBasis n G)

/-- $B_n(G)$ is a Noetherian ring for every finite group $G$. -/
instance instIsNoetherianRingSimplicialBurnside : IsNoetherianRing (SimplicialBurnside n G) :=
  isNoetherianRing_iff.mpr (isNoetherian_of_tower ℤ inferInstance)

/-- $B_n(G)$ is a reduced ring for every finite group $G$. -/
instance instIsReducedSimplicialBurnside : IsReduced (SimplicialBurnside n G) := by
  rw [isReduced_iff]; intro x ⟨k, hk⟩; refine ghostMap_injective ?_
  rw [map_zero]; exact IsNilpotent.eq_zero ⟨k, by rw [← map_pow, hk, map_zero]⟩

/-- The kernel of each mark ring homomorphism $\phi_o : B_n(G) \to+* \mathbb{Z}$ is a prime
ideal of $B_n(G)$. -/
theorem forall_isPrime_ker_simplexMarkOrbitRingHom :
    ∀ o : SliceOrbit n G, (RingHom.ker (simplexMarkOrbitRingHom (n := n) (G := G) o)).IsPrime :=
  fun o ↦ RingHom.ker_isPrime (simplexMarkOrbitRingHom o)

/-- The intersection of all prime kernels $\ker \phi_o$ over $o \in [\Pi_n(G)]$ is zero. -/
theorem iInf_ker_simplexMarkOrbitRingHom_eq_bot :
    (⨅ o : SliceOrbit n G, RingHom.ker (simplexMarkOrbitRingHom (n := n) (G := G) o)) = ⊥ :=
  eq_bot_iff.mpr fun _ hx ↦ Ideal.mem_bot.mpr <| ghostMap_injective <| by
    rw [map_zero]; exact funext fun o ↦ RingHom.mem_ker.mp (Ideal.mem_iInf.mp hx o)

/-- The ghost homomorphism $\Phi_n^G : B_n(G) \to+* \prod_{o \in [\Pi_n(G)]} \mathbb{Z}$ is an
integral ring homomorphism. -/
theorem isIntegral_ghostMap : RingHom.IsIntegral (ghostMap n G) := by
  classical
  intro y; let q : Polynomial ℤ := ∏ o : SliceOrbit n G, (Polynomial.X - Polynomial.C (y o))
  refine ⟨q.map (Int.castRingHom _),
    (Polynomial.monic_prod_of_monic _ _ fun o _ ↦ Polynomial.monic_X_sub_C (y o)).map _, ?_⟩
  rw [Polynomial.eval₂_map, RingHom.ext_int ((ghostMap n G).comp
    (Int.castRingHom (SimplicialBurnside n G))) (Int.castRingHom (SliceOrbit n G → ℤ))]
  change Polynomial.eval₂RingHom (Int.castRingHom (SliceOrbit n G → ℤ)) y q = 0
  rw [map_prod]; ext o'; rw [Finset.prod_apply, Pi.zero_apply]
  refine Finset.prod_eq_zero (Finset.mem_univ o') ?_
  rw [map_sub, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Polynomial.eval₂_C, eq_intCast,
    Pi.sub_apply]
  change y o' - ((y o' : ℤ) : SliceOrbit n G → ℤ) o' = 0; simp

/-- The algebra extension induced by $\Phi_n^G : B_n(G) \to+* \prod_{o \in [\Pi_n(G)]}
\mathbb{Z}$ is integral. -/
theorem algebra_isIntegral_of_ghostMap :
    @Algebra.IsIntegral (SimplicialBurnside n G) (SliceOrbit n G → ℤ) _ _
      (ghostMap n G).toAlgebra := by
  let _ := (ghostMap n G).toAlgebra; exact Algebra.isIntegral_def.mpr isIntegral_ghostMap

/-- By Cohen–Seidenberg going-up, the induced map on prime spectra
$\mathrm{Spec}(\Phi_n^G) : \mathrm{Spec}(C_n(G)) \to \mathrm{Spec}(B_n(G))$ is surjective. -/
theorem surjective_primeSpectrum_comap_ghostMap :
    Function.Surjective (PrimeSpectrum.comap (ghostMap n G)) := by
  let _ := (ghostMap n G).toAlgebra
  let _ : Algebra.IsIntegral (SimplicialBurnside n G) (SliceOrbit n G → ℤ) :=
    algebra_isIntegral_of_ghostMap
  intro p
  obtain ⟨Q, _, hQ, hunder⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p.asIdeal
    (⊥ : Ideal (SliceOrbit n G → ℤ))
    (by rw [Ideal.under_def (SimplicialBurnside n G) (⊥ : Ideal (SliceOrbit n G → ℤ)),
          ← RingHom.ker_eq_comap_bot]
        change RingHom.ker (ghostMap n G) ≤ _
        rw [(RingHom.injective_iff_ker_eq_bot _).mp ghostMap_injective]; exact bot_le)
  exact ⟨⟨Q, hQ⟩, PrimeSpectrum.ext hunder⟩

/-- The Krull dimension of $C_n(G) = \prod_{o \in [\Pi_n(G)]} \mathbb{Z}$ equals $1$. -/
theorem ringKrullDim_pi_int_eq_one : ringKrullDim (SliceOrbit n G → ℤ) = 1 := by
  rw [ringKrullDim_pi]; simp only [IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField]
  let _ : Nonempty (SliceOrbit n G) := ⟨SliceOrbit.mk ⊤⟩; exact ciSup_const

/-- The Krull dimension of the $n$-simplicial Burnside ring $B_n(G)$ equals $1$. -/
theorem ringKrullDim_simplicialBurnside_eq_one : ringKrullDim (SimplicialBurnside n G) = 1 := by
  let _ := (ghostMap n G).toAlgebra
  let _ : Algebra.IsIntegral (SimplicialBurnside n G) (SliceOrbit n G → ℤ) :=
    algebra_isIntegral_of_ghostMap
  let _ : FaithfulSMul (SimplicialBurnside n G) (SliceOrbit n G → ℤ) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr ghostMap_injective
  rw [← TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul
    (R := SimplicialBurnside n G) (S := SliceOrbit n G → ℤ)]
  exact ringKrullDim_pi_int_eq_one

end GhostMapResults

/-! ### Rational ghost isomorphism over $\mathbb{Q}$ -/

private lemma rat_mul_lcm_den {ι : Type*} [Finite ι] (f : ι → ℚ) :
    ∃ (D : ℕ) (k : ι → ℤ), 0 < D ∧ ∀ i, (k i : ℚ) = (D : ℚ) * f i := by
  let _ := Fintype.ofFinite ι; let D : ℕ := ∏ i : ι, (f i).den
  refine ⟨D, fun i ↦ (f i).num * ((D / (f i).den : ℕ) : ℤ),
    Finset.prod_pos fun i _ ↦ (f i).pos, fun i ↦ ?_⟩
  rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    (Nat.cast_ne_zero.mpr (f i).pos.ne'), mul_div_assoc', mul_comm ((f i).num : ℚ),
    ← mul_div_assoc', Rat.num_div_den]

/-- Rational extension $\mathbb{Q} \Phi_n^G : \mathbb{Q} \otimes_{\mathbb{Z}} B_n(G) \to_a
\prod_{o \in [\Pi_n(G)]} \mathbb{Q}$ of the ghost homomorphism. -/
noncomputable def ghostMapRatAlgHom (n : ℕ) (G : Type u) [Group G] [Finite G] :
    (ℚ ⊗[ℤ] SimplicialBurnside n G) →ₐ[ℚ] (SliceOrbit n G → ℚ) :=
  Algebra.TensorProduct.lift (Algebra.ofId ℚ (SliceOrbit n G → ℚ))
    (RingHom.pi fun o : SliceOrbit n G ↦
      (Int.castRingHom ℚ).comp (simplexMarkOrbitRingHom o)).toIntAlgHom
    (fun _ _ ↦ Commute.all _ _)

@[simp] theorem ghostMapRatAlgHom_tmul {n : ℕ} {G : Type u} [Group G] [Finite G]
    (q : ℚ) (x : SimplicialBurnside n G) (o : SliceOrbit n G) :
    ghostMapRatAlgHom n G (q ⊗ₜ[ℤ] x) o = q * (ghostMap n G x o : ℚ) := by
  rw [ghostMapRatAlgHom, Algebra.TensorProduct.lift_tmul]; simp [RingHom.toIntAlgHom_apply]

/-- The rational ghost map $\mathbb{Q} \Phi_n^G$ is an isomorphism of $\mathbb{Q}$-algebras. -/
noncomputable def ghostMapRatAlgEquiv (n : ℕ) (G : Type u) [Group G] [Finite G] :
    (ℚ ⊗[ℤ] SimplicialBurnside n G) ≃ₐ[ℚ] (SliceOrbit n G → ℚ) :=
  AlgEquiv.ofBijective (ghostMapRatAlgHom n G) <| by
    classical
    refine ⟨(injective_iff_map_eq_zero' (ghostMapRatAlgHom n G)).mpr fun z ↦
        ⟨fun hz ↦ ?_, fun h ↦ by rw [h, map_zero]⟩, fun f ↦ ?_⟩
    · let b := (sliceOrbitBasis n G).baseChange ℚ
      obtain ⟨D, k, hD, hk⟩ := rat_mul_lcm_den (b.repr z)
      let x : SimplicialBurnside n G := ∑ o, k o • sliceOrbitGen o
      have hDz : (D : ℚ) • z = (1 : ℚ) ⊗ₜ[ℤ] x := calc (D : ℚ) • z
        _ = (D : ℚ) • ∑ o, b.repr z o • ((1 : ℚ) ⊗ₜ[ℤ] sliceOrbitGen o) := by
            congr 1; simpa [b, sliceOrbitBasis_apply] using (b.sum_repr z).symm
        _ = ∑ o, (k o : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] sliceOrbitGen o) := by
            rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun o _ ↦ by rw [smul_smul, hk o]
        _ = (1 : ℚ) ⊗ₜ[ℤ] x := by
            simp only [x, TensorProduct.tmul_sum]; exact Finset.sum_congr rfl fun o _ ↦ by
              rw [Int.cast_smul_eq_zsmul ℚ, TensorProduct.smul_tmul', TensorProduct.smul_tmul]
      have hx0 : x = 0 := ghostMap_injective <| by
        rw [map_zero]; ext o
        have ho := congrFun (by rw [← hDz, map_smul, hz, smul_zero] :
          ghostMapRatAlgHom n G ((1 : ℚ) ⊗ₜ[ℤ] x) = 0) o
        rwa [ghostMapRatAlgHom_tmul, one_mul, Pi.zero_apply, Int.cast_eq_zero] at ho
      exact (smul_eq_zero.mp (by rw [hDz, hx0, TensorProduct.tmul_zero])).resolve_left
        (Nat.cast_ne_zero.mpr hD.ne')
    · obtain ⟨D, y, hD, hy⟩ := rat_mul_lcm_den f
      let N : ℕ := ∏ o : SliceOrbit n G, Nat.card (SliceWeylGroup o.out)
      have hN : 0 < N := Finset.prod_pos fun o _ ↦ weylGroup_card_pos o.out
      obtain ⟨x, hx⟩ := prod_weylCard_smul_mem_range_of_lowerSet Finset.univ
        (fun _ _ _ _ ↦ Finset.mem_univ _) y (fun _ h ↦ (h (Finset.mem_univ _)).elim)
      refine ⟨(((D * N : ℕ) : ℚ)⁻¹) ⊗ₜ[ℤ] x, funext fun o ↦ ?_⟩
      have hxo : (ghostMap n G x o : ℤ) = (N : ℤ) * y o := by
        simpa [N, Pi.smul_apply, smul_eq_mul] using congrFun hx o
      rw [ghostMapRatAlgHom_tmul, hxo, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, hy o]
      field_simp [Nat.cast_ne_zero.mpr hN.ne', Nat.cast_ne_zero.mpr hD.ne']

section RationalGhostLemmas

variable {n : ℕ} {G : Type u} [Group G] [Finite G]

@[simp] theorem ghostMapRatAlgEquiv_toAlgHom :
    (ghostMapRatAlgEquiv n G : (ℚ ⊗[ℤ] SimplicialBurnside n G) →ₐ[ℚ] (SliceOrbit n G → ℚ)) =
      ghostMapRatAlgHom n G := by rfl

theorem ghostMapRatAlgEquiv_apply (z : ℚ ⊗[ℤ] SimplicialBurnside n G) :
    ghostMapRatAlgEquiv n G z = ghostMapRatAlgHom n G z := by rfl

/-- Rational extension $\mathbb{Q} \phi_o : \mathbb{Q} \otimes_{\mathbb{Z}} B_n(G) \to_a
\mathbb{Q}$ of the mark ring homomorphism associated to $o \in [\Pi_n(G)]$. -/
noncomputable def simplexMarkOrbitRatAlgHom (o : SliceOrbit n G) :
    (ℚ ⊗[ℤ] SimplicialBurnside n G) →ₐ[ℚ] ℚ :=
  (Pi.evalAlgHom ℚ (fun _ : SliceOrbit n G ↦ ℚ) o).comp (ghostMapRatAlgHom n G)

@[simp] theorem simplexMarkOrbitRatAlgHom_tmul (o : SliceOrbit n G) (q : ℚ)
    (x : SimplicialBurnside n G) : simplexMarkOrbitRatAlgHom o (q ⊗ₜ[ℤ] x) =
      q * (simplexMarkOrbitRingHom o x : ℚ) := by simp [simplexMarkOrbitRatAlgHom]

/-- Every $\mathbb{Q}$-algebra homomorphism $\mathbb{Q} \otimes_{\mathbb{Z}} B_n(G) \to_a
\mathbb{Q}$ equals $\mathbb{Q}\phi_o$ for a unique slice orbit $o \in [\Pi_n(G)]$. -/
theorem exists_unique_ratAlgHom_eq_simplexMarkOrbit
    (φ : (ℚ ⊗[ℤ] SimplicialBurnside n G) →ₐ[ℚ] ℚ) :
    ∃! o : SliceOrbit n G, φ = simplexMarkOrbitRatAlgHom o := by
  let ψ : SimplicialBurnside n G →+* ℚ :=
    φ.toRingHom.comp (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ)).toRingHom
  obtain ⟨⟨o, hmin, _⟩, hfac_all⟩ := exists_unique_minimal_ringHom_eq_mark ψ
  have hfac := hfac_all o hmin
  refine ⟨o, ?_, fun o₂ h ↦ ?_⟩
  · ext x; simpa [ψ] using hfac x
  · subst h; have heq : ∀ o' : SliceOrbit n G, simplexMark o.out (quotientSimplex o'.out) =
        simplexMark o₂.out (quotientSimplex o'.out) := fun o' ↦ by
      simpa [ψ, simplexMarkOrbitRingHom_sliceOrbitGen] using (hfac (sliceOrbitGen o')).symm
    exact le_antisymm
      (le_of_simplexMark_out_ne_zero (by rw [← heq o]; exact (simplexMark_self_pos o.out).ne'))
      (le_of_simplexMark_out_ne_zero (by rw [heq o₂]; exact (simplexMark_self_pos o₂.out).ne'))

/-- Orbit injectivity for rational mark homomorphisms:
$\mathbb{Q}\phi_{o_1} = \mathbb{Q}\phi_{o_2}$ if and only if $o_1 = o_2$. -/
theorem simplexMarkOrbitRatAlgHom_eq_iff (o₁ o₂ : SliceOrbit n G) :
    simplexMarkOrbitRatAlgHom o₁ = simplexMarkOrbitRatAlgHom o₂ ↔ o₁ = o₂ :=
  ⟨fun h ↦ (exists_unique_ratAlgHom_eq_simplexMarkOrbit
      (simplexMarkOrbitRatAlgHom o₁)).unique rfl h,
    fun h ↦ h ▸ rfl⟩

/-- Conjugacy criterion for rational mark homomorphisms (Corollary 3.3 follow-up): for
$n$-slices $\bar{\mathcal{S}}, \bar{\mathcal{T}} \in \Pi_n(G)$,
$\mathbb{Q}\phi_{\bar{\mathcal{S}}} = \mathbb{Q}\phi_{\bar{\mathcal{T}}}$ if and only if
$\bar{\mathcal{S}} =_G \bar{\mathcal{T}}$. -/
theorem simplexMarkOrbitRatAlgHom_mk_eq_iff (S T : Slice n G) :
    simplexMarkOrbitRatAlgHom (SliceOrbit.mk S) = simplexMarkOrbitRatAlgHom (SliceOrbit.mk T) ↔
      IsConjSlice S T :=
  (simplexMarkOrbitRatAlgHom_eq_iff (SliceOrbit.mk S) (SliceOrbit.mk T)).trans
    SliceOrbit.mk_eq_mk_iff

end RationalGhostLemmas

/-! ### Dual basis, Weyl orbit slices, and congruence exact sequences (Proposition 3.5) -/

section DualBasisAndWeylAction

variable {n : ℕ} {G : Type u} [Group G] [Finite G]

/-- Dual basis vector $\frac{1}{\phi_{\bar{\mathcal{S}}}(\bar{\mathcal{S}})} \bar{\mathcal{S}}
\in C_n(G)$ whose coordinate at $o \in [\Pi_n(G)]$ is
$\phi_o((G/\bar{\mathcal{S}})_n) / \phi_{\bar{\mathcal{S}}}((G/\bar{\mathcal{S}})_n)$. -/
noncomputable def ghostDualVec (S : Slice n G) : SliceOrbit n G → ℤ :=
  fun o ↦ ((simplexMark o.out (quotientSimplex S) / simplexMark S (quotientSimplex S) : ℕ) : ℤ)

@[simp] theorem ghostDualVec_self (o : SliceOrbit n G) : ghostDualVec o.out o = 1 := by
  dsimp only [ghostDualVec]; rw [Nat.div_self (simplexMark_self_pos o.out), Nat.cast_one]

theorem ghostDualVec_eq_zero_of_not_le {o₁ o₂ : SliceOrbit n G} (h : ¬ o₁ ≤ o₂) :
    ghostDualVec o₂.out o₁ = 0 := by
  have hm : simplexMark o₁.out (quotientSimplex o₂.out) = 0 :=
    by_contra fun hnz ↦ h (le_of_simplexMark_out_ne_zero hnz)
  simp [ghostDualVec, hm]

theorem weylCard_mul_ghostDualVec (S : Slice n G) (o : SliceOrbit n G) :
    (Nat.card (SliceWeylGroup S) : ℤ) * ghostDualVec S o = ghostMap n G (sliceGen S) o := by
  dsimp only [ghostDualVec]
  rw [← simplexMark_self_eq_card_weylGroup S, ← Nat.cast_mul,
    Nat.mul_div_cancel' (simplexMark_self_dvd_simplexMark S o.out), ghostMap_apply,
    simplexMarkOrbitRingHom_def, simplexMarkRingHom_sliceGen]

private lemma ghostMap_sliceOrbitGen_eq (o : SliceOrbit n G) :
    ghostMap n G (sliceOrbitGen o) =
      (Nat.card (SliceWeylGroup o.out) : ℤ) • ghostDualVec o.out := by
  ext o'; rw [sliceOrbitGen_eq_sliceGen_out, Pi.smul_apply, zsmul_eq_mul]
  exact (weylCard_mul_ghostDualVec o.out o').symm

private lemma linearIndependent_ghostDualVec :
    LinearIndependent ℤ (fun o : SliceOrbit n G ↦ ghostDualVec o.out) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro c hc; by_contra hne0
  obtain ⟨o₀, hco₀, hmax⟩ := exists_maximal_sliceOrbit (c · ≠ 0) (not_forall.mp hne0)
  have heval := congrFun hc o₀
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
  rw [Finset.sum_eq_single o₀ (fun o _ hne' ↦ if hco : c o = 0 then by simp [hco] else by
      rw [ghostDualVec_eq_zero_of_not_le fun hle ↦ hne' (hmax o hco hle), mul_zero])
    (by simp), ghostDualVec_self, mul_one] at heval
  exact hco₀ heval

private lemma span_ghostDualVec_eq_top :
    Submodule.span ℤ (Set.range fun o : SliceOrbit n G ↦ ghostDualVec o.out) = ⊤ := by
  classical
  let S := Submodule.span ℤ (Set.range fun o : SliceOrbit n G ↦ ghostDualVec o.out)
  have hsingle : ∀ o : SliceOrbit n G, Pi.single o (1 : ℤ) ∈ S := fun o ↦
    (Finite.wellFounded_of_trans_of_irrefl (· < · : SliceOrbit n G → _ → _)).induction
      (C := fun o ↦ Pi.single o (1 : ℤ) ∈ S) o fun o ih ↦ by
    have hdecomp : Pi.single o (1 : ℤ) = ghostDualVec o.out -
        ∑ o' ∈ Finset.univ.filter (· < o), ghostDualVec o.out o' • Pi.single o' (1 : ℤ) := by
      ext o''; simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
      by_cases hle : o'' ≤ o
      · rcases eq_or_lt_of_le hle with rfl | hlt
        · simp
        · simp [hlt, hlt.ne]
      · simp [show o'' ≠ o from fun h ↦ hle h.le,
          show ¬ o'' < o from fun h ↦ hle h.le, ghostDualVec_eq_zero_of_not_le hle]
    rw [hdecomp]
    exact S.sub_mem (Submodule.subset_span ⟨o, rfl⟩)
      (S.sum_mem fun o' ho' ↦ S.smul_mem _ (ih o' (Finset.mem_filter.mp ho').2))
  rw [eq_top_iff, show (⊤ : Submodule ℤ (SliceOrbit n G → ℤ)) = ⊤ from rfl]; intro f _
  rw [show f = ∑ o : SliceOrbit n G, f o • Pi.single o (1 : ℤ) by
    ext o; simp [Finset.sum_apply, Pi.single_apply]]
  exact S.sum_mem fun o _ ↦ S.smul_mem _ (hsingle o)

end DualBasisAndWeylAction

/-- Proposition 3.5(1): The dual vectors $J' = \{\frac{1}{\phi_o(o)} o \mid o \in [\Pi_n(G)]\}$
form a $\mathbb{Z}$-basis of $C_n(G) = \prod_{o \in [\Pi_n(G)]} \mathbb{Z}$. -/
noncomputable def ghostDualBasis (n : ℕ) (G : Type u) [Group G] [Finite G] :
    Module.Basis (SliceOrbit n G) ℤ (SliceOrbit n G → ℤ) :=
  Module.Basis.mk linearIndependent_ghostDualVec span_ghostDualVec_eq_top.ge

section WeylActionLemmas

variable {n : ℕ} {G : Type u} [Group G]

@[simp] theorem ghostDualBasis_apply [Finite G] (o : SliceOrbit n G) :
    ghostDualBasis n G o = ghostDualVec o.out := Module.Basis.mk_apply _ _ o

private lemma mem_smul_slice_zero_iff (T : Slice n G) (g x : G) :
    x ∈ (g • T) 0 ↔ g⁻¹ * x * g ∈ T 0 := by
  rw [smul_slice_apply, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
    MulAut.conj_inv_apply]

/-- The slice $\langle g \rangle \bar{\mathcal{S}} = (\langle g \rangle S_0, \dots,
\langle g \rangle S_n)$ associated to a Weyl group element $w = g S_0 \in W_G(\bar{\mathcal{S}})$.
-/
def weylOrbitSlice {S : Slice n G} (w : SliceWeylGroup S) : Slice n G :=
  Quotient.liftOn w
    (fun r : sliceNormalizer S ↦
      ({ toFun := fun i ↦ Subgroup.closure {r.1} ⊔ S i
         monotone' := fun _ _ h ↦ sup_le_sup_left (S.monotone h) _ } : Slice n G))
    fun r₁ r₂ h ↦ DFunLike.ext _ _ fun i ↦ by
      have hmemi : r₁.1⁻¹ * r₂.1 ∈ S i := S.monotone (Fin.zero_le i)
        (Subgroup.mem_subgroupOf.mp ((QuotientGroup.leftRel_apply).mp h))
      refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right) <;>
        (rw [Subgroup.closure_le]; rintro _ rfl)
      · exact (show r₁.1 = r₂.1 * (r₁.1⁻¹ * r₂.1)⁻¹ by group) ▸
          (Subgroup.closure {r₂.1} ⊔ S i).mul_mem (Subgroup.mem_sup_left
            (Subgroup.subset_closure rfl)) (Subgroup.mem_sup_right ((S i).inv_mem hmemi))
      · exact (show r₂.1 = r₁.1 * (r₁.1⁻¹ * r₂.1) by group) ▸
          (Subgroup.closure {r₁.1} ⊔ S i).mul_mem (Subgroup.mem_sup_left
            (Subgroup.subset_closure rfl)) (Subgroup.mem_sup_right hmemi)

@[simp] theorem weylOrbitSlice_mk (S : Slice n G) (r : sliceNormalizer S) (i : Fin (n + 1)) :
    weylOrbitSlice (QuotientGroup.mk r : SliceWeylGroup S) i = Subgroup.closure {r.1} ⊔ S i := by
  rfl

@[simp] theorem weylOrbitSlice_one (S : Slice n G) :
    weylOrbitSlice (1 : SliceWeylGroup S) = S := by
  ext i x; change x ∈ Subgroup.closure {(1 : G)} ⊔ S i ↔ x ∈ S i
  simp [Subgroup.closure_singleton_one]

private lemma le_weylOrbitSlice {S : Slice n G} (w : SliceWeylGroup S) : S ≤ weylOrbitSlice w :=
  Quotient.inductionOn w fun _ _ ↦ le_sup_right

private lemma le_of_weylOrbitSlice_eq {S : Slice n G} {w : SliceWeylGroup S}
    {o : SliceOrbit n G} (h : SliceOrbit.mk (weylOrbitSlice w) = o) : SliceOrbit.mk S ≤ o :=
  h ▸ SliceOrbit.mk_le_mk_iff.mpr (isSubconjSlice_iff.mpr ⟨1, by simpa using le_weylOrbitSlice w⟩)

private lemma sliceOrbit_mk_weylOrbitSlice_eq_self_iff [Finite G] {S : Slice n G}
    {w : SliceWeylGroup S} : SliceOrbit.mk (weylOrbitSlice w) = SliceOrbit.mk S ↔ w = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, weylOrbitSlice_one]⟩
  induction w using QuotientGroup.induction_on with | _ r =>
  obtain ⟨g, hg⟩ := isConjSlice_iff.mp (SliceOrbit.mk_eq_mk_iff.mp h)
  have hcard : Nat.card (weylOrbitSlice (QuotientGroup.mk r : SliceWeylGroup S) 0) =
      Nat.card (S 0) := by
    conv_rhs => rw [← congrArg (fun S' ↦ S' 0) hg, smul_slice_apply]
    exact Nat.card_congr (Subgroup.equivSMul (MulAut.conj g) _).toEquiv
  rw [weylOrbitSlice_mk] at hcard
  exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_subgroupOf.mpr <| by
    rw [Subgroup.eq_of_le_of_card_ge le_sup_right hcard.le]
    exact Subgroup.mem_sup_left (Subgroup.subset_closure rfl))

/-- Left action of the Weyl group $W_G(\bar{\mathcal{S}}) = N_G(\bar{\mathcal{S}}) / S_0$ on
$\mathrm{Inv}_{\bar{\mathcal{S}}}((G / \bar{\mathcal{T}})_n)$ via
$r S_0 \cdot g T_0 = (r g) T_0$. -/
scoped instance instMulActionSliceWeylGroupInvSet [Finite G] {S T : Slice n G} :
    MulAction (SliceWeylGroup S) (invSet S (quotientSimplex T)) where
  smul := Quotient.lift
    (fun r : sliceNormalizer S ↦ fun x : invSet S (quotientSimplex T) ↦
      ⟨Quotient.liftOn x.1 (fun g : G ↦ ((r.1 * g : G) : G ⧸ T 0)) fun _ _ hab ↦
          Quotient.sound <| (QuotientGroup.leftRel_apply).mpr <| by
            simpa [mul_assoc] using (QuotientGroup.leftRel_apply).mp hab, by
        rcases x with ⟨q, hq⟩; induction q using QuotientGroup.induction_on with | _ g =>
        refine mem_invSet_quotientSimplex_iff_forall.mpr fun g' hg' ↦ ?_
        have hr : r.1⁻¹ • S = S := MulAction.mem_stabilizer_iff.mp
          (by rw [← sliceNormalizer_def]; exact (sliceNormalizer S).inv_mem r.2)
        calc S ≤ r.1 • (g • T) := by
              rw [← smul_slice_le_smul_slice_iff r.1⁻¹, inv_smul_smul, hr]
              exact mem_invSet_quotientSimplex_iff_forall.mp hq g rfl
          _ = (r.1 * g) • T := (mul_smul r.1 g T).symm
          _ = (r.1 * g) • (((r.1 * g)⁻¹ * g') • T) :=
            by rw [smul_slice_eq_self_of_mem_bot (QuotientGroup.eq.mp hg'.symm)]
          _ = g' • T := by rw [← mul_smul]; congr 1; group⟩)
    fun r₁ r₂ hr ↦ funext fun ⟨q, hq⟩ ↦ Subtype.ext <| by
      induction q using QuotientGroup.induction_on with | _ g =>
      change ((r₁.1 * g : G) : G ⧸ T 0) = ((r₂.1 * g : G) : G ⧸ T 0); rw [QuotientGroup.eq]
      simpa [mul_assoc] using (mem_smul_slice_zero_iff T g _).mp
        ((mem_invSet_quotientSimplex_iff_forall.mp hq g rfl) 0
          (Subgroup.mem_subgroupOf.mp ((QuotientGroup.leftRel_apply).mp hr)))
  one_smul x := Subtype.ext <| by
    rcases x with ⟨q, _⟩; induction q using QuotientGroup.induction_on with | _ g =>
    change ((1 * g : G) : G ⧸ T 0) = (g : G ⧸ T 0); rw [one_mul]
  mul_smul w₁ w₂ x := Quotient.inductionOn₂ w₁ w₂ fun r₁ r₂ ↦ Subtype.ext <| by
    rcases x with ⟨q, _⟩; induction q using QuotientGroup.induction_on with | _ g =>
    change (((r₁.1 * r₂.1) * g : G) : G ⧸ T 0) = ((r₁.1 * (r₂.1 * g) : G) : G ⧸ T 0); rw [mul_assoc]

/-- For $w = r S_0 \in W_G(\bar{\mathcal{S}})$, the mark $\phi_{\langle r \rangle
\bar{\mathcal{S}}}((G/\bar{\mathcal{T}})_n)$ equals the number of fixed points of $w$ on
$\mathrm{Inv}_{\bar{\mathcal{S}}}((G/\bar{\mathcal{T}})_n)$. -/
theorem simplexMark_weylOrbitSlice_eq_card_fixedBy [Finite G]
    (S T : Slice n G) (w : SliceWeylGroup S) :
    simplexMark (weylOrbitSlice w) (quotientSimplex T) =
      Nat.card (MulAction.fixedBy (invSet S (quotientSimplex T)) w) := by
  rw [simplexMark_eq_card_invSet]
  induction w using QuotientGroup.induction_on with | _ r =>
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨⟨x.1, mem_invSet_iff.mpr fun i ⟨s, hs⟩ ↦ (mem_invSet_iff.mp x.2 i)
          ⟨s, le_weylOrbitSlice (QuotientGroup.mk r : SliceWeylGroup S) i hs⟩⟩, by
        rcases x with ⟨q, hq⟩; induction q using QuotientGroup.induction_on with | _ g =>
        apply Subtype.ext; change ((r.1 * g : G) : G ⧸ T 0) = (g : G ⧸ T 0); rw [QuotientGroup.eq]
        simpa [mul_assoc] using (T 0).inv_mem <| (mem_smul_slice_zero_iff T g r.1).mp <|
          (mem_invSet_quotientSimplex_iff_forall.mp hq g rfl) 0
            (by rw [weylOrbitSlice_mk]; exact Subgroup.mem_sup_left (Subgroup.subset_closure rfl))⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨x.1, by
        rcases x with ⟨q, hq⟩; induction q using QuotientGroup.induction_on with | _ g =>
        refine mem_invSet_quotientSimplex_iff_forall.mpr fun g' hg' ↦ ?_
        have hrel : (r.1 * g')⁻¹ * g' ∈ T 0 := QuotientGroup.eq.mp <|
          (QuotientGroup.eq.mpr (by simpa [mul_assoc] using QuotientGroup.eq.mp hg')).trans
            ((congrArg Subtype.val hx).trans hg'.symm)
        intro i; rw [weylOrbitSlice_mk, sup_le_iff, Subgroup.closure_le]
        refine ⟨fun _ h ↦ ?_, mem_invSet_quotientSimplex_iff_forall.mp hq g' hg' i⟩
        rw [Set.mem_singleton_iff.mp h]; refine (g' • T).monotone (Fin.zero_le i) ?_
        rw [mem_smul_slice_zero_iff]; simpa [mul_assoc] using (T 0).inv_mem hrel⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }

private lemma natCard_subgroup_dvd_sum_simplexMark_weylOrbitSlice [Finite G]
    (S T : Slice n G) (H : Subgroup (SliceWeylGroup S)) [Fintype H] : Nat.card H ∣
      ∑ w : H, simplexMark (weylOrbitSlice (w : SliceWeylGroup S)) (quotientSimplex T) := by
  classical
  let X := invSet S (quotientSimplex T); let _ := Fintype.ofFinite X
  let _ : MulAction H X := MulAction.compHom X H.subtype
  have hsum : (∑ w : H, simplexMark (weylOrbitSlice (w : SliceWeylGroup S)) (quotientSimplex T)) =
      ∑ w : H, Fintype.card (MulAction.fixedBy X w) := Finset.sum_congr rfl fun w _ ↦ by
    rw [simplexMark_weylOrbitSlice_eq_card_fixedBy, Nat.card_eq_fintype_card]; rfl
  rw [hsum, MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group H X,
    Nat.card_eq_fintype_card]; exact dvd_mul_left _ _

private lemma obsMap_surjective_aux [Finite G] [DecidableEq (SliceOrbit n G)]
    (M : SliceOrbit n G → ℕ) [∀ o, NeZero (M o)]
    (R_sub : AddSubgroup ((o : SliceOrbit n G) → ZMod (M o)))
    (ψ : (SliceOrbit n G → ℤ) →+ ((o : SliceOrbit n G) → ZMod (M o)))
    (hmem : ∀ x, ψ x ∈ R_sub) (hdiag : ∀ o, ψ (Pi.single o 1) o = 1)
    (hsupp : ∀ o o', o' ≠ o → ψ (Pi.single o 1) o' ≠ 0 → o' ≤ o) : ∀ y, y ∈ R_sub := by
  let bar : SliceOrbit n G → (o : SliceOrbit n G) → ZMod (M o) :=
    fun o o' ↦ if o' = o then 1 else 0
  suffices hbar : ∀ o, bar o ∈ R_sub by
    intro y
    have hy : y = ∑ o, (y o).val • bar o := funext fun o' ↦ by
      rw [Finset.sum_apply, Finset.sum_eq_single o'
        (fun o _ hne ↦ by simp [bar, hne.symm]) (by simp)]; simp [bar, nsmul_eq_mul]
    rw [hy]; exact sum_mem fun o _ ↦ nsmul_mem (hbar o) _
  by_contra hnot; push Not at hnot
  obtain ⟨o, hoR₀, hmin⟩ := exists_minimal_sliceOrbit (fun o ↦ bar o ∉ R_sub) hnot
  let y := ψ (Pi.single o 1)
  have hrem : ∀ o' ∈ Finset.univ.erase o, (y o').val • bar o' ∈ R_sub := fun o' ho' ↦
    if hy0 : y o' = 0 then by simp [hy0] else
      have hne := Finset.ne_of_mem_erase ho'; have hle := hsupp o o' hne hy0
      nsmul_mem (not_not.mp fun hR ↦ hne (le_antisymm hle (hmin hR hle))) _
  have hbar_eq : bar o = y - ∑ o' ∈ Finset.univ.erase o, (y o').val • bar o' := by
    ext o''; rcases eq_or_ne o'' o with rfl | hco
    · rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_eq_zero fun o' ho' ↦ by
        simp [bar, (Finset.ne_of_mem_erase ho').symm], sub_zero]
      simp only [bar, ite_true]; exact (hdiag o'').symm
    · rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_eq_single o'' (fun o' _ hne ↦ by
        simp [bar, hne.symm]) (fun h ↦ (h (Finset.mem_erase.mpr ⟨hco, Finset.mem_univ _⟩)).elim)]
      simp [bar, hco, nsmul_eq_mul]
  exact hoR₀ (hbar_eq ▸ R_sub.sub_mem (hmem _) (sum_mem hrem))

private lemma sum_weylSubgroup_pi_single_self [Finite G] [DecidableEq (SliceOrbit n G)]
    (o : SliceOrbit n G) (H : Subgroup (SliceWeylGroup o.out)) [Fintype H]
    {N : ℕ} (hN : N = Nat.card H) : (∑ w : H, ((Pi.single o (1 : ℤ) : SliceOrbit n G → ℤ)
      (SliceOrbit.mk (weylOrbitSlice w.1)) : ZMod N)) = 1 := by
  classical
  subst hN; rw [Finset.sum_eq_single (1 : H) (fun w _ hw ↦ by
      simp [Pi.single_eq_of_ne fun heq ↦ hw (Subtype.ext
        (sliceOrbit_mk_weylOrbitSlice_eq_self_iff.mp (heq.trans (sliceOrbit_mk_out o).symm)))])
    (by simp)]
  simp [weylOrbitSlice_one, sliceOrbit_mk_out]

private lemma le_of_sum_weylSubgroup_pi_single_ne_zero [DecidableEq (SliceOrbit n G)]
    (o o' : SliceOrbit n G) (H : Subgroup (SliceWeylGroup o'.out)) [Fintype H] {N : ℕ}
    (hne0 : (∑ w : H, ((Pi.single o (1 : ℤ) : SliceOrbit n G → ℤ)
      (SliceOrbit.mk (weylOrbitSlice w.1)) : ZMod N)) ≠ 0) : o' ≤ o := by
  have hex : ∃ w : H, SliceOrbit.mk (weylOrbitSlice w.1) = o := by_contra fun hnone ↦
    hne0 (Finset.sum_eq_zero fun w _ ↦ by simp [Pi.single_eq_of_ne (not_exists.mp hnone w)])
  obtain ⟨w, hw⟩ := hex; simpa [sliceOrbit_mk_out o'] using le_of_weylOrbitSlice_eq hw

private lemma sum_weylSubgroup_ghostMap_eq_zero [Finite G] (o o' : SliceOrbit n G)
    (H : Subgroup (SliceWeylGroup o.out)) [Fintype H] {N : ℕ} (hN : N = Nat.card H) :
    (∑ w : H, ((ghostMap n G (sliceOrbitGen o') (SliceOrbit.mk (weylOrbitSlice w.1)) : ℤ) :
      ZMod N)) = 0 := by
  subst hN
  simp_rw [sliceOrbitGen_eq_sliceGen_out, ghostMap_apply, simplexMarkOrbitRingHom_mk,
    simplexMarkRingHom_sliceGen, Int.cast_natCast, ← Nat.cast_sum, ZMod.natCast_eq_zero_iff]
  exact natCard_subgroup_dvd_sum_simplexMark_weylOrbitSlice o.out o'.out H

end WeylActionLemmas

private lemma range_eq_ker_of_coker_equiv {R B C : Type*} [Ring R] [AddCommGroup B]
    [AddCommGroup C] [Module R B] [Module R C] (r : Submodule R B) (g : B →ₗ[R] C)
    (hle : r ≤ LinearMap.ker g) (hg : Function.Surjective g) [Finite C]
    (e : (B ⧸ r) ≃ C) : r = LinearMap.ker g := by
  classical
  let qMap := Submodule.liftQ r g hle
  let _ : Finite (B ⧸ r) := Finite.of_equiv C e.symm
  let _ := Fintype.ofFinite C; let _ := Fintype.ofFinite (B ⧸ r)
  have hqInj : Function.Injective qMap := ((Fintype.bijective_iff_surjective_and_card qMap).mpr
    ⟨fun y ↦ let ⟨x, hx⟩ := hg y; ⟨Submodule.Quotient.mk x, hx⟩, Fintype.card_congr e⟩).1
  refine le_antisymm hle fun x hx ↦ ?_
  rw [← Submodule.Quotient.mk_eq_zero]
  exact hqInj (by rw [map_zero]; exact LinearMap.mem_ker.mp hx)

/-- The obstruction group $\mathrm{Obs}(G) = \prod_{o \in [\Pi_n(G)]}
\mathbb{Z} / |W_G(o)| \mathbb{Z}$ for the integral ghost map $\Phi_n^G$. -/
abbrev SimplicialObs (n : ℕ) (G : Type u) [Group G] : Type u :=
  (o : SliceOrbit n G) → ZMod (Nat.card (SliceWeylGroup o.out))

/-- The congruence obstruction map $\Psi_\infty^G : C_n(G) \to_+ \mathrm{Obs}(G)$ sending $x$ to
$(\sum_{w \in W_G(o)} x_{\langle w \rangle o} \bmod |W_G(o)|)_{o \in [\Pi_n(G)]}$. -/
noncomputable def obsMapInf (n : ℕ) (G : Type u) [Group G] [Finite G] :
    (SliceOrbit n G → ℤ) →+ SimplicialObs n G where
  toFun x o := let _ : Fintype (SliceWeylGroup o.out) := Fintype.ofFinite _
    ∑ w : SliceWeylGroup o.out,
      (x (SliceOrbit.mk (weylOrbitSlice w)) : ZMod (Nat.card (SliceWeylGroup o.out)))
  map_zero' := by ext o; simp
  map_add' x y := by ext o; simp [Finset.sum_add_distrib]

section IntegralCongruenceLemmas

variable {n : ℕ} {G : Type u} [Group G] [Finite G]

@[simp] theorem obsMapInf_apply (x : SliceOrbit n G → ℤ) (o : SliceOrbit n G) :
    let _ : Fintype (SliceWeylGroup o.out) := Fintype.ofFinite _
    obsMapInf n G x o = ∑ w : SliceWeylGroup o.out,
      (x (SliceOrbit.mk (weylOrbitSlice w)) : ZMod (Nat.card (SliceWeylGroup o.out))) := by
  dsimp only [obsMapInf, AddMonoidHom.coe_mk, ZeroHom.coe_mk]

private lemma obsMapInf_apply_top (x : SliceOrbit n G → ℤ) (o : SliceOrbit n G)
    [Fintype (⊤ : Subgroup (SliceWeylGroup o.out))] :
    obsMapInf n G x o = ∑ w : (⊤ : Subgroup (SliceWeylGroup o.out)),
      (x (SliceOrbit.mk (weylOrbitSlice w.1)) : ZMod (Nat.card (SliceWeylGroup o.out))) := by
  let _ : Fintype (SliceWeylGroup o.out) := Fintype.ofFinite _; rw [obsMapInf_apply]
  exact (Fintype.sum_equiv Subgroup.topEquiv.toEquiv _ _ fun _ ↦ rfl).symm

/-- Proposition 3.5(2) for $p = \infty$: canonical isomorphism
$C_n(G) / \mathrm{im}(\Phi_n^G) \simeq_+ \mathrm{Obs}(G)$. -/
noncomputable def coker_ghostMap_equiv_simplicialObs :
    ((SliceOrbit n G → ℤ) ⧸ (ghostMap n G).toAddMonoidHom.range) ≃+ SimplicialObs n G :=
  let _ : ∀ o : SliceOrbit n G, NeZero (Nat.card (SliceWeylGroup o.out)) :=
    fun o ↦ ⟨(weylGroup_card_pos o.out).ne'⟩
  let π : (SliceOrbit n G → ℤ) →+ SimplicialObs n G :=
    { toFun := fun x o ↦
        (((ghostDualBasis n G).repr x o : ℤ) : ZMod (Nat.card (SliceWeylGroup o.out)))
      map_zero' := by ext o; simp, map_add' := fun x y ↦ by ext o; simp }
  have hsurj : Function.Surjective π := fun y ↦
    ⟨∑ o, ((y o).val : ℤ) • ghostDualBasis n G o, funext fun o ↦ by
      dsimp only [π, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [congrFun ((ghostDualBasis n G).repr_sum_self fun o ↦ ((y o).val : ℤ)) o]; simp⟩
  have hker : π.ker = (ghostMap n G).toAddMonoidHom.range := by
    ext x; rw [AddMonoidHom.mem_ker, funext_iff]
    simp only [π, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine ⟨fun hdvd ↦ ⟨∑ o, ((ghostDualBasis n G).repr x o /
        (Nat.card (SliceWeylGroup o.out) : ℤ)) • sliceOrbitGen o, by
      change ghostMap n G _ = x; rw [map_sum]; (conv_rhs => rw [← (ghostDualBasis n G).sum_repr x])
      exact Finset.sum_congr rfl fun o _ ↦ by
        rw [map_zsmul, ghostMap_sliceOrbitGen_eq, ← ghostDualBasis_apply, smul_smul,
          Int.ediv_mul_cancel (hdvd o)]⟩, fun ⟨a, ha⟩ o ↦ by
      subst ha; obtain ⟨c, rfl⟩ := exists_sum_sliceOrbitGen a
      have hsum : (ghostMap n G).toAddMonoidHom (∑ o', c o' • sliceOrbitGen o') =
          ∑ o', (c o' * (Nat.card (SliceWeylGroup o'.out) : ℤ)) • ghostDualBasis n G o' := by
        change (ghostMap n G) _ = _; rw [map_sum]; exact Finset.sum_congr rfl fun o' _ ↦ by
          rw [map_zsmul, ghostMap_sliceOrbitGen_eq, ← ghostDualBasis_apply, smul_smul]
      rw [hsum, congrFun ((ghostDualBasis n G).repr_sum_self _) o]; exact dvd_mul_left _ _⟩
  (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective π hsurj)

/-- Proposition 3.5(3) for $p = \infty$: $\Psi_\infty^G : C_n(G) \to_+ \mathrm{Obs}(G)$ is
surjective. -/
theorem obsMapInf_surjective : Function.Surjective (obsMapInf n G) := by
  classical
  let _ : ∀ o : SliceOrbit n G, NeZero (Nat.card (SliceWeylGroup o.out)) :=
    fun o ↦ ⟨(weylGroup_card_pos o.out).ne'⟩
  exact obsMap_surjective_aux (fun o ↦ Nat.card (SliceWeylGroup o.out)) (obsMapInf n G).range
    (obsMapInf n G) (fun x ↦ ⟨x, rfl⟩)
    (fun o ↦ by
      let _ : Fintype (⊤ : Subgroup (SliceWeylGroup o.out)) := Fintype.ofFinite _
      rw [obsMapInf_apply_top]
      exact sum_weylSubgroup_pi_single_self o ⊤ (Nat.card_congr Subgroup.topEquiv.toEquiv).symm)
    (fun o o' _ hne0 ↦ by
      let _ : Fintype (⊤ : Subgroup (SliceWeylGroup o'.out)) := Fintype.ofFinite _
      rw [obsMapInf_apply_top] at hne0; exact le_of_sum_weylSubgroup_pi_single_ne_zero o o' ⊤ hne0)

/-- Proposition 3.5(4) for $p = \infty$: short exact sequence
$0 \to B_n(G) \xrightarrow{\Phi_n^G} C_n(G) \xrightarrow{\Psi_\infty^G} \mathrm{Obs}(G) \to 0$. -/
theorem exact_ghostMap_obsMapInf :
    Function.Injective (ghostMap n G).toAddMonoidHom.toIntLinearMap ∧
      LinearMap.range (ghostMap n G).toAddMonoidHom.toIntLinearMap =
        LinearMap.ker (obsMapInf n G).toIntLinearMap ∧
      Function.Surjective (obsMapInf n G) := by
  classical
  have hle : LinearMap.range (ghostMap n G).toAddMonoidHom.toIntLinearMap ≤
      LinearMap.ker (obsMapInf n G).toIntLinearMap := by
    rintro _ ⟨a, rfl⟩; rw [LinearMap.mem_ker]; ext o
    obtain ⟨c, rfl⟩ := exists_sum_sliceOrbitGen a
    change obsMapInf n G (ghostMap n G (∑ o', c o' • sliceOrbitGen o')) o = 0
    rw [map_sum, map_sum, Finset.sum_apply]; refine Finset.sum_eq_zero fun o' _ ↦ ?_
    let _ : Fintype (⊤ : Subgroup (SliceWeylGroup o.out)) := Fintype.ofFinite _
    rw [map_zsmul, map_zsmul, Pi.smul_apply, obsMapInf_apply_top,
      sum_weylSubgroup_ghostMap_eq_zero o o' ⊤ (Nat.card_congr Subgroup.topEquiv.toEquiv).symm,
      smul_zero]
  have _ : ∀ o : SliceOrbit n G, NeZero (Nat.card (SliceWeylGroup o.out)) :=
    fun o ↦ ⟨(weylGroup_card_pos o.out).ne'⟩
  exact ⟨ghostMap_injective, range_eq_ker_of_coker_equiv _ _ hle obsMapInf_surjective
    ((Equiv.refl _).trans coker_ghostMap_equiv_simplicialObs.toEquiv), obsMapInf_surjective⟩

theorem function_exact_ghostMap_obsMapInf : Function.Exact (ghostMap n G) (obsMapInf n G) :=
  LinearMap.exact_iff.mpr exact_ghostMap_obsMapInf.2.1.symm

end IntegralCongruenceLemmas

private abbrev ZLoc (p : ℕ) [Fact p.Prime] := Localization.AtPrime (Ideal.span {(p : ℤ)})

/-- Choice of a Sylow $p$-subgroup $W_G(o)_p \le W_G(o)$ for each slice orbit $o \in [\Pi_n(G)]$. -/
noncomputable def weylSylow {n : ℕ} {G : Type u} [Group G] (p : ℕ) (o : SliceOrbit n G) :
    Sylow p (SliceWeylGroup o.out) :=
  Classical.arbitrary (Sylow p (SliceWeylGroup o.out))

/-- Localized obstruction module $\prod_{o \in [\Pi_n(G)]} \mathbb{Z} / |W_G(o)_p| \mathbb{Z}$. -/
abbrev SimplicialObsAtPrime (p n : ℕ) (G : Type u) [Group G] : Type u :=
  (o : SliceOrbit n G) → ZMod (Nat.card (weylSylow p o : Subgroup (SliceWeylGroup o.out)))

/-- Scoped $\mathbb{Z}_{(p)}$-algebra structure on $\mathbb{Z} / |Q| \mathbb{Z}$ for any Sylow
$p$-subgroup $Q \le W$ of a finite group $W$. -/
noncomputable scoped instance instAlgebraLocalizationAtPrimeZModSylow
    (p : ℕ) [Fact p.Prime] {W : Type*} [Group W] [Finite W] (Q : Sylow p W) :
    Algebra (Localization.AtPrime (Ideal.span {(p : ℤ)}))
      (ZMod (Nat.card (Q : Subgroup W))) :=
  ((ZMod.ringEquivCongr (Sylow.card_eq_multiplicity Q)).symm.toRingHom.comp
    (IsLocalization.AtPrime.toZModPowRingHom
      (Localization.AtPrime (Ideal.span {(p : ℤ)})) p ((Nat.card W).factorization p))).toAlgebra

scoped instance instIsScalarTowerLocalizationAtPrimeZModSylow
    (p : ℕ) [Fact p.Prime] {W : Type*} [Group W] [Finite W] (Q : Sylow p W) :
    IsScalarTower ℤ (Localization.AtPrime (Ideal.span {(p : ℤ)}))
      (ZMod (Nat.card (Q : Subgroup W))) :=
  ⟨fun z s a ↦ by rw [zsmul_eq_mul, mul_smul, Algebra.smul_def, map_intCast, ← zsmul_eq_mul]⟩

private lemma sylow_card_pos {p : ℕ} {W : Type*} [Group W] [Finite W] (Q : Sylow p W) :
    0 < Nat.card (Q : Subgroup W) := @Nat.card_pos _ ⟨1⟩ Subtype.finite

private lemma zsmul_tmul_int {S M : Type*} [AddCommGroup S] [AddCommGroup M]
    (z : ℤ) (s : S) (m : M) : (z • s) ⊗ₜ[ℤ] m = s ⊗ₜ[ℤ] (z • m) := by
  change (TensorProduct.mk ℤ S M).flip m (z • s) = TensorProduct.mk ℤ S M s (z • m)
  rw [map_zsmul, map_zsmul]; rfl

private noncomputable def extendBaseLinear {S M P : Type*} [CommRing S] [AddCommGroup M]
    [AddCommGroup P] [Module S P] [IsScalarTower ℤ S P] (g : M →ₗ[ℤ] P) : (S ⊗[ℤ] M) →ₗ[S] P :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun s ↦
        { toFun := fun m ↦ s • g m, map_add' := fun _ _ ↦ by simp [smul_add]
          map_smul' := fun z _ ↦ by simp [smul_comm s z] }
      map_add' := fun _ _ ↦ by ext m; simp [add_smul]
      map_smul' := fun _ _ ↦ by ext m; simp [smul_smul] }

private lemma extendBaseLinear_tmul {S M P : Type*} [CommRing S] [AddCommGroup M]
    [AddCommGroup P] [Module S P] [IsScalarTower ℤ S P] (g : M →ₗ[ℤ] P) (s : S) (m : M) :
    extendBaseLinear g (s ⊗ₜ[ℤ] m) = s • g m :=
  TensorProduct.AlgebraTensorModule.lift_tmul _ s m

private noncomputable def tensorBasisS {ι M : Type*} [Fintype ι] [AddCommGroup M]
    (b : Module.Basis ι ℤ M) (S : Type*) [CommRing S] : Module.Basis ι S (S ⊗[ℤ] M) := by
  classical
  let fwd : (S ⊗[ℤ] M) →ₗ[S] (ι →₀ S) := extendBaseLinear
    { toFun := fun m ↦ Finsupp.equivFunOnFinite.symm fun i ↦ (b.repr m i : S)
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp [zsmul_eq_mul] }
  refine Module.Basis.ofRepr (LinearEquiv.ofLinearMap fwd
    (Finsupp.linearCombination S fun i ↦ (1 : S) ⊗ₜ[ℤ] b i) ?_ ?_)
  · apply Finsupp.lhom_ext'; intro i; apply LinearMap.ext; intro s; ext j
    simp [fwd, extendBaseLinear_tmul, Finsupp.linearCombination_single, TensorProduct.smul_tmul',
      Finsupp.single_apply]
  · apply LinearMap.ext; intro z; induction z using TensorProduct.inductionOn with
    | tmul s m =>
      simp only [LinearMap.comp_apply, LinearMap.id_apply, fwd, extendBaseLinear_tmul,
        LinearMap.coe_mk, AddHom.coe_mk, Finsupp.linearCombination_apply]
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      simp only [Finsupp.coe_smul, Pi.smul_apply, Finsupp.coe_equivFunOnFinite_symm, smul_eq_mul,
        TensorProduct.smul_tmul', mul_one,
        show (∑ x : ι, (s * (b.repr m x : S)) ⊗ₜ[ℤ] b x) = s ⊗ₜ[ℤ] ∑ x, b.repr m x • b x by
          rw [TensorProduct.tmul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by
            rw [mul_comm s _, ← zsmul_eq_mul, zsmul_tmul_int], b.sum_repr]
    | add _ _ hx hy => simp [map_add, hx, hy]

private lemma tensorBasisS_apply {ι M : Type*} [Fintype ι] [AddCommGroup M]
    (b : Module.Basis ι ℤ M) (S : Type*) [CommRing S] (i : ι) :
    tensorBasisS b S i = (1 : S) ⊗ₜ[ℤ] b i := by
  dsimp only [tensorBasisS]; rw [Module.Basis.coe_ofRepr]; simp [Finsupp.linearCombination_single]

/-- Proposition 3.5(1) localized at a prime $p$: $\mathbb{Z}_{(p)}$-basis of
$C_n(G)_{(p)} = \mathbb{Z}_{(p)} \otimes_{\mathbb{Z}} C_n(G)$. -/
noncomputable def ghostDualBasisAtPrime (p n : ℕ) (G : Type u) [Group G] [Finite G]
    [Fact p.Prime] :
    Module.Basis (SliceOrbit n G) (Localization.AtPrime (Ideal.span {(p : ℤ)}))
      (Localization.AtPrime (Ideal.span {(p : ℤ)}) ⊗[ℤ] (SliceOrbit n G → ℤ)) :=
  tensorBasisS (ghostDualBasis n G) (ZLoc p)

/-- The $p$-localized ghost map $\Phi_{(p)}^G : B_n(G)_{(p)} \to C_n(G)_{(p)}$. -/
noncomputable def ghostMapAtPrime (p n : ℕ) (G : Type u) [Group G] [Finite G] [Fact p.Prime] :
    (Localization.AtPrime (Ideal.span {(p : ℤ)}) ⊗[ℤ] SimplicialBurnside n G) →ₗ[
      Localization.AtPrime (Ideal.span {(p : ℤ)})]
      (Localization.AtPrime (Ideal.span {(p : ℤ)}) ⊗[ℤ] (SliceOrbit n G → ℤ)) where
  toFun := LinearMap.lTensor (ZLoc p) (ghostMap n G).toAddMonoidHom.toIntLinearMap
  map_add' := map_add _
  map_smul' s z := by induction z using TensorProduct.inductionOn with
    | tmul _ _ => simp [TensorProduct.smul_tmul']
    | add _ _ hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

/-- The $p$-localized congruence obstruction map $\Psi_{(p)}^G : C_n(G)_{(p)} \to
\prod_{o \in [\Pi_n(G)]} \mathbb{Z} / |W_G(o)_p| \mathbb{Z}$ sending $s \otimes x$ to
$s \cdot (\sum_{w \in W_G(o)_p} x_{\langle w \rangle o} \bmod |W_G(o)_p|)_o$. -/
noncomputable def obsMapAtPrime (p n : ℕ) (G : Type u) [Group G] [Finite G] [Fact p.Prime] :
    (Localization.AtPrime (Ideal.span {(p : ℤ)}) ⊗[ℤ] (SliceOrbit n G → ℤ)) →ₗ[
      Localization.AtPrime (Ideal.span {(p : ℤ)})] SimplicialObsAtPrime p n G :=
  extendBaseLinear
    { toFun := fun x o ↦
        let _ : Fintype (weylSylow p o : Subgroup (SliceWeylGroup o.out)) := Fintype.ofFinite _
        ∑ w : (weylSylow p o : Subgroup (SliceWeylGroup o.out)),
          ((x (SliceOrbit.mk (weylOrbitSlice w.1)) : ℤ) :
            ZMod (Nat.card (weylSylow p o : Subgroup (SliceWeylGroup o.out))))
      map_add' := fun _ _ ↦ by ext o; simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext o; simp [Int.cast_mul, zsmul_eq_mul, Finset.mul_sum] }

section PrimeCongruenceLemmas

variable {n : ℕ} {G : Type u} [Group G] [Finite G]

@[simp] theorem ghostDualBasisAtPrime_apply (p : ℕ) [Fact p.Prime] (o : SliceOrbit n G) :
    ghostDualBasisAtPrime p n G o =
      (1 : Localization.AtPrime (Ideal.span {(p : ℤ)})) ⊗ₜ[ℤ] ghostDualVec o.out := by
  rw [ghostDualBasisAtPrime, tensorBasisS_apply, ghostDualBasis_apply]

@[simp] theorem ghostMapAtPrime_tmul (p : ℕ) [Fact p.Prime]
    (s : Localization.AtPrime (Ideal.span {(p : ℤ)})) (x : SimplicialBurnside n G) :
    ghostMapAtPrime p n G (s ⊗ₜ[ℤ] x) = s ⊗ₜ[ℤ] ghostMap n G x := by rfl

@[simp] theorem obsMapAtPrime_tmul (p : ℕ) [Fact p.Prime]
    (s : Localization.AtPrime (Ideal.span {(p : ℤ)})) (x : SliceOrbit n G → ℤ)
    (o : SliceOrbit n G) :
    let _ : Fintype (weylSylow p o : Subgroup (SliceWeylGroup o.out)) := Fintype.ofFinite _
    obsMapAtPrime p n G (s ⊗ₜ[ℤ] x) o =
      s • ∑ w : (weylSylow p o : Subgroup (SliceWeylGroup o.out)),
        ((x (SliceOrbit.mk (weylOrbitSlice w.1)) : ℤ) :
          ZMod (Nat.card (weylSylow p o : Subgroup (SliceWeylGroup o.out)))) := by
  rw [obsMapAtPrime, extendBaseLinear_tmul]; rfl

private lemma ghostMapAtPrime_one_tmul_sliceOrbitGen (p : ℕ) [Fact p.Prime] (o : SliceOrbit n G) :
    (1 : ZLoc p) ⊗ₜ[ℤ] ghostMap n G (sliceOrbitGen o) =
      ((Nat.card (SliceWeylGroup o.out) : ℕ) : ZLoc p) • ghostDualBasisAtPrime p n G o := by
  rw [ghostMap_sliceOrbitGen_eq, ← zsmul_tmul_int, ghostDualBasisAtPrime_apply,
    TensorProduct.smul_tmul', zsmul_eq_mul, Int.cast_natCast, smul_eq_mul]

private lemma algebraMap_weylCard_eq_zero (p : ℕ) [Fact p.Prime] (o : SliceOrbit n G) :
    algebraMap (ZLoc p) (ZMod (Nat.card (weylSylow p o : Subgroup (SliceWeylGroup o.out))))
      ((Nat.card (SliceWeylGroup o.out) : ℕ) : ZLoc p) = 0 := by
  let k := (Nat.card (SliceWeylGroup o.out)).factorization p
  have hm : Nat.card (weylSylow p o : Subgroup (SliceWeylGroup o.out)) = p ^ k :=
    Sylow.card_eq_multiplicity (weylSylow p o)
  change (ZMod.ringEquivCongr hm).symm (IsLocalization.AtPrime.toZModPowRingHom (ZLoc p) p k _) = 0
  rw [IsLocalization.AtPrime.toZModPowRingHom_natCast, map_natCast, ZMod.natCast_eq_zero_iff]
  exact hm ▸ Nat.ordProj_dvd _ _

private lemma dvd_weylCard_of_algebraMap_sylow_eq_zero {p : ℕ} [hp : Fact p.Prime]
    (o : SliceOrbit n G) (P : Sylow p (SliceWeylGroup o.out)) {x : ZLoc p}
    (hx : (ZMod.ringEquivCongr (Sylow.card_eq_multiplicity P)).symm
      (IsLocalization.AtPrime.toZModPowRingHom (ZLoc p) p
        ((Nat.card (SliceWeylGroup o.out)).factorization p) x) = 0) :
    ((Nat.card (SliceWeylGroup o.out) : ℕ) : ZLoc p) ∣ x := by
  have hm := Sylow.card_eq_multiplicity P
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp <|
    (IsLocalization.AtPrime.ker_toZModPowRingHom (ZLoc p) p _).symm ▸ RingHom.mem_ker.mpr
      ((ZMod.ringEquivCongr hm).symm.injective (hx.trans (map_zero _).symm))
  obtain ⟨u, hu⟩ := IsLocalization.AtPrime.isUnit_natCast_of_not_dvd (ZLoc p)
    (Nat.not_dvd_ordCompl hp.out (weylGroup_card_pos o.out).ne')
  have hfac : ((Nat.card (SliceWeylGroup o.out) : ℕ) : ZLoc p) =
      ((p ^ (Nat.card (SliceWeylGroup o.out)).factorization p : ℕ) : ZLoc p) * u := by
    rw [hu, ← Nat.cast_mul, Nat.ordProj_mul_ordCompl_eq_self]
  refine ⟨((u⁻¹ : (ZLoc p)ˣ) : ZLoc p) * r, ?_⟩
  rw [hr, hfac, mul_assoc, ← mul_assoc (u : ZLoc p), Units.mul_inv, one_mul]

private lemma smul_castHom_pi_single_ne {ι : Type*} [DecidableEq ι] {d m : ι → ℕ}
    {S : Type*} [∀ o, SMulZeroClass S (ZMod (m o))]
    (hdvd : ∀ o, m o ∣ d o) (s : S) {o o' : ι} (hne : o ≠ o') (a : ZMod (d o')) :
    s • ZMod.castHom (hdvd o) (ZMod (m o)) ((Pi.single o' a : (i : ι) → ZMod (d i)) o) = 0 := by
  rw [Pi.single_eq_of_ne hne, map_zero, smul_zero]

/-- Canonical $\mathbb{Z}_{(p)}$-linear isomorphism $\mathrm{Obs}(G)_{(p)} \simeq
\prod_{o \in [\Pi_n(G)]} \mathbb{Z} / |W_G(o)_p| \mathbb{Z}$ for any choice of Sylow
$p$-subgroups $P_o \le W_G(o)$. -/
noncomputable def localizationAtPrime_tensor_simplicialObs_equiv_of_sylow
    (p : ℕ) [hp : Fact p.Prime] (P : (o : SliceOrbit n G) → Sylow p (SliceWeylGroup o.out)) :
    (Localization.AtPrime (Ideal.span {(p : ℤ)}) ⊗[ℤ] SimplicialObs n G) ≃ₗ[
      Localization.AtPrime (Ideal.span {(p : ℤ)})]
      ((o : SliceOrbit n G) → ZMod (Nat.card (P o : Subgroup (SliceWeylGroup o.out)))) := by
  classical
  let S := ZLoc p; let d : SliceOrbit n G → ℕ := fun o ↦ Nat.card (SliceWeylGroup o.out)
  let m : SliceOrbit n G → ℕ := fun o ↦ Nat.card (P o : Subgroup (SliceWeylGroup o.out))
  let q : SliceOrbit n G → ℕ := fun o ↦ d o / p ^ ((d o).factorization p)
  have hdvd : ∀ o, m o ∣ d o := fun o ↦ ⟨q o, by
    dsimp only [m, q]; rw [Sylow.card_eq_multiplicity (P o), Nat.ordProj_mul_ordCompl_eq_self]⟩
  have hu : ∀ o, IsUnit (q o : S) := fun o ↦ IsLocalization.AtPrime.isUnit_natCast_of_not_dvd S
    (Nat.not_dvd_ordCompl hp.out (weylGroup_card_pos o.out).ne')
  let _ : ∀ o, Algebra S (ZMod (m o)) := fun o ↦ instAlgebraLocalizationAtPrimeZModSylow p (P o)
  let _ : ∀ o, IsScalarTower ℤ S (ZMod (m o)) :=
    fun o ↦ instIsScalarTowerLocalizationAtPrimeZModSylow p (P o)
  let f : (S ⊗[ℤ] SimplicialObs n G) →ₗ[S] ((o : SliceOrbit n G) → ZMod (m o)) :=
    extendBaseLinear { toFun := fun y o ↦ ZMod.castHom (hdvd o) (ZMod (m o)) (y o)
                       map_add' := fun _ _ ↦ by ext o; exact map_add _ _ _
                       map_smul' := fun z _ ↦ by ext o; exact map_zsmul _ z _ }
  have _ : ∀ o, NeZero (d o) := fun o ↦ ⟨(weylGroup_card_pos o.out).ne'⟩
  have _ : ∀ o, NeZero (m o) := fun o ↦ ⟨(sylow_card_pos (P o)).ne'⟩
  refine LinearEquiv.ofBijective f ⟨(injective_iff_map_eq_zero' f).mpr fun t ↦
      ⟨fun ht ↦ ?_, fun h ↦ by rw [h, map_zero]⟩, fun y ↦ ?_⟩
  · have hex : ∀ u : S ⊗[ℤ] SimplicialObs n G, ∃ s : SliceOrbit n G → S,
        u = ∑ o, s o ⊗ₜ[ℤ] (Pi.single o (1 : ZMod (d o)) : SimplicialObs n G) := fun u ↦ by
      induction u using TensorProduct.inductionOn with
      | tmul s y =>
        have hy : y =
            ∑ o, ((y o).val : ℤ) • (Pi.single o (1 : ZMod (d o)) : SimplicialObs n G) := by
          ext o'; rw [Finset.sum_apply, Finset.sum_eq_single o'
            (fun _ _ hne ↦ by simp [Pi.single_eq_of_ne hne.symm]) (by simp)]; simp
        exact ⟨fun o ↦ ((y o).val : ℤ) • s, by
          (conv_lhs => rw [hy, TensorProduct.tmul_sum])
          exact Finset.sum_congr rfl fun o _ ↦ (zsmul_tmul_int _ _ _).symm⟩
      | add _ _ h₁ h₂ =>
        obtain ⟨⟨s₁, rfl⟩, ⟨s₂, rfl⟩⟩ := And.intro h₁ h₂
        exact ⟨s₁ + s₂, by simp [← Finset.sum_add_distrib, TensorProduct.add_tmul]⟩
    obtain ⟨s, rfl⟩ := hex t; refine Finset.sum_eq_zero fun o _ ↦ ?_; have hfo := congrFun ht o
    simp only [map_sum, f, extendBaseLinear_tmul, LinearMap.coe_mk, AddHom.coe_mk,
      Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at hfo
    rw [Finset.sum_eq_single o (fun o' _ hne ↦ smul_castHom_pi_single_ne hdvd (s o') hne.symm 1)
      (by simp), Pi.single_eq_same, map_one, ← Algebra.algebraMap_eq_smul_one] at hfo
    obtain ⟨c, hc⟩ := dvd_weylCard_of_algebraMap_sylow_eq_zero o (P o) hfo
    have hkill : (d o : ℤ) • (Pi.single o (1 : ZMod (d o)) : SimplicialObs n G) = 0 := by
      ext o'; rcases eq_or_ne o' o with rfl | h <;> simp [*]
    rw [show s o = (d o : ℤ) • c by rw [hc, zsmul_eq_mul, Int.cast_natCast], zsmul_tmul_int,
      hkill, TensorProduct.tmul_zero]
  · choose u hu_eq using hu
    refine ⟨∑ o, (((u o)⁻¹ : Sˣ) : S) ⊗ₜ[ℤ] (Pi.single o ((q o * (y o).val : ℕ) : ZMod (d o)) :
        SimplicialObs n G), funext fun o ↦ ?_⟩
    simp only [map_sum, f, extendBaseLinear_tmul, LinearMap.coe_mk, AddHom.coe_mk,
      Finset.sum_apply, Pi.smul_apply]
    rw [Finset.sum_eq_single o (fun o' _ hne ↦ smul_castHom_pi_single_ne hdvd _ hne.symm _)
      (by simp), Pi.single_eq_same, map_natCast, Nat.cast_mul, ZMod.natCast_zmod_val,
      Algebra.smul_def, ← map_natCast (algebraMap S (ZMod (m o))) (q o), ← hu_eq o, ← mul_assoc,
      ← map_mul, Units.inv_mul, map_one, one_mul]

private noncomputable def coker_ghostMapAtPrime_equiv_atPrime (p : ℕ) [Fact p.Prime] :
    ((ZLoc p ⊗[ℤ] (SliceOrbit n G → ℤ)) ⧸ LinearMap.range (ghostMapAtPrime p n G)) ≃ₗ[ZLoc p]
      SimplicialObsAtPrime p n G := by
  classical
  let S := ZLoc p; let b := ghostDualBasisAtPrime p n G
  let π : (S ⊗[ℤ] (SliceOrbit n G → ℤ)) →ₗ[S] SimplicialObsAtPrime p n G :=
    { toFun := fun x o ↦ algebraMap S _ (b.repr x o), map_add' := fun _ _ ↦ by ext o; simp
      map_smul' := fun _ _ ↦ by ext o; simp [Algebra.smul_def] }
  have hsurj : Function.Surjective π := fun y ↦ by
    let eqv (o : SliceOrbit n G) := ZMod.ringEquivCongr (Sylow.card_eq_multiplicity (weylSylow p o))
    choose s hs using fun o ↦
      IsLocalization.AtPrime.toZModPowRingHom_surjective S p _ (eqv o (y o))
    exact ⟨∑ o, s o • b o, funext fun o ↦ (congrArg (algebraMap S _)
      (congrFun (b.repr_sum_self s) o)).trans ((eqv o).symm_apply_eq.mpr (hs o))⟩
  have hker : LinearMap.ker π = LinearMap.range (ghostMapAtPrime p n G) := by
    ext x; rw [LinearMap.mem_ker, funext_iff]; constructor
    · intro hx; choose c hc using
        fun o ↦ dvd_weylCard_of_algebraMap_sylow_eq_zero o (weylSylow p o) (hx o)
      refine ⟨∑ o, c o • ((1 : S) ⊗ₜ[ℤ] sliceOrbitGen o), by
        rw [map_sum]; (conv_rhs => rw [← b.sum_repr x]); exact Finset.sum_congr rfl fun o _ ↦ by
          rw [LinearMap.map_smul, ghostMapAtPrime_tmul, ghostMapAtPrime_one_tmul_sliceOrbitGen,
            smul_smul, mul_comm (c o), ← hc o]⟩
    · rintro ⟨z, rfl⟩ o; change algebraMap S _ (b.repr (ghostMapAtPrime p n G z) o) = 0
      induction z using TensorProduct.inductionOn with
      | tmul s a =>
        obtain ⟨c, rfl⟩ := exists_sum_sliceOrbitGen a
        have hsum : ghostMapAtPrime p n G (s ⊗ₜ[ℤ] ∑ o', c o' • sliceOrbitGen o') =
            ∑ o', ((c o' : S) * s * ((Nat.card (SliceWeylGroup o'.out) : ℕ) : S)) • b o' := by
          rw [ghostMapAtPrime_tmul, map_sum, TensorProduct.tmul_sum]
          exact Finset.sum_congr rfl fun o' _ ↦ by
            rw [map_zsmul, ← zsmul_tmul_int, zsmul_eq_mul,
              show ((c o' : S) * s) ⊗ₜ[ℤ] ghostMap n G (sliceOrbitGen o') = ((c o' : S) * s) •
                ((1 : S) ⊗ₜ[ℤ] ghostMap n G (sliceOrbitGen o')) by simp [TensorProduct.smul_tmul'],
              ghostMapAtPrime_one_tmul_sliceOrbitGen, smul_smul]
        rw [hsum, congrFun (b.repr_sum_self _) o, map_mul, algebraMap_weylCard_eq_zero, mul_zero]
      | add _ _ hx hy => simp only [map_add, Finsupp.coe_add, Pi.add_apply, hx, hy, add_zero]
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivOfSurjective π hsurj)

/-- Proposition 3.5(3) for prime $p$: $\Psi_{(p)}^G$ is surjective. -/
theorem obsMapAtPrime_surjective (p : ℕ) [Fact p.Prime] :
    Function.Surjective (obsMapAtPrime p n G) := by
  classical
  let _ : ∀ o : SliceOrbit n G,
      NeZero (Nat.card (weylSylow p o : Subgroup (SliceWeylGroup o.out))) :=
    fun o ↦ ⟨(sylow_card_pos (weylSylow p o)).ne'⟩
  let ψ : (SliceOrbit n G → ℤ) →+ SimplicialObsAtPrime p n G :=
    { toFun := fun x ↦ obsMapAtPrime p n G ((1 : ZLoc p) ⊗ₜ[ℤ] x)
      map_zero' := by rw [TensorProduct.tmul_zero, map_zero]
      map_add' := fun _ _ ↦ by rw [TensorProduct.tmul_add, map_add] }
  exact obsMap_surjective_aux
    (fun o ↦ Nat.card (weylSylow p o : Subgroup (SliceWeylGroup o.out)))
    (LinearMap.range (obsMapAtPrime p n G)).toAddSubgroup ψ (fun x ↦ ⟨(1 : ZLoc p) ⊗ₜ[ℤ] x, rfl⟩)
    (fun o ↦ by
      let _ : Fintype (weylSylow p o : Subgroup (SliceWeylGroup o.out)) := Fintype.ofFinite _
      dsimp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; rw [obsMapAtPrime_tmul, one_smul]
      exact sum_weylSubgroup_pi_single_self o (weylSylow p o : Subgroup _) rfl)
    (fun o o' _ hne0 ↦ by
      let _ : Fintype (weylSylow p o' : Subgroup (SliceWeylGroup o'.out)) := Fintype.ofFinite _
      dsimp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hne0
      rw [obsMapAtPrime_tmul, one_smul] at hne0
      exact le_of_sum_weylSubgroup_pi_single_ne_zero o o' (weylSylow p o' : Subgroup _) hne0)

/-- Proposition 3.5(4) for prime $p$: short exact sequence
$0 \to B_n(G)_{(p)} \xrightarrow{\Phi_{(p)}^G} C_n(G)_{(p)} \xrightarrow{\Psi_{(p)}^G}
\mathrm{Obs}(G)_{(p)} \to 0$. -/
theorem exact_ghostMapAtPrime_obsMapAtPrime (p : ℕ) [Fact p.Prime] :
    Function.Injective (ghostMapAtPrime p n G) ∧
      LinearMap.range (ghostMapAtPrime p n G) = LinearMap.ker (obsMapAtPrime p n G) ∧
      Function.Surjective (obsMapAtPrime p n G) := by
  classical
  let S := ZLoc p
  have hinj : Function.Injective (ghostMapAtPrime p n G) := by
    refine (injective_iff_map_eq_zero' (ghostMapAtPrime p n G)).mpr fun z ↦
      ⟨fun hz ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
    let bB := tensorBasisS (sliceOrbitBasis n G) S; let bC := ghostDualBasisAtPrime p n G
    have hrepr : ∑ o, bB.repr z o • ((1 : S) ⊗ₜ[ℤ] sliceOrbitGen o) = z := by
      simpa [bB, tensorBasisS_apply, sliceOrbitBasis_apply] using bB.sum_repr z
    rw [← hrepr, map_sum] at hz
    have hsum_C : (∑ o, (bB.repr z o * (Nat.card (SliceWeylGroup o.out) : S)) • bC o) = 0 := by
      convert hz using 2 with o _
      rw [LinearMap.map_smul, ghostMapAtPrime_tmul, ghostMapAtPrime_one_tmul_sliceOrbitGen,
        smul_smul]
    rw [← hrepr]; refine Finset.sum_eq_zero fun o _ ↦ ?_
    have hcoord := congrArg (fun x ↦ bC.repr x o) hsum_C
    rw [congrFun (bC.repr_sum_self _) o, map_zero, Finsupp.coe_zero, Pi.zero_apply] at hcoord
    have hne0 : (Nat.card (SliceWeylGroup o.out) : S) ≠ 0 := fun h0 ↦
      (weylGroup_card_pos o.out).ne' <| Int.ofNat.inj <| IsLocalization.AtPrime.intCast_injective
        S (p := p) (a₂ := 0) (by simpa [Int.cast_natCast] using h0)
    rw [(mul_eq_zero.mp hcoord).resolve_right hne0, zero_smul]
  have hle : LinearMap.range (ghostMapAtPrime p n G) ≤ LinearMap.ker (obsMapAtPrime p n G) := by
    rintro _ ⟨z, rfl⟩; rw [LinearMap.mem_ker]; ext o; rw [Pi.zero_apply]
    induction z using TensorProduct.inductionOn with
    | tmul s a =>
      obtain ⟨c, rfl⟩ := exists_sum_sliceOrbitGen a
      rw [ghostMapAtPrime_tmul, map_sum, TensorProduct.tmul_sum, map_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun o' _ ↦ ?_
      let _ : Fintype (weylSylow p o : Subgroup (SliceWeylGroup o.out)) := Fintype.ofFinite _
      rw [map_zsmul, ← zsmul_tmul_int, obsMapAtPrime_tmul,
        sum_weylSubgroup_ghostMap_eq_zero o o' _ rfl, smul_zero]
    | add _ _ hx hy => simp only [map_add, Pi.add_apply, hx, hy, add_zero]
  have _ : ∀ o : SliceOrbit n G,
      NeZero (Nat.card (weylSylow p o : Subgroup (SliceWeylGroup o.out))) :=
    fun o ↦ ⟨(sylow_card_pos (weylSylow p o)).ne'⟩
  exact ⟨hinj, range_eq_ker_of_coker_equiv _ _ hle (obsMapAtPrime_surjective p)
    (coker_ghostMapAtPrime_equiv_atPrime p).toEquiv, obsMapAtPrime_surjective p⟩

theorem function_exact_ghostMapAtPrime_obsMapAtPrime (p : ℕ) [Fact p.Prime] :
    Function.Exact (ghostMapAtPrime p n G) (obsMapAtPrime p n G) :=
  LinearMap.exact_iff.mpr (exact_ghostMapAtPrime_obsMapAtPrime p).2.1.symm

end PrimeCongruenceLemmas

/-- Canonical $\mathbb{Z}_{(p)}$-linear isomorphism
$\mathbb{Z}_{(p)} \otimes_{\mathbb{Z}} \mathrm{Obs}(G) \simeq \mathrm{Obs}(G)_{(p)}$. -/
noncomputable def localizationAtPrime_tensor_simplicialObs_equiv
    (p n : ℕ) (G : Type u) [Group G] [Finite G] [Fact p.Prime] :
    (Localization.AtPrime (Ideal.span {(p : ℤ)}) ⊗[ℤ] SimplicialObs n G) ≃ₗ[
      Localization.AtPrime (Ideal.span {(p : ℤ)})] SimplicialObsAtPrime p n G :=
  localizationAtPrime_tensor_simplicialObs_equiv_of_sylow p (weylSylow p)

/-- Proposition 3.5(2) for prime $p$: canonical $\mathbb{Z}_{(p)}$-linear isomorphism
$C_n(G)_{(p)} / \mathrm{im}(\Phi_{(p)}^G) \simeq \mathrm{Obs}(G)_{(p)}$. -/
noncomputable def coker_ghostMapAtPrime_equiv (p n : ℕ) (G : Type u) [Group G] [Finite G]
    [Fact p.Prime] :
    ((Localization.AtPrime (Ideal.span {(p : ℤ)}) ⊗[ℤ] (SliceOrbit n G → ℤ)) ⧸
      LinearMap.range (ghostMapAtPrime p n G)) ≃ₗ[
      Localization.AtPrime (Ideal.span {(p : ℤ)})]
      (Localization.AtPrime (Ideal.span {(p : ℤ)}) ⊗[ℤ] SimplicialObs n G) :=
  (coker_ghostMapAtPrime_equiv_atPrime p).trans
    (localizationAtPrime_tensor_simplicialObs_equiv p n G).symm

end Papers.arxiv_2109_12620
