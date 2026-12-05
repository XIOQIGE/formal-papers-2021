module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahima Tounkara, "Simplicial Burnside
   ring", arXiv:2109.12620, https://arxiv.org/abs/2109.12620. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.GroupTheory.Solvable
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Papers.arxiv_2109_12620.DerivedSlice
public import Papers.arxiv_2109_12620.PrimeIdeals

import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.Connected.Clopen
import TauCeti.RingTheory.Idempotents.Connected.Spectrum

/-!
# Connected Components of $\mathrm{Spec}(B_n(G))$ and Solvability of $G$

This module formalizes the prime-spectrum connectedness results of Section 5 (Proposition 5.6,
lines 959–974) of Ibrahima Tounkara, *Simplicial Burnside ring* (`arXiv:2109.12620`), under
standard Lean axioms:

- Invariance of the coordinatewise derived residual $D^\infty(\bar{\mathcal{S}})$ along Weyl
  orbit slices $\langle w \rangle \bar{\mathcal{S}}$ and construction of the integral
  derived-residual idempotent $e_{D^\infty(\bar{\mathcal{S}})} \in B_n(G)$ via the ghost-map
  congruence exact sequence.
- Unconditional forward implication of Proposition 5.6: if two prime ideals
  $I_{\bar{\mathcal{S}}, p}$ and $I_{\bar{\mathcal{S}}', p'}$ (or arbitrary primes $P, Q \in
  \mathrm{Spec}(B_n(G))$) lie in the same connected component of $\mathrm{Spec}(B_n(G))$, then
  $D^\infty(\bar{\mathcal{S}}) =_G D^\infty(\bar{\mathcal{S}}')$.
- Sharp repair of the reverse implication of Proposition 5.6: `SlicePStep` invariance of connected
  components, closure-intersection characterization for $p$-equivalence, equality of connected
  components when each $D^\infty(S_j)$ and $D^\infty(S'_j)$ is normal in the top coordinate $S_n$
  or $S'_n$, and the unconditional $n = 0$ and solvable-$G$ specializations.
- Dress–Bouc–Tounkara characterization of finite solvable groups:
  $\mathrm{Spec}(B_n(G))$ is connected if and only if every idempotent of $B_n(G)$ is $0$ or $1$,
  if and only if $G$ is solvable, with concrete witnesses for $S_3$ and $S_5$.

## Main declarations

In `Papers.arxiv_2109_12620`:
- `sliceDerivedResidual_weylOrbitSlice`, `derivedResidualIdempotent`,
  `ghostMap_derivedResidualIdempotent_iff`, `simplexMarkRingHom_derivedResidualIdempotent`,
  `isIdempotentElem_derivedResidualIdempotent`, `derivedResidualIdempotent_ne_zero`.
- `isConjSlice_sliceDerivedResidual_of_connectedComponent_eq`,
  `isConjSlice_sliceDerivedResidual_of_connectedComponent_eq_primeSpectrum`,
  `connectedComponent_eq_of_slicePStep`, `closure_slicePrimeIdeal_zero_inter_nonempty_iff`,
  `connectedComponent_eq_of_isConjSlice_sliceDerivedResidual`,
  `connectedComponent_eq_iff_isConjSlice_sliceDerivedResidual_of_normal`,
  `connectedComponent_zero_eq_iff_isConjSlice_derivedResidual`,
  `connectedComponent_eq_of_isSolvable`.
- `forall_isIdempotentElem_eq_zero_or_one_iff_isSolvable`,
  `connectedSpace_primeSpectrum_iff_isSolvable`, `connectedSpace_primeSpectrum_perm_fin3`,
  `not_connectedSpace_primeSpectrum_perm_fin5`.

## Source correspondence

- `Simplicial_Burnside.tex` (`arXiv:2109.12620`, Section 5,
  Proposition 5.6, L959–974):
  - Forward direction (L960–967): `isConjSlice_sliceDerivedResidual_of_connectedComponent_eq`,
    `isConjSlice_sliceDerivedResidual_of_connectedComponent_eq_primeSpectrum`,
    `closure_slicePrimeIdeal_zero_inter_nonempty_iff`.
  - Reverse direction (L960–961, L968–974): `connectedComponent_eq_of_slicePStep`,
    `connectedComponent_withZero_derivedResidual_eq`,
    `connectedComponent_eq_of_isConjSlice_sliceDerivedResidual`,
    `connectedComponent_eq_iff_isConjSlice_sliceDerivedResidual_of_normal`,
    `connectedComponent_zero_eq_iff_isConjSlice_derivedResidual`,
    `connectedComponent_eq_of_isSolvable`.
  - Solvability characterization (L962): `forall_isIdempotentElem_eq_zero_or_one_iff_isSolvable`,
    `connectedSpace_primeSpectrum_iff_isSolvable`.

## Formalization Notes

- Proposition 5.6 (`Simplicial_Burnside.tex:959–965`, reverse implication for $n \ge 1$): the
  proof's step replacing $S_j$ by $D^\infty(S_j)$ for $j \ge 1$ implicitly assumes that a
  subnormal step $P \le S_j$ also normalizes the previously reduced coordinates $D^\infty(S_i)$
  ($i < j$). For $n \ge 1$ without normality of $D^\infty(S_j)$ in $S_n$, conjugacy of
  $D^\infty(\bar{\mathcal{S}})$ and $D^\infty(\bar{\mathcal{S}}')$ is necessary but not
  sufficient for $I_{\bar{\mathcal{S}}, p}$ and $I_{\bar{\mathcal{S}}', p'}$ to lie in the same
  connected component. Under the normality assumption `∀ j, ((derivedResidual (S j)).subgroupOf
  (S (Fin.last n))).Normal` (in particular for $n = 0$ and for solvable $G$), the full
  equivalence holds, and `ConnectedSpace (PrimeSpectrum (SimplicialBurnside n G)) ↔
  Group.IsSolvable G` holds unconditionally for all $n \ge 0$ and all finite groups $G$.
-/

public section

namespace Papers.arxiv_2109_12620

open scoped Pointwise Papers.arxiv_2109_12620

universe u

section Helpers

private lemma sliceOrbit_mk_out {n : ℕ} {G : Type u} [Group G] (o : SliceOrbit n G) :
    SliceOrbit.mk o.out = o :=
  Quotient.out_eq o

private lemma isConjSlice_sliceOrbit_out {n : ℕ} {G : Type u} [Group G] (S : Slice n G) :
    IsConjSlice (SliceOrbit.mk S).out S :=
  SliceOrbit.mk_eq_mk_iff.mp (sliceOrbit_mk_out (SliceOrbit.mk S))

private lemma isSolvable_closure_singleton {G : Type u} [Group G] (g : G) :
    Group.IsSolvable (Subgroup.closure ({g} : Set G)) := by
  refine Group.isSolvable_of_comm fun a b ↦ ?_
  obtain ⟨ka, hka⟩ := Subgroup.mem_closure_singleton.mp a.2
  obtain ⟨kb, hkb⟩ := Subgroup.mem_closure_singleton.mp b.2
  exact Subtype.ext (by simp [← hka, ← hkb, ← zpow_add, add_comm])

private lemma simplexMarkRingHom_modEq_mulSubgroupSlice {n : ℕ} {G : Type u} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) {P : Subgroup G} (hP : IsPGroup p P) {S : Slice n G}
    (hPN : P ≤ sliceNormalizer S) (x : SimplicialBurnside n G) :
    (simplexMarkRingHom S x : ZMod p) =
      (simplexMarkRingHom (mulSubgroupSlice hPN) x : ZMod p) := by
  induction x using SimplicialBurnside.induction_on with
  | zero => simp
  | neg _ ih => simp [ih]
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | pi_mem X =>
    simp only [simplexMarkRingHom_pi, Int.cast_natCast]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      (simplexMark_modEq_mulSubgroupSlice hp hP hPN X)

private lemma connectedComponent_eq_of_specializes {α : Type*} [TopologicalSpace α] {x y : α}
    (h : x ⤳ y) : connectedComponent x = connectedComponent y :=
  connectedComponent_eq <| (isClosed_connectedComponent.closure_subset_iff.mpr
    (Set.singleton_subset_iff.mpr mem_connectedComponent)) (specializes_iff_mem_closure.mp h)

private lemma slicePrimeIdeal_zero_le_slicePrimeIdeal {n : ℕ} {G : Type u} [Group G] [Finite G]
    (S : Slice n G) (p : ℕ) : slicePrimeIdeal S 0 ≤ slicePrimeIdeal S p := fun x hx ↦ by
  rw [mem_slicePrimeIdeal_iff_dvd, Nat.cast_zero, zero_dvd_iff] at hx
  rw [mem_slicePrimeIdeal_iff, hx, Int.cast_zero]

end Helpers

/-! ### Derived-residual invariance along Weyl orbits and idempotents -/

section DerivedResidualIdempotent

variable {n : ℕ} {G : Type u} [Group G] [Finite G]

/-- The coordinatewise derived residual $D^\infty(\bar{\mathcal{S}})$ is invariant along every
Weyl orbit slice $\langle w \rangle \bar{\mathcal{S}}$ for $w \in W_G(\bar{\mathcal{S}})$. -/
theorem sliceDerivedResidual_weylOrbitSlice {S : Slice n G} (w : SliceWeylGroup S) :
    sliceDerivedResidual (weylOrbitSlice w) = sliceDerivedResidual S := by
  induction w using QuotientGroup.induction_on with | _ r =>
  refine DFunLike.ext _ _ fun i ↦ ?_
  rw [sliceDerivedResidual_apply, sliceDerivedResidual_apply, weylOrbitSlice_mk]
  let P : Subgroup G := Subgroup.closure {r.1}
  have hPN : P ≤ Subgroup.normalizer (S i : Set G) :=
    (Subgroup.closure_le _).mpr (Set.singleton_subset_iff.mpr ((mem_sliceNormalizer_iff.mp r.2) i))
  have _ : ((S i).subgroupOf P).Normal := Subgroup.normal_subgroupOf_of_le_normalizer hPN
  have _ : ((S i).subgroupOf (P ⊔ S i)).Normal :=
    Subgroup.normal_subgroupOf_sup_of_le_normalizer hPN
  let e : P ⧸ (S i).subgroupOf P ≃* (P ⊔ S i : Subgroup G) ⧸ (S i).subgroupOf (P ⊔ S i) :=
    QuotientGroup.quotientInfEquivProdNormalizerQuotient P (S i) hPN
  have _ : Group.IsSolvable P := isSolvable_closure_singleton r.1
  have hsolv : Group.IsSolvable ((P ⊔ S i : Subgroup G) ⧸ (S i).subgroupOf (P ⊔ S i)) :=
    Group.isSolvable_of_isSolvable_injective (f := e.symm.toMonoidHom) e.symm.injective
  exact (derivedResidual_eq_of_normal_isSolvable_quotient le_sup_right hsolv).symm

private lemma sliceDerivedResidual_eq_of_reflTransGen_slicePStep {S T : Slice n G}
    (h : Relation.ReflTransGen SlicePStep S T) :
    sliceDerivedResidual T = sliceDerivedResidual S := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact (sliceDerivedResidual_eq_of_slicePStep hstep).trans ih

/-- Taking the Sylow $p$-limit $\bar{\mathcal{S}}^\infty$ preserves the coordinatewise derived
residual $D^\infty(\bar{\mathcal{S}})$. -/
theorem sliceDerivedResidual_sliceLimitP (p : ℕ) (hp : p.Prime) (S : Slice n G) :
    sliceDerivedResidual (sliceLimitP p S) = sliceDerivedResidual S :=
  sliceDerivedResidual_eq_of_reflTransGen_slicePStep (reflTransGen_slicePStep_sliceLimitP hp S)

/-- Slices equivalent under $\overset{p}{\sim}$ have $G$-conjugate derived residuals. -/
theorem isConjSlice_sliceDerivedResidual_of_sliceArrowEquiv {p : ℕ} (hp : p.Prime)
    {S T : Slice n G} (h : SliceArrowEquiv p hp S T) :
    IsConjSlice (sliceDerivedResidual S) (sliceDerivedResidual T) := by
  have heq : SliceOrbit.mk (sliceLimitP p S) = SliceOrbit.mk (sliceLimitP p T) := by
    rw [← sliceArrowPrime_eq_mk_sliceLimitP hp S, ← sliceArrowPrime_eq_mk_sliceLimitP hp T]
    exact (sliceArrowEquiv_iff hp).mp h
  have hconj := (SliceOrbit.mk_eq_mk_iff.mp heq).sliceDerivedResidual
  rwa [sliceDerivedResidual_sliceLimitP p hp S, sliceDerivedResidual_sliceLimitP p hp T] at hconj

private noncomputable def derivedResidualIndicator (D : Slice n G) (o : SliceOrbit n G) : ℤ := by
  classical
  exact if SliceOrbit.mk (sliceDerivedResidual o.out) = SliceOrbit.mk D then 1 else 0

private lemma obsMapInf_derivedResidualIndicator_eq_zero (D : Slice n G) :
    obsMapInf n G (derivedResidualIndicator D) = 0 := by
  classical
  ext o
  rw [obsMapInf_apply, Pi.zero_apply]
  have hterm : ∀ w : SliceWeylGroup o.out,
      (derivedResidualIndicator D (SliceOrbit.mk (weylOrbitSlice w)) :
        ZMod (Nat.card (SliceWeylGroup o.out))) =
      (derivedResidualIndicator D o : ZMod (Nat.card (SliceWeylGroup o.out))) := fun w ↦ by
    dsimp only [derivedResidualIndicator]
    have hconj := (isConjSlice_sliceOrbit_out (weylOrbitSlice w)).sliceDerivedResidual
    rw [SliceOrbit.mk_eq_mk_iff.mpr hconj, sliceDerivedResidual_weylOrbitSlice w]
  let _ : Fintype (SliceWeylGroup o.out) := Fintype.ofFinite _
  rw [Finset.sum_congr rfl fun w _ ↦ hterm w, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private lemma exists_ghostMap_eq_derivedResidualIndicator (D : Slice n G) :
    ∃ e : SimplicialBurnside n G, ghostMap n G e = derivedResidualIndicator D :=
  exact_ghostMap_obsMapInf.2.1.ge
    (LinearMap.mem_ker.mpr (obsMapInf_derivedResidualIndicator_eq_zero D))

/-- The integral derived-residual idempotent $e_{D^\infty(\bar{\mathcal{S}})} \in B_n(G)$
whose ghost mark at an orbit $o \in [\Pi_n(G)]$ is $1$ when $D^\infty(o.\mathrm{out}) =_G D$ and
$0$ otherwise. -/
noncomputable def derivedResidualIdempotent (D : Slice n G) : SimplicialBurnside n G :=
  (exists_ghostMap_eq_derivedResidualIndicator D).choose

private lemma ghostMap_derivedResidualIdempotent_eq_indicator (D : Slice n G) :
    ghostMap n G (derivedResidualIdempotent D) = derivedResidualIndicator D :=
  (exists_ghostMap_eq_derivedResidualIndicator D).choose_spec

/-- Evaluation of the ghost map $\Phi_n^G$ on `derivedResidualIdempotent D`. -/
theorem ghostMap_derivedResidualIdempotent (D : Slice n G) (o : SliceOrbit n G) :
    ghostMap n G (derivedResidualIdempotent D) o =
      @ite ℤ (SliceOrbit.mk (sliceDerivedResidual o.out) = SliceOrbit.mk D)
        (Classical.propDecidable _) 1 0 := by
  classical
  rw [ghostMap_derivedResidualIdempotent_eq_indicator]
  dsimp only [derivedResidualIndicator]

theorem ghostMap_derivedResidualIdempotent_of_isConjSlice {D : Slice n G} {o : SliceOrbit n G}
    (h : IsConjSlice (sliceDerivedResidual o.out) D) :
    ghostMap n G (derivedResidualIdempotent D) o = 1 := by
  classical
  rw [ghostMap_derivedResidualIdempotent, ite_eq_left_iff]
  exact fun hne ↦ absurd (SliceOrbit.mk_eq_mk_iff.mpr h) hne

theorem ghostMap_derivedResidualIdempotent_of_not_isConjSlice {D : Slice n G} {o : SliceOrbit n G}
    (h : ¬ IsConjSlice (sliceDerivedResidual o.out) D) :
    ghostMap n G (derivedResidualIdempotent D) o = 0 := by
  classical
  rw [ghostMap_derivedResidualIdempotent, ite_eq_right_iff]
  exact fun heq ↦ absurd (SliceOrbit.mk_eq_mk_iff.mp heq) h

/-- Characterization of ghost marks of `derivedResidualIdempotent D`: $\Phi_n^G(e_D)_o = 1$ if
and only if $D^\infty(o.\mathrm{out}) =_G D$. -/
theorem ghostMap_derivedResidualIdempotent_iff (D : Slice n G) (o : SliceOrbit n G) :
    ghostMap n G (derivedResidualIdempotent D) o = 1 ↔
      IsConjSlice (sliceDerivedResidual o.out) D := by
  by_cases h : IsConjSlice (sliceDerivedResidual o.out) D
  · exact ⟨fun _ ↦ h, fun _ ↦ ghostMap_derivedResidualIdempotent_of_isConjSlice h⟩
  · exact ⟨fun h1 ↦ False.elim <| zero_ne_one <|
      (ghostMap_derivedResidualIdempotent_of_not_isConjSlice h).symm.trans h1, fun h' ↦ absurd h' h⟩

/-- Vanishing characterization of ghost marks of `derivedResidualIdempotent D`:
$\Phi_n^G(e_D)_o = 0$ if and only if $D^\infty(o.\mathrm{out}) \neq_G D$. -/
theorem ghostMap_derivedResidualIdempotent_eq_zero_iff (D : Slice n G) (o : SliceOrbit n G) :
    ghostMap n G (derivedResidualIdempotent D) o = 0 ↔
      ¬ IsConjSlice (sliceDerivedResidual o.out) D := by
  by_cases h : IsConjSlice (sliceDerivedResidual o.out) D
  · exact ⟨fun h0 ↦ False.elim <| one_ne_zero <|
      (ghostMap_derivedResidualIdempotent_of_isConjSlice h).symm.trans h0, fun hn ↦ absurd h hn⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ ghostMap_derivedResidualIdempotent_of_not_isConjSlice h⟩

omit [Finite G] in
private lemma isConjSlice_sliceDerivedResidual_out_iff (D S : Slice n G) :
    IsConjSlice (sliceDerivedResidual (SliceOrbit.mk S).out) D ↔
      IsConjSlice (sliceDerivedResidual S) D := by
  have hconj := (isConjSlice_sliceOrbit_out S).sliceDerivedResidual
  exact ⟨fun h ↦ isConjSlice_trans (isConjSlice_symm hconj) h, fun h ↦ isConjSlice_trans hconj h⟩

/-- Simplicial mark $\phi_{\bar{\mathcal{S}}}(e_D)$ evaluated at an $n$-slice
$\bar{\mathcal{S}}$. -/
@[simp]
theorem simplexMarkRingHom_derivedResidualIdempotent (D S : Slice n G) :
    simplexMarkRingHom S (derivedResidualIdempotent D) =
      @ite ℤ (SliceOrbit.mk (sliceDerivedResidual S) = SliceOrbit.mk D)
        (Classical.propDecidable _) 1 0 := by
  classical
  rw [← simplexMarkOrbitRingHom_mk S, ← ghostMap_apply]
  by_cases h : SliceOrbit.mk (sliceDerivedResidual S) = SliceOrbit.mk D
  · simp [h, ghostMap_derivedResidualIdempotent_of_isConjSlice
      ((isConjSlice_sliceDerivedResidual_out_iff D S).mpr (SliceOrbit.mk_eq_mk_iff.mp h))]
  · simp [h, ghostMap_derivedResidualIdempotent_of_not_isConjSlice
      (mt (isConjSlice_sliceDerivedResidual_out_iff D S).mp
        fun hc ↦ h (SliceOrbit.mk_eq_mk_iff.mpr hc))]

/-- Characterization $\phi_{\bar{\mathcal{S}}}(e_D) = 1 \iff D^\infty(\bar{\mathcal{S}}) =_G D$.
-/
theorem simplexMarkRingHom_derivedResidualIdempotent_iff (D S : Slice n G) :
    simplexMarkRingHom S (derivedResidualIdempotent D) = 1 ↔
      IsConjSlice (sliceDerivedResidual S) D := by
  rw [← simplexMarkOrbitRingHom_mk S, ← ghostMap_apply, ghostMap_derivedResidualIdempotent_iff]
  exact isConjSlice_sliceDerivedResidual_out_iff D S

theorem simplexMarkRingHom_derivedResidualIdempotent_eq_zero_iff (D S : Slice n G) :
    simplexMarkRingHom S (derivedResidualIdempotent D) = 0 ↔
      ¬ IsConjSlice (sliceDerivedResidual S) D := by
  rw [← simplexMarkOrbitRingHom_mk S, ← ghostMap_apply,
    ghostMap_derivedResidualIdempotent_eq_zero_iff]
  exact not_congr (isConjSlice_sliceDerivedResidual_out_iff D S)

theorem simplexMarkRingHom_derivedResidualIdempotent_of_isConjSlice {D S : Slice n G}
    (h : IsConjSlice (sliceDerivedResidual S) D) :
    simplexMarkRingHom S (derivedResidualIdempotent D) = 1 :=
  (simplexMarkRingHom_derivedResidualIdempotent_iff D S).mpr h

theorem simplexMarkRingHom_derivedResidualIdempotent_of_not_isConjSlice {D S : Slice n G}
    (h : ¬ IsConjSlice (sliceDerivedResidual S) D) :
    simplexMarkRingHom S (derivedResidualIdempotent D) = 0 :=
  (simplexMarkRingHom_derivedResidualIdempotent_eq_zero_iff D S).mpr h

/-- Conjugate slices determine the same derived-residual idempotent in $B_n(G)$. -/
theorem derivedResidualIdempotent_eq_of_isConjSlice {D₁ D₂ : Slice n G} (h : IsConjSlice D₁ D₂) :
    derivedResidualIdempotent D₁ = derivedResidualIdempotent D₂ := by
  classical
  refine ghostMap_injective (funext fun o ↦ ?_)
  rw [ghostMap_derivedResidualIdempotent, ghostMap_derivedResidualIdempotent,
    SliceOrbit.mk_eq_mk_iff.mpr h]

@[simp]
theorem derivedResidualIdempotent_smul (g : G) (D : Slice n G) :
    derivedResidualIdempotent (g • D) = derivedResidualIdempotent D :=
  derivedResidualIdempotent_eq_of_isConjSlice (isConjSlice_symm (isConjSlice_iff.mpr ⟨g, rfl⟩))

/-- Every `derivedResidualIdempotent D` is an idempotent element of $B_n(G)$. -/
theorem isIdempotentElem_derivedResidualIdempotent (D : Slice n G) :
    IsIdempotentElem (derivedResidualIdempotent D) := by
  classical
  rw [isIdempotentElem_iff]
  refine ghostMap_injective (funext fun o ↦ ?_)
  rw [map_mul, Pi.mul_apply, ghostMap_derivedResidualIdempotent]
  split_ifs <;> simp

/-- `derivedResidualIdempotent D` is nonzero whenever $D$ is conjugate to
$D^\infty(\bar{\mathcal{S}})$ for some $n$-slice $\bar{\mathcal{S}}$. -/
theorem derivedResidualIdempotent_ne_zero {D : Slice n G}
    (h : ∃ S : Slice n G, IsConjSlice (sliceDerivedResidual S) D) :
    derivedResidualIdempotent D ≠ 0 := by
  rcases h with ⟨S, hS⟩
  intro h0
  have h1 := simplexMarkRingHom_derivedResidualIdempotent_of_isConjSlice hS
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

/-- For every $n$-slice $\bar{\mathcal{S}}$, the idempotent $e_{D^\infty(\bar{\mathcal{S}})}$ is
nonzero in $B_n(G)$. -/
theorem derivedResidualIdempotent_sliceDerivedResidual_ne_zero (S : Slice n G) :
    derivedResidualIdempotent (sliceDerivedResidual S) ≠ 0 :=
  derivedResidualIdempotent_ne_zero ⟨S, isConjSlice_refl _⟩

omit [Finite G] in
/-- The coordinatewise derived residual of the bottom slice $\bot$ is $\bot$. -/
theorem sliceDerivedResidual_bot_eq_bot :
    sliceDerivedResidual (⊥ : Slice n G) = (⊥ : Slice n G) :=
  DFunLike.ext _ _ fun i ↦ by
    rw [sliceDerivedResidual_apply]
    exact le_antisymm (derivedResidual_le _) bot_le

/-- The idempotent $e_\bot$ attached to the trivial slice $\bot$ is nonzero in $B_n(G)$. -/
theorem derivedResidualIdempotent_bot_ne_zero :
    derivedResidualIdempotent (⊥ : Slice n G) ≠ 0 :=
  derivedResidualIdempotent_ne_zero
    ⟨⊥, by rw [sliceDerivedResidual_bot_eq_bot]; exact isConjSlice_refl _⟩

/-- Characterization of `PrimeSpectrum.basicOpen (derivedResidualIdempotent D)` on any prime ideal
of the form $I_{\bar{\mathcal{S}}, p}$. -/
theorem mem_basicOpen_derivedResidualIdempotent_iff (D : Slice n G)
    {P : PrimeSpectrum (SimplicialBurnside n G)} {S : Slice n G} {p : ℕ}
    (hP : P.asIdeal = slicePrimeIdeal S p) :
    P ∈ PrimeSpectrum.basicOpen (derivedResidualIdempotent D) ↔
      IsConjSlice (sliceDerivedResidual S) D := by
  rw [PrimeSpectrum.mem_basicOpen, hP, mem_slicePrimeIdeal_iff]
  by_cases h : IsConjSlice (sliceDerivedResidual S) D
  · rw [simplexMarkRingHom_derivedResidualIdempotent_of_isConjSlice h, Int.cast_one]
    refine ⟨fun _ ↦ h, fun _ h1 ↦ P.isPrime.ne_top ?_⟩
    exact Ideal.eq_top_of_isUnit_mem _
      (by rwa [hP, mem_slicePrimeIdeal_iff, map_one, Int.cast_one]) isUnit_one
  · rw [simplexMarkRingHom_derivedResidualIdempotent_of_not_isConjSlice h, Int.cast_zero]
    exact ⟨fun hne ↦ absurd rfl hne, fun hc ↦ absurd hc h⟩

theorem mem_slicePrimeIdeal_derivedResidualIdempotent_iff (D S : Slice n G) {p : ℕ}
    (hp : p = 0 ∨ p.Prime) :
    derivedResidualIdempotent D ∈ slicePrimeIdeal S p ↔
      ¬ IsConjSlice (sliceDerivedResidual S) D := by
  let P : PrimeSpectrum (SimplicialBurnside n G) :=
    ⟨slicePrimeIdeal S p, isPrime_slicePrimeIdeal S hp⟩
  exact not_not.symm.trans (mem_basicOpen_derivedResidualIdempotent_iff D (P := P) rfl).not

theorem one_sub_derivedResidualIdempotent_mem_slicePrimeIdeal_iff (D S : Slice n G) {p : ℕ}
    (hp : p = 0 ∨ p.Prime) :
    1 - derivedResidualIdempotent D ∈ slicePrimeIdeal S p ↔
      IsConjSlice (sliceDerivedResidual S) D := by
  refine ⟨fun h1 ↦ by_contra fun hn ↦ ?_, fun h ↦ ?_⟩
  · have he := (mem_slicePrimeIdeal_derivedResidualIdempotent_iff D S hp).mpr hn
    have h1m := (slicePrimeIdeal S p).add_mem h1 he
    rw [sub_add_cancel] at h1m
    exact (isPrime_slicePrimeIdeal S hp).ne_top (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
  · rw [mem_slicePrimeIdeal_iff, map_sub, map_one,
      simplexMarkRingHom_derivedResidualIdempotent_of_isConjSlice h, sub_self, Int.cast_zero]

end DerivedResidualIdempotent

/-! ### Connected components of $\mathrm{Spec}(B_n(G))$ -/

section ConnectedComponents

variable {n : ℕ} {G : Type u} [Group G] [Finite G]

/-- Arbitrary prime-spectrum form of the forward direction: if $P, Q \in \mathrm{Spec}(B_n(G))$
equal $I_{\bar{\mathcal{S}}, p}$ and $I_{\bar{\mathcal{S}}', p'}$ and lie in the same connected
component, then $D^\infty(\bar{\mathcal{S}}) =_G D^\infty(\bar{\mathcal{S}}')$. -/
theorem isConjSlice_sliceDerivedResidual_of_connectedComponent_eq_primeSpectrum
    {P Q : PrimeSpectrum (SimplicialBurnside n G)}
    (hcc : connectedComponent P = connectedComponent Q)
    {S S' : Slice n G} {p p' : ℕ}
    (hP : P.asIdeal = slicePrimeIdeal S p) (hQ : Q.asIdeal = slicePrimeIdeal S' p') :
    IsConjSlice (sliceDerivedResidual S) (sliceDerivedResidual S') := by
  let e := derivedResidualIdempotent (sliceDerivedResidual S)
  have hcl : IsClopen (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum (SimplicialBurnside n G))) :=
    PrimeSpectrum.isClopen_iff.mpr ⟨e, isIdempotentElem_derivedResidualIdempotent _, rfl⟩
  have hP_mem : P ∈ PrimeSpectrum.basicOpen e :=
    (mem_basicOpen_derivedResidualIdempotent_iff (sliceDerivedResidual S) hP).mpr
      (isConjSlice_refl _)
  have hQ_mem : Q ∈ PrimeSpectrum.basicOpen e :=
    hcl.connectedComponent_subset hP_mem (by rw [hcc]; exact mem_connectedComponent)
  exact isConjSlice_symm
    ((mem_basicOpen_derivedResidualIdempotent_iff (sliceDerivedResidual S) hQ).mp hQ_mem)

/-- Forward direction of the connected-component criterion: if $I_{\bar{\mathcal{S}}, p}$ and
$I_{\bar{\mathcal{S}}', p'}$ lie in the same connected component of $\mathrm{Spec}(B_n(G))$, then
$D^\infty(\bar{\mathcal{S}}) =_G D^\infty(\bar{\mathcal{S}}')$. -/
theorem isConjSlice_sliceDerivedResidual_of_connectedComponent_eq {S S' : Slice n G}
    {p p' : ℕ} (hp : p = 0 ∨ p.Prime) (hp' : p' = 0 ∨ p'.Prime)
    (hcc : connectedComponent
        (⟨slicePrimeIdeal S p, isPrime_slicePrimeIdeal S hp⟩ :
          PrimeSpectrum (SimplicialBurnside n G)) =
      connectedComponent
        ⟨slicePrimeIdeal S' p', isPrime_slicePrimeIdeal S' hp'⟩) :
    IsConjSlice (sliceDerivedResidual S) (sliceDerivedResidual S') :=
  isConjSlice_sliceDerivedResidual_of_connectedComponent_eq_primeSpectrum hcc rfl rfl

/-- Any two prime ideals $P, Q \in \mathrm{Spec}(B_n(G))$ in the same connected component admit
slice-prime representations $P = I_{\bar{\mathcal{S}}, p}$ and $Q = I_{\bar{\mathcal{S}}', p'}$
with $D^\infty(\bar{\mathcal{S}}) =_G D^\infty(\bar{\mathcal{S}}')$. -/
theorem exists_slicePrimeIdeal_isConjSlice_of_connectedComponent_eq
    {P Q : PrimeSpectrum (SimplicialBurnside n G)}
    (hcc : connectedComponent P = connectedComponent Q) :
    ∃ (S S' : Slice n G) (p p' : ℕ),
      (p = 0 ∨ p.Prime) ∧ (p' = 0 ∨ p'.Prime) ∧
      P.asIdeal = slicePrimeIdeal S p ∧ Q.asIdeal = slicePrimeIdeal S' p' ∧
      IsConjSlice (sliceDerivedResidual S) (sliceDerivedResidual S') := by
  have hP_prop := exists_unique_orbitPrimeIdeal_eq P.asIdeal
  dsimp only at hP_prop
  obtain ⟨hp, oP, ⟨hP_eq, _⟩, _⟩ := hP_prop
  have hQ_prop := exists_unique_orbitPrimeIdeal_eq Q.asIdeal
  dsimp only at hQ_prop
  obtain ⟨hp', oQ, ⟨hQ_eq, _⟩, _⟩ := hQ_prop
  rw [orbitPrimeIdeal_def] at hP_eq hQ_eq
  exact ⟨oP.out, oQ.out, _, _, hp, hp', hP_eq, hQ_eq,
    isConjSlice_sliceDerivedResidual_of_connectedComponent_eq_primeSpectrum hcc hP_eq hQ_eq⟩

/-- Every prime ideal $I_{\bar{\mathcal{S}}, p}$ lies in the same connected component as the
minimal prime $I_{\bar{\mathcal{S}}, 0}$. -/
theorem connectedComponent_slicePrimeIdeal_eq_zero (S : Slice n G) {p : ℕ}
    (hp : p = 0 ∨ p.Prime) :
    connectedComponent
        (⟨slicePrimeIdeal S p, isPrime_slicePrimeIdeal S hp⟩ :
          PrimeSpectrum (SimplicialBurnside n G)) =
      connectedComponent
        ⟨slicePrimeIdeal S 0, isPrime_slicePrimeIdeal S (.inl rfl)⟩ :=
  (connectedComponent_eq_of_specializes
    ((PrimeSpectrum.le_iff_specializes _ _).mp (slicePrimeIdeal_zero_le_slicePrimeIdeal S p))).symm

/-- An elementary $p$-extension step $\bar{\mathcal{B}} = P \bar{\mathcal{A}}$ preserves the
connected component of $I_{-, 0}$ in $\mathrm{Spec}(B_n(G))$. -/
theorem connectedComponent_eq_of_slicePStep {A B : Slice n G} (h : SlicePStep A B) :
    connectedComponent
        (⟨slicePrimeIdeal A 0, isPrime_slicePrimeIdeal A (.inl rfl)⟩ :
          PrimeSpectrum (SimplicialBurnside n G)) =
      connectedComponent
        ⟨slicePrimeIdeal B 0, isPrime_slicePrimeIdeal B (.inl rfl)⟩ := by
  rcases slicePStep_iff.mp h with ⟨p, P, hp, hP, hPN, rfl⟩
  have heq_p : slicePrimeIdeal A p = slicePrimeIdeal (mulSubgroupSlice hPN) p := by
    ext x
    rw [mem_slicePrimeIdeal_iff, mem_slicePrimeIdeal_iff,
      simplexMarkRingHom_modEq_mulSubgroupSlice hp hP hPN x]
  have hp_pt :
      (⟨slicePrimeIdeal A p, isPrime_slicePrimeIdeal A (.inr hp)⟩ :
          PrimeSpectrum (SimplicialBurnside n G)) =
        ⟨slicePrimeIdeal (mulSubgroupSlice hPN) p,
          isPrime_slicePrimeIdeal (mulSubgroupSlice hPN) (.inr hp)⟩ :=
    PrimeSpectrum.ext heq_p
  exact (connectedComponent_slicePrimeIdeal_eq_zero A (.inr hp)).symm.trans
    ((congrArg connectedComponent hp_pt).trans
      (connectedComponent_slicePrimeIdeal_eq_zero (mulSubgroupSlice hPN) (.inr hp)))

/-- A directed chain of `SlicePStep` moves preserves the connected component of $I_{-, 0}$ in
$\mathrm{Spec}(B_n(G))$. -/
theorem connectedComponent_eq_of_reflTransGen_slicePStep {A B : Slice n G}
    (h : Relation.ReflTransGen SlicePStep A B) :
    connectedComponent
        (⟨slicePrimeIdeal A 0, isPrime_slicePrimeIdeal A (.inl rfl)⟩ :
          PrimeSpectrum (SimplicialBurnside n G)) =
      connectedComponent
        ⟨slicePrimeIdeal B 0, isPrime_slicePrimeIdeal B (.inl rfl)⟩ := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (connectedComponent_eq_of_slicePStep hstep)

/-- Any symmetric `SlicePStepChain` preserves the connected component of $I_{-, 0}$ in
$\mathrm{Spec}(B_n(G))$. -/
theorem connectedComponent_eq_of_slicePStepChain {A B : Slice n G} (h : SlicePStepChain A B) :
    connectedComponent
        (⟨slicePrimeIdeal A 0, isPrime_slicePrimeIdeal A (.inl rfl)⟩ :
          PrimeSpectrum (SimplicialBurnside n G)) =
      connectedComponent
        ⟨slicePrimeIdeal B 0, isPrime_slicePrimeIdeal B (.inl rfl)⟩ := by
  rw [slicePStepChain_iff] at h
  induction h with
  | rel _ _ hab => exact connectedComponent_eq_of_slicePStep hab
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Unconditional coordinate-$0$ reduction: for every $n$-slice $\bar{\mathcal{S}}$ and every
$p = 0$ or prime, $I_{(D^\infty(S_0), S_1, \dots, S_n), 0}$ and $I_{\bar{\mathcal{S}}, p}$ lie
in the same connected component of $\mathrm{Spec}(B_n(G))$. -/
theorem connectedComponent_withZero_derivedResidual_eq (S : Slice n G) {p : ℕ}
    (hp : p = 0 ∨ p.Prime) :
    connectedComponent
        (⟨slicePrimeIdeal (S.withZero (derivedResidual (S 0))) 0,
            isPrime_slicePrimeIdeal _ (.inl rfl)⟩ :
          PrimeSpectrum (SimplicialBurnside n G)) =
      connectedComponent
        ⟨slicePrimeIdeal S p, isPrime_slicePrimeIdeal S hp⟩ :=
  (connectedComponent_eq_of_reflTransGen_slicePStep
    (exists_reflTransGen_slicePStep_zero_derivedResidual S)).trans
    (connectedComponent_slicePrimeIdeal_eq_zero S hp).symm

/-- Closure-intersection criterion: $\overline{I_{\bar{\mathcal{S}}, 0}} \cap
\overline{I_{\bar{\mathcal{S}}', 0}} \neq \emptyset$ in $\mathrm{Spec}(B_n(G))$ if and only
if $\bar{\mathcal{S}} \overset{p}{\sim} \bar{\mathcal{S}}'$ for some prime $p$. -/
theorem closure_slicePrimeIdeal_zero_inter_nonempty_iff (S S' : Slice n G) :
    let P : PrimeSpectrum (SimplicialBurnside n G) :=
      ⟨slicePrimeIdeal S 0, isPrime_slicePrimeIdeal S (.inl rfl)⟩
    let P' : PrimeSpectrum (SimplicialBurnside n G) :=
      ⟨slicePrimeIdeal S' 0, isPrime_slicePrimeIdeal S' (.inl rfl)⟩
    (closure ({P} : Set (PrimeSpectrum (SimplicialBurnside n G))) ∩ closure {P'}).Nonempty ↔
      ∃ (p : ℕ) (hp : p.Prime), SliceArrowEquiv p hp S S' := by
  intro P P'
  constructor
  · rintro ⟨Q, hQP, hQP'⟩
    have hle : slicePrimeIdeal S 0 ≤ Q.asIdeal :=
      (PrimeSpectrum.le_iff_specializes _ _).mpr (specializes_iff_mem_closure.mpr hQP)
    have hle' : slicePrimeIdeal S' 0 ≤ Q.asIdeal :=
      (PrimeSpectrum.le_iff_specializes _ _).mpr (specializes_iff_mem_closure.mpr hQP')
    have hQ_prop := exists_unique_orbitPrimeIdeal_eq Q.asIdeal
    dsimp only at hQ_prop
    obtain ⟨hq, oK, ⟨hQ_eq, hndvd⟩, _⟩ := hQ_prop
    rw [orbitPrimeIdeal_def] at hQ_eq
    have hadm : IsAdmissiblePrimePair oK.out (ringChar (SimplicialBurnside n G ⧸ Q.asIdeal)) :=
      isAdmissiblePrimePair_iff.mpr ⟨hq, by
        rwa [simplexMarkOrbitRingHom_sliceOrbitGen, simplexMark_self_eq_card_weylGroup] at hndvd⟩
    rw [hQ_eq] at hle hle'
    have hsub := (slicePrimeIdeal_le_slicePrimeIdeal_iff (isAdmissiblePrimePair_zero S) hadm).mp
      hle
    have hsub' := (slicePrimeIdeal_le_slicePrimeIdeal_iff (isAdmissiblePrimePair_zero S') hadm).mp
      hle'
    rcases hq with h0 | hpr
    · rw [h0] at hsub hsub'
      rcases hsub with ⟨_, hconj⟩ | ⟨hp0, _⟩
      · rcases hsub' with ⟨_, hconj'⟩ | ⟨hp0, _⟩
        · exact ⟨2, Nat.prime_two, (sliceArrowEquiv_iff Nat.prime_two).mpr
            (sliceArrowPrime_eq_of_isConjSlice Nat.prime_two
              (isConjSlice_trans hconj (isConjSlice_symm hconj')))⟩
        · exact absurd rfl hp0.ne_zero
      · exact absurd rfl hp0.ne_zero
    · rcases hsub with ⟨h0, _⟩ | ⟨hp, _, har⟩
      · exact absurd h0.symm hpr.ne_zero
      · rcases hsub' with ⟨h0', _⟩ | ⟨hp', _, har'⟩
        · exact absurd h0'.symm hpr.ne_zero
        · exact ⟨_, hp, (sliceArrowEquiv_iff hp).mpr (har.trans har'.symm)⟩
  · rintro ⟨p, hp, har⟩
    let o := sliceArrowPrime p hp S
    have hpo : IsPrimeCoprimeSlice p o.out := isPrimeCoprimeSlice_sliceArrowPrime p hp S
    let Q : PrimeSpectrum (SimplicialBurnside n G) :=
      ⟨slicePrimeIdeal o.out p, isPrime_slicePrimeIdeal o.out (.inr hp)⟩
    have hadm : IsAdmissiblePrimePair o.out p := (isAdmissiblePrimePair_prime_iff hp).mpr hpo
    have harS : sliceArrowPrime p hp S = SliceOrbit.mk o.out := by rw [sliceOrbit_mk_out]
    have harS' : sliceArrowPrime p hp S' = SliceOrbit.mk o.out := by
      rw [← (sliceArrowEquiv_iff hp).mp har, sliceOrbit_mk_out]
    have hle : slicePrimeIdeal S 0 ≤ slicePrimeIdeal o.out p :=
      (slicePrimeIdeal_le_slicePrimeIdeal_iff (isAdmissiblePrimePair_zero S) hadm).mpr
        (Or.inr ⟨hp, rfl, harS⟩)
    have hle' : slicePrimeIdeal S' 0 ≤ slicePrimeIdeal o.out p :=
      (slicePrimeIdeal_le_slicePrimeIdeal_iff (isAdmissiblePrimePair_zero S') hadm).mpr
        (Or.inr ⟨hp, rfl, harS'⟩)
    exact ⟨Q, specializes_iff_mem_closure.mp ((PrimeSpectrum.le_iff_specializes _ _).mp hle),
      specializes_iff_mem_closure.mp ((PrimeSpectrum.le_iff_specializes _ _).mp hle')⟩

/-- Sharp repair of the reverse implication: when each derived residual $D^\infty(S_j)$ is normal
in $S_n$ and each $D^\infty(S'_j)$ is normal in $S'_n$, conjugacy
$D^\infty(\bar{\mathcal{S}}) =_G D^\infty(\bar{\mathcal{S}}')$ implies that
$I_{\bar{\mathcal{S}}, p}$ and $I_{\bar{\mathcal{S}}', p'}$ lie in the same connected component of
$\mathrm{Spec}(B_n(G))$. -/
theorem connectedComponent_eq_of_isConjSlice_sliceDerivedResidual {S S' : Slice n G}
    {p p' : ℕ} (hp : p = 0 ∨ p.Prime) (hp' : p' = 0 ∨ p'.Prime)
    (hnormS : ∀ j : Fin (n + 1),
      ((derivedResidual (S j)).subgroupOf (S (Fin.last n))).Normal)
    (hnormS' : ∀ j : Fin (n + 1),
      ((derivedResidual (S' j)).subgroupOf (S' (Fin.last n))).Normal)
    (hconj : IsConjSlice (sliceDerivedResidual S) (sliceDerivedResidual S')) :
    connectedComponent
        (⟨slicePrimeIdeal S p, isPrime_slicePrimeIdeal S hp⟩ :
          PrimeSpectrum (SimplicialBurnside n G)) =
      connectedComponent
        ⟨slicePrimeIdeal S' p', isPrime_slicePrimeIdeal S' hp'⟩ := by
  have hS := (connectedComponent_slicePrimeIdeal_eq_zero S hp).trans
    (connectedComponent_eq_of_slicePStepChain
      (exists_slicePStepChain_sliceDerivedResidual S hnormS)).symm
  have hS' := (connectedComponent_slicePrimeIdeal_eq_zero S' hp').trans
    (connectedComponent_eq_of_slicePStepChain
      (exists_slicePStepChain_sliceDerivedResidual S' hnormS')).symm
  have hmid :
      (⟨slicePrimeIdeal (sliceDerivedResidual S) 0,
          isPrime_slicePrimeIdeal (sliceDerivedResidual S) (.inl rfl)⟩ :
        PrimeSpectrum (SimplicialBurnside n G)) =
        ⟨slicePrimeIdeal (sliceDerivedResidual S') 0,
          isPrime_slicePrimeIdeal (sliceDerivedResidual S') (.inl rfl)⟩ :=
    PrimeSpectrum.ext (slicePrimeIdeal_eq_of_isConjSlice hconj 0)
  rw [hS, hS', hmid]

/-- Equivalence characterization of connected components of $\mathrm{Spec}(B_n(G))$ under the
normality hypothesis that each $D^\infty(S_j)$ and $D^\infty(S'_j)$ is normal in the top
coordinate. -/
theorem connectedComponent_eq_iff_isConjSlice_sliceDerivedResidual_of_normal {S S' : Slice n G}
    {p p' : ℕ} (hp : p = 0 ∨ p.Prime) (hp' : p' = 0 ∨ p'.Prime)
    (hnormS : ∀ j : Fin (n + 1),
      ((derivedResidual (S j)).subgroupOf (S (Fin.last n))).Normal)
    (hnormS' : ∀ j : Fin (n + 1),
      ((derivedResidual (S' j)).subgroupOf (S' (Fin.last n))).Normal) :
    connectedComponent
        (⟨slicePrimeIdeal S p, isPrime_slicePrimeIdeal S hp⟩ :
          PrimeSpectrum (SimplicialBurnside n G)) =
      connectedComponent
        ⟨slicePrimeIdeal S' p', isPrime_slicePrimeIdeal S' hp'⟩ ↔
      IsConjSlice (sliceDerivedResidual S) (sliceDerivedResidual S') :=
  ⟨isConjSlice_sliceDerivedResidual_of_connectedComponent_eq hp hp',
    connectedComponent_eq_of_isConjSlice_sliceDerivedResidual hp hp' hnormS hnormS'⟩

omit [Finite G] in
/-- Conjugacy of $0$-slices of derived residuals coincides with subgroup conjugacy of
$D^\infty(S_0)$ and $D^\infty(S'_0)$. -/
theorem isConjSlice_sliceDerivedResidual_zero_iff (S S' : Slice 0 G) :
    IsConjSlice (sliceDerivedResidual S) (sliceDerivedResidual S') ↔
      ∃ g : G, MulAut.conj g • derivedResidual (S 0) = derivedResidual (S' 0) := by
  rw [isConjSlice_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨g, ?_⟩, fun ⟨g, hg⟩ ↦ ⟨g, DFunLike.ext _ _ fun i ↦ ?_⟩⟩
  · have h0 := congrArg (fun T : Slice 0 G ↦ T 0) hg
    simpa [smul_slice_apply, sliceDerivedResidual_apply] using h0
  · obtain rfl : i = 0 := Fin.eq_zero i
    simpa [smul_slice_apply, sliceDerivedResidual_apply] using hg

/-- Unconditional $n = 0$ specialization: $I_{\bar{\mathcal{S}}, p}$ and
$I_{\bar{\mathcal{S}}', p'}$ lie in the same connected component of $\mathrm{Spec}(B_0(G))$ if
and only if $D^\infty(\bar{\mathcal{S}}) =_G D^\infty(\bar{\mathcal{S}}')$. -/
theorem connectedComponent_zero_eq_iff_isConjSlice_derivedResidual {S S' : Slice 0 G}
    {p p' : ℕ} (hp : p = 0 ∨ p.Prime) (hp' : p' = 0 ∨ p'.Prime) :
    connectedComponent
        (⟨slicePrimeIdeal S p, isPrime_slicePrimeIdeal S hp⟩ :
          PrimeSpectrum (SimplicialBurnside 0 G)) =
      connectedComponent
        ⟨slicePrimeIdeal S' p', isPrime_slicePrimeIdeal S' hp'⟩ ↔
      IsConjSlice (sliceDerivedResidual S) (sliceDerivedResidual S') := by
  have hnorm : ∀ (T : Slice 0 G) (j : Fin 1),
      ((derivedResidual (T j)).subgroupOf (T (Fin.last 0))).Normal := fun T j ↦ by
    obtain rfl : j = 0 := Subsingleton.elim j 0
    exact derivedResidual_normal_subgroupOf (T 0)
  exact connectedComponent_eq_iff_isConjSlice_sliceDerivedResidual_of_normal hp hp'
    (hnorm S) (hnorm S')

/-- When $G$ is solvable, any two slice prime ideals $I_{\bar{\mathcal{S}}, p}$ and
$I_{\bar{\mathcal{S}}', p'}$ lie in the same connected component of $\mathrm{Spec}(B_n(G))$. -/
theorem connectedComponent_slicePrimeIdeal_eq_of_isSolvable [Group.IsSolvable G]
    {S S' : Slice n G} {p p' : ℕ} (hp : p = 0 ∨ p.Prime) (hp' : p' = 0 ∨ p'.Prime) :
    connectedComponent
        (⟨slicePrimeIdeal S p, isPrime_slicePrimeIdeal S hp⟩ :
          PrimeSpectrum (SimplicialBurnside n G)) =
      connectedComponent
        ⟨slicePrimeIdeal S' p', isPrime_slicePrimeIdeal S' hp'⟩ := by
  have hbot : ∀ T : Slice n G, sliceDerivedResidual T = ⊥ := fun T ↦
    DFunLike.ext _ _ fun i ↦ (sliceDerivedResidual_eq_bot_iff T).mpr inferInstance i
  have hnorm : ∀ (T : Slice n G) (j : Fin (n + 1)),
      ((derivedResidual (T j)).subgroupOf (T (Fin.last n))).Normal := fun T j ↦ by
    have hj : derivedResidual (T j) = ⊥ := by
      rw [← sliceDerivedResidual_apply T j, hbot T]; rfl
    rw [hj, Subgroup.bot_subgroupOf]
    infer_instance
  exact connectedComponent_eq_of_isConjSlice_sliceDerivedResidual hp hp' (hnorm S) (hnorm S')
    (by rw [hbot S, hbot S']; exact isConjSlice_refl _)

/-- When $G$ is solvable, all prime ideals in $\mathrm{Spec}(B_n(G))$ lie in the same connected
component. -/
theorem connectedComponent_eq_of_isSolvable [Group.IsSolvable G]
    (P Q : PrimeSpectrum (SimplicialBurnside n G)) :
    connectedComponent P = connectedComponent Q := by
  have hP := exists_unique_orbitPrimeIdeal_eq P.asIdeal
  dsimp only at hP
  obtain ⟨hp, oP, ⟨hP_eq, _⟩, _⟩ := hP
  have hQ := exists_unique_orbitPrimeIdeal_eq Q.asIdeal
  dsimp only at hQ
  obtain ⟨hq, oQ, ⟨hQ_eq, _⟩, _⟩ := hQ
  rw [orbitPrimeIdeal_def] at hP_eq hQ_eq
  have hP_pt : P = ⟨slicePrimeIdeal oP.out _, isPrime_slicePrimeIdeal oP.out hp⟩ :=
    PrimeSpectrum.ext hP_eq
  have hQ_pt : Q = ⟨slicePrimeIdeal oQ.out _, isPrime_slicePrimeIdeal oQ.out hq⟩ :=
    PrimeSpectrum.ext hQ_eq
  rw [hP_pt, hQ_pt]
  exact connectedComponent_slicePrimeIdeal_eq_of_isSolvable hp hq

end ConnectedComponents

/-! ### Connectedness of $\mathrm{Spec}(B_n(G))$ and solvability of $G$ -/

section SolvabilityCharacterization

section IdempotentMarks

variable {n : ℕ} {G : Type u} [Group G] [Finite G]

/-- Every mark $\phi_{\bar{\mathcal{S}}}(e)$ of an idempotent $e \in B_n(G)$ is $0$ or $1$. -/
theorem simplexMarkRingHom_eq_zero_or_one_of_isIdempotentElem {e : SimplicialBurnside n G}
    (he : IsIdempotentElem e) (S : Slice n G) :
    simplexMarkRingHom S e = 0 ∨ simplexMarkRingHom S e = 1 := by
  have hidem := congrArg (simplexMarkRingHom S) he.eq
  rw [map_mul] at hidem
  have hfac : simplexMarkRingHom S e * (simplexMarkRingHom S e - 1) = 0 := by
    rw [mul_sub, mul_one, hidem, sub_self]
  exact (mul_eq_zero.mp hfac).imp id sub_eq_zero.mp

/-- Along an elementary $p$-extension step `SlicePStep A B`, every idempotent of $B_n(G)$ has
equal marks at $A$ and $B$. -/
theorem simplexMarkRingHom_eq_of_slicePStep_of_isIdempotentElem {e : SimplicialBurnside n G}
    (he : IsIdempotentElem e) {A B : Slice n G} (h : SlicePStep A B) :
    simplexMarkRingHom A e = simplexMarkRingHom B e := by
  rcases slicePStep_iff.mp h with ⟨p, P, hp, hP, hPN, rfl⟩
  have hmod : (simplexMarkRingHom A e : ZMod p) =
      (simplexMarkRingHom (mulSubgroupSlice hPN) e : ZMod p) :=
    simplexMarkRingHom_modEq_mulSubgroupSlice hp hP hPN e
  have hdvd : (p : ℤ) ∣ simplexMarkRingHom A e - simplexMarkRingHom (mulSubgroupSlice hPN) e := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hmod, sub_self]
  have hp2 : (2 : ℤ) ≤ p := Int.ofNat_le.mpr hp.two_le
  rcases simplexMarkRingHom_eq_zero_or_one_of_isIdempotentElem he A with hA | hA <;>
    rcases simplexMarkRingHom_eq_zero_or_one_of_isIdempotentElem he (mulSubgroupSlice hPN) with
      hB | hB
  · rw [hA, hB]
  · exfalso
    rw [hA, hB] at hdvd
    have hle := Int.le_of_dvd (by norm_num) hdvd.neg_right
    omega
  · exfalso
    rw [hA, hB] at hdvd
    have hle := Int.le_of_dvd (by norm_num) hdvd
    omega
  · rw [hA, hB]

/-- Along any `SlicePStepChain A B`, every idempotent of $B_n(G)$ has equal marks at $A$ and
$B$. -/
theorem simplexMarkRingHom_eq_of_slicePStepChain_of_isIdempotentElem {e : SimplicialBurnside n G}
    (he : IsIdempotentElem e) {A B : Slice n G} (h : SlicePStepChain A B) :
    simplexMarkRingHom A e = simplexMarkRingHom B e := by
  rw [slicePStepChain_iff] at h
  induction h with
  | rel _ _ hab => exact simplexMarkRingHom_eq_of_slicePStep_of_isIdempotentElem he hab
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- If $G$ is finite and solvable, the only idempotents of $B_n(G)$ are $0$ and $1$. -/
theorem isIdempotentElem_eq_zero_or_eq_one_of_isSolvable [Group.IsSolvable G]
    {e : SimplicialBurnside n G} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  have hbot : ∀ S : Slice n G, sliceDerivedResidual S = ⊥ := fun S ↦
    DFunLike.ext _ _ fun i ↦ (sliceDerivedResidual_eq_bot_iff S).mpr inferInstance i
  have hnorm : ∀ (S : Slice n G) (j : Fin (n + 1)),
      ((derivedResidual (S j)).subgroupOf (S (Fin.last n))).Normal := fun S j ↦ by
    have hj : derivedResidual (S j) = ⊥ := by
      rw [← sliceDerivedResidual_apply S j, hbot S]; rfl
    rw [hj, Subgroup.bot_subgroupOf]
    infer_instance
  have hmark : ∀ S : Slice n G, simplexMarkRingHom S e = simplexMarkRingHom (⊥ : Slice n G) e :=
    fun S ↦ by
      have hchain : SlicePStepChain (⊥ : Slice n G) S :=
        (hbot S) ▸ exists_slicePStepChain_sliceDerivedResidual S (hnorm S)
      exact (simplexMarkRingHom_eq_of_slicePStepChain_of_isIdempotentElem he hchain).symm
  rcases simplexMarkRingHom_eq_zero_or_one_of_isIdempotentElem he ⊥ with h0 | h1
  · left
    refine ghostMap_injective (funext fun o ↦ ?_)
    rw [ghostMap_apply, simplexMarkOrbitRingHom_def, hmark o.out, h0, map_zero, Pi.zero_apply]
  · right
    refine ghostMap_injective (funext fun o ↦ ?_)
    rw [ghostMap_apply, simplexMarkOrbitRingHom_def, hmark o.out, h1, map_one, Pi.one_apply]

/-- If the only idempotents of $B_n(G)$ are $0$ and $1$, then $G$ is solvable. -/
theorem isSolvable_of_forall_isIdempotentElem_eq_zero_or_one
    (h : ∀ e : SimplicialBurnside n G, IsIdempotentElem e → e = 0 ∨ e = 1) :
    Group.IsSolvable G := by
  let e := derivedResidualIdempotent (⊥ : Slice n G)
  have he1 : e = 1 :=
    (h e (isIdempotentElem_derivedResidualIdempotent ⊥)).resolve_left
      derivedResidualIdempotent_bot_ne_zero
  have hmark : simplexMarkRingHom (⊤ : Slice n G) e = 1 := by rw [he1, map_one]
  obtain ⟨g, hg⟩ :=
    isConjSlice_iff.mp ((simplexMarkRingHom_derivedResidualIdempotent_iff ⊥ ⊤).mp hmark)
  have htop_bot : derivedResidual (⊤ : Subgroup G) = ⊥ := by
    have hi := congrArg (fun T : Slice n G ↦ T 0) hg
    rw [smul_slice_apply, sliceDerivedResidual_apply] at hi
    change MulAut.conj g • derivedResidual (⊤ : Subgroup G) = ⊥ at hi
    ext x
    rw [Subgroup.mem_bot]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ (derivedResidual (⊤ : Subgroup G)).one_mem⟩
    have hmem : MulAut.conj g x ∈ MulAut.conj g • derivedResidual (⊤ : Subgroup G) :=
      Subgroup.smul_mem_pointwise_smul x (MulAut.conj g) _ hx
    rw [hi, Subgroup.mem_bot] at hmem
    exact (MulAut.conj g).injective (by simpa using hmem)
  have _ : Group.IsSolvable (⊤ : Subgroup G) :=
    (derivedResidual_eq_bot_iff_isSolvable (⊤ : Subgroup G)).mp htop_bot
  exact Group.isSolvable_of_surjective (MonoidHom.range_eq_top.mp (Subgroup.range_subtype ⊤))

end IdempotentMarks

/-- Dress–Bouc–Tounkara idempotent criterion: $B_n(G)$ has no nontrivial idempotents if and only
if $G$ is solvable. -/
theorem forall_isIdempotentElem_eq_zero_or_one_iff_isSolvable
    (n : ℕ) (G : Type u) [Group G] [Finite G] :
    (∀ e : SimplicialBurnside n G, IsIdempotentElem e → e = 0 ∨ e = 1) ↔ Group.IsSolvable G :=
  ⟨isSolvable_of_forall_isIdempotentElem_eq_zero_or_one,
    fun _ _ he ↦ isIdempotentElem_eq_zero_or_eq_one_of_isSolvable he⟩

/-- Dress–Bouc–Tounkara connectedness criterion: $\mathrm{Spec}(B_n(G))$ is connected if and only
if $G$ is solvable. -/
theorem connectedSpace_primeSpectrum_iff_isSolvable
    (n : ℕ) (G : Type u) [Group G] [Finite G] :
    ConnectedSpace (PrimeSpectrum (SimplicialBurnside n G)) ↔ Group.IsSolvable G :=
  (TauCeti.connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one
    (R := SimplicialBurnside n G)).trans (forall_isIdempotentElem_eq_zero_or_one_iff_isSolvable n G)

private lemma isSolvable_perm_fin3 : Group.IsSolvable (Equiv.Perm (Fin 3)) := by
  let K : Subgroup (Equiv.Perm (Fin 3)) := Equiv.Perm.sign.ker
  have hK_comm : ∀ a b : K, a * b = b * a := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext <| by
    have hdec : ∀ x y : Equiv.Perm (Fin 3),
        Equiv.Perm.sign x = 1 → Equiv.Perm.sign y = 1 → x * y = y * x := by
      decide
    exact hdec a b (MonoidHom.mem_ker.mp ha) (MonoidHom.mem_ker.mp hb)
  have _ : Group.IsSolvable K := Group.isSolvable_of_comm hK_comm
  have _ : Group.IsSolvable ℤˣ := Group.isSolvable_of_comm mul_comm
  have _ : Group.IsSolvable (Equiv.Perm (Fin 3) ⧸ K) :=
    Group.isSolvable_of_isSolvable_injective (QuotientGroup.kerLift_injective Equiv.Perm.sign)
  exact Group.isSolvable_of_subgroup_quotient K

/-- Concrete intended-domain witness: for every $n \in \mathbb{N}$, $\mathrm{Spec}(B_n(S_3))$ is
connected. -/
theorem connectedSpace_primeSpectrum_perm_fin3 (n : ℕ) :
    ConnectedSpace (PrimeSpectrum (SimplicialBurnside n (Equiv.Perm (Fin 3)))) :=
  (connectedSpace_primeSpectrum_iff_isSolvable n (Equiv.Perm (Fin 3))).mpr isSolvable_perm_fin3

/-- Concrete non-solvable witness: for every $n \in \mathbb{N}$, $\mathrm{Spec}(B_n(S_5))$ is
disconnected. -/
theorem not_connectedSpace_primeSpectrum_perm_fin5 (n : ℕ) :
    ¬ ConnectedSpace (PrimeSpectrum (SimplicialBurnside n (Equiv.Perm (Fin 5)))) := fun h ↦
  Equiv.Perm.not_isSolvable_fin_5
    ((connectedSpace_primeSpectrum_iff_isSolvable n (Equiv.Perm (Fin 5))).mp h)

end SolvabilityCharacterization

end Papers.arxiv_2109_12620
