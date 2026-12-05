module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahima Tounkara, "Simplicial Burnside
   ring", arXiv:2109.12620, https://arxiv.org/abs/2109.12620. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.TensorProduct.Basic
public import Papers.arxiv_2109_12620.DerivedSlice
public import Papers.arxiv_2109_12620.GhostMap

import Mathlib.Algebra.CharP.Quotient
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.GroupTheory.Sylow
import Mathlib.RingTheory.Localization.Ideal

/-!
# Prime Ideals, $p$-Equivalence, and Localized Spectrum of $B_n(G)$

This module formalizes Section 5 through Remark 5.5(1) (Proposition 5.1 ``,
Notation 5.2, Proposition 5.3, Notation $\Theta_n(G)$, Proposition 5.4 ``, and
Remark 5.5(1), lines 878–954) of Ibrahima Tounkara, *Simplicial Burnside ring*
(`arXiv:2109.12620v1`), under standard Lean axioms. Connected components and primitive idempotents
of $(B_n(G))_{(p)}$ (Remark 5.5(2)) are developed in
`Papers.arxiv_2109_12620.LocalizedIdempotents`.

## Main declarations

In `Papers.arxiv_2109_12620`:
- Prime ideals (Prop. 5.1): `slicePrimeIdeal`, `orbitPrimeIdeal`, `isPrime_slicePrimeIdeal`,
  `isMaximal_slicePrimeIdeal_of_prime`, `exists_unique_orbitPrimeIdeal_eq`.
- $p$-equivalence and Sylow limit (Notation 5.2, Prop. 5.3): `IsPrimeCoprimeSlice`,
  `sliceArrowPrime`, `SliceArrowEquiv`, `equivalence_sliceArrowEquiv`, `sliceStepP`, `sliceSeqP`,
  `sliceLimitP`, `sliceArrowPrime_eq_mk_sliceLimitP`.
- Inclusion of prime ideals (Prop. 5.4): `IsAdmissiblePrimePair`,
  `slicePrimeIdeal_le_slicePrimeIdeal_iff`.
- Localized prime spectrum (Remark 5.5(1)): `SimplicialBurnsideAtPrime`, `locSlicePrimeIdeal`,
  `isPrime_locSlicePrimeIdeal`, `isMaximal_locSlicePrimeIdeal`,
  `primeSpectrum_loc_eq_slicePrimeIdeal`, `isMaximal_comap_slicePrimeIdeal_loc`,
  `locSlicePrimeIdeal_le_iff`, `locEmbeddingRat`, `locEmbeddingRat_injective`.

## Source correspondence

- `Simplicial_Burnside.tex` (`arXiv:2109.12620v1`, §5, L878–954):
  Prop. 5.1 `` (L881–911), Notation 5.2 (L915–930), Prop. 5.3 (L932–941),
  Prop. 5.4 `` (L942–951), and Remark 5.5(1) (L952–954).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2109_12620

open scoped TensorProduct Pointwise Papers.arxiv_2109_12620

universe u

private lemma sliceOrbit_mk_out {n : ℕ} {G : Type u} [Group G] (o : SliceOrbit n G) :
    SliceOrbit.mk o.out = o := Quotient.out_eq o

private lemma le_of_simplexMark_out_ne_zero {n : ℕ} {G : Type u} [Group G] [Finite G]
    {o₁ o₂ : SliceOrbit n G} (h : simplexMark o₁.out (quotientSimplex o₂.out) ≠ 0) :
    o₁ ≤ o₂ := by
  have _ := Finite.of_equiv _ (homQuotientSimplexEquivInvSet o₁.out (quotientSimplex o₂.out)).symm
  rw [simplexMark_def] at h
  rw [← sliceOrbit_mk_out o₁, ← sliceOrbit_mk_out o₂, SliceOrbit.mk_le_mk_iff]
  exact nonempty_hom_quotientSimplex_iff.mp (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero h)).1

private lemma card_weylGroup_eq_of_isConjSlice {n : ℕ} {G : Type u} [Group G] [Finite G]
    {S T : Slice n G} (h : IsConjSlice S T) :
    Nat.card (SliceWeylGroup S) = Nat.card (SliceWeylGroup T) := by
  rcases isConjSlice_iff.mp h with ⟨g, rfl⟩
  rw [← simplexMark_self_eq_card_weylGroup, ← simplexMark_self_eq_card_weylGroup,
    simplexMark_smul, simplexMark_of_iso S (quotientSimplexIsoOfSmul g S)]

/-! ### Prime ideals $I_{\bar{\mathcal{S}}, p}$ and Proposition 5.1 -/

section PrimeIdeals

variable {n : ℕ} {G : Type u} [Group G] [Finite G]

/-- The prime ideal $I_{\bar{\mathcal{S}}, p} = \ker(\pi_p \circ \phi_{\bar{\mathcal{S}}})$
of $B_n(G)$ associated to an $n$-slice $\bar{\mathcal{S}} \in \Pi_n(G)$ and $p \in \mathbb{N}$
(typically $p = 0$ or $p$ prime). -/
noncomputable def slicePrimeIdeal (S : Slice n G) (p : ℕ) : Ideal (SimplicialBurnside n G) :=
  RingHom.ker ((Int.castRingHom (ZMod p)).comp (simplexMarkRingHom S))

lemma slicePrimeIdeal_def (S : Slice n G) (p : ℕ) : slicePrimeIdeal S p =
    RingHom.ker ((Int.castRingHom (ZMod p)).comp (simplexMarkRingHom S)) := by rfl

@[simp] theorem mem_slicePrimeIdeal_iff {S : Slice n G} {p : ℕ} {x : SimplicialBurnside n G} :
    x ∈ slicePrimeIdeal S p ↔ (simplexMarkRingHom S x : ZMod p) = 0 := by
  rw [slicePrimeIdeal_def]; rfl

theorem mem_slicePrimeIdeal_iff_dvd {S : Slice n G} {p : ℕ} {x : SimplicialBurnside n G} :
    x ∈ slicePrimeIdeal S p ↔ (p : ℤ) ∣ simplexMarkRingHom S x := by
  rw [mem_slicePrimeIdeal_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Conjugate $n$-slices determine the same prime ideal $I_{\bar{\mathcal{S}}, p}$. -/
theorem slicePrimeIdeal_eq_of_isConjSlice {S T : Slice n G} (h : IsConjSlice S T) (p : ℕ) :
    slicePrimeIdeal S p = slicePrimeIdeal T p := by
  rw [slicePrimeIdeal_def, slicePrimeIdeal_def, simplexMarkRingHom_eq_of_isConjSlice h]

@[simp] theorem slicePrimeIdeal_smul (g : G) (S : Slice n G) (p : ℕ) :
    slicePrimeIdeal (g • S) p = slicePrimeIdeal S p :=
  slicePrimeIdeal_eq_of_isConjSlice (SliceOrbit.mk_eq_mk_iff.mp (SliceOrbit.mk_smul g S)) p

/-- The prime ideal $I_{o, p}$ of $B_n(G)$ associated to a slice orbit $o \in [\Pi_n(G)]$ and
$p \in \mathbb{N}$. -/
noncomputable def orbitPrimeIdeal (o : SliceOrbit n G) (p : ℕ) : Ideal (SimplicialBurnside n G) :=
  slicePrimeIdeal o.out p

lemma orbitPrimeIdeal_def (o : SliceOrbit n G) (p : ℕ) :
    orbitPrimeIdeal o p = slicePrimeIdeal o.out p := by rfl

@[simp] theorem orbitPrimeIdeal_mk (S : Slice n G) (p : ℕ) :
    orbitPrimeIdeal (SliceOrbit.mk S) p = slicePrimeIdeal S p :=
  slicePrimeIdeal_eq_of_isConjSlice (SliceOrbit.mk_eq_mk_iff.mp (Quotient.out_eq _)) p

@[simp] theorem mem_orbitPrimeIdeal_iff {o : SliceOrbit n G} {p : ℕ} {x : SimplicialBurnside n G} :
    x ∈ orbitPrimeIdeal o p ↔ (simplexMarkOrbitRingHom o x : ZMod p) = 0 := by
  rw [orbitPrimeIdeal_def, mem_slicePrimeIdeal_iff, simplexMarkOrbitRingHom_def]

theorem mem_orbitPrimeIdeal_iff_dvd {o : SliceOrbit n G} {p : ℕ} {x : SimplicialBurnside n G} :
    x ∈ orbitPrimeIdeal o p ↔ (p : ℤ) ∣ simplexMarkOrbitRingHom o x := by
  rw [mem_orbitPrimeIdeal_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem orbitPrimeIdeal_eq_ker (o : SliceOrbit n G) (p : ℕ) : orbitPrimeIdeal o p =
    RingHom.ker ((Int.castRingHom (ZMod p)).comp (simplexMarkOrbitRingHom o)) := by
  rw [orbitPrimeIdeal_def, slicePrimeIdeal_def, simplexMarkOrbitRingHom_def]

/-- For $p = 0$ or $p$ prime, $I_{\bar{\mathcal{S}}, p}$ is a prime ideal of $B_n(G)$. -/
theorem isPrime_slicePrimeIdeal (S : Slice n G) {p : ℕ} (hp : p = 0 ∨ p.Prime) :
    (slicePrimeIdeal S p).IsPrime := by
  rw [slicePrimeIdeal_def]
  rcases hp with rfl | hp
  · have : IsDomain (ZMod 0) := inferInstanceAs (IsDomain ℤ); exact RingHom.ker_isPrime _
  · have : Fact p.Prime := ⟨hp⟩; exact RingHom.ker_isPrime _

/-- For $p = 0$ or $p$ prime, $I_{o, p}$ is a prime ideal of $B_n(G)$. -/
theorem isPrime_orbitPrimeIdeal (o : SliceOrbit n G) {p : ℕ} (hp : p = 0 ∨ p.Prime) :
    (orbitPrimeIdeal o p).IsPrime := isPrime_slicePrimeIdeal o.out hp

/-- Canonical quotient ring isomorphism $B_n(G) / I_{\bar{\mathcal{S}}, p} \simeq+*
\mathbb{Z}/p\mathbb{Z}$ for every $p \in \mathbb{N}$. -/
noncomputable def quotientSlicePrimeIdealEquivZMod (S : Slice n G) (p : ℕ) :
    (SimplicialBurnside n G ⧸ slicePrimeIdeal S p) ≃+* ZMod p :=
  (Ideal.quotEquivOfEq (slicePrimeIdeal_def S p)).trans (RingHom.quotientKerEquivOfSurjective
    (f := (Int.castRingHom (ZMod p)).comp (simplexMarkRingHom S)) (ZMod.ringHom_surjective _))

@[simp] theorem quotientSlicePrimeIdealEquivZMod_apply_mk (S : Slice n G) (p : ℕ)
    (x : SimplicialBurnside n G) :
    quotientSlicePrimeIdealEquivZMod S p (Ideal.Quotient.mk (slicePrimeIdeal S p) x) =
      (simplexMarkRingHom S x : ZMod p) := by rfl

/-- When $p$ is prime, $I_{\bar{\mathcal{S}}, p}$ is a maximal ideal of $B_n(G)$. -/
theorem isMaximal_slicePrimeIdeal_of_prime (S : Slice n G) {p : ℕ} (hp : p.Prime) :
    (slicePrimeIdeal S p).IsMaximal := by
  have : Fact p.Prime := ⟨hp⟩; rw [slicePrimeIdeal_def]
  exact RingHom.ker_isMaximal_of_surjective
    ((Int.castRingHom (ZMod p)).comp (simplexMarkRingHom S)) (ZMod.ringHom_surjective _)

/-- When $p$ is prime, $I_{o, p}$ is a maximal ideal of $B_n(G)$. -/
theorem isMaximal_orbitPrimeIdeal_of_prime (o : SliceOrbit n G) {p : ℕ} (hp : p.Prime) :
    (orbitPrimeIdeal o p).IsMaximal := isMaximal_slicePrimeIdeal_of_prime o.out hp

/-- The characteristic of $B_n(G) / I_{\bar{\mathcal{S}}, p}$ is $p$. -/
theorem ringChar_quotient_slicePrimeIdeal (S : Slice n G) (p : ℕ) :
    ringChar (SimplicialBurnside n G ⧸ slicePrimeIdeal S p) = p := by
  refine ringChar.eq_iff.mpr ⟨fun k ↦ ?_⟩
  have hk := (quotientSlicePrimeIdealEquivZMod S p).map_eq_zero_iff
    (x := (k : SimplicialBurnside n G ⧸ slicePrimeIdeal S p))
  rw [map_natCast, ZMod.natCast_eq_zero_iff] at hk; exact hk.symm

/-- Proposition 5.1: Every prime ideal $I$ of $B_n(G)$ equals $I_{o, p}$ for a unique slice orbit
$o \in [\Pi_n(G)]$ satisfying $\phi_o(\langle o \rangle_G) \not\equiv 0 \pmod{p}$, where
$p = \mathrm{char}(B_n(G) / I)$ is $0$ or prime. -/
theorem exists_unique_orbitPrimeIdeal_eq (I : Ideal (SimplicialBurnside n G)) [I.IsPrime] :
    let p := ringChar (SimplicialBurnside n G ⧸ I)
    (p = 0 ∨ p.Prime) ∧ ∃! oK : SliceOrbit n G, I = orbitPrimeIdeal oK p ∧
      ¬ ((p : ℤ) ∣ simplexMarkOrbitRingHom oK (sliceOrbitGen oK)) := by
  intro p
  refine ⟨(CharP.char_is_prime_or_zero (SimplicialBurnside n G ⧸ I) p).symm, ?_⟩
  obtain ⟨⟨oK, hmin, _⟩, hfac_all⟩ := exists_unique_minimal_ringHom_eq_mark (Ideal.Quotient.mk I)
  have hI : I = orbitPrimeIdeal oK p := by
    ext x
    rw [← Ideal.Quotient.eq_zero_iff_mem, hfac_all oK hmin x, mem_orbitPrimeIdeal_iff_dvd]
    change ((simplexMarkOrbitRingHom oK x : ℤ) : SimplicialBurnside n G ⧸ I) = 0 ↔ _
    exact CharP.intCast_eq_zero_iff (SimplicialBurnside n G ⧸ I) p _
  have hndvd : ¬ ((p : ℤ) ∣ simplexMarkOrbitRingHom oK (sliceOrbitGen oK)) := by
    rw [← mem_orbitPrimeIdeal_iff_dvd, ← hI]
    exact fun hmem ↦ hmin.1 (Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
  have hle_of : ∀ {a b : SliceOrbit n G}, I = orbitPrimeIdeal a p → I = orbitPrimeIdeal b p →
      ¬ ((p : ℤ) ∣ simplexMarkOrbitRingHom b (sliceOrbitGen b)) → a ≤ b := by
    intro a b ha hb hnb; refine le_of_simplexMark_out_ne_zero ?_
    rw [← Int.natCast_ne_zero, ← simplexMarkOrbitRingHom_sliceOrbitGen]; intro h0; apply hnb
    rw [← mem_orbitPrimeIdeal_iff_dvd, ← hb, ha, mem_orbitPrimeIdeal_iff_dvd, h0]
    exact dvd_zero _
  exact ⟨oK, ⟨hI, hndvd⟩, fun o₂ ⟨hI₂, hndvd₂⟩ ↦
    le_antisymm (hle_of hI₂ hI hndvd) (hle_of hI hI₂ hndvd₂)⟩

end PrimeIdeals

/-! ### Notation 5.2 and Proposition 5.3 ($\bar{\mathcal{S}}^{\to}_p =_G \bar{\mathcal{S}}^\infty$)
-/

section SliceArrowAndLimit

variable {n : ℕ} {G : Type u} [Group G] [Finite G]

/-- Predicate expressing that $W_G(\bar{\mathcal{S}}) = N_G(\bar{\mathcal{S}}) / S_0$ is a
$p'$-group, i.e. $\bar{\mathcal{S}} \in (\Pi_n(G))_{(p)}$. -/
def IsPrimeCoprimeSlice (p : ℕ) (S : Slice n G) : Prop :=
  Nat.Coprime p (Nat.card (SliceWeylGroup S))

omit [Finite G] in lemma isPrimeCoprimeSlice_def (p : ℕ) (S : Slice n G) :
    IsPrimeCoprimeSlice p S = Nat.Coprime p (Nat.card (SliceWeylGroup S)) := by rfl

omit [Finite G] in @[simp] theorem isPrimeCoprimeSlice_iff {p : ℕ} {S : Slice n G} :
    IsPrimeCoprimeSlice p S ↔ Nat.Coprime p (Nat.card (SliceWeylGroup S)) := by
  rw [isPrimeCoprimeSlice_def]

omit [Finite G] in theorem isPrimeCoprimeSlice_iff_not_dvd {p : ℕ} (hp : p.Prime) (S : Slice n G) :
    IsPrimeCoprimeSlice p S ↔ ¬ p ∣ Nat.card (SliceWeylGroup S) := by
  rw [isPrimeCoprimeSlice_iff, hp.coprime_iff_not_dvd]

theorem isPrimeCoprimeSlice_iff_not_dvd_mark {p : ℕ} (hp : p.Prime) (o : SliceOrbit n G) :
    IsPrimeCoprimeSlice p o.out ↔ ¬ ((p : ℤ) ∣ simplexMarkOrbitRingHom o (sliceOrbitGen o)) := by
  rw [isPrimeCoprimeSlice_iff_not_dvd hp, simplexMarkOrbitRingHom_sliceOrbitGen,
    simplexMark_self_eq_card_weylGroup, Int.natCast_dvd_natCast]

theorem isPrimeCoprimeSlice_of_isConjSlice {p : ℕ} {S T : Slice n G} (h : IsConjSlice S T) :
    IsPrimeCoprimeSlice p S → IsPrimeCoprimeSlice p T := fun hS ↦ by
  rwa [isPrimeCoprimeSlice_iff, ← card_weylGroup_eq_of_isConjSlice h]

private theorem exists_unique_sliceArrowPrime (p : ℕ) (hp : p.Prime) (S : Slice n G) :
    ∃! oK : SliceOrbit n G,
      slicePrimeIdeal S p = orbitPrimeIdeal oK p ∧ IsPrimeCoprimeSlice p oK.out := by
  have : (slicePrimeIdeal S p).IsPrime := isPrime_slicePrimeIdeal S (.inr hp)
  have hprop := exists_unique_orbitPrimeIdeal_eq (slicePrimeIdeal S p)
  dsimp only at hprop; rw [ringChar_quotient_slicePrimeIdeal S p] at hprop
  obtain ⟨oK, ⟨hI, hndvd⟩, huniq⟩ := hprop.2
  refine ⟨oK, ⟨hI, (isPrimeCoprimeSlice_iff_not_dvd_mark hp oK).mpr hndvd⟩, fun o₂ ⟨hI₂, hcop₂⟩ ↦
    huniq o₂ ⟨hI₂, (isPrimeCoprimeSlice_iff_not_dvd_mark hp o₂).mp hcop₂⟩⟩

/-- The unique slice orbit $\bar{\mathcal{S}}^{\to}_p \in [(\Pi_n(G))_{(p)}]$ satisfying
$I_{\bar{\mathcal{S}}, p} = I_{\bar{\mathcal{S}}^{\to}_p, p}$. -/
noncomputable def sliceArrowPrime (p : ℕ) (hp : p.Prime) (S : Slice n G) : SliceOrbit n G :=
  (exists_unique_sliceArrowPrime p hp S).exists.choose

theorem slicePrimeIdeal_eq_orbitPrimeIdeal_sliceArrowPrime (p : ℕ) (hp : p.Prime) (S : Slice n G) :
    slicePrimeIdeal S p = orbitPrimeIdeal (sliceArrowPrime p hp S) p :=
  (exists_unique_sliceArrowPrime p hp S).exists.choose_spec.1

theorem isPrimeCoprimeSlice_sliceArrowPrime (p : ℕ) (hp : p.Prime) (S : Slice n G) :
    IsPrimeCoprimeSlice p (sliceArrowPrime p hp S).out :=
  (exists_unique_sliceArrowPrime p hp S).exists.choose_spec.2

/-- Characterization of $\bar{\mathcal{S}}^{\to}_p$: an orbit $o \in [\Pi_n(G)]$ equals
$\bar{\mathcal{S}}^{\to}_p$ iff $I_{\bar{\mathcal{S}}, p} = I_{o, p}$ and
$\bar{\mathcal{S}}_o \in (\Pi_n(G))_{(p)}$. -/
theorem sliceArrowPrime_eq_iff (p : ℕ) (hp : p.Prime) (S : Slice n G) (oK : SliceOrbit n G) :
    sliceArrowPrime p hp S = oK ↔
      slicePrimeIdeal S p = orbitPrimeIdeal oK p ∧ IsPrimeCoprimeSlice p oK.out :=
  ⟨fun h ↦ h ▸ ⟨slicePrimeIdeal_eq_orbitPrimeIdeal_sliceArrowPrime p hp S,
      isPrimeCoprimeSlice_sliceArrowPrime p hp S⟩,
   fun h ↦ (exists_unique_sliceArrowPrime p hp S).unique
    ⟨slicePrimeIdeal_eq_orbitPrimeIdeal_sliceArrowPrime p hp S,
      isPrimeCoprimeSlice_sliceArrowPrime p hp S⟩ h⟩

theorem sliceArrowPrime_eq_of_isConjSlice {p : ℕ} (hp : p.Prime) {S T : Slice n G}
    (h : IsConjSlice S T) : sliceArrowPrime p hp S = sliceArrowPrime p hp T := by
  rw [sliceArrowPrime_eq_iff, slicePrimeIdeal_eq_of_isConjSlice h]
  exact ⟨slicePrimeIdeal_eq_orbitPrimeIdeal_sliceArrowPrime p hp T,
    isPrimeCoprimeSlice_sliceArrowPrime p hp T⟩

@[simp] theorem sliceArrowPrime_smul (p : ℕ) (hp : p.Prime) (g : G) (S : Slice n G) :
    sliceArrowPrime p hp (g • S) = sliceArrowPrime p hp S :=
  sliceArrowPrime_eq_of_isConjSlice hp (SliceOrbit.mk_eq_mk_iff.mp (SliceOrbit.mk_smul g S))

theorem sliceArrowPrime_out_eq_of_isPrimeCoprimeSlice {p : ℕ} (hp : p.Prime) {o : SliceOrbit n G}
    (ho : IsPrimeCoprimeSlice p o.out) : sliceArrowPrime p hp o.out = o :=
  (sliceArrowPrime_eq_iff p hp o.out o).mpr ⟨rfl, ho⟩

theorem sliceArrowPrime_eq_mk_of_isPrimeCoprimeSlice {p : ℕ} (hp : p.Prime) {S : Slice n G}
    (hS : IsPrimeCoprimeSlice p S) : sliceArrowPrime p hp S = SliceOrbit.mk S :=
  (sliceArrowPrime_eq_iff p hp S (SliceOrbit.mk S)).mpr ⟨(orbitPrimeIdeal_mk S p).symm,
    isPrimeCoprimeSlice_of_isConjSlice
      (isConjSlice_symm (SliceOrbit.mk_eq_mk_iff.mp (Quotient.out_eq _))) hS⟩

/-- Congruence $\phi_{\bar{\mathcal{S}}}(x) \equiv \phi_{\bar{\mathcal{S}}^{\to}_p}(x)
\pmod{p}$ for every $x \in B_n(G)$. -/
theorem sliceArrowPrime_modEq_sliceMark (p : ℕ) (hp : p.Prime) (S : Slice n G)
    (x : SimplicialBurnside n G) :
    (simplexMarkRingHom S x : ZMod p) =
      (simplexMarkOrbitRingHom (sliceArrowPrime p hp S) x : ZMod p) := by
  have hmem : x - (simplexMarkRingHom S x : SimplicialBurnside n G) ∈ slicePrimeIdeal S p := by
    simp
  rw [slicePrimeIdeal_eq_orbitPrimeIdeal_sliceArrowPrime p hp S, mem_orbitPrimeIdeal_iff] at hmem
  simp only [map_sub, map_intCast, Int.cast_id, Int.cast_sub, sub_eq_zero] at hmem; exact hmem.symm

/-- The equivalence relation $\bar{\mathcal{S}} \overset{p}{\sim} \bar{\mathcal{T}}$ defined by
$\bar{\mathcal{S}}^{\to}_p = \bar{\mathcal{T}}^{\to}_p$. -/
def SliceArrowEquiv (p : ℕ) (hp : p.Prime) (S T : Slice n G) : Prop :=
  sliceArrowPrime p hp S = sliceArrowPrime p hp T

lemma sliceArrowEquiv_def (p : ℕ) (hp : p.Prime) (S T : Slice n G) :
    SliceArrowEquiv p hp S T = (sliceArrowPrime p hp S = sliceArrowPrime p hp T) := by rfl

@[simp] theorem sliceArrowEquiv_iff {p : ℕ} (hp : p.Prime) {S T : Slice n G} :
    SliceArrowEquiv p hp S T ↔ sliceArrowPrime p hp S = sliceArrowPrime p hp T := by
  rw [sliceArrowEquiv_def]

/-- The relation $\overset{p}{\sim}$ (`SliceArrowEquiv p hp`) is an equivalence relation on
$\Pi_n(G)$. -/
theorem equivalence_sliceArrowEquiv (p : ℕ) (hp : p.Prime) :
    Equivalence (SliceArrowEquiv (n := n) (G := G) p hp) :=
  ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

private noncomputable def sylowSliceSubgroup (p : ℕ) (S : Slice n G) : Subgroup G :=
  ((Classical.arbitrary (Sylow p (sliceNormalizer S)) : Subgroup (sliceNormalizer S))).map
    (sliceNormalizer S).subtype

omit [Finite G] in private lemma sylowSliceSubgroup_le_normalizer (p : ℕ) (S : Slice n G) :
    sylowSliceSubgroup p S ≤ sliceNormalizer S := Subgroup.map_subtype_le _

/-- Elementary $p$-extension $\bar{\mathcal{S}}^+_p = P \bar{\mathcal{S}}$, where $P$ is a chosen
Sylow $p$-subgroup of $N_G(\bar{\mathcal{S}})$. -/
noncomputable def sliceStepP (p : ℕ) (S : Slice n G) : Slice n G :=
  mulSubgroupSlice (sylowSliceSubgroup_le_normalizer p S)

omit [Finite G] in private lemma sliceStepP_def (p : ℕ) (S : Slice n G) :
    sliceStepP p S = mulSubgroupSlice (sylowSliceSubgroup_le_normalizer p S) := by rfl

omit [Finite G] in theorem le_sliceStepP (p : ℕ) (S : Slice n G) : S ≤ sliceStepP p S := fun i ↦ by
  rw [sliceStepP_def, mulSubgroupSlice_apply]; exact le_sup_right

omit [Finite G] in theorem slicePStep_sliceStepP {p : ℕ} (hp : p.Prime) (S : Slice n G) :
    SlicePStep S (sliceStepP p S) := by
  let Q := Classical.arbitrary (Sylow p (sliceNormalizer S))
  exact slicePStep_iff.mpr
    ⟨p, sylowSliceSubgroup p S, hp, Q.isPGroup.map _, sylowSliceSubgroup_le_normalizer p S, rfl⟩

/-- When $p$ is prime, $\bar{\mathcal{S}}^+_p = \bar{\mathcal{S}}$ if and only if
$W_G(\bar{\mathcal{S}})$ is a $p'$-group. -/
theorem sliceStepP_eq_self_iff {p : ℕ} (hp : p.Prime) (S : Slice n G) :
    sliceStepP p S = S ↔ IsPrimeCoprimeSlice p S := by
  have : Fact p.Prime := ⟨hp⟩
  let Q := Classical.arbitrary (Sylow p (sliceNormalizer S))
  let K : Subgroup (sliceNormalizer S) := (S 0).subgroupOf (sliceNormalizer S)
  have hstep_iff : sliceStepP p S = S ↔ (Q : Subgroup (sliceNormalizer S)) ≤ K := by
    refine ⟨fun h ↦ Subgroup.map_le_iff_le_comap.mp ?_, fun h ↦ DFunLike.ext _ _ fun i ↦ ?_⟩
    · have h0 : (sliceStepP p S) 0 = S 0 := congrArg (fun T ↦ T 0) h
      rw [sliceStepP_def, mulSubgroupSlice_apply] at h0; exact h0 ▸ le_sup_left
    · have hP : sylowSliceSubgroup p S ≤ S 0 := Subgroup.map_le_iff_le_comap.mpr h
      rw [sliceStepP_def, mulSubgroupSlice_apply]
      exact sup_eq_right.mpr (hP.trans (S.monotone (Fin.zero_le i)))
  rw [hstep_iff, isPrimeCoprimeSlice_iff_not_dvd hp]
  refine ⟨fun hQK hdvd ↦ ?_, fun hndvd ↦ ?_⟩
  · have hind := Subgroup.index_dvd_of_le hQK; rw [Subgroup.index_eq_card] at hind
    exact Q.not_dvd_index (hdvd.trans hind)
  · let H : Subgroup (SliceWeylGroup S) :=
      (Q : Subgroup (sliceNormalizer S)).map (QuotientGroup.mk' K)
    obtain ⟨k, hk⟩ := (IsPGroup.iff_card (G := H)).mp (Q.isPGroup.map (QuotientGroup.mk' K))
    have hH1 : Nat.card H = 1 := Nat.eq_one_of_dvd_coprimes
      ((hp.coprime_iff_not_dvd.mpr hndvd).pow_left k) (hk ▸ dvd_rfl)
      (Subgroup.card_subgroup_dvd_card H)
    obtain ⟨_⟩ := Nat.card_eq_one_iff_unique.mp hH1; intro x hx
    have h1 : QuotientGroup.mk' K x = 1 :=
      congrArg Subtype.val (Subsingleton.elim (⟨QuotientGroup.mk' K x, ⟨x, hx, rfl⟩⟩ : H) 1)
    rw [← QuotientGroup.ker_mk' K, MonoidHom.mem_ker]; exact h1

/-- Inductively defined sequence $\bar{\mathcal{S}}^0 = \bar{\mathcal{S}}$,
$\bar{\mathcal{S}}^{i+1} = (\bar{\mathcal{S}}^i)^+_p$. -/
noncomputable def sliceSeqP (p : ℕ) (S : Slice n G) : ℕ → Slice n G
  | 0 => S
  | k + 1 => sliceStepP p (sliceSeqP p S k)

omit [Finite G] in @[simp] theorem sliceSeqP_zero (p : ℕ) (S : Slice n G) :
    sliceSeqP p S 0 = S := by rfl

omit [Finite G] in @[simp] theorem sliceSeqP_succ (p : ℕ) (S : Slice n G) (k : ℕ) :
    sliceSeqP p S (k + 1) = sliceStepP p (sliceSeqP p S k) := by rfl

omit [Finite G] in theorem sliceSeqP_monotone (p : ℕ) (S : Slice n G) : Monotone (sliceSeqP p S) :=
  monotone_nat_of_le_succ fun k ↦ le_sliceStepP p (sliceSeqP p S k)

omit [Finite G] in
theorem reflTransGen_slicePStep_sliceSeqP {p : ℕ} (hp : p.Prime) (S : Slice n G) (k : ℕ) :
    Relation.ReflTransGen SlicePStep S (sliceSeqP p S k) := by
  induction k with
  | zero => exact Relation.ReflTransGen.refl
  | succ k ih => exact ih.tail (slicePStep_sliceStepP hp (sliceSeqP p S k))

/-- The limiting slice $\bar{\mathcal{S}}^\infty = \bar{\mathcal{S}}^{|\Pi_n(G)|}$ of the
sequence $(\bar{\mathcal{S}}^i)_i$. -/
noncomputable def sliceLimitP (p : ℕ) (S : Slice n G) : Slice n G :=
  sliceSeqP p S (Nat.card (Slice n G))

omit [Finite G] in lemma sliceLimitP_def (p : ℕ) (S : Slice n G) :
    sliceLimitP p S = sliceSeqP p S (Nat.card (Slice n G)) := by rfl

omit [Finite G] in
private lemma sliceSeqP_add_of_succ_eq (p : ℕ) (S : Slice n G) {i : ℕ}
    (hi : sliceSeqP p S (i + 1) = sliceSeqP p S i) (m : ℕ) :
    sliceSeqP p S (i + m) = sliceSeqP p S i := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← Nat.add_assoc, sliceSeqP_succ, ih, ← sliceSeqP_succ, hi]

theorem sliceStepP_sliceLimitP (p : ℕ) (S : Slice n G) :
    sliceStepP p (sliceLimitP p S) = sliceLimitP p S := by
  let N := Nat.card (Slice n G)
  change sliceSeqP p S (N + 1) = sliceSeqP p S N
  by_contra hne
  have hlt : ∀ {i j : ℕ}, i < j → j ≤ N → sliceSeqP p S i < sliceSeqP p S j := by
    intro i j hij hjN
    refine lt_of_le_of_ne (sliceSeqP_monotone p S hij.le) fun heq ↦ hne ?_
    have hisucc : sliceSeqP p S (i + 1) = sliceSeqP p S i := le_antisymm
      ((sliceSeqP_monotone p S hij).trans heq.symm.le) (sliceSeqP_monotone p S (Nat.le_succ i))
    have hiN : i + (N - i) = N := Nat.add_sub_of_le (hij.le.trans hjN)
    have hiN1 : i + (N + 1 - i) = N + 1 :=
      Nat.add_sub_of_le ((hij.le.trans hjN).trans (Nat.le_succ N))
    have hN : sliceSeqP p S N = sliceSeqP p S i := by
      rw [← hiN, sliceSeqP_add_of_succ_eq p S hisucc]
    have hN1 : sliceSeqP p S (N + 1) = sliceSeqP p S i := by
      rw [← hiN1, sliceSeqP_add_of_succ_eq p S hisucc]
    exact hN1.trans hN.symm
  have hinj : Function.Injective (fun k : Fin (N + 1) ↦ sliceSeqP p S k.1) := fun a b hab ↦ by
    rcases lt_trichotomy a.1 b.1 with h1 | h1 | h1
    · exact absurd hab (hlt h1 (Nat.le_of_lt_succ b.isLt)).ne
    · exact Fin.ext h1
    · exact absurd hab.symm (hlt h1 (Nat.le_of_lt_succ a.isLt)).ne
  let _ : Fintype (Slice n G) := Fintype.ofFinite _
  have hle := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card] at hle; omega

theorem sliceSeqP_le_sliceLimitP (p : ℕ) (S : Slice n G) (k : ℕ) :
    sliceSeqP p S k ≤ sliceLimitP p S := by
  let N := Nat.card (Slice n G)
  rcases le_or_gt k N with hk | hk
  · exact sliceSeqP_monotone p S hk
  · have hstep : sliceSeqP p S (N + 1) = sliceSeqP p S N := by
      rw [sliceSeqP_succ, ← sliceLimitP_def, sliceStepP_sliceLimitP]
    rw [← Nat.add_sub_of_le hk.le, sliceSeqP_add_of_succ_eq p S hstep, ← sliceLimitP_def]

theorem le_sliceLimitP (p : ℕ) (S : Slice n G) : S ≤ sliceLimitP p S :=
  sliceSeqP_le_sliceLimitP p S 0

theorem isPrimeCoprimeSlice_sliceLimitP {p : ℕ} (hp : p.Prime) (S : Slice n G) :
    IsPrimeCoprimeSlice p (sliceLimitP p S) :=
  (sliceStepP_eq_self_iff hp (sliceLimitP p S)).mp (sliceStepP_sliceLimitP p S)

omit [Finite G] in
theorem reflTransGen_slicePStep_sliceLimitP {p : ℕ} (hp : p.Prime) (S : Slice n G) :
    Relation.ReflTransGen SlicePStep S (sliceLimitP p S) :=
  reflTransGen_slicePStep_sliceSeqP hp S _

private lemma simplexMarkRingHom_modEq_sliceStepP {p : ℕ} (hp : p.Prime) (S : Slice n G)
    (x : SimplicialBurnside n G) :
    (simplexMarkRingHom S x : ZMod p) = (simplexMarkRingHom (sliceStepP p S) x : ZMod p) := by
  induction x using SimplicialBurnside.induction_on with
  | zero => simp
  | neg _ ih => simp [ih]
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | pi_mem X =>
    simp only [simplexMarkRingHom_pi, Int.cast_natCast]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr <| simplexMark_modEq_mulSubgroupSlice hp
      ((Classical.arbitrary (Sylow p (sliceNormalizer S))).isPGroup.map
        (sliceNormalizer S).subtype) (sylowSliceSubgroup_le_normalizer p S) X

private lemma simplexMarkRingHom_modEq_sliceSeqP {p : ℕ} (hp : p.Prime) (S : Slice n G)
    (k : ℕ) (x : SimplicialBurnside n G) :
    (simplexMarkRingHom S x : ZMod p) = (simplexMarkRingHom (sliceSeqP p S k) x : ZMod p) := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih.trans (simplexMarkRingHom_modEq_sliceStepP hp (sliceSeqP p S k) x)

/-- Proposition 5.3: For any prime $p$ and $n$-slice $\bar{\mathcal{S}}$,
$\bar{\mathcal{S}}^{\to}_p = [\bar{\mathcal{S}}^\infty]_G$. -/
theorem sliceArrowPrime_eq_mk_sliceLimitP {p : ℕ} (hp : p.Prime) (S : Slice n G) :
    sliceArrowPrime p hp S = SliceOrbit.mk (sliceLimitP p S) := by
  refine (sliceArrowPrime_eq_iff p hp S (SliceOrbit.mk (sliceLimitP p S))).mpr ⟨?_, ?_⟩
  · rw [orbitPrimeIdeal_mk]; ext x
    rw [mem_slicePrimeIdeal_iff, mem_slicePrimeIdeal_iff, sliceLimitP_def,
      simplexMarkRingHom_modEq_sliceSeqP hp S _ x]
  · exact isPrimeCoprimeSlice_of_isConjSlice
      (isConjSlice_symm (SliceOrbit.mk_eq_mk_iff.mp (Quotient.out_eq _)))
      (isPrimeCoprimeSlice_sliceLimitP hp S)

end SliceArrowAndLimit

/-! ### Notation $\Theta_n(G)$ and Proposition 5.4 (``) -/

section AdmissiblePrimePairs

variable {n : ℕ} {G : Type u} [Group G] [Finite G]

/-- The set $\Theta_n(G)$ of pairs $(\bar{\mathcal{S}}, p)$ where $p = 0$ or $p$ is prime and
$p \nmid |W_G(\bar{\mathcal{S}})|$. -/
def IsAdmissiblePrimePair (S : Slice n G) (p : ℕ) : Prop :=
  (p = 0 ∨ p.Prime) ∧ ¬ ((p : ℤ) ∣ Nat.card (SliceWeylGroup S))

omit [Finite G] in
lemma isAdmissiblePrimePair_def (S : Slice n G) (p : ℕ) :
    IsAdmissiblePrimePair S p =
      ((p = 0 ∨ p.Prime) ∧ ¬ ((p : ℤ) ∣ Nat.card (SliceWeylGroup S))) := by rfl

omit [Finite G] in
@[simp] theorem isAdmissiblePrimePair_iff {S : Slice n G} {p : ℕ} :
    IsAdmissiblePrimePair S p ↔
      (p = 0 ∨ p.Prime) ∧ ¬ ((p : ℤ) ∣ Nat.card (SliceWeylGroup S)) := by
  rw [isAdmissiblePrimePair_def]

theorem isAdmissiblePrimePair_zero (S : Slice n G) : IsAdmissiblePrimePair S 0 := by
  refine ⟨Or.inl rfl, ?_⟩
  simp only [Nat.cast_zero, zero_dvd_iff, Nat.cast_eq_zero]
  have _ : Nonempty (SliceWeylGroup S) := ⟨1⟩
  have _ : Finite (SliceWeylGroup S) := Quotient.finite _
  exact Nat.card_pos.ne'

omit [Finite G] in
theorem isAdmissiblePrimePair_prime_iff {S : Slice n G} {p : ℕ} (hp : p.Prime) :
    IsAdmissiblePrimePair S p ↔ IsPrimeCoprimeSlice p S := by
  rw [isAdmissiblePrimePair_iff, isPrimeCoprimeSlice_iff_not_dvd hp, Int.natCast_dvd_natCast]
  exact and_iff_right (Or.inr hp)

/-- Proposition 5.4: For $(\bar{\mathcal{S}}', p'), (\bar{\mathcal{S}}, p) \in \Theta_n(G)$,
$I_{\bar{\mathcal{S}}', p'} \subseteq I_{\bar{\mathcal{S}}, p}$ if and only if either $p' = p$
and $\bar{\mathcal{S}}' =_G \bar{\mathcal{S}}$, or $p' = 0$, $p$ is prime, and
$\bar{\mathcal{S}}'^{\to}_p = [\bar{\mathcal{S}}]_G$. -/
theorem slicePrimeIdeal_le_slicePrimeIdeal_iff {S' S : Slice n G} {p' p : ℕ}
    (h' : IsAdmissiblePrimePair S' p') (h : IsAdmissiblePrimePair S p) :
    slicePrimeIdeal S' p' ≤ slicePrimeIdeal S p ↔
      (p' = p ∧ IsConjSlice S' S) ∨
        (∃ hp : p.Prime, p' = 0 ∧ sliceArrowPrime p hp S' = SliceOrbit.mk S) := by
  constructor
  · intro hle
    have hp_nat : p ∣ p' := Int.natCast_dvd_natCast.mp <| by
      have hm := hle (show (p' : SimplicialBurnside n G) ∈ slicePrimeIdeal S' p' by
        simp [mem_slicePrimeIdeal_iff])
      rwa [mem_slicePrimeIdeal_iff_dvd, map_natCast] at hm
    have hcases : p' = p ∨ (p.Prime ∧ p' = 0) := by
      rcases h.1 with rfl | hp
      · exact Or.inl (Nat.eq_zero_of_zero_dvd hp_nat)
      · rcases h'.1 with rfl | hp'
        · exact Or.inr ⟨hp, rfl⟩
        · exact Or.inl ((hp'.eq_one_or_self_of_dvd p hp_nat).resolve_left hp.ne_one).symm
    rcases hcases with rfl | ⟨hp, rfl⟩
    · left; refine ⟨rfl, ?_⟩
      have heq_ideal : slicePrimeIdeal S' p' = slicePrimeIdeal S p' := by
        rcases h.1 with rfl | hp
        · refine le_antisymm hle fun x hx ↦ ?_
          have hsub := hle (show x - (simplexMarkRingHom S' x : SimplicialBurnside n G) ∈
            slicePrimeIdeal S' 0 by simp)
          rw [mem_slicePrimeIdeal_iff_dvd, Nat.cast_zero, zero_dvd_iff, map_sub, map_intCast,
            Int.cast_id, sub_eq_zero] at hsub
          rw [mem_slicePrimeIdeal_iff_dvd, Nat.cast_zero, zero_dvd_iff] at hx ⊢; exact hsub ▸ hx
        · have : (slicePrimeIdeal S' p').IsMaximal := isMaximal_slicePrimeIdeal_of_prime S' hp
          have : (slicePrimeIdeal S p').IsPrime := isPrime_slicePrimeIdeal S (.inr hp)
          exact Ideal.IsMaximal.eq_of_le inferInstance Ideal.IsPrime.ne_top' hle
      have : (slicePrimeIdeal S p').IsPrime := isPrime_slicePrimeIdeal S h.1
      have hprop := exists_unique_orbitPrimeIdeal_eq (slicePrimeIdeal S p')
      dsimp only at hprop; rw [ringChar_quotient_slicePrimeIdeal S p'] at hprop
      have mk_pair : ∀ (T : Slice n G), slicePrimeIdeal S p' = slicePrimeIdeal T p' →
          ¬ ((p' : ℤ) ∣ Nat.card (SliceWeylGroup T)) →
          slicePrimeIdeal S p' = orbitPrimeIdeal (SliceOrbit.mk T) p' ∧
            ¬ ((p' : ℤ) ∣ simplexMarkOrbitRingHom (SliceOrbit.mk T)
              (sliceOrbitGen (SliceOrbit.mk T))) := fun T heq hnd ↦ by
        rw [orbitPrimeIdeal_mk, simplexMarkOrbitRingHom_mk, sliceOrbitGen_mk,
          simplexMarkRingHom_sliceGen, simplexMark_self_eq_card_weylGroup]
        exact ⟨heq, hnd⟩
      exact SliceOrbit.mk_eq_mk_iff.mp
        (hprop.2.unique (mk_pair S' heq_ideal.symm h'.2) (mk_pair S rfl h.2))
    · right; refine ⟨hp, rfl, (sliceArrowPrime_eq_iff p hp S' (SliceOrbit.mk S)).mpr ⟨?_, ?_⟩⟩
      · rw [orbitPrimeIdeal_mk]; ext x
        have hsub := hle (show x - (simplexMarkRingHom S' x : SimplicialBurnside n G) ∈
          slicePrimeIdeal S' 0 by simp)
        simp only [mem_slicePrimeIdeal_iff, map_sub, map_intCast, Int.cast_id, Int.cast_sub,
          sub_eq_zero] at hsub
        rw [mem_slicePrimeIdeal_iff, mem_slicePrimeIdeal_iff, hsub]
      · exact isPrimeCoprimeSlice_of_isConjSlice
          (isConjSlice_symm (SliceOrbit.mk_eq_mk_iff.mp (Quotient.out_eq _)))
          ((isAdmissiblePrimePair_prime_iff hp).mp h)
  · rintro (⟨rfl, hconj⟩ | ⟨hp, rfl, har⟩)
    · exact (slicePrimeIdeal_eq_of_isConjSlice hconj p').le
    · intro x hx; rw [mem_slicePrimeIdeal_iff_dvd, Nat.cast_zero, zero_dvd_iff] at hx
      have hmod := sliceArrowPrime_modEq_sliceMark p hp S' x
      rw [har, simplexMarkOrbitRingHom_mk] at hmod
      rw [mem_slicePrimeIdeal_iff, ← hmod, hx, Int.cast_zero]

end AdmissiblePrimePairs

/-! ### Remark 5.5: Connected components and primitive idempotents of $(B_n(G))_{(p)}$ -/

section LocalizedSpectrumAndIdempotents

/-- The localization $(B_n(G))_{(p)}$ of the simplicial Burnside ring at the multiplicative
submonoid $\mathbb{Z} \setminus p\mathbb{Z} \subset B_n(G)$ for a prime $p$. -/
abbrev SimplicialBurnsideAtPrime (p n : ℕ) (G : Type u) [Group G] [Fact p.Prime] :=
  Localization
    (Algebra.algebraMapSubmonoid (SimplicialBurnside n G) (Ideal.span {(p : ℤ)}).primeCompl)

private abbrev ZLoc (p : ℕ) [Fact p.Prime] := Localization.AtPrime (Ideal.span {(p : ℤ)})

private abbrev BurnsideLoc (p n : ℕ) (G : Type u) [Group G] [Fact p.Prime] :=
  SimplicialBurnsideAtPrime p n G

section LocalizationClassification

variable {n : ℕ} {G : Type u} [Group G] [Finite G]

private lemma disjoint_primeCompl_slicePrimeIdeal_iff (p : ℕ) [hp : Fact p.Prime]
    (S : Slice n G) {q : ℕ} (hq : q = 0 ∨ q.Prime) :
    Disjoint ((Algebra.algebraMapSubmonoid (SimplicialBurnside n G)
        (Ideal.span {(p : ℤ)}).primeCompl : Submonoid _) : Set (SimplicialBurnside n G))
      (slicePrimeIdeal S q : Set (SimplicialBurnside n G)) ↔ q = 0 ∨ q = p := by
  rw [Set.disjoint_left]; constructor
  · intro hdisj
    have hdvd : (p : ℤ) ∣ (q : ℤ) := by
      by_contra hndvd
      have hmem : (q : ℤ) ∈ (Ideal.span {(p : ℤ)}).primeCompl := by
        rwa [Ideal.mem_primeCompl_iff, Ideal.mem_span_singleton]
      exact hdisj ⟨q, hmem, rfl⟩ (show ((q : ℤ) : SimplicialBurnside n G) ∈ slicePrimeIdeal S q by
        simp [mem_slicePrimeIdeal_iff])
    rcases hq with rfl | hq'
    · exact Or.inl rfl
    · exact Or.inr ((hq'.eq_one_or_self_of_dvd p
        (Int.natCast_dvd_natCast.mp hdvd)).resolve_left hp.out.ne_one).symm
  · rintro hqp _ ⟨z, hz, rfl⟩ hzI
    rw [SetLike.mem_coe, mem_slicePrimeIdeal_iff_dvd, eq_intCast, map_intCast, Int.cast_id] at hzI
    rw [SetLike.mem_coe, Ideal.mem_primeCompl_iff, Ideal.mem_span_singleton] at hz
    rcases hqp with rfl | rfl
    · rw [Nat.cast_zero, zero_dvd_iff] at hzI; exact hz (hzI ▸ dvd_zero _)
    · exact hz hzI

/-- The localized prime ideal $\mathbb{Z}_{(p)} I_{\bar{\mathcal{S}}, q}$ of $(B_n(G))_{(p)}$. -/
noncomputable def locSlicePrimeIdeal (p : ℕ) [Fact p.Prime] (S : Slice n G) (q : ℕ) :
    Ideal (SimplicialBurnsideAtPrime p n G) :=
  Ideal.map (algebraMap (SimplicialBurnside n G) (SimplicialBurnsideAtPrime p n G))
    (slicePrimeIdeal S q)

lemma locSlicePrimeIdeal_def (p : ℕ) [Fact p.Prime] (S : Slice n G) (q : ℕ) :
    locSlicePrimeIdeal p S q = Ideal.map
      (algebraMap (SimplicialBurnside n G) (SimplicialBurnsideAtPrime p n G))
      (slicePrimeIdeal S q) := by rfl

theorem locSlicePrimeIdeal_eq_of_isConjSlice (p : ℕ) [Fact p.Prime] {S T : Slice n G}
    (h : IsConjSlice S T) (q : ℕ) : locSlicePrimeIdeal p S q = locSlicePrimeIdeal p T q := by
  rw [locSlicePrimeIdeal_def, locSlicePrimeIdeal_def, slicePrimeIdeal_eq_of_isConjSlice h]

@[simp] theorem locSlicePrimeIdeal_smul (p : ℕ) [Fact p.Prime] (g : G) (S : Slice n G) (q : ℕ) :
    locSlicePrimeIdeal p (g • S) q = locSlicePrimeIdeal p S q := by
  rw [locSlicePrimeIdeal_def, locSlicePrimeIdeal_def, slicePrimeIdeal_smul]

/-- For $q = 0$ or $q = p$, $\mathbb{Z}_{(p)} I_{\bar{\mathcal{S}}, q}$ is a prime ideal of
$(B_n(G))_{(p)}$. -/
theorem isPrime_locSlicePrimeIdeal (p : ℕ) [hp : Fact p.Prime] (S : Slice n G) {q : ℕ}
    (hq : q = 0 ∨ q = p) : (locSlicePrimeIdeal p S q).IsPrime := by
  have hq' : q = 0 ∨ q.Prime := hq.elim Or.inl (fun h ↦ Or.inr (h ▸ hp.out))
  exact IsLocalization.isPrime_of_isPrime_disjoint (Algebra.algebraMapSubmonoid
      (SimplicialBurnside n G) (Ideal.span {(p : ℤ)}).primeCompl) (BurnsideLoc p n G)
    (slicePrimeIdeal S q) (isPrime_slicePrimeIdeal S hq')
    ((disjoint_primeCompl_slicePrimeIdeal_iff p S hq').mpr hq)

/-- For every $n$-slice $\bar{\mathcal{S}}$, $\mathbb{Z}_{(p)} I_{\bar{\mathcal{S}}, p}$ is a
maximal ideal of $(B_n(G))_{(p)}$. -/
theorem isMaximal_locSlicePrimeIdeal (p : ℕ) [hp : Fact p.Prime] (S : Slice n G) :
    (locSlicePrimeIdeal p S p).IsMaximal := by
  have : (slicePrimeIdeal S p).IsMaximal := isMaximal_slicePrimeIdeal_of_prime S hp.out
  exact IsLocalization.isMaximal_of_isMaximal_disjoint (Algebra.algebraMapSubmonoid
      (SimplicialBurnside n G) (Ideal.span {(p : ℤ)}).primeCompl) (BurnsideLoc p n G)
    (slicePrimeIdeal S p)
    ((disjoint_primeCompl_slicePrimeIdeal_iff p S (.inr hp.out)).mpr (.inr rfl))

theorem comap_locSlicePrimeIdeal (p : ℕ) [hp : Fact p.Prime] (S : Slice n G) {q : ℕ}
    (hq : q = 0 ∨ q = p) :
    (locSlicePrimeIdeal p S q).comap
        (algebraMap (SimplicialBurnside n G) (SimplicialBurnsideAtPrime p n G)) =
      slicePrimeIdeal S q := by
  have hq' : q = 0 ∨ q.Prime := hq.elim Or.inl (fun h ↦ Or.inr (h ▸ hp.out))
  exact IsLocalization.under_map_of_isPrime_disjoint (Algebra.algebraMapSubmonoid
      (SimplicialBurnside n G) (Ideal.span {(p : ℤ)}).primeCompl) (BurnsideLoc p n G)
    (isPrime_slicePrimeIdeal S hq') ((disjoint_primeCompl_slicePrimeIdeal_iff p S hq').mpr hq)

theorem locSlicePrimeIdeal_eq_sliceArrowPrime (p : ℕ) [hp : Fact p.Prime] (S : Slice n G) :
    locSlicePrimeIdeal p S p = locSlicePrimeIdeal p (sliceArrowPrime p hp.out S).out p := by
  rw [locSlicePrimeIdeal_def, locSlicePrimeIdeal_def,
    slicePrimeIdeal_eq_orbitPrimeIdeal_sliceArrowPrime p hp.out S, orbitPrimeIdeal_def]

/-- Classification of $\mathrm{Spec}((B_n(G))_{(p)})$: every prime ideal $Q$ of $(B_n(G))_{(p)}$
equals $\mathbb{Z}_{(p)} I_{\bar{\mathcal{S}}, q}$ for some $(\bar{\mathcal{S}}, q) \in
\Theta_n(G)$ with $q \in \{0, p\}$. -/
theorem primeSpectrum_loc_eq_slicePrimeIdeal (p : ℕ) [hp : Fact p.Prime]
    (Q : PrimeSpectrum (SimplicialBurnsideAtPrime p n G)) :
    ∃ (S : Slice n G) (q : ℕ), (q = 0 ∨ q = p) ∧ IsAdmissiblePrimePair S q ∧
      Q.asIdeal = locSlicePrimeIdeal p S q ∧
      (PrimeSpectrum.comap
        (algebraMap (SimplicialBurnside n G) (SimplicialBurnsideAtPrime p n G)) Q).asIdeal =
        slicePrimeIdeal S q := by
  let M := Algebra.algebraMapSubmonoid (SimplicialBurnside n G) (Ideal.span {(p : ℤ)}).primeCompl
  let Q₀ := PrimeSpectrum.comap
    (algebraMap (SimplicialBurnside n G) (SimplicialBurnsideAtPrime p n G)) Q
  have hprop := exists_unique_orbitPrimeIdeal_eq Q₀.asIdeal
  dsimp only at hprop; obtain ⟨hq', oK, ⟨hQ₀, hndvd⟩, _⟩ := hprop
  let q := ringChar (SimplicialBurnside n G ⧸ Q₀.asIdeal)
  have hdisj : Disjoint (M : Set (SimplicialBurnside n G))
      (Q₀.asIdeal : Set (SimplicialBurnside n G)) := by
    have hmem : Q₀ ∈ Set.range (PrimeSpectrum.comap
        (algebraMap (SimplicialBurnside n G) (BurnsideLoc p n G))) := ⟨Q, rfl⟩
    rwa [PrimeSpectrum.localization_comap_range (BurnsideLoc p n G) M, Set.mem_ofPred_eq] at hmem
  rw [hQ₀, orbitPrimeIdeal_def] at hdisj
  have hqp : q = 0 ∨ q = p := (disjoint_primeCompl_slicePrimeIdeal_iff p oK.out hq').mp hdisj
  have hadm : IsAdmissiblePrimePair oK.out q := ⟨hq', by
    rwa [simplexMarkOrbitRingHom_sliceOrbitGen, simplexMark_self_eq_card_weylGroup] at hndvd⟩
  have hmap : Q.asIdeal = locSlicePrimeIdeal p oK.out q := by
    rw [locSlicePrimeIdeal_def, ← orbitPrimeIdeal_def]; dsimp only [q]; rw [← hQ₀]
    exact (IsLocalization.map_under M (BurnsideLoc p n G) Q.asIdeal).symm
  exact ⟨oK.out, q, hqp, hadm, hmap, hQ₀⟩

/-- A prime ideal $Q$ of $(B_n(G))_{(p)}$ is maximal if and only if its contraction to $B_n(G)$
is maximal (equivalently $Q = \mathbb{Z}_{(p)} I_{\bar{\mathcal{S}}, p}$ for some
$\bar{\mathcal{S}}$). -/
theorem isMaximal_comap_slicePrimeIdeal_loc (p : ℕ) [hp : Fact p.Prime]
    (Q : PrimeSpectrum (SimplicialBurnsideAtPrime p n G)) :
    Q.asIdeal.IsMaximal ↔
      (PrimeSpectrum.comap
        (algebraMap (SimplicialBurnside n G) (SimplicialBurnsideAtPrime p n G))
        Q).asIdeal.IsMaximal := by
  obtain ⟨S, q, hqp, _, hQ, hQ₀⟩ := primeSpectrum_loc_eq_slicePrimeIdeal p Q
  rw [hQ, hQ₀]
  have hsub : slicePrimeIdeal S 0 ≤ slicePrimeIdeal S p := fun x hx ↦ by
    rw [mem_slicePrimeIdeal_iff_dvd, Nat.cast_zero, zero_dvd_iff] at hx
    rw [mem_slicePrimeIdeal_iff, hx, Int.cast_zero]
  have hp_not0 : (p : SimplicialBurnside n G) ∉ slicePrimeIdeal S 0 := by
    rw [mem_slicePrimeIdeal_iff_dvd, Nat.cast_zero, zero_dvd_iff, map_natCast,
      Int.natCast_eq_zero]
    exact hp.out.ne_zero
  rcases hqp with rfl | hqp
  · refine ⟨fun hmax ↦ False.elim ?_, fun hmax ↦ False.elim ?_⟩
    · have hlt : slicePrimeIdeal S 0 < slicePrimeIdeal S p :=
        lt_of_le_of_ne hsub fun heq ↦ hp_not0 (heq ▸ by simp)
      have hltQ : locSlicePrimeIdeal p S 0 < locSlicePrimeIdeal p S p :=
        lt_of_le_of_ne (Ideal.map_mono hlt.le) fun heq ↦ hlt.ne <| by
          rw [← comap_locSlicePrimeIdeal p S (.inl rfl), heq,
            comap_locSlicePrimeIdeal p S (.inr rfl)]
      exact hltQ.ne (hmax.eq_of_le (isPrime_locSlicePrimeIdeal p S (.inr rfl)).ne_top hltQ.le)
    · exact hp_not0
        ((hmax.eq_of_le (isPrime_slicePrimeIdeal S (.inr hp.out)).ne_top hsub) ▸ by simp)
  · rw [hqp]
    exact ⟨fun _ ↦ isMaximal_slicePrimeIdeal_of_prime S hp.out,
      fun _ ↦ isMaximal_locSlicePrimeIdeal p S⟩

theorem locSlicePrimeIdeal_le_iff (p : ℕ) [hp : Fact p.Prime] {S' S : Slice n G} {q' q : ℕ}
    (hq' : q' = 0 ∨ q' = p) (hq : q = 0 ∨ q = p)
    (h' : IsAdmissiblePrimePair S' q') (h : IsAdmissiblePrimePair S q) :
    locSlicePrimeIdeal p S' q' ≤ locSlicePrimeIdeal p S q ↔
      (q' = q ∧ IsConjSlice S' S) ∨
        (q' = 0 ∧ q = p ∧ sliceArrowPrime p hp.out S' = SliceOrbit.mk S) := by
  have h1 : locSlicePrimeIdeal p S' q' ≤ locSlicePrimeIdeal p S q ↔
      slicePrimeIdeal S' q' ≤ slicePrimeIdeal S q :=
    ⟨fun hle ↦ by
      rw [← comap_locSlicePrimeIdeal p S' hq', ← comap_locSlicePrimeIdeal p S hq]
      exact Ideal.comap_mono hle, fun hle ↦ Ideal.map_mono hle⟩
  rw [h1, slicePrimeIdeal_le_slicePrimeIdeal_iff h' h]
  constructor
  · rintro (hEq | ⟨hp_q, rfl, har⟩)
    · exact Or.inl hEq
    · rcases hq with rfl | hq
      · exact absurd hp_q Nat.not_prime_zero
      · exact Or.inr ⟨rfl, hq, by revert hp_q har; rw [hq]; exact fun _ h ↦ h⟩
  · rintro (hEq | ⟨rfl, rfl, har⟩)
    · exact Or.inl hEq
    · exact Or.inr ⟨hp.out, rfl, har⟩

end LocalizationClassification

private lemma unit_includeRight_of_mem_primeCompl {n : ℕ} {G : Type u} [Group G]
    (p : ℕ) [Fact p.Prime]
    (m : Algebra.algebraMapSubmonoid (SimplicialBurnside n G) (Ideal.span {(p : ℤ)}).primeCompl) :
    IsUnit ((Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ)
      (B := SimplicialBurnside n G)).toRingHom m.1) := by
  rcases m.2 with ⟨z, hz, hzx⟩
  have hz0 : (z : ℚ) ≠ 0 := Int.cast_ne_zero.mpr fun h0 ↦ by
    rw [h0] at hz; exact hz (Ideal.zero_mem _)
  rw [← hzx, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Algebra.TensorProduct.includeRight_apply, eq_intCast, ← Algebra.TensorProduct.intCast_def']
  have hunit : IsUnit ((z : ℚ) ⊗ₜ[ℤ] (1 : SimplicialBurnside n G)) :=
    (isUnit_iff_ne_zero.mpr hz0).map Algebra.TensorProduct.includeLeftRingHom
  rwa [← Algebra.TensorProduct.intCast_def] at hunit

/-- The canonical injective $\mathbb{Z}$-algebra embedding $(B_n(G))_{(p)} \to_a
\mathbb{Q} \otimes_{\mathbb{Z}} B_n(G)$. -/
noncomputable def locEmbeddingRat (p n : ℕ) (G : Type u) [Group G] [Fact p.Prime] :
    SimplicialBurnsideAtPrime p n G →ₐ[ℤ] (ℚ ⊗[ℤ] SimplicialBurnside n G) where
  toRingHom := IsLocalization.lift (M := Algebra.algebraMapSubmonoid
      (SimplicialBurnside n G) (Ideal.span {(p : ℤ)}).primeCompl)
    (g := (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ)
      (B := SimplicialBurnside n G)).toRingHom)
    (unit_includeRight_of_mem_primeCompl p)
  commutes' z := by
    change IsLocalization.lift _ (algebraMap ℤ (BurnsideLoc p n G) z) = _
    have hmap : algebraMap ℤ (BurnsideLoc p n G) z =
        algebraMap (SimplicialBurnside n G) (BurnsideLoc p n G) (z : SimplicialBurnside n G) := by
      rw [eq_intCast, map_intCast]
    rw [hmap, IsLocalization.lift_eq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.includeRight_apply, ← Algebra.TensorProduct.intCast_def', eq_intCast]

@[simp]
theorem locEmbeddingRat_algebraMap {n : ℕ} {G : Type u} [Group G] (p : ℕ) [Fact p.Prime]
    (x : SimplicialBurnside n G) :
    locEmbeddingRat p n G
        (algebraMap (SimplicialBurnside n G) (SimplicialBurnsideAtPrime p n G) x) =
      (1 : ℚ) ⊗ₜ[ℤ] x := by
  change IsLocalization.lift _ (algebraMap _ _ x) = _
  rw [IsLocalization.lift_eq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Algebra.TensorProduct.includeRight_apply]

theorem locEmbeddingRat_injective (p n : ℕ) (G : Type u) [Group G] [Finite G] [Fact p.Prime] :
    Function.Injective (locEmbeddingRat p n G) := by
  classical
  let M := Algebra.algebraMapSubmonoid (SimplicialBurnside n G) (Ideal.span {(p : ℤ)}).primeCompl
  refine (injective_iff_map_eq_zero' (locEmbeddingRat p n G)).mpr fun y ↦
    ⟨fun hy ↦ ?_, fun h ↦ by simp [h]⟩
  obtain ⟨x, m, hy_eq⟩ := IsLocalization.exists_mk'_eq M y
  have hmul : algebraMap (SimplicialBurnside n G) (BurnsideLoc p n G) m.1 * y =
      algebraMap (SimplicialBurnside n G) (BurnsideLoc p n G) x := by
    rw [← hy_eq, mul_comm]; exact IsLocalization.mk'_spec (BurnsideLoc p n G) x m
  have hxQ : (1 : ℚ) ⊗ₜ[ℤ] x = 0 := by
    rw [← locEmbeddingRat_algebraMap p x, ← hmul, map_mul, hy, mul_zero]
  let b := sliceOrbitBasis n G
  let bQ := b.baseChange ℚ
  have hrepr : ∑ o, b.repr x o • sliceOrbitGen o = x := by
    simpa [b, sliceOrbitBasis_apply] using b.sum_repr x
  have hsumQ : ∑ o, (b.repr x o : ℚ) • bQ o = 0 := by
    have hxQ' := hxQ; rw [← hrepr, TensorProduct.tmul_sum] at hxQ'
    convert hxQ' using 2 with o _
    rw [Module.Basis.baseChange_apply, sliceOrbitBasis_apply, TensorProduct.smul_tmul',
      Int.cast_smul_eq_zsmul ℚ, TensorProduct.smul_tmul]
  have hx0 : x = 0 := by
    rw [← hrepr]; refine Finset.sum_eq_zero fun o _ ↦ ?_
    rw [Int.cast_eq_zero.mp (Fintype.linearIndependent_iff.mp bQ.linearIndependent _ hsumQ o),
      zero_smul]
  rw [← hy_eq, hx0, IsLocalization.mk'_zero]

end LocalizedSpectrumAndIdempotents

end Papers.arxiv_2109_12620
