module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sara Checcoli, Arno Fehm, "Constructing
   totally $p$-adic numbers of small height", arXiv:2101.08631,
   https://arxiv.org/abs/2101.08631. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

import Mathlib.FieldTheory.Extension
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import TauCeti.NumberTheory.LocalField.NatCastValuation
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.LocalGlobal.Completion
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeExtension

/-!
# Maximal Galois Subextensions and Completion Invariants

Let `K` be a field of characteristic zero and let `φ_i : K →+* E_i` (`0 ≤ i < n`) be a finite
family of field embeddings into extensions `E_i`. This module constructs the maximal Galois
extension `L` of `K` (inside `AlgebraicClosure K`) that embeds over `K` into every `E_i`,
characterizes it both lattice-theoretically and via `K`-automorphisms of `AlgebraicClosure K`, and
relates the `p`-adic completion invariants of a number field at a finite place to the underlying
rational prime.

## Main definitions

* `Papers.«arxiv-2101.08631».maxGaloisContainedHom`: the intermediate field of
  `AlgebraicClosure K / K` consisting of elements whose minimal polynomial over `K` splits over
  `E_i` via `φ_i` for every `i`.
* `Papers.«arxiv-2101.08631».maxGaloisContained`: specialization of `maxGaloisContainedHom` to a
  family of `K`-algebras `E_i`.
* `Papers.«arxiv-2101.08631».ratPlaceUnder`: the height-one prime `v ∩ 𝓞 ℚ` of `𝓞 ℚ` below a
  height-one prime `v` of `𝓞 K`.
* `Papers.«arxiv-2101.08631».primeUnder`: the rational prime `p` below `v`.
* `Papers.«arxiv-2101.08631».adicCompletionPadicAlgebra` and
  `Papers.«arxiv-2101.08631».adicCompletionFinitePadicExtension`: the canonical `ℚ_[p]`-algebra and
  `TauCeti.FinitePadicExtension` structures on the completion `v.adicCompletion K`.

## Main results

* `Papers.«arxiv-2101.08631».isGalois_maxGaloisContainedHom`: `maxGaloisContainedHom K φ` is Galois
  over `K`.
* `Papers.«arxiv-2101.08631».infinite_maxGaloisContainedHom`: `maxGaloisContainedHom K φ` is
  infinite.
* `Papers.«arxiv-2101.08631».maxGaloisContainedHom_eq_iSup`: `maxGaloisContainedHom K φ` is the
  supremum of all Galois intermediate fields `M` admitting `K`-embeddings into every `E_i`.
* `Papers.«arxiv-2101.08631».maxGaloisContainedHom_eq_setOf_embeddings`: characterization of
  membership in `maxGaloisContainedHom K φ` in terms of `Gal(AlgebraicClosure K / K)`-orbits.
* `Papers.«arxiv-2101.08631».root_mem_ringOfIntegers_maxGaloisContainedHom`: roots in
  `AlgebraicClosure K` of monic polynomials in `(𝓞 K)[X]` that split over every `E_i` lie in
  `maxGaloisContainedHom K φ` and are integral over `ℤ`.
* `Papers.«arxiv-2101.08631».absNorm_eq_primeUnder_pow_inertiaDeg`: `N(v) = p ^ f(v | p)`.
* `Papers.«arxiv-2101.08631».absoluteRamificationIndex_adicCompletion`: the absolute ramification
  index of `v.adicCompletion K` over `ℚ_[p]` equals `e(v | p)`.
-/

public section

open scoped NumberField

namespace Papers.arxiv_2101_08631

/-! ### Maximal Galois Extension Contained in Finitely Many Extensions -/

section MaxGalois

open Polynomial

/-- The maximal Galois extension of `K` contained in all `E_i` (with respect to `φ_i : K →+* E_i`),
realized as the intermediate field of `AlgebraicClosure K / K` consisting of elements whose minimal
polynomial over `K` splits over `E_i` via `φ_i` for every `i`. -/
@[expose]
noncomputable def maxGaloisContainedHom (K : Type*) [Field K] {n : ℕ}
    {E : Fin n → Type*} [∀ i, Field (E i)] (φ : ∀ i, K →+* E i) :
    IntermediateField K (AlgebraicClosure K) where
  carrier := {x : AlgebraicClosure K | ∀ i, ((minpoly K x).map (φ i)).Splits}
  zero_mem' i := by
    let _ : Algebra K (E i) := (φ i).toAlgebra
    exact IntermediateField.splits_of_mem_adjoin K (AlgebraicClosure K)
      (S := {y : AlgebraicClosure K | ∀ i, ((minpoly K y).map (φ i)).Splits})
      (fun y hy ↦ ⟨Algebra.IsIntegral.isIntegral y, hy i⟩) (zero_mem _)
  one_mem' i := by
    let _ : Algebra K (E i) := (φ i).toAlgebra
    exact IntermediateField.splits_of_mem_adjoin K (AlgebraicClosure K)
      (S := {y : AlgebraicClosure K | ∀ i, ((minpoly K y).map (φ i)).Splits})
      (fun y hy ↦ ⟨Algebra.IsIntegral.isIntegral y, hy i⟩) (one_mem _)
  add_mem' ha hb i := by
    let _ : Algebra K (E i) := (φ i).toAlgebra
    exact IntermediateField.splits_of_mem_adjoin K (AlgebraicClosure K)
      (S := {y : AlgebraicClosure K | ∀ i, ((minpoly K y).map (φ i)).Splits})
      (fun y hy ↦ ⟨Algebra.IsIntegral.isIntegral y, hy i⟩)
      (add_mem (IntermediateField.subset_adjoin _ _ ha) (IntermediateField.subset_adjoin _ _ hb))
  mul_mem' ha hb i := by
    let _ : Algebra K (E i) := (φ i).toAlgebra
    exact IntermediateField.splits_of_mem_adjoin K (AlgebraicClosure K)
      (S := {y : AlgebraicClosure K | ∀ i, ((minpoly K y).map (φ i)).Splits})
      (fun y hy ↦ ⟨Algebra.IsIntegral.isIntegral y, hy i⟩)
      (mul_mem (IntermediateField.subset_adjoin _ _ ha) (IntermediateField.subset_adjoin _ _ hb))
  inv_mem' _ ha i := by
    let _ : Algebra K (E i) := (φ i).toAlgebra
    exact IntermediateField.splits_of_mem_adjoin K (AlgebraicClosure K)
      (S := {y : AlgebraicClosure K | ∀ i, ((minpoly K y).map (φ i)).Splits})
      (fun y hy ↦ ⟨Algebra.IsIntegral.isIntegral y, hy i⟩)
      (inv_mem (IntermediateField.subset_adjoin _ _ ha))
  algebraMap_mem' r i := by
    let _ : Algebra K (E i) := (φ i).toAlgebra
    exact IntermediateField.splits_of_mem_adjoin K (AlgebraicClosure K)
      (S := {y : AlgebraicClosure K | ∀ i, ((minpoly K y).map (φ i)).Splits})
      (fun y hy ↦ ⟨Algebra.IsIntegral.isIntegral y, hy i⟩)
      (IntermediateField.algebraMap_mem _ r)

/-- The maximal Galois extension of `K` contained in a family of `K`-algebra extensions `E_i`. -/
noncomputable abbrev maxGaloisContained (K : Type*) [Field K] {n : ℕ}
    (E : Fin n → Type*) [∀ i, Field (E i)] [∀ i, Algebra K (E i)] :
    IntermediateField K (AlgebraicClosure K) :=
  maxGaloisContainedHom K (fun i ↦ algebraMap K (E i))

/-- An element of `AlgebraicClosure K` belongs to `maxGaloisContainedHom K φ` if and only if its
minimal polynomial over `K` splits over every `E_i` via `φ_i`. -/
@[simp]
theorem mem_maxGaloisContainedHom_iff {K : Type*} [Field K] {n : ℕ}
    {E : Fin n → Type*} [∀ i, Field (E i)] (φ : ∀ i, K →+* E i)
    (x : AlgebraicClosure K) :
    x ∈ maxGaloisContainedHom K φ ↔ ∀ i, ((minpoly K x).map (φ i)).Splits :=
  Iff.rfl

/-- An element of `AlgebraicClosure K` belongs to `maxGaloisContained K E` if and only if its
minimal polynomial over `K` splits in every `E_i`. -/
theorem mem_maxGaloisContained_iff {K : Type*} [Field K] {n : ℕ}
    (E : Fin n → Type*) [∀ i, Field (E i)] [∀ i, Algebra K (E i)]
    (x : AlgebraicClosure K) :
    x ∈ maxGaloisContained K E ↔ ∀ i, ((minpoly K x).map (algebraMap K (E i))).Splits :=
  Iff.rfl

/-- The intermediate field `maxGaloisContainedHom K φ` is Galois over `K`. -/
theorem isGalois_maxGaloisContainedHom {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {E : Fin n → Type*} [∀ i, Field (E i)] (φ : ∀ i, K →+* E i) :
    IsGalois K (maxGaloisContainedHom K φ) := by
  rw [isGalois_iff]
  refine ⟨inferInstance, normal_iff.mpr fun x ↦ ⟨Algebra.IsIntegral.isIntegral x, ?_⟩⟩
  rw [IntermediateField.minpoly_eq, IntermediateField.splits_iff_mem
    (IsAlgClosed.splits ((minpoly K (x : AlgebraicClosure K)).map
      (algebraMap K (AlgebraicClosure K))))]
  intro y hy
  rw [mem_rootSet_of_ne
    (minpoly.ne_zero (Algebra.IsIntegral.isIntegral (x : AlgebraicClosure K)))] at hy
  have hmp : minpoly K y = minpoly K (x : AlgebraicClosure K) :=
    minpoly.eq_of_root (Algebra.IsAlgebraic.isAlgebraic (x : AlgebraicClosure K)) hy
  intro i
  rw [hmp]
  exact x.2 i

/-- The intermediate field `maxGaloisContainedHom K φ` is infinite. -/
theorem infinite_maxGaloisContainedHom {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {E : Fin n → Type*} [∀ i, Field (E i)] (φ : ∀ i, K →+* E i) :
    Infinite (maxGaloisContainedHom K φ) := by
  have : CharZero (maxGaloisContainedHom K φ) :=
    charZero_of_injective_algebraMap (algebraMap K (maxGaloisContainedHom K φ)).injective
  exact CharZero.infinite _

/-- `maxGaloisContainedHom K φ` is the supremum in `IntermediateField K (AlgebraicClosure K)` of
all Galois intermediate fields `M` admitting a `K`-algebra homomorphism into `E_i` for every
`i`. -/
theorem maxGaloisContainedHom_eq_iSup {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {E : Fin n → Type*} [∀ i, Field (E i)] (φ : ∀ i, K →+* E i) :
    maxGaloisContainedHom K φ =
      ⨆ (M : IntermediateField K (AlgebraicClosure K)) (_ : IsGalois K M)
        (_ : ∀ i, Nonempty (@AlgHom K M (E i) _ _ _ _ (RingHom.toAlgebra (φ i)))), M := by
  refine le_antisymm ?_ ?_
  · have hGal : IsGalois K (maxGaloisContainedHom K φ) := isGalois_maxGaloisContainedHom φ
    have hHom : ∀ i, Nonempty
        (@AlgHom K (maxGaloisContainedHom K φ) (E i) _ _ _ _ (RingHom.toAlgebra (φ i))) := by
      intro i
      let _ : Algebra K (E i) := RingHom.toAlgebra (φ i)
      refine IntermediateField.nonempty_algHom_of_splits fun s ↦
        ⟨Algebra.IsIntegral.isIntegral s, ?_⟩
      rw [IntermediateField.minpoly_eq]
      exact s.2 i
    exact le_iSup_of_le (maxGaloisContainedHom K φ)
      (le_iSup_of_le hGal (le_iSup_of_le hHom le_rfl))
  · refine iSup_le fun M ↦ iSup_le fun hGal ↦ iSup_le fun hM x hx i ↦ ?_
    obtain ⟨ψ⟩ := hM i
    let _ : Algebra K (E i) := RingHom.toAlgebra (φ i)
    have hspl : ((minpoly K (⟨x, hx⟩ : M)).map (algebraMap K M)).Splits :=
      IsGalois.splits K (⟨x, hx⟩ : M)
    rw [IntermediateField.minpoly_eq] at hspl
    have hmap := hspl.map ψ.toRingHom
    have hcomp : ψ.toRingHom.comp (algebraMap K M) = φ i := RingHom.ext ψ.commutes
    rwa [map_map, hcomp] at hmap

/-- For any family of extensions `Ω_i / E_i` and compatible ring homomorphisms
`τ_i : AlgebraicClosure K →+* Ω_i`, an element `x : AlgebraicClosure K` lies in
`maxGaloisContainedHom K φ` if and only if every `K`-conjugate `σ x` maps under `τ_i` into the
image of `E_i` in `Ω_i`. -/
theorem maxGaloisContainedHom_eq_setOf_embeddings {K : Type*} [Field K] {n : ℕ}
    {E : Fin n → Type*} [∀ i, Field (E i)] (φ : ∀ i, K →+* E i)
    {Ω : Fin n → Type*} [∀ i, Field (Ω i)] [∀ i, Algebra (E i) (Ω i)]
    (τ : ∀ i, AlgebraicClosure K →+* Ω i)
    (hτ : ∀ i, (τ i).comp (algebraMap K (AlgebraicClosure K)) =
      (algebraMap (E i) (Ω i)).comp (φ i))
    (x : AlgebraicClosure K) :
    x ∈ maxGaloisContainedHom K φ ↔
      ∀ i, ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
        τ i (σ x) ∈ Set.range (algebraMap (E i) (Ω i)) := by
  have hx_int : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hf_monic : (minpoly K x).Monic := minpoly.monic hx_int
  have hnorm : Normal K (AlgebraicClosure K) :=
    normal_iff.mpr fun y ↦ ⟨Algebra.IsIntegral.isIntegral y, IsAlgClosed.splits _⟩
  rw [mem_maxGaloisContainedHom_iff]
  refine forall_congr' fun i ↦ ?_
  let j : E i →+* Ω i := algebraMap (E i) (Ω i)
  have hmap_eq : ((minpoly K x).map (φ i)).map j =
      ((minpoly K x).map (algebraMap K (AlgebraicClosure K))).map (τ i) := by
    rw [map_map, map_map, ← hτ i]
  constructor
  · intro hspl σ
    have hroot_alg : aeval (σ x) (minpoly K x) = 0 := by
      rw [aeval_algEquiv]
      simp [minpoly.aeval]
    have hroot : (((minpoly K x).map (φ i)).map j).IsRoot (τ i (σ x)) := by
      rw [hmap_eq, IsRoot.def, eval_map, eval₂_map, ← hom_eval₂]
      change τ i (aeval (σ x) (minpoly K x)) = 0
      rw [hroot_alg, map_zero]
    exact Splits.mem_range_of_isRoot hspl (hf_monic.map (φ i)).ne_zero hroot
  · intro hconj
    refine Splits.of_splits_map j ?_ ?_
    · rw [hmap_eq]
      exact (IsAlgClosed.splits _).map (τ i)
    · intro a ha
      rw [hmap_eq, (IsAlgClosed.splits _).roots_map (τ i), Multiset.mem_map] at ha
      obtain ⟨y, hy, rfl⟩ := ha
      rw [mem_roots (map_ne_zero hf_monic.ne_zero), IsRoot.def, eval_map_algebraMap] at hy
      have hmp : minpoly K y = minpoly K x :=
        minpoly.eq_of_root (Algebra.IsAlgebraic.isAlgebraic x) hy
      obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (h := hnorm)).mp hmp
      rw [← hσ]
      exact hconj σ

/-- If `g ∈ (𝓞 K)[X]` is monic and splits over `E_i` via `φ_i` for every `i`, then every root
`α : AlgebraicClosure K` of `g` belongs to `maxGaloisContainedHom K φ` and is integral over `ℤ`. -/
theorem root_mem_ringOfIntegers_maxGaloisContainedHom {K : Type*} [Field K]
    {n : ℕ} {E : Fin n → Type*} [∀ i, Field (E i)] (φ : ∀ i, K →+* E i)
    (g : (𝓞 K)[X]) (hg : g.Monic)
    (hsplit : ∀ i, (g.map ((φ i).comp (algebraMap (𝓞 K) K))).Splits)
    (α : AlgebraicClosure K)
    (hroot : (g.map (algebraMap (𝓞 K) (AlgebraicClosure K))).IsRoot α) :
    ∃ hα : α ∈ maxGaloisContainedHom K φ,
      IsIntegral ℤ (⟨α, hα⟩ : maxGaloisContainedHom K φ) := by
  let gK : K[X] := g.map (algebraMap (𝓞 K) K)
  have hgK : gK.Monic := hg.map _
  have haeval : aeval α gK = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, map_map, ← IsScalarTower.algebraMap_eq]
    exact hroot
  have hdvd : minpoly K α ∣ gK := minpoly.dvd K α haeval
  have hα : α ∈ maxGaloisContainedHom K φ := by
    intro i
    have hdvd_i : (minpoly K α).map (φ i) ∣ gK.map (φ i) := map_dvd (φ i) hdvd
    have hgKi : gK.map (φ i) = g.map ((φ i).comp (algebraMap (𝓞 K) K)) := by rw [map_map]
    exact Splits.of_dvd (hgKi ▸ hsplit i) (hgK.map (φ i)).ne_zero hdvd_i
  refine ⟨hα, ?_⟩
  have hint_OK : IsIntegral (𝓞 K) α :=
    ⟨g, hg, by simpa [eval₂_eq_eval_map] using hroot⟩
  have hint_Z : IsIntegral ℤ α :=
    isIntegral_trans (R := ℤ) (A := 𝓞 K) (B := AlgebraicClosure K) α hint_OK
  have hst : IsScalarTower ℤ (maxGaloisContainedHom K φ) (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq fun m ↦ by simp
  exact (isIntegral_algebraMap_iff (R := ℤ)
    (A := maxGaloisContainedHom K φ) (B := AlgebraicClosure K) (x := ⟨α, hα⟩)).mp hint_Z

end MaxGalois

/-! ### Number Field Finite Place Completion Invariants -/

section CompletionInvariants

open IsDedekindDomain HeightOneSpectrum ValuativeRel

/-- The height-one prime ideal `v ∩ 𝓞 ℚ` of `𝓞 ℚ` lying below a height-one prime `v` of `𝓞 K`. -/
@[expose]
def ratPlaceUnder {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : HeightOneSpectrum (𝓞 ℚ) where
  asIdeal := v.asIdeal.under (𝓞 ℚ)
  isPrime := Ideal.IsPrime.under (𝓞 ℚ) v.asIdeal
  ne_bot := Ideal.under_ne_bot (𝓞 ℚ) v.ne_bot

@[simp]
theorem ratPlaceUnder_asIdeal {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    (ratPlaceUnder v).asIdeal = v.asIdeal.under (𝓞 ℚ) :=
  rfl

instance liesOver_ratPlaceUnder {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    v.asIdeal.LiesOver (ratPlaceUnder v).asIdeal :=
  ⟨rfl⟩

/-- The rational prime `p` lying below a height-one prime `v` of `𝓞 K`. -/
noncomputable def primeUnder {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : ℕ :=
  Rat.HeightOneSpectrum.natGenerator (ratPlaceUnder v)

/-- The rational prime `primeUnder v` below a height-one prime `v` of `𝓞 K` is prime. -/
theorem primeUnder_prime {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : (primeUnder v).Prime :=
  Rat.HeightOneSpectrum.prime_natGenerator (ratPlaceUnder v)

instance fact_primeUnder {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) : Fact (primeUnder v).Prime :=
  ⟨primeUnder_prime v⟩

/-- The height-one prime `v` lies over the ideal `(primeUnder v)` of `ℤ`. -/
theorem liesOver_span_primeUnder {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    v.asIdeal.LiesOver (Ideal.span {((primeUnder v : ℕ) : ℤ)}) := by
  have h := Rat.HeightOneSpectrum.liesOver_span_absNorm (ratPlaceUnder v) v.asIdeal
  rwa [Rat.HeightOneSpectrum.absNorm_asIdeal] at h

/-- The absolute norm of a height-one prime `v` of `𝓞 K` equals `p ^ f(v | p)`, where `p` is the
rational prime below `v`. -/
theorem absNorm_eq_primeUnder_pow_inertiaDeg {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    Ideal.absNorm v.asIdeal = primeUnder v ^ v.asIdeal.inertiaDeg ℤ := by
  have hover : v.asIdeal.LiesOver (Ideal.span {((primeUnder v : ℕ) : ℤ)}) :=
    liesOver_span_primeUnder v
  rw [← Ideal.absNorm_pow_inertiaDeg (Ideal.span {((primeUnder v : ℕ) : ℤ)}) v.asIdeal,
    Ideal.absNorm_span_singleton, Algebra.norm_self, MonoidHom.id_apply, Int.natAbs_natCast]

private noncomputable def adicCompletionRingEquiv {R : Type*} [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    {u w : HeightOneSpectrum R} (h : u = w) :
    u.adicCompletion K ≃+* w.adicCompletion K := by
  subst h
  exact RingEquiv.refl _

private noncomputable def padicEquivSymmRatPlace {p : ℕ} [hp : Fact p.Prime] :
    ℚ_[p] ≃+*
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp.out⟩).adicCompletion ℚ :=
  let q : Nat.Primes := ⟨p, hp.out⟩
  let _ := HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ (S := ℚ)
    ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm q)
  (Padic.adicCompletionEquiv (𝓞 ℚ) q).toAlgEquiv.toRingEquiv

private theorem primesEquiv_symm_primeUnder {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨primeUnder v, primeUnder_prime v⟩ =
      ratPlaceUnder v :=
  Rat.HeightOneSpectrum.primesEquiv.symm_apply_apply (ratPlaceUnder v)

private noncomputable def padicRingEquivRatPlaceUnder {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    ℚ_[primeUnder v] ≃+* (ratPlaceUnder v).adicCompletion ℚ :=
  (padicEquivSymmRatPlace (p := primeUnder v)).trans
    (adicCompletionRingEquiv ℚ (primesEquiv_symm_primeUnder v))

/-- The canonical `ℚ_[primeUnder v]`-algebra structure on the `v`-adic completion
`v.adicCompletion K`. -/
@[instance_reducible]
noncomputable def adicCompletionPadicAlgebra {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    Algebra ℚ_[primeUnder v] (v.adicCompletion K) :=
  (((ratPlaceUnder v).adicCompletionExtension ℚ K v).comp
    (padicRingEquivRatPlaceUnder v).toRingHom).toAlgebra

private theorem mem_integer_padicEquivSymmRatPlace_iff {p : ℕ} [hp : Fact p.Prime] (x : ℚ_[p]) :
    padicEquivSymmRatPlace (p := p) x ∈
      𝒪[((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp.out⟩).adicCompletion ℚ] ↔
    x ∈ 𝒪[ℚ_[p]] := by
  let q : Nat.Primes := ⟨p, hp.out⟩
  let _ := HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ (S := ℚ)
    ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm q)
  rw [integer_eq_adicCompletionIntegers, Padic.integerRing_eq_subring,
    ValuationSubring.mem_toSubring, PadicInt.mem_subring_iff]
  constructor
  · intro hx
    have hcoe := PadicInt.coe_adicCompletionIntegersEquiv_symm_apply (𝓞 ℚ) q ⟨_, hx⟩
    have hsymm : (Padic.adicCompletionEquiv (𝓞 ℚ) q).symm (padicEquivSymmRatPlace (p := p) x) =
        x := (Padic.adicCompletionEquiv (𝓞 ℚ) q).symm_apply_apply x
    have hmem := ((PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) q).symm ⟨_, hx⟩).2
    rwa [hcoe, hsymm] at hmem
  · intro hx
    have hcoe := PadicInt.coe_adicCompletionIntegersEquiv_apply (𝓞 ℚ) q ⟨x, hx⟩
    have hmem := (PadicInt.adicCompletionIntegersEquiv (𝓞 ℚ) q ⟨x, hx⟩).2
    rwa [hcoe] at hmem

private theorem mem_integer_adicCompletionRingEquiv_iff
    {u w : HeightOneSpectrum (𝓞 ℚ)} (h : u = w) (x : u.adicCompletion ℚ) :
    adicCompletionRingEquiv ℚ h x ∈ 𝒪[w.adicCompletion ℚ] ↔ x ∈ 𝒪[u.adicCompletion ℚ] := by
  subst h
  rfl

private theorem vle_iff_vle_of_ringEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    [ValuativeRel F₁] [ValuativeRel F₂] (e : F₁ ≃+* F₂)
    (he : ∀ x : F₁, e x ∈ 𝒪[F₂] ↔ x ∈ 𝒪[F₁]) (a b : F₁) :
    e a ≤ᵥ e b ↔ a ≤ᵥ b := by
  rw [Valuation.vle_iff_le (ValuativeRel.valuation F₂),
    Valuation.vle_iff_le (ValuativeRel.valuation F₁)]
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · have heb : e b ≠ 0 := mt e.map_eq_zero_iff.mp hb
    have hvb : 0 < ValuativeRel.valuation F₁ b :=
      zero_lt_iff.mpr ((ValuativeRel.valuation F₁).ne_zero_iff.mpr hb)
    have hveb : 0 < ValuativeRel.valuation F₂ (e b) :=
      zero_lt_iff.mpr ((ValuativeRel.valuation F₂).ne_zero_iff.mpr heb)
    have h1 : ValuativeRel.valuation F₁ a ≤ ValuativeRel.valuation F₁ b ↔
        a / b ∈ 𝒪[F₁] := by
      rw [Valuation.mem_integer_iff, map_div₀, div_le_one₀ hvb]
    have h2 : ValuativeRel.valuation F₂ (e a) ≤ ValuativeRel.valuation F₂ (e b) ↔
        e (a / b) ∈ 𝒪[F₂] := by
      rw [map_div₀, Valuation.mem_integer_iff, map_div₀, div_le_one₀ hveb]
    rw [h1, h2]
    exact he (a / b)

private theorem padicRingEquivRatPlaceUnder_vle_iff {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (a b : ℚ_[primeUnder v]) :
    padicRingEquivRatPlaceUnder v a ≤ᵥ padicRingEquivRatPlaceUnder v b ↔ a ≤ᵥ b := by
  refine vle_iff_vle_of_ringEquiv (padicRingEquivRatPlaceUnder v) (fun x ↦ ?_) a b
  rw [padicRingEquivRatPlaceUnder, RingEquiv.trans_apply,
    mem_integer_adicCompletionRingEquiv_iff (primesEquiv_symm_primeUnder v)]
  exact mem_integer_padicEquivSymmRatPlace_iff x

/-- The `v`-adic completion `v.adicCompletion K` as a finite compatible extension of `ℚ_[p]`,
where `p = primeUnder v`. -/
noncomputable instance adicCompletionFinitePadicExtension {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    TauCeti.FinitePadicExtension (v.adicCompletion K) (primeUnder v) where
  algebra := adicCompletionPadicAlgebra v
  toModuleFinite := by
    open scoped AdicCompletionExtension in
    let Kv := (ratPlaceUnder v).adicCompletion ℚ
    let Lw := v.adicCompletion K
    let _ : Algebra ℚ_[primeUnder v] Lw := adicCompletionPadicAlgebra v
    let _ : Algebra ℚ_[primeUnder v] Kv := (padicRingEquivRatPlaceUnder v).toRingHom.toAlgebra
    have hst : IsScalarTower ℚ_[primeUnder v] Kv Lw :=
      IsScalarTower.of_algebraMap_eq fun x ↦ by
        rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra,
          RingHom.comp_apply, algebraMap_adicCompletionExtensionAlgebra]
    have hfin1 : Module.Finite ℚ_[primeUnder v] Kv :=
      Module.Finite.of_surjective (Algebra.linearMap ℚ_[primeUnder v] Kv)
        (padicRingEquivRatPlaceUnder v).surjective
    exact Module.Finite.trans (R := ℚ_[primeUnder v]) Kv Lw
  toValuativeExtension := by
    let _ : Algebra ℚ_[primeUnder v] (v.adicCompletion K) := adicCompletionPadicAlgebra v
    refine ⟨fun {a b} ↦ ?_⟩
    change (ratPlaceUnder v).adicCompletionExtension ℚ K v (padicRingEquivRatPlaceUnder v a) ≤ᵥ
      (ratPlaceUnder v).adicCompletionExtension ℚ K v (padicRingEquivRatPlaceUnder v b) ↔
      a ≤ᵥ b
    rw [adicCompletionExtension_vle_iff_vle, padicRingEquivRatPlaceUnder_vle_iff]

/-- The absolute ramification index of `v.adicCompletion K` over `ℚ_[primeUnder v]` equals the
ramification index `e(v | p)` of `v` over `ℤ`. -/
theorem absoluteRamificationIndex_adicCompletion {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    TauCeti.absoluteRamificationIndex (v.adicCompletion K) (primeUnder v) =
      v.asIdeal.ramificationIdx ℤ := by
  have hp_ne : ((primeUnder v : ℕ) : v.adicCompletion K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (primeUnder_prime v).ne_zero
  rw [TauCeti.absoluteRamificationIndex_eq_natCastValuation]
  have h1 : TauCeti.normalizedValuationWithZero (v.adicCompletion K)
      ((primeUnder v : ℕ) : v.adicCompletion K) =
      WithZero.exp (TauCeti.natCastValuation (v.adicCompletion K) (primeUnder v) hp_ne : ℤ) :=
    TauCeti.normalizedValuationWithZero_natCast (v.adicCompletion K) (primeUnder v) hp_ne
  have h2 : TauCeti.normalizedValuationWithZero (v.adicCompletion K)
      ((primeUnder v : ℕ) : v.adicCompletion K) =
      (Valued.v ((primeUnder v : ℕ) : v.adicCompletion K))⁻¹ :=
    normalizedValuationWithZero_adicCompletion v _
  have hcoe : ((primeUnder v : ℕ) : v.adicCompletion K) =
      algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K (primeUnder v : 𝓞 K)) := by
    simp
  have hover : v.asIdeal.LiesOver (Ideal.span {((primeUnder v : ℕ) : ℤ)}) :=
    liesOver_span_primeUnder v
  have hval : Valued.v ((primeUnder v : ℕ) : v.adicCompletion K) =
      WithZero.exp (-(v.asIdeal.ramificationIdx ℤ : ℤ)) := by
    rw [hcoe, algebraMap_adicCompletion, Function.comp_apply,
      valuedAdicCompletion_eq_valuation', Algebra.algebraMap_self_apply,
      valuation_of_algebraMap, intValuation_natCast_eq_exp_neg_ramificationIdx v]
  rw [h2, hval, ← WithZero.exp_neg, neg_neg] at h1
  exact Int.ofNat.inj (WithZero.exp_injective h1).symm

end CompletionInvariants

end Papers.arxiv_2101_08631
