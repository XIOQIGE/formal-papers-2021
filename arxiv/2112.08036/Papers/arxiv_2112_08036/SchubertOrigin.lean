module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarjick Bakshi, "Smooth torus quotients of
   Richardson varieties in the Grassmannian", arXiv:2112.08036,
   https://arxiv.org/abs/2112.08036, DOI: https://doi.org/10.1142/s0219498825501245. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_08036.Combinatorics
public import Papers.arxiv_2112_08036.ChartMatrices
public import Papers.arxiv_2112_08036.RowEchelon
public import Papers.arxiv_2112_08036.ChartIdeals
public import Papers.arxiv_2112_08036.SchubertCotangent
public import TauCeti.RingTheory.KrullDimension.FiniteType
public import TauCeti.RingTheory.Ideal.Cotangent.Localization
public import Mathlib.RingTheory.RegularLocalRing.Defs

import Papers.arxiv_2112_08036.RichardsonIdeals
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.Height

/-!
# Regularity of Grassmannian Schubert Varieties at `T`-Fixed Chart Origins

Exact local Krull dimension and regularity criterion at the origin `e_σ` of the affine Schubert
chart `Spec(ChartQuot (schubertChartIdeal κ σ w))` over an arbitrary field `κ`, proving the
Lakshmibai--Weyman criterion at `T`-fixed points.

## Main declarations

- `ringKrullDim_localization_chartOriginIdeal`: exact local Krull dimension `schubertDim w` at the
  chart origin `e_σ`.
- `chartOriginPrime_mem_regularLocus_iff`: the origin `e_σ ∈ X(w)` lies in the regular locus if
  and only if `∀ w' ∈ schubertSingSet w, ¬ bruhatLE σ w'`.

## Source correspondence

- Sarjick Bakshi, *Smooth torus quotients of Richardson varieties in the Grassmannian*
  (`arXiv:2112.08036`), Section 3: local dimension and Lakshmibai--Weyman
  regularity criterion for Grassmannian Schubert varieties `X(w)` at `T`-fixed points `e_σ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_08036

open MvPolynomial Module.Grassmannian
open scoped BigOperators Matrix

universe u

/-! ### 1. Local Krull Dimension at the Chart Origin -/

section LocalKrullDimension

/-- Strictly-left non-pivot entries of the reversed RREF matrix for `τ`:
pairs `(s, q)` with `q < idxFin τ s` and `q ∉ τ`. -/
private abbrev freeEntries {k n : ℕ} (τ : Set.powersetCard (Fin n) k) : Type :=
  { p : Fin k × Fin n // p.2 < idxFin τ p.1 ∧ p.2 ∉ (τ : Finset (Fin n)) }

private theorem card_freeEntries {k n : ℕ} (τ : Set.powersetCard (Fin n) k) :
    Fintype.card (freeEntries τ) = schubertDim τ := by
  classical
  rw [Fintype.card_subtype, schubertDim_def, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hrow : (∑ q : Fin n, if q < idxFin τ s ∧ q ∉ (τ : Finset (Fin n)) then 1 else 0) =
      ((Finset.Iio (idxFin τ s)).filter (· ∉ (τ : Finset (Fin n)))).card := by
    rw [Finset.card_filter, ← Finset.sum_filter]
    symm
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext q
    simp [Finset.mem_Iio]
  rw [hrow]
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.Iio (idxFin τ s))
    (p := fun q : Fin n ↦ q ∈ (τ : Finset (Fin n)))
  have hmem : ((Finset.Iio (idxFin τ s)).filter (· ∈ (τ : Finset (Fin n)))).card = s.val := by
    have hset : (Finset.Iio (idxFin τ s)).filter (· ∈ (τ : Finset (Fin n))) =
        (Finset.Iio s).image (idxFin τ) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_Iio, Finset.mem_image, mem_iff_exists_idxFin]
      constructor
      · rintro ⟨hlt, t, rfl⟩
        exact ⟨t, (idxFin_lt_idxFin_iff τ t s).mp hlt, rfl⟩
      · rintro ⟨t, hts, rfl⟩
        exact ⟨(idxFin_lt_idxFin_iff τ t s).mpr hts, t, rfl⟩
    rw [hset, Finset.card_image_of_injective _ (idxFin_strictMono τ).injective, Fin.card_Iio]
  rw [Fin.card_Iio, hmem] at hsplit
  rw [boldSeq_def]
  omega

private theorem isAlgebraic_of_adjoin_eq_top {κ : Type u} [Field κ] {L : Type u} [Field L]
    [Algebra κ L] {S : Set L} (hS : IntermediateField.adjoin κ S = ⊤) :
    Algebra.IsAlgebraic (Algebra.adjoin κ S) L := by
  let R₀ : Subalgebra κ L := Algebra.adjoin κ S
  let F : IntermediateField κ L :=
    { carrier := {x : L | ∃ a b : R₀, b ≠ 0 ∧ x = (a : L) * (b : L)⁻¹}
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
        refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        simp only [Subalgebra.coe_mul, mul_inv_rev]
        ring
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
        have hb₁' : (b₁ : L) ≠ 0 := fun h ↦ hb₁ (Subtype.ext h)
        have hb₂' : (b₂ : L) ≠ 0 := fun h ↦ hb₂ (Subtype.ext h)
        refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        simp only [Subalgebra.coe_add, Subalgebra.coe_mul]
        field_simp [hb₁', hb₂']
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      algebraMap_mem' := fun c ↦ ⟨algebraMap κ R₀ c, 1, one_ne_zero, by simp⟩
      inv_mem' := by
        rintro _ ⟨a, b, hb, rfl⟩
        by_cases ha : a = 0
        · subst ha
          exact ⟨0, 1, one_ne_zero, by simp⟩
        · exact ⟨b, a, ha, by simp⟩ }
  have hSF : S ⊆ (F : Set L) := fun s hs ↦
    ⟨⟨s, Algebra.subset_adjoin hs⟩, 1, one_ne_zero, by simp⟩
  have hFtop : F = ⊤ := top_unique (hS ▸ IntermediateField.adjoin_le_iff.mpr hSF)
  refine ⟨fun x ↦ ?_⟩
  have hxF : x ∈ F := hFtop ▸ trivial
  obtain ⟨a, b, hb, rfl⟩ := hxF
  refine ⟨Polynomial.C b * Polynomial.X - Polynomial.C a, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (fun p : Polynomial R₀ ↦ p.coeff 1) h0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, one_ne_zero,
      ↓reduceIte, sub_zero, Polynomial.coeff_zero] at h1
    exact hb h1
  · have hb' : (b : L) ≠ 0 := fun h ↦ hb (Subtype.ext h)
    simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Subalgebra.algebraMap_eq, RingHom.coe_comp, Function.comp_apply]
    change (b : L) * ((a : L) * (b : L)⁻¹) - (a : L) = 0
    rw [mul_left_comm, mul_inv_cancel₀ hb', mul_one, sub_self]

private theorem ringKrullDim_quotient_le_schubertDim {κ : Type u} [Field κ] {k n : ℕ}
    {σ w : Set.powersetCard (Fin n) k}
    (q : Ideal (ChartQuot (schubertChartIdeal κ σ w))) [q.IsPrime] :
    ringKrullDim (ChartQuot (schubertChartIdeal κ σ w) ⧸ q) ≤ schubertDim w := by
  classical
  let I := schubertChartIdeal κ σ w
  let A := ChartQuot I
  let B := A ⧸ q
  let L := FractionRing B
  have hftB : Algebra.FiniteType κ B :=
    Algebra.FiniteType.of_surjective
      ((Ideal.Quotient.mkₐ κ q).comp (Ideal.Quotient.mkₐ κ I))
      (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective)
  let ψ : MvPolynomial (Module.Grassmannian.PluckerChartIdx σ) κ →ₐ[κ] L :=
    (IsScalarTower.toAlgHom κ B L).comp
      ((Ideal.Quotient.mkₐ κ q).comp (Ideal.Quotient.mkₐ κ I))
  let φ : Module.Grassmannian.PluckerChartIdx σ → L := fun p ↦ ψ (MvPolynomial.X p)
  have hψ_eq : ψ = MvPolynomial.aeval φ := by
    apply MvPolynomial.algHom_ext
    intro p
    simp [φ]
  let M : Matrix (Fin k) (Fin n) L := chartMat σ φ
  have hcolM : IsUnit (colBlock σ M).det := by
    rw [colBlock_chartMat, Matrix.det_one]
    exact isUnit_one
  obtain ⟨τ, g, _, hg, _, _, _, hcolN, hzeroN⟩ := exists_reversed_rref hcolM
  let N : Matrix (Fin k) (Fin n) L := g * M
  have hτw : bruhatLE τ w := by
    by_contra hnot
    have hmem : TauCeti.plucker (pluckerChartMatrix κ σ) τ ∈ I := by
      dsimp only [I]
      rw [schubertChartIdeal_def]
      exact plucker_mem_chartIdealOfSet κ σ hnot
    have hψ0 : ψ (TauCeti.plucker (pluckerChartMatrix κ σ) τ) = 0 := by
      dsimp only [ψ]
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
    rw [hψ_eq, aeval_plucker_pluckerChartMatrix] at hψ0
    have hdet1 : TauCeti.plucker N.row τ = 1 := by
      rw [TauCeti.plucker_apply]
      have hmat : (Matrix.of fun i j : Fin k ↦
          N.row i (Set.powersetCard.ofFinEmbEquiv.symm τ j)) = colBlock τ N := by
        ext i j; simp [colBlock_apply]
      rw [hmat, hcolN, Matrix.det_one]
    rw [show N = g * M from rfl, plucker_mul_left_eq_det_mul, hψ0, mul_zero] at hdet1
    exact zero_ne_one hdet1
  let S : Set L := Set.range fun p : freeEntries τ ↦ N p.1.1 p.1.2
  let E : IntermediateField κ L := IntermediateField.adjoin κ S
  have hN_mem : ∀ (s : Fin k) (q' : Fin n), N s q' ∈ E := by
    intro s q'
    by_cases hq' : q' ∈ (τ : Finset (Fin n))
    · obtain ⟨t, rfl⟩ := (mem_iff_exists_idxFin τ q').mp hq'
      have hst := congrFun (congrFun hcolN s) t
      rw [colBlock_apply, Matrix.one_apply, ← idxFin_def] at hst
      change N s (idxFin τ t) = if s = t then 1 else 0 at hst
      rw [hst]
      split_ifs
      · exact E.one_mem
      · exact E.zero_mem
    · by_cases hlt : q' < idxFin τ s
      · exact IntermediateField.subset_adjoin κ S ⟨⟨(s, q'), hlt, hq'⟩, rfl⟩
      · have hgt : idxFin τ s < q' := by
          rcases lt_trichotomy q' (idxFin τ s) with h | h | h
          · exact absurd h hlt
          · exact absurd (h ▸ idxFin_mem τ s) hq'
          · exact h
        change (g * M) s q' ∈ E
        rw [hzeroN s q' hgt]
        exact E.zero_mem
  have hg_eq : colBlock σ N = g := by
    rw [show N = g * M from rfl, colBlock_mul, colBlock_chartMat, Matrix.mul_one]
  let gE : Matrix (Fin k) (Fin k) E :=
    Matrix.of fun s t ↦ ⟨g s t, by
      rw [← hg_eq, colBlock_apply]
      exact hN_mem s _⟩
  have hgE_map : gE.map E.val = g := by
    ext s t; rfl
  have hgE_det : IsUnit gE.det := by
    apply isUnit_iff_ne_zero.mpr
    intro h0
    have hdet0 : g.det = 0 := by
      rw [← hgE_map, ← map_det_of_algHom E.val, h0, map_zero]
    exact hg.ne_zero hdet0
  have hginv_mem : ∀ s t : Fin k, g⁻¹ s t ∈ E := by
    intro s t
    have hinv : g⁻¹ = gE⁻¹.map E.val := by
      rw [← hgE_map, map_inv_of_algHom E.val hgE_det]
    rw [hinv, Matrix.map_apply]
    exact (gE⁻¹ s t).2
  have hM_mem : ∀ (s : Fin k) (q' : Fin n), M s q' ∈ E := by
    intro s q'
    have hMN : M = g⁻¹ * N := by
      rw [show N = g * M from rfl, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul g hg, Matrix.one_mul]
    rw [hMN, Matrix.mul_apply]
    exact E.sum_mem fun t _ ↦ E.mul_mem (hginv_mem s t) (hN_mem t q')
  have hφ_mem : ∀ p : Module.Grassmannian.PluckerChartIdx σ, φ p ∈ E := fun p ↦ by
    have hp : φ p = M p.1 p.2.1 := (chartMat_apply_notMem σ φ p.1 p.2).symm
    rw [hp]
    exact hM_mem p.1 p.2.1
  have hB_mem : ∀ b : B, IsScalarTower.toAlgHom κ B L b ∈ E := by
    intro b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    change ψ f ∈ E
    rw [hψ_eq]
    have hsub : Algebra.adjoin κ (Set.range φ) ≤ E.toSubalgebra :=
      Algebra.adjoin_le (by rintro _ ⟨p, rfl⟩; exact hφ_mem p)
    exact hsub (by rw [← MvPolynomial.aeval_range]; exact ⟨f, rfl⟩)
  have hEtop : E = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective B x
    exact E.div_mem (hB_mem a) (hB_mem b)
  have halg : Algebra.IsAlgebraic (Algebra.adjoin κ S) L := isAlgebraic_of_adjoin_eq_top hEtop
  have htr : Algebra.trdeg κ L ≤ Cardinal.mk S :=
    Algebra.IsAlgebraic.trdeg_le_cardinalMk κ S
  have hcardS : Cardinal.mk S ≤ (schubertDim τ : Cardinal.{u}) := by
    have hsurj : Function.Surjective (fun p : ULift.{u} (freeEntries τ) ↦
        (⟨N p.down.1.1 p.down.1.2, ⟨p.down, rfl⟩⟩ : S)) := by
      rintro ⟨_, p, rfl⟩
      exact ⟨ULift.up p, rfl⟩
    calc Cardinal.mk S
        ≤ Cardinal.mk (ULift.{u} (freeEntries τ)) := Cardinal.mk_le_of_surjective hsurj
      _ = (Fintype.card (freeEntries τ) : Cardinal.{u}) := by
            rw [Cardinal.mk_uLift, Cardinal.mk_fintype, Cardinal.lift_natCast]
      _ = (schubertDim τ : Cardinal.{u}) := by rw [card_freeEntries]
  have htr_le : Algebra.trdeg κ L ≤ (schubertDim w : Cardinal.{u}) :=
    htr.trans (hcardS.trans (Nat.cast_le.mpr (schubertDim_mono hτw)))
  have htoNat : (Algebra.trdeg κ L).toNat ≤ schubertDim w := by
    have h1 := Cardinal.toNat_le_toNat htr_le Cardinal.natCast_lt_aleph0
    rwa [Cardinal.toNat_natCast] at h1
  rw [TauCeti.ringKrullDim_eq_toNat_trdeg_of_isFractionRing (k := κ) B L]
  exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr htoNat)

private theorem ringKrullDim_localization_chartOriginIdeal_le {κ : Type u} [Field κ] {k n : ℕ}
    {σ w : Set.powersetCard (Fin n) k} (hσw : bruhatLE σ w) :
    ringKrullDim (Localization.AtPrime (chartOriginIdeal κ hσw)) ≤ schubertDim w := by
  let A := ChartQuot (schubertChartIdeal κ σ w)
  let m := chartOriginIdeal κ hσw
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height m (Localization.AtPrime m)]
  refine WithBot.coe_le_coe.mpr ?_
  dsimp only [m]
  rw [← chartOriginPrime_asIdeal κ hσw, PrimeSpectrum.height_eq_orderHeight]
  refine Order.height_le fun l hl ↦ ?_
  let q : Ideal A := l.head.asIdeal
  have hq : q.IsPrime := l.head.isPrime
  have hle_q : ∀ i : Fin (l.length + 1), q ≤ (l i).asIdeal := fun i ↦
    l.monotone (Fin.zero_le i)
  let l' : LTSeries (PrimeSpectrum (A ⧸ q)) :=
    { length := l.length
      toFun := fun i ↦
        ⟨Ideal.map (Ideal.Quotient.mk q) (l i).asIdeal,
          Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
            rw [Ideal.mk_ker]; exact hle_q i)⟩
      step := fun i ↦ by
        have hlt : (l i.castSucc).asIdeal < (l i.succ).asIdeal := l.step i
        refine lt_of_le_of_ne (Ideal.map_mono hlt.le) fun heq ↦ hlt.ne ?_
        have hcomap := congrArg (Ideal.comap (Ideal.Quotient.mk q)) heq
        rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
          Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective] at hcomap
        have hker : Ideal.comap (Ideal.Quotient.mk q) ⊥ = q := Ideal.mk_ker
        rw [hker, sup_eq_left.mpr (hle_q i.castSucc), sup_eq_left.mpr (hle_q i.succ)] at hcomap
        exact hcomap }
  have hlen_le : (l.length : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ q) := by
    exact le_iSup (fun s : LTSeries (PrimeSpectrum (A ⧸ q)) ↦ (s.length : WithBot ℕ∞)) l'
  have hbound : (l.length : WithBot ℕ∞) ≤ schubertDim w :=
    hlen_le.trans (ringKrullDim_quotient_le_schubertDim q)
  exact WithBot.coe_le_coe.mp hbound

/-- Upper-banded entries for `w`: pairs `(s, q)` with `q ≤ idxFin w s`. -/
private abbrev bandEntries {k n : ℕ} (w : Set.powersetCard (Fin n) k) : Type :=
  { p : Fin k × Fin n // p.2 ≤ idxFin w p.1 }

private noncomputable def bandMat (κ : Type u) [CommRing κ] {k n : ℕ}
    (w : Set.powersetCard (Fin n) k) :
    Matrix (Fin k) (Fin n) (MvPolynomial (bandEntries w) κ) :=
  Matrix.of fun s q ↦
    if h : q ≤ idxFin w s then MvPolynomial.X ⟨(s, q), h⟩ else 0

private theorem bandMat_eq_zero_of_gt (κ : Type u) [CommRing κ] {k n : ℕ}
    (w : Set.powersetCard (Fin n) k) (s : Fin k) (q : Fin n) (hq : idxFin w s < q) :
    bandMat κ w s q = 0 := by
  rw [bandMat, Matrix.of_apply, dite_eq_right_iff]
  intro h
  exact absurd h (not_le_of_gt hq)

private theorem bandMat_apply_le (κ : Type u) [CommRing κ] {k n : ℕ}
    (w : Set.powersetCard (Fin n) k) (s : Fin k) (q : Fin n) (hq : q ≤ idxFin w s) :
    bandMat κ w s q = MvPolynomial.X ⟨(s, q), hq⟩ := by
  rw [bandMat, Matrix.of_apply]
  split_ifs
  rfl

private theorem exists_intermediateField_equiv_fractionRing {κ : Type u} [Field κ]
    {B : Type u} [CommRing B] [IsDomain B] [Algebra κ B]
    {L : Type u} [Field L] [Algebra κ L]
    (j : B →ₐ[κ] L) (hj : Function.Injective j) :
    ∃ E : IntermediateField κ L,
      Nonempty (FractionRing B ≃ₐ[κ] E) ∧ ∀ b : B, j b ∈ E := by
  let j_frac : FractionRing B →ₐ[κ] L := IsFractionRing.liftAlgHom hj
  refine ⟨j_frac.fieldRange, ⟨AlgEquiv.ofBijective
    (j_frac.codRestrict j_frac.fieldRange.toSubalgebra fun z ↦ ⟨z, rfl⟩)
    ⟨fun a b h ↦ j_frac.injective (congrArg Subtype.val h),
     fun ⟨_, z, hz⟩ ↦ ⟨z, Subtype.ext hz⟩⟩⟩,
    fun b ↦ ⟨algebraMap B (FractionRing B) b, IsFractionRing.lift_algebraMap hj b⟩⟩

private theorem trdeg_lt_aleph0_of_mvPolynomial_surj {κ : Type u} [Field κ]
    {ι : Type} [Finite ι] {B : Type u} [CommRing B] [IsDomain B] [Algebra κ B]
    (f : MvPolynomial ι κ →ₐ[κ] B) (hf : Function.Surjective f) :
    Algebra.trdeg κ (FractionRing B) < Cardinal.aleph0 := by
  have _ := Fintype.ofFinite ι
  let S : Set (FractionRing B) :=
    Set.range fun p : ι ↦ algebraMap B (FractionRing B) (f (MvPolynomial.X p))
  have htop : IntermediateField.adjoin κ S = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective B x
    have hmem : ∀ c : B, algebraMap B (FractionRing B) c ∈ IntermediateField.adjoin κ S := by
      intro c
      obtain ⟨g, rfl⟩ := hf c
      let ψ : MvPolynomial ι κ →ₐ[κ] FractionRing B :=
        (IsScalarTower.toAlgHom κ B (FractionRing B)).comp f
      have hψ : ψ = MvPolynomial.aeval fun p ↦
          algebraMap B (FractionRing B) (f (MvPolynomial.X p)) := by
        apply MvPolynomial.algHom_ext; intro p; simp [ψ]
      change ψ g ∈ _
      rw [hψ]
      exact (Algebra.adjoin_le (IntermediateField.subset_adjoin κ S))
        (by rw [← MvPolynomial.aeval_range]; exact ⟨g, rfl⟩)
    exact (IntermediateField.adjoin κ S).div_mem (hmem a) (hmem b)
  have _ := isAlgebraic_of_adjoin_eq_top htop
  have hle : Algebra.trdeg κ (FractionRing B) ≤ Cardinal.mk S :=
    Algebra.IsAlgebraic.trdeg_le_cardinalMk κ S
  have hcard : Cardinal.mk S ≤ (Fintype.card ι : Cardinal.{u}) := by
    have hsurj : Function.Surjective (fun p : ULift.{u} ι ↦
        (⟨algebraMap B (FractionRing B) (f (MvPolynomial.X p.down)), ⟨p.down, rfl⟩⟩ : S)) := by
      rintro ⟨_, p, rfl⟩; exact ⟨ULift.up p, rfl⟩
    calc Cardinal.mk S ≤ Cardinal.mk (ULift.{u} ι) := Cardinal.mk_le_of_surjective hsurj
      _ = (Fintype.card ι : Cardinal.{u}) := by
            rw [Cardinal.mk_uLift, Cardinal.mk_fintype, Cardinal.lift_natCast]
  exact lt_of_le_of_lt (hle.trans hcard) Cardinal.natCast_lt_aleph0

private theorem height_map_le_height_of_le {A : Type u} [CommRing A]
    {q₀ m : Ideal A} [m.IsPrime] (hq₀m : q₀ ≤ m) :
    (Ideal.map (Ideal.Quotient.mk q₀) m).height ≤ m.height := by
  let m_bar := Ideal.map (Ideal.Quotient.mk q₀) m
  have hm_bar : m_bar.IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hq₀m)
  let p_bar : PrimeSpectrum (A ⧸ q₀) := ⟨m_bar, hm_bar⟩
  let pm : PrimeSpectrum A := ⟨m, inferInstance⟩
  change p_bar.asIdeal.height ≤ pm.asIdeal.height
  rw [PrimeSpectrum.height_eq_orderHeight, PrimeSpectrum.height_eq_orderHeight]
  refine Order.height_le fun l hl ↦ ?_
  let l' : LTSeries (PrimeSpectrum A) :=
    { length := l.length
      toFun := fun i ↦ PrimeSpectrum.comap (Ideal.Quotient.mk q₀) (l i)
      step := fun i ↦ by
        have hlt : (l i.castSucc).asIdeal < (l i.succ).asIdeal := l.step i
        refine lt_of_le_of_ne (Ideal.comap_mono hlt.le) fun heq ↦ hlt.ne ?_
        have hmap := congrArg (Ideal.map (Ideal.Quotient.mk q₀)) heq
        rw [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective,
          Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at hmap
        exact hmap }
  have hl'_last : l'.last = pm := by
    apply PrimeSpectrum.ext
    change Ideal.comap (Ideal.Quotient.mk q₀) (l.last).asIdeal = m
    rw [hl]
    change Ideal.comap (Ideal.Quotient.mk q₀) m_bar = m
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
    have hker : Ideal.comap (Ideal.Quotient.mk q₀) ⊥ = q₀ := Ideal.mk_ker
    rw [hker, sup_eq_left.mpr hq₀m]
  exact Order.length_le_height hl'_last.le

private theorem le_ringKrullDim_localization_chartOriginIdeal {κ : Type u} [Field κ] {k n : ℕ}
    {σ w : Set.powersetCard (Fin n) k} (hσw : bruhatLE σ w) :
    (schubertDim w : WithBot ℕ∞) ≤
      ringKrullDim (Localization.AtPrime (chartOriginIdeal κ hσw)) := by
  classical
  let I := schubertChartIdeal κ σ w
  let A := ChartQuot I
  let m := chartOriginIdeal κ hσw
  let S_gen := MvPolynomial (bandEntries w) κ
  let B_w : Matrix (Fin k) (Fin n) S_gen := bandMat κ w
  let d_σ : S_gen := (colBlock σ B_w).det
  let ev_σ : S_gen →ₐ[κ] κ :=
    MvPolynomial.aeval fun p : bandEntries w ↦ if p.1.2 = idxFin σ p.1.1 then (1 : κ) else 0
  have hB_evσ : B_w.map ev_σ = selectorMat σ κ := by
    ext s q
    rw [Matrix.map_apply, selectorMat_def, ← idxFin_def]
    dsimp only [B_w]
    by_cases hq : q ≤ idxFin w s
    · rw [bandMat_apply_le κ w s q hq]
      dsimp only [ev_σ]
      rw [MvPolynomial.aeval_X]
      by_cases hsq : q = idxFin σ s
      · subst hsq; simp
      · simp [hsq, Ne.symm hsq]
    · rw [bandMat_eq_zero_of_gt κ w s q (not_le.mp hq), map_zero]
      have hne : idxFin σ s ≠ q := fun h ↦ hq (h ▸ (bruhatLE_def σ w).mp hσw s)
      simp [hne]
  have hevσ_dσ : ev_σ d_σ = 1 := by
    rw [show d_σ = (colBlock σ B_w).det from rfl, map_det_of_algHom, ← colBlock_map, hB_evσ]
    have h1 : colBlock σ (selectorMat σ κ) = 1 := by
      ext s t
      simp [colBlock_apply, selectorMat_def, Matrix.one_apply,
        (Set.powersetCard.ofFinEmbEquiv.symm σ).injective.eq_iff]
    rw [h1, Matrix.det_one]
  have hdσ_ne : d_σ ≠ 0 := fun h ↦ by
    rw [h, map_zero] at hevσ_dσ
    exact zero_ne_one hevσ_dσ
  let R_σ := Localization.Away d_σ
  have hRσ_dom : IsDomain R_σ :=
    IsLocalization.isDomain_of_le_nonZeroDivisors R_σ
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hdσ_ne))
  let B_σ : Matrix (Fin k) (Fin n) R_σ := B_w.map (algebraMap S_gen R_σ)
  have hcolBσ : IsUnit (colBlock σ B_σ).det := by
    have hdet : (colBlock σ B_σ).det = algebraMap S_gen R_σ d_σ := by
      change (colBlock σ (B_w.map (algebraMap S_gen R_σ))).det =
        algebraMap S_gen R_σ (colBlock σ B_w).det
      rw [colBlock_map, RingHom.map_det]
      rfl
    rw [hdet]
    exact IsLocalization.Away.algebraMap_isUnit d_σ
  let M_σ : Matrix (Fin k) (Fin n) R_σ := (colBlock σ B_σ)⁻¹ * B_σ
  have hcolMσ : colBlock σ M_σ = 1 := by
    rw [show M_σ = (colBlock σ B_σ)⁻¹ * B_σ from rfl, colBlock_mul,
      Matrix.nonsing_inv_mul _ hcolBσ]
  let Φ_poly : MvPolynomial (Module.Grassmannian.PluckerChartIdx σ) κ →ₐ[κ] R_σ :=
    MvPolynomial.aeval (chartCoords σ M_σ)
  have hI_ker : I ≤ RingHom.ker Φ_poly.toRingHom := by
    dsimp only [I]
    rw [schubertChartIdeal_def, chartIdealOfSet_def, Ideal.span_le]
    rintro _ ⟨J, hJw, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    dsimp only [Φ_poly]
    rw [aeval_plucker_pluckerChartMatrix, chartMat_chartCoords σ hcolMσ,
      show M_σ = (colBlock σ B_σ)⁻¹ * B_σ from rfl, plucker_mul_left_eq_det_mul]
    have hBσ_zero : ∀ (s : Fin k) (q : Fin n), idxFin w s < q → B_σ s q = 0 := fun s q hq ↦ by
      dsimp only [B_σ, B_w]
      rw [Matrix.map_apply, bandMat_eq_zero_of_gt κ w s q hq, map_zero]
    rw [plucker_eq_zero_of_upper_zero_band B_σ w hBσ_zero J hJw, mul_zero]
  let Φ : A →ₐ[κ] R_σ := Ideal.Quotient.liftₐ I Φ_poly (fun _ ha ↦ RingHom.mem_ker.mp (hI_ker ha))
  let q₀ : Ideal A := RingHom.ker Φ.toRingHom
  have hq₀_prime : q₀.IsPrime := RingHom.ker_isPrime Φ.toRingHom
  let ev_σ_loc : R_σ →ₐ[κ] κ :=
    IsLocalization.Away.liftAlgHom d_σ (f := ev_σ) (by rw [hevσ_dσ]; exact isUnit_one)
  have hcomp_ev : ev_σ_loc.comp Φ = chartOriginEval κ hσw := by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro p
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    have hΦX : Φ (Ideal.Quotient.mk I (MvPolynomial.X p)) = M_σ p.1 p.2.1 := by
      change Φ_poly (MvPolynomial.X p) = M_σ p.1 p.2.1
      rw [MvPolynomial.aeval_X, chartCoords_apply]
    have hEvalX : chartOriginEval κ hσw (Ideal.Quotient.mk I (MvPolynomial.X p)) = 0 := by
      dsimp only [I]
      rw [chartOriginEval_mk, MvPolynomial.eval_X, Pi.zero_apply]
    rw [hΦX, hEvalX]
    have hBσ_map : B_σ.map ev_σ_loc = selectorMat σ κ := by
      have h1 : B_σ.map ev_σ_loc = B_w.map ev_σ := by
        ext s q
        simp only [B_σ, Matrix.map_apply, ev_σ_loc, IsLocalization.Away.liftAlgHom_apply,
          IsLocalization.Away.lift_eq]
        rfl
      rw [h1, hB_evσ]
    have hMσ_map : M_σ.map ev_σ_loc = selectorMat σ κ := by
      rw [show M_σ = (colBlock σ B_σ)⁻¹ * B_σ from rfl, matrix_map_mul_algHom,
        ← map_inv_of_algHom ev_σ_loc hcolBσ, ← colBlock_map, hBσ_map]
      have h1 : colBlock σ (selectorMat σ κ) = 1 := by
        ext s t
        simp [colBlock_apply, selectorMat_def, Matrix.one_apply,
          (Set.powersetCard.ofFinEmbEquiv.symm σ).injective.eq_iff]
      rw [h1, inv_one, Matrix.one_mul]
    have hpm := congrFun (congrFun hMσ_map p.1) p.2.1
    rw [Matrix.map_apply] at hpm
    rw [hpm, selectorMat_def, ← idxFin_def]
    have hne : idxFin σ p.1 ≠ p.2.1 := fun h ↦ p.2.2 (h ▸ idxFin_mem σ p.1)
    simp [hne]
  have hq₀_le_m : q₀ ≤ m := by
    intro a ha
    dsimp only [m]
    rw [← ker_chartOriginEval κ hσw, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, ← hcomp_ev, AlgHom.comp_apply]
    have hΦa : Φ a = 0 := RingHom.mem_ker.mp ha
    rw [hΦa, map_zero]
  let L_gen := FractionRing S_gen
  let ι : R_σ →ₐ[κ] L_gen :=
    IsLocalization.Away.liftAlgHom d_σ (f := IsScalarTower.toAlgHom κ S_gen L_gen)
      (isUnit_iff_ne_zero.mpr (by
        intro h0
        exact hdσ_ne (IsFractionRing.injective S_gen L_gen (by simpa using h0))))
  have hι_inj : Function.Injective ι := by
    have hmk : ∀ (a : S_gen) (s : Submonoid.powers d_σ),
        ι (IsLocalization.mk' R_σ a s) * algebraMap S_gen L_gen s.1 =
          algebraMap S_gen L_gen a := fun a s ↦ by
      have h1 : ι (IsLocalization.mk' R_σ a s * algebraMap S_gen R_σ s.1) =
          ι (algebraMap S_gen R_σ a) := by rw [IsLocalization.mk'_spec]
      rw [map_mul] at h1
      simpa [ι, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq] using h1
    intro x y hxy
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers d_σ) x
    obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers d_σ) y
    dsimp only at hxy ⊢
    have hmul : algebraMap S_gen L_gen (a * t.1) = algebraMap S_gen L_gen (b * s.1) := by
      rw [map_mul, map_mul, ← hmk a s, ← hmk b t, hxy]; ring
    have heqS : a * t.1 = b * s.1 := IsFractionRing.injective S_gen L_gen hmul
    exact (IsLocalization.mk'_eq_iff_eq (M := Submonoid.powers d_σ)).mpr (by
      rw [← mul_comm b s.1, ← heqS, mul_comm])
  let j : A ⧸ q₀ →ₐ[κ] L_gen :=
    Ideal.Quotient.liftₐ q₀ (ι.comp Φ) (fun a ha ↦ by
      have hΦa : Φ a = 0 := RingHom.mem_ker.mp ha
      rw [AlgHom.comp_apply, hΦa, map_zero])
  have hj_inj : Function.Injective j := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    apply Ideal.Quotient.eq.mpr
    change Φ (a - b) = 0
    apply hι_inj
    rw [map_zero, map_sub, map_sub]
    have hxy' : ι (Φ a) = ι (Φ b) := hxy
    exact sub_eq_zero.mpr hxy'
  obtain ⟨E_img, ⟨hE_equiv⟩, hmem_E_img⟩ :=
    exists_intermediateField_equiv_fractionRing (B := A ⧸ q₀) (L := L_gen) j hj_inj
  let B_L : Matrix (Fin k) (Fin n) L_gen := B_w.map (algebraMap S_gen L_gen)
  have hcolBL_σ : IsUnit (colBlock σ B_L).det := by
    have hdet : (colBlock σ B_L).det = algebraMap S_gen L_gen d_σ := by
      change (colBlock σ (B_w.map (algebraMap S_gen L_gen))).det =
        algebraMap S_gen L_gen (colBlock σ B_w).det
      rw [colBlock_map, RingHom.map_det]; rfl
    rw [hdet]
    exact isUnit_iff_ne_zero.mpr fun h0 ↦
      hdσ_ne (IsFractionRing.injective S_gen L_gen (by simpa using h0))
  let M_L : Matrix (Fin k) (Fin n) L_gen := (colBlock σ B_L)⁻¹ * B_L
  have hML_eq : M_L = M_σ.map ι := by
    have hB_map : B_σ.map ι = B_L := by
      ext s q
      simp [B_σ, B_L, ι, IsLocalization.Away.lift_eq]
    rw [show M_σ = (colBlock σ B_σ)⁻¹ * B_σ from rfl, matrix_map_mul_algHom,
      ← map_inv_of_algHom ι hcolBσ, ← colBlock_map, hB_map]
  have hML_mem : ∀ (s : Fin k) (q' : Fin n), M_L s q' ∈ E_img := by
    intro s q'
    by_cases hq' : q' ∈ (σ : Finset (Fin n))
    · obtain ⟨t, rfl⟩ := (mem_iff_exists_idxFin σ q').mp hq'
      have hcolML : colBlock σ M_L = 1 := by
        rw [show M_L = (colBlock σ B_L)⁻¹ * B_L from rfl, colBlock_mul,
          Matrix.nonsing_inv_mul _ hcolBL_σ]
      have hst := congrFun (congrFun hcolML s) t
      rw [colBlock_apply, Matrix.one_apply, ← idxFin_def] at hst
      change M_L s (idxFin σ t) = if s = t then 1 else 0 at hst
      rw [hst]; split_ifs
      · exact E_img.one_mem
      · exact E_img.zero_mem
    · let p : Module.Grassmannian.PluckerChartIdx σ := (s, ⟨q', hq'⟩)
      have hp_eq : M_L s q' =
          j (Ideal.Quotient.mk q₀ (Ideal.Quotient.mk I (MvPolynomial.X p))) := by
        rw [hML_eq, Matrix.map_apply]
        change ι (M_σ p.1 p.2.1) = ι (Φ (Ideal.Quotient.mk I (MvPolynomial.X p)))
        congr 1
        change M_σ p.1 p.2.1 = Φ_poly (MvPolynomial.X p)
        rw [MvPolynomial.aeval_X, chartCoords_apply]
      rw [hp_eq]
      exact hmem_E_img _
  let spec_w : S_gen →ₐ[κ] MvPolynomial (freeEntries w) κ :=
    MvPolynomial.aeval fun p : bandEntries w ↦
      if h : p.1.2 < idxFin w p.1.1 ∧ p.1.2 ∉ (w : Finset (Fin n)) then
        MvPolynomial.X ⟨p.1, h⟩
      else if p.1.2 = idxFin w p.1.1 then 1 else 0
  have hcolBw_spec : colBlock w (B_w.map spec_w) = 1 := by
    ext s t
    rw [colBlock_apply, Matrix.map_apply, Matrix.one_apply, ← idxFin_def]
    dsimp only [B_w]
    by_cases hts : t ≤ s
    · have hle : idxFin w t ≤ idxFin w s := (idxFin_le_idxFin_iff w t s).mpr hts
      rw [bandMat_apply_le κ w s (idxFin w t) hle]
      dsimp only [spec_w]
      rw [MvPolynomial.aeval_X]
      have hmemw : idxFin w t ∈ (w : Finset (Fin n)) := idxFin_mem w t
      rw [dite_eq_right_iff.mpr fun h ↦ absurd hmemw h.2]
      simp [(idxFin_eq_idxFin_iff w t s).eq, eq_comm]
    · have hlt : idxFin w s < idxFin w t := (idxFin_lt_idxFin_iff w s t).mpr (not_le.mp hts)
      rw [bandMat_eq_zero_of_gt κ w s (idxFin w t) hlt, map_zero]
      have hne : s ≠ t := fun h ↦ hts (h ▸ le_rfl)
      simp [hne]
  have hspec_free : ∀ p : freeEntries w, (B_w.map spec_w) p.1.1 p.1.2 = MvPolynomial.X p := by
    intro p
    rw [Matrix.map_apply]
    dsimp only [B_w]
    rw [bandMat_apply_le κ w p.1.1 p.1.2 p.2.1.le]
    dsimp only [spec_w]
    rw [MvPolynomial.aeval_X]
    exact dite_eq_left_of_eq_true (eq_true p.2)
  let d_w : S_gen := (colBlock w B_w).det
  have hspec_dw : spec_w d_w = 1 := by
    rw [show d_w = (colBlock w B_w).det from rfl, map_det_of_algHom, ← colBlock_map,
      hcolBw_spec, Matrix.det_one]
  have hdw_ne : d_w ≠ 0 := fun h ↦ by
    rw [h, map_zero] at hspec_dw
    exact zero_ne_one hspec_dw
  have hcolBL_w : IsUnit (colBlock w B_L).det := by
    have hdet : (colBlock w B_L).det = algebraMap S_gen L_gen d_w := by
      change (colBlock w (B_w.map (algebraMap S_gen L_gen))).det =
        algebraMap S_gen L_gen (colBlock w B_w).det
      rw [colBlock_map, RingHom.map_det]
      rfl
    rw [hdet]
    exact isUnit_iff_ne_zero.mpr fun h0 ↦
      hdw_ne (IsFractionRing.injective S_gen L_gen (by simpa using h0))
  have hcolML_w : IsUnit (colBlock w M_L).det := by
    rw [show M_L = (colBlock σ B_L)⁻¹ * B_L from rfl, colBlock_mul, Matrix.det_mul]
    exact (isUnit_det_inv_of_isUnit_det hcolBL_σ).mul hcolBL_w
  let C_E : Matrix (Fin k) (Fin k) E_img :=
    Matrix.of fun s t ↦ ⟨colBlock w M_L s t, by rw [colBlock_apply]; exact hML_mem s _⟩
  have hCE_map : C_E.map E_img.val = colBlock w M_L := by ext s t; rfl
  have hCE_det : IsUnit C_E.det := by
    apply isUnit_iff_ne_zero.mpr
    intro h0
    have hdet0 : (colBlock w M_L).det = 0 := by
      rw [← hCE_map, ← map_det_of_algHom E_img.val, h0, map_zero]
    exact hcolML_w.ne_zero hdet0
  let M_w : Matrix (Fin k) (Fin n) L_gen := (colBlock w B_L)⁻¹ * B_L
  have hMw_eq : M_w = (colBlock w M_L)⁻¹ * M_L := by
    rw [show M_L = (colBlock σ B_L)⁻¹ * B_L from rfl, colBlock_mul, Matrix.mul_inv_rev,
      Matrix.nonsing_inv_nonsing_inv _ hcolBL_σ, Matrix.mul_assoc,
      ← Matrix.mul_assoc (colBlock σ B_L), Matrix.mul_nonsing_inv _ hcolBL_σ, Matrix.one_mul]
  have hMw_mem : ∀ (s : Fin k) (q' : Fin n), M_w s q' ∈ E_img := by
    intro s q'
    rw [hMw_eq, Matrix.mul_apply]
    refine E_img.sum_mem fun t _ ↦ E_img.mul_mem ?_ (hML_mem t q')
    have hinv : (colBlock w M_L)⁻¹ = C_E⁻¹.map E_img.val := by
      rw [← hCE_map, map_inv_of_algHom E_img.val hCE_det]
    rw [hinv, Matrix.map_apply]
    exact (C_E⁻¹ s t).2
  let R_w := Localization.Away d_w
  let B_Rw : Matrix (Fin k) (Fin n) R_w := B_w.map (algebraMap S_gen R_w)
  have hcolBRw : IsUnit (colBlock w B_Rw).det := by
    have hdet : (colBlock w B_Rw).det = algebraMap S_gen R_w d_w := by
      change (colBlock w (B_w.map (algebraMap S_gen R_w))).det =
        algebraMap S_gen R_w (colBlock w B_w).det
      rw [colBlock_map, RingHom.map_det]
      rfl
    rw [hdet]
    exact IsLocalization.Away.algebraMap_isUnit d_w
  let M_Rw : Matrix (Fin k) (Fin n) R_w := (colBlock w B_Rw)⁻¹ * B_Rw
  let ι_w : R_w →ₐ[κ] L_gen :=
    IsLocalization.Away.liftAlgHom d_w (f := IsScalarTower.toAlgHom κ S_gen L_gen)
      (isUnit_iff_ne_zero.mpr fun h0 ↦
        hdw_ne (IsFractionRing.injective S_gen L_gen (by simpa using h0)))
  have hιw_inj : Function.Injective ι_w := by
    have hmk : ∀ (a : S_gen) (s : Submonoid.powers d_w),
        ι_w (IsLocalization.mk' R_w a s) * algebraMap S_gen L_gen s.1 =
          algebraMap S_gen L_gen a := fun a s ↦ by
      have h1 : ι_w (IsLocalization.mk' R_w a s * algebraMap S_gen R_w s.1) =
          ι_w (algebraMap S_gen R_w a) := by rw [IsLocalization.mk'_spec]
      rw [map_mul] at h1
      simpa [ι_w, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq] using h1
    intro x y hxy
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers d_w) x
    obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers d_w) y
    dsimp only at hxy ⊢
    have hmul : algebraMap S_gen L_gen (a * t.1) = algebraMap S_gen L_gen (b * s.1) := by
      rw [map_mul, map_mul, ← hmk a s, ← hmk b t, hxy]; ring
    have heqS : a * t.1 = b * s.1 := IsFractionRing.injective S_gen L_gen hmul
    exact (IsLocalization.mk'_eq_iff_eq (M := Submonoid.powers d_w)).mpr (by
      rw [← mul_comm b s.1, ← heqS, mul_comm])
  have hMw_map : M_Rw.map ι_w = M_w := by
    have hB_map : B_Rw.map ι_w = B_L := by
      ext s q
      simp [B_Rw, B_L, ι_w, IsLocalization.Away.lift_eq]
    rw [show M_Rw = (colBlock w B_Rw)⁻¹ * B_Rw from rfl, matrix_map_mul_algHom,
      ← map_inv_of_algHom ι_w hcolBRw, ← colBlock_map, hB_map]
  let spec_w_loc : R_w →ₐ[κ] MvPolynomial (freeEntries w) κ :=
    IsLocalization.Away.liftAlgHom d_w (f := spec_w) (by rw [hspec_dw]; exact isUnit_one)
  have hspec_MRw : ∀ p : freeEntries w,
      spec_w_loc (M_Rw p.1.1 p.1.2) = MvPolynomial.X p := by
    intro p
    have hB_map : B_Rw.map spec_w_loc = B_w.map spec_w := by
      ext s q
      simp [B_Rw, spec_w_loc, IsLocalization.Away.lift_eq]
    have hM_map : M_Rw.map spec_w_loc = B_w.map spec_w := by
      rw [show M_Rw = (colBlock w B_Rw)⁻¹ * B_Rw from rfl, matrix_map_mul_algHom,
        ← map_inv_of_algHom spec_w_loc hcolBRw, ← colBlock_map, hB_map, hcolBw_spec,
        inv_one, Matrix.one_mul]
    have hp := congrFun (congrFun hM_map p.1.1) p.1.2
    rw [Matrix.map_apply] at hp
    rw [hp, hspec_free p]
  have hind_Rw : AlgebraicIndependent κ (fun p : freeEntries w ↦ M_Rw p.1.1 p.1.2) := by
    rw [algebraicIndependent_iff_injective_aeval]
    have hleft : spec_w_loc.comp (MvPolynomial.aeval fun p : freeEntries w ↦ M_Rw p.1.1 p.1.2) =
        AlgHom.id κ (MvPolynomial (freeEntries w) κ) := by
      apply MvPolynomial.algHom_ext
      intro p
      simp [hspec_MRw]
    exact Function.LeftInverse.injective (fun f ↦ by
      have := DFunLike.congr_fun hleft f
      simpa using this)
  have hind_E : AlgebraicIndependent κ
      (fun p : ULift.{u} (freeEntries w) ↦ (⟨M_w p.down.1.1 p.down.1.2,
        hMw_mem p.down.1.1 p.down.1.2⟩ : E_img)) := by
    rw [algebraicIndependent_iff_injective_aeval]
    have hcomp : E_img.val.comp
        (MvPolynomial.aeval fun p : ULift.{u} (freeEntries w) ↦
          (⟨M_w p.down.1.1 p.down.1.2, hMw_mem p.down.1.1 p.down.1.2⟩ : E_img)) =
        (ι_w.comp (MvPolynomial.aeval fun p : freeEntries w ↦ M_Rw p.1.1 p.1.2)).comp
          (MvPolynomial.renameEquiv κ Equiv.ulift).toAlgHom := by
      apply MvPolynomial.algHom_ext
      intro p
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, MvPolynomial.renameEquiv_apply,
        MvPolynomial.rename_X, MvPolynomial.aeval_X]
      have hp := congrFun (congrFun hMw_map p.down.1.1) p.down.1.2
      rw [Matrix.map_apply] at hp
      exact hp.symm
    have hinj_rhs : Function.Injective
        ((ι_w.comp (MvPolynomial.aeval fun p : freeEntries w ↦ M_Rw p.1.1 p.1.2)).comp
          (MvPolynomial.renameEquiv κ Equiv.ulift).toAlgHom) :=
      hιw_inj.comp ((algebraicIndependent_iff_injective_aeval.mp hind_Rw).comp
        (MvPolynomial.renameEquiv κ Equiv.ulift).injective)
    intro x y hxy
    apply hinj_rhs
    have hx := DFunLike.congr_fun hcomp x
    have hy := DFunLike.congr_fun hcomp y
    change E_img.val _ = _ at hx hy
    rw [← hx, ← hy]
    exact congrArg E_img.val hxy
  have htr_ge : (schubertDim w : Cardinal.{u}) ≤ Algebra.trdeg κ (FractionRing (A ⧸ q₀)) := by
    rw [hE_equiv.trdeg_eq]
    calc (schubertDim w : Cardinal.{u})
        = (Fintype.card (freeEntries w) : Cardinal.{u}) := by rw [card_freeEntries]
      _ = Cardinal.mk (ULift.{u} (freeEntries w)) := by
            rw [Cardinal.mk_uLift, Cardinal.mk_fintype, Cardinal.lift_natCast]
      _ ≤ Algebra.trdeg κ E_img := hind_E.cardinalMk_le_trdeg
  have hft_q₀ : Algebra.FiniteType κ (A ⧸ q₀) :=
    Algebra.FiniteType.of_surjective
      ((Ideal.Quotient.mkₐ κ q₀).comp (Ideal.Quotient.mkₐ κ I))
      (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective)
  have hdim_q₀ : (schubertDim w : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ q₀) := by
    rw [TauCeti.ringKrullDim_eq_toNat_trdeg_of_isFractionRing (k := κ) (A ⧸ q₀)
      (FractionRing (A ⧸ q₀))]
    refine WithBot.coe_le_coe.mpr (Nat.cast_le.mpr ?_)
    have hfin : Algebra.trdeg κ (FractionRing (A ⧸ q₀)) < Cardinal.aleph0 :=
      trdeg_lt_aleph0_of_mvPolynomial_surj
        ((Ideal.Quotient.mkₐ κ q₀).comp (Ideal.Quotient.mkₐ κ I))
        (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective)
    have h1 := Cardinal.toNat_le_toNat htr_ge hfin
    rwa [Cardinal.toNat_natCast] at h1
  let m_bar : Ideal (A ⧸ q₀) := Ideal.map (Ideal.Quotient.mk q₀) m
  have hm_bar_max : m_bar.IsMaximal := by
    have hker_eq : RingHom.ker (Ideal.Quotient.lift q₀ (chartOriginEval κ hσw).toRingHom
        (fun a ha ↦ by
          have : a ∈ chartOriginIdeal κ hσw := hq₀_le_m ha
          rw [← ker_chartOriginEval κ hσw] at this
          exact RingHom.mem_ker.mp this)) = m_bar := by
      ext x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [RingHom.mem_ker, Ideal.Quotient.lift_mk]
      change chartOriginEval κ hσw a = 0 ↔ Ideal.Quotient.mk q₀ a ∈ m_bar
      constructor
      · intro ha
        have ham : a ∈ m := by
          dsimp only [m]
          rw [← ker_chartOriginEval κ hσw]; exact ha
        exact Ideal.mem_map_of_mem _ ham
      · intro ha
        have hcomap : a ∈ Ideal.comap (Ideal.Quotient.mk q₀) m_bar := ha
        rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective] at hcomap
        have hker : Ideal.comap (Ideal.Quotient.mk q₀) ⊥ = q₀ := Ideal.mk_ker
        rw [hker, sup_eq_left.mpr hq₀_le_m] at hcomap
        dsimp only [m] at hcomap
        rw [← ker_chartOriginEval κ hσw] at hcomap
        exact hcomap
    rw [← hker_eq]
    refine RingHom.ker_isMaximal_of_surjective _ fun c ↦ ?_
    obtain ⟨a, ha⟩ := chartOriginEval_surjective κ hσw c
    exact ⟨Ideal.Quotient.mk q₀ a, ha⟩
  have hm_bar_ht := TauCeti.height_eq_ringKrullDim_of_isMaximal κ (A := A ⧸ q₀) m_bar
  have hht_le := height_map_le_height_of_le (A := A) (q₀ := q₀) (m := m) hq₀_le_m
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height m (Localization.AtPrime m)]
  exact hdim_q₀.trans (hm_bar_ht.symm.le.trans (WithBot.coe_le_coe.mpr hht_le))

/-- Exact local Krull dimension of the Schubert variety `X(w)` at the chart origin `e_σ`:
`ringKrullDim (Localization.AtPrime (chartOriginIdeal κ hσw)) = schubertDim w`. -/
theorem ringKrullDim_localization_chartOriginIdeal (κ : Type u) [Field κ] {k n : ℕ}
    {σ w : Set.powersetCard (Fin n) k} (hσw : bruhatLE σ w) :
    ringKrullDim (Localization.AtPrime (chartOriginIdeal κ hσw)) = schubertDim w :=
  le_antisymm (ringKrullDim_localization_chartOriginIdeal_le hσw)
    (le_ringKrullDim_localization_chartOriginIdeal hσw)

end LocalKrullDimension

/-! ### 2. Origin Regularity Theorem -/

section OriginRegularity

/-- Lakshmibai--Weyman regularity criterion at the `T`-fixed chart origin `e_σ ∈ X(w)` over any
field `κ`: `chartOriginPrime κ hσw` lies in the regular locus of
`ChartQuot (schubertChartIdeal κ σ w)` if and only if `σ` lies below no Lakshmibai--Weyman
singular component `w' ∈ schubertSingSet w`. -/
theorem chartOriginPrime_mem_regularLocus_iff (κ : Type u) [Field κ] {k n : ℕ}
    {σ w : Set.powersetCard (Fin n) k} (hσw : bruhatLE σ w) :
    chartOriginPrime κ hσw ∈
        TauCeti.Excellence.regularLocus (ChartQuot (schubertChartIdeal κ σ w)) ↔
      ∀ w' ∈ schubertSingSet w, ¬ bruhatLE σ w' := by
  have hnoeth_A : IsNoetherianRing (ChartQuot (schubertChartIdeal κ σ w)) :=
    Ideal.Quotient.isNoetherianRing _
  let Rₚ := Localization.AtPrime (chartOriginPrime κ hσw).asIdeal
  have hnoeth_loc : IsNoetherianRing Rₚ :=
    IsLocalization.isNoetherianRing (chartOriginPrime κ hσw).asIdeal.primeCompl _ hnoeth_A
  have hprime_eq : (chartOriginPrime κ hσw).asIdeal.primeCompl =
      (chartOriginIdeal κ hσw).primeCompl := by
    ext x
    simp only [Ideal.mem_primeCompl_iff, chartOriginPrime_asIdeal]
  have hloc : IsLocalization.AtPrime Rₚ (chartOriginIdeal κ hσw) := by
    change IsLocalization (chartOriginIdeal κ hσw).primeCompl Rₚ
    rw [← hprime_eq]
    exact Localization.isLocalization
  have hdim_eq : ringKrullDim Rₚ =
      ringKrullDim (Localization.AtPrime (chartOriginIdeal κ hσw)) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height (chartOriginIdeal κ hσw) Rₚ,
      IsLocalization.AtPrime.ringKrullDim_eq_height (chartOriginIdeal κ hσw)
        (Localization.AtPrime (chartOriginIdeal κ hσw))]
  rw [TauCeti.Excellence.mem_regularLocus]
  change IsRegularLocalRing Rₚ ↔ _
  rw [Ideal.isRegularLocalRing_iff_finrank_cotangent (p := chartOriginIdeal κ hσw) (Rₚ := Rₚ),
    hdim_eq, finrank_cotangent_chartOriginIdeal κ hσw,
    ringKrullDim_localization_chartOriginIdeal κ hσw,
    ← card_schubertTangentPairs_eq_schubertDim_iff hσw]
  constructor
  · intro h
    exact Nat.cast_injective (WithBot.coe_injective h)
  · intro h
    rw [h]

end OriginRegularity

end Papers.arxiv_2112_08036
