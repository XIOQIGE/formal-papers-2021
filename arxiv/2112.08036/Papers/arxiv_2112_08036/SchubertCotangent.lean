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
public import Papers.arxiv_2112_08036.ChartIdeals
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Ideal.Cotangent

import Papers.arxiv_2112_08036.RichardsonIdeals

/-!
# Zariski Cotangent Space of Grassmannian Schubert Varieties at Chart Origins

The origin maximal ideal `e_σ` on the `σ`-chart `Spec(ChartQuot (schubertChartIdeal κ σ w))` of a
Grassmannian Schubert variety `X(w)` over an arbitrary field `κ`, linear and quadratic parts of
Plücker minors at the origin, and the exact Zariski cotangent dimension formula
`finrank (m / m²) = (schubertTangentPairs σ w).card`.

## Main declarations

- `polyOriginIdeal`, `schubertChartIdeal_le_polyOriginIdeal`, `chartOriginIdeal`,
  `chartOriginEval`, `chartOriginResidueEquiv`, `isMaximal_chartOriginIdeal`, `chartOriginPrime`:
  the origin maximal ideal and prime spectrum point on the `σ`-chart of `X(w)`.
- `plucker_pluckerChartMatrix_replaceIdx`, `plucker_pluckerChartMatrix_mem_polyOriginIdeal_sq`:
  linear and quadratic behavior of Plücker minors on the `σ`-chart at `0`.
- `finrank_cotangent_chartOriginIdeal`: exact Zariski cotangent dimension at `e_σ`.

## Source correspondence

- Sarjick Bakshi, *Smooth torus quotients of Richardson varieties in the Grassmannian*
  (`arXiv:2112.08036`), Section 3: Zariski tangent space of Grassmannian Schubert
  varieties `X(w)` at `T`-fixed points `e_σ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_08036

open MvPolynomial Module.Grassmannian
open scoped BigOperators Matrix

universe u

/-! ### 1. Origin Maximal Ideal on the `σ`-Chart of `X(w)` -/

section OriginIdeal

/-- The origin maximal ideal `ker(eval 0)` in the affine chart polynomial ring
`MvPolynomial (PluckerChartIdx σ) κ`. -/
noncomputable def polyOriginIdeal (κ : Type u) [CommRing κ] {k n : ℕ}
    (σ : Set.powersetCard (Fin n) k) :
    Ideal (MvPolynomial (Module.Grassmannian.PluckerChartIdx σ) κ) :=
  RingHom.ker (MvPolynomial.eval (0 : Module.Grassmannian.PluckerChartIdx σ → κ))

/-- Definitional formula for `polyOriginIdeal`. -/
theorem polyOriginIdeal_def (κ : Type u) [CommRing κ] {k n : ℕ}
    (σ : Set.powersetCard (Fin n) k) :
    polyOriginIdeal κ σ =
      RingHom.ker (MvPolynomial.eval (0 : Module.Grassmannian.PluckerChartIdx σ → κ)) := by
  rw [polyOriginIdeal]

/-- Membership in `polyOriginIdeal` is vanishing at `0`. -/
@[simp, grind =]
theorem mem_polyOriginIdeal_iff {κ : Type u} [CommRing κ] {k n : ℕ}
    {σ : Set.powersetCard (Fin n) k}
    {f : MvPolynomial (Module.Grassmannian.PluckerChartIdx σ) κ} :
    f ∈ polyOriginIdeal κ σ ↔ MvPolynomial.eval 0 f = 0 := by
  rw [polyOriginIdeal_def, RingHom.mem_ker]

/-- Every chart variable `X p` lies in `polyOriginIdeal κ σ`. -/
theorem X_mem_polyOriginIdeal (κ : Type u) [CommRing κ] {k n : ℕ}
    (σ : Set.powersetCard (Fin n) k) (p : Module.Grassmannian.PluckerChartIdx σ) :
    (MvPolynomial.X p : MvPolynomial (Module.Grassmannian.PluckerChartIdx σ) κ) ∈
      polyOriginIdeal κ σ := by
  simp

private theorem eval_zero_eq_aeval_zero {κ : Type u} [CommRing κ] {k n : ℕ}
    (σ : Set.powersetCard (Fin n) k)
    (f : MvPolynomial (Module.Grassmannian.PluckerChartIdx σ) κ) :
    MvPolynomial.eval (0 : Module.Grassmannian.PluckerChartIdx σ → κ) f =
      MvPolynomial.aeval (R := κ) (0 : Module.Grassmannian.PluckerChartIdx σ → κ) f :=
  rfl

private theorem chartMat_zero_eq_selectorMat (κ : Type u) [CommRing κ] {k n : ℕ}
    (σ : Set.powersetCard (Fin n) k) :
    chartMat σ (0 : Module.Grassmannian.PluckerChartIdx σ → κ) = selectorMat σ κ := by
  classical
  ext s j
  rw [chartMat_def, selectorMat_def]
  by_cases hj : j ∉ (σ : Finset (Fin n))
  · have hne : Set.powersetCard.ofFinEmbEquiv.symm σ s ≠ j := fun h ↦ by
      rw [← idxFin_def] at h
      exact hj (h ▸ idxFin_mem σ s)
    simp [hj, hne]
  · simp [hj]

/-- Evaluating a Plücker minor of `pluckerChartMatrix κ σ` at `φ` gives the Plücker minor of
`chartMat σ φ`. -/
theorem aeval_plucker_pluckerChartMatrix {κ : Type u} [CommRing κ] {R : Type*}
    [CommRing R] [Algebra κ R] {k n : ℕ} (σ : Set.powersetCard (Fin n) k)
    (φ : Module.Grassmannian.PluckerChartIdx σ → R) (I : Set.powersetCard (Fin n) k) :
    MvPolynomial.aeval φ (TauCeti.plucker (Module.Grassmannian.pluckerChartMatrix κ σ) I) =
      TauCeti.plucker (chartMat σ φ).row I := by
  rw [TauCeti.plucker_apply, TauCeti.plucker_apply, map_det_of_algHom (MvPolynomial.aeval φ)]
  congr 1
  ext s t
  classical
  simp only [Matrix.map_apply, Matrix.of_apply, Matrix.row_apply]
  rw [pluckerChartMatrix_def, chartMat_def]
  by_cases h1 : Set.powersetCard.ofFinEmbEquiv.symm I t ∉ (σ : Finset (Fin n))
  · simp [h1]
  · by_cases h2 : Set.powersetCard.ofFinEmbEquiv.symm σ s =
        Set.powersetCard.ofFinEmbEquiv.symm I t <;> simp [h1, h2]

/-- Left multiplication of a `k × n` matrix by a `k × k` matrix scales every Plücker minor by
`C.det`. -/
theorem plucker_mul_left_eq_det_mul {R : Type*} [CommRing R] {k n : ℕ}
    (C : Matrix (Fin k) (Fin k) R) (M : Matrix (Fin k) (Fin n) R)
    (I : Set.powersetCard (Fin n) k) :
    TauCeti.plucker (C * M).row I = C.det * TauCeti.plucker M.row I := by
  have hrow : (C * M).row = fun s ↦ ∑ r : Fin k, C s r • M.row r := by
    ext s j
    simp [Matrix.mul_apply, smul_eq_mul]
  rw [hrow]
  exact TauCeti.plucker_sum_smul C M.row I

/-- Whenever `σ ≤ w`, every defining Plücker minor of `X(w)` on the `σ`-chart vanishes at the
origin `0`. -/
theorem schubertChartIdeal_le_polyOriginIdeal {κ : Type u} [CommRing κ] {k n : ℕ}
    {σ w : Set.powersetCard (Fin n) k} (hσw : bruhatLE σ w) :
    schubertChartIdeal κ σ w ≤ polyOriginIdeal κ σ := by
  rw [schubertChartIdeal_def, chartIdealOfSet_def, Ideal.span_le]
  rintro _ ⟨I, hIw, rfl⟩
  rw [SetLike.mem_coe, mem_polyOriginIdeal_iff, eval_zero_eq_aeval_zero,
    aeval_plucker_pluckerChartMatrix, chartMat_zero_eq_selectorMat, plucker_selectorMat]
  have hne : I ≠ σ := fun h ↦ hIw (h ▸ hσw)
  simp [hne]

/-- The origin ideal in the affine Schubert chart coordinate ring
`ChartQuot (schubertChartIdeal κ σ w)`. -/
noncomputable def chartOriginIdeal (κ : Type u) [CommRing κ] {k n : ℕ}
    {σ w : Set.powersetCard (Fin n) k} (_hσw : bruhatLE σ w) :
    Ideal (ChartQuot (schubertChartIdeal κ σ w)) :=
  Ideal.map (Ideal.Quotient.mk (schubertChartIdeal κ σ w)) (polyOriginIdeal κ σ)

/-- Definitional formula for `chartOriginIdeal`. -/
theorem chartOriginIdeal_def (κ : Type u) [CommRing κ] {k n : ℕ}
    {σ w : Set.powersetCard (Fin n) k} (hσw : bruhatLE σ w) :
    chartOriginIdeal κ hσw =
      Ideal.map (Ideal.Quotient.mk (schubertChartIdeal κ σ w)) (polyOriginIdeal κ σ) := by
  rw [chartOriginIdeal]

/-- Evaluation at the chart origin `0` as a `κ`-algebra homomorphism from
`ChartQuot (schubertChartIdeal κ σ w)` to `κ`. -/
noncomputable def chartOriginEval (κ : Type u) [CommRing κ] {k n : ℕ}
    {σ w : Set.powersetCard (Fin n) k} (hσw : bruhatLE σ w) :
    ChartQuot (schubertChartIdeal κ σ w) →ₐ[κ] κ :=
  Ideal.Quotient.liftₐ (schubertChartIdeal κ σ w)
    (MvPolynomial.aeval (R := κ) (0 : Module.Grassmannian.PluckerChartIdx σ → κ))
    (fun _ ha ↦ (mem_polyOriginIdeal_iff.mp (schubertChartIdeal_le_polyOriginIdeal hσw ha)))

@[simp]
theorem chartOriginEval_mk (κ : Type u) [CommRing κ] {k n : ℕ}
    {σ w : Set.powersetCard (Fin n) k} (hσw : bruhatLE σ w)
    (f : MvPolynomial (Module.Grassmannian.PluckerChartIdx σ) κ) :
    chartOriginEval κ hσw (Ideal.Quotient.mk (schubertChartIdeal κ σ w) f) =
      MvPolynomial.eval 0 f := by
  rw [chartOriginEval]
  rfl

/-- `chartOriginEval κ hσw` is surjective onto `κ`. -/
theorem chartOriginEval_surjective (κ : Type u) [CommRing κ] {k n : ℕ}
    {σ w : Set.powersetCard (Fin n) k} (hσw : bruhatLE σ w) :
    Function.Surjective (chartOriginEval κ hσw) :=
  fun c ↦ ⟨algebraMap κ _ c, AlgHom.commutes (chartOriginEval κ hσw) c⟩

/-- The kernel of `chartOriginEval κ hσw` is `chartOriginIdeal κ hσw`. -/
theorem ker_chartOriginEval (κ : Type u) [CommRing κ] {k n : ℕ}
    {σ w : Set.powersetCard (Fin n) k} (hσw : bruhatLE σ w) :
    RingHom.ker (chartOriginEval κ hσw).toRingHom = chartOriginIdeal κ hσw := by
  ext x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, chartOriginEval_mk,
    chartOriginIdeal_def]
  constructor
  · intro hf
    exact Ideal.mem_map_of_mem _ (mem_polyOriginIdeal_iff.mpr hf)
  · intro hx
    have hmem : f ∈ Ideal.comap (Ideal.Quotient.mk (schubertChartIdeal κ σ w))
        (Ideal.map (Ideal.Quotient.mk (schubertChartIdeal κ σ w)) (polyOriginIdeal κ σ)) := hx
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective] at hmem
    have hker : Ideal.comap (Ideal.Quotient.mk (schubertChartIdeal κ σ w)) ⊥ =
        schubertChartIdeal κ σ w := Ideal.mk_ker
    rw [hker, sup_eq_left.mpr (schubertChartIdeal_le_polyOriginIdeal hσw)] at hmem
    exact mem_polyOriginIdeal_iff.mp hmem

/-- `κ`-algebra equivalence between the residue ring at `chartOriginIdeal κ hσw` and `κ`. -/
noncomputable def chartOriginResidueEquiv (κ : Type u) [CommRing κ] {k n : ℕ}
    {σ w : Set.powersetCard (Fin n) k} (hσw : bruhatLE σ w) :
    (ChartQuot (schubertChartIdeal κ σ w) ⧸ chartOriginIdeal κ hσw) ≃ₐ[κ] κ :=
  (Ideal.quotientEquivAlgOfEq κ (ker_chartOriginEval κ hσw).symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (chartOriginEval_surjective κ hσw))

@[simp]
theorem chartOriginResidueEquiv_mk (κ : Type u) [CommRing κ] {k n : ℕ}
    {σ w : Set.powersetCard (Fin n) k} (hσw : bruhatLE σ w)
    (a : ChartQuot (schubertChartIdeal κ σ w)) :
    chartOriginResidueEquiv κ hσw (Ideal.Quotient.mk (chartOriginIdeal κ hσw) a) =
      chartOriginEval κ hσw a := by
  rfl

/-- Over a field `κ`, `chartOriginIdeal κ hσw` is a maximal ideal. -/
instance isMaximal_chartOriginIdeal (κ : Type u) [Field κ] {k n : ℕ}
    {σ w : Set.powersetCard (Fin n) k} (hσw : bruhatLE σ w) :
    (chartOriginIdeal κ hσw).IsMaximal := by
  rw [← ker_chartOriginEval κ hσw]
  exact RingHom.ker_isMaximal_of_surjective (chartOriginEval κ hσw).toRingHom
    (chartOriginEval_surjective κ hσw)

/-- The chart origin `e_σ` as a point of `PrimeSpectrum (ChartQuot (schubertChartIdeal κ σ w))`. -/
noncomputable def chartOriginPrime (κ : Type u) [Field κ] {k n : ℕ}
    {σ w : Set.powersetCard (Fin n) k} (hσw : bruhatLE σ w) :
    PrimeSpectrum (ChartQuot (schubertChartIdeal κ σ w)) :=
  ⟨chartOriginIdeal κ hσw, (isMaximal_chartOriginIdeal κ hσw).isPrime⟩

@[simp]
theorem chartOriginPrime_asIdeal (κ : Type u) [Field κ] {k n : ℕ}
    {σ w : Set.powersetCard (Fin n) k} (hσw : bruhatLE σ w) :
    (chartOriginPrime κ hσw).asIdeal = chartOriginIdeal κ hσw := by
  rw [chartOriginPrime]

end OriginIdeal

/-! ### 2. Zariski Cotangent Space Dimension at the Chart Origin -/

section CotangentDimension

/-- Every single-entry replacement Plücker minor on `pluckerChartMatrix κ σ` equals a sign unit
times the corresponding chart variable `MvPolynomial.X p`. -/
theorem plucker_pluckerChartMatrix_replaceIdx (κ : Type u) [CommRing κ] {k n : ℕ}
    (σ : Set.powersetCard (Fin n) k) (p : Module.Grassmannian.PluckerChartIdx σ) :
    ∃ u : κˣ,
      TauCeti.plucker (Module.Grassmannian.pluckerChartMatrix κ σ)
          (replaceIdx σ p.1 p.2.1 p.2.2) =
        MvPolynomial.C (u : κ) * MvPolynomial.X p := by
  let s : Fin k := p.1
  let q : Fin n := p.2.1
  have hq : q ∉ (σ : Finset (Fin n)) := p.2.2
  let f : Fin k → Fin n := Function.update ⇑(Set.powersetCard.ofFinEmbEquiv.symm σ) s q
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_cases hi : i = s
    · subst hi
      by_cases hj : j = s
      · exact hj.symm
      · exfalso
        simp only [f, Function.update_self, Function.update_of_ne hj, ← idxFin_def] at hij
        exact hq (hij ▸ idxFin_mem σ j)
    · by_cases hj : j = s
      · subst hj
        exfalso
        simp only [f, Function.update_self, Function.update_of_ne hi, ← idxFin_def] at hij
        exact hq (hij.symm ▸ idxFin_mem σ i)
      · simp only [f, Function.update_of_ne hi, Function.update_of_ne hj] at hij
        exact (Set.powersetCard.ofFinEmbEquiv.symm σ).injective hij
  have hset : Set.powersetCard.ofFinEmb k (Fin n) ⟨f, hf_inj⟩ = replaceIdx σ s q hq := by
    apply Subtype.ext
    ext x
    rw [Set.powersetCard.mem_coe_iff, Set.powersetCard.mem_ofFinEmb_iff_mem_range,
      mem_replaceIdx_iff]
    constructor
    · rintro ⟨i, rfl⟩
      change f i = q ∨ f i ∈ (σ : Finset (Fin n)) ∧ f i ≠ idxFin σ s
      by_cases hi : i = s
      · subst hi; left; simp [f]
      · right
        have hfi : f i = idxFin σ i := by
          simp only [f, Function.update_of_ne hi, ← idxFin_def]
        rw [hfi]
        exact ⟨idxFin_mem σ i, fun heq ↦ hi ((idxFin_eq_idxFin_iff σ i s).mp heq)⟩
    · rintro (rfl | ⟨hxσ, hxs⟩)
      · exact ⟨s, by simp [f]⟩
      · obtain ⟨i, rfl⟩ := (mem_iff_exists_idxFin σ x).mp hxσ
        have his : i ≠ s := fun h ↦ hxs (congrArg (idxFin σ) h)
        exact ⟨i, by simp [f, Function.update_of_ne his, idxFin_def]⟩
  let ε : ℤˣ := Equiv.Perm.sign (pluckerSortingPerm hf_inj)
  have hsigned : signedPluckerVar κ f = (ε : ℤ) • MvPolynomial.X (replaceIdx σ s q hq) := by
    have hcomp := ofFinEmbEquiv_symm_comp_pluckerSortingPerm hf_inj
    rw [hset] at hcomp
    exact signedPluckerVar_eq_sign_smul_X κ hcomp.symm
  have haeval := aeval_pluckerChartMatrix_signedPluckerVar_update κ σ s p.2
  rw [show Function.update ⇑(Set.powersetCard.ofFinEmbEquiv.symm σ) s p.2.1 = f from rfl,
    hsigned, map_zsmul, MvPolynomial.aeval_X] at haeval
  have hmul : TauCeti.plucker (pluckerChartMatrix κ σ) (replaceIdx σ s q hq) =
      (ε : ℤ) • MvPolynomial.X (s, p.2) := by
    calc TauCeti.plucker (pluckerChartMatrix κ σ) (replaceIdx σ s q hq)
        = (1 : ℤ) • TauCeti.plucker (pluckerChartMatrix κ σ) (replaceIdx σ s q hq) :=
            (one_zsmul _).symm
      _ = ((ε : ℤ) * (ε : ℤ)) •
            TauCeti.plucker (pluckerChartMatrix κ σ) (replaceIdx σ s q hq) := by
            rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
      _ = (ε : ℤ) • ((ε : ℤ) •
            TauCeti.plucker (pluckerChartMatrix κ σ) (replaceIdx σ s q hq)) := mul_smul _ _ _
      _ = (ε : ℤ) • MvPolynomial.X (s, p.2) := by rw [haeval]
  refine ⟨Units.map (Int.castRingHom κ).toMonoidHom ε, ?_⟩
  rw [hmul, zsmul_eq_mul]
  change ((ε : ℤ) : MvPolynomial (Module.Grassmannian.PluckerChartIdx σ) κ) * MvPolynomial.X p =
    MvPolynomial.C ((ε : ℤ) : κ) * MvPolynomial.X p
  rw [map_intCast]

private theorem two_le_card_sdiff_of_ne_of_ne_replaceIdx {k n : ℕ}
    {σ J : Set.powersetCard (Fin n) k} (hJσ : J ≠ σ)
    (hrep : ∀ p : Module.Grassmannian.PluckerChartIdx σ,
      J ≠ replaceIdx σ p.1 p.2.1 p.2.2) :
    2 ≤ ((J : Finset (Fin n)) \ (σ : Finset (Fin n))).card := by
  by_contra hlt
  push Not at hlt
  have hle : ((J : Finset (Fin n)) \ (σ : Finset (Fin n))).card ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · have hsub : (J : Finset (Fin n)) ⊆ (σ : Finset (Fin n)) :=
      Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
    have heq : (J : Finset (Fin n)) = (σ : Finset (Fin n)) :=
      Finset.eq_of_subset_of_card_le hsub
        (by rw [Set.powersetCard.card_eq J, Set.powersetCard.card_eq σ])
    exact hJσ (Subtype.ext heq)
  · obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp h1
    have hq_mem : q ∈ (J : Finset (Fin n)) \ (σ : Finset (Fin n)) := by
      rw [hq_eq]; exact Finset.mem_singleton_self q
    have hqJ : q ∈ (J : Finset (Fin n)) := (Finset.mem_sdiff.mp hq_mem).1
    have hqσ : q ∉ (σ : Finset (Fin n)) := (Finset.mem_sdiff.mp hq_mem).2
    have hcard_other : ((σ : Finset (Fin n)) \ (J : Finset (Fin n))).card = 1 := by
      have hJcard := Finset.card_sdiff_add_card_inter (J : Finset (Fin n)) (σ : Finset (Fin n))
      have hσcard := Finset.card_sdiff_add_card_inter (σ : Finset (Fin n)) (J : Finset (Fin n))
      rw [Finset.inter_comm] at hσcard
      rw [Set.powersetCard.card_eq J] at hJcard
      rw [Set.powersetCard.card_eq σ] at hσcard
      omega
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hcard_other
    have hx_mem : x ∈ (σ : Finset (Fin n)) \ (J : Finset (Fin n)) := by
      rw [hx_eq]; exact Finset.mem_singleton_self x
    have hxσ : x ∈ (σ : Finset (Fin n)) := (Finset.mem_sdiff.mp hx_mem).1
    have hxJ : x ∉ (J : Finset (Fin n)) := (Finset.mem_sdiff.mp hx_mem).2
    obtain ⟨s, rfl⟩ := (mem_iff_exists_idxFin σ x).mp hxσ
    apply hrep (s, ⟨q, hqσ⟩)
    apply Subtype.ext
    ext y
    rw [mem_replaceIdx_iff]
    constructor
    · intro hyJ
      by_cases hyσ : y ∈ (σ : Finset (Fin n))
      · right
        exact ⟨hyσ, fun h ↦ hxJ (h ▸ hyJ)⟩
      · left
        have : y ∈ (J : Finset (Fin n)) \ (σ : Finset (Fin n)) :=
          Finset.mem_sdiff.mpr ⟨hyJ, hyσ⟩
        rw [hq_eq, Finset.mem_singleton] at this
        exact this
    · rintro (rfl | ⟨hyσ, hys⟩)
      · exact hqJ
      · by_contra hyJ
        have : y ∈ (σ : Finset (Fin n)) \ (J : Finset (Fin n)) :=
          Finset.mem_sdiff.mpr ⟨hyσ, hyJ⟩
        rw [hx_eq, Finset.mem_singleton] at this
        exact hys this

/-- Every Plücker minor on `pluckerChartMatrix κ σ` indexed by `J ≠ σ` that is not a single-entry
replacement of `σ` lies in `(polyOriginIdeal κ σ) ^ 2`. -/
theorem plucker_pluckerChartMatrix_mem_polyOriginIdeal_sq (κ : Type u) [CommRing κ] {k n : ℕ}
    {σ J : Set.powersetCard (Fin n) k} (hJσ : J ≠ σ)
    (hrep : ∀ p : Module.Grassmannian.PluckerChartIdx σ,
      J ≠ replaceIdx σ p.1 p.2.1 p.2.2) :
    TauCeti.plucker (Module.Grassmannian.pluckerChartMatrix κ σ) J ∈
      (polyOriginIdeal κ σ) ^ 2 := by
  have h2 := two_le_card_sdiff_of_ne_of_ne_replaceIdx hJσ hrep
  obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by omega) h2)
  obtain ⟨t₁, ht₁⟩ := (mem_iff_exists_idxFin J q₁).mp (Finset.mem_sdiff.mp hq₁).1
  obtain ⟨t₂, ht₂⟩ := (mem_iff_exists_idxFin J q₂).mp (Finset.mem_sdiff.mp hq₂).1
  have hq₁σ : idxFin J t₁ ∉ (σ : Finset (Fin n)) := ht₁ ▸ (Finset.mem_sdiff.mp hq₁).2
  have hq₂σ : idxFin J t₂ ∉ (σ : Finset (Fin n)) := ht₂ ▸ (Finset.mem_sdiff.mp hq₂).2
  have htne : t₁ ≠ t₂ := fun h ↦ hne (by rw [← ht₁, ← ht₂, h])
  rw [TauCeti.plucker_apply, Matrix.det_apply]
  refine Ideal.sum_mem _ fun π _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul]
  refine Ideal.mul_mem_left _ _ ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t₁)]
  have ht₂_mem : t₂ ∈ Finset.univ.erase t₁ := Finset.mem_erase.mpr ⟨htne.symm, Finset.mem_univ t₂⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase t₁) _ ht₂_mem, ← mul_assoc]
  refine Ideal.mul_mem_right _ _ ?_
  rw [pow_two]
  refine Ideal.mul_mem_mul ?_ ?_
  · simp only [Matrix.of_apply, ← idxFin_def]
    rw [pluckerChartMatrix_apply_of_notMem κ σ (π t₁) hq₁σ]
    exact X_mem_polyOriginIdeal κ σ _
  · simp only [Matrix.of_apply, ← idxFin_def]
    rw [pluckerChartMatrix_apply_of_notMem κ σ (π t₂) hq₂σ]
    exact X_mem_polyOriginIdeal κ σ _

private theorem coeff_single_mul_of_mem_polyOriginIdeal {κ : Type u} [CommRing κ] {k n : ℕ}
    {σ : Set.powersetCard (Fin n) k} (p : Module.Grassmannian.PluckerChartIdx σ)
    (r f : MvPolynomial (Module.Grassmannian.PluckerChartIdx σ) κ)
    (hf : f ∈ polyOriginIdeal κ σ) :
    (r * f).coeff (Finsupp.single p 1) =
      MvPolynomial.eval 0 r * f.coeff (Finsupp.single p 1) := by
  classical
  rw [MvPolynomial.coeff_mul]
  have hanti : Finset.antidiagonal (Finsupp.single p 1) =
      {(0, Finsupp.single p 1), (Finsupp.single p 1, 0)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro hab
      have hval : ∀ q, a q + b q = if q = p then 1 else 0 := fun q ↦ by
        have := congrArg (fun g : _ →₀ ℕ ↦ g q) hab
        simpa [Finsupp.single_apply, eq_comm] using this
      have hp := hval p
      simp only [↓reduceIte] at hp
      by_cases ha0 : a p = 0
      · left
        refine ⟨Finsupp.ext fun q ↦ ?_, Finsupp.ext fun q ↦ ?_⟩
        · by_cases hqp : q = p
          · subst hqp; simp [ha0]
          · have := hval q; simp only [hqp, ↓reduceIte, Finsupp.zero_apply] at this ⊢; omega
        · by_cases hqp : q = p
          · subst hqp; simp only [Finsupp.single_eq_same]; omega
          · have := hval q; simp only [hqp, ↓reduceIte] at this
            rw [Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hqp]; omega
      · right
        refine ⟨Finsupp.ext fun q ↦ ?_, Finsupp.ext fun q ↦ ?_⟩
        · by_cases hqp : q = p
          · subst hqp; simp only [Finsupp.single_eq_same]; omega
          · have := hval q; simp only [hqp, ↓reduceIte] at this
            rw [Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hqp]; omega
        · by_cases hqp : q = p
          · subst hqp; simp only [Finsupp.zero_apply]; omega
          · have := hval q; simp only [hqp, ↓reduceIte, Finsupp.zero_apply] at this ⊢; omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  have hne : ((0 : Module.Grassmannian.PluckerChartIdx σ →₀ ℕ), Finsupp.single p 1) ≠
      (Finsupp.single p 1, 0) := by
    intro h
    have h0 := congrArg (fun z ↦ z.1 p) h
    simp at h0
  rw [hanti, Finset.sum_pair hne]
  have hf0 : f.coeff 0 = 0 := by
    rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
    exact mem_polyOriginIdeal_iff.mp hf
  have hr0 : r.coeff 0 = MvPolynomial.eval 0 r := by
    rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
  rw [hf0, hr0, mul_zero, add_zero]

private theorem coeff_single_eq_zero_of_mem_polyOriginIdeal_sq {κ : Type u} [CommRing κ] {k n : ℕ}
    {σ : Set.powersetCard (Fin n) k} (p : Module.Grassmannian.PluckerChartIdx σ)
    {f : MvPolynomial (Module.Grassmannian.PluckerChartIdx σ) κ}
    (hf : f ∈ (polyOriginIdeal κ σ) ^ 2) :
    f.coeff (Finsupp.single p 1) = 0 := by
  rw [pow_two] at hf
  refine Submodule.mul_induction_on hf (fun a ha b hb ↦ ?_) (fun x y hx hy ↦ ?_)
  · rw [coeff_single_mul_of_mem_polyOriginIdeal p a b hb, mem_polyOriginIdeal_iff.mp ha, zero_mul]
  · simp [AddMonoidAlgebra.coeff_add, hx, hy]

private theorem monomial_mem_polyOriginIdeal_sq {κ : Type u} [CommRing κ] {k n : ℕ}
    {σ : Set.powersetCard (Fin n) k}
    (d : Module.Grassmannian.PluckerChartIdx σ →₀ ℕ) (c : κ)
    (hd0 : d ≠ 0) (hd1 : ∀ p, d ≠ Finsupp.single p 1) :
    MvPolynomial.monomial d c ∈ (polyOriginIdeal κ σ) ^ 2 := by
  have hsupp : d.support.Nonempty := Finsupp.support_nonempty_iff.mpr hd0
  obtain ⟨p₁, hp₁⟩ := hsupp
  by_cases hgt : 2 ≤ d p₁
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hgt
    rw [MvPolynomial.monomial_eq, Finsupp.prod,
      ← Finset.mul_prod_erase d.support _ hp₁, hm]
    have hX : (MvPolynomial.X p₁ : MvPolynomial (Module.Grassmannian.PluckerChartIdx σ) κ) ^ 2 ∈
        (polyOriginIdeal κ σ) ^ 2 := by
      rw [pow_two, pow_two]
      exact Ideal.mul_mem_mul (X_mem_polyOriginIdeal κ σ p₁) (X_mem_polyOriginIdeal κ σ p₁)
    have hrearr : MvPolynomial.C c *
        (MvPolynomial.X p₁ ^ (2 + m) * ∏ x ∈ d.support.erase p₁, MvPolynomial.X x ^ d x) =
        (MvPolynomial.C c *
          (MvPolynomial.X p₁ ^ m * ∏ x ∈ d.support.erase p₁, MvPolynomial.X x ^ d x)) *
          MvPolynomial.X p₁ ^ 2 := by
      rw [pow_add]; ring
    rw [hrearr]
    exact Ideal.mul_mem_left _ _ hX
  · have hp₁_eq : d p₁ = 1 := by
      have hpos : 0 < d p₁ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp₁)
      omega
    have hex₂ : ∃ p₂ ∈ d.support, p₂ ≠ p₁ := by
      by_contra hall
      push Not at hall
      apply hd1 p₁
      ext q
      by_cases hqp : q = p₁
      · subst hqp; simp [hp₁_eq]
      · rw [Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hqp]
        by_contra hq0
        exact hqp (hall q (Finsupp.mem_support_iff.mpr hq0))
    obtain ⟨p₂, hp₂, hp₂ne⟩ := hex₂
    obtain ⟨m₂, hm₂⟩ := Nat.exists_eq_succ_of_ne_zero (Finsupp.mem_support_iff.mp hp₂)
    rw [MvPolynomial.monomial_eq, Finsupp.prod, ← Finset.mul_prod_erase d.support _ hp₁,
      ← Finset.mul_prod_erase (d.support.erase p₁) _ (Finset.mem_erase.mpr ⟨hp₂ne, hp₂⟩),
      hp₁_eq, pow_one, hm₂]
    have hX : (MvPolynomial.X p₁ : MvPolynomial (Module.Grassmannian.PluckerChartIdx σ) κ) *
        MvPolynomial.X p₂ ∈ (polyOriginIdeal κ σ) ^ 2 := by
      rw [pow_two]
      exact Ideal.mul_mem_mul (X_mem_polyOriginIdeal κ σ p₁) (X_mem_polyOriginIdeal κ σ p₂)
    have hrearr : MvPolynomial.C c *
        (MvPolynomial.X p₁ * (MvPolynomial.X p₂ ^ m₂.succ *
          ∏ x ∈ (d.support.erase p₁).erase p₂, MvPolynomial.X x ^ d x)) =
        (MvPolynomial.X p₁ * MvPolynomial.X p₂) *
          (MvPolynomial.C c * (MvPolynomial.X p₂ ^ m₂ *
            ∏ x ∈ (d.support.erase p₁).erase p₂, MvPolynomial.X x ^ d x)) := by
      rw [pow_succ]; ring
    rw [hrearr]
    exact Ideal.mul_mem_right _ _ hX

private theorem sub_linear_mem_polyOriginIdeal_sq {κ : Type u} [CommRing κ] {k n : ℕ}
    {σ : Set.powersetCard (Fin n) k}
    (f : MvPolynomial (Module.Grassmannian.PluckerChartIdx σ) κ)
    (hf : f ∈ polyOriginIdeal κ σ) :
    f - ∑ p : Module.Grassmannian.PluckerChartIdx σ,
        MvPolynomial.C (f.coeff (Finsupp.single p 1)) * MvPolynomial.X p ∈
      (polyOriginIdeal κ σ) ^ 2 := by
  classical
  set g := f - ∑ p : Module.Grassmannian.PluckerChartIdx σ,
    MvPolynomial.C (f.coeff (Finsupp.single p 1)) * MvPolynomial.X p
  rw [g.as_sum]
  refine Ideal.sum_mem _ fun d hd ↦ ?_
  have hd_ne : g.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  have hd0 : d ≠ 0 := by
    rintro rfl
    apply hd_ne
    have hf0 : f.coeff 0 = 0 := by
      rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
      exact mem_polyOriginIdeal_iff.mp hf
    simp [g, hf0, MvPolynomial.coeff_X]
  have hd1 : ∀ p, d ≠ Finsupp.single p 1 := by
    intro p heq
    subst heq
    apply hd_ne
    have hsum : (∑ q : Module.Grassmannian.PluckerChartIdx σ,
          MvPolynomial.C (f.coeff (Finsupp.single q 1)) * MvPolynomial.X q).coeff
            (Finsupp.single p 1) =
        f.coeff (Finsupp.single p 1) := by
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_single p]
      · simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      · intro q _ hqp
        simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        have hne : Finsupp.single q 1 ≠ Finsupp.single p 1 := by
          intro h
          have := congrArg (fun z : _ →₀ ℕ ↦ z q) h
          simp [hqp] at this
        simp [hne]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    simp [g]
  exact monomial_mem_polyOriginIdeal_sq d (g.coeff d) hd0 hd1

private theorem coeff_single_eq_zero_of_mem_schubertChartIdeal {κ : Type u} [CommRing κ]
    {k n : ℕ} {σ w : Set.powersetCard (Fin n) k} (hσw : bruhatLE σ w)
    (p : schubertTangentPairs σ w)
    {f : MvPolynomial (Module.Grassmannian.PluckerChartIdx σ) κ}
    (hf : f ∈ schubertChartIdeal κ σ w) :
    f.coeff (Finsupp.single p.1 1) = 0 := by
  rw [schubertChartIdeal_def, chartIdealOfSet_def] at hf
  refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by
      simp [AddMonoidAlgebra.coeff_add, hx, hy])
    (fun r x hx hcx ↦ ?_) hf
  · rintro _ ⟨J, hJw, rfl⟩
    have hJσ : J ≠ σ := fun h ↦ hJw (h ▸ hσw)
    by_cases hrep : ∃ q : Module.Grassmannian.PluckerChartIdx σ,
        J = replaceIdx σ q.1 q.2.1 q.2.2
    · obtain ⟨q, rfl⟩ := hrep
      obtain ⟨u, hu⟩ := plucker_pluckerChartMatrix_replaceIdx κ σ q
      dsimp only
      rw [hu, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      have hne : Finsupp.single q 1 ≠ Finsupp.single p.1 1 := by
        intro h
        have hqp : q = p.1 := by
          by_contra hqp
          have := congrArg (fun z : _ →₀ ℕ ↦ z q) h
          simp [hqp] at this
        subst hqp
        exact hJw ((mem_schubertTangentPairs_iff σ w p.1).mp p.2)
      simp [hne]
    · push Not at hrep
      exact coeff_single_eq_zero_of_mem_polyOriginIdeal_sq p.1
        (plucker_pluckerChartMatrix_mem_polyOriginIdeal_sq κ hJσ hrep)
  · have hx0 : x ∈ polyOriginIdeal κ σ := by
      have hxI : x ∈ schubertChartIdeal κ σ w := by
        rw [schubertChartIdeal_def, chartIdealOfSet_def]; exact hx
      exact schubertChartIdeal_le_polyOriginIdeal hσw hxI
    rw [smul_eq_mul, coeff_single_mul_of_mem_polyOriginIdeal p.1 r x hx0, hcx, mul_zero]

private theorem X_mem_schubertChartIdeal_of_notMem_tangentPairs {κ : Type u} [CommRing κ]
    {k n : ℕ} {σ w : Set.powersetCard (Fin n) k}
    {p : Module.Grassmannian.PluckerChartIdx σ} (hp : p ∉ schubertTangentPairs σ w) :
    (MvPolynomial.X p : MvPolynomial (Module.Grassmannian.PluckerChartIdx σ) κ) ∈
      schubertChartIdeal κ σ w := by
  have hnot : ¬ bruhatLE (replaceIdx σ p.1 p.2.1 p.2.2) w := by
    rwa [mem_schubertTangentPairs_iff] at hp
  have hmem : TauCeti.plucker (pluckerChartMatrix κ σ) (replaceIdx σ p.1 p.2.1 p.2.2) ∈
      schubertChartIdeal κ σ w := by
    rw [schubertChartIdeal_def]
    exact plucker_mem_chartIdealOfSet κ σ hnot
  obtain ⟨u, hu⟩ := plucker_pluckerChartMatrix_replaceIdx κ σ p
  rw [hu] at hmem
  have hmul := Ideal.mul_mem_left (schubertChartIdeal κ σ w) (MvPolynomial.C (u⁻¹ : κˣ).val) hmem
  rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at hmul
  exact hmul

/-- Exact Zariski cotangent space dimension at the chart origin `e_σ ∈ X(w)`: it equals
`(schubertTangentPairs σ w).card`. -/
theorem finrank_cotangent_chartOriginIdeal (κ : Type u) [Field κ] {k n : ℕ}
    {σ w : Set.powersetCard (Fin n) k} (hσw : bruhatLE σ w) :
    Module.finrank (ChartQuot (schubertChartIdeal κ σ w) ⧸ chartOriginIdeal κ hσw)
      (chartOriginIdeal κ hσw).Cotangent = (schubertTangentPairs σ w).card := by
  classical
  let P := MvPolynomial (Module.Grassmannian.PluckerChartIdx σ) κ
  let I := schubertChartIdeal κ σ w
  let A := ChartQuot I
  let m := chartOriginIdeal κ hσw
  let e : (A ⧸ m) ≃+* κ := (chartOriginResidueEquiv κ hσw).toRingEquiv
  let T := schubertTangentPairs σ w → κ
  let _ : Module A T := Module.compHom T (chartOriginEval κ hσw).toRingHom
  have hlift_m : ∀ x : m, ∃ f ∈ polyOriginIdeal κ σ, Ideal.Quotient.mk I f = x.1 := by
    intro x
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective x.1
    refine ⟨f, ?_, hf⟩
    have hx : Ideal.Quotient.mk I f ∈ chartOriginIdeal κ hσw := hf.symm ▸ x.2
    rw [← ker_chartOriginEval κ hσw, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, chartOriginEval_mk] at hx
    exact mem_polyOriginIdeal_iff.mpr hx
  have hwell : ∀ {f₁ f₂ : P}, Ideal.Quotient.mk I f₁ = Ideal.Quotient.mk I f₂ →
      (fun p : schubertTangentPairs σ w ↦ f₁.coeff (Finsupp.single p.1 1)) =
      (fun p : schubertTangentPairs σ w ↦ f₂.coeff (Finsupp.single p.1 1)) := by
    intro f₁ f₂ heq
    ext p
    have hdiff : f₁ - f₂ ∈ I := Ideal.Quotient.eq.mp heq
    have h0 := coeff_single_eq_zero_of_mem_schubertChartIdeal hσw p hdiff
    rw [MvPolynomial.coeff_sub, sub_eq_zero] at h0
    exact h0
  let D_m : m →ₗ[A] T :=
    { toFun := fun x p ↦ (hlift_m x).choose.coeff (Finsupp.single p.1 1)
      map_add' := fun x y ↦ by
        ext p
        have hxy : Ideal.Quotient.mk I (hlift_m (x + y)).choose =
            Ideal.Quotient.mk I ((hlift_m x).choose + (hlift_m y).choose) := by
          rw [map_add, (hlift_m (x + y)).choose_spec.2, (hlift_m x).choose_spec.2,
            (hlift_m y).choose_spec.2]; rfl
        have := congrFun (hwell hxy) p
        rw [this, AddMonoidAlgebra.coeff_add]; rfl
      map_smul' := fun a x ↦ by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
        ext p
        have hax : Ideal.Quotient.mk I (hlift_m (Ideal.Quotient.mk I r • x)).choose =
            Ideal.Quotient.mk I (r * (hlift_m x).choose) := by
          rw [map_mul, (hlift_m (Ideal.Quotient.mk I r • x)).choose_spec.2,
            (hlift_m x).choose_spec.2]; rfl
        have h1 := congrFun (hwell hax) p
        rw [h1, coeff_single_mul_of_mem_polyOriginIdeal p.1 r _ (hlift_m x).choose_spec.1]
        rfl }
  have hD_m_mk : ∀ (f : P) (hf : f ∈ polyOriginIdeal κ σ) (hmem : Ideal.Quotient.mk I f ∈ m),
      D_m ⟨Ideal.Quotient.mk I f, hmem⟩ =
        fun p : schubertTangentPairs σ w ↦ f.coeff (Finsupp.single p.1 1) := by
    intro f hf hmem
    exact hwell (hlift_m ⟨Ideal.Quotient.mk I f, hmem⟩).choose_spec.2
  have hD_m_mul : ∀ x y : m, D_m (x * y) = 0 := by
    intro x y
    obtain ⟨f, hf, hfx⟩ := hlift_m x
    obtain ⟨g, hg, hgy⟩ := hlift_m y
    have hxy : (x * y : m) = ⟨Ideal.Quotient.mk I (f * g), by
        rw [map_mul, hfx, hgy]; exact (x * y).2⟩ := Subtype.ext (by
      change (x.1 : A) * y.1 = Ideal.Quotient.mk I (f * g)
      rw [map_mul, hfx, hgy])
    rw [hxy, hD_m_mk (f * g) (Ideal.mul_mem_left _ _ hg)]
    ext p
    rw [coeff_single_mul_of_mem_polyOriginIdeal p.1 f g hg, mem_polyOriginIdeal_iff.mp hf, zero_mul]
    rfl
  let φ_A : m.Cotangent →ₗ[A] T := Ideal.Cotangent.lift D_m hD_m_mul
  have hφ_toCot : ∀ (f : P) (hf : f ∈ polyOriginIdeal κ σ) (hmem : Ideal.Quotient.mk I f ∈ m),
      φ_A (m.toCotangent ⟨Ideal.Quotient.mk I f, hmem⟩) =
        fun p : schubertTangentPairs σ w ↦ f.coeff (Finsupp.single p.1 1) := by
    intro f hf hmem
    change D_m ⟨Ideal.Quotient.mk I f, hmem⟩ = _
    exact hD_m_mk f hf hmem
  let φ : m.Cotangent →ₛₗ[e.toRingHom] T :=
    { toFun := φ_A
      map_add' := φ_A.map_add
      map_smul' := fun r z ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
        change φ_A (a • z) = e (Ideal.Quotient.mk m a) • φ_A z
        rw [φ_A.map_smul]
        rfl }
  let gen : schubertTangentPairs σ w → m.Cotangent := fun p ↦
    m.toCotangent ⟨Ideal.Quotient.mk I (MvPolynomial.X p.1),
      Ideal.mem_map_of_mem _ (X_mem_polyOriginIdeal κ σ p.1)⟩
  have hφ_gen : ∀ p : schubertTangentPairs σ w,
      φ_A (gen p) = fun r : schubertTangentPairs σ w ↦
        (MvPolynomial.X p.1 : P).coeff (Finsupp.single r.1 1) := fun p ↦
    hφ_toCot (MvPolynomial.X p.1) (X_mem_polyOriginIdeal κ σ p.1) _
  let ψ : T → m.Cotangent := fun v ↦
    ∑ p : schubertTangentPairs σ w, e.symm (v p) • gen p
  have hright : Function.RightInverse ψ φ := by
    intro v
    ext q
    change φ_A (∑ p : schubertTangentPairs σ w, e.symm (v p) • gen p) q = v q
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single q]
    · have hsmul : φ_A (e.symm (v q) • gen q) = v q • φ_A (gen q) := by
        change φ (e.symm (v q) • gen q) = v q • φ (gen q)
        rw [φ.map_smulₛₗ]
        simp [e]
      rw [hsmul, Pi.smul_apply, smul_eq_mul, hφ_gen q]
      dsimp only
      rw [MvPolynomial.coeff_X]
      simp
    · intro p _ hpq
      have hsmul : φ_A (e.symm (v p) • gen p) = v p • φ_A (gen p) := by
        change φ (e.symm (v p) • gen p) = v p • φ (gen p)
        rw [φ.map_smulₛₗ]
        simp [e]
      rw [hsmul, Pi.smul_apply, smul_eq_mul, hφ_gen p]
      dsimp only
      rw [MvPolynomial.coeff_X]
      have hne : Finsupp.single p.1 1 ≠ Finsupp.single q.1 1 := by
        intro h
        have hpq' : p.1 = q.1 := by
          by_contra hne'
          have := congrArg (fun z : _ →₀ ℕ ↦ z p.1) h
          simp [hne'] at this
        exact hpq (Subtype.ext hpq')
      simp [hne]
    · intro hq; exact absurd (Finset.mem_univ q) hq
  have hleft : Function.LeftInverse ψ φ := by
    intro z
    obtain ⟨x, rfl⟩ := m.toCotangent_surjective z
    obtain ⟨f, hf, hfx⟩ := hlift_m x
    have hx_eq : x = ⟨Ideal.Quotient.mk I f, hfx ▸ x.2⟩ := Subtype.ext hfx.symm
    rw [hx_eq]
    have hrem : f - ∑ p : Module.Grassmannian.PluckerChartIdx σ,
        MvPolynomial.C (f.coeff (Finsupp.single p 1)) * MvPolynomial.X p ∈
        (polyOriginIdeal κ σ) ^ 2 :=
      sub_linear_mem_polyOriginIdeal_sq f hf
    set L := ∑ p : Module.Grassmannian.PluckerChartIdx σ,
      MvPolynomial.C (f.coeff (Finsupp.single p 1)) * MvPolynomial.X p
    have hL_mem : L ∈ polyOriginIdeal κ σ :=
      Ideal.sum_mem _ fun p _ ↦ Ideal.mul_mem_left _ _ (X_mem_polyOriginIdeal κ σ p)
    have hrem_m2 : Ideal.Quotient.mk I (f - L) ∈ m ^ 2 := by
      have hmap : Ideal.Quotient.mk I (f - L) ∈
          Ideal.map (Ideal.Quotient.mk I) ((polyOriginIdeal κ σ) ^ 2) :=
        Ideal.mem_map_of_mem _ hrem
      rwa [Ideal.map_pow] at hmap
    have hcot_eq : m.toCotangent ⟨Ideal.Quotient.mk I f, hfx ▸ x.2⟩ =
        m.toCotangent ⟨Ideal.Quotient.mk I L, Ideal.mem_map_of_mem _ hL_mem⟩ := by
      rw [← sub_eq_zero, ← map_sub]
      have hsub : (⟨Ideal.Quotient.mk I f, hfx ▸ x.2⟩ : m) -
          ⟨Ideal.Quotient.mk I L, Ideal.mem_map_of_mem _ hL_mem⟩ =
          ⟨Ideal.Quotient.mk I (f - L), by
            rw [map_sub]
            exact m.sub_mem (hfx ▸ x.2) (Ideal.mem_map_of_mem _ hL_mem)⟩ := by
        apply Subtype.ext; exact (map_sub (Ideal.Quotient.mk I) f L).symm
      rw [hsub, Ideal.toCotangent_eq_zero]
      exact hrem_m2
    have hmkL : Ideal.Quotient.mk I L =
        ∑ p : schubertTangentPairs σ w,
          Ideal.Quotient.mk I (MvPolynomial.C (f.coeff (Finsupp.single p.1 1))) *
            Ideal.Quotient.mk I (MvPolynomial.X p.1) := by
      rw [map_sum, ← Finset.sum_subset (Finset.subset_univ (schubertTangentPairs σ w))]
      · rw [← Finset.sum_attach (schubertTangentPairs σ w)]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [map_mul]
      · intro p _ hp
        rw [map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr
          (X_mem_schubertChartIdeal_of_notMem_tangentPairs hp), mul_zero]
    have hcotL : m.toCotangent ⟨Ideal.Quotient.mk I L, Ideal.mem_map_of_mem _ hL_mem⟩ =
        ∑ p : schubertTangentPairs σ w,
          e.symm (f.coeff (Finsupp.single p.1 1)) • gen p := by
      have hsub_eq : (⟨Ideal.Quotient.mk I L, Ideal.mem_map_of_mem _ hL_mem⟩ : m) =
          ∑ p : schubertTangentPairs σ w,
            Ideal.Quotient.mk I (MvPolynomial.C (f.coeff (Finsupp.single p.1 1))) •
              (⟨Ideal.Quotient.mk I (MvPolynomial.X p.1),
                Ideal.mem_map_of_mem _ (X_mem_polyOriginIdeal κ σ p.1)⟩ : m) := by
        apply Subtype.ext
        rw [Submodule.coe_sum]
        exact hmkL
      rw [hsub_eq, map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_smul]
      have he : e.symm (f.coeff (Finsupp.single p.1 1)) =
          Ideal.Quotient.mk m
            (Ideal.Quotient.mk I (MvPolynomial.C (f.coeff (Finsupp.single p.1 1)))) := by
        apply e.injective
        rw [RingEquiv.apply_symm_apply]
        symm
        change chartOriginEval κ hσw
          (Ideal.Quotient.mk I (MvPolynomial.C (f.coeff (Finsupp.single p.1 1)))) = _
        rw [chartOriginEval_mk, MvPolynomial.eval_C]
      rw [he]
      rfl
    dsimp only [ψ]
    conv_rhs => rw [hcot_eq, hcotL]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hφx : φ (m.toCotangent ⟨Ideal.Quotient.mk I f, hfx ▸ x.2⟩) p =
        f.coeff (Finsupp.single p.1 1) :=
      congrFun (hφ_toCot f hf (hfx ▸ x.2)) p
    rw [hφx]
  let equiv : m.Cotangent ≃ₗ[A ⧸ m] (schubertTangentPairs σ w → A ⧸ m) :=
    { toFun := fun z p ↦ e.symm (φ z p)
      map_add' := fun x y ↦ by ext p; rw [map_add, Pi.add_apply, map_add]; rfl
      map_smul' := fun r x ↦ by
        ext p
        rw [φ.map_smulₛₗ, Pi.smul_apply, smul_eq_mul, map_mul]
        simp [e]
      invFun := fun v ↦ ψ (fun p ↦ e (v p))
      left_inv := fun z ↦ by
        dsimp only
        have h1 : (fun p ↦ e (e.symm (φ z p))) = φ z := by ext p; simp
        rw [h1, hleft z]
      right_inv := fun v ↦ by
        ext p
        have h1 := congrFun (hright (fun q ↦ e (v q))) p
        simpa using congrArg e.symm h1 }
  have hfin := equiv.finrank_eq
  rw [hfin, Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_coe]

end CotangentDimension

end Papers.arxiv_2112_08036
