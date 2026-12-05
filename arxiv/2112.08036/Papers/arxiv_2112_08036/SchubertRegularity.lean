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
public import Papers.arxiv_2112_08036.RichardsonIdeals
public import Papers.arxiv_2112_08036.ChartIdeals
public import Papers.arxiv_2112_08036.BilleyCoskun
public import Papers.arxiv_2112_08036.SchubertCotangent
public import Papers.arxiv_2112_08036.SchubertOrigin
public import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# Singular Loci of Schubert, Opposite Schubert, and Richardson Varieties

This module completes the proof of the Lakshmibai–Weyman characterization of the singular locus of
Schubert varieties in the Grassmannian `Gr(k, n)` (Theorem 3.1 of `arXiv:2112.08036`), deduces the
dual characterization for opposite Schubert varieties `X^v` via longest-element duality, and
combines them with the global Billey–Coskun theorem (`BilleyCoskun.lean`) to obtain the explicit
union of Richardson varieties forming the singular locus of `X^v_w`.

## Main results
- `mem_schubert_regularLocus_iff`, `not_mem_schubert_regularLocus_iff`: Lakshmibai–Weyman
  Theorem 3.1 for Schubert varieties `X(w)`.
- `mem_oppSchubert_regularLocus_iff`, `not_mem_oppSchubert_regularLocus_iff`: dual singular-locus
  description for opposite Schubert varieties `X^v`.
- `mem_richardson_regularLocus_iff_singSet`, `not_mem_richardson_regularLocus_iff_singSet`:
  explicit decomposition of the singular locus of `X^v_w` as the union of `X^v_{w'}`
  (`w' ∈ schubertSingSet w`) and `X^{v'}_w` (`v' ∈ oppSchubertSingSet v`).
-/

public section

namespace Papers.arxiv_2112_08036

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct Matrix

universe u

/-! ### 1. Regularity Transfer on Affine Schubert Charts -/

section ChartTransfers

private theorem plucker_eq_det_colBlock {R : Type*} [CommRing R] {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) R) (I : Set.powersetCard (Fin n) k) :
    TauCeti.plucker M.row I = (colBlock I M).det := by
  rw [TauCeti.plucker_apply]
  congr 1; ext i j; simp [colBlock_apply]

private theorem chartMat_zero_eq_selectorMat {R : Type*} [Zero R] [One R] {k n : ℕ}
    (σ : Set.powersetCard (Fin n) k) :
    chartMat σ (0 : Module.Grassmannian.PluckerChartIdx σ → R) = selectorMat σ R := by
  classical
  ext s j
  rw [chartMat_def, selectorMat_def]
  by_cases hj : j ∉ (σ : Finset (Fin n))
  · have hne : Set.powersetCard.ofFinEmbEquiv.symm σ s ≠ j := fun h ↦ by
      rw [← idxFin_def] at h
      exact hj (h ▸ idxFin_mem σ s)
    simp [hj, hne]
  · simp [hj]

private theorem mem_regularLocus_localization_away_iff {A : Type u} [CommRing A]
    (f : A) (q : PrimeSpectrum (Localization.Away f)) :
    q ∈ TauCeti.Excellence.regularLocus (Localization.Away f) ↔
      PrimeSpectrum.comap (algebraMap A (Localization.Away f)) q ∈
        TauCeti.Excellence.regularLocus A := by
  let φ := Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away f)))
  have _ : IsOpenImmersion φ := IsOpenImmersion.of_isLocalization f
  have hpre := Set.ext_iff.mp (Scheme.Hom.preimage_regularLocus_of_isOpenImmersion φ) q
  have h1 := Set.ext_iff.mp (Scheme.regularLocus_Spec (CommRingCat.of (Localization.Away f))) q
  have h2 := Set.ext_iff.mp (Scheme.regularLocus_Spec (CommRingCat.of A))
    (PrimeSpectrum.comap (algebraMap A (Localization.Away f)) q)
  exact h1.symm.trans (hpre.symm.trans h2)

private theorem mem_regularLocus_chartQuot_eq {K : Type u} [CommRing K] {k n : ℕ}
    {I₀ : Set.powersetCard (Fin n) k}
    {J₁ J₂ : Ideal (MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K)}
    (hJ : J₁ = J₂) (q : PrimeSpectrum (ChartQuot J₁)) :
    q ∈ TauCeti.Excellence.regularLocus (ChartQuot J₁) ↔
      (hJ ▸ q) ∈ TauCeti.Excellence.regularLocus (ChartQuot J₂) := by
  subst hJ; rfl

private theorem mem_chartQuot_eq_iff {K : Type u} [CommRing K] {k n : ℕ}
    {I₀ : Set.powersetCard (Fin n) k}
    {J₁ J₂ : Ideal (MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K)}
    (hJ : J₁ = J₂) (q : PrimeSpectrum (ChartQuot J₁))
    (f : MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K) :
    Ideal.Quotient.mk J₁ f ∈ q.asIdeal ↔ Ideal.Quotient.mk J₂ f ∈ (hJ ▸ q).asIdeal := by
  subst hJ; rfl

private theorem blockTriangular_inv {κ : Type u} [Field κ] {n : ℕ}
    {b : Matrix (Fin n) (Fin n) κ} (hb : b.BlockTriangular (id : Fin n → Fin n))
    (hb_det : IsUnit b.det) :
    b⁻¹.BlockTriangular (id : Fin n → Fin n) := by
  have hdiag : ∀ i : Fin n, b i i ≠ 0 := by
    intro i hi
    have hdet0 : b.det = 0 := by
      rw [Matrix.det_of_isUpperTriangular hb]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hi
    exact hb_det.ne_zero hdet0
  have hmul : b * b⁻¹ = 1 := Matrix.mul_nonsing_inv b hb_det
  have haux : ∀ d (p q : Fin n), n - p.val ≤ d → q < p → b⁻¹ p q = 0 := by
    intro d
    induction d with
    | zero => intro p _ hp _; omega
    | succ d ih =>
      intro p q hp hqp
      have h0 : (b * b⁻¹) p q = 0 := by
        rw [hmul, Matrix.one_apply_ne (ne_of_gt hqp)]
      rw [Matrix.mul_apply] at h0
      have hterm : ∀ r : Fin n, r ≠ p → b p r * b⁻¹ r q = 0 := by
        intro r hr
        rcases lt_or_gt_of_ne hr with hrp | hpr
        · rw [hb hrp, zero_mul]
        · rw [ih r q (by omega) (lt_trans hqp hpr), mul_zero]
      rw [Finset.sum_eq_single p (fun r _ hr ↦ hterm r hr)
        (fun h ↦ absurd (Finset.mem_univ p) h)] at h0
      exact (mul_eq_zero.mp h0).resolve_left (hdiag p)
  intro p q hqp
  exact haux n p q (by omega) hqp

private noncomputable def evalChartHom {κ : Type u} [Field κ] {k n : ℕ}
    {I₀ w : Set.powersetCard (Fin n) k} {M : Matrix (Fin k) (Fin n) κ}
    (hI : schubertChartIdeal κ I₀ w ≤
      RingHom.ker (MvPolynomial.aeval (chartCoords I₀ M) :
        MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) κ →ₐ[κ] κ).toRingHom) :
    ChartQuot (schubertChartIdeal κ I₀ w) →ₐ[κ] κ :=
  Ideal.Quotient.liftₐ (schubertChartIdeal κ I₀ w)
    (MvPolynomial.aeval (chartCoords I₀ M)) (fun _ hx ↦ RingHom.mem_ker.mp (hI hx))

private noncomputable def evalChartPrime {κ : Type u} [Field κ] {k n : ℕ}
    {I₀ w : Set.powersetCard (Fin n) k} {M : Matrix (Fin k) (Fin n) κ}
    (hI : schubertChartIdeal κ I₀ w ≤
      RingHom.ker (MvPolynomial.aeval (chartCoords I₀ M) :
        MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) κ →ₐ[κ] κ).toRingHom) :
    PrimeSpectrum (ChartQuot (schubertChartIdeal κ I₀ w)) :=
  ⟨RingHom.ker (evalChartHom hI).toRingHom, RingHom.ker_isPrime _⟩

private theorem evalChartPrime_congr {κ : Type u} [Field κ] {k n : ℕ}
    {I₀ w : Set.powersetCard (Fin n) k} {M₁ M₂ : Matrix (Fin k) (Fin n) κ}
    (hM : M₁ = M₂)
    (hI₁ : schubertChartIdeal κ I₀ w ≤
      RingHom.ker (MvPolynomial.aeval (chartCoords I₀ M₁) :
        MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) κ →ₐ[κ] κ).toRingHom)
    (hI₂ : schubertChartIdeal κ I₀ w ≤
      RingHom.ker (MvPolynomial.aeval (chartCoords I₀ M₂) :
        MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) κ →ₐ[κ] κ).toRingHom) :
    evalChartPrime hI₁ = evalChartPrime hI₂ := by
  subst hM; rfl

/-- Base-change `K`-algebra equivalence
`ChartQuot (schubertChartIdeal K I₀ w) ⊗[K] κ ≃ₐ[K] ChartQuot (schubertChartIdeal κ I₀ w)`. -/
private noncomputable def chartQuotBaseChangeEquiv {K κ : Type u} [Field K] [Field κ] [Algebra K κ]
    {k n : ℕ} (I₀ w : Set.powersetCard (Fin n) k) :
    ChartQuot (schubertChartIdeal K I₀ w) ⊗[K] κ ≃ₐ[K]
      ChartQuot (schubertChartIdeal κ I₀ w) := by
  let PK := MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) K
  let Pκ := MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) κ
  let IK := schubertChartIdeal K I₀ w
  let Iκ := schubertChartIdeal κ I₀ w
  let toPκ : PK →ₐ[K] Pκ := MvPolynomial.mapAlgHom (Algebra.ofId K κ)
  have hpluck : ∀ J : Set.powersetCard (Fin n) k,
      toPκ (TauCeti.plucker (Module.Grassmannian.pluckerChartMatrix K I₀) J) =
        TauCeti.plucker (Module.Grassmannian.pluckerChartMatrix κ I₀) J := by
    intro J
    have h1 := aeval_plucker_pluckerChartMatrix (κ := K) (R := Pκ) I₀
      (fun p ↦ MvPolynomial.X p) J
    have h2 := aeval_plucker_pluckerChartMatrix (κ := κ) (R := Pκ) I₀
      (fun p ↦ MvPolynomial.X p) J
    have htoPκ_eq : toPκ = MvPolynomial.aeval (R := K) (fun p ↦ (MvPolynomial.X p : Pκ)) := by
      apply MvPolynomial.algHom_ext; intro p
      simp only [toPκ, MvPolynomial.aeval_X]
      exact MvPolynomial.map_X _ _
    have hid : MvPolynomial.aeval (R := κ) (fun p ↦ (MvPolynomial.X p : Pκ)) = AlgHom.id κ Pκ := by
      apply MvPolynomial.algHom_ext; intro p
      simp only [MvPolynomial.aeval_X]; rfl
    rw [htoPκ_eq, h1, ← h2, hid, AlgHom.id_apply]
  have hIK_le : IK ≤ RingHom.ker ((Ideal.Quotient.mkₐ K Iκ).comp toPκ).toRingHom := by
    rw [show IK = schubertChartIdeal K I₀ w from rfl, schubertChartIdeal_def K I₀ w,
      chartIdealOfSet_def, Ideal.span_le]
    rintro _ ⟨J, hJ, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AlgHom.comp_apply, hpluck J]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (by
      rw [show Iκ = schubertChartIdeal κ I₀ w from rfl, schubertChartIdeal_def κ I₀ w]
      exact plucker_mem_chartIdealOfSet κ I₀ (S := {I | ¬ bruhatLE I w}) hJ)
  let fwdL : ChartQuot IK →ₐ[K] ChartQuot Iκ :=
    Ideal.Quotient.liftₐ IK ((Ideal.Quotient.mkₐ K Iκ).comp toPκ)
      (fun _ hx ↦ RingHom.mem_ker.mp (hIK_le hx))
  let fwdR : κ →ₐ[K] ChartQuot Iκ := IsScalarTower.toAlgHom K κ (ChartQuot Iκ)
  let fwd : ChartQuot IK ⊗[K] κ →ₐ[K] ChartQuot Iκ :=
    Algebra.TensorProduct.lift fwdL fwdR (fun _ _ ↦ Commute.all _ _)
  let toTensPoly : Pκ →ₐ[K] ChartQuot IK ⊗[K] κ :=
    { MvPolynomial.eval₂Hom
        (Algebra.TensorProduct.includeRight : κ →ₐ[K] ChartQuot IK ⊗[K] κ).toRingHom
        (fun p ↦ (Ideal.Quotient.mk IK (MvPolynomial.X p) : ChartQuot IK) ⊗ₜ[K] (1 : κ)) with
      commutes' := fun c ↦ by
        change MvPolynomial.eval₂Hom
          (Algebra.TensorProduct.includeRight : κ →ₐ[K] ChartQuot IK ⊗[K] κ).toRingHom _
          (MvPolynomial.C (algebraMap K κ c)) = _
        rw [MvPolynomial.eval₂Hom_C]
        exact AlgHom.commutes (Algebra.TensorProduct.includeRight : κ →ₐ[K] ChartQuot IK ⊗[K] κ) c }
  have htoTens_C : ∀ c : κ, toTensPoly (MvPolynomial.C c) = (1 : ChartQuot IK) ⊗ₜ[K] c := by
    intro c; exact MvPolynomial.eval₂Hom_C _ _ c
  have htoTens_X : ∀ p : Module.Grassmannian.PluckerChartIdx I₀,
      toTensPoly (MvPolynomial.X p) = (Ideal.Quotient.mk IK (MvPolynomial.X p)) ⊗ₜ[K] (1 : κ) := by
    intro p; exact MvPolynomial.eval₂Hom_X' _ _ p
  have htoTens_comp : toTensPoly.comp toPκ =
      (Algebra.TensorProduct.includeLeft : ChartQuot IK →ₐ[K] ChartQuot IK ⊗[K] κ).comp
        (Ideal.Quotient.mkₐ K IK) := by
    apply MvPolynomial.algHom_ext
    intro p
    change toTensPoly (MvPolynomial.map (algebraMap K κ) (MvPolynomial.X p)) =
      (Ideal.Quotient.mk IK (MvPolynomial.X p)) ⊗ₜ[K] (1 : κ)
    rw [MvPolynomial.map_X, htoTens_X]
  have hIκ_le : Iκ ≤ RingHom.ker toTensPoly.toRingHom := by
    rw [show Iκ = schubertChartIdeal κ I₀ w from rfl, schubertChartIdeal_def κ I₀ w,
      chartIdealOfSet_def, Ideal.span_le]
    rintro _ ⟨J, hJ, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    dsimp only
    rw [← hpluck J]
    change (toTensPoly.comp toPκ) (TauCeti.plucker (Module.Grassmannian.pluckerChartMatrix K I₀) J)
      = 0
    rw [htoTens_comp, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    have hmem : TauCeti.plucker (Module.Grassmannian.pluckerChartMatrix K I₀) J ∈ IK := by
      rw [show IK = schubertChartIdeal K I₀ w from rfl, schubertChartIdeal_def K I₀ w]
      exact plucker_mem_chartIdealOfSet K I₀ (S := {I | ¬ bruhatLE I w}) hJ
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
  let bwd : ChartQuot Iκ →ₐ[K] ChartQuot IK ⊗[K] κ :=
    Ideal.Quotient.liftₐ Iκ toTensPoly (fun _ hx ↦ RingHom.mem_ker.mp (hIκ_le hx))
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply Ideal.Quotient.algHom_ext
    apply AlgHom.toRingHom_injective
    apply MvPolynomial.ringHom_ext
    · intro c
      change fwd (toTensPoly (MvPolynomial.C c)) = Ideal.Quotient.mk Iκ (MvPolynomial.C c)
      rw [htoTens_C]
      simp [fwd, fwdR]; rfl
    · intro p
      change fwd (toTensPoly (MvPolynomial.X p)) = Ideal.Quotient.mk Iκ (MvPolynomial.X p)
      rw [htoTens_X]
      change fwdL (Ideal.Quotient.mk IK (MvPolynomial.X p)) * fwdR 1 = _
      rw [map_one, mul_one]
      change Ideal.Quotient.mk Iκ (MvPolynomial.map (algebraMap K κ) (MvPolynomial.X p)) = _
      rw [MvPolynomial.map_X]
  · apply Algebra.TensorProduct.ext
    · apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext
      intro p
      change bwd (fwd ((Ideal.Quotient.mk IK (MvPolynomial.X p)) ⊗ₜ[K] (1 : κ))) =
        (Ideal.Quotient.mk IK (MvPolynomial.X p)) ⊗ₜ[K] (1 : κ)
      have h1 : fwd ((Ideal.Quotient.mk IK (MvPolynomial.X p)) ⊗ₜ[K] (1 : κ)) =
          Ideal.Quotient.mk Iκ (MvPolynomial.X p) := by
        change fwdL (Ideal.Quotient.mk IK (MvPolynomial.X p)) * fwdR 1 = _
        rw [map_one, mul_one]
        change Ideal.Quotient.mk Iκ (MvPolynomial.map (algebraMap K κ) (MvPolynomial.X p)) = _
        rw [MvPolynomial.map_X]
      rw [h1]
      exact htoTens_X p
    · apply AlgHom.ext
      intro c
      change bwd (fwd ((1 : ChartQuot IK) ⊗ₜ[K] c)) = (1 : ChartQuot IK) ⊗ₜ[K] c
      have h1 : fwd ((1 : ChartQuot IK) ⊗ₜ[K] c) = Ideal.Quotient.mk Iκ (MvPolynomial.C c) := by
        simp [fwd, fwdR]; rfl
      rw [h1]
      exact htoTens_C c

private theorem schubertChartIdeal_le_ker_baseChange {K : Type u} [Field K] {k n : ℕ}
    (I₀ w : Set.powersetCard (Fin n) k)
    (q_w : PrimeSpectrum (ChartQuot (schubertChartIdeal K I₀ w))) :
    let κ := q_w.asIdeal.ResidueField
    let φ : ChartQuot (schubertChartIdeal K I₀ w) →ₐ[K] κ :=
      IsScalarTower.toAlgHom K (ChartQuot (schubertChartIdeal K I₀ w)) κ
    let M : Matrix (Fin k) (Fin n) κ :=
      chartMat I₀ (fun p ↦ φ (Ideal.Quotient.mk (schubertChartIdeal K I₀ w) (MvPolynomial.X p)))
    schubertChartIdeal κ I₀ w ≤
      RingHom.ker (MvPolynomial.aeval (chartCoords I₀ M) :
        MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) κ →ₐ[κ] κ).toRingHom := by
  intro κ φ M
  rw [schubertChartIdeal_def κ I₀ w, chartIdealOfSet_def, Ideal.span_le]
  rintro _ ⟨J, hJ, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    aeval_plucker_pluckerChartMatrix (κ := κ) I₀ (chartCoords I₀ M) J,
    chartMat_chartCoords I₀ (colBlock_chartMat I₀ _)]
  have hK := aeval_plucker_pluckerChartMatrix (κ := K) (R := κ) I₀
    (fun p ↦ φ (Ideal.Quotient.mk (schubertChartIdeal K I₀ w) (MvPolynomial.X p))) J
  rw [← hK]
  have heq : MvPolynomial.aeval (R := K)
      (fun p ↦ φ (Ideal.Quotient.mk (schubertChartIdeal K I₀ w) (MvPolynomial.X p))) =
      φ.comp (Ideal.Quotient.mkₐ K (schubertChartIdeal K I₀ w)) := by
    apply MvPolynomial.algHom_ext; intro p; simp
  have hmem : TauCeti.plucker (Module.Grassmannian.pluckerChartMatrix K I₀) J ∈
      schubertChartIdeal K I₀ w := by
    rw [schubertChartIdeal_def K I₀ w]
    exact plucker_mem_chartIdealOfSet K I₀ (S := {I | ¬ bruhatLE I w}) hJ
  rw [heq, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]

private theorem mem_regularLocus_baseChange_chartQuot_iff
    {K : Type u} [Field K] [PerfectField K] {k n : ℕ}
    (I₀ w : Set.powersetCard (Fin n) k)
    (q_w : PrimeSpectrum (ChartQuot (schubertChartIdeal K I₀ w))) :
    q_w ∈ TauCeti.Excellence.regularLocus (ChartQuot (schubertChartIdeal K I₀ w)) ↔
      evalChartPrime (schubertChartIdeal_le_ker_baseChange I₀ w q_w) ∈
        TauCeti.Excellence.regularLocus
          (ChartQuot (schubertChartIdeal q_w.asIdeal.ResidueField I₀ w)) := by
  let κ := q_w.asIdeal.ResidueField
  let φ : ChartQuot (schubertChartIdeal K I₀ w) →ₐ[K] κ :=
    IsScalarTower.toAlgHom K (ChartQuot (schubertChartIdeal K I₀ w)) κ
  let M : Matrix (Fin k) (Fin n) κ :=
    chartMat I₀ (fun p ↦ φ (Ideal.Quotient.mk (schubertChartIdeal K I₀ w) (MvPolynomial.X p)))
  have hI := schubertChartIdeal_le_ker_baseChange I₀ w q_w
  let ev := evalChartHom hI
  let q_M := evalChartPrime hI
  have hft : Algebra.FiniteType K (ChartQuot (schubertChartIdeal K I₀ w)) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K _) Ideal.Quotient.mk_surjective
  have hbc := mem_regularLocus_ker_tensorLift_iff (K := K) (L := κ) φ
  dsimp only at hbc
  have hp_eq : PrimeSpectrum.comap φ.toRingHom ⟨⊥, Ideal.isPrime_bot⟩ = q_w := by
    apply PrimeSpectrum.ext
    change RingHom.ker (algebraMap (ChartQuot (schubertChartIdeal K I₀ w)) κ) = q_w.asIdeal
    exact Ideal.ker_algebraMap_residueField q_w.asIdeal
  rw [hp_eq] at hbc
  let e := chartQuotBaseChangeEquiv (K := K) (κ := κ) I₀ w
  have hcomap : PrimeSpectrum.comap e.toRingEquiv.toRingHom q_M =
      PrimeSpectrum.comap (Algebra.TensorProduct.lift φ (AlgHom.id K κ)
        (fun _ _ ↦ Commute.all _ _)).toRingHom ⟨⊥, Ideal.isPrime_bot⟩ := by
    apply PrimeSpectrum.ext
    have hcomp : (ev.restrictScalars K).comp e.toAlgHom =
        Algebra.TensorProduct.lift φ (AlgHom.id K κ) (fun _ _ ↦ Commute.all _ _) := by
      apply Algebra.TensorProduct.ext
      · apply Ideal.Quotient.algHom_ext
        apply MvPolynomial.algHom_ext
        intro p
        simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars', AlgEquiv.coe_toAlgHom,
          Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.lift_tmul,
          Ideal.Quotient.mkₐ_eq_mk, map_one, mul_one]
        have heX : e ((Ideal.Quotient.mk _ (MvPolynomial.X p)) ⊗ₜ[K] (1 : κ)) =
            Ideal.Quotient.mk (schubertChartIdeal κ I₀ w) (MvPolynomial.X p) := by
          change (Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap K κ) (MvPolynomial.X p))) * 1 =
            _
          rw [mul_one, MvPolynomial.map_X]
        rw [heX]
        change MvPolynomial.aeval (chartCoords I₀ M) (MvPolynomial.X p) = _
        simp [M]
      · apply AlgHom.ext
        intro c
        simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars', AlgEquiv.coe_toAlgHom,
          Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.lift_tmul,
          AlgHom.id_apply, map_one, one_mul]
        have heC : e ((1 : ChartQuot (schubertChartIdeal K I₀ w)) ⊗ₜ[K] c) =
            algebraMap κ (ChartQuot (schubertChartIdeal κ I₀ w)) c := by
          simp [e, chartQuotBaseChangeEquiv]
        rw [heC]
        exact AlgHom.commutes ev c
    ext z
    change ev (e z) = 0 ↔
      (Algebra.TensorProduct.lift φ (AlgHom.id K κ) (fun _ _ ↦ Commute.all _ _)) z = 0
    have hz := congrFun (congrArg DFunLike.coe hcomp) z
    rw [← hz]; rfl
  have hring := Set.ext_iff.mp (TauCeti.Excellence.regularLocus_ringEquiv e.toRingEquiv) q_M
  simp only [Set.mem_preimage] at hring
  have hring' : PrimeSpectrum.comap e.toRingEquiv.toRingHom q_M ∈
        TauCeti.Excellence.regularLocus (ChartQuot (schubertChartIdeal K I₀ w) ⊗[K] κ) ↔
      q_M ∈ TauCeti.Excellence.regularLocus (ChartQuot (schubertChartIdeal κ I₀ w)) := hring
  rw [hcomap] at hring'
  exact hbc.symm.trans hring'

private theorem schubertChartIdeal_le_ker_chartChange {κ : Type u} [Field κ] {k n : ℕ}
    (I₀ σ w : Set.powersetCard (Fin n) k)
    (M : Matrix (Fin k) (Fin n) κ)
    (hcolI₀ : colBlock I₀ M = 1) (hdetσ : IsUnit (colBlock σ M).det)
    (hI₀ : schubertChartIdeal κ I₀ w ≤
      RingHom.ker (MvPolynomial.aeval (chartCoords I₀ M) :
        MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) κ →ₐ[κ] κ).toRingHom) :
    schubertChartIdeal κ σ w ≤
      RingHom.ker (MvPolynomial.aeval (chartCoords σ ((colBlock σ M)⁻¹ * M)) :
        MvPolynomial (Module.Grassmannian.PluckerChartIdx σ) κ →ₐ[κ] κ).toRingHom := by
  let M' : Matrix (Fin k) (Fin n) κ := (colBlock σ M)⁻¹ * M
  have hcolσ : colBlock σ M' = 1 := by
    rw [show M' = (colBlock σ M)⁻¹ * M from rfl, colBlock_mul, Matrix.nonsing_inv_mul _ hdetσ]
  rw [schubertChartIdeal_def κ σ w, chartIdealOfSet_def, Ideal.span_le]
  rintro _ ⟨J, hJ, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    aeval_plucker_pluckerChartMatrix (κ := κ) σ (chartCoords σ M') J,
    chartMat_chartCoords σ hcolσ, show M' = (colBlock σ M)⁻¹ * M from rfl,
    plucker_mul_left_eq_det_mul]
  have hM_eq : chartMat I₀ (chartCoords I₀ M) = M := chartMat_chartCoords I₀ hcolI₀
  have hmem : TauCeti.plucker (Module.Grassmannian.pluckerChartMatrix κ I₀) J ∈
      schubertChartIdeal κ I₀ w := by
    rw [schubertChartIdeal_def κ I₀ w]; exact plucker_mem_chartIdealOfSet κ I₀ hJ
  have hJ0 : TauCeti.plucker M.row J = 0 := by
    rw [← hM_eq, ← aeval_plucker_pluckerChartMatrix (κ := κ) I₀ (chartCoords I₀ M) J]
    exact RingHom.mem_ker.mp (hI₀ hmem)
  rw [hJ0, mul_zero]

private noncomputable def chartPlucker (κ : Type u) [Field κ] {k n : ℕ}
    (I₀ σ w : Set.powersetCard (Fin n) k) : ChartQuot (schubertChartIdeal κ I₀ w) :=
  Ideal.Quotient.mk _ (TauCeti.plucker (Module.Grassmannian.pluckerChartMatrix κ I₀) σ)

private theorem isUnit_det_colBlock_chartPlucker {κ : Type u} [Field κ] {k n : ℕ}
    (I₀ σ w : Set.powersetCard (Fin n) k) :
    let A₁ := ChartQuot (schubertChartIdeal κ I₀ w)
    let d₁ : A₁ := chartPlucker κ I₀ σ w
    let coords₁ : Module.Grassmannian.PluckerChartIdx I₀ → Localization.Away d₁ :=
      fun p ↦ algebraMap A₁ (Localization.Away d₁) (Ideal.Quotient.mk _ (MvPolynomial.X p))
    IsUnit (colBlock σ (chartMat I₀ coords₁)).det := by
  intro A₁ d₁ coords₁
  let j₁ : A₁ →ₐ[κ] Localization.Away d₁ := IsScalarTower.toAlgHom κ _ _
  have haeval₁ : MvPolynomial.aeval (R := κ) coords₁ = j₁.comp (Ideal.Quotient.mkₐ κ _) := by
    apply MvPolynomial.algHom_ext; intro p
    simp only [MvPolynomial.aeval_X, AlgHom.comp_apply]
    rfl
  rw [← plucker_eq_det_colBlock, ← aeval_plucker_pluckerChartMatrix (κ := κ) I₀ coords₁ σ, haeval₁]
  exact IsLocalization.Away.algebraMap_isUnit d₁

/-- Forward `κ`-algebra homomorphism implementing chart change from the `σ`-chart to the
`I₀`-chart on `X(w)`. -/
private noncomputable def chartChangeHom {κ : Type u} [Field κ] {k n : ℕ}
    (I₀ σ w : Set.powersetCard (Fin n) k) :
    Localization.Away (chartPlucker κ σ I₀ w) →ₐ[κ] Localization.Away (chartPlucker κ I₀ σ w) := by
  let A₁ := ChartQuot (schubertChartIdeal κ I₀ w)
  let A₂ := ChartQuot (schubertChartIdeal κ σ w)
  let d₁ : A₁ := chartPlucker κ I₀ σ w
  let d₂ : A₂ := chartPlucker κ σ I₀ w
  let L₁ := Localization.Away d₁
  let j₁ : A₁ →ₐ[κ] L₁ := IsScalarTower.toAlgHom κ A₁ L₁
  let coords₁ : Module.Grassmannian.PluckerChartIdx I₀ → L₁ :=
    fun p ↦ algebraMap A₁ L₁ (Ideal.Quotient.mk _ (MvPolynomial.X p))
  have haeval₁ : MvPolynomial.aeval (R := κ) coords₁ = j₁.comp (Ideal.Quotient.mkₐ κ _) := by
    apply MvPolynomial.algHom_ext; intro p
    simp only [MvPolynomial.aeval_X, AlgHom.comp_apply]
    rfl
  have hunit₁ : IsUnit (colBlock σ (chartMat I₀ coords₁)).det :=
    isUnit_det_colBlock_chartPlucker I₀ σ w
  let N₁ : Matrix (Fin k) (Fin n) L₁ := (colBlock σ (chartMat I₀ coords₁))⁻¹ * chartMat I₀ coords₁
  have hN₁_col : colBlock σ N₁ = 1 := by
    rw [show N₁ = _ from rfl, colBlock_mul, Matrix.nonsing_inv_mul _ hunit₁]
  have hker₁ : schubertChartIdeal κ σ w ≤
      RingHom.ker (MvPolynomial.aeval (chartCoords σ N₁) :
        MvPolynomial (Module.Grassmannian.PluckerChartIdx σ) κ →ₐ[κ] L₁).toRingHom := by
    rw [schubertChartIdeal_def κ σ w, chartIdealOfSet_def, Ideal.span_le]
    rintro _ ⟨J, hJ, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      aeval_plucker_pluckerChartMatrix (κ := κ) σ (chartCoords σ N₁) J,
      chartMat_chartCoords σ hN₁_col, show N₁ = _ from rfl, plucker_mul_left_eq_det_mul]
    have hmem : TauCeti.plucker (Module.Grassmannian.pluckerChartMatrix κ I₀) J ∈
        schubertChartIdeal κ I₀ w := by
      rw [schubertChartIdeal_def κ I₀ w]; exact plucker_mem_chartIdealOfSet κ I₀ hJ
    have h0 : TauCeti.plucker (chartMat I₀ coords₁).row J = 0 := by
      rw [← aeval_plucker_pluckerChartMatrix (κ := κ) I₀ coords₁ J, haeval₁,
        AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
    rw [h0, mul_zero]
  let f₂₁ : A₂ →ₐ[κ] L₁ :=
    Ideal.Quotient.liftₐ (schubertChartIdeal κ σ w) (MvPolynomial.aeval (chartCoords σ N₁))
      (fun _ hx ↦ RingHom.mem_ker.mp (hker₁ hx))
  have hf₂₁_d₂ : IsUnit (f₂₁ d₂) := by
    change IsUnit (MvPolynomial.aeval (chartCoords σ N₁)
      (TauCeti.plucker (Module.Grassmannian.pluckerChartMatrix κ σ) I₀))
    rw [aeval_plucker_pluckerChartMatrix (κ := κ) σ (chartCoords σ N₁) I₀,
      chartMat_chartCoords σ hN₁_col, show N₁ = _ from rfl, plucker_mul_left_eq_det_mul,
      plucker_eq_det_colBlock, colBlock_chartMat, Matrix.det_one, mul_one]
    exact isUnit_det_inv_of_isUnit_det hunit₁
  exact IsLocalization.Away.liftAlgHom d₂ hf₂₁_d₂

private theorem chartChangeHom_apply_X {κ : Type u} [Field κ] {k n : ℕ}
    (I₀ σ w : Set.powersetCard (Fin n) k) (p : Module.Grassmannian.PluckerChartIdx σ) :
    let A₁ := ChartQuot (schubertChartIdeal κ I₀ w)
    let A₂ := ChartQuot (schubertChartIdeal κ σ w)
    let coords₁ : Module.Grassmannian.PluckerChartIdx I₀ →
        Localization.Away (chartPlucker κ I₀ σ w) :=
      fun r ↦ algebraMap A₁ (Localization.Away (chartPlucker κ I₀ σ w))
        (Ideal.Quotient.mk _ (MvPolynomial.X r))
    chartChangeHom (κ := κ) I₀ σ w
        (algebraMap A₂ (Localization.Away (chartPlucker κ σ I₀ w))
          (Ideal.Quotient.mk _ (MvPolynomial.X p))) =
      ((colBlock σ (chartMat I₀ coords₁))⁻¹ * chartMat I₀ coords₁) p.1 p.2.1 := by
  dsimp only [chartChangeHom]
  simp only [IsLocalization.Away.liftAlgHom, AlgHom.toRingHom_eq_coe, AlgHom.coe_mk,
    IsLocalization.Away.lift_eq, RingHom.coe_coe, Ideal.Quotient.liftₐ_apply]
  exact (MvPolynomial.aeval_X _ p).trans (chartCoords_apply σ _ p)

private theorem chartChangeHom_comp {κ : Type u} [Field κ] {k n : ℕ}
    (I₀ σ w : Set.powersetCard (Fin n) k) :
    (chartChangeHom (κ := κ) I₀ σ w).comp (chartChangeHom (κ := κ) σ I₀ w) =
      AlgHom.id κ (Localization.Away (chartPlucker κ I₀ σ w)) := by
  let A₁ := ChartQuot (schubertChartIdeal κ I₀ w)
  let A₂ := ChartQuot (schubertChartIdeal κ σ w)
  let d₁ : A₁ := chartPlucker κ I₀ σ w
  let d₂ : A₂ := chartPlucker κ σ I₀ w
  let L₁ := Localization.Away d₁
  let L₂ := Localization.Away d₂
  let j₁ : A₁ →ₐ[κ] L₁ := IsScalarTower.toAlgHom κ A₁ L₁
  let coords₁ : Module.Grassmannian.PluckerChartIdx I₀ → L₁ :=
    fun p ↦ algebraMap A₁ L₁ (Ideal.Quotient.mk _ (MvPolynomial.X p))
  let coords₂ : Module.Grassmannian.PluckerChartIdx σ → L₂ :=
    fun p ↦ algebraMap A₂ L₂ (Ideal.Quotient.mk _ (MvPolynomial.X p))
  have hunit₁ : IsUnit (colBlock σ (chartMat I₀ coords₁)).det :=
    isUnit_det_colBlock_chartPlucker I₀ σ w
  have hunit₂ : IsUnit (colBlock I₀ (chartMat σ coords₂)).det :=
    isUnit_det_colBlock_chartPlucker σ I₀ w
  let N₁ : Matrix (Fin k) (Fin n) L₁ := (colBlock σ (chartMat I₀ coords₁))⁻¹ * chartMat I₀ coords₁
  let N₂ : Matrix (Fin k) (Fin n) L₂ := (colBlock I₀ (chartMat σ coords₂))⁻¹ * chartMat σ coords₂
  have hN₁_col : colBlock σ N₁ = 1 := by
    rw [show N₁ = _ from rfl, colBlock_mul, Matrix.nonsing_inv_mul _ hunit₁]
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers d₁)
  have hc : ((chartChangeHom (κ := κ) I₀ σ w).comp (chartChangeHom (κ := κ) σ I₀ w)).comp j₁ =
      j₁ := by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro p
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    change chartChangeHom (κ := κ) I₀ σ w
      (chartChangeHom (κ := κ) σ I₀ w (algebraMap A₁ L₁ (Ideal.Quotient.mk _ (MvPolynomial.X p)))) =
      coords₁ p
    rw [chartChangeHom_apply_X (κ := κ) σ I₀ w p]
    have hmap_ch : (chartMat σ coords₂).map (chartChangeHom (κ := κ) I₀ σ w) = N₁ := by
      rw [chartMat_map_algHom]
      have hEq : (⇑(chartChangeHom (κ := κ) I₀ σ w) ∘ coords₂) = chartCoords σ N₁ := by
        ext r; rw [chartCoords_apply]; exact chartChangeHom_apply_X (κ := κ) I₀ σ w r
      rw [hEq, chartMat_chartCoords σ hN₁_col]
    have hmap_N₂ : N₂.map (chartChangeHom (κ := κ) I₀ σ w) = chartMat I₀ coords₁ := by
      rw [show N₂ = _ from rfl, matrix_map_mul_algHom,
        ← map_inv_of_algHom (chartChangeHom (κ := κ) I₀ σ w) hunit₂, ← colBlock_map, hmap_ch]
      have hcolI₀N₁ : colBlock I₀ N₁ = (colBlock σ (chartMat I₀ coords₁))⁻¹ := by
        rw [show N₁ = _ from rfl, colBlock_mul, colBlock_chartMat, Matrix.mul_one]
      rw [hcolI₀N₁, Matrix.nonsing_inv_nonsing_inv _ hunit₁, show N₁ = _ from rfl,
        ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit₁, Matrix.one_mul]
    have hentry := congrFun (congrFun hmap_N₂ p.1) p.2.1
    rw [Matrix.map_apply, chartMat_apply_notMem I₀ coords₁ p.1 p.2] at hentry
    exact hentry
  exact congrArg AlgHom.toRingHom hc

/-- Localization `κ`-algebra equivalence implementing chart change between the `I₀`-chart and the
`σ`-chart on `X(w)`. -/
private noncomputable def chartChangeAwayEquiv {κ : Type u} [Field κ] {k n : ℕ}
    (I₀ σ w : Set.powersetCard (Fin n) k) :
    Localization.Away (chartPlucker κ σ I₀ w) ≃ₐ[κ] Localization.Away (chartPlucker κ I₀ σ w) :=
  AlgEquiv.ofAlgHom (chartChangeHom I₀ σ w) (chartChangeHom σ I₀ w)
    (chartChangeHom_comp I₀ σ w) (chartChangeHom_comp σ I₀ w)

private theorem mem_regularLocus_chartChange_iff {κ : Type u} [Field κ] {k n : ℕ}
    (I₀ σ w : Set.powersetCard (Fin n) k)
    (M : Matrix (Fin k) (Fin n) κ)
    (hcolI₀ : colBlock I₀ M = 1) (hdetσ : IsUnit (colBlock σ M).det)
    (hI₀ : schubertChartIdeal κ I₀ w ≤
      RingHom.ker (MvPolynomial.aeval (chartCoords I₀ M) :
        MvPolynomial (Module.Grassmannian.PluckerChartIdx I₀) κ →ₐ[κ] κ).toRingHom)
    (hIσ : schubertChartIdeal κ σ w ≤
      RingHom.ker (MvPolynomial.aeval (chartCoords σ ((colBlock σ M)⁻¹ * M)) :
        MvPolynomial (Module.Grassmannian.PluckerChartIdx σ) κ →ₐ[κ] κ).toRingHom) :
    evalChartPrime hI₀ ∈ TauCeti.Excellence.regularLocus (ChartQuot (schubertChartIdeal κ I₀ w)) ↔
      evalChartPrime hIσ ∈
        TauCeti.Excellence.regularLocus (ChartQuot (schubertChartIdeal κ σ w)) := by
  let M' : Matrix (Fin k) (Fin n) κ := (colBlock σ M)⁻¹ * M
  let ev₁ := evalChartHom hI₀
  let ev₂ := evalChartHom hIσ
  let q₁ := evalChartPrime hI₀
  let q₂ := evalChartPrime hIσ
  let A₁ := ChartQuot (schubertChartIdeal κ I₀ w)
  let A₂ := ChartQuot (schubertChartIdeal κ σ w)
  let d₁ : A₁ := chartPlucker κ I₀ σ w
  let d₂ : A₂ := chartPlucker κ σ I₀ w
  let L₁ := Localization.Away d₁
  let L₂ := Localization.Away d₂
  let j₂ : A₂ →ₐ[κ] L₂ := IsScalarTower.toAlgHom κ A₂ L₂
  let e : L₂ ≃ₐ[κ] L₁ := chartChangeAwayEquiv I₀ σ w
  have hev₁_d₁ : IsUnit (ev₁ d₁) := by
    change IsUnit (MvPolynomial.aeval (chartCoords I₀ M)
      (TauCeti.plucker (Module.Grassmannian.pluckerChartMatrix κ I₀) σ))
    rw [aeval_plucker_pluckerChartMatrix (κ := κ) I₀ (chartCoords I₀ M) σ,
      chartMat_chartCoords I₀ hcolI₀, plucker_eq_det_colBlock]
    exact hdetσ
  have hev₂_d₂ : IsUnit (ev₂ d₂) := by
    change IsUnit (MvPolynomial.aeval (chartCoords σ M')
      (TauCeti.plucker (Module.Grassmannian.pluckerChartMatrix κ σ) I₀))
    have hcolσ : colBlock σ M' = 1 := by
      rw [show M' = (colBlock σ M)⁻¹ * M from rfl, colBlock_mul, Matrix.nonsing_inv_mul _ hdetσ]
    rw [aeval_plucker_pluckerChartMatrix (κ := κ) σ (chartCoords σ M') I₀,
      chartMat_chartCoords σ hcolσ, show M' = (colBlock σ M)⁻¹ * M from rfl,
      plucker_mul_left_eq_det_mul, plucker_eq_det_colBlock, hcolI₀, Matrix.det_one, mul_one]
    exact isUnit_det_inv_of_isUnit_det hdetσ
  let evL₁ : L₁ →ₐ[κ] κ := IsLocalization.Away.liftAlgHom d₁ hev₁_d₁
  let evL₂ : L₂ →ₐ[κ] κ := IsLocalization.Away.liftAlgHom d₂ hev₂_d₂
  let pL₁ : PrimeSpectrum L₁ := ⟨RingHom.ker evL₁.toRingHom, RingHom.ker_isPrime _⟩
  let pL₂ : PrimeSpectrum L₂ := ⟨RingHom.ker evL₂.toRingHom, RingHom.ker_isPrime _⟩
  have hcomap₁ : PrimeSpectrum.comap (algebraMap A₁ L₁) pL₁ = q₁ := by
    apply PrimeSpectrum.ext; ext a
    change evL₁ (algebraMap A₁ L₁ a) = 0 ↔ ev₁ a = 0
    rw [show evL₁ (algebraMap A₁ L₁ a) = ev₁ a from IsLocalization.Away.lift_eq d₁ hev₁_d₁ a]
  have hcomap₂ : PrimeSpectrum.comap (algebraMap A₂ L₂) pL₂ = q₂ := by
    apply PrimeSpectrum.ext; ext a
    change evL₂ (algebraMap A₂ L₂ a) = 0 ↔ ev₂ a = 0
    rw [show evL₂ (algebraMap A₂ L₂ a) = ev₂ a from IsLocalization.Away.lift_eq d₂ hev₂_d₂ a]
  have hcomp_ev : evL₁.comp e.toAlgHom = evL₂ := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers d₂)
    have hc : (evL₁.comp e.toAlgHom).comp j₂ = ev₂ := by
      apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext
      intro p
      let coords₁ : Module.Grassmannian.PluckerChartIdx I₀ → L₁ :=
        fun r ↦ algebraMap A₁ L₁ (Ideal.Quotient.mk _ (MvPolynomial.X r))
      have hunit₁ : IsUnit (colBlock σ (chartMat I₀ coords₁)).det :=
        isUnit_det_colBlock_chartPlucker I₀ σ w
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Ideal.Quotient.mkₐ_eq_mk]
      change evL₁ (chartChangeHom (κ := κ) I₀ σ w
        (algebraMap A₂ L₂ (Ideal.Quotient.mk _ (MvPolynomial.X p)))) =
        MvPolynomial.aeval (chartCoords σ M') (MvPolynomial.X p)
      rw [MvPolynomial.aeval_X, chartCoords_apply, chartChangeHom_apply_X (κ := κ) I₀ σ w p]
      have hmap_ch : (chartMat I₀ coords₁).map evL₁ = M := by
        rw [chartMat_map_algHom]
        have hEq : (⇑evL₁ ∘ coords₁) = chartCoords I₀ M := by
          ext r
          rw [chartCoords_apply]
          change evL₁ (algebraMap A₁ L₁ (Ideal.Quotient.mk _ (MvPolynomial.X r))) = M r.1 r.2.1
          rw [show evL₁ (algebraMap A₁ L₁ (Ideal.Quotient.mk _ (MvPolynomial.X r))) =
            ev₁ (Ideal.Quotient.mk _ (MvPolynomial.X r)) from
            IsLocalization.Away.lift_eq d₁ hev₁_d₁ _]
          simp [ev₁, evalChartHom]
        rw [hEq, chartMat_chartCoords I₀ hcolI₀]
      have hmap_N₁ :
          ((colBlock σ (chartMat I₀ coords₁))⁻¹ * chartMat I₀ coords₁).map evL₁ = M' := by
        rw [matrix_map_mul_algHom, ← map_inv_of_algHom evL₁ hunit₁, ← colBlock_map, hmap_ch]
      exact congrFun (congrFun hmap_N₁ p.1) p.2.1
    have h2 : evL₂.comp j₂ = ev₂ := AlgHom.ext fun a ↦ IsLocalization.Away.lift_eq d₂ hev₂_d₂ a
    rw [← h2] at hc
    exact congrArg AlgHom.toRingHom hc
  have hcomap_e : PrimeSpectrum.comap e.toRingEquiv.toRingHom pL₁ = pL₂ := by
    apply PrimeSpectrum.ext; ext x
    change evL₁ (e x) = 0 ↔ evL₂ x = 0
    rw [show evL₁ (e x) = (evL₁.comp e.toAlgHom) x from rfl, hcomp_ev]
  have h1 := mem_regularLocus_localization_away_iff d₁ pL₁
  rw [hcomap₁] at h1
  have h2 := mem_regularLocus_localization_away_iff d₂ pL₂
  rw [hcomap₂] at h2
  have h3 := Set.ext_iff.mp (TauCeti.Excellence.regularLocus_ringEquiv e.toRingEquiv) pL₁
  simp only [Set.mem_preimage] at h3
  have h3' : PrimeSpectrum.comap e.toRingEquiv.toRingHom pL₁ ∈
      TauCeti.Excellence.regularLocus L₂ ↔ pL₁ ∈ TauCeti.Excellence.regularLocus L₁ := h3
  rw [hcomap_e] at h3'
  exact h1.symm.trans (h3'.symm.trans h2)

private theorem schubertChartIdeal_le_ker_borelTranslate {κ : Type u} [Field κ] {k n : ℕ}
    {σ w : Set.powersetCard (Fin n) k} (hσw : bruhatLE σ w)
    (b : Matrix (Fin n) (Fin n) κ) (hb : b.BlockTriangular (id : Fin n → Fin n))
    (hcolM' : colBlock σ (selectorMat σ κ * bᵀ) = 1) :
    schubertChartIdeal κ σ w ≤
      RingHom.ker (MvPolynomial.aeval (chartCoords σ (selectorMat σ κ * bᵀ)) :
        MvPolynomial (Module.Grassmannian.PluckerChartIdx σ) κ →ₐ[κ] κ).toRingHom := by
  let M' : Matrix (Fin k) (Fin n) κ := selectorMat σ κ * bᵀ
  rw [schubertChartIdeal_def κ σ w, chartIdealOfSet_def, Ideal.span_le]
  rintro _ ⟨J, hJ, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    aeval_plucker_pluckerChartMatrix (κ := κ) σ (chartCoords σ M') J,
    chartMat_chartCoords σ hcolM', plucker_mul_right]
  refine Finset.sum_eq_zero fun I _ ↦ ?_
  rw [plucker_selectorMat]
  split_ifs with hIσ_eq
  · rw [hIσ_eq]
    have hnot : ¬ bruhatLE J σ := fun hle ↦ hJ (bruhatLE_trans hle hσw)
    have hlow : ∀ p q : Fin n, p < q → bᵀ p q = 0 := fun p q hpq ↦ hb hpq
    rw [det_submatrix_eq_zero_of_lowerTri_of_not_bruhatLE hlow hnot, mul_zero]
  · rw [zero_mul]

private noncomputable def borelDet (κ : Type u) [Field κ] {k n : ℕ}
    (σ w : Set.powersetCard (Fin n) k) (b : Matrix (Fin n) (Fin n) κ) :
    ChartQuot (schubertChartIdeal κ σ w) :=
  let A := ChartQuot (schubertChartIdeal κ σ w)
  let coordsA : Module.Grassmannian.PluckerChartIdx σ → A :=
    fun p ↦ Ideal.Quotient.mk (schubertChartIdeal κ σ w) (MvPolynomial.X p)
  (colBlock σ (chartMat σ coordsA * (b.map (algebraMap κ A))ᵀ)).det

private theorem isUnit_det_colBlock_borelDet {κ : Type u} [Field κ] {k n : ℕ}
    (σ w : Set.powersetCard (Fin n) k) (b : Matrix (Fin n) (Fin n) κ) :
    let A := ChartQuot (schubertChartIdeal κ σ w)
    let L := Localization.Away (borelDet κ σ w b)
    let coordsL : Module.Grassmannian.PluckerChartIdx σ → L :=
      fun p ↦ algebraMap A L (Ideal.Quotient.mk (schubertChartIdeal κ σ w) (MvPolynomial.X p))
    IsUnit (colBlock σ (chartMat σ coordsL * (b.map (algebraMap κ L))ᵀ)).det := by
  intro A L coordsL
  let j : A →ₐ[κ] L := IsScalarTower.toAlgHom κ A L
  let coordsA : Module.Grassmannian.PluckerChartIdx σ → A :=
    fun p ↦ Ideal.Quotient.mk (schubertChartIdeal κ σ w) (MvPolynomial.X p)
  have hmat : chartMat σ coordsL * (b.map (algebraMap κ L))ᵀ =
      (chartMat σ coordsA * (b.map (algebraMap κ A))ᵀ).map j := by
    rw [matrix_map_mul_algHom, chartMat_map_algHom, Matrix.transpose_map]
    congr 1
  rw [hmat, colBlock_map, ← map_det_of_algHom j]
  exact IsLocalization.Away.algebraMap_isUnit (borelDet κ σ w b)

/-- Forward `κ`-algebra homomorphism implementing right-translation by `bᵀ` (for upper
triangular `b ∈ B(κ)` with inverse `bi`, `bi * b = 1`) on the `σ`-chart of `X(w)`. -/
private noncomputable def borelTranslateHom {κ : Type u} [Field κ] {k n : ℕ}
    (σ w : Set.powersetCard (Fin n) k)
    (b bi : Matrix (Fin n) (Fin n) κ) (hb : b.BlockTriangular (id : Fin n → Fin n))
    (hb_det : IsUnit b.det) (hmul : bi * b = 1) :
    Localization.Away (borelDet κ σ w bi) →ₐ[κ] Localization.Away (borelDet κ σ w b) := by
  let A := ChartQuot (schubertChartIdeal κ σ w)
  let coordsA : Module.Grassmannian.PluckerChartIdx σ → A :=
    fun p ↦ Ideal.Quotient.mk (schubertChartIdeal κ σ w) (MvPolynomial.X p)
  let d₁ : A := borelDet κ σ w b
  let d₂ : A := borelDet κ σ w bi
  let L₁ := Localization.Away d₁
  let j₁ : A →ₐ[κ] L₁ := IsScalarTower.toAlgHom κ A L₁
  let coords₁ : Module.Grassmannian.PluckerChartIdx σ → L₁ := fun p ↦ algebraMap A L₁ (coordsA p)
  let bL₁ : Matrix (Fin n) (Fin n) L₁ := b.map (algebraMap κ L₁)
  have hbL₁_tri : bL₁.BlockTriangular (id : Fin n → Fin n) := fun i j hij ↦ by
    change (b.map (algebraMap κ L₁)) i j = 0; rw [Matrix.map_apply, hb hij, map_zero]
  have hbL₁_det : IsUnit bL₁.det := isUnit_det_map_of_algHom (Algebra.ofId κ L₁) hb_det
  have hdet₁ : IsUnit (colBlock σ (chartMat σ coords₁ * bL₁ᵀ)).det :=
    isUnit_det_colBlock_borelDet σ w b
  have hvan₁ : schubertChartIdeal κ σ w ≤
      RingHom.ker (MvPolynomial.aeval coords₁ :
        MvPolynomial (Module.Grassmannian.PluckerChartIdx σ) κ →ₐ[κ] L₁).toRingHom := by
    intro p hp
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have heq : MvPolynomial.aeval (R := κ) coords₁ =
        j₁.comp (Ideal.Quotient.mkₐ κ (schubertChartIdeal κ σ w)) := by
      apply MvPolynomial.algHom_ext; intro r
      simp only [MvPolynomial.aeval_X, AlgHom.comp_apply]; rfl
    rw [heq, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
  have hinv := isUpperTriInvariant_iff.mp (isUpperTriInvariant_schubertChartIdeal κ σ w)
  let φ₁ : Module.Grassmannian.PluckerChartIdx σ → L₁ :=
    normalizeCoords σ (chartMat σ coords₁ * bL₁ᵀ)
  have hkerφ₁ := hinv L₁ coords₁ bL₁ hvan₁ hbL₁_tri hbL₁_det hdet₁
  let f₁ : A →ₐ[κ] L₁ :=
    Ideal.Quotient.liftₐ (schubertChartIdeal κ σ w) (MvPolynomial.aeval φ₁)
      (fun _ hp ↦ RingHom.mem_ker.mp (hkerφ₁ hp))
  have hN₁_eq : chartMat σ φ₁ =
      (colBlock σ (chartMat σ coords₁ * bL₁ᵀ))⁻¹ * (chartMat σ coords₁ * bL₁ᵀ) :=
    chartMat_normalizeCoords σ hdet₁
  have hprod₁ : bL₁ᵀ * (bi.map (algebraMap κ L₁))ᵀ = 1 := by
    rw [← Matrix.transpose_mul]
    have hmulL : bi.map (Algebra.ofId κ L₁) * b.map (Algebra.ofId κ L₁) = 1 := by
      rw [← matrix_map_mul_algHom (Algebra.ofId κ L₁), hmul,
        Matrix.map_one (Algebra.ofId κ L₁) (map_zero _) (map_one _)]
    change (bi.map (Algebra.ofId κ L₁) * b.map (Algebra.ofId κ L₁))ᵀ = 1
    rw [hmulL, Matrix.transpose_one]
  have hf₁_d₂ : IsUnit (f₁ d₂) := by
    have hmap_ch : (chartMat σ coordsA).map f₁ = chartMat σ φ₁ := by
      rw [chartMat_map_algHom]
      have : (⇑f₁ ∘ coordsA) = φ₁ := by ext r; exact MvPolynomial.aeval_X φ₁ r
      rw [this]
    have hmap_bi : (bi.map (algebraMap κ A)).map f₁ = bi.map (algebraMap κ L₁) := by
      ext p q; exact AlgHom.commutes f₁ (bi p q)
    have heq : f₁ d₂ = ((colBlock σ (chartMat σ coords₁ * bL₁ᵀ))⁻¹).det := by
      dsimp only [d₂, borelDet]
      rw [map_det_of_algHom f₁, ← colBlock_map,
        matrix_map_mul_algHom, Matrix.transpose_map, hmap_ch, hmap_bi, hN₁_eq, Matrix.mul_assoc,
        Matrix.mul_assoc, hprod₁, Matrix.mul_one, colBlock_mul, colBlock_chartMat, Matrix.mul_one]
    rw [heq]
    exact isUnit_det_inv_of_isUnit_det hdet₁
  exact IsLocalization.Away.liftAlgHom d₂ hf₁_d₂

private theorem borelTranslateHom_apply_X {κ : Type u} [Field κ] {k n : ℕ}
    (σ w : Set.powersetCard (Fin n) k)
    (b bi : Matrix (Fin n) (Fin n) κ) (hb : b.BlockTriangular (id : Fin n → Fin n))
    (hb_det : IsUnit b.det) (hmul : bi * b = 1) (p : Module.Grassmannian.PluckerChartIdx σ) :
    let A := ChartQuot (schubertChartIdeal κ σ w)
    let L₁ := Localization.Away (borelDet κ σ w b)
    let coords₁ : Module.Grassmannian.PluckerChartIdx σ → L₁ :=
      fun r ↦ algebraMap A L₁ (Ideal.Quotient.mk (schubertChartIdeal κ σ w) (MvPolynomial.X r))
    borelTranslateHom σ w b bi hb hb_det hmul
        (algebraMap A (Localization.Away (borelDet κ σ w bi))
          (Ideal.Quotient.mk _ (MvPolynomial.X p))) =
      normalizeCoords σ (chartMat σ coords₁ * (b.map (algebraMap κ L₁))ᵀ) p := by
  dsimp only [borelTranslateHom]
  simp only [IsLocalization.Away.liftAlgHom, AlgHom.toRingHom_eq_coe, AlgHom.coe_mk,
    IsLocalization.Away.lift_eq, RingHom.coe_coe, Ideal.Quotient.liftₐ_apply]
  exact MvPolynomial.aeval_X _ p

private theorem borelTranslateHom_comp {κ : Type u} [Field κ] {k n : ℕ}
    (σ w : Set.powersetCard (Fin n) k)
    (b bi : Matrix (Fin n) (Fin n) κ)
    (hb : b.BlockTriangular (id : Fin n → Fin n)) (hb_det : IsUnit b.det)
    (hbi : bi.BlockTriangular (id : Fin n → Fin n)) (hbi_det : IsUnit bi.det)
    (hmul₁ : bi * b = 1) (hmul₂ : b * bi = 1) :
    (borelTranslateHom σ w b bi hb hb_det hmul₁).comp
        (borelTranslateHom σ w bi b hbi hbi_det hmul₂) =
      AlgHom.id κ (Localization.Away (borelDet κ σ w b)) := by
  let A := ChartQuot (schubertChartIdeal κ σ w)
  let d₁ : A := borelDet κ σ w b
  let d₂ : A := borelDet κ σ w bi
  let L₁ := Localization.Away d₁
  let L₂ := Localization.Away d₂
  let j₁ : A →ₐ[κ] L₁ := IsScalarTower.toAlgHom κ A L₁
  let coords₁ : Module.Grassmannian.PluckerChartIdx σ → L₁ :=
    fun r ↦ algebraMap A L₁ (Ideal.Quotient.mk (schubertChartIdeal κ σ w) (MvPolynomial.X r))
  let coords₂ : Module.Grassmannian.PluckerChartIdx σ → L₂ :=
    fun r ↦ algebraMap A L₂ (Ideal.Quotient.mk (schubertChartIdeal κ σ w) (MvPolynomial.X r))
  let bL₁ : Matrix (Fin n) (Fin n) L₁ := b.map (algebraMap κ L₁)
  let biL₂ : Matrix (Fin n) (Fin n) L₂ := bi.map (algebraMap κ L₂)
  have hdet₁ : IsUnit (colBlock σ (chartMat σ coords₁ * bL₁ᵀ)).det :=
    isUnit_det_colBlock_borelDet σ w b
  have hdet₂ : IsUnit (colBlock σ (chartMat σ coords₂ * biL₂ᵀ)).det :=
    isUnit_det_colBlock_borelDet σ w bi
  let φ₁ := normalizeCoords σ (chartMat σ coords₁ * bL₁ᵀ)
  let φ₂ := normalizeCoords σ (chartMat σ coords₂ * biL₂ᵀ)
  have hN₁_eq : chartMat σ φ₁ =
      (colBlock σ (chartMat σ coords₁ * bL₁ᵀ))⁻¹ * (chartMat σ coords₁ * bL₁ᵀ) :=
    chartMat_normalizeCoords σ hdet₁
  have hN₂_eq : chartMat σ φ₂ =
      (colBlock σ (chartMat σ coords₂ * biL₂ᵀ))⁻¹ * (chartMat σ coords₂ * biL₂ᵀ) :=
    chartMat_normalizeCoords σ hdet₂
  have hprod₁ : bL₁ᵀ * (bi.map (algebraMap κ L₁))ᵀ = 1 := by
    rw [← Matrix.transpose_mul]
    have hmulL : bi.map (Algebra.ofId κ L₁) * b.map (Algebra.ofId κ L₁) = 1 := by
      rw [← matrix_map_mul_algHom (Algebra.ofId κ L₁), hmul₁,
        Matrix.map_one (Algebra.ofId κ L₁) (map_zero _) (map_one _)]
    change (bi.map (Algebra.ofId κ L₁) * b.map (Algebra.ofId κ L₁))ᵀ = 1
    rw [hmulL, Matrix.transpose_one]
  let g₂₁ := borelTranslateHom σ w b bi hb hb_det hmul₁
  let g₁₂ := borelTranslateHom σ w bi b hbi hbi_det hmul₂
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers d₁)
  have hc : (g₂₁.comp g₁₂).comp j₁ = j₁ := by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro p
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    change g₂₁ (g₁₂ (algebraMap A L₁ (Ideal.Quotient.mk _ (MvPolynomial.X p)))) = coords₁ p
    rw [borelTranslateHom_apply_X σ w bi b hbi hbi_det hmul₂ p]
    have hmap_ch : (chartMat σ coords₂).map g₂₁ = chartMat σ φ₁ := by
      rw [chartMat_map_algHom]
      have : (⇑g₂₁ ∘ coords₂) = φ₁ := by
        ext r; exact borelTranslateHom_apply_X σ w b bi hb hb_det hmul₁ r
      rw [this]
    have hmap_bi : biL₂.map g₂₁ = bi.map (algebraMap κ L₁) := by
      ext r s; exact AlgHom.commutes g₂₁ (bi r s)
    have hmap_N₂ : (chartMat σ φ₂).map g₂₁ = chartMat σ coords₁ := by
      rw [hN₂_eq, matrix_map_mul_algHom, ← map_inv_of_algHom g₂₁ hdet₂, ← colBlock_map,
        matrix_map_mul_algHom, Matrix.transpose_map, hmap_ch, hmap_bi, hN₁_eq,
        Matrix.mul_assoc, Matrix.mul_assoc, hprod₁, Matrix.mul_one, colBlock_mul,
        colBlock_chartMat, Matrix.mul_one, Matrix.nonsing_inv_nonsing_inv _ hdet₁,
        ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet₁, Matrix.one_mul]
    have hentry := congrFun (congrFun hmap_N₂ p.1) p.2.1
    rw [Matrix.map_apply, chartMat_apply_notMem σ φ₂ p.1 p.2,
      chartMat_apply_notMem σ coords₁ p.1 p.2] at hentry
    exact hentry
  exact congrArg AlgHom.toRingHom hc

/-- Localization `κ`-algebra equivalence implementing right-translation by `bᵀ` (for upper
triangular `b ∈ B(κ)`) on the `σ`-chart of `X(w)`. -/
private noncomputable def borelTranslateAwayEquiv {κ : Type u} [Field κ] {k n : ℕ}
    (σ w : Set.powersetCard (Fin n) k)
    (b : Matrix (Fin n) (Fin n) κ) (hb : b.BlockTriangular (id : Fin n → Fin n))
    (hb_det : IsUnit b.det) :
    Localization.Away (borelDet κ σ w b⁻¹) ≃ₐ[κ] Localization.Away (borelDet κ σ w b) :=
  let hbi := blockTriangular_inv hb hb_det
  let hbi_det := isUnit_det_inv_of_isUnit_det hb_det
  let hmul₁ := Matrix.nonsing_inv_mul b hb_det
  let hmul₂ := Matrix.mul_nonsing_inv b hb_det
  AlgEquiv.ofAlgHom
    (borelTranslateHom σ w b b⁻¹ hb hb_det hmul₁)
    (borelTranslateHom σ w b⁻¹ b hbi hbi_det hmul₂)
    (borelTranslateHom_comp σ w b b⁻¹ hb hb_det hbi hbi_det hmul₁ hmul₂)
    (borelTranslateHom_comp σ w b⁻¹ b hbi hbi_det hb hb_det hmul₂ hmul₁)

private theorem mem_regularLocus_borelTranslate_iff {κ : Type u} [Field κ] {k n : ℕ}
    {σ w : Set.powersetCard (Fin n) k} (hσw : bruhatLE σ w)
    (b : Matrix (Fin n) (Fin n) κ) (hb : b.BlockTriangular (id : Fin n → Fin n))
    (hb_det : IsUnit b.det)
    (hcolM' : colBlock σ (selectorMat σ κ * bᵀ) = 1)
    (hIσ : schubertChartIdeal κ σ w ≤
      RingHom.ker (MvPolynomial.aeval (chartCoords σ (selectorMat σ κ * bᵀ)) :
        MvPolynomial (Module.Grassmannian.PluckerChartIdx σ) κ →ₐ[κ] κ).toRingHom) :
    evalChartPrime hIσ ∈ TauCeti.Excellence.regularLocus (ChartQuot (schubertChartIdeal κ σ w)) ↔
      chartOriginPrime κ hσw ∈
        TauCeti.Excellence.regularLocus (ChartQuot (schubertChartIdeal κ σ w)) := by
  let M' : Matrix (Fin k) (Fin n) κ := selectorMat σ κ * bᵀ
  let ev := evalChartHom hIσ
  let qM' := evalChartPrime hIσ
  let A := ChartQuot (schubertChartIdeal κ σ w)
  let coordsA : Module.Grassmannian.PluckerChartIdx σ → A :=
    fun p ↦ Ideal.Quotient.mk (schubertChartIdeal κ σ w) (MvPolynomial.X p)
  let bi : Matrix (Fin n) (Fin n) κ := b⁻¹
  let d₁ : A := borelDet κ σ w b
  let d₂ : A := borelDet κ σ w bi
  let L₁ := Localization.Away d₁
  let L₂ := Localization.Away d₂
  let j₂ : A →ₐ[κ] L₂ := IsScalarTower.toAlgHom κ A L₂
  let e : L₂ ≃ₐ[κ] L₁ := borelTranslateAwayEquiv σ w b hb hb_det
  let ev₀ : A →ₐ[κ] κ := chartOriginEval κ hσw
  have hev₀_ch : (chartMat σ coordsA).map ev₀ = selectorMat σ κ := by
    rw [chartMat_map_algHom]
    have h0 : (⇑ev₀ ∘ coordsA) = 0 := by
      ext r; change chartOriginEval κ hσw (Ideal.Quotient.mk _ (MvPolynomial.X r)) = 0
      rw [chartOriginEval_mk]; simp
    rw [h0, chartMat_zero_eq_selectorMat]
  have hev_ch : (chartMat σ coordsA).map ev = M' := by
    rw [chartMat_map_algHom]
    have hEq : (⇑ev ∘ coordsA) = chartCoords σ M' := by ext r; exact MvPolynomial.aeval_X _ r
    rw [hEq, chartMat_chartCoords σ hcolM']
  have hev₀_d₁ : IsUnit (ev₀ d₁) := by
    dsimp only [d₁, borelDet]
    rw [map_det_of_algHom ev₀, ← colBlock_map,
      matrix_map_mul_algHom, Matrix.transpose_map, hev₀_ch]
    have hb_ev : (b.map (algebraMap κ A)).map ev₀ = b := by
      ext r s; exact AlgHom.commutes ev₀ (b r s)
    rw [hb_ev, hcolM', Matrix.det_one]
    exact isUnit_one
  have hev_d₂ : IsUnit (ev d₂) := by
    dsimp only [d₂, borelDet]
    rw [map_det_of_algHom ev, ← colBlock_map,
      matrix_map_mul_algHom, Matrix.transpose_map, hev_ch]
    have hbi_ev : (bi.map (algebraMap κ A)).map ev = bi := by
      ext r s; exact AlgHom.commutes ev (bi r s)
    have hprod : bᵀ * biᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul b hb_det, Matrix.transpose_one]
    rw [hbi_ev, show M' = selectorMat σ κ * bᵀ from rfl, Matrix.mul_assoc, hprod, Matrix.mul_one,
      ← chartMat_zero_eq_selectorMat, colBlock_chartMat, Matrix.det_one]
    exact isUnit_one
  let evL₁ : L₁ →ₐ[κ] κ := IsLocalization.Away.liftAlgHom d₁ hev₀_d₁
  let evL₂ : L₂ →ₐ[κ] κ := IsLocalization.Away.liftAlgHom d₂ hev_d₂
  let pL₁ : PrimeSpectrum L₁ := ⟨RingHom.ker evL₁.toRingHom, RingHom.ker_isPrime _⟩
  let pL₂ : PrimeSpectrum L₂ := ⟨RingHom.ker evL₂.toRingHom, RingHom.ker_isPrime _⟩
  have hcomap₁ : PrimeSpectrum.comap (algebraMap A L₁) pL₁ = chartOriginPrime κ hσw := by
    apply PrimeSpectrum.ext; ext a
    rw [chartOriginPrime_asIdeal]
    change evL₁ (algebraMap A L₁ a) = 0 ↔ a ∈ chartOriginIdeal κ hσw
    rw [show evL₁ (algebraMap A L₁ a) = ev₀ a from IsLocalization.Away.lift_eq d₁ hev₀_d₁ a,
      ← ker_chartOriginEval κ hσw]
    rfl
  have hcomap₂ : PrimeSpectrum.comap (algebraMap A L₂) pL₂ = qM' := by
    apply PrimeSpectrum.ext; ext a
    change evL₂ (algebraMap A L₂ a) = 0 ↔ ev a = 0
    rw [show evL₂ (algebraMap A L₂ a) = ev a from IsLocalization.Away.lift_eq d₂ hev_d₂ a]
  have hcomp_ev : evL₁.comp e.toAlgHom = evL₂ := by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers d₂)
    have hc : (evL₁.comp e.toAlgHom).comp j₂ = ev := by
      apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext
      intro p
      let coords₁ : Module.Grassmannian.PluckerChartIdx σ → L₁ :=
        fun r ↦ algebraMap A L₁ (coordsA r)
      let bL₁ : Matrix (Fin n) (Fin n) L₁ := b.map (algebraMap κ L₁)
      have hdet₁ : IsUnit (colBlock σ (chartMat σ coords₁ * bL₁ᵀ)).det :=
        isUnit_det_colBlock_borelDet σ w b
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Ideal.Quotient.mkₐ_eq_mk]
      change evL₁ (borelTranslateHom σ w b b⁻¹ hb hb_det (Matrix.nonsing_inv_mul b hb_det)
        (algebraMap A L₂ (Ideal.Quotient.mk _ (MvPolynomial.X p)))) =
        MvPolynomial.aeval (chartCoords σ M') (MvPolynomial.X p)
      rw [MvPolynomial.aeval_X, chartCoords_apply,
        borelTranslateHom_apply_X σ w b b⁻¹ hb hb_det (Matrix.nonsing_inv_mul b hb_det) p]
      have hmap_ch : (chartMat σ coords₁).map evL₁ = selectorMat σ κ := by
        rw [chartMat_map_algHom]
        have h0 : (⇑evL₁ ∘ coords₁) = 0 := by
          ext r
          change evL₁ (algebraMap A L₁ (coordsA r)) = 0
          rw [show evL₁ (algebraMap A L₁ (coordsA r)) = ev₀ (coordsA r) from
            IsLocalization.Away.lift_eq d₁ hev₀_d₁ _]
          change chartOriginEval κ hσw (Ideal.Quotient.mk _ (MvPolynomial.X r)) = 0
          rw [chartOriginEval_mk]; simp
        rw [h0, chartMat_zero_eq_selectorMat]
      have hmap_b : bL₁.map evL₁ = b := by ext r s; exact AlgHom.commutes evL₁ (b r s)
      have hmap_N₁ :
          (chartMat σ (normalizeCoords σ (chartMat σ coords₁ * bL₁ᵀ))).map evL₁ = M' := by
        rw [chartMat_normalizeCoords σ hdet₁, matrix_map_mul_algHom, ← map_inv_of_algHom evL₁ hdet₁,
          ← colBlock_map, matrix_map_mul_algHom, Matrix.transpose_map, hmap_ch, hmap_b, hcolM',
          inv_one, Matrix.one_mul]
      have hentry := congrFun (congrFun hmap_N₁ p.1) p.2.1
      rw [Matrix.map_apply, chartMat_apply_notMem σ _ p.1 p.2] at hentry
      exact hentry
    have h2 : evL₂.comp j₂ = ev := AlgHom.ext fun a ↦ IsLocalization.Away.lift_eq d₂ hev_d₂ a
    rw [← h2] at hc
    exact congrArg AlgHom.toRingHom hc
  have hcomap_e : PrimeSpectrum.comap e.toRingEquiv.toRingHom pL₁ = pL₂ := by
    apply PrimeSpectrum.ext; ext x
    change evL₁ (e x) = 0 ↔ evL₂ x = 0
    rw [show evL₁ (e x) = (evL₁.comp e.toAlgHom) x from rfl, hcomp_ev]
  have h1 := mem_regularLocus_localization_away_iff d₁ pL₁
  rw [hcomap₁] at h1
  have h2 := mem_regularLocus_localization_away_iff d₂ pL₂
  rw [hcomap₂] at h2
  have h3 := Set.ext_iff.mp (TauCeti.Excellence.regularLocus_ringEquiv e.toRingEquiv) pL₁
  simp only [Set.mem_preimage] at h3
  have h3' : PrimeSpectrum.comap e.toRingEquiv.toRingHom pL₁ ∈
      TauCeti.Excellence.regularLocus L₂ ↔ pL₁ ∈ TauCeti.Excellence.regularLocus L₁ := h3
  rw [hcomap_e] at h3'
  exact h2.symm.trans (h3'.trans h1)

end ChartTransfers

/-! ### 2. Lakshmibai–Weyman Theorem 3.1 for Schubert Varieties -/

section LakshmibaiWeyman

private theorem mem_schubert_regularLocus_iff_aux {K : Type u} [Field K] [PerfectField K]
    {k n : ℕ} (hk : 0 < k) (w : Set.powersetCard (Fin n) k)
    {Jw : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)}
    (hJw_eq : Jw = pluckerIdealNat K n k ⊔ Ideal.span (MvPolynomial.X '' {I | ¬ bruhatLE I w}))
    (hJw : let _ := gradedAlgebraTorusWeightSubmodule K k n
      Jw.IsHomogeneous (torusWeightSubmodule K k n))
    (x : let _ := gradedAlgebraPluckerTotalGrading hk hJw
      Proj (pluckerTotalGrading K k n Jw)) :
    let _ := gradedAlgebraPluckerTotalGrading hk hJw
    x ∈ (Proj (pluckerTotalGrading K k n Jw)).regularLocus ↔
      ∀ w' ∈ schubertSingSet w, ∃ I : Set.powersetCard (Fin n) k,
        ¬ bruhatLE I w' ∧
        Ideal.Quotient.mk Jw (MvPolynomial.X I) ∉ x.asHomogeneousIdeal := by
  subst hJw_eq
  dsimp only
  let S : Set (Set.powersetCard (Fin n) k) := {I | ¬ bruhatLE I w}
  let _ := gradedAlgebraPluckerTotalGrading hk
    (isHomogeneous_pluckerIdealNat_sup_span_X K n k S).2
  obtain ⟨I₀, hxI₀⟩ := exists_X_notMem_proj hk
    (isHomogeneous_pluckerIdealNat_sup_span_X K n k S).2 x
  obtain ⟨q_w, hq_w⟩ := exists_chartQuot_eq_of_X_notMem hk I₀ S x hxI₀
  subst hq_w
  have hreg := mem_proj_regularLocus_iff_chartQuot hk I₀ S q_w
  dsimp only at hreg
  rw [hreg]
  have hchart_eq : chartIdealOfSet K I₀ S = schubertChartIdeal K I₀ w :=
    (schubertChartIdeal_def K I₀ w).symm
  rw [mem_regularLocus_chartQuot_eq hchart_eq q_w]
  obtain ⟨q_w', hq_w'_eq⟩ :
      ∃ q_w' : PrimeSpectrum (ChartQuot (schubertChartIdeal K I₀ w)), q_w' = hchart_eq ▸ q_w :=
    ⟨hchart_eq ▸ q_w, rfl⟩
  rw [← hq_w'_eq]
  let κ := q_w'.asIdeal.ResidueField
  let φ : ChartQuot (schubertChartIdeal K I₀ w) →ₐ[K] κ :=
    IsScalarTower.toAlgHom K (ChartQuot (schubertChartIdeal K I₀ w)) κ
  let M : Matrix (Fin k) (Fin n) κ :=
    chartMat I₀ (fun p ↦ φ (Ideal.Quotient.mk (schubertChartIdeal K I₀ w) (MvPolynomial.X p)))
  have hcolI₀ : colBlock I₀ M = 1 := colBlock_chartMat I₀ _
  have hdetI₀ : IsUnit (colBlock I₀ M).det := by rw [hcolI₀, Matrix.det_one]; exact isUnit_one
  obtain ⟨σ, g, b, hg_det, hb_tri, hb_det, hgM, hcolσ, hzeroσ⟩ := exists_reversed_rref hdetI₀
  have hpluck_mem : ∀ I : Set.powersetCard (Fin n) k,
      Ideal.Quotient.mk (pluckerIdealNat K n k ⊔ Ideal.span (MvPolynomial.X '' S))
          (MvPolynomial.X I) ∈
        (chartQuotToProj (K := K) hk I₀ S q_w).asHomogeneousIdeal ↔
      TauCeti.plucker M.row I = 0 := by
    intro I
    have hX := chartQuotToProj_X_mem_iff hk I₀ S q_w I
    dsimp only at hX
    have hker_mem : ∀ a : ChartQuot (schubertChartIdeal K I₀ w),
        a ∈ q_w'.asIdeal ↔ algebraMap (ChartQuot (schubertChartIdeal K I₀ w)) κ a = 0 :=
      fun a ↦ (SetLike.ext_iff.mp (Ideal.ker_algebraMap_residueField q_w'.asIdeal) a).symm
    rw [hX, mem_chartQuot_eq_iff hchart_eq q_w, ← hq_w'_eq, hker_mem]
    have hK := aeval_plucker_pluckerChartMatrix (κ := K) (R := κ) I₀
      (fun p ↦ φ (Ideal.Quotient.mk (schubertChartIdeal K I₀ w) (MvPolynomial.X p))) I
    have heq : MvPolynomial.aeval (R := K)
        (fun p ↦ φ (Ideal.Quotient.mk (schubertChartIdeal K I₀ w) (MvPolynomial.X p))) =
        φ.comp (Ideal.Quotient.mkₐ K (schubertChartIdeal K I₀ w)) := by
      apply MvPolynomial.algHom_ext; intro p; simp
    rw [heq] at hK
    rw [← hK]; rfl
  have hdetσ : IsUnit (colBlock σ M).det := by
    have h1 : g.det * (colBlock σ M).det = 1 := by
      rw [← Matrix.det_mul, ← colBlock_mul, hcolσ, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨g.det, by rw [mul_comm]; exact h1⟩
  have hσ_ne : TauCeti.plucker M.row σ ≠ 0 := by
    rw [plucker_eq_det_colBlock]; exact hdetσ.ne_zero
  have hvan_iff : ∀ w' : Set.powersetCard (Fin n) k,
      (∀ I : Set.powersetCard (Fin n) k, ¬ bruhatLE I w' →
        Ideal.Quotient.mk (pluckerIdealNat K n k ⊔ Ideal.span (MvPolynomial.X '' S))
          (MvPolynomial.X I) ∈
          (chartQuotToProj (K := K) hk I₀ S q_w).asHomogeneousIdeal) ↔
      bruhatLE σ w' := by
    intro w'
    constructor
    · intro h
      by_contra hnot
      exact hσ_ne ((hpluck_mem σ).mp (h σ hnot))
    · intro hle I hI
      rw [hpluck_mem I]
      have hzero' : ∀ (s : Fin k) (q : Fin n), idxFin w' s < q → (g * M) s q = 0 :=
        fun s q hq ↦ hzeroσ s q (lt_of_le_of_lt ((bruhatLE_def σ w').mp hle s) hq)
      have h0 : TauCeti.plucker (g * M).row I = 0 :=
        plucker_eq_zero_of_upper_zero_band (g * M) w' hzero' I hI
      rw [plucker_mul_left_eq_det_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left hg_det.ne_zero
  have hσw : bruhatLE σ w := (hvan_iff w).mp fun I hI ↦ by
    have hmem : MvPolynomial.X I ∈ pluckerIdealNat K n k ⊔ Ideal.span (MvPolynomial.X '' S) :=
      Ideal.mem_sup_right (Ideal.subset_span ⟨I, hI, rfl⟩)
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem]
    exact (chartQuotToProj (K := K) hk I₀ S q_w).asHomogeneousIdeal.toIdeal.zero_mem
  have hM'_eq : (colBlock σ M)⁻¹ * M = selectorMat σ κ * bᵀ := by
    have hg_eq : g = (colBlock σ M)⁻¹ := by
      have h1 : g * colBlock σ M = 1 := by rw [← colBlock_mul, hcolσ]
      calc g = g * (colBlock σ M * (colBlock σ M)⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ hdetσ, Matrix.mul_one]
        _ = (g * colBlock σ M) * (colBlock σ M)⁻¹ := (Matrix.mul_assoc _ _ _).symm
        _ = (colBlock σ M)⁻¹ := by rw [h1, Matrix.one_mul]
    rw [← hg_eq, hgM]
  have hcolM' : colBlock σ (selectorMat σ κ * bᵀ) = 1 := by rw [← hgM, hcolσ]
  have hI₀_ker := schubertChartIdeal_le_ker_baseChange I₀ w q_w'
  have hIσ_ker := schubertChartIdeal_le_ker_chartChange I₀ σ w M hcolI₀ hdetσ hI₀_ker
  have hIb_ker := schubertChartIdeal_le_ker_borelTranslate hσw b hb_tri hcolM'
  have hstep1 := mem_regularLocus_baseChange_chartQuot_iff I₀ w q_w'
  have hstep2 := mem_regularLocus_chartChange_iff I₀ σ w M hcolI₀ hdetσ hI₀_ker hIσ_ker
  have hstep3 := mem_regularLocus_borelTranslate_iff hσw b hb_tri hb_det hcolM' hIb_ker
  have hstep4 := chartOriginPrime_mem_regularLocus_iff κ hσw
  have hchain : q_w' ∈ TauCeti.Excellence.regularLocus (ChartQuot (schubertChartIdeal K I₀ w)) ↔
      ∀ w' ∈ schubertSingSet w, ¬ bruhatLE σ w' := by
    refine hstep1.trans (hstep2.trans ?_)
    rw [evalChartPrime_congr hM'_eq hIσ_ker hIb_ker]
    exact hstep3.trans hstep4
  refine hchain.trans ?_
  constructor
  · intro h w' hw'
    have hnot : ¬ ∀ I, ¬ bruhatLE I w' →
        Ideal.Quotient.mk (pluckerIdealNat K n k ⊔ Ideal.span (MvPolynomial.X '' S))
          (MvPolynomial.X I) ∈
          (chartQuotToProj (K := K) hk I₀ S q_w).asHomogeneousIdeal := by
      rw [hvan_iff w']; exact h w' hw'
    push Not at hnot
    exact hnot
  · intro h w' hw' hle
    obtain ⟨I, hI, hnotMem⟩ := h w' hw'
    exact hnotMem ((hvan_iff w').mpr hle I hI)

/-- **Lakshmibai–Weyman Theorem (Theorem 3.1 of `arXiv:2112.08036`)**:
Over a perfect field `K`, a point `x` of the Schubert variety `X(w)` in `Gr(k, n)` lies in the
regular locus `X(w).regularLocus` if and only if `x` does not lie in any singular component
`X(w')` for `w' ∈ schubertSingSet w`. -/
theorem mem_schubert_regularLocus_iff {K : Type u} [Field K] [PerfectField K]
    {k n : ℕ} (hk : 0 < k) (w : Set.powersetCard (Fin n) k)
    (x : let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_schubertIdeal K w)
      Proj (pluckerTotalGrading K k n (schubertIdeal K w))) :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_schubertIdeal K w)
    x ∈ (Proj (pluckerTotalGrading K k n (schubertIdeal K w))).regularLocus ↔
      ∀ w' ∈ schubertSingSet w, ∃ I : Set.powersetCard (Fin n) k,
        ¬ bruhatLE I w' ∧
        Ideal.Quotient.mk (schubertIdeal K w) (MvPolynomial.X I) ∉ x.asHomogeneousIdeal :=
  mem_schubert_regularLocus_iff_aux hk w (schubertIdeal_def K w) (isHomogeneous_schubertIdeal K w) x

/-- Complementary singular-locus form of Lakshmibai–Weyman Theorem 3.1: `x ∈ X(w)` is singular if
and only if `x` lies in `X(w')` for some `w' ∈ schubertSingSet w`. -/
theorem not_mem_schubert_regularLocus_iff {K : Type u} [Field K] [PerfectField K]
    {k n : ℕ} (hk : 0 < k) (w : Set.powersetCard (Fin n) k)
    (x : let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_schubertIdeal K w)
      Proj (pluckerTotalGrading K k n (schubertIdeal K w))) :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_schubertIdeal K w)
    x ∉ (Proj (pluckerTotalGrading K k n (schubertIdeal K w))).regularLocus ↔
      ∃ w' ∈ schubertSingSet w, ∀ I : Set.powersetCard (Fin n) k,
        ¬ bruhatLE I w' →
        Ideal.Quotient.mk (schubertIdeal K w) (MvPolynomial.X I) ∈ x.asHomogeneousIdeal := by
  dsimp only
  let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_schubertIdeal K w)
  have h := mem_schubert_regularLocus_iff hk w x
  dsimp only at h
  rw [h]
  push Not
  rfl

end LakshmibaiWeyman

/-! ### 3. Opposite Schubert Singular Locus via Longest-Element Duality -/

section OppositeSchubert

/-- **Dual Lakshmibai–Weyman Theorem for opposite Schubert varieties**:
Over a perfect field `K`, a point `x` of `X^v` lies in `(X^v).regularLocus` if and only if `x` does
not lie in any singular component `X^{v'}` for `v' ∈ oppSchubertSingSet v`. -/
theorem mem_oppSchubert_regularLocus_iff {K : Type u} [Field K] [PerfectField K]
    {k n : ℕ} (hk : 0 < k) (v : Set.powersetCard (Fin n) k)
    (x : let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_oppSchubertIdeal K v)
      Proj (pluckerTotalGrading K k n (oppSchubertIdeal K v))) :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_oppSchubertIdeal K v)
    x ∈ (Proj (pluckerTotalGrading K k n (oppSchubertIdeal K v))).regularLocus ↔
      ∀ v' ∈ oppSchubertSingSet v, ∃ I : Set.powersetCard (Fin n) k,
        ¬ bruhatLE v' I ∧
        Ideal.Quotient.mk (oppSchubertIdeal K v) (MvPolynomial.X I) ∉ x.asHomogeneousIdeal := by
  dsimp only
  let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_oppSchubertIdeal K v)
  let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_schubertIdeal K (dualIdx v))
  have hiso := oppSchubertProjIsoSchubert_mem_regularLocus_iff K hk v x
  dsimp only at hiso
  have hsch := mem_schubert_regularLocus_iff hk (dualIdx v)
    ((oppSchubertProjIsoSchubert K hk v).hom x)
  dsimp only at hsch
  rw [← hiso, hsch]
  constructor
  · intro h v' hv'
    have hdv' : dualIdx v' ∈ schubertSingSet (dualIdx v) := (mem_oppSchubertSingSet_iff v v').mp hv'
    have hnot : ¬ ∀ I, ¬ bruhatLE I (dualIdx v') →
        Ideal.Quotient.mk (schubertIdeal K (dualIdx v)) (MvPolynomial.X I) ∈
          ((oppSchubertProjIsoSchubert K hk v).hom x).asHomogeneousIdeal := by
      push Not; exact h (dualIdx v') hdv'
    have hvan := oppSchubertProjIsoSchubert_schubert_vanishing_iff K hk v (dualIdx v') x
    dsimp only at hvan
    rw [hvan, dualIdx_dualIdx] at hnot
    push Not at hnot
    exact hnot
  · intro h w' hw'
    have hdw' : dualIdx w' ∈ oppSchubertSingSet v := by
      rw [mem_oppSchubertSingSet_iff, dualIdx_dualIdx]; exact hw'
    have hnot : ¬ ∀ J, ¬ bruhatLE (dualIdx w') J →
        Ideal.Quotient.mk (oppSchubertIdeal K v) (MvPolynomial.X J) ∈ x.asHomogeneousIdeal := by
      push Not; exact h (dualIdx w') hdw'
    have hvan := oppSchubertProjIsoSchubert_schubert_vanishing_iff K hk v w' x
    dsimp only at hvan
    rw [← hvan] at hnot
    push Not at hnot
    exact hnot

/-- Complementary singular-locus form for opposite Schubert varieties `X^v`. -/
theorem not_mem_oppSchubert_regularLocus_iff {K : Type u} [Field K] [PerfectField K]
    {k n : ℕ} (hk : 0 < k) (v : Set.powersetCard (Fin n) k)
    (x : let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_oppSchubertIdeal K v)
      Proj (pluckerTotalGrading K k n (oppSchubertIdeal K v))) :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_oppSchubertIdeal K v)
    x ∉ (Proj (pluckerTotalGrading K k n (oppSchubertIdeal K v))).regularLocus ↔
      ∃ v' ∈ oppSchubertSingSet v, ∀ I : Set.powersetCard (Fin n) k,
        ¬ bruhatLE v' I →
        Ideal.Quotient.mk (oppSchubertIdeal K v) (MvPolynomial.X I) ∈ x.asHomogeneousIdeal := by
  dsimp only
  let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_oppSchubertIdeal K v)
  have h := mem_oppSchubert_regularLocus_iff hk v x
  dsimp only at h
  rw [h]
  push Not
  rfl

end OppositeSchubert

/-! ### 4. Explicit Richardson Singular Locus Decomposition (Theorems 3.1 & 3.4) -/

section RichardsonSingularLocus

/-- **Explicit singular locus of a Richardson variety `X^v_w`** (combining Lakshmibai–Weyman
Theorem 3.1 and Billey–Coskun Theorem 3.4):
Over a perfect field `K`, a point `x ∈ X^v_w` is singular if and only if `x` lies in `X^v_{w'}`
for some `w' ∈ schubertSingSet w` or in `X^{v'}_w` for some `v' ∈ oppSchubertSingSet v`. -/
theorem not_mem_richardson_regularLocus_iff_singSet {K : Type u} [Field K] [PerfectField K]
    {k n : ℕ} (hk : 0 < k) (v w : Set.powersetCard (Fin n) k)
    (x : let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal K v w)
      Proj (pluckerTotalGrading K k n (richardsonIdeal K v w))) :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal K v w)
    x ∉ (Proj (pluckerTotalGrading K k n (richardsonIdeal K v w))).regularLocus ↔
      (∃ w' ∈ schubertSingSet w, ∀ I : Set.powersetCard (Fin n) k,
        ¬ (bruhatLE v I ∧ bruhatLE I w') →
        Ideal.Quotient.mk (richardsonIdeal K v w) (MvPolynomial.X I) ∈ x.asHomogeneousIdeal) ∨
      (∃ v' ∈ oppSchubertSingSet v, ∀ I : Set.powersetCard (Fin n) k,
        ¬ (bruhatLE v' I ∧ bruhatLE I w) →
        Ideal.Quotient.mk (richardsonIdeal K v w) (MvPolynomial.X I) ∈ x.asHomogeneousIdeal) := by
  dsimp only
  let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal K v w)
  let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_schubertIdeal K w)
  let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_oppSchubertIdeal K v)
  have hbc := not_mem_richardson_regularLocus_iff hk v w x
  have hsch := not_mem_schubert_regularLocus_iff hk w (richardsonToSchubert K hk v w x)
  have hopp := not_mem_oppSchubert_regularLocus_iff hk v (richardsonToOppSchubert K hk v w x)
  dsimp only at hbc hsch hopp
  rw [hbc, hsch, hopp]
  have hvan_vw : ∀ I : Set.powersetCard (Fin n) k, ¬ (bruhatLE v I ∧ bruhatLE I w) →
      Ideal.Quotient.mk (richardsonIdeal K v w) (MvPolynomial.X I) ∈ x.asHomogeneousIdeal := by
    intro I hI
    have hmem : MvPolynomial.X I ∈ richardsonIdeal K v w := by
      rw [richardsonIdeal_def]
      exact Ideal.mem_sup_right (Ideal.subset_span ⟨I, hI, rfl⟩)
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem]
    exact x.asHomogeneousIdeal.toIdeal.zero_mem
  constructor
  · rintro (⟨w', hw', h⟩ | ⟨v', hv', h⟩)
    · left
      refine ⟨w', hw', fun I hI ↦ ?_⟩
      by_cases hvI : bruhatLE v I
      · exact (mem_richardsonToSchubert_iff K hk v w x (MvPolynomial.X I)).mp
          (h I (fun hIw' ↦ hI ⟨hvI, hIw'⟩))
      · exact hvan_vw I (fun h' ↦ hvI h'.1)
    · right
      refine ⟨v', hv', fun I hI ↦ ?_⟩
      by_cases hIw : bruhatLE I w
      · exact (mem_richardsonToOppSchubert_iff K hk v w x (MvPolynomial.X I)).mp
          (h I (fun hv'I ↦ hI ⟨hv'I, hIw⟩))
      · exact hvan_vw I (fun h' ↦ hIw h'.2)
  · rintro (⟨w', hw', h⟩ | ⟨v', hv', h⟩)
    · left
      refine ⟨w', hw', fun I hIw' ↦ ?_⟩
      exact (mem_richardsonToSchubert_iff K hk v w x (MvPolynomial.X I)).mpr
        (h I (fun h' ↦ hIw' h'.2))
    · right
      refine ⟨v', hv', fun I hv'I ↦ ?_⟩
      exact (mem_richardsonToOppSchubert_iff K hk v w x (MvPolynomial.X I)).mpr
        (h I (fun h' ↦ hv'I h'.1))

/-- Regular-locus form of `not_mem_richardson_regularLocus_iff_singSet`. -/
theorem mem_richardson_regularLocus_iff_singSet {K : Type u} [Field K] [PerfectField K]
    {k n : ℕ} (hk : 0 < k) (v w : Set.powersetCard (Fin n) k)
    (x : let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal K v w)
      Proj (pluckerTotalGrading K k n (richardsonIdeal K v w))) :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal K v w)
    x ∈ (Proj (pluckerTotalGrading K k n (richardsonIdeal K v w))).regularLocus ↔
      (∀ w' ∈ schubertSingSet w, ∃ I : Set.powersetCard (Fin n) k,
        ¬ (bruhatLE v I ∧ bruhatLE I w') ∧
        Ideal.Quotient.mk (richardsonIdeal K v w) (MvPolynomial.X I) ∉ x.asHomogeneousIdeal) ∧
      (∀ v' ∈ oppSchubertSingSet v, ∃ I : Set.powersetCard (Fin n) k,
        ¬ (bruhatLE v' I ∧ bruhatLE I w) ∧
        Ideal.Quotient.mk (richardsonIdeal K v w) (MvPolynomial.X I) ∉ x.asHomogeneousIdeal) := by
  dsimp only
  let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal K v w)
  have h := not_mem_richardson_regularLocus_iff_singSet hk v w x
  dsimp only at h
  constructor
  · intro hx
    constructor
    · intro w' hw'
      by_contra hnone
      exact (h.mpr (Or.inl ⟨w', hw', fun I hI ↦ by
        by_contra hnotMem
        exact hnone ⟨I, hI, hnotMem⟩⟩)) hx
    · intro v' hv'
      by_contra hnone
      exact (h.mpr (Or.inr ⟨v', hv', fun I hI ↦ by
        by_contra hnotMem
        exact hnone ⟨I, hI, hnotMem⟩⟩)) hx
  · rintro ⟨h1, h2⟩
    by_contra hnot
    rcases h.mp hnot with ⟨w', hw', hw'I⟩ | ⟨v', hv', hv'I⟩
    · obtain ⟨I, hI, hnotMem⟩ := h1 w' hw'
      exact hnotMem (hw'I I hI)
    · obtain ⟨I, hI, hnotMem⟩ := h2 v' hv'
      exact hnotMem (hv'I I hI)

end RichardsonSingularLocus

end Papers.arxiv_2112_08036
