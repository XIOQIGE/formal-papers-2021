module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew R. Linshaw, Bailin Song, "Standard
   monomials and invariant theory for arc spaces I: general linear group", arXiv:2108.06864v4,
   https://arxiv.org/abs/2108.06864, DOI: https://doi.org/10.1142/S021919972350013X. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.SingularityTheory.ArcGroup
public import Mathlib.RingTheory.MvPolynomial.DeterminantalIdeal
public import Papers.arxiv_2108_06864.DoubleTableauxDefs

/-!
# Arc Space Presentations, Localization Compatibility, and Determinantal Arc Varieties

Coordinate-ring and scheme-theoretic presentations of formal arc spaces of affine polynomial
quotients, principal Zariski localizations, and determinantal varieties under standard Lean
axioms:

1. **Power-series higher derivations, Taylor evaluation, and polynomial quotient arc spaces**:
   the normalized iterative $A$-linear higher derivation $\bar\partial^k$ on $A\llbracket t
   \rrbracket$ (`powerSeriesBPartial`), the jet-lift homomorphism
   $\tilde\phi \colon K[x_i^{(k)}] \to A\llbracket t \rrbracket$ (`jetLiftPowerSeriesHom`) and
   explicit Taylor expansion $\phi(p) = \sum_{k \ge 0} (\bar\partial^k p)(a_i^{(m)}) t^k$
   (`coeff_apply_mvPolynomial_eq_aeval_arcHigherDerivation`), polynomial quotient arc
   presentations at both the $K$-algebra and $\mathrm{Spec}\,K$-scheme levels
   (`arcAlgebraMvPolynomialQuotientEquiv`, `arcAlgebraFinQuotientEquiv`,
   `arcSchemeMvPolynomialQuotientIso`, `arcSchemeFinQuotientIso`), higher-derivation morphism
   intertwining, and closed-immersion preservation.
2. **Arc space localization compatibility**:
   identification $J_\infty(X_r) \cong J_\infty(X)_{r^{(0)}}$ for any commutative $K$-algebra $A$
   and $r \in A$ (`isLocalization_away_arcAlgebra`, `arcAlgebraLocalizationAwayEquiv`,
   `arcSchemeLocalizationAwayIso`).
3. **Determinantal variety $D_h(K)$ and its arc space $J_\infty(D_h(K))$**:
   base matrix polynomial ring $R^K = K[x^{(0)}_{ij}]$ (`BaseMatPoly`), determinantal coordinate
   ring $R^K / R^K[h]$ (`determinantalCoordRing`), determinantal variety $D_h(K)$
   (`determinantalVariety`) with closed immersion into affine matrix space and induced arc closed
   immersion, ordered-minor generation of `MvPolynomial.determinantalIdeal`, and canonical
   isomorphisms identifying the arc coordinate ring of $D_h(K)$ with
   $K[x^{(k)}_{ij}] / \mathfrak{R}[h]$ (`arcAlgebraDeterminantalEquiv`,
   `arcAlgebraDeterminantalSuccEquiv`, `gammaArcSchemeDeterminantalEquiv`,
   `arcSchemeDeterminantalIso`, `arcSchemeDeterminantalSuccIso`).

## Main declarations

- `Papers.arxiv_2108_06864.powerSeriesBPartial`,
  `Papers.arxiv_2108_06864.jetLiftPowerSeriesHom`,
  `Papers.arxiv_2108_06864.coeff_apply_mvPolynomial_eq_aeval_arcHigherDerivation`,
  `Papers.arxiv_2108_06864.span_le_ker_powerSeriesHom_iff`
- `Papers.arxiv_2108_06864.arcQuotientRelIdeal`,
  `Papers.arxiv_2108_06864.arcAlgebraMvPolynomialQuotientEquiv`,
  `Papers.arxiv_2108_06864.arcAlgebraFinQuotientEquiv`,
  `Papers.arxiv_2108_06864.arcSchemeMvPolynomialQuotientIso`,
  `Papers.arxiv_2108_06864.arcSchemeFinQuotientIso`
- `Papers.arxiv_2108_06864.isLocalization_away_arcAlgebra`,
  `Papers.arxiv_2108_06864.arcAlgebraLocalizationAwayEquiv`,
  `Papers.arxiv_2108_06864.arcSchemeLocalizationAwayIso`
- `Papers.arxiv_2108_06864.BaseMatPoly`, `Papers.arxiv_2108_06864.determinantalCoordRing`,
  `Papers.arxiv_2108_06864.determinantalVariety`,
  `Papers.arxiv_2108_06864.determinantalVarietyImmersion`,
  `Papers.arxiv_2108_06864.determinantalIdeal_eq_span_orderedMinors`
- `Papers.arxiv_2108_06864.arcAlgebraBaseMatPolyEquiv`,
  `Papers.arxiv_2108_06864.arcAlgebraDeterminantalEquiv`,
  `Papers.arxiv_2108_06864.arcAlgebraDeterminantalSuccEquiv`,
  `Papers.arxiv_2108_06864.gammaArcSchemeDeterminantalEquiv`,
  `Papers.arxiv_2108_06864.arcSchemeDeterminantalIso`,
  `Papers.arxiv_2108_06864.arcSchemeDeterminantalSuccIso`

## Source correspondence

- Andrew R. Linshaw and Bailin Song, *Standard monomials and invariant theory for arc spaces I:
  general linear group*, `arXiv:2108.06864v4` (*Commun. Contemp. Math.* **26** (2024), Paper
  No. 2350013):
  - Section 4 ("Arc spaces", Proposition 4.1 and its proof, closed immersions, and morphism
    functoriality): `powerSeriesBPartial`, `jetLiftPowerSeriesHom`,
    `coeff_apply_mvPolynomial_eq_aeval_arcHigherDerivation`, `span_le_ker_powerSeriesHom_iff`,
    `arcAlgebraMvPolynomialQuotientEquiv`, `arcAlgebraFinQuotientEquiv`,
    `arcSchemeMvPolynomialQuotientIso`, `arcSchemeFinQuotientIso`,
    `arcAlgebraMap_arcGen_eq_canonicalHigherDerivation`,
    `arcAlgebraMap_intertwines_canonicalHigherDerivation`,
    `isClosedImmersion_arcSchemeSpecMap_of_surjective`.
  - Section 4 ("Invariant theory for $J_\infty(\mathrm{GL}_h(K))$", proof of Lemma 4.4,
    $J_\infty(X_\Delta) \cong J_\infty(X)_\Delta$): `isLocalization_away_arcAlgebra`,
    `arcAlgebraLocalizationAwayEquiv`, `arcSchemeLocalizationAwayIso`.
  - Section 1 and Section 4 ("Arc space of the determinantal variety", $R^K$, $R^K[h]$,
    $D_h(K)$, $J_\infty(D_h(K))$, $\mathfrak{R}^K_{h-1}$): `BaseMatPoly`, `determinantalCoordRing`,
    `determinantalVariety`, `determinantalVarietyImmersion`,
    `determinantalVarietyArcImmersion`, `determinantalIdeal_eq_span_orderedMinors`,
    `arcAlgebraBaseMatPolyEquiv`, `arcAlgebraDeterminantalEquiv`,
    `arcAlgebraDeterminantalSuccEquiv`, `arcAlgebraDeterminantalPosEquiv`,
    `gammaArcSchemeDeterminantalEquiv`, `gammaArcSchemeDeterminantalSuccEquiv`,
    `arcSchemeDeterminantalIso`, `arcSchemeDeterminantalSuccIso`.
-/

public section

namespace Papers.arxiv_2108_06864

open AlgebraicGeometry CategoryTheory Opposite
open scoped Matrix AlgebraicGeometry.Scheme.JetScheme

universe u

/-! ### 1. Power-series Taylor expansion and polynomial quotient arc presentations -/

section QuotientArcPresentation

/-- Normalized $A$-linear Hasse–Schmidt higher derivation $\bar\partial = (\bar\partial^k)$ on
$A\llbracket t \rrbracket$ characterized by $\bar\partial^k(t^n) = \binom{n}{k} t^{n-k}$. -/
noncomputable def powerSeriesBPartial (A : Type*) [CommRing A] :
    Algebra.HigherDerivation A (PowerSeries A) where
  toFun k :=
    { toFun g := PowerSeries.mk fun m ↦
        PowerSeries.coeff k (PowerSeries.coeff m
          (Algebra.ArcAlgebra.powerSeriesTaylorShift A A g))
      map_add' g h := PowerSeries.ext fun m ↦ by simp
      map_smul' c g := PowerSeries.ext fun m ↦ by simp }
  map_one' k := PowerSeries.ext fun m ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk, map_one]
    rcases m with _ | m <;> rcases k with _ | k <;> simp [PowerSeries.coeff_one]
  leibniz' k g h := PowerSeries.ext fun m ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk, map_mul,
      PowerSeries.coeff_mul, map_sum]
    exact Finset.sum_comm

/-- Coefficient formula for `powerSeriesBPartial` on $A\llbracket t \rrbracket$. -/
@[simp, grind =]
theorem coeff_powerSeriesBPartial {A : Type*} [CommRing A] (k m : ℕ) (g : PowerSeries A) :
    PowerSeries.coeff m (powerSeriesBPartial A k g) =
      (m + k).choose k • PowerSeries.coeff (m + k) g := by
  simp [powerSeriesBPartial]

/-- Action of `powerSeriesBPartial` on monomials $t^n$:
$\bar\partial^k(t^n) = \binom{n}{k} t^{n-k}$. -/
@[simp, grind =]
theorem powerSeriesBPartial_X_pow (A : Type*) [CommRing A] (k n : ℕ) :
    powerSeriesBPartial A k ((PowerSeries.X : PowerSeries A) ^ n) =
      n.choose k • (PowerSeries.X : PowerSeries A) ^ (n - k) := by
  ext m
  rw [coeff_powerSeriesBPartial, map_nsmul, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
  by_cases hmk : m + k = n
  · subst hmk; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmk, smul_zero]
    by_cases hkn : k ≤ n
    · rw [ite_eq_right_iff.mpr fun hm ↦ absurd (by omega : m + k = n) hmk, smul_zero]
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkn), zero_smul]

/-- Evaluating $\bar\partial^k g(t)$ at $t = 0$ recovers the $t^k$-coefficient of $g(t)$. -/
@[simp, grind =]
theorem constantCoeff_powerSeriesBPartial {A : Type*} [CommRing A] (k : ℕ) (g : PowerSeries A) :
    PowerSeries.constantCoeff (powerSeriesBPartial A k g) = PowerSeries.coeff k g := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_powerSeriesBPartial, zero_add,
    Nat.choose_self, one_smul]

/-- `powerSeriesBPartial A` is normalized ($\bar\partial^0 = \mathrm{id}$). -/
theorem isNormalized_powerSeriesBPartial (A : Type*) [CommRing A] :
    (powerSeriesBPartial A).IsNormalized := by
  rw [Algebra.HigherDerivation.isNormalized_iff]
  refine LinearMap.ext fun g ↦ PowerSeries.ext fun m ↦ ?_
  simp

private lemma choose_mul_choose_powerSeries (m i j : ℕ) :
    (m + i).choose i * (m + i + j).choose j = (i + j).choose i * (m + (i + j)).choose (i + j) := by
  have h := Nat.choose_mul (n := m + (i + j)) (k := i + j) (s := j) (Nat.le_add_left j i)
  have h1 : m + (i + j) - j = m + i := by omega
  have h2 : i + j - j = i := by omega
  rw [h1, h2] at h
  rw [show m + i + j = m + (i + j) by omega, mul_comm ((m + i).choose i), ← h,
    Nat.choose_symm_add (a := i) (b := j), mul_comm]

/-- `powerSeriesBPartial A` is iterative:
$\bar\partial^i(\bar\partial^j g) = \binom{i+j}{i} \bar\partial^{i+j} g$. -/
theorem isIterative_powerSeriesBPartial (A : Type*) [CommRing A] :
    (powerSeriesBPartial A).IsIterative := by
  rw [Algebra.HigherDerivation.isIterative_iff]
  intro i j g
  ext m
  rw [coeff_powerSeriesBPartial, coeff_powerSeriesBPartial, map_nsmul, coeff_powerSeriesBPartial,
    smul_smul, choose_mul_choose_powerSeries m i j, mul_smul, Nat.add_assoc]

/-- Scalar restriction of `powerSeriesBPartial A` to a base commutative ring $K$. -/
noncomputable def powerSeriesBPartialOver (K A : Type*) [CommRing K] [CommRing A] [Algebra K A] :
    Algebra.HigherDerivation K (PowerSeries A) where
  toFun k := (powerSeriesBPartial A k).restrictScalars K
  map_one' k := (powerSeriesBPartial A).apply_one k
  leibniz' k g h := (powerSeriesBPartial A).apply_mul k g h

@[simp, grind =]
theorem powerSeriesBPartialOver_apply {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (k : ℕ) (g : PowerSeries A) :
    powerSeriesBPartialOver K A k g = powerSeriesBPartial A k g := by rfl

theorem isIterative_powerSeriesBPartialOver (K A : Type*) [CommRing K] [CommRing A] [Algebra K A] :
    (powerSeriesBPartialOver K A).IsIterative := by
  rw [Algebra.HigherDerivation.isIterative_iff]
  intro i j g
  exact (isIterative_powerSeriesBPartial A) i j g

/-- Jet-lift $K$-algebra homomorphism $\tilde\phi \colon K[x_i^{(k)}] \to A\llbracket t \rrbracket$
associated to $\phi \colon K[x_i] \to A\llbracket t \rrbracket$, sending
$x_i^{(k)} \mapsto \bar\partial^k(\phi(x_i))$. -/
noncomputable def jetLiftPowerSeriesHom {K σ A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (φ : MvPolynomial σ K →ₐ[K] PowerSeries A) :
    MvPolynomial (σ × ℕ) K →ₐ[K] PowerSeries A :=
  MvPolynomial.aeval fun ik : σ × ℕ ↦ powerSeriesBPartial A ik.2 (φ (MvPolynomial.X ik.1))

/-- Definitional unfolding of `jetLiftPowerSeriesHom`. -/
theorem jetLiftPowerSeriesHom_def {K σ A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (φ : MvPolynomial σ K →ₐ[K] PowerSeries A) :
    jetLiftPowerSeriesHom φ =
      MvPolynomial.aeval fun ik : σ × ℕ ↦ powerSeriesBPartial A ik.2 (φ (MvPolynomial.X ik.1)) :=
  by rfl

@[simp, grind =]
theorem jetLiftPowerSeriesHom_X {K σ A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (φ : MvPolynomial σ K →ₐ[K] PowerSeries A) (i : σ) (k : ℕ) :
    jetLiftPowerSeriesHom φ (MvPolynomial.X (i, k)) =
      powerSeriesBPartial A k (φ (MvPolynomial.X i)) :=
  MvPolynomial.aeval_X _ (i, k)

/-- Extending $\phi$ to $K[x_i^{(k)}]$ via `jetLiftPowerSeriesHom` agrees with $\phi$ on base
polynomials embedded via `MvPolynomial.rename (·, 0)`. -/
@[simp, grind =]
theorem jetLiftPowerSeriesHom_rename_zero {K σ A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (φ : MvPolynomial σ K →ₐ[K] PowerSeries A) (p : MvPolynomial σ K) :
    jetLiftPowerSeriesHom φ (MvPolynomial.rename (fun i : σ ↦ (i, 0)) p) = φ p := by
  have heq : (jetLiftPowerSeriesHom φ).comp (MvPolynomial.rename (fun i : σ ↦ (i, 0))) = φ := by
    apply MvPolynomial.algHom_ext; intro i
    simp [(isNormalized_powerSeriesBPartial A).apply_zero]
  exact DFunLike.congr_fun heq p

/-- `jetLiftPowerSeriesHom φ` intertwines `MvPolynomial.arcHigherDerivation` with
`powerSeriesBPartial` in every degree $k$. -/
theorem jetLiftPowerSeriesHom_arcHigherDerivation {K σ A : Type*} [CommRing K] [CommRing A]
    [Algebra K A] (φ : MvPolynomial σ K →ₐ[K] PowerSeries A) (k : ℕ)
    (F : MvPolynomial (σ × ℕ) K) :
    jetLiftPowerSeriesHom φ (MvPolynomial.arcHigherDerivation K σ k F) =
      powerSeriesBPartial A k (jetLiftPowerSeriesHom φ F) := by
  induction F using MvPolynomial.induction_on generalizing k with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, (MvPolynomial.arcHigherDerivation K σ).apply_algebraMap,
      AlgHom.commutes, ← powerSeriesBPartialOver_apply (K := K),
      (powerSeriesBPartialOver K A).apply_algebraMap]
    split_ifs <;> simp
  | add F₁ F₂ ih₁ ih₂ => simp [ih₁ k, ih₂ k]
  | mul_X F₁ ik ih =>
    rcases ik with ⟨i, n⟩
    rw [(MvPolynomial.arcHigherDerivation K σ).apply_mul, map_sum, map_mul,
      (powerSeriesBPartial A).apply_mul]
    refine Finset.sum_congr rfl fun uv _ ↦ ?_
    rw [map_mul, ih uv.1, MvPolynomial.arcHigherDerivation_X, map_nsmul, jetLiftPowerSeriesHom_X,
      jetLiftPowerSeriesHom_X, (isIterative_powerSeriesBPartial A) uv.2 n, Nat.add_comm n uv.2]

/-- Evaluating `jetLiftPowerSeriesHom φ F` at $t = 0$ evaluates $F$ at the jet coefficients
$a_i^{(k)} = \mathrm{coeff}_k(\phi(x_i))$. -/
theorem constantCoeff_jetLiftPowerSeriesHom {K σ A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (φ : MvPolynomial σ K →ₐ[K] PowerSeries A) (F : MvPolynomial (σ × ℕ) K) :
    PowerSeries.constantCoeff (jetLiftPowerSeriesHom φ F) =
      MvPolynomial.aeval (fun ik : σ × ℕ ↦ PowerSeries.coeff ik.2 (φ (MvPolynomial.X ik.1))) F := by
  let ev0 : MvPolynomial (σ × ℕ) K →ₐ[K] A :=
    { (PowerSeries.constantCoeff (R := A)).comp (jetLiftPowerSeriesHom φ).toRingHom with
      commutes' c := by
        change PowerSeries.constantCoeff (jetLiftPowerSeriesHom φ (algebraMap K _ c)) = _
        rw [AlgHom.commutes, PowerSeries.algebraMap_apply, PowerSeries.constantCoeff_C] }
  have heq : ev0 = MvPolynomial.aeval
      (fun ik : σ × ℕ ↦ PowerSeries.coeff ik.2 (φ (MvPolynomial.X ik.1))) := by
    apply MvPolynomial.algHom_ext; rintro ⟨i, k⟩
    change PowerSeries.constantCoeff (jetLiftPowerSeriesHom φ (MvPolynomial.X (i, k))) = _
    simp
  exact DFunLike.congr_fun heq F

/-- Explicit power-series Taylor identity: for any $K$-algebra morphism
$\phi \colon K[x_i] \to A\llbracket t \rrbracket$ and $p \in K[x_i]$, the $t^k$-coefficient of
$\phi(p)$ equals $(\bar\partial^k p)(a_i^{(m)})$ where $a_i^{(m)} = \mathrm{coeff}_m(\phi(x_i))$. -/
theorem coeff_apply_mvPolynomial_eq_aeval_arcHigherDerivation {K σ A : Type*} [CommRing K]
    [CommRing A] [Algebra K A] (φ : MvPolynomial σ K →ₐ[K] PowerSeries A) (k : ℕ)
    (p : MvPolynomial σ K) :
    PowerSeries.coeff k (φ p) =
      MvPolynomial.aeval (fun ik : σ × ℕ ↦ PowerSeries.coeff ik.2 (φ (MvPolynomial.X ik.1)))
        (MvPolynomial.arcHigherDerivation K σ k
          (MvPolynomial.rename (fun i : σ ↦ (i, 0)) p)) := by
  rw [← constantCoeff_powerSeriesBPartial k (φ p), ← jetLiftPowerSeriesHom_rename_zero φ p,
    ← jetLiftPowerSeriesHom_arcHigherDerivation, constantCoeff_jetLiftPowerSeriesHom]

/-- Criterion for a formal arc $\phi \colon K[x_i] \to A\llbracket t \rrbracket$ to factor through
$K[x_i] / (f_j)$: every generator $f_j$ maps to $0$ in $A\llbracket t \rrbracket$ if and only if
all normalized jet derivatives $\bar\partial^k(f_j^{(0)})$ vanish on the jet coefficients of
$\phi$. -/
theorem span_le_ker_powerSeriesHom_iff {K σ Λ A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (f : Λ → MvPolynomial σ K) (φ : MvPolynomial σ K →ₐ[K] PowerSeries A) :
    Ideal.span (Set.range f) ≤ RingHom.ker φ.toRingHom ↔
      ∀ (j : Λ) (k : ℕ),
        MvPolynomial.aeval (fun ik : σ × ℕ ↦ PowerSeries.coeff ik.2 (φ (MvPolynomial.X ik.1)))
          (MvPolynomial.arcHigherDerivation K σ k
            (MvPolynomial.rename (fun i : σ ↦ (i, 0)) (f j))) = 0 := by
  rw [Ideal.span_le]
  constructor
  · intro h j k
    have hj : φ (f j) = 0 := h ⟨j, rfl⟩
    rw [← coeff_apply_mvPolynomial_eq_aeval_arcHigherDerivation, hj, map_zero]
  · rintro h _ ⟨j, rfl⟩
    change φ (f j) = 0
    ext k
    rw [map_zero, coeff_apply_mvPolynomial_eq_aeval_arcHigherDerivation, h j k]

/-- Defining ideal $(\bar\partial^k f_j^{(0)} \mid j \in \Lambda, k \ge 0) \subseteq
K[x_i^{(k)}]$ for the arc space of $\mathrm{Spec}(K[x_i] / (f_j))$. -/
noncomputable def arcQuotientRelIdeal {K σ Λ : Type*} [CommRing K] (f : Λ → MvPolynomial σ K) :
    Ideal (MvPolynomial (σ × ℕ) K) :=
  Ideal.span {MvPolynomial.arcHigherDerivation K σ k
    (MvPolynomial.rename (fun i : σ ↦ (i, 0)) (f j)) | (j : Λ) (k : ℕ)}

/-- Definitional unfolding of `arcQuotientRelIdeal`. -/
theorem arcQuotientRelIdeal_def {K σ Λ : Type*} [CommRing K] (f : Λ → MvPolynomial σ K) :
    arcQuotientRelIdeal f =
      Ideal.span {MvPolynomial.arcHigherDerivation K σ k
        (MvPolynomial.rename (fun i : σ ↦ (i, 0)) (f j)) | (j : Λ) (k : ℕ)} := by rfl

private lemma arcQuotientRelIdeal_eq_span_range {K σ Λ : Type*} [CommRing K]
    (f : Λ → MvPolynomial σ K) :
    Ideal.span (Set.range fun jk : Λ × ℕ ↦
      MvPolynomial.arcHigherDerivation K σ jk.2
        (MvPolynomial.rename (fun i : σ ↦ (i, 0)) (f jk.1))) = arcQuotientRelIdeal f := by
  rw [arcQuotientRelIdeal_def]
  congr 1
  ext p
  simp [Prod.exists]

/-- Canonical $K$-algebra presentation of the arc coordinate ring of a polynomial quotient
$K[x_i] / (f_j)$. -/
noncomputable def arcAlgebraMvPolynomialQuotientEquiv {K σ Λ : Type*} [CommRing K]
    (f : Λ → MvPolynomial σ K) :
    Algebra.ArcAlgebra K (MvPolynomial σ K ⧸ Ideal.span (Set.range f)) ≃ₐ[K]
      MvPolynomial (σ × ℕ) K ⧸
        Ideal.span {MvPolynomial.arcHigherDerivation K σ k
          (MvPolynomial.rename (fun i : σ ↦ (i, 0)) (f j)) | (j : Λ) (k : ℕ)} :=
  (Algebra.ArcAlgebra.mvPolynomialQuotientEquiv f).trans
    (Ideal.quotientEquivAlgOfEq K (arcQuotientRelIdeal_eq_span_range f))

@[simp, grind =]
theorem arcAlgebraMvPolynomialQuotientEquiv_arcGen {K σ Λ : Type*} [CommRing K]
    (f : Λ → MvPolynomial σ K) (k : ℕ) (p : MvPolynomial σ K) :
    arcAlgebraMvPolynomialQuotientEquiv f
        (Algebra.ArcAlgebra.arcGen K (MvPolynomial σ K ⧸ Ideal.span (Set.range f)) k
          (Ideal.Quotient.mk _ p)) =
      Ideal.Quotient.mk _ (MvPolynomial.arcHigherDerivation K σ k
        (MvPolynomial.rename (fun i : σ ↦ (i, 0)) p)) := by
  simp [arcAlgebraMvPolynomialQuotientEquiv, Ideal.quotientEquivAlgOfEq]

/-- Finite-variable, finite-equations specialization of `arcAlgebraMvPolynomialQuotientEquiv` for
$K[x_1, \dots, x_n] / (f_1, \dots, f_r)$. -/
noncomputable def arcAlgebraFinQuotientEquiv {K : Type*} [CommRing K] {n r : ℕ}
    (f : Fin r → MvPolynomial (Fin n) K) :
    Algebra.ArcAlgebra K (MvPolynomial (Fin n) K ⧸ Ideal.span (Set.range f)) ≃ₐ[K]
      MvPolynomial (Fin n × ℕ) K ⧸
        Ideal.span {MvPolynomial.arcHigherDerivation K (Fin n) k
          (MvPolynomial.rename (fun i : Fin n ↦ (i, 0)) (f j)) | (j : Fin r) (k : ℕ)} :=
  arcAlgebraMvPolynomialQuotientEquiv f

/-- Canonical isomorphism of schemes `Spec (.of A) ≅ Spec (.of B)` induced by `e : A ≃ₐ[K] B`. -/
noncomputable def specIsoOfAlgEquiv {K A B : Type u} [CommRing K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] (e : A ≃ₐ[K] B) :
    Spec (.of A) ≅ Spec (.of B) :=
  (Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op).symm

@[simp]
theorem specIsoOfAlgEquiv_hom {K A B : Type u} [CommRing K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] (e : A ≃ₐ[K] B) :
    (specIsoOfAlgEquiv e).hom = Spec.map (CommRingCat.ofHom e.symm.toRingHom) := by rfl

@[simp]
theorem specIsoOfAlgEquiv_inv {K A B : Type u} [CommRing K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] (e : A ≃ₐ[K] B) :
    (specIsoOfAlgEquiv e).inv = Spec.map (CommRingCat.ofHom e.toRingHom) := by rfl

instance instIsOverSpecIsoOfAlgEquivHom {K A B : Type u} [CommRing K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] (e : A ≃ₐ[K] B) :
    (specIsoOfAlgEquiv e).hom.IsOver (Spec (.of K)) :=
  ⟨by
    rw [specIsoOfAlgEquiv_hom]
    simp only [AlgebraicGeometry.specOverSpec_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2; ext c; exact e.symm.commutes c⟩

instance instIsOverSpecIsoOfAlgEquivInv {K A B : Type u} [CommRing K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] (e : A ≃ₐ[K] B) :
    (specIsoOfAlgEquiv e).inv.IsOver (Spec (.of K)) :=
  ⟨by
    rw [specIsoOfAlgEquiv_inv]
    simp only [AlgebraicGeometry.specOverSpec_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2; ext c; exact e.commutes c⟩

/-- Scheme-level arc presentation for an affine polynomial quotient
$X = \mathrm{Spec}(K[x_i] / (f_j))$ over $\mathrm{Spec}\,K$. -/
noncomputable def arcSchemeMvPolynomialQuotientIso (K : Type u) [CommRing K] {σ Λ : Type u}
    (f : Λ → MvPolynomial σ K) :
    (Spec (.of (MvPolynomial σ K ⧸ Ideal.span (Set.range f)))).arcScheme K ≅
      Spec (.of (MvPolynomial (σ × ℕ) K ⧸
        Ideal.span {MvPolynomial.arcHigherDerivation K σ k
          (MvPolynomial.rename (fun i : σ ↦ (i, 0)) (f j)) | (j : Λ) (k : ℕ)})) :=
  Scheme.arcSchemeSpecIso K _ ≪≫ specIsoOfAlgEquiv (arcAlgebraMvPolynomialQuotientEquiv f)

/-- Scheme-level arc presentation for $X = \mathrm{Spec}(K[x_1, \dots, x_n] / (f_1, \dots, f_r))$
over $\mathrm{Spec}\,K$. -/
noncomputable def arcSchemeFinQuotientIso (K : Type u) [CommRing K] {n r : ℕ}
    (f : Fin r → MvPolynomial (Fin n) K) :
    (Spec (.of (MvPolynomial (Fin n) K ⧸ Ideal.span (Set.range f)))).arcScheme K ≅
      Spec (.of (MvPolynomial (Fin n × ℕ) K ⧸
        Ideal.span {MvPolynomial.arcHigherDerivation K (Fin n) k
          (MvPolynomial.rename (fun i : Fin n ↦ (i, 0)) (f j)) | (j : Fin r) (k : ℕ)})) :=
  Scheme.arcSchemeSpecIso K _ ≪≫ specIsoOfAlgEquiv (arcAlgebraFinQuotientEquiv f)

instance instIsOverArcSchemeFinQuotientIsoHom (K : Type u) [CommRing K] {n r : ℕ}
    (f : Fin r → MvPolynomial (Fin n) K) :
    (arcSchemeFinQuotientIso K f).hom.IsOver (Spec (.of K)) := by
  change ((Scheme.arcSchemeSpecIso K _).hom ≫
    (specIsoOfAlgEquiv (arcAlgebraFinQuotientEquiv f)).hom).IsOver (Spec (.of K))
  infer_instance

instance instIsOverArcSchemeFinQuotientIsoInv (K : Type u) [CommRing K] {n r : ℕ}
    (f : Fin r → MvPolynomial (Fin n) K) :
    (arcSchemeFinQuotientIso K f).inv.IsOver (Spec (.of K)) := by
  change ((specIsoOfAlgEquiv (arcAlgebraFinQuotientEquiv f)).inv ≫
    (Scheme.arcSchemeSpecIso K _).inv).IsOver (Spec (.of K))
  infer_instance

/-- For any $K$-algebra morphism $P^* \colon A \to B$, the induced arc homomorphism $P^*_\infty$
satisfies $P^*_\infty(y^{(k)}) = \bar\partial^k(P^*(y)^{(0)})$. -/
theorem arcAlgebraMap_arcGen_eq_canonicalHigherDerivation {K A B : Type*} [CommRing K]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] (φ : A →ₐ[K] B) (k : ℕ) (a : A) :
    Algebra.ArcAlgebra.map φ (Algebra.ArcAlgebra.arcGen K A k a) =
      Algebra.ArcAlgebra.canonicalHigherDerivation K B k
        (Algebra.ArcAlgebra.ofBaseAlgHom K B (φ a)) := by
  rw [Algebra.ArcAlgebra.map_arcGen, Algebra.ArcAlgebra.canonicalHigherDerivation_ofBaseAlgHom]

/-- For any $K$-algebra morphism $P^* \colon A \to B$, the induced arc homomorphism $P^*_\infty$
commutes with the canonical normalized higher derivation $\bar\partial^k$ in every degree $k$. -/
theorem arcAlgebraMap_intertwines_canonicalHigherDerivation {K A B : Type*} [CommRing K]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] (φ : A →ₐ[K] B) (k : ℕ)
    (x : Algebra.ArcAlgebra K A) :
    Algebra.ArcAlgebra.map φ (Algebra.ArcAlgebra.canonicalHigherDerivation K A k x) =
      Algebra.ArcAlgebra.canonicalHigherDerivation K B k (Algebra.ArcAlgebra.map φ x) :=
  Algebra.ArcAlgebra.map_canonicalHigherDerivation φ k x

/-- A closed immersion of affine $K$-schemes induced by a surjective $K$-algebra morphism
$\phi \colon A \to B$ induces a closed immersion on formal arc schemes. -/
theorem isClosedImmersion_arcSchemeSpecMap_of_surjective (K : Type u) [CommRing K]
    {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] {φ : A →ₐ[K] B}
    (hφ : Function.Surjective φ) :
    IsClosedImmersion (Scheme.arcSchemeSpecMap K φ) :=
  Scheme.isClosedImmersion_arcSchemeSpecMap K hφ

end QuotientArcPresentation

/-! ### 2. Arc space localization compatibility -/

section ArcLocalization

/-- For any commutative $K$-algebra $A$ and $r \in A$, equipping the arc algebra of
`Localization.Away r` with the `Algebra.ArcAlgebra K A`-algebra structure induced by
`IsScalarTower.toAlgHom K A (Localization.Away r)` exhibits it as a localization away from
$r^{(0)}$. -/
theorem isLocalization_away_arcAlgebra (K A : Type*) [CommRing K] [CommRing A] [Algebra K A]
    (r : A) :
    let : Algebra (Algebra.ArcAlgebra K A) (Algebra.ArcAlgebra K (Localization.Away r)) :=
      (Algebra.ArcAlgebra.map
        (IsScalarTower.toAlgHom K A (Localization.Away r))).toRingHom.toAlgebra
    IsLocalization.Away (Algebra.ArcAlgebra.arcGen K A 0 r)
      (Algebra.ArcAlgebra K (Localization.Away r)) :=
  Algebra.ArcAlgebra.isLocalization_away (k := K) (B := Localization.Away r) r

/-- Canonical $K$-algebra isomorphism $K[J_\infty(X_r)] \simeq_K K[J_\infty(X)]_{r^{(0)}}$
identifying the arc algebra of $\mathrm{Localization.Away}\,r$ with the localization of
`Algebra.ArcAlgebra K A` away from `arcGen K A 0 r`. -/
noncomputable def arcAlgebraLocalizationAwayEquiv (K A : Type*) [CommRing K] [CommRing A]
    [Algebra K A] (r : A) :
    Algebra.ArcAlgebra K (Localization.Away r) ≃ₐ[K]
      Localization.Away (Algebra.ArcAlgebra.arcGen K A 0 r) :=
  (Algebra.ArcAlgebra.localizationAwayEquiv (k := K) (B := Localization.Away r) r).symm

/-- Definitional unfolding of `arcAlgebraLocalizationAwayEquiv`. -/
theorem arcAlgebraLocalizationAwayEquiv_def (K A : Type*) [CommRing K] [CommRing A] [Algebra K A]
    (r : A) :
    arcAlgebraLocalizationAwayEquiv K A r =
      (Algebra.ArcAlgebra.localizationAwayEquiv (k := K) (B := Localization.Away r) r).symm :=
  by rfl

@[simp, grind =]
theorem arcAlgebraLocalizationAwayEquiv_symm_algebraMap {K A : Type*} [CommRing K] [CommRing A]
    [Algebra K A] (r : A) (x : Algebra.ArcAlgebra K A) :
    (arcAlgebraLocalizationAwayEquiv K A r).symm
        (algebraMap (Algebra.ArcAlgebra K A)
          (Localization.Away (Algebra.ArcAlgebra.arcGen K A 0 r)) x) =
      Algebra.ArcAlgebra.map (IsScalarTower.toAlgHom K A (Localization.Away r)) x :=
  Algebra.ArcAlgebra.localizationAwayEquiv_algebraMap (k := K) (B := Localization.Away r) r x

@[simp, grind =]
theorem arcAlgebraLocalizationAwayEquiv_map {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (r : A) (x : Algebra.ArcAlgebra K A) :
    arcAlgebraLocalizationAwayEquiv K A r
        (Algebra.ArcAlgebra.map (IsScalarTower.toAlgHom K A (Localization.Away r)) x) =
      algebraMap (Algebra.ArcAlgebra K A)
        (Localization.Away (Algebra.ArcAlgebra.arcGen K A 0 r)) x := by
  apply (arcAlgebraLocalizationAwayEquiv K A r).symm.injective
  rw [AlgEquiv.symm_apply_apply, arcAlgebraLocalizationAwayEquiv_symm_algebraMap]

@[simp, grind =]
theorem arcAlgebraLocalizationAwayEquiv_arcGen_algebraMap {K A : Type*} [CommRing K] [CommRing A]
    [Algebra K A] (r : A) (k : ℕ) (a : A) :
    arcAlgebraLocalizationAwayEquiv K A r
        (Algebra.ArcAlgebra.arcGen K (Localization.Away r) k
          (algebraMap A (Localization.Away r) a)) =
      algebraMap (Algebra.ArcAlgebra K A)
        (Localization.Away (Algebra.ArcAlgebra.arcGen K A 0 r))
        (Algebra.ArcAlgebra.arcGen K A k a) := by
  have h := arcAlgebraLocalizationAwayEquiv_map (K := K) (A := A) r
    (Algebra.ArcAlgebra.arcGen K A k a)
  simpa only [Algebra.ArcAlgebra.map_arcGen, IsScalarTower.toAlgHom_apply] using h

/-- Scheme-level isomorphism $J_\infty(\mathrm{Spec}\,A_r) \cong \mathrm{Spec}((K[J_\infty(X)])_r)$
over $\mathrm{Spec}\,K$. -/
noncomputable def arcSchemeLocalizationAwayIso (K A : Type u) [CommRing K] [CommRing A]
    [Algebra K A] (r : A) :
    (Spec (.of (Localization.Away r))).arcScheme K ≅
      Spec (.of (Localization.Away (Algebra.ArcAlgebra.arcGen K A 0 r))) :=
  Scheme.arcSchemeSpecIso K (Localization.Away r) ≪≫
    specIsoOfAlgEquiv (arcAlgebraLocalizationAwayEquiv K A r)

end ArcLocalization

/-! ### 3. Determinantal variety $D_h(K)$ and its formal arc space $J_\infty(D_h(K))$ -/

section DeterminantalArcSpace

/-- Coordinate polynomial ring $R^K = K[x^{(0)}_{ij} \mid i < p,\, j < q]$ of the space $M_{p,q}(K)$
of $p \times q$ matrices. -/
abbrev BaseMatPoly (K : Type*) [CommRing K] (p q : ℕ) : Type _ :=
  MvPolynomial (Fin p × Fin q) K

/-- Coordinate ring $R^K / R^K[h]$ of the determinantal variety $D_h(K)$ cut out by all $h$-minors
of a generic $p \times q$ matrix. -/
abbrev determinantalCoordRing (K : Type*) [CommRing K] (p q h : ℕ) : Type _ :=
  BaseMatPoly K p q ⧸ MvPolynomial.determinantalIdeal K (Fin p) (Fin q) (Fin h)

/-- The determinantal variety $D_h(K) = \mathrm{Spec}(R^K / R^K[h])$ as an affine scheme. -/
noncomputable abbrev determinantalVariety (K : Type u) [CommRing K] (p q h : ℕ) : Scheme.{u} :=
  Spec (.of (determinantalCoordRing K p q h))

/-- Definitional unfolding of `determinantalVariety`. -/
theorem determinantalVariety_def (K : Type u) [CommRing K] (p q h : ℕ) :
    determinantalVariety K p q h = Spec (.of (determinantalCoordRing K p q h)) := rfl

/-- Canonical closed immersion $D_h(K) \hookrightarrow M_{p,q}(K) = \mathrm{Spec}(R^K)$. -/
noncomputable def determinantalVarietyImmersion (K : Type u) [CommRing K] (p q h : ℕ) :
    determinantalVariety K p q h ⟶ Spec (.of (BaseMatPoly K p q)) :=
  Spec.map (CommRingCat.ofHom
    (Ideal.Quotient.mk (MvPolynomial.determinantalIdeal K (Fin p) (Fin q) (Fin h))))

/-- Definitional unfolding of `determinantalVarietyImmersion`. -/
theorem determinantalVarietyImmersion_def (K : Type u) [CommRing K] (p q h : ℕ) :
    determinantalVarietyImmersion K p q h =
      Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.mk (MvPolynomial.determinantalIdeal K (Fin p) (Fin q) (Fin h)))) := by rfl

/-- `determinantalVarietyImmersion` is a closed immersion of schemes. -/
instance isClosedImmersion_determinantalVarietyImmersion (K : Type u) [CommRing K] (p q h : ℕ) :
    IsClosedImmersion (determinantalVarietyImmersion K p q h) := by
  rw [determinantalVarietyImmersion_def]
  exact IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

/-- Induced morphism $J_\infty(D_h(K)) \to J_\infty(M_{p,q}(K))$ on formal arc schemes. -/
noncomputable def determinantalVarietyArcImmersion (K : Type u) [CommRing K] (p q h : ℕ) :
    (determinantalVariety K p q h).arcScheme K ⟶ (Spec (.of (BaseMatPoly K p q))).arcScheme K :=
  Scheme.arcSchemeSpecMap K
    (Ideal.Quotient.mkₐ K (MvPolynomial.determinantalIdeal K (Fin p) (Fin q) (Fin h)))

/-- Definitional unfolding of `determinantalVarietyArcImmersion`. -/
theorem determinantalVarietyArcImmersion_def (K : Type u) [CommRing K] (p q h : ℕ) :
    determinantalVarietyArcImmersion K p q h =
      Scheme.arcSchemeSpecMap K
        (Ideal.Quotient.mkₐ K (MvPolynomial.determinantalIdeal K (Fin p) (Fin q) (Fin h))) := by rfl

/-- The induced morphism $J_\infty(D_h(K)) \hookrightarrow J_\infty(M_{p,q}(K))$ is a closed
immersion. -/
instance isClosedImmersion_determinantalVarietyArcImmersion (K : Type u) [CommRing K]
    (p q h : ℕ) :
    IsClosedImmersion (determinantalVarietyArcImmersion K p q h) := by
  rw [determinantalVarietyArcImmersion_def]
  exact Scheme.isClosedImmersion_arcSchemeSpecMap K Ideal.Quotient.mk_surjective

/-- When $h = 0$, the empty $0 \times 0$ minor equals $1$, so `determinantalIdeal` is $\top$. -/
theorem determinantalIdeal_zero_eq_top (K : Type*) [CommRing K] (p q : ℕ) :
    MvPolynomial.determinantalIdeal K (Fin p) (Fin q) (Fin 0) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  simpa [Matrix.mvPolynomialMinor_zero] using
    MvPolynomial.mvPolynomialMinor_mem_determinantalIdeal (R := K)
      (Fin.elim0 : Fin 0 → Fin p) (Fin.elim0 : Fin 0 → Fin q)

private lemma mvPolynomialMinor_comp_perm {K : Type*} [CommRing K] {p q h : ℕ}
    (u : Fin h → Fin p) (v : Fin h → Fin q) (σ σ' : Equiv.Perm (Fin h)) :
    Matrix.mvPolynomialMinor K (u ∘ σ) (v ∘ σ') =
      (Equiv.Perm.sign σ * Equiv.Perm.sign σ') • Matrix.mvPolynomialMinor K u v := by
  let M : Matrix (Fin h) (Fin h) (BaseMatPoly K p q) :=
    Matrix.submatrix (Matrix.mvPolynomialX (Fin p) (Fin q) K) u v
  have hsub : Matrix.submatrix (Matrix.mvPolynomialX (Fin p) (Fin q) K) (u ∘ σ) (v ∘ σ') =
      ((M.submatrix σ id)ᵀ.submatrix σ' id)ᵀ := by ext a b; rfl
  rw [Matrix.mvPolynomialMinor_eq_det_submatrix, Matrix.mvPolynomialMinor_eq_det_submatrix, hsub,
    Matrix.det_transpose, Matrix.det_permute, Matrix.det_transpose, Matrix.det_permute,
    Units.smul_def, zsmul_eq_mul, Units.val_mul, Int.cast_mul]
  ring

/-- `MvPolynomial.determinantalIdeal K (Fin p) (Fin q) (Fin h)` coincides with the ideal spanned by
strictly increasing $h$-minors (`Fin h ↪o Fin p`, `Fin h ↪o Fin q`) for every $p, q, h \ge 0$. -/
theorem determinantalIdeal_eq_span_orderedMinors (K : Type*) [CommRing K] (p q h : ℕ) :
    MvPolynomial.determinantalIdeal K (Fin p) (Fin q) (Fin h) =
      Ideal.span {Matrix.mvPolynomialMinor K (u : Fin h → Fin p) (v : Fin h → Fin q) |
        (u : Fin h ↪o Fin p) (v : Fin h ↪o Fin q)} := by
  apply le_antisymm
  · rw [MvPolynomial.determinantalIdeal_le_iff]
    intro row col
    by_cases hrow : Function.Injective row
    · by_cases hcol : Function.Injective col
      · let rEmb : Fin h ↪ Fin p := ⟨row, hrow⟩
        let cEmb : Fin h ↪ Fin q := ⟨col, hcol⟩
        let uOrd : Fin h ↪o Fin p := sortFinEmbedding rEmb
        let vOrd : Fin h ↪o Fin q := sortFinEmbedding cEmb
        have hr_eq : row = (uOrd : Fin h → Fin p) ∘ (sortPerm rEmb).symm := by
          ext i
          have h1 := apply_sortPerm rEmb ((sortPerm rEmb).symm i)
          rw [Equiv.apply_symm_apply] at h1
          exact congr_arg Fin.val (id h1 : rEmb i = uOrd ((sortPerm rEmb).symm i))
        have hc_eq : col = (vOrd : Fin h → Fin q) ∘ (sortPerm cEmb).symm := by
          ext i
          have h1 := apply_sortPerm cEmb ((sortPerm cEmb).symm i)
          rw [Equiv.apply_symm_apply] at h1
          exact congr_arg Fin.val (id h1 : cEmb i = vOrd ((sortPerm cEmb).symm i))
        rw [hr_eq, hc_eq, mvPolynomialMinor_comp_perm, Units.smul_def, zsmul_eq_mul]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨uOrd, vOrd, rfl⟩)
      · rw [Function.not_injective_iff] at hcol
        rcases hcol with ⟨i, j, hcij, hij⟩
        rw [Matrix.mvPolynomialMinor_eq_det_submatrix,
          Matrix.det_zero_of_column_eq hij fun a ↦ by simp [hcij]]
        exact Submodule.zero_mem _
    · rw [Function.not_injective_iff] at hrow
      rcases hrow with ⟨i, j, hrij, hij⟩
      rw [Matrix.mvPolynomialMinor_eq_det_submatrix,
        Matrix.det_zero_of_row_eq hij (by ext b; simp [hrij])]
      exact Submodule.zero_mem _
  · rw [Ideal.span_le]
    rintro _ ⟨u, v, rfl⟩
    exact MvPolynomial.mvPolynomialMinor_mem_determinantalIdeal u v

/-- Canonical $K$-algebra isomorphism identifying `Algebra.ArcAlgebra K (BaseMatPoly K p q)` with
`ArcMatPoly K p q = K[x^{(k)}_{ij}]`. -/
noncomputable def arcAlgebraBaseMatPolyEquiv (K : Type*) [CommRing K] (p q : ℕ) :
    Algebra.ArcAlgebra K (BaseMatPoly K p q) ≃ₐ[K] ArcMatPoly K p q :=
  (Algebra.ArcAlgebra.mvPolynomialEquiv K (Fin p × Fin q)).trans
    (MvPolynomial.renameEquiv K (Equiv.prodAssoc (Fin p) (Fin q) ℕ))

/-- Definitional unfolding of `arcAlgebraBaseMatPolyEquiv`. -/
theorem arcAlgebraBaseMatPolyEquiv_def (K : Type*) [CommRing K] (p q : ℕ) :
    arcAlgebraBaseMatPolyEquiv K p q =
      (Algebra.ArcAlgebra.mvPolynomialEquiv K (Fin p × Fin q)).trans
        (MvPolynomial.renameEquiv K (Equiv.prodAssoc (Fin p) (Fin q) ℕ)) := by rfl

@[simp, grind =]
theorem arcAlgebraBaseMatPolyEquiv_arcGen_X (K : Type*) [CommRing K] {p q : ℕ}
    (k : ℕ) (i : Fin p) (j : Fin q) :
    arcAlgebraBaseMatPolyEquiv K p q
        (Algebra.ArcAlgebra.arcGen K (BaseMatPoly K p q) k (MvPolynomial.X (i, j))) =
      arcX i j k := by
  simp [arcAlgebraBaseMatPolyEquiv_def, arcX_def]

@[simp, grind =]
theorem arcAlgebraBaseMatPolyEquiv_symm_arcX (K : Type*) [CommRing K] {p q : ℕ}
    (i : Fin p) (j : Fin q) (k : ℕ) :
    (arcAlgebraBaseMatPolyEquiv K p q).symm (arcX i j k) =
      Algebra.ArcAlgebra.arcGen K (BaseMatPoly K p q) k (MvPolynomial.X (i, j)) := by
  apply (arcAlgebraBaseMatPolyEquiv K p q).injective
  simp

private lemma renameAssoc_arcHigherDerivation {K : Type*} [CommRing K] {p q : ℕ} (d : ℕ)
    (F : MvPolynomial ((Fin p × Fin q) × ℕ) K) :
    MvPolynomial.renameEquiv K (Equiv.prodAssoc (Fin p) (Fin q) ℕ)
        (MvPolynomial.arcHigherDerivation K (Fin p × Fin q) d F) =
      arcBPartial K p q d
        (MvPolynomial.renameEquiv K (Equiv.prodAssoc (Fin p) (Fin q) ℕ) F) := by
  induction F using MvPolynomial.induction_on generalizing d with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq,
      (MvPolynomial.arcHigherDerivation K (Fin p × Fin q)).apply_algebraMap,
      AlgEquiv.commutes, (arcBPartial K p q).apply_algebraMap]
    split_ifs <;> simp
  | add F₁ F₂ ih₁ ih₂ => rw [map_add, map_add, ih₁ d, ih₂ d, ← map_add, ← map_add]
  | mul_X F₁ ijk ih =>
    rcases ijk with ⟨⟨i, j⟩, k⟩
    rw [(MvPolynomial.arcHigherDerivation K (Fin p × Fin q)).apply_mul, map_sum, map_mul,
      (arcBPartial K p q).apply_mul]
    refine Finset.sum_congr rfl fun uv _ ↦ ?_
    rw [map_mul, ih uv.1, MvPolynomial.arcHigherDerivation_X, map_nsmul]
    congr 1
    simp only [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
    exact (arcBPartial_arcX K uv.2 i j k).symm

/-- `arcAlgebraBaseMatPolyEquiv` intertwines `canonicalHigherDerivation` with `arcBPartial`. -/
theorem arcAlgebraBaseMatPolyEquiv_canonicalHigherDerivation (K : Type*) [CommRing K] {p q : ℕ}
    (d : ℕ) (x : Algebra.ArcAlgebra K (BaseMatPoly K p q)) :
    arcAlgebraBaseMatPolyEquiv K p q
        (Algebra.ArcAlgebra.canonicalHigherDerivation K (BaseMatPoly K p q) d x) =
      arcBPartial K p q d (arcAlgebraBaseMatPolyEquiv K p q x) := by
  rw [arcAlgebraBaseMatPolyEquiv_def, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    Algebra.ArcAlgebra.mvPolynomialEquiv_canonicalHigherDerivation,
    renameAssoc_arcHigherDerivation]

private lemma renameAssoc_mvPolynomialMinor {K : Type*} [CommRing K] {p q h : ℕ}
    (u : Fin h → Fin p) (v : Fin h → Fin q) :
    MvPolynomial.renameEquiv K (Equiv.prodAssoc (Fin p) (Fin q) ℕ)
        (MvPolynomial.rename (fun ij : Fin p × Fin q ↦ (ij, 0))
          (Matrix.mvPolynomialMinor K u v)) =
      minorPoly (R := K) u v := by
  let φ : BaseMatPoly K p q →ₐ[K] ArcMatPoly K p q :=
    (MvPolynomial.renameEquiv K (Equiv.prodAssoc (Fin p) (Fin q) ℕ)).toAlgHom.comp
      (MvPolynomial.rename (fun ij : Fin p × Fin q ↦ (ij, 0)))
  change φ.toRingHom (Matrix.mvPolynomialMinor K u v) = minorPoly (R := K) u v
  rw [Matrix.mvPolynomialMinor_eq_det_submatrix, RingHom.map_det, minorPoly_def]
  congr 1
  ext a b
  simp [φ, Matrix.mvPolynomialX, arcX_def]

private lemma determinantalIdeal_eq_span_range_minors (K : Type*) [CommRing K] (p q h : ℕ) :
    MvPolynomial.determinantalIdeal K (Fin p) (Fin q) (Fin h) =
      Ideal.span (Set.range fun uv : (Fin h → Fin p) × (Fin h → Fin q) ↦
        Matrix.mvPolynomialMinor K uv.1 uv.2) := by
  rw [MvPolynomial.determinantalIdeal_eq_span_determinantalMinors]
  congr 1
  ext f
  simp [MvPolynomial.mem_determinantalMinors, Prod.exists]

private lemma map_arcDeterminantalRelIdeal_eq_arcMinorIdeal (K : Type*) [CommRing K] (p q h : ℕ) :
    Ideal.map (MvPolynomial.renameEquiv K (Equiv.prodAssoc (Fin p) (Fin q) ℕ)).toRingHom
      (Ideal.span (Set.range fun li : ((Fin h → Fin p) × (Fin h → Fin q)) × ℕ ↦
        MvPolynomial.arcHigherDerivation K (Fin p × Fin q) li.2
          (MvPolynomial.rename (fun ij : Fin p × Fin q ↦ (ij, 0))
            (Matrix.mvPolynomialMinor K li.1.1 li.1.2)))) =
      arcMinorIdeal K p q h := by
  rw [Ideal.map_span, arcMinorIdeal_def]
  congr 1
  ext g
  simp only [Set.mem_image, Set.mem_range, Prod.exists]
  constructor
  · rintro ⟨_, ⟨u, v, n, rfl⟩, rfl⟩
    refine ⟨u, v, n, ?_⟩
    symm
    exact (renameAssoc_arcHigherDerivation n _).trans
      (congr_arg _ (renameAssoc_mvPolynomialMinor u v))
  · rintro ⟨u, v, n, rfl⟩
    refine ⟨_, ⟨u, v, n, rfl⟩, ?_⟩
    exact (renameAssoc_arcHigherDerivation n _).trans
      (congr_arg _ (renameAssoc_mvPolynomialMinor u v))

/-- Canonical $K$-algebra isomorphism identifying the arc coordinate ring of $D_h(K)$ with
$K[x^{(k)}_{ij}] / \mathfrak{R}[h]$ (`ArcMatPoly K p q ⧸ arcMinorIdeal K p q h`). -/
noncomputable def arcAlgebraDeterminantalEquiv (K : Type*) [CommRing K] (p q h : ℕ) :
    Algebra.ArcAlgebra K (determinantalCoordRing K p q h) ≃ₐ[K]
      ArcMatPoly K p q ⧸ arcMinorIdeal K p q h := by
  let eBase : determinantalCoordRing K p q h ≃ₐ[K]
      BaseMatPoly K p q ⧸ Ideal.span (Set.range fun uv : (Fin h → Fin p) × (Fin h → Fin q) ↦
        Matrix.mvPolynomialMinor K uv.1 uv.2) :=
    Ideal.quotientEquivAlgOfEq K (determinantalIdeal_eq_span_range_minors K p q h)
  let eArcBase : Algebra.ArcAlgebra K (determinantalCoordRing K p q h) ≃ₐ[K]
      Algebra.ArcAlgebra K (BaseMatPoly K p q ⧸
        Ideal.span (Set.range fun uv : (Fin h → Fin p) × (Fin h → Fin q) ↦
          Matrix.mvPolynomialMinor K uv.1 uv.2)) :=
    AlgEquiv.ofAlgHom (Algebra.ArcAlgebra.map eBase.toAlgHom)
      (Algebra.ArcAlgebra.map eBase.symm.toAlgHom)
      (by rw [← Algebra.ArcAlgebra.map_comp, (by ext x; simp :
        eBase.toAlgHom.comp eBase.symm.toAlgHom = .id K _), Algebra.ArcAlgebra.map_id])
      (by rw [← Algebra.ArcAlgebra.map_comp, (by ext x; simp :
        eBase.symm.toAlgHom.comp eBase.toAlgHom = .id K _), Algebra.ArcAlgebra.map_id])
  exact eArcBase.trans <|
    (Algebra.ArcAlgebra.mvPolynomialQuotientEquiv _).trans <|
      Ideal.quotientEquivAlg _ _ (MvPolynomial.renameEquiv K (Equiv.prodAssoc (Fin p) (Fin q) ℕ))
        (map_arcDeterminantalRelIdeal_eq_arcMinorIdeal K p q h).symm

@[simp, grind =]
theorem arcAlgebraDeterminantalEquiv_arcGen_X (K : Type*) [CommRing K] {p q h : ℕ}
    (k : ℕ) (i : Fin p) (j : Fin q) :
    arcAlgebraDeterminantalEquiv K p q h
        (Algebra.ArcAlgebra.arcGen K (determinantalCoordRing K p q h) k
          (Ideal.Quotient.mk _ (MvPolynomial.X (i, j)))) =
      Ideal.Quotient.mk (arcMinorIdeal K p q h) (arcX i j k) := by
  simp [arcAlgebraDeterminantalEquiv, Ideal.quotientEquivAlgOfEq, Ideal.quotientEquivAlg,
    Ideal.quotientEquiv, arcX_def]

/-- Canonical $K$-algebra isomorphism identifying the arc coordinate ring of $D_{h+1}(K)$ with
$\mathfrak{R}^K_h = K[x^{(k)}_{ij}] / \mathfrak{R}[h + 1]$ (`ArcDetQuotient K p q h`). -/
noncomputable def arcAlgebraDeterminantalSuccEquiv (K : Type*) [CommRing K] (p q h : ℕ) :
    Algebra.ArcAlgebra K (determinantalCoordRing K p q (h + 1)) ≃ₐ[K] ArcDetQuotient K p q h :=
  arcAlgebraDeterminantalEquiv K p q (h + 1)

/-- For $1 \le h$, the arc coordinate ring of $D_h(K)$ is canonically isomorphic to
$\mathfrak{R}^K_{h-1}$ (`ArcDetQuotient K p q (h - 1)`). -/
noncomputable def arcAlgebraDeterminantalPosEquiv (K : Type*) [CommRing K] (p q : ℕ) {h : ℕ}
    (hh : 1 ≤ h) :
    Algebra.ArcAlgebra K (determinantalCoordRing K p q h) ≃ₐ[K] ArcDetQuotient K p q (h - 1) :=
  (arcAlgebraDeterminantalEquiv K p q h).trans
    (Ideal.quotientEquivAlgOfEq K (by rw [Nat.sub_add_cancel hh]))

/-- Canonical $K$-algebra isomorphism on global sections induced by a $\mathrm{Spec}\,K$-scheme
isomorphism $X \cong Y$. -/
noncomputable def gammaAlgEquivOfIsoOver (K : Type u) [CommRing K] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))] (e : X ≅ Y)
    [e.inv.IsOver (Spec (.of K))] :
    Γ(X, ⊤) ≃ₐ[K] Γ(Y, ⊤) :=
  AlgEquiv.ofRingEquiv
    (f := (Scheme.Γ.mapIso e.op.symm).commRingCatIsoToRingEquiv) fun c ↦
      Scheme.Modules.app_baseRingToStructurePresheaf (R := K) e.inv ⊤ c

/-- Global sections $K$-algebra isomorphism
$\Gamma(J_\infty(D_h(K)), \top) \simeq_K K[x^{(k)}_{ij}] / \mathfrak{R}[h]$. -/
noncomputable def gammaArcSchemeDeterminantalEquiv (K : Type u) [CommRing K] (p q h : ℕ) :
    Γ((determinantalVariety K p q h).arcScheme K, ⊤) ≃ₐ[K]
      ArcMatPoly K p q ⧸ arcMinorIdeal K p q h :=
  (gammaAlgEquivOfIsoOver K
      (Scheme.arcSchemeSpecIso K (determinantalCoordRing K p q h))).trans <|
    (Scheme.gammaSpecAlgEquiv K
      (Algebra.ArcAlgebra K (determinantalCoordRing K p q h))).trans
      (arcAlgebraDeterminantalEquiv K p q h)

/-- Global sections $K$-algebra isomorphism
$\Gamma(J_\infty(D_{h+1}(K)), \top) \simeq_K \mathfrak{R}^K_h$ (`ArcDetQuotient K p q h`). -/
noncomputable def gammaArcSchemeDeterminantalSuccEquiv (K : Type u) [CommRing K] (p q h : ℕ) :
    Γ((determinantalVariety K p q (h + 1)).arcScheme K, ⊤) ≃ₐ[K] ArcDetQuotient K p q h :=
  gammaArcSchemeDeterminantalEquiv K p q (h + 1)

/-- Scheme isomorphism $J_\infty(D_h(K)) \cong \mathrm{Spec}(K[x^{(k)}_{ij}] / \mathfrak{R}[h])$
over $\mathrm{Spec}\,K$. -/
noncomputable def arcSchemeDeterminantalIso (K : Type u) [CommRing K] (p q h : ℕ) :
    (determinantalVariety K p q h).arcScheme K ≅
      Spec (.of (ArcMatPoly K p q ⧸ arcMinorIdeal K p q h)) :=
  Scheme.arcSchemeSpecIso K (determinantalCoordRing K p q h) ≪≫
    specIsoOfAlgEquiv (arcAlgebraDeterminantalEquiv K p q h)

/-- Scheme isomorphism $J_\infty(D_{h+1}(K)) \cong \mathrm{Spec}(\mathfrak{R}^K_h)$ over
$\mathrm{Spec}\,K$. -/
noncomputable def arcSchemeDeterminantalSuccIso (K : Type u) [CommRing K] (p q h : ℕ) :
    (determinantalVariety K p q (h + 1)).arcScheme K ≅
      Spec (.of (ArcDetQuotient K p q h)) :=
  arcSchemeDeterminantalIso K p q (h + 1)

instance instIsOverArcSchemeDeterminantalSuccIsoHom (K : Type u) [CommRing K] (p q h : ℕ) :
    (arcSchemeDeterminantalSuccIso K p q h).hom.IsOver (Spec (.of K)) := by
  change ((Scheme.arcSchemeSpecIso K _).hom ≫
    (specIsoOfAlgEquiv (arcAlgebraDeterminantalEquiv K p q (h + 1))).hom).IsOver (Spec (.of K))
  infer_instance

instance instIsOverArcSchemeDeterminantalSuccIsoInv (K : Type u) [CommRing K] (p q h : ℕ) :
    (arcSchemeDeterminantalSuccIso K p q h).inv.IsOver (Spec (.of K)) := by
  change ((specIsoOfAlgEquiv (arcAlgebraDeterminantalEquiv K p q (h + 1))).inv ≫
    (Scheme.arcSchemeSpecIso K _).inv).IsOver (Spec (.of K))
  infer_instance

end DeterminantalArcSpace

end Papers.arxiv_2108_06864

end
