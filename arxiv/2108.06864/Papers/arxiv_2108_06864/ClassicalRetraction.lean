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

public import Papers.arxiv_2108_06864.GLArcAction
public import Papers.arxiv_2108_06864.Straightening

/-!
# Weight-$0$ Sections, Retractions, Classical SFT, and Classical Standard Monomial Bases

Weight-$0$ embeddings and retractions connecting the classical determinantal matrix ring
$R^R / R^R[h + 1]$ and bilinear ring $B^R$ with their arc counterparts $\mathfrak{R}^R_h$ and
$\mathfrak{B}^R$, together with the classical Second Fundamental Theorem over any commutative ring
$R$ and classical weight-$0$ standard monomial bases under standard Lean axioms:

1. **Weight-$0$ embeddings and retractions**: `baseToArcMatHom`, `arcToBaseMatHom`,
   `baseToArcDetHom`, `arcToBaseDetHom`, `baseToArcBHom`, `arcToBaseBHom`, and compatibility with
   `baseQHom` and `tildeQHom`.
2. **Classical SFT (Theorem 1.1, part 2) over any commutative ring**: factorization
   `baseQQuotHom : determinantalCoordRing R p q (h + 1) →ₐ[R] BaseBPoly R p q h`, injectivity
   `injective_baseQQuotHom`, kernel equality `ker_baseQHom_eq_determinantalIdeal`, and
   `baseQQuotRangeEquiv : determinantalCoordRing R p q (h + 1) ≃ₐ[R] baseCSubalgebra R p q h`.
3. **Classical standard monomial bases**: `BaseStdMinorWord`, `baseStandardMonomialBasis`,
   `baseCSubalgebraBasis`, and `baseMatPolyStandardBasis`.

## Main declarations

- `Papers.arxiv_2108_06864.baseToArcMatHom`, `Papers.arxiv_2108_06864.arcToBaseMatHom`,
  `Papers.arxiv_2108_06864.baseToArcDetHom`, `Papers.arxiv_2108_06864.arcToBaseDetHom`,
  `Papers.arxiv_2108_06864.baseToArcBHom`, `Papers.arxiv_2108_06864.arcToBaseBHom`
- `Papers.arxiv_2108_06864.baseQQuotHom`, `Papers.arxiv_2108_06864.injective_baseQQuotHom`,
  `Papers.arxiv_2108_06864.ker_baseQHom_eq_determinantalIdeal`,
  `Papers.arxiv_2108_06864.baseQQuotRangeEquiv`
- `Papers.arxiv_2108_06864.BaseStdMinorWord`,
  `Papers.arxiv_2108_06864.baseStandardMonomialBasis`,
  `Papers.arxiv_2108_06864.baseCSubalgebraBasis`,
  `Papers.arxiv_2108_06864.baseMatPolyStandardBasis`

## Source correspondence

- Andrew R. Linshaw and Bailin Song, *Standard monomials and invariant theory for arc spaces I:
  general linear group*, `arXiv:2108.06864v4` (*Commun. Contemp. Math.* **26** (2024), Paper
  No. 2350013), Section 1 ("Classical invariant theory" and "Standard monomial theory":
  Theorem 1.1 part 2, classical standard monomial bases of $R$, $R_h$, and $R^K / R^K[h]$).
-/

public section

namespace Papers.arxiv_2108_06864

open scoped Matrix Papers.arxiv_2108_06864

/-! ### 1. Weight-$0$ sections and retractions on matrix and bilinear polynomial rings -/

section Weight0Maps

/-- Weight-$0$ inclusion `R[x^{(0)}_{ij}] →ₐ[R] R[x^{(k)}_{ij}]`. -/
noncomputable def baseToArcMatHom (R : Type*) [CommRing R] (p q : ℕ) :
    BaseMatPoly R p q →ₐ[R] ArcMatPoly R p q :=
  MvPolynomial.rename fun ij : Fin p × Fin q ↦ (ij.1, ij.2, 0)

@[simp, grind =] theorem baseToArcMatHom_X (R : Type*) [CommRing R] {p q : ℕ}
    (i : Fin p) (j : Fin q) :
    baseToArcMatHom R p q (MvPolynomial.X (i, j)) = arcX i j 0 := by
  simp [baseToArcMatHom, arcX_def]

/-- Weight-$0$ projection `R[x^{(k)}_{ij}] →ₐ[R] R[x^{(0)}_{ij}]` killing positive weights. -/
noncomputable def arcToBaseMatHom (R : Type*) [CommRing R] (p q : ℕ) :
    ArcMatPoly R p q →ₐ[R] BaseMatPoly R p q :=
  MvPolynomial.aeval fun ijk : ArcMatVar p q ↦
    if ijk.2.2 = 0 then MvPolynomial.X (ijk.1, ijk.2.1) else 0

@[simp, grind =] theorem arcToBaseMatHom_arcX_zero (R : Type*) [CommRing R] {p q : ℕ}
    (i : Fin p) (j : Fin q) :
    arcToBaseMatHom R p q (arcX i j 0) = MvPolynomial.X (i, j) := by
  simp [arcToBaseMatHom, arcX_def]

@[simp, grind =] theorem arcToBaseMatHom_arcX_succ (R : Type*) [CommRing R] {p q : ℕ}
    (i : Fin p) (j : Fin q) (k : ℕ) :
    arcToBaseMatHom R p q (arcX i j (k + 1)) = 0 := by
  simp [arcToBaseMatHom, arcX_def]

@[simp] theorem arcToBaseMatHom_comp_baseToArcMatHom (R : Type*) [CommRing R] (p q : ℕ) :
    (arcToBaseMatHom R p q).comp (baseToArcMatHom R p q) = AlgHom.id R (BaseMatPoly R p q) := by
  apply MvPolynomial.algHom_ext; rintro ⟨i, j⟩; simp

theorem baseToArcMatHom_mvPolynomialMinor (R : Type*) [CommRing R] {p q m : ℕ}
    (u : Fin m → Fin p) (v : Fin m → Fin q) :
    baseToArcMatHom R p q (Matrix.mvPolynomialMinor R u v) = minorPoly u v := by
  rw [Matrix.mvPolynomialMinor_eq_det_submatrix]
  change (baseToArcMatHom R p q).toRingHom (Matrix.det _) = minorPoly u v
  rw [RingHom.map_det, minorPoly_def]
  congr 1; ext a b; simp [Matrix.mvPolynomialX]

theorem arcToBaseMatHom_minorPoly (R : Type*) [CommRing R] {p q m : ℕ}
    (u : Fin m → Fin p) (v : Fin m → Fin q) :
    arcToBaseMatHom R p q (minorPoly (R := R) u v) = Matrix.mvPolynomialMinor R u v := by
  rw [minorPoly_def]
  change (arcToBaseMatHom R p q).toRingHom (Matrix.det _) = Matrix.mvPolynomialMinor R u v
  rw [RingHom.map_det, Matrix.mvPolynomialMinor_eq_det_submatrix]
  congr 1; ext a b; simp [Matrix.mvPolynomialX]

theorem arcToBaseMatHom_arcBPartial_minorPoly (R : Type*) [CommRing R] {p q m : ℕ}
    (u : Fin m → Fin p) (v : Fin m → Fin q) (n : ℕ) :
    arcToBaseMatHom R p q (arcBPartial R p q n (minorPoly u v)) =
      if n = 0 then Matrix.mvPolynomialMinor R u v else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [arcToBaseMatHom_minorPoly]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn, arcBPartial_minorPoly, map_sum]
    refine Finset.sum_eq_zero fun ns hns ↦ ?_
    have hsum := (Finset.mem_piAntidiag.mp hns).1
    have hex : ∃ a : Fin m, 0 < ns a := by
      by_contra hall; push Not at hall
      have hz : ∑ a ∈ Finset.univ, ns a = 0 :=
        Finset.sum_eq_zero fun a _ ↦ Nat.eq_zero_of_le_zero (hall a)
      exact hn (hsum.symm.trans hz)
    rcases hex with ⟨a₀, ha₀⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero ha₀.ne'
    rw [map_sum]; refine Finset.sum_eq_zero fun σ _ ↦ ?_
    rw [Units.smul_def, map_zsmul, map_prod, Finset.prod_eq_zero (Finset.mem_univ a₀)
      (by simp [hk]), zsmul_zero]

private lemma determinantalIdeal_le_comap_arcMinorIdeal (R : Type*) [CommRing R] (p q h : ℕ) :
    MvPolynomial.determinantalIdeal R (Fin p) (Fin q) (Fin h) ≤
      (arcMinorIdeal R p q h).comap (baseToArcMatHom R p q).toRingHom := by
  rw [MvPolynomial.determinantalIdeal_le_iff]; intro u v
  rw [Ideal.mem_comap]
  change baseToArcMatHom R p q (Matrix.mvPolynomialMinor R u v) ∈ arcMinorIdeal R p q h
  rw [baseToArcMatHom_mvPolynomialMinor, arcMinorIdeal_def]
  exact Ideal.subset_span ⟨(u, v, 0), by simp⟩

private lemma arcMinorIdeal_le_comap_determinantalIdeal (R : Type*) [CommRing R] (p q h : ℕ) :
    arcMinorIdeal R p q h ≤
      (MvPolynomial.determinantalIdeal R (Fin p) (Fin q) (Fin h)).comap
        (arcToBaseMatHom R p q).toRingHom := by
  rw [arcMinorIdeal_def, Ideal.span_le]; rintro _ ⟨⟨u, v, n⟩, rfl⟩
  change arcToBaseMatHom R p q (arcBPartial R p q n (minorPoly u v)) ∈
    MvPolynomial.determinantalIdeal R (Fin p) (Fin q) (Fin h)
  rw [arcToBaseMatHom_arcBPartial_minorPoly]
  split_ifs
  · exact MvPolynomial.mvPolynomialMinor_mem_determinantalIdeal u v
  · exact Submodule.zero_mem _

/-- Weight-$0$ algebra map `determinantalCoordRing R p q (h + 1) →ₐ[R] ArcDetQuotient R p q h`. -/
noncomputable def baseToArcDetHom (R : Type*) [CommRing R] (p q h : ℕ) :
    determinantalCoordRing R p q (h + 1) →ₐ[R] ArcDetQuotient R p q h :=
  Ideal.Quotient.liftₐ _
    ((Ideal.Quotient.mkₐ R (arcMinorIdeal R p q (h + 1))).comp (baseToArcMatHom R p q))
    fun _ hx ↦ by
      rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact determinantalIdeal_le_comap_arcMinorIdeal R p q (h + 1) hx

@[simp, grind =] theorem baseToArcDetHom_mk (R : Type*) [CommRing R] (p q h : ℕ)
    (f : BaseMatPoly R p q) :
    baseToArcDetHom R p q h (Ideal.Quotient.mk _ f) =
      Ideal.Quotient.mk (arcMinorIdeal R p q (h + 1)) (baseToArcMatHom R p q f) := by
  rw [baseToArcDetHom]; rfl

/-- Weight-$0$ retraction `ArcDetQuotient R p q h →ₐ[R] determinantalCoordRing R p q (h + 1)`. -/
noncomputable def arcToBaseDetHom (R : Type*) [CommRing R] (p q h : ℕ) :
    ArcDetQuotient R p q h →ₐ[R] determinantalCoordRing R p q (h + 1) :=
  Ideal.Quotient.liftₐ _
    ((Ideal.Quotient.mkₐ R (MvPolynomial.determinantalIdeal R (Fin p) (Fin q) (Fin (h + 1)))).comp
      (arcToBaseMatHom R p q))
    fun _ hx ↦ by
      rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact arcMinorIdeal_le_comap_determinantalIdeal R p q (h + 1) hx

@[simp, grind =] theorem arcToBaseDetHom_mk (R : Type*) [CommRing R] (p q h : ℕ)
    (f : ArcMatPoly R p q) :
    arcToBaseDetHom R p q h (Ideal.Quotient.mk _ f) =
      Ideal.Quotient.mk _ (arcToBaseMatHom R p q f) := by
  rw [arcToBaseDetHom]; rfl

@[simp] theorem arcToBaseDetHom_comp_baseToArcDetHom (R : Type*) [CommRing R] (p q h : ℕ) :
    (arcToBaseDetHom R p q h).comp (baseToArcDetHom R p q h) =
      AlgHom.id R (determinantalCoordRing R p q (h + 1)) := by
  apply Ideal.Quotient.algHom_ext; apply MvPolynomial.algHom_ext; rintro ⟨i, j⟩; simp

theorem injective_baseToArcDetHom (R : Type*) [CommRing R] (p q h : ℕ) :
    Function.Injective (baseToArcDetHom R p q h) :=
  Function.LeftInverse.injective fun x ↦ by
    have hx := DFunLike.congr_fun (arcToBaseDetHom_comp_baseToArcDetHom R p q h) x
    simpa only [AlgHom.comp_apply, AlgHom.id_apply] using hx

/-- Weight-$0$ inclusion `B^R = R[a^{(0)}_{il}, b^{(0)}_{jl}] →ₐ[R] \mathfrak{B}^R`. -/
noncomputable def baseToArcBHom (R : Type*) [CommRing R] (p q h : ℕ) :
    BaseBPoly R p q h →ₐ[R] ArcBPoly R p q h :=
  MvPolynomial.rename (Sum.elim (fun il ↦ ArcBVar.a il.1 il.2 0)
    (fun jl ↦ ArcBVar.b jl.1 jl.2 0))

@[simp, grind =] theorem baseToArcBHom_baseA (R : Type*) [CommRing R] {p q h : ℕ}
    (i : Fin p) (l : Fin h) :
    baseToArcBHom R p q h (baseA (K := R) (q := q) i l) = arcA i l 0 := by
  simp [baseToArcBHom, baseA_def, arcA_def]

@[simp, grind =] theorem baseToArcBHom_baseB (R : Type*) [CommRing R] {p q h : ℕ}
    (j : Fin q) (l : Fin h) :
    baseToArcBHom R p q h (baseB (K := R) (p := p) j l) = arcB j l 0 := by
  simp [baseToArcBHom, baseB_def, arcB_def]

@[simp, grind =] theorem baseToArcBHom_baseX (R : Type*) [CommRing R] {p q : ℕ} (h : ℕ)
    (i : Fin p) (j : Fin q) :
    baseToArcBHom R p q h (baseX (K := R) h i j) = ∑ l : Fin h, arcA i l 0 * arcB j l 0 := by
  simp [baseX_def]

/-- Weight-$0$ retraction `\mathfrak{B}^R →ₐ[R] B^R` killing positive jet weights. -/
noncomputable def arcToBaseBHom (R : Type*) [CommRing R] (p q h : ℕ) :
    ArcBPoly R p q h →ₐ[R] BaseBPoly R p q h :=
  MvPolynomial.aeval fun
    | .a i l k => if k = 0 then baseA i l else 0
    | .b j l k => if k = 0 then baseB j l else 0

@[simp, grind =] theorem arcToBaseBHom_arcA_zero (R : Type*) [CommRing R] {p q h : ℕ}
    (i : Fin p) (l : Fin h) :
    arcToBaseBHom R p q h (arcA (R := R) (q := q) i l 0) = baseA i l := by
  simp [arcToBaseBHom, arcA_def]

@[simp, grind =] theorem arcToBaseBHom_arcB_zero (R : Type*) [CommRing R] {p q h : ℕ}
    (j : Fin q) (l : Fin h) :
    arcToBaseBHom R p q h (arcB (R := R) (p := p) j l 0) = baseB j l := by
  simp [arcToBaseBHom, arcB_def]

@[simp, grind =] theorem arcToBaseBHom_arcA_succ (R : Type*) [CommRing R] {p q h : ℕ}
    (i : Fin p) (l : Fin h) (k : ℕ) :
    arcToBaseBHom R p q h (arcA (R := R) (q := q) i l (k + 1)) = 0 := by
  simp [arcToBaseBHom, arcA_def]

@[simp, grind =] theorem arcToBaseBHom_arcB_succ (R : Type*) [CommRing R] {p q h : ℕ}
    (j : Fin q) (l : Fin h) (k : ℕ) :
    arcToBaseBHom R p q h (arcB (R := R) (p := p) j l (k + 1)) = 0 := by
  simp [arcToBaseBHom, arcB_def]

@[simp] theorem arcToBaseBHom_comp_baseToArcBHom (R : Type*) [CommRing R] (p q h : ℕ) :
    (arcToBaseBHom R p q h).comp (baseToArcBHom R p q h) = AlgHom.id R (BaseBPoly R p q h) := by
  apply MvPolynomial.algHom_ext; rintro (⟨i, l⟩ | ⟨j, l⟩) <;>
    simp [← baseA_def, ← baseB_def]

theorem injective_baseToArcBHom (R : Type*) [CommRing R] (p q h : ℕ) :
    Function.Injective (baseToArcBHom R p q h) :=
  Function.LeftInverse.injective fun x ↦ by
    have hx := DFunLike.congr_fun (arcToBaseBHom_comp_baseToArcBHom R p q h) x
    simpa only [AlgHom.comp_apply, AlgHom.id_apply] using hx

theorem baseToArcBHom_comp_baseQHom (R : Type*) [CommRing R] (p q h : ℕ) :
    (baseToArcBHom R p q h).comp (baseQHom R p q h) =
      (tildeQHom R p q h).comp (baseToArcMatHom R p q) := by
  apply MvPolynomial.algHom_ext; rintro ⟨i, j⟩
  simp [baseX_def]

theorem arcToBaseBHom_comp_tildeQHom (R : Type*) [CommRing R] (p q h : ℕ) :
    (arcToBaseBHom R p q h).comp (tildeQHom R p q h) =
      (baseQHom R p q h).comp (arcToBaseMatHom R p q) := by
  apply MvPolynomial.algHom_ext; rintro ⟨i, j, k⟩
  rw [← arcX_def, AlgHom.comp_apply, AlgHom.comp_apply, tildeQHom_arcX_eq_sum, map_sum]
  rcases k with _ | k
  · simp [baseX_def]
  · simp only [arcToBaseMatHom_arcX_succ, map_zero]
    refine Finset.sum_eq_zero fun uv huv ↦ ?_
    rw [map_sum]; refine Finset.sum_eq_zero fun l _ ↦ ?_
    rcases Finset.mem_antidiagonal.mp huv with huv
    rcases Nat.eq_zero_or_pos uv.1 with h1 | h1
    · obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : uv.2 ≠ 0)
      rw [map_mul, hb, arcToBaseBHom_arcB_succ, mul_zero]
    · obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero h1.ne'
      rw [map_mul, ha, arcToBaseBHom_arcA_succ, zero_mul]

end Weight0Maps

/-! ### 2. Classical SFT and quotient factorization over any commutative ring -/

section ClassicalSFT

private lemma determinantalIdeal_le_ker_baseQHom (R : Type*) [CommRing R] (p q h : ℕ) :
    MvPolynomial.determinantalIdeal R (Fin p) (Fin q) (Fin (h + 1)) ≤
      RingHom.ker (baseQHom R p q h).toRingHom := by
  intro P hP
  change baseQHom R p q h P = 0
  apply injective_baseToArcBHom R p q h
  rw [map_zero, ← AlgHom.comp_apply, baseToArcBHom_comp_baseQHom, AlgHom.comp_apply]
  exact arcMinorIdeal_succ_le_ker_tildeQHom R p q h
    (determinantalIdeal_le_comap_arcMinorIdeal R p q (h + 1) hP)

/-- Quotient algebra map `determinantalCoordRing R p q (h + 1) →ₐ[R] BaseBPoly R p q h`
factoring `baseQHom R p q h`. -/
noncomputable def baseQQuotHom (R : Type*) [CommRing R] (p q h : ℕ) :
    determinantalCoordRing R p q (h + 1) →ₐ[R] BaseBPoly R p q h :=
  Ideal.Quotient.liftₐ _ (baseQHom R p q h)
    fun _ hx ↦ determinantalIdeal_le_ker_baseQHom R p q h hx

@[simp, grind =] theorem baseQQuotHom_mk (R : Type*) [CommRing R] (p q h : ℕ)
    (P : BaseMatPoly R p q) :
    baseQQuotHom R p q h (Ideal.Quotient.mk _ P) = baseQHom R p q h P := by
  rw [baseQQuotHom]; rfl

theorem baseToArcBHom_comp_baseQQuotHom (R : Type*) [CommRing R] (p q h : ℕ) :
    (baseToArcBHom R p q h).comp (baseQQuotHom R p q h) =
      (qHom R p q h).comp (baseToArcDetHom R p q h) := by
  apply Ideal.Quotient.algHom_ext; apply MvPolynomial.algHom_ext; rintro ⟨i, j⟩
  simp [baseX_def]

/-- Classical Second Fundamental Theorem over any commutative ring $R$: `baseQQuotHom` is
injective. -/
theorem injective_baseQQuotHom (R : Type*) [CommRing R] (p q h : ℕ) :
    Function.Injective (baseQQuotHom R p q h) := by
  have hcomp : Function.Injective ((baseToArcBHom R p q h).comp (baseQQuotHom R p q h)) := by
    rw [baseToArcBHom_comp_baseQQuotHom]
    exact (injective_qHom R p q h).comp (injective_baseToArcDetHom R p q h)
  rw [AlgHom.coe_comp] at hcomp
  exact Function.Injective.of_comp hcomp

/-- Classical Second Fundamental Theorem (Theorem 1.1, part 2) over any commutative ring
$R$: the kernel of `baseQHom R p q h` equals the determinantal ideal of $(h + 1)$-minors. -/
theorem ker_baseQHom_eq_determinantalIdeal (R : Type*) [CommRing R] (p q h : ℕ) :
    RingHom.ker (baseQHom R p q h).toRingHom =
      MvPolynomial.determinantalIdeal R (Fin p) (Fin q) (Fin (h + 1)) := by
  apply le_antisymm
  · intro P hP
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact injective_baseQQuotHom R p q h (by simpa [RingHom.mem_ker] using hP)
  · exact determinantalIdeal_le_ker_baseQHom R p q h

/-- Equivalence identifying `determinantalCoordRing R p q (h + 1)` with
`baseCSubalgebra R p q h`. -/
noncomputable def baseQQuotRangeEquiv (R : Type*) [CommRing R] (p q h : ℕ) :
    determinantalCoordRing R p q (h + 1) ≃ₐ[R] baseCSubalgebra R p q h :=
  (AlgEquiv.ofBijective (baseQQuotHom R p q h).rangeRestrict
    ⟨fun _ _ hab ↦ injective_baseQQuotHom R p q h (congr_arg Subtype.val hab),
      (baseQQuotHom R p q h).rangeRestrict_surjective⟩).trans
    (Subalgebra.equivOfEq _ _ (by
      rw [baseCSubalgebra_def]
      apply le_antisymm
      · rintro _ ⟨x, rfl⟩
        obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact ⟨P, (baseQQuotHom_mk R p q h P).symm⟩
      · rintro _ ⟨P, rfl⟩
        exact ⟨Ideal.Quotient.mk _ P, baseQQuotHom_mk R p q h P⟩))

@[simp, grind =] theorem baseQQuotRangeEquiv_apply_val (R : Type*) [CommRing R] (p q h : ℕ)
    (x : determinantalCoordRing R p q (h + 1)) :
    (baseQQuotRangeEquiv R p q h x : BaseBPoly R p q h) = baseQQuotHom R p q h x := by
  rfl

theorem baseQQuotRangeEquiv_mk_val (R : Type*) [CommRing R] (p q h : ℕ)
    (P : BaseMatPoly R p q) :
    (baseQQuotRangeEquiv R p q h (Ideal.Quotient.mk _ P) : BaseBPoly R p q h) =
      baseQHom R p q h P := by
  rw [baseQQuotRangeEquiv_apply_val, baseQQuotHom_mk]

end ClassicalSFT

/-! ### 3. Classical weight-$0$ standard monomial bases -/

section ClassicalStandardBases

/-- Weight-$0$ standard minor words indexing the classical standard monomial basis of $R^R/R^R[h+1]$
and $C^R$. -/
abbrev BaseStdMinorWord (p q h : ℕ) : Type :=
  {x : StdMinorWord p q h // ∀ J ∈ x.1, J.wt = 0}

private lemma arcToBaseDetHom_quotEvalMinorWord_eq_zero_of_pos_wt (R : Type*) [CommRing R]
    (p q h : ℕ) {js : List (ArcMinorSeq p q)} (hwt : ∃ J ∈ js, 0 < J.wt) :
    arcToBaseDetHom R p q h (quotEvalMinorWord R p q h js) = 0 := by
  rcases hwt with ⟨J, hJ, hJpos⟩
  obtain ⟨w₁, w₂, rfl⟩ := List.append_of_mem hJ
  simp only [quotEvalMinorWord_def, arcToBaseDetHom_mk, evalMinorWord_append, evalMinorWord_cons,
    map_mul, ArcMinorSeq.eval_def, arcToBaseMatHom_arcBPartial_minorPoly, hJpos.ne', ↓reduceIte,
    map_zero, zero_mul, mul_zero]

private lemma arcToBaseMatHom_baseToArcMatHom_eval (R : Type*) [CommRing R] {p q : ℕ}
    {js : List (ArcMinorSeq p q)} (hwt : ∀ J ∈ js, J.wt = 0) :
    baseToArcMatHom R p q (arcToBaseMatHom R p q (evalMinorWord R js)) = evalMinorWord R js := by
  induction js with
  | nil => simp
  | cons J js ih =>
    have hJ0 : J.wt = 0 := hwt J List.mem_cons_self
    have hjs0 : ∀ K ∈ js, K.wt = 0 := fun K hK ↦ hwt K (List.mem_cons_of_mem J hK)
    rw [evalMinorWord_cons, map_mul, map_mul, ArcMinorSeq.eval_def,
      arcToBaseMatHom_arcBPartial_minorPoly, hJ0, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      baseToArcMatHom_mvPolynomialMinor, arcBPartial_zero, ih hjs0]

private lemma arcToBaseDetHom_baseToArcDetHom_quotEval (R : Type*) [CommRing R] (p q h : ℕ)
    {js : List (ArcMinorSeq p q)} (hwt : ∀ J ∈ js, J.wt = 0) :
    baseToArcDetHom R p q h (arcToBaseDetHom R p q h (quotEvalMinorWord R p q h js)) =
      quotEvalMinorWord R p q h js := by
  rw [quotEvalMinorWord_def, arcToBaseDetHom_mk, baseToArcDetHom_mk,
    arcToBaseMatHom_baseToArcMatHom_eval R hwt]

/-- Classical standard monomial $R$-basis of $R^R / R^R[h + 1]$ (`determinantalCoordRing`). -/
noncomputable def baseStandardMonomialBasis (R : Type*) [CommRing R] (p q h : ℕ) :
    Module.Basis (BaseStdMinorWord p q h) R (determinantalCoordRing R p q (h + 1)) := by
  refine Module.Basis.mk
    (v := fun x : BaseStdMinorWord p q h ↦
      arcToBaseDetHom R p q h (quotEvalMinorWord R p q h x.1.1)) ?_ ?_
  · have hcomp := (standardMonomialBasis R p q h).linearIndependent.comp
      (Subtype.val : BaseStdMinorWord p q h → StdMinorWord p q h) Subtype.val_injective
    have hfun : ((baseToArcDetHom R p q h).toLinearMap ∘ fun x : BaseStdMinorWord p q h ↦
          arcToBaseDetHom R p q h (quotEvalMinorWord R p q h x.1.1)) =
        (standardMonomialBasis R p q h ∘ Subtype.val) := by
      ext x; simp [arcToBaseDetHom_baseToArcDetHom_quotEval R p q h x.2]
    exact LinearIndependent.of_comp (baseToArcDetHom R p q h).toLinearMap (hfun ▸ hcomp)
  · rw [top_le_iff, Submodule.eq_top_iff']; intro y
    have hy : baseToArcDetHom R p q h y ∈
        Submodule.span R (Set.range (standardMonomialBasis R p q h)) :=
      (standardMonomialBasis R p q h).span_eq ▸ Submodule.mem_top
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hy
    rcases hy with ⟨c, hc⟩
    have hback := congr_arg (arcToBaseDetHom R p q h) hc
    have hlhs : arcToBaseDetHom R p q h (baseToArcDetHom R p q h y) = y := by
      have h := DFunLike.congr_fun (arcToBaseDetHom_comp_baseToArcDetHom R p q h) y
      simpa only [AlgHom.comp_apply, AlgHom.id_apply] using h
    rw [hlhs, Finsupp.sum, map_sum] at hback
    rw [← hback]
    refine Submodule.sum_mem _ fun x _ ↦ ?_
    rw [map_smul, standardMonomialBasis_apply]
    by_cases hx : ∀ J ∈ x.1, J.wt = 0
    · exact Submodule.smul_mem _ (c x) (Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩)
    · push Not at hx
      rcases hx with ⟨J, hJ, hne⟩
      rw [arcToBaseDetHom_quotEvalMinorWord_eq_zero_of_pos_wt R p q h
        ⟨J, hJ, Nat.pos_of_ne_zero hne⟩, smul_zero]
      exact Submodule.zero_mem _

@[simp] theorem baseStandardMonomialBasis_apply (R : Type*) [CommRing R] (p q h : ℕ)
    (x : BaseStdMinorWord p q h) :
    baseStandardMonomialBasis R p q h x =
      arcToBaseDetHom R p q h (quotEvalMinorWord R p q h x.1.1) :=
  Module.Basis.mk_apply _ _ x

/-- Classical standard monomial $R$-basis of $C^R = \mathrm{im}(Q^R_{0, h})$. -/
noncomputable def baseCSubalgebraBasis (R : Type*) [CommRing R] (p q h : ℕ) :
    Module.Basis (BaseStdMinorWord p q h) R (baseCSubalgebra R p q h) :=
  (baseStandardMonomialBasis R p q h).map (baseQQuotRangeEquiv R p q h).toLinearEquiv

/-- Standard monomial $R$-basis of the matrix polynomial ring $R^R = R[x^{(0)}_{ij}]$ obtained at
$h = \min(p, q)$ where `determinantalIdeal` vanishes. -/
noncomputable def baseMatPolyStandardBasis (R : Type*) [CommRing R] (p q : ℕ) :
    Module.Basis (BaseStdMinorWord p q (min p q)) R (BaseMatPoly R p q) := by
  let I := MvPolynomial.determinantalIdeal R (Fin p) (Fin q) (Fin (min p q + 1))
  have hbot : I = ⊥ := by
    rw [eq_bot_iff, MvPolynomial.determinantalIdeal_le_iff]; intro u v
    rcases le_total p q with hpq | hqp
    · have hnu : ¬ Function.Injective u := fun hu ↦ by
        have := Fintype.card_le_of_injective u hu; simp at this; omega
      rcases Function.not_injective_iff.mp hnu with ⟨a, b, huab, hab⟩
      rw [Matrix.mvPolynomialMinor_eq_det_submatrix, Matrix.det_zero_of_row_eq hab
        (by ext c; simp [huab])]
      exact Submodule.zero_mem _
    · have hnv : ¬ Function.Injective v := fun hv ↦ by
        have := Fintype.card_le_of_injective v hv; simp at this; omega
      rcases Function.not_injective_iff.mp hnv with ⟨a, b, hvab, hab⟩
      rw [Matrix.mvPolynomialMinor_eq_det_submatrix, Matrix.det_zero_of_column_eq hab
        fun c ↦ by simp [hvab]]
      exact Submodule.zero_mem _
  let hI : ∀ a ∈ I, (AlgHom.id R (BaseMatPoly R p q)) a = 0 := fun _ hx ↦ by
    rw [hbot] at hx; exact hx
  let e : determinantalCoordRing R p q (min p q + 1) ≃ₐ[R] BaseMatPoly R p q :=
    AlgEquiv.ofAlgHom (Ideal.Quotient.liftₐ I (.id R _) hI) (Ideal.Quotient.mkₐ R I)
      (by apply MvPolynomial.algHom_ext; rintro ⟨i, j⟩; rfl)
      (by apply Ideal.Quotient.algHom_ext; apply MvPolynomial.algHom_ext; rintro ⟨i, j⟩; rfl)
  exact (baseStandardMonomialBasis R p q (min p q)).map e.toLinearEquiv

end ClassicalStandardBases

end Papers.arxiv_2108_06864

end
