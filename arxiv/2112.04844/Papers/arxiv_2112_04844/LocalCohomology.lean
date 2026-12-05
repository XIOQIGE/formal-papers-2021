module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lizhong Chu, Dancheng Lu, "The
   $a_0$-invariants of powers of a two-dimensional squarefree monomial ideal", arXiv:2112.04844,
   https://arxiv.org/abs/2112.04844, DOI: https://doi.org/10.1142/s0219498824500518. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.StanleyReisner.TakayamaInvariants
public import PaperLib.RingTheory.StanleyReisner.EdgeIdealPowers

/-!
# Graded Zeroth Local Cohomology, $a_0$-Invariants, and Degree Complexes

Formalizes Subsection 1.3 (Lemma 1.1, `\label{fun}`, and $0$-th critical/extremal exponents),
Section 2 (`main.tex` line 434 depth-zero equivalence), and Section 3 (`\label{part}` and closing
Remark) of Chu–Lu (`arXiv:2112.04844`), built on
`PaperLib.RingTheory.StanleyReisner.TakayamaInvariants` and
`PaperLib.RingTheory.StanleyReisner.EdgeIdealPowers`.

## Main declarations

* `Papers.«arxiv-2112.04844».gradedPiece`,
  `Papers.«arxiv-2112.04844».quotientGradedPiece`,
  `Papers.«arxiv-2112.04844».zeroLocalCohomologyGradedPiece`: $\mathbb{Z}^V$-graded pieces of
  `S = K[x_v : v ∈ V]`, `S / I`, and `H^0_{\mathfrak{m}}(S / I)`.
* `Papers.«arxiv-2112.04844».nontrivial_zeroLocalCohomologyGradedPiece_iff`,
  `Papers.«arxiv-2112.04844».nontrivial_zeroLocalCohomologyGradedPiece_iff_takayamaGradedPiece`,
  `Papers.«arxiv-2112.04844».isZeroCriticalExponent_tfae`,
  `Papers.«arxiv-2112.04844».isZeroCriticalExponent_takayama_tfae`,
  `Papers.«arxiv-2112.04844».takayama_aInvariant_formula`: characterizations of `0`-th critical
  exponents via graded local cohomology, Takayama's `takayamaGradedPiece`,
  `MvPolynomial.degreeComplex`, `LowerSet.AugChainHomology`, and Takayama's $a_i$-invariant formula.
* `Papers.«arxiv-2112.04844».aZeroInvariant`,
  `Papers.«arxiv-2112.04844».IsExtremalZeroCriticalExponent`,
  `Papers.«arxiv-2112.04844».aZeroInvariant_eq_aInvariant`,
  `Papers.«arxiv-2112.04844».aZeroInvariant_eq_bot_iff`,
  `Papers.«arxiv-2112.04844».aZeroInvariant_eq_coe_iff`,
  `Papers.«arxiv-2112.04844».exists_isExtremalZeroCriticalExponent_of_ne_bot`,
  `Papers.«arxiv-2112.04844».aZeroInvariant_eq_bot_iff_zero_lt_depth`,
  `Papers.«arxiv-2112.04844».aZeroInvariant_ne_bot_iff_depth_eq_zero`,
  `Papers.«arxiv-2112.04844».aZeroInvariant_eq_bot_tfae`,
  `Papers.«arxiv-2112.04844».aZeroInvariant_comap_rename_subtype_ge`,
  `Papers.«arxiv-2112.04844».add_one_le_aZeroInvariant_pow`: properties of $a_0(S/I)$, equality
  with `localCohomology.aInvariant hI 0`, depth-zero equivalences, induced-subgraph restriction,
  and the lower bound $a_0(S/I_\Delta^n) \ge n + 1$ for $n \ge 2$.

## Source correspondence

`main.tex` (`arXiv:2112.04844`):
* Subsection 1.3 (Lemma 1.1, `\label{fun}`, Definition of $0$-th critical/extremal exponents):
  `gradedPiece`, `quotientGradedPiece`, `zeroLocalCohomologyGradedPiece`,
  `takayama_aInvariant_formula`, `nontrivial_zeroLocalCohomologyGradedPiece_iff`,
  `nontrivial_zeroLocalCohomologyGradedPiece_iff_takayamaGradedPiece`,
  `isZeroCriticalExponent_tfae`, `isZeroCriticalExponent_takayama_tfae`, `aZeroInvariant`,
  `IsExtremalZeroCriticalExponent`, `aZeroInvariant_eq_aInvariant`, `aZeroInvariant_eq_coe_iff`,
  `exists_isExtremalZeroCriticalExponent_of_ne_bot`.
* Section 2 (`main.tex` line 434): `aZeroInvariant_eq_bot_iff_zero_lt_depth`,
  `aZeroInvariant_ne_bot_iff_depth_eq_zero`, `aZeroInvariant_eq_bot_tfae`.
* Section 3 (`\label{part}` and closing Remark): `aZeroInvariant_comap_rename_subtype_ge`,
  `add_one_le_aZeroInvariant_pow`.

## Formalization notes

Lemma 1.1 (`main.tex`, lines 361–363) states the graded-piece
equality without the `- 1_F` shift in the subscript of `H^i_{\mathfrak{m}}(S/I)`. The supremum
formula `takayama_aInvariant_formula` holds as stated; an explicit counterexample to the unshifted
graded-piece equality is recorded separately in `Errata.lean`.
-/

public section

universe u

namespace Papers.arxiv_2112_04844

open CategoryTheory MvPolynomial SimpleGraph

section GradedLocalCohomology

variable (K : Type*) [Field K]

/-- The `\mathbf{a}`-graded piece of `S = K[x_v : v ∈ V]` for `\mathbf{a} ∈ ℤ^V`, given by
`K · x^{\mathbf{a}_0}` when `\mathbf{a} = \mathbf{a}_0 \ge 0` (`\mathbf{a}_0 : V →₀ ℕ`) and `0`
otherwise. -/
noncomputable def gradedPiece (V : Type*) (a : V → ℤ) : Submodule K (MvPolynomial V K) :=
  Submodule.span K
    {f : MvPolynomial V K | ∃ a₀ : V →₀ ℕ, (∀ v : V, (a₀ v : ℤ) = a v) ∧
      f = MvPolynomial.monomial a₀ (1 : K)}

/-- Definitional formula for `gradedPiece`. -/
theorem gradedPiece_def (V : Type*) (a : V → ℤ) :
    gradedPiece K V a =
      Submodule.span K
        {f : MvPolynomial V K | ∃ a₀ : V →₀ ℕ, (∀ v : V, (a₀ v : ℤ) = a v) ∧
          f = MvPolynomial.monomial a₀ (1 : K)} := by
  rfl

/-- The `\mathbf{a}`-graded piece of `S / I` for an ideal `I ⊆ K[x_v : v ∈ V]`. -/
noncomputable def quotientGradedPiece {V : Type*} (I : Ideal (MvPolynomial V K)) (a : V → ℤ) :
    Submodule K (MvPolynomial V K ⧸ I) :=
  (gradedPiece K V a).map (Ideal.Quotient.mkₐ K I).toLinearMap

/-- Definitional formula for `quotientGradedPiece`. -/
theorem quotientGradedPiece_def {V : Type*} (I : Ideal (MvPolynomial V K)) (a : V → ℤ) :
    quotientGradedPiece K I a =
      (gradedPiece K V a).map (Ideal.Quotient.mkₐ K I).toLinearMap := by
  rfl

/-- The `\mathbf{a}`-graded piece `H^0_{\mathfrak{m}}(S / I)_{\mathbf{a}}` of the `0`-th local
cohomology, identified via `localCohomology.zeroObjLinearEquiv` with the intersection of
`(MvPolynomial.idealOfVars V K).powerTorsion (S ⧸ I)` and `quotientGradedPiece K I a`. -/
noncomputable def zeroLocalCohomologyGradedPiece {V : Type*}
    (I : Ideal (MvPolynomial V K)) (a : V → ℤ) :
    Submodule K (MvPolynomial V K ⧸ I) :=
  ((MvPolynomial.idealOfVars V K).powerTorsion (MvPolynomial V K ⧸ I)).restrictScalars K ⊓
    quotientGradedPiece K I a

/-- Definitional formula for `zeroLocalCohomologyGradedPiece`. -/
theorem zeroLocalCohomologyGradedPiece_def {V : Type*}
    (I : Ideal (MvPolynomial V K)) (a : V → ℤ) :
    zeroLocalCohomologyGradedPiece K I a =
      ((MvPolynomial.idealOfVars V K).powerTorsion (MvPolynomial V K ⧸ I)).restrictScalars K ⊓
        quotientGradedPiece K I a := by
  rfl

end GradedLocalCohomology

section TakayamaAndCritical

variable {K : Type*} [Field K] {V : Type*}

private lemma mem_gradedPiece_iff {a : V → ℤ} {f : MvPolynomial V K} :
    f ∈ gradedPiece K V a ↔
      f = 0 ∨ ∃ (a₀ : V →₀ ℕ) (c : K),
        (∀ v : V, (a₀ v : ℤ) = a v) ∧ f = MvPolynomial.monomial a₀ c := by
  constructor
  · intro hf
    rw [gradedPiece_def] at hf
    refine Submodule.span_induction
      (fun _ hx ↦ let ⟨a₀, ha₀, hx'⟩ := hx; .inr ⟨a₀, 1, ha₀, hx'⟩) (.inl rfl) ?_ ?_ hf
    · rintro _ _ _ _ (rfl | ⟨a₀, c₁, ha₀, rfl⟩) (rfl | ⟨a₁, c₂, ha₁, rfl⟩)
      · exact .inl (add_zero 0)
      · exact .inr ⟨a₁, c₂, ha₁, zero_add _⟩
      · exact .inr ⟨a₀, c₁, ha₀, add_zero _⟩
      · obtain rfl : a₀ = a₁ :=
          Finsupp.ext fun v ↦ Int.ofNat.inj ((ha₀ v).trans (ha₁ v).symm)
        exact .inr ⟨a₀, c₁ + c₂, ha₀, (map_add (MvPolynomial.monomial a₀) c₁ c₂).symm⟩
    · rintro r _ _ (rfl | ⟨a₀, c, ha₀, rfl⟩)
      · exact .inl (smul_zero r)
      · exact .inr ⟨a₀, r * c, ha₀, by simp [MvPolynomial.smul_monomial]⟩
  · rintro (rfl | ⟨a₀, c, ha₀, rfl⟩)
    · exact Submodule.zero_mem _
    · rw [show MvPolynomial.monomial a₀ c = c • MvPolynomial.monomial a₀ (1 : K) by
        simp [MvPolynomial.smul_monomial], gradedPiece_def]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨a₀, ha₀, rfl⟩)

private lemma mem_powerTorsion_mk_monomial_iff [Finite V] {I : Ideal (MvPolynomial V K)}
    (hI : MvPolynomial.IsMonomialIdeal I) {a₀ : V →₀ ℕ}
    (hna : MvPolynomial.monomial a₀ (1 : K) ∉ I) :
    Ideal.Quotient.mk I (MvPolynomial.monomial a₀ (1 : K)) ∈
        (MvPolynomial.idealOfVars V K).powerTorsion (MvPolynomial V K ⧸ I) ↔
      MvPolynomial.IsZeroCriticalExponent I a₀ := by
  rw [Ideal.mem_powerTorsion_iff, MvPolynomial.isZeroCriticalExponent_iff hI]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨hna, fun v ↦ ⟨k, ?_⟩⟩, fun ⟨_, hall⟩ ↦ ?_⟩
  · have hXv : (MvPolynomial.X v : MvPolynomial V K) ^ k ∈
        (MvPolynomial.idealOfVars V K) ^ k :=
      Ideal.pow_mem_pow
        (MvPolynomial.span_range_X_eq_idealOfVars V K ▸ Ideal.subset_span ⟨v, rfl⟩) k
    have h0 := hk ((MvPolynomial.X v : MvPolynomial V K) ^ k) hXv
    rw [Algebra.smul_def] at h0
    change Ideal.Quotient.mk I ((MvPolynomial.X v : MvPolynomial V K) ^ k) *
        Ideal.Quotient.mk I (MvPolynomial.monomial a₀ (1 : K)) = 0 at h0
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one, add_comm] at h0
    exact h0
  · by_cases hne : Nonempty V
    · choose f hf using hall
      have : Fintype V := Fintype.ofFinite V
      let N : ℕ := ∑ v : V, f v
      refine ⟨N, fun r hr ↦ ?_⟩
      rw [Algebra.smul_def]
      change Ideal.Quotient.mk I r *
          Ideal.Quotient.mk I (MvPolynomial.monomial a₀ (1 : K)) = 0
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, r.as_sum, Finset.sum_mul]
      refine Ideal.sum_mem I fun m hm ↦ ?_
      have hm_deg : N ≤ m.degree := (MvPolynomial.mem_pow_idealOfVars_iff N r).mp hr m hm
      rw [show MvPolynomial.monomial m (r.coeff m) * MvPolynomial.monomial a₀ (1 : K) =
          MvPolynomial.C (r.coeff m) * MvPolynomial.monomial (a₀ + m) (1 : K) by
        rw [MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial,
          mul_one, add_comm]]
      refine Ideal.mul_mem_left I _ ?_
      have hex : ∃ v : V, f v ≤ m v := by
        by_contra hlt
        push Not at hlt
        have hsum_lt : m.degree < N := by
          change m.sum (fun _ k ↦ k) < N
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
          exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun v _ ↦ hlt v
        omega
      obtain ⟨v, hv⟩ := hex
      refine MvPolynomial.monomial_one_mem_of_le (fun w ↦ ?_) (hf v)
      by_cases hwv : w = v
      · subst hwv; simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega
      · simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hwv, add_zero]
        exact Nat.le_add_right _ _
    · have hempty : IsEmpty V := not_nonempty_iff.mp hne
      have hid : MvPolynomial.idealOfVars V K = ⊥ := by
        rw [← MvPolynomial.span_range_X_eq_idealOfVars, Set.range_eq_empty, Ideal.span_empty]
      refine ⟨1, fun r hr ↦ ?_⟩
      rw [hid, pow_one, Ideal.mem_bot] at hr
      subst hr
      exact zero_smul _ _

/-- Graded characterization of `H^0_{\mathfrak{m}}(S/I)_{\mathbf{a}}`: for a monomial ideal
`I ⊆ K[x_v : v ∈ V]` (`[Finite V]`) and `\mathbf{a} \in \mathbb{Z}^V`, the `\mathbf{a}`-graded
piece `zeroLocalCohomologyGradedPiece K I \mathbf{a}` is nontrivial if and only if `\mathbf{a}`
arises from a `0`-th critical exponent `\mathbf{a}_0 \in \mathbb{N}^{(V)}` of `I`. -/
theorem nontrivial_zeroLocalCohomologyGradedPiece_iff [Finite V] {I : Ideal (MvPolynomial V K)}
    (hI : MvPolynomial.IsMonomialIdeal I) (a : V → ℤ) :
    Nontrivial (zeroLocalCohomologyGradedPiece K I a) ↔
      ∃ a₀ : V →₀ ℕ, (∀ v : V, (a₀ v : ℤ) = a v) ∧ MvPolynomial.IsZeroCriticalExponent I a₀ := by
  rw [nontrivial_iff_exists_ne 0]
  constructor
  · rintro ⟨⟨x, htor, hgr⟩, hne0⟩
    have hx0 : x ≠ 0 := fun h ↦ hne0 (Subtype.ext h)
    rw [SetLike.mem_coe, quotientGradedPiece_def, Submodule.mem_map] at hgr
    obtain ⟨f, hf, hfx⟩ := hgr
    rw [mem_gradedPiece_iff] at hf
    rcases hf with rfl | ⟨a₀, c, ha₀, rfl⟩
    · exact absurd (hfx.symm.trans (map_zero _)) hx0
    · have hxeq : x = Ideal.Quotient.mk I (MvPolynomial.monomial a₀ c) := hfx.symm
      have hc0 : c ≠ 0 := fun hc ↦ hx0 (by simp [hxeq, hc])
      have hna : MvPolynomial.monomial a₀ (1 : K) ∉ I := fun hmem ↦ hx0 (by
        rw [hxeq, show MvPolynomial.monomial a₀ c =
            MvPolynomial.C c * MvPolynomial.monomial a₀ (1 : K) by
          rw [MvPolynomial.C_mul_monomial, mul_one],
          map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hmem, mul_zero])
      have h1tor : Ideal.Quotient.mk I (MvPolynomial.monomial a₀ (1 : K)) ∈
          (MvPolynomial.idealOfVars V K).powerTorsion (MvPolynomial V K ⧸ I) := by
        have hsmul : c⁻¹ • Ideal.Quotient.mkₐ K I (MvPolynomial.monomial a₀ c) ∈
            ((MvPolynomial.idealOfVars V K).powerTorsion
              (MvPolynomial V K ⧸ I)).restrictScalars K :=
          Submodule.smul_mem _ c⁻¹ (hxeq ▸ htor)
        change c⁻¹ • Ideal.Quotient.mkₐ K I (MvPolynomial.monomial a₀ c) ∈
            (MvPolynomial.idealOfVars V K).powerTorsion (MvPolynomial V K ⧸ I) at hsmul
        rw [← map_smul, MvPolynomial.smul_monomial, smul_eq_mul, inv_mul_cancel₀ hc0] at hsmul
        exact hsmul
      exact ⟨a₀, ha₀, (mem_powerTorsion_mk_monomial_iff hI hna).mp h1tor⟩
  · rintro ⟨a₀, ha₀, hcrit⟩
    obtain ⟨hna, _⟩ := (MvPolynomial.isZeroCriticalExponent_iff hI).mp hcrit
    refine ⟨⟨Ideal.Quotient.mk I (MvPolynomial.monomial a₀ (1 : K)),
      (mem_powerTorsion_mk_monomial_iff hI hna).mpr hcrit,
      Submodule.mem_map.mpr ⟨MvPolynomial.monomial a₀ (1 : K),
        mem_gradedPiece_iff.mpr (.inr ⟨a₀, 1, ha₀, rfl⟩), rfl⟩⟩, fun h ↦ hna ?_⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val h)

/-- Equivalence for a `0`-th critical exponent `\mathbf{a}_0 \in \mathbb{N}^{(V)}` of a monomial
ideal `I ⊆ K[x_v : v ∈ V]` (`[Finite V]`): nontriviality of
`zeroLocalCohomologyGradedPiece K I \mathbf{a}_0`, `\Delta_{\mathbf{a}_0}(I) = \{\emptyset\}`,
`\sqrt{I : x^{\mathbf{a}_0}} = \mathfrak{m}`, and `MvPolynomial.IsZeroCriticalExponent I a₀`. -/
theorem isZeroCriticalExponent_tfae [Finite V] {I : Ideal (MvPolynomial V K)}
    (hI : MvPolynomial.IsMonomialIdeal I) (a₀ : V →₀ ℕ) :
    [Nontrivial (zeroLocalCohomologyGradedPiece K I (fun v ↦ (a₀ v : ℤ))),
     (MvPolynomial.degreeComplex I a₀ : Set (Set V)) = {∅},
     Ideal.radical (I.colon {MvPolynomial.monomial a₀ (1 : K)}) = MvPolynomial.idealOfVars V K,
     MvPolynomial.IsZeroCriticalExponent I a₀].TFAE := by
  tfae_have 1 ↔ 4 := by
    rw [nontrivial_zeroLocalCohomologyGradedPiece_iff hI]
    exact ⟨fun ⟨a₁, ha₁, hcrit⟩ ↦
      (Finsupp.ext fun v ↦ Int.ofNat.inj (ha₁ v)).symm ▸ hcrit,
      fun hcrit ↦ ⟨a₀, fun _ ↦ rfl, hcrit⟩⟩
  tfae_have 2 ↔ 4 := MvPolynomial.degreeComplex_eq_iic_empty_iff hI a₀
  tfae_have 3 ↔ 4 := by rw [MvPolynomial.isZeroCriticalExponent_def]
  tfae_finish

end TakayamaAndCritical

section TakayamaComparison

/-- Comparison of `zeroLocalCohomologyGradedPiece` with Takayama's graded local cohomology piece
`localCohomology.takayamaGradedPiece hI 0 b` for every `b : V → ℤ`. -/
theorem nontrivial_zeroLocalCohomologyGradedPiece_iff_takayamaGradedPiece
    {V : Type} [Fintype V] [LinearOrder V] {K : Type u} [Field K]
    {I : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I) (b : V → ℤ) :
    Nontrivial (zeroLocalCohomologyGradedPiece K I b) ↔
      Nontrivial (localCohomology.takayamaGradedPiece hI 0 b) := by
  rw [nontrivial_zeroLocalCohomologyGradedPiece_iff hI,
    localCohomology.nontrivial_takayamaGradedPiece_zero_iff hI]
  constructor
  · rintro ⟨a₀, ha₀, hcrit⟩
    have hb : ∀ v : V, 0 ≤ b v := fun v ↦ ha₀ v ▸ Int.natCast_nonneg (a₀ v)
    have hint : MvPolynomial.intPosPart b = a₀ := by
      ext v; rw [MvPolynomial.intPosPart_apply, ← ha₀ v]; simp
    exact ⟨hb, hint ▸ hcrit⟩
  · rintro ⟨hb, hcrit⟩
    exact ⟨MvPolynomial.intPosPart b, fun v ↦ MvPolynomial.intPosPart_of_nonneg (hb v), hcrit⟩

/-- Extended Takayama degree-`0` equivalence over a finite linearly ordered vertex set `V`,
combining `zeroLocalCohomologyGradedPiece`, `localCohomology.takayamaGradedPiece`,
`MvPolynomial.degreeComplex`, `LowerSet.AugChainHomology`, the colon radical `\sqrt{I : x^{a_0}}`,
and `MvPolynomial.IsZeroCriticalExponent`. -/
theorem isZeroCriticalExponent_takayama_tfae
    {V : Type} [Fintype V] [LinearOrder V] {K : Type u} [Field K]
    {I : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I) (a₀ : V →₀ ℕ) :
    [Nontrivial (zeroLocalCohomologyGradedPiece K I (fun v ↦ (a₀ v : ℤ))),
     Nontrivial (localCohomology.takayamaGradedPiece hI 0 (fun v ↦ (a₀ v : ℤ))),
     (MvPolynomial.degreeComplex I a₀ : Set (Set V)) = {∅},
     Nontrivial ((MvPolynomial.degreeComplex I a₀).AugChainHomology K 0),
     Ideal.radical (I.colon {MvPolynomial.monomial a₀ (1 : K)}) = MvPolynomial.idealOfVars V K,
     MvPolynomial.IsZeroCriticalExponent I a₀].TFAE := by
  tfae_have 1 ↔ 2 :=
    nontrivial_zeroLocalCohomologyGradedPiece_iff_takayamaGradedPiece hI (fun v ↦ (a₀ v : ℤ))
  tfae_have 2 ↔ 6 := by
    rw [localCohomology.nontrivial_takayamaGradedPiece_zero_iff]
    have hint : MvPolynomial.intPosPart (fun v ↦ (a₀ v : ℤ)) = a₀ := by
      ext v; simp [MvPolynomial.intPosPart_apply]
    rw [hint]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun v ↦ Int.natCast_nonneg (a₀ v), h⟩⟩
  tfae_have 3 ↔ 4 :=
    (LowerSet.nontrivial_augChainHomology_zero_iff (MvPolynomial.degreeComplex I a₀) K).symm
  tfae_have 3 ↔ 6 := MvPolynomial.degreeComplex_eq_iic_empty_iff hI a₀
  tfae_have 5 ↔ 6 := by rw [MvPolynomial.isZeroCriticalExponent_def]
  tfae_finish

/-- Takayama's $a_i$-invariant formula for a monomial ideal `I ⊆ K[x_v : v ∈ V]` on a finite
linearly ordered vertex set `V`: `localCohomology.aInvariant hI i` equals the supremum of
`|a| - |F|` over `a : V →₀ ℕ` and faces `F ∈ degreeComplex I 0` disjoint from `a.support` with
`|F| ≤ i` and nonvanishing `AugChainHomology K (i - |F|)` of `(degreeComplex I a).link F`.
Note: the source paper's unshifted graded-piece equality writes `H^i_{\mathfrak{m}}(S/I)_a` in
place of the actual `a - 1_F` graded piece; both yield this exact supremum formula. -/
theorem takayama_aInvariant_formula
    {V : Type} [Fintype V] [LinearOrder V] {K : Type u} [Field K]
    {I : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I) (i : ℕ) :
    localCohomology.aInvariant hI i =
      sSup {d : WithBot ℤ | ∃ (a : V →₀ ℕ) (F : Finset V),
        F.card ≤ i ∧ Disjoint (F : Set V) (a.support : Set V) ∧
        (F : Set V) ∈ MvPolynomial.degreeComplex I 0 ∧
        Nontrivial (((MvPolynomial.degreeComplex I a).link (F : Set V)).AugChainHomology K
          (i - F.card)) ∧
        ((a.sum (fun _ k ↦ k) : ℤ) - (F.card : ℤ) : WithBot ℤ) = d} :=
  localCohomology.aInvariant_eq_sSup_takayama_formula hI i

end TakayamaComparison

section AZeroInvariant

/-- The `a_0`-invariant `a_0(S / I) \in \mathbb{Z} \cup \{-\infty\}` (`WithBot ℤ`) of a graded
quotient `S / I`, defined as `\sup \{|\mathbf{a}| : \mathbf{a} \in \mathbb{Z}^V,\;
H^0_{\mathfrak{m}}(S/I)_{\mathbf{a}} \ne 0\}`. -/
noncomputable def aZeroInvariant (K : Type*) [Field K] {V : Type*} [Fintype V]
    (I : Ideal (MvPolynomial V K)) : WithBot ℤ :=
  sSup {d : WithBot ℤ | ∃ a : V → ℤ,
    ((∑ v : V, a v : ℤ) : WithBot ℤ) = d ∧
      Nontrivial (zeroLocalCohomologyGradedPiece K I a)}

variable {K : Type*} [Field K] {V : Type*}

/-- Definitional formula for `aZeroInvariant`. -/
theorem aZeroInvariant_def [Fintype V] (I : Ideal (MvPolynomial V K)) :
    aZeroInvariant K I =
      sSup {d : WithBot ℤ | ∃ a : V → ℤ,
        ((∑ v : V, a v : ℤ) : WithBot ℤ) = d ∧
          Nontrivial (zeroLocalCohomologyGradedPiece K I a)} := by
  rfl

/-- An exponent `\mathbf{a} \in \mathbb{N}^{(V)}` is an *extremal `0`-th critical exponent* of `I`
if `\mathbf{a}` is `0`-th critical of `I` and maximizes total degree `|\mathbf{a}|` among all
`0`-th critical exponents of `I`. -/
def IsExtremalZeroCriticalExponent {R : Type*} [CommRing R] (I : Ideal (MvPolynomial V R))
    (a : V →₀ ℕ) : Prop :=
  MvPolynomial.IsZeroCriticalExponent I a ∧
    ∀ b : V →₀ ℕ, MvPolynomial.IsZeroCriticalExponent I b →
      b.sum (fun _ k ↦ k) ≤ a.sum (fun _ k ↦ k)

/-- Definitional expansion of `IsExtremalZeroCriticalExponent`. -/
theorem isExtremalZeroCriticalExponent_def {R : Type*} [CommRing R] (I : Ideal (MvPolynomial V R))
    (a : V →₀ ℕ) :
    IsExtremalZeroCriticalExponent I a =
      (MvPolynomial.IsZeroCriticalExponent I a ∧
        ∀ b : V →₀ ℕ, MvPolynomial.IsZeroCriticalExponent I b →
          b.sum (fun _ k ↦ k) ≤ a.sum (fun _ k ↦ k)) := by
  rfl

private lemma sum_cast_eq (a : V →₀ ℕ) :
    (a.sum fun _ k ↦ (k : ℤ)) = ((a.sum fun _ k ↦ k : ℕ) : ℤ) := by
  simp [Finsupp.sum, Nat.cast_sum]

private lemma aZeroInvariant_eq_sSup_critical [Fintype V] {I : Ideal (MvPolynomial V K)}
    (hI : MvPolynomial.IsMonomialIdeal I) :
    aZeroInvariant K I =
      sSup {d : WithBot ℤ | ∃ a₀ : V →₀ ℕ,
        ((a₀.sum (fun _ k ↦ k) : ℤ) : WithBot ℤ) = d ∧
          MvPolynomial.IsZeroCriticalExponent I a₀} := by
  rw [aZeroInvariant_def]; congr 1; ext d
  simp only [Set.mem_ofPred_eq, nontrivial_zeroLocalCohomologyGradedPiece_iff hI]
  constructor
  · rintro ⟨a, rfl, a₀, ha₀, hcrit⟩
    refine ⟨a₀, ?_, hcrit⟩
    congr 1
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    exact Finset.sum_congr rfl fun v _ ↦ ha₀ v
  · rintro ⟨a₀, rfl, hcrit⟩
    refine ⟨fun v ↦ (a₀ v : ℤ), ?_, a₀, fun _ ↦ rfl, hcrit⟩
    congr 1
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]

private lemma bddAbove_critical_set [Finite V] {I : Ideal (MvPolynomial V K)}
    (hI : MvPolynomial.IsMonomialIdeal I) :
    BddAbove {d : WithBot ℤ | ∃ a₀ : V →₀ ℕ,
      ((a₀.sum (fun _ k ↦ k) : ℤ) : WithBot ℤ) = d ∧
        MvPolynomial.IsZeroCriticalExponent I a₀} := by
  have : Fintype V := Fintype.ofFinite V
  refine ⟨((∑ v : V, MvPolynomial.maxGeneratorDeg I v : ℤ) : WithBot ℤ), ?_⟩
  rintro _ ⟨a₀, rfl, hcrit⟩
  rw [WithBot.coe_le_coe, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  exact Finset.sum_le_sum fun v _ ↦ Nat.cast_le.mpr
    (le_of_lt (MvPolynomial.lt_maxGeneratorDeg_of_isZeroCriticalExponent hI hcrit v))

/-- `a_0(S / I) = -\infty` (`⊥`) if and only if `I` has no `0`-th critical exponents. -/
theorem aZeroInvariant_eq_bot_iff [Fintype V] {I : Ideal (MvPolynomial V K)}
    (hI : MvPolynomial.IsMonomialIdeal I) :
    aZeroInvariant K I = ⊥ ↔ ∀ a : V →₀ ℕ, ¬ MvPolynomial.IsZeroCriticalExponent I a := by
  constructor
  · intro h a ha
    rw [aZeroInvariant_eq_sSup_critical hI] at h
    exact WithBot.coe_ne_bot
      (le_bot_iff.mp (h ▸ le_csSup (bddAbove_critical_set hI) ⟨a, rfl, ha⟩))
  · intro h
    rw [aZeroInvariant_eq_sSup_critical hI]
    exact le_bot_iff.mp (csSup_le' fun _ ⟨a, _, ha⟩ ↦ absurd ha (h a))

/-- `a_0(S / I) \ne -\infty` if and only if `I` admits at least one `0`-th critical exponent. -/
theorem aZeroInvariant_ne_bot_iff [Fintype V] {I : Ideal (MvPolynomial V K)}
    (hI : MvPolynomial.IsMonomialIdeal I) :
    aZeroInvariant K I ≠ ⊥ ↔ ∃ a : V →₀ ℕ, MvPolynomial.IsZeroCriticalExponent I a := by
  rw [ne_eq, aZeroInvariant_eq_bot_iff hI]; push Not; exact Iff.rfl

/-- Every `0`-th critical exponent `a` of `I` gives `|a| \le a_0(S / I)`. -/
theorem aZeroInvariant_ge_of_isZeroCriticalExponent [Fintype V] {I : Ideal (MvPolynomial V K)}
    (hI : MvPolynomial.IsMonomialIdeal I) {a : V →₀ ℕ}
    (ha : MvPolynomial.IsZeroCriticalExponent I a) :
    ((a.sum (fun _ k ↦ k) : ℤ) : WithBot ℤ) ≤ aZeroInvariant K I := by
  rw [aZeroInvariant_eq_sSup_critical hI]
  exact le_csSup (bddAbove_critical_set hI) ⟨a, rfl, ha⟩

/-- Upper bound `a_0(S / I) \le d` from a uniform degree bound on all `0`-th critical
exponents. -/
theorem aZeroInvariant_le_of_forall [Fintype V] {I : Ideal (MvPolynomial V K)}
    (hI : MvPolynomial.IsMonomialIdeal I) (d : ℤ)
    (h : ∀ a : V →₀ ℕ, MvPolynomial.IsZeroCriticalExponent I a →
      (a.sum (fun _ k ↦ k) : ℤ) ≤ d) :
    aZeroInvariant K I ≤ (d : WithBot ℤ) := by
  rw [aZeroInvariant_eq_sSup_critical hI]
  refine csSup_le' ?_
  rintro _ ⟨a, rfl, ha⟩
  exact WithBot.coe_le_coe.mpr (h a ha)

/-- Exact characterization `a_0(S / I) = d` for `d : ℤ`. -/
theorem aZeroInvariant_eq_coe_iff [Fintype V] {I : Ideal (MvPolynomial V K)}
    (hI : MvPolynomial.IsMonomialIdeal I) (d : ℤ) :
    aZeroInvariant K I = (d : WithBot ℤ) ↔
      (∃ a : V →₀ ℕ, MvPolynomial.IsZeroCriticalExponent I a ∧ (a.sum (fun _ k ↦ k) : ℤ) = d) ∧
        (∀ b : V →₀ ℕ, MvPolynomial.IsZeroCriticalExponent I b →
          (b.sum (fun _ k ↦ k) : ℤ) ≤ d) := by
  constructor
  · intro heq
    have hne : aZeroInvariant K I ≠ ⊥ := by rw [heq]; exact WithBot.coe_ne_bot
    obtain ⟨a₀, ha₀⟩ := (aZeroInvariant_ne_bot_iff hI).mp hne
    have hfin := MvPolynomial.finite_isZeroCriticalExponent hI
    have hne_set : {a : V →₀ ℕ | MvPolynomial.IsZeroCriticalExponent I a}.Nonempty := ⟨a₀, ha₀⟩
    obtain ⟨amax, hamax, hmax⟩ :=
      Finset.exists_max_image hfin.toFinset (fun a ↦ a.sum (fun _ k ↦ k))
        (hfin.toFinset_nonempty.mpr hne_set)
    rw [Set.Finite.mem_toFinset] at hamax
    have hall : ∀ b : V →₀ ℕ, MvPolynomial.IsZeroCriticalExponent I b →
        (b.sum fun _ k ↦ (k : ℤ)) ≤ amax.sum fun _ k ↦ (k : ℤ) := fun b hb ↦ by
      rw [sum_cast_eq, sum_cast_eq]
      exact Nat.cast_le.mpr (hmax b (hfin.mem_toFinset.mpr hb))
    have ha_eq : aZeroInvariant K I = ((amax.sum (fun _ k ↦ k) : ℤ) : WithBot ℤ) :=
      le_antisymm (aZeroInvariant_le_of_forall hI _ hall)
        (aZeroInvariant_ge_of_isZeroCriticalExponent hI hamax)
    have hdeg_eq : (amax.sum (fun _ k ↦ k) : ℤ) = d :=
      WithBot.coe_inj.mp (ha_eq.symm.trans heq)
    exact ⟨⟨amax, hamax, hdeg_eq⟩, fun b hb ↦ hdeg_eq ▸ hall b hb⟩
  · rintro ⟨⟨a, ha, hdeg⟩, hall⟩
    exact le_antisymm (aZeroInvariant_le_of_forall hI d hall)
      (hdeg ▸ aZeroInvariant_ge_of_isZeroCriticalExponent hI ha)

/-- Whenever `a_0(S / I) \ne -\infty`, `I` admits an extremal `0`-th critical exponent `a` with
`a_0(S / I) = |a|`. -/
theorem exists_isExtremalZeroCriticalExponent_of_ne_bot [Fintype V] {I : Ideal (MvPolynomial V K)}
    (hI : MvPolynomial.IsMonomialIdeal I) (hne : aZeroInvariant K I ≠ ⊥) :
    ∃ a : V →₀ ℕ, IsExtremalZeroCriticalExponent I a ∧
      aZeroInvariant K I = ((a.sum (fun _ k ↦ k) : ℤ) : WithBot ℤ) := by
  obtain ⟨a₀, ha₀⟩ := (aZeroInvariant_ne_bot_iff hI).mp hne
  have hfin := MvPolynomial.finite_isZeroCriticalExponent hI
  obtain ⟨amax, hamax, hmax⟩ :=
    Finset.exists_max_image hfin.toFinset (fun a ↦ a.sum (fun _ k ↦ k))
      (hfin.toFinset_nonempty.mpr ⟨a₀, ha₀⟩)
  rw [Set.Finite.mem_toFinset] at hamax
  have hall : ∀ b : V →₀ ℕ, MvPolynomial.IsZeroCriticalExponent I b →
      b.sum (fun _ k ↦ k) ≤ amax.sum (fun _ k ↦ k) :=
    fun b hb ↦ hmax b (hfin.mem_toFinset.mpr hb)
  have hall_z : ∀ b : V →₀ ℕ, MvPolynomial.IsZeroCriticalExponent I b →
      (b.sum fun _ k ↦ (k : ℤ)) ≤ amax.sum fun _ k ↦ (k : ℤ) := fun b hb ↦ by
    rw [sum_cast_eq, sum_cast_eq]
    exact Nat.cast_le.mpr (hall b hb)
  exact ⟨amax, ⟨hamax, hall⟩,
    le_antisymm (aZeroInvariant_le_of_forall hI _ hall_z)
      (aZeroInvariant_ge_of_isZeroCriticalExponent hI hamax)⟩

/-- If `a` is an extremal `0`-th critical exponent of `I`, then `a_0(S / I) = |a|`. -/
theorem aZeroInvariant_eq_of_isExtremalZeroCriticalExponent [Fintype V]
    {I : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I) {a : V →₀ ℕ}
    (ha : IsExtremalZeroCriticalExponent I a) :
    aZeroInvariant K I = ((a.sum (fun _ k ↦ k) : ℤ) : WithBot ℤ) :=
  (aZeroInvariant_eq_coe_iff hI _).mpr ⟨⟨a, ha.1, rfl⟩, fun b hb ↦ by
    rw [sum_cast_eq, sum_cast_eq]; exact Nat.cast_le.mpr (ha.2 b hb)⟩

/-- Induced-subcomplex restriction: if `a` is a `0`-th critical exponent of `I` supported in `W`,
then `a_0(K[x_w : w ∈ W] / I_W) \ge |a|`. -/
theorem aZeroInvariant_comap_rename_subtype_ge {I : Ideal (MvPolynomial V K)}
    (hI : MvPolynomial.IsMonomialIdeal I) {W : Set V} [Fintype W] {a : V →₀ ℕ}
    (ha : MvPolynomial.IsZeroCriticalExponent I a) (haW : (a.support : Set V) ⊆ W) :
    ((a.sum (fun _ k ↦ k) : ℤ) : WithBot ℤ) ≤
      aZeroInvariant K (Ideal.comap (MvPolynomial.rename (Subtype.val : W → V)) I) := by
  have hcritW := MvPolynomial.isZeroCriticalExponent_comap_rename_subtype hI ha haW
  have hsum :
      (a.comapDomain (Subtype.val : W → V) Subtype.val_injective.injOn).sum
        (fun _ k ↦ (k : ℤ)) = a.sum (fun _ k ↦ (k : ℤ)) := by
    have hmap : (a.comapDomain (Subtype.val : W → V) Subtype.val_injective.injOn).mapDomain
        Subtype.val = a := Finsupp.ext fun v ↦ by
      by_cases hv : v ∈ W
      · rw [show v = (⟨v, hv⟩ : W).1 from rfl,
          Finsupp.mapDomain_apply_of_injective Subtype.val_injective, Finsupp.comapDomain_apply]
      · rw [Finsupp.notMem_support_iff.mp (fun h ↦ hv (haW h))]
        exact Finsupp.mapDomain_of_notMem_range _ _ (by simpa using hv)
    conv_rhs => rw [← hmap, Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  rw [← hsum]
  exact aZeroInvariant_ge_of_isZeroCriticalExponent
    (MvPolynomial.isMonomialIdeal_comap_rename_subtype hI W) hcritW

private lemma exists_sum_minimal_le_of_mem_pow {V R : Type*} [CommSemiring R] [Nontrivial R]
    {I : Ideal (MvPolynomial V R)} (hI : MvPolynomial.IsMonomialIdeal I) :
    ∀ {n : ℕ} {a : V →₀ ℕ}, MvPolynomial.monomial a (1 : R) ∈ I ^ n →
      ∃ l : List (V →₀ ℕ), l.length = n ∧
        (∀ m ∈ l, m ∈ MvPolynomial.minimalMonomialExponents I) ∧ l.sum ≤ a
  | 0, _, _ => ⟨[], rfl, by simp, bot_le⟩
  | n + 1, a, ha => by
    rw [pow_succ] at ha
    rw [← MvPolynomial.mem_monomialUpperSet_iff] at ha
    obtain ⟨α, hα, β, hβ, hle⟩ := ((hI.pow n).mem_monomialUpperSet_mul_iff hI).mp ha
    obtain ⟨l, hlen, hlmin, hlsum⟩ := exists_sum_minimal_le_of_mem_pow hI hα
    obtain ⟨m, hm, hmβ⟩ := MvPolynomial.exists_minimalMonomialExponents_le hβ
    refine ⟨m :: l, by simp [hlen], fun x hx ↦
      (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hm) (hlmin x), ?_⟩
    rw [List.sum_cons, add_comm]; exact (add_le_add hlsum hmβ).trans hle

private lemma two_le_sum_of_mem_minimalMonomialExponents_oneDim {V R : Type*} [CommSemiring R]
    [Nontrivial R] (Δ : SimpleGraph V) {e : V →₀ ℕ}
    (he : e ∈ MvPolynomial.minimalMonomialExponents (Δ.oneDimComplex.stanleyReisnerIdeal R)) :
    2 ≤ e.sum (fun _ k ↦ k) ∧ ∀ v : V, e v ≤ 1 := by
  classical
  have hsq : MvPolynomial.IsSquarefreeMonomialIdeal (Δ.oneDimComplex.stanleyReisnerIdeal R) := by
    rw [AbstractSimplicialComplex.stanleyReisnerIdeal_def]
    exact MvPolynomial.isSquarefreeMonomialIdeal_stanleyReisnerIdeal R _
  have hv1 : ∀ v : V, e v ≤ 1 := by
    have he1 : e ∈ MvPolynomial.minimalMonomialExponents
        ((Δ.oneDimComplex.stanleyReisnerIdeal R) ^ 1) := by simpa using he
    exact fun v ↦ MvPolynomial.minimalMonomialExponent_pow_le_of_isSquarefreeMonomialIdeal
      hsq he1 v
  have hne0 : e ≠ 0 := fun h0 ↦ by
    have hmem : MvPolynomial.monomial (0 : V →₀ ℕ) (1 : R) ∈
        Δ.oneDimComplex.stanleyReisnerIdeal R := h0 ▸ he.prop
    rw [AbstractSimplicialComplex.stanleyReisnerIdeal_def, SimpleGraph.faceIdeal_oneDimComplex,
      MvPolynomial.mem_stanleyReisnerIdeal_iff] at hmem
    have h0_supp : (0 : V →₀ ℕ) ∈ (MvPolynomial.monomial (0 : V →₀ ℕ) (1 : R)).support := by
      simp
    have hnot := hmem 0 h0_supp
    rw [Finsupp.support_zero, Finset.coe_empty, SimpleGraph.mem_oneDimLowerSet_iff] at hnot
    exact hnot ⟨Set.pairwise_empty _, by simp⟩
  have hne1 : ∀ v : V, e ≠ Finsupp.single v 1 := fun v hv ↦ by
    have hmem : MvPolynomial.monomial (Finsupp.single v 1) (1 : R) ∈
        Δ.oneDimComplex.stanleyReisnerIdeal R := hv ▸ he.prop
    rw [AbstractSimplicialComplex.stanleyReisnerIdeal_def, SimpleGraph.faceIdeal_oneDimComplex,
      MvPolynomial.mem_stanleyReisnerIdeal_iff] at hmem
    have h_supp : Finsupp.single v 1 ∈
        (MvPolynomial.monomial (Finsupp.single v 1) (1 : R)).support := by
      simp
    have hnot := hmem (Finsupp.single v 1) h_supp
    have hsub : ((Finsupp.single v 1).support : Set V) ⊆ {v} := by simp
    have hsing : ({v} : Set V) ∈ Δ.oneDimLowerSet := by
      rw [SimpleGraph.mem_oneDimLowerSet_iff]
      exact ⟨by simp, by simp⟩
    exact hnot (Δ.oneDimLowerSet.lower hsub hsing)
  have hge2 : 2 ≤ e.support.card := by
    by_contra hlt
    have hle1 : e.support.card ≤ 1 := by omega
    obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hne0
    have hsub : e.support ⊆ {v} := fun w hw ↦
      Finset.mem_singleton.mpr (Finset.card_le_one.mp hle1 w hw v hv)
    apply hne1 v
    ext w
    by_cases hwv : w = v
    · subst hwv
      have hpos : 1 ≤ e w := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
      have := hv1 w; rw [Finsupp.single_eq_same]; omega
    · rw [Finsupp.single_eq_of_ne hwv]
      exact Finsupp.notMem_support_iff.mp fun hm ↦ hwv (Finset.mem_singleton.mp (hsub hm))
  refine ⟨?_, hv1⟩
  rw [Finsupp.sum]
  calc 2 ≤ e.support.card := hge2
    _ = ∑ _v ∈ e.support, 1 := by simp
    _ ≤ ∑ v ∈ e.support, e v := Finset.sum_le_sum fun v hv ↦
        Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)

/-- For any one-dimensional simplicial complex `\Delta` on a nonempty finite vertex set and any
`n \ge 2`, if `a_0(S / I_\Delta^n) \ne -\infty`, then `a_0(S / I_\Delta^n) \ge n + 1`. -/
theorem add_one_le_aZeroInvariant_pow [Fintype V] [Nonempty V] (Δ : SimpleGraph V) {n : ℕ}
    (hn : 2 ≤ n) (hne : aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) ≠ ⊥) :
    ((n + 1 : ℤ) : WithBot ℤ) ≤
      aZeroInvariant K ((Δ.oneDimComplex.stanleyReisnerIdeal K) ^ n) := by
  classical
  let I : Ideal (MvPolynomial V K) := Δ.oneDimComplex.stanleyReisnerIdeal K
  have hImon : MvPolynomial.IsMonomialIdeal I := by
    dsimp only [I]
    rw [AbstractSimplicialComplex.stanleyReisnerIdeal_def]
    exact MvPolynomial.isMonomialIdeal_stanleyReisnerIdeal K _
  obtain ⟨a, ha⟩ := (aZeroInvariant_ne_bot_iff (hImon.pow n)).mp hne
  obtain ⟨hna, hall⟩ := (MvPolynomial.isZeroCriticalExponent_iff (hImon.pow n)).mp ha
  have hdiff_bound : ∀ v : V, ∀ k : ℕ,
      MvPolynomial.monomial (a + Finsupp.single v k) (1 : K) ∈ I ^ n →
      n ≤ ∑ w ∈ Finset.univ.erase v, a w := by
    intro v k hk
    obtain ⟨l, hlen, hlmin, hlsum⟩ := exists_sum_minimal_le_of_mem_pow hImon hk
    have h_each : ∀ e ∈ MvPolynomial.minimalMonomialExponents I,
        1 ≤ ∑ w ∈ Finset.univ.erase v, e w := fun e he ↦ by
      obtain ⟨h2, hv1⟩ := two_le_sum_of_mem_minimalMonomialExponents_oneDim Δ he
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ v)] at h2
      have := hv1 v; omega
    have hlist_sum : ∀ l' : List (V →₀ ℕ),
        (∀ e ∈ l', e ∈ MvPolynomial.minimalMonomialExponents I) →
        l'.length ≤ ∑ w ∈ Finset.univ.erase v, l'.sum w := by
      intro l'
      induction l' with
      | nil => intro _; simp
      | cons e es ih =>
        intro hmem
        have h1 := h_each e (hmem e (List.mem_cons_self ..))
        have h2 := ih fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx)
        simp only [List.length_cons, List.sum_cons, Finsupp.add_apply, Finset.sum_add_distrib]
        omega
    refine le_trans (hlen ▸ hlist_sum l hlmin) (Finset.sum_le_sum fun w hw ↦ ?_)
    have hle := hlsum w
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hw), add_zero] at hle
    exact hle
  have hane : a ≠ 0 := by
    rintro rfl
    let v₀ : V := Classical.arbitrary V
    obtain ⟨k, hk⟩ := hall v₀
    have hle := hdiff_bound v₀ k (by simpa using hk)
    simp at hle; omega
  obtain ⟨v₁, hv₁⟩ := Finsupp.support_nonempty_iff.mpr hane
  obtain ⟨k, hk⟩ := hall v₁
  have hle := hdiff_bound v₁ k (by simpa using hk)
  have hdeg : n + 1 ≤ a.sum (fun _ c ↦ c) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ v₁)]
    have hv₁_pos : 1 ≤ a v₁ := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv₁)
    omega
  have hdeg_z : ((n + 1 : ℤ) : WithBot ℤ) ≤ ((a.sum (fun _ c ↦ (c : ℤ)) : ℤ) : WithBot ℤ) := by
    rw [sum_cast_eq]
    exact WithBot.coe_le_coe.mpr (by exact_mod_cast hdeg)
  exact hdeg_z.trans (aZeroInvariant_ge_of_isZeroCriticalExponent (hImon.pow n) ha)

end AZeroInvariant

section AInvariantAndDepth

/-- Identification of `aZeroInvariant K I` with Takayama's homological $a_0$-invariant
`localCohomology.aInvariant hI 0` for any monomial ideal `I` on a finite linearly ordered vertex
set `V`. -/
theorem aZeroInvariant_eq_aInvariant {V : Type} [Fintype V] [LinearOrder V] {K : Type u} [Field K]
    {I : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I) :
    aZeroInvariant K I = localCohomology.aInvariant hI 0 :=
  (aZeroInvariant_eq_sSup_critical hI).trans
    (localCohomology.aInvariant_zero_eq_sSup_critical hI).symm

/-- `aZeroInvariant K I = ⊥` if and only if `0 < (MvPolynomial.idealOfVars V K).depth (S ⧸ I)`. -/
theorem aZeroInvariant_eq_bot_iff_zero_lt_depth {V K : Type*} [Fintype V] [Field K]
    {I : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I) :
    aZeroInvariant K I = ⊥ ↔
      (0 : ℕ∞) < (MvPolynomial.idealOfVars V K).depth
        (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ I)) := by
  rw [aZeroInvariant_eq_bot_iff hI, MvPolynomial.zero_lt_idealOfVars_depth_quotient_iff hI]

/-- `aZeroInvariant K I ≠ ⊥` if and only if `(MvPolynomial.idealOfVars V K).depth (S ⧸ I) = 0`. -/
theorem aZeroInvariant_ne_bot_iff_depth_eq_zero {V K : Type*} [Fintype V] [Field K]
    {I : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I) :
    aZeroInvariant K I ≠ ⊥ ↔
      (MvPolynomial.idealOfVars V K).depth
        (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ I)) = 0 := by
  rw [aZeroInvariant_ne_bot_iff hI, MvPolynomial.idealOfVars_depth_quotient_eq_zero_iff hI]

/-- Equivalence of vanishing `a_0(S / I) = -\infty`, vanishing `H^0_{\mathfrak{m}}(S / I) = 0`,
positive depth `0 < depth_{\mathfrak{m}}(S / I)`, and absence of `0`-th critical exponents for a
monomial ideal `I ⊆ K[x_v : v ∈ V]`. -/
theorem aZeroInvariant_eq_bot_tfae {V K : Type*} [Fintype V] [Field K]
    {I : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I) :
    [aZeroInvariant K I = ⊥,
     Subsingleton ((localCohomology (MvPolynomial.idealOfVars V K) 0).obj
       (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ I))),
     (0 : ℕ∞) < (MvPolynomial.idealOfVars V K).depth
       (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ I)),
     ∀ a : V →₀ ℕ, ¬ MvPolynomial.IsZeroCriticalExponent I a].TFAE := by
  tfae_have 1 ↔ 4 := aZeroInvariant_eq_bot_iff hI
  tfae_have 2 ↔ 4 := by
    rw [← not_nontrivial_iff_subsingleton,
      MvPolynomial.nontrivial_localCohomology_zero_idealOfVars_quotient_iff hI, not_exists]
  tfae_have 3 ↔ 4 := MvPolynomial.zero_lt_idealOfVars_depth_quotient_iff hI
  tfae_finish

end AInvariantAndDepth

end Papers.arxiv_2112_04844
