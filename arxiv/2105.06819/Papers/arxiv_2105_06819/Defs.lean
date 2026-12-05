module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T K Jahfar, A V Chithra, "Construction of
   equienergetic and Randic' equienergetic graphs", arXiv:2105.06819,
   https://arxiv.org/abs/2105.06819. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GrundyDomination.Basic
public import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum
public import PaperLib.Combinatorics.SpectralGraph.GeneralizedCospectral
public import PaperLib.Combinatorics.SpectralGraph.IteratedLineGraph
public import PaperLib.Combinatorics.SpectralGraph.SubdivisionGraph
public import PaperLib.Combinatorics.WeightedSpectrum.DegreeWeighted
public import PaperLib.LinearAlgebra.Matrix.KroneckerProductSpectrum

/-!
# Core Definitions and Preliminaries for `arXiv:2105.06819v1`

Formalizes Sections 1 and 2 of T K Jahfar and A V Chithra,
*"Construction of equienergetic and Randić equienergetic graphs"* (`arXiv:2105.06819v1`):

1. **Randić spectrum, energy, and integrality**: `randicMatrix`, `randicSpectrumMultiset`,
   `randicEigenvalues`, `randicEnergy`, and `IsRandicIntegral`, reusing
   `SimpleGraph.weightedAdjMatrix SimpleGraph.randicWeight`.
2. **Equienergetic, cospectral, and reciprocal-eigenvalue predicates**: `IsNonsingular`,
   `HasPropR` (`(R)`), `HasPropSR` (`(SR)`), `HasPropNegR` (`(-R)`), `HasPropNegSR` (`(-SR)`),
   `AreEquienergetic`, `AreRandicEquienergetic`, `AreRandicCospectral`, `AreNonIsoCospectral`,
   and `AreNonIsoRandicCospectral`.
3. **Graph operations**: `shadowGraph` ($D_m(G)$) and `edgeCorona` ($G_1 \diamond G_2$), together
   with `subdivisionRandicBlock` and rank formulas for `R(S(G))`.
4. **Section 2 preliminaries**: Kronecker eigenvector multiplication (Prop. 2.1), multiplicative
   Randić matrices and energies of direct graph products `H.tensorProd G`, the Ramane–Walikar
   iterated line graph theorem (Thm. 2.1), `D_m(G)` energy and Randić energy (Prop. 2.2), and the
   regular-graph identity `ε_R(G) = ε(G) / r` (Prop. 2.3).

## Source correspondence

Corresponds to `subdivision_final.tex` (`arXiv:2105.06819v1`),
Sections 1 and 2 (``):
- Section 1 (L91–L108): `randicMatrix`, `randicSpectrumMultiset`, `randicEigenvalues`,
  `randicEnergy`, `IsRandicIntegral`, `IsNonsingular`, `HasPropR`, `HasPropSR`, `HasPropNegR`,
  `HasPropNegSR`, `AreEquienergetic`, `AreRandicEquienergetic`, `AreRandicCospectral`,
  `AreNonIsoCospectral`, `AreNonIsoRandicCospectral`.
- Section 2: Proposition 2.1 (L123–L125) → `prop_2_1_kronecker_eigenvector`; Theorem 2.1
  (L129–L131) → `thm_2_1_ramane_walikar`; Definition & Proposition 2.2 (L132–L143) →
  `shadowGraph`, `prop_2_2_energy_shadowGraph`, `prop_2_2_randicEnergy_shadowGraph`; Subdivision
  Randić rank (L148–L170) → `subdivisionRandicBlock`, `randicMatrix_subdivisionGraph`,
  `rank_subdivisionRandicBlock`, `rank_randicMatrix_subdivisionGraph`; Proposition 2.3
  (L481–L483) → `prop_2_3_randicEnergy_of_isRegularOfDegree`; Edge corona (L484–L486) →
  `edgeCorona`.

## Formalization Notes

None in Sections 1 and 2.
-/

public section

open scoped Matrix Polynomial Kronecker

namespace Papers.arxiv_2105_06819

/-! ### 1. Randić Matrix, Spectrum, Energy, and Integrality -/

section RandicSpectrum

variable {V : Type*} [Fintype V]

/-- The Randić matrix `R(G)` of a finite simple graph `G`, whose `(u, v)`-entry is
`1 / √(deg(u) * deg(v))` when `G.Adj u v` and `0` otherwise. -/
noncomputable def randicMatrix (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  G.weightedAdjMatrix SimpleGraph.randicWeight

/-- Definitional expansion of `randicMatrix`. -/
theorem randicMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    randicMatrix G = G.weightedAdjMatrix SimpleGraph.randicWeight := by rfl

/-- Entrywise evaluation of `randicMatrix`. -/
@[simp, grind =]
theorem randicMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    randicMatrix G u v =
      if G.Adj u v then 1 / Real.sqrt ((G.degree u : ℝ) * (G.degree v : ℝ)) else 0 := by rfl

/-- `randicMatrix G` is symmetric. -/
theorem isSymm_randicMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    (randicMatrix G).IsSymm :=
  G.isSymm_weightedAdjMatrix SimpleGraph.randicWeight SimpleGraph.randicWeight_comm

/-- `randicMatrix G` is real Hermitian. -/
theorem isHermitian_randicMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    (randicMatrix G).IsHermitian :=
  G.isHermitian_weightedAdjMatrix SimpleGraph.randicWeight SimpleGraph.randicWeight_comm

/-- For an `r`-regular finite simple graph with `1 ≤ r`,
`randicMatrix G = (1 / r) • G.adjMatrix ℝ`. -/
theorem randicMatrix_eq_smul_adjMatrix_of_isRegularOfDegree {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) (hreg : G.IsRegularOfDegree r) :
    randicMatrix G = (1 / (r : ℝ)) • G.adjMatrix ℝ := by
  rw [randicMatrix_def,
    G.weightedAdjMatrix_eq_smul_adjMatrix_of_isRegularOfDegree SimpleGraph.randicWeight hreg,
    SimpleGraph.randicWeight_self (le_of_lt (Nat.cast_pos.mpr hr))]

variable [DecidableEq V]

/-- The Randić spectrum multiset of `G`, defined as the real roots of `(randicMatrix G).charpoly`
counted with algebraic multiplicity. -/
noncomputable def randicSpectrumMultiset (G : SimpleGraph V) [DecidableRel G.Adj] : Multiset ℝ :=
  (randicMatrix G).charpoly.roots

/-- Definitional expansion of `randicSpectrumMultiset`. -/
theorem randicSpectrumMultiset_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    randicSpectrumMultiset G = (randicMatrix G).charpoly.roots := by rfl

/-- The ordered Randić eigenvalues of `G`, in nonincreasing order. -/
noncomputable def randicEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fin (Fintype.card V) → ℝ :=
  G.weightedAdjEigenvalues SimpleGraph.randicWeight SimpleGraph.randicWeight_comm

/-- Definitional expansion of `randicEigenvalues`. -/
theorem randicEigenvalues_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    randicEigenvalues G =
      G.weightedAdjEigenvalues SimpleGraph.randicWeight SimpleGraph.randicWeight_comm := by rfl

/-- The ordered Randić eigenvalues are antitone (nonincreasing). -/
theorem randicEigenvalues_antitone (G : SimpleGraph V) [DecidableRel G.Adj] :
    Antitone (randicEigenvalues G) :=
  G.weightedAdjEigenvalues_antitone SimpleGraph.randicWeight SimpleGraph.randicWeight_comm

/-- `randicSpectrumMultiset G` coincides with the multiset of ordered Randić eigenvalues. -/
theorem randicSpectrumMultiset_eq_map_randicEigenvalues (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    randicSpectrumMultiset G = Multiset.map (randicEigenvalues G) Finset.univ.val := by
  rw [randicSpectrumMultiset_def, randicEigenvalues_def, randicMatrix_def]
  exact G.roots_charpoly_weightedAdjMatrix SimpleGraph.randicWeight SimpleGraph.randicWeight_comm

/-- The total cardinality of `randicSpectrumMultiset G` (with multiplicity) equals `|V|`. -/
@[simp, grind =]
theorem card_randicSpectrumMultiset (G : SimpleGraph V) [DecidableRel G.Adj] :
    (randicSpectrumMultiset G).card = Fintype.card V := by
  rw [randicSpectrumMultiset_eq_map_randicEigenvalues, Multiset.card_map]
  simp

/-- Membership in `randicSpectrumMultiset G` characterizes roots of `(randicMatrix G).charpoly`. -/
theorem mem_randicSpectrumMultiset_iff (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ) :
    r ∈ randicSpectrumMultiset G ↔ (randicMatrix G).charpoly.eval r = 0 := by
  rw [randicSpectrumMultiset_def, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
    Polynomial.IsRoot.def]

/-- The characteristic polynomial of `randicMatrix G` factors over `randicSpectrumMultiset G`. -/
theorem charpoly_randicMatrix_eq_prod (G : SimpleGraph V) [DecidableRel G.Adj] :
    (randicMatrix G).charpoly =
      ((randicSpectrumMultiset G).map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
  rw [randicSpectrumMultiset_eq_map_randicEigenvalues, Multiset.map_map,
    ← Finset.prod_eq_multiset_prod, randicEigenvalues_def, randicMatrix_def]
  exact G.charpoly_weightedAdjMatrix_eq_prod SimpleGraph.randicWeight SimpleGraph.randicWeight_comm

/-- The Randić energy `ε_R(G)` of a finite simple graph `G`. -/
noncomputable def randicEnergy (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  G.degreeWeightedEnergy SimpleGraph.randicWeight

/-- Definitional expansion of `randicEnergy`. -/
theorem randicEnergy_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    randicEnergy G = G.degreeWeightedEnergy SimpleGraph.randicWeight := by rfl

/-- The Randić energy is nonnegative. -/
theorem randicEnergy_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] : 0 ≤ randicEnergy G :=
  G.degreeWeightedEnergy_nonneg SimpleGraph.randicWeight

/-- `randicEnergy G` equals `(randicMatrix G).charpolyEnergy`. -/
theorem randicEnergy_eq_charpolyEnergy (G : SimpleGraph V) [DecidableRel G.Adj] :
    randicEnergy G = (randicMatrix G).charpolyEnergy := by rfl

/-- `randicEnergy G` equals the Hermitian matrix energy of `randicMatrix G`. -/
theorem randicEnergy_eq_isHermitian_energy (G : SimpleGraph V) [DecidableRel G.Adj] :
    randicEnergy G = (isHermitian_randicMatrix G).energy :=
  G.weightedEnergy_eq_energy_of_symm SimpleGraph.randicWeight SimpleGraph.randicWeight_comm

/-- `randicEnergy G` equals `∑ i, |randicEigenvalues G i|`. -/
theorem randicEnergy_eq_sum_randicEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj] :
    randicEnergy G = ∑ i : Fin (Fintype.card V), |randicEigenvalues G i| :=
  G.weightedEnergy_eq_sum_weightedAdjEigenvalues SimpleGraph.randicWeight
    SimpleGraph.randicWeight_comm

/-- A finite simple graph `G` is Randić integral if every Randić eigenvalue is an integer. -/
def IsRandicIntegral (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.IsWeightedIntegral SimpleGraph.randicWeight

/-- Definitional expansion of `IsRandicIntegral`. -/
theorem isRandicIntegral_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsRandicIntegral G ↔ G.IsWeightedIntegral SimpleGraph.randicWeight := by rfl

/-- Characterization of `IsRandicIntegral G` via `randicSpectrumMultiset G`. -/
@[simp]
theorem isRandicIntegral_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsRandicIntegral G ↔ ∀ r ∈ randicSpectrumMultiset G, ∃ k : ℤ, r = (k : ℝ) := by
  rw [isRandicIntegral_def, SimpleGraph.isWeightedIntegral_iff, randicSpectrumMultiset_def,
    randicMatrix_def]

/-- Characterization of `IsRandicIntegral G` via ordered Randić eigenvalues. -/
theorem isRandicIntegral_iff_forall_randicEigenvalues (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsRandicIntegral G ↔ ∀ i : Fin (Fintype.card V), ∃ k : ℤ, randicEigenvalues G i = (k : ℝ) :=
  G.isWeightedIntegral_iff_forall_weightedAdjEigenvalues SimpleGraph.randicWeight
    SimpleGraph.randicWeight_comm

/-- Randić integrality transfers across equal Randić characteristic polynomials. -/
theorem isRandicIntegral_iff_of_charpoly_eq {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (h : (randicMatrix G).charpoly = (randicMatrix H).charpoly) :
    IsRandicIntegral G ↔ IsRandicIntegral H :=
  Matrix.hasIntegralSpectrum_iff_of_charpoly_eq h

section IsoInvariance

variable {W : Type*} [Fintype W] [DecidableEq W]
  {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Isomorphic finite simple graphs have equal Randić characteristic polynomials. -/
theorem Iso.charpoly_randicMatrix_eq (e : G ≃g H) :
    (randicMatrix G).charpoly = (randicMatrix H).charpoly :=
  e.charpoly_weightedAdjMatrix_eq SimpleGraph.randicWeight

/-- Isomorphic finite simple graphs have equal Randić energy. -/
theorem Iso.randicEnergy_eq (e : G ≃g H) : randicEnergy G = randicEnergy H :=
  e.weightedEnergy_eq SimpleGraph.randicWeight

/-- Isomorphic finite simple graphs agree on `IsRandicIntegral`. -/
theorem Iso.isRandicIntegral_iff (e : G ≃g H) : IsRandicIntegral G ↔ IsRandicIntegral H :=
  e.isWeightedIntegral_iff SimpleGraph.randicWeight

end IsoInvariance

end RandicSpectrum

/-! ### 2. Equienergetic, Cospectral, and Reciprocal Eigenvalue Predicates -/

section SpectralPredicates

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite simple graph `G` is nonsingular if its real adjacency matrix has nonzero determinant.
-/
def IsNonsingular (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (G.adjMatrix ℝ).det ≠ 0

/-- Definitional expansion of `IsNonsingular`. -/
theorem isNonsingular_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsNonsingular G ↔ (G.adjMatrix ℝ).det ≠ 0 := by rfl

/-- Characterization of `IsNonsingular`. -/
@[simp]
theorem isNonsingular_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsNonsingular G ↔ (G.adjMatrix ℝ).det ≠ 0 := by rfl

private lemma eval_zero_charpoly_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℝ).charpoly.eval 0 = (-1 : ℝ) ^ Fintype.card V * (G.adjMatrix ℝ).det := by
  have h := congrArg (Polynomial.eval (0 : ℝ))
    (G.charpoly_adjMatrix_eq_neg_one_pow_mul_signedAdjCharpoly ℝ)
  simpa [SimpleGraph.eval_zero_signedAdjCharpoly] using h

/-- `G` is nonsingular if and only if `0` is not in `G.spectrumMultiset`. -/
theorem isNonsingular_iff_zero_notMem (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsNonsingular G ↔ (0 : ℝ) ∉ G.spectrumMultiset := by
  rw [isNonsingular_iff, G.mem_spectrumMultiset_iff_eval_charpoly_eq_zero 0,
    eval_zero_charpoly_adjMatrix, mul_eq_zero]
  simp

/-- `G` is nonsingular if and only if `0` has eigenvalue multiplicity `0`. -/
theorem isNonsingular_iff_eigenvalueMultiplicity_zero (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsNonsingular G ↔ G.eigenvalueMultiplicity 0 = 0 := by
  rw [isNonsingular_iff_zero_notMem, ← G.count_spectrumMultiset_eq_eigenvalueMultiplicity,
    Multiset.count_eq_zero]

/-- In a nonsingular graph, every eigenvalue in `G.spectrumMultiset` is nonzero. -/
theorem IsNonsingular.ne_zero_of_mem {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsNonsingular G) {lam : ℝ} (hlam : lam ∈ G.spectrumMultiset) : lam ≠ 0 := by
  rintro rfl
  exact (isNonsingular_iff_zero_notMem G).mp hG hlam

/-- A nonsingular graph satisfies reciprocal eigenvalue property `(R)` if whenever `λ` is an
eigenvalue of `G`, so is `λ⁻¹`. -/
def HasPropR (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  IsNonsingular G ∧ ∀ lam ∈ G.spectrumMultiset, lam⁻¹ ∈ G.spectrumMultiset

/-- Definitional expansion of `HasPropR`. -/
theorem hasPropR_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasPropR G ↔ IsNonsingular G ∧ ∀ lam ∈ G.spectrumMultiset, lam⁻¹ ∈ G.spectrumMultiset :=
  Iff.rfl

/-- Membership characterization of `HasPropR`. -/
@[simp]
theorem hasPropR_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasPropR G ↔ IsNonsingular G ∧ ∀ lam ∈ G.spectrumMultiset, lam⁻¹ ∈ G.spectrumMultiset :=
  Iff.rfl

/-- Projection to nonsingularity from `HasPropR`. -/
theorem HasPropR.isNonsingular {G : SimpleGraph V} [DecidableRel G.Adj] (h : HasPropR G) :
    IsNonsingular G := h.1

/-- Projection to reciprocal closure from `HasPropR`. -/
theorem HasPropR.inv_mem {G : SimpleGraph V} [DecidableRel G.Adj] (h : HasPropR G) {lam : ℝ}
    (hlam : lam ∈ G.spectrumMultiset) : lam⁻¹ ∈ G.spectrumMultiset := h.2 lam hlam

/-- A nonsingular graph satisfies strong reciprocal eigenvalue property `(SR)` if every `λ` and
`λ⁻¹` have the same multiplicity in `G.spectrumMultiset`. -/
def HasPropSR (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  IsNonsingular G ∧ ∀ lam : ℝ, G.eigenvalueMultiplicity lam = G.eigenvalueMultiplicity lam⁻¹

/-- Definitional expansion of `HasPropSR`. -/
theorem hasPropSR_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasPropSR G ↔
      IsNonsingular G ∧ ∀ lam : ℝ, G.eigenvalueMultiplicity lam = G.eigenvalueMultiplicity lam⁻¹ :=
  Iff.rfl

/-- Multiplicity characterization of `HasPropSR`. -/
@[simp]
theorem hasPropSR_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasPropSR G ↔
      IsNonsingular G ∧ ∀ lam : ℝ, G.eigenvalueMultiplicity lam = G.eigenvalueMultiplicity lam⁻¹ :=
  Iff.rfl

/-- `HasPropSR` implies `HasPropR`. -/
theorem HasPropSR.hasPropR {G : SimpleGraph V} [DecidableRel G.Adj] (h : HasPropSR G) :
    HasPropR G := by
  refine ⟨h.1, fun lam hlam ↦ ?_⟩
  rw [← Multiset.count_pos, SimpleGraph.count_spectrumMultiset_eq_eigenvalueMultiplicity, ← h.2 lam,
    ← SimpleGraph.count_spectrumMultiset_eq_eigenvalueMultiplicity, Multiset.count_pos]
  exact hlam

/-- A nonsingular graph satisfies anti-reciprocal eigenvalue property `(-R)` if whenever `λ` is an
eigenvalue of `G`, so is `-λ⁻¹`. -/
def HasPropNegR (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  IsNonsingular G ∧ ∀ lam ∈ G.spectrumMultiset, -lam⁻¹ ∈ G.spectrumMultiset

/-- Definitional expansion of `HasPropNegR`. -/
theorem hasPropNegR_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasPropNegR G ↔ IsNonsingular G ∧ ∀ lam ∈ G.spectrumMultiset, -lam⁻¹ ∈ G.spectrumMultiset :=
  Iff.rfl

/-- Membership characterization of `HasPropNegR`. -/
@[simp]
theorem hasPropNegR_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasPropNegR G ↔ IsNonsingular G ∧ ∀ lam ∈ G.spectrumMultiset, -lam⁻¹ ∈ G.spectrumMultiset :=
  Iff.rfl

/-- A nonsingular graph satisfies strong anti-reciprocal eigenvalue property `(-SR)` if every `λ`
and `-λ⁻¹` have the same multiplicity in `G.spectrumMultiset`. -/
def HasPropNegSR (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  IsNonsingular G ∧
    ∀ lam : ℝ, G.eigenvalueMultiplicity lam = G.eigenvalueMultiplicity (-lam⁻¹)

/-- Definitional expansion of `HasPropNegSR`. -/
theorem hasPropNegSR_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasPropNegSR G ↔
      IsNonsingular G ∧
        ∀ lam : ℝ, G.eigenvalueMultiplicity lam = G.eigenvalueMultiplicity (-lam⁻¹) :=
  Iff.rfl

/-- Multiplicity characterization of `HasPropNegSR`. -/
@[simp]
theorem hasPropNegSR_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasPropNegSR G ↔
      IsNonsingular G ∧
        ∀ lam : ℝ, G.eigenvalueMultiplicity lam = G.eigenvalueMultiplicity (-lam⁻¹) :=
  Iff.rfl

/-- `HasPropNegSR` implies `HasPropNegR`. -/
theorem HasPropNegSR.hasPropNegR {G : SimpleGraph V} [DecidableRel G.Adj] (h : HasPropNegSR G) :
    HasPropNegR G := by
  refine ⟨h.1, fun lam hlam ↦ ?_⟩
  rw [← Multiset.count_pos, SimpleGraph.count_spectrumMultiset_eq_eigenvalueMultiplicity, ← h.2 lam,
    ← SimpleGraph.count_spectrumMultiset_eq_eigenvalueMultiplicity, Multiset.count_pos]
  exact hlam

section Transfer

variable {W : Type*} [Fintype W] [DecidableEq W]
  {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Nonsingularity transfers across cospectral graphs. -/
theorem isNonsingular_iff_of_areCospectral (hcos : G.AreCospectral H) :
    IsNonsingular G ↔ IsNonsingular H := by
  rw [isNonsingular_iff_zero_notMem, isNonsingular_iff_zero_notMem,
    (SimpleGraph.areCospectral_iff_spectrumMultiset_eq G H).mp hcos]

/-- Property `(R)` transfers across cospectral graphs. -/
theorem hasPropR_iff_of_areCospectral (hcos : G.AreCospectral H) : HasPropR G ↔ HasPropR H := by
  rw [hasPropR_iff, hasPropR_iff, isNonsingular_iff_of_areCospectral hcos,
    (SimpleGraph.areCospectral_iff_spectrumMultiset_eq G H).mp hcos]

/-- Property `(SR)` transfers across cospectral graphs. -/
theorem hasPropSR_iff_of_areCospectral (hcos : G.AreCospectral H) : HasPropSR G ↔ HasPropSR H := by
  simp only [hasPropSR_iff, isNonsingular_iff_of_areCospectral hcos, hcos.eigenvalueMultiplicity_eq]

/-- Property `(-R)` transfers across cospectral graphs. -/
theorem hasPropNegR_iff_of_areCospectral (hcos : G.AreCospectral H) :
    HasPropNegR G ↔ HasPropNegR H := by
  rw [hasPropNegR_iff, hasPropNegR_iff, isNonsingular_iff_of_areCospectral hcos,
    (SimpleGraph.areCospectral_iff_spectrumMultiset_eq G H).mp hcos]

/-- Property `(-SR)` transfers across cospectral graphs. -/
theorem hasPropNegSR_iff_of_areCospectral (hcos : G.AreCospectral H) :
    HasPropNegSR G ↔ HasPropNegSR H := by
  simp only [hasPropNegSR_iff, isNonsingular_iff_of_areCospectral hcos,
    hcos.eigenvalueMultiplicity_eq]

end Transfer

section RelationDefs

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Two graphs of the same order are equienergetic if they are non-isomorphic and have equal
adjacency energy. -/
def AreEquienergetic (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] : Prop :=
  Fintype.card V = Fintype.card W ∧ IsEmpty (G ≃g H) ∧ G.energy = H.energy

/-- Definitional expansion of `AreEquienergetic`. -/
theorem areEquienergetic_def (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] :
    AreEquienergetic G H ↔
      Fintype.card V = Fintype.card W ∧ IsEmpty (G ≃g H) ∧ G.energy = H.energy := Iff.rfl

/-- Characterization of `AreEquienergetic`. -/
@[simp]
theorem areEquienergetic_iff (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] :
    AreEquienergetic G H ↔
      Fintype.card V = Fintype.card W ∧ IsEmpty (G ≃g H) ∧ G.energy = H.energy := Iff.rfl

/-- Symmetry of `AreEquienergetic`. -/
theorem AreEquienergetic.symm {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (h : AreEquienergetic G H) : AreEquienergetic H G :=
  ⟨h.1.symm, ⟨fun φ ↦ h.2.1.false φ.symm⟩, h.2.2.symm⟩

/-- Two graphs of the same order are Randić equienergetic if they are non-isomorphic and have equal
Randić energy. -/
def AreRandicEquienergetic (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] : Prop :=
  Fintype.card V = Fintype.card W ∧ IsEmpty (G ≃g H) ∧ randicEnergy G = randicEnergy H

/-- Definitional expansion of `AreRandicEquienergetic`. -/
theorem areRandicEquienergetic_def (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] :
    AreRandicEquienergetic G H ↔
      Fintype.card V = Fintype.card W ∧ IsEmpty (G ≃g H) ∧ randicEnergy G = randicEnergy H :=
  Iff.rfl

/-- Characterization of `AreRandicEquienergetic`. -/
@[simp]
theorem areRandicEquienergetic_iff (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] :
    AreRandicEquienergetic G H ↔
      Fintype.card V = Fintype.card W ∧ IsEmpty (G ≃g H) ∧ randicEnergy G = randicEnergy H :=
  Iff.rfl

/-- Symmetry of `AreRandicEquienergetic`. -/
theorem AreRandicEquienergetic.symm {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (h : AreRandicEquienergetic G H) : AreRandicEquienergetic H G :=
  ⟨h.1.symm, ⟨fun φ ↦ h.2.1.false φ.symm⟩, h.2.2.symm⟩

/-- Two graphs are Randić cospectral if their Randić matrices have equal characteristic
polynomials. -/
def AreRandicCospectral (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] : Prop :=
  (randicMatrix G).charpoly = (randicMatrix H).charpoly

/-- Definitional expansion of `AreRandicCospectral`. -/
theorem areRandicCospectral_def (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] :
    AreRandicCospectral G H ↔ (randicMatrix G).charpoly = (randicMatrix H).charpoly := Iff.rfl

/-- Characterization of `AreRandicCospectral`. -/
@[simp]
theorem areRandicCospectral_iff (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] :
    AreRandicCospectral G H ↔ (randicMatrix G).charpoly = (randicMatrix H).charpoly := Iff.rfl

/-- Randić cospectrality implies equality of Randić spectrum multisets. -/
theorem AreRandicCospectral.randicSpectrumMultiset_eq {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : AreRandicCospectral G H) :
    randicSpectrumMultiset G = randicSpectrumMultiset H := by
  rw [randicSpectrumMultiset_def, randicSpectrumMultiset_def,
    (areRandicCospectral_iff G H).mp h]

/-- Randić cospectrality is equivalent to equality of Randić spectrum multisets. -/
theorem areRandicCospectral_iff_randicSpectrumMultiset_eq (G : SimpleGraph V)
    (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    AreRandicCospectral G H ↔ randicSpectrumMultiset G = randicSpectrumMultiset H := by
  refine ⟨AreRandicCospectral.randicSpectrumMultiset_eq, fun h ↦ ?_⟩
  rw [areRandicCospectral_iff, charpoly_randicMatrix_eq_prod G, charpoly_randicMatrix_eq_prod H, h]

/-- Randić cospectrality implies equal Randić energy. -/
theorem AreRandicCospectral.randicEnergy_eq {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : AreRandicCospectral G H) :
    randicEnergy G = randicEnergy H :=
  Matrix.charpolyEnergy_eq_of_charpoly_eq h

/-- Two graphs are non-isomorphic cospectral if they are non-isomorphic and adjacency cospectral.
-/
def AreNonIsoCospectral (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] : Prop :=
  IsEmpty (G ≃g H) ∧ G.AreCospectral H

/-- Characterization of `AreNonIsoCospectral`. -/
@[simp]
theorem areNonIsoCospectral_iff (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] :
    AreNonIsoCospectral G H ↔ IsEmpty (G ≃g H) ∧ G.AreCospectral H := Iff.rfl

/-- Two graphs are non-isomorphic Randić cospectral if they are non-isomorphic and Randić
cospectral. -/
def AreNonIsoRandicCospectral (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] : Prop :=
  IsEmpty (G ≃g H) ∧ AreRandicCospectral G H

/-- Characterization of `AreNonIsoRandicCospectral`. -/
@[simp]
theorem areNonIsoRandicCospectral_iff (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] :
    AreNonIsoRandicCospectral G H ↔ IsEmpty (G ≃g H) ∧ AreRandicCospectral G H := Iff.rfl

end RelationDefs

end SpectralPredicates

/-! ### 3. Shadow Graph, Edge Corona, and Subdivision Randić Block Matrix -/

section GraphOperations

/-- The `m`-shadow graph `D_m(G)` on vertex set `Fin m × V`, where `(i, u)` is adjacent to
`(j, v)` if and only if `G.Adj u v`. -/
def shadowGraph (m : ℕ) {V : Type*} (G : SimpleGraph V) : SimpleGraph (Fin m × V) where
  Adj x y := G.Adj x.2 y.2
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ G.loopless.irrefl x.2 h⟩

/-- Definitional expansion of `shadowGraph`. -/
theorem shadowGraph_def (m : ℕ) {V : Type*} (G : SimpleGraph V) :
    shadowGraph m G =
      { Adj := fun x y ↦ G.Adj x.2 y.2, symm := ⟨fun _ _ h ↦ h.symm⟩,
        loopless := ⟨fun x h ↦ G.loopless.irrefl x.2 h⟩ } := by
  rfl

/-- Adjacency characterization of `shadowGraph`. -/
@[simp, grind =]
theorem shadowGraph_adj (m : ℕ) {V : Type*} (G : SimpleGraph V) (x y : Fin m × V) :
    (shadowGraph m G).Adj x y ↔ G.Adj x.2 y.2 := by
  rfl

/-- Decidable adjacency in `shadowGraph m G`. -/
instance instDecidableRelShadowGraphAdj (m : ℕ) {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    DecidableRel (shadowGraph m G).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (G.Adj x.2 y.2))

/-- Vertex degrees in `shadowGraph m G` scale by `m`: `deg((i, u)) = m * G.degree u`. -/
@[simp]
theorem degree_shadowGraph {V : Type*} [Fintype V] (m : ℕ) (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : Fin m) (u : V) :
    (shadowGraph m G).degree (i, u) = m * G.degree u := by
  classical
  have hnb : (shadowGraph m G).neighborFinset (i, u) =
      (Finset.univ : Finset (Fin m)) ×ˢ G.neighborFinset u := by
    ext ⟨j, v⟩
    simp
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_product, Finset.card_univ,
    Fintype.card_fin, SimpleGraph.card_neighborFinset_eq_degree]

/-- The adjacency matrix of `shadowGraph m G` equals `J_{m×m}(1) ⊗ A(G)` over any semiring `R`.
-/
theorem adjMatrix_shadowGraph {V : Type*} (m : ℕ) (G : SimpleGraph V) (R : Type*) [Semiring R]
    [DecidableRel G.Adj] :
    (shadowGraph m G).adjMatrix R =
      Matrix.constMatrix (Fin m) (Fin m) (1 : R) ⊗ₖ G.adjMatrix R := by
  ext ⟨i, u⟩ ⟨j, v⟩
  by_cases h : G.Adj u v <;> simp [SimpleGraph.adjMatrix_apply, h]

/-- The Randić matrix of `shadowGraph m G` equals `J_{m×m}(1 / m) ⊗ R(G)`. -/
theorem randicMatrix_shadowGraph {V : Type*} [Fintype V] (m : ℕ) (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    randicMatrix (shadowGraph m G) =
      Matrix.constMatrix (Fin m) (Fin m) (1 / (m : ℝ)) ⊗ₖ randicMatrix G := by
  ext ⟨i, u⟩ ⟨j, v⟩
  simp only [randicMatrix_apply, shadowGraph_adj, degree_shadowGraph, Nat.cast_mul,
    Matrix.kroneckerMap_apply, Matrix.constMatrix_apply]
  by_cases huv : G.Adj u v
  · simp only [huv, ite_true]
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    calc
      1 / Real.sqrt (((m : ℝ) * G.degree u) * ((m : ℝ) * G.degree v))
          = 1 / Real.sqrt ((m : ℝ) ^ 2 * ((G.degree u : ℝ) * G.degree v)) := by ring_nf
      _ = 1 / ((m : ℝ) * Real.sqrt ((G.degree u : ℝ) * G.degree v)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm]
      _ = (1 / (m : ℝ)) * (1 / Real.sqrt ((G.degree u : ℝ) * G.degree v)) := by ring
  · simp [huv]

/-- The edge corona `G ⋄ H` of two simple graphs `G` and `H`, on vertex set `V ⊕ (G.edgeSet × W)`,
taking one copy of `G` and one copy of `H` per edge `e ∈ G.edgeSet` and joining both endpoints of
`e` to every vertex in the `e`-th copy of `H`. -/
def edgeCorona {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    SimpleGraph (V ⊕ (G.edgeSet × W)) where
  Adj x y := match x, y with
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr (e, _) => u ∈ (e : Sym2 V)
    | .inr (e, _), .inl v => v ∈ (e : Sym2 V)
    | .inr (e₁, w₁), .inr (e₂, w₂) => e₁ = e₂ ∧ H.Adj w₁ w₂
  symm := ⟨fun x y h ↦ by
    rcases x with u | ⟨e₁, w₁⟩ <;> rcases y with v | ⟨e₂, w₂⟩
    · exact h.symm
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases x with u | ⟨e, w⟩
    · exact G.loopless.irrefl u h
    · exact H.loopless.irrefl w h.2⟩

/-- Adjacency characterization of `edgeCorona` between left vertices. -/
@[simp, grind =]
theorem edgeCorona_adj_inl_inl {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (u v : V) :
    (edgeCorona G H).Adj (.inl u) (.inl v) ↔ G.Adj u v := by rfl

/-- Adjacency characterization of `edgeCorona` between a left vertex and a corona copy vertex. -/
@[simp, grind =]
theorem edgeCorona_adj_inl_inr {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (u : V)
    (e : G.edgeSet) (w : W) :
    (edgeCorona G H).Adj (.inl u) (.inr (e, w)) ↔ u ∈ (e : Sym2 V) := by rfl

/-- Adjacency characterization of `edgeCorona` between a corona copy vertex and a left vertex. -/
@[simp, grind =]
theorem edgeCorona_adj_inr_inl {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (e : G.edgeSet) (w : W) (v : V) :
    (edgeCorona G H).Adj (.inr (e, w)) (.inl v) ↔ v ∈ (e : Sym2 V) := by rfl

/-- Adjacency characterization of `edgeCorona` between two corona copy vertices. -/
@[simp, grind =]
theorem edgeCorona_adj_inr_inr {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (e₁ e₂ : G.edgeSet) (w₁ w₂ : W) :
    (edgeCorona G H).Adj (.inr (e₁, w₁)) (.inr (e₂, w₂)) ↔ e₁ = e₂ ∧ H.Adj w₁ w₂ := by rfl

/-- Decidable adjacency in `edgeCorona G H`. -/
instance instDecidableRelEdgeCoronaAdj {V W : Type*} [DecidableEq V]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    DecidableRel (edgeCorona G H).Adj := fun x y ↦ by
  rcases x with u | ⟨e₁, w₁⟩ <;> rcases y with v | ⟨e₂, w₂⟩
  · exact inferInstanceAs (Decidable (G.Adj u v))
  · exact inferInstanceAs (Decidable (u ∈ (e₂ : Sym2 V)))
  · exact inferInstanceAs (Decidable (v ∈ (e₁ : Sym2 V)))
  · exact inferInstanceAs (Decidable (e₁ = e₂ ∧ H.Adj w₁ w₂))

/-- The `V × E(G)` Randić off-diagonal block `D(G)^(-1/2) * I(G) * (2 I_q)^(-1/2)` of the
subdivision graph `S(G)`. -/
noncomputable def subdivisionRandicBlock {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V G.edgeSet ℝ :=
  Matrix.of fun v e ↦
    if v ∈ (e : Sym2 V) then 1 / Real.sqrt (2 * (G.degree v : ℝ)) else 0

/-- Definitional expansion of `subdivisionRandicBlock`. -/
theorem subdivisionRandicBlock_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    subdivisionRandicBlock G =
      Matrix.of fun v (e : G.edgeSet) ↦
        if v ∈ (e : Sym2 V) then 1 / Real.sqrt (2 * (G.degree v : ℝ)) else 0 := by rfl

/-- Entrywise formula for `subdivisionRandicBlock`. -/
@[simp, grind =]
theorem subdivisionRandicBlock_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (e : G.edgeSet) :
    subdivisionRandicBlock G v e =
      if v ∈ (e : Sym2 V) then 1 / Real.sqrt (2 * (G.degree v : ℝ)) else 0 := by rfl

/-- The Randić matrix of `G.subdivisionGraph` equals the bipartite block matrix
`bipartiteBlock (subdivisionRandicBlock G)`. -/
theorem randicMatrix_subdivisionGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    randicMatrix G.subdivisionGraph = Matrix.bipartiteBlock (subdivisionRandicBlock G) := by
  ext (u | e₁) (v | e₂)
  · simp [randicMatrix_apply, Matrix.bipartiteBlock_apply_inl_inl]
  · by_cases hu : u ∈ (e₂ : Sym2 V)
    · simp only [randicMatrix_apply, SimpleGraph.subdivisionGraph_adj_inl_inr, hu, ite_true,
        SimpleGraph.subdivisionGraph_degree_inl, SimpleGraph.subdivisionGraph_degree_inr,
        Matrix.bipartiteBlock_apply_inl_inr, subdivisionRandicBlock_apply]
      rw [Nat.cast_ofNat, mul_comm (G.degree u : ℝ) 2]
    · simp [randicMatrix_apply, hu]
  · by_cases hv : v ∈ (e₁ : Sym2 V)
    · simp only [randicMatrix_apply, SimpleGraph.subdivisionGraph_adj_inr_inl, hv, ite_true,
        SimpleGraph.subdivisionGraph_degree_inl, SimpleGraph.subdivisionGraph_degree_inr,
        Matrix.bipartiteBlock_apply_inr_inl, subdivisionRandicBlock_apply]
      rw [Nat.cast_ofNat]
    · simp [randicMatrix_apply, hv]
  · simp [randicMatrix_apply, Matrix.bipartiteBlock_apply_inr_inr]

private lemma rank_diagonal_mul_left_of_ne_zero {m n R : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [Field R] (d : m → R) (hd : ∀ i, d i ≠ 0) (M : Matrix m n R) :
    (Matrix.diagonal d * M).rank = M.rank := by
  let D : Matrix m m R := Matrix.diagonal d
  let Dinv : Matrix m m R := Matrix.diagonal fun i ↦ (d i)⁻¹
  have hL : Dinv * D = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D, Dinv, inv_mul_cancel₀ (hd i)]
    · simp [D, Dinv, hij]
  have h1 : (D * M).rank ≤ M.rank := Matrix.rank_mul_le_right D M
  have h2 : M.rank ≤ (D * M).rank := by
    calc
      M.rank = ((1 : Matrix m m R) * M).rank := by rw [Matrix.one_mul]
      _ = ((Dinv * D) * M).rank := by rw [hL]
      _ = (Dinv * (D * M)).rank := by rw [Matrix.mul_assoc]
      _ ≤ (D * M).rank := Matrix.rank_mul_le_right Dinv (D * M)
  exact le_antisymm h1 h2

private lemma rank_mul_right_diagonal_of_ne_zero {m n R : Type*}
    [Fintype n] [DecidableEq n] [Field R] (M : Matrix m n R) (d : n → R) (hd : ∀ j, d j ≠ 0) :
    (M * Matrix.diagonal d).rank = M.rank := by
  have h1 : (M * Matrix.diagonal d).rank ≤ M.rank := Matrix.rank_mul_le_left M _
  let Dinv : Matrix n n R := Matrix.diagonal fun j ↦ (d j)⁻¹
  have hR : Matrix.diagonal d * Dinv = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Dinv, mul_inv_cancel₀ (hd i)]
    · simp [Dinv, hij]
  have h2 : M.rank ≤ (M * Matrix.diagonal d).rank := by
    calc
      M.rank = (M * (1 : Matrix n n R)).rank := by rw [Matrix.mul_one]
      _ = (M * (Matrix.diagonal d * Dinv)).rank := by rw [hR]
      _ = ((M * Matrix.diagonal d) * Dinv).rank := by rw [Matrix.mul_assoc]
      _ ≤ (M * Matrix.diagonal d).rank := Matrix.rank_mul_le_left _ Dinv
  exact le_antisymm h1 h2

/-- Unconditionally, `subdivisionRandicBlock G` has the same rank as `G.vertexEdgeIncMatrix ℝ`. -/
theorem rank_subdivisionRandicBlock {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (subdivisionRandicBlock G).rank = (G.vertexEdgeIncMatrix ℝ).rank := by
  let d : V → ℝ := fun v ↦ if G.degree v = 0 then 1 else 1 / Real.sqrt (G.degree v)
  let c : G.edgeSet → ℝ := fun _ ↦ 1 / Real.sqrt 2
  have hd : ∀ v : V, d v ≠ 0 := fun v ↦ by
    by_cases hv : G.degree v = 0
    · simp [d, hv]
    · have hpos : 0 < (G.degree v : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hv)
      simp only [d, hv, ite_false]
      exact div_ne_zero one_ne_zero (Real.sqrt_ne_zero'.mpr hpos)
  have hc : ∀ _ : G.edgeSet, (1 / Real.sqrt 2 : ℝ) ≠ 0 :=
    fun _ ↦ div_ne_zero one_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hfac :
      subdivisionRandicBlock G =
        Matrix.diagonal d * G.vertexEdgeIncMatrix ℝ * Matrix.diagonal c := by
    ext v e
    simp only [subdivisionRandicBlock_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      SimpleGraph.vertexEdgeIncMatrix_apply]
    rw [Finset.sum_eq_single e (fun e' _ hne ↦ by simp [hne])
      (fun h ↦ False.elim (h (Finset.mem_univ e)))]
    rw [Finset.sum_eq_single v (fun v' _ hne ↦ by simp [hne.symm])
      (fun h ↦ False.elim (h (Finset.mem_univ v)))]
    simp only [ite_true]
    by_cases hve : v ∈ (e : Sym2 V)
    · have hvpos : 0 < G.degree v := by
        obtain ⟨s, hs⟩ := e
        induction s using Sym2.ind with
        | _ a b =>
          have hadj : G.Adj a b := G.mem_edgeSet.mp hs
          rcases Sym2.mem_iff.mp hve with rfl | rfl
          · rw [← G.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨b, (G.mem_neighborFinset v b).mpr hadj⟩
          · rw [← G.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨a, (G.mem_neighborFinset v a).mpr hadj.symm⟩
      simp only [hve, ite_true, d, hvpos.ne', ite_false, c, mul_one]
      rw [mul_comm 2 (G.degree v : ℝ), Real.sqrt_mul (Nat.cast_nonneg _)]
      ring
    · simp [hve]
  rw [hfac, rank_mul_right_diagonal_of_ne_zero _ c hc, rank_diagonal_mul_left_of_ne_zero d hd]

/-- The real rank of `randicMatrix G.subdivisionGraph` equals
`2 * (G.vertexEdgeIncMatrix ℝ).rank`. -/
theorem rank_randicMatrix_subdivisionGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (randicMatrix G.subdivisionGraph).rank = 2 * (G.vertexEdgeIncMatrix ℝ).rank := by
  rw [randicMatrix_subdivisionGraph, Matrix.rank_bipartiteBlock, rank_subdivisionRandicBlock]

end GraphOperations

/-! ### 4. Section 2 Preliminary Theorems (Prop. 2.1, Thm. 2.1, Prop. 2.2, Prop. 2.3) -/

section SectionTwoResults

/-- Kronecker product of two vectors `x : m → R` and `y : n → R`. -/
def _root_.Matrix.kroneckerVec {m n R : Type*} [Mul R] (x : m → R) (y : n → R) : m × n → R :=
  fun p ↦ x p.1 * y p.2

/-- **Proposition 2.1** (Kronecker eigenvector multiplication): if `A x = λ • x` and `B y = μ • y`
with `x ≠ 0` and `y ≠ 0`, then `x ⊗ y ≠ 0` and `(A ⊗ₖ B) *ᵥ (x ⊗ y) = (λ * μ) • (x ⊗ y)`. -/
theorem prop_2_1_kronecker_eigenvector {m n R : Type*} [Fintype m] [Fintype n] [CommRing R]
    [NoZeroDivisors R] {A : Matrix m m R} {B : Matrix n n R} {x : m → R} {y : n → R}
    {lam mu : R} (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx : A *ᵥ x = lam • x) (hy : B *ᵥ y = mu • y) :
    Matrix.kroneckerVec x y ≠ 0 ∧
      (A ⊗ₖ B) *ᵥ Matrix.kroneckerVec x y = (lam * mu) • Matrix.kroneckerVec x y := by
  refine ⟨?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hy0
    intro h
    exact mul_ne_zero hi hj (congrFun h (i, j))
  · ext ⟨i, j⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.kroneckerVec,
      Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
    have h1 : (∑ i' : m, ∑ j' : n, (A i i' * B j j') * (x i' * y j')) =
        ∑ i' : m, ∑ j' : n, (A i i' * x i') * (B j j' * y j') :=
      Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ by ring
    rw [h1, ← Finset.sum_mul_sum]
    have hxi : (∑ i' : m, A i i' * x i') = lam * x i := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hx i
    have hyj : (∑ j' : n, B j j' * y j') = mu * y j := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hy j
    rw [hxi, hyj]
    ring

/-- Adjacency matrix of the direct (tensor) product `H.tensorProd G` over any semiring `R`. -/
theorem adjMatrix_tensorProd {V₁ V₂ : Type*} (H : SimpleGraph V₁) (G : SimpleGraph V₂)
    (R : Type*) [Semiring R] [DecidableRel H.Adj] [DecidableRel G.Adj] :
    (H.tensorProd G).adjMatrix R = (H.adjMatrix R) ⊗ₖ (G.adjMatrix R) := by
  ext ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
  by_cases hH : H.Adj u₁ u₂ <;> by_cases hG : G.Adj v₁ v₂ <;>
    simp [SimpleGraph.adjMatrix_apply, hH, hG]

private lemma degree_tensorProd_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (H : SimpleGraph V₁) (G : SimpleGraph V₂) [DecidableRel H.Adj] [DecidableRel G.Adj]
    (u : V₁) (v : V₂) :
    (H.tensorProd G).degree (u, v) = H.degree u * G.degree v := by
  classical
  have hnb : (H.tensorProd G).neighborFinset (u, v) =
      H.neighborFinset u ×ˢ G.neighborFinset v := by
    ext ⟨u', v'⟩
    simp
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_product,
    SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]

/-- Unconditionally, the Randić matrix of the direct (tensor) product `H.tensorProd G` equals
`randicMatrix H ⊗ₖ randicMatrix G`. -/
theorem randicMatrix_tensorProd {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (H : SimpleGraph V₁) (G : SimpleGraph V₂) [DecidableRel H.Adj] [DecidableRel G.Adj] :
    randicMatrix (H.tensorProd G) = randicMatrix H ⊗ₖ randicMatrix G := by
  ext ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
  simp only [randicMatrix_apply, SimpleGraph.tensorProd_adj, degree_tensorProd_eq,
    Nat.cast_mul, Matrix.kroneckerMap_apply]
  by_cases hH : H.Adj u₁ u₂ <;> by_cases hG : G.Adj v₁ v₂
  · simp only [hH, hG, and_self, ite_true]
    have h1 : 0 ≤ (H.degree u₁ : ℝ) * (H.degree u₂ : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h2 : 0 ≤ (G.degree v₁ : ℝ) * (G.degree v₂ : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    calc
      1 / Real.sqrt (((H.degree u₁ : ℝ) * G.degree v₁) * (H.degree u₂ * G.degree v₂))
          = 1 / Real.sqrt (((H.degree u₁ : ℝ) * H.degree u₂) *
              ((G.degree v₁ : ℝ) * G.degree v₂)) := by ring_nf
      _ = 1 / (Real.sqrt ((H.degree u₁ : ℝ) * H.degree u₂) *
              Real.sqrt ((G.degree v₁ : ℝ) * G.degree v₂)) := by
          rw [Real.sqrt_mul h1]
      _ = (1 / Real.sqrt ((H.degree u₁ : ℝ) * H.degree u₂)) *
            (1 / Real.sqrt ((G.degree v₁ : ℝ) * G.degree v₂)) := by ring
  · simp [hH, hG]
  · simp [hH, hG]
  · simp [hH, hG]

/-- Multiplicativity of Randić energy under the graph tensor (direct) product `H.tensorProd G`. -/
theorem randicEnergy_tensorProd {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (H : SimpleGraph V₁) (G : SimpleGraph V₂)
    [DecidableRel H.Adj] [DecidableRel G.Adj] :
    randicEnergy (H.tensorProd G) = randicEnergy H * randicEnergy G := by
  rw [randicEnergy_eq_charpolyEnergy, randicMatrix_tensorProd,
    (isHermitian_randicMatrix H).charpolyEnergy_kronecker (isHermitian_randicMatrix G),
    randicEnergy_eq_charpolyEnergy, randicEnergy_eq_charpolyEnergy]

/-- **Theorem 2.1** (Ramane–Walikar 2004): if `G₁` and `G₂` are non-cospectral `r`-regular graphs
with `3 ≤ r` on the same number of vertices, then for every `2 ≤ k`, `G₁.iteratedLineGraph k` and
`G₂.iteratedLineGraph k` are `(iteratedLineDegree k r)`-regular, non-cospectral, and
equienergetic. -/
theorem thm_2_1_ramane_walikar {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {r k : ℕ}
    (hG₁ : G₁.IsRegularOfDegree r) (hG₂ : G₂.IsRegularOfDegree r)
    (hr : 3 ≤ r) (hcard : Fintype.card V₁ = Fintype.card V₂) (hncos : ¬ G₁.AreCospectral G₂)
    (hk : 2 ≤ k) :
    (G₁.iteratedLineGraph k).IsRegularOfDegree (SimpleGraph.iteratedLineDegree k r) ∧
      (G₂.iteratedLineGraph k).IsRegularOfDegree (SimpleGraph.iteratedLineDegree k r) ∧
      ¬ (G₁.iteratedLineGraph k).AreCospectral (G₂.iteratedLineGraph k) ∧
      AreEquienergetic (G₁.iteratedLineGraph k) (G₂.iteratedLineGraph k) := by
  refine ⟨hG₁.iteratedLineGraph k, hG₂.iteratedLineGraph k,
    SimpleGraph.not_areCospectral_iteratedLineGraph_of_isRegularOfDegree hG₁ hG₂ hcard hncos k,
    ⟨SimpleGraph.card_iteratedLineVerts_eq_of_isRegularOfDegree hG₁ hG₂ hcard k,
      SimpleGraph.isEmpty_iso_iteratedLineGraph_of_isRegularOfDegree hG₁ hG₂ hcard hncos k,
      SimpleGraph.energy_iteratedLineGraph_eq_of_isRegularOfDegree hG₁ hG₂ hr hcard hk⟩⟩

private lemma exists_eigenvalues_constMatrix_one {α : Type*} [Fintype α] [DecidableEq α]
    [Nonempty α] :
    let hJ : (Matrix.constMatrix α α (1 : ℝ)).IsHermitian := by ext i j; simp
    ∃ i₀ : α, hJ.eigenvalues i₀ = Fintype.card α ∧ ∀ i ≠ i₀, hJ.eigenvalues i = 0 := by
  intro hJ
  have hcard1 : (Finset.univ.filter fun i : α ↦ hJ.eigenvalues i ≠ 0).card = 1 := by
    rw [← Fintype.card_subtype, ← hJ.rank_eq_card_non_zero_eigs,
      Matrix.rank_constMatrix one_ne_zero]
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard1
  have hrest : ∀ i ≠ i₀, hJ.eigenvalues i = 0 := fun i hi ↦ by
    by_contra hne
    have hmem : i ∈ Finset.univ.filter fun j : α ↦ hJ.eigenvalues j ≠ 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
    rw [hi₀, Finset.mem_singleton] at hmem
    exact hi hmem
  refine ⟨i₀, ?_, hrest⟩
  have htr := hJ.trace_eq_sum_eigenvalues
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.constMatrix_apply, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, RCLike.ofReal_real_eq_id, id_eq] at htr
  rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ hrest i hi)
    (fun h ↦ False.elim (h (Finset.mem_univ i₀)))] at htr
  exact htr.symm

/-- Energy of a constant square matrix `constMatrix (Fin m) (Fin m) c` equals `|c| * m`. -/
theorem charpolyEnergy_constMatrix (m : ℕ) (c : ℝ) :
    (Matrix.constMatrix (Fin m) (Fin m) c).charpolyEnergy = |c| * (m : ℝ) := by
  cases m with
  | zero =>
    have hzero : Matrix.constMatrix (Fin 0) (Fin 0) c = 0 := by ext i j; exact i.elim0
    simp [hzero]
  | succ k =>
    let J : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.constMatrix (Fin (k + 1)) _ (1 : ℝ)
    let hJ : J.IsHermitian := by ext i j; simp [J]
    obtain ⟨i₀, hi₀, hrest⟩ := exists_eigenvalues_constMatrix_one (α := Fin (k + 1))
    have hJc : Matrix.constMatrix (Fin (k + 1)) (Fin (k + 1)) c = c • J := by
      ext i j; simp [J]
    have hEJ : hJ.energy = ((k + 1 : ℕ) : ℝ) := by
      rw [Matrix.IsHermitian.energy_def,
        Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hrest i hi])
          (fun h ↦ False.elim (h (Finset.mem_univ i₀))),
        hi₀, Fintype.card_fin, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [hJc, ← (hJ.smul (IsSelfAdjoint.all c)).energy_eq_charpolyEnergy, hJ.energy_smul c, hEJ]

/-- **Proposition 2.2(a)** (Vaidya–Popat 2017): the energy of the `m`-shadow graph `D_m(G)` is
`m * G.energy`. -/
theorem prop_2_2_energy_shadowGraph {V : Type*} [Fintype V] [DecidableEq V]
    (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] :
    (shadowGraph m G).energy = (m : ℝ) * G.energy := by
  have hHermJ : (Matrix.constMatrix (Fin m) (Fin m) (1 : ℝ)).IsHermitian := by ext i j; simp
  rw [SimpleGraph.energy_eq_charpolyEnergy, adjMatrix_shadowGraph,
    hHermJ.charpolyEnergy_kronecker G.isHermitian_adjMatrix_real,
    charpolyEnergy_constMatrix, abs_one, one_mul, ← SimpleGraph.energy_eq_charpolyEnergy]

/-- **Proposition 2.2(b)**: for `1 ≤ m`, the Randić energy of `D_m(G)` equals `randicEnergy G`.
-/
theorem prop_2_2_randicEnergy_shadowGraph {V : Type*} [Fintype V] [DecidableEq V]
    {m : ℕ} (hm : 1 ≤ m) (G : SimpleGraph V) [DecidableRel G.Adj] :
    randicEnergy (shadowGraph m G) = randicEnergy G := by
  have hHermJ : (Matrix.constMatrix (Fin m) (Fin m) (1 / (m : ℝ))).IsHermitian := by
    ext i j; simp
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [randicEnergy_eq_charpolyEnergy, randicMatrix_shadowGraph,
    hHermJ.charpolyEnergy_kronecker (isHermitian_randicMatrix G),
    charpolyEnergy_constMatrix, abs_of_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg m)),
    one_div_mul_cancel hm0, one_mul, randicEnergy_eq_charpolyEnergy]

/-- **Proposition 2.3** (Gu–Huang–Li 2014): if `G` is `r`-regular with `1 ≤ r`, then
`randicEnergy G = G.energy / r`. -/
theorem prop_2_3_randicEnergy_of_isRegularOfDegree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r)
    (hreg : G.IsRegularOfDegree r) :
    randicEnergy G = G.energy / (r : ℝ) := by
  have hr0 : (0 : ℝ) ≤ r := le_of_lt (Nat.cast_pos.mpr hr)
  rw [randicEnergy_def, G.weightedEnergy_eq_abs_mul_energy_of_isRegularOfDegree
    SimpleGraph.randicWeight hreg, SimpleGraph.randicWeight_self hr0,
    abs_of_nonneg (one_div_nonneg.mpr hr0), one_div_mul_eq_div]

end SectionTwoResults

end Papers.arxiv_2105_06819
