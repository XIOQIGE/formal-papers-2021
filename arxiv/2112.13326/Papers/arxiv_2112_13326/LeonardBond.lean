module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazumasa Nomura, Paul Terwilliger,
   "Compatibility and companions for Leonard pairs", arXiv:2112.13326 (v1),
   https://arxiv.org/abs/2112.13326. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.LinearAlgebra.LeonardPair.IntersectionNumbers
public import Papers.arxiv_2112_13326.MatrixBond

/-!
# Leonard Systems, Intersection Numbers, and the Leonard Bond Relation

Formalization of Section 6 (items independent of parameter-array admissibility and fundamental
constants) and Section 7 (excluding the parameter-array difference specialization `lem:ABveepre`)
of Kazumasa Nomura and Paul Terwilliger, *Compatibility and companions for Leonard pairs*
(`arXiv:2112.13326v1`), under standard Lean axioms over an arbitrary field $F$:

1. **Leonard pairs, Leonard systems, symmetries, and intersection numbers**: unit-conjugation
   characterizations of self-isomorphisms, affine transformations, simple spectrum, associated
   Leonard systems, $D_4$ and affine parameter-array transformations, dual-projection and
   Krylov-projected bases, normalized matrix representations, parameter-array formulas for $a_i$
   and $x_i$ (including the $d = 2$ formulas), and off-diagonal product comparison for systems
   sharing $(A^*, \{E^*_i\}_{i=0}^d)$.
2. **The bond relation for Leonard systems (`leonardSysAltSign`, `leonardSysBondPartner`,
   `IsLeonardSysBonded`)**: alternating-sign involution $\mathcal{S} = \sum_{i=0}^d (-1)^i E^*_i$,
   bonded partner $\Phi^\vee = (-\mathcal{S} A \mathcal{S}^{-1};
   \{\mathcal{S} E_i \mathcal{S}^{-1}\}_{i=0}^d; A^*; \{E^*_i\}_{i=0}^d)$, isomorphism with the
   negated-primary system $(-A; \{E_i\}_{i=0}^d; A^*; \{E^*_i\}_{i=0}^d)$, double-bond involution,
   characteristic-$2$ triviality, parameter-array negation, $D_4$ transformation of $\mathcal{S}$,
   and bipartite characterizations.
3. **The bond relation for Leonard pairs and matrix bridge (`leonardPairBondPartner`,
   `IsBondedLeonardPair`, `toMatrix_leonardSysAltSign`, `toMatrix_leonardPairBondPartner`)**:
   well-definedness of $A^\vee = -\mathcal{S} A \mathcal{S}^{-1}$ across all associated Leonard
   systems, symmetry and uniqueness of the Leonard-pair bond relation, bipartite self-bonding
   characterization in characteristic $\neq 2$, and compatibility
   $(A^\flat)^\vee = (A^\vee)^\flat$ with the irreducible tridiagonal matrix bond relation.

## Main declarations

- `formsLeonardPair_isomorphic_iff_exists_unit_conj`, `formsLeonardPair_affine_of_mul_ne_zero`,
  `hasSimpleSpectrum_of_formsLeonardPair`, `isLeonardSys_and_isIsomorphic_iff_exists_unit_conj`,
  `associated_leonardSys_iff`.
- `toMatrix_A_entries_of_mem_range_Estar`, `toMatrix_A_entries_of_isLeonardBasis`,
  `exists_counterexample_lem_ai0`, `toMatrix_A_of_mem_range_Estar_of_isNormalized`,
  `isLeonardBasis_and_isNormalized_krylovProjBasis`, `interX_eq_iff_splitSeq_mul_eq`,
  `interA_one_and_two_of_two`.
- `leonardSysAltSign`, `leonardSysAltSignUnit`, `leonardSysBondPartner`,
  `isIsomorphic_leonardSysBondPartner_affine`, `leonardSysBondPartner_paramArray`,
  `IsLeonardSysBonded`, `isLeonardSysBonded_ddown_iff_isBipartite_of_ringChar_ne_two`,
  `exists_counterexample_lem_bondLS4`.
- `leonardPairBondPartner`, `leonardPairBondPartner_eq`, `IsBondedLeonardPair`,
  `isBondedLeonardPair_self_iff_isBipartite_of_ringChar_ne_two`, `toMatrix_leonardSysAltSign`,
  `toMatrix_leonardPairBondPartner`, `isBondedLeonardPair_iff_isBonded_toMatrix`.

## Source correspondence

- `main.tex` (`arXiv:2112.13326v1`), Section 6 (`\label{sec:LP}`,
  lines 1158–2015):
  - `\label{lem:SASinv}` (lines 1168–1184): `formsLeonardPair_isomorphic_iff_exists_unit_conj`.
  - `\label{lem:affineLP}` (lines 1186–1192): `formsLeonardPair_affine_of_mul_ne_zero`.
  - `\label{lem:mfree}` (lines 1198–1203): `hasSimpleSpectrum_of_formsLeonardPair`.
  - `\label{lem:LSiso}` (lines 1268–1289): `isLeonardSys_and_isIsomorphic_iff_exists_unit_conj`.
  - `\label{lem:LSequiv}` (lines 1324–1331): `associated_leonardSys_iff`.
  - `\label{lem:parrayrelative}` (lines 1573–1589): `paramArray_dual_down_ddown`.
  - `\label{lem:affineparam}` (lines 1592–1606): `isLeonardSys_and_paramArray_affine`.
  - `\label{lem:aithi}` (lines 1618–1627): `sum_interA_eq_sum_theta_of_leonardSys`.
  - `\label{lem:aiD}` (lines 1629–1643): `interA_down_and_ddown`.
  - `\label{lem:standardbasis}` (lines 1645–1650): `exists_dualProjBasis_of_mem_range_E_zero`.
  - `\label{lem:bicipre}` (lines 1654–1659): `trace_Estar_mul_E_zero_ne_zero_of_leonardSys`.
  - `\label{lem:aibici0}` (lines 1673–1693): `toMatrix_dualProjBasis_A_and_Astar`.
  - `\label{lem:aibici}` (lines 1696–1708): `interB_interC_ne_zero_and_row_sum`.
  - `\label{lem:xiD}` (lines 1728–1742): `interX_down_and_ddown`.
  - `\label{lem:ai0}` (lines 1744–1756): `toMatrix_A_entries_of_mem_range_Estar`,
    `toMatrix_A_entries_of_isLeonardBasis`, `exists_counterexample_lem_ai0`.
  - `\label{cor:aixi0}` (lines 1759–1780): `toMatrix_A_of_mem_range_Estar_of_isNormalized`.
  - `\label{lem:aixi0}` (lines 1782–1789): `isLeonardBasis_and_isNormalized_krylovProjBasis`.
  - `\label{lem:xibici}` (lines 1791–1796): `interX_eq_interB_mul_interC_of_leonardSys`.
  - `\label{lem:aiparam}` (lines 1798–1810): `interA_eq_of_firstSplitSeq`.
  - `\label{lem:a0th0}` (lines 1812–1824): `interA_eq_of_secondSplitSeq`.
  - `\label{lem:a0ad}` (lines 1829–1852): `splitSeq_endpoints_and_interA_last_of_interA_zero`.
  - `\label{lem:xiparam}` (lines 1868–1878): `interX_eq_mul_div_tauPoly_etaPoly`.
  - `\label{lem:simLS2c}` (lines 1880–1898): `interX_eq_iff_splitSeq_mul_eq`.
  - `\label{lem:airelative}` (lines 1973–1983): `isBipartite_down_ddown`.
  - `\label{lem:d2param}` (lines 1997–2014): `interA_one_eq_of_two`, `interA_two_eq_of_two`,
    `interA_one_and_two_of_two`.
- `main.tex` (`arXiv:2112.13326v1`), Section 7
  (`\label{sec:bondLP}`, lines 2036–2296, excluding `\label{lem:ABveepre}`):
  - `\label{def:veeLS}` (lines 2046–2050): `leonardSysAltSign`, `leonardSysAltSign_def`.
  - `\label{note:veeLS}` (lines 2052–2056): `leonardSysAltSign_mul_self`, `leonardSysAltSignUnit`,
    `coe_leonardSysAltSignUnit`, `coe_inv_leonardSysAltSignUnit`.
  - `\label{lem:veeLS0}` (lines 2058–2075): `leonardSysBondPartner`, `leonardSysBondPartner_def`,
    `isLeonardSys_leonardSysBondPartner`, `isIsomorphic_leonardSysBondPartner_affine`,
    `isIsomorphic_leonardSysBondPartner_neg`.
  - `\label{note:veeLS2}` (lines 2077–2081): `leonardSysBondPartner_leonardSysBondPartner`.
  - `\label{note:veeLS2b}` (lines 2083–2088): `leonardSysAltSign_of_charTwo`,
    `leonardSysAltSign_of_ringChar_eq_two`, `leonardSysBondPartner_of_charTwo`,
    `leonardSysBondPartner_of_ringChar_eq_two`.
  - `\label{def:bondLS}` (lines 2091–2095): `IsLeonardSysBonded`, `isLeonardSysBonded_def`,
    `isLeonardSysBonded_iff`, `isLeonardSysBonded_leonardSysBondPartner`.
  - `\label{note:veeLS3}` (lines 2097–2101): `IsLeonardSysBonded.symm`, `isLeonardSysBonded_comm`.
  - `\label{note:veeLS4}` (lines 2103–2107): `existsUnique_isLeonardSysBonded`.
  - `\label{lem:bondLS4}` (lines 2109–2124): `isLeonardSysBonded_self_of_charTwo`,
    `isLeonardSysBonded_self_of_ringChar_eq_two`, `not_isLeonardSysBonded_self_of_one_le`,
    `exists_counterexample_lem_bondLS4`, `leonardSysBondPartner_A_eq_self_iff_isBipartite`,
    `isLeonardSysBonded_ddown_iff_isBipartite_of_ringChar_ne_two`,
    `isLeonardSysBonded_self_iff_of_ringChar_ne_two`.
  - `\label{lem:parrayPhivee}` (lines 2126–2145): `leonardSysBondPartner_paramArray`,
    `leonardSysBondPartner_theta`, `leonardSysBondPartner_thetaStar`,
    `leonardSysBondPartner_firstSplitSeq`, `leonardSysBondPartner_secondSplitSeq`.
  - `\label{lem:veeLS1}` (lines 2150–2158): `leonardSysAltSign_down`, `leonardSysAltSign_ddown`.
  - `\label{lem:veeLS2}` (lines 2161–2172): `leonardSysAltSign_conj_eq_of_associated`.
  - `\label{def:veeLP}` (lines 2176–2183): `leonardPairBondPartner`, `leonardPairBondPartner_def`,
    `leonardPairBondPartner_eq`, `leonardPairBondPartner_eq_neg_conj`.
  - `\label{note:veeLP5}` (lines 2185–2189): `leonardPairBondPartner_leonardPairBondPartner`.
  - `\label{note:veeLP6}` (lines 2191–2196): `leonardPairBondPartner_of_charTwo`,
    `leonardPairBondPartner_of_ringChar_eq_two`.
  - `\label{lem:veeLP}` (lines 2198–2207): `formsLeonardPair_leonardPairBondPartner`,
    `isLeonardPairIso_neg_leonardPairBondPartner`.
  - `\label{note:veeLPSL}` (lines 2209–2213): `leonardSysBondPartner_associated`.
  - `\label{def:bondLP}` (lines 2215–2219): `IsBondedLeonardPair`, `isBondedLeonardPair_def`,
    `isBondedLeonardPair_iff`, `isBondedLeonardPair_leonardPairBondPartner`.
  - `\label{note:bondLP}` (lines 2221–2225): `IsBondedLeonardPair.symm`,
    `isBondedLeonardPair_comm`.
  - `\label{note:bondLPunique}` (lines 2227–2231): `existsUnique_isBondedLeonardPair`.
  - `\label{lem:bondLP3}` (lines 2234–2249): `isBondedLeonardPair_self_of_charTwo`,
    `isBondedLeonardPair_self_of_ringChar_eq_two`,
    `isBondedLeonardPair_self_iff_isBipartite_of_ringChar_ne_two`.
  - Matrix bridge (lines 2281–2296): `toMatrix_leonardSysAltSign`,
    `toMatrix_leonardSysAltSign_of_isLeonardBasis`, `toMatrix_leonardSysBondPartner_A`,
    `toMatrix_leonardPairBondPartner`, `isBondedLeonardPair_iff_isBonded_toMatrix`.

## Formalization notes

1. **`\label{lem:ai0}` (`arXiv:2112.13326v1`, Section 6, lines 1744–1756)**: The stated hypothesis
   assumes only that $M$ represents $A$ with respect to a basis $\{v_i\}_{i=0}^d$ satisfying
   Definition 6.1(i) (`IsLeonardBasis Φ.Astar Φ.A b`), without specifying $v_i \in E^*_i V$ as in
   the cited source `[T:qRacah, Lemma 7.2]`. Reversing a Definition 6.1(i) basis yields another
   Definition 6.1(i) basis adapted to $\Phi^\downarrow$ ($v_i \in E^*_{d-i} V$), for which
   $M_{i, i} = a_{d-i}$ and $M_{i, i-1} M_{i-1, i} = x_{d-i+1}$ (`exists_counterexample_lem_ai0`
   exhibits a diameter $d = 1$ Leonard system over $\mathbb{Q}$ with $M_{0, 0} \neq a_0$). We
   prove both the $E^*$-adapted statement `toMatrix_A_entries_of_mem_range_Estar` and the
   unrestricted Definition 6.1(i) disjunction `toMatrix_A_entries_of_isLeonardBasis` (likewise at
   line 2292, $\mathcal{S}^\flat = \mathbb{S}$ holds when $v_i \in E^*_i V$ via
   `toMatrix_leonardSysAltSign`, while $(A^\flat)^\vee = (A^\vee)^\flat$ holds for every
   Definition 6.1(i) basis via `toMatrix_leonardPairBondPartner`).
2. **`\label{lem:bondLS4}` (`arXiv:2112.13326v1`, Section 7, lines 2109–2124)**: When
   $\mathrm{Char}(\mathbb{F}) \neq 2$ and $d \ge 1$, no Leonard system $\Phi$ is bonded to itself
   (`not_isLeonardSysBonded_self_of_one_le`): by `\label{lem:parrayPhivee}`, $\Phi^\vee$ has
   eigenvalue sequence $\{-\theta_i\}_{i=0}^d$, so $\Phi^\vee = \Phi$ would force $\theta_i = 0$
   for all $i$, contradicting $\theta_0 \neq \theta_1$ (`exists_counterexample_lem_bondLS4` gives
   a diameter $d = 1$ bipartite Leonard system over $\mathbb{Q}$ with $\Phi^\vee \neq \Phi$). When
   $\Phi$ is bipartite in characteristic $\neq 2$, the primary operator satisfies
   $(\Phi^\vee).A = \Phi.A$ (`leonardSysBondPartner_A_eq_self_iff_isBipartite`, which makes the
   Leonard-pair counterpart `\label{lem:bondLP3}` hold verbatim), while conjugation by
   $\mathcal{S}$ reverses $\{E_i\}_{i=0}^d$, giving the exact equivalence
   $\Phi^\vee = \Phi^\Downarrow \iff \Phi$ is bipartite for all $d \ge 0$
   (`isLeonardSysBonded_ddown_iff_isBipartite_of_ringChar_ne_two`).
-/

@[expose] public section

namespace Papers.arxiv_2112_13326

open Finset Matrix Module.End Polynomial

private def conjUnitAlgEquiv {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (S : (Module.End F V)ˣ) : Module.End F V ≃ₐ[F] Module.End F V where
  toFun X := (S : Module.End F V) * X * (↑S⁻¹ : Module.End F V)
  invFun X := (↑S⁻¹ : Module.End F V) * X * (S : Module.End F V)
  left_inv X := by simp [mul_assoc]
  right_inv X := by simp [mul_assoc]
  map_mul' X Y := by
    simp only [mul_assoc]; congr 1
    rw [← mul_assoc (↑S⁻¹ : Module.End F V), Units.inv_mul, one_mul]
  map_add' X Y := by rw [mul_add, add_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one,
      Units.mul_inv]

private lemma two_ne_zero_of_ringChar_ne_two {F : Type*} [Field F] (hc : ringChar F ≠ 2) :
    (2 : F) ≠ 0 := fun h20 ↦ by
  have hdiv : ringChar F ∣ 2 := (ringChar.spec F 2).mp (by simpa [Nat.cast_ofNat] using h20)
  rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | hzero
  · exact hc ((Nat.dvd_prime Nat.prime_two).mp hdiv |>.resolve_left hp.ne_one)
  · rw [hzero] at hdiv; exact absurd (zero_dvd_iff.mp hdiv) (by decide)

section LeonardPairsAndSystems

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {d : ℕ}

/-- Given a Leonard pair $(A, A^*)$ on $V$, an endomorphism pair $(B, B^*)$ on $V$ is a Leonard
pair isomorphic to $(A, A^*)$ if and only if $(B, B^*)$ is conjugate to $(A, A^*)$ by an
invertible endomorphism $S \in \mathrm{End}_F(V)^\times$. -/
theorem formsLeonardPair_isomorphic_iff_exists_unit_conj {A Astar B Bstar : Module.End F V}
    (hLP : FormsLeonardPair A Astar) :
    (FormsLeonardPair B Bstar ∧ IsLeonardPairIso A Astar B Bstar) ↔
      ∃ S : (Module.End F V)ˣ,
        B = (S : Module.End F V) * A * (↑S⁻¹ : Module.End F V) ∧
          Bstar = (S : Module.End F V) * Astar * (↑S⁻¹ : Module.End F V) :=
  formsLeonardPair_and_isLeonardPairIso_iff_exists_unit_conj hLP

/-- If $(A, A^*)$ is a Leonard pair on $V$ and $\xi \xi^* \neq 0$, then
$(\xi A + \zeta I, \xi^* A^* + \zeta^* I)$ is a Leonard pair on $V$. -/
theorem formsLeonardPair_affine_of_mul_ne_zero {A Astar : Module.End F V}
    (hLP : FormsLeonardPair A Astar) {ξ ξstar : F} (ζ ζstar : F) (hξ : ξ * ξstar ≠ 0) :
    FormsLeonardPair (ξ • A + algebraMap F (Module.End F V) ζ)
      (ξstar • Astar + algebraMap F (Module.End F V) ζstar) :=
  hLP.affine ζ ζstar (left_ne_zero_of_mul hξ) (right_ne_zero_of_mul hξ)

/-- Both operators of a Leonard pair on a finite-dimensional vector space $V$ have simple
spectrum. -/
theorem hasSimpleSpectrum_of_formsLeonardPair [FiniteDimensional F V]
    {A Astar : Module.End F V} (hLP : FormsLeonardPair A Astar) :
    A.HasSimpleSpectrum ∧ Astar.HasSimpleSpectrum :=
  ⟨hLP.hasSimpleSpectrum_left, hLP.hasSimpleSpectrum_right⟩

/-- Given a Leonard system $\Phi$ on $V$, a tuple $(B; \{E'_i\}_{i=0}^d; B^*; \{E^{*\prime}_i\})$
in $\mathrm{End}_F(V)$ forms a Leonard system isomorphic to $\Phi$ if and only if it is obtained
from $\Phi$ by conjugation by a unit $S \in \mathrm{End}_F(V)^\times$. -/
theorem isLeonardSys_and_isIsomorphic_iff_exists_unit_conj (Φ : LeonardSys F V d)
    (B : Module.End F V) (E' : Fin (d + 1) → Module.End F V)
    (Bstar : Module.End F V) (Estar' : Fin (d + 1) → Module.End F V) :
    (∃ h : IsLeonardSys B E' Bstar Estar',
      Φ.IsIsomorphic (LeonardSys.ofIsLeonardSys h)) ↔
      ∃ S : (Module.End F V)ˣ,
        (S : Module.End F V) * Φ.A * (↑S⁻¹ : Module.End F V) = B ∧
          (S : Module.End F V) * Φ.Astar * (↑S⁻¹ : Module.End F V) = Bstar ∧
          (∀ i : Fin (d + 1),
            (S : Module.End F V) * Φ.E i * (↑S⁻¹ : Module.End F V) = E' i) ∧
          (∀ i : Fin (d + 1),
            (S : Module.End F V) * Φ.Estar i * (↑S⁻¹ : Module.End F V) = Estar' i) := by
  constructor
  · rintro ⟨h, hiso⟩
    rcases (Φ.isIsomorphic_self_iff_exists_unit_conj (LeonardSys.ofIsLeonardSys h)).mp hiso with
      ⟨S, hA, hAs, hE, hEs⟩
    exact ⟨S, hA.symm, hAs.symm, fun i ↦ (hE i).symm, fun i ↦ (hEs i).symm⟩
  · rintro ⟨S, rfl, rfl, hE, hEs⟩
    let Ψ := Φ.mapAlgEquiv (conjUnitAlgEquiv S)
    have hEqE : Ψ.E = E' := funext hE
    have hEqEs : Ψ.Estar = Estar' := funext hEs
    have hLS : IsLeonardSys Ψ.A E' Ψ.Astar Estar' := hEqE ▸ hEqEs ▸ Ψ.isLeonardSys
    refine ⟨hLS, conjUnitAlgEquiv S, rfl, rfl, fun i ↦ hE i, fun i ↦ hEs i⟩

/-- Given a Leonard system $\Phi$ associated with $(A, A^*)$, the Leonard systems of diameter $d$
associated with $(A, A^*)$ are precisely $\Phi$, $\Phi^\downarrow$, $\Phi^\Downarrow$, and
$\Phi^{\downarrow\Downarrow}$. -/
theorem associated_leonardSys_iff {A Astar : Module.End F V} {Φ : LeonardSys F V d}
    (hA : Φ.A = A) (hAstar : Φ.Astar = Astar) (Φ' : LeonardSys F V d) :
    (Φ'.A = A ∧ Φ'.Astar = Astar) ↔
      (Φ' = Φ ∨ Φ' = Φ.down ∨ Φ' = Φ.ddown ∨ Φ' = Φ.down.ddown) := by
  refine ⟨fun ⟨hA', hAs'⟩ ↦ Φ.eq_of_associated (hA'.trans hA.symm) (hAs'.trans hAstar.symm), ?_⟩
  rintro (rfl | rfl | rfl | rfl) <;> exact ⟨hA, hAstar⟩

/-- Parameter arrays of $\Phi^*$, $\Phi^\downarrow$, and $\Phi^\Downarrow$ in terms of the
parameter array of $\Phi$. -/
theorem paramArray_dual_down_ddown (Φ : LeonardSys F V d) :
    Φ.dual.paramArray =
        ⟨Φ.thetaStar, Φ.theta, Φ.firstSplitSeq, Φ.secondSplitSeq ∘ Fin.rev⟩ ∧
      Φ.down.paramArray =
        ⟨Φ.theta, Φ.thetaStar ∘ Fin.rev, Φ.secondSplitSeq ∘ Fin.rev,
          Φ.firstSplitSeq ∘ Fin.rev⟩ ∧
      Φ.ddown.paramArray =
        ⟨Φ.theta ∘ Fin.rev, Φ.thetaStar, Φ.secondSplitSeq, Φ.firstSplitSeq⟩ :=
  ⟨Φ.dual_paramArray, Φ.down_paramArray, Φ.ddown_paramArray⟩

/-- For $\xi \xi^* \neq 0$, $(\xi A + \zeta I; \{E_i\}; \xi^* A^* + \zeta^* I; \{E^*_i\})$ is a
Leonard system with parameter array $(\{\xi \theta_i + \zeta\}; \{\xi^* \theta^*_i + \zeta^*\};
\{\xi \xi^* \varphi_i\}; \{\xi \xi^* \phi_i\})$. -/
theorem isLeonardSys_and_paramArray_affine (Φ : LeonardSys F V d) {ξ ξstar : F} (ζ ζstar : F)
    (hξ : ξ * ξstar ≠ 0) :
    IsLeonardSys (ξ • Φ.A + algebraMap F (Module.End F V) ζ) Φ.E
        (ξstar • Φ.Astar + algebraMap F (Module.End F V) ζstar) Φ.Estar ∧
      (Φ.affine ξ ζ ξstar ζstar (left_ne_zero_of_mul hξ) (right_ne_zero_of_mul hξ)).paramArray =
        ⟨fun i ↦ ξ * Φ.theta i + ζ, fun i ↦ ξstar * Φ.thetaStar i + ζstar,
          fun i ↦ ξ * ξstar * Φ.firstSplitSeq i, fun i ↦ ξ * ξstar * Φ.secondSplitSeq i⟩ :=
  ⟨(Φ.affine ξ ζ ξstar ζstar (left_ne_zero_of_mul hξ) (right_ne_zero_of_mul hξ)).isLeonardSys,
    Φ.affine_paramArray ξ ζ ξstar ζstar (left_ne_zero_of_mul hξ) (right_ne_zero_of_mul hξ)⟩

end LeonardPairsAndSystems

section IntersectionNumberProperties

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {d : ℕ}

/-- Trace sum identity $\sum_{i=0}^d a_i = \sum_{i=0}^d \theta_i$ for a Leonard system $\Phi$. -/
theorem sum_interA_eq_sum_theta_of_leonardSys (Φ : LeonardSys F V d) :
    ∑ i : Fin (d + 1), Φ.interA i = ∑ i : Fin (d + 1), Φ.theta i :=
  Φ.sum_interA_eq_sum_theta

/-- Behavior of the diagonal intersection numbers $a_i$ under $\Phi^\downarrow$ and
$\Phi^\Downarrow$: $a^\downarrow_i = a_{d-i}$ and $a^\Downarrow_i = a_i$. -/
theorem interA_down_and_ddown (Φ : LeonardSys F V d) :
    (∀ i : Fin (d + 1), Φ.down.interA i = Φ.interA (Fin.rev i)) ∧
      (∀ i : Fin (d + 1), Φ.ddown.interA i = Φ.interA i) :=
  ⟨Φ.down_interA, Φ.ddown_interA⟩

/-- For any nonzero $u \in E_0 V$, the vectors $\{E^*_i u\}_{i=0}^d$ form a basis of $V$. -/
theorem exists_dualProjBasis_of_mem_range_E_zero (Φ : LeonardSys F V d) {u : V}
    (hu_mem : u ∈ LinearMap.range (Φ.E 0)) (hu_ne : u ≠ 0) :
    ∃ b : Module.Basis (Fin (d + 1)) F V, ∀ i : Fin (d + 1), b i = Φ.Estar i u :=
  ⟨Φ.dualProjBasis hu_mem hu_ne, Φ.dualProjBasis_apply hu_mem hu_ne⟩

/-- Nonvanishing trace $\mathrm{tr}(E^*_i E_0) \neq 0$ for all $0 \le i \le d$. -/
theorem trace_Estar_mul_E_zero_ne_zero_of_leonardSys (Φ : LeonardSys F V d) (i : Fin (d + 1)) :
    LinearMap.trace F V (Φ.Estar i * Φ.E 0) ≠ 0 :=
  Φ.trace_Estar_mul_E_zero_ne_zero i

/-- Matrices representing $A$ and $A^*$ in the dual-projection basis $\{E^*_i u\}_{i=0}^d$
($0 \neq u \in E_0 V$): $A$ has diagonal $a_i$, superdiagonal $b_k$, subdiagonal $c_{k+1}$, and
zeros elsewhere, while $A^*$ is $\mathrm{diag}(\theta^*_0, \dots, \theta^*_d)$. -/
theorem toMatrix_dualProjBasis_A_and_Astar (Φ : LeonardSys F V d) {u : V}
    (hu_mem : u ∈ LinearMap.range (Φ.E 0)) (hu_ne : u ≠ 0) :
    (∀ i : Fin (d + 1),
        LinearMap.toMatrix (Φ.dualProjBasis hu_mem hu_ne) (Φ.dualProjBasis hu_mem hu_ne)
          Φ.A i i = Φ.interA i) ∧
      (∀ k : Fin d,
        LinearMap.toMatrix (Φ.dualProjBasis hu_mem hu_ne) (Φ.dualProjBasis hu_mem hu_ne)
          Φ.A k.castSucc k.succ = Φ.interB k) ∧
      (∀ k : Fin d,
        LinearMap.toMatrix (Φ.dualProjBasis hu_mem hu_ne) (Φ.dualProjBasis hu_mem hu_ne)
          Φ.A k.succ k.castSucc = Φ.interC k) ∧
      (∀ i j : Fin (d + 1), 1 < |(i : ℤ) - (j : ℤ)| →
        LinearMap.toMatrix (Φ.dualProjBasis hu_mem hu_ne) (Φ.dualProjBasis hu_mem hu_ne)
          Φ.A i j = 0) ∧
      LinearMap.toMatrix (Φ.dualProjBasis hu_mem hu_ne) (Φ.dualProjBasis hu_mem hu_ne) Φ.Astar =
        diagonal Φ.thetaStar :=
  ⟨Φ.toMatrix_A_dualProjBasis_diag hu_mem hu_ne,
    Φ.toMatrix_A_dualProjBasis_superdiag hu_mem hu_ne,
    Φ.toMatrix_A_dualProjBasis_subdiag hu_mem hu_ne,
    fun _ _ hij ↦ Φ.toMatrix_A_dualProjBasis_eq_zero_of_dist_gt_one hu_mem hu_ne hij,
    Φ.toMatrix_Astar_dualProjBasis hu_mem hu_ne⟩

/-- Nonvanishing of $b_k$ and $c_{k+1}$ together with the row-sum identity
$c_i + a_i + b_i = \theta_0$ ($0 \le i \le d$, with $c_0 = 0$ and $b_d = 0$). -/
theorem interB_interC_ne_zero_and_row_sum (Φ : LeonardSys F V d) :
    (∀ k : Fin d, Φ.interB k ≠ 0) ∧ (∀ k : Fin d, Φ.interC k ≠ 0) ∧
      ∀ i : Fin (d + 1),
        (if hi0 : 0 < (i : ℕ) then Φ.interC ⟨(i : ℕ) - 1, by omega⟩ else 0) + Φ.interA i +
          (if hid : (i : ℕ) < d then Φ.interB ⟨(i : ℕ), hid⟩ else 0) = Φ.theta 0 :=
  ⟨Φ.interB_ne_zero, Φ.interC_ne_zero, Φ.interC_add_interA_add_interB⟩

/-- Behavior of the off-diagonal invariants $x_i$ under $\Phi^\downarrow$ and $\Phi^\Downarrow$:
$x^\downarrow_i = x_{d-i+1}$ and $x^\Downarrow_i = x_i$. -/
theorem interX_down_and_ddown (Φ : LeonardSys F V d) :
    (∀ k : Fin d, Φ.down.interX k = Φ.interX (Fin.rev k)) ∧
      (∀ k : Fin d, Φ.ddown.interX k = Φ.interX k) :=
  ⟨Φ.down_interX, Φ.ddown_interX⟩

/-- In any basis $b$ of $V$ adapted to $\{E^*_i\}_{i=0}^d$ ($b_i \in E^*_i V$ for all $i$), the
matrix $M$ representing $A$ satisfies $M_{i, i} = a_i$ ($0 \le i \le d$) and
$M_{i, i-1} M_{i-1, i} = x_i$ ($1 \le i \le d$). -/
theorem toMatrix_A_entries_of_mem_range_Estar (Φ : LeonardSys F V d)
    {b : Module.Basis (Fin (d + 1)) F V}
    (hb : ∀ i : Fin (d + 1), b i ∈ LinearMap.range (Φ.Estar i)) :
    (∀ i : Fin (d + 1), LinearMap.toMatrix b b Φ.A i i = Φ.interA i) ∧
      (∀ k : Fin d, LinearMap.toMatrix b b Φ.A k.succ k.castSucc *
        LinearMap.toMatrix b b Φ.A k.castSucc k.succ = Φ.interX k) :=
  ⟨Φ.toMatrix_A_diag_of_mem_range_Estar hb,
    Φ.toMatrix_A_subdiag_mul_superdiag_of_mem_range_Estar hb⟩

/-- In an arbitrary Leonard basis $b$ where $A^*$ is diagonal and $A$ is irreducible tridiagonal,
either $M_{i, i} = a_i$ and $M_{i, i-1} M_{i-1, i} = x_i$ for all indices, or $M_{i, i} = a_{d-i}$
and $M_{i, i-1} M_{i-1, i} = x_{d-i+1}$ for all indices. -/
theorem toMatrix_A_entries_of_isLeonardBasis (Φ : LeonardSys F V d)
    {b : Module.Basis (Fin (d + 1)) F V} (hb : IsLeonardBasis Φ.Astar Φ.A b) :
    ((∀ i : Fin (d + 1), LinearMap.toMatrix b b Φ.A i i = Φ.interA i) ∧
        ∀ k : Fin d, LinearMap.toMatrix b b Φ.A k.succ k.castSucc *
          LinearMap.toMatrix b b Φ.A k.castSucc k.succ = Φ.interX k) ∨
      ((∀ i : Fin (d + 1), LinearMap.toMatrix b b Φ.A i i = Φ.interA (Fin.rev i)) ∧
        ∀ k : Fin d, LinearMap.toMatrix b b Φ.A k.succ k.castSucc *
          LinearMap.toMatrix b b Φ.A k.castSucc k.succ = Φ.interX (Fin.rev k)) :=
  Φ.toMatrix_A_of_isLeonardBasis hb

/-- Counterexample showing that the hypothesis $b_i \in E^*_i V$ cannot be omitted when
identifying diagonal entries of $A$ with $a_i$: there exist a diameter $d = 1$ Leonard system
$\Phi$ over $\mathbb{Q}$ and a basis $b$ of $\mathbb{Q}^2$ in which $A^*$ is diagonal and $A$ is
irreducible tridiagonal (`IsLeonardBasis Φ.Astar Φ.A b`), yet
$(\mathrm{toMatrix}\,b\,b\,\Phi.A)_{0, 0} \neq \Phi.\mathrm{interA}\,0$. -/
theorem exists_counterexample_lem_ai0 :
    ∃ (Φ : LeonardSys ℚ (Fin 2 → ℚ) 1) (b : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ)),
      IsLeonardBasis Φ.Astar Φ.A b ∧ LinearMap.toMatrix b b Φ.A 0 0 ≠ Φ.interA 0 := by
  let b₀ : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ) := Pi.basisFun ℚ (Fin 2)
  let M : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![-1, -3], ![1, 3]]
  let Mstar : Matrix (Fin 2) (Fin 2) ℚ := diagonal ![0, 1]
  let eP : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun w ↦ ![-3 * w 0 - w 1, w 0 + w 1]
      invFun := fun u ↦ ![-(u 0 + u 1) / 2, (u 0 + 3 * u 1) / 2]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun w ↦ by ext i; fin_cases i <;> simp <;> ring
      right_inv := fun u ↦ by ext i; fin_cases i <;> simp <;> ring }
  let b₁ : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ) := b₀.map eP
  have hM_irred : M.IsIrredTridiagonal := by
    refine isIrredTridiagonal_iff.mpr ⟨isTridiagonal_iff.mpr fun i j hij ↦ ?_,
      fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp at hij
    · fin_cases i <;> fin_cases j <;> simp [M] at hij ⊢
    · fin_cases i <;> fin_cases j <;> simp [M] at hij ⊢
  have hb₀ : IsLeonardBasis (Matrix.toLin' Mstar) (Matrix.toLin' M) b₀ := by
    rw [isLeonardBasis_def, LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin',
      LinearMap.toMatrix'_toLin']
    exact ⟨isDiag_diagonal _, hM_irred⟩
  have hA_b₁ : LinearMap.toMatrix b₁ b₁ (Matrix.toLin' M) = diagonal ![0, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [b₁, b₀, eP, M, LinearMap.toMatrix_apply]
    all_goals norm_num
  have hAs_b₁ : (LinearMap.toMatrix b₁ b₁ (Matrix.toLin' Mstar)).IsIrredTridiagonal := by
    refine isIrredTridiagonal_iff.mpr ⟨isTridiagonal_iff.mpr fun i j hij ↦ ?_,
      fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp at hij
    · fin_cases i <;> fin_cases j <;> simp at hij
      simp [b₁, b₀, eP, Mstar, LinearMap.toMatrix_apply, Matrix.mulVec, dotProduct]
    · fin_cases i <;> fin_cases j <;> simp at hij
      simp [b₁, b₀, eP, Mstar, LinearMap.toMatrix_apply, Matrix.mulVec, dotProduct]
  have hb₁ : IsLeonardBasis (Matrix.toLin' M) (Matrix.toLin' Mstar) b₁ :=
    isLeonardBasis_def _ _ _ |>.mpr ⟨hA_b₁ ▸ isDiag_diagonal _, hAs_b₁⟩
  let Φ : LeonardSys ℚ (Fin 2 → ℚ) 1 :=
    ⟨Matrix.toLin' M, basisIdempotent (Matrix.toLin' M) b₁,
      Matrix.toLin' Mstar, basisIdempotent (Matrix.toLin' Mstar) b₀,
      isStandardOrdering_basisIdempotent hb₁ hb₀,
      isStandardOrdering_basisIdempotent hb₀ hb₁⟩
  have hb₀_mem : ∀ i : Fin 2, b₀ i ∈ LinearMap.range (Φ.Estar i) := fun i ↦
    ⟨b₀ i, by simpa [Φ] using basisIdempotent_apply_basis hb₀ hb₁ i i⟩
  let b : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ) := b₀.reindex Fin.revPerm
  have hb_mem_down : ∀ i : Fin 2, b i ∈ LinearMap.range (Φ.down.Estar i) := fun i ↦ by
    simpa [b, Φ.down_Estar] using hb₀_mem (Fin.rev i)
  have hb_LB : IsLeonardBasis Φ.Astar Φ.A b :=
    Φ.down.isStandardOrdering_Estar.isLeonardBasis_of_mem_range hb_mem_down
  have ha0 : Φ.interA 0 = -1 := by
    rw [← Φ.toMatrix_A_diag_of_mem_range_Estar hb₀_mem 0]
    simp [Φ, b₀, M, LinearMap.toMatrix_eq_toMatrix']
  have hb00 : LinearMap.toMatrix b b Φ.A 0 0 = 3 := by
    change LinearMap.toMatrix b b Φ.down.A 0 0 = 3
    rw [Φ.down.toMatrix_A_diag_of_mem_range_Estar hb_mem_down 0, Φ.down_interA]
    change Φ.interA 1 = 3
    rw [← Φ.toMatrix_A_diag_of_mem_range_Estar hb₀_mem 1]
    simp [Φ, b₀, M, LinearMap.toMatrix_eq_toMatrix']
  exact ⟨Φ, b, hb_LB, by rw [hb00, ha0]; norm_num⟩

/-- If $b$ is an $E^*$-adapted basis of $V$ with respect to which the matrix $M$ representing $A$
is normalized, then $M$ has diagonal $a_i$, unit subdiagonal, superdiagonal $x_{k+1}$, and zeros
elsewhere. -/
theorem toMatrix_A_of_mem_range_Estar_of_isNormalized (Φ : LeonardSys F V d)
    {b : Module.Basis (Fin (d + 1)) F V}
    (hb : ∀ i : Fin (d + 1), b i ∈ LinearMap.range (Φ.Estar i))
    (hN : IsNormalizedIrredTridiagonal (LinearMap.toMatrix b b Φ.A)) :
    (∀ i : Fin (d + 1), LinearMap.toMatrix b b Φ.A i i = Φ.interA i) ∧
      (∀ k : Fin d, LinearMap.toMatrix b b Φ.A k.succ k.castSucc = 1) ∧
      (∀ k : Fin d, LinearMap.toMatrix b b Φ.A k.castSucc k.succ = Φ.interX k) ∧
      (∀ i j : Fin (d + 1), 1 < |(i : ℤ) - (j : ℤ)| → LinearMap.toMatrix b b Φ.A i j = 0) := by
  refine ⟨Φ.toMatrix_A_diag_of_mem_range_Estar hb, hN.subdiag_eq_one_fin, fun k ↦ ?_,
    fun _ _ hij ↦ hN.isIrredTridiagonal.eq_zero_of_dist_gt_one hij⟩
  have hprod := Φ.toMatrix_A_subdiag_mul_superdiag_of_mem_range_Estar hb k
  rwa [hN.subdiag_eq_one_fin k, one_mul] at hprod

/-- For any nonzero $v \in E^*_0 V$, the Krylov-projected vectors $\{E^*_i A^i v\}_{i=0}^d$ form a
Leonard basis for $(\Phi.A^*, \Phi.A)$ in which the matrix representing $\Phi.A$ is normalized. -/
theorem isLeonardBasis_and_isNormalized_krylovProjBasis (Φ : LeonardSys F V d) {v : V}
    (hv_mem : v ∈ LinearMap.range (Φ.Estar 0)) (hv_ne : v ≠ 0) :
    IsLeonardBasis Φ.Astar Φ.A (Φ.krylovProjBasis hv_mem hv_ne) ∧
      IsNormalizedIrredTridiagonal
        (LinearMap.toMatrix (Φ.krylovProjBasis hv_mem hv_ne)
          (Φ.krylovProjBasis hv_mem hv_ne) Φ.A) :=
  ⟨Φ.isLeonardBasis_krylovProjBasis hv_mem hv_ne,
    ⟨(Φ.isLeonardBasis_krylovProjBasis hv_mem hv_ne).2,
      Φ.toMatrix_A_krylovProjBasis_subdiag hv_mem hv_ne⟩⟩

/-- Off-diagonal factorization $x_{k+1} = b_k c_{k+1}$ ($0 \le k < d$). -/
theorem interX_eq_interB_mul_interC_of_leonardSys (Φ : LeonardSys F V d) (k : Fin d) :
    Φ.interX k = Φ.interB k * Φ.interC k :=
  Φ.interX_eq_interB_mul_interC k

/-- Expressions for $a_0$, $a_i$ ($1 \le i \le d - 1$), and $a_d$ in terms of $\theta$,
$\theta^*$, and the first split sequence $\varphi$ when $d \ge 1$. -/
theorem interA_eq_of_firstSplitSeq (Φ : LeonardSys F V d) (hd : 1 ≤ d) :
    Φ.interA 0 =
        Φ.theta 0 + Φ.firstSplitSeq ⟨0, hd⟩ / (Φ.thetaStar 0 - Φ.thetaStar ⟨1, by omega⟩) ∧
      (∀ (i : Fin (d + 1)) (hi0 : 0 < (i : ℕ)) (hid : (i : ℕ) < d),
        Φ.interA i = Φ.theta i +
          Φ.firstSplitSeq ⟨(i : ℕ) - 1, by omega⟩ /
            (Φ.thetaStar i - Φ.thetaStar ⟨(i : ℕ) - 1, by omega⟩) +
          Φ.firstSplitSeq ⟨(i : ℕ), hid⟩ /
            (Φ.thetaStar i - Φ.thetaStar ⟨(i : ℕ) + 1, by omega⟩)) ∧
      Φ.interA ⟨d, Nat.lt_succ_self d⟩ = Φ.theta ⟨d, Nat.lt_succ_self d⟩ +
        Φ.firstSplitSeq ⟨d - 1, by omega⟩ /
          (Φ.thetaStar ⟨d, Nat.lt_succ_self d⟩ - Φ.thetaStar ⟨d - 1, by omega⟩) :=
  ⟨Φ.interA_zero_eq_theta_add hd, fun _ hi0 hid ↦ Φ.interA_eq_theta_add hi0 hid,
    Φ.interA_last_eq_theta_add hd⟩

/-- Expressions for $a_0$, $a_i$ ($1 \le i \le d - 1$), and $a_d$ in terms of $\theta$,
$\theta^*$, and the second split sequence $\phi$ when $d \ge 1$. -/
theorem interA_eq_of_secondSplitSeq (Φ : LeonardSys F V d) (hd : 1 ≤ d) :
    Φ.interA 0 = Φ.theta ⟨d, Nat.lt_succ_self d⟩ +
        Φ.secondSplitSeq ⟨0, hd⟩ / (Φ.thetaStar 0 - Φ.thetaStar ⟨1, by omega⟩) ∧
      (∀ (i : Fin (d + 1)) (hi0 : 0 < (i : ℕ)) (hid : (i : ℕ) < d),
        Φ.interA i = Φ.theta (Fin.rev i) +
          Φ.secondSplitSeq ⟨(i : ℕ) - 1, by omega⟩ /
            (Φ.thetaStar i - Φ.thetaStar ⟨(i : ℕ) - 1, by omega⟩) +
          Φ.secondSplitSeq ⟨(i : ℕ), hid⟩ /
            (Φ.thetaStar i - Φ.thetaStar ⟨(i : ℕ) + 1, by omega⟩)) ∧
      Φ.interA ⟨d, Nat.lt_succ_self d⟩ = Φ.theta 0 +
        Φ.secondSplitSeq ⟨d - 1, by omega⟩ /
          (Φ.thetaStar ⟨d, Nat.lt_succ_self d⟩ - Φ.thetaStar ⟨d - 1, by omega⟩) :=
  ⟨Φ.interA_zero_eq_theta_last_add hd, fun _ hi0 hid ↦ Φ.interA_eq_theta_rev_add hi0 hid,
    Φ.interA_last_eq_theta_zero_add hd⟩

/-- Endpoint formulas expressing $\varphi_1$, $\phi_1$, $\varphi_d$, $\phi_d$, and $a_d$ in terms
of $a_0$, $\theta$, and $\theta^*$ when $d \ge 1$. -/
theorem splitSeq_endpoints_and_interA_last_of_interA_zero (Φ : LeonardSys F V d) (hd : 1 ≤ d) :
    Φ.firstSplitSeq ⟨0, hd⟩ =
        (Φ.interA 0 - Φ.theta 0) * (Φ.thetaStar 0 - Φ.thetaStar ⟨1, by omega⟩) ∧
      Φ.secondSplitSeq ⟨0, hd⟩ =
        (Φ.interA 0 - Φ.theta ⟨d, Nat.lt_succ_self d⟩) *
          (Φ.thetaStar 0 - Φ.thetaStar ⟨1, by omega⟩) ∧
      Φ.firstSplitSeq ⟨d - 1, by omega⟩ =
        (Φ.interA ⟨d, Nat.lt_succ_self d⟩ - Φ.theta ⟨d, Nat.lt_succ_self d⟩) *
          (Φ.thetaStar ⟨d, Nat.lt_succ_self d⟩ - Φ.thetaStar ⟨d - 1, by omega⟩) ∧
      Φ.secondSplitSeq ⟨d - 1, by omega⟩ =
        (Φ.interA ⟨d, Nat.lt_succ_self d⟩ - Φ.theta 0) *
          (Φ.thetaStar ⟨d, Nat.lt_succ_self d⟩ - Φ.thetaStar ⟨d - 1, by omega⟩) ∧
      Φ.interA ⟨d, Nat.lt_succ_self d⟩ =
        (Φ.interA 0 * (Φ.thetaStar 0 - Φ.thetaStar ⟨1, by omega⟩) +
          Φ.theta ⟨d, Nat.lt_succ_self d⟩ *
            (Φ.thetaStar ⟨1, by omega⟩ - Φ.thetaStar ⟨d - 1, by omega⟩) +
          Φ.theta ⟨d - 1, by omega⟩ *
            (Φ.thetaStar ⟨d, Nat.lt_succ_self d⟩ - Φ.thetaStar 0)) /
          (Φ.thetaStar ⟨d, Nat.lt_succ_self d⟩ - Φ.thetaStar ⟨d - 1, by omega⟩) :=
  ⟨Φ.firstSplitSeq_zero_eq_interA hd, Φ.secondSplitSeq_zero_eq_interA hd,
    Φ.firstSplitSeq_last_eq_interA hd, Φ.secondSplitSeq_last_eq_interA hd,
    Φ.interA_last_eq_of_interA_zero hd⟩

/-- Closed-form polynomial ratio formula for $x_{k+1}$ in terms of $\varphi_{k+1} \phi_{k+1}$ and
dual split polynomials $\tau^*$ and $\eta^*$. -/
theorem interX_eq_mul_div_tauPoly_etaPoly (Φ : LeonardSys F V d) (k : Fin d) :
    Φ.interX k = (Φ.firstSplitSeq k * Φ.secondSplitSeq k) *
      (((tauPoly Φ.thetaStar k).eval (Φ.thetaStar k.castSucc) *
          (etaPoly Φ.thetaStar (d - 1 - (k : ℕ))).eval (Φ.thetaStar k.succ)) /
        ((tauPoly Φ.thetaStar ((k : ℕ) + 1)).eval (Φ.thetaStar k.succ) *
          (etaPoly Φ.thetaStar (d - (k : ℕ))).eval (Φ.thetaStar k.castSucc))) := by
  rw [Φ.interX_eq_splitSeq_mul k, mul_div_assoc]

/-- For two Leonard systems $\Phi$ and $\Phi'$ on $V$ sharing the same dual operator $A^*$ and
dual primitive idempotents $\{E^*_i\}_{i=0}^d$, equality of off-diagonal invariants $x_i = x'_i$
for all $1 \le i \le d$ is equivalent to $\varphi_i \phi_i = \varphi'_i \phi'_i$ for all
$1 \le i \le d$. -/
theorem interX_eq_iff_splitSeq_mul_eq (Φ Φ' : LeonardSys F V d)
    (hAstar : Φ'.Astar = Φ.Astar) (hEstar : Φ'.Estar = Φ.Estar) :
    (∀ k : Fin d, Φ.interX k = Φ'.interX k) ↔
      (∀ k : Fin d, Φ.firstSplitSeq k * Φ.secondSplitSeq k =
        Φ'.firstSplitSeq k * Φ'.secondSplitSeq k) := by
  have hθs : Φ'.thetaStar = Φ.thetaStar := by
    refine (Φ'.isStandardOrdering_Estar.1.eq_eigenvalueSeq ?_).symm
    rw [hAstar, hEstar, Φ.sum_thetaStar_smul_Estar]
  refine forall_congr' fun k ↦ ?_
  rw [interX_eq_mul_div_tauPoly_etaPoly Φ k, interX_eq_mul_div_tauPoly_etaPoly Φ' k, hθs]
  have hnum : (tauPoly Φ.thetaStar k).eval (Φ.thetaStar k.castSucc) *
      (etaPoly Φ.thetaStar (d - 1 - (k : ℕ))).eval (Φ.thetaStar k.succ) ≠ 0 :=
    mul_ne_zero
      (eval_tauPoly_ne_zero Φ.injective_thetaStar k.castSucc (by simp [Fin.val_castSucc]))
      (eval_etaPoly_ne_zero Φ.injective_thetaStar k.succ (by simp [Fin.val_succ]; omega))
  exact mul_left_inj' (div_ne_zero hnum (Φ.eval_tauPoly_mul_eval_etaPoly_ne_zero k))

/-- If $\Phi$ is a bipartite Leonard system, then $\Phi^\downarrow$, $\Phi^\Downarrow$, and
$\Phi^{\downarrow\Downarrow}$ are all bipartite. -/
theorem isBipartite_down_ddown {Φ : LeonardSys F V d} (h : Φ.IsBipartite) :
    Φ.down.IsBipartite ∧ Φ.ddown.IsBipartite ∧ Φ.down.ddown.IsBipartite :=
  ⟨h.down, h.ddown, h.down_ddown⟩

/-- Formula for $a_1$ of a diameter $d = 2$ Leonard system in terms of $a_0$, $\theta$, and
$\theta^*$ with denominator $\theta^*_1 - \theta^*_2$. -/
theorem interA_one_eq_of_two (Φ : LeonardSys F V 2) :
    Φ.interA 1 = Φ.theta 0 + Φ.theta 2 - Φ.interA 0 +
      (Φ.interA 0 - Φ.theta 1) * (Φ.thetaStar 0 - Φ.thetaStar 1) /
        (Φ.thetaStar 1 - Φ.thetaStar 2) := by
  have h12 : Φ.thetaStar 1 - Φ.thetaStar 2 ≠ 0 :=
    sub_ne_zero.mpr (Φ.injective_thetaStar.ne (by decide))
  have h21 : Φ.thetaStar 2 - Φ.thetaStar 1 ≠ 0 :=
    sub_ne_zero.mpr (Φ.injective_thetaStar.ne (by decide))
  rw [Φ.interA_one_of_two]
  field_simp [h12, h21]
  ring

/-- Formula for $a_2$ of a diameter $d = 2$ Leonard system in terms of $a_0$, $\theta_1$, and
$\theta^*$ with denominator $\theta^*_1 - \theta^*_2$. -/
theorem interA_two_eq_of_two (Φ : LeonardSys F V 2) :
    Φ.interA 2 =
      (Φ.theta 1 * (Φ.thetaStar 0 - Φ.thetaStar 2) -
        Φ.interA 0 * (Φ.thetaStar 0 - Φ.thetaStar 1)) /
        (Φ.thetaStar 1 - Φ.thetaStar 2) := by
  have h12 : Φ.thetaStar 1 - Φ.thetaStar 2 ≠ 0 :=
    sub_ne_zero.mpr (Φ.injective_thetaStar.ne (by decide))
  have h21 : Φ.thetaStar 2 - Φ.thetaStar 1 ≠ 0 :=
    sub_ne_zero.mpr (Φ.injective_thetaStar.ne (by decide))
  rw [Φ.interA_two_of_two]
  field_simp [h12, h21]
  ring

/-- Combined formulas for $a_1$ and $a_2$ of a diameter $d = 2$ Leonard system in terms of $a_0$,
$\theta$, and $\theta^*$. -/
theorem interA_one_and_two_of_two (Φ : LeonardSys F V 2) :
    Φ.interA 1 = Φ.theta 0 + Φ.theta 2 - Φ.interA 0 +
        (Φ.interA 0 - Φ.theta 1) * (Φ.thetaStar 0 - Φ.thetaStar 1) /
          (Φ.thetaStar 1 - Φ.thetaStar 2) ∧
      Φ.interA 2 =
        (Φ.theta 1 * (Φ.thetaStar 0 - Φ.thetaStar 2) -
          Φ.interA 0 * (Φ.thetaStar 0 - Φ.thetaStar 1)) /
          (Φ.thetaStar 1 - Φ.thetaStar 2) :=
  ⟨interA_one_eq_of_two Φ, interA_two_eq_of_two Φ⟩

end IntersectionNumberProperties

section LeonardSystemBond

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {d : ℕ}

/-- Alternating-sign dual-idempotent sum $\mathcal{S} = \sum_{i=0}^d (-1)^i E^*_i$ of a Leonard
system $\Phi$. -/
noncomputable def leonardSysAltSign (Φ : LeonardSys F V d) : Module.End F V :=
  ∑ i : Fin (d + 1), (-1 : F) ^ (i : ℕ) • Φ.Estar i

/-- Definitional expansion of `leonardSysAltSign`. -/
theorem leonardSysAltSign_def (Φ : LeonardSys F V d) :
    leonardSysAltSign Φ = ∑ i : Fin (d + 1), (-1 : F) ^ (i : ℕ) • Φ.Estar i := rfl

/-- Right multiplication of `leonardSysAltSign Φ` by `Φ.Estar j` scales `Φ.Estar j` by
$(-1)^j$. -/
@[simp, grind =]
theorem leonardSysAltSign_mul_Estar (Φ : LeonardSys F V d) (j : Fin (d + 1)) :
    leonardSysAltSign Φ * Φ.Estar j = (-1 : F) ^ (j : ℕ) • Φ.Estar j := by
  rw [leonardSysAltSign_def, Finset.sum_mul, Finset.sum_eq_single j]
  · rw [Algebra.smul_mul_assoc, Φ.isStandardOrdering_Estar.1.mul_self j]
  · intro i _ hij
    rw [Algebra.smul_mul_assoc, Φ.isStandardOrdering_Estar.1.mul_of_ne hij, smul_zero]
  · simp

/-- Left multiplication of `Φ.Estar j` by `leonardSysAltSign Φ` scales `Φ.Estar j` by $(-1)^j$. -/
@[simp, grind =]
theorem Estar_mul_leonardSysAltSign (Φ : LeonardSys F V d) (j : Fin (d + 1)) :
    Φ.Estar j * leonardSysAltSign Φ = (-1 : F) ^ (j : ℕ) • Φ.Estar j := by
  rw [leonardSysAltSign_def, Finset.mul_sum, Finset.sum_eq_single j]
  · rw [Algebra.mul_smul_comm, Φ.isStandardOrdering_Estar.1.mul_self j]
  · intro i _ hij
    rw [Algebra.mul_smul_comm, Φ.isStandardOrdering_Estar.1.mul_of_ne hij.symm, smul_zero]
  · simp

/-- Involution identity $\mathcal{S}^2 = I$ for `leonardSysAltSign Φ`. -/
@[simp, grind =]
theorem leonardSysAltSign_mul_self (Φ : LeonardSys F V d) :
    leonardSysAltSign Φ * leonardSysAltSign Φ = 1 := by
  calc leonardSysAltSign Φ * leonardSysAltSign Φ
      = ∑ j : Fin (d + 1), (-1 : F) ^ (j : ℕ) • (leonardSysAltSign Φ * Φ.Estar j) := by
          rw [leonardSysAltSign_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ Algebra.mul_smul_comm _ _ _
    _ = ∑ j : Fin (d + 1), Φ.Estar j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [leonardSysAltSign_mul_Estar, smul_smul, ← pow_add, ← two_mul, pow_mul]
          simp
    _ = 1 := Φ.sum_Estar

/-- `leonardSysAltSign Φ` packaged as a self-inverse unit in `(Module.End F V)ˣ`. -/
noncomputable def leonardSysAltSignUnit (Φ : LeonardSys F V d) : (Module.End F V)ˣ where
  val := leonardSysAltSign Φ
  inv := leonardSysAltSign Φ
  val_inv := leonardSysAltSign_mul_self Φ
  inv_val := leonardSysAltSign_mul_self Φ

/-- Definitional expansion of `leonardSysAltSignUnit`. -/
theorem leonardSysAltSignUnit_def (Φ : LeonardSys F V d) :
    leonardSysAltSignUnit Φ =
      ⟨leonardSysAltSign Φ, leonardSysAltSign Φ,
        leonardSysAltSign_mul_self Φ, leonardSysAltSign_mul_self Φ⟩ := rfl

/-- Coercion of `leonardSysAltSignUnit Φ` to `Module.End F V` is `leonardSysAltSign Φ`. -/
@[simp, grind =]
theorem coe_leonardSysAltSignUnit (Φ : LeonardSys F V d) :
    (leonardSysAltSignUnit Φ : Module.End F V) = leonardSysAltSign Φ := rfl

/-- Coercion of `(leonardSysAltSignUnit Φ)⁻¹` to `Module.End F V` is `leonardSysAltSign Φ`. -/
@[simp, grind =]
theorem coe_inv_leonardSysAltSignUnit (Φ : LeonardSys F V d) :
    (↑(leonardSysAltSignUnit Φ)⁻¹ : Module.End F V) = leonardSysAltSign Φ := rfl

/-- Conjugation by `leonardSysAltSign Φ` fixes every dual primitive idempotent `Φ.Estar i`. -/
@[grind =]
theorem leonardSysAltSign_conj_Estar (Φ : LeonardSys F V d) (i : Fin (d + 1)) :
    leonardSysAltSign Φ * Φ.Estar i * leonardSysAltSign Φ = Φ.Estar i := by
  rw [leonardSysAltSign_mul_Estar, Algebra.smul_mul_assoc, Estar_mul_leonardSysAltSign,
    smul_smul, ← pow_add, ← two_mul, pow_mul]
  simp

/-- Conjugation by `leonardSysAltSign Φ` fixes the dual operator `Φ.Astar`. -/
@[simp, grind =]
theorem leonardSysAltSign_conj_Astar (Φ : LeonardSys F V d) :
    leonardSysAltSign Φ * Φ.Astar * leonardSysAltSign Φ = Φ.Astar := by
  conv_lhs => rw [← Φ.sum_thetaStar_smul_Estar]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans Φ.sum_thetaStar_smul_Estar
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, leonardSysAltSign_conj_Estar]

private lemma mapAlgEquiv_neg_affine_fields (Φ : LeonardSys F V d) :
    let Ψ := (Φ.affine (-1) 0 1 0 (neg_ne_zero.mpr one_ne_zero) one_ne_zero).mapAlgEquiv
      (conjUnitAlgEquiv (leonardSysAltSignUnit Φ))
    Ψ.A = -(leonardSysAltSign Φ * Φ.A * leonardSysAltSign Φ) ∧
      Ψ.E = (fun i ↦ leonardSysAltSign Φ * Φ.E i * leonardSysAltSign Φ) ∧
      Ψ.Astar = Φ.Astar ∧ Ψ.Estar = Φ.Estar := by
  refine ⟨?_, rfl, ?_, funext fun i ↦ ?_⟩
  · change leonardSysAltSign Φ * ((-1 : F) • Φ.A + algebraMap F (Module.End F V) 0) *
      leonardSysAltSign Φ = _
    simp
  · change leonardSysAltSign Φ * ((1 : F) • Φ.Astar + algebraMap F (Module.End F V) 0) *
      leonardSysAltSign Φ = Φ.Astar
    simp [leonardSysAltSign_conj_Astar]
  · exact leonardSysAltSign_conj_Estar Φ i

/-- Bonded Leonard system $\Phi^\vee = (-\mathcal{S} A \mathcal{S}^{-1};
\{\mathcal{S} E_i \mathcal{S}^{-1}\}_{i=0}^d; A^*; \{E^*_i\}_{i=0}^d)$ associated with $\Phi$. -/
noncomputable def leonardSysBondPartner (Φ : LeonardSys F V d) : LeonardSys F V d where
  A := -(leonardSysAltSign Φ * Φ.A * leonardSysAltSign Φ)
  E := fun i ↦ leonardSysAltSign Φ * Φ.E i * leonardSysAltSign Φ
  Astar := Φ.Astar
  Estar := Φ.Estar
  isStandardOrdering_E := by
    rcases mapAlgEquiv_neg_affine_fields Φ with ⟨hA, hE, hAs, _⟩
    exact hA ▸ hE ▸ hAs ▸ ((Φ.affine (-1) 0 1 0 (neg_ne_zero.mpr one_ne_zero)
      one_ne_zero).mapAlgEquiv (conjUnitAlgEquiv (leonardSysAltSignUnit Φ))).isStandardOrdering_E
  isStandardOrdering_Estar := by
    rcases mapAlgEquiv_neg_affine_fields Φ with ⟨hA, _, hAs, hEs⟩
    exact hA ▸ hAs ▸ hEs ▸ ((Φ.affine (-1) 0 1 0 (neg_ne_zero.mpr one_ne_zero)
      one_ne_zero).mapAlgEquiv
        (conjUnitAlgEquiv (leonardSysAltSignUnit Φ))).isStandardOrdering_Estar

/-- Definitional characterization of the components of `leonardSysBondPartner Φ`. -/
theorem leonardSysBondPartner_def (Φ : LeonardSys F V d) :
    (leonardSysBondPartner Φ).A = -(leonardSysAltSign Φ * Φ.A * leonardSysAltSign Φ) ∧
      (leonardSysBondPartner Φ).E = (fun i ↦ leonardSysAltSign Φ * Φ.E i * leonardSysAltSign Φ) ∧
      (leonardSysBondPartner Φ).Astar = Φ.Astar ∧
      (leonardSysBondPartner Φ).Estar = Φ.Estar :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Primary operator of `leonardSysBondPartner Φ`. -/
@[simp, grind =]
theorem leonardSysBondPartner_A (Φ : LeonardSys F V d) :
    (leonardSysBondPartner Φ).A = -(leonardSysAltSign Φ * Φ.A * leonardSysAltSign Φ) := rfl

/-- Primary primitive idempotents of `leonardSysBondPartner Φ`. -/
@[simp, grind =]
theorem leonardSysBondPartner_E (Φ : LeonardSys F V d) (i : Fin (d + 1)) :
    (leonardSysBondPartner Φ).E i = leonardSysAltSign Φ * Φ.E i * leonardSysAltSign Φ := rfl

/-- Dual operator of `leonardSysBondPartner Φ`. -/
@[simp, grind =]
theorem leonardSysBondPartner_Astar (Φ : LeonardSys F V d) :
    (leonardSysBondPartner Φ).Astar = Φ.Astar := rfl

/-- Dual primitive idempotents of `leonardSysBondPartner Φ`. -/
@[simp, grind =]
theorem leonardSysBondPartner_Estar (Φ : LeonardSys F V d) :
    (leonardSysBondPartner Φ).Estar = Φ.Estar := rfl

/-- Unbundled Leonard-system property for
$(-\mathcal{S} A \mathcal{S}^{-1}; \{\mathcal{S} E_i \mathcal{S}^{-1}\}_{i=0}^d; A^*; \{E^*_i\})$.
-/
theorem isLeonardSys_leonardSysBondPartner (Φ : LeonardSys F V d) :
    IsLeonardSys
      (-((leonardSysAltSignUnit Φ : Module.End F V) * Φ.A *
        (↑(leonardSysAltSignUnit Φ)⁻¹ : Module.End F V)))
      (fun i ↦ (leonardSysAltSignUnit Φ : Module.End F V) * Φ.E i *
        (↑(leonardSysAltSignUnit Φ)⁻¹ : Module.End F V))
      Φ.Astar Φ.Estar :=
  (leonardSysBondPartner Φ).isLeonardSys

private lemma leonardSysBondPartner_eq_mapAlgEquiv (Φ : LeonardSys F V d) :
    leonardSysBondPartner Φ =
      (Φ.affine (-1) 0 1 0 (neg_ne_zero.mpr one_ne_zero) one_ne_zero).mapAlgEquiv
        (conjUnitAlgEquiv (leonardSysAltSignUnit Φ)) := by
  rcases mapAlgEquiv_neg_affine_fields Φ with ⟨hA, hE, hAs, hEs⟩
  exact LeonardSys.ext hA.symm hE.symm hAs.symm hEs.symm

/-- `leonardSysBondPartner Φ` is isomorphic to the affine Leonard system
`Φ.affine (-1) 0 1 0 _ _`. -/
theorem isIsomorphic_leonardSysBondPartner_affine (Φ : LeonardSys F V d) :
    (leonardSysBondPartner Φ).IsIsomorphic
      (Φ.affine (-1) 0 1 0 (neg_ne_zero.mpr one_ne_zero) one_ne_zero) := by
  refine ((LeonardSys.isIsomorphic_iff_exists_mapAlgEquiv _ _).mpr
    ⟨conjUnitAlgEquiv (leonardSysAltSignUnit Φ),
      (leonardSysBondPartner_eq_mapAlgEquiv Φ).symm⟩).symm

/-- Negating the primary operator gives a Leonard system $(-A; \{E_i\}; A^*; \{E^*_i\})$ on $V$,
to which $\Phi^\vee$ is isomorphic. -/
theorem isIsomorphic_leonardSysBondPartner_neg (Φ : LeonardSys F V d) :
    ∃ hneg : IsLeonardSys (-Φ.A) Φ.E Φ.Astar Φ.Estar,
      (leonardSysBondPartner Φ).IsIsomorphic (LeonardSys.ofIsLeonardSys hneg) := by
  let Φneg := Φ.affine (-1) 0 1 0 (neg_ne_zero.mpr one_ne_zero) one_ne_zero
  have hA : Φneg.A = -Φ.A := by simp [Φneg]
  have hAs : Φneg.Astar = Φ.Astar := by simp [Φneg]
  have hneg : IsLeonardSys (-Φ.A) Φ.E Φ.Astar Φ.Estar := hA ▸ hAs ▸ Φneg.isLeonardSys
  have heq : LeonardSys.ofIsLeonardSys hneg = Φneg := LeonardSys.ext hA.symm rfl hAs.symm rfl
  exact ⟨hneg, heq ▸ isIsomorphic_leonardSysBondPartner_affine Φ⟩

/-- `leonardSysAltSign` is unchanged on passing to `leonardSysBondPartner Φ`. -/
@[simp, grind =]
theorem leonardSysAltSign_leonardSysBondPartner (Φ : LeonardSys F V d) :
    leonardSysAltSign (leonardSysBondPartner Φ) = leonardSysAltSign Φ := rfl

/-- Double bond-partner involution $(\Phi^\vee)^\vee = \Phi$ on Leonard systems. -/
@[simp, grind =]
theorem leonardSysBondPartner_leonardSysBondPartner (Φ : LeonardSys F V d) :
    leonardSysBondPartner (leonardSysBondPartner Φ) = Φ := by
  ext : 1
  · simp only [leonardSysBondPartner_A, leonardSysAltSign_leonardSysBondPartner, mul_neg, neg_mul,
      neg_neg]
    calc leonardSysAltSign Φ * (leonardSysAltSign Φ * Φ.A * leonardSysAltSign Φ) *
          leonardSysAltSign Φ
        = (leonardSysAltSign Φ * leonardSysAltSign Φ) * Φ.A *
            (leonardSysAltSign Φ * leonardSysAltSign Φ) := by simp only [mul_assoc]
      _ = Φ.A := by simp
  · funext i
    simp only [leonardSysBondPartner_E, leonardSysAltSign_leonardSysBondPartner]
    calc leonardSysAltSign Φ * (leonardSysAltSign Φ * Φ.E i * leonardSysAltSign Φ) *
          leonardSysAltSign Φ
        = (leonardSysAltSign Φ * leonardSysAltSign Φ) * Φ.E i *
            (leonardSysAltSign Φ * leonardSysAltSign Φ) := by simp only [mul_assoc]
      _ = Φ.E i := by simp
  · rfl
  · rfl

/-- In characteristic $2$ (`[CharP F 2]`), $\mathcal{S} = I$. -/
theorem leonardSysAltSign_of_charTwo [CharP F 2] (Φ : LeonardSys F V d) :
    leonardSysAltSign Φ = 1 := by
  have h2 : (-1 : F) = 1 := CharTwo.neg_eq _
  simp [leonardSysAltSign_def, h2, Φ.sum_Estar]

/-- When `ringChar F = 2`, $\mathcal{S} = I$. -/
theorem leonardSysAltSign_of_ringChar_eq_two (Φ : LeonardSys F V d) (hc : ringChar F = 2) :
    leonardSysAltSign Φ = 1 := by
  have : CharP F 2 := hc ▸ ringChar.charP F
  exact leonardSysAltSign_of_charTwo Φ

/-- In characteristic $2$ (`[CharP F 2]`), $\Phi^\vee = \Phi$. -/
theorem leonardSysBondPartner_of_charTwo [CharP F 2] (Φ : LeonardSys F V d) :
    leonardSysBondPartner Φ = Φ := by
  ext : 1
  · rw [leonardSysBondPartner_A, leonardSysAltSign_of_charTwo, one_mul, mul_one]
    exact LinearMap.ext fun v ↦ by
      have h2 : (-1 : F) = 1 := CharTwo.neg_eq _
      simpa using congrArg (· • Φ.A v) h2
  · funext i; simp [leonardSysAltSign_of_charTwo]
  · rfl
  · rfl

/-- When `ringChar F = 2`, $\Phi^\vee = \Phi$. -/
theorem leonardSysBondPartner_of_ringChar_eq_two (Φ : LeonardSys F V d) (hc : ringChar F = 2) :
    leonardSysBondPartner Φ = Φ := by
  have : CharP F 2 := hc ▸ ringChar.charP F
  exact leonardSysBondPartner_of_charTwo Φ

/-- Leonard systems $\Phi$ and $\Phi'$ on $V$ are *bonded* when $\Phi' = \Phi^\vee$. -/
def IsLeonardSysBonded (Φ Φ' : LeonardSys F V d) : Prop :=
  Φ' = leonardSysBondPartner Φ

/-- Definitional expansion of `IsLeonardSysBonded`. -/
theorem isLeonardSysBonded_def (Φ Φ' : LeonardSys F V d) :
    IsLeonardSysBonded Φ Φ' ↔ Φ' = leonardSysBondPartner Φ := Iff.rfl

/-- `IsLeonardSysBonded Φ Φ'` holds if and only if `Φ' = leonardSysBondPartner Φ`. -/
@[grind =]
theorem isLeonardSysBonded_iff {Φ Φ' : LeonardSys F V d} :
    IsLeonardSysBonded Φ Φ' ↔ Φ' = leonardSysBondPartner Φ := Iff.rfl

/-- Every Leonard system $\Phi$ is bonded to `leonardSysBondPartner Φ`. -/
theorem isLeonardSysBonded_leonardSysBondPartner (Φ : LeonardSys F V d) :
    IsLeonardSysBonded Φ (leonardSysBondPartner Φ) := rfl

/-- Symmetry of the Leonard-system bond relation. -/
@[symm]
theorem IsLeonardSysBonded.symm {Φ Φ' : LeonardSys F V d} (h : IsLeonardSysBonded Φ Φ') :
    IsLeonardSysBonded Φ' Φ := by
  rw [isLeonardSysBonded_iff] at h ⊢
  rw [h, leonardSysBondPartner_leonardSysBondPartner]

/-- `Φ` is bonded to `Φ'` if and only if `Φ'` is bonded to `Φ`. -/
theorem isLeonardSysBonded_comm {Φ Φ' : LeonardSys F V d} :
    IsLeonardSysBonded Φ Φ' ↔ IsLeonardSysBonded Φ' Φ :=
  ⟨IsLeonardSysBonded.symm, IsLeonardSysBonded.symm⟩

/-- Every Leonard system $\Phi$ on $V$ has a unique Leonard system on $V$ bonded to it. -/
theorem existsUnique_isLeonardSysBonded (Φ : LeonardSys F V d) :
    ∃! Φ' : LeonardSys F V d, IsLeonardSysBonded Φ Φ' :=
  ⟨leonardSysBondPartner Φ, rfl, fun _ h ↦ h⟩

/-- Parameter array of $\Phi^\vee$:
$(\{-\theta_i\}_{i=0}^d; \{\theta^*_i\}_{i=0}^d; \{-\varphi_i\}_{i=1}^d; \{-\phi_i\}_{i=1}^d)$. -/
theorem leonardSysBondPartner_paramArray (Φ : LeonardSys F V d) :
    (leonardSysBondPartner Φ).paramArray =
      ⟨-Φ.theta, Φ.thetaStar, -Φ.firstSplitSeq, -Φ.secondSplitSeq⟩ := by
  rw [(isIsomorphic_leonardSysBondPartner_affine Φ).symm.paramArray_eq,
    Φ.affine_paramArray (-1) 0 1 0 (neg_ne_zero.mpr one_ne_zero) one_ne_zero]
  congr 1 <;> ext i <;> simp

/-- Eigenvalue sequence of `leonardSysBondPartner Φ` is `-Φ.theta`. -/
@[simp, grind =]
theorem leonardSysBondPartner_theta (Φ : LeonardSys F V d) :
    (leonardSysBondPartner Φ).theta = -Φ.theta :=
  congrArg ParamArray.theta (leonardSysBondPartner_paramArray Φ)

/-- Dual eigenvalue sequence of `leonardSysBondPartner Φ` is `Φ.thetaStar`. -/
@[simp, grind =]
theorem leonardSysBondPartner_thetaStar (Φ : LeonardSys F V d) :
    (leonardSysBondPartner Φ).thetaStar = Φ.thetaStar :=
  congrArg ParamArray.thetaStar (leonardSysBondPartner_paramArray Φ)

/-- First split sequence of `leonardSysBondPartner Φ` is `-Φ.firstSplitSeq`. -/
@[simp, grind =]
theorem leonardSysBondPartner_firstSplitSeq (Φ : LeonardSys F V d) :
    (leonardSysBondPartner Φ).firstSplitSeq = -Φ.firstSplitSeq :=
  congrArg ParamArray.varphi (leonardSysBondPartner_paramArray Φ)

/-- Second split sequence of `leonardSysBondPartner Φ` is `-Φ.secondSplitSeq`. -/
@[simp, grind =]
theorem leonardSysBondPartner_secondSplitSeq (Φ : LeonardSys F V d) :
    (leonardSysBondPartner Φ).secondSplitSeq = -Φ.secondSplitSeq :=
  congrArg ParamArray.phi (leonardSysBondPartner_paramArray Φ)

/-- Diagonal intersection numbers of `leonardSysBondPartner Φ` satisfy $a^\vee_i = -a_i$. -/
@[simp, grind =]
theorem leonardSysBondPartner_interA (Φ : LeonardSys F V d) (i : Fin (d + 1)) :
    (leonardSysBondPartner Φ).interA i = -Φ.interA i := by
  have h := congr_fun (isIsomorphic_leonardSysBondPartner_affine Φ).symm.interA_eq i
  rw [h, Φ.affine_interA (-1) 0 1 0 (neg_ne_zero.mpr one_ne_zero) one_ne_zero i]
  ring

/-- Off-diagonal invariants of `leonardSysBondPartner Φ` satisfy $x^\vee_{k+1} = x_{k+1}$. -/
@[simp, grind =]
theorem leonardSysBondPartner_interX (Φ : LeonardSys F V d) (k : Fin d) :
    (leonardSysBondPartner Φ).interX k = Φ.interX k := by
  have h := congr_fun (isIsomorphic_leonardSysBondPartner_affine Φ).symm.interX_eq k
  rw [h, Φ.affine_interX (-1) 0 1 0 (neg_ne_zero.mpr one_ne_zero) one_ne_zero k]
  ring

/-- In any $E^*$-adapted basis $b$ ($b_i \in E^*_i V$ for all $i$), the matrix representing
`leonardSysAltSign Φ` is `altSignDiag F d`. -/
theorem toMatrix_leonardSysAltSign (Φ : LeonardSys F V d) {b : Module.Basis (Fin (d + 1)) F V}
    (hb : ∀ i : Fin (d + 1), b i ∈ LinearMap.range (Φ.Estar i)) :
    LinearMap.toMatrix b b (leonardSysAltSign Φ) = altSignDiag F d := by
  have happly : ∀ j : Fin (d + 1), leonardSysAltSign Φ (b j) = (-1 : F) ^ (j : ℕ) • b j :=
    fun j ↦ by
      rw [leonardSysAltSign_def, LinearMap.sum_apply, Finset.sum_eq_single j]
      · rw [LinearMap.smul_apply, Φ.isStandardOrdering_Estar.1.apply_of_mem_range (hb j)]
      · intro i _ hij
        rw [LinearMap.smul_apply,
          Φ.isStandardOrdering_Estar.1.apply_of_mem_range_of_ne hij (hb j), smul_zero]
      · simp
  ext i j
  rw [LinearMap.toMatrix_apply, happly j, map_smul, b.repr_self, Finsupp.smul_apply, smul_eq_mul,
    altSignDiag_def, diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [Finsupp.single_eq_of_ne hij, mul_zero,
      ite_eq_right_iff.mpr fun h ↦ absurd h hij]

private lemma toMatrix_leonardSysBondPartner_A_of_mem_range_Estar (Φ : LeonardSys F V d)
    {b : Module.Basis (Fin (d + 1)) F V}
    (hb : ∀ i : Fin (d + 1), b i ∈ LinearMap.range (Φ.Estar i)) :
    LinearMap.toMatrix b b (leonardSysBondPartner Φ).A =
      bondPartner (LinearMap.toMatrix b b Φ.A) := by
  rw [leonardSysBondPartner_A, map_neg, LinearMap.toMatrix_mul, LinearMap.toMatrix_mul,
    toMatrix_leonardSysAltSign Φ hb, bondPartner_def, inv_altSignDiag]

/-- Over a field of characteristic $2$ (`[CharP F 2]`), every Leonard system is bonded to
itself. -/
theorem isLeonardSysBonded_self_of_charTwo [CharP F 2] (Φ : LeonardSys F V d) :
    IsLeonardSysBonded Φ Φ :=
  (leonardSysBondPartner_of_charTwo Φ).symm

/-- Over a field with `ringChar F = 2`, every Leonard system is bonded to itself. -/
theorem isLeonardSysBonded_self_of_ringChar_eq_two (Φ : LeonardSys F V d) (hc : ringChar F = 2) :
    IsLeonardSysBonded Φ Φ :=
  (leonardSysBondPartner_of_ringChar_eq_two Φ hc).symm

/-- When `ringChar F ≠ 2`, the primary operator of `leonardSysBondPartner Φ` equals `Φ.A` if and
only if `Φ` is bipartite. -/
theorem leonardSysBondPartner_A_eq_self_iff_isBipartite (Φ : LeonardSys F V d)
    (hc : ringChar F ≠ 2) :
    (leonardSysBondPartner Φ).A = Φ.A ↔ Φ.IsBipartite := by
  let b := Φ.isStandardOrdering_Estar.1.someBasis
  have hb : ∀ i : Fin (d + 1), b i ∈ LinearMap.range (Φ.Estar i) :=
    Φ.isStandardOrdering_Estar.1.someBasis_mem_range
  have hM : (LinearMap.toMatrix b b Φ.A).IsIrredTridiagonal :=
    (Φ.isStandardOrdering_Estar.isLeonardBasis_of_mem_range hb).2
  rw [← (LinearMap.toMatrix b b).injective.eq_iff,
    toMatrix_leonardSysBondPartner_A_of_mem_range_Estar Φ hb, eq_comm,
    ← isBonded_iff_eq_bondPartner hM, isBonded_self_iff_diag_eq_zero_of_ringChar_ne_two hM hc]
  simp_rw [Φ.toMatrix_A_diag_of_mem_range_Estar hb]
  rfl

/-- When $d \ge 1$ and `ringChar F ≠ 2`, no Leonard system $\Phi$ of diameter $d$ is bonded to
itself. -/
theorem not_isLeonardSysBonded_self_of_one_le (Φ : LeonardSys F V d) (hd : 1 ≤ d)
    (hc : ringChar F ≠ 2) : ¬ IsLeonardSysBonded Φ Φ := by
  intro h
  have hθ : ∀ i : Fin (d + 1), Φ.theta i = 0 := fun i ↦ by
    have hi : Φ.theta i = -Φ.theta i := by
      conv_lhs => rw [isLeonardSysBonded_iff.mp h]
      rw [leonardSysBondPartner_theta, Pi.neg_apply]
    exact (mul_eq_zero.mp (show (2 : F) * Φ.theta i = 0 by linear_combination hi)).resolve_left
      (two_ne_zero_of_ringChar_ne_two hc)
  have h01 : (0 : Fin (d + 1)) = ⟨1, by omega⟩ :=
    Φ.injective_theta ((hθ 0).trans (hθ ⟨1, by omega⟩).symm)
  exact absurd (congrArg Fin.val h01) (by simp)

/-- When `ringChar F ≠ 2`, $\Phi$ is bonded to $\Phi^\Downarrow$ if and only if $\Phi$ is
bipartite. -/
theorem isLeonardSysBonded_ddown_iff_isBipartite_of_ringChar_ne_two (Φ : LeonardSys F V d)
    (hc : ringChar F ≠ 2) :
    IsLeonardSysBonded Φ Φ.ddown ↔ Φ.IsBipartite := by
  rw [isLeonardSysBonded_iff]
  refine ⟨fun h ↦ (leonardSysBondPartner_A_eq_self_iff_isBipartite Φ hc).mp ?_, fun hBip ↦ ?_⟩
  · rw [← h]; rfl
  · have hA : (leonardSysBondPartner Φ).A = Φ.A :=
      (leonardSysBondPartner_A_eq_self_iff_isBipartite Φ hc).mpr hBip
    have hstd : IsStandardOrdering Φ.A Φ.Astar (leonardSysBondPartner Φ).E := by
      simpa only [hA, leonardSysBondPartner_Astar] using
        (leonardSysBondPartner Φ).isStandardOrdering_E
    rcases Φ.isStandardOrdering_E.eq_or_eq_rev hstd with hE | hErev
    · rcases Nat.eq_zero_or_pos d with rfl | hd
      · have hdd : Φ.ddown = Φ := by
          ext : 1; · rfl
          · funext i; fin_cases i; rfl
          · rfl
          · rfl
        exact hdd.trans (LeonardSys.ext hA.symm hE.symm rfl rfl)
      · exact absurd (LeonardSys.ext hA.symm hE.symm rfl rfl)
          (not_isLeonardSysBonded_self_of_one_le Φ hd hc)
    · exact LeonardSys.ext hA.symm hErev.symm rfl rfl

/-- When `ringChar F ≠ 2`, $\Phi$ is bonded to itself if and only if $d = 0$ and $\Phi$ is
bipartite. -/
theorem isLeonardSysBonded_self_iff_of_ringChar_ne_two (Φ : LeonardSys F V d)
    (hc : ringChar F ≠ 2) :
    IsLeonardSysBonded Φ Φ ↔ d = 0 ∧ Φ.IsBipartite := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hdd : Φ.ddown = Φ := by
      ext : 1; · rfl
      · funext i; fin_cases i; rfl
      · rfl
      · rfl
    have heq : IsLeonardSysBonded Φ Φ ↔ IsLeonardSysBonded Φ Φ.ddown := by rw [hdd]
    rw [heq, isLeonardSysBonded_ddown_iff_isBipartite_of_ringChar_ne_two Φ hc]
    simp
  · exact ⟨fun h ↦ absurd h (not_isLeonardSysBonded_self_of_one_le Φ hd hc),
      fun ⟨h0, _⟩ ↦ absurd h0 (Nat.ne_of_gt hd)⟩

/-- Counterexample on genuine diameter $d = 1$ carriers over $\mathbb{Q}$: there exists a
bipartite Leonard system $\Phi$ on $\mathbb{Q}^2$ (`ringChar ℚ ≠ 2`) that is not bonded to itself,
while being bonded to $\Phi^\Downarrow$. -/
theorem exists_counterexample_lem_bondLS4 :
    ∃ Φ : LeonardSys ℚ (Fin 2 → ℚ) 1,
      ringChar ℚ ≠ 2 ∧ Φ.IsBipartite ∧ ¬ IsLeonardSysBonded Φ Φ ∧
        IsLeonardSysBonded Φ Φ.ddown := by
  obtain ⟨Φ, hBip, -, -, -, -⟩ := LeonardSys.exists_isBipartite_fin_two
  have hc : ringChar ℚ ≠ 2 := by rw [ringChar.eq_zero]; decide
  exact ⟨Φ, hc, hBip, not_isLeonardSysBonded_self_of_one_le Φ le_rfl hc,
    (isLeonardSysBonded_ddown_iff_isBipartite_of_ringChar_ne_two Φ hc).mpr hBip⟩

/-- Action of $\downarrow$ on `leonardSysAltSign`: $\mathcal{S}^\downarrow = (-1)^d \mathcal{S}$.
-/
@[simp, grind =]
theorem leonardSysAltSign_down (Φ : LeonardSys F V d) :
    leonardSysAltSign Φ.down = (-1 : F) ^ d • leonardSysAltSign Φ := by
  have hpow : ∀ j : Fin (d + 1),
      (-1 : F) ^ (Fin.rev j : ℕ) = (-1 : F) ^ d * (-1 : F) ^ (j : ℕ) := fun j ↦ by
    let n : ℕ := j.1
    have hj : n ≤ d := Nat.le_of_lt_succ j.isLt
    calc (-1 : F) ^ (Fin.rev j : ℕ)
        = (-1 : F) ^ (d - n) := by
            rw [Fin.val_rev]; congr 1; change d + 1 - (n + 1) = d - n; omega
      _ = (-1 : F) ^ (d - n) * ((-1 : F) ^ n * (-1 : F) ^ n) := by
            rw [← pow_add, ← two_mul, pow_mul]; simp
      _ = (-1 : F) ^ ((d - n) + n) * (-1 : F) ^ n := by rw [← mul_assoc, ← pow_add]
      _ = (-1 : F) ^ d * (-1 : F) ^ n := by rw [Nat.sub_add_cancel hj]
  rw [leonardSysAltSign_def, leonardSysAltSign_def, Finset.smul_sum]
  let g : Fin (d + 1) → Module.End F V := fun j ↦ (-1 : F) ^ (Fin.rev j : ℕ) • Φ.Estar j
  have hcomp : (∑ i : Fin (d + 1), (-1 : F) ^ (i : ℕ) • Φ.down.Estar i) =
      ∑ i : Fin (d + 1), g (Fin.revPerm i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      dsimp only [g]
      rw [Fin.revPerm_apply, Fin.rev_rev, Φ.down_Estar]
      rfl
  rw [hcomp, Equiv.sum_comp Fin.revPerm g]
  exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [g]; rw [hpow j, smul_smul]

/-- Action of $\Downarrow$ on `leonardSysAltSign`: $\mathcal{S}^\Downarrow = \mathcal{S}$. -/
@[simp, grind =]
theorem leonardSysAltSign_ddown (Φ : LeonardSys F V d) :
    leonardSysAltSign Φ.ddown = leonardSysAltSign Φ := rfl

/-- For any two Leonard systems $\Phi$ and $\Phi'$ on $V$ associated with the same Leonard pair
$(A, A^*)$, their diameters coincide and conjugation $X \mapsto \mathcal{S} X \mathcal{S}^{-1}$ is
independent of the choice of associated Leonard system. -/
theorem leonardSysAltSign_conj_eq_of_associated {d₁ d₂ : ℕ} {A Astar : Module.End F V}
    (Φ : LeonardSys F V d₁) (Φ' : LeonardSys F V d₂)
    (hA : Φ.A = A) (hAstar : Φ.Astar = Astar) (hA' : Φ'.A = A) (hAstar' : Φ'.Astar = Astar) :
    d₁ = d₂ ∧ ∀ X : Module.End F V,
      leonardSysAltSign Φ * X * leonardSysAltSign Φ =
        leonardSysAltSign Φ' * X * leonardSysAltSign Φ' := by
  obtain rfl : d₁ = d₂ := Nat.succ.inj (Φ.finrank_eq.symm.trans Φ'.finrank_eq)
  refine ⟨rfl, fun X ↦ ?_⟩
  have hsign : ((-1 : F) ^ d₁ • leonardSysAltSign Φ) * X * ((-1 : F) ^ d₁ • leonardSysAltSign Φ) =
      leonardSysAltSign Φ * X * leonardSysAltSign Φ := by
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul,
      ← pow_add, ← two_mul, pow_mul]
    simp
  rcases Φ.eq_of_associated (hA'.trans hA.symm) (hAstar'.trans hAstar.symm) with
    rfl | rfl | rfl | rfl
  · rfl
  · rw [leonardSysAltSign_down, hsign]
  · rfl
  · rw [leonardSysAltSign_ddown, leonardSysAltSign_down, hsign]

end LeonardSystemBond

section LeonardPairBondAndMatrixBridge

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {d : ℕ}

/-- Bond partner $A^\vee = -\mathcal{S} A \mathcal{S}^{-1}$ of the primary operator $A$ in a
Leonard pair $(A, A^*)$ on $V$, computed via an associated Leonard system. -/
noncomputable def leonardPairBondPartner {A Astar : Module.End F V}
    (hLP : FormsLeonardPair A Astar) : Module.End F V :=
  (leonardSysBondPartner hLP.exists_leonardSys.choose_spec.choose).A

/-- Definitional expansion of `leonardPairBondPartner`. -/
theorem leonardPairBondPartner_def {A Astar : Module.End F V} (hLP : FormsLeonardPair A Astar) :
    leonardPairBondPartner hLP =
      (leonardSysBondPartner hLP.exists_leonardSys.choose_spec.choose).A := rfl

/-- Well-definedness of `leonardPairBondPartner`: for every Leonard system $\Phi$ on $V$
associated with $(A, A^*)$, `leonardPairBondPartner hLP = (leonardSysBondPartner Φ).A`. -/
theorem leonardPairBondPartner_eq {A Astar : Module.End F V} (hLP : FormsLeonardPair A Astar)
    (Φ : LeonardSys F V d) (hA : Φ.A = A) (hAstar : Φ.Astar = Astar) :
    leonardPairBondPartner hLP = (leonardSysBondPartner Φ).A := by
  let Φ₀ := hLP.exists_leonardSys.choose_spec.choose
  have hΦ₀ := hLP.exists_leonardSys.choose_spec.choose_spec
  have hconj := (leonardSysAltSign_conj_eq_of_associated Φ₀ Φ hΦ₀.1 hΦ₀.2 hA hAstar).2 A
  rw [leonardPairBondPartner_def, leonardSysBondPartner_A, leonardSysBondPartner_A, hΦ₀.1, hA,
    hconj]

/-- Explicit conjugation formula $A^\vee = -\mathcal{S} A \mathcal{S}^{-1}$ with respect to any
associated Leonard system $\Phi$. -/
theorem leonardPairBondPartner_eq_neg_conj {A Astar : Module.End F V}
    (hLP : FormsLeonardPair A Astar) (Φ : LeonardSys F V d)
    (hA : Φ.A = A) (hAstar : Φ.Astar = Astar) :
    leonardPairBondPartner hLP = -(leonardSysAltSign Φ * A * leonardSysAltSign Φ) := by
  rw [leonardPairBondPartner_eq hLP Φ hA hAstar, leonardSysBondPartner_A, hA]

/-- If $(A, A^*)$ is a Leonard pair on $V$, then $(A^\vee, A^*)$ is a Leonard pair on $V$. -/
theorem formsLeonardPair_leonardPairBondPartner {A Astar : Module.End F V}
    (hLP : FormsLeonardPair A Astar) :
    FormsLeonardPair (leonardPairBondPartner hLP) Astar := by
  rcases hLP.exists_leonardSys with ⟨d, Φ, rfl, rfl⟩
  rw [leonardPairBondPartner_eq hLP Φ rfl rfl]
  exact (leonardSysBondPartner Φ).formsLeonardPair

/-- For any Leonard pair $(A, A^*)$ on $V$, $(A^\vee, A^*)$ is isomorphic as a Leonard pair to
$(-A, A^*)$. -/
theorem isLeonardPairIso_neg_leonardPairBondPartner {A Astar : Module.End F V}
    (hLP : FormsLeonardPair A Astar) :
    IsLeonardPairIso (-A) Astar (leonardPairBondPartner hLP) Astar := by
  rcases hLP.exists_leonardSys with ⟨d, Φ, rfl, rfl⟩
  refine ⟨conjUnitAlgEquiv (leonardSysAltSignUnit Φ), ?_, ?_⟩
  · change leonardSysAltSign Φ * (-Φ.A) * leonardSysAltSign Φ = leonardPairBondPartner hLP
    rw [leonardPairBondPartner_eq_neg_conj hLP Φ rfl rfl, mul_neg, neg_mul]
  · exact leonardSysAltSign_conj_Astar Φ

/-- For any Leonard system $\Phi$ associated with $(A, A^*)$, the bonded system $\Phi^\vee$ is
associated with the Leonard pair $(A^\vee, A^*)$. -/
theorem leonardSysBondPartner_associated {A Astar : Module.End F V}
    (hLP : FormsLeonardPair A Astar) (Φ : LeonardSys F V d)
    (hA : Φ.A = A) (hAstar : Φ.Astar = Astar) :
    (leonardSysBondPartner Φ).A = leonardPairBondPartner hLP ∧
      (leonardSysBondPartner Φ).Astar = Astar :=
  ⟨(leonardPairBondPartner_eq hLP Φ hA hAstar).symm, hAstar⟩

/-- Double bond-partner involution $(A^\vee)^\vee = A$ for Leonard pairs. -/
@[simp, grind =]
theorem leonardPairBondPartner_leonardPairBondPartner {A Astar : Module.End F V}
    (hLP : FormsLeonardPair A Astar)
    (hLP' : FormsLeonardPair (leonardPairBondPartner hLP) Astar :=
      formsLeonardPair_leonardPairBondPartner hLP) :
    leonardPairBondPartner hLP' = A := by
  rcases hLP.exists_leonardSys with ⟨d, Φ, rfl, rfl⟩
  rcases leonardSysBondPartner_associated hLP Φ rfl rfl with ⟨hA', hAs'⟩
  rw [leonardPairBondPartner_eq hLP' (leonardSysBondPartner Φ) hA' hAs',
    leonardSysBondPartner_leonardSysBondPartner]

/-- In characteristic $2$ (`[CharP F 2]`), every Leonard pair satisfies $A^\vee = A$. -/
theorem leonardPairBondPartner_of_charTwo [CharP F 2] {A Astar : Module.End F V}
    (hLP : FormsLeonardPair A Astar) :
    leonardPairBondPartner hLP = A := by
  rcases hLP.exists_leonardSys with ⟨d, Φ, rfl, rfl⟩
  rw [leonardPairBondPartner_eq hLP Φ rfl rfl, leonardSysBondPartner_of_charTwo]

/-- When `ringChar F = 2`, every Leonard pair satisfies $A^\vee = A$. -/
theorem leonardPairBondPartner_of_ringChar_eq_two {A Astar : Module.End F V}
    (hLP : FormsLeonardPair A Astar) (hc : ringChar F = 2) :
    leonardPairBondPartner hLP = A := by
  have : CharP F 2 := hc ▸ ringChar.charP F
  exact leonardPairBondPartner_of_charTwo hLP

/-- Leonard pairs $(A, A^*)$ and $(B, B^*)$ on $V$ are *bonded* when $A^* = B^*$ and
$B = A^\vee$. -/
def IsBondedLeonardPair (A Astar B Bstar : Module.End F V) : Prop :=
  ∃ hA : FormsLeonardPair A Astar,
    FormsLeonardPair B Bstar ∧ Astar = Bstar ∧ B = leonardPairBondPartner hA

/-- Definitional expansion of `IsBondedLeonardPair`. -/
theorem isBondedLeonardPair_def (A Astar B Bstar : Module.End F V) :
    IsBondedLeonardPair A Astar B Bstar ↔
      ∃ hA : FormsLeonardPair A Astar,
        FormsLeonardPair B Bstar ∧ Astar = Bstar ∧ B = leonardPairBondPartner hA := Iff.rfl

/-- Left `FormsLeonardPair` projection from `IsBondedLeonardPair`. -/
theorem IsBondedLeonardPair.formsLeonardPair_left {A Astar B Bstar : Module.End F V}
    (h : IsBondedLeonardPair A Astar B Bstar) : FormsLeonardPair A Astar :=
  h.choose

/-- Right `FormsLeonardPair` projection from `IsBondedLeonardPair`. -/
theorem IsBondedLeonardPair.formsLeonardPair_right {A Astar B Bstar : Module.End F V}
    (h : IsBondedLeonardPair A Astar B Bstar) : FormsLeonardPair B Bstar :=
  h.choose_spec.1

/-- Dual-operator equality $A^* = B^*$ from `IsBondedLeonardPair A Astar B Bstar`. -/
theorem IsBondedLeonardPair.eq_right {A Astar B Bstar : Module.End F V}
    (h : IsBondedLeonardPair A Astar B Bstar) : Astar = Bstar :=
  h.choose_spec.2.1

/-- Given `hA : FormsLeonardPair A Astar`, `IsBondedLeonardPair A Astar B Bstar` holds if and only
if $A^* = B^*$ and $B = A^\vee$. -/
@[grind =]
theorem isBondedLeonardPair_iff {A Astar B Bstar : Module.End F V}
    (hA : FormsLeonardPair A Astar) :
    IsBondedLeonardPair A Astar B Bstar ↔ Astar = Bstar ∧ B = leonardPairBondPartner hA := by
  refine ⟨fun ⟨_, _, hAs, hB⟩ ↦ ⟨hAs, hB⟩, fun ⟨hAs, hB⟩ ↦ ⟨hA, ?_, hAs, hB⟩⟩
  rw [← hAs, hB]
  exact formsLeonardPair_leonardPairBondPartner hA

/-- Every Leonard pair $(A, A^*)$ is bonded to $(A^\vee, A^*)$. -/
theorem isBondedLeonardPair_leonardPairBondPartner {A Astar : Module.End F V}
    (hA : FormsLeonardPair A Astar) :
    IsBondedLeonardPair A Astar (leonardPairBondPartner hA) Astar :=
  (isBondedLeonardPair_iff hA).mpr ⟨rfl, rfl⟩

/-- Symmetry of `IsBondedLeonardPair`. -/
@[symm]
theorem IsBondedLeonardPair.symm {A Astar B Bstar : Module.End F V}
    (h : IsBondedLeonardPair A Astar B Bstar) :
    IsBondedLeonardPair B Bstar A Astar := by
  rcases h with ⟨hA, hB, rfl, rfl⟩
  exact (isBondedLeonardPair_iff hB).mpr
    ⟨rfl, (leonardPairBondPartner_leonardPairBondPartner hA hB).symm⟩

/-- `(A, Astar)` is bonded to `(B, Bstar)` if and only if `(B, Bstar)` is bonded to
`(A, Astar)`. -/
theorem isBondedLeonardPair_comm {A Astar B Bstar : Module.End F V} :
    IsBondedLeonardPair A Astar B Bstar ↔ IsBondedLeonardPair B Bstar A Astar :=
  ⟨IsBondedLeonardPair.symm, IsBondedLeonardPair.symm⟩

/-- Every Leonard pair $(A, A^*)$ on $V$ has a unique Leonard pair on $V$ bonded to it. -/
theorem existsUnique_isBondedLeonardPair {A Astar : Module.End F V}
    (hA : FormsLeonardPair A Astar) :
    ∃! p : Module.End F V × Module.End F V, IsBondedLeonardPair A Astar p.1 p.2 := by
  refine ⟨(leonardPairBondPartner hA, Astar), isBondedLeonardPair_leonardPairBondPartner hA, ?_⟩
  rintro ⟨B, Bstar⟩ hB
  rcases (isBondedLeonardPair_iff hA).mp hB with ⟨rfl, rfl⟩
  rfl

/-- Over a field of characteristic $2$ (`[CharP F 2]`), every Leonard pair is bonded to itself. -/
theorem isBondedLeonardPair_self_of_charTwo [CharP F 2] {A Astar : Module.End F V}
    (hA : FormsLeonardPair A Astar) :
    IsBondedLeonardPair A Astar A Astar :=
  (isBondedLeonardPair_iff hA).mpr
    ⟨rfl, (leonardPairBondPartner_of_charTwo hA).symm⟩

/-- Over a field with `ringChar F = 2`, every Leonard pair is bonded to itself. -/
theorem isBondedLeonardPair_self_of_ringChar_eq_two {A Astar : Module.End F V}
    (hA : FormsLeonardPair A Astar) (hc : ringChar F = 2) :
    IsBondedLeonardPair A Astar A Astar :=
  (isBondedLeonardPair_iff hA).mpr
    ⟨rfl, (leonardPairBondPartner_of_ringChar_eq_two hA hc).symm⟩

/-- When `ringChar F ≠ 2`, a Leonard pair $(A, A^*)$ is bonded to itself if and only if it is
bipartite. -/
theorem isBondedLeonardPair_self_iff_isBipartite_of_ringChar_ne_two {A Astar : Module.End F V}
    (hA : FormsLeonardPair A Astar) (hc : ringChar F ≠ 2) :
    IsBondedLeonardPair A Astar A Astar ↔ hA.IsBipartite := by
  rw [isBondedLeonardPair_iff hA, and_iff_right rfl]
  rcases hA.exists_leonardSys with ⟨d, Φ, rfl, rfl⟩
  rw [leonardPairBondPartner_eq hA Φ rfl rfl, eq_comm,
    leonardSysBondPartner_A_eq_self_iff_isBipartite Φ hc]
  exact ⟨fun hB ↦ FormsLeonardPair.isBipartite_iff.mpr ⟨d, Φ, rfl, rfl, hB⟩,
    fun hLP ↦ (FormsLeonardPair.isBipartite_iff_forall hA).mp hLP d Φ rfl rfl⟩

/-- In an arbitrary Leonard basis $b$ for $(\Phi.A^*, \Phi.A)$, the matrix representing
`leonardSysAltSign Φ` is either `altSignDiag F d` or `(-1) ^ d • altSignDiag F d`. -/
theorem toMatrix_leonardSysAltSign_of_isLeonardBasis (Φ : LeonardSys F V d)
    {b : Module.Basis (Fin (d + 1)) F V} (hb : IsLeonardBasis Φ.Astar Φ.A b) :
    LinearMap.toMatrix b b (leonardSysAltSign Φ) = altSignDiag F d ∨
      LinearMap.toMatrix b b (leonardSysAltSign Φ) = (-1 : F) ^ d • altSignDiag F d := by
  have hbE := Φ.isStandardOrdering_E.isLeonardBasis_of_mem_range
    Φ.isStandardOrdering_E.1.someBasis_mem_range
  have hstd : IsStandardOrdering Φ.Astar Φ.A (basisIdempotent Φ.Astar b) :=
    isStandardOrdering_basisIdempotent hb hbE
  have hmem : ∀ i : Fin (d + 1), b i ∈ LinearMap.range (basisIdempotent Φ.Astar b i) := fun i ↦
    ⟨b i, by simp [basisIdempotent_apply_basis hb hbE i i]⟩
  rcases Φ.isStandardOrdering_Estar.eq_or_eq_rev hstd with heq | hrev
  · left
    exact toMatrix_leonardSysAltSign Φ fun i ↦ congr_fun heq i ▸ hmem i
  · right
    have hdown : LinearMap.toMatrix b b (leonardSysAltSign Φ.down) = altSignDiag F d :=
      toMatrix_leonardSysAltSign Φ.down fun i ↦ by
        rw [Φ.down_Estar]
        exact congr_fun hrev i ▸ hmem i
    rw [leonardSysAltSign_down, map_smul] at hdown
    calc LinearMap.toMatrix b b (leonardSysAltSign Φ)
        = ((-1 : F) ^ d * (-1 : F) ^ d) • LinearMap.toMatrix b b (leonardSysAltSign Φ) := by
            rw [← pow_add, ← two_mul, pow_mul]; simp
      _ = (-1 : F) ^ d • altSignDiag F d := by rw [← smul_smul, hdown]

/-- For any Leonard pair $(A, A^*)$ and any Leonard basis $b$ in which $A^*$ is diagonal and $A$
is irreducible tridiagonal, $(A^\vee)^\flat = (A^\flat)^\vee$: the matrix representing
`leonardPairBondPartner hLP` equals `bondPartner (LinearMap.toMatrix b b A)`. -/
theorem toMatrix_leonardPairBondPartner {A Astar : Module.End F V}
    (hLP : FormsLeonardPair A Astar) {b : Module.Basis (Fin (d + 1)) F V}
    (hb : IsLeonardBasis Astar A b) :
    LinearMap.toMatrix b b (leonardPairBondPartner hLP) =
      bondPartner (LinearMap.toMatrix b b A) := by
  have : FiniteDimensional F V := hLP.finiteDimensional
  rcases formsLeonardPair_iff_exists_isLeonardBasis.mp hLP with ⟨d', _, ⟨bA, hbA⟩⟩
  have hcard : d' + 1 = d + 1 := by
    have h1 := Module.finrank_eq_card_basis bA
    have h2 := Module.finrank_eq_card_basis b
    simp only [Fintype.card_fin] at h1 h2
    exact h1.symm.trans h2
  obtain rfl : d' = d := Nat.succ.inj hcard
  let Φ : LeonardSys F V d' :=
    ⟨A, basisIdempotent A bA, Astar, basisIdempotent Astar b,
      isStandardOrdering_basisIdempotent hbA hb,
      isStandardOrdering_basisIdempotent hb hbA⟩
  have hb_mem : ∀ i : Fin (d' + 1), b i ∈ LinearMap.range (Φ.Estar i) := fun i ↦
    ⟨b i, by simpa [Φ] using basisIdempotent_apply_basis hb hbA i i⟩
  rw [leonardPairBondPartner_eq hLP Φ rfl rfl]
  exact toMatrix_leonardSysBondPartner_A_of_mem_range_Estar Φ hb_mem

/-- In any Leonard basis $b$ for $(\Phi.A^*, \Phi.A)$, the matrix representing
`(leonardSysBondPartner Φ).A` is `bondPartner (LinearMap.toMatrix b b Φ.A)`. -/
theorem toMatrix_leonardSysBondPartner_A (Φ : LeonardSys F V d)
    {b : Module.Basis (Fin (d + 1)) F V} (hb : IsLeonardBasis Φ.Astar Φ.A b) :
    LinearMap.toMatrix b b (leonardSysBondPartner Φ).A =
      bondPartner (LinearMap.toMatrix b b Φ.A) := by
  rw [← leonardPairBondPartner_eq Φ.formsLeonardPair Φ rfl rfl]
  exact toMatrix_leonardPairBondPartner Φ.formsLeonardPair hb

/-- Given a Leonard pair $(A, A^*)$ and a basis $b$ satisfying `IsLeonardBasis Astar A b`,
$(A, A^*)$ is bonded to $(B, A^*)$ if and only if their representing matrices in $b$ are bonded as
irreducible tridiagonal matrices. -/
theorem isBondedLeonardPair_iff_isBonded_toMatrix {A Astar B : Module.End F V}
    (hLP : FormsLeonardPair A Astar) {b : Module.Basis (Fin (d + 1)) F V}
    (hb : IsLeonardBasis Astar A b) :
    IsBondedLeonardPair A Astar B Astar ↔
      IsBonded (LinearMap.toMatrix b b A) (LinearMap.toMatrix b b B) := by
  rw [isBondedLeonardPair_iff hLP, and_iff_right rfl,
    isBonded_iff_eq_bondPartner hb.2, ← toMatrix_leonardPairBondPartner hLP hb,
    (LinearMap.toMatrix b b).injective.eq_iff]

end LeonardPairBondAndMatrixBridge

end Papers.arxiv_2112_13326
