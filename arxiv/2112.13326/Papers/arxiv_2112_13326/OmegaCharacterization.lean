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

public import PaperLib.LinearAlgebra.LeonardPair.Classification
public import Papers.arxiv_2112_13326.LeonardBond
public import Papers.arxiv_2112_13326.CompatiblePairs

/-!
# Parameter-Array Characterization of Compatibility, the Bond Relation on $\Omega$, and Type O

Formalization of the remaining parameter-array and invariant results of Sections 6 and 7,
Section 10 (the bond relation on $\Omega$), Section 12 (parameter-array characterization of
compatibility and the bond relation), the generic $(R, S, T)$ refinement bridge and
companion-diagonal identity from Section 14, and Section 15 (companions for type O) of Kazumasa
Nomura and Paul Terwilliger, *Compatibility and companions for Leonard pairs*
(`arXiv:2112.13326v1`), under standard Lean axioms over an arbitrary field $F$:

1. **Parameter arrays, fundamental invariants, and eigenvalue shift lemmas**: five-condition
   classification of Leonard systems up to isomorphism, fundamental constant $\beta$, boundary
   split-sequence differences, existence and uniqueness of $(\gamma, \varrho)$, invariant value
   $\kappa$ and its three-point formula, invariance of $\beta$ and $\kappa$ across $D_4$, affine,
   and bond symmetries, symmetric eigenvalue ratio identity, and the eigenvalue-shift and
   negated-eigenvalue comparison lemmas for admissible parameter arrays sharing $\theta^*$.
2. **The bond relation on $\Omega(\theta^*)$**: coincidence of the matrix bond partner $A^\vee$
   with the Leonard-pair bond partner on $F^{d+1}$, closure $A^\vee \in \Omega(\theta^*)$,
   equivalence of matrix bonding and Leonard-pair bonding on $\Omega(\theta^*)$, and the
   diagonal-difference characterization $(A - B)_{i, i} = 2 A_{i, i}$.
3. **Parameter-array characterization on $\Omega(\theta^*)$ (`IsOmegaLeonardSys`)**: canonical
   predicate relating $A \in \Omega(\theta^*)$ to an associated Leonard system $\Phi$ on
   $F^{d+1}$ with $E^*_i = E_{i, i}$; existence via normalized Krylov-projected bases and
   uniqueness up to $\Phi^\Downarrow$; three-way TFAE characterization of compatibility via
   $x_i = x'_i$ and $\varphi_i \phi_i = \varphi'_i \phi'_i$; characterizations of
   $B = A + \zeta I$ and $B = A^\vee + \zeta I$ via split sequences; generic $(R, S, T)$
   refinement bridge for $d \ge 3$; and the companion diagonal identity $(A - B)_{i, i} =
   a_i - a'_i$.
4. **Companions for type O ($d = 1$ and $d = 2$)**: closed-form diagonal entries of every
   companion $K = A - B$ on $\Omega(\theta^*)$ when $d = 1$ and when $d = 2$.

## Main declarations

- `isAdmissible_paramArray_iff`, `exists_leonardSys_iff_isAdmissible_of_paramArray`,
  `leonardSys_isIsomorphic_iff_paramArray_eq`, `leonardSysBondPartner_fundConst`,
  `paramArray_boundary_sub_of_isAdmissible`, `paramArray_boundary_eq_of_isAdmissible`,
  `existsUnique_gamma_rho_of_isAdmissible`, `invVal_eq_three_point_of_isAdmissible`,
  `leonardSysBondPartner_invVal`, `theta_sub_rev_div_eq_of_isAdmissible`.
- `theta_eq_add_const_of_varphi_eq_and_phi_eq`,
  `theta_eq_rev_add_const_of_varphi_eq_phi_and_phi_eq_varphi`,
  `theta_eq_const_sub_of_varphi_eq_neg_and_phi_eq_neg`,
  `theta_eq_const_sub_rev_of_varphi_eq_neg_phi_and_phi_eq_neg_varphi`.
- `toLin'_bondPartner_eq_leonardPairBondPartner`, `bondPartner_mem_omegaSet`,
  `isBonded_iff_isBondedLeonardPair_of_mem_omegaSet`,
  `isBonded_iff_sub_isDiag_and_diag_eq_of_mem_omegaSet`, `IsBonded.isOmegaCompatible`.
- `IsOmegaLeonardSys`, `exists_isOmegaLeonardSys`, `exists_isOmegaLeonardSys_isIsomorphic`,
  `IsOmegaLeonardSys.eq_or_eq_ddown`, `IsOmegaLeonardSys.fundConst_eq`,
  `IsOmegaLeonardSys.sub_diag_eq_interA_sub`, `isOmegaCompatible_interX_splitSeq_tfae`,
  `exists_eq_add_smul_one_iff_splitSeq`, `exists_eq_bondPartner_add_smul_one_iff_splitSeq`,
  `isOmegaCompatible_iff_invVal_and_endpoints_of_rst`.
- `companion_diag_of_one`, `companion_diag_of_two`.

## Source correspondence

- `main.tex` (`arXiv:2112.13326v1`), Section 6:
  - `\label{lem:classify}` & `\label{def:parrayoverF}` (lines 1398–1439):
    `isAdmissible_paramArray_iff`, `isAdmissible_of_leonardSys`,
    `exists_leonardSys_fin_iff_isAdmissible_of_paramArray`,
    `exists_leonardSys_iff_isAdmissible_of_paramArray`,
    `leonardSys_isIsomorphic_iff_paramArray_eq`.
  - `\label{def:beta0}`, `\label{def:betaLP}` (lines 1441–1466):
    `fundConst_theta_and_thetaStar_ratio`, `fundConst_symmetries_of_leonardSys`,
    `leonardSysBondPartner_fundConst`, `formsLeonardPair_fundConst_eq`,
    `leonardPairBondPartner_fundConst`.
  - `\label{lem:1d}` (lines 1471–1485): `paramArray_boundary_sub_of_isAdmissible`,
    `paramArray_boundary_eq_of_isAdmissible`.
  - `\label{lem:gammarho}` (lines 1487–1499): `existsUnique_gamma_rho_of_isAdmissible`.
  - `\label{def:kappa}`, `\label{lem:kappa}`
    (lines 1505–1548): `invVal_eq_three_point_of_isAdmissible`, `leonardSys_invVal_eq`,
    `invVal_symmetries_of_leonardSys`, `leonardSysBondPartner_invVal`,
    `formsLeonardPair_invVal_eq`, `leonardPairBondPartner_invVal`.
  - `\label{lem:indep2}` (lines 1551–1563): `theta_sub_rev_div_eq_of_isAdmissible`.
  - `\label{lem:A=Bpre}` (lines 1910–1961): `theta_eq_add_const_of_varphi_eq_and_phi_eq`,
    `theta_eq_rev_add_const_of_varphi_eq_phi_and_phi_eq_varphi`.
- `main.tex` (`arXiv:2112.13326v1`), Section 7:
  - `\label{lem:ABveepre}` (lines 2256–2278):
    `theta_eq_const_sub_of_varphi_eq_neg_and_phi_eq_neg`,
    `theta_eq_const_sub_rev_of_varphi_eq_neg_phi_and_phi_eq_neg_varphi`.
- `main.tex` (`arXiv:2112.13326v1`), Section 10
  (`\label{sec:bondOmega}`, lines 2588–2652):
  - `\label{lem:veecoincide}` (lines 2599–2618): `toLin'_bondPartner_eq_leonardPairBondPartner`,
    `toMatrix'_leonardPairBondPartner_eq_bondPartner`, `bondPartner_mem_omegaSet`,
    `bondPartner_eq_and_mem_omegaSet`.
  - `\label{lem:twobond}` (lines 2620–2633): `isBonded_iff_isBondedLeonardPair_of_mem_omegaSet`.
  - `\label{lem:bondcompOmega}` (lines 2637–2651):
    `isBonded_iff_sub_isDiag_and_diag_eq_of_mem_omegaSet`, `IsBonded.isOmegaCompatible`,
    `isOmegaCompatible_bondPartner`.
- `main.tex` (`arXiv:2112.13326v1`), Section 12
  (`\label{sec:characterize}`, lines 2833–3006):
  - `\label{notation:all}` (lines 2841–2876): `IsOmegaLeonardSys`, `isOmegaLeonardSys_def`,
    `exists_isOmegaLeonardSys`, `exists_isOmegaLeonardSys_isIsomorphic`,
    `IsOmegaLeonardSys.thetaStar_eq`, `IsOmegaLeonardSys.diag_eq_interA`,
    `IsOmegaLeonardSys.superdiag_eq_interX`, `IsOmegaLeonardSys.bondPartner`,
    `IsOmegaLeonardSys.add_smul_one`, `IsOmegaLeonardSys.ddown`,
    `IsOmegaLeonardSys.eq_or_eq_ddown`, `IsOmegaLeonardSys.fundConst_eq`.
  - `\label{thm:main}` (lines 2882–2908): `isOmegaCompatible_iff_interX_eq`,
    `interX_eq_iff_splitSeq_mul_eq_of_isOmegaLeonardSys`, `isOmegaCompatible_iff_splitSeq_mul_eq`,
    `isOmegaCompatible_interX_splitSeq_tfae`.
  - `\label{prop:A=B}` (lines 2912–2983): `exists_eq_add_smul_one_iff_splitSeq`.
  - `\label{prop:ABvee}` (lines 2985–3005): `exists_eq_bondPartner_add_smul_one_iff_splitSeq`.
- `main.tex` (`arXiv:2112.13326v1`), Section 14
  (`\label{sec:refine}`, lines 3242–3355):
  - `\label{thm:kappamain}` & `\label{cor:kappamain}` bridges (lines 3242–3345):
    `isOmegaCompatible_iff_invVal_and_endpoints_of_rst`,
    `isOmegaCompatible_iff_invVal_and_endpoints_of_rst'`,
    `splitSeq_zero_mul_eq_iff_interA_zero`, `splitSeq_last_mul_eq_iff_interA_last`,
    `isOmegaCompatible_iff_splitSeq_mul_eq_of_one`,
    `isOmegaCompatible_iff_splitSeq_mul_eq_of_two`,
    `isOmegaCompatible_iff_interA_zero_of_one`, `isOmegaCompatible_iff_interA_endpoints_of_two`,
    `isOmegaCompatible_iff_invVal_and_interA_endpoints_of_rst`.
  - `\eqref{eq:Kaa}` (lines 3347–3355): `IsOmegaLeonardSys.sub_diag_eq_interA_sub`,
    `IsOmegaLeonardSys.isDiag_sub_and_diag_eq_of_isOmegaCompatible`.
- `main.tex` (`arXiv:2112.13326v1`), Section 15
  (`\label{sec:typeO}`, lines 3375–3421):
  - `\label{prop:d1K}` (lines 3382–3397): `IsOmegaLeonardSys.sub_diag_of_one`,
    `companion_diag_of_one`.
  - `\label{prop:d2K}` (lines 3401–3420): `IsOmegaLeonardSys.sub_diag_of_two`,
    `companion_diag_of_two`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_13326

open Finset Matrix Module.End

section ParameterArrayAndInvariants

universe u

variable {F : Type u} [Field F] {V V' : Type*} [AddCommGroup V] [Module F V]
  [AddCommGroup V'] [Module F V'] {d : ℕ}

/-- Explicit five-condition characterization of an admissible parameter array over $F$, with
equality and index-independence of the four-term eigenvalue ratios in condition (v). -/
theorem isAdmissible_paramArray_iff (P : ParamArray F d) :
    P.IsAdmissible ↔
      (Function.Injective P.theta ∧ Function.Injective P.thetaStar) ∧
      ((∀ k : Fin d, P.varphi k ≠ 0) ∧ (∀ k : Fin d, P.phi k ≠ 0)) ∧
      (∀ (hd : 1 ≤ d) (k : Fin d), P.varphi k = P.phi ⟨0, hd⟩ * P.symSum ((k : ℕ) + 1) +
        (P.thetaStar k.succ - P.thetaStar 0) * (P.theta k.castSucc - P.theta (Fin.last d))) ∧
      (∀ (hd : 1 ≤ d) (k : Fin d), P.phi k = P.varphi ⟨0, hd⟩ * P.symSum ((k : ℕ) + 1) +
        (P.thetaStar k.succ - P.thetaStar 0) *
          (P.theta (Fin.rev k.castSucc) - P.theta 0)) ∧
      (∀ i (hi : i + 3 ≤ d), (P.theta ⟨i, by omega⟩ - P.theta ⟨i + 3, by omega⟩) /
          (P.theta ⟨i + 1, by omega⟩ - P.theta ⟨i + 2, by omega⟩) =
        (P.thetaStar ⟨i, by omega⟩ - P.thetaStar ⟨i + 3, by omega⟩) /
          (P.thetaStar ⟨i + 1, by omega⟩ - P.thetaStar ⟨i + 2, by omega⟩)) ∧
      (∀ i j (hi : i + 3 ≤ d) (hj : j + 3 ≤ d),
        (P.theta ⟨i, by omega⟩ - P.theta ⟨i + 3, by omega⟩) /
          (P.theta ⟨i + 1, by omega⟩ - P.theta ⟨i + 2, by omega⟩) =
        (P.theta ⟨j, by omega⟩ - P.theta ⟨j + 3, by omega⟩) /
          (P.theta ⟨j + 1, by omega⟩ - P.theta ⟨j + 2, by omega⟩)) :=
  P.isAdmissible_iff_ratio_indep

/-- The parameter array of every Leonard system over $F$ is admissible. -/
theorem isAdmissible_of_leonardSys (Φ : LeonardSys F V d) : Φ.paramArray.IsAdmissible :=
  Φ.isAdmissible_paramArray

/-- A tuple $P$ of scalars in $F$ is the parameter array of a Leonard system on $F^{d+1}$ if and
only if $P$ is admissible. -/
theorem exists_leonardSys_fin_iff_isAdmissible_of_paramArray (P : ParamArray F d) :
    (∃ Φ : LeonardSys F (Fin (d + 1) → F) d, Φ.paramArray = P) ↔ P.IsAdmissible :=
  P.exists_leonardSys_fin_iff_isAdmissible

/-- A tuple $P$ of scalars in $F$ is the parameter array of some Leonard system over $F$ if and
only if $P$ is admissible. -/
theorem exists_leonardSys_iff_isAdmissible_of_paramArray (P : ParamArray F d) :
    (∃ (W : Type u) (_ : AddCommGroup W) (_ : Module F W) (Φ : LeonardSys F W d),
      Φ.paramArray = P) ↔ P.IsAdmissible :=
  P.exists_leonardSys_iff_isAdmissible

/-- Two Leonard systems of diameter $d$ over $F$ are isomorphic if and only if they have the same
parameter array. -/
theorem leonardSys_isIsomorphic_iff_paramArray_eq (Φ : LeonardSys F V d)
    (Φ' : LeonardSys F V' d) : Φ.IsIsomorphic Φ' ↔ Φ.paramArray = Φ'.paramArray :=
  Φ.isIsomorphic_iff_paramArray_eq Φ'

/-- For an admissible parameter array $P$ with $d \ge 3$, both four-term eigenvalue ratios equal
$\beta + 1$ for every $0 \le i \le d - 3$. -/
theorem fundConst_theta_and_thetaStar_ratio {P : ParamArray F d} (hP : P.IsAdmissible)
    (hd : 3 ≤ d) (i : ℕ) (hi : i + 3 ≤ d) :
    (P.theta ⟨i, by omega⟩ - P.theta ⟨i + 3, by omega⟩) /
        (P.theta ⟨i + 1, by omega⟩ - P.theta ⟨i + 2, by omega⟩) = P.fundConst hd + 1 ∧
      (P.thetaStar ⟨i, by omega⟩ - P.thetaStar ⟨i + 3, by omega⟩) /
        (P.thetaStar ⟨i + 1, by omega⟩ - P.thetaStar ⟨i + 2, by omega⟩) = P.fundConst hd + 1 :=
  ⟨hP.theta_ratio_eq_fundConst_add_one hd i hi, hP.thetaStar_ratio_eq_fundConst_add_one hd i hi⟩

/-- Invariance of the fundamental constant $\beta$ of a Leonard system under $\Phi^*$,
$\Phi^\downarrow$, $\Phi^\Downarrow$, and nondegenerate affine transformations ($d \ge 3$). -/
theorem fundConst_symmetries_of_leonardSys (Φ : LeonardSys F V d) (hd : 3 ≤ d) :
    Φ.dual.fundConst hd = Φ.fundConst hd ∧
      Φ.down.fundConst hd = Φ.fundConst hd ∧
      Φ.ddown.fundConst hd = Φ.fundConst hd ∧
      ∀ (ξ ζ ξstar ζstar : F) (hξ : ξ ≠ 0) (hξstar : ξstar ≠ 0),
        (Φ.affine ξ ζ ξstar ζstar hξ hξstar).fundConst hd = Φ.fundConst hd :=
  ⟨Φ.dual_fundConst hd, Φ.down_fundConst hd, Φ.ddown_fundConst hd, Φ.affine_fundConst hd⟩

/-- Passing to the bonded Leonard system $\Phi^\vee$ preserves the fundamental constant $\beta$
($d \ge 3$). -/
@[simp, grind =]
theorem leonardSysBondPartner_fundConst (Φ : LeonardSys F V d) (hd : 3 ≤ d) :
    (leonardSysBondPartner Φ).fundConst hd = Φ.fundConst hd := by
  rw [LeonardSys.fundConst_def,
    (isIsomorphic_leonardSysBondPartner_affine Φ).symm.paramArray_eq,
    ← LeonardSys.fundConst_def]
  exact Φ.affine_fundConst hd (-1) 0 1 0 (neg_ne_zero.mpr one_ne_zero) one_ne_zero

/-- The fundamental constant of a Leonard pair $(A, A^*)$ agrees with `Φ.fundConst hd` on every
associated Leonard system $\Phi$ ($d \ge 3$). -/
theorem formsLeonardPair_fundConst_eq {A Astar : Module.End F V} (hLP : FormsLeonardPair A Astar)
    (hdim : Module.finrank F V = d + 1) (hd : 3 ≤ d) (Φ : LeonardSys F V d)
    (hA : Φ.A = A) (hAs : Φ.Astar = Astar) :
    hLP.fundConst hdim hd = Φ.fundConst hd :=
  FormsLeonardPair.fundConst_eq hLP hdim hd Φ hA hAs

/-- Passing to the bonded Leonard pair $(A^\vee, A^*)$ preserves the fundamental constant $\beta$
($d \ge 3$). -/
@[simp, grind =]
theorem leonardPairBondPartner_fundConst {A Astar : Module.End F V}
    (hLP : FormsLeonardPair A Astar) (hdim : Module.finrank F V = d + 1) (hd : 3 ≤ d) :
    (formsLeonardPair_leonardPairBondPartner hLP).fundConst hdim hd = hLP.fundConst hdim hd := by
  obtain ⟨Φ, hA, hAs⟩ := hLP.exists_leonardSys_of_finrank_eq hdim
  rcases leonardSysBondPartner_associated hLP Φ hA hAs with ⟨hA', hAs'⟩
  rw [FormsLeonardPair.fundConst_eq _ hdim hd (leonardSysBondPartner Φ) hA' hAs',
    FormsLeonardPair.fundConst_eq hLP hdim hd Φ hA hAs, leonardSysBondPartner_fundConst]

/-- Boundary split-sequence difference identities $\varphi_1 - \phi_1$, $\varphi_d - \phi_1$, and
$\phi_d - \varphi_1$ for an admissible parameter array ($d \ge 1$). -/
theorem paramArray_boundary_sub_of_isAdmissible {P : ParamArray F d} (hP : P.IsAdmissible)
    (hd : 1 ≤ d) :
    P.varphi ⟨0, hd⟩ - P.phi ⟨0, hd⟩ =
        (P.thetaStar ⟨1, by omega⟩ - P.thetaStar 0) * (P.theta 0 - P.theta (Fin.last d)) ∧
      P.varphi ⟨d - 1, by omega⟩ - P.phi ⟨0, hd⟩ =
        (P.thetaStar (Fin.last d) - P.thetaStar 0) *
          (P.theta ⟨d - 1, by omega⟩ - P.theta (Fin.last d)) ∧
      P.phi ⟨d - 1, by omega⟩ - P.varphi ⟨0, hd⟩ =
        (P.thetaStar (Fin.last d) - P.thetaStar 0) * (P.theta ⟨1, by omega⟩ - P.theta 0) :=
  ⟨hP.varphi_zero_sub_phi_zero hd, hP.varphi_last_sub_phi_zero hd,
    hP.phi_last_sub_varphi_zero hd⟩

/-- Solved boundary formulas expressing $\varphi_1 - \phi_1$, $\varphi_d$, and $\phi_d$ in terms
of $\varphi_1$, $\phi_1$, $\theta$, and $\theta^*$ for an admissible parameter array
($d \ge 1$). -/
theorem paramArray_boundary_eq_of_isAdmissible {P : ParamArray F d} (hP : P.IsAdmissible)
    (hd : 1 ≤ d) :
    P.varphi ⟨0, hd⟩ - P.phi ⟨0, hd⟩ =
        (P.thetaStar ⟨1, by omega⟩ - P.thetaStar 0) * (P.theta 0 - P.theta (Fin.last d)) ∧
      P.varphi ⟨d - 1, by omega⟩ = P.phi ⟨0, hd⟩ +
        (P.thetaStar (Fin.last d) - P.thetaStar 0) *
          (P.theta ⟨d - 1, by omega⟩ - P.theta (Fin.last d)) ∧
      P.phi ⟨d - 1, by omega⟩ = P.varphi ⟨0, hd⟩ +
        (P.thetaStar (Fin.last d) - P.thetaStar 0) * (P.theta ⟨1, by omega⟩ - P.theta 0) :=
  ⟨hP.varphi_zero_sub_phi_zero hd,
    by linear_combination hP.varphi_last_sub_phi_zero hd,
    by linear_combination hP.phi_last_sub_varphi_zero hd⟩

/-- Existence and uniqueness of the recurrence scalars $(\gamma, \varrho)$ for an admissible
parameter array with $d \ge 3$. -/
theorem existsUnique_gamma_rho_of_isAdmissible {P : ParamArray F d} (hP : P.IsAdmissible)
    (hd : 3 ≤ d) :
    ∃! p : F × F, IsBetaGammaRecurrent (P.fundConst hd) p.1 P.theta ∧
      ∀ i : Fin d, P.theta i.castSucc ^ 2 - P.fundConst hd * P.theta i.castSucc * P.theta i.succ +
        P.theta i.succ ^ 2 - p.1 * (P.theta i.castSucc + P.theta i.succ) = p.2 :=
  hP.existsUnique_gamma_rho hd

/-- Three-point formula $\kappa = (\theta_{i-1} - \theta_{i+1})^2 +
(\beta + 2)(\theta_i - \theta_{i-1})(\theta_i - \theta_{i+1})$ for the invariant value of an
admissible parameter array ($d \ge 3$, $1 \le i \le d - 1$). -/
theorem invVal_eq_three_point_of_isAdmissible {P : ParamArray F d} (hP : P.IsAdmissible)
    (hd : 3 ≤ d) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 ≤ d) :
    P.invVal hd = (P.theta ⟨i - 1, by omega⟩ - P.theta ⟨i + 1, by omega⟩) ^ 2 +
      (P.fundConst hd + 2) * (P.theta ⟨i, by omega⟩ - P.theta ⟨i - 1, by omega⟩) *
        (P.theta ⟨i, by omega⟩ - P.theta ⟨i + 1, by omega⟩) :=
  hP.invVal_eq hd i hi1 hi2

/-- Three-point formula for the invariant value $\kappa$ of a Leonard system ($d \ge 3$,
$1 \le i \le d - 1$). -/
theorem leonardSys_invVal_eq (Φ : LeonardSys F V d) (hd : 3 ≤ d) (i : ℕ) (hi1 : 1 ≤ i)
    (hi2 : i + 1 ≤ d) :
    Φ.invVal hd = (Φ.theta ⟨i - 1, by omega⟩ - Φ.theta ⟨i + 1, by omega⟩) ^ 2 +
      (Φ.fundConst hd + 2) * (Φ.theta ⟨i, by omega⟩ - Φ.theta ⟨i - 1, by omega⟩) *
        (Φ.theta ⟨i, by omega⟩ - Φ.theta ⟨i + 1, by omega⟩) :=
  Φ.isAdmissible_paramArray.invVal_eq hd i hi1 hi2

/-- Behavior of the invariant value $\kappa$ of a Leonard system under $\Phi^\downarrow$,
$\Phi^\Downarrow$, and nondegenerate affine transformations ($d \ge 3$). -/
theorem invVal_symmetries_of_leonardSys (Φ : LeonardSys F V d) (hd : 3 ≤ d) :
    Φ.down.invVal hd = Φ.invVal hd ∧
      Φ.ddown.invVal hd = Φ.invVal hd ∧
      ∀ (ξ ζ ξstar ζstar : F) (hξ : ξ ≠ 0) (hξstar : ξstar ≠ 0),
        (Φ.affine ξ ζ ξstar ζstar hξ hξstar).invVal hd = ξ ^ 2 * Φ.invVal hd :=
  ⟨Φ.down_invVal hd, Φ.ddown_invVal hd, Φ.affine_invVal hd⟩

/-- Passing to the bonded Leonard system $\Phi^\vee$ preserves the invariant value $\kappa$
($d \ge 3$). -/
@[simp, grind =]
theorem leonardSysBondPartner_invVal (Φ : LeonardSys F V d) (hd : 3 ≤ d) :
    (leonardSysBondPartner Φ).invVal hd = Φ.invVal hd := by
  rw [LeonardSys.invVal_def,
    (isIsomorphic_leonardSysBondPartner_affine Φ).symm.paramArray_eq,
    ← LeonardSys.invVal_def,
    Φ.affine_invVal hd (-1) 0 1 0 (neg_ne_zero.mpr one_ne_zero) one_ne_zero]
  ring

/-- The invariant value of a Leonard pair $(A, A^*)$ agrees with `Φ.invVal hd` on every associated
Leonard system $\Phi$ ($d \ge 3$). -/
theorem formsLeonardPair_invVal_eq {A Astar : Module.End F V} (hLP : FormsLeonardPair A Astar)
    (hdim : Module.finrank F V = d + 1) (hd : 3 ≤ d) (Φ : LeonardSys F V d)
    (hA : Φ.A = A) (hAs : Φ.Astar = Astar) :
    hLP.invVal hdim hd = Φ.invVal hd :=
  FormsLeonardPair.invVal_eq hLP hdim hd Φ hA hAs

/-- Passing to the bonded Leonard pair $(A^\vee, A^*)$ preserves the invariant value $\kappa$
($d \ge 3$). -/
@[simp, grind =]
theorem leonardPairBondPartner_invVal {A Astar : Module.End F V}
    (hLP : FormsLeonardPair A Astar) (hdim : Module.finrank F V = d + 1) (hd : 3 ≤ d) :
    (formsLeonardPair_leonardPairBondPartner hLP).invVal hdim hd = hLP.invVal hdim hd := by
  obtain ⟨Φ, hA, hAs⟩ := hLP.exists_leonardSys_of_finrank_eq hdim
  rcases leonardSysBondPartner_associated hLP Φ hA hAs with ⟨hA', hAs'⟩
  rw [FormsLeonardPair.invVal_eq _ hdim hd (leonardSysBondPartner Φ) hA' hAs',
    FormsLeonardPair.invVal_eq hLP hdim hd Φ hA hAs, leonardSysBondPartner_invVal]

/-- Symmetric eigenvalue ratio identity
$(\theta_i - \theta_{d-i})/(\theta_0 - \theta_d) =
(\theta^*_i - \theta^*_{d-i})/(\theta^*_0 - \theta^*_d)$ for an admissible parameter array. -/
theorem theta_sub_rev_div_eq_of_isAdmissible {P : ParamArray F d} (hP : P.IsAdmissible)
    (i : Fin (d + 1)) :
    (P.theta i - P.theta (Fin.rev i)) / (P.theta 0 - P.theta (Fin.last d)) =
      (P.thetaStar i - P.thetaStar (Fin.rev i)) /
        (P.thetaStar 0 - P.thetaStar (Fin.last d)) :=
  hP.theta_sub_rev_div_eq i

/-- If two admissible parameter arrays $P, P'$ over $F$ satisfy $\theta'^* = \theta^*$,
$\varphi' = \varphi$, and $\phi' = \phi$, then there exists $\zeta \in F$ such that
$\theta'_i = \theta_i + \zeta$ for all $0 \le i \le d$. -/
theorem theta_eq_add_const_of_varphi_eq_and_phi_eq {P P' : ParamArray F d}
    (hP : P.IsAdmissible) (hP' : P'.IsAdmissible) (hθs : P'.thetaStar = P.thetaStar)
    (hφ : P'.varphi = P.varphi) (hϕ : P'.phi = P.phi) :
    ∃ ζ : F, ∀ i : Fin (d + 1), P'.theta i = P.theta i + ζ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨P'.theta 0 - P.theta 0, fun i ↦ ?_⟩
    rw [Fin.eq_zero i]; ring
  · have hS : ∀ m : ℕ, P'.symSum m = P.symSum m := fun m ↦ by
      rw [← hP'.dual_symSum_eq m, ← hP.dual_symSum_eq m, ParamArray.symSum_def,
        ParamArray.symSum_def, ParamArray.dual_def, ParamArray.dual_def, hθs]
    have hdiff : ∀ k : Fin d,
        P'.theta k.castSucc - P'.theta (Fin.last d) =
          P.theta k.castSucc - P.theta (Fin.last d) := fun k ↦ by
      have h1 := hP.2.2.1 hd k
      have h2 := hP'.2.2.1 hd k
      rw [hφ, hϕ, hS, hθs] at h2
      have hmul :
          (P.thetaStar k.succ - P.thetaStar 0) *
              (P'.theta k.castSucc - P'.theta (Fin.last d)) =
            (P.thetaStar k.succ - P.thetaStar 0) *
              (P.theta k.castSucc - P.theta (Fin.last d)) := by
        linear_combination h1 - h2
      exact mul_left_cancel₀
        (sub_ne_zero.mpr (hP.1.2.ne (Fin.succ_ne_zero k))) hmul
    refine ⟨P'.theta (Fin.last d) - P.theta (Fin.last d), fun i ↦ ?_⟩
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · ring
    · linear_combination hdiff k

/-- If two admissible parameter arrays $P, P'$ over $F$ satisfy $\theta'^* = \theta^*$,
$\varphi' = \phi$, and $\phi' = \varphi$, then there exists $\zeta \in F$ such that
$\theta'_i = \theta_{d-i} + \zeta$ for all $0 \le i \le d$. -/
theorem theta_eq_rev_add_const_of_varphi_eq_phi_and_phi_eq_varphi {P P' : ParamArray F d}
    (hP : P.IsAdmissible) (hP' : P'.IsAdmissible) (hθs : P'.thetaStar = P.thetaStar)
    (hφ : P'.varphi = P.phi) (hϕ : P'.phi = P.varphi) :
    ∃ ζ : F, ∀ i : Fin (d + 1), P'.theta i = P.theta (Fin.rev i) + ζ := by
  have hθs_dd : P'.thetaStar = P.ddown.thetaStar := by rw [ParamArray.ddown_def]; exact hθs
  have hφ_dd : P'.varphi = P.ddown.varphi := by rw [ParamArray.ddown_def]; exact hφ
  have hϕ_dd : P'.phi = P.ddown.phi := by rw [ParamArray.ddown_def]; exact hϕ
  obtain ⟨ζ, hζ⟩ :=
    theta_eq_add_const_of_varphi_eq_and_phi_eq hP.ddown hP' hθs_dd hφ_dd hϕ_dd
  exact ⟨ζ, fun i ↦ by simpa [ParamArray.ddown_def] using hζ i⟩

/-- If two admissible parameter arrays $P, P'$ over $F$ satisfy $\theta'^* = \theta^*$,
$\varphi' = -\varphi$, and $\phi' = -\phi$, then there exists $\zeta \in F$ such that
$\theta'_i = \zeta - \theta_i$ for all $0 \le i \le d$. -/
theorem theta_eq_const_sub_of_varphi_eq_neg_and_phi_eq_neg {P P' : ParamArray F d}
    (hP : P.IsAdmissible) (hP' : P'.IsAdmissible) (hθs : P'.thetaStar = P.thetaStar)
    (hφ : P'.varphi = -P.varphi) (hϕ : P'.phi = -P.phi) :
    ∃ ζ : F, ∀ i : Fin (d + 1), P'.theta i = ζ - P.theta i := by
  obtain ⟨Φ, rfl⟩ := hP.exists_leonardSys
  have hB : (leonardSysBondPartner Φ).paramArray.IsAdmissible :=
    (leonardSysBondPartner Φ).isAdmissible_paramArray
  have hθs_B : P'.thetaStar = (leonardSysBondPartner Φ).paramArray.thetaStar := by
    rw [leonardSysBondPartner_paramArray]; exact hθs
  have hφ_B : P'.varphi = (leonardSysBondPartner Φ).paramArray.varphi := by
    rw [leonardSysBondPartner_paramArray]; exact hφ
  have hϕ_B : P'.phi = (leonardSysBondPartner Φ).paramArray.phi := by
    rw [leonardSysBondPartner_paramArray]; exact hϕ
  obtain ⟨ζ, hζ⟩ := theta_eq_add_const_of_varphi_eq_and_phi_eq hB hP' hθs_B hφ_B hϕ_B
  refine ⟨ζ, fun i ↦ ?_⟩
  have hi := hζ i
  rw [leonardSysBondPartner_paramArray] at hi
  change P'.theta i = -Φ.theta i + ζ at hi
  rw [Φ.paramArray_theta]
  linear_combination hi

/-- If two admissible parameter arrays $P, P'$ over $F$ satisfy $\theta'^* = \theta^*$,
$\varphi' = -\phi$, and $\phi' = -\varphi$, then there exists $\zeta \in F$ such that
$\theta'_i = \zeta - \theta_{d-i}$ for all $0 \le i \le d$. -/
theorem theta_eq_const_sub_rev_of_varphi_eq_neg_phi_and_phi_eq_neg_varphi
    {P P' : ParamArray F d} (hP : P.IsAdmissible) (hP' : P'.IsAdmissible)
    (hθs : P'.thetaStar = P.thetaStar) (hφ : P'.varphi = -P.phi) (hϕ : P'.phi = -P.varphi) :
    ∃ ζ : F, ∀ i : Fin (d + 1), P'.theta i = ζ - P.theta (Fin.rev i) := by
  obtain ⟨Φ, rfl⟩ := hP.exists_leonardSys
  have hB : (leonardSysBondPartner Φ).paramArray.IsAdmissible :=
    (leonardSysBondPartner Φ).isAdmissible_paramArray
  have hθs_B : P'.thetaStar = (leonardSysBondPartner Φ).paramArray.thetaStar := by
    rw [leonardSysBondPartner_paramArray]; exact hθs
  have hφ_B : P'.varphi = (leonardSysBondPartner Φ).paramArray.phi := by
    rw [leonardSysBondPartner_paramArray]; exact hφ
  have hϕ_B : P'.phi = (leonardSysBondPartner Φ).paramArray.varphi := by
    rw [leonardSysBondPartner_paramArray]; exact hϕ
  obtain ⟨ζ, hζ⟩ :=
    theta_eq_rev_add_const_of_varphi_eq_phi_and_phi_eq_varphi hB hP' hθs_B hφ_B hϕ_B
  refine ⟨ζ, fun i ↦ ?_⟩
  have hi := hζ i
  rw [leonardSysBondPartner_paramArray] at hi
  change P'.theta i = -Φ.theta (Fin.rev i) + ζ at hi
  rw [Φ.paramArray_theta]
  linear_combination hi

end ParameterArrayAndInvariants

section BondRelationOnOmega

variable {d : ℕ} {F : Type*} [Field F] {θstar : Fin (d + 1) → F}
  {A B : Matrix (Fin (d + 1)) (Fin (d + 1)) F}

private lemma isLeonardBasis_basisFun_of_mem_omegaSet (hA : A ∈ omegaSet θstar) :
    IsLeonardBasis (Matrix.toLin' (diagonal θstar)) (Matrix.toLin' A)
      (Pi.basisFun F (Fin (d + 1))) := by
  rw [isLeonardBasis_def, LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin',
    LinearMap.toMatrix'_toLin']
  exact ⟨isDiag_diagonal θstar, hA.1.isIrredTridiagonal⟩

/-- For $A \in \Omega(\theta^*)$, the matrix representing the Leonard-pair bond partner
`leonardPairBondPartner hA.2` in the standard basis of $F^{d+1}$ equals the matrix bond partner
`bondPartner A`. -/
@[simp, grind =]
theorem toMatrix'_leonardPairBondPartner_eq_bondPartner (hA : A ∈ omegaSet θstar) :
    LinearMap.toMatrix' (leonardPairBondPartner hA.2) = bondPartner A := by
  have h := toMatrix_leonardPairBondPartner hA.2 (isLeonardBasis_basisFun_of_mem_omegaSet hA)
  simpa only [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin'] using h

/-- For $A \in \Omega(\theta^*)$, the endomorphism `Matrix.toLin' (bondPartner A)` coincides with
the Leonard-pair bond partner `leonardPairBondPartner hA.2`. -/
theorem toLin'_bondPartner_eq_leonardPairBondPartner (hA : A ∈ omegaSet θstar) :
    Matrix.toLin' (bondPartner A) = leonardPairBondPartner hA.2 := by
  rw [← toMatrix'_leonardPairBondPartner_eq_bondPartner hA, Matrix.toLin'_toMatrix']

/-- If $A \in \Omega(\theta^*)$, then its matrix bond partner $A^\vee$ also belongs to
$\Omega(\theta^*)$. -/
theorem bondPartner_mem_omegaSet (hA : A ∈ omegaSet θstar) :
    bondPartner A ∈ omegaSet θstar := by
  have hbond : IsBonded A (bondPartner A) := isBonded_bondPartner hA.1.isIrredTridiagonal
  have hnorm : IsNormalizedIrredTridiagonal (bondPartner A) :=
    hbond.isNormalizedIrredTridiagonal_iff.mp hA.1
  have hLP :
      FormsLeonardPair (Matrix.toLin' (bondPartner A)) (Matrix.toLin' (diagonal θstar)) := by
    rw [toLin'_bondPartner_eq_leonardPairBondPartner hA]
    exact formsLeonardPair_leonardPairBondPartner hA.2
  exact ⟨hnorm, hLP⟩

/-- Combined coincidence of the matrix and Leonard-pair bond partners together with
$\Omega$-closure $A^\vee \in \Omega(\theta^*)$ for $A \in \Omega(\theta^*)$. -/
theorem bondPartner_eq_and_mem_omegaSet (hA : A ∈ omegaSet θstar) :
    Matrix.toLin' (bondPartner A) = leonardPairBondPartner hA.2 ∧
      bondPartner A ∈ omegaSet θstar :=
  ⟨toLin'_bondPartner_eq_leonardPairBondPartner hA, bondPartner_mem_omegaSet hA⟩

/-- For $A \in \Omega(\theta^*)$ and any $B \in \mathrm{Mat}_{d+1}(F)$, $A$ and $B$ are bonded as
irreducible tridiagonal matrices if and only if $(A, \mathrm{diag}(\theta^*))$ and
$(B, \mathrm{diag}(\theta^*))$ are bonded as Leonard pairs on $F^{d+1}$. -/
theorem isBonded_iff_isBondedLeonardPair_of_mem_omegaSet_left (hA : A ∈ omegaSet θstar) :
    IsBonded A B ↔
      IsBondedLeonardPair (Matrix.toLin' A) (Matrix.toLin' (diagonal θstar))
        (Matrix.toLin' B) (Matrix.toLin' (diagonal θstar)) := by
  have h := isBondedLeonardPair_iff_isBonded_toMatrix (B := Matrix.toLin' B) hA.2
    (isLeonardBasis_basisFun_of_mem_omegaSet hA)
  simpa only [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin'] using h.symm

/-- For $A, B \in \Omega(\theta^*)$, $A$ and $B$ are bonded as irreducible tridiagonal matrices
if and only if $(A, \mathrm{diag}(\theta^*))$ and $(B, \mathrm{diag}(\theta^*))$ are bonded as
Leonard pairs on $F^{d+1}$. -/
theorem isBonded_iff_isBondedLeonardPair_of_mem_omegaSet (hA : A ∈ omegaSet θstar)
    (hB : B ∈ omegaSet θstar) :
    IsBonded A B ↔
      IsBondedLeonardPair (Matrix.toLin' A) (Matrix.toLin' (diagonal θstar))
        (Matrix.toLin' B) (Matrix.toLin' (diagonal θstar)) := by
  rw [isBonded_iff_of_isIrredTridiagonal hA.1.isIrredTridiagonal hB.1.isIrredTridiagonal,
    isBondedLeonardPair_iff hA.2, and_iff_right rfl,
    ← toLin'_bondPartner_eq_leonardPairBondPartner hA]
  exact ⟨congrArg Matrix.toLin', fun h ↦ by simpa using congrArg LinearMap.toMatrix' h⟩

/-- For $A, B \in \Omega(\theta^*)$, $A$ and $B$ are bonded if and only if $A - B$ is diagonal
with diagonal entries $(A - B)_{i, i} = 2 A_{i, i}$ for all $0 \le i \le d$. -/
theorem isBonded_iff_sub_isDiag_and_diag_eq_of_mem_omegaSet (hA : A ∈ omegaSet θstar)
    (hB : B ∈ omegaSet θstar) :
    IsBonded A B ↔ (A - B).IsDiag ∧ ∀ i : Fin (d + 1), (A - B) i i = 2 * A i i :=
  isBonded_iff_sub_isDiag_and_diag_eq hA.1.isIrredTridiagonal hB.1.isIrredTridiagonal

/-- Bonded matrices $A, B \in \Omega(\theta^*)$ are compatible in $\Omega(\theta^*)$. -/
theorem IsBonded.isOmegaCompatible (hA : A ∈ omegaSet θstar) (hB : B ∈ omegaSet θstar)
    (h : IsBonded A B) : IsOmegaCompatible θstar A B :=
  (isOmegaCompatible_iff_sub_isDiag hA hB).mpr
    ((isBonded_iff_sub_isDiag_and_diag_eq_of_mem_omegaSet hA hB).mp h).1

/-- Every matrix $A \in \Omega(\theta^*)$ is compatible in $\Omega(\theta^*)$ with its bond
partner $A^\vee$. -/
theorem isOmegaCompatible_bondPartner (hA : A ∈ omegaSet θstar) :
    IsOmegaCompatible θstar A (bondPartner A) :=
  (isBonded_bondPartner hA.1.isIrredTridiagonal).isOmegaCompatible hA
    (bondPartner_mem_omegaSet hA)

end BondRelationOnOmega

section OmegaParameterCharacterization

variable {d : ℕ} {F : Type*} [Field F] {θstar : Fin (d + 1) → F}
  {A B : Matrix (Fin (d + 1)) (Fin (d + 1)) F}
  {Φ Φ₁ Φ' : LeonardSys F (Fin (d + 1) → F) d}

/-- Predicate stating that $A \in \Omega(\theta^*)$ and $\Phi$ is a Leonard system on $F^{d+1}$
with primary operator $A$, dual operator $\mathrm{diag}(\theta^*)$, and standard matrix-unit dual
primitive idempotents $E^*_i = E_{i, i}$. -/
def IsOmegaLeonardSys {d : ℕ} (θstar : Fin (d + 1) → F)
    (A : Matrix (Fin (d + 1)) (Fin (d + 1)) F)
    (Φ : LeonardSys F (Fin (d + 1) → F) d) : Prop :=
  A ∈ omegaSet θstar ∧ Φ.A = Matrix.toLin' A ∧
    Φ.Astar = Matrix.toLin' (diagonal θstar) ∧
    ∀ i : Fin (d + 1), Φ.Estar i = Matrix.toLin' (Matrix.single i i (1 : F))

/-- Definitional expansion of `IsOmegaLeonardSys`. -/
theorem isOmegaLeonardSys_def {d : ℕ} (θstar : Fin (d + 1) → F)
    (A : Matrix (Fin (d + 1)) (Fin (d + 1)) F)
    (Φ : LeonardSys F (Fin (d + 1) → F) d) :
    IsOmegaLeonardSys θstar A Φ ↔
      A ∈ omegaSet θstar ∧ Φ.A = Matrix.toLin' A ∧
        Φ.Astar = Matrix.toLin' (diagonal θstar) ∧
        ∀ i : Fin (d + 1), Φ.Estar i = Matrix.toLin' (Matrix.single i i (1 : F)) := Iff.rfl

/-- $\Omega$-membership projection from `IsOmegaLeonardSys`. -/
theorem IsOmegaLeonardSys.mem_omegaSet (hΦ : IsOmegaLeonardSys θstar A Φ) :
    A ∈ omegaSet θstar := hΦ.1

/-- Primary-operator projection `Φ.A = Matrix.toLin' A` from `IsOmegaLeonardSys`. -/
theorem IsOmegaLeonardSys.A_eq (hΦ : IsOmegaLeonardSys θstar A Φ) :
    Φ.A = Matrix.toLin' A := hΦ.2.1

/-- Dual-operator projection `Φ.Astar = Matrix.toLin' (diagonal θstar)` from
`IsOmegaLeonardSys`. -/
theorem IsOmegaLeonardSys.Astar_eq (hΦ : IsOmegaLeonardSys θstar A Φ) :
    Φ.Astar = Matrix.toLin' (diagonal θstar) := hΦ.2.2.1

/-- Dual-idempotent projection `Φ.Estar i = Matrix.toLin' (Matrix.single i i 1)` from
`IsOmegaLeonardSys`. -/
theorem IsOmegaLeonardSys.Estar_eq (hΦ : IsOmegaLeonardSys θstar A Φ) (i : Fin (d + 1)) :
    Φ.Estar i = Matrix.toLin' (Matrix.single i i (1 : F)) := hΦ.2.2.2 i

/-- Every matrix $A \in \Omega(\theta^*)$ admits an associated Leonard system $\Phi$ on $F^{d+1}$
satisfying `IsOmegaLeonardSys θstar A Φ`. -/
theorem exists_isOmegaLeonardSys (hA : A ∈ omegaSet θstar) :
    ∃ Φ : LeonardSys F (Fin (d + 1) → F) d, IsOmegaLeonardSys θstar A Φ := by
  rcases formsLeonardPair_iff_exists_isLeonardBasis.mp hA.2 with ⟨d', _, ⟨bA, hbA⟩⟩
  have hdim : d + 1 = d' + 1 := by
    have h1 := Module.finrank_eq_card_basis bA
    rw [Fintype.card_fin, Module.finrank_fin_fun] at h1
    exact h1
  obtain rfl : d = d' := Nat.succ.inj hdim
  let b₀ := Pi.basisFun F (Fin (d + 1))
  have hb₀ : IsLeonardBasis (Matrix.toLin' (diagonal θstar)) (Matrix.toLin' A) b₀ :=
    isLeonardBasis_basisFun_of_mem_omegaSet hA
  let Φ : LeonardSys F (Fin (d + 1) → F) d :=
    ⟨Matrix.toLin' A, basisIdempotent (Matrix.toLin' A) bA,
      Matrix.toLin' (diagonal θstar), basisIdempotent (Matrix.toLin' (diagonal θstar)) b₀,
      isStandardOrdering_basisIdempotent hbA hb₀,
      isStandardOrdering_basisIdempotent hb₀ hbA⟩
  have hbdiag : basisDiag (Matrix.toLin' (diagonal θstar)) b₀ = θstar := by
    ext i
    rw [basisDiag_def, LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin',
      diagonal_apply_eq]
  refine ⟨Φ, hA, rfl, rfl, fun i ↦ ?_⟩
  change basisIdempotent (Matrix.toLin' (diagonal θstar)) b₀ i =
    Matrix.toLin' (Matrix.single i i (1 : F))
  rw [basisIdempotent_def, hbdiag,
    primitiveIdempotent_toLin'_diagonal (injective_of_mem_omegaSet hA) i]

/-- Every Leonard system $\Psi$ of diameter $d$ over $F$ is isomorphic to a Leonard system $\Phi$
on $F^{d+1}$ satisfying `IsOmegaLeonardSys Ψ.thetaStar A Φ` via a normalized Krylov-projected
basis. -/
theorem exists_isOmegaLeonardSys_isIsomorphic {V : Type*} [AddCommGroup V] [Module F V]
    (Ψ : LeonardSys F V d) :
    ∃ (A : Matrix (Fin (d + 1)) (Fin (d + 1)) F) (Φ : LeonardSys F (Fin (d + 1) → F) d),
      IsOmegaLeonardSys Ψ.thetaStar A Φ ∧ Ψ.IsIsomorphic Φ := by
  let v := Ψ.isStandardOrdering_Estar.1.someBasis 0
  have hv_mem : v ∈ LinearMap.range (Ψ.Estar 0) :=
    Ψ.isStandardOrdering_Estar.1.someBasis_mem_range 0
  have hv_ne : v ≠ 0 := (Ψ.isStandardOrdering_Estar.1.someBasis).ne_zero 0
  let b := Ψ.krylovProjBasis hv_mem hv_ne
  let σ : Module.End F V ≃ₐ[F] Module.End F (Fin (d + 1) → F) :=
    (LinearMap.toMatrixAlgEquiv b).trans Matrix.toLinAlgEquiv'
  let A := LinearMap.toMatrix b b Ψ.A
  let Φ := Ψ.mapAlgEquiv σ
  have hΦA : Φ.A = Matrix.toLin' A := rfl
  have hΦAs : Φ.Astar = Matrix.toLin' (diagonal Ψ.thetaStar) := by
    change Matrix.toLin' (LinearMap.toMatrix b b Ψ.Astar) = _
    rw [Ψ.toMatrix_Astar_krylovProjBasis hv_mem hv_ne]
  have hA_omega : A ∈ omegaSet Ψ.thetaStar :=
    ⟨(isLeonardBasis_and_isNormalized_krylovProjBasis Ψ hv_mem hv_ne).2,
      hΦA ▸ hΦAs ▸ Φ.formsLeonardPair⟩
  have hb_mem : ∀ j : Fin (d + 1), b j ∈ LinearMap.range (Ψ.Estar j) :=
    Ψ.krylovProjBasis_mem_range_Estar hv_mem hv_ne
  have hΦEs : ∀ i : Fin (d + 1), Φ.Estar i = Matrix.toLin' (Matrix.single i i (1 : F)) := by
    intro i
    change Matrix.toLin' (LinearMap.toMatrix b b (Ψ.Estar i)) = _
    congr 1
    ext r s
    rw [LinearMap.toMatrix_apply, Matrix.single_apply]
    by_cases his : i = s
    · subst his
      rw [Ψ.isStandardOrdering_Estar.1.apply_of_mem_range (hb_mem i), b.repr_self]
      by_cases hri : r = i
      · subst hri; simp
      · simp [Finsupp.single_eq_of_ne hri, Ne.symm hri]
    · rw [Ψ.isStandardOrdering_Estar.1.apply_of_mem_range_of_ne his (hb_mem s), map_zero,
        Finsupp.zero_apply]
      exact (ite_eq_right_iff.mpr fun ⟨_, h⟩ ↦ absurd h his).symm
  exact ⟨A, Φ, ⟨hA_omega, hΦA, hΦAs, hΦEs⟩, ⟨σ, rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩

/-- If `IsOmegaLeonardSys θstar A Φ` holds, the dual eigenvalue sequence of $\Phi$ equals
$\theta^*$. -/
theorem IsOmegaLeonardSys.thetaStar_eq (hΦ : IsOmegaLeonardSys θstar A Φ) :
    Φ.thetaStar = θstar := by
  rw [Φ.thetaStar_def]
  refine (Φ.isStandardOrdering_Estar.1.eq_eigenvalueSeq ?_).symm
  rw [hΦ.Astar_eq]
  simp_rw [hΦ.Estar_eq, ← map_smul, ← map_sum]
  congr 1
  ext j k
  rw [diagonal_apply, Matrix.sum_apply]
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk]
    exact (Finset.sum_eq_zero fun i _ ↦ by
      simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp [hjk]
      · simp [hij]).symm

/-- Every standard basis vector $e_i$ of $F^{d+1}$ belongs to $E^*_i F^{d+1}$ under
`IsOmegaLeonardSys θstar A Φ`. -/
theorem IsOmegaLeonardSys.stdBasis_mem_range_Estar (hΦ : IsOmegaLeonardSys θstar A Φ)
    (i : Fin (d + 1)) :
    Pi.basisFun F (Fin (d + 1)) i ∈ LinearMap.range (Φ.Estar i) := by
  refine ⟨Pi.basisFun F (Fin (d + 1)) i, ?_⟩
  rw [hΦ.Estar_eq i, Matrix.toLin'_apply, Pi.basisFun_apply, Matrix.single_mulVec]
  ext m
  by_cases hmi : m = i <;> simp [hmi]

/-- Under `IsOmegaLeonardSys θstar A Φ`, the diagonal entries of $A$ coincide with the diagonal
intersection numbers $a_i$ of $\Phi$: $A_{i, i} = a_i$ for all $0 \le i \le d$. -/
theorem IsOmegaLeonardSys.diag_eq_interA (hΦ : IsOmegaLeonardSys θstar A Φ) (i : Fin (d + 1)) :
    A i i = Φ.interA i := by
  have h := Φ.toMatrix_A_diag_of_mem_range_Estar hΦ.stdBasis_mem_range_Estar i
  rwa [hΦ.A_eq, LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin'] at h

/-- Under `IsOmegaLeonardSys θstar A Φ`, the superdiagonal entries of $A$ coincide with the
off-diagonal invariants $x_{k+1}$ of $\Phi$: $A_{k, k+1} = x_{k+1}$ for all $0 \le k < d$. -/
theorem IsOmegaLeonardSys.superdiag_eq_interX (hΦ : IsOmegaLeonardSys θstar A Φ) (k : Fin d) :
    A k.castSucc k.succ = Φ.interX k := by
  let b₀ := Pi.basisFun F (Fin (d + 1))
  have hmat : LinearMap.toMatrix b₀ b₀ Φ.A = A := by
    rw [hΦ.A_eq, LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
  have h := (toMatrix_A_of_mem_range_Estar_of_isNormalized Φ hΦ.stdBasis_mem_range_Estar
    (hmat.symm ▸ hΦ.mem_omegaSet.1)).2.2.1 k
  rwa [hmat] at h

/-- Passing simultaneously to `bondPartner A` and `leonardSysBondPartner Φ` preserves
`IsOmegaLeonardSys`. -/
theorem IsOmegaLeonardSys.bondPartner (hΦ : IsOmegaLeonardSys θstar A Φ) :
    IsOmegaLeonardSys θstar (Papers.arxiv_2112_13326.bondPartner A)
      (leonardSysBondPartner Φ) := by
  refine ⟨bondPartner_mem_omegaSet hΦ.mem_omegaSet, ?_, hΦ.Astar_eq, hΦ.Estar_eq⟩
  rw [← leonardPairBondPartner_eq hΦ.mem_omegaSet.2 Φ hΦ.A_eq hΦ.Astar_eq,
    toLin'_bondPartner_eq_leonardPairBondPartner hΦ.mem_omegaSet]

/-- Shifting $A$ by $\zeta I$ corresponds to the affine Leonard system
`Φ.affine 1 ζ 1 0 one_ne_zero one_ne_zero` in `IsOmegaLeonardSys`. -/
theorem IsOmegaLeonardSys.add_smul_one (hΦ : IsOmegaLeonardSys θstar A Φ) (ζ : F) :
    IsOmegaLeonardSys θstar (A + ζ • 1) (Φ.affine 1 ζ 1 0 one_ne_zero one_ne_zero) := by
  refine ⟨add_smul_one_mem_omegaSet hΦ.mem_omegaSet ζ, ?_, ?_, fun i ↦ ?_⟩
  · rw [Φ.affine_A, one_smul, hΦ.A_eq, Algebra.algebraMap_eq_smul_one, map_add, map_smul,
      Matrix.toLin'_one]
    rfl
  · rw [Φ.affine_Astar, one_smul, map_zero, add_zero, hΦ.Astar_eq]
  · rw [Φ.affine_Estar]; exact hΦ.Estar_eq i

/-- Reversing the primary primitive idempotents ($\Phi^\Downarrow$) preserves
`IsOmegaLeonardSys θstar A`. -/
theorem IsOmegaLeonardSys.ddown (hΦ : IsOmegaLeonardSys θstar A Φ) :
    IsOmegaLeonardSys θstar A Φ.ddown :=
  ⟨hΦ.mem_omegaSet, hΦ.A_eq, hΦ.Astar_eq, hΦ.Estar_eq⟩

/-- Any two Leonard systems on $F^{d+1}$ satisfying `IsOmegaLeonardSys θstar A` are either equal
or related by $\Phi^\Downarrow$. -/
theorem IsOmegaLeonardSys.eq_or_eq_ddown (hΦ : IsOmegaLeonardSys θstar A Φ)
    (hΦ₁ : IsOmegaLeonardSys θstar A Φ₁) :
    Φ₁ = Φ ∨ Φ₁ = Φ.ddown := by
  have hnot_rev : d ≥ 1 → Φ₁.Estar ≠ Φ.Estar ∘ Fin.rev := by
    intro hd hEq
    have h0 := congrArg LinearMap.toMatrix' (congr_fun hEq 0)
    rw [hΦ₁.Estar_eq 0, Function.comp_apply, show Fin.rev (0 : Fin (d + 1)) = Fin.last d from
      Fin.ext (by simp), hΦ.Estar_eq (Fin.last d), LinearMap.toMatrix'_toLin',
      LinearMap.toMatrix'_toLin'] at h0
    have h00 := congr_fun (congr_fun h0 0) 0
    have hne : (Fin.last d : Fin (d + 1)) ≠ 0 := Fin.ne_of_val_ne (by simp; omega)
    simp [hne] at h00
  rcases Φ.eq_of_associated (hΦ₁.A_eq.trans hΦ.A_eq.symm)
    (hΦ₁.Astar_eq.trans hΦ.Astar_eq.symm) with rfl | hdown | rfl | hdd
  · exact Or.inl rfl
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · left
      rw [hdown]
      ext : 1; · rfl
      · rfl
      · rfl
      · funext i; fin_cases i; rfl
    · exact absurd (hdown ▸ Φ.down_Estar) (hnot_rev hd)
  · exact Or.inr rfl
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · right
      rw [hdd]
      ext : 1; · rfl
      · funext i; fin_cases i; rfl
      · rfl
      · funext i; fin_cases i; rfl
    · exact absurd (by rw [hdd, Φ.down.ddown_Estar, Φ.down_Estar]) (hnot_rev hd)

/-- For $d \ge 3$, any two Leonard systems $\Phi, \Phi'$ associated with matrices
$A, B \in \Omega(\theta^*)$ via `IsOmegaLeonardSys` have the same fundamental constant $\beta$. -/
theorem IsOmegaLeonardSys.fundConst_eq (hd : 3 ≤ d) (hΦ : IsOmegaLeonardSys θstar A Φ)
    (hΦ' : IsOmegaLeonardSys θstar B Φ') :
    Φ.fundConst hd = Φ'.fundConst hd := by
  have h1 := Φ.isAdmissible_paramArray.thetaStar_ratio_eq_fundConst_add_one hd 0 (by omega)
  have h2 := Φ'.isAdmissible_paramArray.thetaStar_ratio_eq_fundConst_add_one hd 0 (by omega)
  rw [Φ.paramArray_thetaStar, hΦ.thetaStar_eq, ← LeonardSys.fundConst_def] at h1
  rw [Φ'.paramArray_thetaStar, hΦ'.thetaStar_eq, ← LeonardSys.fundConst_def] at h2
  linear_combination h2 - h1

/-- Under `IsOmegaLeonardSys θstar A Φ` and `IsOmegaLeonardSys θstar B Φ'`, the diagonal entries
of $A - B$ satisfy $(A - B)_{i, i} = a_i - a'_i$ for all $0 \le i \le d$. -/
theorem IsOmegaLeonardSys.sub_diag_eq_interA_sub (hΦ : IsOmegaLeonardSys θstar A Φ)
    (hΦ' : IsOmegaLeonardSys θstar B Φ') (i : Fin (d + 1)) :
    (A - B) i i = Φ.interA i - Φ'.interA i := by
  rw [Matrix.sub_apply, hΦ.diag_eq_interA i, hΦ'.diag_eq_interA i]

/-- When $A, B \in \Omega(\theta^*)$ are compatible, $K = A - B$ is a diagonal companion of $A$
with diagonal entries $K_{i, i} = a_i - a'_i$ ($0 \le i \le d$). -/
theorem IsOmegaLeonardSys.isDiag_sub_and_diag_eq_of_isOmegaCompatible
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hcomp : IsOmegaCompatible θstar A B) :
    IsOmegaCompanion θstar A (A - B) ∧ (A - B).IsDiag ∧
      ∀ i : Fin (d + 1), (A - B) i i = Φ.interA i - Φ'.interA i :=
  ⟨hcomp.isOmegaCompanion_sub, hcomp.isOmegaCompanion_sub.isDiag, hΦ.sub_diag_eq_interA_sub hΦ'⟩

/-- Under `IsOmegaLeonardSys θstar A Φ` and `IsOmegaLeonardSys θstar B Φ'`, $A$ and $B$ are
compatible if and only if $x_i = x'_i$ for all $1 \le i \le d$. -/
theorem isOmegaCompatible_iff_interX_eq (hΦ : IsOmegaLeonardSys θstar A Φ)
    (hΦ' : IsOmegaLeonardSys θstar B Φ') :
    IsOmegaCompatible θstar A B ↔ ∀ k : Fin d, Φ.interX k = Φ'.interX k := by
  rw [isOmegaCompatible_iff_superdiag_eq hΦ.mem_omegaSet hΦ'.mem_omegaSet]
  simp_rw [hΦ.superdiag_eq_interX, hΦ'.superdiag_eq_interX]

/-- Under `IsOmegaLeonardSys θstar A Φ` and `IsOmegaLeonardSys θstar B Φ'`, equality of
off-diagonal invariants $x_i = x'_i$ ($1 \le i \le d$) is equivalent to
$\varphi_i \phi_i = \varphi'_i \phi'_i$ ($1 \le i \le d$). -/
theorem interX_eq_iff_splitSeq_mul_eq_of_isOmegaLeonardSys
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ') :
    (∀ k : Fin d, Φ.interX k = Φ'.interX k) ↔
      (∀ k : Fin d,
        Φ.firstSplitSeq k * Φ.secondSplitSeq k = Φ'.firstSplitSeq k * Φ'.secondSplitSeq k) :=
  interX_eq_iff_splitSeq_mul_eq Φ Φ' (hΦ'.Astar_eq.trans hΦ.Astar_eq.symm)
    (funext fun i ↦ (hΦ'.Estar_eq i).trans (hΦ.Estar_eq i).symm)

/-- Under `IsOmegaLeonardSys θstar A Φ` and `IsOmegaLeonardSys θstar B Φ'`, $A$ and $B$ are
compatible if and only if $\varphi_i \phi_i = \varphi'_i \phi'_i$ for all $1 \le i \le d$. -/
theorem isOmegaCompatible_iff_splitSeq_mul_eq (hΦ : IsOmegaLeonardSys θstar A Φ)
    (hΦ' : IsOmegaLeonardSys θstar B Φ') :
    IsOmegaCompatible θstar A B ↔
      ∀ k : Fin d,
        Φ.firstSplitSeq k * Φ.secondSplitSeq k = Φ'.firstSplitSeq k * Φ'.secondSplitSeq k :=
  (isOmegaCompatible_iff_interX_eq hΦ hΦ').trans
    (interX_eq_iff_splitSeq_mul_eq_of_isOmegaLeonardSys hΦ hΦ')

/-- Main parameter-array characterization of compatibility on $\Omega(\theta^*)$: the following
three conditions are equivalent: (1) $A$ and $B$ are compatible; (2) $x_i = x'_i$ for all
$1 \le i \le d$; (3) $\varphi_i \phi_i = \varphi'_i \phi'_i$ for all $1 \le i \le d$. -/
theorem isOmegaCompatible_interX_splitSeq_tfae (hΦ : IsOmegaLeonardSys θstar A Φ)
    (hΦ' : IsOmegaLeonardSys θstar B Φ') :
    List.TFAE [IsOmegaCompatible θstar A B,
      ∀ k : Fin d, Φ.interX k = Φ'.interX k,
      ∀ k : Fin d,
        Φ.firstSplitSeq k * Φ.secondSplitSeq k = Φ'.firstSplitSeq k * Φ'.secondSplitSeq k] := by
  tfae_have 1 ↔ 2 := isOmegaCompatible_iff_interX_eq hΦ hΦ'
  tfae_have 2 ↔ 3 := interX_eq_iff_splitSeq_mul_eq_of_isOmegaLeonardSys hΦ hΦ'
  tfae_finish

private lemma exists_eq_add_smul_one_of_splitSeq_eq (hΦ : IsOmegaLeonardSys θstar A Φ)
    (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (h : ∀ k : Fin d, Φ'.firstSplitSeq k = Φ.firstSplitSeq k ∧
      Φ'.secondSplitSeq k = Φ.secondSplitSeq k) :
    ∃ ζ : F, B = A + ζ • 1 := by
  have hθs : Φ'.paramArray.thetaStar = Φ.paramArray.thetaStar := by
    rw [Φ'.paramArray_thetaStar, Φ.paramArray_thetaStar, hΦ'.thetaStar_eq, hΦ.thetaStar_eq]
  have hφ : Φ'.paramArray.varphi = Φ.paramArray.varphi := funext fun k ↦ (h k).1
  have hϕ : Φ'.paramArray.phi = Φ.paramArray.phi := funext fun k ↦ (h k).2
  obtain ⟨ζ, hζ⟩ := theta_eq_add_const_of_varphi_eq_and_phi_eq
    Φ.isAdmissible_paramArray Φ'.isAdmissible_paramArray hθs hφ hϕ
  let Ψ := Φ.affine 1 ζ 1 0 one_ne_zero one_ne_zero
  have hΨ : IsOmegaLeonardSys θstar (A + ζ • 1) Ψ := hΦ.add_smul_one ζ
  have hpar : Ψ.paramArray = Φ'.paramArray := by
    rw [Φ.affine_paramArray, Φ'.paramArray_def]
    congr 1
    · ext i; simpa [Φ.paramArray_theta, Φ'.paramArray_theta] using (hζ i).symm
    · ext i; simp [hΦ.thetaStar_eq, hΦ'.thetaStar_eq]
    · ext k; simp [(h k).1]
    · ext k; simp [(h k).2]
  rcases (Ψ.isIsomorphic_iff_paramArray_eq Φ').mpr hpar with ⟨σ, hσA, hσAs, _, _⟩
  have hLPiso : IsLeonardPairIso (Matrix.toLin' (A + ζ • 1)) (Matrix.toLin' (diagonal θstar))
      (Matrix.toLin' B) (Matrix.toLin' (diagonal θstar)) :=
    ⟨σ, (congrArg σ hΨ.A_eq.symm).trans (hσA.trans hΦ'.A_eq),
      (congrArg σ hΨ.Astar_eq.symm).trans (hσAs.trans hΦ'.Astar_eq)⟩
  exact ⟨ζ, ((isLeonardPairIso_toLin'_iff_eq_of_mem_omegaSet
    hΨ.mem_omegaSet hΦ'.mem_omegaSet).mp hLPiso).symm⟩

/-- Under `IsOmegaLeonardSys θstar A Φ` and `IsOmegaLeonardSys θstar B Φ'`, $B = A + \zeta I$ for
some $\zeta \in F$ if and only if either $(\varphi'_i, \phi'_i) = (\varphi_i, \phi_i)$ for all $i$
or $(\varphi'_i, \phi'_i) = (\phi_i, \varphi_i)$ for all $i$. -/
theorem exists_eq_add_smul_one_iff_splitSeq (hΦ : IsOmegaLeonardSys θstar A Φ)
    (hΦ' : IsOmegaLeonardSys θstar B Φ') :
    (∃ ζ : F, B = A + ζ • 1) ↔
      (∀ k : Fin d,
          Φ'.firstSplitSeq k = Φ.firstSplitSeq k ∧ Φ'.secondSplitSeq k = Φ.secondSplitSeq k) ∨
        (∀ k : Fin d,
          Φ'.firstSplitSeq k = Φ.secondSplitSeq k ∧ Φ'.secondSplitSeq k = Φ.firstSplitSeq k) := by
  constructor
  · rintro ⟨ζ, rfl⟩
    let Ψ := Φ.affine 1 ζ 1 0 one_ne_zero one_ne_zero
    have hΨ : IsOmegaLeonardSys θstar (A + ζ • 1) Ψ := hΦ.add_smul_one ζ
    rcases hΨ.eq_or_eq_ddown hΦ' with rfl | rfl
    · left
      intro k
      simp [Ψ, Φ.affine_firstSplitSeq, Φ.affine_secondSplitSeq]
    · right
      intro k
      simp [Ψ, Φ.affine_firstSplitSeq, Φ.affine_secondSplitSeq]
  · rintro (h1 | h2)
    · exact exists_eq_add_smul_one_of_splitSeq_eq hΦ hΦ' h1
    · refine exists_eq_add_smul_one_of_splitSeq_eq hΦ.ddown hΦ' fun k ↦ ?_
      rw [Φ.ddown_firstSplitSeq, Φ.ddown_secondSplitSeq]
      exact h2 k

/-- Under `IsOmegaLeonardSys θstar A Φ` and `IsOmegaLeonardSys θstar B Φ'`,
$B = A^\vee + \zeta I$ for some $\zeta \in F$ if and only if either
$(\varphi'_i, \phi'_i) = (-\varphi_i, -\phi_i)$ for all $i$ or
$(\varphi'_i, \phi'_i) = (-\phi_i, -\varphi_i)$ for all $i$. -/
theorem exists_eq_bondPartner_add_smul_one_iff_splitSeq (hΦ : IsOmegaLeonardSys θstar A Φ)
    (hΦ' : IsOmegaLeonardSys θstar B Φ') :
    (∃ ζ : F, B = bondPartner A + ζ • 1) ↔
      (∀ k : Fin d,
          Φ'.firstSplitSeq k = -Φ.firstSplitSeq k ∧
            Φ'.secondSplitSeq k = -Φ.secondSplitSeq k) ∨
        (∀ k : Fin d,
          Φ'.firstSplitSeq k = -Φ.secondSplitSeq k ∧
            Φ'.secondSplitSeq k = -Φ.firstSplitSeq k) := by
  rw [exists_eq_add_smul_one_iff_splitSeq hΦ.bondPartner hΦ']
  simp only [leonardSysBondPartner_firstSplitSeq, leonardSysBondPartner_secondSplitSeq,
    Pi.neg_apply]

/-- Generic $(R, S, T)$ refinement bridge ($d \ge 3$): if both $\Phi$ and $\Phi'$ satisfy the
$(R, S, T)$ decomposition of $\varphi_i \phi_i$ with common coefficients $R, S, T$ and at least
one $T_k \neq 0$, then $A$ and $B$ are compatible in $\Omega(\theta^*)$ if and only if
$\kappa = \kappa'$, $\varphi_1 \phi_1 = \varphi'_1 \phi'_1$, and
$\varphi_d \phi_d = \varphi'_d \phi'_d$. -/
theorem isOmegaCompatible_iff_invVal_and_endpoints_of_rst (hd : 3 ≤ d)
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (R S T : Fin d → F) (hT : ∃ k : Fin d, T k ≠ 0)
    (hRST : ∀ k : Fin d,
      Φ.paramArray.varphi k * Φ.paramArray.phi k /
          ((Φ.paramArray.thetaStar k.castSucc - Φ.paramArray.thetaStar (Fin.last d)) *
            (Φ.paramArray.thetaStar k.succ - Φ.paramArray.thetaStar 0)) =
        R k * (Φ.paramArray.varphi ⟨0, by omega⟩ * Φ.paramArray.phi ⟨0, by omega⟩) /
            ((Φ.paramArray.thetaStar k.succ - Φ.paramArray.thetaStar 0) *
              (Φ.paramArray.thetaStar 0 - Φ.paramArray.thetaStar (Fin.last d))) +
          S k * (Φ.paramArray.varphi ⟨d - 1, by omega⟩ * Φ.paramArray.phi ⟨d - 1, by omega⟩) /
            ((Φ.paramArray.thetaStar (Fin.last d) - Φ.paramArray.thetaStar k.castSucc) *
              (Φ.paramArray.thetaStar 0 - Φ.paramArray.thetaStar (Fin.last d))) +
          T k * Φ.paramArray.invVal hd)
    (hRST' : ∀ k : Fin d,
      Φ'.paramArray.varphi k * Φ'.paramArray.phi k /
          ((Φ'.paramArray.thetaStar k.castSucc - Φ'.paramArray.thetaStar (Fin.last d)) *
            (Φ'.paramArray.thetaStar k.succ - Φ'.paramArray.thetaStar 0)) =
        R k * (Φ'.paramArray.varphi ⟨0, by omega⟩ * Φ'.paramArray.phi ⟨0, by omega⟩) /
            ((Φ'.paramArray.thetaStar k.succ - Φ'.paramArray.thetaStar 0) *
              (Φ'.paramArray.thetaStar 0 - Φ'.paramArray.thetaStar (Fin.last d))) +
          S k * (Φ'.paramArray.varphi ⟨d - 1, by omega⟩ * Φ'.paramArray.phi ⟨d - 1, by omega⟩) /
            ((Φ'.paramArray.thetaStar (Fin.last d) - Φ'.paramArray.thetaStar k.castSucc) *
              (Φ'.paramArray.thetaStar 0 - Φ'.paramArray.thetaStar (Fin.last d))) +
          T k * Φ'.paramArray.invVal hd) :
    IsOmegaCompatible θstar A B ↔
      Φ.invVal hd = Φ'.invVal hd ∧
        Φ.firstSplitSeq ⟨0, by omega⟩ * Φ.secondSplitSeq ⟨0, by omega⟩ =
          Φ'.firstSplitSeq ⟨0, by omega⟩ * Φ'.secondSplitSeq ⟨0, by omega⟩ ∧
        Φ.firstSplitSeq ⟨d - 1, by omega⟩ * Φ.secondSplitSeq ⟨d - 1, by omega⟩ =
          Φ'.firstSplitSeq ⟨d - 1, by omega⟩ * Φ'.secondSplitSeq ⟨d - 1, by omega⟩ := by
  have hθs : Φ.paramArray.thetaStar = θstar := by rw [Φ.paramArray_thetaStar, hΦ.thetaStar_eq]
  have hθs' : Φ'.paramArray.thetaStar = θstar := by rw [Φ'.paramArray_thetaStar, hΦ'.thetaStar_eq]
  have hinj : Function.Injective θstar := injective_of_mem_omegaSet hΦ.mem_omegaSet
  rw [isOmegaCompatible_iff_splitSeq_mul_eq hΦ hΦ']
  constructor
  · intro hall
    refine ⟨?_, hall ⟨0, by omega⟩, hall ⟨d - 1, by omega⟩⟩
    obtain ⟨k₀, hk₀⟩ := hT
    have e1 := hRST k₀
    have e2 := hRST' k₀
    rw [hθs, Φ.paramArray_varphi, Φ.paramArray_phi, ← LeonardSys.invVal_def] at e1
    rw [hθs', Φ'.paramArray_varphi, Φ'.paramArray_phi, ← LeonardSys.invVal_def,
      ← hall k₀, ← hall ⟨0, by omega⟩, ← hall ⟨d - 1, by omega⟩] at e2
    have hmul : T k₀ * Φ.invVal hd = T k₀ * Φ'.invVal hd := by linear_combination e2 - e1
    exact mul_left_cancel₀ hk₀ hmul
  · rintro ⟨hκ, h0, hd1⟩ k
    have hden :
        (θstar k.castSucc - θstar (Fin.last d)) * (θstar k.succ - θstar 0) ≠ 0 :=
      mul_ne_zero
        (sub_ne_zero.mpr (hinj.ne (Fin.ne_of_val_ne (by simp [Fin.val_castSucc]; omega))))
        (sub_ne_zero.mpr (hinj.ne (Fin.succ_ne_zero k)))
    have e1 := hRST k
    have e2 := hRST' k
    rw [hθs, Φ.paramArray_varphi, Φ.paramArray_phi, ← LeonardSys.invVal_def] at e1
    rw [hθs', Φ'.paramArray_varphi, Φ'.paramArray_phi, ← LeonardSys.invVal_def,
      ← h0, ← hd1, ← hκ] at e2
    exact (div_left_inj₀ hden).mp (e1.trans e2.symm)

/-- Left-associated variant of `isOmegaCompatible_iff_invVal_and_endpoints_of_rst` with
`R k * φ₀ * ϕ₀` and `S k * φ_{d-1} * ϕ_{d-1}`. -/
theorem isOmegaCompatible_iff_invVal_and_endpoints_of_rst' (hd : 3 ≤ d)
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (R S T : Fin d → F) (hT : ∃ k : Fin d, T k ≠ 0)
    (hRST : ∀ k : Fin d,
      Φ.paramArray.varphi k * Φ.paramArray.phi k /
          ((Φ.paramArray.thetaStar k.castSucc - Φ.paramArray.thetaStar (Fin.last d)) *
            (Φ.paramArray.thetaStar k.succ - Φ.paramArray.thetaStar 0)) =
        R k * Φ.paramArray.varphi ⟨0, by omega⟩ * Φ.paramArray.phi ⟨0, by omega⟩ /
            ((Φ.paramArray.thetaStar k.succ - Φ.paramArray.thetaStar 0) *
              (Φ.paramArray.thetaStar 0 - Φ.paramArray.thetaStar (Fin.last d))) +
          S k * Φ.paramArray.varphi ⟨d - 1, by omega⟩ * Φ.paramArray.phi ⟨d - 1, by omega⟩ /
            ((Φ.paramArray.thetaStar (Fin.last d) - Φ.paramArray.thetaStar k.castSucc) *
              (Φ.paramArray.thetaStar 0 - Φ.paramArray.thetaStar (Fin.last d))) +
          T k * Φ.paramArray.invVal hd)
    (hRST' : ∀ k : Fin d,
      Φ'.paramArray.varphi k * Φ'.paramArray.phi k /
          ((Φ'.paramArray.thetaStar k.castSucc - Φ'.paramArray.thetaStar (Fin.last d)) *
            (Φ'.paramArray.thetaStar k.succ - Φ'.paramArray.thetaStar 0)) =
        R k * Φ'.paramArray.varphi ⟨0, by omega⟩ * Φ'.paramArray.phi ⟨0, by omega⟩ /
            ((Φ'.paramArray.thetaStar k.succ - Φ'.paramArray.thetaStar 0) *
              (Φ'.paramArray.thetaStar 0 - Φ'.paramArray.thetaStar (Fin.last d))) +
          S k * Φ'.paramArray.varphi ⟨d - 1, by omega⟩ * Φ'.paramArray.phi ⟨d - 1, by omega⟩ /
            ((Φ'.paramArray.thetaStar (Fin.last d) - Φ'.paramArray.thetaStar k.castSucc) *
              (Φ'.paramArray.thetaStar 0 - Φ'.paramArray.thetaStar (Fin.last d))) +
          T k * Φ'.paramArray.invVal hd) :
    IsOmegaCompatible θstar A B ↔
      Φ.invVal hd = Φ'.invVal hd ∧
        Φ.firstSplitSeq ⟨0, by omega⟩ * Φ.secondSplitSeq ⟨0, by omega⟩ =
          Φ'.firstSplitSeq ⟨0, by omega⟩ * Φ'.secondSplitSeq ⟨0, by omega⟩ ∧
        Φ.firstSplitSeq ⟨d - 1, by omega⟩ * Φ.secondSplitSeq ⟨d - 1, by omega⟩ =
          Φ'.firstSplitSeq ⟨d - 1, by omega⟩ * Φ'.secondSplitSeq ⟨d - 1, by omega⟩ := by
  refine isOmegaCompatible_iff_invVal_and_endpoints_of_rst hd hΦ hΦ' R S T hT
    (fun k ↦ ?_) (fun k ↦ ?_)
  · simpa only [mul_assoc] using hRST k
  · simpa only [mul_assoc] using hRST' k

/-- Equivalence between $\varphi_1 \phi_1 = \varphi'_1 \phi'_1$ and
$(a_0 - \theta_0)(a_0 - \theta_d) = (a'_0 - \theta'_0)(a'_0 - \theta'_d)$ when $d \ge 1$. -/
theorem splitSeq_zero_mul_eq_iff_interA_zero (hd : 1 ≤ d)
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ') :
    Φ.firstSplitSeq ⟨0, hd⟩ * Φ.secondSplitSeq ⟨0, hd⟩ =
        Φ'.firstSplitSeq ⟨0, hd⟩ * Φ'.secondSplitSeq ⟨0, hd⟩ ↔
      (Φ.interA 0 - Φ.theta 0) * (Φ.interA 0 - Φ.theta (Fin.last d)) =
        (Φ'.interA 0 - Φ'.theta 0) * (Φ'.interA 0 - Φ'.theta (Fin.last d)) := by
  have hinj : Function.Injective θstar := injective_of_mem_omegaSet hΦ.mem_omegaSet
  have hsq : (θstar 0 - θstar ⟨1, by omega⟩) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (sub_ne_zero.mpr (hinj.ne (Fin.ne_of_val_ne (by simp))))
  rw [Φ.firstSplitSeq_zero_eq_interA hd, Φ.secondSplitSeq_zero_eq_interA hd,
    Φ'.firstSplitSeq_zero_eq_interA hd, Φ'.secondSplitSeq_zero_eq_interA hd,
    hΦ.thetaStar_eq, hΦ'.thetaStar_eq]
  change ((Φ.interA 0 - Φ.theta 0) * (θstar 0 - θstar ⟨1, by omega⟩)) *
      ((Φ.interA 0 - Φ.theta (Fin.last d)) * (θstar 0 - θstar ⟨1, by omega⟩)) =
    ((Φ'.interA 0 - Φ'.theta 0) * (θstar 0 - θstar ⟨1, by omega⟩)) *
      ((Φ'.interA 0 - Φ'.theta (Fin.last d)) * (θstar 0 - θstar ⟨1, by omega⟩)) ↔ _
  have hL :
      ((Φ.interA 0 - Φ.theta 0) * (θstar 0 - θstar ⟨1, by omega⟩)) *
        ((Φ.interA 0 - Φ.theta (Fin.last d)) * (θstar 0 - θstar ⟨1, by omega⟩)) =
      (Φ.interA 0 - Φ.theta 0) * (Φ.interA 0 - Φ.theta (Fin.last d)) *
        (θstar 0 - θstar ⟨1, by omega⟩) ^ 2 := by ring
  have hR :
      ((Φ'.interA 0 - Φ'.theta 0) * (θstar 0 - θstar ⟨1, by omega⟩)) *
        ((Φ'.interA 0 - Φ'.theta (Fin.last d)) * (θstar 0 - θstar ⟨1, by omega⟩)) =
      (Φ'.interA 0 - Φ'.theta 0) * (Φ'.interA 0 - Φ'.theta (Fin.last d)) *
        (θstar 0 - θstar ⟨1, by omega⟩) ^ 2 := by ring
  rw [hL, hR]
  exact mul_left_inj' hsq

/-- Equivalence between $\varphi_d \phi_d = \varphi'_d \phi'_d$ and
$(a_d - \theta_0)(a_d - \theta_d) = (a'_d - \theta'_0)(a'_d - \theta'_d)$ when $d \ge 1$. -/
theorem splitSeq_last_mul_eq_iff_interA_last (hd : 1 ≤ d)
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ') :
    Φ.firstSplitSeq ⟨d - 1, by omega⟩ * Φ.secondSplitSeq ⟨d - 1, by omega⟩ =
        Φ'.firstSplitSeq ⟨d - 1, by omega⟩ * Φ'.secondSplitSeq ⟨d - 1, by omega⟩ ↔
      (Φ.interA (Fin.last d) - Φ.theta 0) * (Φ.interA (Fin.last d) - Φ.theta (Fin.last d)) =
        (Φ'.interA (Fin.last d) - Φ'.theta 0) *
          (Φ'.interA (Fin.last d) - Φ'.theta (Fin.last d)) := by
  have hinj : Function.Injective θstar := injective_of_mem_omegaSet hΦ.mem_omegaSet
  have hsq : (θstar (Fin.last d) - θstar ⟨d - 1, by omega⟩) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (sub_ne_zero.mpr (hinj.ne (Fin.ne_of_val_ne (by simp; omega))))
  rw [Φ.firstSplitSeq_last_eq_interA hd, Φ.secondSplitSeq_last_eq_interA hd,
    Φ'.firstSplitSeq_last_eq_interA hd, Φ'.secondSplitSeq_last_eq_interA hd,
    hΦ.thetaStar_eq, hΦ'.thetaStar_eq]
  change ((Φ.interA (Fin.last d) - Φ.theta (Fin.last d)) *
        (θstar (Fin.last d) - θstar ⟨d - 1, by omega⟩)) *
      ((Φ.interA (Fin.last d) - Φ.theta 0) *
        (θstar (Fin.last d) - θstar ⟨d - 1, by omega⟩)) =
    ((Φ'.interA (Fin.last d) - Φ'.theta (Fin.last d)) *
        (θstar (Fin.last d) - θstar ⟨d - 1, by omega⟩)) *
      ((Φ'.interA (Fin.last d) - Φ'.theta 0) *
        (θstar (Fin.last d) - θstar ⟨d - 1, by omega⟩)) ↔ _
  have hL :
      ((Φ.interA (Fin.last d) - Φ.theta (Fin.last d)) *
          (θstar (Fin.last d) - θstar ⟨d - 1, by omega⟩)) *
        ((Φ.interA (Fin.last d) - Φ.theta 0) *
          (θstar (Fin.last d) - θstar ⟨d - 1, by omega⟩)) =
      (Φ.interA (Fin.last d) - Φ.theta 0) * (Φ.interA (Fin.last d) - Φ.theta (Fin.last d)) *
        (θstar (Fin.last d) - θstar ⟨d - 1, by omega⟩) ^ 2 := by ring
  have hR :
      ((Φ'.interA (Fin.last d) - Φ'.theta (Fin.last d)) *
          (θstar (Fin.last d) - θstar ⟨d - 1, by omega⟩)) *
        ((Φ'.interA (Fin.last d) - Φ'.theta 0) *
          (θstar (Fin.last d) - θstar ⟨d - 1, by omega⟩)) =
      (Φ'.interA (Fin.last d) - Φ'.theta 0) *
        (Φ'.interA (Fin.last d) - Φ'.theta (Fin.last d)) *
        (θstar (Fin.last d) - θstar ⟨d - 1, by omega⟩) ^ 2 := by ring
  rw [hL, hR]
  exact mul_left_inj' hsq

/-- Diameter $d = 1$ compatibility criterion via $\varphi_1 \phi_1 = \varphi'_1 \phi'_1$. -/
theorem isOmegaCompatible_iff_splitSeq_mul_eq_of_one
    {θstar : Fin 2 → F} {A B : Matrix (Fin 2) (Fin 2) F}
    {Φ Φ' : LeonardSys F (Fin 2 → F) 1}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ') :
    IsOmegaCompatible θstar A B ↔
      Φ.firstSplitSeq 0 * Φ.secondSplitSeq 0 = Φ'.firstSplitSeq 0 * Φ'.secondSplitSeq 0 := by
  rw [isOmegaCompatible_iff_splitSeq_mul_eq hΦ hΦ']
  exact ⟨fun h ↦ h 0, fun h k ↦ by fin_cases k; exact h⟩

/-- Diameter $d = 2$ compatibility criterion via $\varphi_1 \phi_1 = \varphi'_1 \phi'_1$ and
$\varphi_2 \phi_2 = \varphi'_2 \phi'_2$. -/
theorem isOmegaCompatible_iff_splitSeq_mul_eq_of_two
    {θstar : Fin 3 → F} {A B : Matrix (Fin 3) (Fin 3) F}
    {Φ Φ' : LeonardSys F (Fin 3 → F) 2}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ') :
    IsOmegaCompatible θstar A B ↔
      Φ.firstSplitSeq 0 * Φ.secondSplitSeq 0 = Φ'.firstSplitSeq 0 * Φ'.secondSplitSeq 0 ∧
        Φ.firstSplitSeq 1 * Φ.secondSplitSeq 1 = Φ'.firstSplitSeq 1 * Φ'.secondSplitSeq 1 := by
  rw [isOmegaCompatible_iff_splitSeq_mul_eq hΦ hΦ']
  exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ k ↦ by fin_cases k <;> assumption⟩

/-- Diameter $d = 1$ compatibility criterion in terms of $(a_0 - \theta_0)(a_0 - \theta_1)$. -/
theorem isOmegaCompatible_iff_interA_zero_of_one
    {θstar : Fin 2 → F} {A B : Matrix (Fin 2) (Fin 2) F}
    {Φ Φ' : LeonardSys F (Fin 2 → F) 1}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ') :
    IsOmegaCompatible θstar A B ↔
      (Φ.interA 0 - Φ.theta 0) * (Φ.interA 0 - Φ.theta 1) =
        (Φ'.interA 0 - Φ'.theta 0) * (Φ'.interA 0 - Φ'.theta 1) :=
  (isOmegaCompatible_iff_splitSeq_mul_eq_of_one hΦ hΦ').trans
    (splitSeq_zero_mul_eq_iff_interA_zero le_rfl hΦ hΦ')

/-- Diameter $d = 2$ compatibility criterion in terms of $(a_0 - \theta_0)(a_0 - \theta_2)$ and
$(a_2 - \theta_0)(a_2 - \theta_2)$. -/
theorem isOmegaCompatible_iff_interA_endpoints_of_two
    {θstar : Fin 3 → F} {A B : Matrix (Fin 3) (Fin 3) F}
    {Φ Φ' : LeonardSys F (Fin 3 → F) 2}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ') :
    IsOmegaCompatible θstar A B ↔
      (Φ.interA 0 - Φ.theta 0) * (Φ.interA 0 - Φ.theta 2) =
          (Φ'.interA 0 - Φ'.theta 0) * (Φ'.interA 0 - Φ'.theta 2) ∧
        (Φ.interA 2 - Φ.theta 0) * (Φ.interA 2 - Φ.theta 2) =
          (Φ'.interA 2 - Φ'.theta 0) * (Φ'.interA 2 - Φ'.theta 2) :=
  (isOmegaCompatible_iff_splitSeq_mul_eq_of_two hΦ hΦ').trans <|
    and_congr (splitSeq_zero_mul_eq_iff_interA_zero (by omega) hΦ hΦ')
      (splitSeq_last_mul_eq_iff_interA_last (by omega) hΦ hΦ')

/-- Generic $(R, S, T)$ bridge ($d \ge 3$) characterizing compatibility in terms of $\kappa$,
$(a_0 - \theta_0)(a_0 - \theta_d)$, and $(a_d - \theta_0)(a_d - \theta_d)$. -/
theorem isOmegaCompatible_iff_invVal_and_interA_endpoints_of_rst (hd : 3 ≤ d)
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (R S T : Fin d → F) (hT : ∃ k : Fin d, T k ≠ 0)
    (hRST : ∀ k : Fin d,
      Φ.paramArray.varphi k * Φ.paramArray.phi k /
          ((Φ.paramArray.thetaStar k.castSucc - Φ.paramArray.thetaStar (Fin.last d)) *
            (Φ.paramArray.thetaStar k.succ - Φ.paramArray.thetaStar 0)) =
        R k * Φ.paramArray.varphi ⟨0, by omega⟩ * Φ.paramArray.phi ⟨0, by omega⟩ /
            ((Φ.paramArray.thetaStar k.succ - Φ.paramArray.thetaStar 0) *
              (Φ.paramArray.thetaStar 0 - Φ.paramArray.thetaStar (Fin.last d))) +
          S k * Φ.paramArray.varphi ⟨d - 1, by omega⟩ * Φ.paramArray.phi ⟨d - 1, by omega⟩ /
            ((Φ.paramArray.thetaStar (Fin.last d) - Φ.paramArray.thetaStar k.castSucc) *
              (Φ.paramArray.thetaStar 0 - Φ.paramArray.thetaStar (Fin.last d))) +
          T k * Φ.paramArray.invVal hd)
    (hRST' : ∀ k : Fin d,
      Φ'.paramArray.varphi k * Φ'.paramArray.phi k /
          ((Φ'.paramArray.thetaStar k.castSucc - Φ'.paramArray.thetaStar (Fin.last d)) *
            (Φ'.paramArray.thetaStar k.succ - Φ'.paramArray.thetaStar 0)) =
        R k * Φ'.paramArray.varphi ⟨0, by omega⟩ * Φ'.paramArray.phi ⟨0, by omega⟩ /
            ((Φ'.paramArray.thetaStar k.succ - Φ'.paramArray.thetaStar 0) *
              (Φ'.paramArray.thetaStar 0 - Φ'.paramArray.thetaStar (Fin.last d))) +
          S k * Φ'.paramArray.varphi ⟨d - 1, by omega⟩ * Φ'.paramArray.phi ⟨d - 1, by omega⟩ /
            ((Φ'.paramArray.thetaStar (Fin.last d) - Φ'.paramArray.thetaStar k.castSucc) *
              (Φ'.paramArray.thetaStar 0 - Φ'.paramArray.thetaStar (Fin.last d))) +
          T k * Φ'.paramArray.invVal hd) :
    IsOmegaCompatible θstar A B ↔
      Φ.invVal hd = Φ'.invVal hd ∧
        (Φ.interA 0 - Φ.theta 0) * (Φ.interA 0 - Φ.theta (Fin.last d)) =
          (Φ'.interA 0 - Φ'.theta 0) * (Φ'.interA 0 - Φ'.theta (Fin.last d)) ∧
        (Φ.interA (Fin.last d) - Φ.theta 0) * (Φ.interA (Fin.last d) - Φ.theta (Fin.last d)) =
          (Φ'.interA (Fin.last d) - Φ'.theta 0) *
            (Φ'.interA (Fin.last d) - Φ'.theta (Fin.last d)) :=
  (isOmegaCompatible_iff_invVal_and_endpoints_of_rst' hd hΦ hΦ' R S T hT hRST hRST').trans <|
    and_congr_right' <|
      and_congr (splitSeq_zero_mul_eq_iff_interA_zero (by omega) hΦ hΦ')
        (splitSeq_last_mul_eq_iff_interA_last (by omega) hΦ hΦ')

end OmegaParameterCharacterization

section TypeOCompanions

variable {F : Type*} [Field F]

/-- Diagonal-difference formulas for any $A, B \in \Omega(\theta^*)$ of diameter $d = 1$ in terms
of $a_0$, $a'_0$, $\theta$, and $\theta'$. -/
theorem IsOmegaLeonardSys.sub_diag_of_one
    {θstar : Fin 2 → F} {A B : Matrix (Fin 2) (Fin 2) F}
    {Φ Φ' : LeonardSys F (Fin 2 → F) 1}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ') :
    (A - B) 0 0 = Φ.interA 0 - Φ'.interA 0 ∧
      (A - B) 1 1 = Φ.theta 0 + Φ.theta 1 - Φ.interA 0 - Φ'.theta 0 - Φ'.theta 1 +
        Φ'.interA 0 := by
  refine ⟨hΦ.sub_diag_eq_interA_sub hΦ' 0, ?_⟩
  have h1 := Φ.sum_interA_eq_sum_theta
  have h2 := Φ'.sum_interA_eq_sum_theta
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at h1 h2
  rw [hΦ.sub_diag_eq_interA_sub hΦ' 1]
  linear_combination h1 - h2

/-- Type O ($d = 1$) companion formula: for compatible matrices $A, B \in \Omega(\theta^*)$,
$K = A - B$ is a diagonal companion of $A$ with
$K_{0, 0} = a_0 - a'_0$ and $K_{1, 1} = \theta_0 + \theta_1 - a_0 - \theta'_0 - \theta'_1 + a'_0$.
-/
theorem companion_diag_of_one
    {θstar : Fin 2 → F} {A B : Matrix (Fin 2) (Fin 2) F}
    {Φ Φ' : LeonardSys F (Fin 2 → F) 1}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hcomp : IsOmegaCompatible θstar A B) :
    IsOmegaCompanion θstar A (A - B) ∧ (A - B).IsDiag ∧
      (A - B) 0 0 = Φ.interA 0 - Φ'.interA 0 ∧
      (A - B) 1 1 = Φ.theta 0 + Φ.theta 1 - Φ.interA 0 - Φ'.theta 0 - Φ'.theta 1 +
        Φ'.interA 0 :=
  ⟨hcomp.isOmegaCompanion_sub, hcomp.isOmegaCompanion_sub.isDiag, hΦ.sub_diag_of_one hΦ'⟩

/-- Diagonal-difference formulas for any $A, B \in \Omega(\theta^*)$ of diameter $d = 2$ in terms
of $a_0$, $a'_0$, $\theta$, $\theta'$, and $\theta^*$. -/
theorem IsOmegaLeonardSys.sub_diag_of_two
    {θstar : Fin 3 → F} {A B : Matrix (Fin 3) (Fin 3) F}
    {Φ Φ' : LeonardSys F (Fin 3 → F) 2}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ') :
    (A - B) 0 0 = Φ.interA 0 - Φ'.interA 0 ∧
      (A - B) 1 1 =
        Φ.theta 0 + Φ.theta 2 - Φ.interA 0 - Φ'.theta 0 - Φ'.theta 2 + Φ'.interA 0 +
          (Φ.interA 0 - Φ'.interA 0 - Φ.theta 1 + Φ'.theta 1) * (θstar 0 - θstar 1) /
            (θstar 1 - θstar 2) ∧
      (A - B) 2 2 =
        ((Φ.theta 1 - Φ'.theta 1) * (θstar 0 - θstar 2) -
          (Φ.interA 0 - Φ'.interA 0) * (θstar 0 - θstar 1)) /
          (θstar 1 - θstar 2) := by
  refine ⟨hΦ.sub_diag_eq_interA_sub hΦ' 0, ?_, ?_⟩
  · rw [hΦ.sub_diag_eq_interA_sub hΦ' 1, interA_one_eq_of_two Φ, interA_one_eq_of_two Φ',
      hΦ.thetaStar_eq, hΦ'.thetaStar_eq]
    ring
  · rw [hΦ.sub_diag_eq_interA_sub hΦ' 2, interA_two_eq_of_two Φ, interA_two_eq_of_two Φ',
      hΦ.thetaStar_eq, hΦ'.thetaStar_eq]
    ring

/-- Type O ($d = 2$) companion formula: for compatible matrices $A, B \in \Omega(\theta^*)$,
$K = A - B$ is a diagonal companion of $A$ whose diagonal entries $K_{0, 0}, K_{1, 1}, K_{2, 2}$
are given explicitly in terms of $a_0, a'_0, \theta, \theta', \theta^*$. -/
theorem companion_diag_of_two
    {θstar : Fin 3 → F} {A B : Matrix (Fin 3) (Fin 3) F}
    {Φ Φ' : LeonardSys F (Fin 3 → F) 2}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hcomp : IsOmegaCompatible θstar A B) :
    IsOmegaCompanion θstar A (A - B) ∧ (A - B).IsDiag ∧
      (A - B) 0 0 = Φ.interA 0 - Φ'.interA 0 ∧
      (A - B) 1 1 =
        Φ.theta 0 + Φ.theta 2 - Φ.interA 0 - Φ'.theta 0 - Φ'.theta 2 + Φ'.interA 0 +
          (Φ.interA 0 - Φ'.interA 0 - Φ.theta 1 + Φ'.theta 1) * (θstar 0 - θstar 1) /
            (θstar 1 - θstar 2) ∧
      (A - B) 2 2 =
        ((Φ.theta 1 - Φ'.theta 1) * (θstar 0 - θstar 2) -
          (Φ.interA 0 - Φ'.interA 0) * (θstar 0 - θstar 1)) /
          (θstar 1 - θstar 2) :=
  ⟨hcomp.isOmegaCompanion_sub, hcomp.isOmegaCompanion_sub.isDiag, hΦ.sub_diag_of_two hΦ'⟩

end TypeOCompanions

section NonVacuityWitnesses

/-- Positive-diameter ($d = 1$) non-vacuity witness over $\mathbb{Q}$ for `IsOmegaLeonardSys` with
distinct compatible matrices $A \neq B$ whose companion $A - B$ is not a scalar multiple of the
identity. -/
theorem exists_nontrivial_isOmegaLeonardSys_fin_two :
    ∃ (θstar : Fin 2 → ℚ) (A B : Matrix (Fin 2) (Fin 2) ℚ)
        (Φ Φ' : LeonardSys ℚ (Fin 2 → ℚ) 1),
      IsOmegaLeonardSys θstar A Φ ∧ IsOmegaLeonardSys θstar B Φ' ∧
        IsOmegaCompatible θstar A B ∧ A ≠ B ∧
        ∀ ζ : ℚ, A - B ≠ ζ • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  obtain ⟨θstar, A, B, hcomp, hAB, _, hnonscalar⟩ := exists_nontrivial_isOmegaCompatible_fin_two
  obtain ⟨Φ, hΦ⟩ := exists_isOmegaLeonardSys hcomp.mem_omegaSet_left
  obtain ⟨Φ', hΦ'⟩ := exists_isOmegaLeonardSys hcomp.mem_omegaSet_right
  exact ⟨θstar, A, B, Φ, Φ', hΦ, hΦ', hcomp, hAB, hnonscalar⟩

/-- Diameter $d = 3$ non-vacuity witness over $\mathbb{Q}$ exhibiting compatible bonded systems
`IsOmegaLeonardSys θstar A Φ` and `IsOmegaLeonardSys θstar (bondPartner A)` with $\beta = 2$ and
$\kappa = 0$. -/
theorem exists_isOmegaLeonardSys_fin_four :
    ∃ (θstar : Fin 4 → ℚ) (A : Matrix (Fin 4) (Fin 4) ℚ)
        (Φ : LeonardSys ℚ (Fin 4 → ℚ) 3),
      IsOmegaLeonardSys θstar A Φ ∧
        IsOmegaCompatible θstar A (bondPartner A) ∧
        Φ.fundConst (le_refl 3) = 2 ∧ Φ.invVal (le_refl 3) = 0 := by
  obtain ⟨P, Ψ, _, hΨP, hβ, hκ⟩ := ParamArray.exists_isAdmissible_fin_three
  obtain ⟨A, Φ, hΦ, hiso⟩ := exists_isOmegaLeonardSys_isIsomorphic Ψ
  have hΦP : Φ.paramArray = P := hiso.paramArray_eq.trans hΨP
  refine ⟨Ψ.thetaStar, A, Φ, hΦ, isOmegaCompatible_bondPartner hΦ.mem_omegaSet, ?_, ?_⟩
  · rw [LeonardSys.fundConst_def, hΦP, hβ]
  · rw [LeonardSys.invVal_def, hΦP, hκ]

end NonVacuityWitnesses

end Papers.arxiv_2112_13326
