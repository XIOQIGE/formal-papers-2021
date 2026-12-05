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

public import PaperLib.LinearAlgebra.LeonardPair.LeonardSystem
public import Papers.arxiv_2112_13326.MatrixBond

/-!
# Compatibility, Companions, and the Matrix Set $\Omega$ for Leonard Pairs

Formalization of Sections 8, 9, and 11 of Kazumasa Nomura and Paul Terwilliger,
*Compatibility and companions for Leonard pairs* (`arXiv:2112.13326v1`), under standard Lean
axioms over an arbitrary field $F$:

1. **Compatibility and companions on $\mathrm{End}_F(V)$ (`IsCompatibleLeonardPair`,
   `IsLeonardCompanion`)**: compatibility of Leonard pairs $(A, A^*)$ and $(B, B^*)$ via
   $A^* = B^*$ and $[A, A^*] = [B, B^*]$, companions $K \in F[A^*]$ such that $(A - K, A^*)$ is a
   Leonard pair, mutual correspondence $B = A - K \leftrightarrow K = A - B$, three-way TFAE
   characterizations via $F[A^*]$ and commutation with $A^*$, equivalence-relation structure on
   the set of Leonard pairs on $V$, invariance under nondegenerate affine transformations, and
   scalar shifts of companions.
2. **Diagonal dual operators and the matrix set $\Omega$ (`omegaSet`)**: multiplicity-free
   property, diagonal subalgebra characterization $F[\mathrm{diag}(\theta^*)]$, and matrix-unit
   primitive idempotents $E^*_i = E_{i,i}$ on $V = F^{d+1}$; definition of $\Omega(\theta^*)$ as
   normalized irreducible tridiagonal matrices $A \in \mathrm{Mat}_{d+1}(F)$ forming a Leonard
   pair with $\mathrm{diag}(\theta^*)$; automatic injectivity of $\theta^*$ when
   $\Omega(\theta^*)$ is nonempty; closure under compatibility and scalar shifts $A + \zeta I$;
   and rigidity showing two elements $A, B \in \Omega(\theta^*)$ yield isomorphic Leonard pairs
   with $\mathrm{diag}(\theta^*)$ if and only if $A = B$.
3. **Compatibility and companions on $\Omega$ (`IsOmegaCompatible`, `IsOmegaCompanion`)**:
   induced compatibility and companion predicates on $\Omega(\theta^*)$, correspondence between
   compatible matrices and diagonal companions, three-way TFAE characterizations via diagonality
   of $A - B$ and matching superdiagonals $A_{i-1, i} = B_{i-1, i}$, equivalence-relation
   structure on $\Omega(\theta^*)$, scalar-shift closure, and a concrete $2 \times 2$ rational
   non-scalar companion witness.

## Main declarations

- `IsCompatibleLeonardPair`, `IsLeonardCompanion`,
  `IsLeonardCompanion.formsLeonardPair_sub_and_isCompatibleLeonardPair`,
  `IsCompatibleLeonardPair.isLeonardCompanion_sub`, `isCompatibleLeonardPair_tfae`,
  `commute_sub_isLeonardCompanion_tfae`, `equivalence_isCompatibleLeonardPair`,
  `IsCompatibleLeonardPair.affine`, `IsLeonardCompanion.add_algebraMap`.
- `hasSimpleSpectrum_toLin'_diagonal`, `toLin'_mem_adjoin_toLin'_diagonal_iff_isDiag`,
  `primitiveIdempotent_toLin'_diagonal`, `toMatrix'_primitiveIdempotent_toLin'_diagonal`,
  `omegaSet`, `injective_of_mem_omegaSet`, `mem_omegaSet_of_isCompatibleLeonardPair`,
  `add_smul_one_mem_omegaSet`, `isLeonardPairIso_toLin'_iff_eq_of_mem_omegaSet`.
- `IsOmegaCompatible`, `IsOmegaCompanion`,
  `IsOmegaCompanion.sub_mem_omegaSet_and_isOmegaCompatible`,
  `IsOmegaCompatible.isOmegaCompanion_sub`, `isOmegaCompatible_tfae`,
  `isDiag_sub_isOmegaCompanion_tfae`, `equivalence_isOmegaCompatible`,
  `IsOmegaCompatible.add_smul_one`, `IsOmegaCompanion.add_smul_one`,
  `exists_nontrivial_isOmegaCompatible_fin_two`.

## Source correspondence

- `main.tex` (`arXiv:2112.13326v1`), Section 8
  (`\label{sec:compatible}`, lines 2325–2457):
  - `\label{def:compatible}` (lines 2331–2335): `IsCompatibleLeonardPair`,
    `isCompatibleLeonardPair_def`, `IsCompatibleLeonardPair.formsLeonardPair_left`,
    `IsCompatibleLeonardPair.formsLeonardPair_right`, `IsCompatibleLeonardPair.eq_right`,
    `IsCompatibleLeonardPair.commutator_eq`, `isCompatibleLeonardPair_iff`,
    `isCompatibleLeonardPair_same_iff`.
  - `\label{def:companion}` (lines 2337–2342): `IsLeonardCompanion`, `isLeonardCompanion_def`,
    `IsLeonardCompanion.formsLeonardPair`, `IsLeonardCompanion.mem_adjoin`,
    `IsLeonardCompanion.formsLeonardPair_sub`, `isLeonardCompanion_iff`.
  - `\label{lem:compatible0}` (lines 2346–2363):
    `IsLeonardCompanion.isCompatibleLeonardPair_sub`,
    `IsLeonardCompanion.formsLeonardPair_sub_and_isCompatibleLeonardPair`,
    `IsCompatibleLeonardPair.isLeonardCompanion_sub`.
  - `\label{ex:comp}` (lines 2365–2370): `isCompatibleLeonardPair_self`,
    `isLeonardCompanion_zero`.
  - `\label{lem:compatible0b}` (lines 2376–2392): `isCompatibleLeonardPair_iff_commute_sub`,
    `isCompatibleLeonardPair_iff_sub_mem_adjoin`, `isCompatibleLeonardPair_tfae`.
  - `\label{lem:ABK}` (lines 2394–2421): `commute_sub_iff_isLeonardCompanion`,
    `commute_sub_iff_isLeonardCompanion_neg`, `commute_sub_isLeonardCompanion_tfae`.
  - `\label{lem:compatible1}` (lines 2423–2431): `IsCompatibleLeonardPair.symm`,
    `isCompatibleLeonardPair_comm`, `IsCompatibleLeonardPair.trans`,
    `equivalence_isCompatibleLeonardPair`.
  - `\label{lem:compatible3}` (lines 2433–2444): `IsCompatibleLeonardPair.affine`,
    `IsCompatibleLeonardPair.affine_smul_one`.
  - `\label{lem:trivial}` (lines 2447–2456): `IsLeonardCompanion.add_algebraMap`,
    `IsLeonardCompanion.add_smul_one`.
- `main.tex` (`arXiv:2112.13326v1`), Section 9
  (`\label{sec:Omega}`, lines 2478–2570):
  - `\label{notation0}` (lines 2490–2503): `hasSimpleSpectrum_toLin'_diagonal`,
    `commute_toLin'_diagonal_iff_isDiag`, `toLin'_mem_adjoin_toLin'_diagonal_iff_isDiag`,
    `primitiveIdempotent_toLin'_diagonal`, `toMatrix'_primitiveIdempotent_toLin'_diagonal`.
  - `\label{def:Omega}` (lines 2507–2516): `omegaSet`, `omegaSet_def`, `mem_omegaSet`,
    `injective_of_mem_omegaSet`.
  - `\label{lem:Omega00}` (lines 2518–2533): `IsNormalizedIrredTridiagonal.sub_of_isDiag`,
    `mem_omegaSet_of_isCompatibleLeonardPair`.
  - `\label{lem:affineOmega}` (lines 2535–2546): `add_smul_one_mem_omegaSet`,
    `add_algebraMap_mem_omegaSet`.
  - `\label{lem:ABOmega}` (lines 2548–2569): `isLeonardPairIso_toLin'_iff_eq_of_mem_omegaSet`.
- `main.tex` (`arXiv:2112.13326v1`), Section 11
  (`\label{sec:compOmega}`, lines 2692–2819):
  - `\label{def:comp}` (lines 2703–2708): `IsOmegaCompatible`, `isOmegaCompatible_def`,
    `IsOmegaCompatible.mem_omegaSet_left`, `IsOmegaCompatible.mem_omegaSet_right`,
    `IsOmegaCompatible.isCompatibleLeonardPair`, `isOmegaCompatible_iff`.
  - `\label{def:companionOmega}` (lines 2710–2715): `IsOmegaCompanion`, `isOmegaCompanion_def`,
    `IsOmegaCompanion.mem_omegaSet`, `IsOmegaCompanion.isLeonardCompanion`,
    `IsOmegaCompanion.isDiag`, `isOmegaCompanion_iff`,
    `isOmegaCompanion_iff_isDiag_and_formsLeonardPair`,
    `isOmegaCompanion_iff_isDiag_and_sub_mem_omegaSet`.
  - `\label{lem:compOmega}` (lines 2717–2739): `IsOmegaCompanion.sub_mem_omegaSet`,
    `IsOmegaCompanion.isOmegaCompatible_sub`,
    `IsOmegaCompanion.sub_mem_omegaSet_and_isOmegaCompatible`,
    `IsOmegaCompatible.isOmegaCompanion_sub`.
  - `\label{ex:K0}` (lines 2741–2745): `isOmegaCompatible_self`, `isOmegaCompanion_zero`.
  - `\label{lem:comp}` (lines 2747–2766): `isOmegaCompatible_iff_sub_isDiag`,
    `isOmegaCompatible_iff_superdiag_eq`, `isOmegaCompatible_tfae`.
  - `\label{lem:compOmega2}` (lines 2769–2785): `isDiag_sub_isOmegaCompanion_tfae`.
  - `\label{lem:compequiv}` (lines 2787–2794): `IsOmegaCompatible.symm`,
    `isOmegaCompatible_comm`, `IsOmegaCompatible.trans`, `equivalence_isOmegaCompatible`.
  - `\label{lem:comp3}` (lines 2796–2808): `IsOmegaCompatible.add_smul_one`,
    `IsOmegaCompatible.add_algebraMap`.
  - `\label{lem:Kzeta}` (lines 2810–2818): `IsOmegaCompanion.add_smul_one`,
    `IsOmegaCompanion.add_algebraMap`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_13326

open Finset Matrix Module.End

section CompatibleLeonardPairs

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
  {A Astar B Bstar C Cstar K : Module.End F V}

/-- Two Leonard pairs $(A, A^*)$ and $(B, B^*)$ on $V$ are *compatible* when $A^* = B^*$ and
$[A, A^*] = [B, B^*]$ (where $[X, Y] = X Y - Y X$). -/
def IsCompatibleLeonardPair (A Astar B Bstar : Module.End F V) : Prop :=
  FormsLeonardPair A Astar ∧ FormsLeonardPair B Bstar ∧ Astar = Bstar ∧
    A * Astar - Astar * A = B * Bstar - Bstar * B

/-- Definitional expansion of `IsCompatibleLeonardPair`. -/
theorem isCompatibleLeonardPair_def (A Astar B Bstar : Module.End F V) :
    IsCompatibleLeonardPair A Astar B Bstar ↔
      FormsLeonardPair A Astar ∧ FormsLeonardPair B Bstar ∧ Astar = Bstar ∧
        A * Astar - Astar * A = B * Bstar - Bstar * B := Iff.rfl

/-- Left Leonard-pair projection from `IsCompatibleLeonardPair`. -/
theorem IsCompatibleLeonardPair.formsLeonardPair_left
    (h : IsCompatibleLeonardPair A Astar B Bstar) : FormsLeonardPair A Astar := h.1

/-- Right Leonard-pair projection from `IsCompatibleLeonardPair`. -/
theorem IsCompatibleLeonardPair.formsLeonardPair_right
    (h : IsCompatibleLeonardPair A Astar B Bstar) : FormsLeonardPair B Bstar := h.2.1

/-- Equality of dual operators $A^* = B^*$ from `IsCompatibleLeonardPair`. -/
theorem IsCompatibleLeonardPair.eq_right (h : IsCompatibleLeonardPair A Astar B Bstar) :
    Astar = Bstar := h.2.2.1

/-- Equality of commutators $[A, A^*] = [B, B^*]$ from `IsCompatibleLeonardPair`. -/
theorem IsCompatibleLeonardPair.commutator_eq (h : IsCompatibleLeonardPair A Astar B Bstar) :
    A * Astar - Astar * A = B * Bstar - Bstar * B := h.2.2.2

/-- Characterization of `IsCompatibleLeonardPair` for given Leonard pairs $(A, A^*)$ and
$(B, B^*)$. -/
@[grind =]
theorem isCompatibleLeonardPair_iff (hA : FormsLeonardPair A Astar)
    (hB : FormsLeonardPair B Bstar) :
    IsCompatibleLeonardPair A Astar B Bstar ↔
      Astar = Bstar ∧ A * Astar - Astar * A = B * Bstar - Bstar * B :=
  ⟨fun h ↦ ⟨h.2.2.1, h.2.2.2⟩, fun ⟨hEq, hComm⟩ ↦ ⟨hA, hB, hEq, hComm⟩⟩

/-- Characterization of `IsCompatibleLeonardPair` for Leonard pairs $(A, A^*)$ and $(B, A^*)$
sharing the same second operator $A^*$. -/
theorem isCompatibleLeonardPair_same_iff (hA : FormsLeonardPair A Astar)
    (hB : FormsLeonardPair B Astar) :
    IsCompatibleLeonardPair A Astar B Astar ↔
      A * Astar - Astar * A = B * Astar - Astar * B := by
  simp [isCompatibleLeonardPair_iff hA hB]

/-- For a Leonard pair $(A, A^*)$ on $V$, an endomorphism $K \in \mathrm{End}_F(V)$ is a
*companion* of $(A, A^*)$ when $K \in F[A^*]$ and $(A - K, A^*)$ is a Leonard pair on $V$. -/
def IsLeonardCompanion (A Astar K : Module.End F V) : Prop :=
  FormsLeonardPair A Astar ∧ K ∈ Algebra.adjoin F ({Astar} : Set (Module.End F V)) ∧
    FormsLeonardPair (A - K) Astar

/-- Definitional expansion of `IsLeonardCompanion`. -/
theorem isLeonardCompanion_def (A Astar K : Module.End F V) :
    IsLeonardCompanion A Astar K ↔
      FormsLeonardPair A Astar ∧ K ∈ Algebra.adjoin F ({Astar} : Set (Module.End F V)) ∧
        FormsLeonardPair (A - K) Astar := Iff.rfl

/-- Underlying Leonard-pair projection from `IsLeonardCompanion`. -/
theorem IsLeonardCompanion.formsLeonardPair (h : IsLeonardCompanion A Astar K) :
    FormsLeonardPair A Astar := h.1

/-- Membership $K \in F[A^*]$ from `IsLeonardCompanion`. -/
theorem IsLeonardCompanion.mem_adjoin (h : IsLeonardCompanion A Astar K) :
    K ∈ Algebra.adjoin F ({Astar} : Set (Module.End F V)) := h.2.1

/-- Shifted Leonard-pair property `FormsLeonardPair (A - K) Astar` from `IsLeonardCompanion`. -/
theorem IsLeonardCompanion.formsLeonardPair_sub (h : IsLeonardCompanion A Astar K) :
    FormsLeonardPair (A - K) Astar := h.2.2

/-- Characterization of `IsLeonardCompanion` for a given Leonard pair $(A, A^*)$. -/
@[grind =]
theorem isLeonardCompanion_iff (hA : FormsLeonardPair A Astar) :
    IsLeonardCompanion A Astar K ↔
      K ∈ Algebra.adjoin F ({Astar} : Set (Module.End F V)) ∧ FormsLeonardPair (A - K) Astar :=
  ⟨fun h ↦ ⟨h.2.1, h.2.2⟩, fun ⟨hmem, hsub⟩ ↦ ⟨hA, hmem, hsub⟩⟩

private lemma mem_adjoin_right_iff_commute (hA : FormsLeonardPair A Astar) {X : Module.End F V} :
    X ∈ Algebra.adjoin F ({Astar} : Set (Module.End F V)) ↔ Commute X Astar := by
  rcases formsLeonardPair_iff_exists_isLeonardBasis.mp hA with ⟨_, ⟨bstar, hbstar⟩, ⟨b, hb⟩⟩
  rw [← commute_iff_mem_adjoin (injective_basisDiag_of_isLeonardBasis hbstar hb)
    (apply_basis_of_isLeonardBasis hbstar), Commute.symm_iff]

private lemma commutator_eq_iff_commute_sub (X Y Z : Module.End F V) :
    X * Z - Z * X = Y * Z - Z * Y ↔ Commute (X - Y) Z := by
  rw [commute_iff_eq, sub_mul, mul_sub, sub_eq_sub_iff_sub_eq_sub]

/-- If $K$ is a companion of $(A, A^*)$, then $(A, A^*)$ and $(A - K, A^*)$ are compatible Leonard
pairs. -/
theorem IsLeonardCompanion.isCompatibleLeonardPair_sub (h : IsLeonardCompanion A Astar K) :
    IsCompatibleLeonardPair A Astar (A - K) Astar := by
  refine ⟨h.1, h.2.2, rfl, (commutator_eq_iff_commute_sub A (A - K) Astar).mpr ?_⟩
  rw [sub_sub_cancel]
  exact (mem_adjoin_right_iff_commute h.1).mp h.2.1

/-- If $K$ is a companion of $(A, A^*)$, then $(A - K, A^*)$ is a Leonard pair on $V$ compatible
with $(A, A^*)$. -/
theorem IsLeonardCompanion.formsLeonardPair_sub_and_isCompatibleLeonardPair
    (h : IsLeonardCompanion A Astar K) :
    FormsLeonardPair (A - K) Astar ∧ IsCompatibleLeonardPair A Astar (A - K) Astar :=
  ⟨h.2.2, h.isCompatibleLeonardPair_sub⟩

/-- If $(A, A^*)$ and $(B, A^*)$ are compatible Leonard pairs on $V$, then $A - B$ is a companion
of $(A, A^*)$. -/
theorem IsCompatibleLeonardPair.isLeonardCompanion_sub
    (h : IsCompatibleLeonardPair A Astar B Astar) :
    IsLeonardCompanion A Astar (A - B) := by
  refine ⟨h.1, (mem_adjoin_right_iff_commute h.1).mpr
    ((commutator_eq_iff_commute_sub A B Astar).mp h.commutator_eq), ?_⟩
  simpa only [sub_sub_cancel] using h.2.1

/-- Every Leonard pair $(A, A^*)$ on $V$ is compatible with itself. -/
theorem isCompatibleLeonardPair_self (hA : FormsLeonardPair A Astar) :
    IsCompatibleLeonardPair A Astar A Astar :=
  ⟨hA, hA, rfl, rfl⟩

/-- For every Leonard pair $(A, A^*)$ on $V$, $0$ is a companion of $(A, A^*)$. -/
theorem isLeonardCompanion_zero (hA : FormsLeonardPair A Astar) :
    IsLeonardCompanion A Astar 0 :=
  ⟨hA, Subalgebra.zero_mem _, by simpa only [sub_zero] using hA⟩

/-- Two Leonard pairs $(A, A^*)$ and $(B, A^*)$ are compatible if and only if $A - B$ commutes
with $A^*$. -/
theorem isCompatibleLeonardPair_iff_commute_sub (hA : FormsLeonardPair A Astar)
    (hB : FormsLeonardPair B Astar) :
    IsCompatibleLeonardPair A Astar B Astar ↔ Commute (A - B) Astar :=
  (isCompatibleLeonardPair_same_iff hA hB).trans (commutator_eq_iff_commute_sub A B Astar)

/-- Two Leonard pairs $(A, A^*)$ and $(B, A^*)$ are compatible if and only if
$A - B \in F[A^*]$. -/
theorem isCompatibleLeonardPair_iff_sub_mem_adjoin (hA : FormsLeonardPair A Astar)
    (hB : FormsLeonardPair B Astar) :
    IsCompatibleLeonardPair A Astar B Astar ↔
      A - B ∈ Algebra.adjoin F ({Astar} : Set (Module.End F V)) :=
  (isCompatibleLeonardPair_iff_commute_sub hA hB).trans (mem_adjoin_right_iff_commute hA).symm

/-- Three-way equivalence for Leonard pairs $(A, A^*)$ and $(B, A^*)$ on $V$: (1) $(A, A^*)$ and
$(B, A^*)$ are compatible; (2) $A - B \in F[A^*]$; (3) $A - B$ commutes with $A^*$. -/
theorem isCompatibleLeonardPair_tfae (hA : FormsLeonardPair A Astar)
    (hB : FormsLeonardPair B Astar) :
    List.TFAE [IsCompatibleLeonardPair A Astar B Astar,
      A - B ∈ Algebra.adjoin F ({Astar} : Set (Module.End F V)),
      Commute (A - B) Astar] := by
  tfae_have 1 ↔ 2 := isCompatibleLeonardPair_iff_sub_mem_adjoin hA hB
  tfae_have 1 ↔ 3 := isCompatibleLeonardPair_iff_commute_sub hA hB
  tfae_finish

/-- For Leonard pairs $(A, A^*)$ and $(B, A^*)$ on $V$, $A - B$ commutes with $A^*$ if and only if
$A - B$ is a companion of $(A, A^*)$. -/
theorem commute_sub_iff_isLeonardCompanion (hA : FormsLeonardPair A Astar)
    (hB : FormsLeonardPair B Astar) :
    Commute (A - B) Astar ↔ IsLeonardCompanion A Astar (A - B) := by
  rw [isLeonardCompanion_iff hA, mem_adjoin_right_iff_commute hA, sub_sub_cancel]
  exact ⟨fun h ↦ ⟨h, hB⟩, fun h ↦ h.1⟩

/-- For Leonard pairs $(A, A^*)$ and $(B, A^*)$ on $V$, $A - B$ commutes with $A^*$ if and only if
$-(A - B)$ is a companion of $(B, A^*)$. -/
theorem commute_sub_iff_isLeonardCompanion_neg (hA : FormsLeonardPair A Astar)
    (hB : FormsLeonardPair B Astar) :
    Commute (A - B) Astar ↔ IsLeonardCompanion B Astar (-(A - B)) := by
  rw [isLeonardCompanion_iff hB, mem_adjoin_right_iff_commute hB, Commute.neg_left_iff,
    sub_neg_eq_add, add_sub_cancel]
  exact ⟨fun h ↦ ⟨h, hA⟩, fun h ↦ h.1⟩

/-- Three-way equivalence for Leonard pairs $(A, A^*)$ and $(B, A^*)$ on $V$ with $K = A - B$:
(1) $K$ commutes with $A^*$; (2) $K$ is a companion of $(A, A^*)$; (3) $-K$ is a companion of
$(B, A^*)$. -/
theorem commute_sub_isLeonardCompanion_tfae (hA : FormsLeonardPair A Astar)
    (hB : FormsLeonardPair B Astar) :
    List.TFAE [Commute (A - B) Astar, IsLeonardCompanion A Astar (A - B),
      IsLeonardCompanion B Astar (-(A - B))] := by
  tfae_have 1 ↔ 2 := commute_sub_iff_isLeonardCompanion hA hB
  tfae_have 1 ↔ 3 := commute_sub_iff_isLeonardCompanion_neg hA hB
  tfae_finish

/-- Compatibility of Leonard pairs is symmetric. -/
@[symm]
theorem IsCompatibleLeonardPair.symm (h : IsCompatibleLeonardPair A Astar B Bstar) :
    IsCompatibleLeonardPair B Bstar A Astar :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩

/-- Symmetry equivalence for `IsCompatibleLeonardPair`. -/
theorem isCompatibleLeonardPair_comm :
    IsCompatibleLeonardPair A Astar B Bstar ↔ IsCompatibleLeonardPair B Bstar A Astar :=
  ⟨IsCompatibleLeonardPair.symm, IsCompatibleLeonardPair.symm⟩

/-- Compatibility of Leonard pairs is transitive. -/
theorem IsCompatibleLeonardPair.trans (h₁ : IsCompatibleLeonardPair A Astar B Bstar)
    (h₂ : IsCompatibleLeonardPair B Bstar C Cstar) :
    IsCompatibleLeonardPair A Astar C Cstar :=
  ⟨h₁.1, h₂.2.1, h₁.2.2.1.trans h₂.2.2.1, h₁.2.2.2.trans h₂.2.2.2⟩

/-- Compatibility is an equivalence relation on the subtype of all Leonard pairs on $V$. -/
theorem equivalence_isCompatibleLeonardPair :
    Equivalence (fun p q : {p : Module.End F V × Module.End F V // FormsLeonardPair p.1 p.2} ↦
      IsCompatibleLeonardPair p.1.1 p.1.2 q.1.1 q.1.2) :=
  ⟨fun p ↦ isCompatibleLeonardPair_self p.2, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Nondegenerate affine transformations $(\xi A + \zeta I, \xi^* A^* + \zeta^* I)$ and
$(\xi B + \zeta I, \xi^* A^* + \zeta^* I)$ with $\xi \xi^* \neq 0$ preserve compatibility of
Leonard pairs. -/
theorem IsCompatibleLeonardPair.affine (h : IsCompatibleLeonardPair A Astar B Astar)
    {ξ ξstar : F} (ζ ζstar : F) (hξ : ξ * ξstar ≠ 0) :
    IsCompatibleLeonardPair
      (ξ • A + algebraMap F (Module.End F V) ζ)
      (ξstar • Astar + algebraMap F (Module.End F V) ζstar)
      (ξ • B + algebraMap F (Module.End F V) ζ)
      (ξstar • Astar + algebraMap F (Module.End F V) ζstar) := by
  have hξ0 : ξ ≠ 0 := left_ne_zero_of_mul hξ
  have hξs0 : ξstar ≠ 0 := right_ne_zero_of_mul hξ
  have hA' := h.1.affine ζ ζstar hξ0 hξs0
  have hB' := h.2.1.affine ζ ζstar hξ0 hξs0
  rw [isCompatibleLeonardPair_iff_commute_sub hA' hB', add_sub_add_right_eq_sub, ← smul_sub]
  have hcomm := (isCompatibleLeonardPair_iff_commute_sub h.1 h.2.1).mp h
  exact ((hcomm.smul_left ξ).smul_right ξstar).add_right
    (Algebra.commute_algebraMap_right ζstar _)

/-- `ζ • 1` spelling of `IsCompatibleLeonardPair.affine`. -/
theorem IsCompatibleLeonardPair.affine_smul_one (h : IsCompatibleLeonardPair A Astar B Astar)
    {ξ ξstar : F} (ζ ζstar : F) (hξ : ξ * ξstar ≠ 0) :
    IsCompatibleLeonardPair
      (ξ • A + ζ • (1 : Module.End F V))
      (ξstar • Astar + ζstar • (1 : Module.End F V))
      (ξ • B + ζ • (1 : Module.End F V))
      (ξstar • Astar + ζstar • (1 : Module.End F V)) := by
  simpa only [Algebra.algebraMap_eq_smul_one] using h.affine ζ ζstar hξ

/-- Adding a scalar multiple $\zeta I$ (`algebraMap F _ ζ`) to a companion of $(A, A^*)$ yields
another companion of $(A, A^*)$. -/
theorem IsLeonardCompanion.add_algebraMap (h : IsLeonardCompanion A Astar K) (ζ : F) :
    IsLeonardCompanion A Astar (K + algebraMap F (Module.End F V) ζ) := by
  refine ⟨h.1, Subalgebra.add_mem _ h.2.1 ((Algebra.adjoin F _).algebraMap_mem ζ), ?_⟩
  have hLP := h.2.2.affine (-ζ) 0 (one_ne_zero : (1 : F) ≠ 0) (one_ne_zero : (1 : F) ≠ 0)
  have hsub : (1 : F) • (A - K) + algebraMap F (Module.End F V) (-ζ) =
      A - (K + algebraMap F (Module.End F V) ζ) := by
    rw [one_smul, map_neg]; abel
  have hAs : (1 : F) • Astar + algebraMap F (Module.End F V) (0 : F) = Astar := by simp
  rwa [hsub, hAs] at hLP

/-- `ζ • 1` spelling of `IsLeonardCompanion.add_algebraMap`. -/
theorem IsLeonardCompanion.add_smul_one (h : IsLeonardCompanion A Astar K) (ζ : F) :
    IsLeonardCompanion A Astar (K + ζ • (1 : Module.End F V)) := by
  simpa only [Algebra.algebraMap_eq_smul_one] using h.add_algebraMap ζ

end CompatibleLeonardPairs

section OmegaSet

variable {d : ℕ} {F : Type*} [Field F] {θstar : Fin (d + 1) → F}
  {A B K : Matrix (Fin (d + 1)) (Fin (d + 1)) F}

private lemma toLin'_diagonal_apply_basisFun (θ : Fin (d + 1) → F) (k : Fin (d + 1)) :
    Matrix.toLin' (diagonal θ) (Pi.basisFun F (Fin (d + 1)) k) =
      θ k • Pi.basisFun F (Fin (d + 1)) k := by
  let b := Pi.basisFun F (Fin (d + 1))
  have hmat : LinearMap.toMatrix b b (Matrix.toLin' (diagonal θ)) = diagonal θ := by
    rw [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
  have hdiag : (LinearMap.toMatrix b b (Matrix.toLin' (diagonal θ))).IsDiag := by
    rw [hmat]; exact isDiag_diagonal θ
  simpa only [hmat, diagonal_apply_eq] using apply_basis_of_isDiag hdiag k

/-- For pairwise distinct scalars $\theta^*_0, \dots, \theta^*_d \in F$, the diagonal operator
`Matrix.toLin' (diagonal θstar)` on $F^{d+1}$ is multiplicity-free (`HasSimpleSpectrum`). -/
theorem hasSimpleSpectrum_toLin'_diagonal (hθstar : Function.Injective θstar) :
    HasSimpleSpectrum (Matrix.toLin' (diagonal θstar)) := by
  let b := Pi.basisFun F (Fin (d + 1))
  have hmat : LinearMap.toMatrix b b (Matrix.toLin' (diagonal θstar)) = diagonal θstar := by
    rw [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
  have hdiag : (LinearMap.toMatrix b b (Matrix.toLin' (diagonal θstar))).IsDiag := by
    rw [hmat]; exact isDiag_diagonal θstar
  refine hasSimpleSpectrum_of_isDiag_injective b hdiag ?_
  simpa only [hmat, diagonal_apply_eq] using hθstar

/-- For pairwise distinct scalars $\theta^*$, `Matrix.toLin' K` commutes with
`Matrix.toLin' (diagonal θstar)` if and only if $K$ is diagonal. -/
theorem commute_toLin'_diagonal_iff_isDiag (hθstar : Function.Injective θstar) :
    Commute (Matrix.toLin' K) (Matrix.toLin' (diagonal θstar)) ↔ K.IsDiag := by
  let φ : Matrix (Fin (d + 1)) (Fin (d + 1)) F ≃ₐ[F] Module.End F (Fin (d + 1) → F) :=
    Matrix.toLinAlgEquiv'
  change Commute (φ K) (φ (diagonal θstar)) ↔ K.IsDiag
  rw [commute_iff_eq, ← map_mul, ← map_mul, φ.injective.eq_iff, ← commute_iff_eq,
    commute_diagonal_iff_isDiag hθstar]

/-- For pairwise distinct scalars $\theta^*$, the subalgebra
$F[\mathrm{toLin'}(\mathrm{diag}(\theta^*))]$ consists precisely of operators `Matrix.toLin' K`
with $K$ diagonal. -/
theorem toLin'_mem_adjoin_toLin'_diagonal_iff_isDiag (hθstar : Function.Injective θstar) :
    Matrix.toLin' K ∈
      Algebra.adjoin F ({Matrix.toLin' (diagonal θstar)} : Set (Module.End F (Fin (d + 1) → F))) ↔
      K.IsDiag := by
  rw [← commute_iff_mem_adjoin hθstar (toLin'_diagonal_apply_basisFun θstar), Commute.symm_iff,
    commute_toLin'_diagonal_iff_isDiag hθstar]

/-- For pairwise distinct scalars $\theta^*$, the $i$-th primitive idempotent of
`Matrix.toLin' (diagonal θstar)` equals `Matrix.toLin' (Matrix.single i i 1)`. -/
theorem primitiveIdempotent_toLin'_diagonal (hθstar : Function.Injective θstar)
    (i : Fin (d + 1)) :
    primitiveIdempotent (Matrix.toLin' (diagonal θstar)) θstar i =
      Matrix.toLin' (Matrix.single i i (1 : F)) := by
  refine (Pi.basisFun F (Fin (d + 1))).ext fun k ↦ ?_
  rw [primitiveIdempotent_apply_eigenbasis hθstar (toLin'_diagonal_apply_basisFun θstar) i k,
    Matrix.toLin'_apply, Pi.basisFun_apply, Matrix.single_mulVec]
  ext m
  by_cases hik : i = k
  · subst hik
    by_cases hmi : m = i <;> simp [hmi]
  · by_cases hmi : m = i <;> simp [hik, hmi]

/-- Matrix representation of the $i$-th primitive idempotent of `Matrix.toLin' (diagonal θstar)`
in the standard basis of $F^{d+1}$ equals the matrix unit $E^*_i = E_{i, i}$. -/
@[simp]
theorem toMatrix'_primitiveIdempotent_toLin'_diagonal (hθstar : Function.Injective θstar)
    (i : Fin (d + 1)) :
    LinearMap.toMatrix' (primitiveIdempotent (Matrix.toLin' (diagonal θstar)) θstar i) =
      Matrix.single i i (1 : F) := by
  rw [primitiveIdempotent_toLin'_diagonal hθstar i, LinearMap.toMatrix'_toLin']

/-- The set $\Omega(\theta^*) \subseteq \mathrm{Mat}_{d+1}(F)$ of normalized irreducible
tridiagonal matrices $A$ such that $(A, \mathrm{diag}(\theta^*))$ forms a Leonard pair on
$F^{d+1}$. -/
def omegaSet {d : ℕ} (θstar : Fin (d + 1) → F) : Set (Matrix (Fin (d + 1)) (Fin (d + 1)) F) :=
  {A | IsNormalizedIrredTridiagonal A ∧
    FormsLeonardPair (Matrix.toLin' A) (Matrix.toLin' (diagonal θstar))}

/-- Definitional expansion of `omegaSet`. -/
theorem omegaSet_def {d : ℕ} (θstar : Fin (d + 1) → F) :
    omegaSet θstar =
      {A | IsNormalizedIrredTridiagonal A ∧
        FormsLeonardPair (Matrix.toLin' A) (Matrix.toLin' (diagonal θstar))} := rfl

/-- Membership characterization for `omegaSet`. -/
@[simp, grind =]
theorem mem_omegaSet :
    A ∈ omegaSet θstar ↔
      IsNormalizedIrredTridiagonal A ∧
        FormsLeonardPair (Matrix.toLin' A) (Matrix.toLin' (diagonal θstar)) := Iff.rfl

/-- Whenever $\Omega(\theta^*)$ contains at least one matrix $A$, the diagonal tuple $\theta^*$ is
automatically injective (pairwise distinct). -/
theorem injective_of_mem_omegaSet (hA : A ∈ omegaSet θstar) : Function.Injective θstar := by
  rcases formsLeonardPair_iff_exists_isLeonardBasis.mp hA.2 with ⟨d', _, ⟨b, hb⟩⟩
  have hdim : d + 1 = d' + 1 := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Fintype.card_fin, Module.finrank_fin_fun] at h1
    exact h1
  obtain rfl : d = d' := Nat.succ.inj hdim
  let b₀ := Pi.basisFun F (Fin (d + 1))
  have hmat : LinearMap.toMatrix b₀ b₀ (Matrix.toLin' (diagonal θstar)) = diagonal θstar := by
    rw [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
  have hdiag : (LinearMap.toMatrix b₀ b₀ (Matrix.toLin' (diagonal θstar))).IsDiag := by
    rw [hmat]; exact isDiag_diagonal θstar
  have hinj := injective_diag_of_isDiag_of_isIrredTridiagonal (b := b₀) (bstar := b)
    (A := Matrix.toLin' (diagonal θstar)) hdiag hb.2
  simpa only [hmat, diagonal_apply_eq] using hinj

/-- Subtracting a diagonal matrix $K$ from a normalized irreducible tridiagonal matrix $A$
preserves normalized irreducible tridiagonality. -/
theorem IsNormalizedIrredTridiagonal.sub_of_isDiag (hA : IsNormalizedIrredTridiagonal A)
    (hK : K.IsDiag) : IsNormalizedIrredTridiagonal (A - K) :=
  ⟨isIrredTridiagonal_sub_of_isDiag hA.isIrredTridiagonal hK, fun i ↦ by
    rw [Matrix.sub_apply, hA.subdiag_eq_one_fin i,
      hK (Fin.ne_of_val_ne (by simp)), sub_zero]⟩

/-- If $A \in \Omega(\theta^*)$ and $(B, \mathrm{diag}(\theta^*))$ is a Leonard pair on $F^{d+1}$
compatible with $(A, \mathrm{diag}(\theta^*))$, then $B \in \Omega(\theta^*)$. -/
theorem mem_omegaSet_of_isCompatibleLeonardPair (hA : A ∈ omegaSet θstar)
    (hAB : IsCompatibleLeonardPair (Matrix.toLin' A) (Matrix.toLin' (diagonal θstar))
      (Matrix.toLin' B) (Matrix.toLin' (diagonal θstar))) :
    B ∈ omegaSet θstar := by
  have hθstar : Function.Injective θstar := injective_of_mem_omegaSet hA
  have hmem : Matrix.toLin' (A - B) ∈ Algebra.adjoin F
      ({Matrix.toLin' (diagonal θstar)} : Set (Module.End F (Fin (d + 1) → F))) := by
    rw [map_sub]
    exact (isCompatibleLeonardPair_iff_sub_mem_adjoin hA.2 hAB.2.1).mp hAB
  have hD : (A - B).IsDiag := (toLin'_mem_adjoin_toLin'_diagonal_iff_isDiag hθstar).mp hmem
  have hBnorm : IsNormalizedIrredTridiagonal B := by
    simpa only [sub_sub_cancel] using hA.1.sub_of_isDiag hD
  exact ⟨hBnorm, hAB.2.1⟩

/-- If $A \in \Omega(\theta^*)$ and $\zeta \in F$, then $A + \zeta I \in \Omega(\theta^*)$. -/
theorem add_smul_one_mem_omegaSet (hA : A ∈ omegaSet θstar) (ζ : F) :
    A + ζ • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) F) ∈ omegaSet θstar := by
  have hnorm : IsNormalizedIrredTridiagonal (A + ζ • 1) := by
    simpa only [sub_neg_eq_add] using hA.1.sub_of_isDiag (isDiag_one.smul ζ).neg
  have hLP := hA.2.affine ζ 0 (one_ne_zero : (1 : F) ≠ 0) (one_ne_zero : (1 : F) ≠ 0)
  have hA' : (1 : F) • Matrix.toLin' A + algebraMap F (Module.End F (Fin (d + 1) → F)) ζ =
      Matrix.toLin' (A + ζ • 1) := by
    rw [one_smul, map_add, map_smul, Matrix.toLin'_one, Algebra.algebraMap_eq_smul_one]
    rfl
  have hAs' : (1 : F) • Matrix.toLin' (diagonal θstar) +
      algebraMap F (Module.End F (Fin (d + 1) → F)) (0 : F) =
      Matrix.toLin' (diagonal θstar) := by simp
  rw [hA', hAs'] at hLP
  exact ⟨hnorm, hLP⟩

/-- `algebraMap` spelling of `add_smul_one_mem_omegaSet`. -/
theorem add_algebraMap_mem_omegaSet (hA : A ∈ omegaSet θstar) (ζ : F) :
    A + algebraMap F (Matrix (Fin (d + 1)) (Fin (d + 1)) F) ζ ∈ omegaSet θstar := by
  simpa only [Algebra.algebraMap_eq_smul_one] using add_smul_one_mem_omegaSet hA ζ

/-- For $A, B \in \Omega(\theta^*)$, the Leonard pairs $(A, \mathrm{diag}(\theta^*))$ and
$(B, \mathrm{diag}(\theta^*))$ on $F^{d+1}$ are isomorphic if and only if $A = B$. -/
theorem isLeonardPairIso_toLin'_iff_eq_of_mem_omegaSet (hA : A ∈ omegaSet θstar)
    (hB : B ∈ omegaSet θstar) :
    IsLeonardPairIso (Matrix.toLin' A) (Matrix.toLin' (diagonal θstar))
      (Matrix.toLin' B) (Matrix.toLin' (diagonal θstar)) ↔ A = B := by
  refine ⟨fun hiso ↦ ?_, fun hEq ↦ hEq ▸ IsLeonardPairIso.refl _ _⟩
  have hθstar : Function.Injective θstar := injective_of_mem_omegaSet hA
  rcases (formsLeonardPair_and_isLeonardPairIso_iff_exists_unit_conj hA.2).mp ⟨hB.2, hiso⟩ with
    ⟨Send, hB_conj, hAs_conj⟩
  let φ : Matrix (Fin (d + 1)) (Fin (d + 1)) F ≃ₐ[F] Module.End F (Fin (d + 1) → F) :=
    Matrix.toLinAlgEquiv'
  let S : (Matrix (Fin (d + 1)) (Fin (d + 1)) F)ˣ :=
    Units.map φ.symm.toAlgHom.toMonoidHom Send
  have hφ_toLin : ∀ M : Matrix (Fin (d + 1)) (Fin (d + 1)) F, φ.symm (Matrix.toLin' M) = M :=
    fun M ↦ LinearMap.toMatrix'_toLin' M
  have hB_mat : B = (S : Matrix _ _ F) * A * (↑S⁻¹ : Matrix _ _ F) := by
    simpa [S, map_mul, hφ_toLin] using congrArg φ.symm hB_conj
  have hAs_mat :
      diagonal θstar = (S : Matrix _ _ F) * diagonal θstar * (↑S⁻¹ : Matrix _ _ F) := by
    simpa [S, map_mul, hφ_toLin] using congrArg φ.symm hAs_conj
  have hS_comm : Commute (S : Matrix _ _ F) (diagonal θstar) := by
    rw [commute_iff_eq]
    calc (S : Matrix _ _ F) * diagonal θstar
      _ = ((S : Matrix _ _ F) * diagonal θstar * (↑S⁻¹ : Matrix _ _ F)) * (S : Matrix _ _ F) := by
            simp [Matrix.mul_assoc]
      _ = diagonal θstar * (S : Matrix _ _ F) := by rw [← hAs_mat]
  have hS_diag : (S : Matrix _ _ F).IsDiag := (commute_diagonal_iff_isDiag hθstar).mp hS_comm
  have hDE : IsDiagEquiv A B := ⟨S, hS_diag, hB_mat⟩
  exact (existsUnique_isNormalizedIrredTridiagonal_and_isDiagEquiv
    hA.1.isIrredTridiagonal).unique ⟨hA.1, IsDiagEquiv.refl A⟩ ⟨hB.1, hDE⟩

end OmegaSet

section OmegaCompatibility

variable {d : ℕ} {F : Type*} [Field F] {θstar : Fin (d + 1) → F}
  {A B C K : Matrix (Fin (d + 1)) (Fin (d + 1)) F}

/-- Matrices $A, B \in \Omega(\theta^*)$ are *compatible* when the Leonard pairs
$(A, \mathrm{diag}(\theta^*))$ and $(B, \mathrm{diag}(\theta^*))$ on $F^{d+1}$ are compatible. -/
def IsOmegaCompatible {d : ℕ} (θstar : Fin (d + 1) → F)
    (A B : Matrix (Fin (d + 1)) (Fin (d + 1)) F) : Prop :=
  A ∈ omegaSet θstar ∧ B ∈ omegaSet θstar ∧
    IsCompatibleLeonardPair (Matrix.toLin' A) (Matrix.toLin' (diagonal θstar))
      (Matrix.toLin' B) (Matrix.toLin' (diagonal θstar))

/-- Definitional expansion of `IsOmegaCompatible`. -/
theorem isOmegaCompatible_def {d : ℕ} (θstar : Fin (d + 1) → F)
    (A B : Matrix (Fin (d + 1)) (Fin (d + 1)) F) :
    IsOmegaCompatible θstar A B ↔
      A ∈ omegaSet θstar ∧ B ∈ omegaSet θstar ∧
        IsCompatibleLeonardPair (Matrix.toLin' A) (Matrix.toLin' (diagonal θstar))
          (Matrix.toLin' B) (Matrix.toLin' (diagonal θstar)) := Iff.rfl

/-- Left $\Omega$-membership projection from `IsOmegaCompatible`. -/
theorem IsOmegaCompatible.mem_omegaSet_left (h : IsOmegaCompatible θstar A B) :
    A ∈ omegaSet θstar := h.1

/-- Right $\Omega$-membership projection from `IsOmegaCompatible`. -/
theorem IsOmegaCompatible.mem_omegaSet_right (h : IsOmegaCompatible θstar A B) :
    B ∈ omegaSet θstar := h.2.1

/-- Underlying `IsCompatibleLeonardPair` projection from `IsOmegaCompatible`. -/
theorem IsOmegaCompatible.isCompatibleLeonardPair (h : IsOmegaCompatible θstar A B) :
    IsCompatibleLeonardPair (Matrix.toLin' A) (Matrix.toLin' (diagonal θstar))
      (Matrix.toLin' B) (Matrix.toLin' (diagonal θstar)) := h.2.2

/-- Characterization of `IsOmegaCompatible` for $A, B \in \Omega(\theta^*)$. -/
@[grind =]
theorem isOmegaCompatible_iff (hA : A ∈ omegaSet θstar) (hB : B ∈ omegaSet θstar) :
    IsOmegaCompatible θstar A B ↔
      IsCompatibleLeonardPair (Matrix.toLin' A) (Matrix.toLin' (diagonal θstar))
        (Matrix.toLin' B) (Matrix.toLin' (diagonal θstar)) :=
  ⟨fun h ↦ h.2.2, fun h ↦ ⟨hA, hB, h⟩⟩

/-- For $A \in \Omega(\theta^*)$, a matrix $K \in \mathrm{Mat}_{d+1}(F)$ is a *companion of $A$*
when `Matrix.toLin' K` is a companion of the Leonard pair $(A, \mathrm{diag}(\theta^*))$ on
$F^{d+1}$. -/
def IsOmegaCompanion {d : ℕ} (θstar : Fin (d + 1) → F)
    (A K : Matrix (Fin (d + 1)) (Fin (d + 1)) F) : Prop :=
  A ∈ omegaSet θstar ∧
    IsLeonardCompanion (Matrix.toLin' A) (Matrix.toLin' (diagonal θstar)) (Matrix.toLin' K)

/-- Definitional expansion of `IsOmegaCompanion`. -/
theorem isOmegaCompanion_def {d : ℕ} (θstar : Fin (d + 1) → F)
    (A K : Matrix (Fin (d + 1)) (Fin (d + 1)) F) :
    IsOmegaCompanion θstar A K ↔
      A ∈ omegaSet θstar ∧
        IsLeonardCompanion (Matrix.toLin' A) (Matrix.toLin' (diagonal θstar)) (Matrix.toLin' K) :=
  Iff.rfl

/-- $\Omega$-membership projection from `IsOmegaCompanion`. -/
theorem IsOmegaCompanion.mem_omegaSet (h : IsOmegaCompanion θstar A K) :
    A ∈ omegaSet θstar := h.1

/-- Underlying `IsLeonardCompanion` projection from `IsOmegaCompanion`. -/
theorem IsOmegaCompanion.isLeonardCompanion (h : IsOmegaCompanion θstar A K) :
    IsLeonardCompanion (Matrix.toLin' A) (Matrix.toLin' (diagonal θstar)) (Matrix.toLin' K) := h.2

/-- Characterization of `IsOmegaCompanion` for $A \in \Omega(\theta^*)$. -/
@[grind =]
theorem isOmegaCompanion_iff (hA : A ∈ omegaSet θstar) :
    IsOmegaCompanion θstar A K ↔
      IsLeonardCompanion (Matrix.toLin' A) (Matrix.toLin' (diagonal θstar)) (Matrix.toLin' K) :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨hA, h⟩⟩

/-- For $A \in \Omega(\theta^*)$, $K$ is a companion of $A$ if and only if $K$ is diagonal and
$(A - K, \mathrm{diag}(\theta^*))$ forms a Leonard pair on $F^{d+1}$. -/
theorem isOmegaCompanion_iff_isDiag_and_formsLeonardPair (hA : A ∈ omegaSet θstar) :
    IsOmegaCompanion θstar A K ↔
      K.IsDiag ∧ FormsLeonardPair (Matrix.toLin' (A - K)) (Matrix.toLin' (diagonal θstar)) := by
  rw [isOmegaCompanion_iff hA, isLeonardCompanion_iff hA.2,
    toLin'_mem_adjoin_toLin'_diagonal_iff_isDiag (injective_of_mem_omegaSet hA), map_sub]

/-- Every companion $K$ of $A \in \Omega(\theta^*)$ is a diagonal matrix. -/
theorem IsOmegaCompanion.isDiag (h : IsOmegaCompanion θstar A K) : K.IsDiag :=
  ((isOmegaCompanion_iff_isDiag_and_formsLeonardPair h.1).mp h).1

/-- For $A \in \Omega(\theta^*)$, $K$ is a companion of $A$ if and only if $K$ is diagonal and
$A - K \in \Omega(\theta^*)$. -/
theorem isOmegaCompanion_iff_isDiag_and_sub_mem_omegaSet (hA : A ∈ omegaSet θstar) :
    IsOmegaCompanion θstar A K ↔ K.IsDiag ∧ A - K ∈ omegaSet θstar := by
  rw [isOmegaCompanion_iff_isDiag_and_formsLeonardPair hA, mem_omegaSet]
  exact ⟨fun ⟨hK, hLP⟩ ↦ ⟨hK, hA.1.sub_of_isDiag hK, hLP⟩, fun ⟨hK, _, hLP⟩ ↦ ⟨hK, hLP⟩⟩

/-- If $K$ is a companion of $A \in \Omega(\theta^*)$, then $A - K \in \Omega(\theta^*)$. -/
theorem IsOmegaCompanion.sub_mem_omegaSet (h : IsOmegaCompanion θstar A K) :
    A - K ∈ omegaSet θstar := by
  refine mem_omegaSet_of_isCompatibleLeonardPair h.1 ?_
  simpa only [map_sub] using h.2.isCompatibleLeonardPair_sub

/-- If $K$ is a companion of $A \in \Omega(\theta^*)$, then $A$ and $A - K$ are compatible in
$\Omega(\theta^*)$. -/
theorem IsOmegaCompanion.isOmegaCompatible_sub (h : IsOmegaCompanion θstar A K) :
    IsOmegaCompatible θstar A (A - K) :=
  ⟨h.1, h.sub_mem_omegaSet, by simpa only [map_sub] using h.2.isCompatibleLeonardPair_sub⟩

/-- If $K$ is a companion of $A \in \Omega(\theta^*)$, then $A - K \in \Omega(\theta^*)$ and
$A - K$ is compatible with $A$. -/
theorem IsOmegaCompanion.sub_mem_omegaSet_and_isOmegaCompatible (h : IsOmegaCompanion θstar A K) :
    A - K ∈ omegaSet θstar ∧ IsOmegaCompatible θstar A (A - K) :=
  ⟨h.sub_mem_omegaSet, h.isOmegaCompatible_sub⟩

/-- If $A, B \in \Omega(\theta^*)$ are compatible, then $A - B$ is a companion of $A$. -/
theorem IsOmegaCompatible.isOmegaCompanion_sub (h : IsOmegaCompatible θstar A B) :
    IsOmegaCompanion θstar A (A - B) :=
  ⟨h.1, by simpa only [map_sub] using h.2.2.isLeonardCompanion_sub⟩

/-- Every matrix $A \in \Omega(\theta^*)$ is compatible with itself. -/
theorem isOmegaCompatible_self (hA : A ∈ omegaSet θstar) : IsOmegaCompatible θstar A A :=
  ⟨hA, hA, isCompatibleLeonardPair_self hA.2⟩

/-- For every matrix $A \in \Omega(\theta^*)$, $0$ is a companion of $A$. -/
theorem isOmegaCompanion_zero (hA : A ∈ omegaSet θstar) : IsOmegaCompanion θstar A 0 :=
  ⟨hA, by simpa only [map_zero] using isLeonardCompanion_zero hA.2⟩

/-- Two matrices $A, B \in \Omega(\theta^*)$ are compatible if and only if $A - B$ is diagonal. -/
theorem isOmegaCompatible_iff_sub_isDiag (hA : A ∈ omegaSet θstar) (hB : B ∈ omegaSet θstar) :
    IsOmegaCompatible θstar A B ↔ (A - B).IsDiag := by
  rw [isOmegaCompatible_iff hA hB, isCompatibleLeonardPair_iff_sub_mem_adjoin hA.2 hB.2,
    ← map_sub, toLin'_mem_adjoin_toLin'_diagonal_iff_isDiag (injective_of_mem_omegaSet hA)]

/-- Two matrices $A, B \in \Omega(\theta^*)$ are compatible if and only if their superdiagonal
entries agree ($A_{k, k+1} = B_{k, k+1}$ for all $k$). -/
theorem isOmegaCompatible_iff_superdiag_eq (hA : A ∈ omegaSet θstar) (hB : B ∈ omegaSet θstar) :
    IsOmegaCompatible θstar A B ↔ ∀ k : Fin d, A k.castSucc k.succ = B k.castSucc k.succ := by
  rw [isOmegaCompatible_iff_sub_isDiag hA hB,
    isDiag_iff_of_isTridiagonal
      (isTridiagonal_sub hA.1.isIrredTridiagonal.isTridiagonal
        hB.1.isIrredTridiagonal.isTridiagonal)]
  have hsub : ∀ k : Fin d, (A - B) k.succ k.castSucc = 0 := fun k ↦ by
    rw [Matrix.sub_apply, hA.1.subdiag_eq_one_fin k, hB.1.subdiag_eq_one_fin k, sub_self]
  simp only [hsub, implies_true, true_and, Matrix.sub_apply, sub_eq_zero]

/-- Three-way equivalence for $A, B \in \Omega(\theta^*)$: (1) $A$ and $B$ are compatible;
(2) $A - B$ is diagonal; (3) $A_{i-1, i} = B_{i-1, i}$ for $1 \le i \le d$. -/
theorem isOmegaCompatible_tfae (hA : A ∈ omegaSet θstar) (hB : B ∈ omegaSet θstar) :
    List.TFAE [IsOmegaCompatible θstar A B, (A - B).IsDiag,
      ∀ k : Fin d, A k.castSucc k.succ = B k.castSucc k.succ] := by
  tfae_have 1 ↔ 2 := isOmegaCompatible_iff_sub_isDiag hA hB
  tfae_have 1 ↔ 3 := isOmegaCompatible_iff_superdiag_eq hA hB
  tfae_finish

/-- Three-way equivalence for $A, B \in \Omega(\theta^*)$ with $K = A - B$: (1) $K$ is diagonal;
(2) $K$ is a companion of $A$; (3) $-K$ is a companion of $B$. -/
theorem isDiag_sub_isOmegaCompanion_tfae (hA : A ∈ omegaSet θstar) (hB : B ∈ omegaSet θstar) :
    List.TFAE [(A - B).IsDiag, IsOmegaCompanion θstar A (A - B),
      IsOmegaCompanion θstar B (-(A - B))] := by
  have hθstar : Function.Injective θstar := injective_of_mem_omegaSet hA
  have h12 : (A - B).IsDiag ↔ IsOmegaCompanion θstar A (A - B) := by
    rw [← commute_toLin'_diagonal_iff_isDiag hθstar, map_sub,
      commute_sub_iff_isLeonardCompanion hA.2 hB.2, ← map_sub, isOmegaCompanion_iff hA]
  have h13 : (A - B).IsDiag ↔ IsOmegaCompanion θstar B (-(A - B)) := by
    rw [← commute_toLin'_diagonal_iff_isDiag hθstar, map_sub,
      commute_sub_iff_isLeonardCompanion_neg hA.2 hB.2, ← map_sub, ← map_neg,
      isOmegaCompanion_iff hB]
  tfae_have 1 ↔ 2 := h12
  tfae_have 1 ↔ 3 := h13
  tfae_finish

/-- Compatibility on $\Omega(\theta^*)$ is symmetric. -/
@[symm]
theorem IsOmegaCompatible.symm (h : IsOmegaCompatible θstar A B) :
    IsOmegaCompatible θstar B A :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- Symmetry equivalence for `IsOmegaCompatible`. -/
theorem isOmegaCompatible_comm :
    IsOmegaCompatible θstar A B ↔ IsOmegaCompatible θstar B A :=
  ⟨IsOmegaCompatible.symm, IsOmegaCompatible.symm⟩

/-- Compatibility on $\Omega(\theta^*)$ is transitive. -/
theorem IsOmegaCompatible.trans (h₁ : IsOmegaCompatible θstar A B)
    (h₂ : IsOmegaCompatible θstar B C) : IsOmegaCompatible θstar A C :=
  ⟨h₁.1, h₂.2.1, h₁.2.2.trans h₂.2.2⟩

/-- Compatibility is an equivalence relation on $\Omega(\theta^*)$. -/
theorem equivalence_isOmegaCompatible (θstar : Fin (d + 1) → F) :
    Equivalence (fun A B : omegaSet θstar ↦ IsOmegaCompatible θstar A.1 B.1) :=
  ⟨fun A ↦ isOmegaCompatible_self A.2, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- If $A, B \in \Omega(\theta^*)$ are compatible and $\zeta \in F$, then $A + \zeta I$ and
$B + \zeta I$ lie in $\Omega(\theta^*)$ and are compatible. -/
theorem IsOmegaCompatible.add_smul_one (h : IsOmegaCompatible θstar A B) (ζ : F) :
    A + ζ • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) F) ∈ omegaSet θstar ∧
      B + ζ • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) F) ∈ omegaSet θstar ∧
      IsOmegaCompatible θstar (A + ζ • 1) (B + ζ • 1) := by
  have hA' := add_smul_one_mem_omegaSet h.1 ζ
  have hB' := add_smul_one_mem_omegaSet h.2.1 ζ
  refine ⟨hA', hB', (isOmegaCompatible_iff_sub_isDiag hA' hB').mpr ?_⟩
  rw [add_sub_add_right_eq_sub]
  exact (isOmegaCompatible_iff_sub_isDiag h.1 h.2.1).mp h

/-- `algebraMap` spelling of `IsOmegaCompatible.add_smul_one`. -/
theorem IsOmegaCompatible.add_algebraMap (h : IsOmegaCompatible θstar A B) (ζ : F) :
    A + algebraMap F (Matrix (Fin (d + 1)) (Fin (d + 1)) F) ζ ∈ omegaSet θstar ∧
      B + algebraMap F (Matrix (Fin (d + 1)) (Fin (d + 1)) F) ζ ∈ omegaSet θstar ∧
      IsOmegaCompatible θstar (A + algebraMap F _ ζ) (B + algebraMap F _ ζ) := by
  simpa only [Algebra.algebraMap_eq_smul_one] using h.add_smul_one ζ

/-- If $K$ is a companion of $A \in \Omega(\theta^*)$ and $\zeta \in F$, then $K + \zeta I$ is a
companion of $A$. -/
theorem IsOmegaCompanion.add_smul_one (h : IsOmegaCompanion θstar A K) (ζ : F) :
    IsOmegaCompanion θstar A (K + ζ • 1) := by
  refine ⟨h.1, ?_⟩
  have hlin : Matrix.toLin' (K + ζ • 1) =
      Matrix.toLin' K + ζ • (1 : Module.End F (Fin (d + 1) → F)) := by
    rw [map_add, map_smul, Matrix.toLin'_one]; rfl
  rw [hlin]
  exact h.2.add_smul_one ζ

/-- `algebraMap` spelling of `IsOmegaCompanion.add_smul_one`. -/
theorem IsOmegaCompanion.add_algebraMap (h : IsOmegaCompanion θstar A K) (ζ : F) :
    IsOmegaCompanion θstar A (K + algebraMap F _ ζ) := by
  simpa only [Algebra.algebraMap_eq_smul_one] using h.add_smul_one ζ

end OmegaCompatibility

section NonVacuityWitness

/-- Concrete positive-diameter ($d = 1$) witness over $\mathbb{Q}$ exhibiting $\theta^* = (2, -2)$
and distinct compatible matrices $A \neq B$ in `omegaSet θstar` whose companion
$K = A - B = \mathrm{diag}(2, -2)$ is not a scalar multiple of the identity. -/
theorem exists_nontrivial_isOmegaCompatible_fin_two :
    ∃ (θstar : Fin 2 → ℚ) (A B : Matrix (Fin 2) (Fin 2) ℚ),
      IsOmegaCompatible θstar A B ∧ A ≠ B ∧ IsOmegaCompanion θstar A (A - B) ∧
        ∀ ζ : ℚ, A - B ≠ ζ • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  let θstar : Fin 2 → ℚ := ![2, -2]
  let A : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 3], ![1, -1]]
  let B : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![-1, 3], ![1, 1]]
  let b₀ : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ) := Pi.basisFun ℚ (Fin 2)
  let eA : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun v ↦ ![3 * v 0 + v 1, v 0 - v 1]
      invFun := fun v ↦ ![(v 0 + v 1) / 4, (v 0 - 3 * v 1) / 4]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun v ↦ by ext i; fin_cases i <;> simp <;> ring
      right_inv := fun v ↦ by ext i; fin_cases i <;> simp <;> ring }
  let eB : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun v ↦ ![v 0 + 3 * v 1, v 0 - v 1]
      invFun := fun v ↦ ![(v 0 + 3 * v 1) / 4, (v 0 - v 1) / 4]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun v ↦ by ext i; fin_cases i <;> simp <;> ring
      right_inv := fun v ↦ by ext i; fin_cases i <;> simp <;> ring }
  let bA : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ) := b₀.map eA
  let bB : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ) := b₀.map eB
  have hAnorm : IsNormalizedIrredTridiagonal A :=
    ⟨isIrredTridiagonal_iff.mpr ⟨isTridiagonal_iff.mpr fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> omega,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [A] at hij ⊢,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [A] at hij ⊢⟩,
      fun i ↦ by fin_cases i; rfl⟩
  have hBnorm : IsNormalizedIrredTridiagonal B :=
    ⟨isIrredTridiagonal_iff.mpr ⟨isTridiagonal_iff.mpr fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> omega,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [B] at hij ⊢,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [B] at hij ⊢⟩,
      fun i ↦ by fin_cases i; rfl⟩
  have hALP : FormsLeonardPair (Matrix.toLin' A) (Matrix.toLin' (diagonal θstar)) := by
    refine ⟨1, ⟨b₀, ?_, ?_⟩, ⟨bA, ?_, ?_⟩⟩
    · rw [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']; exact hAnorm.1
    · rw [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']; exact isDiag_diagonal _
    · have hmat : LinearMap.toMatrix bA bA (Matrix.toLin' (diagonal θstar)) = Aᵀ := by
        suffices h : Matrix.toLin' (diagonal θstar) = Matrix.toLin bA bA Aᵀ by
          rw [h, LinearMap.toMatrix_toLin]
        refine bA.ext fun j ↦ ?_; rw [Matrix.toLin_self, Fin.sum_univ_two]
        ext k; fin_cases j <;> fin_cases k <;>
          simp [bA, b₀, eA, A, θstar, Matrix.toLin'_apply, Matrix.mulVec, dotProduct] <;> norm_num
      rw [hmat]; exact hAnorm.1.transpose
    · have hmat : LinearMap.toMatrix bA bA (Matrix.toLin' A) = diagonal ![2, -2] := by
        suffices h : Matrix.toLin' A = Matrix.toLin bA bA (diagonal ![2, -2]) by
          rw [h, LinearMap.toMatrix_toLin]
        refine bA.ext fun j ↦ ?_; rw [Matrix.toLin_self, Fin.sum_univ_two]
        ext k; fin_cases j <;> fin_cases k <;>
          simp [bA, b₀, eA, A, Matrix.toLin'_apply, Matrix.mulVec, dotProduct] <;> norm_num
      rw [hmat]; exact isDiag_diagonal _
  have hBLP : FormsLeonardPair (Matrix.toLin' B) (Matrix.toLin' (diagonal θstar)) := by
    refine ⟨1, ⟨b₀, ?_, ?_⟩, ⟨bB, ?_, ?_⟩⟩
    · rw [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']; exact hBnorm.1
    · rw [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']; exact isDiag_diagonal _
    · have hmat : LinearMap.toMatrix bB bB (Matrix.toLin' (diagonal θstar)) = B := by
        suffices h : Matrix.toLin' (diagonal θstar) = Matrix.toLin bB bB B by
          rw [h, LinearMap.toMatrix_toLin]
        refine bB.ext fun j ↦ ?_; rw [Matrix.toLin_self, Fin.sum_univ_two]
        ext k; fin_cases j <;> fin_cases k <;>
          simp [bB, b₀, eB, B, θstar, Matrix.toLin'_apply, Matrix.mulVec, dotProduct] <;> norm_num
      rw [hmat]; exact hBnorm.1
    · have hmat : LinearMap.toMatrix bB bB (Matrix.toLin' B) = diagonal ![2, -2] := by
        suffices h : Matrix.toLin' B = Matrix.toLin bB bB (diagonal ![2, -2]) by
          rw [h, LinearMap.toMatrix_toLin]
        refine bB.ext fun j ↦ ?_; rw [Matrix.toLin_self, Fin.sum_univ_two]
        ext k; fin_cases j <;> fin_cases k <;>
          simp [bB, b₀, eB, B, Matrix.toLin'_apply, Matrix.mulVec, dotProduct] <;> norm_num
      rw [hmat]; exact isDiag_diagonal _
  have hA : A ∈ omegaSet θstar := ⟨hAnorm, hALP⟩
  have hB : B ∈ omegaSet θstar := ⟨hBnorm, hBLP⟩
  have hAB : IsOmegaCompatible θstar A B :=
    (isOmegaCompatible_iff_superdiag_eq hA hB).mpr fun k ↦ by fin_cases k; rfl
  refine ⟨θstar, A, B, hAB, fun hEq ↦ ?_, hAB.isOmegaCompanion_sub, fun ζ hζ ↦ ?_⟩
  · have h00 := congr_fun (congr_fun hEq 0) 0
    simp [A, B] at h00; norm_num at h00
  · have h00 := congr_fun (congr_fun hζ 0) 0
    have h11 := congr_fun (congr_fun hζ 1) 1
    simp [A, B] at h00 h11; linarith

end NonVacuityWitness

end Papers.arxiv_2112_13326
