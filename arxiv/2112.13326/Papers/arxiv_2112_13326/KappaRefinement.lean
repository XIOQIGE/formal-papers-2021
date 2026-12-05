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

public import Papers.arxiv_2112_13326.TypeIParam
public import Papers.arxiv_2112_13326.TypeIIParam
public import Papers.arxiv_2112_13326.TypeIIIPlusParam
public import Papers.arxiv_2112_13326.TypeIIIMinusParam
public import Papers.arxiv_2112_13326.TypeIVParam

/-!
# Refinement of the Compatibility Criterion via the Invariant Value $\kappa$

Formalization of Section 14 (`\label{sec:refine}`, lines 3120–3356) of Kazumasa Nomura and Paul
Terwilliger, *Compatibility and companions for Leonard pairs* (`arXiv:2112.13326v1`), under
standard Lean axioms:

1. **Unified `(R, S, T)` split-product decomposition**: type-dispatched
   coefficient families `rstR`, `rstS`, and `rstT` across all Leonard types
   $\mathrm{I}$–$\mathrm{IV}$, invariance under alternative choices of $q$ with
   $q^2 + q^{-2} = \beta$, bridging type $\mathrm{IV}$ from $d \ge 3$ to $d = 3$
   (`satisfiesRSTEquation_of_typeIV_three_le`), constructive type-dispatched verification over an
   arbitrary field (`satisfiesRSTEquation_of_hasParamArrayType`), existence over algebraically
   closed fields (`exists_satisfiesRSTEquation_of_isAlgClosed`), and common $(R, S, T)$
   coefficients for admissible parameter arrays sharing $\theta^*$
   (`exists_satisfiesRSTEquation_of_thetaStar_eq_of_isAlgClosed`).
2. **Refined compatibility characterization**: over an arbitrary field
   $F$, matrices $A, B \in \Omega(\theta^*)$ of diameter $d \ge 1$ with associated Leonard systems
   $\Phi, \Phi'$ are compatible if and only if $\varphi_1 \phi_1 = \varphi'_1 \phi'_1$ ($d = 1$),
   $\varphi_1 \phi_1 = \varphi'_1 \phi'_1$ and $\varphi_2 \phi_2 = \varphi'_2 \phi'_2$ ($d = 2$),
   or $\kappa = \kappa'$, $\varphi_1 \phi_1 = \varphi'_1 \phi'_1$, and
   $\varphi_d \phi_d = \varphi'_d \phi'_d$ ($d \ge 3$), proved by dispatching across types
   $\mathrm{I}$–$\mathrm{IV}$ without requiring $F$ to be algebraically closed.
3. **Endpoint intersection-number form and companion diagonal identity (`\label{cor:kappamain}`,
   `\eqref{eq:Kaa}`)**: over an arbitrary field $F$, equivalence of compatibility on
   $\Omega(\theta^*)$ with matching $\kappa$ (for $d \ge 3$) and endpoint values
   $(a_0 - \theta_0)(a_0 - \theta_d)$ and $(a_d - \theta_0)(a_d - \theta_d)$ (for $d \ge 2$),
   together with $K_{i, i} = a_i - a'_i$ for $K = A - B$, and non-vacuity witnesses over
   $\mathbb{Q}$ in diameters $d = 0, 1, 2, 3$.

## Main declarations

- `isOmegaCompatible_iff_invVal_and_interA_endpoints_typeIIIPlus`.
- `rstR`, `rstS`, `rstT`, `rst_eq_of_sq_add_inv_eq`,
  `satisfiesRSTEquation_of_typeIV_three_le`, `satisfiesRSTEquation_of_hasParamArrayType`,
  `exists_satisfiesRSTEquation_of_isAlgClosed`,
  `exists_satisfiesRSTEquation_of_thetaStar_eq_of_isAlgClosed`.
- `isOmegaCompatible_iff_invVal_and_endpoints`, `isOmegaCompatible_iff_kappamain_one`,
  `isOmegaCompatible_iff_kappamain_two`, `isOmegaCompatible_iff_kappamain`.
- `isOmegaCompatible_iff_invVal_and_interA_endpoints`, `isOmegaCompatible_iff_cor_kappamain_one`,
  `isOmegaCompatible_iff_cor_kappamain_two`, `isOmegaCompatible_iff_cor_kappamain`,
  `companion_diag_eq_interA_sub`.
- `exists_isOmegaLeonardSys_fin_one`, `exists_nontrivial_kappamain_fin_two`,
  `exists_nontrivial_kappamain_fin_three`, `exists_nontrivial_kappamain_fin_four`.

## Source correspondence

- `main.tex` (`arXiv:2112.13326v1`), Section 14
  (`\label{sec:refine}`, lines 3120–3356):
  - `\label{prop:RST}` & `\label{note:denom}` (lines 3127–3238): `rstR`, `rstS`, `rstT`,
    `rst_eq_of_sq_add_inv_eq`, `satisfiesRSTEquation_of_typeIV_three_le`,
    `satisfiesRSTEquation_of_hasParamArrayType`, `exists_satisfiesRSTEquation_of_isAlgClosed`,
    `exists_satisfiesRSTEquation_of_thetaStar_eq_of_isAlgClosed`.
  - `\label{thm:kappamain}` (lines 3242–3299): `isOmegaCompatible_iff_invVal_and_endpoints`,
    `isOmegaCompatible_iff_kappamain_one`, `isOmegaCompatible_iff_kappamain_two`,
    `isOmegaCompatible_iff_kappamain`.
  - `\label{cor:kappamain}` (lines 3301–3345):
    `isOmegaCompatible_iff_invVal_and_interA_endpoints_typeIIIPlus`,
    `isOmegaCompatible_iff_invVal_and_interA_endpoints`,
    `isOmegaCompatible_iff_cor_kappamain_one`, `isOmegaCompatible_iff_cor_kappamain_two`,
    `isOmegaCompatible_iff_cor_kappamain`.
  - Companion diagonal entries `\eqref{eq:Kaa}` (lines 3347–3355):
    `companion_diag_eq_interA_sub`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_13326

open Finset Matrix Module.End

section UnifiedRST

variable {F : Type*} [Field F] {d : ℕ}

/-- Endpoint intersection-number compatibility criterion on $\Omega(\theta^*)$ for type
$\mathrm{III}^+$ over an arbitrary field $F$. -/
theorem isOmegaCompatible_iff_invVal_and_interA_endpoints_typeIIIPlus
    {θstar : Fin (d + 1) → F} {A B : Matrix (Fin (d + 1)) (Fin (d + 1)) F}
    {Φ Φ' : LeonardSys F (Fin (d + 1) → F) d}
    (hd : 3 ≤ d) (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hT : HasLeonardSysType Φ .typeIIIPlus) :
    IsOmegaCompatible θstar A B ↔
      Φ.invVal hd = Φ'.invVal hd ∧
        (Φ.interA 0 - Φ.theta 0) * (Φ.interA 0 - Φ.theta (Fin.last d)) =
          (Φ'.interA 0 - Φ'.theta 0) * (Φ'.interA 0 - Φ'.theta (Fin.last d)) ∧
        (Φ.interA (Fin.last d) - Φ.theta 0) * (Φ.interA (Fin.last d) - Φ.theta (Fin.last d)) =
          (Φ'.interA (Fin.last d) - Φ'.theta 0) *
            (Φ'.interA (Fin.last d) - Φ'.theta (Fin.last d)) :=
  (isOmegaCompatible_iff_invVal_and_endpoints_typeIIIPlus hd hΦ hΦ' hT).trans <|
    and_congr_right' <|
      and_congr (splitSeq_zero_mul_eq_iff_interA_zero (by omega) hΦ hΦ')
        (splitSeq_last_mul_eq_iff_interA_last (by omega) hΦ hΦ')

/-- Unified coefficient $R_i$ (`i = (k : ℕ) + 1`) dispatched by `LeonardType`, using $q \in F$ in
type $\mathrm{I}$ and returning $0$ outside valid diameter regimes. -/
noncomputable def rstR (t : LeonardType) (q : F) (d : ℕ) (k : Fin d) : F :=
  match t with
  | .typeO => 0
  | .typeI => rstRTypeI q d k
  | .typeII => rstRTypeII d k
  | .typeIIIPlus => rstRTypeIIIPlus d k
  | .typeIIIMinus => rstRTypeIIIMinus d k
  | .typeIV => if hd3 : d = 3 then rstRTypeIV (Fin.cast hd3 k) else 0

/-- Definitional expansion of `rstR`. -/
theorem rstR_def (t : LeonardType) (q : F) (d : ℕ) (k : Fin d) :
    rstR t q d k =
      match t with
      | .typeO => 0
      | .typeI => rstRTypeI q d k
      | .typeII => rstRTypeII d k
      | .typeIIIPlus => rstRTypeIIIPlus d k
      | .typeIIIMinus => rstRTypeIIIMinus d k
      | .typeIV => if hd3 : d = 3 then rstRTypeIV (Fin.cast hd3 k) else 0 := rfl

/-- Evaluation of `rstR` at `.typeO`. -/
@[simp, grind =]
theorem rstR_typeO (q : F) (d : ℕ) (k : Fin d) : rstR .typeO q d k = 0 := rfl

/-- Evaluation of `rstR` at `.typeI`. -/
@[simp, grind =]
theorem rstR_typeI (q : F) (d : ℕ) (k : Fin d) :
    rstR .typeI q d k = rstRTypeI q d k := rfl

/-- Evaluation of `rstR` at `.typeII`. -/
@[simp, grind =]
theorem rstR_typeII (q : F) (d : ℕ) (k : Fin d) :
    rstR .typeII q d k = rstRTypeII d k := rfl

/-- Evaluation of `rstR` at `.typeIIIPlus`. -/
@[simp, grind =]
theorem rstR_typeIIIPlus (q : F) (d : ℕ) (k : Fin d) :
    rstR .typeIIIPlus q d k = rstRTypeIIIPlus d k := rfl

/-- Evaluation of `rstR` at `.typeIIIMinus`. -/
@[simp, grind =]
theorem rstR_typeIIIMinus (q : F) (d : ℕ) (k : Fin d) :
    rstR .typeIIIMinus q d k = rstRTypeIIIMinus d k := rfl

/-- Evaluation of `rstR` at `.typeIV` when $d = 3$. -/
@[simp, grind =]
theorem rstR_typeIV_three (q : F) (k : Fin 3) :
    rstR .typeIV q 3 k = rstRTypeIV k := by simp [rstR_def]

/-- Evaluation of `rstR` at `.typeIV` under `hd3 : d = 3`. -/
theorem rstR_typeIV_of_eq (q : F) {d : ℕ} (hd3 : d = 3) (k : Fin d) :
    rstR .typeIV q d k = rstRTypeIV (Fin.cast hd3 k) := by simp [rstR_def, hd3]

/-- Unified coefficient $S_i$ (`i = (k : ℕ) + 1`) dispatched by `LeonardType`, using $q \in F$ in
type $\mathrm{I}$ and returning $0$ outside valid diameter regimes. -/
noncomputable def rstS (t : LeonardType) (q : F) (d : ℕ) (k : Fin d) : F :=
  match t with
  | .typeO => 0
  | .typeI => rstSTypeI q d k
  | .typeII => rstSTypeII d k
  | .typeIIIPlus => rstSTypeIIIPlus d k
  | .typeIIIMinus => rstSTypeIIIMinus d k
  | .typeIV => if hd3 : d = 3 then rstSTypeIV (Fin.cast hd3 k) else 0

/-- Definitional expansion of `rstS`. -/
theorem rstS_def (t : LeonardType) (q : F) (d : ℕ) (k : Fin d) :
    rstS t q d k =
      match t with
      | .typeO => 0
      | .typeI => rstSTypeI q d k
      | .typeII => rstSTypeII d k
      | .typeIIIPlus => rstSTypeIIIPlus d k
      | .typeIIIMinus => rstSTypeIIIMinus d k
      | .typeIV => if hd3 : d = 3 then rstSTypeIV (Fin.cast hd3 k) else 0 := rfl

/-- Evaluation of `rstS` at `.typeO`. -/
@[simp, grind =]
theorem rstS_typeO (q : F) (d : ℕ) (k : Fin d) : rstS .typeO q d k = 0 := rfl

/-- Evaluation of `rstS` at `.typeI`. -/
@[simp, grind =]
theorem rstS_typeI (q : F) (d : ℕ) (k : Fin d) :
    rstS .typeI q d k = rstSTypeI q d k := rfl

/-- Evaluation of `rstS` at `.typeII`. -/
@[simp, grind =]
theorem rstS_typeII (q : F) (d : ℕ) (k : Fin d) :
    rstS .typeII q d k = rstSTypeII d k := rfl

/-- Evaluation of `rstS` at `.typeIIIPlus`. -/
@[simp, grind =]
theorem rstS_typeIIIPlus (q : F) (d : ℕ) (k : Fin d) :
    rstS .typeIIIPlus q d k = rstSTypeIIIPlus d k := rfl

/-- Evaluation of `rstS` at `.typeIIIMinus`. -/
@[simp, grind =]
theorem rstS_typeIIIMinus (q : F) (d : ℕ) (k : Fin d) :
    rstS .typeIIIMinus q d k = rstSTypeIIIMinus d k := rfl

/-- Evaluation of `rstS` at `.typeIV` when $d = 3$. -/
@[simp, grind =]
theorem rstS_typeIV_three (q : F) (k : Fin 3) :
    rstS .typeIV q 3 k = rstSTypeIV k := by simp [rstS_def]

/-- Evaluation of `rstS` at `.typeIV` under `hd3 : d = 3`. -/
theorem rstS_typeIV_of_eq (q : F) {d : ℕ} (hd3 : d = 3) (k : Fin d) :
    rstS .typeIV q d k = rstSTypeIV (Fin.cast hd3 k) := by simp [rstS_def, hd3]

/-- Unified coefficient $T_i$ (`i = (k : ℕ) + 1`) dispatched by `LeonardType`, using $q \in F$ in
type $\mathrm{I}$ and returning $0$ outside valid diameter regimes. -/
noncomputable def rstT (t : LeonardType) (q : F) (d : ℕ) (k : Fin d) : F :=
  match t with
  | .typeO => 0
  | .typeI => rstTTypeI q d k
  | .typeII => rstTTypeII d k
  | .typeIIIPlus => rstTTypeIIIPlus d k
  | .typeIIIMinus => rstTTypeIIIMinus d k
  | .typeIV => if hd3 : d = 3 then rstTTypeIV (Fin.cast hd3 k) else 0

/-- Definitional expansion of `rstT`. -/
theorem rstT_def (t : LeonardType) (q : F) (d : ℕ) (k : Fin d) :
    rstT t q d k =
      match t with
      | .typeO => 0
      | .typeI => rstTTypeI q d k
      | .typeII => rstTTypeII d k
      | .typeIIIPlus => rstTTypeIIIPlus d k
      | .typeIIIMinus => rstTTypeIIIMinus d k
      | .typeIV => if hd3 : d = 3 then rstTTypeIV (Fin.cast hd3 k) else 0 := rfl

/-- Evaluation of `rstT` at `.typeO`. -/
@[simp, grind =]
theorem rstT_typeO (q : F) (d : ℕ) (k : Fin d) : rstT .typeO q d k = 0 := rfl

/-- Evaluation of `rstT` at `.typeI`. -/
@[simp, grind =]
theorem rstT_typeI (q : F) (d : ℕ) (k : Fin d) :
    rstT .typeI q d k = rstTTypeI q d k := rfl

/-- Evaluation of `rstT` at `.typeII`. -/
@[simp, grind =]
theorem rstT_typeII (q : F) (d : ℕ) (k : Fin d) :
    rstT .typeII q d k = rstTTypeII d k := rfl

/-- Evaluation of `rstT` at `.typeIIIPlus`. -/
@[simp, grind =]
theorem rstT_typeIIIPlus (q : F) (d : ℕ) (k : Fin d) :
    rstT .typeIIIPlus q d k = rstTTypeIIIPlus d k := rfl

/-- Evaluation of `rstT` at `.typeIIIMinus`. -/
@[simp, grind =]
theorem rstT_typeIIIMinus (q : F) (d : ℕ) (k : Fin d) :
    rstT .typeIIIMinus q d k = rstTTypeIIIMinus d k := rfl

/-- Evaluation of `rstT` at `.typeIV` when $d = 3$. -/
@[simp, grind =]
theorem rstT_typeIV_three (q : F) (k : Fin 3) :
    rstT .typeIV q 3 k = rstTTypeIV k := by simp [rstT_def]

/-- Evaluation of `rstT` at `.typeIV` under `hd3 : d = 3`. -/
theorem rstT_typeIV_of_eq (q : F) {d : ℕ} (hd3 : d = 3) (k : Fin d) :
    rstT .typeIV q d k = rstTTypeIV (Fin.cast hd3 k) := by simp [rstT_def, hd3]

/-- Invariance of the unified coefficients `(rstR, rstS, rstT)` under replacing $q_1$ by $q_2$
satisfying $q_1^2 + (q_1^2)^{-1} = q_2^2 + (q_2^2)^{-1}$ in type $\mathrm{I}$ (and unconditionally
in all other types). -/
theorem rst_eq_of_sq_add_inv_eq (t : LeonardType) {q₁ q₂ : F}
    (hq : t = .typeI → q₁ ≠ 0 ∧ q₂ ≠ 0 ∧ q₁ ^ 2 + (q₁ ^ 2)⁻¹ = q₂ ^ 2 + (q₂ ^ 2)⁻¹)
    (d : ℕ) (k : Fin d) :
    rstR t q₁ d k = rstR t q₂ d k ∧
      rstS t q₁ d k = rstS t q₂ d k ∧
      rstT t q₁ d k = rstT t q₂ d k := by
  cases t with
  | typeI =>
    rcases hq rfl with ⟨hq₁, hq₂, hβ⟩
    exact rstTypeI_eq_of_sq_add_inv_eq hq₁ hq₂ hβ d k
  | typeO | typeII | typeIIIPlus | typeIIIMinus | typeIV => exact ⟨rfl, rfl, rfl⟩

/-- Diameter-polymorphic type-$\mathrm{IV}$ `(R, S, T)` split-product decomposition for $d \ge 3$,
bridged to $d = 3$ via `diameter_eq_three_of_typeIV`. -/
theorem satisfiesRSTEquation_of_typeIV_three_le {P : ParamArray F d} (hd : 3 ≤ d)
    (hP : P.IsAdmissible) (hT : HasParamArrayType P .typeIV) :
    SatisfiesRSTEquation P hd (rstR .typeIV (0 : F) d) (rstS .typeIV (0 : F) d)
        (rstT .typeIV (0 : F) d) ∧
      ∃ k : Fin d, rstT .typeIV (0 : F) d k ≠ 0 := by
  obtain rfl : d = 3 := diameter_eq_three_of_typeIV hP hT
  refine ⟨fun k ↦ ?_, ?_⟩
  · simpa only [rstR_typeIV_three, rstS_typeIV_three, rstT_typeIV_three] using
      satisfiesRSTEquation_typeIV hP hT k
  · rcases exists_rstTTypeIV_ne_zero (F := F) with ⟨k, hk⟩
    exact ⟨k, by simpa only [rstT_typeIV_three] using hk⟩

/-- Constructive type-dispatched `(R, S, T)` split-product decomposition for any admissible
parameter array $P$ of diameter $d \ge 3$ over an arbitrary field $F$, taking a root witness
$0 \neq q \in F$ with $\beta = q^2 + (q^2)^{-1}$ in the type-$\mathrm{I}$ branch. -/
theorem satisfiesRSTEquation_of_hasParamArrayType {P : ParamArray F d} (hd : 3 ≤ d)
    (hP : P.IsAdmissible) {t : LeonardType} (hT : HasParamArrayType P t) (q : F)
    (hq : t = .typeI → q ≠ 0 ∧ P.fundConst hd = q ^ 2 + (q ^ 2)⁻¹) :
    SatisfiesRSTEquation P hd (rstR t q d) (rstS t q d) (rstT t q d) ∧
      ∃ k : Fin d, rstT t q d k ≠ 0 := by
  cases t with
  | typeO => exact absurd hT.2 (by omega)
  | typeI =>
    rcases hq rfl with ⟨hq0, hβ⟩
    exact ⟨satisfiesRSTEquation_typeI hd hP hT hq0 hβ,
      exists_rstTTypeI_ne_zero hP hT hq0 hβ⟩
  | typeII =>
    exact ⟨satisfiesRSTEquation_typeII hd hP hT, exists_rstTTypeII_ne_zero hP hT⟩
  | typeIIIPlus =>
    exact ⟨satisfiesRSTEquation_typeIIIPlus hd hP hT, exists_rstTTypeIIIPlus_ne_zero hP hT⟩
  | typeIIIMinus =>
    exact ⟨satisfiesRSTEquation_typeIIIMinus hP hT hd, exists_rstTTypeIIIMinus_ne_zero hP hT⟩
  | typeIV => exact satisfiesRSTEquation_of_typeIV_three_le hd hP hT

/-- Unified `(R, S, T)` split-product decomposition over an algebraically closed field $F$ for any
admissible parameter array $P$ of diameter $d \ge 3$. -/
theorem exists_satisfiesRSTEquation_of_isAlgClosed [IsAlgClosed F] {P : ParamArray F d}
    (hd : 3 ≤ d) (hP : P.IsAdmissible) :
    ∃ R S T : Fin d → F, SatisfiesRSTEquation P hd R S T ∧ ∃ k : Fin d, T k ≠ 0 := by
  obtain ⟨t, ht, -⟩ := existsUnique_hasParamArrayType P (by omega : 1 ≤ d)
  by_cases ht1 : t = .typeI
  · subst ht1
    obtain ⟨q, hq, hβ, -⟩ := exists_typeI_q_of_hasParamArrayType hP ht hd
    exact ⟨rstR .typeI q d, rstS .typeI q d, rstT .typeI q d,
      satisfiesRSTEquation_of_hasParamArrayType hd hP ht q fun _ ↦ ⟨hq, hβ⟩⟩
  · exact ⟨rstR t (0 : F) d, rstS t (0 : F) d, rstT t (0 : F) d,
      satisfiesRSTEquation_of_hasParamArrayType hd hP ht 0 fun h ↦ absurd h ht1⟩

/-- Over an algebraically closed field $F$, any two admissible parameter arrays $P, P'$ of
diameter $d \ge 3$ sharing $\theta^*$ admit common `(R, S, T)` coefficients satisfying both
split-product identities with at least one nonzero $T_k$. -/
theorem exists_satisfiesRSTEquation_of_thetaStar_eq_of_isAlgClosed [IsAlgClosed F]
    {P P' : ParamArray F d} (hd : 3 ≤ d) (hP : P.IsAdmissible) (hP' : P'.IsAdmissible)
    (hθs : P'.thetaStar = P.thetaStar) :
    ∃ R S T : Fin d → F,
      SatisfiesRSTEquation P hd R S T ∧ SatisfiesRSTEquation P' hd R S T ∧
        ∃ k : Fin d, T k ≠ 0 := by
  obtain ⟨t, ht, -⟩ := existsUnique_hasParamArrayType P (by omega : 1 ≤ d)
  have ht' : HasParamArrayType P' t :=
    (hasParamArrayType_iff_of_thetaStar_eq hP hP' hθs t).mp ht
  by_cases ht1 : t = .typeI
  · subst ht1
    obtain ⟨q, hq, hβ, -⟩ := exists_typeI_q_of_hasParamArrayType hP ht hd
    obtain ⟨q', hq', hβ', -⟩ := exists_typeI_q_of_hasParamArrayType hP' ht' hd
    have hRST := satisfiesRSTEquation_of_hasParamArrayType hd hP ht q fun _ ↦ ⟨hq, hβ⟩
    have hRST' := satisfiesRSTEquation_of_hasParamArrayType hd hP' ht' q' fun _ ↦ ⟨hq', hβ'⟩
    have hfun := fun k ↦ rst_eq_of_sq_add_inv_eq .typeI
      (fun _ ↦ ⟨hq, hq', hβ.symm.trans ((fundConst_eq_of_thetaStar_eq hP hP' hθs hd).trans hβ')⟩)
      d k
    have hR_eq : rstR .typeI q' d = rstR .typeI q d := funext fun k ↦ (hfun k).1.symm
    have hS_eq : rstS .typeI q' d = rstS .typeI q d := funext fun k ↦ (hfun k).2.1.symm
    have hT_eq : rstT .typeI q' d = rstT .typeI q d := funext fun k ↦ (hfun k).2.2.symm
    rw [hR_eq, hS_eq, hT_eq] at hRST'
    exact ⟨rstR .typeI q d, rstS .typeI q d, rstT .typeI q d, hRST.1, hRST'.1, hRST.2⟩
  · have hRST := satisfiesRSTEquation_of_hasParamArrayType hd hP ht 0 fun h ↦ absurd h ht1
    have hRST' := satisfiesRSTEquation_of_hasParamArrayType hd hP' ht' 0 fun h ↦ absurd h ht1
    exact ⟨rstR t (0 : F) d, rstS t (0 : F) d, rstT t (0 : F) d, hRST.1, hRST'.1, hRST.2⟩

end UnifiedRST

section KappaMainTheorem

variable {F : Type*} [Field F] {d : ℕ}

/-- Compatibility criterion on $\Omega(\theta^*)$ for $d \ge 3$ over an arbitrary field $F$: $A$
and $B$ are compatible if and only if $\kappa = \kappa'$,
$\varphi_1 \phi_1 = \varphi'_1 \phi'_1$, and $\varphi_d \phi_d = \varphi'_d \phi'_d$. -/
theorem isOmegaCompatible_iff_invVal_and_endpoints
    {θstar : Fin (d + 1) → F} {A B : Matrix (Fin (d + 1)) (Fin (d + 1)) F}
    {Φ Φ' : LeonardSys F (Fin (d + 1) → F) d}
    (hd : 3 ≤ d) (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ') :
    IsOmegaCompatible θstar A B ↔
      Φ.invVal hd = Φ'.invVal hd ∧
        Φ.firstSplitSeq ⟨0, by omega⟩ * Φ.secondSplitSeq ⟨0, by omega⟩ =
          Φ'.firstSplitSeq ⟨0, by omega⟩ * Φ'.secondSplitSeq ⟨0, by omega⟩ ∧
        Φ.firstSplitSeq ⟨d - 1, by omega⟩ * Φ.secondSplitSeq ⟨d - 1, by omega⟩ =
          Φ'.firstSplitSeq ⟨d - 1, by omega⟩ * Φ'.secondSplitSeq ⟨d - 1, by omega⟩ := by
  obtain ⟨t, ht, -⟩ := existsUnique_hasLeonardSysType Φ (by omega : 1 ≤ d)
  cases t with
  | typeO => exact absurd ht.2 (by omega)
  | typeI => exact isOmegaCompatible_iff_invVal_and_endpoints_typeI hd hΦ hΦ' ht
  | typeII => exact isOmegaCompatible_iff_invVal_and_endpoints_typeII hd hΦ hΦ' ht
  | typeIIIPlus => exact isOmegaCompatible_iff_invVal_and_endpoints_typeIIIPlus hd hΦ hΦ' ht
  | typeIIIMinus => exact isOmegaCompatible_iff_invVal_and_endpoints_typeIIIMinus hΦ hΦ' ht hd
  | typeIV => exact isOmegaCompatible_iff_invVal_and_endpoints_of_typeIV hd hΦ hΦ' ht

/-- Diameter-$1$ compatibility criterion on $\Omega(\theta^*)$ over an arbitrary field $F$: $A$
and $B$ are compatible if and only if $\varphi_1 \phi_1 = \varphi'_1 \phi'_1$. -/
theorem isOmegaCompatible_iff_kappamain_one
    {θstar : Fin 2 → F} {A B : Matrix (Fin 2) (Fin 2) F}
    {Φ Φ' : LeonardSys F (Fin 2 → F) 1}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ') :
    IsOmegaCompatible θstar A B ↔
      Φ.firstSplitSeq 0 * Φ.secondSplitSeq 0 =
        Φ'.firstSplitSeq 0 * Φ'.secondSplitSeq 0 :=
  isOmegaCompatible_iff_splitSeq_mul_eq_of_one hΦ hΦ'

/-- Diameter-$2$ compatibility criterion on $\Omega(\theta^*)$ over an arbitrary field $F$: $A$
and $B$ are compatible if and only if $\varphi_1 \phi_1 = \varphi'_1 \phi'_1$ and
$\varphi_2 \phi_2 = \varphi'_2 \phi'_2$. -/
theorem isOmegaCompatible_iff_kappamain_two
    {θstar : Fin 3 → F} {A B : Matrix (Fin 3) (Fin 3) F}
    {Φ Φ' : LeonardSys F (Fin 3 → F) 2}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ') :
    IsOmegaCompatible θstar A B ↔
      Φ.firstSplitSeq 0 * Φ.secondSplitSeq 0 =
          Φ'.firstSplitSeq 0 * Φ'.secondSplitSeq 0 ∧
        Φ.firstSplitSeq 1 * Φ.secondSplitSeq 1 =
          Φ'.firstSplitSeq 1 * Φ'.secondSplitSeq 1 :=
  isOmegaCompatible_iff_splitSeq_mul_eq_of_two hΦ hΦ'

/-- Unified compatibility criterion on $\Omega(\theta^*)$ for all diameters $d \ge 1$ over an
arbitrary field $F$, splitting across $d \ge 3$, $d = 2$, and $d = 1$. -/
theorem isOmegaCompatible_iff_kappamain (hd : 1 ≤ d)
    {θstar : Fin (d + 1) → F} {A B : Matrix (Fin (d + 1)) (Fin (d + 1)) F}
    {Φ Φ' : LeonardSys F (Fin (d + 1) → F) d}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ') :
    IsOmegaCompatible θstar A B ↔
      if hd3 : 3 ≤ d then
        Φ.invVal hd3 = Φ'.invVal hd3 ∧
          Φ.firstSplitSeq ⟨0, hd⟩ * Φ.secondSplitSeq ⟨0, hd⟩ =
            Φ'.firstSplitSeq ⟨0, hd⟩ * Φ'.secondSplitSeq ⟨0, hd⟩ ∧
          Φ.firstSplitSeq ⟨d - 1, by omega⟩ * Φ.secondSplitSeq ⟨d - 1, by omega⟩ =
            Φ'.firstSplitSeq ⟨d - 1, by omega⟩ * Φ'.secondSplitSeq ⟨d - 1, by omega⟩
      else if hd2 : d = 2 then
        Φ.firstSplitSeq ⟨0, hd⟩ * Φ.secondSplitSeq ⟨0, hd⟩ =
            Φ'.firstSplitSeq ⟨0, hd⟩ * Φ'.secondSplitSeq ⟨0, hd⟩ ∧
          Φ.firstSplitSeq ⟨1, by omega⟩ * Φ.secondSplitSeq ⟨1, by omega⟩ =
            Φ'.firstSplitSeq ⟨1, by omega⟩ * Φ'.secondSplitSeq ⟨1, by omega⟩
      else
        Φ.firstSplitSeq ⟨0, hd⟩ * Φ.secondSplitSeq ⟨0, hd⟩ =
          Φ'.firstSplitSeq ⟨0, hd⟩ * Φ'.secondSplitSeq ⟨0, hd⟩ := by
  rcases (by omega : d = 1 ∨ d = 2 ∨ 3 ≤ d) with rfl | rfl | hd3
  · simp only [Nat.not_le_of_lt (by decide : 1 < 3), ↓reduceDIte,
      show (1 : ℕ) ≠ 2 by decide]
    exact isOmegaCompatible_iff_kappamain_one hΦ hΦ'
  · simp only [Nat.not_le_of_lt (by decide : 2 < 3), ↓reduceDIte]
    exact isOmegaCompatible_iff_kappamain_two hΦ hΦ'
  · simp only [hd3, ↓reduceDIte]
    exact isOmegaCompatible_iff_invVal_and_endpoints hd3 hΦ hΦ'

end KappaMainTheorem

section KappaMainCorollaryAndCompanion

variable {F : Type*} [Field F] {d : ℕ}

/-- Endpoint intersection-number compatibility criterion on $\Omega(\theta^*)$ for $d \ge 3$ over
an arbitrary field $F$: $A$ and $B$ are compatible if and only if $\kappa = \kappa'$,
$(a_0 - \theta_0)(a_0 - \theta_d) = (a'_0 - \theta'_0)(a'_0 - \theta'_d)$, and
$(a_d - \theta_0)(a_d - \theta_d) = (a'_d - \theta'_0)(a'_d - \theta'_d)$. -/
theorem isOmegaCompatible_iff_invVal_and_interA_endpoints
    {θstar : Fin (d + 1) → F} {A B : Matrix (Fin (d + 1)) (Fin (d + 1)) F}
    {Φ Φ' : LeonardSys F (Fin (d + 1) → F) d}
    (hd : 3 ≤ d) (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ') :
    IsOmegaCompatible θstar A B ↔
      Φ.invVal hd = Φ'.invVal hd ∧
        (Φ.interA 0 - Φ.theta 0) * (Φ.interA 0 - Φ.theta (Fin.last d)) =
          (Φ'.interA 0 - Φ'.theta 0) * (Φ'.interA 0 - Φ'.theta (Fin.last d)) ∧
        (Φ.interA (Fin.last d) - Φ.theta 0) * (Φ.interA (Fin.last d) - Φ.theta (Fin.last d)) =
          (Φ'.interA (Fin.last d) - Φ'.theta 0) *
            (Φ'.interA (Fin.last d) - Φ'.theta (Fin.last d)) :=
  (isOmegaCompatible_iff_invVal_and_endpoints hd hΦ hΦ').trans <|
    and_congr_right' <|
      and_congr (splitSeq_zero_mul_eq_iff_interA_zero (by omega) hΦ hΦ')
        (splitSeq_last_mul_eq_iff_interA_last (by omega) hΦ hΦ')

/-- Diameter-$1$ endpoint intersection-number compatibility criterion on $\Omega(\theta^*)$ over
an arbitrary field $F$. -/
theorem isOmegaCompatible_iff_cor_kappamain_one
    {θstar : Fin 2 → F} {A B : Matrix (Fin 2) (Fin 2) F}
    {Φ Φ' : LeonardSys F (Fin 2 → F) 1}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ') :
    IsOmegaCompatible θstar A B ↔
      (Φ.interA 0 - Φ.theta 0) * (Φ.interA 0 - Φ.theta 1) =
        (Φ'.interA 0 - Φ'.theta 0) * (Φ'.interA 0 - Φ'.theta 1) :=
  isOmegaCompatible_iff_interA_zero_of_one hΦ hΦ'

/-- Diameter-$2$ endpoint intersection-number compatibility criterion on $\Omega(\theta^*)$ over
an arbitrary field $F$. -/
theorem isOmegaCompatible_iff_cor_kappamain_two
    {θstar : Fin 3 → F} {A B : Matrix (Fin 3) (Fin 3) F}
    {Φ Φ' : LeonardSys F (Fin 3 → F) 2}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ') :
    IsOmegaCompatible θstar A B ↔
      (Φ.interA 0 - Φ.theta 0) * (Φ.interA 0 - Φ.theta 2) =
          (Φ'.interA 0 - Φ'.theta 0) * (Φ'.interA 0 - Φ'.theta 2) ∧
        (Φ.interA 2 - Φ.theta 0) * (Φ.interA 2 - Φ.theta 2) =
          (Φ'.interA 2 - Φ'.theta 0) * (Φ'.interA 2 - Φ'.theta 2) :=
  isOmegaCompatible_iff_interA_endpoints_of_two hΦ hΦ'

/-- Unified endpoint intersection-number compatibility criterion on $\Omega(\theta^*)$ for all
diameters $d \ge 1$ over an arbitrary field $F$, splitting across $d \ge 3$, $d = 2$, and
$d = 1$. -/
theorem isOmegaCompatible_iff_cor_kappamain (hd : 1 ≤ d)
    {θstar : Fin (d + 1) → F} {A B : Matrix (Fin (d + 1)) (Fin (d + 1)) F}
    {Φ Φ' : LeonardSys F (Fin (d + 1) → F) d}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ') :
    IsOmegaCompatible θstar A B ↔
      if hd3 : 3 ≤ d then
        Φ.invVal hd3 = Φ'.invVal hd3 ∧
          (Φ.interA 0 - Φ.theta 0) * (Φ.interA 0 - Φ.theta (Fin.last d)) =
            (Φ'.interA 0 - Φ'.theta 0) * (Φ'.interA 0 - Φ'.theta (Fin.last d)) ∧
          (Φ.interA (Fin.last d) - Φ.theta 0) *
              (Φ.interA (Fin.last d) - Φ.theta (Fin.last d)) =
            (Φ'.interA (Fin.last d) - Φ'.theta 0) *
              (Φ'.interA (Fin.last d) - Φ'.theta (Fin.last d))
      else if hd2 : d = 2 then
        (Φ.interA 0 - Φ.theta 0) * (Φ.interA 0 - Φ.theta ⟨2, by omega⟩) =
            (Φ'.interA 0 - Φ'.theta 0) * (Φ'.interA 0 - Φ'.theta ⟨2, by omega⟩) ∧
          (Φ.interA ⟨2, by omega⟩ - Φ.theta 0) *
              (Φ.interA ⟨2, by omega⟩ - Φ.theta ⟨2, by omega⟩) =
            (Φ'.interA ⟨2, by omega⟩ - Φ'.theta 0) *
              (Φ'.interA ⟨2, by omega⟩ - Φ'.theta ⟨2, by omega⟩)
      else
        (Φ.interA 0 - Φ.theta 0) * (Φ.interA 0 - Φ.theta (Fin.last d)) =
          (Φ'.interA 0 - Φ'.theta 0) * (Φ'.interA 0 - Φ'.theta (Fin.last d)) := by
  rcases (by omega : d = 1 ∨ d = 2 ∨ 3 ≤ d) with rfl | rfl | hd3
  · simp only [Nat.not_le_of_lt (by decide : 1 < 3), ↓reduceDIte,
      show (1 : ℕ) ≠ 2 by decide]
    exact isOmegaCompatible_iff_cor_kappamain_one hΦ hΦ'
  · simp only [Nat.not_le_of_lt (by decide : 2 < 3), ↓reduceDIte]
    exact isOmegaCompatible_iff_cor_kappamain_two hΦ hΦ'
  · simp only [hd3, ↓reduceDIte]
    exact isOmegaCompatible_iff_invVal_and_interA_endpoints hd3 hΦ hΦ'

/-- For compatible matrices $A, B \in \Omega(\theta^*)$ with associated Leonard systems
$\Phi, \Phi'$, the difference $K = A - B$ is a diagonal companion of $A$ with diagonal entries
$K_{i, i} = a_i - a'_i$ ($0 \le i \le d$). -/
theorem companion_diag_eq_interA_sub
    {θstar : Fin (d + 1) → F} {A B : Matrix (Fin (d + 1)) (Fin (d + 1)) F}
    {Φ Φ' : LeonardSys F (Fin (d + 1) → F) d}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hcomp : IsOmegaCompatible θstar A B) :
    IsOmegaCompanion θstar A (A - B) ∧ (A - B).IsDiag ∧
      ∀ i : Fin (d + 1), (A - B) i i = Φ.interA i - Φ'.interA i :=
  hΦ.isDiag_sub_and_diag_eq_of_isOmegaCompatible hΦ' hcomp

end KappaMainCorollaryAndCompanion

section NonVacuityWitnesses

/-- Diameter-$3$ intended-domain non-vacuity witness over $\mathbb{Q}$ exhibiting a compatible
pair $(A, B)$ in $\Omega(\theta^*)$ with associated Leonard systems $(\Phi, \Phi')$, nonzero
invariant value $\kappa = 4$, $A \neq B$, and non-scalar companion $K = A - B$ realizing the
$d \ge 3$ branch of both compatibility criteria. -/
theorem exists_nontrivial_kappamain_fin_four :
    ∃ (θstar : Fin 4 → ℚ) (A B : Matrix (Fin 4) (Fin 4) ℚ)
        (Φ Φ' : LeonardSys ℚ (Fin 4 → ℚ) 3),
      IsOmegaLeonardSys θstar A Φ ∧ IsOmegaLeonardSys θstar B Φ' ∧
        IsOmegaCompatible θstar A B ∧ Φ.invVal (le_refl 3) = 4 ∧
        A ≠ B ∧ (∀ ζ : ℚ, A - B ≠ ζ • (1 : Matrix (Fin 4) (Fin 4) ℚ)) ∧
        (Φ.invVal (le_refl 3) = Φ'.invVal (le_refl 3) ∧
          Φ.firstSplitSeq 0 * Φ.secondSplitSeq 0 = Φ'.firstSplitSeq 0 * Φ'.secondSplitSeq 0 ∧
          Φ.firstSplitSeq 2 * Φ.secondSplitSeq 2 = Φ'.firstSplitSeq 2 * Φ'.secondSplitSeq 2) ∧
        (Φ.invVal (le_refl 3) = Φ'.invVal (le_refl 3) ∧
          (Φ.interA 0 - Φ.theta 0) * (Φ.interA 0 - Φ.theta 3) =
            (Φ'.interA 0 - Φ'.theta 0) * (Φ'.interA 0 - Φ'.theta 3) ∧
          (Φ.interA 3 - Φ.theta 0) * (Φ.interA 3 - Φ.theta 3) =
            (Φ'.interA 3 - Φ'.theta 0) * (Φ'.interA 3 - Φ'.theta 3)) := by
  obtain ⟨Ψ, hBΨ, -, -, -⟩ := exists_nontrivial_isTypeIIReduced_fin_four
  obtain ⟨A, Φ, hΦ, hiso⟩ := exists_isOmegaLeonardSys_isIsomorphic Ψ
  have hBΦ : IsLeonardSysTypeIIBasicSeq Φ 0 5 1 0 5 1 100 := hBΨ.of_isIsomorphic hiso
  have hκΦ : Φ.invVal (le_refl 3) = 4 := by
    rw [hBΦ.invVal_eq (le_refl 3)]; norm_num
  have hcomp : IsOmegaCompatible Ψ.thetaStar A (bondPartner A) :=
    isOmegaCompatible_bondPartner hΦ.mem_omegaSet
  have hΦ' : IsOmegaLeonardSys Ψ.thetaStar (bondPartner A) (leonardSysBondPartner Φ) :=
    hΦ.bondPartner
  have hdiag : ∀ i : Fin 4, (A - bondPartner A) i i = 2 * A i i :=
    ((isBonded_iff_sub_isDiag_and_diag_eq_of_mem_omegaSet hΦ.mem_omegaSet hΦ'.mem_omegaSet).mp
      (isBonded_bondPartner hΦ.mem_omegaSet.1.isIrredTridiagonal)).2
  have hsum : ∑ i : Fin 4, (A - bondPartner A) i i = 8 := by
    have hθ_sum : ∑ i : Fin 4, Φ.theta i = 4 := by
      rw [Fin.sum_univ_four]
      simp only [hBΦ.theta_eq]
      norm_num
    have hA_sum : ∑ i : Fin 4, A i i = 4 := by
      simpa only [hΦ.diag_eq_interA] using Φ.sum_interA_eq_sum_theta.trans hθ_sum
    simp_rw [hdiag, ← Finset.mul_sum, hA_sum]
    norm_num
  have ha0 : A 0 0 = -285 / 7 := by
    rw [hΦ.diag_eq_interA 0, Φ.interA_zero_eq_theta_add (by decide)]
    simp only [hBΦ.theta_eq, hBΦ.firstSplitSeq_eq, hBΦ.thetaStar_eq]
    norm_num
  have hnonscalar : ∀ ζ : ℚ, A - bondPartner A ≠ ζ • (1 : Matrix (Fin 4) (Fin 4) ℚ) :=
    fun ζ hζ ↦ by
      have hi : ∀ i : Fin 4, (A - bondPartner A) i i = ζ := fun i ↦ by
        simpa using congr_fun (congr_fun hζ i) i
      have hsum_eq : 4 * ζ = 8 := by
        simpa [Fin.sum_univ_four, hi] using hsum
      have h0 : (A - bondPartner A) 0 0 = ζ := hi 0
      have h0' : (A - bondPartner A) 0 0 = -570 / 7 := by
        rw [hdiag 0, ha0]; norm_num
      linarith
  have hAB : A ≠ bondPartner A := fun hEq ↦ hnonscalar 0 (by rw [sub_eq_zero.mpr hEq, zero_smul])
  exact ⟨Ψ.thetaStar, A, bondPartner A, Φ, leonardSysBondPartner Φ, hΦ, hΦ', hcomp, hκΦ, hAB,
    hnonscalar, (isOmegaCompatible_iff_invVal_and_endpoints (le_refl 3) hΦ hΦ').mp hcomp,
    (isOmegaCompatible_iff_invVal_and_interA_endpoints (le_refl 3) hΦ hΦ').mp hcomp⟩

/-- Diameter-$1$ intended-domain non-vacuity witness over $\mathbb{Q}$ exhibiting a compatible
pair $(A, B)$ in $\Omega(\theta^*)$ with $A \neq B$ and non-scalar companion $A - B$ realizing
the $d = 1$ branch of both compatibility criteria. -/
theorem exists_nontrivial_kappamain_fin_two :
    ∃ (θstar : Fin 2 → ℚ) (A B : Matrix (Fin 2) (Fin 2) ℚ)
        (Φ Φ' : LeonardSys ℚ (Fin 2 → ℚ) 1),
      IsOmegaLeonardSys θstar A Φ ∧ IsOmegaLeonardSys θstar B Φ' ∧
        IsOmegaCompatible θstar A B ∧ A ≠ B ∧
        (∀ ζ : ℚ, A - B ≠ ζ • (1 : Matrix (Fin 2) (Fin 2) ℚ)) ∧
        Φ.firstSplitSeq 0 * Φ.secondSplitSeq 0 = Φ'.firstSplitSeq 0 * Φ'.secondSplitSeq 0 ∧
        (Φ.interA 0 - Φ.theta 0) * (Φ.interA 0 - Φ.theta 1) =
          (Φ'.interA 0 - Φ'.theta 0) * (Φ'.interA 0 - Φ'.theta 1) := by
  obtain ⟨θstar, A, B, Φ, Φ', hΦ, hΦ', hcomp, hAB, hnonscalar⟩ :=
    exists_nontrivial_isOmegaLeonardSys_fin_two
  exact ⟨θstar, A, B, Φ, Φ', hΦ, hΦ', hcomp, hAB, hnonscalar,
    (isOmegaCompatible_iff_kappamain_one hΦ hΦ').mp hcomp,
    (isOmegaCompatible_iff_cor_kappamain_one hΦ hΦ').mp hcomp⟩

/-- Diameter-$0$ intended-domain non-vacuity witness over $\mathbb{Q}$ exhibiting a compatible
bonded pair `(A, bondPartner A)` on $\mathbb{Q}^1$ with `A ≠ bondPartner A`. -/
theorem exists_isOmegaLeonardSys_fin_one :
    ∃ (θstar : Fin 1 → ℚ) (A : Matrix (Fin 1) (Fin 1) ℚ)
        (Φ : LeonardSys ℚ (Fin 1 → ℚ) 0),
      IsOmegaLeonardSys θstar A Φ ∧
        IsOmegaCompatible θstar A (bondPartner A) ∧
        A ≠ bondPartner A := by
  let θstar : Fin 1 → ℚ := ![0]
  let A : Matrix (Fin 1) (Fin 1) ℚ := Matrix.of ![![1]]
  have hA_norm : IsNormalizedIrredTridiagonal A :=
    ⟨isIrredTridiagonal_fin_one A, fun k ↦ Fin.elim0 k⟩
  have hA_LP : FormsLeonardPair (Matrix.toLin' A) (Matrix.toLin' (diagonal θstar)) :=
    formsLeonardPair_of_finrank_eq_one (by simp) _ _
  have hA_om : A ∈ omegaSet θstar := ⟨hA_norm, hA_LP⟩
  obtain ⟨Φ, hΦ⟩ := exists_isOmegaLeonardSys hA_om
  refine ⟨θstar, A, Φ, hΦ, isOmegaCompatible_bondPartner hA_om, fun hEq ↦ ?_⟩
  have h00 := congr_fun (congr_fun hEq 0) 0
  simp [A] at h00
  norm_num at h00

/-- Diameter-$2$ (Type $\mathrm{O}$) intended-domain non-vacuity witness over $\mathbb{Q}$
exhibiting distinct compatible matrices $A, B \in \Omega(\theta^*)$ with associated Leonard systems
$\Phi, \Phi'$ of Type $\mathrm{O}$, $B \neq A + \zeta I$ and $B \neq A^\vee + \zeta I$ for all
$\zeta \in \mathbb{Q}$, and realizing both `thm:kappamain`(ii), `cor:kappamain`(ii), and
`prop:d2K`. -/
theorem exists_nontrivial_kappamain_fin_three :
    ∃ (θstar : Fin 3 → ℚ) (A B : Matrix (Fin 3) (Fin 3) ℚ)
        (Φ Φ' : LeonardSys ℚ (Fin 3 → ℚ) 2)
        (hLP : FormsLeonardPair (Matrix.toLin' A) (Matrix.toLin' (diagonal θstar))),
      IsOmegaLeonardSys θstar A Φ ∧ IsOmegaLeonardSys θstar B Φ' ∧
        HasLeonardSysType Φ .typeO ∧ HasLeonardSysType Φ' .typeO ∧
        HasLeonardPairType hLP .typeO ∧
        IsOmegaCompatible θstar A B ∧
        (∀ ζ : ℚ, B ≠ A + ζ • (1 : Matrix (Fin 3) (Fin 3) ℚ)) ∧
        (∀ ζ : ℚ, B ≠ bondPartner A + ζ • (1 : Matrix (Fin 3) (Fin 3) ℚ)) ∧
        (Φ.firstSplitSeq 0 * Φ.secondSplitSeq 0 = Φ'.firstSplitSeq 0 * Φ'.secondSplitSeq 0 ∧
          Φ.firstSplitSeq 1 * Φ.secondSplitSeq 1 = Φ'.firstSplitSeq 1 * Φ'.secondSplitSeq 1) ∧
        ((Φ.interA 0 - Φ.theta 0) * (Φ.interA 0 - Φ.theta 2) =
            (Φ'.interA 0 - Φ'.theta 0) * (Φ'.interA 0 - Φ'.theta 2) ∧
          (Φ.interA 2 - Φ.theta 0) * (Φ.interA 2 - Φ.theta 2) =
            (Φ'.interA 2 - Φ'.theta 0) * (Φ'.interA 2 - Φ'.theta 2)) ∧
        (IsOmegaCompanion θstar A (A - B) ∧ (A - B).IsDiag ∧
          (A - B) 0 0 = Φ.interA 0 - Φ'.interA 0 ∧
          (A - B) 1 1 =
            Φ.theta 0 + Φ.theta 2 - Φ.interA 0 - Φ'.theta 0 - Φ'.theta 2 + Φ'.interA 0 +
              (Φ.interA 0 - Φ'.interA 0 - Φ.theta 1 + Φ'.theta 1) * (θstar 0 - θstar 1) /
                (θstar 1 - θstar 2) ∧
          (A - B) 2 2 =
            ((Φ.theta 1 - Φ'.theta 1) * (θstar 0 - θstar 2) -
              (Φ.interA 0 - Φ'.interA 0) * (θstar 0 - θstar 1)) /
              (θstar 1 - θstar 2)) := by
  let P : ParamArray ℚ 2 := ⟨![0, 1, 2], ![0, 1, 2], ![1, 1], ![3, 3]⟩
  let P' : ParamArray ℚ 2 := ⟨![2, -1, 0], ![0, 1, 2], ![3, -1], ![1, -3]⟩
  have hS : P.symSum 1 = 1 ∧ P.symSum 2 = 1 := by
    refine ⟨?_, ?_⟩ <;>
      (rw [ParamArray.symSum_def, Finset.sum_filter, Fin.sum_univ_three]; norm_num [P, Fin.rev])
  have hS' : P'.symSum 1 = 1 ∧ P'.symSum 2 = 1 := by
    refine ⟨?_, ?_⟩ <;>
      (rw [ParamArray.symSum_def, Finset.sum_filter, Fin.sum_univ_three]; norm_num [P', Fin.rev])
  have hP : P.IsAdmissible := by
    refine ⟨⟨by decide, by decide⟩,
      ⟨fun k ↦ by fin_cases k <;> norm_num [P], fun k ↦ by fin_cases k <;> norm_num [P]⟩,
      ?_, ?_, ⟨2, fun i hi ↦ by omega, fun i hi ↦ by omega⟩⟩
    · intro _ k; fin_cases k <;> [rw [hS.1]; rw [hS.2]] <;> norm_num [P]
    · intro _ k; fin_cases k <;> [rw [hS.1]; rw [hS.2]] <;> norm_num [P]
  have hP' : P'.IsAdmissible := by
    refine ⟨⟨by decide, by decide⟩,
      ⟨fun k ↦ by fin_cases k <;> norm_num [P'], fun k ↦ by fin_cases k <;> norm_num [P']⟩,
      ?_, ?_, ⟨2, fun i hi ↦ by omega, fun i hi ↦ by omega⟩⟩
    · intro _ k; fin_cases k <;> [rw [hS'.1]; rw [hS'.2]] <;> norm_num [P']
    · intro _ k; fin_cases k <;> [rw [hS'.1]; rw [hS'.2]] <;> norm_num [P']
  obtain ⟨Ψ, hΨP⟩ := hP.exists_leonardSys
  obtain ⟨Ψ', hΨ'P'⟩ := hP'.exists_leonardSys
  obtain ⟨A, Φ, hΦ, hiso⟩ := exists_isOmegaLeonardSys_isIsomorphic Ψ
  obtain ⟨B, Φ', hΦ'_raw, hiso'⟩ := exists_isOmegaLeonardSys_isIsomorphic Ψ'
  have hθs : Ψ'.thetaStar = Ψ.thetaStar := by
    rw [← Ψ'.paramArray_thetaStar, hΨ'P', ← Ψ.paramArray_thetaStar, hΨP]
  have hΦ' : IsOmegaLeonardSys Ψ.thetaStar B Φ' := hθs ▸ hΦ'_raw
  have hΦP : Φ.paramArray = P := hiso.paramArray_eq.trans hΨP
  have hΦ'P' : Φ'.paramArray = P' := hiso'.paramArray_eq.trans hΨ'P'
  have hTΦ : HasLeonardSysType Φ .typeO := ⟨by omega, by omega⟩
  have hTΦ' : HasLeonardSysType Φ' .typeO := ⟨by omega, by omega⟩
  have hTA : HasLeonardPairType hΦ.mem_omegaSet.2 .typeO :=
    (hasLeonardPairType_iff hΦ.mem_omegaSet.2 .typeO).mpr ⟨2, Φ, hΦ.A_eq, hΦ.Astar_eq, hTΦ⟩
  have hsplit :
      Φ.firstSplitSeq 0 * Φ.secondSplitSeq 0 = Φ'.firstSplitSeq 0 * Φ'.secondSplitSeq 0 ∧
        Φ.firstSplitSeq 1 * Φ.secondSplitSeq 1 = Φ'.firstSplitSeq 1 * Φ'.secondSplitSeq 1 := by
    rw [← Φ.paramArray_varphi, ← Φ.paramArray_phi, ← Φ'.paramArray_varphi, ← Φ'.paramArray_phi,
      hΦP, hΦ'P']
    norm_num [P, P']
  have hcomp : IsOmegaCompatible Ψ.thetaStar A B :=
    (isOmegaCompatible_iff_kappamain_two hΦ hΦ').mpr hsplit
  have hnot_shift : ∀ ζ : ℚ, B ≠ A + ζ • (1 : Matrix (Fin 3) (Fin 3) ℚ) := by
    intro ζ hEq
    have hcases := (exists_eq_add_smul_one_iff_splitSeq hΦ hΦ').mp ⟨ζ, hEq⟩
    rcases hcases with h1 | h2
    · have hk := (h1 1).1
      rw [← Φ'.paramArray_varphi, ← Φ.paramArray_varphi, hΦ'P', hΦP] at hk
      norm_num [P, P'] at hk
    · have hk := (h2 1).1
      rw [← Φ'.paramArray_varphi, ← Φ.paramArray_phi, hΦ'P', hΦP] at hk
      norm_num [P, P'] at hk
  have hnot_bond : ∀ ζ : ℚ, B ≠ bondPartner A + ζ • (1 : Matrix (Fin 3) (Fin 3) ℚ) := by
    intro ζ hEq
    have hcases := (exists_eq_bondPartner_add_smul_one_iff_splitSeq hΦ hΦ').mp ⟨ζ, hEq⟩
    rcases hcases with h1 | h2
    · have hk := (h1 0).1
      rw [← Φ'.paramArray_varphi, ← Φ.paramArray_varphi, hΦ'P', hΦP] at hk
      norm_num [P, P'] at hk
    · have hk := (h2 0).1
      rw [← Φ'.paramArray_varphi, ← Φ.paramArray_phi, hΦ'P', hΦP] at hk
      norm_num [P, P'] at hk
  exact ⟨Ψ.thetaStar, A, B, Φ, Φ', hΦ.mem_omegaSet.2, hΦ, hΦ', hTΦ, hTΦ', hTA, hcomp,
    hnot_shift, hnot_bond, hsplit, (isOmegaCompatible_iff_cor_kappamain_two hΦ hΦ').mp hcomp,
    companion_diag_of_two hΦ hΦ' hcomp⟩

end NonVacuityWitnesses

end Papers.arxiv_2112_13326
