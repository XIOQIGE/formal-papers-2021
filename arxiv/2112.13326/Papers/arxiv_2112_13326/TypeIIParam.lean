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

public import Papers.arxiv_2112_13326.OmegaCharacterization
public import Papers.arxiv_2112_13326.LeonardType

/-!
# The Parameter Arrays of Type II

Formalization of Section 19 and the type-$\mathrm{II}$ case of
Proposition 14.1 and Theorem 14.3 of Kazumasa
Nomura and Paul Terwilliger, *Compatibility and companions for Leonard pairs*
(`arXiv:2112.13326v1`), under standard Lean axioms over an arbitrary field $F$:

1. **Parametrization of type-$\mathrm{II}$ parameter arrays (`typeIIParamArray`)**: explicit
   Racah-type formulas for $(\theta_i, \theta^*_i, \varphi_i, \phi_i)$ in terms of seven scalar
   parameters $(\delta, \mu, h, \delta^*, \mu^*, h^*, \tau) \in F^7$, pairwise
   eigenvalue-difference identities, admissibility and $\beta = 2$ from injectivity and
   split-sequence nonvanishing for $d \ge 3$ and $\mathrm{char}(F) \neq 2$, and converse existence
   and uniqueness of the basic sequence for every admissible type-$\mathrm{II}$ parameter array.
2. **Basic sequences and explicit nondegeneracy criteria (`IsTypeIIBasicSeq`,
   `IsLeonardSysTypeIIBasicSeq`)**: basic-sequence predicates on parameter arrays and Leonard
   systems, uniqueness and existence of basic variables, determination of $(\delta^*, \mu^*, h^*)$
   from $\theta^*$, and the five-condition necessary and sufficient criterion on
   $(\delta, \mu, h, \delta^*, \mu^*, h^*, \tau)$ for admissibility.
3. **Symmetries and reduced systems (`IsTypeIIReduced`)**: transformation of the
   type-$\mathrm{II}$ basic sequence under $\Phi^\downarrow$, $\Phi^\Downarrow$, $\Phi^*$,
   $\Phi^\vee$, and nondegenerate affine transformations, reduction by shifting $(A, A^*) \mapsto
   (A - \delta I, A^* - \delta^* I)$, and the reduced-system predicate $\delta = \delta^* = 0$.
4. **Invariant value $\kappa$ and the $(R, S, T)$ identity for type $\mathrm{II}$**: closed
   formula $\kappa = 4 h^2$, verification of `SatisfiesRSTEquation` with `(rstRTypeII, rstSTypeII,
   rstTTypeII)`, and specialization of the compatibility criterion on $\Omega(\theta^*)$ to
   Leonard systems of type $\mathrm{II}$.

## Main declarations

- `typeIIParamArray`, `typeIIParamArray_theta_sub`, `typeIIParamArray_thetaStar_sub`,
  `isAdmissible_and_hasParamArrayType_typeII`,
  `existsUnique_typeIIParamArray_of_hasParamArrayType`.
- `IsTypeIIBasicSeq`, `IsTypeIIBasicSeq.eq`, `exists_isTypeIIBasicSeq`,
  `IsTypeIIBasicSeq.star_eq_of_thetaStar_eq`, `IsTypeIIBasicSeq.exists_of_thetaStar_eq`,
  `typeIIParamArray_injective_and_ne_zero_iff`, `isAdmissible_typeIIParamArray_iff`.
- `IsLeonardSysTypeIIBasicSeq`, `IsLeonardSysTypeIIBasicSeq.down`,
  `IsLeonardSysTypeIIBasicSeq.ddown`, `IsLeonardSysTypeIIBasicSeq.bondPartner`,
  `IsLeonardSysTypeIIBasicSeq.affine`, `IsLeonardSysTypeIIBasicSeq.affine_sub_delta`,
  `IsTypeIIReduced`, `IsLeonardSysTypeIIBasicSeq.isTypeIIReduced_iff`.
- `IsTypeIIBasicSeq.invVal_eq`, `IsLeonardSysTypeIIBasicSeq.invVal_eq`,
  `satisfiesRSTEquation_typeII`, `isOmegaCompatible_iff_invVal_and_endpoints_typeII`,
  `isOmegaCompatible_iff_invVal_and_interA_endpoints_typeII`.

## Source correspondence

- `main.tex` (`arXiv:2112.13326v1`), Section 19
  (`\label{sec:parraytype2}`, lines 4139–4336):
  - `\eqref{eq:type2th}`–`\eqref{eq:type2phi}` & `\label{lem:type2param}` (lines 4147–4190):
    `typeIIParamArray`, `typeIIParamArray_def`, `typeIIParamArray_theta`,
    `typeIIParamArray_thetaStar`, `typeIIParamArray_varphi`, `typeIIParamArray_phi`,
    `isAdmissible_and_hasParamArrayType_typeII`,
    `existsUnique_typeIIParamArray_of_hasParamArrayType`.
  - `\label{def:type2pseq}` (lines 4192–4200): `IsTypeIIBasicSeq`, `isTypeIIBasicSeq_def`,
    `IsTypeIIBasicSeq.eq`, `exists_isTypeIIBasicSeq`, `existsUnique_isTypeIIBasicSeq`,
    `IsTypeIIBasicSeq.star_eq_of_thetaStar_eq`, `IsTypeIIBasicSeq.exists_of_thetaStar_eq`.
  - `\label{lem:type2condpre}` (lines 4203–4216): `typeIIParamArray_theta_sub`,
    `typeIIParamArray_thetaStar_sub`, `typeIIParamArray_theta_and_thetaStar_sub`.
  - `\label{lem:type2cond}` (lines 4219–4242): `typeIIParamArray_injective_and_ne_zero_iff`,
    `isAdmissible_typeIIParamArray_iff`, `IsTypeIIBasicSeq.ringChar_eq_zero_or_lt`,
    `IsTypeIIBasicSeq.mu_ne_mul`, `IsTypeIIBasicSeq.mustar_ne_mul`,
    `IsTypeIIBasicSeq.tau_ne_first`, `IsTypeIIBasicSeq.tau_ne_second`.
  - `\label{def:type2pseqLS}` (lines 4251–4255): `IsLeonardSysTypeIIBasicSeq`,
    `isLeonardSysTypeIIBasicSeq_def`, `IsLeonardSysTypeIIBasicSeq.eq`,
    `exists_isLeonardSysTypeIIBasicSeq`, `IsLeonardSysTypeIIBasicSeq.exists_of_thetaStar_eq`.
  - `\label{lem:type2paramDown}` (lines 4263–4284): `typeIIParamArray_down`,
    `typeIIParamArray_ddown`, `typeIIParamArray_dual`, `IsLeonardSysTypeIIBasicSeq.down`,
    `IsLeonardSysTypeIIBasicSeq.ddown`, `IsLeonardSysTypeIIBasicSeq.bondPartner`.
  - `\label{lem:type2affine}` (lines 4286–4302): `typeIIParamArray_affine`,
    `IsLeonardSysTypeIIBasicSeq.affine`.
  - `\label{cor:type2affine}` (lines 4304–4312): `IsLeonardSysTypeIIBasicSeq.affine_sub_delta`.
  - `\label{def:type2reduced}` (lines 4314–4318): `IsTypeIIReduced`, `isTypeIIReduced_def`,
    `IsLeonardSysTypeIIBasicSeq.isTypeIIReduced_iff`,
    `IsLeonardSysTypeIIBasicSeq.isTypeIIReduced_affine_sub_delta`.
  - `\label{lem:type2kappa}` (lines 4320–4328): `IsTypeIIBasicSeq.invVal_eq`,
    `IsLeonardSysTypeIIBasicSeq.invVal_eq`.
  - Proof of Proposition 14.1 (`\label{prop:RST}`, type II) and Theorem 14.3
    (`\label{thm:kappamain}`, type II) (lines 4330–4335): `satisfiesRSTEquation_typeII`,
    `isOmegaCompatible_iff_invVal_and_endpoints_typeII`,
    `isOmegaCompatible_iff_invVal_and_interA_endpoints_typeII`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_13326

open Finset Matrix Module.End

private lemma two_ne_zero_of_ringChar_ne_two {F : Type*} [Field F] (hc : ringChar F ≠ 2) :
    (2 : F) ≠ 0 := fun h20 ↦ by
  have hdiv : ringChar F ∣ 2 := (ringChar.spec F 2).mp (by simpa [Nat.cast_ofNat] using h20)
  rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | hzero
  · exact hc ((Nat.dvd_prime Nat.prime_two).mp hdiv |>.resolve_left hp.ne_one)
  · rw [hzero] at hdiv; exact absurd (zero_dvd_iff.mp hdiv) (by decide)

private lemma natCast_ne_zero_of_char_zero_or_gt {F : Type*} [Field F] {n i : ℕ}
    (hc : ringChar F = 0 ∨ n < ringChar F) (hi1 : 1 ≤ i) (hi2 : i ≤ n) :
    (i : F) ≠ 0 := fun hi0 ↦ by
  have hdiv : ringChar F ∣ i := (ringChar.spec F i).mp hi0
  rcases hc with hzero | hlt
  · rw [hzero, zero_dvd_iff] at hdiv; omega
  · have := Nat.le_of_dvd (by omega) hdiv; omega

private lemma fin_rev_natCast {F : Type*} [CommRing F] {d : ℕ} (i : Fin (d + 1)) :
    (((Fin.rev i : Fin (d + 1)) : ℕ) : F) = (d : F) - ((i : ℕ) : F) := by
  have h : (Fin.rev i : ℕ) + (i : ℕ) = d := by simp [Fin.rev]; omega
  have hF := congrArg (Nat.cast (R := F)) h
  push_cast at hF
  linear_combination hF

private lemma fin_rev_val_cast {F : Type*} [CommRing F] {d : ℕ} (k : Fin d) :
    ((Fin.rev k : ℕ) : F) = (d : F) - (((k : ℕ) : F) + 1) := by
  have h : (Fin.rev k : ℕ) + ((k : ℕ) + 1) = d := by simp [Fin.rev]
  have hF := congrArg (Nat.cast (R := F)) h
  push_cast at hF
  linear_combination hF

section TypeIIParamArray

variable {F : Type*} [Field F] {d : ℕ}

/-- Explicit candidate parameter array of type $\mathrm{II}$ of diameter $d$ over $F$ associated
with a seven-tuple $(\delta, \mu, h, \delta^*, \mu^*, h^*, \tau) \in F^7$. -/
noncomputable def typeIIParamArray {d : ℕ} (δ μ h δstar μstar hstar τ : F) :
    ParamArray F d where
  theta i := δ + μ * (((i : ℕ) : F) - (d : F) / 2) +
    h * ((i : ℕ) : F) * ((d : F) - ((i : ℕ) : F))
  thetaStar i := δstar + μstar * (((i : ℕ) : F) - (d : F) / 2) +
    hstar * ((i : ℕ) : F) * ((d : F) - ((i : ℕ) : F))
  varphi k :=
    let i : F := (k : ℕ) + 1
    i * ((d : F) - i + 1) *
      (τ - μ * μstar / 2 + (h * μstar + μ * hstar) * (i - ((d : F) + 1) / 2) +
        h * hstar * (i - 1) * ((d : F) - i))
  phi k :=
    let i : F := (k : ℕ) + 1
    i * ((d : F) - i + 1) *
      (τ + μ * μstar / 2 + (h * μstar - μ * hstar) * (i - ((d : F) + 1) / 2) +
        h * hstar * (i - 1) * ((d : F) - i))

/-- Definitional expansion of `typeIIParamArray`. -/
theorem typeIIParamArray_def {d : ℕ} (δ μ h δstar μstar hstar τ : F) :
    typeIIParamArray (d := d) δ μ h δstar μstar hstar τ =
      { theta := fun i ↦ δ + μ * (((i : ℕ) : F) - (d : F) / 2) +
          h * ((i : ℕ) : F) * ((d : F) - ((i : ℕ) : F))
        thetaStar := fun i ↦ δstar + μstar * (((i : ℕ) : F) - (d : F) / 2) +
          hstar * ((i : ℕ) : F) * ((d : F) - ((i : ℕ) : F))
        varphi := fun k ↦
          let i : F := (k : ℕ) + 1
          i * ((d : F) - i + 1) *
            (τ - μ * μstar / 2 + (h * μstar + μ * hstar) * (i - ((d : F) + 1) / 2) +
              h * hstar * (i - 1) * ((d : F) - i))
        phi := fun k ↦
          let i : F := (k : ℕ) + 1
          i * ((d : F) - i + 1) *
            (τ + μ * μstar / 2 + (h * μstar - μ * hstar) * (i - ((d : F) + 1) / 2) +
              h * hstar * (i - 1) * ((d : F) - i)) } := rfl

/-- Primary eigenvalue formula $\theta_i = \delta + \mu(i - d/2) + h i(d - i)$ for
`typeIIParamArray`. -/
@[simp, grind =]
theorem typeIIParamArray_theta {d : ℕ} (δ μ h δstar μstar hstar τ : F) (i : Fin (d + 1)) :
    (typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).theta i =
      δ + μ * (((i : ℕ) : F) - (d : F) / 2) +
        h * ((i : ℕ) : F) * ((d : F) - ((i : ℕ) : F)) := rfl

/-- Dual eigenvalue formula $\theta^*_i = \delta^* + \mu^*(i - d/2) + h^* i(d - i)$ for
`typeIIParamArray`. -/
@[simp, grind =]
theorem typeIIParamArray_thetaStar {d : ℕ} (δ μ h δstar μstar hstar τ : F) (i : Fin (d + 1)) :
    (typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).thetaStar i =
      δstar + μstar * (((i : ℕ) : F) - (d : F) / 2) +
        hstar * ((i : ℕ) : F) * ((d : F) - ((i : ℕ) : F)) := rfl

/-- First split-sequence formula $\varphi_i$ (`i = (k : ℕ) + 1`) for `typeIIParamArray`. -/
@[simp, grind =]
theorem typeIIParamArray_varphi {d : ℕ} (δ μ h δstar μstar hstar τ : F) (k : Fin d) :
    (typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).varphi k =
      (((k : ℕ) : F) + 1) * ((d : F) - (((k : ℕ) : F) + 1) + 1) *
        (τ - μ * μstar / 2 +
          (h * μstar + μ * hstar) * ((((k : ℕ) : F) + 1) - ((d : F) + 1) / 2) +
          h * hstar * ((k : ℕ) : F) * ((d : F) - (((k : ℕ) : F) + 1))) := by
  simp only [typeIIParamArray]; ring

/-- Second split-sequence formula $\phi_i$ (`i = (k : ℕ) + 1`) for `typeIIParamArray`. -/
@[simp, grind =]
theorem typeIIParamArray_phi {d : ℕ} (δ μ h δstar μstar hstar τ : F) (k : Fin d) :
    (typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).phi k =
      (((k : ℕ) : F) + 1) * ((d : F) - (((k : ℕ) : F) + 1) + 1) *
        (τ + μ * μstar / 2 +
          (h * μstar - μ * hstar) * ((((k : ℕ) : F) + 1) - ((d : F) + 1) / 2) +
          h * hstar * ((k : ℕ) : F) * ((d : F) - (((k : ℕ) : F) + 1))) := by
  simp only [typeIIParamArray]; ring

/-- Pairwise primary eigenvalue difference
$\theta_i - \theta_j = (i - j)(\mu + h(d - i - j))$ for `typeIIParamArray`. -/
theorem typeIIParamArray_theta_sub {d : ℕ} (δ μ h δstar μstar hstar τ : F)
    (i j : Fin (d + 1)) :
    (typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).theta i -
        (typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).theta j =
      (((i : ℕ) : F) - ((j : ℕ) : F)) *
        (μ + h * ((d : F) - ((i : ℕ) : F) - ((j : ℕ) : F))) := by
  simp only [typeIIParamArray_theta]; ring

/-- Pairwise dual eigenvalue difference
$\theta^*_i - \theta^*_j = (i - j)(\mu^* + h^*(d - i - j))$ for `typeIIParamArray`. -/
theorem typeIIParamArray_thetaStar_sub {d : ℕ} (δ μ h δstar μstar hstar τ : F)
    (i j : Fin (d + 1)) :
    (typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).thetaStar i -
        (typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).thetaStar j =
      (((i : ℕ) : F) - ((j : ℕ) : F)) *
        (μstar + hstar * ((d : F) - ((i : ℕ) : F) - ((j : ℕ) : F))) := by
  simp only [typeIIParamArray_thetaStar]; ring

/-- Combined primary and dual eigenvalue difference formulas for `typeIIParamArray`. -/
theorem typeIIParamArray_theta_and_thetaStar_sub {d : ℕ} (δ μ h δstar μstar hstar τ : F)
    (i j : Fin (d + 1)) :
    (typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).theta i -
        (typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).theta j =
      (((i : ℕ) : F) - ((j : ℕ) : F)) *
        (μ + h * ((d : F) - ((i : ℕ) : F) - ((j : ℕ) : F))) ∧
    (typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).thetaStar i -
        (typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).thetaStar j =
      (((i : ℕ) : F) - ((j : ℕ) : F)) *
        (μstar + hstar * ((d : F) - ((i : ℕ) : F) - ((j : ℕ) : F))) :=
  ⟨typeIIParamArray_theta_sub δ μ h δstar μstar hstar τ i j,
    typeIIParamArray_thetaStar_sub δ μ h δstar μstar hstar τ i j⟩

private lemma typeIIParamArray_theta_sub_rev {d : ℕ} (δ μ h δstar μstar hstar τ : F)
    (l : Fin (d + 1)) :
    (typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).theta l -
        (typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).theta (Fin.rev l) =
      μ * (2 * ((l : ℕ) : F) - (d : F)) := by
  rw [typeIIParamArray_theta_sub, fin_rev_natCast]
  ring

private lemma typeIIParamArray_symSum {d : ℕ} (δ μ h δstar μstar hstar τ : F)
    (hθ0 : (typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).theta 0 ≠
      (typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).theta (Fin.last d))
    {m : ℕ} (hm : m ≤ d + 1) :
    (typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).symSum m =
      (m : F) * ((d : F) + 1 - (m : F)) / (d : F) := by
  let P := typeIIParamArray (d := d) δ μ h δstar μstar hstar τ
  have h0d : P.theta 0 - P.theta (Fin.last d) = -(μ * (d : F)) := by
    have h := typeIIParamArray_theta_sub_rev (d := d) δ μ h δstar μstar hstar τ 0
    rw [show Fin.rev (0 : Fin (d + 1)) = Fin.last d from Fin.ext (by simp),
      Fin.val_zero, Nat.cast_zero] at h
    linear_combination h
  have hne : -(μ * (d : F)) ≠ 0 := h0d ▸ sub_ne_zero.mpr hθ0
  have hμd : μ * (d : F) ≠ 0 := neg_ne_zero.mp hne
  have hμ : μ ≠ 0 := left_ne_zero_of_mul hμd
  have hdF : (d : F) ≠ 0 := right_ne_zero_of_mul hμd
  have hterm : ∀ l : Fin (d + 1),
      (P.theta l - P.theta (Fin.rev l)) / (P.theta 0 - P.theta (Fin.last d)) =
        ((d : F) - 2 * ((l : ℕ) : F)) / (d : F) := fun l ↦ by
    rw [show P.theta l - P.theta (Fin.rev l) = μ * (2 * ((l : ℕ) : F) - (d : F)) from
      typeIIParamArray_theta_sub_rev δ μ h δstar μstar hstar τ l, h0d]
    field_simp
    ring
  induction m with
  | zero =>
    rw [ParamArray.symSum_zero, Nat.cast_zero, zero_mul, zero_div]
  | succ m ih =>
    have hfilt :
        univ.filter (fun l : Fin (d + 1) ↦ (l : ℕ) < m + 1) =
          insert ⟨m, hm⟩ (univ.filter (fun l : Fin (d + 1) ↦ (l : ℕ) < m)) := by
      ext l
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      omega
    have hmem : (⟨m, hm⟩ : Fin (d + 1)) ∉ univ.filter (fun l : Fin (d + 1) ↦ (l : ℕ) < m) := by
      simp
    change ∑ l ∈ univ.filter (fun l : Fin (d + 1) ↦ (l : ℕ) < m + 1),
        (P.theta l - P.theta (Fin.rev l)) / (P.theta 0 - P.theta (Fin.last d)) = _
    rw [hfilt, Finset.sum_insert hmem, ← ParamArray.symSum_def, ih (by omega), hterm ⟨m, hm⟩]
    push_cast
    field_simp
    ring

private lemma typeIIParamArray_cond_iii_iv {d : ℕ} (hc : ringChar F ≠ 2)
    (δ μ h δstar μstar hstar τ : F)
    (hθ0 : (typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).theta 0 ≠
      (typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).theta (Fin.last d)) :
    (∀ (hd : 1 ≤ d) (k : Fin d),
      (typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).varphi k =
        (typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).phi ⟨0, hd⟩ *
          (typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).symSum ((k : ℕ) + 1) +
        ((typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).thetaStar k.succ -
          (typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).thetaStar 0) *
          ((typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).theta k.castSucc -
            (typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).theta (Fin.last d))) ∧
    (∀ (hd : 1 ≤ d) (k : Fin d),
      (typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).phi k =
        (typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).varphi ⟨0, hd⟩ *
          (typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).symSum ((k : ℕ) + 1) +
        ((typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).thetaStar k.succ -
          (typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).thetaStar 0) *
          ((typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).theta (Fin.rev k.castSucc) -
            (typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).theta 0)) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hc
  have hdF : (d : F) ≠ 0 := by
    have h0d := typeIIParamArray_theta_sub_rev (d := d) δ μ h δstar μstar hstar τ 0
    rw [show Fin.rev (0 : Fin (d + 1)) = Fin.last d from Fin.ext (by simp),
      Fin.val_zero, Nat.cast_zero] at h0d
    exact fun hd0 ↦ hθ0 (sub_eq_zero.mp (by rw [h0d, hd0]; ring))
  constructor <;> intro hd k
  · rw [typeIIParamArray_symSum δ μ h δstar μstar hstar τ hθ0 (by omega),
      typeIIParamArray_thetaStar_sub, typeIIParamArray_theta_sub,
      typeIIParamArray_varphi, typeIIParamArray_phi]
    simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last, Nat.cast_zero,
      Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  · rw [typeIIParamArray_symSum δ μ h δstar μstar hstar τ hθ0 (by omega),
      typeIIParamArray_thetaStar_sub, typeIIParamArray_theta_sub, fin_rev_natCast,
      typeIIParamArray_phi, typeIIParamArray_varphi]
    simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Nat.cast_zero,
      Nat.cast_add, Nat.cast_one]
    field_simp
    ring

/-- Forward direction of the type-$\mathrm{II}$ parametrization: for $d \ge 3$ and
$\mathrm{char}(F) \neq 2$, if `P := typeIIParamArray δ μ h δstar μstar hstar τ` has injective
$\theta, \theta^*$ and nonvanishing $\varphi, \phi$, then $P$ is an admissible parameter array of
type $\mathrm{II}$ with fundamental constant $\beta = 2$. -/
theorem isAdmissible_and_hasParamArrayType_typeII (hd : 3 ≤ d) (hc : ringChar F ≠ 2)
    (δ μ h δstar μstar hstar τ : F)
    (hθ : Function.Injective (typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).theta)
    (hθs : Function.Injective (typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).thetaStar)
    (hφ : ∀ k : Fin d, (typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).varphi k ≠ 0)
    (hϕ : ∀ k : Fin d, (typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).phi k ≠ 0) :
    (typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).IsAdmissible ∧
      HasParamArrayType (typeIIParamArray (d := d) δ μ h δstar μstar hstar τ) .typeII ∧
      (typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).fundConst hd = 2 := by
  let P := typeIIParamArray (d := d) δ μ h δstar μstar hstar τ
  have hθ0 : P.theta 0 ≠ P.theta (Fin.last d) :=
    hθ.ne (Fin.ne_of_val_ne (by simp; omega))
  rcases typeIIParamArray_cond_iii_iv hc δ μ h δstar μstar hstar τ hθ0 with ⟨h_iii, h_iv⟩
  have hrat_θ : ∀ r (hr : r + 3 ≤ d),
      (P.theta ⟨r, by omega⟩ - P.theta ⟨r + 3, by omega⟩) /
        (P.theta ⟨r + 1, by omega⟩ - P.theta ⟨r + 2, by omega⟩) = (2 : F) + 1 := fun r hr ↦ by
    have hden : P.theta ⟨r + 1, by omega⟩ - P.theta ⟨r + 2, by omega⟩ ≠ 0 :=
      sub_ne_zero.mpr (hθ.ne (Fin.ne_of_val_ne (by simp)))
    have hnum_eq : P.theta ⟨r, by omega⟩ - P.theta ⟨r + 3, by omega⟩ =
        ((2 : F) + 1) * (P.theta ⟨r + 1, by omega⟩ - P.theta ⟨r + 2, by omega⟩) := by
      change (typeIIParamArray δ μ h δstar μstar hstar τ).theta ⟨r, by omega⟩ -
          (typeIIParamArray δ μ h δstar μstar hstar τ).theta ⟨r + 3, by omega⟩ =
        ((2 : F) + 1) *
          ((typeIIParamArray δ μ h δstar μstar hstar τ).theta ⟨r + 1, by omega⟩ -
            (typeIIParamArray δ μ h δstar μstar hstar τ).theta ⟨r + 2, by omega⟩)
      rw [typeIIParamArray_theta_sub, typeIIParamArray_theta_sub]
      push_cast; ring
    rw [hnum_eq, mul_div_cancel_right₀ _ hden]
  have hrat_θs : ∀ r (hr : r + 3 ≤ d),
      (P.thetaStar ⟨r, by omega⟩ - P.thetaStar ⟨r + 3, by omega⟩) /
        (P.thetaStar ⟨r + 1, by omega⟩ - P.thetaStar ⟨r + 2, by omega⟩) = (2 : F) + 1 :=
    fun r hr ↦ by
      have hden : P.thetaStar ⟨r + 1, by omega⟩ - P.thetaStar ⟨r + 2, by omega⟩ ≠ 0 :=
        sub_ne_zero.mpr (hθs.ne (Fin.ne_of_val_ne (by simp)))
      have hnum_eq : P.thetaStar ⟨r, by omega⟩ - P.thetaStar ⟨r + 3, by omega⟩ =
          ((2 : F) + 1) * (P.thetaStar ⟨r + 1, by omega⟩ - P.thetaStar ⟨r + 2, by omega⟩) := by
        change (typeIIParamArray δ μ h δstar μstar hstar τ).thetaStar ⟨r, by omega⟩ -
            (typeIIParamArray δ μ h δstar μstar hstar τ).thetaStar ⟨r + 3, by omega⟩ =
          ((2 : F) + 1) *
            ((typeIIParamArray δ μ h δstar μstar hstar τ).thetaStar ⟨r + 1, by omega⟩ -
              (typeIIParamArray δ μ h δstar μstar hstar τ).thetaStar ⟨r + 2, by omega⟩)
        rw [typeIIParamArray_thetaStar_sub, typeIIParamArray_thetaStar_sub]
        push_cast; ring
      rw [hnum_eq, mul_div_cancel_right₀ _ hden]
  have hAdm : P.IsAdmissible := ⟨⟨hθ, hθs⟩, ⟨hφ, hϕ⟩, h_iii, h_iv, ⟨2, hrat_θ, hrat_θs⟩⟩
  have hβ : P.fundConst hd = 2 := by
    rw [ParamArray.fundConst_def, hrat_θ 0 (by omega)]; ring
  exact ⟨hAdm, ⟨hd, hβ, hc⟩, hβ⟩

private lemma theta_eq_typeII_of_fundConst_eq_two {P : ParamArray F d} (hP : P.IsAdmissible)
    (hd : 3 ≤ d) (hβ : P.fundConst hd = 2) (hc : ringChar F ≠ 2) :
    let h := -(P.theta 0 - 2 * P.theta ⟨1, by omega⟩ + P.theta ⟨2, by omega⟩) / 2
    let μ := P.theta ⟨1, by omega⟩ - P.theta 0 - h * ((d : F) - 1)
    let δ := P.theta 0 + μ * ((d : F) / 2)
    ∀ i : Fin (d + 1),
      P.theta i = δ + μ * (((i : ℕ) : F) - (d : F) / 2) +
        h * ((i : ℕ) : F) * ((d : F) - ((i : ℕ) : F)) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hc
  intro h μ δ
  suffices ∀ r : ℕ, (hr : r ≤ d) →
      P.theta ⟨r, by omega⟩ =
        δ + μ * ((r : F) - (d : F) / 2) + h * (r : F) * ((d : F) - (r : F)) by
    intro i; exact this (i : ℕ) (Nat.le_of_lt_succ i.isLt)
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro hr
    match r with
    | 0 =>
      change P.theta 0 = _
      dsimp only [δ]
      ring
    | 1 =>
      dsimp only [δ, μ]
      push_cast; ring
    | r + 2 =>
      have hrec := hP.isBetaGammaRecurrent_theta hd r (by omega)
      rw [hβ, ParamArray.gamma_def, hβ,
        show (⟨0, by omega⟩ : Fin (d + 1)) = 0 from rfl] at hrec
      have ih0 := ih r (by omega) (by omega)
      have ih1 := ih (r + 1) (by omega) (by omega)
      have h2h : 2 * h = -(P.theta 0 - 2 * P.theta ⟨1, by omega⟩ + P.theta ⟨2, by omega⟩) :=
        mul_div_cancel₀ _ h2
      push_cast at ih1 ⊢
      linear_combination hrec + h2h + 2 * ih1 - ih0

private lemma typeII_theta_params_unique (hd : 3 ≤ d) (hc : ringChar F ≠ 2)
    {δ₁ μ₁ h₁ δ₂ μ₂ h₂ : F}
    (hEq : ∀ i : Fin (d + 1),
      δ₁ + μ₁ * (((i : ℕ) : F) - (d : F) / 2) +
          h₁ * ((i : ℕ) : F) * ((d : F) - ((i : ℕ) : F)) =
        δ₂ + μ₂ * (((i : ℕ) : F) - (d : F) / 2) +
          h₂ * ((i : ℕ) : F) * ((d : F) - ((i : ℕ) : F))) :
    δ₁ = δ₂ ∧ μ₁ = μ₂ ∧ h₁ = h₂ := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hc
  have e0 := hEq 0
  have e1 := hEq ⟨1, by omega⟩
  have e2 := hEq ⟨2, by omega⟩
  simp only [Fin.val_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at e0 e1 e2
  have hh : h₁ = h₂ := mul_left_cancel₀ h2 (by linear_combination 2 * e1 - e0 - e2)
  subst hh
  have hμ : μ₁ = μ₂ := by linear_combination e1 - e0
  subst hμ
  exact ⟨by linear_combination e0, rfl, rfl⟩

/-- Converse and uniqueness of the type-$\mathrm{II}$ parametrization: every admissible parameter
array $P$ of type $\mathrm{II}$ over $F$ is represented by a unique seven-tuple
$(\delta, \mu, h, \delta^*, \mu^*, h^*, \tau) \in F^7$ via `typeIIParamArray`. -/
theorem existsUnique_typeIIParamArray_of_hasParamArrayType {P : ParamArray F d}
    (hP : P.IsAdmissible) (hT : HasParamArrayType P .typeII) :
    ∃! s : F × F × F × F × F × F × F,
      P = typeIIParamArray s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1
        s.2.2.2.2.2.2 := by
  have hc_bound := ringChar_eq_zero_or_lt_of_typeII hP hT
  rcases hT with ⟨hd, hβ, hc⟩
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hc
  have hdF : (d : F) ≠ 0 := natCast_ne_zero_of_char_zero_or_gt hc_bound (by omega) le_rfl
  let h := -(P.theta 0 - 2 * P.theta ⟨1, by omega⟩ + P.theta ⟨2, by omega⟩) / 2
  let μ := P.theta ⟨1, by omega⟩ - P.theta 0 - h * ((d : F) - 1)
  let δ := P.theta 0 + μ * ((d : F) / 2)
  have hPdual_β : P.dual.fundConst hd = 2 := (hP.dual_fundConst hd).trans hβ
  let hstar := -(P.thetaStar 0 - 2 * P.thetaStar ⟨1, by omega⟩ + P.thetaStar ⟨2, by omega⟩) / 2
  let μstar := P.thetaStar ⟨1, by omega⟩ - P.thetaStar 0 - hstar * ((d : F) - 1)
  let δstar := P.thetaStar 0 + μstar * ((d : F) / 2)
  let τ := P.varphi ⟨0, by omega⟩ / (d : F) + μ * μstar / 2 -
    (h * μstar + μ * hstar) * (1 - ((d : F) + 1) / 2)
  let Q := typeIIParamArray (d := d) δ μ h δstar μstar hstar τ
  have hθ_eq : P.theta = Q.theta := funext (theta_eq_typeII_of_fundConst_eq_two hP hd hβ hc)
  have hθs_eq : P.thetaStar = Q.thetaStar :=
    funext (theta_eq_typeII_of_fundConst_eq_two hP.dual hd hPdual_β hc)
  have hφ0_eq : P.varphi ⟨0, by omega⟩ = Q.varphi ⟨0, by omega⟩ := by
    dsimp only [Q, τ]
    rw [typeIIParamArray_varphi]
    simp only [Nat.cast_zero, zero_add]
    field_simp
    ring
  have hQθ0 : Q.theta 0 ≠ Q.theta (Fin.last d) := by
    rw [← hθ_eq]; exact hP.1.1.ne (Fin.ne_of_val_ne (by simp; omega))
  rcases typeIIParamArray_cond_iii_iv hc δ μ h δstar μstar hstar τ hQθ0 with ⟨hQ_iii, hQ_iv⟩
  have hPQ : P = Q := ParamArray.eq_of_varphi_zero_eq (by omega)
    (hP.2.2.1 (by omega)) (hP.2.2.2.1 (by omega))
    (hQ_iii (by omega)) (hQ_iv (by omega)) hθ_eq hθs_eq hφ0_eq
  refine ⟨(δ, μ, h, δstar, μstar, hstar, τ), hPQ, ?_⟩
  rintro ⟨δ', μ', h', δstar', μstar', hstar', τ'⟩ hPQ'
  have hQQ' : typeIIParamArray (d := d) δ' μ' h' δstar' μstar' hstar' τ' = Q :=
    hPQ'.symm.trans hPQ
  rcases typeII_theta_params_unique hd hc (fun i ↦ by
      simpa [Q] using congr_fun (congrArg ParamArray.theta hQQ') i) with ⟨rfl, rfl, rfl⟩
  rcases typeII_theta_params_unique hd hc (fun i ↦ by
      simpa [Q] using congr_fun (congrArg ParamArray.thetaStar hQQ') i) with ⟨rfl, rfl, rfl⟩
  have hφ0' := congr_fun (congrArg ParamArray.varphi hQQ') ⟨0, by omega⟩
  simp only [Q, typeIIParamArray_varphi, Nat.cast_zero, zero_add] at hφ0'
  have hτ : τ' = τ := by
    have hsub : (d : F) * (τ' - τ) = 0 := by linear_combination hφ0'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hdF)
  subst hτ
  rfl

end TypeIIParamArray

section BasicSequenceAndConditions

variable {F : Type*} [Field F] {V V' : Type*} [AddCommGroup V] [Module F V]
  [AddCommGroup V'] [Module F V'] {d : ℕ}

/-- Predicate stating that $(\delta, \mu, h, \delta^*, \mu^*, h^*, \tau)$ is the
type-$\mathrm{II}$ basic sequence of an admissible parameter array $P$ of diameter $d \ge 3$ over
a field $F$ with $\mathrm{char}(F) \neq 2$. -/
def IsTypeIIBasicSeq {d : ℕ} (P : ParamArray F d) (δ μ h δstar μstar hstar τ : F) : Prop :=
  3 ≤ d ∧ ringChar F ≠ 2 ∧ P.IsAdmissible ∧ P = typeIIParamArray δ μ h δstar μstar hstar τ

/-- Definitional expansion of `IsTypeIIBasicSeq`. -/
theorem isTypeIIBasicSeq_def {d : ℕ} (P : ParamArray F d) (δ μ h δstar μstar hstar τ : F) :
    IsTypeIIBasicSeq P δ μ h δstar μstar hstar τ ↔
      3 ≤ d ∧ ringChar F ≠ 2 ∧ P.IsAdmissible ∧
        P = typeIIParamArray δ μ h δstar μstar hstar τ := Iff.rfl

/-- Diameter bound $3 \le d$ from `IsTypeIIBasicSeq`. -/
theorem IsTypeIIBasicSeq.three_le {P : ParamArray F d} {δ μ h δstar μstar hstar τ : F}
    (hB : IsTypeIIBasicSeq P δ μ h δstar μstar hstar τ) : 3 ≤ d := hB.1

/-- Positive diameter $1 \le d$ from `IsTypeIIBasicSeq`. -/
theorem IsTypeIIBasicSeq.one_le {P : ParamArray F d} {δ μ h δstar μstar hstar τ : F}
    (hB : IsTypeIIBasicSeq P δ μ h δstar μstar hstar τ) : 1 ≤ d := by
  have := hB.three_le; omega

/-- Characteristic condition `ringChar F ≠ 2` from `IsTypeIIBasicSeq`. -/
theorem IsTypeIIBasicSeq.ringChar_ne_two {P : ParamArray F d} {δ μ h δstar μstar hstar τ : F}
    (hB : IsTypeIIBasicSeq P δ μ h δstar μstar hstar τ) : ringChar F ≠ 2 := hB.2.1

/-- Admissibility projection from `IsTypeIIBasicSeq`. -/
theorem IsTypeIIBasicSeq.isAdmissible {P : ParamArray F d} {δ μ h δstar μstar hstar τ : F}
    (hB : IsTypeIIBasicSeq P δ μ h δstar μstar hstar τ) : P.IsAdmissible := hB.2.2.1

/-- Parametrization equation `P = typeIIParamArray ...` from `IsTypeIIBasicSeq`. -/
theorem IsTypeIIBasicSeq.paramArray_eq {P : ParamArray F d} {δ μ h δstar μstar hstar τ : F}
    (hB : IsTypeIIBasicSeq P δ μ h δstar μstar hstar τ) :
    P = typeIIParamArray δ μ h δstar μstar hstar τ := hB.2.2.2

/-- Every parameter array admitting a type-$\mathrm{II}$ basic sequence has type $\mathrm{II}$. -/
theorem IsTypeIIBasicSeq.hasParamArrayType {P : ParamArray F d} {δ μ h δstar μstar hstar τ : F}
    (hB : IsTypeIIBasicSeq P δ μ h δstar μstar hstar τ) :
    HasParamArrayType P .typeII := by
  rcases hB with ⟨hd, hc, hP, rfl⟩
  exact (isAdmissible_and_hasParamArrayType_typeII hd hc δ μ h δstar μstar hstar τ
    hP.1.1 hP.1.2 hP.2.1.1 hP.2.1.2).2.1

/-- Every parameter array admitting a type-$\mathrm{II}$ basic sequence has $\beta = 2$. -/
theorem IsTypeIIBasicSeq.fundConst_eq {P : ParamArray F d} {δ μ h δstar μstar hstar τ : F}
    (hB : IsTypeIIBasicSeq P δ μ h δstar μstar hstar τ) (hd : 3 ≤ d) :
    P.fundConst hd = 2 := by
  rcases hB.hasParamArrayType with ⟨_, hβ, _⟩
  exact hβ

/-- Primary eigenvalue evaluation under `IsTypeIIBasicSeq`. -/
theorem IsTypeIIBasicSeq.theta_eq {P : ParamArray F d} {δ μ h δstar μstar hstar τ : F}
    (hB : IsTypeIIBasicSeq P δ μ h δstar μstar hstar τ) (i : Fin (d + 1)) :
    P.theta i = δ + μ * (((i : ℕ) : F) - (d : F) / 2) +
      h * ((i : ℕ) : F) * ((d : F) - ((i : ℕ) : F)) := by
  rw [hB.paramArray_eq, typeIIParamArray_theta]

/-- Dual eigenvalue evaluation under `IsTypeIIBasicSeq`. -/
theorem IsTypeIIBasicSeq.thetaStar_eq {P : ParamArray F d} {δ μ h δstar μstar hstar τ : F}
    (hB : IsTypeIIBasicSeq P δ μ h δstar μstar hstar τ) (i : Fin (d + 1)) :
    P.thetaStar i = δstar + μstar * (((i : ℕ) : F) - (d : F) / 2) +
      hstar * ((i : ℕ) : F) * ((d : F) - ((i : ℕ) : F)) := by
  rw [hB.paramArray_eq, typeIIParamArray_thetaStar]

/-- First split-sequence evaluation under `IsTypeIIBasicSeq`. -/
theorem IsTypeIIBasicSeq.varphi_eq {P : ParamArray F d} {δ μ h δstar μstar hstar τ : F}
    (hB : IsTypeIIBasicSeq P δ μ h δstar μstar hstar τ) (k : Fin d) :
    P.varphi k =
      (((k : ℕ) : F) + 1) * ((d : F) - (((k : ℕ) : F) + 1) + 1) *
        (τ - μ * μstar / 2 +
          (h * μstar + μ * hstar) * ((((k : ℕ) : F) + 1) - ((d : F) + 1) / 2) +
          h * hstar * ((k : ℕ) : F) * ((d : F) - (((k : ℕ) : F) + 1))) := by
  rw [hB.paramArray_eq, typeIIParamArray_varphi]

/-- Second split-sequence evaluation under `IsTypeIIBasicSeq`. -/
theorem IsTypeIIBasicSeq.phi_eq {P : ParamArray F d} {δ μ h δstar μstar hstar τ : F}
    (hB : IsTypeIIBasicSeq P δ μ h δstar μstar hstar τ) (k : Fin d) :
    P.phi k =
      (((k : ℕ) : F) + 1) * ((d : F) - (((k : ℕ) : F) + 1) + 1) *
        (τ + μ * μstar / 2 +
          (h * μstar - μ * hstar) * ((((k : ℕ) : F) + 1) - ((d : F) + 1) / 2) +
          h * hstar * ((k : ℕ) : F) * ((d : F) - (((k : ℕ) : F) + 1))) := by
  rw [hB.paramArray_eq, typeIIParamArray_phi]

/-- Uniqueness of the type-$\mathrm{II}$ basic sequence of a parameter array $P$. -/
theorem IsTypeIIBasicSeq.eq {P : ParamArray F d}
    {δ₁ μ₁ h₁ δstar₁ μstar₁ hstar₁ τ₁ δ₂ μ₂ h₂ δstar₂ μstar₂ hstar₂ τ₂ : F}
    (hB₁ : IsTypeIIBasicSeq P δ₁ μ₁ h₁ δstar₁ μstar₁ hstar₁ τ₁)
    (hB₂ : IsTypeIIBasicSeq P δ₂ μ₂ h₂ δstar₂ μstar₂ hstar₂ τ₂) :
    δ₁ = δ₂ ∧ μ₁ = μ₂ ∧ h₁ = h₂ ∧ δstar₁ = δstar₂ ∧ μstar₁ = μstar₂ ∧ hstar₁ = hstar₂ ∧
      τ₁ = τ₂ := by
  obtain ⟨s, _, hs_uniq⟩ :=
    existsUnique_typeIIParamArray_of_hasParamArrayType hB₁.isAdmissible hB₁.hasParamArrayType
  have h1 := hs_uniq (δ₁, μ₁, h₁, δstar₁, μstar₁, hstar₁, τ₁) hB₁.paramArray_eq
  have h2 := hs_uniq (δ₂, μ₂, h₂, δstar₂, μstar₂, hstar₂, τ₂) hB₂.paramArray_eq
  have hEq := h1.trans h2.symm
  simp only [Prod.mk.injEq] at hEq
  exact ⟨hEq.1, hEq.2.1, hEq.2.2.1, hEq.2.2.2.1, hEq.2.2.2.2.1, hEq.2.2.2.2.2.1,
    hEq.2.2.2.2.2.2⟩

/-- Existence of a type-$\mathrm{II}$ basic sequence for any admissible parameter array of type
$\mathrm{II}$. -/
theorem exists_isTypeIIBasicSeq {P : ParamArray F d} (hP : P.IsAdmissible)
    (hT : HasParamArrayType P .typeII) :
    ∃ δ μ h δstar μstar hstar τ : F, IsTypeIIBasicSeq P δ μ h δstar μstar hstar τ := by
  obtain ⟨⟨δ, μ, h, δstar, μstar, hstar, τ⟩, hEq, -⟩ :=
    existsUnique_typeIIParamArray_of_hasParamArrayType hP hT
  rcases hT with ⟨hd, _, hc⟩
  exact ⟨δ, μ, h, δstar, μstar, hstar, τ, hd, hc, hP, hEq⟩

/-- Existence and uniqueness of the type-$\mathrm{II}$ basic sequence for an admissible parameter
array of type $\mathrm{II}$. -/
theorem existsUnique_isTypeIIBasicSeq {P : ParamArray F d} (hP : P.IsAdmissible)
    (hT : HasParamArrayType P .typeII) :
    ∃! s : F × F × F × F × F × F × F,
      IsTypeIIBasicSeq P s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2 := by
  obtain ⟨s, hEq, huniq⟩ := existsUnique_typeIIParamArray_of_hasParamArrayType hP hT
  rcases hT with ⟨hd, _, hc⟩
  exact ⟨s, ⟨hd, hc, hP, hEq⟩, fun s' hs' ↦ huniq s' hs'.paramArray_eq⟩

/-- Two parameter arrays with type-$\mathrm{II}$ basic sequences sharing $\theta^*$ have identical
dual basic variables $(\delta^*, \mu^*, h^*)$. -/
theorem IsTypeIIBasicSeq.star_eq_of_thetaStar_eq {P P' : ParamArray F d}
    {δ μ h δstar μstar hstar τ δ' μ' h' δstar' μstar' hstar' τ' : F}
    (hB : IsTypeIIBasicSeq P δ μ h δstar μstar hstar τ)
    (hB' : IsTypeIIBasicSeq P' δ' μ' h' δstar' μstar' hstar' τ')
    (hθs : P'.thetaStar = P.thetaStar) :
    δstar' = δstar ∧ μstar' = μstar ∧ hstar' = hstar :=
  typeII_theta_params_unique hB.three_le hB.ringChar_ne_two fun i ↦ by
    rw [← hB'.thetaStar_eq i, ← hB.thetaStar_eq i, hθs]

/-- If $P$ has type-$\mathrm{II}$ basic sequence $(\delta, \mu, h, \delta^*, \mu^*, h^*, \tau)$
and $P'$ is an admissible parameter array with $\theta'^* = \theta^*$, then $P'$ also has type
$\mathrm{II}$ and admits a basic sequence $(\delta', \mu', h', \delta^*, \mu^*, h^*, \tau')$
sharing $(\delta^*, \mu^*, h^*)$. -/
theorem IsTypeIIBasicSeq.exists_of_thetaStar_eq {P P' : ParamArray F d}
    {δ μ h δstar μstar hstar τ : F}
    (hB : IsTypeIIBasicSeq P δ μ h δstar μstar hstar τ)
    (hP' : P'.IsAdmissible) (hθs : P'.thetaStar = P.thetaStar) :
    HasParamArrayType P' .typeII ∧
      ∃ δ' μ' h' τ' : F, IsTypeIIBasicSeq P' δ' μ' h' δstar μstar hstar τ' := by
  have hT' : HasParamArrayType P' .typeII :=
    (hasParamArrayType_iff_of_thetaStar_eq hB.isAdmissible hP' hθs .typeII).mp
      hB.hasParamArrayType
  obtain ⟨δ', μ', h', δstar', μstar', hstar', τ', hB'⟩ := exists_isTypeIIBasicSeq hP' hT'
  rcases hB.star_eq_of_thetaStar_eq hB' hθs with ⟨rfl, rfl, rfl⟩
  exact ⟨hT', δ', μ', h', τ', hB'⟩

private lemma injective_theta_iff_of_char_bound {d : ℕ}
    (hc_bound : ringChar F = 0 ∨ d < ringChar F) (δ μ h δstar μstar hstar τ : F) :
    Function.Injective (typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).theta ↔
      ∀ m : ℤ, 1 - (d : ℤ) ≤ m → m ≤ (d : ℤ) - 1 → μ ≠ h * (m : F) := by
  let P := typeIIParamArray (d := d) δ μ h δstar μstar hstar τ
  constructor
  · intro hinj m hm1 hm2 hμ
    by_cases hm0 : 0 ≤ m
    · lift m to ℕ using hm0
      have hmd : m + 1 ≤ d := by omega
      let i : Fin (d + 1) := ⟨m, by omega⟩
      let j : Fin (d + 1) := ⟨d, by omega⟩
      have hij : i ≠ j := Fin.ne_of_val_ne (by simp [i, j]; omega)
      apply hinj.ne hij
      apply sub_eq_zero.mp
      change (typeIIParamArray δ μ h δstar μstar hstar τ).theta i -
          (typeIIParamArray δ μ h δstar μstar hstar τ).theta j = 0
      rw [typeIIParamArray_theta_sub, hμ]
      simp only [i, j, Int.cast_natCast]
      ring
    · push Not at hm0
      have hnm : 0 ≤ -m := by omega
      lift -m to ℕ using hnm with n hn
      have hnd : 1 ≤ n ∧ n + 1 ≤ d := by omega
      let i : Fin (d + 1) := 0
      let j : Fin (d + 1) := ⟨d - n, by omega⟩
      have hij : i ≠ j := Fin.ne_of_val_ne (by simp [i, j]; omega)
      have hmF : (m : F) = -(n : F) := by
        have hmz : m = -(n : ℤ) := by omega
        rw [hmz, Int.cast_neg, Int.cast_natCast]
      have hdsub : ((d - n : ℕ) : F) = (d : F) - (n : F) := Nat.cast_sub (by omega)
      apply hinj.ne hij
      apply sub_eq_zero.mp
      change (typeIIParamArray δ μ h δstar μstar hstar τ).theta i -
          (typeIIParamArray δ μ h δstar μstar hstar τ).theta j = 0
      rw [typeIIParamArray_theta_sub, hμ, hmF]
      simp only [i, j, Fin.val_zero, Nat.cast_zero, hdsub]
      ring
  · intro hcond i j hij
    by_contra hne
    wlog hlt : (i : ℕ) < (j : ℕ) generalizing i j
    · exact this hij.symm (Ne.symm hne)
        (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne (Ne.symm hne)))
    have hdiff_ne : ((i : ℕ) : F) - ((j : ℕ) : F) ≠ 0 := by
      have hk_ne : (((j : ℕ) - (i : ℕ) : ℕ) : F) ≠ 0 :=
        natCast_ne_zero_of_char_zero_or_gt hc_bound (by omega) (by omega)
      rw [Nat.cast_sub (le_of_lt hlt)] at hk_ne
      exact fun h0 ↦ hk_ne (by linear_combination -h0)
    let m : ℤ := (i : ℕ) + (j : ℕ) - (d : ℤ)
    have hm1 : 1 - (d : ℤ) ≤ m := by dsimp [m]; omega
    have hm2 : m ≤ (d : ℤ) - 1 := by dsimp [m]; omega
    have hfac_ne : μ + h * ((d : F) - ((i : ℕ) : F) - ((j : ℕ) : F)) ≠ 0 := fun h0 ↦ by
      apply hcond m hm1 hm2
      dsimp only [m]
      push_cast
      linear_combination h0
    have hsub0 : (typeIIParamArray δ μ h δstar μstar hstar τ).theta i -
        (typeIIParamArray δ μ h δstar μstar hstar τ).theta j = 0 := sub_eq_zero.mpr hij
    rw [typeIIParamArray_theta_sub] at hsub0
    exact mul_ne_zero hdiff_ne hfac_ne hsub0

/-- Necessary and sufficient scalar conditions for injectivity of $\theta, \theta^*$ and
nonvanishing of $\varphi, \phi$ in `typeIIParamArray` when $d \ge 3$ and
$\mathrm{char}(F) \neq 2$. -/
theorem typeIIParamArray_injective_and_ne_zero_iff (hd : 3 ≤ d) (hc : ringChar F ≠ 2)
    (δ μ h δstar μstar hstar τ : F) :
    ((Function.Injective (typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).theta ∧
        Function.Injective (typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).thetaStar) ∧
      (∀ k : Fin d, (typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).varphi k ≠ 0) ∧
      (∀ k : Fin d, (typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).phi k ≠ 0)) ↔
      (ringChar F = 0 ∨ d < ringChar F) ∧
        (∀ i : ℤ, 1 - (d : ℤ) ≤ i → i ≤ (d : ℤ) - 1 → μ ≠ h * (i : F)) ∧
        (∀ i : ℤ, 1 - (d : ℤ) ≤ i → i ≤ (d : ℤ) - 1 → μstar ≠ hstar * (i : F)) ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ d →
          τ ≠ μ * μstar / 2 -
            (h * μstar + μ * hstar) * ((i : F) - ((d : F) + 1) / 2) -
            h * hstar * ((i : F) - 1) * ((d : F) - (i : F))) ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ d →
          τ ≠ -(μ * μstar / 2) -
            (h * μstar - μ * hstar) * ((i : F) - ((d : F) + 1) / 2) -
            h * hstar * ((i : F) - 1) * ((d : F) - (i : F))) := by
  let P := typeIIParamArray (d := d) δ μ h δstar μstar hstar τ
  constructor
  · rintro ⟨⟨hθ, hθs⟩, hφ, hϕ⟩
    rcases isAdmissible_and_hasParamArrayType_typeII hd hc δ μ h δstar μstar hstar τ
      hθ hθs hφ hϕ with ⟨hAdm, hT, -⟩
    have hc_bound := ringChar_eq_zero_or_lt_of_typeII hAdm hT
    have hθs' : Function.Injective
        (typeIIParamArray (d := d) δstar μstar hstar δ μ h τ).theta := hθs
    refine ⟨hc_bound,
      (injective_theta_iff_of_char_bound hc_bound δ μ h δstar μstar hstar τ).mp hθ,
      (injective_theta_iff_of_char_bound hc_bound δstar μstar hstar δ μ h τ).mp hθs',
      fun i hi1 hid hτ ↦ ?_, fun i hi1 hid hτ ↦ ?_⟩
    · have hi1F : ((i - 1 : ℕ) : F) = (i : F) - 1 := by rw [Nat.cast_sub hi1, Nat.cast_one]
      apply hφ ⟨i - 1, by omega⟩
      change (typeIIParamArray δ μ h δstar μstar hstar τ).varphi ⟨i - 1, by omega⟩ = 0
      rw [typeIIParamArray_varphi]
      simp only [hi1F, hτ]
      ring
    · have hi1F : ((i - 1 : ℕ) : F) = (i : F) - 1 := by rw [Nat.cast_sub hi1, Nat.cast_one]
      apply hϕ ⟨i - 1, by omega⟩
      change (typeIIParamArray δ μ h δstar μstar hstar τ).phi ⟨i - 1, by omega⟩ = 0
      rw [typeIIParamArray_phi]
      simp only [hi1F, hτ]
      ring
  · rintro ⟨hc_bound, hμ, hμs, hτ1, hτ2⟩
    have hθ : Function.Injective P.theta :=
      (injective_theta_iff_of_char_bound hc_bound δ μ h δstar μstar hstar τ).mpr hμ
    have hθs : Function.Injective P.thetaStar :=
      (injective_theta_iff_of_char_bound hc_bound δstar μstar hstar δ μ h τ).mpr hμs
    have hpref : ∀ k : Fin d,
        (((k : ℕ) : F) + 1) * ((d : F) - (((k : ℕ) : F) + 1) + 1) ≠ 0 := fun k ↦ by
      have hn1 : (((k : ℕ) + 1 : ℕ) : F) ≠ 0 :=
        natCast_ne_zero_of_char_zero_or_gt hc_bound (by omega) (by omega)
      have hn2 : (((d - (k : ℕ) : ℕ)) : F) ≠ 0 :=
        natCast_ne_zero_of_char_zero_or_gt hc_bound (by omega) (by omega)
      rw [Nat.cast_add, Nat.cast_one] at hn1
      rw [Nat.cast_sub (le_of_lt k.isLt)] at hn2
      exact mul_ne_zero hn1 (by convert hn2 using 1; ring)
    refine ⟨⟨hθ, hθs⟩, fun k ↦ ?_, fun k ↦ ?_⟩
    · rw [typeIIParamArray_varphi]
      refine mul_ne_zero (hpref k) fun hbr ↦ ?_
      apply hτ1 ((k : ℕ) + 1) (by omega) (by omega)
      push_cast
      linear_combination hbr
    · rw [typeIIParamArray_phi]
      refine mul_ne_zero (hpref k) fun hbr ↦ ?_
      apply hτ2 ((k : ℕ) + 1) (by omega) (by omega)
      push_cast
      linear_combination hbr

/-- Necessary and sufficient scalar conditions for admissibility of `typeIIParamArray` when
$d \ge 3$ and $\mathrm{char}(F) \neq 2$. -/
theorem isAdmissible_typeIIParamArray_iff (hd : 3 ≤ d) (hc : ringChar F ≠ 2)
    (δ μ h δstar μstar hstar τ : F) :
    (typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).IsAdmissible ↔
      (ringChar F = 0 ∨ d < ringChar F) ∧
        (∀ i : ℤ, 1 - (d : ℤ) ≤ i → i ≤ (d : ℤ) - 1 → μ ≠ h * (i : F)) ∧
        (∀ i : ℤ, 1 - (d : ℤ) ≤ i → i ≤ (d : ℤ) - 1 → μstar ≠ hstar * (i : F)) ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ d →
          τ ≠ μ * μstar / 2 -
            (h * μstar + μ * hstar) * ((i : F) - ((d : F) + 1) / 2) -
            h * hstar * ((i : F) - 1) * ((d : F) - (i : F))) ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ d →
          τ ≠ -(μ * μstar / 2) -
            (h * μstar - μ * hstar) * ((i : F) - ((d : F) + 1) / 2) -
            h * hstar * ((i : F) - 1) * ((d : F) - (i : F))) := by
  rw [← typeIIParamArray_injective_and_ne_zero_iff hd hc δ μ h δstar μstar hstar τ]
  exact ⟨fun hP ↦ ⟨hP.1, hP.2.1⟩, fun ⟨⟨hθ, hθs⟩, hφ, hϕ⟩ ↦
    (isAdmissible_and_hasParamArrayType_typeII hd hc δ μ h δstar μstar hstar τ hθ hθs hφ hϕ).1⟩

/-- Characteristic condition $\mathrm{char}(F) = 0 \lor d < \mathrm{char}(F)$ from
`IsTypeIIBasicSeq`. -/
theorem IsTypeIIBasicSeq.ringChar_eq_zero_or_lt {P : ParamArray F d}
    {δ μ h δstar μstar hstar τ : F}
    (hB : IsTypeIIBasicSeq P δ μ h δstar μstar hstar τ) :
    ringChar F = 0 ∨ d < ringChar F :=
  ringChar_eq_zero_or_lt_of_typeII hB.isAdmissible hB.hasParamArrayType

/-- Primary nondegeneracy condition $\mu \neq h i$ ($1 - d \le i \le d - 1$) from
`IsTypeIIBasicSeq`. -/
theorem IsTypeIIBasicSeq.mu_ne_mul {P : ParamArray F d} {δ μ h δstar μstar hstar τ : F}
    (hB : IsTypeIIBasicSeq P δ μ h δstar μstar hstar τ) :
    ∀ i : ℤ, 1 - (d : ℤ) ≤ i → i ≤ (d : ℤ) - 1 → μ ≠ h * (i : F) := by
  have hAdm := hB.paramArray_eq ▸ hB.isAdmissible
  exact ((isAdmissible_typeIIParamArray_iff hB.three_le hB.ringChar_ne_two
    δ μ h δstar μstar hstar τ).mp hAdm).2.1

/-- Dual nondegeneracy condition $\mu^* \neq h^* i$ ($1 - d \le i \le d - 1$) from
`IsTypeIIBasicSeq`. -/
theorem IsTypeIIBasicSeq.mustar_ne_mul {P : ParamArray F d} {δ μ h δstar μstar hstar τ : F}
    (hB : IsTypeIIBasicSeq P δ μ h δstar μstar hstar τ) :
    ∀ i : ℤ, 1 - (d : ℤ) ≤ i → i ≤ (d : ℤ) - 1 → μstar ≠ hstar * (i : F) := by
  have hAdm := hB.paramArray_eq ▸ hB.isAdmissible
  exact ((isAdmissible_typeIIParamArray_iff hB.three_le hB.ringChar_ne_two
    δ μ h δstar μstar hstar τ).mp hAdm).2.2.1

/-- First $\tau$-nonvanishing condition ($1 \le i \le d$) from `IsTypeIIBasicSeq`. -/
theorem IsTypeIIBasicSeq.tau_ne_first {P : ParamArray F d} {δ μ h δstar μstar hstar τ : F}
    (hB : IsTypeIIBasicSeq P δ μ h δstar μstar hstar τ) :
    ∀ i : ℕ, 1 ≤ i → i ≤ d →
      τ ≠ μ * μstar / 2 -
        (h * μstar + μ * hstar) * ((i : F) - ((d : F) + 1) / 2) -
        h * hstar * ((i : F) - 1) * ((d : F) - (i : F)) := by
  have hAdm := hB.paramArray_eq ▸ hB.isAdmissible
  exact ((isAdmissible_typeIIParamArray_iff hB.three_le hB.ringChar_ne_two
    δ μ h δstar μstar hstar τ).mp hAdm).2.2.2.1

/-- Second $\tau$-nonvanishing condition ($1 \le i \le d$) from `IsTypeIIBasicSeq`. -/
theorem IsTypeIIBasicSeq.tau_ne_second {P : ParamArray F d} {δ μ h δstar μstar hstar τ : F}
    (hB : IsTypeIIBasicSeq P δ μ h δstar μstar hstar τ) :
    ∀ i : ℕ, 1 ≤ i → i ≤ d →
      τ ≠ -(μ * μstar / 2) -
        (h * μstar - μ * hstar) * ((i : F) - ((d : F) + 1) / 2) -
        h * hstar * ((i : F) - 1) * ((d : F) - (i : F)) := by
  have hAdm := hB.paramArray_eq ▸ hB.isAdmissible
  exact ((isAdmissible_typeIIParamArray_iff hB.three_le hB.ringChar_ne_two
    δ μ h δstar μstar hstar τ).mp hAdm).2.2.2.2

/-- Nonvanishing $\mu \neq 0$ (the $i = 0$ case of `mu_ne_mul`) from `IsTypeIIBasicSeq`. -/
theorem IsTypeIIBasicSeq.mu_ne_zero {P : ParamArray F d} {δ μ h δstar μstar hstar τ : F}
    (hB : IsTypeIIBasicSeq P δ μ h δstar μstar hstar τ) : μ ≠ 0 := by
  have h0 := hB.mu_ne_mul 0 (by have := hB.three_le; omega) (by have := hB.three_le; omega)
  rwa [Int.cast_zero, mul_zero] at h0

/-- Nonvanishing $\mu^* \neq 0$ (the $i = 0$ case of `mustar_ne_mul`) from `IsTypeIIBasicSeq`. -/
theorem IsTypeIIBasicSeq.mustar_ne_zero {P : ParamArray F d} {δ μ h δstar μstar hstar τ : F}
    (hB : IsTypeIIBasicSeq P δ μ h δstar μstar hstar τ) : μstar ≠ 0 := by
  have h0 := hB.mustar_ne_mul 0 (by have := hB.three_le; omega) (by have := hB.three_le; omega)
  rwa [Int.cast_zero, mul_zero] at h0

/-- Nonvanishing $(d : F) \neq 0$, $(d : F) - 1 \neq 0$, $(2 : F) \neq 0$, and $(4 : F) \neq 0$
from `IsTypeIIBasicSeq`. -/
theorem IsTypeIIBasicSeq.denom_ne_zero {P : ParamArray F d} {δ μ h δstar μstar hstar τ : F}
    (hB : IsTypeIIBasicSeq P δ μ h δstar μstar hstar τ) :
    (d : F) ≠ 0 ∧ ((d : F) - 1) ≠ 0 ∧ (2 : F) ≠ 0 ∧ (4 : F) ≠ 0 := by
  rcases rstTypeII_denom_ne_zero hB.isAdmissible hB.hasParamArrayType with ⟨hdF, hd1, _, h4⟩
  exact ⟨hdF, hd1, two_ne_zero_of_ringChar_ne_two hB.ringChar_ne_two, h4⟩

/-- Predicate stating that $(\delta, \mu, h, \delta^*, \mu^*, h^*, \tau)$ is the
type-$\mathrm{II}$ basic sequence of a Leonard system $\Phi$. -/
def IsLeonardSysTypeIIBasicSeq {d : ℕ} (Φ : LeonardSys F V d)
    (δ μ h δstar μstar hstar τ : F) : Prop :=
  IsTypeIIBasicSeq Φ.paramArray δ μ h δstar μstar hstar τ

/-- Definitional expansion of `IsLeonardSysTypeIIBasicSeq`. -/
theorem isLeonardSysTypeIIBasicSeq_def {d : ℕ} (Φ : LeonardSys F V d)
    (δ μ h δstar μstar hstar τ : F) :
    IsLeonardSysTypeIIBasicSeq Φ δ μ h δstar μstar hstar τ ↔
      IsTypeIIBasicSeq Φ.paramArray δ μ h δstar μstar hstar τ := Iff.rfl

/-- Diameter bound $3 \le d$ from `IsLeonardSysTypeIIBasicSeq`. -/
theorem IsLeonardSysTypeIIBasicSeq.three_le {Φ : LeonardSys F V d}
    {δ μ h δstar μstar hstar τ : F}
    (hB : IsLeonardSysTypeIIBasicSeq Φ δ μ h δstar μstar hstar τ) : 3 ≤ d :=
  IsTypeIIBasicSeq.three_le hB

/-- Characteristic condition `ringChar F ≠ 2` from `IsLeonardSysTypeIIBasicSeq`. -/
theorem IsLeonardSysTypeIIBasicSeq.ringChar_ne_two {Φ : LeonardSys F V d}
    {δ μ h δstar μstar hstar τ : F}
    (hB : IsLeonardSysTypeIIBasicSeq Φ δ μ h δstar μstar hstar τ) : ringChar F ≠ 2 :=
  IsTypeIIBasicSeq.ringChar_ne_two hB

/-- Every Leonard system admitting a type-$\mathrm{II}$ basic sequence has type $\mathrm{II}$. -/
theorem IsLeonardSysTypeIIBasicSeq.hasLeonardSysType {Φ : LeonardSys F V d}
    {δ μ h δstar μstar hstar τ : F}
    (hB : IsLeonardSysTypeIIBasicSeq Φ δ μ h δstar μstar hstar τ) :
    HasLeonardSysType Φ .typeII :=
  IsTypeIIBasicSeq.hasParamArrayType hB

/-- Fundamental constant $\beta = 2$ from `IsLeonardSysTypeIIBasicSeq`. -/
theorem IsLeonardSysTypeIIBasicSeq.fundConst_eq {Φ : LeonardSys F V d}
    {δ μ h δstar μstar hstar τ : F}
    (hB : IsLeonardSysTypeIIBasicSeq Φ δ μ h δstar μstar hstar τ) (hd : 3 ≤ d) :
    Φ.fundConst hd = 2 := by
  rw [LeonardSys.fundConst_def]
  exact IsTypeIIBasicSeq.fundConst_eq hB hd

/-- Primary eigenvalue evaluation under `IsLeonardSysTypeIIBasicSeq`. -/
theorem IsLeonardSysTypeIIBasicSeq.theta_eq {Φ : LeonardSys F V d}
    {δ μ h δstar μstar hstar τ : F}
    (hB : IsLeonardSysTypeIIBasicSeq Φ δ μ h δstar μstar hstar τ) (i : Fin (d + 1)) :
    Φ.theta i = δ + μ * (((i : ℕ) : F) - (d : F) / 2) +
      h * ((i : ℕ) : F) * ((d : F) - ((i : ℕ) : F)) := by
  rw [← Φ.paramArray_theta]
  exact IsTypeIIBasicSeq.theta_eq hB i

/-- Dual eigenvalue evaluation under `IsLeonardSysTypeIIBasicSeq`. -/
theorem IsLeonardSysTypeIIBasicSeq.thetaStar_eq {Φ : LeonardSys F V d}
    {δ μ h δstar μstar hstar τ : F}
    (hB : IsLeonardSysTypeIIBasicSeq Φ δ μ h δstar μstar hstar τ) (i : Fin (d + 1)) :
    Φ.thetaStar i = δstar + μstar * (((i : ℕ) : F) - (d : F) / 2) +
      hstar * ((i : ℕ) : F) * ((d : F) - ((i : ℕ) : F)) := by
  rw [← Φ.paramArray_thetaStar]
  exact IsTypeIIBasicSeq.thetaStar_eq hB i

/-- First split-sequence evaluation under `IsLeonardSysTypeIIBasicSeq`. -/
theorem IsLeonardSysTypeIIBasicSeq.firstSplitSeq_eq {Φ : LeonardSys F V d}
    {δ μ h δstar μstar hstar τ : F}
    (hB : IsLeonardSysTypeIIBasicSeq Φ δ μ h δstar μstar hstar τ) (k : Fin d) :
    Φ.firstSplitSeq k =
      (((k : ℕ) : F) + 1) * ((d : F) - (((k : ℕ) : F) + 1) + 1) *
        (τ - μ * μstar / 2 +
          (h * μstar + μ * hstar) * ((((k : ℕ) : F) + 1) - ((d : F) + 1) / 2) +
          h * hstar * ((k : ℕ) : F) * ((d : F) - (((k : ℕ) : F) + 1))) := by
  rw [← Φ.paramArray_varphi]
  exact IsTypeIIBasicSeq.varphi_eq hB k

/-- Second split-sequence evaluation under `IsLeonardSysTypeIIBasicSeq`. -/
theorem IsLeonardSysTypeIIBasicSeq.secondSplitSeq_eq {Φ : LeonardSys F V d}
    {δ μ h δstar μstar hstar τ : F}
    (hB : IsLeonardSysTypeIIBasicSeq Φ δ μ h δstar μstar hstar τ) (k : Fin d) :
    Φ.secondSplitSeq k =
      (((k : ℕ) : F) + 1) * ((d : F) - (((k : ℕ) : F) + 1) + 1) *
        (τ + μ * μstar / 2 +
          (h * μstar - μ * hstar) * ((((k : ℕ) : F) + 1) - ((d : F) + 1) / 2) +
          h * hstar * ((k : ℕ) : F) * ((d : F) - (((k : ℕ) : F) + 1))) := by
  rw [← Φ.paramArray_phi]
  exact IsTypeIIBasicSeq.phi_eq hB k

/-- Uniqueness of the type-$\mathrm{II}$ basic sequence of a Leonard system $\Phi$. -/
theorem IsLeonardSysTypeIIBasicSeq.eq {Φ : LeonardSys F V d}
    {δ₁ μ₁ h₁ δstar₁ μstar₁ hstar₁ τ₁ δ₂ μ₂ h₂ δstar₂ μstar₂ hstar₂ τ₂ : F}
    (hB₁ : IsLeonardSysTypeIIBasicSeq Φ δ₁ μ₁ h₁ δstar₁ μstar₁ hstar₁ τ₁)
    (hB₂ : IsLeonardSysTypeIIBasicSeq Φ δ₂ μ₂ h₂ δstar₂ μstar₂ hstar₂ τ₂) :
    δ₁ = δ₂ ∧ μ₁ = μ₂ ∧ h₁ = h₂ ∧ δstar₁ = δstar₂ ∧ μstar₁ = μstar₂ ∧ hstar₁ = hstar₂ ∧
      τ₁ = τ₂ :=
  IsTypeIIBasicSeq.eq hB₁ hB₂

/-- Existence of a type-$\mathrm{II}$ basic sequence for any Leonard system of type
$\mathrm{II}$. -/
theorem exists_isLeonardSysTypeIIBasicSeq {Φ : LeonardSys F V d}
    (hT : HasLeonardSysType Φ .typeII) :
    ∃ δ μ h δstar μstar hstar τ : F,
      IsLeonardSysTypeIIBasicSeq Φ δ μ h δstar μstar hstar τ :=
  exists_isTypeIIBasicSeq Φ.isAdmissible_paramArray hT

/-- Invariance of `IsLeonardSysTypeIIBasicSeq` across isomorphic Leonard systems. -/
theorem IsLeonardSysTypeIIBasicSeq.of_isIsomorphic {Φ : LeonardSys F V d}
    {Φ' : LeonardSys F V' d} {δ μ h δstar μstar hstar τ : F}
    (hiso : Φ.IsIsomorphic Φ')
    (hB : IsLeonardSysTypeIIBasicSeq Φ δ μ h δstar μstar hstar τ) :
    IsLeonardSysTypeIIBasicSeq Φ' δ μ h δstar μstar hstar τ := by
  rw [isLeonardSysTypeIIBasicSeq_def, hiso.paramArray_eq]
  exact hB

/-- If $\Phi$ has type-$\mathrm{II}$ basic sequence $(\delta, \mu, h, \delta^*, \mu^*, h^*, \tau)$
and $\Phi'$ satisfies $\theta'^* = \theta^*$, then $\Phi'$ also has type $\mathrm{II}$ and admits
a basic sequence $(\delta', \mu', h', \delta^*, \mu^*, h^*, \tau')$ sharing
$(\delta^*, \mu^*, h^*)$. -/
theorem IsLeonardSysTypeIIBasicSeq.exists_of_thetaStar_eq {Φ : LeonardSys F V d}
    {Φ' : LeonardSys F V' d} {δ μ h δstar μstar hstar τ : F}
    (hB : IsLeonardSysTypeIIBasicSeq Φ δ μ h δstar μstar hstar τ)
    (hθs : Φ'.thetaStar = Φ.thetaStar) :
    HasLeonardSysType Φ' .typeII ∧
      ∃ δ' μ' h' τ' : F, IsLeonardSysTypeIIBasicSeq Φ' δ' μ' h' δstar μstar hstar τ' := by
  have hθsP : Φ'.paramArray.thetaStar = Φ.paramArray.thetaStar := by
    rw [Φ'.paramArray_thetaStar, Φ.paramArray_thetaStar, hθs]
  exact IsTypeIIBasicSeq.exists_of_thetaStar_eq hB Φ'.isAdmissible_paramArray hθsP

end BasicSequenceAndConditions

section SymmetriesAndReduced

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V] {d : ℕ}

/-- Action of `ParamArray.down` on `typeIIParamArray` when $\mathrm{char}(F) \neq 2$. -/
theorem typeIIParamArray_down {d : ℕ} (hc : ringChar F ≠ 2) (δ μ h δstar μstar hstar τ : F) :
    (typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).down =
      typeIIParamArray (d := d) δ μ h δstar (-μstar) hstar τ := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hc
  rw [ParamArray.down_def]
  refine ParamArray.ext rfl (funext fun i ↦ ?_) (funext fun k ↦ ?_) (funext fun k ↦ ?_)
  · simp only [Function.comp_apply, typeIIParamArray_thetaStar, fin_rev_natCast]
    field_simp
    ring
  · simp only [Function.comp_apply, typeIIParamArray_phi, typeIIParamArray_varphi,
      fin_rev_val_cast]
    field_simp
    ring
  · simp only [Function.comp_apply, typeIIParamArray_varphi, typeIIParamArray_phi,
      fin_rev_val_cast]
    field_simp
    ring

/-- Action of `ParamArray.ddown` on `typeIIParamArray` when $\mathrm{char}(F) \neq 2$. -/
theorem typeIIParamArray_ddown {d : ℕ} (hc : ringChar F ≠ 2) (δ μ h δstar μstar hstar τ : F) :
    (typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).ddown =
      typeIIParamArray (d := d) δ (-μ) h δstar μstar hstar τ := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hc
  rw [ParamArray.ddown_def]
  refine ParamArray.ext (funext fun i ↦ ?_) rfl (funext fun k ↦ ?_) (funext fun k ↦ ?_)
  · simp only [Function.comp_apply, typeIIParamArray_theta, fin_rev_natCast]
    field_simp
    ring
  · simp only [typeIIParamArray_phi, typeIIParamArray_varphi]
    field_simp
    ring
  · simp only [typeIIParamArray_varphi, typeIIParamArray_phi]
    field_simp
    ring

/-- Action of `ParamArray.dual` on `typeIIParamArray` when $\mathrm{char}(F) \neq 2$. -/
theorem typeIIParamArray_dual {d : ℕ} (hc : ringChar F ≠ 2) (δ μ h δstar μstar hstar τ : F) :
    (typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).dual =
      typeIIParamArray (d := d) δstar μstar hstar δ μ h τ := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hc
  rw [ParamArray.dual_def]
  refine ParamArray.ext rfl rfl (funext fun k ↦ ?_) (funext fun k ↦ ?_)
  · simp only [typeIIParamArray_varphi]; ring
  · simp only [Function.comp_apply, typeIIParamArray_phi, fin_rev_val_cast]
    field_simp
    ring

/-- Action of `ParamArray.affine` on `typeIIParamArray`. -/
@[simp, grind =]
theorem typeIIParamArray_affine {d : ℕ} (δ μ h δstar μstar hstar τ ξ ζ ξstar ζstar : F) :
    (typeIIParamArray (d := d) δ μ h δstar μstar hstar τ).affine ξ ζ ξstar ζstar =
      typeIIParamArray (d := d) (ξ * δ + ζ) (ξ * μ) (ξ * h) (ξstar * δstar + ζstar)
        (ξstar * μstar) (ξstar * hstar) (ξ * ξstar * τ) := by
  rw [ParamArray.affine_def]
  refine ParamArray.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    (funext fun k ↦ ?_) (funext fun k ↦ ?_)
  · simp only [typeIIParamArray_theta]; ring
  · simp only [typeIIParamArray_thetaStar]; ring
  · simp only [typeIIParamArray_varphi]; ring
  · simp only [typeIIParamArray_phi]; ring

/-- If $P$ has type-$\mathrm{II}$ basic sequence $(\delta, \mu, h, \delta^*, \mu^*, h^*, \tau)$,
then `P.down` has basic sequence $(\delta, \mu, h, \delta^*, -\mu^*, h^*, \tau)$. -/
theorem IsTypeIIBasicSeq.down {P : ParamArray F d} {δ μ h δstar μstar hstar τ : F}
    (hB : IsTypeIIBasicSeq P δ μ h δstar μstar hstar τ) :
    IsTypeIIBasicSeq P.down δ μ h δstar (-μstar) hstar τ :=
  ⟨hB.three_le, hB.ringChar_ne_two, hB.isAdmissible.down, by
    rw [hB.paramArray_eq, typeIIParamArray_down hB.ringChar_ne_two]⟩

/-- If $P$ has type-$\mathrm{II}$ basic sequence $(\delta, \mu, h, \delta^*, \mu^*, h^*, \tau)$,
then `P.ddown` has basic sequence $(\delta, -\mu, h, \delta^*, \mu^*, h^*, \tau)$. -/
theorem IsTypeIIBasicSeq.ddown {P : ParamArray F d} {δ μ h δstar μstar hstar τ : F}
    (hB : IsTypeIIBasicSeq P δ μ h δstar μstar hstar τ) :
    IsTypeIIBasicSeq P.ddown δ (-μ) h δstar μstar hstar τ :=
  ⟨hB.three_le, hB.ringChar_ne_two, hB.isAdmissible.ddown, by
    rw [hB.paramArray_eq, typeIIParamArray_ddown hB.ringChar_ne_two]⟩

/-- If $P$ has type-$\mathrm{II}$ basic sequence $(\delta, \mu, h, \delta^*, \mu^*, h^*, \tau)$,
then `P.dual` has basic sequence $(\delta^*, \mu^*, h^*, \delta, \mu, h, \tau)$. -/
theorem IsTypeIIBasicSeq.dual {P : ParamArray F d} {δ μ h δstar μstar hstar τ : F}
    (hB : IsTypeIIBasicSeq P δ μ h δstar μstar hstar τ) :
    IsTypeIIBasicSeq P.dual δstar μstar hstar δ μ h τ :=
  ⟨hB.three_le, hB.ringChar_ne_two, hB.isAdmissible.dual, by
    rw [hB.paramArray_eq, typeIIParamArray_dual hB.ringChar_ne_two]⟩

/-- If $P$ has type-$\mathrm{II}$ basic sequence $(\delta, \mu, h, \delta^*, \mu^*, h^*, \tau)$
and $\xi \neq 0, \xi^* \neq 0$, then `P.affine ξ ζ ξstar ζstar` has basic sequence
$(\xi \delta + \zeta, \xi \mu, \xi h, \xi^* \delta^* + \zeta^*, \xi^* \mu^*, \xi^* h^*,
\xi \xi^* \tau)$. -/
theorem IsTypeIIBasicSeq.affine {P : ParamArray F d} {δ μ h δstar μstar hstar τ : F}
    (hB : IsTypeIIBasicSeq P δ μ h δstar μstar hstar τ)
    {ξ ξstar : F} (ζ ζstar : F) (hξ : ξ ≠ 0) (hξstar : ξstar ≠ 0) :
    IsTypeIIBasicSeq (P.affine ξ ζ ξstar ζstar)
      (ξ * δ + ζ) (ξ * μ) (ξ * h) (ξstar * δstar + ζstar) (ξstar * μstar) (ξstar * hstar)
      (ξ * ξstar * τ) :=
  ⟨hB.three_le, hB.ringChar_ne_two, hB.isAdmissible.affine ζ ζstar hξ hξstar, by
    rw [hB.paramArray_eq, typeIIParamArray_affine]⟩

/-- Basic sequence of $\Phi^\downarrow$ for a Leonard system $\Phi$ of type $\mathrm{II}$:
$(\delta, \mu, h, \delta^*, -\mu^*, h^*, \tau)$. -/
theorem IsLeonardSysTypeIIBasicSeq.down {Φ : LeonardSys F V d} {δ μ h δstar μstar hstar τ : F}
    (hB : IsLeonardSysTypeIIBasicSeq Φ δ μ h δstar μstar hstar τ) :
    IsLeonardSysTypeIIBasicSeq Φ.down δ μ h δstar (-μstar) hstar τ := by
  rw [isLeonardSysTypeIIBasicSeq_def, show Φ.down.paramArray = Φ.paramArray.down by
    rw [Φ.down_paramArray, ParamArray.down_def]; rfl]
  exact IsTypeIIBasicSeq.down hB

/-- Basic sequence of $\Phi^\Downarrow$ for a Leonard system $\Phi$ of type $\mathrm{II}$:
$(\delta, -\mu, h, \delta^*, \mu^*, h^*, \tau)$. -/
theorem IsLeonardSysTypeIIBasicSeq.ddown {Φ : LeonardSys F V d} {δ μ h δstar μstar hstar τ : F}
    (hB : IsLeonardSysTypeIIBasicSeq Φ δ μ h δstar μstar hstar τ) :
    IsLeonardSysTypeIIBasicSeq Φ.ddown δ (-μ) h δstar μstar hstar τ := by
  rw [isLeonardSysTypeIIBasicSeq_def, show Φ.ddown.paramArray = Φ.paramArray.ddown by
    rw [Φ.ddown_paramArray, ParamArray.ddown_def]; rfl]
  exact IsTypeIIBasicSeq.ddown hB

/-- Basic sequence of $\Phi^*$ for a Leonard system $\Phi$ of type $\mathrm{II}$:
$(\delta^*, \mu^*, h^*, \delta, \mu, h, \tau)$. -/
theorem IsLeonardSysTypeIIBasicSeq.dual {Φ : LeonardSys F V d} {δ μ h δstar μstar hstar τ : F}
    (hB : IsLeonardSysTypeIIBasicSeq Φ δ μ h δstar μstar hstar τ) :
    IsLeonardSysTypeIIBasicSeq Φ.dual δstar μstar hstar δ μ h τ := by
  rw [isLeonardSysTypeIIBasicSeq_def, show Φ.dual.paramArray = Φ.paramArray.dual by
    rw [Φ.dual_paramArray, ParamArray.dual_def]; rfl]
  exact IsTypeIIBasicSeq.dual hB

/-- Basic sequence of `Φ.affine ξ ζ ξstar ζstar hξ hξstar` for a Leonard system $\Phi$ of type
$\mathrm{II}$: $(\xi \delta + \zeta, \xi \mu, \xi h, \xi^* \delta^* + \zeta^*, \xi^* \mu^*,
\xi^* h^*, \xi \xi^* \tau)$. -/
theorem IsLeonardSysTypeIIBasicSeq.affine {Φ : LeonardSys F V d} {δ μ h δstar μstar hstar τ : F}
    (hB : IsLeonardSysTypeIIBasicSeq Φ δ μ h δstar μstar hstar τ)
    (ξ ζ ξstar ζstar : F) (hξ : ξ ≠ 0) (hξstar : ξstar ≠ 0) :
    IsLeonardSysTypeIIBasicSeq (Φ.affine ξ ζ ξstar ζstar hξ hξstar)
      (ξ * δ + ζ) (ξ * μ) (ξ * h) (ξstar * δstar + ζstar) (ξstar * μstar) (ξstar * hstar)
      (ξ * ξstar * τ) := by
  rw [isLeonardSysTypeIIBasicSeq_def,
    show (Φ.affine ξ ζ ξstar ζstar hξ hξstar).paramArray =
      Φ.paramArray.affine ξ ζ ξstar ζstar by
      rw [Φ.affine_paramArray, ParamArray.affine_def]; rfl]
  exact IsTypeIIBasicSeq.affine hB ζ ζstar hξ hξstar

/-- Basic sequence of the bonded Leonard system $\Phi^\vee$ (`leonardSysBondPartner Φ`) for a
Leonard system $\Phi$ of type $\mathrm{II}$:
$(-\delta, -\mu, -h, \delta^*, \mu^*, h^*, -\tau)$. -/
theorem IsLeonardSysTypeIIBasicSeq.bondPartner {Φ : LeonardSys F V d}
    {δ μ h δstar μstar hstar τ : F}
    (hB : IsLeonardSysTypeIIBasicSeq Φ δ μ h δstar μstar hstar τ) :
    IsLeonardSysTypeIIBasicSeq (leonardSysBondPartner Φ)
      (-δ) (-μ) (-h) δstar μstar hstar (-τ) := by
  have h := (hB.affine (-1) 0 1 0 (neg_ne_zero.mpr one_ne_zero) one_ne_zero).of_isIsomorphic
    (isIsomorphic_leonardSysBondPartner_affine Φ).symm
  simpa using h

/-- Combined symmetry table for the basic sequences of $\Phi^\downarrow$, $\Phi^\Downarrow$, and
$\Phi^\vee$. -/
theorem IsLeonardSysTypeIIBasicSeq.down_ddown_bondPartner {Φ : LeonardSys F V d}
    {δ μ h δstar μstar hstar τ : F}
    (hB : IsLeonardSysTypeIIBasicSeq Φ δ μ h δstar μstar hstar τ) :
    IsLeonardSysTypeIIBasicSeq Φ.down δ μ h δstar (-μstar) hstar τ ∧
      IsLeonardSysTypeIIBasicSeq Φ.ddown δ (-μ) h δstar μstar hstar τ ∧
      IsLeonardSysTypeIIBasicSeq (leonardSysBondPartner Φ)
        (-δ) (-μ) (-h) δstar μstar hstar (-τ) :=
  ⟨hB.down, hB.ddown, hB.bondPartner⟩

/-- Shifting $(A, A^*)$ to $(A - \delta I, A^* - \delta^* I)$ sends the type-$\mathrm{II}$ basic
sequence $(\delta, \mu, h, \delta^*, \mu^*, h^*, \tau)$ to $(0, \mu, h, 0, \mu^*, h^*, \tau)$. -/
theorem IsLeonardSysTypeIIBasicSeq.affine_sub_delta {Φ : LeonardSys F V d}
    {δ μ h δstar μstar hstar τ : F}
    (hB : IsLeonardSysTypeIIBasicSeq Φ δ μ h δstar μstar hstar τ) :
    IsLeonardSysTypeIIBasicSeq (Φ.affine 1 (-δ) 1 (-δstar) one_ne_zero one_ne_zero)
      0 μ h 0 μstar hstar τ := by
  simpa using hB.affine 1 (-δ) 1 (-δstar) one_ne_zero one_ne_zero

/-- A Leonard system $\Phi$ of type $\mathrm{II}$ is *reduced* when its basic sequence satisfies
$\delta = 0$ and $\delta^* = 0$. -/
def IsTypeIIReduced {d : ℕ} (Φ : LeonardSys F V d) : Prop :=
  ∃ μ h μstar hstar τ : F, IsLeonardSysTypeIIBasicSeq Φ 0 μ h 0 μstar hstar τ

/-- Definitional expansion of `IsTypeIIReduced`. -/
theorem isTypeIIReduced_def {d : ℕ} (Φ : LeonardSys F V d) :
    IsTypeIIReduced Φ ↔
      ∃ μ h μstar hstar τ : F, IsLeonardSysTypeIIBasicSeq Φ 0 μ h 0 μstar hstar τ := Iff.rfl

/-- Given a type-$\mathrm{II}$ basic sequence $(\delta, \mu, h, \delta^*, \mu^*, h^*, \tau)$ for
$\Phi$, `IsTypeIIReduced Φ` holds if and only if $\delta = 0$ and $\delta^* = 0$. -/
theorem IsLeonardSysTypeIIBasicSeq.isTypeIIReduced_iff {Φ : LeonardSys F V d}
    {δ μ h δstar μstar hstar τ : F}
    (hB : IsLeonardSysTypeIIBasicSeq Φ δ μ h δstar μstar hstar τ) :
    IsTypeIIReduced Φ ↔ δ = 0 ∧ δstar = 0 := by
  constructor
  · rintro ⟨μ', h', μstar', hstar', τ', hB0⟩
    rcases hB.eq hB0 with ⟨hδ, -, -, hδs, -⟩
    exact ⟨hδ, hδs⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨μ, h, μstar, hstar, τ, hB⟩

/-- For any Leonard system $\Phi$ with type-$\mathrm{II}$ basic sequence
$(\delta, \mu, h, \delta^*, \mu^*, h^*, \tau)$, the shifted system
`Φ.affine 1 (-δ) 1 (-δstar) one_ne_zero one_ne_zero` is reduced. -/
theorem IsLeonardSysTypeIIBasicSeq.isTypeIIReduced_affine_sub_delta {Φ : LeonardSys F V d}
    {δ μ h δstar μstar hstar τ : F}
    (hB : IsLeonardSysTypeIIBasicSeq Φ δ μ h δstar μstar hstar τ) :
    IsTypeIIReduced (Φ.affine 1 (-δ) 1 (-δstar) one_ne_zero one_ne_zero) :=
  ⟨μ, h, μstar, hstar, τ, hB.affine_sub_delta⟩

end SymmetriesAndReduced

section InvariantValueAndRST

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V] {d : ℕ}

/-- Invariant value formula $\kappa = 4 h^2$ for an admissible parameter array $P$ with
type-$\mathrm{II}$ basic sequence $(\delta, \mu, h, \delta^*, \mu^*, h^*, \tau)$. -/
theorem IsTypeIIBasicSeq.invVal_eq {P : ParamArray F d} {δ μ h δstar μstar hstar τ : F}
    (hB : IsTypeIIBasicSeq P δ μ h δstar μstar hstar τ) (hd : 3 ≤ d) :
    P.invVal hd = 4 * h ^ 2 := by
  rw [invVal_eq_three_point_of_isAdmissible hB.isAdmissible hd 1 le_rfl (by omega),
    hB.fundConst_eq hd, hB.paramArray_eq]
  simp only [Nat.sub_self, typeIIParamArray_theta, Nat.cast_zero, Nat.cast_one, Nat.cast_add]
  ring

/-- Invariant value formula $\kappa = 4 h^2$ for a Leonard system $\Phi$ with type-$\mathrm{II}$
basic sequence $(\delta, \mu, h, \delta^*, \mu^*, h^*, \tau)$. -/
theorem IsLeonardSysTypeIIBasicSeq.invVal_eq {Φ : LeonardSys F V d}
    {δ μ h δstar μstar hstar τ : F}
    (hB : IsLeonardSysTypeIIBasicSeq Φ δ μ h δstar μstar hstar τ) (hd : 3 ≤ d) :
    Φ.invVal hd = 4 * h ^ 2 := by
  rw [LeonardSys.invVal_def]
  exact IsTypeIIBasicSeq.invVal_eq hB hd

/-- Verification of the $(R, S, T)$ split-product identity for every admissible parameter array
$P$ of type $\mathrm{II}$ ($d \ge 3$). -/
theorem satisfiesRSTEquation_typeII (hd : 3 ≤ d) {P : ParamArray F d}
    (hP : P.IsAdmissible) (hT : HasParamArrayType P .typeII) :
    SatisfiesRSTEquation P hd (rstRTypeII d) (rstSTypeII d) (rstTTypeII d) := by
  obtain ⟨δ, μ, h, δstar, μstar, hstar, τ, hB⟩ := exists_isTypeIIBasicSeq hP hT
  rcases hB.denom_ne_zero with ⟨hdF, hd1F, h2, h4⟩
  have hμs : μstar ≠ 0 := hB.mustar_ne_zero
  have hc_bound := hB.ringChar_eq_zero_or_lt
  intro k
  let i : F := ((k : ℕ) : F) + 1
  let U : F := μstar - hstar * (i - 1)
  let V : F := μstar + hstar * ((d : F) - i)
  have hi_ne : i ≠ 0 := by
    have hn : (((k : ℕ) + 1 : ℕ) : F) ≠ 0 :=
      natCast_ne_zero_of_char_zero_or_gt hc_bound (by omega) (by omega)
    simpa [i, Nat.cast_add, Nat.cast_one] using hn
  have hdi_ne : (d : F) - i + 1 ≠ 0 := by
    have hn : (((d - (k : ℕ) : ℕ)) : F) ≠ 0 :=
      natCast_ne_zero_of_char_zero_or_gt hc_bound (by omega) (by omega)
    rw [Nat.cast_sub (le_of_lt k.isLt)] at hn
    exact fun h0 ↦ hn (by dsimp [i] at h0; linear_combination h0)
  have hθs_kd : P.thetaStar k.castSucc - P.thetaStar (Fin.last d) = -((d : F) - i + 1) * U := by
    rw [hB.paramArray_eq, typeIIParamArray_thetaStar_sub]
    simp only [Fin.val_castSucc, Fin.val_last, i, U]
    ring
  have hθs_dk : P.thetaStar (Fin.last d) - P.thetaStar k.castSucc = ((d : F) - i + 1) * U := by
    linear_combination -hθs_kd
  have hθs_k0 : P.thetaStar k.succ - P.thetaStar 0 = i * V := by
    rw [hB.paramArray_eq, typeIIParamArray_thetaStar_sub]
    simp only [Fin.val_succ, Fin.val_zero, Nat.cast_add, Nat.cast_one, Nat.cast_zero, i, V]
    ring
  have hθs_0d : P.thetaStar 0 - P.thetaStar (Fin.last d) = -(d : F) * μstar := by
    rw [hB.paramArray_eq, typeIIParamArray_thetaStar_sub]
    simp only [Fin.val_zero, Fin.val_last, Nat.cast_zero]
    ring
  have hU_ne : U ≠ 0 := by
    have hne : P.thetaStar k.castSucc - P.thetaStar (Fin.last d) ≠ 0 :=
      sub_ne_zero.mpr (hP.1.2.ne (Fin.ne_of_val_ne (by simp; omega)))
    rw [hθs_kd] at hne
    exact right_ne_zero_of_mul hne
  have hV_ne : V ≠ 0 := by
    have hne : P.thetaStar k.succ - P.thetaStar 0 ≠ 0 :=
      sub_ne_zero.mpr (hP.1.2.ne (Fin.succ_ne_zero k))
    rw [hθs_k0] at hne
    exact right_ne_zero_of_mul hne
  have hd_sub1' : ((d - 1 : ℕ) : F) = (d : F) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  rw [hB.invVal_eq hd, hθs_kd, hθs_dk, hθs_k0, hθs_0d,
    rstRTypeII_def, rstSTypeII_def, rstTTypeII_def,
    hB.varphi_eq k, hB.phi_eq k,
    hB.varphi_eq ⟨0, by omega⟩, hB.phi_eq ⟨0, by omega⟩,
    hB.varphi_eq ⟨d - 1, by omega⟩, hB.phi_eq ⟨d - 1, by omega⟩]
  simp only [Nat.cast_zero, zero_add, hd_sub1']
  field_simp
  dsimp only [i, U, V]
  ring

/-- Compatibility criterion on $\Omega(\theta^*)$ for Leonard systems of type $\mathrm{II}$
($d \ge 3$) in terms of $\kappa$, $\varphi_1 \phi_1$, and $\varphi_d \phi_d$. -/
theorem isOmegaCompatible_iff_invVal_and_endpoints_typeII
    {θstar : Fin (d + 1) → F} {A B : Matrix (Fin (d + 1)) (Fin (d + 1)) F}
    {Φ Φ' : LeonardSys F (Fin (d + 1) → F) d}
    (hd : 3 ≤ d) (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hT : HasLeonardSysType Φ .typeII) :
    IsOmegaCompatible θstar A B ↔
      Φ.invVal hd = Φ'.invVal hd ∧
        Φ.firstSplitSeq ⟨0, by omega⟩ * Φ.secondSplitSeq ⟨0, by omega⟩ =
          Φ'.firstSplitSeq ⟨0, by omega⟩ * Φ'.secondSplitSeq ⟨0, by omega⟩ ∧
        Φ.firstSplitSeq ⟨d - 1, by omega⟩ * Φ.secondSplitSeq ⟨d - 1, by omega⟩ =
          Φ'.firstSplitSeq ⟨d - 1, by omega⟩ * Φ'.secondSplitSeq ⟨d - 1, by omega⟩ := by
  have hT' : HasLeonardSysType Φ' .typeII :=
    (hasLeonardSysType_iff_of_thetaStar_eq
      (hΦ'.thetaStar_eq.trans hΦ.thetaStar_eq.symm) .typeII).mp hT
  exact isOmegaCompatible_iff_invVal_and_endpoints_of_rst' hd hΦ hΦ'
    (rstRTypeII d) (rstSTypeII d) (rstTTypeII d)
    (exists_rstTTypeII_ne_zero Φ.isAdmissible_paramArray hT)
    (satisfiesRSTEquation_typeII hd Φ.isAdmissible_paramArray hT)
    (satisfiesRSTEquation_typeII hd Φ'.isAdmissible_paramArray hT')

/-- Compatibility criterion on $\Omega(\theta^*)$ for Leonard systems of type $\mathrm{II}$
($d \ge 3$) in terms of $\kappa$, $(a_0 - \theta_0)(a_0 - \theta_d)$, and
$(a_d - \theta_0)(a_d - \theta_d)$. -/
theorem isOmegaCompatible_iff_invVal_and_interA_endpoints_typeII
    {θstar : Fin (d + 1) → F} {A B : Matrix (Fin (d + 1)) (Fin (d + 1)) F}
    {Φ Φ' : LeonardSys F (Fin (d + 1) → F) d}
    (hd : 3 ≤ d) (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hT : HasLeonardSysType Φ .typeII) :
    IsOmegaCompatible θstar A B ↔
      Φ.invVal hd = Φ'.invVal hd ∧
        (Φ.interA 0 - Φ.theta 0) * (Φ.interA 0 - Φ.theta (Fin.last d)) =
          (Φ'.interA 0 - Φ'.theta 0) * (Φ'.interA 0 - Φ'.theta (Fin.last d)) ∧
        (Φ.interA (Fin.last d) - Φ.theta 0) * (Φ.interA (Fin.last d) - Φ.theta (Fin.last d)) =
          (Φ'.interA (Fin.last d) - Φ'.theta 0) *
            (Φ'.interA (Fin.last d) - Φ'.theta (Fin.last d)) := by
  have hT' : HasLeonardSysType Φ' .typeII :=
    (hasLeonardSysType_iff_of_thetaStar_eq
      (hΦ'.thetaStar_eq.trans hΦ.thetaStar_eq.symm) .typeII).mp hT
  exact isOmegaCompatible_iff_invVal_and_interA_endpoints_of_rst hd hΦ hΦ'
    (rstRTypeII d) (rstSTypeII d) (rstTTypeII d)
    (exists_rstTTypeII_ne_zero Φ.isAdmissible_paramArray hT)
    (satisfiesRSTEquation_typeII hd Φ.isAdmissible_paramArray hT)
    (satisfiesRSTEquation_typeII hd Φ'.isAdmissible_paramArray hT')

end InvariantValueAndRST

section NonVacuityWitness

/-- Non-degenerate type-$\mathrm{II}$ witness over $\mathbb{Q}$ ($d = 3$) with
$h = h^* = 1 \neq 0$ and nonzero invariant value $\kappa = 4$, realizing a reduced
type-$\mathrm{II}$ Leonard system on $\mathbb{Q}^4$. -/
theorem exists_nontrivial_isTypeIIReduced_fin_four :
    ∃ Φ : LeonardSys ℚ (Fin 4 → ℚ) 3,
      IsLeonardSysTypeIIBasicSeq Φ 0 5 1 0 5 1 100 ∧
        IsTypeIIReduced Φ ∧
        HasLeonardSysType Φ .typeII ∧
        Φ.invVal (le_refl 3) = 4 := by
  have hAdm : (typeIIParamArray (d := 3) (0 : ℚ) 5 1 0 5 1 100).IsAdmissible := by
    rw [isAdmissible_typeIIParamArray_iff (le_refl 3) (by rw [ringChar.eq_zero]; decide)]
    refine ⟨Or.inl ringChar.eq_zero, ?_, ?_, ?_, ?_⟩
    · intro i hi1 hi2
      have : i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · intro i hi1 hi2
      have : i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · intro i hi1 hi2
      have : i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl <;> norm_num
    · intro i hi1 hi2
      have : i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl <;> norm_num
  obtain ⟨Φ, hΦP⟩ := hAdm.exists_leonardSys
  have hB : IsLeonardSysTypeIIBasicSeq Φ 0 5 1 0 5 1 100 :=
    ⟨le_refl 3, by rw [ringChar.eq_zero]; decide, Φ.isAdmissible_paramArray, hΦP⟩
  exact ⟨Φ, hB, ⟨5, 1, 5, 1, 100, hB⟩, hB.hasLeonardSysType,
    by rw [hB.invVal_eq (le_refl 3)]; norm_num⟩

end NonVacuityWitness

end Papers.arxiv_2112_13326
