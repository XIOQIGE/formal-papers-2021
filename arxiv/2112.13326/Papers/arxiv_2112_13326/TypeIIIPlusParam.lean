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
# Parameter Arrays and `(R, S, T)` Equations of Type $\mathrm{III}^+$

Formalization of Section 22 (and Proposition 14.1 / Theorem 14.3 for type $\mathrm{III}^+$) of
Kazumasa Nomura and Paul Terwilliger, *Compatibility and companions for Leonard pairs*
(`arXiv:2112.13326v1`), under standard Lean axioms over an arbitrary field $F$:

1. **Closed-form type-$\mathrm{III}^+$ parameter arrays (`typeIIIPlusParamArray`)**: explicit
   formulas for $(\theta_i, \theta^*_i, \varphi_i, \phi_i)$ in terms of a 7-tuple of scalars
   $(\delta, s, h, \delta^*, s^*, h^*, \tau)$ in $F$, together with parity-split eigenvalue
   difference formulas.
2. **Classification and uniqueness of basic sequences (`isAdmissible_and_typeIIIPlus_of_ineq`,
   `existsUnique_typeIIIPlusParamArray`, `IsTypeIIIPlusBasicSeq`,
   `IsLeonardSysTypeIIIPlusBasicSeq`)**: characterization of admissible type-$\mathrm{III}^+$
   parameter arrays ($d \ge 3$ even, $\mathrm{char}(F) \neq 2$), explicit parameter-inequality
   criteria, and uniqueness of the basic sequence.
3. **Symmetries, affine transformations, and reduced systems**: action of $\Phi^\downarrow$,
   $\Phi^\Downarrow$, $\Phi^\vee$, and nondegenerate affine transformations on the basic sequence,
   canonical reduction $(\delta, \delta^*) \mapsto (0, 0)$, and `IsTypeIIIPlusReduced`.
4. **Invariant value $\kappa = 4 h^2$ and the `(R, S, T)` equation**: evaluation of $\kappa$ for
   type $\mathrm{III}^+$, verification of `SatisfiesRSTEquation` for
   `(rstRTypeIIIPlus, rstSTypeIIIPlus, rstTTypeIIIPlus)`, and the refined $\Omega$-compatibility
   characterization in terms of $\kappa$, $\varphi_1 \phi_1$, and $\varphi_d \phi_d$.

## Main declarations

- `typeIIIPlusParamArray`, `typeIIIPlusParamArray_theta_sub`,
  `typeIIIPlusParamArray_thetaStar_sub`, `typeIIIPlusParamArray_sub_cases`.
- `isAdmissible_and_typeIIIPlus_of_ineq`, `existsUnique_typeIIIPlusParamArray`,
  `IsTypeIIIPlusBasicSeq`, `exists_isTypeIIIPlusBasicSeq`, `IsTypeIIIPlusBasicSeq.eq`,
  `typeIIIPlusParamArray_ineq_iff`, `isAdmissible_typeIIIPlusParamArray_iff`.
- `IsLeonardSysTypeIIIPlusBasicSeq`, `exists_isLeonardSysTypeIIIPlusBasicSeq`,
  `IsLeonardSysTypeIIIPlusBasicSeq.down_ddown_bondPartner`,
  `IsLeonardSysTypeIIIPlusBasicSeq.affine`, `IsLeonardSysTypeIIIPlusBasicSeq.reduce`,
  `IsTypeIIIPlusReduced`.
- `IsTypeIIIPlusBasicSeq.invVal_eq`, `IsLeonardSysTypeIIIPlusBasicSeq.invVal_eq`,
  `satisfiesRSTEquation_typeIIIPlus`, `isOmegaCompatible_iff_invVal_and_endpoints_typeIIIPlus`.

## Source correspondence

- `main.tex` (`arXiv:2112.13326v1`), Section 22
  (`\label{sec:parraytype3+}`, lines 4670–4904):
  - `\label{lem:type3+param}` (lines 4678–4736): `typeIIIPlusParamArray`,
    `isAdmissible_and_typeIIIPlus_of_ineq`, `existsUnique_typeIIIPlusParamArray`.
  - `\label{def:type3+pseq}` (lines 4738–4746): `IsTypeIIIPlusBasicSeq`,
    `exists_isTypeIIIPlusBasicSeq`, `IsTypeIIIPlusBasicSeq.eq`.
  - `\label{lem:type3+condpre}` (lines 4749–4776): `typeIIIPlusParamArray_theta_sub`,
    `typeIIIPlusParamArray_thetaStar_sub`, `typeIIIPlusParamArray_sub_cases`.
  - `\label{lem:type3+cond}` (lines 4778–4809): `typeIIIPlusParamArray_ineq_iff`,
    `isAdmissible_typeIIIPlusParamArray_iff`.
  - `\label{def:type3+pseqLS}` (lines 4819–4823): `IsLeonardSysTypeIIIPlusBasicSeq`,
    `exists_isLeonardSysTypeIIIPlusBasicSeq`.
  - `\label{lem:type3+paramDown}` (lines 4829–4850): `IsLeonardSysTypeIIIPlusBasicSeq.down`,
    `IsLeonardSysTypeIIIPlusBasicSeq.ddown`, `IsLeonardSysTypeIIIPlusBasicSeq.bondPartner`,
    `IsLeonardSysTypeIIIPlusBasicSeq.down_ddown_bondPartner`.
  - `\label{lem:type3+affine}` & `\label{cor:type3+affine}` (lines 4852–4878):
    `IsLeonardSysTypeIIIPlusBasicSeq.affine`,
    `IsLeonardSysTypeIIIPlusBasicSeq.affine_of_mul_ne_zero`,
    `IsLeonardSysTypeIIIPlusBasicSeq.reduce`.
  - `\label{def:type3+reduced}` (lines 4880–4884): `IsTypeIIIPlusReduced`,
    `IsLeonardSysTypeIIIPlusBasicSeq.isTypeIIIPlusReduced_iff`.
  - `\label{lem:type3+kappa}` (lines 4888–4896): `IsTypeIIIPlusBasicSeq.invVal_eq`,
    `IsLeonardSysTypeIIIPlusBasicSeq.invVal_eq`.
  - Proof of `\label{prop:RST}` and `\label{thm:kappamain}` for type $\mathrm{III}^+$
    (lines 4898–4903): `satisfiesRSTEquation_typeIIIPlus`,
    `isOmegaCompatible_iff_invVal_and_endpoints_typeIIIPlus`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_13326

open Finset Matrix Module.End

section TypeIIIPlusParamArray

variable {F : Type*} [Field F] {d : ℕ}

private lemma two_ne_zero_of_ringChar_ne_two (hc : ringChar F ≠ 2) : (2 : F) ≠ 0 := fun h20 ↦ by
  have hdiv : ringChar F ∣ 2 := (ringChar.spec F 2).mp (by simpa [Nat.cast_ofNat] using h20)
  rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | hzero
  · exact hc ((Nat.dvd_prime Nat.prime_two).mp hdiv |>.resolve_left hp.ne_one)
  · rw [hzero] at hdiv; exact absurd (zero_dvd_iff.mp hdiv) (by decide)

private lemma natCast_ne_zero_of_char_bound {n i : ℕ}
    (hc : ringChar F = 0 ∨ n < ringChar F) (hi1 : 1 ≤ i) (hi2 : i ≤ n) :
    (i : F) ≠ 0 := fun hi0 ↦ by
  have hdiv : ringChar F ∣ i := (ringChar.spec F i).mp hi0
  rcases hc with hzero | hlt
  · rw [hzero, zero_dvd_iff] at hdiv; omega
  · have := Nat.le_of_dvd (by omega) hdiv; omega

private lemma even_natCast_ne_zero_of_char_bound {m : ℕ} (heven : Even d) (hc : ringChar F ≠ 2)
    (hcb : ringChar F = 0 ∨ d / 2 < ringChar F) (hm_ev : Even m) (hm1 : 1 ≤ m) (hmd : m ≤ d) :
    (m : F) ≠ 0 := by
  rcases hm_ev with ⟨r, rfl⟩
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hc
  have hd_eq : d = 2 * (d / 2) := (Nat.mul_div_cancel' (even_iff_two_dvd.mp heven)).symm
  have hr_ne : (r : F) ≠ 0 := natCast_ne_zero_of_char_bound hcb (by omega) (by omega)
  rw [show r + r = 2 * r by omega, Nat.cast_mul, Nat.cast_ofNat]
  exact mul_ne_zero h2 hr_ne

private lemma even_sub_iff_of_even {d l : ℕ} (hd : Even d) (hl : l ≤ d) :
    Even (d - l) ↔ Even l := by
  rcases hd with ⟨r, rfl⟩
  constructor <;> intro h
  · rcases h with ⟨m, hm⟩
    exact ⟨r - m, by omega⟩
  · rcases h with ⟨m, rfl⟩
    exact ⟨r - m, by omega⟩

/-- Candidate parameter array of diameter $d$ over $F$ attached to scalars
$(\delta, s, h, \delta^*, s^*, h^*, \tau)$ for type $\mathrm{III}^+$. -/
noncomputable def typeIIIPlusParamArray (δ s h δstar sstar hstar τ : F) : ParamArray F d where
  theta i :=
    if Even (i : ℕ) then δ + s + h * ((i : F) - (d : F) / 2)
    else δ - s - h * ((i : F) - (d : F) / 2)
  thetaStar i :=
    if Even (i : ℕ) then δstar + sstar + hstar * ((i : F) - (d : F) / 2)
    else δstar - sstar - hstar * ((i : F) - (d : F) / 2)
  varphi k :=
    let m : ℕ := (k : ℕ) + 1
    if Even m then
      (m : F) * (τ - s * hstar - sstar * h - h * hstar * ((m : F) - ((d : F) + 1) / 2))
    else
      ((d : F) - (m : F) + 1) *
        (τ + s * hstar + sstar * h + h * hstar * ((m : F) - ((d : F) + 1) / 2))
  phi k :=
    let m : ℕ := (k : ℕ) + 1
    if Even m then
      (m : F) * (τ - s * hstar + sstar * h + h * hstar * ((m : F) - ((d : F) + 1) / 2))
    else
      ((d : F) - (m : F) + 1) *
        (τ + s * hstar - sstar * h - h * hstar * ((m : F) - ((d : F) + 1) / 2))

/-- Definitional expansion of `typeIIIPlusParamArray`. -/
theorem typeIIIPlusParamArray_def (δ s h δstar sstar hstar τ : F) :
    typeIIIPlusParamArray (d := d) δ s h δstar sstar hstar τ =
      { theta := fun i ↦
          if Even (i : ℕ) then δ + s + h * ((i : F) - (d : F) / 2)
          else δ - s - h * ((i : F) - (d : F) / 2)
        thetaStar := fun i ↦
          if Even (i : ℕ) then δstar + sstar + hstar * ((i : F) - (d : F) / 2)
          else δstar - sstar - hstar * ((i : F) - (d : F) / 2)
        varphi := fun k ↦
          let m : ℕ := (k : ℕ) + 1
          if Even m then
            (m : F) * (τ - s * hstar - sstar * h - h * hstar * ((m : F) - ((d : F) + 1) / 2))
          else
            ((d : F) - (m : F) + 1) *
              (τ + s * hstar + sstar * h + h * hstar * ((m : F) - ((d : F) + 1) / 2))
        phi := fun k ↦
          let m : ℕ := (k : ℕ) + 1
          if Even m then
            (m : F) * (τ - s * hstar + sstar * h + h * hstar * ((m : F) - ((d : F) + 1) / 2))
          else
            ((d : F) - (m : F) + 1) *
              (τ + s * hstar - sstar * h - h * hstar * ((m : F) - ((d : F) + 1) / 2)) } := rfl

/-- Evaluation of `theta` on `typeIIIPlusParamArray`. -/
@[simp, grind =]
theorem typeIIIPlusParamArray_theta (δ s h δstar sstar hstar τ : F) (i : Fin (d + 1)) :
    (typeIIIPlusParamArray (d := d) δ s h δstar sstar hstar τ).theta i =
      if Even (i : ℕ) then δ + s + h * ((i : F) - (d : F) / 2)
      else δ - s - h * ((i : F) - (d : F) / 2) := rfl

/-- Evaluation of `thetaStar` on `typeIIIPlusParamArray`. -/
@[simp, grind =]
theorem typeIIIPlusParamArray_thetaStar (δ s h δstar sstar hstar τ : F) (i : Fin (d + 1)) :
    (typeIIIPlusParamArray (d := d) δ s h δstar sstar hstar τ).thetaStar i =
      if Even (i : ℕ) then δstar + sstar + hstar * ((i : F) - (d : F) / 2)
      else δstar - sstar - hstar * ((i : F) - (d : F) / 2) := rfl

/-- Evaluation of `varphi` on `typeIIIPlusParamArray`. -/
@[simp, grind =]
theorem typeIIIPlusParamArray_varphi (δ s h δstar sstar hstar τ : F) (k : Fin d) :
    (typeIIIPlusParamArray (d := d) δ s h δstar sstar hstar τ).varphi k =
      let m : ℕ := (k : ℕ) + 1
      if Even m then
        (m : F) * (τ - s * hstar - sstar * h - h * hstar * ((m : F) - ((d : F) + 1) / 2))
      else
        ((d : F) - (m : F) + 1) *
          (τ + s * hstar + sstar * h + h * hstar * ((m : F) - ((d : F) + 1) / 2)) := rfl

/-- Evaluation of `phi` on `typeIIIPlusParamArray`. -/
@[simp, grind =]
theorem typeIIIPlusParamArray_phi (δ s h δstar sstar hstar τ : F) (k : Fin d) :
    (typeIIIPlusParamArray (d := d) δ s h δstar sstar hstar τ).phi k =
      let m : ℕ := (k : ℕ) + 1
      if Even m then
        (m : F) * (τ - s * hstar + sstar * h + h * hstar * ((m : F) - ((d : F) + 1) / 2))
      else
        ((d : F) - (m : F) + 1) *
          (τ + s * hstar - sstar * h - h * hstar * ((m : F) - ((d : F) + 1) / 2)) := rfl

/-- Parity-split formula for $\theta_i - \theta_j$ in `typeIIIPlusParamArray` when
$\mathrm{char}(F) \neq 2$. -/
theorem typeIIIPlusParamArray_theta_sub (hc : ringChar F ≠ 2)
    (δ s h δstar sstar hstar τ : F) (i j : Fin (d + 1)) :
    (typeIIIPlusParamArray (d := d) δ s h δstar sstar hstar τ).theta i -
        (typeIIIPlusParamArray (d := d) δ s h δstar sstar hstar τ).theta j =
      if Even (i : ℕ) then
        if Even (j : ℕ) then h * ((i : F) - (j : F))
        else 2 * s + h * ((i : F) + (j : F) - (d : F))
      else
        if Even (j : ℕ) then -(2 * s + h * ((i : F) + (j : F) - (d : F)))
        else h * ((j : F) - (i : F)) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hc
  simp only [typeIIIPlusParamArray_theta]
  split_ifs
  all_goals field_simp; ring

/-- Parity-split formula for $\theta^*_i - \theta^*_j$ in `typeIIIPlusParamArray` when
$\mathrm{char}(F) \neq 2$. -/
theorem typeIIIPlusParamArray_thetaStar_sub (hc : ringChar F ≠ 2)
    (δ s h δstar sstar hstar τ : F) (i j : Fin (d + 1)) :
    (typeIIIPlusParamArray (d := d) δ s h δstar sstar hstar τ).thetaStar i -
        (typeIIIPlusParamArray (d := d) δ s h δstar sstar hstar τ).thetaStar j =
      if Even (i : ℕ) then
        if Even (j : ℕ) then hstar * ((i : F) - (j : F))
        else 2 * sstar + hstar * ((i : F) + (j : F) - (d : F))
      else
        if Even (j : ℕ) then -(2 * sstar + hstar * ((i : F) + (j : F) - (d : F)))
        else hstar * ((j : F) - (i : F)) :=
  typeIIIPlusParamArray_theta_sub hc δstar sstar hstar δ s h τ i j

/-- Explicit three-case eigenvalue difference identities $\theta_i - \theta_j$ and
$\theta^*_i - \theta^*_j$ (even-even, even-odd, odd-odd) when $\mathrm{char}(F) \neq 2$. -/
theorem typeIIIPlusParamArray_sub_cases (hc : ringChar F ≠ 2)
    (δ s h δstar sstar hstar τ : F) (i j : Fin (d + 1)) :
    let P := typeIIIPlusParamArray (d := d) δ s h δstar sstar hstar τ
    (Even (i : ℕ) → Even (j : ℕ) → P.theta i - P.theta j = h * ((i : F) - (j : F))) ∧
      (Even (i : ℕ) → Odd (j : ℕ) →
        P.theta i - P.theta j = 2 * s + h * ((i : F) + (j : F) - (d : F))) ∧
      (Odd (i : ℕ) → Odd (j : ℕ) → P.theta i - P.theta j = h * ((j : F) - (i : F))) ∧
      (Even (i : ℕ) → Even (j : ℕ) →
        P.thetaStar i - P.thetaStar j = hstar * ((i : F) - (j : F))) ∧
      (Even (i : ℕ) → Odd (j : ℕ) →
        P.thetaStar i - P.thetaStar j = 2 * sstar + hstar * ((i : F) + (j : F) - (d : F))) ∧
      (Odd (i : ℕ) → Odd (j : ℕ) →
        P.thetaStar i - P.thetaStar j = hstar * ((j : F) - (i : F))) := by
  dsimp only
  refine ⟨fun hi hj ↦ ?_, fun hi hj ↦ ?_, fun hi hj ↦ ?_,
    fun hi hj ↦ ?_, fun hi hj ↦ ?_, fun hi hj ↦ ?_⟩
  · rw [typeIIIPlusParamArray_theta_sub hc]; simp [hi, hj]
  · rw [typeIIIPlusParamArray_theta_sub hc]; simp [hi, Nat.not_even_iff_odd.mpr hj]
  · rw [typeIIIPlusParamArray_theta_sub hc]
    simp [Nat.not_even_iff_odd.mpr hi, Nat.not_even_iff_odd.mpr hj]
  · rw [typeIIIPlusParamArray_thetaStar_sub hc]; simp [hi, hj]
  · rw [typeIIIPlusParamArray_thetaStar_sub hc]; simp [hi, Nat.not_even_iff_odd.mpr hj]
  · rw [typeIIIPlusParamArray_thetaStar_sub hc]
    simp [Nat.not_even_iff_odd.mpr hi, Nat.not_even_iff_odd.mpr hj]

private lemma typeIIIPlusParamArray_theta_sub_rev (heven : Even d) (hc : ringChar F ≠ 2)
    (δ s h δstar sstar hstar τ : F) (l : Fin (d + 1)) :
    let P := typeIIIPlusParamArray (d := d) δ s h δstar sstar hstar τ
    P.theta l - P.theta (Fin.rev l) =
      if Even (l : ℕ) then h * (2 * (l : F) - (d : F))
      else -h * (2 * (l : F) - (d : F)) := by
  dsimp only
  rw [typeIIIPlusParamArray_theta_sub hc]
  have hrev_val : ((Fin.rev l : Fin (d + 1)) : ℕ) = d - (l : ℕ) := by
    have := Fin.val_rev l; omega
  have hpar : Even ((Fin.rev l : Fin (d + 1)) : ℕ) ↔ Even (l : ℕ) := by
    rw [hrev_val]; exact even_sub_iff_of_even heven (by omega)
  have hcast : (((Fin.rev l : Fin (d + 1)) : ℕ) : F) = (d : F) - (l : F) := by
    rw [hrev_val, Nat.cast_sub (by omega)]
  by_cases hl : Even (l : ℕ)
  · simp only [hl, hpar.mpr hl, ↓reduceIte, hcast]; ring
  · simp only [hl, show ¬ Even ((Fin.rev l : Fin (d + 1)) : ℕ) from mt hpar.mp hl,
      ↓reduceIte, hcast]
    ring

private lemma typeIIIPlusParamArray_theta_zero_sub_last (heven : Even d) (hc : ringChar F ≠ 2)
    (δ s h δstar sstar hstar τ : F) :
    (typeIIIPlusParamArray (d := d) δ s h δstar sstar hstar τ).theta 0 -
      (typeIIIPlusParamArray (d := d) δ s h δstar sstar hstar τ).theta (Fin.last d) =
      -h * (d : F) := by
  rw [typeIIIPlusParamArray_theta_sub hc]
  simp only [Fin.val_zero, Fin.val_last, Even.zero, heven, ↓reduceIte, Nat.cast_zero]
  ring

private lemma typeIIIPlusParamArray_symSum (heven : Even d) (hc : ringChar F ≠ 2)
    {δ s h δstar sstar hstar τ : F} (hh : h ≠ 0) (hd_ne : (d : F) ≠ 0)
    (m : ℕ) (hm : m ≤ d + 1) :
    (typeIIIPlusParamArray (d := d) δ s h δstar sstar hstar τ).symSum m =
      if Even m then (m : F) / (d : F) else ((d : F) + 1 - (m : F)) / (d : F) := by
  let P := typeIIIPlusParamArray (d := d) δ s h δstar sstar hstar τ
  have h0d : P.theta 0 - P.theta (Fin.last d) = -h * (d : F) :=
    typeIIIPlusParamArray_theta_zero_sub_last heven hc δ s h δstar sstar hstar τ
  have hterm : ∀ l : Fin (d + 1),
      (P.theta l - P.theta (Fin.rev l)) / (P.theta 0 - P.theta (Fin.last d)) =
        if Even (l : ℕ) then ((d : F) - 2 * (l : F)) / (d : F)
        else (2 * (l : F) - (d : F)) / (d : F) := fun l ↦ by
    rw [typeIIIPlusParamArray_theta_sub_rev heven hc, h0d]
    by_cases hl : Even (l : ℕ)
    · simp only [hl, ↓reduceIte]; field_simp; ring
    · simp only [hl, ↓reduceIte]; field_simp
  induction m with
  | zero =>
    rw [ParamArray.symSum_zero]
    simp [Even.zero]
  | succ m ih =>
    have ihm := ih (by omega)
    have hfilter : univ.filter (fun l : Fin (d + 1) ↦ (l : ℕ) < m + 1) =
        insert (⟨m, hm⟩ : Fin (d + 1)) (univ.filter (fun l : Fin (d + 1) ↦ (l : ℕ) < m)) := by
      ext l
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      omega
    have hnotmem : (⟨m, hm⟩ : Fin (d + 1)) ∉
        univ.filter (fun l : Fin (d + 1) ↦ (l : ℕ) < m) := by simp
    change P.symSum (m + 1) = _
    rw [ParamArray.symSum_def, hfilter, sum_insert hnotmem, ← ParamArray.symSum_def, ihm,
      hterm ⟨m, hm⟩]
    rcases Nat.even_or_odd m with hm_ev | hm_odd
    · have hm1 : ¬ Even (m + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hm_ev
      simp only [hm_ev, hm1, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      field_simp; ring
    · have hm_not_ev : ¬ Even m := Nat.not_even_iff_odd.mpr hm_odd
      have hm1 : Even (m + 1) := by rw [Nat.even_add_one]; exact hm_not_ev
      simp only [hm_not_ev, hm1, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      field_simp; ring

private lemma typeIIIPlusParamArray_cond_iii_iv (hd1 : 1 ≤ d) (heven : Even d)
    (hc : ringChar F ≠ 2) {δ s h δstar sstar hstar τ : F} (hh : h ≠ 0) (hd_ne : (d : F) ≠ 0) :
    let P := typeIIIPlusParamArray (d := d) δ s h δstar sstar hstar τ
    (∀ k : Fin d, P.varphi k = P.phi ⟨0, hd1⟩ * P.symSum ((k : ℕ) + 1) +
        (P.thetaStar k.succ - P.thetaStar 0) * (P.theta k.castSucc - P.theta (Fin.last d))) ∧
      (∀ k : Fin d, P.phi k = P.varphi ⟨0, hd1⟩ * P.symSum ((k : ℕ) + 1) +
        (P.thetaStar k.succ - P.thetaStar 0) * (P.theta (Fin.rev k.castSucc) - P.theta 0)) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hc
  dsimp only
  have hm0_not_even : ¬ Even ((0 : ℕ) + 1) := by decide
  constructor <;> intro k
  · rw [typeIIIPlusParamArray_symSum heven hc hh hd_ne ((k : ℕ) + 1) (by omega),
      typeIIIPlusParamArray_thetaStar_sub hc, typeIIIPlusParamArray_theta_sub hc,
      typeIIIPlusParamArray_varphi, typeIIIPlusParamArray_phi]
    have hcastSucc_val : (k.castSucc : ℕ) = (k : ℕ) := rfl
    have hsucc_val : (k.succ : ℕ) = (k : ℕ) + 1 := rfl
    rcases Nat.even_or_odd (k : ℕ) with hk_ev | hk_odd
    · have hk1 : ¬ Even ((k : ℕ) + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hk_ev
      simp only [hcastSucc_val, hsucc_val, Fin.val_zero, Fin.val_last, hk_ev, hk1, Even.zero,
        heven, hm0_not_even, ↓reduceIte, Nat.cast_zero, Nat.cast_add, Nat.cast_one]
      field_simp; ring
    · have hk_nev : ¬ Even (k : ℕ) := Nat.not_even_iff_odd.mpr hk_odd
      have hk1 : Even ((k : ℕ) + 1) := by rw [Nat.even_add_one]; exact hk_nev
      simp only [hcastSucc_val, hsucc_val, Fin.val_zero, Fin.val_last, hk_nev, hk1, Even.zero,
        heven, hm0_not_even, ↓reduceIte, Nat.cast_zero, Nat.cast_add, Nat.cast_one]
      field_simp; ring
  · rw [typeIIIPlusParamArray_symSum heven hc hh hd_ne ((k : ℕ) + 1) (by omega),
      typeIIIPlusParamArray_thetaStar_sub hc, typeIIIPlusParamArray_theta_sub hc,
      typeIIIPlusParamArray_varphi, typeIIIPlusParamArray_phi]
    have hsucc_val : (k.succ : ℕ) = (k : ℕ) + 1 := rfl
    have hk_lt : (k : ℕ) < d := k.isLt
    have hrev_val : ((Fin.rev k.castSucc : Fin (d + 1)) : ℕ) = d - (k : ℕ) := by
      have := Fin.val_rev k.castSucc; simp only [Fin.val_castSucc] at this; omega
    have hrev_par : Even ((Fin.rev k.castSucc : Fin (d + 1)) : ℕ) ↔ Even (k : ℕ) := by
      rw [hrev_val]; exact even_sub_iff_of_even heven (by omega)
    have hrev_cast : (((Fin.rev k.castSucc : Fin (d + 1)) : ℕ) : F) = (d : F) - (k : F) := by
      rw [hrev_val, Nat.cast_sub (by omega)]
    rcases Nat.even_or_odd (k : ℕ) with hk_ev | hk_odd
    · have hk1 : ¬ Even ((k : ℕ) + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hk_ev
      simp only [hsucc_val, Fin.val_zero, hrev_par.mpr hk_ev, hk1, Even.zero, hm0_not_even,
        ↓reduceIte, hrev_cast, Nat.cast_zero, Nat.cast_add, Nat.cast_one]
      field_simp; ring
    · have hk_nev : ¬ Even (k : ℕ) := Nat.not_even_iff_odd.mpr hk_odd
      have hk1 : Even ((k : ℕ) + 1) := by rw [Nat.even_add_one]; exact hk_nev
      simp only [hsucc_val, Fin.val_zero,
        show ¬ Even ((Fin.rev k.castSucc : Fin (d + 1)) : ℕ) from mt hrev_par.mp hk_nev,
        hk1, Even.zero, hm0_not_even, ↓reduceIte, hrev_cast, Nat.cast_zero, Nat.cast_add,
        Nat.cast_one]
      field_simp; ring

/-- If $d \ge 3$ is even, $\mathrm{char}(F) \neq 2$, and
`P := typeIIIPlusParamArray δ s h δstar sstar hstar τ` has injective $\theta, \theta^*$ and
nonvanishing $\varphi, \phi$, then $P$ is an admissible parameter array of type $\mathrm{III}^+$
with $\beta = -2$. -/
theorem isAdmissible_and_typeIIIPlus_of_ineq (hd : 3 ≤ d) (heven : Even d)
    (hc : ringChar F ≠ 2) {δ s h δstar sstar hstar τ : F}
    (hθ : Function.Injective (typeIIIPlusParamArray (d := d) δ s h δstar sstar hstar τ).theta)
    (hθs : Function.Injective
      (typeIIIPlusParamArray (d := d) δ s h δstar sstar hstar τ).thetaStar)
    (hφ : ∀ k : Fin d, (typeIIIPlusParamArray (d := d) δ s h δstar sstar hstar τ).varphi k ≠ 0)
    (hϕ : ∀ k : Fin d, (typeIIIPlusParamArray (d := d) δ s h δstar sstar hstar τ).phi k ≠ 0) :
    let P := typeIIIPlusParamArray (d := d) δ s h δstar sstar hstar τ
    P.IsAdmissible ∧ HasParamArrayType P .typeIIIPlus ∧ P.fundConst hd = -2 := by
  let P := typeIIIPlusParamArray (d := d) δ s h δstar sstar hstar τ
  have h0d_ne : P.theta 0 - P.theta (Fin.last d) ≠ 0 :=
    sub_ne_zero.mpr (hθ.ne (Fin.ne_of_val_ne (by simp; omega)))
  rw [typeIIIPlusParamArray_theta_zero_sub_last heven hc] at h0d_ne
  have hh : h ≠ 0 := neg_ne_zero.mp (left_ne_zero_of_mul h0d_ne)
  have hd_ne : (d : F) ≠ 0 := right_ne_zero_of_mul h0d_ne
  rcases typeIIIPlusParamArray_cond_iii_iv (by omega) heven hc hh hd_ne with ⟨hiii, hiv⟩
  have hratio_gen : ∀ (δ₀ s₀ h₀ : F)
      (hinj : Function.Injective
        (typeIIIPlusParamArray (d := d) δ₀ s₀ h₀ δstar sstar hstar τ).theta)
      (i : ℕ) (hi : i + 3 ≤ d),
      let Q := typeIIIPlusParamArray (d := d) δ₀ s₀ h₀ δstar sstar hstar τ
      (Q.theta ⟨i, by omega⟩ - Q.theta ⟨i + 3, by omega⟩) /
        (Q.theta ⟨i + 1, by omega⟩ - Q.theta ⟨i + 2, by omega⟩) = (-2 : F) + 1 := by
    intro δ₀ s₀ h₀ hinj i hi
    dsimp only
    have hden_ne :
        (typeIIIPlusParamArray (d := d) δ₀ s₀ h₀ δstar sstar hstar τ).theta ⟨i + 1, by omega⟩ -
          (typeIIIPlusParamArray (d := d) δ₀ s₀ h₀ δstar sstar hstar τ).theta ⟨i + 2, by omega⟩ ≠
        0 := sub_ne_zero.mpr (hinj.ne (Fin.ne_of_val_ne (by simp)))
    have hsum_eq :
        (typeIIIPlusParamArray (d := d) δ₀ s₀ h₀ δstar sstar hstar τ).theta ⟨i, by omega⟩ -
          (typeIIIPlusParamArray (d := d) δ₀ s₀ h₀ δstar sstar hstar τ).theta ⟨i + 3, by omega⟩ =
        -((typeIIIPlusParamArray (d := d) δ₀ s₀ h₀ δstar sstar hstar τ).theta ⟨i + 1, by omega⟩ -
          (typeIIIPlusParamArray (d := d) δ₀ s₀ h₀ δstar sstar hstar τ).theta
            ⟨i + 2, by omega⟩) := by
      rw [typeIIIPlusParamArray_theta_sub hc, typeIIIPlusParamArray_theta_sub hc]
      rcases Nat.even_or_odd i with hi_ev | hi_odd
      · have h1 : ¬ Even (i + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hi_ev
        have h2 : Even (i + 2) := by simpa [Nat.even_add] using hi_ev
        have h3 : ¬ Even (i + 3) := by
          rw [show i + 3 = (i + 2) + 1 by omega, Nat.even_add_one]; exact not_not.mpr h2
        simp only [hi_ev, h1, h2, h3, ↓reduceIte, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
        ring
      · have h0 : ¬ Even i := Nat.not_even_iff_odd.mpr hi_odd
        have h1 : Even (i + 1) := by rw [Nat.even_add_one]; exact h0
        have h2 : ¬ Even (i + 2) := by
          rw [show i + 2 = (i + 1) + 1 by omega, Nat.even_add_one]; exact not_not.mpr h1
        have h3 : Even (i + 3) := by
          rw [show i + 3 = (i + 2) + 1 by omega, Nat.even_add_one]; exact h2
        simp only [h0, h1, h2, h3, ↓reduceIte, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
        ring
    rw [hsum_eq, neg_div, div_self hden_ne]; ring
  have hadm : P.IsAdmissible := by
    rw [ParamArray.isAdmissible_def]
    exact ⟨⟨hθ, hθs⟩, ⟨hφ, hϕ⟩, fun _ ↦ hiii, fun _ ↦ hiv,
      ⟨-2, hratio_gen δ s h hθ, hratio_gen δstar sstar hstar hθs⟩⟩
  have hβ : P.fundConst hd = -2 := by
    rw [ParamArray.fundConst_def, hratio_gen δ s h hθ 0 (by omega)]; ring
  exact ⟨hadm, ⟨hd, hβ, hc, heven⟩, hβ⟩

private lemma theta_eq_typeIIIPlus_of_rec (hd : 3 ≤ d) (hc : ringChar F ≠ 2)
    {θ : Fin (d + 1) → F} {γ : F} (hrec : IsBetaGammaRecurrent (-2) γ θ)
    (δstar sstar hstar τ : F) :
    let h := (θ ⟨2, by omega⟩ - θ 0) / 2
    let δ := (θ 0 + 2 * θ ⟨1, by omega⟩ + θ ⟨2, by omega⟩) / 4
    let s := θ 0 - δ + h * ((d : F) / 2)
    θ = (typeIIIPlusParamArray (d := d) δ s h δstar sstar hstar τ).theta := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hc
  have h4 : (4 : F) ≠ 0 := by simpa [show (4 : F) = 2 * 2 by norm_num] using mul_ne_zero h2 h2
  let h := (θ ⟨2, by omega⟩ - θ 0) / 2
  let δ := (θ 0 + 2 * θ ⟨1, by omega⟩ + θ ⟨2, by omega⟩) / 4
  let s := θ 0 - δ + h * ((d : F) / 2)
  let Q := typeIIIPlusParamArray (d := d) δ s h δstar sstar hstar τ
  have h4δ : 4 * δ = θ 0 + 2 * θ ⟨1, by omega⟩ + θ ⟨2, by omega⟩ := mul_div_cancel₀ _ h4
  have hγ : γ = 4 * δ := by
    have h0 := hrec 0 (by omega)
    simp only [show (⟨0, by omega⟩ : Fin (d + 1)) = 0 from rfl, zero_add] at h0
    linear_combination -h0 - h4δ
  have hQ_rec : ∀ r (hr : r + 2 ≤ d),
      Q.theta ⟨r + 2, by omega⟩ + 2 * Q.theta ⟨r + 1, by omega⟩ + Q.theta ⟨r, by omega⟩ =
        4 * δ := by
    intro r hr
    simp only [Q, typeIIIPlusParamArray_theta]
    rcases Nat.even_or_odd r with hr_ev | hr_odd
    · have h1 : ¬ Even (r + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hr_ev
      have h2e : Even (r + 2) := by simpa [Nat.even_add] using hr_ev
      simp only [hr_ev, h1, h2e, ↓reduceIte, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      field_simp; ring
    · have h0 : ¬ Even r := Nat.not_even_iff_odd.mpr hr_odd
      have h1 : Even (r + 1) := by rw [Nat.even_add_one]; exact h0
      have h2o : ¬ Even (r + 2) := by
        rw [show r + 2 = (r + 1) + 1 by omega, Nat.even_add_one]; exact not_not.mpr h1
      simp only [h0, h1, h2o, ↓reduceIte, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      field_simp; ring
  have hQ0 : Q.theta 0 = θ 0 := by
    simp only [Q, typeIIIPlusParamArray_theta, Fin.val_zero, Even.zero, ↓reduceIte, Nat.cast_zero,
      s]
    ring
  have hQ2 : Q.theta ⟨2, by omega⟩ = θ ⟨2, by omega⟩ := by
    simp only [Q, typeIIIPlusParamArray_theta, show Even (2 : ℕ) by decide, ↓reduceIte,
      Nat.cast_ofNat, s, h]
    field_simp; ring
  have hQ1 : Q.theta ⟨1, by omega⟩ = θ ⟨1, by omega⟩ := by
    have eqQ := hQ_rec 0 (by omega)
    simp only [show (⟨0, by omega⟩ : Fin (d + 1)) = 0 from rfl, zero_add] at eqQ
    rw [hQ0, hQ2, h4δ] at eqQ
    apply mul_left_cancel₀ h2
    linear_combination eqQ
  have hall : ∀ r (hr : r ≤ d), θ ⟨r, by omega⟩ = Q.theta ⟨r, by omega⟩ := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro hr
      match r with
      | 0 => exact hQ0.symm
      | 1 => exact hQ1.symm
      | r + 2 =>
        have eqP := hrec r (by omega)
        rw [hγ] at eqP
        have eqQ := hQ_rec r (by omega)
        have ih0 := ih r (by omega) (by omega)
        have ih1 := ih (r + 1) (by omega) (by omega)
        linear_combination eqP - eqQ - 2 * ih1 - ih0
  ext ⟨r, hr⟩
  exact hall r (by omega)

private lemma typeIIIPlus_scalars_unique_theta (hd : 3 ≤ d) (hc : ringChar F ≠ 2)
    {δ₁ s₁ h₁ δstar₁ sstar₁ hstar₁ τ₁ δ₂ s₂ h₂ δstar₂ sstar₂ hstar₂ τ₂ : F}
    (hθ : (typeIIIPlusParamArray (d := d) δ₁ s₁ h₁ δstar₁ sstar₁ hstar₁ τ₁).theta =
      (typeIIIPlusParamArray (d := d) δ₂ s₂ h₂ δstar₂ sstar₂ hstar₂ τ₂).theta) :
    δ₁ = δ₂ ∧ s₁ = s₂ ∧ h₁ = h₂ := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hc
  have e0 := congr_fun hθ 0
  have e1 := congr_fun hθ ⟨1, by omega⟩
  have e2 := congr_fun hθ ⟨2, by omega⟩
  simp only [typeIIIPlusParamArray_theta, Fin.val_zero, Even.zero,
    show ¬ Even (1 : ℕ) by decide, show Even (2 : ℕ) by decide, ↓reduceIte,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at e0 e1 e2
  have hh : h₁ = h₂ := mul_left_cancel₀ h2 (by linear_combination e2 - e0)
  have h4 : (4 : F) ≠ 0 := by simpa [show (4 : F) = 2 * 2 by norm_num] using mul_ne_zero h2 h2
  have hδ : δ₁ = δ₂ := mul_left_cancel₀ h4 (by linear_combination e0 + 2 * e1 + e2)
  have hs : s₁ = s₂ := by rw [hδ, hh] at e0; linear_combination e0
  exact ⟨hδ, hs, hh⟩

private lemma typeIIIPlusParamArray_injective (hd : 3 ≤ d) (hc : ringChar F ≠ 2)
    (hd_ne : (d : F) ≠ 0)
    {δ₁ s₁ h₁ δstar₁ sstar₁ hstar₁ τ₁ δ₂ s₂ h₂ δstar₂ sstar₂ hstar₂ τ₂ : F}
    (heq : typeIIIPlusParamArray (d := d) δ₁ s₁ h₁ δstar₁ sstar₁ hstar₁ τ₁ =
      typeIIIPlusParamArray (d := d) δ₂ s₂ h₂ δstar₂ sstar₂ hstar₂ τ₂) :
    δ₁ = δ₂ ∧ s₁ = s₂ ∧ h₁ = h₂ ∧ δstar₁ = δstar₂ ∧ sstar₁ = sstar₂ ∧ hstar₁ = hstar₂ ∧
      τ₁ = τ₂ := by
  rcases typeIIIPlus_scalars_unique_theta hd hc (congrArg ParamArray.theta heq) with
    ⟨rfl, rfl, rfl⟩
  have hθs_eq :
      (typeIIIPlusParamArray (d := d) δstar₁ sstar₁ hstar₁ δ₁ s₁ h₁ τ₁).theta =
        (typeIIIPlusParamArray (d := d) δstar₂ sstar₂ hstar₂ δ₁ s₁ h₁ τ₂).theta :=
    congrArg ParamArray.thetaStar heq
  rcases typeIIIPlus_scalars_unique_theta hd hc hθs_eq with ⟨rfl, rfl, rfl⟩
  have hφ0 := congr_fun (congrArg ParamArray.varphi heq) ⟨0, by omega⟩
  simp only [typeIIIPlusParamArray_varphi, show ¬ Even ((0 : ℕ) + 1) by decide, ↓reduceIte,
    zero_add, Nat.cast_one] at hφ0
  have hd1 : (d : F) - 1 + 1 = (d : F) := by ring
  rw [hd1] at hφ0
  have hτ : τ₁ = τ₂ := by
    have := mul_left_cancel₀ hd_ne hφ0
    linear_combination this
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hτ⟩

/-- Converse and uniqueness for type-$\mathrm{III}^+$ parameter arrays: every admissible parameter
array $P$ of type $\mathrm{III}^+$ admits a unique 7-tuple
$(\delta, s, h, \delta^*, s^*, h^*, \tau) \in F^7$ representing $P$ as `typeIIIPlusParamArray`. -/
theorem existsUnique_typeIIIPlusParamArray {P : ParamArray F d} (hP : P.IsAdmissible)
    (hT : HasParamArrayType P .typeIIIPlus) :
    ∃! u : F × F × F × F × F × F × F,
      P = typeIIIPlusParamArray u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2.1
        u.2.2.2.2.2.2 := by
  rcases rstTypeIIIPlus_denom_ne_zero hP hT with ⟨hd_ne, _⟩
  rcases hT with ⟨hd, hβ, hc, heven⟩
  have hrec_θ : IsBetaGammaRecurrent (-2) (P.gamma hd) P.theta := by
    have h := hP.isBetaGammaRecurrent_theta hd; rwa [hβ] at h
  have hβ_dual : P.dual.fundConst hd = -2 := (hP.dual_fundConst hd).trans hβ
  have hrec_θs : IsBetaGammaRecurrent (-2) (P.dual.gamma hd) P.thetaStar := by
    have h := hP.dual.isBetaGammaRecurrent_theta hd
    rwa [hβ_dual, show P.dual.theta = P.thetaStar by rw [ParamArray.dual_def]] at h
  let h := (P.theta ⟨2, by omega⟩ - P.theta 0) / 2
  let δ := (P.theta 0 + 2 * P.theta ⟨1, by omega⟩ + P.theta ⟨2, by omega⟩) / 4
  let s := P.theta 0 - δ + h * ((d : F) / 2)
  let hstar := (P.thetaStar ⟨2, by omega⟩ - P.thetaStar 0) / 2
  let δstar := (P.thetaStar 0 + 2 * P.thetaStar ⟨1, by omega⟩ + P.thetaStar ⟨2, by omega⟩) / 4
  let sstar := P.thetaStar 0 - δstar + hstar * ((d : F) / 2)
  let τ := P.varphi ⟨0, by omega⟩ / (d : F) - s * hstar - sstar * h -
    h * hstar * (1 - ((d : F) + 1) / 2)
  let Q := typeIIIPlusParamArray (d := d) δ s h δstar sstar hstar τ
  have hθ : P.theta = Q.theta := theta_eq_typeIIIPlus_of_rec hd hc hrec_θ δstar sstar hstar τ
  have hθs : P.thetaStar = Q.thetaStar :=
    theta_eq_typeIIIPlus_of_rec hd hc hrec_θs δ s h τ
  have hh_ne : h ≠ 0 := by
    dsimp only [h]
    exact div_ne_zero (sub_ne_zero.mpr (hP.1.1.ne (Fin.ne_of_val_ne (by simp))))
      (two_ne_zero_of_ringChar_ne_two hc)
  rcases typeIIIPlusParamArray_cond_iii_iv (by omega) heven hc hh_ne hd_ne with ⟨hQ_iii, hQ_iv⟩
  have hφ0 : P.varphi ⟨0, by omega⟩ = Q.varphi ⟨0, by omega⟩ := by
    simp only [Q, typeIIIPlusParamArray_varphi, show ¬ Even ((0 : ℕ) + 1) by decide, ↓reduceIte,
      zero_add, Nat.cast_one, τ]
    field_simp; ring
  have hPQ : P = Q := ParamArray.eq_of_varphi_zero_eq (by omega)
    (hP.2.2.1 (by omega)) (hP.2.2.2.1 (by omega)) hQ_iii hQ_iv hθ hθs hφ0
  refine ⟨(δ, s, h, δstar, sstar, hstar, τ), hPQ, ?_⟩
  rintro ⟨δ', s', h', δstar', sstar', hstar', τ'⟩ hPQ'
  rcases typeIIIPlusParamArray_injective hd hc hd_ne (hPQ'.symm.trans hPQ) with
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rfl

/-- Predicate stating that $P$ is an admissible type-$\mathrm{III}^+$ parameter array ($d \ge 3$
even, $\mathrm{char}(F) \neq 2$) with basic sequence
$(\delta, s, h, \delta^*, s^*, h^*, \tau)$. -/
def IsTypeIIIPlusBasicSeq {d : ℕ} (P : ParamArray F d)
    (δ s h δstar sstar hstar τ : F) : Prop :=
  3 ≤ d ∧ Even d ∧ ringChar F ≠ 2 ∧ P.IsAdmissible ∧
    P = typeIIIPlusParamArray δ s h δstar sstar hstar τ

/-- Definitional expansion of `IsTypeIIIPlusBasicSeq`. -/
theorem isTypeIIIPlusBasicSeq_def (P : ParamArray F d) (δ s h δstar sstar hstar τ : F) :
    IsTypeIIIPlusBasicSeq P δ s h δstar sstar hstar τ ↔
      3 ≤ d ∧ Even d ∧ ringChar F ≠ 2 ∧ P.IsAdmissible ∧
        P = typeIIIPlusParamArray δ s h δstar sstar hstar τ := Iff.rfl

/-- Diameter bound $3 \le d$ from `IsTypeIIIPlusBasicSeq`. -/
theorem IsTypeIIIPlusBasicSeq.three_le {P : ParamArray F d} {δ s h δstar sstar hstar τ : F}
    (hB : IsTypeIIIPlusBasicSeq P δ s h δstar sstar hstar τ) : 3 ≤ d := hB.1

/-- Even-diameter projection from `IsTypeIIIPlusBasicSeq`. -/
theorem IsTypeIIIPlusBasicSeq.even {P : ParamArray F d} {δ s h δstar sstar hstar τ : F}
    (hB : IsTypeIIIPlusBasicSeq P δ s h δstar sstar hstar τ) : Even d := hB.2.1

/-- Characteristic projection $\mathrm{char}(F) \neq 2$ from `IsTypeIIIPlusBasicSeq`. -/
theorem IsTypeIIIPlusBasicSeq.ringChar_ne_two {P : ParamArray F d}
    {δ s h δstar sstar hstar τ : F}
    (hB : IsTypeIIIPlusBasicSeq P δ s h δstar sstar hstar τ) : ringChar F ≠ 2 := hB.2.2.1

/-- Admissibility projection from `IsTypeIIIPlusBasicSeq`. -/
theorem IsTypeIIIPlusBasicSeq.isAdmissible {P : ParamArray F d} {δ s h δstar sstar hstar τ : F}
    (hB : IsTypeIIIPlusBasicSeq P δ s h δstar sstar hstar τ) : P.IsAdmissible := hB.2.2.2.1

/-- Parameter-array equation from `IsTypeIIIPlusBasicSeq`. -/
theorem IsTypeIIIPlusBasicSeq.paramArray_eq {P : ParamArray F d} {δ s h δstar sstar hstar τ : F}
    (hB : IsTypeIIIPlusBasicSeq P δ s h δstar sstar hstar τ) :
    P = typeIIIPlusParamArray δ s h δstar sstar hstar τ := hB.2.2.2.2

/-- Every parameter array satisfying `IsTypeIIIPlusBasicSeq` has type $\mathrm{III}^+$ and
fundamental constant $\beta = -2$. -/
theorem IsTypeIIIPlusBasicSeq.hasParamArrayType {P : ParamArray F d}
    {δ s h δstar sstar hstar τ : F}
    (hB : IsTypeIIIPlusBasicSeq P δ s h δstar sstar hstar τ) :
    HasParamArrayType P .typeIIIPlus ∧ P.fundConst hB.three_le = -2 := by
  have hadm := hB.paramArray_eq ▸ hB.isAdmissible
  rcases isAdmissible_and_typeIIIPlus_of_ineq hB.three_le hB.even hB.ringChar_ne_two
    hadm.1.1 hadm.1.2 hadm.2.1.1 hadm.2.1.2 with ⟨_, hT, hβ⟩
  rw [← hB.paramArray_eq] at hT
  have hβ' : P.fundConst hB.three_le = -2 := by
    exact (congrArg (fun Q : ParamArray F d ↦ Q.fundConst hB.three_le) hB.paramArray_eq).trans hβ
  exact ⟨hT, hβ'⟩

/-- Existence of a basic sequence for any admissible type-$\mathrm{III}^+$ parameter array. -/
theorem exists_isTypeIIIPlusBasicSeq {P : ParamArray F d} (hP : P.IsAdmissible)
    (hT : HasParamArrayType P .typeIIIPlus) :
    ∃ δ s h δstar sstar hstar τ : F, IsTypeIIIPlusBasicSeq P δ s h δstar sstar hstar τ := by
  obtain ⟨⟨δ, s, h, δstar, sstar, hstar, τ⟩, hPQ, _⟩ := existsUnique_typeIIIPlusParamArray hP hT
  rcases hT with ⟨hd, _, hc, heven⟩
  exact ⟨δ, s, h, δstar, sstar, hstar, τ, hd, heven, hc, hP, hPQ⟩

/-- Uniqueness of the basic sequence of a type-$\mathrm{III}^+$ parameter array. -/
theorem IsTypeIIIPlusBasicSeq.eq {P : ParamArray F d}
    {δ₁ s₁ h₁ δstar₁ sstar₁ hstar₁ τ₁ δ₂ s₂ h₂ δstar₂ sstar₂ hstar₂ τ₂ : F}
    (hB₁ : IsTypeIIIPlusBasicSeq P δ₁ s₁ h₁ δstar₁ sstar₁ hstar₁ τ₁)
    (hB₂ : IsTypeIIIPlusBasicSeq P δ₂ s₂ h₂ δstar₂ sstar₂ hstar₂ τ₂) :
    δ₁ = δ₂ ∧ s₁ = s₂ ∧ h₁ = h₂ ∧ δstar₁ = δstar₂ ∧ sstar₁ = sstar₂ ∧ hstar₁ = hstar₂ ∧
      τ₁ = τ₂ := by
  rcases rstTypeIIIPlus_denom_ne_zero hB₁.isAdmissible hB₁.hasParamArrayType.1 with ⟨hd_ne, _⟩
  exact typeIIIPlusParamArray_injective hB₁.three_le hB₁.ringChar_ne_two hd_ne
    (hB₁.paramArray_eq.symm.trans hB₂.paramArray_eq)

/-- Two type-$\mathrm{III}^+$ parameter arrays sharing $\theta^*$ share $(\delta^*, s^*, h^*)$. -/
theorem IsTypeIIIPlusBasicSeq.star_eq_of_thetaStar_eq {P P' : ParamArray F d}
    {δ s h δstar sstar hstar τ δ' s' h' δstar' sstar' hstar' τ' : F}
    (hB : IsTypeIIIPlusBasicSeq P δ s h δstar sstar hstar τ)
    (hB' : IsTypeIIIPlusBasicSeq P' δ' s' h' δstar' sstar' hstar' τ')
    (hθs : P'.thetaStar = P.thetaStar) :
    δstar' = δstar ∧ sstar' = sstar ∧ hstar' = hstar := by
  have heq :
      (typeIIIPlusParamArray (d := d) δstar' sstar' hstar' δ' s' h' τ').theta =
        (typeIIIPlusParamArray (d := d) δstar sstar hstar δ s h τ).theta := by
    change (typeIIIPlusParamArray (d := d) δ' s' h' δstar' sstar' hstar' τ').thetaStar =
      (typeIIIPlusParamArray (d := d) δ s h δstar sstar hstar τ).thetaStar
    rwa [← hB'.paramArray_eq, ← hB.paramArray_eq]
  exact typeIIIPlus_scalars_unique_theta hB.three_le hB.ringChar_ne_two heq

/-- Explicit characterization of injectivity of $\theta, \theta^*$ and nonvanishing of
$\varphi, \phi$ for `typeIIIPlusParamArray δ s h δstar sstar hstar τ` ($d \ge 3$ even,
$\mathrm{char}(F) \neq 2$). -/
theorem typeIIIPlusParamArray_ineq_iff (hd : 3 ≤ d) (heven : Even d) (hc : ringChar F ≠ 2)
    (δ s h δstar sstar hstar τ : F) :
    ((Function.Injective (typeIIIPlusParamArray (d := d) δ s h δstar sstar hstar τ).theta ∧
        Function.Injective (typeIIIPlusParamArray (d := d) δ s h δstar sstar hstar τ).thetaStar) ∧
      (∀ k : Fin d, (typeIIIPlusParamArray (d := d) δ s h δstar sstar hstar τ).varphi k ≠ 0) ∧
      (∀ k : Fin d, (typeIIIPlusParamArray (d := d) δ s h δstar sstar hstar τ).phi k ≠ 0)) ↔
      (ringChar F = 0 ∨ d / 2 < ringChar F) ∧
      (h ≠ 0 ∧ hstar ≠ 0) ∧
      (∀ m : ℤ, Odd m → 1 - (d : ℤ) ≤ m → m ≤ (d : ℤ) - 1 → 2 * s ≠ (m : F) * h) ∧
      (∀ m : ℤ, Odd m → 1 - (d : ℤ) ≤ m → m ≤ (d : ℤ) - 1 → 2 * sstar ≠ (m : F) * hstar) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ d → Even i →
        τ ≠ s * hstar + sstar * h + h * hstar * ((i : F) - ((d : F) + 1) / 2)) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ d → Odd i →
        τ ≠ -s * hstar - sstar * h - h * hstar * ((i : F) - ((d : F) + 1) / 2)) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ d → Even i →
        τ ≠ s * hstar - sstar * h - h * hstar * ((i : F) - ((d : F) + 1) / 2)) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ d → Odd i →
        τ ≠ -s * hstar + sstar * h + h * hstar * ((i : F) - ((d : F) + 1) / 2)) := by
  let P := typeIIIPlusParamArray (d := d) δ s h δstar sstar hstar τ
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hc
  have hd_eq : d = 2 * (d / 2) := (Nat.mul_div_cancel' (even_iff_two_dvd.mp heven)).symm
  constructor
  · rintro ⟨⟨hθ, hθs⟩, hφ, hϕ⟩
    rcases isAdmissible_and_typeIIIPlus_of_ineq hd heven hc hθ hθs hφ hϕ with ⟨hadm, hT, _⟩
    have hcb := ringChar_eq_zero_or_div_two_lt_of_typeIIIPlus hadm hT
    have hh : h ≠ 0 := by
      have hne := sub_ne_zero.mpr (hθ.ne (show (⟨2, by omega⟩ : Fin (d + 1)) ≠ 0 by simp))
      rw [typeIIIPlusParamArray_theta_sub hc] at hne
      simp only [Fin.val_zero, show Even (2 : ℕ) by decide, Even.zero, ↓reduceIte,
        Nat.cast_ofNat, Nat.cast_zero, sub_zero] at hne
      exact left_ne_zero_of_mul hne
    have hhs : hstar ≠ 0 := by
      have hne := sub_ne_zero.mpr (hθs.ne (show (⟨2, by omega⟩ : Fin (d + 1)) ≠ 0 by simp))
      rw [typeIIIPlusParamArray_thetaStar_sub hc] at hne
      simp only [Fin.val_zero, show Even (2 : ℕ) by decide, Even.zero, ↓reduceIte,
        Nat.cast_ofNat, Nat.cast_zero, sub_zero] at hne
      exact left_ne_zero_of_mul hne
    have hs_cond : ∀ (s₀ h₀ : F),
        Function.Injective (typeIIIPlusParamArray (d := d) δ s₀ h₀ δstar sstar hstar τ).theta →
        ∀ m : ℤ, Odd m → 1 - (d : ℤ) ≤ m → m ≤ (d : ℤ) - 1 → 2 * s₀ ≠ (m : F) * h₀ := by
      intro s₀ h₀ hinj m hm_odd hm_lo hm_hi heq_s
      have hdm_odd : Odd ((d : ℤ) - m) := by
        rcases heven with ⟨r, hr⟩
        rcases hm_odd with ⟨u, rfl⟩
        exact ⟨(r : ℤ) - u - 1, by omega⟩
      rcases hdm_odd with ⟨c_int, hc_int⟩
      have hc_nn : 0 ≤ c_int := by omega
      let c : ℕ := c_int.toNat
      have hc_bound : c ≤ d - 1 := by omega
      have hdm_eq : (d : ℤ) - m = 2 * (c : ℤ) + 1 := by omega
      let a : ℕ := min c (d / 2)
      let b : ℕ := c - a
      have ha_le : 2 * a ≤ d := by omega
      have hb_le : 2 * b + 1 ≤ d := by omega
      have hab_sum : (2 * a : ℤ) + (2 * b + 1 : ℤ) - (d : ℤ) = -m := by omega
      let i_fin : Fin (d + 1) := ⟨2 * a, by omega⟩
      let j_fin : Fin (d + 1) := ⟨2 * b + 1, by omega⟩
      have hij_ne : i_fin ≠ j_fin := Fin.ne_of_val_ne (by simp [i_fin, j_fin]; omega)
      have hdiff := hinj.ne hij_ne
      apply hdiff; apply sub_eq_zero.mp
      rw [typeIIIPlusParamArray_theta_sub hc]
      have hi_ev : Even (i_fin : ℕ) := ⟨a, by simp [i_fin]; omega⟩
      have hj_nev : ¬ Even (j_fin : ℕ) :=
        Nat.not_even_iff_odd.mpr ⟨b, by simp [j_fin]⟩
      simp only [hi_ev, hj_nev, ↓reduceIte]
      have hcast : ((i_fin : ℕ) : F) + ((j_fin : ℕ) : F) - (d : F) = -(m : F) := by
        have := congrArg (Int.cast : ℤ → F) hab_sum
        simpa [i_fin, j_fin] using this
      rw [hcast]
      linear_combination heq_s
    refine ⟨hcb, ⟨hh, hhs⟩, hs_cond s h hθ, ?_, ?_, ?_, ?_, ?_⟩
    · intro m hm_odd hm_lo hm_hi
      have hθs' : Function.Injective
          (typeIIIPlusParamArray (d := d) δ sstar hstar δstar sstar hstar τ).theta := by
        intro i j hij
        apply hθs
        have hsub := sub_eq_zero.mpr hij
        rw [typeIIIPlusParamArray_theta_sub hc] at hsub
        apply sub_eq_zero.mp
        rw [typeIIIPlusParamArray_thetaStar_sub hc]
        exact hsub
      exact hs_cond sstar hstar hθs' m hm_odd hm_lo hm_hi
    · intro i hi1 hid hi_ev hτ_eq
      have hk := hφ ⟨i - 1, by omega⟩
      simp only [typeIIIPlusParamArray_varphi, show i - 1 + 1 = i by omega, hi_ev,
        ↓reduceIte] at hk
      exact hk (by rw [hτ_eq]; ring)
    · intro i hi1 hid hi_odd hτ_eq
      have hk := hφ ⟨i - 1, by omega⟩
      simp only [typeIIIPlusParamArray_varphi, show i - 1 + 1 = i by omega,
        Nat.not_even_iff_odd.mpr hi_odd, ↓reduceIte] at hk
      exact hk (by rw [hτ_eq]; ring)
    · intro i hi1 hid hi_ev hτ_eq
      have hk := hϕ ⟨i - 1, by omega⟩
      simp only [typeIIIPlusParamArray_phi, show i - 1 + 1 = i by omega, hi_ev,
        ↓reduceIte] at hk
      exact hk (by rw [hτ_eq]; ring)
    · intro i hi1 hid hi_odd hτ_eq
      have hk := hϕ ⟨i - 1, by omega⟩
      simp only [typeIIIPlusParamArray_phi, show i - 1 + 1 = i by omega,
        Nat.not_even_iff_odd.mpr hi_odd, ↓reduceIte] at hk
      exact hk (by rw [hτ_eq]; ring)
  · rintro ⟨hcb, ⟨hh, hhs⟩, hs_ne, hss_ne, hτ1, hτ2, hτ3, hτ4⟩
    have hinj_gen : ∀ (δ₀ s₀ h₀ : F), h₀ ≠ 0 →
        (∀ m : ℤ, Odd m → 1 - (d : ℤ) ≤ m → m ≤ (d : ℤ) - 1 → 2 * s₀ ≠ (m : F) * h₀) →
        Function.Injective
          (typeIIIPlusParamArray (d := d) δ₀ s₀ h₀ δstar sstar hstar τ).theta := by
      intro δ₀ s₀ h₀ hh₀ hs₀ i j hij
      by_contra hij_ne
      have hval_ne : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij_ne
      have hsub :
          (typeIIIPlusParamArray (d := d) δ₀ s₀ h₀ δstar sstar hstar τ).theta i -
            (typeIIIPlusParamArray (d := d) δ₀ s₀ h₀ δstar sstar hstar τ).theta j = 0 :=
        sub_eq_zero.mpr hij
      rw [typeIIIPlusParamArray_theta_sub hc] at hsub
      have hsame_par : ∀ {u v : ℕ}, u < v → v ≤ d → (Even u ↔ Even v) →
          ((v : F) - (u : F)) ≠ 0 := by
        intro u v huv hvd hpar
        have hdiff_ev : Even (v - u) := by
          rcases Nat.even_or_odd u with hu | hu
          · rcases hpar.mp hu with ⟨b, rfl⟩; rcases hu with ⟨a, rfl⟩; exact ⟨b - a, by omega⟩
          · have hv_odd : Odd v := Nat.not_even_iff_odd.mp
              (mt hpar.mpr (Nat.not_even_iff_odd.mpr hu))
            rcases hv_odd with ⟨b, rfl⟩; rcases hu with ⟨a, rfl⟩; exact ⟨b - a, by omega⟩
        have hcast : ((v - u : ℕ) : F) = (v : F) - (u : F) := Nat.cast_sub (by omega)
        rw [← hcast]
        exact even_natCast_ne_zero_of_char_bound heven hc hcb hdiff_ev (by omega) (by omega)
      by_cases hi_ev : Even (i : ℕ) <;> by_cases hj_ev : Even (j : ℕ)
      · simp only [hi_ev, hj_ev, ↓reduceIte] at hsub
        have h0 := (mul_eq_zero.mp hsub).resolve_left hh₀
        rcases lt_or_gt_of_ne hval_ne with hlt | hgt
        · exact hsame_par hlt (by omega) (iff_of_true hi_ev hj_ev) (by linear_combination -h0)
        · exact hsame_par hgt (by omega) (iff_of_true hj_ev hi_ev) h0
      · simp only [hi_ev, hj_ev, ↓reduceIte] at hsub
        have hj_odd : Odd (j : ℕ) := Nat.not_even_iff_odd.mp hj_ev
        have hj_bounds : 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ d - 1 := by
          rcases heven with ⟨r, hr⟩; rcases hj_odd with ⟨b, hb⟩; omega
        let m : ℤ := (d : ℤ) - (i : ℕ) - (j : ℕ)
        have hm_odd : Odd m := by
          rcases heven with ⟨r, hr⟩; rcases hi_ev with ⟨a, ha⟩; rcases hj_odd with ⟨b, hb⟩
          exact ⟨(r : ℤ) - a - b - 1, by omega⟩
        apply hs₀ m hm_odd (by omega) (by omega)
        have hm_cast : (m : F) = (d : F) - (i : F) - (j : F) := by simp [m]
        rw [hm_cast]; linear_combination hsub
      · simp only [hi_ev, hj_ev, ↓reduceIte, neg_eq_zero] at hsub
        have hi_odd : Odd (i : ℕ) := Nat.not_even_iff_odd.mp hi_ev
        have hi_bounds : 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ d - 1 := by
          rcases heven with ⟨r, hr⟩; rcases hi_odd with ⟨a, ha⟩; omega
        let m : ℤ := (d : ℤ) - (i : ℕ) - (j : ℕ)
        have hm_odd : Odd m := by
          rcases heven with ⟨r, hr⟩; rcases hi_odd with ⟨a, ha⟩; rcases hj_ev with ⟨b, hb⟩
          exact ⟨(r : ℤ) - a - b - 1, by omega⟩
        apply hs₀ m hm_odd (by omega) (by omega)
        have hm_cast : (m : F) = (d : F) - (i : F) - (j : F) := by simp [m]
        rw [hm_cast]; linear_combination hsub
      · simp only [hi_ev, hj_ev, ↓reduceIte] at hsub
        have h0 := (mul_eq_zero.mp hsub).resolve_left hh₀
        rcases lt_or_gt_of_ne hval_ne with hlt | hgt
        · exact hsame_par hlt (by omega) (iff_of_false hi_ev hj_ev) h0
        · exact hsame_par hgt (by omega) (iff_of_false hj_ev hi_ev) (by linear_combination -h0)
    have hθ_inj : Function.Injective P.theta := hinj_gen δ s h hh hs_ne
    have hθs_inj : Function.Injective P.thetaStar := hinj_gen δstar sstar hstar hhs hss_ne
    refine ⟨⟨hθ_inj, hθs_inj⟩, fun k ↦ ?_, fun k ↦ ?_⟩
    · rw [typeIIIPlusParamArray_varphi]; dsimp only
      rcases Nat.even_or_odd ((k : ℕ) + 1) with hm_ev | hm_odd
      · simp only [hm_ev, ↓reduceIte]
        refine mul_ne_zero
          (even_natCast_ne_zero_of_char_bound heven hc hcb hm_ev (by omega) (by omega))
          (fun h0 ↦ hτ1 ((k : ℕ) + 1) (by omega) (by omega) hm_ev (by linear_combination h0))
      · simp only [Nat.not_even_iff_odd.mpr hm_odd, ↓reduceIte]
        have hdm_ev : Even (d + 1 - ((k : ℕ) + 1)) := by
          rcases heven with ⟨r, hr⟩; rcases hm_odd with ⟨u, hu⟩
          exact ⟨r - u, by omega⟩
        have hdm_ne : ((d : F) - (((k : ℕ) + 1 : ℕ) : F) + 1) ≠ 0 := by
          have hcast : ((d + 1 - ((k : ℕ) + 1) : ℕ) : F) =
              (d : F) - (((k : ℕ) + 1 : ℕ) : F) + 1 := by
            have : (k : ℕ) + 1 ≤ d + 1 := by omega
            rw [Nat.cast_sub this, Nat.cast_add, Nat.cast_one]; ring
          rw [← hcast]
          exact even_natCast_ne_zero_of_char_bound heven hc hcb hdm_ev (by omega) (by omega)
        exact mul_ne_zero hdm_ne
          (fun h0 ↦ hτ2 ((k : ℕ) + 1) (by omega) (by omega) hm_odd (by linear_combination h0))
    · rw [typeIIIPlusParamArray_phi]; dsimp only
      rcases Nat.even_or_odd ((k : ℕ) + 1) with hm_ev | hm_odd
      · simp only [hm_ev, ↓reduceIte]
        refine mul_ne_zero
          (even_natCast_ne_zero_of_char_bound heven hc hcb hm_ev (by omega) (by omega))
          (fun h0 ↦ hτ3 ((k : ℕ) + 1) (by omega) (by omega) hm_ev (by linear_combination h0))
      · simp only [Nat.not_even_iff_odd.mpr hm_odd, ↓reduceIte]
        have hdm_ev : Even (d + 1 - ((k : ℕ) + 1)) := by
          rcases heven with ⟨r, hr⟩; rcases hm_odd with ⟨u, hu⟩
          exact ⟨r - u, by omega⟩
        have hdm_ne : ((d : F) - (((k : ℕ) + 1 : ℕ) : F) + 1) ≠ 0 := by
          have hcast : ((d + 1 - ((k : ℕ) + 1) : ℕ) : F) =
              (d : F) - (((k : ℕ) + 1 : ℕ) : F) + 1 := by
            have : (k : ℕ) + 1 ≤ d + 1 := by omega
            rw [Nat.cast_sub this, Nat.cast_add, Nat.cast_one]; ring
          rw [← hcast]
          exact even_natCast_ne_zero_of_char_bound heven hc hcb hdm_ev (by omega) (by omega)
        exact mul_ne_zero hdm_ne
          (fun h0 ↦ hτ4 ((k : ℕ) + 1) (by omega) (by omega) hm_odd (by linear_combination h0))

/-- Explicit parameter-inequality characterization of admissibility for
`typeIIIPlusParamArray δ s h δstar sstar hstar τ` ($d \ge 3$ even, $\mathrm{char}(F) \neq 2$). -/
theorem isAdmissible_typeIIIPlusParamArray_iff (hd : 3 ≤ d) (heven : Even d)
    (hc : ringChar F ≠ 2) (δ s h δstar sstar hstar τ : F) :
    (typeIIIPlusParamArray (d := d) δ s h δstar sstar hstar τ).IsAdmissible ↔
      (ringChar F = 0 ∨ d / 2 < ringChar F) ∧
      (h ≠ 0 ∧ hstar ≠ 0) ∧
      (∀ m : ℤ, Odd m → 1 - (d : ℤ) ≤ m → m ≤ (d : ℤ) - 1 → 2 * s ≠ (m : F) * h) ∧
      (∀ m : ℤ, Odd m → 1 - (d : ℤ) ≤ m → m ≤ (d : ℤ) - 1 → 2 * sstar ≠ (m : F) * hstar) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ d → Even i →
        τ ≠ s * hstar + sstar * h + h * hstar * ((i : F) - ((d : F) + 1) / 2)) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ d → Odd i →
        τ ≠ -s * hstar - sstar * h - h * hstar * ((i : F) - ((d : F) + 1) / 2)) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ d → Even i →
        τ ≠ s * hstar - sstar * h - h * hstar * ((i : F) - ((d : F) + 1) / 2)) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ d → Odd i →
        τ ≠ -s * hstar + sstar * h + h * hstar * ((i : F) - ((d : F) + 1) / 2)) := by
  rw [← typeIIIPlusParamArray_ineq_iff hd heven hc]
  exact ⟨fun hadm ↦ ⟨hadm.1, hadm.2.1⟩,
    fun ⟨⟨hθ, hθs⟩, hφ, hϕ⟩ ↦
      (isAdmissible_and_typeIIIPlus_of_ineq hd heven hc hθ hθs hφ hϕ).1⟩

/-- Parameter-inequality projections (`h ≠ 0`, `hstar ≠ 0`, `(d : F) ≠ 0`, and characteristic
bound) from `IsTypeIIIPlusBasicSeq`. -/
theorem IsTypeIIIPlusBasicSeq.ne_zero {P : ParamArray F d} {δ s h δstar sstar hstar τ : F}
    (hB : IsTypeIIIPlusBasicSeq P δ s h δstar sstar hstar τ) :
    (ringChar F = 0 ∨ d / 2 < ringChar F) ∧ h ≠ 0 ∧ hstar ≠ 0 ∧ (d : F) ≠ 0 ∧ (2 : F) ≠ 0 ∧
      (4 : F) ≠ 0 := by
  have hadm := hB.paramArray_eq ▸ hB.isAdmissible
  rcases (isAdmissible_typeIIIPlusParamArray_iff hB.three_le hB.even hB.ringChar_ne_two
    δ s h δstar sstar hstar τ).mp hadm with ⟨hcb, ⟨hh, hhs⟩, -⟩
  rcases rstTypeIIIPlus_denom_ne_zero hB.isAdmissible hB.hasParamArrayType.1 with ⟨hd_ne, h4_ne⟩
  exact ⟨hcb, hh, hhs, hd_ne, two_ne_zero_of_ringChar_ne_two hB.ringChar_ne_two, h4_ne⟩

/-- Odd-index nondegeneracy projections `2 * s ≠ m * h` and `2 * sstar ≠ m * hstar` from
`IsTypeIIIPlusBasicSeq`. -/
theorem IsTypeIIIPlusBasicSeq.two_mul_s_ne {P : ParamArray F d} {δ s h δstar sstar hstar τ : F}
    (hB : IsTypeIIIPlusBasicSeq P δ s h δstar sstar hstar τ) {m : ℤ} (hm_odd : Odd m)
    (hm_lo : 1 - (d : ℤ) ≤ m) (hm_hi : m ≤ (d : ℤ) - 1) :
    2 * s ≠ (m : F) * h ∧ 2 * sstar ≠ (m : F) * hstar := by
  have hadm := hB.paramArray_eq ▸ hB.isAdmissible
  rcases (isAdmissible_typeIIIPlusParamArray_iff hB.three_le hB.even hB.ringChar_ne_two
    δ s h δstar sstar hstar τ).mp hadm with ⟨_, _, hs, hss, -⟩
  exact ⟨hs m hm_odd hm_lo hm_hi, hss m hm_odd hm_lo hm_hi⟩

/-- Action of `ParamArray.down` on `typeIIIPlusParamArray` when $d$ is even and
$\mathrm{char}(F) \neq 2$. -/
theorem typeIIIPlusParamArray_down (heven : Even d) (hc : ringChar F ≠ 2)
    (δ s h δstar sstar hstar τ : F) :
    (typeIIIPlusParamArray (d := d) δ s h δstar sstar hstar τ).down =
      typeIIIPlusParamArray (d := d) δ s h δstar sstar (-hstar) τ := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hc
  rw [ParamArray.down_def]
  ext i
  · rfl
  · simp only [Function.comp_apply, typeIIIPlusParamArray_thetaStar]
    have hrev_val : ((Fin.rev i : Fin (d + 1)) : ℕ) = d - (i : ℕ) := by
      have := Fin.val_rev i; omega
    have hpar : Even ((Fin.rev i : Fin (d + 1)) : ℕ) ↔ Even (i : ℕ) := by
      rw [hrev_val]; exact even_sub_iff_of_even heven (by omega)
    have hcast : (((Fin.rev i : Fin (d + 1)) : ℕ) : F) = (d : F) - (i : F) := by
      rw [hrev_val, Nat.cast_sub (by omega)]
    by_cases hi : Even (i : ℕ)
    · simp only [hpar.mpr hi, hi, ↓reduceIte, hcast]; field_simp; ring
    · simp only [show ¬ Even ((Fin.rev i : Fin (d + 1)) : ℕ) from mt hpar.mp hi, hi, ↓reduceIte,
        hcast]
      field_simp; ring
  · simp only [Function.comp_apply, typeIIIPlusParamArray_phi, typeIIIPlusParamArray_varphi]
    have hi_lt : (i : ℕ) < d := i.isLt
    have hrev_m : ((Fin.rev i : Fin d) : ℕ) + 1 = d - (i : ℕ) := by
      have := Fin.val_rev i; omega
    have hcast : (((Fin.rev i : Fin d) : ℕ) + 1 : F) = (d : F) - (i : F) := by
      have h := congrArg (Nat.cast : ℕ → F) hrev_m
      simpa [Nat.cast_sub (by omega : (i : ℕ) ≤ d)] using h
    rcases Nat.even_or_odd ((i : ℕ) + 1) with hm_ev | hm_odd
    · have hrev_nev : ¬ Even (((Fin.rev i : Fin d) : ℕ) + 1) := by
        rw [hrev_m]; rcases heven with ⟨r, hr⟩; rcases hm_ev with ⟨u, hu⟩
        exact Nat.not_even_iff_odd.mpr ⟨r - u, by omega⟩
      simp only [hrev_nev, hm_ev, ↓reduceIte, Nat.cast_add, Nat.cast_one] at hcast ⊢
      rw [hcast]; field_simp; ring
    · have hm_nev : ¬ Even ((i : ℕ) + 1) := Nat.not_even_iff_odd.mpr hm_odd
      have hrev_ev : Even (((Fin.rev i : Fin d) : ℕ) + 1) := by
        rw [hrev_m]; rcases heven with ⟨r, hr⟩; rcases hm_odd with ⟨u, hu⟩
        exact ⟨r - u, by omega⟩
      simp only [hrev_ev, hm_nev, ↓reduceIte, Nat.cast_add, Nat.cast_one] at hcast ⊢
      rw [hcast]; field_simp; ring
  · simp only [Function.comp_apply, typeIIIPlusParamArray_varphi, typeIIIPlusParamArray_phi]
    have hi_lt : (i : ℕ) < d := i.isLt
    have hrev_m : ((Fin.rev i : Fin d) : ℕ) + 1 = d - (i : ℕ) := by
      have := Fin.val_rev i; omega
    have hcast : (((Fin.rev i : Fin d) : ℕ) + 1 : F) = (d : F) - (i : F) := by
      have h := congrArg (Nat.cast : ℕ → F) hrev_m
      simpa [Nat.cast_sub (by omega : (i : ℕ) ≤ d)] using h
    rcases Nat.even_or_odd ((i : ℕ) + 1) with hm_ev | hm_odd
    · have hrev_nev : ¬ Even (((Fin.rev i : Fin d) : ℕ) + 1) := by
        rw [hrev_m]; rcases heven with ⟨r, hr⟩; rcases hm_ev with ⟨u, hu⟩
        exact Nat.not_even_iff_odd.mpr ⟨r - u, by omega⟩
      simp only [hrev_nev, hm_ev, ↓reduceIte, Nat.cast_add, Nat.cast_one] at hcast ⊢
      rw [hcast]; field_simp; ring
    · have hm_nev : ¬ Even ((i : ℕ) + 1) := Nat.not_even_iff_odd.mpr hm_odd
      have hrev_ev : Even (((Fin.rev i : Fin d) : ℕ) + 1) := by
        rw [hrev_m]; rcases heven with ⟨r, hr⟩; rcases hm_odd with ⟨u, hu⟩
        exact ⟨r - u, by omega⟩
      simp only [hrev_ev, hm_nev, ↓reduceIte, Nat.cast_add, Nat.cast_one] at hcast ⊢
      rw [hcast]; field_simp; ring

/-- Action of `ParamArray.ddown` on `typeIIIPlusParamArray` when $d$ is even and
$\mathrm{char}(F) \neq 2$. -/
theorem typeIIIPlusParamArray_ddown (heven : Even d) (hc : ringChar F ≠ 2)
    (δ s h δstar sstar hstar τ : F) :
    (typeIIIPlusParamArray (d := d) δ s h δstar sstar hstar τ).ddown =
      typeIIIPlusParamArray (d := d) δ s (-h) δstar sstar hstar τ := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hc
  rw [ParamArray.ddown_def]
  ext i
  · simp only [Function.comp_apply, typeIIIPlusParamArray_theta]
    have hrev_val : ((Fin.rev i : Fin (d + 1)) : ℕ) = d - (i : ℕ) := by
      have := Fin.val_rev i; omega
    have hpar : Even ((Fin.rev i : Fin (d + 1)) : ℕ) ↔ Even (i : ℕ) := by
      rw [hrev_val]; exact even_sub_iff_of_even heven (by omega)
    have hcast : (((Fin.rev i : Fin (d + 1)) : ℕ) : F) = (d : F) - (i : F) := by
      rw [hrev_val, Nat.cast_sub (by omega)]
    by_cases hi : Even (i : ℕ)
    · simp only [hpar.mpr hi, hi, ↓reduceIte, hcast]; field_simp; ring
    · simp only [show ¬ Even ((Fin.rev i : Fin (d + 1)) : ℕ) from mt hpar.mp hi, hi, ↓reduceIte,
        hcast]
      field_simp; ring
  · rfl
  · simp only [typeIIIPlusParamArray_phi, typeIIIPlusParamArray_varphi]
    split_ifs <;> ring
  · simp only [typeIIIPlusParamArray_varphi, typeIIIPlusParamArray_phi]
    split_ifs <;> ring

/-- Action of `ParamArray.affine` on `typeIIIPlusParamArray`. -/
theorem typeIIIPlusParamArray_affine (δ s h δstar sstar hstar τ ξ ζ ξstar ζstar : F) :
    (typeIIIPlusParamArray (d := d) δ s h δstar sstar hstar τ).affine ξ ζ ξstar ζstar =
      typeIIIPlusParamArray (d := d) (ξ * δ + ζ) (ξ * s) (ξ * h) (ξstar * δstar + ζstar)
        (ξstar * sstar) (ξstar * hstar) (ξ * ξstar * τ) := by
  rw [ParamArray.affine_def]
  ext i <;> simp only [typeIIIPlusParamArray_theta, typeIIIPlusParamArray_thetaStar,
    typeIIIPlusParamArray_varphi, typeIIIPlusParamArray_phi] <;> (split_ifs <;> ring)

/-- Action of `ParamArray.down` on `IsTypeIIIPlusBasicSeq`. -/
theorem IsTypeIIIPlusBasicSeq.down {P : ParamArray F d} {δ s h δstar sstar hstar τ : F}
    (hB : IsTypeIIIPlusBasicSeq P δ s h δstar sstar hstar τ) :
    IsTypeIIIPlusBasicSeq P.down δ s h δstar sstar (-hstar) τ := by
  refine ⟨hB.three_le, hB.even, hB.ringChar_ne_two, hB.isAdmissible.down, ?_⟩
  rw [hB.paramArray_eq, typeIIIPlusParamArray_down hB.even hB.ringChar_ne_two]

/-- Action of `ParamArray.ddown` on `IsTypeIIIPlusBasicSeq`. -/
theorem IsTypeIIIPlusBasicSeq.ddown {P : ParamArray F d} {δ s h δstar sstar hstar τ : F}
    (hB : IsTypeIIIPlusBasicSeq P δ s h δstar sstar hstar τ) :
    IsTypeIIIPlusBasicSeq P.ddown δ s (-h) δstar sstar hstar τ := by
  refine ⟨hB.three_le, hB.even, hB.ringChar_ne_two, hB.isAdmissible.ddown, ?_⟩
  rw [hB.paramArray_eq, typeIIIPlusParamArray_ddown hB.even hB.ringChar_ne_two]

/-- Action of `ParamArray.affine` on `IsTypeIIIPlusBasicSeq`. -/
theorem IsTypeIIIPlusBasicSeq.affine {P : ParamArray F d} {δ s h δstar sstar hstar τ : F}
    (hB : IsTypeIIIPlusBasicSeq P δ s h δstar sstar hstar τ)
    {ξ ξstar : F} (ζ ζstar : F) (hξ : ξ ≠ 0) (hξstar : ξstar ≠ 0) :
    IsTypeIIIPlusBasicSeq (P.affine ξ ζ ξstar ζstar) (ξ * δ + ζ) (ξ * s) (ξ * h)
      (ξstar * δstar + ζstar) (ξstar * sstar) (ξstar * hstar) (ξ * ξstar * τ) := by
  refine ⟨hB.three_le, hB.even, hB.ringChar_ne_two, hB.isAdmissible.affine ζ ζstar hξ hξstar, ?_⟩
  rw [hB.paramArray_eq, typeIIIPlusParamArray_affine]

/-- Closed-form invariant value $\kappa = 4 h^2$ for any parameter array with
`IsTypeIIIPlusBasicSeq`. -/
theorem IsTypeIIIPlusBasicSeq.invVal_eq {P : ParamArray F d} {δ s h δstar sstar hstar τ : F}
    (hB : IsTypeIIIPlusBasicSeq P δ s h δstar sstar hstar τ) (hd : 3 ≤ d) :
    P.invVal hd = 4 * h ^ 2 := by
  have hβ : P.fundConst hd = -2 := hB.hasParamArrayType.2
  rw [hB.isAdmissible.invVal_eq hd 1 le_rfl (by omega), hβ]
  have h02 : P.theta ⟨1 - 1, by omega⟩ - P.theta ⟨1 + 1, by omega⟩ = -2 * h := by
    rw [hB.paramArray_eq, typeIIIPlusParamArray_theta_sub hB.ringChar_ne_two]
    simp only [Nat.sub_self, show Even (0 : ℕ) by decide, show Even (1 + 1) by decide, ↓reduceIte,
      Nat.cast_zero, Nat.cast_add, Nat.cast_one]
    ring
  rw [h02]; ring

/-- Every admissible type-$\mathrm{III}^+$ parameter array satisfies `SatisfiesRSTEquation` with
coefficients `(rstRTypeIIIPlus d, rstSTypeIIIPlus d, rstTTypeIIIPlus d)`. -/
theorem satisfiesRSTEquation_typeIIIPlus {P : ParamArray F d} (hd : 3 ≤ d)
    (hP : P.IsAdmissible) (hT : HasParamArrayType P .typeIIIPlus) :
    SatisfiesRSTEquation P hd (rstRTypeIIIPlus d) (rstSTypeIIIPlus d) (rstTTypeIIIPlus d) := by
  obtain ⟨δ, s, h, δstar, sstar, hstar, τ, hB⟩ := exists_isTypeIIIPlusBasicSeq hP hT
  rcases hB.ne_zero with ⟨_, _, _, hd_ne, h2_ne, h4_ne⟩
  have hc := hB.ringChar_ne_two
  have heven := hB.even
  rw [satisfiesRSTEquation_def]
  intro k
  have hden1 : P.thetaStar k.castSucc - P.thetaStar (Fin.last d) ≠ 0 :=
    sub_ne_zero.mpr (hP.1.2.ne (Fin.ne_of_val_ne (by simp [Fin.val_castSucc]; omega)))
  have hden2 : P.thetaStar k.succ - P.thetaStar 0 ≠ 0 :=
    sub_ne_zero.mpr (hP.1.2.ne (Fin.succ_ne_zero k))
  have hden3 : P.thetaStar (Fin.last d) - P.thetaStar k.castSucc ≠ 0 :=
    sub_ne_zero.mpr (hP.1.2.ne (Fin.ne_of_val_ne (by simp [Fin.val_castSucc]; omega)))
  have hden0d : P.thetaStar 0 - P.thetaStar (Fin.last d) ≠ 0 :=
    sub_ne_zero.mpr (hP.1.2.ne (Fin.ne_of_val_ne (by simp; omega)))
  rw [hB.invVal_eq hd, rstRTypeIIIPlus_def, rstSTypeIIIPlus_def, rstTTypeIIIPlus_def]
  have hm0 : ¬ Even ((0 : ℕ) + 1) := by decide
  have hmd_val : d - 1 + 1 = d := by omega
  rcases Nat.even_or_odd (k : ℕ) with hk_ev | hk_odd
  · have hk1 : ¬ Even ((k : ℕ) + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hk_ev
    simp only [hk1, ↓reduceIte]
    field_simp
    rw [hB.paramArray_eq]
    rw [typeIIIPlusParamArray_thetaStar_sub hc, typeIIIPlusParamArray_thetaStar_sub hc,
      typeIIIPlusParamArray_thetaStar_sub hc, typeIIIPlusParamArray_thetaStar_sub hc]
    simp only [typeIIIPlusParamArray_varphi, typeIIIPlusParamArray_phi, Fin.val_castSucc,
      Fin.val_succ, Fin.val_zero, Fin.val_last, hmd_val, hk_ev, hk1, Even.zero, heven, hm0,
      ↓reduceIte, Nat.cast_zero, Nat.cast_add, Nat.cast_one]
    field_simp; ring
  · have hk_nev : ¬ Even (k : ℕ) := Nat.not_even_iff_odd.mpr hk_odd
    have hk1 : Even ((k : ℕ) + 1) := by rw [Nat.even_add_one]; exact hk_nev
    simp only [hk1, ↓reduceIte]
    field_simp
    rw [hB.paramArray_eq]
    rw [typeIIIPlusParamArray_thetaStar_sub hc, typeIIIPlusParamArray_thetaStar_sub hc,
      typeIIIPlusParamArray_thetaStar_sub hc, typeIIIPlusParamArray_thetaStar_sub hc]
    simp only [typeIIIPlusParamArray_varphi, typeIIIPlusParamArray_phi, Fin.val_castSucc,
      Fin.val_succ, Fin.val_zero, Fin.val_last, hmd_val, hk_nev, hk1, Even.zero, heven, hm0,
      ↓reduceIte, Nat.cast_zero, Nat.cast_add, Nat.cast_one]
    field_simp; ring

end TypeIIIPlusParamArray

section LeonardSysTypeIIIPlus

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {d : ℕ}

/-- Predicate stating that $(\delta, s, h, \delta^*, s^*, h^*, \tau)$ is the type-$\mathrm{III}^+$
basic sequence of the Leonard system $\Phi$. -/
def IsLeonardSysTypeIIIPlusBasicSeq {d : ℕ} (Φ : LeonardSys F V d)
    (δ s h δstar sstar hstar τ : F) : Prop :=
  IsTypeIIIPlusBasicSeq Φ.paramArray δ s h δstar sstar hstar τ

/-- Definitional expansion of `IsLeonardSysTypeIIIPlusBasicSeq`. -/
theorem isLeonardSysTypeIIIPlusBasicSeq_def (Φ : LeonardSys F V d)
    (δ s h δstar sstar hstar τ : F) :
    IsLeonardSysTypeIIIPlusBasicSeq Φ δ s h δstar sstar hstar τ ↔
      IsTypeIIIPlusBasicSeq Φ.paramArray δ s h δstar sstar hstar τ := Iff.rfl

/-- Diameter bound $3 \le d$ from `IsLeonardSysTypeIIIPlusBasicSeq`. -/
theorem IsLeonardSysTypeIIIPlusBasicSeq.three_le {Φ : LeonardSys F V d}
    {δ s h δstar sstar hstar τ : F}
    (hB : IsLeonardSysTypeIIIPlusBasicSeq Φ δ s h δstar sstar hstar τ) : 3 ≤ d :=
  IsTypeIIIPlusBasicSeq.three_le hB

/-- Even-diameter projection from `IsLeonardSysTypeIIIPlusBasicSeq`. -/
theorem IsLeonardSysTypeIIIPlusBasicSeq.even {Φ : LeonardSys F V d}
    {δ s h δstar sstar hstar τ : F}
    (hB : IsLeonardSysTypeIIIPlusBasicSeq Φ δ s h δstar sstar hstar τ) : Even d :=
  IsTypeIIIPlusBasicSeq.even hB

/-- Characteristic projection $\mathrm{char}(F) \neq 2$ from
`IsLeonardSysTypeIIIPlusBasicSeq`. -/
theorem IsLeonardSysTypeIIIPlusBasicSeq.ringChar_ne_two {Φ : LeonardSys F V d}
    {δ s h δstar sstar hstar τ : F}
    (hB : IsLeonardSysTypeIIIPlusBasicSeq Φ δ s h δstar sstar hstar τ) : ringChar F ≠ 2 :=
  IsTypeIIIPlusBasicSeq.ringChar_ne_two hB

/-- Parameter-array equation from `IsLeonardSysTypeIIIPlusBasicSeq`. -/
theorem IsLeonardSysTypeIIIPlusBasicSeq.paramArray_eq {Φ : LeonardSys F V d}
    {δ s h δstar sstar hstar τ : F}
    (hB : IsLeonardSysTypeIIIPlusBasicSeq Φ δ s h δstar sstar hstar τ) :
    Φ.paramArray = typeIIIPlusParamArray δ s h δstar sstar hstar τ :=
  IsTypeIIIPlusBasicSeq.paramArray_eq hB

/-- Every Leonard system satisfying `IsLeonardSysTypeIIIPlusBasicSeq` has type $\mathrm{III}^+$
and fundamental constant $\beta = -2$. -/
theorem IsLeonardSysTypeIIIPlusBasicSeq.hasLeonardSysType {Φ : LeonardSys F V d}
    {δ s h δstar sstar hstar τ : F}
    (hB : IsLeonardSysTypeIIIPlusBasicSeq Φ δ s h δstar sstar hstar τ) :
    HasLeonardSysType Φ .typeIIIPlus ∧ Φ.fundConst hB.three_le = -2 := by
  rcases IsTypeIIIPlusBasicSeq.hasParamArrayType hB with ⟨hT, hβ⟩
  exact ⟨hT, (Φ.fundConst_def hB.three_le).trans hβ⟩

/-- Existence of a basic sequence for any Leonard system of type $\mathrm{III}^+$. -/
theorem exists_isLeonardSysTypeIIIPlusBasicSeq {Φ : LeonardSys F V d}
    (hT : HasLeonardSysType Φ .typeIIIPlus) :
    ∃ δ s h δstar sstar hstar τ : F,
      IsLeonardSysTypeIIIPlusBasicSeq Φ δ s h δstar sstar hstar τ :=
  exists_isTypeIIIPlusBasicSeq Φ.isAdmissible_paramArray hT

/-- Uniqueness of the basic sequence of a Leonard system of type $\mathrm{III}^+$. -/
theorem IsLeonardSysTypeIIIPlusBasicSeq.eq {Φ : LeonardSys F V d}
    {δ₁ s₁ h₁ δstar₁ sstar₁ hstar₁ τ₁ δ₂ s₂ h₂ δstar₂ sstar₂ hstar₂ τ₂ : F}
    (hB₁ : IsLeonardSysTypeIIIPlusBasicSeq Φ δ₁ s₁ h₁ δstar₁ sstar₁ hstar₁ τ₁)
    (hB₂ : IsLeonardSysTypeIIIPlusBasicSeq Φ δ₂ s₂ h₂ δstar₂ sstar₂ hstar₂ τ₂) :
    δ₁ = δ₂ ∧ s₁ = s₂ ∧ h₁ = h₂ ∧ δstar₁ = δstar₂ ∧ sstar₁ = sstar₂ ∧ hstar₁ = hstar₂ ∧
      τ₁ = τ₂ :=
  IsTypeIIIPlusBasicSeq.eq hB₁ hB₂

/-- Two type-$\mathrm{III}^+$ Leonard systems sharing $\theta^*$ share
$(\delta^*, s^*, h^*)$. -/
theorem IsLeonardSysTypeIIIPlusBasicSeq.star_eq_of_thetaStar_eq {V' : Type*}
    [AddCommGroup V'] [Module F V'] {Φ : LeonardSys F V d} {Φ' : LeonardSys F V' d}
    {δ s h δstar sstar hstar τ δ' s' h' δstar' sstar' hstar' τ' : F}
    (hB : IsLeonardSysTypeIIIPlusBasicSeq Φ δ s h δstar sstar hstar τ)
    (hB' : IsLeonardSysTypeIIIPlusBasicSeq Φ' δ' s' h' δstar' sstar' hstar' τ')
    (hθs : Φ'.thetaStar = Φ.thetaStar) :
    δstar' = δstar ∧ sstar' = sstar ∧ hstar' = hstar :=
  IsTypeIIIPlusBasicSeq.star_eq_of_thetaStar_eq hB hB'
    (by rw [Φ'.paramArray_thetaStar, Φ.paramArray_thetaStar, hθs])

/-- Nonvanishing and characteristic projections from `IsLeonardSysTypeIIIPlusBasicSeq`. -/
theorem IsLeonardSysTypeIIIPlusBasicSeq.ne_zero {Φ : LeonardSys F V d}
    {δ s h δstar sstar hstar τ : F}
    (hB : IsLeonardSysTypeIIIPlusBasicSeq Φ δ s h δstar sstar hstar τ) :
    (ringChar F = 0 ∨ d / 2 < ringChar F) ∧ h ≠ 0 ∧ hstar ≠ 0 ∧ (d : F) ≠ 0 ∧ (2 : F) ≠ 0 ∧
      (4 : F) ≠ 0 :=
  IsTypeIIIPlusBasicSeq.ne_zero hB

/-- Odd-index nondegeneracy projections `2 * s ≠ m * h` and `2 * sstar ≠ m * hstar` from
`IsLeonardSysTypeIIIPlusBasicSeq`. -/
theorem IsLeonardSysTypeIIIPlusBasicSeq.two_mul_s_ne {Φ : LeonardSys F V d}
    {δ s h δstar sstar hstar τ : F}
    (hB : IsLeonardSysTypeIIIPlusBasicSeq Φ δ s h δstar sstar hstar τ) {m : ℤ} (hm_odd : Odd m)
    (hm_lo : 1 - (d : ℤ) ≤ m) (hm_hi : m ≤ (d : ℤ) - 1) :
    2 * s ≠ (m : F) * h ∧ 2 * sstar ≠ (m : F) * hstar :=
  IsTypeIIIPlusBasicSeq.two_mul_s_ne hB hm_odd hm_lo hm_hi

/-- Primary eigenvalue evaluation under `IsLeonardSysTypeIIIPlusBasicSeq`. -/
theorem IsLeonardSysTypeIIIPlusBasicSeq.theta_eq {Φ : LeonardSys F V d}
    {δ s h δstar sstar hstar τ : F}
    (hB : IsLeonardSysTypeIIIPlusBasicSeq Φ δ s h δstar sstar hstar τ) (i : Fin (d + 1)) :
    Φ.theta i =
      if Even (i : ℕ) then δ + s + h * ((i : F) - (d : F) / 2)
      else δ - s - h * ((i : F) - (d : F) / 2) := by
  rw [← Φ.paramArray_theta, hB.paramArray_eq, typeIIIPlusParamArray_theta]

/-- Dual eigenvalue evaluation under `IsLeonardSysTypeIIIPlusBasicSeq`. -/
theorem IsLeonardSysTypeIIIPlusBasicSeq.thetaStar_eq {Φ : LeonardSys F V d}
    {δ s h δstar sstar hstar τ : F}
    (hB : IsLeonardSysTypeIIIPlusBasicSeq Φ δ s h δstar sstar hstar τ) (i : Fin (d + 1)) :
    Φ.thetaStar i =
      if Even (i : ℕ) then δstar + sstar + hstar * ((i : F) - (d : F) / 2)
      else δstar - sstar - hstar * ((i : F) - (d : F) / 2) := by
  rw [← Φ.paramArray_thetaStar, hB.paramArray_eq, typeIIIPlusParamArray_thetaStar]

/-- First split-sequence evaluation under `IsLeonardSysTypeIIIPlusBasicSeq`. -/
theorem IsLeonardSysTypeIIIPlusBasicSeq.firstSplitSeq_eq {Φ : LeonardSys F V d}
    {δ s h δstar sstar hstar τ : F}
    (hB : IsLeonardSysTypeIIIPlusBasicSeq Φ δ s h δstar sstar hstar τ) (k : Fin d) :
    Φ.firstSplitSeq k =
      let m : ℕ := (k : ℕ) + 1
      if Even m then
        (m : F) * (τ - s * hstar - sstar * h - h * hstar * ((m : F) - ((d : F) + 1) / 2))
      else
        ((d : F) - (m : F) + 1) *
          (τ + s * hstar + sstar * h + h * hstar * ((m : F) - ((d : F) + 1) / 2)) := by
  rw [← Φ.paramArray_varphi, hB.paramArray_eq, typeIIIPlusParamArray_varphi]

/-- Second split-sequence evaluation under `IsLeonardSysTypeIIIPlusBasicSeq`. -/
theorem IsLeonardSysTypeIIIPlusBasicSeq.secondSplitSeq_eq {Φ : LeonardSys F V d}
    {δ s h δstar sstar hstar τ : F}
    (hB : IsLeonardSysTypeIIIPlusBasicSeq Φ δ s h δstar sstar hstar τ) (k : Fin d) :
    Φ.secondSplitSeq k =
      let m : ℕ := (k : ℕ) + 1
      if Even m then
        (m : F) * (τ - s * hstar + sstar * h + h * hstar * ((m : F) - ((d : F) + 1) / 2))
      else
        ((d : F) - (m : F) + 1) *
          (τ + s * hstar - sstar * h - h * hstar * ((m : F) - ((d : F) + 1) / 2)) := by
  rw [← Φ.paramArray_phi, hB.paramArray_eq, typeIIIPlusParamArray_phi]

/-- Basic sequence of $\Phi^\downarrow$ for a type-$\mathrm{III}^+$ Leonard system. -/
theorem IsLeonardSysTypeIIIPlusBasicSeq.down {Φ : LeonardSys F V d}
    {δ s h δstar sstar hstar τ : F}
    (hB : IsLeonardSysTypeIIIPlusBasicSeq Φ δ s h δstar sstar hstar τ) :
    IsLeonardSysTypeIIIPlusBasicSeq Φ.down δ s h δstar sstar (-hstar) τ := by
  rw [isLeonardSysTypeIIIPlusBasicSeq_def,
    show Φ.down.paramArray = Φ.paramArray.down by
      rw [Φ.down_paramArray, ParamArray.down_def]; rfl]
  exact IsTypeIIIPlusBasicSeq.down hB

/-- Basic sequence of $\Phi^\Downarrow$ for a type-$\mathrm{III}^+$ Leonard system. -/
theorem IsLeonardSysTypeIIIPlusBasicSeq.ddown {Φ : LeonardSys F V d}
    {δ s h δstar sstar hstar τ : F}
    (hB : IsLeonardSysTypeIIIPlusBasicSeq Φ δ s h δstar sstar hstar τ) :
    IsLeonardSysTypeIIIPlusBasicSeq Φ.ddown δ s (-h) δstar sstar hstar τ := by
  rw [isLeonardSysTypeIIIPlusBasicSeq_def,
    show Φ.ddown.paramArray = Φ.paramArray.ddown by
      rw [Φ.ddown_paramArray, ParamArray.ddown_def]; rfl]
  exact IsTypeIIIPlusBasicSeq.ddown hB

/-- Basic sequence of the bond partner $\Phi^\vee$ for a type-$\mathrm{III}^+$ Leonard system. -/
theorem IsLeonardSysTypeIIIPlusBasicSeq.bondPartner {Φ : LeonardSys F V d}
    {δ s h δstar sstar hstar τ : F}
    (hB : IsLeonardSysTypeIIIPlusBasicSeq Φ δ s h δstar sstar hstar τ) :
    IsLeonardSysTypeIIIPlusBasicSeq (leonardSysBondPartner Φ)
      (-δ) (-s) (-h) δstar sstar hstar (-τ) := by
  have hpar : (leonardSysBondPartner Φ).paramArray = Φ.paramArray.affine (-1) 0 1 0 := by
    rw [(leonardSys_isIsomorphic_iff_paramArray_eq _ _).mp
      (isIsomorphic_leonardSysBondPartner_affine Φ), Φ.affine_paramArray, ParamArray.affine_def]
    rfl
  rw [isLeonardSysTypeIIIPlusBasicSeq_def, hpar]
  have h := IsTypeIIIPlusBasicSeq.affine hB (ξ := -1) (ξstar := 1) 0 0
    (neg_ne_zero.mpr one_ne_zero) one_ne_zero
  simpa using h

/-- Combined symmetry table for the basic sequences of $\Phi^\downarrow$, $\Phi^\Downarrow$, and
$\Phi^\vee$. -/
theorem IsLeonardSysTypeIIIPlusBasicSeq.down_ddown_bondPartner {Φ : LeonardSys F V d}
    {δ s h δstar sstar hstar τ : F}
    (hB : IsLeonardSysTypeIIIPlusBasicSeq Φ δ s h δstar sstar hstar τ) :
    IsLeonardSysTypeIIIPlusBasicSeq Φ.down δ s h δstar sstar (-hstar) τ ∧
      IsLeonardSysTypeIIIPlusBasicSeq Φ.ddown δ s (-h) δstar sstar hstar τ ∧
      IsLeonardSysTypeIIIPlusBasicSeq (leonardSysBondPartner Φ)
        (-δ) (-s) (-h) δstar sstar hstar (-τ) :=
  ⟨hB.down, hB.ddown, hB.bondPartner⟩

/-- Basic sequence of an affine transformation
$(\xi A + \zeta I; \{E_i\}; \xi^* A^* + \zeta^* I; \{E^*_i\})$ of a type-$\mathrm{III}^+$ Leonard
system. -/
theorem IsLeonardSysTypeIIIPlusBasicSeq.affine {Φ : LeonardSys F V d}
    {δ s h δstar sstar hstar τ : F}
    (hB : IsLeonardSysTypeIIIPlusBasicSeq Φ δ s h δstar sstar hstar τ)
    (ξ ζ ξstar ζstar : F) (hξ : ξ ≠ 0) (hξstar : ξstar ≠ 0) :
    IsLeonardSysTypeIIIPlusBasicSeq (Φ.affine ξ ζ ξstar ζstar hξ hξstar)
      (ξ * δ + ζ) (ξ * s) (ξ * h) (ξstar * δstar + ζstar) (ξstar * sstar) (ξstar * hstar)
      (ξ * ξstar * τ) := by
  rw [isLeonardSysTypeIIIPlusBasicSeq_def,
    show (Φ.affine ξ ζ ξstar ζstar hξ hξstar).paramArray = Φ.paramArray.affine ξ ζ ξstar ζstar by
      rw [Φ.affine_paramArray, ParamArray.affine_def]; rfl]
  exact IsTypeIIIPlusBasicSeq.affine hB ζ ζstar hξ hξstar

/-- Variant of `IsLeonardSysTypeIIIPlusBasicSeq.affine` under $\xi \xi^* \neq 0$. -/
theorem IsLeonardSysTypeIIIPlusBasicSeq.affine_of_mul_ne_zero {Φ : LeonardSys F V d}
    {δ s h δstar sstar hstar τ ξ ζ ξstar ζstar : F}
    (hB : IsLeonardSysTypeIIIPlusBasicSeq Φ δ s h δstar sstar hstar τ) (hξ : ξ * ξstar ≠ 0) :
    IsLeonardSysTypeIIIPlusBasicSeq
      (Φ.affine ξ ζ ξstar ζstar (left_ne_zero_of_mul hξ) (right_ne_zero_of_mul hξ))
      (ξ * δ + ζ) (ξ * s) (ξ * h) (ξstar * δstar + ζstar) (ξstar * sstar) (ξstar * hstar)
      (ξ * ξstar * τ) :=
  hB.affine ξ ζ ξstar ζstar (left_ne_zero_of_mul hξ) (right_ne_zero_of_mul hξ)

/-- Canonical shift $(A - \delta I; \{E_i\}; A^* - \delta^* I; \{E^*_i\})$ has basic sequence
$(0, s, h, 0, s^*, h^*, \tau)$. -/
theorem IsLeonardSysTypeIIIPlusBasicSeq.reduce {Φ : LeonardSys F V d}
    {δ s h δstar sstar hstar τ : F}
    (hB : IsLeonardSysTypeIIIPlusBasicSeq Φ δ s h δstar sstar hstar τ) :
    IsLeonardSysTypeIIIPlusBasicSeq (Φ.affine 1 (-δ) 1 (-δstar) one_ne_zero one_ne_zero)
      0 s h 0 sstar hstar τ := by
  simpa using hB.affine 1 (-δ) 1 (-δstar) one_ne_zero one_ne_zero

/-- A Leonard system $\Phi$ of type $\mathrm{III}^+$ is *reduced* when its basic sequence has
$\delta = 0$ and $\delta^* = 0$. -/
def IsTypeIIIPlusReduced {d : ℕ} (Φ : LeonardSys F V d) : Prop :=
  ∃ s h sstar hstar τ : F, IsLeonardSysTypeIIIPlusBasicSeq Φ 0 s h 0 sstar hstar τ

/-- Definitional expansion of `IsTypeIIIPlusReduced`. -/
theorem isTypeIIIPlusReduced_def (Φ : LeonardSys F V d) :
    IsTypeIIIPlusReduced Φ ↔
      ∃ s h sstar hstar τ : F, IsLeonardSysTypeIIIPlusBasicSeq Φ 0 s h 0 sstar hstar τ := Iff.rfl

/-- Characterization of `IsTypeIIIPlusReduced Φ` via $\delta = 0 \land \delta^* = 0$ in terms of
its basic sequence. -/
theorem IsLeonardSysTypeIIIPlusBasicSeq.isTypeIIIPlusReduced_iff {Φ : LeonardSys F V d}
    {δ s h δstar sstar hstar τ : F}
    (hB : IsLeonardSysTypeIIIPlusBasicSeq Φ δ s h δstar sstar hstar τ) :
    IsTypeIIIPlusReduced Φ ↔ δ = 0 ∧ δstar = 0 := by
  constructor
  · rintro ⟨s', h', sstar', hstar', τ', hB'⟩
    rcases hB.eq hB' with ⟨hδ, _, _, hδs, -⟩
    exact ⟨hδ, hδs⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨s, h, sstar, hstar, τ, hB⟩

/-- Shifting by $(-\delta, -\delta^*)$ yields a reduced type-$\mathrm{III}^+$ Leonard system. -/
theorem IsLeonardSysTypeIIIPlusBasicSeq.isTypeIIIPlusReduced_reduce {Φ : LeonardSys F V d}
    {δ s h δstar sstar hstar τ : F}
    (hB : IsLeonardSysTypeIIIPlusBasicSeq Φ δ s h δstar sstar hstar τ) :
    IsTypeIIIPlusReduced (Φ.affine 1 (-δ) 1 (-δstar) one_ne_zero one_ne_zero) :=
  ⟨s, h, sstar, hstar, τ, hB.reduce⟩

/-- Closed-form invariant value $\kappa = 4 h^2$ for a Leonard system with basic sequence
$(\delta, s, h, \delta^*, s^*, h^*, \tau)$. -/
theorem IsLeonardSysTypeIIIPlusBasicSeq.invVal_eq {Φ : LeonardSys F V d}
    {δ s h δstar sstar hstar τ : F}
    (hB : IsLeonardSysTypeIIIPlusBasicSeq Φ δ s h δstar sstar hstar τ) (hd : 3 ≤ d) :
    Φ.invVal hd = 4 * h ^ 2 := by
  rw [Φ.invVal_def]
  exact IsTypeIIIPlusBasicSeq.invVal_eq hB hd

/-- Refined compatibility characterization on $\Omega(\theta^*)$ for type $\mathrm{III}^+$:
under `IsOmegaLeonardSys θstar A Φ` and `IsOmegaLeonardSys θstar B Φ'` where $\Phi$ has type
$\mathrm{III}^+$, $A$ and $B$ are compatible if and only if $\kappa = \kappa'$,
$\varphi_1 \phi_1 = \varphi'_1 \phi'_1$, and $\varphi_d \phi_d = \varphi'_d \phi'_d$. -/
theorem isOmegaCompatible_iff_invVal_and_endpoints_typeIIIPlus
    {θstar : Fin (d + 1) → F} {A B : Matrix (Fin (d + 1)) (Fin (d + 1)) F}
    {Φ Φ' : LeonardSys F (Fin (d + 1) → F) d}
    (hd : 3 ≤ d) (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hT : HasLeonardSysType Φ .typeIIIPlus) :
    IsOmegaCompatible θstar A B ↔
      Φ.invVal hd = Φ'.invVal hd ∧
        Φ.firstSplitSeq ⟨0, by omega⟩ * Φ.secondSplitSeq ⟨0, by omega⟩ =
          Φ'.firstSplitSeq ⟨0, by omega⟩ * Φ'.secondSplitSeq ⟨0, by omega⟩ ∧
        Φ.firstSplitSeq ⟨d - 1, by omega⟩ * Φ.secondSplitSeq ⟨d - 1, by omega⟩ =
          Φ'.firstSplitSeq ⟨d - 1, by omega⟩ * Φ'.secondSplitSeq ⟨d - 1, by omega⟩ := by
  have hT' : HasLeonardSysType Φ' .typeIIIPlus :=
    (hasLeonardSysType_iff_of_thetaStar_eq (hΦ'.thetaStar_eq.trans hΦ.thetaStar_eq.symm)
      .typeIIIPlus).mp hT
  exact isOmegaCompatible_iff_invVal_and_endpoints_of_rst' hd hΦ hΦ'
    (rstRTypeIIIPlus d) (rstSTypeIIIPlus d) (rstTTypeIIIPlus d)
    (exists_rstTTypeIIIPlus_ne_zero Φ.isAdmissible_paramArray hT)
    (satisfiesRSTEquation_typeIIIPlus hd Φ.isAdmissible_paramArray hT)
    (satisfiesRSTEquation_typeIIIPlus hd Φ'.isAdmissible_paramArray hT')

end LeonardSysTypeIIIPlus

section NonVacuityWitness

/-- Explicit diameter-$4$ non-vacuity witness over $\mathbb{Q}$ exhibiting a reduced
type-$\mathrm{III}^+$ Leonard system $\Phi$ on $\mathbb{Q}^5$ associated with a matrix
$A \in \Omega(\theta^*)$, satisfying `IsLeonardSysTypeIIIPlusBasicSeq Φ 0 0 1 0 0 1 0`,
`IsTypeIIIPlusReduced Φ`, $\beta = -2$, and $\kappa = 4$. -/
theorem exists_isOmegaLeonardSys_typeIIIPlus_fin_five :
    ∃ (θstar : Fin 5 → ℚ) (A : Matrix (Fin 5) (Fin 5) ℚ)
        (Φ : LeonardSys ℚ (Fin 5 → ℚ) 4),
      IsOmegaLeonardSys θstar A Φ ∧
        HasLeonardSysType Φ .typeIIIPlus ∧
        IsLeonardSysTypeIIIPlusBasicSeq Φ 0 0 1 0 0 1 0 ∧
        IsTypeIIIPlusReduced Φ ∧
        Φ.fundConst (by decide) = -2 ∧
        Φ.invVal (by decide) = 4 := by
  let P : ParamArray ℚ 4 := typeIIIPlusParamArray 0 0 1 0 0 1 0
  have hc : ringChar ℚ ≠ 2 := by simp
  have hadm : P.IsAdmissible := by
    rw [isAdmissible_typeIIIPlusParamArray_iff (by decide) (by decide) hc]
    refine ⟨Or.inl (by simp), ⟨one_ne_zero, one_ne_zero⟩,
      fun m hm _ _ h0 ↦ ?_, fun m hm _ _ h0 ↦ ?_,
      fun i hi1 hi4 _ h0 ↦ ?_, fun i hi1 hi4 _ h0 ↦ ?_,
      fun i hi1 hi4 _ h0 ↦ ?_, fun i hi1 hi4 _ h0 ↦ ?_⟩
    · rcases hm with ⟨u, rfl⟩
      have : (2 * u + 1 : ℚ) = 0 := by simpa using h0.symm
      have : (2 * u + 1 : ℤ) = 0 := by exact_mod_cast this
      omega
    · rcases hm with ⟨u, rfl⟩
      have : (2 * u + 1 : ℚ) = 0 := by simpa using h0.symm
      have : (2 * u + 1 : ℤ) = 0 := by exact_mod_cast this
      omega
    · interval_cases i <;> norm_num at h0
    · interval_cases i <;> norm_num at h0
    · interval_cases i <;> norm_num at h0
    · interval_cases i <;> norm_num at h0
  obtain ⟨Ψ, hΨP⟩ := hadm.exists_leonardSys
  obtain ⟨A, Φ, hΦ, hiso⟩ := exists_isOmegaLeonardSys_isIsomorphic Ψ
  have hΦP : Φ.paramArray = P := hiso.paramArray_eq.trans hΨP
  have hB : IsLeonardSysTypeIIIPlusBasicSeq Φ 0 0 1 0 0 1 0 :=
    ⟨by decide, by decide, hc, Φ.isAdmissible_paramArray, hΦP⟩
  exact ⟨Ψ.thetaStar, A, Φ, hΦ, hB.hasLeonardSysType.1, hB,
    ⟨0, 1, 0, 1, 0, hB⟩, hB.hasLeonardSysType.2, by simpa using hB.invVal_eq (by decide)⟩

end NonVacuityWitness

end Papers.arxiv_2112_13326
