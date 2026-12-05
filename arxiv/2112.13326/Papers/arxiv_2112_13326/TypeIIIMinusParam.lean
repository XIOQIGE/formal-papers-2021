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

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# The Parameter Arrays of Type $\mathrm{III}^-$

Formalization of Section 25 of Kazumasa Nomura and Paul Terwilliger,
*Compatibility and companions for Leonard pairs* (`arXiv:2112.13326v1`), under standard Lean
axioms over an arbitrary field $F$:

1. **Ansatz and basic sequences**: `typeIIIMinusParamArray`, `existsUnique_typeIIIMinusParamArray`,
   `IsTypeIIIMinusBasicSeq`, `IsLeonardSysTypeIIIMinusBasicSeq`.
2. **Differences and admissibility**: `typeIIIMinusParamArray_theta_and_thetaStar_sub`,
   `typeIIIMinusParamArray_injective_and_splitSeq_ne_zero_iff`,
   `isAdmissible_typeIIIMinusParamArray_iff`.
3. **Symmetries, $\kappa = 4 h^2$, and `(R, S, T)` refinement**: repaired `.down`/`.ddown` with
   counterexamples, `.bondPartner`, `.affine`, `IsTypeIIIMinusReduced`, `.invVal_eq`,
   `satisfiesRSTEquation_typeIIIMinus`, `isOmegaCompatible_iff_invVal_and_endpoints_typeIIIMinus`.

## Main declarations

- `typeIIIMinusParamArray`, `isAdmissible_and_hasParamArrayType_typeIIIMinus`,
  `existsUnique_typeIIIMinusParamArray`, `isAdmissible_typeIIIMinusParamArray_iff`.
- `IsTypeIIIMinusBasicSeq`, `IsLeonardSysTypeIIIMinusBasicSeq`, `IsTypeIIIMinusReduced`,
  `IsLeonardSysTypeIIIMinusBasicSeq.{down,ddown,bondPartner,affine,invVal_eq}`.
- `satisfiesRSTEquation_typeIIIMinus`, `isOmegaCompatible_iff_invVal_and_endpoints_typeIIIMinus`,
  `exists_counterexample_lem_type3_minus_paramDown_rat`.

## Source correspondence (`main.tex`, `arXiv:2112.13326v1`)

- Section 25 (`\label{sec:parraytype3-}`, lines 5144–5372):
  - `\label{lem:type3-param}` (5152–5210): `typeIIIMinusParamArray`,
    `isAdmissible_and_hasParamArrayType_typeIIIMinus`, `existsUnique_typeIIIMinusParamArray`.
  - `\label{def:type3-pseq}` (5212–5220): `IsTypeIIIMinusBasicSeq`,
    `exists_isTypeIIIMinusBasicSeq`.
  - `\label{lem:type3-condpre}` (5222–5249): `typeIIIMinusParamArray_theta_sub_eq`,
    `typeIIIMinusParamArray_thetaStar_sub_eq`, `typeIIIMinusParamArray_theta_and_thetaStar_sub`.
  - `\label{lem:type3-cond}` (5252–5279):
    `typeIIIMinusParamArray_injective_and_splitSeq_ne_zero_iff`,
    `isAdmissible_typeIIIMinusParamArray_iff`.
  - `\label{def:type3-pseqLS}` (5288–5292): `IsLeonardSysTypeIIIMinusBasicSeq`,
    `exists_isLeonardSysTypeIIIMinusBasicSeq`.
  - `\label{lem:type3-paramDown}` (5299–5320): `IsLeonardSysTypeIIIMinusBasicSeq.down`,
    `.ddown`, `.bondPartner`, `exists_counterexample_lem_type3_minus_paramDown(_rat)`.
  - `\label{lem:type3-affine}` / `\label{cor:type3-affine}` / `\label{def:type3-reduced}`
    (5322–5354): `.affine`, `.affine_of_mul_ne_zero`, `.affine_sub_delta`,
    `IsTypeIIIMinusReduced`.
  - `\label{lem:type3-kappa}` (5356–5364) & `\label{prop:RST}`, type $\mathrm{III}^-$ /
    `\label{thm:kappamain}` (5366–5372): `.invVal_eq`, `satisfiesRSTEquation_typeIIIMinus`,
    `isOmegaCompatible_iff_invVal_and_endpoints_typeIIIMinus`.

## Formalization notes

- **Section 25, Lemma 25.6 (`\label{lem:type3-paramDown}`, `arXiv:2112.13326v1`, lines
  5307–5310)**: The table prints $(\delta, s, h, \delta^*, s^*, -h^*, \tau)$ for $\Phi^\downarrow$
  and $(\delta, s, -h, \delta^*, s^*, h^*, \tau)$ for $\Phi^\Downarrow$. Since odd $d$ reverses
  parity under $i \mapsto d - i$, the true basic sequences are
  $(\delta, s, h, \delta^*, -s^*, h^*, \tau)$ and $(\delta, -s, h, \delta^*, s^*, h^*, \tau)$,
  proved in `IsLeonardSysTypeIIIMinusBasicSeq.down`/`.ddown` and refuted for the printed rows in
  `exists_counterexample_lem_type3_minus_paramDown` ($\overline{\mathbb{Q}}$) and
  `exists_counterexample_lem_type3_minus_paramDown_rat` ($\mathbb{Q}$).
-/

@[expose] public section

namespace Papers.arxiv_2112_13326

open Finset Matrix Module.End

private lemma two_ne_zero_of_ringChar_ne_two' {F : Type*} [Field F] (hc : ringChar F ≠ 2) :
    (2 : F) ≠ 0 := fun h20 ↦ by
  have hdiv : ringChar F ∣ 2 := (ringChar.spec F 2).mp (by simpa [Nat.cast_ofNat] using h20)
  rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | hzero
  · exact hc ((Nat.dvd_prime Nat.prime_two).mp hdiv |>.resolve_left hp.ne_one)
  · rw [hzero] at hdiv; exact absurd (zero_dvd_iff.mp hdiv) (by decide)

section ParamArrayAnsatz

variable {F : Type*} [Field F] {d : ℕ}

/-- Parameter-array tuple of diameter $d$ over $F$ associated with the type-$\mathrm{III}^-$
basic sequence $(\delta, s, h, \delta^*, s^*, h^*, \tau)$. -/
noncomputable def typeIIIMinusParamArray (δ s h δstar sstar hstar τ : F) : ParamArray F d where
  theta i :=
    if Even (i : ℕ) then δ + s + h * ((i : F) - (d : F) / 2)
    else δ - s - h * ((i : F) - (d : F) / 2)
  thetaStar i :=
    if Even (i : ℕ) then δstar + sstar + hstar * ((i : F) - (d : F) / 2)
    else δstar - sstar - hstar * ((i : F) - (d : F) / 2)
  varphi k :=
    let m := (k : ℕ) + 1
    let i : F := m
    if Even m then h * hstar * i * ((d : F) - i + 1)
    else τ - 2 * s * sstar + i * ((d : F) - i + 1) * h * hstar -
      (s * hstar + sstar * h) * (2 * i - (d : F) - 1)
  phi k :=
    let m := (k : ℕ) + 1
    let i : F := m
    if Even m then h * hstar * i * ((d : F) - i + 1)
    else τ + 2 * s * sstar + i * ((d : F) - i + 1) * h * hstar +
      (s * hstar - sstar * h) * (2 * i - (d : F) - 1)

/-- Definitional expansion of `typeIIIMinusParamArray`. -/
theorem typeIIIMinusParamArray_def (δ s h δstar sstar hstar τ : F) :
    typeIIIMinusParamArray (d := d) δ s h δstar sstar hstar τ =
      ⟨fun i ↦ if Even (i : ℕ) then δ + s + h * ((i : F) - (d : F) / 2)
        else δ - s - h * ((i : F) - (d : F) / 2),
       fun i ↦ if Even (i : ℕ) then δstar + sstar + hstar * ((i : F) - (d : F) / 2)
        else δstar - sstar - hstar * ((i : F) - (d : F) / 2),
       fun k ↦ let m := (k : ℕ) + 1; let i : F := m
        if Even m then h * hstar * i * ((d : F) - i + 1)
        else τ - 2 * s * sstar + i * ((d : F) - i + 1) * h * hstar -
          (s * hstar + sstar * h) * (2 * i - (d : F) - 1),
       fun k ↦ let m := (k : ℕ) + 1; let i : F := m
        if Even m then h * hstar * i * ((d : F) - i + 1)
        else τ + 2 * s * sstar + i * ((d : F) - i + 1) * h * hstar +
          (s * hstar - sstar * h) * (2 * i - (d : F) - 1)⟩ := rfl

/-- Primary eigenvalue evaluation for `typeIIIMinusParamArray`. -/
@[simp, grind =]
theorem typeIIIMinusParamArray_theta (δ s h δstar sstar hstar τ : F) (i : Fin (d + 1)) :
    (typeIIIMinusParamArray (d := d) δ s h δstar sstar hstar τ).theta i =
      if Even (i : ℕ) then δ + s + h * ((i : F) - (d : F) / 2)
      else δ - s - h * ((i : F) - (d : F) / 2) := rfl

/-- Dual eigenvalue evaluation for `typeIIIMinusParamArray`. -/
@[simp, grind =]
theorem typeIIIMinusParamArray_thetaStar (δ s h δstar sstar hstar τ : F) (i : Fin (d + 1)) :
    (typeIIIMinusParamArray (d := d) δ s h δstar sstar hstar τ).thetaStar i =
      if Even (i : ℕ) then δstar + sstar + hstar * ((i : F) - (d : F) / 2)
      else δstar - sstar - hstar * ((i : F) - (d : F) / 2) := rfl

/-- First split-sequence evaluation for `typeIIIMinusParamArray`. -/
@[simp, grind =]
theorem typeIIIMinusParamArray_varphi (δ s h δstar sstar hstar τ : F) (k : Fin d) :
    (typeIIIMinusParamArray (d := d) δ s h δstar sstar hstar τ).varphi k =
      let m := (k : ℕ) + 1; let i : F := m
      if Even m then h * hstar * i * ((d : F) - i + 1)
      else τ - 2 * s * sstar + i * ((d : F) - i + 1) * h * hstar -
        (s * hstar + sstar * h) * (2 * i - (d : F) - 1) := rfl

/-- Second split-sequence evaluation for `typeIIIMinusParamArray`. -/
@[simp, grind =]
theorem typeIIIMinusParamArray_phi (δ s h δstar sstar hstar τ : F) (k : Fin d) :
    (typeIIIMinusParamArray (d := d) δ s h δstar sstar hstar τ).phi k =
      let m := (k : ℕ) + 1; let i : F := m
      if Even m then h * hstar * i * ((d : F) - i + 1)
      else τ + 2 * s * sstar + i * ((d : F) - i + 1) * h * hstar +
        (s * hstar - sstar * h) * (2 * i - (d : F) - 1) := rfl

private lemma typeIIIMinusParamArray_thetaStar_eq_swap (δ s h δstar sstar hstar τ : F) :
    (typeIIIMinusParamArray (d := d) δ s h δstar sstar hstar τ).thetaStar =
      (typeIIIMinusParamArray (d := d) δstar sstar hstar δ s h τ).theta := rfl

/-- Full four-branch parity formula for $\theta_i - \theta_j$ in `typeIIIMinusParamArray` when
`ringChar F ≠ 2`. -/
theorem typeIIIMinusParamArray_theta_sub_eq (hc : ringChar F ≠ 2)
    (δ s h δstar sstar hstar τ : F) (i j : Fin (d + 1)) :
    (typeIIIMinusParamArray (d := d) δ s h δstar sstar hstar τ).theta i -
        (typeIIIMinusParamArray (d := d) δ s h δstar sstar hstar τ).theta j =
      if Even (i : ℕ) then
        if Even (j : ℕ) then h * ((i : F) - (j : F))
        else 2 * s + h * ((i : F) + (j : F) - (d : F))
      else
        if Even (j : ℕ) then -(2 * s + h * ((i : F) + (j : F) - (d : F)))
        else h * ((j : F) - (i : F)) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two' hc
  rw [typeIIIMinusParamArray_theta, typeIIIMinusParamArray_theta]
  split_ifs <;> · field_simp; ring

/-- Full four-branch parity formula for $\theta^*_i - \theta^*_j$ in `typeIIIMinusParamArray`
when `ringChar F ≠ 2`. -/
theorem typeIIIMinusParamArray_thetaStar_sub_eq (hc : ringChar F ≠ 2)
    (δ s h δstar sstar hstar τ : F) (i j : Fin (d + 1)) :
    (typeIIIMinusParamArray (d := d) δ s h δstar sstar hstar τ).thetaStar i -
        (typeIIIMinusParamArray (d := d) δ s h δstar sstar hstar τ).thetaStar j =
      if Even (i : ℕ) then
        if Even (j : ℕ) then hstar * ((i : F) - (j : F))
        else 2 * sstar + hstar * ((i : F) + (j : F) - (d : F))
      else
        if Even (j : ℕ) then -(2 * sstar + hstar * ((i : F) + (j : F) - (d : F)))
        else hstar * ((j : F) - (i : F)) :=
  typeIIIMinusParamArray_theta_sub_eq hc δstar sstar hstar δ s h τ i j

/-- Parity-split eigenvalue difference formulas for $\theta_i - \theta_j$ and
$\theta^*_i - \theta^*_j$ in `typeIIIMinusParamArray` when `ringChar F ≠ 2`. -/
theorem typeIIIMinusParamArray_theta_and_thetaStar_sub (hc : ringChar F ≠ 2)
    (δ s h δstar sstar hstar τ : F) (i j : Fin (d + 1)) :
    (let P := typeIIIMinusParamArray (d := d) δ s h δstar sstar hstar τ;
      (Even (i : ℕ) → Even (j : ℕ) → P.theta i - P.theta j = h * ((i : F) - (j : F))) ∧
      (Even (i : ℕ) → Odd (j : ℕ) →
        P.theta i - P.theta j = 2 * s + h * ((i : F) + (j : F) - (d : F))) ∧
      (Odd (i : ℕ) → Odd (j : ℕ) → P.theta i - P.theta j = h * ((j : F) - (i : F)))) ∧
    (let P := typeIIIMinusParamArray (d := d) δ s h δstar sstar hstar τ;
      (Even (i : ℕ) → Even (j : ℕ) →
        P.thetaStar i - P.thetaStar j = hstar * ((i : F) - (j : F))) ∧
      (Even (i : ℕ) → Odd (j : ℕ) →
        P.thetaStar i - P.thetaStar j = 2 * sstar + hstar * ((i : F) + (j : F) - (d : F))) ∧
      (Odd (i : ℕ) → Odd (j : ℕ) →
        P.thetaStar i - P.thetaStar j = hstar * ((j : F) - (i : F)))) := by
  dsimp only
  refine ⟨⟨fun hi hj ↦ ?_, fun hi hj ↦ ?_, fun hi hj ↦ ?_⟩,
    ⟨fun hi hj ↦ ?_, fun hi hj ↦ ?_, fun hi hj ↦ ?_⟩⟩
  · simp only [typeIIIMinusParamArray_theta_sub_eq hc, hi, hj, ↓reduceIte]
  · simp only [typeIIIMinusParamArray_theta_sub_eq hc, hi, Nat.not_even_iff_odd.mpr hj,
      ↓reduceIte]
  · simp only [typeIIIMinusParamArray_theta_sub_eq hc, Nat.not_even_iff_odd.mpr hi,
      Nat.not_even_iff_odd.mpr hj, ↓reduceIte]
  · simp only [typeIIIMinusParamArray_thetaStar_sub_eq hc, hi, hj, ↓reduceIte]
  · simp only [typeIIIMinusParamArray_thetaStar_sub_eq hc, hi, Nat.not_even_iff_odd.mpr hj,
      ↓reduceIte]
  · simp only [typeIIIMinusParamArray_thetaStar_sub_eq hc, Nat.not_even_iff_odd.mpr hi,
      Nat.not_even_iff_odd.mpr hj, ↓reduceIte]

private lemma even_rev_iff_not_even_of_odd {d : ℕ} (hodd : Odd d) (l : Fin (d + 1)) :
    Even (Fin.rev l : ℕ) ↔ ¬ Even (l : ℕ) := by
  have hrev : (Fin.rev l : ℕ) = d - (l : ℕ) := by rw [Fin.val_rev]; omega
  rw [hrev, Nat.even_sub (Nat.le_of_lt_succ l.isLt)]
  have := Nat.not_even_iff_odd.mpr hodd; tauto

private lemma typeIIIMinusParamArray_theta_sub_rev_of_odd (hc : ringChar F ≠ 2) (hodd : Odd d)
    (δ s h δstar sstar hstar τ : F) (l : Fin (d + 1)) :
    (typeIIIMinusParamArray (d := d) δ s h δstar sstar hstar τ).theta l -
        (typeIIIMinusParamArray (d := d) δ s h δstar sstar hstar τ).theta (Fin.rev l) =
      if Even (l : ℕ) then 2 * s else -2 * s := by
  have hsum : ((l : ℕ) : F) + ((Fin.rev l : ℕ) : F) = (d : F) := by
    have hnat : (l : ℕ) + (Fin.rev l : ℕ) = d := by rw [Fin.val_rev]; omega
    rw [← Nat.cast_add, hnat]
  rw [typeIIIMinusParamArray_theta_sub_eq hc]
  have hrev_ev := even_rev_iff_not_even_of_odd hodd l
  by_cases hl : Even (l : ℕ)
  · simp only [hl, show ¬ Even (Fin.rev l : ℕ) from mt hrev_ev.mp (not_not.mpr hl),
      ↓reduceIte, hsum]
    ring
  · simp only [hl, hrev_ev.mpr hl, ↓reduceIte, hsum]; ring

private lemma typeIIIMinusParamArray_symSum_of_odd (hc : ringChar F ≠ 2) (hodd : Odd d)
    {δ s h δstar sstar hstar τ : F} (hs : 2 * s ≠ 0) {m : ℕ} (hm : m ≤ d + 1) :
    (typeIIIMinusParamArray (d := d) δ s h δstar sstar hstar τ).symSum m =
      if Even m then 0 else 1 := by
  let P := typeIIIMinusParamArray (d := d) δ s h δstar sstar hstar τ
  have h0last : P.theta 0 - P.theta (Fin.last d) = 2 * s := by
    have h0 := typeIIIMinusParamArray_theta_sub_rev_of_odd hc hodd δ s h δstar sstar hstar τ 0
    simpa [P, show Fin.rev (0 : Fin (d + 1)) = Fin.last d from Fin.ext (by simp)] using h0
  induction m with
  | zero => simp
  | succ n ih =>
    let l₀ : Fin (d + 1) := ⟨n, by omega⟩
    have hfilt : univ.filter (fun l : Fin (d + 1) ↦ (l : ℕ) < n + 1) =
        insert l₀ (univ.filter (fun l : Fin (d + 1) ↦ (l : ℕ) < n)) := by
      ext l; simp only [mem_filter, mem_univ, true_and, mem_insert]
      refine ⟨fun hl ↦ (Nat.lt_succ_iff_lt_or_eq.mp hl).elim Or.inr (fun h ↦ Or.inl (Fin.ext h)),
        ?_⟩
      rintro (rfl | hlt) <;> [exact Nat.lt_succ_self _; omega]
    have hstep : P.symSum (n + 1) =
        (P.theta l₀ - P.theta (Fin.rev l₀)) / (P.theta 0 - P.theta (Fin.last d)) +
          P.symSum n := by
      rw [ParamArray.symSum_def, ParamArray.symSum_def, hfilt,
        sum_insert (by simp [l₀] : l₀ ∉ _)]
    have hterm : (P.theta l₀ - P.theta (Fin.rev l₀)) / (P.theta 0 - P.theta (Fin.last d)) =
        if Even n then 1 else -1 := by
      rw [typeIIIMinusParamArray_theta_sub_rev_of_odd hc hodd, h0last]
      by_cases hn : Even n <;> simp [l₀, hn, neg_div, div_self hs]
    rw [hstep, hterm, ih (by omega)]
    have he1 : Even (n + 1) ↔ ¬ Even n := Nat.even_add_one
    by_cases hn : Even n
    · simp [hn, show ¬ Even (n + 1) from mt he1.mp (not_not.mpr hn)]
    · simp [hn, he1.mpr hn]

private lemma typeIIIMinusParamArray_ratio_eq_neg_one {d : ℕ} (hc : ringChar F ≠ 2)
    {δ s h δstar sstar hstar τ : F}
    (hinj : Function.Injective
      (typeIIIMinusParamArray (d := d) δ s h δstar sstar hstar τ).theta)
    (i : ℕ) (hi : i + 3 ≤ d) :
    ((typeIIIMinusParamArray (d := d) δ s h δstar sstar hstar τ).theta ⟨i, by omega⟩ -
        (typeIIIMinusParamArray (d := d) δ s h δstar sstar hstar τ).theta ⟨i + 3, by omega⟩) /
      ((typeIIIMinusParamArray (d := d) δ s h δstar sstar hstar τ).theta ⟨i + 1, by omega⟩ -
        (typeIIIMinusParamArray (d := d) δ s h δstar sstar hstar τ).theta ⟨i + 2, by omega⟩) =
      -1 := by
  let P := typeIIIMinusParamArray (d := d) δ s h δstar sstar hstar τ
  have hden : P.theta ⟨i + 1, by omega⟩ - P.theta ⟨i + 2, by omega⟩ ≠ 0 :=
    sub_ne_zero.mpr (hinj.ne (Fin.ne_of_val_ne (by simp)))
  have hsum : (P.theta ⟨i, by omega⟩ - P.theta ⟨i + 3, by omega⟩) +
      (P.theta ⟨i + 1, by omega⟩ - P.theta ⟨i + 2, by omega⟩) = 0 := by
    rw [typeIIIMinusParamArray_theta_sub_eq hc, typeIIIMinusParamArray_theta_sub_eq hc]
    have he1 : Even (i + 1) ↔ ¬ Even i := Nat.even_add_one
    have he2 : Even (i + 2) ↔ Even i := by
      rw [show i + 2 = (i + 1) + 1 by omega, Nat.even_add_one, Nat.even_add_one, not_not]
    have he3 : Even (i + 3) ↔ ¬ Even i := by
      rw [show i + 3 = (i + 2) + 1 by omega, Nat.even_add_one, he2]
    by_cases hi_ev : Even i
    · simp only [hi_ev, mt he1.mp (not_not.mpr hi_ev), he2.mpr hi_ev,
        mt he3.mp (not_not.mpr hi_ev), ↓reduceIte]; push_cast; ring
    · simp only [hi_ev, he1.mpr hi_ev, mt he2.mp hi_ev, he3.mpr hi_ev, ↓reduceIte]
      push_cast; ring
  rw [div_eq_iff hden]; linear_combination hsum

private lemma typeIIIMinusParamArray_varphi_eq_symSum (hc : ringChar F ≠ 2) (hd1 : 1 ≤ d)
    (hodd : Odd d) {δ s h δstar sstar hstar τ : F} (h2s : 2 * s ≠ 0) (k : Fin d) :
    let P := typeIIIMinusParamArray (d := d) δ s h δstar sstar hstar τ
    P.varphi k = P.phi ⟨0, hd1⟩ * P.symSum ((k : ℕ) + 1) +
      (P.thetaStar k.succ - P.thetaStar 0) * (P.theta k.castSucc - P.theta (Fin.last d)) := by
  dsimp only
  rw [typeIIIMinusParamArray_symSum_of_odd hc hodd h2s (by omega),
    typeIIIMinusParamArray_varphi, typeIIIMinusParamArray_phi,
    typeIIIMinusParamArray_thetaStar_sub_eq hc, typeIIIMinusParamArray_theta_sub_eq hc]
  dsimp only; rw [Fin.val_succ, Fin.val_zero, Fin.val_castSucc, Fin.val_last]
  have hodd_d : ¬ Even d := Nat.not_even_iff_odd.mpr hodd
  have he1 : Even ((k : ℕ) + 1) ↔ ¬ Even (k : ℕ) := Nat.even_add_one
  by_cases hk : Even (k : ℕ)
  · simp only [hk, mt he1.mp (not_not.mpr hk), hodd_d, show Even (0 : ℕ) by decide,
      show ¬ Even ((0 : ℕ) + 1) by decide, ↓reduceIte]; push_cast; ring
  · simp only [hk, he1.mpr hk, hodd_d, show Even (0 : ℕ) by decide,
      show ¬ Even ((0 : ℕ) + 1) by decide, ↓reduceIte]; push_cast; ring

private lemma typeIIIMinusParamArray_phi_eq_symSum (hc : ringChar F ≠ 2) (hd1 : 1 ≤ d)
    (hodd : Odd d) {δ s h δstar sstar hstar τ : F} (h2s : 2 * s ≠ 0) (k : Fin d) :
    let P := typeIIIMinusParamArray (d := d) δ s h δstar sstar hstar τ
    P.phi k = P.varphi ⟨0, hd1⟩ * P.symSum ((k : ℕ) + 1) +
      (P.thetaStar k.succ - P.thetaStar 0) * (P.theta (Fin.rev k.castSucc) - P.theta 0) := by
  dsimp only
  rw [typeIIIMinusParamArray_symSum_of_odd hc hodd h2s (by omega),
    typeIIIMinusParamArray_phi, typeIIIMinusParamArray_varphi,
    typeIIIMinusParamArray_thetaStar_sub_eq hc, typeIIIMinusParamArray_theta_sub_eq hc]
  dsimp only
  have hrev_ev : Even (Fin.rev k.castSucc : ℕ) ↔ ¬ Even (k : ℕ) := by
    rw [even_rev_iff_not_even_of_odd hodd, Fin.val_castSucc]
  have hrev_cast : ((Fin.rev k.castSucc : ℕ) : F) = (d : F) - (k : F) := by
    have hc1 := congrArg (Nat.cast (R := F))
      (show (Fin.rev k.castSucc : ℕ) + (k : ℕ) = d by rw [Fin.val_rev, Fin.val_castSucc]; omega)
    push_cast at hc1; linear_combination hc1
  rw [Fin.val_succ, Fin.val_zero]
  have he1 : Even ((k : ℕ) + 1) ↔ ¬ Even (k : ℕ) := Nat.even_add_one
  by_cases hk : Even (k : ℕ)
  · simp only [mt he1.mp (not_not.mpr hk), mt hrev_ev.mp (not_not.mpr hk),
      show Even (0 : ℕ) by decide, show ¬ Even ((0 : ℕ) + 1) by decide, ↓reduceIte, hrev_cast]
    push_cast; ring
  · simp only [he1.mpr hk, hrev_ev.mpr hk, show Even (0 : ℕ) by decide,
      show ¬ Even ((0 : ℕ) + 1) by decide, ↓reduceIte, hrev_cast]
    push_cast; ring

/-- When $d \ge 3$ is odd and `ringChar F ≠ 2`, if `typeIIIMinusParamArray` satisfies injectivity
of $\theta, \theta^*$ and nonvanishing of $\varphi, \phi$, then it is an admissible parameter
array of type $\mathrm{III}^-$ with fundamental constant $\beta = -2$. -/
theorem isAdmissible_and_hasParamArrayType_typeIIIMinus (hd : 3 ≤ d) (hodd : Odd d)
    (hc : ringChar F ≠ 2) {δ s h δstar sstar hstar τ : F}
    (hinj : Function.Injective
      (typeIIIMinusParamArray (d := d) δ s h δstar sstar hstar τ).theta ∧
      Function.Injective
      (typeIIIMinusParamArray (d := d) δ s h δstar sstar hstar τ).thetaStar)
    (hsplit : (∀ k : Fin d,
        (typeIIIMinusParamArray (d := d) δ s h δstar sstar hstar τ).varphi k ≠ 0) ∧
      (∀ k : Fin d,
        (typeIIIMinusParamArray (d := d) δ s h δstar sstar hstar τ).phi k ≠ 0)) :
    let P := typeIIIMinusParamArray (d := d) δ s h δstar sstar hstar τ
    P.IsAdmissible ∧ HasParamArrayType P .typeIIIMinus ∧ P.fundConst hd = -2 := by
  let P := typeIIIMinusParamArray (d := d) δ s h δstar sstar hstar τ
  have h2s : 2 * s ≠ 0 := by
    have h0last : P.theta 0 - P.theta (Fin.last d) = 2 * s := by
      have h0 := typeIIIMinusParamArray_theta_sub_rev_of_odd hc hodd δ s h δstar sstar hstar τ 0
      simpa [P, show Fin.rev (0 : Fin (d + 1)) = Fin.last d from Fin.ext (by simp)] using h0
    rw [← h0last]; exact sub_ne_zero.mpr (hinj.1.ne (Fin.ne_of_val_ne (by simp; omega)))
  have hrat_θ : ∀ i (hi : i + 3 ≤ d),
      (P.theta ⟨i, by omega⟩ - P.theta ⟨i + 3, by omega⟩) /
        (P.theta ⟨i + 1, by omega⟩ - P.theta ⟨i + 2, by omega⟩) = (-2 : F) + 1 := fun i hi ↦ by
    rw [typeIIIMinusParamArray_ratio_eq_neg_one hc hinj.1 i hi]; ring
  have hrat_θs : ∀ i (hi : i + 3 ≤ d),
      (P.thetaStar ⟨i, by omega⟩ - P.thetaStar ⟨i + 3, by omega⟩) /
        (P.thetaStar ⟨i + 1, by omega⟩ - P.thetaStar ⟨i + 2, by omega⟩) = (-2 : F) + 1 :=
    fun i hi ↦ by
      have hinj' : Function.Injective
          (typeIIIMinusParamArray (d := d) δstar sstar hstar δ s h τ).theta := hinj.2
      rw [typeIIIMinusParamArray_thetaStar_eq_swap,
        typeIIIMinusParamArray_ratio_eq_neg_one hc hinj' i hi]; ring
  have hAdm : P.IsAdmissible := (ParamArray.isAdmissible_def P).mpr ⟨hinj, hsplit,
    fun hd1 k ↦ typeIIIMinusParamArray_varphi_eq_symSum hc hd1 hodd h2s k,
    fun hd1 k ↦ typeIIIMinusParamArray_phi_eq_symSum hc hd1 hodd h2s k,
    ⟨-2, hrat_θ, hrat_θs⟩⟩
  have hβ : P.fundConst hd = -2 := by rw [ParamArray.fundConst_def, hrat_θ 0 (by omega)]; ring
  exact ⟨hAdm, ⟨hd, hβ, hc, hodd⟩, hβ⟩

private lemma theta_form_of_isBetaGammaRecurrent_neg_two {d : ℕ} (hd : 3 ≤ d)
    (hc : ringChar F ≠ 2) {θ : Fin (d + 1) → F} {γ : F}
    (hrec : IsBetaGammaRecurrent (-2) γ θ) :
    let h := (θ ⟨2, by omega⟩ - θ 0) / 2
    let δ := (2 * θ ⟨1, by omega⟩ + θ ⟨2, by omega⟩ + θ 0) / 4
    let s := (θ 0 - θ ⟨2, by omega⟩) / 4 + (θ 0 - θ ⟨1, by omega⟩) / 2 + h * ((d : F) / 2)
    ∀ i : Fin (d + 1), θ i = if Even (i : ℕ) then δ + s + h * ((i : F) - (d : F) / 2)
      else δ - s - h * ((i : F) - (d : F) / 2) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two' hc
  have h4 : (4 : F) ≠ 0 := by simpa [show (4 : F) = 2 * 2 by norm_num] using mul_ne_zero h2 h2
  intro h δ s
  have h2h : 2 * h = θ ⟨2, by omega⟩ - θ 0 := mul_div_cancel₀ _ h2
  have h4δ : 4 * δ = 2 * θ ⟨1, by omega⟩ + θ ⟨2, by omega⟩ + θ 0 := mul_div_cancel₀ _ h4
  have h4s : 4 * s = θ 0 - θ ⟨2, by omega⟩ + 2 * (θ 0 - θ ⟨1, by omega⟩) +
      4 * h * ((d : F) / 2) := by
    dsimp only [s]
    have ha : 4 * ((θ 0 - θ ⟨2, by omega⟩) / 4) = θ 0 - θ ⟨2, by omega⟩ := mul_div_cancel₀ _ h4
    have hb : 2 * ((θ 0 - θ ⟨1, by omega⟩) / 2) = θ 0 - θ ⟨1, by omega⟩ := mul_div_cancel₀ _ h2
    linear_combination ha + 2 * hb
  have hγ : γ = 4 * δ := by
    have eq0 := hrec 0 (by omega)
    rw [show (⟨0, by omega⟩ : Fin (d + 1)) = 0 from rfl,
      show (⟨0 + 1, by omega⟩ : Fin (d + 1)) = ⟨1, by omega⟩ from rfl,
      show (⟨0 + 2, by omega⟩ : Fin (d + 1)) = ⟨2, by omega⟩ from rfl] at eq0
    rw [h4δ]; linear_combination -eq0
  suffices hall : ∀ n : ℕ, (hn : n ≤ d) → θ ⟨n, by omega⟩ =
      if Even n then δ + s + h * ((n : F) - (d : F) / 2)
      else δ - s - h * ((n : F) - (d : F) / 2) from fun i ↦ hall i.1 (Nat.le_of_lt_succ i.isLt)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    match n with
    | 0 =>
      simp only [show (⟨0, by omega⟩ : Fin (d + 1)) = 0 from rfl,
        show Even (0 : ℕ) by decide, ↓reduceIte, Nat.cast_zero]
      exact mul_left_cancel₀ h4 (by linear_combination -h4δ - h4s)
    | 1 =>
      simp only [show ¬ Even (1 : ℕ) by decide, ↓reduceIte, Nat.cast_one]
      exact mul_left_cancel₀ h4 (by linear_combination -h4δ + h4s + 2 * h2h)
    | n + 2 =>
      have eqn := hrec n (by omega)
      have ih0 := ih n (by omega) (by omega); have ih1 := ih (n + 1) (by omega) (by omega)
      have he2 : Even (n + 2) ↔ Even n := by
        rw [show n + 2 = (n + 1) + 1 by omega, Nat.even_add_one, Nat.even_add_one, not_not]
      have he1 : Even (n + 1) ↔ ¬ Even n := Nat.even_add_one
      by_cases hnev : Even n
      · simp only [hnev, mt he1.mp (not_not.mpr hnev), he2.mpr hnev, ↓reduceIte] at ih0 ih1 ⊢
        push_cast at ih1 ⊢; linear_combination eqn + hγ - 2 * ih1 - ih0
      · simp only [hnev, he1.mpr hnev, mt he2.mp hnev, ↓reduceIte] at ih0 ih1 ⊢
        push_cast at ih1 ⊢; linear_combination eqn + hγ - 2 * ih1 - ih0

/-- Uniqueness of the basic sequence for `typeIIIMinusParamArray` when $d \ge 2$ and
`ringChar F ≠ 2`. -/
theorem typeIIIMinusParamArray_inj (hd : 2 ≤ d) (hc : ringChar F ≠ 2)
    {δ₁ s₁ h₁ δstar₁ sstar₁ hstar₁ τ₁ δ₂ s₂ h₂ δstar₂ sstar₂ hstar₂ τ₂ : F}
    (heq : typeIIIMinusParamArray (d := d) δ₁ s₁ h₁ δstar₁ sstar₁ hstar₁ τ₁ =
      typeIIIMinusParamArray (d := d) δ₂ s₂ h₂ δstar₂ sstar₂ hstar₂ τ₂) :
    δ₁ = δ₂ ∧ s₁ = s₂ ∧ h₁ = h₂ ∧ δstar₁ = δstar₂ ∧ sstar₁ = sstar₂ ∧
      hstar₁ = hstar₂ ∧ τ₁ = τ₂ := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two' hc
  have h4 : (4 : F) ≠ 0 := by simpa [show (4 : F) = 2 * 2 by norm_num] using mul_ne_zero h2 h2
  have hθ := fun i ↦ congr_fun (congrArg ParamArray.theta heq) i
  have hθs := fun i ↦ congr_fun (congrArg ParamArray.thetaStar heq) i
  have hφ0 := congr_fun (congrArg ParamArray.varphi heq) ⟨0, by omega⟩
  have e0 := hθ 0; have e1 := hθ ⟨1, by omega⟩; have e2 := hθ ⟨2, by omega⟩
  simp only [typeIIIMinusParamArray_theta, Fin.val_zero, show Even (0 : ℕ) by decide,
    show ¬ Even (1 : ℕ) by decide, show Even (2 : ℕ) by decide, ↓reduceIte,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at e0 e1 e2
  have hh : h₁ = h₂ := mul_left_cancel₀ h2 (by linear_combination e2 - e0); subst hh
  have hδ : δ₁ = δ₂ := mul_left_cancel₀ h4 (by linear_combination e0 + 2 * e1 + e2); subst hδ
  have hs : s₁ = s₂ := mul_left_cancel₀ h2 (by linear_combination e0 - e1); subst hs
  have es0 := hθs 0; have es1 := hθs ⟨1, by omega⟩; have es2 := hθs ⟨2, by omega⟩
  simp only [typeIIIMinusParamArray_thetaStar, Fin.val_zero, show Even (0 : ℕ) by decide,
    show ¬ Even (1 : ℕ) by decide, show Even (2 : ℕ) by decide, ↓reduceIte,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at es0 es1 es2
  have hhs : hstar₁ = hstar₂ := mul_left_cancel₀ h2 (by linear_combination es2 - es0); subst hhs
  have hδs : δstar₁ = δstar₂ := mul_left_cancel₀ h4 (by linear_combination es0 + 2 * es1 + es2)
  subst hδs
  have hss : sstar₁ = sstar₂ := mul_left_cancel₀ h2 (by linear_combination es0 - es1); subst hss
  simp only [typeIIIMinusParamArray_varphi, show ¬ Even ((0 : ℕ) + 1) by decide,
    ↓reduceIte] at hφ0
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by linear_combination hφ0⟩

/-- Every admissible parameter array $P$ over $F$ of type $\mathrm{III}^-$ arises from a unique
basic sequence $(\delta, s, h, \delta^*, s^*, h^*, \tau) \in F^7$. -/
theorem existsUnique_typeIIIMinusParamArray {P : ParamArray F d} (hP : P.IsAdmissible)
    (hT : HasParamArrayType P .typeIIIMinus) :
    ∃! u : F × F × F × F × F × F × F,
      P = typeIIIMinusParamArray u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1
        u.2.2.2.2.2.1 u.2.2.2.2.2.2 := by
  rcases hT with ⟨hd, hβ, hc, hodd⟩
  have hrec_θ : IsBetaGammaRecurrent (-2) (P.gamma hd) P.theta := by
    simpa [hβ] using hP.isBetaGammaRecurrent_theta hd
  have hrec_θs : IsBetaGammaRecurrent (-2) (P.dual.gamma hd) P.thetaStar := by
    have hβ_dual : P.dual.fundConst hd = -2 := (hP.dual_fundConst hd).trans hβ
    have hrec := hP.dual.isBetaGammaRecurrent_theta hd
    rw [hβ_dual, ParamArray.dual_def] at hrec; exact hrec
  let h := (P.theta ⟨2, by omega⟩ - P.theta 0) / 2
  let δ := (2 * P.theta ⟨1, by omega⟩ + P.theta ⟨2, by omega⟩ + P.theta 0) / 4
  let s := (P.theta 0 - P.theta ⟨2, by omega⟩) / 4 + (P.theta 0 - P.theta ⟨1, by omega⟩) / 2 +
    h * ((d : F) / 2)
  let hstar := (P.thetaStar ⟨2, by omega⟩ - P.thetaStar 0) / 2
  let δstar := (2 * P.thetaStar ⟨1, by omega⟩ + P.thetaStar ⟨2, by omega⟩ + P.thetaStar 0) / 4
  let sstar := (P.thetaStar 0 - P.thetaStar ⟨2, by omega⟩) / 4 +
    (P.thetaStar 0 - P.thetaStar ⟨1, by omega⟩) / 2 + hstar * ((d : F) / 2)
  let τ := P.varphi ⟨0, by omega⟩ + 2 * s * sstar - (d : F) * h * hstar +
    (s * hstar + sstar * h) * (1 - (d : F))
  let Q := typeIIIMinusParamArray (d := d) δ s h δstar sstar hstar τ
  have hθ_eq : P.theta = Q.theta :=
    funext (theta_form_of_isBetaGammaRecurrent_neg_two hd hc hrec_θ)
  have hθs_eq : P.thetaStar = Q.thetaStar :=
    funext (theta_form_of_isBetaGammaRecurrent_neg_two hd hc hrec_θs)
  have hφ0_eq : P.varphi ⟨0, by omega⟩ = Q.varphi ⟨0, by omega⟩ := by
    dsimp only [Q, τ]; rw [typeIIIMinusParamArray_varphi]
    simp only [show ¬ Even ((0 : ℕ) + 1) by decide, ↓reduceIte]; push_cast; ring
  have h2s : 2 * s ≠ 0 := by
    have h0last : Q.theta 0 - Q.theta (Fin.last d) = 2 * s := by
      have h0 := typeIIIMinusParamArray_theta_sub_rev_of_odd hc hodd δ s h δstar sstar hstar τ 0
      have hrev0 : Fin.rev (0 : Fin (d + 1)) = Fin.last d := Fin.ext (by simp)
      simpa [Q, hrev0] using h0
    rw [← h0last, ← hθ_eq]
    exact sub_ne_zero.mpr (hP.1.1.ne (Fin.ne_of_val_ne (by simp; omega)))
  have hPQ : P = Q :=
    ParamArray.eq_of_varphi_zero_eq (by omega) (hP.2.2.1 (by omega)) (hP.2.2.2.1 (by omega))
      (fun k ↦ typeIIIMinusParamArray_varphi_eq_symSum hc (by omega) hodd h2s k)
      (fun k ↦ typeIIIMinusParamArray_phi_eq_symSum hc (by omega) hodd h2s k)
      hθ_eq hθs_eq hφ0_eq
  refine ⟨(δ, s, h, δstar, sstar, hstar, τ), hPQ, ?_⟩
  rintro ⟨δ', s', h', δstar', sstar', hstar', τ'⟩ hPQ'
  rcases typeIIIMinusParamArray_inj (by omega) hc (hPQ'.symm.trans hPQ) with
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rfl

end ParamArrayAnsatz

section BasicSequenceAndConditions

variable {F V V' : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup V'] [Module F V'] {d : ℕ}

private lemma even_natCast_ne_zero_of_char_bound {m : ℕ}
    (hc : ringChar F ≠ 2) (hc_bound : ringChar F = 0 ∨ (d - 1) / 2 < ringChar F)
    (hm_ev : Even m) (hm_pos : 1 ≤ m) (hm_le : m ≤ d - 1) :
    (m : F) ≠ 0 := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two' hc
  rcases hm_ev with ⟨t, ht⟩
  have ht_ne : (t : F) ≠ 0 := fun ht0 ↦ by
    have hdiv : ringChar F ∣ t := (ringChar.spec F t).mp ht0
    rcases hc_bound with hzero | hlt
    · rw [hzero, zero_dvd_iff] at hdiv; omega
    · have := Nat.le_of_dvd (by omega) hdiv; omega
  rw [show m = 2 * t by omega, Nat.cast_mul, Nat.cast_ofNat]
  exact mul_ne_zero h2 ht_ne

private lemma typeIIIMinus_theta_injective_iff (hd : 3 ≤ d) (hodd : Odd d) (hc : ringChar F ≠ 2)
    (δ s h δstar sstar hstar τ : F) :
    Function.Injective
      (typeIIIMinusParamArray (d := d) δ s h δstar sstar hstar τ).theta ↔
      (ringChar F = 0 ∨ (d - 1) / 2 < ringChar F) ∧ h ≠ 0 ∧
        ∀ i : ℤ, Even i → 1 - (d : ℤ) ≤ i → i ≤ (d : ℤ) - 1 → 2 * s ≠ (i : F) * h := by
  let P := typeIIIMinusParamArray (d := d) δ s h δstar sstar hstar τ
  constructor
  · intro hinj
    have hdiff20 : P.theta ⟨2, by omega⟩ - P.theta 0 = 2 * h := by
      have e :=
        typeIIIMinusParamArray_theta_sub_eq (d := d) hc δ s h δstar sstar hstar τ ⟨2, by omega⟩ 0
      simp only [show Even (2 : ℕ) by decide, show Even (0 : ℕ) by decide, ↓reduceIte,
        Fin.val_zero, Nat.cast_ofNat, Nat.cast_zero, sub_zero] at e
      dsimp only [P]; linear_combination e
    have hh_ne : h ≠ 0 := fun hh0 ↦
      hinj.ne (Fin.ne_of_val_ne (i := ⟨2, by omega⟩) (j := 0) (by simp))
        (sub_eq_zero.mp (by rw [hdiff20, hh0, mul_zero]))
    have hc_bound : ringChar F = 0 ∨ (d - 1) / 2 < ringChar F := by
      rcases Nat.eq_zero_or_pos (ringChar F) with hp0 | hp_pos
      · exact Or.inl hp0
      · refine Or.inr (lt_of_not_ge fun hpd ↦ ?_)
        have e := typeIIIMinusParamArray_theta_sub_eq (d := d) hc δ s h δstar sstar hstar τ
          ⟨2 * ringChar F, by omega⟩ 0
        simp only [even_two_mul (ringChar F), show Even (0 : ℕ) by decide, ↓reduceIte,
          Fin.val_zero, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, sub_zero,
          (ringChar.spec F (ringChar F)).mpr dvd_rfl, mul_zero] at e
        exact hinj.ne (Fin.ne_of_val_ne (by simp; omega)) (sub_eq_zero.mp e)
    refine ⟨hc_bound, hh_ne, fun i hi_ev hi_lo hi_hi h2s ↦ ?_⟩
    rcases hodd with ⟨m, rfl⟩
    rcases hi_ev with ⟨r, rfl⟩
    let a : ℕ := if 0 ≤ r then 2 * (m - r.toNat) else 2 * m
    let b : ℕ := if 0 ≤ r then 1 else 2 * (-r).toNat + 1
    have ha_lt : a < 2 * m + 1 + 1 := by dsimp only [a]; split_ifs <;> omega
    have hb_lt : b < 2 * m + 1 + 1 := by dsimp only [b]; split_ifs <;> omega
    have ha_ev : Even a := by dsimp only [a]; split_ifs <;> exact even_two_mul _
    have hb_odd : ¬ Even b := by
      dsimp only [b]; split_ifs
      · decide
      · rw [Nat.even_add_one]; simp
    have heq := typeIIIMinusParamArray_theta_sub_eq hc δ s h δstar sstar hstar τ
      ⟨a, ha_lt⟩ ⟨b, hb_lt⟩
    simp only [ha_ev, hb_odd, ↓reduceIte] at heq
    have hcast : ((a : F) + (b : F) - ((2 * m + 1 : ℕ) : F)) = -(((r + r : ℤ) : F)) := by
      have hint : (a : ℤ) + (b : ℤ) - ((2 * m + 1 : ℕ) : ℤ) = -(r + r) := by
        dsimp only [a, b]; split_ifs <;> omega
      have h1 := congrArg (Int.cast (R := F)) hint
      push_cast at h1 ⊢; exact h1
    rw [hcast] at heq
    have hzero : P.theta ⟨a, ha_lt⟩ - P.theta ⟨b, hb_lt⟩ = 0 := by
      dsimp only [P]; linear_combination heq + h2s
    have hab_ne : (⟨a, ha_lt⟩ : Fin (2 * m + 1 + 1)) ≠ ⟨b, hb_lt⟩ :=
      Fin.ne_of_val_ne (fun (hab : a = b) ↦ hb_odd (hab ▸ ha_ev))
    exact hinj.ne hab_ne (sub_eq_zero.mp hzero)
  · rintro ⟨hc_bound, hh_ne, hs_cond⟩ u v huv
    by_contra huv_ne
    have hsub0 : P.theta u - P.theta v = 0 := sub_eq_zero.mpr huv
    rw [typeIIIMinusParamArray_theta_sub_eq hc] at hsub0
    have hsame : ∀ a b : Fin (d + 1), (Even (a : ℕ) ↔ Even (b : ℕ)) → a ≠ b →
        ((a : F) - (b : F)) ≠ 0 := by
      intro a b hpar hab heq
      wlog hlt : (b : ℕ) < (a : ℕ) generalizing a b
      · exact this b a hpar.symm hab.symm (by linear_combination -heq)
          (Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (Fin.val_ne_of_ne hab))
      let diff : ℕ := (a : ℕ) - (b : ℕ)
      have hdiff_ev : Even diff := (Nat.even_sub (Nat.le_of_lt hlt)).mpr hpar
      have hdiff_le : diff ≤ d - 1 := by
        rcases hodd with ⟨m, rfl⟩
        by_cases ha_eq : (a : ℕ) = 2 * m + 1
        · have ha_odd : ¬ Even (a : ℕ) := by rw [ha_eq, Nat.even_add_one]; simp
          have hb_ne0 : (b : ℕ) ≠ 0 := fun hb0 ↦ ha_odd (hpar.mpr (by rw [hb0]; decide))
          dsimp only [diff]; omega
        · have := a.isLt; dsimp only [diff]; omega
      have hne0 := even_natCast_ne_zero_of_char_bound hc hc_bound hdiff_ev
        (by dsimp only [diff]; omega) hdiff_le
      have hcast : (diff : F) = (a : F) - (b : F) := by
        have hc1 : (diff : F) + (b : F) = (a : F) := by
          rw [← Nat.cast_add, show diff + (b : ℕ) = (a : ℕ) by dsimp only [diff]; omega]
        linear_combination hc1
      exact hne0 (hcast.trans heq)
    have hopp : ∀ a b : Fin (d + 1), Even (a : ℕ) → ¬ Even (b : ℕ) →
        2 * s + h * ((a : F) + (b : F) - (d : F)) ≠ 0 := by
      intro a b ha_ev hb_odd h0
      let i : ℤ := (d : ℤ) - (a : ℤ) - (b : ℤ)
      have ha_le : (a : ℕ) ≤ d - 1 := by
        rcases hodd with ⟨m, hm⟩
        by_contra hgt
        have ha_d : (a : ℕ) = d := by have := a.isLt; omega
        exact Nat.not_even_iff_odd.mpr ⟨m, hm⟩ (ha_d ▸ ha_ev)
      have hb_ge : 1 ≤ (b : ℕ) := by
        by_contra hlt; exact hb_odd ((show (b : ℕ) = 0 by omega) ▸ by decide)
      have hi_ev : Even i := by
        rcases hodd with ⟨m, hm⟩; rcases ha_ev with ⟨ra, hra⟩
        rcases Nat.not_even_iff_odd.mp hb_odd with ⟨rb, hrb⟩
        exact ⟨(m : ℤ) - (ra : ℤ) - (rb : ℤ), by dsimp only [i]; omega⟩
      apply hs_cond i hi_ev (by have := b.isLt; dsimp only [i]; omega) (by dsimp only [i]; omega)
      have hcast : (i : F) = (d : F) - (a : F) - (b : F) := by dsimp only [i]; push_cast; ring
      rw [hcast]; linear_combination h0
    by_cases hu : Even (u : ℕ) <;> by_cases hv : Even (v : ℕ)
    · simp only [hu, hv, ↓reduceIte] at hsub0
      exact mul_ne_zero hh_ne (hsame u v (iff_of_true hu hv) huv_ne) hsub0
    · simp only [hu, hv, ↓reduceIte] at hsub0; exact hopp u v hu hv hsub0
    · simp only [hu, hv, ↓reduceIte, neg_eq_zero] at hsub0
      exact hopp v u hv hu (by linear_combination hsub0)
    · simp only [hu, hv, ↓reduceIte] at hsub0
      exact mul_ne_zero hh_ne (hsame v u (iff_of_false hv hu) (Ne.symm huv_ne)) hsub0

/-- For odd $d \ge 3$ and `ringChar F ≠ 2`, injectivity of $\theta, \theta^*$ and nonvanishing of
$\varphi, \phi$ for `typeIIIMinusParamArray` are equivalent to the six characteristic, step,
shift, and split-constant conditions on $(\delta, s, h, \delta^*, s^*, h^*, \tau)$. -/
theorem typeIIIMinusParamArray_injective_and_splitSeq_ne_zero_iff (hd : 3 ≤ d) (hodd : Odd d)
    (hc : ringChar F ≠ 2) (δ s h δstar sstar hstar τ : F) :
    ((Function.Injective
          (typeIIIMinusParamArray (d := d) δ s h δstar sstar hstar τ).theta ∧
        Function.Injective
          (typeIIIMinusParamArray (d := d) δ s h δstar sstar hstar τ).thetaStar) ∧
      (∀ k : Fin d,
        (typeIIIMinusParamArray (d := d) δ s h δstar sstar hstar τ).varphi k ≠ 0) ∧
      (∀ k : Fin d,
        (typeIIIMinusParamArray (d := d) δ s h δstar sstar hstar τ).phi k ≠ 0)) ↔
      (ringChar F = 0 ∨ (d - 1) / 2 < ringChar F) ∧
      (h ≠ 0 ∧ hstar ≠ 0) ∧
      (∀ i : ℤ, Even i → 1 - (d : ℤ) ≤ i → i ≤ (d : ℤ) - 1 → 2 * s ≠ (i : F) * h) ∧
      (∀ i : ℤ, Even i → 1 - (d : ℤ) ≤ i → i ≤ (d : ℤ) - 1 → 2 * sstar ≠ (i : F) * hstar) ∧
      (∀ i : ℕ, Odd i → 1 ≤ i → i ≤ d →
        τ ≠ 2 * s * sstar - (i : F) * ((d : F) - (i : F) + 1) * h * hstar +
          (s * hstar + sstar * h) * (2 * (i : F) - (d : F) - 1)) ∧
      (∀ i : ℕ, Odd i → 1 ≤ i → i ≤ d →
        τ ≠ -2 * s * sstar - (i : F) * ((d : F) - (i : F) + 1) * h * hstar -
          (s * hstar - sstar * h) * (2 * (i : F) - (d : F) - 1)) := by
  rw [typeIIIMinus_theta_injective_iff hd hodd hc δ s h δstar sstar hstar τ,
    typeIIIMinusParamArray_thetaStar_eq_swap,
    typeIIIMinus_theta_injective_iff hd hodd hc δstar sstar hstar δ s h τ]
  constructor
  · rintro ⟨⟨⟨hc_bound, hh, hs⟩, ⟨_, hhs, hss⟩⟩, hφ, hϕ⟩
    refine ⟨hc_bound, ⟨hh, hhs⟩, hs, hss, fun i hi_odd hi1 hid hτ ↦ ?_,
      fun i hi_odd hi1 hid hτ ↦ ?_⟩
    · have hne := hφ ⟨i - 1, by omega⟩
      rw [typeIIIMinusParamArray_varphi] at hne; dsimp only at hne
      simp only [show (i - 1) + 1 = i by omega, Nat.not_even_iff_odd.mpr hi_odd,
        ↓reduceIte] at hne
      exact hne (by linear_combination hτ)
    · have hne := hϕ ⟨i - 1, by omega⟩
      rw [typeIIIMinusParamArray_phi] at hne; dsimp only at hne
      simp only [show (i - 1) + 1 = i by omega, Nat.not_even_iff_odd.mpr hi_odd,
        ↓reduceIte] at hne
      exact hne (by linear_combination hτ)
  · rintro ⟨hc_bound, ⟨hh, hhs⟩, hs, hss, hτ1, hτ2⟩
    have heven_prod : ∀ k : Fin d, Even ((k : ℕ) + 1) →
        h * hstar * (((k : ℕ) + 1 : ℕ) : F) *
          ((d : F) - (((k : ℕ) + 1 : ℕ) : F) + 1) ≠ 0 := fun k hm_ev ↦ by
      let m := (k : ℕ) + 1
      have hm_ge2 : 2 ≤ m := by rcases hm_ev with ⟨t, ht⟩; dsimp only [m] at *; omega
      have hm_le : m ≤ d - 1 := by
        rcases hodd with ⟨r, hr⟩
        by_contra hgt
        exact Nat.not_even_iff_odd.mpr ⟨r, hr⟩
          ((show m = d by have := k.isLt; dsimp only [m] at *; omega) ▸ hm_ev)
      have hm_ne := even_natCast_ne_zero_of_char_bound hc hc_bound hm_ev (by omega) hm_le
      let n := d + 1 - m
      have hn_ev : Even n := by
        rcases hodd with ⟨r, hr⟩; rcases hm_ev with ⟨t, ht⟩
        exact ⟨r + 1 - t, by dsimp only [n]; omega⟩
      have hn_ne := even_natCast_ne_zero_of_char_bound hc hc_bound hn_ev
        (by dsimp only [n]; omega) (by dsimp only [n]; omega)
      have hn_cast : (d : F) - (m : F) + 1 = (n : F) := by
        have hc1 := congrArg (Nat.cast (R := F)) (show n + m = d + 1 by dsimp only [n]; omega)
        push_cast at hc1; linear_combination -hc1
      change h * hstar * (m : F) * ((d : F) - (m : F) + 1) ≠ 0
      rw [hn_cast]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hh hhs) hm_ne) hn_ne
    refine ⟨⟨⟨hc_bound, hh, hs⟩, ⟨hc_bound, hhs, hss⟩⟩, fun k ↦ ?_, fun k ↦ ?_⟩
    · rw [typeIIIMinusParamArray_varphi]; dsimp only
      by_cases hm : Even ((k : ℕ) + 1)
      · simp only [hm, ↓reduceIte]; exact heven_prod k hm
      · simp only [hm, ↓reduceIte]
        exact fun h0 ↦ hτ1 ((k : ℕ) + 1) (Nat.not_even_iff_odd.mp hm) (by omega) (by omega)
          (by linear_combination h0)
    · rw [typeIIIMinusParamArray_phi]; dsimp only
      by_cases hm : Even ((k : ℕ) + 1)
      · simp only [hm, ↓reduceIte]; exact heven_prod k hm
      · simp only [hm, ↓reduceIte]
        exact fun h0 ↦ hτ2 ((k : ℕ) + 1) (Nat.not_even_iff_odd.mp hm) (by omega) (by omega)
          (by linear_combination h0)

/-- Admissibility characterization for `typeIIIMinusParamArray` when $d \ge 3$ is odd and
`ringChar F ≠ 2`. -/
theorem isAdmissible_typeIIIMinusParamArray_iff (hd : 3 ≤ d) (hodd : Odd d)
    (hc : ringChar F ≠ 2) (δ s h δstar sstar hstar τ : F) :
    (typeIIIMinusParamArray (d := d) δ s h δstar sstar hstar τ).IsAdmissible ↔
      (ringChar F = 0 ∨ (d - 1) / 2 < ringChar F) ∧
      (h ≠ 0 ∧ hstar ≠ 0) ∧
      (∀ i : ℤ, Even i → 1 - (d : ℤ) ≤ i → i ≤ (d : ℤ) - 1 → 2 * s ≠ (i : F) * h) ∧
      (∀ i : ℤ, Even i → 1 - (d : ℤ) ≤ i → i ≤ (d : ℤ) - 1 → 2 * sstar ≠ (i : F) * hstar) ∧
      (∀ i : ℕ, Odd i → 1 ≤ i → i ≤ d →
        τ ≠ 2 * s * sstar - (i : F) * ((d : F) - (i : F) + 1) * h * hstar +
          (s * hstar + sstar * h) * (2 * (i : F) - (d : F) - 1)) ∧
      (∀ i : ℕ, Odd i → 1 ≤ i → i ≤ d →
        τ ≠ -2 * s * sstar - (i : F) * ((d : F) - (i : F) + 1) * h * hstar -
          (s * hstar - sstar * h) * (2 * (i : F) - (d : F) - 1)) := by
  rw [← typeIIIMinusParamArray_injective_and_splitSeq_ne_zero_iff hd hodd hc]
  exact ⟨fun hAdm ↦ ⟨hAdm.1, hAdm.2.1⟩,
    fun ⟨hinj, hsplit⟩ ↦
      (isAdmissible_and_hasParamArrayType_typeIIIMinus hd hodd hc hinj hsplit).1⟩

/-- Predicate stating that $P$ is an admissible parameter array of type $\mathrm{III}^-$ over $F$
with basic sequence $(\delta, s, h, \delta^*, s^*, h^*, \tau)$. -/
def IsTypeIIIMinusBasicSeq (P : ParamArray F d) (δ s h δstar sstar hstar τ : F) : Prop :=
  P.IsAdmissible ∧ HasParamArrayType P .typeIIIMinus ∧
    P = typeIIIMinusParamArray δ s h δstar sstar hstar τ

/-- Definitional expansion of `IsTypeIIIMinusBasicSeq`. -/
theorem isTypeIIIMinusBasicSeq_def (P : ParamArray F d) (δ s h δstar sstar hstar τ : F) :
    IsTypeIIIMinusBasicSeq P δ s h δstar sstar hstar τ ↔
      P.IsAdmissible ∧ HasParamArrayType P .typeIIIMinus ∧
        P = typeIIIMinusParamArray δ s h δstar sstar hstar τ := Iff.rfl

section Projections

variable {P P' : ParamArray F d} {Φ : LeonardSys F V d} {Φ' : LeonardSys F V' d}
  {δ s h δstar sstar hstar τ δ' s' h' δstar' sstar' hstar' τ' : F}

/-- Admissibility projection from `IsTypeIIIMinusBasicSeq`. -/
theorem IsTypeIIIMinusBasicSeq.isAdmissible
    (hB : IsTypeIIIMinusBasicSeq P δ s h δstar sstar hstar τ) : P.IsAdmissible := hB.1

/-- Type-$\mathrm{III}^-$ classification projection from `IsTypeIIIMinusBasicSeq`. -/
theorem IsTypeIIIMinusBasicSeq.hasParamArrayType
    (hB : IsTypeIIIMinusBasicSeq P δ s h δstar sstar hstar τ) :
    HasParamArrayType P .typeIIIMinus := hB.2.1

/-- Parameter-array equality projection from `IsTypeIIIMinusBasicSeq`. -/
theorem IsTypeIIIMinusBasicSeq.paramArray_eq
    (hB : IsTypeIIIMinusBasicSeq P δ s h δstar sstar hstar τ) :
    P = typeIIIMinusParamArray δ s h δstar sstar hstar τ := hB.2.2

/-- Diameter bound $d \ge 3$ from `IsTypeIIIMinusBasicSeq`. -/
theorem IsTypeIIIMinusBasicSeq.three_le
    (hB : IsTypeIIIMinusBasicSeq P δ s h δstar sstar hstar τ) : 3 ≤ d := hB.2.1.choose

/-- Odd-diameter projection `Odd d` from `IsTypeIIIMinusBasicSeq`. -/
theorem IsTypeIIIMinusBasicSeq.odd
    (hB : IsTypeIIIMinusBasicSeq P δ s h δstar sstar hstar τ) : Odd d := hB.2.1.choose_spec.2.2

/-- Non-characteristic-$2$ projection `ringChar F ≠ 2` from `IsTypeIIIMinusBasicSeq`. -/
theorem IsTypeIIIMinusBasicSeq.ringChar_ne_two
    (hB : IsTypeIIIMinusBasicSeq P δ s h δstar sstar hstar τ) : ringChar F ≠ 2 :=
  hB.2.1.choose_spec.2.1

/-- Fundamental-constant projection `P.fundConst hd = -2` from `IsTypeIIIMinusBasicSeq`. -/
theorem IsTypeIIIMinusBasicSeq.fundConst_eq
    (hB : IsTypeIIIMinusBasicSeq P δ s h δstar sstar hstar τ) (hd : 3 ≤ d) :
    P.fundConst hd = -2 := hB.2.1.choose_spec.1

/-- Primary-eigenvalue formula from `IsTypeIIIMinusBasicSeq`. -/
theorem IsTypeIIIMinusBasicSeq.theta_eq
    (hP : IsTypeIIIMinusBasicSeq P δ s h δstar sstar hstar τ) (i : Fin (d + 1)) :
    P.theta i = if Even (i : ℕ) then δ + s + h * ((i : F) - (d : F) / 2)
      else δ - s - h * ((i : F) - (d : F) / 2) := by
  rw [hP.paramArray_eq, typeIIIMinusParamArray_theta]

/-- Dual-eigenvalue formula from `IsTypeIIIMinusBasicSeq`. -/
theorem IsTypeIIIMinusBasicSeq.thetaStar_eq
    (hP : IsTypeIIIMinusBasicSeq P δ s h δstar sstar hstar τ) (i : Fin (d + 1)) :
    P.thetaStar i = if Even (i : ℕ) then δstar + sstar + hstar * ((i : F) - (d : F) / 2)
      else δstar - sstar - hstar * ((i : F) - (d : F) / 2) := by
  rw [hP.paramArray_eq, typeIIIMinusParamArray_thetaStar]

/-- First split-sequence formula from `IsTypeIIIMinusBasicSeq`. -/
theorem IsTypeIIIMinusBasicSeq.varphi_eq
    (hP : IsTypeIIIMinusBasicSeq P δ s h δstar sstar hstar τ) (k : Fin d) :
    P.varphi k = let m := (k : ℕ) + 1; let i : F := m
      if Even m then h * hstar * i * ((d : F) - i + 1)
      else τ - 2 * s * sstar + i * ((d : F) - i + 1) * h * hstar -
        (s * hstar + sstar * h) * (2 * i - (d : F) - 1) := by
  rw [hP.paramArray_eq, typeIIIMinusParamArray_varphi]

/-- Second split-sequence formula from `IsTypeIIIMinusBasicSeq`. -/
theorem IsTypeIIIMinusBasicSeq.phi_eq
    (hP : IsTypeIIIMinusBasicSeq P δ s h δstar sstar hstar τ) (k : Fin d) :
    P.phi k = let m := (k : ℕ) + 1; let i : F := m
      if Even m then h * hstar * i * ((d : F) - i + 1)
      else τ + 2 * s * sstar + i * ((d : F) - i + 1) * h * hstar +
        (s * hstar - sstar * h) * (2 * i - (d : F) - 1) := by
  rw [hP.paramArray_eq, typeIIIMinusParamArray_phi]

/-- Uniqueness of the basic sequence for `IsTypeIIIMinusBasicSeq`. -/
theorem IsTypeIIIMinusBasicSeq.eq
    (hB₁ : IsTypeIIIMinusBasicSeq P δ s h δstar sstar hstar τ)
    (hB₂ : IsTypeIIIMinusBasicSeq P δ' s' h' δstar' sstar' hstar' τ') :
    δ = δ' ∧ s = s' ∧ h = h' ∧ δstar = δstar' ∧ sstar = sstar' ∧ hstar = hstar' ∧ τ = τ' :=
  typeIIIMinusParamArray_inj (by have := hB₁.three_le; omega) hB₁.ringChar_ne_two
    (hB₁.paramArray_eq.symm.trans hB₂.paramArray_eq)

/-- Every admissible parameter array of type $\mathrm{III}^-$ admits a basic sequence. -/
theorem exists_isTypeIIIMinusBasicSeq (hP : P.IsAdmissible)
    (hT : HasParamArrayType P .typeIIIMinus) :
    ∃ δ s h δstar sstar hstar τ : F, IsTypeIIIMinusBasicSeq P δ s h δstar sstar hstar τ := by
  obtain ⟨⟨δ, s, h, δstar, sstar, hstar, τ⟩, hPQ, -⟩ := existsUnique_typeIIIMinusParamArray hP hT
  exact ⟨δ, s, h, δstar, sstar, hstar, τ, hP, hT, hPQ⟩

/-- Full six-condition bundle extracted from `IsTypeIIIMinusBasicSeq`. -/
theorem IsTypeIIIMinusBasicSeq.conditions
    (hP : IsTypeIIIMinusBasicSeq P δ s h δstar sstar hstar τ) :
    (ringChar F = 0 ∨ (d - 1) / 2 < ringChar F) ∧ (h ≠ 0 ∧ hstar ≠ 0) ∧
      (∀ i : ℤ, Even i → 1 - (d : ℤ) ≤ i → i ≤ (d : ℤ) - 1 → 2 * s ≠ (i : F) * h) ∧
      (∀ i : ℤ, Even i → 1 - (d : ℤ) ≤ i → i ≤ (d : ℤ) - 1 → 2 * sstar ≠ (i : F) * hstar) ∧
      (∀ i : ℕ, Odd i → 1 ≤ i → i ≤ d →
        τ ≠ 2 * s * sstar - (i : F) * ((d : F) - (i : F) + 1) * h * hstar +
          (s * hstar + sstar * h) * (2 * (i : F) - (d : F) - 1)) ∧
      (∀ i : ℕ, Odd i → 1 ≤ i → i ≤ d →
        τ ≠ -2 * s * sstar - (i : F) * ((d : F) - (i : F) + 1) * h * hstar -
          (s * hstar - sstar * h) * (2 * (i : F) - (d : F) - 1)) :=
  (isAdmissible_typeIIIMinusParamArray_iff hP.three_le hP.odd hP.ringChar_ne_two
    δ s h δstar sstar hstar τ).mp (hP.paramArray_eq ▸ hP.isAdmissible)

/-- Characteristic bound from `IsTypeIIIMinusBasicSeq`. -/
theorem IsTypeIIIMinusBasicSeq.ringChar_eq_zero_or_pred_div_two_lt
    (hP : IsTypeIIIMinusBasicSeq P δ s h δstar sstar hstar τ) :
    ringChar F = 0 ∨ (d - 1) / 2 < ringChar F := hP.conditions.1

/-- Nonvanishing `h ≠ 0` from `IsTypeIIIMinusBasicSeq`. -/
theorem IsTypeIIIMinusBasicSeq.h_ne_zero
    (hP : IsTypeIIIMinusBasicSeq P δ s h δstar sstar hstar τ) : h ≠ 0 := hP.conditions.2.1.1

/-- Nonvanishing `hstar ≠ 0` from `IsTypeIIIMinusBasicSeq`. -/
theorem IsTypeIIIMinusBasicSeq.hstar_ne_zero
    (hP : IsTypeIIIMinusBasicSeq P δ s h δstar sstar hstar τ) : hstar ≠ 0 := hP.conditions.2.1.2

/-- Primary shift-step exclusion `2 * s ≠ i * h` for even $i \in [1 - d, d - 1]$. -/
theorem IsTypeIIIMinusBasicSeq.two_mul_s_ne
    (hP : IsTypeIIIMinusBasicSeq P δ s h δstar sstar hstar τ)
    {i : ℤ} (hi_ev : Even i) (hi_lo : 1 - (d : ℤ) ≤ i) (hi_hi : i ≤ (d : ℤ) - 1) :
    2 * s ≠ (i : F) * h := hP.conditions.2.2.1 i hi_ev hi_lo hi_hi

/-- Dual shift-step exclusion `2 * sstar ≠ i * hstar` for even $i \in [1 - d, d - 1]$. -/
theorem IsTypeIIIMinusBasicSeq.two_mul_sstar_ne
    (hP : IsTypeIIIMinusBasicSeq P δ s h δstar sstar hstar τ)
    {i : ℤ} (hi_ev : Even i) (hi_lo : 1 - (d : ℤ) ≤ i) (hi_hi : i ≤ (d : ℤ) - 1) :
    2 * sstar ≠ (i : F) * hstar := hP.conditions.2.2.2.1 i hi_ev hi_lo hi_hi

/-- Nonvanishing `s ≠ 0` from `IsTypeIIIMinusBasicSeq`. -/
theorem IsTypeIIIMinusBasicSeq.s_ne_zero
    (hP : IsTypeIIIMinusBasicSeq P δ s h δstar sstar hstar τ) : s ≠ 0 := fun hs0 ↦ by
  have hd := hP.three_le
  exact hP.two_mul_s_ne (i := 0) Even.zero (by omega) (by omega) (by simp [hs0])

/-- Nonvanishing `sstar ≠ 0` from `IsTypeIIIMinusBasicSeq`. -/
theorem IsTypeIIIMinusBasicSeq.sstar_ne_zero
    (hP : IsTypeIIIMinusBasicSeq P δ s h δstar sstar hstar τ) : sstar ≠ 0 := fun hs0 ↦ by
  have hd := hP.three_le
  exact hP.two_mul_sstar_ne (i := 0) Even.zero (by omega) (by omega) (by simp [hs0])

/-- Nonvanishing `(d : F) - 1 ≠ 0` from `IsTypeIIIMinusBasicSeq`. -/
theorem IsTypeIIIMinusBasicSeq.pred_d_ne_zero
    (hP : IsTypeIIIMinusBasicSeq P δ s h δstar sstar hstar τ) : (d : F) - 1 ≠ 0 :=
  (rstTypeIIIMinus_denom_ne_zero hP.isAdmissible hP.hasParamArrayType).1

/-- Two type-$\mathrm{III}^-$ parameter arrays sharing $\theta^*$ share $(\delta^*, s^*, h^*)$. -/
theorem IsTypeIIIMinusBasicSeq.star_eq_of_thetaStar_eq
    (hP : IsTypeIIIMinusBasicSeq P δ s h δstar sstar hstar τ)
    (hP' : IsTypeIIIMinusBasicSeq P' δ' s' h' δstar' sstar' hstar' τ')
    (hθs : P'.thetaStar = P.thetaStar) : δstar' = δstar ∧ sstar' = sstar ∧ hstar' = hstar := by
  have hd := hP.three_le
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two' hP.ringChar_ne_two
  have h4 : (4 : F) ≠ 0 := by simpa [show (4 : F) = 2 * 2 by norm_num] using mul_ne_zero h2 h2
  have es : ∀ i : Fin (d + 1),
      (typeIIIMinusParamArray (d := d) δ' s' h' δstar' sstar' hstar' τ').thetaStar i =
        (typeIIIMinusParamArray (d := d) δ s h δstar sstar hstar τ).thetaStar i := fun i ↦ by
    rw [← hP'.paramArray_eq, ← hP.paramArray_eq, hθs]
  have es0 := es 0; have es1 := es ⟨1, by omega⟩; have es2 := es ⟨2, by omega⟩
  simp only [typeIIIMinusParamArray_thetaStar, Fin.val_zero, show Even (0 : ℕ) by decide,
    show ¬ Even (1 : ℕ) by decide, show Even (2 : ℕ) by decide, ↓reduceIte,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at es0 es1 es2
  have hhs : hstar' = hstar := mul_left_cancel₀ h2 (by linear_combination es2 - es0); subst hhs
  have hδs : δstar' = δstar := mul_left_cancel₀ h4 (by linear_combination es0 + 2 * es1 + es2)
  subst hδs
  exact ⟨rfl, mul_left_cancel₀ h2 (by linear_combination es0 - es1), rfl⟩

/-- Any admissible parameter array sharing $\theta^*$ with a type-$\mathrm{III}^-$ parameter array
admits a basic sequence with the same $(\delta^*, s^*, h^*)$. -/
theorem IsTypeIIIMinusBasicSeq.exists_of_thetaStar_eq
    (hP : IsTypeIIIMinusBasicSeq P δ s h δstar sstar hstar τ)
    (hP' : P'.IsAdmissible) (hθs : P'.thetaStar = P.thetaStar) :
    ∃ δ' s' h' τ' : F, IsTypeIIIMinusBasicSeq P' δ' s' h' δstar sstar hstar τ' := by
  have hT' : HasParamArrayType P' .typeIIIMinus :=
    (hasParamArrayType_iff_of_thetaStar_eq hP.isAdmissible hP' hθs .typeIIIMinus).mp
      hP.hasParamArrayType
  obtain ⟨δ', s', h', δstar', sstar', hstar', τ', hB'⟩ := exists_isTypeIIIMinusBasicSeq hP' hT'
  rcases hP.star_eq_of_thetaStar_eq hB' hθs with ⟨rfl, rfl, rfl⟩
  exact ⟨δ', s', h', τ', hB'⟩

/-- Predicate stating that a Leonard system $\Phi$ over $F$ has type $\mathrm{III}^-$ and basic
sequence $(\delta, s, h, \delta^*, s^*, h^*, \tau)$. -/
def IsLeonardSysTypeIIIMinusBasicSeq (Φ : LeonardSys F V d)
    (δ s h δstar sstar hstar τ : F) : Prop :=
  IsTypeIIIMinusBasicSeq Φ.paramArray δ s h δstar sstar hstar τ

/-- Definitional expansion of `IsLeonardSysTypeIIIMinusBasicSeq`. -/
theorem isLeonardSysTypeIIIMinusBasicSeq_def (Φ : LeonardSys F V d)
    (δ s h δstar sstar hstar τ : F) :
    IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ ↔
      IsTypeIIIMinusBasicSeq Φ.paramArray δ s h δstar sstar hstar τ := Iff.rfl

/-- Type-$\mathrm{III}^-$ classification projection from `IsLeonardSysTypeIIIMinusBasicSeq`. -/
theorem IsLeonardSysTypeIIIMinusBasicSeq.hasLeonardSysType
    (hΦ : IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ) :
    HasLeonardSysType Φ .typeIIIMinus := hΦ.hasParamArrayType

/-- Parameter-array equality projection from `IsLeonardSysTypeIIIMinusBasicSeq`. -/
theorem IsLeonardSysTypeIIIMinusBasicSeq.paramArray_eq
    (hΦ : IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ) :
    Φ.paramArray = typeIIIMinusParamArray δ s h δstar sstar hstar τ := hΦ.2.2

/-- Diameter bound $d \ge 3$ from `IsLeonardSysTypeIIIMinusBasicSeq`. -/
theorem IsLeonardSysTypeIIIMinusBasicSeq.three_le
    (hΦ : IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ) : 3 ≤ d := hΦ.2.1.choose

/-- Odd-diameter projection `Odd d` from `IsLeonardSysTypeIIIMinusBasicSeq`. -/
theorem IsLeonardSysTypeIIIMinusBasicSeq.odd
    (hΦ : IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ) : Odd d :=
  hΦ.2.1.choose_spec.2.2

/-- Non-characteristic-$2$ projection `ringChar F ≠ 2` from `IsLeonardSysTypeIIIMinusBasicSeq`. -/
theorem IsLeonardSysTypeIIIMinusBasicSeq.ringChar_ne_two
    (hΦ : IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ) : ringChar F ≠ 2 :=
  hΦ.2.1.choose_spec.2.1

/-- Fundamental-constant projection `Φ.fundConst hd = -2`. -/
theorem IsLeonardSysTypeIIIMinusBasicSeq.fundConst_eq
    (hΦ : IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ) (hd : 3 ≤ d) :
    Φ.fundConst hd = -2 := by
  rw [LeonardSys.fundConst_def]; exact IsTypeIIIMinusBasicSeq.fundConst_eq hΦ hd

/-- Primary-eigenvalue formula from `IsLeonardSysTypeIIIMinusBasicSeq`. -/
theorem IsLeonardSysTypeIIIMinusBasicSeq.theta_eq
    (hΦ : IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ) (i : Fin (d + 1)) :
    Φ.theta i = if Even (i : ℕ) then δ + s + h * ((i : F) - (d : F) / 2)
      else δ - s - h * ((i : F) - (d : F) / 2) := IsTypeIIIMinusBasicSeq.theta_eq hΦ i

/-- Dual-eigenvalue formula from `IsLeonardSysTypeIIIMinusBasicSeq`. -/
theorem IsLeonardSysTypeIIIMinusBasicSeq.thetaStar_eq
    (hΦ : IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ) (i : Fin (d + 1)) :
    Φ.thetaStar i = if Even (i : ℕ) then δstar + sstar + hstar * ((i : F) - (d : F) / 2)
      else δstar - sstar - hstar * ((i : F) - (d : F) / 2) :=
  IsTypeIIIMinusBasicSeq.thetaStar_eq hΦ i

/-- First split-sequence formula from `IsLeonardSysTypeIIIMinusBasicSeq`. -/
theorem IsLeonardSysTypeIIIMinusBasicSeq.firstSplitSeq_eq
    (hΦ : IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ) (k : Fin d) :
    Φ.firstSplitSeq k = let m := (k : ℕ) + 1; let i : F := m
      if Even m then h * hstar * i * ((d : F) - i + 1)
      else τ - 2 * s * sstar + i * ((d : F) - i + 1) * h * hstar -
        (s * hstar + sstar * h) * (2 * i - (d : F) - 1) :=
  IsTypeIIIMinusBasicSeq.varphi_eq hΦ k

/-- Second split-sequence formula from `IsLeonardSysTypeIIIMinusBasicSeq`. -/
theorem IsLeonardSysTypeIIIMinusBasicSeq.secondSplitSeq_eq
    (hΦ : IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ) (k : Fin d) :
    Φ.secondSplitSeq k = let m := (k : ℕ) + 1; let i : F := m
      if Even m then h * hstar * i * ((d : F) - i + 1)
      else τ + 2 * s * sstar + i * ((d : F) - i + 1) * h * hstar +
        (s * hstar - sstar * h) * (2 * i - (d : F) - 1) :=
  IsTypeIIIMinusBasicSeq.phi_eq hΦ k

/-- Nonvanishing `h ≠ 0` from `IsLeonardSysTypeIIIMinusBasicSeq`. -/
theorem IsLeonardSysTypeIIIMinusBasicSeq.h_ne_zero
    (hΦ : IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ) : h ≠ 0 :=
  IsTypeIIIMinusBasicSeq.h_ne_zero hΦ

/-- Nonvanishing `hstar ≠ 0` from `IsLeonardSysTypeIIIMinusBasicSeq`. -/
theorem IsLeonardSysTypeIIIMinusBasicSeq.hstar_ne_zero
    (hΦ : IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ) : hstar ≠ 0 :=
  IsTypeIIIMinusBasicSeq.hstar_ne_zero hΦ

/-- Nonvanishing `s ≠ 0` from `IsLeonardSysTypeIIIMinusBasicSeq`. -/
theorem IsLeonardSysTypeIIIMinusBasicSeq.s_ne_zero
    (hΦ : IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ) : s ≠ 0 :=
  IsTypeIIIMinusBasicSeq.s_ne_zero hΦ

/-- Nonvanishing `sstar ≠ 0` from `IsLeonardSysTypeIIIMinusBasicSeq`. -/
theorem IsLeonardSysTypeIIIMinusBasicSeq.sstar_ne_zero
    (hΦ : IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ) : sstar ≠ 0 :=
  IsTypeIIIMinusBasicSeq.sstar_ne_zero hΦ

/-- Nonvanishing `(d : F) - 1 ≠ 0` from `IsLeonardSysTypeIIIMinusBasicSeq`. -/
theorem IsLeonardSysTypeIIIMinusBasicSeq.pred_d_ne_zero
    (hΦ : IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ) : (d : F) - 1 ≠ 0 :=
  IsTypeIIIMinusBasicSeq.pred_d_ne_zero hΦ

/-- Uniqueness of the basic sequence of a Leonard system of type $\mathrm{III}^-$. -/
theorem IsLeonardSysTypeIIIMinusBasicSeq.eq
    (hΦ₁ : IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ)
    (hΦ₂ : IsLeonardSysTypeIIIMinusBasicSeq Φ δ' s' h' δstar' sstar' hstar' τ') :
    δ = δ' ∧ s = s' ∧ h = h' ∧ δstar = δstar' ∧ sstar = sstar' ∧ hstar = hstar' ∧ τ = τ' :=
  IsTypeIIIMinusBasicSeq.eq hΦ₁ hΦ₂

/-- Every Leonard system of type $\mathrm{III}^-$ admits a basic sequence. -/
theorem exists_isLeonardSysTypeIIIMinusBasicSeq (hT : HasLeonardSysType Φ .typeIIIMinus) :
    ∃ δ s h δstar sstar hstar τ : F,
      IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ :=
  exists_isTypeIIIMinusBasicSeq Φ.isAdmissible_paramArray hT

/-- Isomorphic Leonard systems preserve `IsLeonardSysTypeIIIMinusBasicSeq`. -/
theorem IsLeonardSysTypeIIIMinusBasicSeq.of_isIsomorphic
    (hΦ : IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ)
    (hiso : Φ.IsIsomorphic Φ') :
    IsLeonardSysTypeIIIMinusBasicSeq Φ' δ s h δstar sstar hstar τ :=
  (isLeonardSysTypeIIIMinusBasicSeq_def Φ' δ s h δstar sstar hstar τ).mpr
    (hiso.paramArray_eq ▸ hΦ)

/-- Two Leonard systems of type $\mathrm{III}^-$ sharing $\theta^*$ share
$(\delta^*, s^*, h^*)$. -/
theorem IsLeonardSysTypeIIIMinusBasicSeq.star_eq_of_thetaStar_eq
    (hΦ : IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ)
    (hΦ' : IsLeonardSysTypeIIIMinusBasicSeq Φ' δ' s' h' δstar' sstar' hstar' τ')
    (hθs : Φ'.thetaStar = Φ.thetaStar) : δstar' = δstar ∧ sstar' = sstar ∧ hstar' = hstar :=
  IsTypeIIIMinusBasicSeq.star_eq_of_thetaStar_eq hΦ hΦ' hθs

/-- Any Leonard system sharing $\theta^*$ with a type-$\mathrm{III}^-$ Leonard system admits a
basic sequence with the same $(\delta^*, s^*, h^*)$. -/
theorem IsLeonardSysTypeIIIMinusBasicSeq.exists_of_thetaStar_eq
    (hΦ : IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ)
    (hθs : Φ'.thetaStar = Φ.thetaStar) :
    ∃ δ' s' h' τ' : F, IsLeonardSysTypeIIIMinusBasicSeq Φ' δ' s' h' δstar sstar hstar τ' :=
  IsTypeIIIMinusBasicSeq.exists_of_thetaStar_eq hΦ Φ'.isAdmissible_paramArray hθs

end Projections

end BasicSequenceAndConditions

section SymmetriesAndCounterexample

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {d : ℕ}

/-- For a type-$\mathrm{III}^-$ parameter array $P$, `P.down` has basic sequence
$(\delta, s, h, \delta^*, -s^*, h^*, \tau)$. -/
theorem IsTypeIIIMinusBasicSeq.down {P : ParamArray F d} {δ s h δstar sstar hstar τ : F}
    (hP : IsTypeIIIMinusBasicSeq P δ s h δstar sstar hstar τ) :
    IsTypeIIIMinusBasicSeq P.down δ s h δstar (-sstar) hstar τ := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two' hP.ringChar_ne_two
  refine ⟨hP.isAdmissible.down, (hasParamArrayType_down_iff P .typeIIIMinus).mpr
    hP.hasParamArrayType, ?_⟩
  rw [hP.paramArray_eq, ParamArray.down_def]
  have hm_ev : ∀ i : Fin d, Even ((Fin.rev i : ℕ) + 1) ↔ Even ((i : ℕ) + 1) := fun i ↦ by
    have hm_nat : ((Fin.rev i : ℕ) + 1) + ((i : ℕ) + 1) = d + 1 := by rw [Fin.val_rev]; omega
    rcases hP.odd with ⟨r, hr⟩
    constructor <;> rintro ⟨t, ht⟩ <;> exact ⟨r + 1 - t, by omega⟩
  have hrev_d : ∀ i : Fin d, ((Fin.rev i : ℕ) : F) = (d : F) - 1 - (i : F) := fun i ↦ by
    have hc1 := congrArg (Nat.cast (R := F))
      (show (Fin.rev i : ℕ) + (i : ℕ) + 1 = d by rw [Fin.val_rev]; omega)
    push_cast at hc1; linear_combination hc1
  ext i
  · rfl
  · simp only [Function.comp_apply, typeIIIMinusParamArray_thetaStar]
    have hrev_ev := even_rev_iff_not_even_of_odd hP.odd i
    have hsum : ((Fin.rev i : ℕ) : F) = (d : F) - (i : F) := by
      have hc1 := congrArg (Nat.cast (R := F))
        (show (Fin.rev i : ℕ) + (i : ℕ) = d by rw [Fin.val_rev]; omega)
      push_cast at hc1; linear_combination hc1
    by_cases hi : Even (i : ℕ)
    · simp only [hi, mt hrev_ev.mp (not_not.mpr hi), ↓reduceIte, hsum]; field_simp; ring
    · simp only [hi, hrev_ev.mpr hi, ↓reduceIte, hsum]; field_simp; ring
  · simp only [Function.comp_apply, typeIIIMinusParamArray_phi, typeIIIMinusParamArray_varphi]
    by_cases hm : Even ((i : ℕ) + 1)
    · simp only [hm, (hm_ev i).mpr hm, ↓reduceIte]; push_cast; rw [hrev_d i]; ring
    · simp only [hm, mt (hm_ev i).mp hm, ↓reduceIte]; push_cast; rw [hrev_d i]; ring
  · simp only [Function.comp_apply, typeIIIMinusParamArray_varphi, typeIIIMinusParamArray_phi]
    by_cases hm : Even ((i : ℕ) + 1)
    · simp only [hm, (hm_ev i).mpr hm, ↓reduceIte]; push_cast; rw [hrev_d i]; ring
    · simp only [hm, mt (hm_ev i).mp hm, ↓reduceIte]; push_cast; rw [hrev_d i]; ring

/-- For a type-$\mathrm{III}^-$ parameter array $P$, `P.ddown` has basic sequence
$(\delta, -s, h, \delta^*, s^*, h^*, \tau)$. -/
theorem IsTypeIIIMinusBasicSeq.ddown {P : ParamArray F d} {δ s h δstar sstar hstar τ : F}
    (hP : IsTypeIIIMinusBasicSeq P δ s h δstar sstar hstar τ) :
    IsTypeIIIMinusBasicSeq P.ddown δ (-s) h δstar sstar hstar τ := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two' hP.ringChar_ne_two
  refine ⟨hP.isAdmissible.ddown,
    (hasParamArrayType_ddown_iff hP.isAdmissible .typeIIIMinus).mpr hP.hasParamArrayType, ?_⟩
  rw [hP.paramArray_eq, ParamArray.ddown_def]
  ext i
  · simp only [Function.comp_apply, typeIIIMinusParamArray_theta]
    have hrev_ev := even_rev_iff_not_even_of_odd hP.odd i
    have hsum : ((Fin.rev i : ℕ) : F) = (d : F) - (i : F) := by
      have hc1 := congrArg (Nat.cast (R := F))
        (show (Fin.rev i : ℕ) + (i : ℕ) = d by rw [Fin.val_rev]; omega)
      push_cast at hc1; linear_combination hc1
    by_cases hi : Even (i : ℕ)
    · simp only [hi, mt hrev_ev.mp (not_not.mpr hi), ↓reduceIte, hsum]; field_simp; ring
    · simp only [hi, hrev_ev.mpr hi, ↓reduceIte, hsum]; field_simp; ring
  · rfl
  · simp only [typeIIIMinusParamArray_phi, typeIIIMinusParamArray_varphi]
    by_cases hm : Even ((i : ℕ) + 1)
    · simp only [hm, ↓reduceIte]
    · simp only [hm, ↓reduceIte]; ring
  · simp only [typeIIIMinusParamArray_varphi, typeIIIMinusParamArray_phi]
    by_cases hm : Even ((i : ℕ) + 1)
    · simp only [hm, ↓reduceIte]
    · simp only [hm, ↓reduceIte]; ring

/-- For a type-$\mathrm{III}^-$ Leonard system $\Phi$, $\Phi^\downarrow$ has basic sequence
$(\delta, s, h, \delta^*, -s^*, h^*, \tau)$. -/
theorem IsLeonardSysTypeIIIMinusBasicSeq.down {Φ : LeonardSys F V d}
    {δ s h δstar sstar hstar τ : F}
    (hΦ : IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ) :
    IsLeonardSysTypeIIIMinusBasicSeq Φ.down δ s h δstar (-sstar) hstar τ := by
  rw [isLeonardSysTypeIIIMinusBasicSeq_def,
    show Φ.down.paramArray = Φ.paramArray.down by
      rw [Φ.down_paramArray, ParamArray.down_def]; rfl]
  exact IsTypeIIIMinusBasicSeq.down hΦ

/-- For a type-$\mathrm{III}^-$ Leonard system $\Phi$, $\Phi^\Downarrow$ has basic sequence
$(\delta, -s, h, \delta^*, s^*, h^*, \tau)$. -/
theorem IsLeonardSysTypeIIIMinusBasicSeq.ddown {Φ : LeonardSys F V d}
    {δ s h δstar sstar hstar τ : F}
    (hΦ : IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ) :
    IsLeonardSysTypeIIIMinusBasicSeq Φ.ddown δ (-s) h δstar sstar hstar τ := by
  rw [isLeonardSysTypeIIIMinusBasicSeq_def,
    show Φ.ddown.paramArray = Φ.paramArray.ddown by
      rw [Φ.ddown_paramArray, ParamArray.ddown_def]; rfl]
  exact IsTypeIIIMinusBasicSeq.ddown hΦ

/-- For a type-$\mathrm{III}^-$ Leonard system $\Phi$, the bonded system $\Phi^\vee$ has basic
sequence $(-\delta, -s, -h, \delta^*, s^*, h^*, -\tau)$. -/
theorem IsLeonardSysTypeIIIMinusBasicSeq.bondPartner {Φ : LeonardSys F V d}
    {δ s h δstar sstar hstar τ : F}
    (hΦ : IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ) :
    IsLeonardSysTypeIIIMinusBasicSeq (leonardSysBondPartner Φ)
      (-δ) (-s) (-h) δstar sstar hstar (-τ) := by
  refine ⟨(leonardSysBondPartner Φ).isAdmissible_paramArray,
    (hasLeonardSysType_leonardSysBondPartner_iff Φ .typeIIIMinus).mpr hΦ.hasLeonardSysType, ?_⟩
  rw [leonardSysBondPartner_paramArray]
  ext i
  · change -Φ.theta i = _; rw [hΦ.theta_eq i, typeIIIMinusParamArray_theta]; split_ifs <;> ring
  · change Φ.thetaStar i = _; rw [hΦ.thetaStar_eq i, typeIIIMinusParamArray_thetaStar]
  · change -Φ.firstSplitSeq i = _
    rw [hΦ.firstSplitSeq_eq i, typeIIIMinusParamArray_varphi]; dsimp only
    by_cases hm : Even ((i : ℕ) + 1) <;> simp only [hm, ↓reduceIte] <;> ring
  · change -Φ.secondSplitSeq i = _
    rw [hΦ.secondSplitSeq_eq i, typeIIIMinusParamArray_phi]; dsimp only
    by_cases hm : Even ((i : ℕ) + 1) <;> simp only [hm, ↓reduceIte] <;> ring

private lemma exists_counterexample_lem_type3_minus_paramDown_charZero
    (K : Type*) [Field K] [CharZero K] :
    ringChar K ≠ 2 ∧ Odd 3 ∧
      ∃ (Φ : LeonardSys K (Fin 4 → K) 3) (δ s h δstar sstar hstar τ : K),
        HasLeonardSysType Φ .typeIIIMinus ∧
        IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ ∧
        ¬ IsLeonardSysTypeIIIMinusBasicSeq Φ.down δ s h δstar sstar (-hstar) τ ∧
        ¬ IsLeonardSysTypeIIIMinusBasicSeq Φ.ddown δ s (-h) δstar sstar hstar τ := by
  have hc0 : ringChar K = 0 := ringChar.eq_zero
  have hc : ringChar K ≠ 2 := by rw [hc0]; decide
  have hodd : Odd 3 := ⟨1, rfl⟩
  let P : ParamArray K 3 := typeIIIMinusParamArray 0 2 1 0 2 1 100
  have hs_cond : ∀ i : ℤ, Even i → 1 - (3 : ℤ) ≤ i → i ≤ (3 : ℤ) - 1 →
      (2 : K) * 2 ≠ (i : K) * 1 := by
    intro i ⟨r, hr⟩ hlo hhi
    rcases (show i = -2 ∨ i = 0 ∨ i = 2 by omega) with rfl | rfl | rfl <;> norm_num
  have hAdm : P.IsAdmissible :=
    (isAdmissible_typeIIIMinusParamArray_iff (le_refl 3) hodd hc 0 2 1 0 2 1 100).mpr
      ⟨Or.inl hc0, ⟨one_ne_zero, one_ne_zero⟩, hs_cond, hs_cond,
        fun i ⟨r, hr⟩ hi1 hi3 ↦ by
          rcases (show i = 1 ∨ i = 3 by omega) with rfl | rfl <;> norm_num,
        fun i ⟨r, hr⟩ hi1 hi3 ↦ by
          rcases (show i = 1 ∨ i = 3 by omega) with rfl | rfl <;> norm_num⟩
  have hT : HasParamArrayType P .typeIIIMinus :=
    (isAdmissible_and_hasParamArrayType_typeIIIMinus (le_refl 3) hodd hc hAdm.1 hAdm.2.1).2.1
  obtain ⟨Φ, hΦP⟩ := hAdm.exists_leonardSys
  have hΦ : IsLeonardSysTypeIIIMinusBasicSeq Φ 0 2 1 0 2 1 100 :=
    ⟨Φ.isAdmissible_paramArray, hΦP.symm ▸ hT, hΦP⟩
  refine ⟨hc, hodd, Φ, 0, 2, 1, 0, 2, 1, 100, hΦ.hasLeonardSysType, hΦ, ?_, ?_⟩
  · intro hbad; have h1 := (hΦ.down.eq hbad).2.2.2.2.2.1; norm_num at h1
  · intro hbad; have h1 := (hΦ.ddown.eq hbad).2.2.1; norm_num at h1

/-- Counterexample over $\mathbb{Q}$ of odd diameter $d = 3$ showing that $\Phi^\downarrow$ need
not have basic sequence $(\delta, s, h, \delta^*, s^*, -h^*, \tau)$ and $\Phi^\Downarrow$ need not
have basic sequence $(\delta, s, -h, \delta^*, s^*, h^*, \tau)$. -/
theorem exists_counterexample_lem_type3_minus_paramDown_rat :
    ∃ (Φ : LeonardSys ℚ (Fin 4 → ℚ) 3) (δ s h δstar sstar hstar τ : ℚ),
      HasLeonardSysType Φ .typeIIIMinus ∧
      IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ ∧
      ¬ IsLeonardSysTypeIIIMinusBasicSeq Φ.down δ s h δstar sstar (-hstar) τ ∧
      ¬ IsLeonardSysTypeIIIMinusBasicSeq Φ.ddown δ s (-h) δstar sstar hstar τ :=
  (exists_counterexample_lem_type3_minus_paramDown_charZero ℚ).2.2

/-- Counterexample over an algebraically closed field of characteristic $\neq 2$ and odd diameter
$d = 3$ showing that $\Phi^\downarrow$ need not have basic sequence
$(\delta, s, h, \delta^*, s^*, -h^*, \tau)$ and $\Phi^\Downarrow$ need not have basic sequence
$(\delta, s, -h, \delta^*, s^*, h^*, \tau)$. -/
theorem exists_counterexample_lem_type3_minus_paramDown :
    ∃ (F : Type) (_ : Field F) (_ : IsAlgClosed F),
      ringChar F ≠ 2 ∧ Odd 3 ∧
      ∃ (Φ : LeonardSys F (Fin 4 → F) 3) (δ s h δstar sstar hstar τ : F),
        HasLeonardSysType Φ .typeIIIMinus ∧
        IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ ∧
        ¬ IsLeonardSysTypeIIIMinusBasicSeq Φ.down δ s h δstar sstar (-hstar) τ ∧
        ¬ IsLeonardSysTypeIIIMinusBasicSeq Φ.ddown δ s (-h) δstar sstar hstar τ := by
  let K := AlgebraicClosure ℚ
  have : CharZero K :=
    ⟨fun a b h ↦ Nat.cast_injective (R := ℚ)
      ((algebraMap ℚ K).injective (by simpa only [map_natCast] using h))⟩
  exact ⟨K, inferInstance, inferInstance,
    exists_counterexample_lem_type3_minus_paramDown_charZero K⟩

end SymmetriesAndCounterexample

section AffineReducedAndRST

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {d : ℕ}

/-- Affine transformation of `IsTypeIIIMinusBasicSeq` at the parameter-array level. -/
theorem IsTypeIIIMinusBasicSeq.affine {P : ParamArray F d} {δ s h δstar sstar hstar τ : F}
    (hP : IsTypeIIIMinusBasicSeq P δ s h δstar sstar hstar τ)
    {ξ ξstar : F} (ζ ζstar : F) (hξ : ξ ≠ 0) (hξstar : ξstar ≠ 0) :
    IsTypeIIIMinusBasicSeq (P.affine ξ ζ ξstar ζstar)
      (ξ * δ + ζ) (ξ * s) (ξ * h) (ξstar * δstar + ζstar) (ξstar * sstar) (ξstar * hstar)
      (ξ * ξstar * τ) := by
  refine ⟨hP.isAdmissible.affine ζ ζstar hξ hξstar,
    (hasParamArrayType_affine_iff P ζ ξstar ζstar hξ .typeIIIMinus).mpr hP.hasParamArrayType, ?_⟩
  rw [hP.paramArray_eq, ParamArray.affine_def]
  ext i
  · change ξ * (typeIIIMinusParamArray (d := d) δ s h δstar sstar hstar τ).theta i + ζ = _
    simp only [typeIIIMinusParamArray_theta]; split_ifs <;> ring
  · change ξstar * (typeIIIMinusParamArray (d := d) δ s h δstar sstar hstar τ).thetaStar i +
        ζstar = _
    simp only [typeIIIMinusParamArray_thetaStar]; split_ifs <;> ring
  · change ξ * ξstar * (typeIIIMinusParamArray (d := d) δ s h δstar sstar hstar τ).varphi i = _
    simp only [typeIIIMinusParamArray_varphi]
    by_cases hm : Even ((i : ℕ) + 1) <;> simp only [hm, ↓reduceIte] <;> ring
  · change ξ * ξstar * (typeIIIMinusParamArray (d := d) δ s h δstar sstar hstar τ).phi i = _
    simp only [typeIIIMinusParamArray_phi]
    by_cases hm : Even ((i : ℕ) + 1) <;> simp only [hm, ↓reduceIte] <;> ring

/-- Basic sequence of `Φ.affine ξ ζ ξstar ζstar hξ hξstar` for type $\mathrm{III}^-$. -/
theorem IsLeonardSysTypeIIIMinusBasicSeq.affine {Φ : LeonardSys F V d}
    {δ s h δstar sstar hstar τ : F}
    (hΦ : IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ)
    {ξ ξstar : F} (ζ ζstar : F) (hξ : ξ ≠ 0) (hξstar : ξstar ≠ 0) :
    IsLeonardSysTypeIIIMinusBasicSeq (Φ.affine ξ ζ ξstar ζstar hξ hξstar)
      (ξ * δ + ζ) (ξ * s) (ξ * h) (ξstar * δstar + ζstar) (ξstar * sstar) (ξstar * hstar)
      (ξ * ξstar * τ) := by
  rw [isLeonardSysTypeIIIMinusBasicSeq_def,
    show (Φ.affine ξ ζ ξstar ζstar hξ hξstar).paramArray = Φ.paramArray.affine ξ ζ ξstar ζstar by
      rw [Φ.affine_paramArray, ParamArray.affine_def]; rfl]
  exact IsTypeIIIMinusBasicSeq.affine hΦ ζ ζstar hξ hξstar

/-- Variant of `IsLeonardSysTypeIIIMinusBasicSeq.affine` under `ξ * ξstar ≠ 0`. -/
theorem IsLeonardSysTypeIIIMinusBasicSeq.affine_of_mul_ne_zero {Φ : LeonardSys F V d}
    {δ s h δstar sstar hstar τ ξ ζ ξstar ζstar : F}
    (hΦ : IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ)
    (hξ : ξ * ξstar ≠ 0) :
    IsLeonardSysTypeIIIMinusBasicSeq
      (Φ.affine ξ ζ ξstar ζstar (left_ne_zero_of_mul hξ) (right_ne_zero_of_mul hξ))
      (ξ * δ + ζ) (ξ * s) (ξ * h) (ξstar * δstar + ζstar) (ξstar * sstar) (ξstar * hstar)
      (ξ * ξstar * τ) :=
  hΦ.affine ζ ζstar (left_ne_zero_of_mul hξ) (right_ne_zero_of_mul hξ)

/-- Shifting $A$ by $-\delta I$ and $A^*$ by $-\delta^* I$ yields basic sequence
$(0, s, h, 0, s^*, h^*, \tau)$. -/
theorem IsLeonardSysTypeIIIMinusBasicSeq.affine_sub_delta {Φ : LeonardSys F V d}
    {δ s h δstar sstar hstar τ : F}
    (hΦ : IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ) :
    IsLeonardSysTypeIIIMinusBasicSeq
      (Φ.affine 1 (-δ) 1 (-δstar) one_ne_zero one_ne_zero) 0 s h 0 sstar hstar τ := by
  simpa using hΦ.affine (-δ) (-δstar) one_ne_zero one_ne_zero

/-- A type-$\mathrm{III}^-$ Leonard system $\Phi$ is reduced when its basic sequence has
$\delta = 0$ and $\delta^* = 0$. -/
def IsTypeIIIMinusReduced (Φ : LeonardSys F V d) : Prop :=
  ∃ s h sstar hstar τ : F, IsLeonardSysTypeIIIMinusBasicSeq Φ 0 s h 0 sstar hstar τ

/-- Definitional expansion of `IsTypeIIIMinusReduced`. -/
theorem isTypeIIIMinusReduced_def (Φ : LeonardSys F V d) :
    IsTypeIIIMinusReduced Φ ↔
      ∃ s h sstar hstar τ : F, IsLeonardSysTypeIIIMinusBasicSeq Φ 0 s h 0 sstar hstar τ :=
  Iff.rfl

/-- Characterization `IsTypeIIIMinusReduced Φ ↔ δ = 0 ∧ δstar = 0` from a basic sequence. -/
theorem IsLeonardSysTypeIIIMinusBasicSeq.isTypeIIIMinusReduced_iff {Φ : LeonardSys F V d}
    {δ s h δstar sstar hstar τ : F}
    (hΦ : IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ) :
    IsTypeIIIMinusReduced Φ ↔ δ = 0 ∧ δstar = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨s', h', sstar', hstar', τ', hred⟩
    rcases hΦ.eq hred with ⟨hδ, -, -, hδs, -⟩; exact ⟨hδ, hδs⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨s, h, sstar, hstar, τ, hΦ⟩

/-- Shifting a type-$\mathrm{III}^-$ Leonard system by $(-\delta, -\delta^*)$ produces a reduced
system. -/
theorem IsLeonardSysTypeIIIMinusBasicSeq.isTypeIIIMinusReduced_affine_sub_delta
    {Φ : LeonardSys F V d} {δ s h δstar sstar hstar τ : F}
    (hΦ : IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ) :
    IsTypeIIIMinusReduced (Φ.affine 1 (-δ) 1 (-δstar) one_ne_zero one_ne_zero) :=
  ⟨s, h, sstar, hstar, τ, hΦ.affine_sub_delta⟩

/-- Invariant value $\kappa = 4 h^2$ of a type-$\mathrm{III}^-$ parameter array. -/
theorem IsTypeIIIMinusBasicSeq.invVal_eq {P : ParamArray F d} {δ s h δstar sstar hstar τ : F}
    (hP : IsTypeIIIMinusBasicSeq P δ s h δstar sstar hstar τ) (hd : 3 ≤ d) :
    P.invVal hd = 4 * h ^ 2 := by
  rw [hP.isAdmissible.invVal_eq hd 1 le_rfl (by omega), hP.fundConst_eq hd,
    show (⟨1 - 1, by omega⟩ : Fin (d + 1)) = 0 from rfl,
    show (⟨1 + 1, by omega⟩ : Fin (d + 1)) = ⟨2, by omega⟩ from rfl]
  have e := typeIIIMinusParamArray_theta_sub_eq (d := d) hP.ringChar_ne_two
    δ s h δstar sstar hstar τ 0 ⟨2, by omega⟩
  rw [← hP.paramArray_eq] at e
  simp only [Fin.val_zero, show Even (0 : ℕ) by decide, show Even (2 : ℕ) by decide, ↓reduceIte,
    Nat.cast_zero, Nat.cast_ofNat] at e
  rw [e]; ring

/-- Invariant value $\kappa = 4 h^2$ of a type-$\mathrm{III}^-$ Leonard system. -/
theorem IsLeonardSysTypeIIIMinusBasicSeq.invVal_eq {Φ : LeonardSys F V d}
    {δ s h δstar sstar hstar τ : F}
    (hΦ : IsLeonardSysTypeIIIMinusBasicSeq Φ δ s h δstar sstar hstar τ) (hd : 3 ≤ d) :
    Φ.invVal hd = 4 * h ^ 2 := by
  rw [LeonardSys.invVal_def]; exact IsTypeIIIMinusBasicSeq.invVal_eq hΦ hd

/-- Every admissible parameter array $P$ of type $\mathrm{III}^-$ ($d \ge 3$) satisfies
`SatisfiesRSTEquation` with coefficients `rstRTypeIIIMinus`, `rstSTypeIIIMinus`,
`rstTTypeIIIMinus`. -/
theorem satisfiesRSTEquation_typeIIIMinus {P : ParamArray F d} (hP : P.IsAdmissible)
    (hT : HasParamArrayType P .typeIIIMinus) (hd : 3 ≤ d) :
    SatisfiesRSTEquation P hd (rstRTypeIIIMinus d) (rstSTypeIIIMinus d) (rstTTypeIIIMinus d) := by
  obtain ⟨δ, s, h, δstar, sstar, hstar, τ, hB⟩ := exists_isTypeIIIMinusBasicSeq hP hT
  have hc := hB.ringChar_ne_two
  have hodd_d : ¬ Even d := Nat.not_even_iff_odd.mpr hB.odd
  have hd1_ne : (d : F) - 1 ≠ 0 := hB.pred_d_ne_zero
  have h4_ne : (4 : F) ≠ 0 := (rstTypeIIIMinus_denom_ne_zero hP hT).2
  have ha0 : P.thetaStar 0 - P.thetaStar (Fin.last d) = 2 * sstar := by
    have e := typeIIIMinusParamArray_thetaStar_sub_eq (d := d) hc δ s h δstar sstar hstar τ
      0 (Fin.last d)
    rw [← hB.paramArray_eq] at e
    simp only [Fin.val_zero, Fin.val_last, show Even (0 : ℕ) by decide, hodd_d, ↓reduceIte,
      Nat.cast_zero] at e
    linear_combination e
  have ha0_ne : P.thetaStar 0 - P.thetaStar (Fin.last d) ≠ 0 :=
    sub_ne_zero.mpr (hP.1.2.ne (Fin.ne_of_val_ne (by simp; omega)))
  intro k
  have huk_ne : P.thetaStar k.succ - P.thetaStar 0 ≠ 0 :=
    sub_ne_zero.mpr (hP.1.2.ne (Fin.succ_ne_zero k))
  have hvk_ne : P.thetaStar k.castSucc - P.thetaStar (Fin.last d) ≠ 0 :=
    sub_ne_zero.mpr (hP.1.2.ne (Fin.ne_of_val_ne (by simp [Fin.val_castSucc]; omega)))
  have hvk_neg : P.thetaStar (Fin.last d) - P.thetaStar k.castSucc =
      -(P.thetaStar k.castSucc - P.thetaStar (Fin.last d)) := by ring
  rw [hB.invVal_eq hd, rstRTypeIIIMinus_def, rstSTypeIIIMinus_def, rstTTypeIIIMinus_def]
  dsimp only
  have he1 : Even ((k : ℕ) + 1) ↔ ¬ Even (k : ℕ) := Nat.even_add_one
  by_cases hm : Even ((k : ℕ) + 1)
  · have hk_odd : ¬ Even (k : ℕ) := fun hk_ev ↦ (he1.mp hm) hk_ev
    have huk : P.thetaStar k.succ - P.thetaStar 0 = hstar * (((k : ℕ) + 1 : ℕ) : F) := by
      have e := typeIIIMinusParamArray_thetaStar_sub_eq (d := d) hc δ s h δstar sstar hstar τ
        k.succ 0
      rw [← hB.paramArray_eq] at e
      simp only [Fin.val_succ, Fin.val_zero, hm, show Even (0 : ℕ) by decide, ↓reduceIte,
        Nat.cast_zero, sub_zero] at e
      exact e
    have hvk : P.thetaStar k.castSucc - P.thetaStar (Fin.last d) =
        hstar * ((d : F) - (((k : ℕ) + 1 : ℕ) : F) + 1) := by
      have e := typeIIIMinusParamArray_thetaStar_sub_eq (d := d) hc δ s h δstar sstar hstar τ
        k.castSucc (Fin.last d)
      rw [← hB.paramArray_eq] at e
      simp only [Fin.val_castSucc, Fin.val_last, hk_odd, hodd_d, ↓reduceIte] at e
      push_cast; linear_combination e
    have hφk := hB.varphi_eq k; have hϕk := hB.phi_eq k; dsimp only at hφk hϕk
    simp only [hm, ↓reduceIte] at hφk hϕk ⊢
    rw [hφk, hϕk, hvk_neg]; field_simp [hvk_ne, huk_ne, ha0_ne, h4_ne]
    rw [hvk, huk]; push_cast; ring
  · have hk_ev : Even (k : ℕ) := Classical.not_not.mp fun hnk ↦ hm (he1.mpr hnk)
    have huk : P.thetaStar k.succ - P.thetaStar 0 =
        -(2 * sstar + hstar * ((((k : ℕ) + 1 : ℕ) : F) - (d : F))) := by
      have e := typeIIIMinusParamArray_thetaStar_sub_eq (d := d) hc δ s h δstar sstar hstar τ
        k.succ 0
      rw [← hB.paramArray_eq] at e
      simp only [Fin.val_succ, Fin.val_zero, hm, show Even (0 : ℕ) by decide, ↓reduceIte,
        Nat.cast_zero, add_zero] at e
      exact e
    have hvk : P.thetaStar k.castSucc - P.thetaStar (Fin.last d) =
        2 * sstar + hstar * ((((k : ℕ) + 1 : ℕ) : F) - 1) := by
      have e := typeIIIMinusParamArray_thetaStar_sub_eq (d := d) hc δ s h δstar sstar hstar τ
        k.castSucc (Fin.last d)
      rw [← hB.paramArray_eq] at e
      simp only [Fin.val_castSucc, Fin.val_last, hk_ev, hodd_d, ↓reduceIte] at e
      push_cast; linear_combination e
    have hφk := hB.varphi_eq k; have hϕk := hB.phi_eq k
    have hφ0 := hB.varphi_eq ⟨0, by omega⟩; have hϕ0 := hB.phi_eq ⟨0, by omega⟩
    have hφd := hB.varphi_eq ⟨d - 1, by omega⟩; have hϕd := hB.phi_eq ⟨d - 1, by omega⟩
    dsimp only at hφk hϕk hφ0 hϕ0 hφd hϕd
    simp only [hm, show ¬ Even ((0 : ℕ) + 1) by decide, show (d - 1) + 1 = d by omega, hodd_d,
      ↓reduceIte] at hφk hϕk hφ0 hϕ0 hφd hϕd ⊢
    rw [hφk, hϕk, hφ0, hϕ0, hφd, hϕd, hvk_neg]
    field_simp [hd1_ne, ha0_ne, huk_ne, hvk_ne, h4_ne]
    rw [ha0, huk, hvk]; push_cast; ring

/-- For $A, B \in \Omega(\theta^*)$ whose associated Leonard systems $\Phi, \Phi'$ have type
$\mathrm{III}^-$, $A$ and $B$ are compatible if and only if $\kappa = \kappa'$,
$\varphi_1 \phi_1 = \varphi'_1 \phi'_1$, and $\varphi_d \phi_d = \varphi'_d \phi'_d$. -/
theorem isOmegaCompatible_iff_invVal_and_endpoints_typeIIIMinus
    {θstar : Fin (d + 1) → F} {A B : Matrix (Fin (d + 1)) (Fin (d + 1)) F}
    {Φ Φ' : LeonardSys F (Fin (d + 1) → F) d}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hT : HasLeonardSysType Φ .typeIIIMinus) (hd : 3 ≤ d) :
    IsOmegaCompatible θstar A B ↔
      Φ.invVal hd = Φ'.invVal hd ∧
        Φ.firstSplitSeq ⟨0, by omega⟩ * Φ.secondSplitSeq ⟨0, by omega⟩ =
          Φ'.firstSplitSeq ⟨0, by omega⟩ * Φ'.secondSplitSeq ⟨0, by omega⟩ ∧
        Φ.firstSplitSeq ⟨d - 1, by omega⟩ * Φ.secondSplitSeq ⟨d - 1, by omega⟩ =
          Φ'.firstSplitSeq ⟨d - 1, by omega⟩ * Φ'.secondSplitSeq ⟨d - 1, by omega⟩ := by
  have hθs : Φ'.thetaStar = Φ.thetaStar := hΦ'.thetaStar_eq.trans hΦ.thetaStar_eq.symm
  have hT' : HasLeonardSysType Φ' .typeIIIMinus :=
    (hasLeonardSysType_iff_of_thetaStar_eq hθs .typeIIIMinus).mp hT
  exact isOmegaCompatible_iff_invVal_and_endpoints_of_rst' hd hΦ hΦ'
    (rstRTypeIIIMinus d) (rstSTypeIIIMinus d) (rstTTypeIIIMinus d)
    (exists_rstTTypeIIIMinus_ne_zero Φ.isAdmissible_paramArray hT)
    (satisfiesRSTEquation_typeIIIMinus Φ.isAdmissible_paramArray hT hd)
    (satisfiesRSTEquation_typeIIIMinus Φ'.isAdmissible_paramArray hT' hd)

/-- Compatibility characterization on $\Omega(\theta^*)$ for type $\mathrm{III}^-$ in terms of
$\kappa$, $(a_0 - \theta_0)(a_0 - \theta_d)$, and $(a_d - \theta_0)(a_d - \theta_d)$. -/
theorem isOmegaCompatible_iff_invVal_and_interA_endpoints_typeIIIMinus
    {θstar : Fin (d + 1) → F} {A B : Matrix (Fin (d + 1)) (Fin (d + 1)) F}
    {Φ Φ' : LeonardSys F (Fin (d + 1) → F) d}
    (hΦ : IsOmegaLeonardSys θstar A Φ) (hΦ' : IsOmegaLeonardSys θstar B Φ')
    (hT : HasLeonardSysType Φ .typeIIIMinus) (hd : 3 ≤ d) :
    IsOmegaCompatible θstar A B ↔
      Φ.invVal hd = Φ'.invVal hd ∧
        (Φ.interA 0 - Φ.theta 0) * (Φ.interA 0 - Φ.theta (Fin.last d)) =
          (Φ'.interA 0 - Φ'.theta 0) * (Φ'.interA 0 - Φ'.theta (Fin.last d)) ∧
        (Φ.interA (Fin.last d) - Φ.theta 0) * (Φ.interA (Fin.last d) - Φ.theta (Fin.last d)) =
          (Φ'.interA (Fin.last d) - Φ'.theta 0) *
            (Φ'.interA (Fin.last d) - Φ'.theta (Fin.last d)) :=
  (isOmegaCompatible_iff_invVal_and_endpoints_typeIIIMinus hΦ hΦ' hT hd).trans <|
    and_congr_right' <|
      and_congr (splitSeq_zero_mul_eq_iff_interA_zero (by omega) hΦ hΦ')
        (splitSeq_last_mul_eq_iff_interA_last (by omega) hΦ hΦ')

end AffineReducedAndRST

end Papers.arxiv_2112_13326
