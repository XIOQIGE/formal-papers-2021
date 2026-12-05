module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, "Salamander lemma for
   non-abelian group-like structures", arXiv:2110.12517 (v1), https://arxiv.org/abs/2110.12517
   (also published in J. Algebra Appl. 19 (2) (2020), 2050022). Original paper copyright (c)
   2021 Amartya Goswami, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2110_12517.DoubleComplex

/-!
# The Non-Abelian Salamander Lemma and Bergman Corollaries

This module formalizes the horizontal and vertical Salamander Lemma (`Theorem 4.3` and
`Remark 4.5`), the factorization of the outer Salamander morphisms through intermediate box
homology objects (`Remark 4.4`), and the two Bergman diagram-chasing corollaries (`Corollary 4.6`
and `Corollary 4.7`, diagrams `(a)`--`(d)`) in a Goswami--Janelidze Noetherian form.

## Main declarations

- `DoubleComplex.salamanderMap1`, `DoubleComplex.salamanderMap2`,
  `DoubleComplex.salamanderMap3`, `DoubleComplex.salamanderMap4`,
  `DoubleComplex.salamanderMap5`: the five induced subquotient morphisms in the six-term Salamander
  sequence `C_□ ⟶ A_h ⟶ A_□ ⟶ □B ⟶ B_h ⟶ □D`.
- `DoubleComplex.salamander_exact_12`, `DoubleComplex.salamander_exact_23`,
  `DoubleComplex.salamander_exact_34`, `DoubleComplex.salamander_exact_45`,
  `DoubleComplex.salamander_exact_sequence`: exactness at the four interior terms (`Theorem 4.3`).
- `DoubleComplex.salamanderMap1_eq_comp`, `DoubleComplex.salamanderMap5_eq_comp`: factorization
  of the outer morphisms through `□A` and `B_□` (`Remark 4.4`).
- `DoubleComplex.vertical_salamander_exact_sequence`: vertical Salamander sequence via
  transposition (`Remark 4.5`).
- `DoubleComplex.isIso_salamanderMap3_of_isTrivial`, `DoubleComplex.salamander_iso_horiz`,
  `DoubleComplex.salamander_iso_vert`: isomorphism `A_□ ≅ □B` when adjacent horizontal or
  vertical homology objects are trivial (`Corollary 4.6`).
- `DoubleComplex.cor2_a`, `DoubleComplex.cor2_b`, `DoubleComplex.cor2_c`, `DoubleComplex.cor2_d`:
  corner-exactness isomorphism pairs for diagrams `(a)`--`(d)` (`Corollary 4.7`).

## Source correspondence

Corresponds to `arXiv:2110.12517v1`, Section 4:
- Theorem 4.3 (Salamander Lemma): `DoubleComplex.salamanderMap1` through
  `DoubleComplex.salamanderMap5`, `DoubleComplex.salamander_exact_12` through
  `DoubleComplex.salamander_exact_45`, `DoubleComplex.salamander_exact_sequence`.
- Remark 4.4 (outer composite factorizations): `DoubleComplex.salamanderMap1_eq_comp`,
  `DoubleComplex.salamanderMap5_eq_comp`.
- Remark 4.5 (vertical Salamander Lemma): `DoubleComplex.vertical_salamander_exact_sequence`.
- Corollary 4.6: `DoubleComplex.isIso_salamanderMap3_of_isTrivial`,
  `DoubleComplex.salamander_iso_horiz`, `DoubleComplex.salamander_iso_vert`.
- Corollary 4.7 (diagrams `(a)`--`(d)`): `DoubleComplex.cor2_a_upper_iso`,
  `DoubleComplex.cor2_a_lower_iso`, `DoubleComplex.cor2_b_upper_iso`,
  `DoubleComplex.cor2_b_lower_iso`, `DoubleComplex.cor2_c_lower_iso`,
  `DoubleComplex.cor2_c_upper_iso`, `DoubleComplex.cor2_d_lower_iso`,
  `DoubleComplex.cor2_d_upper_iso`, and `DoubleComplex.cor2_a` through `DoubleComplex.cor2_d`.
-/

@[expose] public section

namespace Papers.arxiv_2110_12517

open CategoryTheory CategoryTheory.NoetherianForm

universe w v u

variable {C : Type u} [Category.{v} C]

namespace DoubleComplex

section Helpers

variable {F : SubgroupForm.{w} C} (X : DoubleComplex F)

/-- Incoming vertical followed by incoming vertical differential has trivial image. -/
lemma im_dvIn_comp_dvIn (n m : ℤ) :
    F.im (X.dvIn (n - 1) m ≫ X.dvIn n m) = ⊥ := by
  have h0 : F.IsZeroHom ((X.dvIn (n - 1) m ≫ X.dv (n - 1) m) ≫
      eqToHom (congrArg (fun k ↦ X.obj k m) (Int.sub_add_cancel n 1))) :=
    (X.dvIn_comp_dv (n - 1) m).comp_right _
  rw [Category.assoc] at h0
  exact h0.im_eq_bot

/-- Incoming diagonal image is contained in incoming horizontal image. -/
lemma im_diagIn_le_im_dhIn (n m : ℤ) :
    F.im (X.diagIn n m) ≤ F.im (X.dhIn n m) := by
  rw [X.diagIn_eq, F.im_comp]
  exact F.dir_le_im _ _

/-- Incoming diagonal image is contained in incoming vertical image. -/
lemma im_diagIn_le_im_dvIn (n m : ℤ) :
    F.im (X.diagIn n m) ≤ F.im (X.dvIn n m) := by
  rw [X.diagIn_def, F.im_comp]
  exact F.dir_le_im _ _

/-- Kernel of `dh n m` is contained in kernel of `diagOut n m`. -/
lemma ker_dh_le_ker_diagOut (n m : ℤ) :
    F.ker (X.dh n m) ≤ F.ker (X.diagOut n m) := by
  rw [X.diagOut_def, F.ker_comp]
  exact F.ker_le_inv _ _

/-- Kernel of `dv n m` is contained in kernel of `diagOut n m`. -/
lemma ker_dv_le_ker_diagOut (n m : ℤ) :
    F.ker (X.dv n m) ≤ F.ker (X.diagOut n m) := by
  rw [X.diagOut_eq, F.ker_comp]
  exact F.ker_le_inv _ _

/-- Direct image of lower-box denominator at `(n - 1, m)` along `dvIn n m` lies in
`im (dhIn n m)`. -/
lemma dir_dvIn_sup_le_im_dhIn (n m : ℤ) :
    F.dir (X.dvIn n m) (F.im (X.dvIn (n - 1) m) ⊔ F.im (X.dhIn (n - 1) m)) ≤
      F.im (X.dhIn n m) := by
  rw [F.dir_sup, ← F.im_comp, ← F.im_comp, X.im_dvIn_comp_dvIn, bot_sup_eq]
  exact X.im_diagIn_le_im_dhIn n m

/-- Direct image of `ker (diagOut (n - 1) m)` along `dvIn n m` lies in `ker (dh n m)`. -/
lemma dir_dvIn_ker_diagOut_le (n m : ℤ) :
    F.dir (X.dvIn n m) (F.ker (X.diagOut (n - 1) m)) ≤ F.ker (X.dh n m) := by
  rw [F.gc, ← F.ker_comp, X.ker_dvIn_comp_dh]

/-- Direct image of lower-box denominator at `(n, m)` along `dh n m` lies in
`im (diagIn n (m + 1))`. -/
lemma dir_dh_sup_le_im_diagIn (n m : ℤ) :
    F.dir (X.dh n m) (F.im (X.dvIn n m) ⊔ F.im (X.dhIn n m)) ≤
      F.im (X.diagIn n (m + 1)) := by
  rw [F.dir_sup, ← F.im_comp, ← F.im_comp, X.im_dvIn_comp_dh,
    (X.dhIn_comp_dh n m).im_eq_bot, sup_bot_eq]

/-- Direct image of `ker (diagOut n m)` along `dh n m` lies in the upper-box numerator at
`(n, m + 1)`. -/
lemma dir_dh_ker_diagOut_le_inf (n m : ℤ) :
    F.dir (X.dh n m) (F.ker (X.diagOut n m)) ≤
      F.ker (X.dh n (m + 1)) ⊓ F.ker (X.dv n (m + 1)) := by
  refine le_inf ((F.dir_le_im _ _).trans (X.im_dh_le_ker_dh_add_one n m)) ?_
  rw [X.diagOut_def, F.ker_comp]
  exact F.dir_inv_le _ _

/-- Direct image of `im (dhIn n (m + 1))` along `dv n (m + 1)` lies in
`im (diagIn (n + 1) (m + 1))`. -/
lemma dir_dv_im_dhIn_le_im_diagIn (n m : ℤ) :
    F.dir (X.dv n (m + 1)) (F.im (X.dhIn n (m + 1))) ≤
      F.im (X.diagIn (n + 1) (m + 1)) := by
  rw [X.im_dhIn_add_one, ← F.im_comp, ← X.diagOut_def, X.im_diagIn_add_one]

/-- Direct image of `ker (dh n (m + 1))` along `dv n (m + 1)` lies in the upper-box numerator at
`(n + 1, m + 1)`. -/
lemma dir_dv_ker_dh_le_inf (n m : ℤ) :
    F.dir (X.dv n (m + 1)) (F.ker (X.dh n (m + 1))) ≤
      F.ker (X.dh (n + 1) (m + 1)) ⊓ F.ker (X.dv (n + 1) (m + 1)) := by
  refine le_inf ?_ ((F.dir_le_im _ _).trans (X.im_dv_le_ker_dv_add_one n (m + 1)))
  rw [F.gc, ← F.ker_comp, ← X.comm n (m + 1), F.ker_comp]
  exact F.ker_le_inv _ _

end Helpers

/-! ### Morphisms of the Salamander sequence (Theorem 4.3) -/

section Salamander

variable {F : NoetherianForm.{w} C} (X : DoubleComplex F.toSubgroupForm)

/-- First morphism `C_□ ⟶ A_h` of the Salamander sequence at `(n, m)`, induced by `X.dvIn n m`. -/
noncomputable def salamanderMap1 {n m : ℤ}
    (hCbox : X.LowerBoxDefined (n - 1) m) (hAh : X.HorizHomologyDefined n m) :
    X.lowerBox hCbox ⟶ X.horizHomology hAh :=
  F.subquotientMap (X.dvIn n m) hCbox hAh
    (X.dir_dvIn_sup_le_im_dhIn n m) (X.dir_dvIn_ker_diagOut_le n m)

/-- Second morphism `A_h ⟶ A_□` of the Salamander sequence at `(n, m)`, induced by `𝟙 A`. -/
noncomputable def salamanderMap2 {n m : ℤ}
    (hAh : X.HorizHomologyDefined n m) (hAbox : X.LowerBoxDefined n m) :
    X.horizHomology hAh ⟶ X.lowerBox hAbox :=
  F.subquotientIncl hAh hAbox le_sup_right (X.ker_dh_le_ker_diagOut n m)

/-- Third morphism `A_□ ⟶ □B` of the Salamander sequence at `(n, m)`, induced by `X.dh n m`. -/
noncomputable def salamanderMap3 {n m : ℤ}
    (hAbox : X.LowerBoxDefined n m) (hBbox : X.UpperBoxDefined n (m + 1)) :
    X.lowerBox hAbox ⟶ X.upperBox hBbox :=
  F.subquotientMap (X.dh n m) hAbox hBbox
    (X.dir_dh_sup_le_im_diagIn n m) (X.dir_dh_ker_diagOut_le_inf n m)

/-- Fourth morphism `□B ⟶ B_h` of the Salamander sequence at `(n, m)`, induced by `𝟙 B`. -/
noncomputable def salamanderMap4 {n m : ℤ}
    (hBbox : X.UpperBoxDefined n (m + 1)) (hBh : X.HorizHomologyDefined n (m + 1)) :
    X.upperBox hBbox ⟶ X.horizHomology hBh :=
  F.subquotientIncl hBbox hBh (X.im_diagIn_le_im_dhIn n (m + 1)) inf_le_left

/-- Fifth morphism `B_h ⟶ □D` of the Salamander sequence at `(n, m)`, induced by
`X.dv n (m + 1)`. -/
noncomputable def salamanderMap5 {n m : ℤ}
    (hBh : X.HorizHomologyDefined n (m + 1)) (hDbox : X.UpperBoxDefined (n + 1) (m + 1)) :
    X.horizHomology hBh ⟶ X.upperBox hDbox :=
  F.subquotientMap (X.dv n (m + 1)) hBh hDbox
    (X.dir_dv_im_dhIn_le_im_diagIn n m) (X.dir_dv_ker_dh_le_inf n m)

/-- Remark 4.4 (first factorization): `salamanderMap1 : C_□ ⟶ A_h` equals the composite
`C_□ ⟶ □A ⟶ A_h` whenever `□A` is defined. -/
lemma salamanderMap1_eq_comp {n m : ℤ}
    (hCbox : X.LowerBoxDefined (n - 1) m) (hAup : X.UpperBoxDefined n m)
    (hAh : X.HorizHomologyDefined n m) :
    X.salamanderMap1 hCbox hAh =
      F.subquotientMap (X.dvIn n m) hCbox hAup
        (by
          rw [F.dir_sup, ← F.im_comp, ← F.im_comp, X.im_dvIn_comp_dvIn, bot_sup_eq]
          exact le_rfl)
        (le_inf (X.dir_dvIn_ker_diagOut_le n m)
          ((F.dir_le_im _ _).trans (X.im_dvIn_le_ker_dv n m))) ≫
        F.subquotientIncl hAup hAh (X.im_diagIn_le_im_dhIn n m) inf_le_left := by
  symm
  exact F.subquotientMap_comp_subquotientIncl (X.dvIn n m) hCbox hAup hAh _ _ _ _

/-- Remark 4.4 (second factorization): `salamanderMap5 : B_h ⟶ □D` equals the composite
`B_h ⟶ B_□ ⟶ □D` whenever `B_□` is defined. -/
lemma salamanderMap5_eq_comp {n m : ℤ}
    (hBh : X.HorizHomologyDefined n (m + 1)) (hBlow : X.LowerBoxDefined n (m + 1))
    (hDbox : X.UpperBoxDefined (n + 1) (m + 1)) :
    X.salamanderMap5 hBh hDbox =
      F.subquotientIncl hBh hBlow le_sup_right (X.ker_dh_le_ker_diagOut n (m + 1)) ≫
        F.subquotientMap (X.dv n (m + 1)) hBlow hDbox
          (by
            rw [F.dir_sup, ← F.im_comp, ← F.im_comp,
              (X.dvIn_comp_dv n (m + 1)).im_eq_bot, bot_sup_eq, F.im_comp]
            exact X.dir_dv_im_dhIn_le_im_diagIn n m)
          (by
            refine le_inf ?_ ?_
            · rw [F.gc, ← F.ker_comp, ← X.comm n (m + 1)]
              exact F.ker_le_inv _ _
            · rw [X.diagOut_def, F.ker_comp]
              exact (F.dir_le_im _ _).trans (X.im_dv_le_ker_dv_add_one n (m + 1))) := by
  symm
  exact F.subquotientIncl_comp_subquotientMap (X.dv n (m + 1)) hBh hBlow hDbox _ _ _ _

/-! ### Exactness of the Salamander sequence (Theorem 4.3 and Remark 4.5) -/

/-- Exactness of `C_□ ⟶ A_h ⟶ A_□` at `A_h` when `F.im (X.dvIn n m)` is normal. -/
theorem salamander_exact_12 {n m : ℤ}
    (hCbox : X.LowerBoxDefined (n - 1) m) (hAh : X.HorizHomologyDefined n m)
    (hAbox : X.LowerBoxDefined n m) (hNorm : F.IsNormal (F.im (X.dvIn n m))) :
    F.Exact (X.salamanderMap1 hCbox hAh) (X.salamanderMap2 hAh hAbox) := by
  refine (F.exact_subquotientMap_subquotientIncl_iff (X.dvIn n m)
    hCbox hAh hAbox _ _ _ _).mpr ?_
  have hdir : F.dir (X.dvIn n m) (F.ker (X.diagOut (n - 1) m)) =
      F.ker (X.dh n m) ⊓ F.im (X.dvIn n m) := by
    rw [← X.ker_dvIn_comp_dh n m, F.ker_comp, F.dir_inv]
  rw [hdir, sup_comm, inf_comm (F.ker (X.dh n m)), sup_comm (F.im (X.dvIn n m))]
  exact F.restricted_modular_law_of_normal_conormal hNorm hAh.isConormal (X.im_dhIn_le_ker_dh n m)

/-- Exactness of `A_h ⟶ A_□ ⟶ □B` at `A_□`. -/
theorem salamander_exact_23 {n m : ℤ}
    (hAh : X.HorizHomologyDefined n m) (hAbox : X.LowerBoxDefined n m)
    (hBbox : X.UpperBoxDefined n (m + 1)) :
    F.Exact (X.salamanderMap2 hAh hAbox) (X.salamanderMap3 hAbox hBbox) := by
  refine (F.exact_subquotientIncl_subquotientMap_iff (X.dh n m)
    hAh hAbox hBbox _ _ _ _).mpr ?_
  have hlhs : F.ker (X.dh n m) ⊔ (F.im (X.dvIn n m) ⊔ F.im (X.dhIn n m)) =
      F.im (X.dvIn n m) ⊔ F.ker (X.dh n m) := by
    rw [sup_left_comm, sup_eq_left.mpr (X.im_dhIn_le_ker_dh n m), sup_comm]
  have hrhs : F.inv (X.dh n m) (F.im (X.diagIn n (m + 1))) ⊓ F.ker (X.diagOut n m) =
      F.im (X.dvIn n m) ⊔ F.ker (X.dh n m) := by
    rw [← X.im_dvIn_comp_dh n m, F.im_comp, F.inv_dir,
      inf_eq_left.mpr (sup_le ((F.isZeroHom_comp_iff_im_le_ker _ _).mp
        (X.isZeroHom_dvIn_comp_diagOut n m)) (X.ker_dh_le_ker_diagOut n m))]
  rw [hlhs, hrhs]

/-- Exactness of `A_□ ⟶ □B ⟶ B_h` at `□B`. -/
theorem salamander_exact_34 {n m : ℤ}
    (hAbox : X.LowerBoxDefined n m) (hBbox : X.UpperBoxDefined n (m + 1))
    (hBh : X.HorizHomologyDefined n (m + 1)) :
    F.Exact (X.salamanderMap3 hAbox hBbox) (X.salamanderMap4 hBbox hBh) := by
  refine (F.exact_subquotientMap_subquotientIncl_iff (X.dh n m)
    hAbox hBbox hBh _ _ _ _).mpr ?_
  have hlhs : F.dir (X.dh n m) (F.ker (X.diagOut n m)) ⊔ F.im (X.diagIn n (m + 1)) =
      F.im (X.dh n m) ⊓ F.ker (X.dv n (m + 1)) := by
    have hdir : F.dir (X.dh n m) (F.ker (X.diagOut n m)) =
        F.im (X.dh n m) ⊓ F.ker (X.dv n (m + 1)) := by
      rw [X.diagOut_def, F.ker_comp, F.dir_inv, inf_comm]
    have hle : F.im (X.diagIn n (m + 1)) ≤ F.im (X.dh n m) ⊓ F.ker (X.dv n (m + 1)) := by
      refine le_inf ?_ ((X.im_diagIn_le_ker_dh_inf_ker_dv n (m + 1)).trans inf_le_right)
      rw [← X.im_dhIn_add_one n m]
      exact X.im_diagIn_le_im_dhIn n (m + 1)
    rw [hdir, sup_eq_left.mpr hle]
  have hrhs : F.im (X.dhIn n (m + 1)) ⊓ (F.ker (X.dh n (m + 1)) ⊓ F.ker (X.dv n (m + 1))) =
      F.im (X.dh n m) ⊓ F.ker (X.dv n (m + 1)) := by
    rw [X.im_dhIn_add_one n m, ← inf_assoc,
      inf_eq_left.mpr (X.im_dh_le_ker_dh_add_one n m)]
  rw [hlhs, hrhs]

/-- Exactness of `□B ⟶ B_h ⟶ □D` at `B_h`. -/
theorem salamander_exact_45 {n m : ℤ}
    (hBbox : X.UpperBoxDefined n (m + 1)) (hBh : X.HorizHomologyDefined n (m + 1))
    (hDbox : X.UpperBoxDefined (n + 1) (m + 1)) :
    F.Exact (X.salamanderMap4 hBbox hBh) (X.salamanderMap5 hBh hDbox) := by
  refine (F.exact_subquotientIncl_subquotientMap_iff (X.dv n (m + 1))
    hBbox hBh hDbox _ _ _ _).mpr ?_
  have hrhs : F.inv (X.dv n (m + 1)) (F.im (X.diagIn (n + 1) (m + 1))) ⊓ F.ker (X.dh n (m + 1)) =
      (F.im (X.dhIn n (m + 1)) ⊔ F.ker (X.dv n (m + 1))) ⊓ F.ker (X.dh n (m + 1)) := by
    rw [X.im_diagIn_add_one n m, X.diagOut_def, F.im_comp, F.inv_dir, X.im_dhIn_add_one n m]
  rw [hrhs, sup_comm, inf_comm (F.ker (X.dh n (m + 1)))]
  exact F.restricted_modular_law_of_normal_conormal
    (F.isNormal_ker (X.dv n (m + 1))) hBh.isConormal (X.im_dhIn_le_ker_dh n (m + 1))

/-- Theorem 4.3 (Salamander Lemma): when `C_□`, `A_h`, `A_□`, `□B`, `B_h`, and
`□D` are defined and `F.im (X.dvIn n m)` is normal, the six-term sequence
`C_□ ⟶ A_h ⟶ A_□ ⟶ □B ⟶ B_h ⟶ □D` is exact at all four interior terms. -/
theorem salamander_exact_sequence {n m : ℤ}
    (hCbox : X.LowerBoxDefined (n - 1) m) (hAh : X.HorizHomologyDefined n m)
    (hAbox : X.LowerBoxDefined n m) (hBbox : X.UpperBoxDefined n (m + 1))
    (hBh : X.HorizHomologyDefined n (m + 1)) (hDbox : X.UpperBoxDefined (n + 1) (m + 1))
    (hNorm : F.IsNormal (F.im (X.dvIn n m))) :
    F.Exact (X.salamanderMap1 hCbox hAh) (X.salamanderMap2 hAh hAbox) ∧
      F.Exact (X.salamanderMap2 hAh hAbox) (X.salamanderMap3 hAbox hBbox) ∧
      F.Exact (X.salamanderMap3 hAbox hBbox) (X.salamanderMap4 hBbox hBh) ∧
      F.Exact (X.salamanderMap4 hBbox hBh) (X.salamanderMap5 hBh hDbox) :=
  ⟨X.salamander_exact_12 hCbox hAh hAbox hNorm,
    X.salamander_exact_23 hAh hAbox hBbox,
    X.salamander_exact_34 hAbox hBbox hBh,
    X.salamander_exact_45 hBbox hBh hDbox⟩

/-- Remark 4.5 (vertical Salamander Lemma): applying Theorem 4.3 to the transposed double complex
yields exactness of the vertical six-term sequence `C'_□ ⟶ A_v ⟶ A_□ ⟶ □B' ⟶ B'_v ⟶ □D`
whenever `F.im (X.dhIn n m)` is normal. -/
theorem vertical_salamander_exact_sequence {n m : ℤ}
    (hCbox : X.transpose.LowerBoxDefined (m - 1) n)
    (hAv : X.transpose.HorizHomologyDefined m n)
    (hAbox : X.transpose.LowerBoxDefined m n)
    (hBbox : X.transpose.UpperBoxDefined m (n + 1))
    (hBv : X.transpose.HorizHomologyDefined m (n + 1))
    (hDbox : X.transpose.UpperBoxDefined (m + 1) (n + 1))
    (hNorm : F.IsNormal (F.im (X.dhIn n m))) :
    F.Exact (X.transpose.salamanderMap1 hCbox hAv) (X.transpose.salamanderMap2 hAv hAbox) ∧
      F.Exact (X.transpose.salamanderMap2 hAv hAbox) (X.transpose.salamanderMap3 hAbox hBbox) ∧
      F.Exact (X.transpose.salamanderMap3 hAbox hBbox) (X.transpose.salamanderMap4 hBbox hBv) ∧
      F.Exact (X.transpose.salamanderMap4 hBbox hBv) (X.transpose.salamanderMap5 hBv hDbox) :=
  X.transpose.salamander_exact_sequence hCbox hAv hAbox hBbox hBv hDbox hNorm

/-! ### Bergman's Corollaries 4.6 and 4.7 -/

/-- Corollary 4.6 (morphism form): if `A_h` and `B_h` are trivial, then
`salamanderMap3 : A_□ ⟶ □B` is an isomorphism. -/
theorem isIso_salamanderMap3_of_isTrivial {n m : ℤ}
    (hAh : X.HorizHomologyDefined n m) (hBh : X.HorizHomologyDefined n (m + 1))
    (hAbox : X.LowerBoxDefined n m) (hBbox : X.UpperBoxDefined n (m + 1))
    (hAhtriv : F.IsTrivial (X.horizHomology hAh))
    (hBhtriv : F.IsTrivial (X.horizHomology hBh)) :
    IsIso (X.salamanderMap3 hAbox hBbox) := by
  have hAe : F.im (X.dhIn n m) = F.ker (X.dh n m) :=
    (X.isTrivial_horizHomology_iff hAh).mp hAhtriv
  have hBe : F.im (X.dhIn n (m + 1)) = F.ker (X.dh n (m + 1)) :=
    (X.isTrivial_horizHomology_iff hBh).mp hBhtriv
  refine (F.isIso_subquotientMap_iff (X.dh n m) hAbox hBbox _ _).mpr ⟨?_, ?_⟩
  · rw [← X.im_dvIn_comp_dh n m, F.im_comp, F.inv_dir,
      inf_eq_left.mpr (sup_le ((F.isZeroHom_comp_iff_im_le_ker _ _).mp
        (X.isZeroHom_dvIn_comp_diagOut n m)) (X.ker_dh_le_ker_diagOut n m)), hAe]
  · have hdir : F.dir (X.dh n m) (F.ker (X.diagOut n m)) =
        F.im (X.dh n m) ⊓ F.ker (X.dv n (m + 1)) := by
      rw [X.diagOut_def, F.ker_comp, F.dir_inv, inf_comm]
    have hle : F.im (X.diagIn n (m + 1)) ≤ F.im (X.dh n m) ⊓ F.ker (X.dv n (m + 1)) := by
      refine le_inf ?_ ((X.im_diagIn_le_ker_dh_inf_ker_dv n (m + 1)).trans inf_le_right)
      rw [← X.im_dhIn_add_one n m]
      exact X.im_diagIn_le_im_dhIn n (m + 1)
    rw [hdir, sup_eq_left.mpr hle, ← X.im_dhIn_add_one n m, hBe]

/-- Corollary 4.6 (horizontal isomorphism): if `A_h` and `B_h` are trivial and
`A_□` and `□B` are defined, then `A_□ ≅ □B`. -/
noncomputable def salamander_iso_horiz {n m : ℤ}
    (hAh : X.HorizHomologyDefined n m) (hBh : X.HorizHomologyDefined n (m + 1))
    (hAbox : X.LowerBoxDefined n m) (hBbox : X.UpperBoxDefined n (m + 1))
    (hAhtriv : F.IsTrivial (X.horizHomology hAh))
    (hBhtriv : F.IsTrivial (X.horizHomology hBh)) :
    X.lowerBox hAbox ≅ X.upperBox hBbox :=
  have : IsIso (X.salamanderMap3 hAbox hBbox) :=
    X.isIso_salamanderMap3_of_isTrivial hAh hBh hAbox hBbox hAhtriv hBhtriv
  asIso (X.salamanderMap3 hAbox hBbox)

/-- Corollary 4.6 (vertical isomorphism): if `A_v` and `B_v` (for `B = X^{n+1,m}`)
are trivial and `A_□` and `□B` are defined, then `A_□ ≅ □B`. -/
noncomputable def salamander_iso_vert {n m : ℤ}
    (hAv : X.VertHomologyDefined n m) (hBv : X.VertHomologyDefined (n + 1) m)
    (hAbox : X.LowerBoxDefined n m) (hBbox : X.UpperBoxDefined (n + 1) m)
    (hAvtriv : F.IsTrivial (X.vertHomology hAv))
    (hBvtriv : F.IsTrivial (X.vertHomology hBv)) :
    X.lowerBox hAbox ≅ X.upperBox hBbox :=
  let hAboxT : X.transpose.LowerBoxDefined m n :=
    (X.transpose_lowerBoxDefined_iff m n).mpr hAbox
  let hBboxT : X.transpose.UpperBoxDefined m (n + 1) :=
    (X.transpose_upperBoxDefined_iff m (n + 1)).mpr hBbox
  F.subquotientInclIso hAbox hAboxT (sup_comm (F.im (X.dvIn n m)) (F.im (X.dhIn n m))) (by simp) ≪≫
    X.transpose.salamander_iso_horiz hAv hBv hAboxT hBboxT hAvtriv hBvtriv ≪≫
    F.subquotientInclIso hBboxT hBbox (by simp)
      (inf_comm (F.ker (X.dv (n + 1) m)) (F.ker (X.dh (n + 1) m)))

/-- Corollary 4.7 (diagram `(a)`, first isomorphism `□A ≅ A_h`). -/
noncomputable def cor2_a_upper_iso {n m : ℤ}
    (h1 : F.IsTrivial (X.obj n (m - 1)))
    (h2 : F.IsTrivial (X.obj (n + 1) (m - 1)))
    (hex : F.Exact (X.dhIn (n + 1) m) (X.dh (n + 1) m))
    (hAh : X.HorizHomologyDefined n m) (hAup : X.UpperBoxDefined n m) :
    X.upperBox hAup ≅ X.horizHomology hAh := by
  have him_dh : F.im (X.dhIn n m) = ⊥ := h1.im_from _
  have him_diag : F.im (X.diagIn n m) = ⊥ :=
    le_bot_iff.mp ((X.im_diagIn_le_im_dhIn n m).trans him_dh.le)
  have hker_dh2 : F.ker (X.dh (n + 1) m) = ⊥ := by
    rw [← hex.im_eq_ker]
    exact h2.im_from _
  have hker_le : F.ker (X.dh n m) ≤ F.ker (X.dv n m) := by
    have hker_dv : F.ker (X.dv n m) = F.ker (X.diagOut n m) := by
      rw [X.diagOut_eq, F.ker_comp, hker_dh2, ← F.ker_def]
    rw [hker_dv]
    exact X.ker_dh_le_ker_diagOut n m
  exact F.subquotientInclIso hAup hAh (him_diag.trans him_dh.symm) (inf_eq_left.mpr hker_le)

/-- Corollary 4.7 (diagram `(a)`, second isomorphism `A_v ≅ A_□`). -/
noncomputable def cor2_a_lower_iso {n m : ℤ}
    (h1 : F.IsTrivial (X.obj n (m - 1)))
    (h2 : F.IsTrivial (X.obj (n + 1) (m - 1)))
    (hex : F.Exact (X.dhIn (n + 1) m) (X.dh (n + 1) m))
    (hAv : X.VertHomologyDefined n m) (hAbox : X.LowerBoxDefined n m) :
    X.vertHomology hAv ≅ X.lowerBox hAbox := by
  have him_dh : F.im (X.dhIn n m) = ⊥ := h1.im_from _
  have hker_dh2 : F.ker (X.dh (n + 1) m) = ⊥ := by
    rw [← hex.im_eq_ker]
    exact h2.im_from _
  have hker_dv : F.ker (X.dv n m) = F.ker (X.diagOut n m) := by
    rw [X.diagOut_eq, F.ker_comp, hker_dh2, ← F.ker_def]
  exact F.subquotientInclIso hAv hAbox (by rw [him_dh, sup_bot_eq]) hker_dv

/-- Corollary 4.7 (diagram `(a)`): `□A ≅ A_h` and `A_v ≅ A_□`. -/
theorem cor2_a {n m : ℤ}
    (h1 : F.IsTrivial (X.obj n (m - 1)))
    (h2 : F.IsTrivial (X.obj (n + 1) (m - 1)))
    (hex : F.Exact (X.dhIn (n + 1) m) (X.dh (n + 1) m))
    (hAh : X.HorizHomologyDefined n m) (hAv : X.VertHomologyDefined n m)
    (hAup : X.UpperBoxDefined n m) (hAbox : X.LowerBoxDefined n m) :
    Nonempty (X.upperBox hAup ≅ X.horizHomology hAh) ∧
      Nonempty (X.vertHomology hAv ≅ X.lowerBox hAbox) :=
  ⟨⟨X.cor2_a_upper_iso h1 h2 hex hAh hAup⟩, ⟨X.cor2_a_lower_iso h1 h2 hex hAv hAbox⟩⟩

/-- Corollary 4.7 (diagram `(b)`, first isomorphism `□A ≅ A_v`). -/
noncomputable def cor2_b_upper_iso {n m : ℤ}
    (h1 : F.IsTrivial (X.obj (n - 1) m))
    (h2 : F.IsTrivial (X.obj (n - 1) (m + 1)))
    (hex : F.Exact (X.dvIn n (m + 1)) (X.dv n (m + 1)))
    (hAv : X.VertHomologyDefined n m) (hAup : X.UpperBoxDefined n m) :
    X.upperBox hAup ≅ X.vertHomology hAv :=
  let hAupT : X.transpose.UpperBoxDefined m n :=
    (X.transpose_upperBoxDefined_iff m n).mpr hAup
  F.subquotientInclIso hAup hAupT (by simp)
      (inf_comm (F.ker (X.dh n m)) (F.ker (X.dv n m))) ≪≫
    X.transpose.cor2_a_upper_iso h1 h2 hex hAv hAupT

/-- Corollary 4.7 (diagram `(b)`, second isomorphism `A_h ≅ A_□`). -/
noncomputable def cor2_b_lower_iso {n m : ℤ}
    (h1 : F.IsTrivial (X.obj (n - 1) m))
    (h2 : F.IsTrivial (X.obj (n - 1) (m + 1)))
    (hex : F.Exact (X.dvIn n (m + 1)) (X.dv n (m + 1)))
    (hAh : X.HorizHomologyDefined n m) (hAbox : X.LowerBoxDefined n m) :
    X.horizHomology hAh ≅ X.lowerBox hAbox :=
  let hAboxT : X.transpose.LowerBoxDefined m n :=
    (X.transpose_lowerBoxDefined_iff m n).mpr hAbox
  X.transpose.cor2_a_lower_iso h1 h2 hex hAh hAboxT ≪≫
    F.subquotientInclIso hAboxT hAbox
      (sup_comm (F.im (X.dhIn n m)) (F.im (X.dvIn n m))) (by simp)

/-- Corollary 4.7 (diagram `(b)`): `□A ≅ A_v` and `A_h ≅ A_□`. -/
theorem cor2_b {n m : ℤ}
    (h1 : F.IsTrivial (X.obj (n - 1) m))
    (h2 : F.IsTrivial (X.obj (n - 1) (m + 1)))
    (hex : F.Exact (X.dvIn n (m + 1)) (X.dv n (m + 1)))
    (hAh : X.HorizHomologyDefined n m) (hAv : X.VertHomologyDefined n m)
    (hAup : X.UpperBoxDefined n m) (hAbox : X.LowerBoxDefined n m) :
    Nonempty (X.upperBox hAup ≅ X.vertHomology hAv) ∧
      Nonempty (X.horizHomology hAh ≅ X.lowerBox hAbox) :=
  ⟨⟨X.cor2_b_upper_iso h1 h2 hex hAv hAup⟩, ⟨X.cor2_b_lower_iso h1 h2 hex hAh hAbox⟩⟩

/-- Corollary 4.7 (diagram `(c)`, first isomorphism `A_h ≅ A_□`). -/
noncomputable def cor2_c_lower_iso {n m : ℤ}
    (h1 : F.IsTrivial (X.obj (n - 1) (m + 1)))
    (h2 : F.IsTrivial (X.obj n (m + 1)))
    (hex : F.Exact (X.dhIn (n - 1) m) (X.dh (n - 1) m))
    (hAh : X.HorizHomologyDefined n m) (hAbox : X.LowerBoxDefined n m) :
    X.horizHomology hAh ≅ X.lowerBox hAbox := by
  have him_dhB : F.im (X.dhIn (n - 1) m) = ⊤ := by
    rw [hex.im_eq_ker]
    exact h1.ker_to _
  have him_dv_eq : F.im (X.dvIn n m) = F.im (X.diagIn n m) := by
    rw [X.diagIn_def, F.im_comp, him_dhB, ← F.im_def]
  have him_le : F.im (X.dvIn n m) ≤ F.im (X.dhIn n m) :=
    him_dv_eq.le.trans (X.im_diagIn_le_im_dhIn n m)
  have hker_dh : F.ker (X.dh n m) = ⊤ := h2.ker_to _
  have hker_diag : F.ker (X.diagOut n m) = ⊤ :=
    top_le_iff.mp (hker_dh.symm.le.trans (X.ker_dh_le_ker_diagOut n m))
  exact F.subquotientInclIso hAh hAbox (sup_eq_right.mpr him_le).symm (hker_dh.trans hker_diag.symm)

/-- Corollary 4.7 (diagram `(c)`, second isomorphism `□A ≅ A_v`). -/
noncomputable def cor2_c_upper_iso {n m : ℤ}
    (h1 : F.IsTrivial (X.obj (n - 1) (m + 1)))
    (h2 : F.IsTrivial (X.obj n (m + 1)))
    (hex : F.Exact (X.dhIn (n - 1) m) (X.dh (n - 1) m))
    (hAv : X.VertHomologyDefined n m) (hAup : X.UpperBoxDefined n m) :
    X.upperBox hAup ≅ X.vertHomology hAv := by
  have him_dhB : F.im (X.dhIn (n - 1) m) = ⊤ := by
    rw [hex.im_eq_ker]
    exact h1.ker_to _
  have him_diag_eq : F.im (X.diagIn n m) = F.im (X.dvIn n m) := by
    rw [X.diagIn_def, F.im_comp, him_dhB, ← F.im_def]
  have hker_dh : F.ker (X.dh n m) = ⊤ := h2.ker_to _
  exact F.subquotientInclIso hAup hAv him_diag_eq (by rw [hker_dh, top_inf_eq])

/-- Corollary 4.7 (diagram `(c)`): `A_h ≅ A_□` and `□A ≅ A_v`. -/
theorem cor2_c {n m : ℤ}
    (h1 : F.IsTrivial (X.obj (n - 1) (m + 1)))
    (h2 : F.IsTrivial (X.obj n (m + 1)))
    (hex : F.Exact (X.dhIn (n - 1) m) (X.dh (n - 1) m))
    (hAh : X.HorizHomologyDefined n m) (hAv : X.VertHomologyDefined n m)
    (hAup : X.UpperBoxDefined n m) (hAbox : X.LowerBoxDefined n m) :
    Nonempty (X.horizHomology hAh ≅ X.lowerBox hAbox) ∧
      Nonempty (X.upperBox hAup ≅ X.vertHomology hAv) :=
  ⟨⟨X.cor2_c_lower_iso h1 h2 hex hAh hAbox⟩, ⟨X.cor2_c_upper_iso h1 h2 hex hAv hAup⟩⟩

/-- Corollary 4.7 (diagram `(d)`, first isomorphism `A_v ≅ A_□`). -/
noncomputable def cor2_d_lower_iso {n m : ℤ}
    (h1 : F.IsTrivial (X.obj (n + 1) (m - 1)))
    (h2 : F.IsTrivial (X.obj (n + 1) m))
    (hex : F.Exact (X.dvIn n (m - 1)) (X.dv n (m - 1)))
    (hAv : X.VertHomologyDefined n m) (hAbox : X.LowerBoxDefined n m) :
    X.vertHomology hAv ≅ X.lowerBox hAbox :=
  let hAboxT : X.transpose.LowerBoxDefined m n :=
    (X.transpose_lowerBoxDefined_iff m n).mpr hAbox
  X.transpose.cor2_c_lower_iso h1 h2 hex hAv hAboxT ≪≫
    F.subquotientInclIso hAboxT hAbox
      (sup_comm (F.im (X.dhIn n m)) (F.im (X.dvIn n m))) (by simp)

/-- Corollary 4.7 (diagram `(d)`, second isomorphism `□A ≅ A_h`). -/
noncomputable def cor2_d_upper_iso {n m : ℤ}
    (h1 : F.IsTrivial (X.obj (n + 1) (m - 1)))
    (h2 : F.IsTrivial (X.obj (n + 1) m))
    (hex : F.Exact (X.dvIn n (m - 1)) (X.dv n (m - 1)))
    (hAh : X.HorizHomologyDefined n m) (hAup : X.UpperBoxDefined n m) :
    X.upperBox hAup ≅ X.horizHomology hAh :=
  let hAupT : X.transpose.UpperBoxDefined m n :=
    (X.transpose_upperBoxDefined_iff m n).mpr hAup
  F.subquotientInclIso hAup hAupT (by simp)
      (inf_comm (F.ker (X.dh n m)) (F.ker (X.dv n m))) ≪≫
    X.transpose.cor2_c_upper_iso h1 h2 hex hAh hAupT

/-- Corollary 4.7 (diagram `(d)`): `A_v ≅ A_□` and `□A ≅ A_h`. -/
theorem cor2_d {n m : ℤ}
    (h1 : F.IsTrivial (X.obj (n + 1) (m - 1)))
    (h2 : F.IsTrivial (X.obj (n + 1) m))
    (hex : F.Exact (X.dvIn n (m - 1)) (X.dv n (m - 1)))
    (hAh : X.HorizHomologyDefined n m) (hAv : X.VertHomologyDefined n m)
    (hAup : X.UpperBoxDefined n m) (hAbox : X.LowerBoxDefined n m) :
    Nonempty (X.vertHomology hAv ≅ X.lowerBox hAbox) ∧
      Nonempty (X.upperBox hAup ≅ X.horizHomology hAh) :=
  ⟨⟨X.cor2_d_lower_iso h1 h2 hex hAv hAbox⟩, ⟨X.cor2_d_upper_iso h1 h2 hex hAh hAup⟩⟩

end Salamander

end DoubleComplex

end Papers.arxiv_2110_12517
