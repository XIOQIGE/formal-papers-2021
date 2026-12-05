module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David McCarthy, Kalle Mikkola, Teruji
   Thomas, "Expected utility theory on mixture spaces without the completeness axiom",
   arXiv:2102.06898 (v1), https://arxiv.org/abs/2102.06898. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.Topology.UnitInterval

/-!
# Mixture Spaces, Homomorphisms, and Canonical Examples

This module formalizes abstract mixture spaces in the sense of Hausner (1954), module-compatible
mixture spaces (`IsModuleMixtureSpace`), mixture-preserving maps (`MixtureHom`), mixture
equivalences (`MixtureEquiv`), the canonical mixture structure on `Convexity.StdSimplex ℝ X`, and
the 1-dimensional non-isomorphism between `(0, 1)` and `Convexity.StdSimplex ℝ Bool` from
McCarthy, Mikkola, and Thomas (`arXiv:2102.06898v1`, Sections 1–2 and Footnote `\label{n:SB DMO}`).

## Main declarations

* `MixtureSpace`: nonempty set equipped with a mixing operation `mix : M → M → unitInterval → M`
  satisfying symmetry, idempotence, left cancellation, and associativity.
* `MixtureSpace.ofModule`, `IsModuleMixtureSpace`: non-instance module mixture constructor and
  compatibility predicate avoiding product/pi typeclass diamonds.
* `MixtureSpace.ofConvex`: mixture structure on any nonempty convex subset of a real vector space.
* `instMixtureSpaceStdSimplex`, `instMixtureSpaceIoo`: mixture structures on finitely supported
  probability distributions `Convexity.StdSimplex ℝ X` and `(0, 1)`.
* `MixtureHom`, `MixtureEquiv`: mixture-preserving maps and equivalences.
* `isEmpty_mixtureEquiv_Ioo_stdSimplexBool`: `(0, 1)` is not mixture-isomorphic to
  `Convexity.StdSimplex ℝ Bool` (`\label{n:SB DMO}`).

## Source correspondence

* `main.tex`:
  * Section 1 & Section 2 (lines 525–546): `MixtureSpace`, `MixtureHom`, `MixtureEquiv`.
  * Footnote `\label{n:SB DMO}` (lines 1063–1066): `isEmpty_mixtureEquiv_Ioo_stdSimplexBool`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_06898

open Set unitInterval

namespace MixtureSpace

/-- Combined weight `α + β - α * β` in `[0, 1]` for mixture associativity. -/
def mixCombine (α β : unitInterval) : unitInterval :=
  ⟨(α : ℝ) + (β : ℝ) - (α : ℝ) * (β : ℝ),
    ⟨by linarith [α.2.1, mul_nonneg (sub_nonneg.mpr α.2.2) β.2.1],
     by
       have h1 : (1 - (α : ℝ)) * (β : ℝ) ≤ 1 - (α : ℝ) :=
         mul_le_of_le_one_right (sub_nonneg.mpr α.2.2) β.2.2
       have h2 : (α : ℝ) + (β : ℝ) - (α : ℝ) * (β : ℝ) =
           (α : ℝ) + (1 - (α : ℝ)) * (β : ℝ) := by ring
       linarith⟩⟩

@[simp, grind =]
theorem coe_mixCombine (α β : unitInterval) :
    ((mixCombine α β : unitInterval) : ℝ) = (α : ℝ) + (β : ℝ) - (α : ℝ) * (β : ℝ) :=
  rfl

theorem mixCombine_pos {α β : unitInterval} (h : α ≠ 0 ∨ β ≠ 0) :
    (0 : ℝ) < (mixCombine α β : unitInterval) := by
  rw [coe_mixCombine]
  rcases h with hα | hβ
  · have hα' : (0 : ℝ) < α := lt_of_le_of_ne α.2.1 (fun hz ↦ hα (Subtype.ext hz.symm))
    linarith [mul_nonneg (sub_nonneg.mpr α.2.2) β.2.1]
  · have hβ' : (0 : ℝ) < β := lt_of_le_of_ne β.2.1 (fun hz ↦ hβ (Subtype.ext hz.symm))
    linarith [mul_nonneg (sub_nonneg.mpr β.2.2) α.2.1]

theorem mixCombine_ne_zero {α β : unitInterval} (h : α ≠ 0 ∨ β ≠ 0) :
    mixCombine α β ≠ 0 :=
  fun hz ↦ (mixCombine_pos h).ne' (congrArg Subtype.val hz)

/-- First-stage ratio `α / (α + β - α * β)` in `[0, 1]`, clamped via `projIcc` on `(0, 0)`. -/
noncomputable def mixRatio (α β : unitInterval) : unitInterval :=
  Set.projIcc 0 1 zero_le_one
    ((α : ℝ) / ((α : ℝ) + (β : ℝ) - (α : ℝ) * (β : ℝ)))

@[simp, grind =]
theorem coe_mixRatio {α β : unitInterval} (h : α ≠ 0 ∨ β ≠ 0) :
    ((mixRatio α β : unitInterval) : ℝ) =
      (α : ℝ) / ((α : ℝ) + (β : ℝ) - (α : ℝ) * (β : ℝ)) := by
  have hd : (0 : ℝ) < (α : ℝ) + (β : ℝ) - (α : ℝ) * (β : ℝ) := by
    simpa [coe_mixCombine] using mixCombine_pos h
  have hle : (α : ℝ) / ((α : ℝ) + (β : ℝ) - (α : ℝ) * (β : ℝ)) ≤ 1 := by
    rw [div_le_one hd]
    linarith [mul_nonneg (sub_nonneg.mpr α.2.2) β.2.1]
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨div_nonneg α.2.1 hd.le, hle⟩)

end MixtureSpace

/-- A mixture space in the sense of Hausner (1954): a nonempty type equipped with a mixing
operation `mix : M → M → unitInterval → M` satisfying symmetry, idempotence, left cancellation,
and associativity. -/
class MixtureSpace (M : Type*) where
  /-- A mixture space is nonempty. -/
  nonempty : Nonempty M
  /-- Convex-style mixing operation `mix x y α` (`x α y` in standard notation). -/
  mix : M → M → unitInterval → M
  /-- Symmetry: `x α y = y (1 - α) x`. -/
  mix_symm : ∀ (x y : M) (α : unitInterval), mix x y α = mix y x (unitInterval.symm α)
  /-- Idempotence: `x α x = x`. -/
  mix_self : ∀ (x : M) (α : unitInterval), mix x x α = x
  /-- Left cancellation: if `x α z = y α z` for `α ≠ 0`, then `x = y`. -/
  mix_left_cancel : ∀ (x y z : M) (α : unitInterval), α ≠ 0 → mix x z α = mix y z α → x = y
  /-- Associativity of mixing when `α` and `β` are not both zero. -/
  mix_assoc : ∀ (x y z : M) (α β : unitInterval), α ≠ 0 ∨ β ≠ 0 →
    mix x (mix y z β) α =
      mix (mix x y (MixtureSpace.mixRatio α β)) z (MixtureSpace.mixCombine α β)

namespace MixtureSpace

section Basic

variable {M : Type*} [MixtureSpace M]

instance (priority := 100) instNonempty : Nonempty M := MixtureSpace.nonempty

private noncomputable def halfInterval : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

private theorem halfInterval_ne_zero : halfInterval ≠ 0 := by
  intro h
  have : ((halfInterval : unitInterval) : ℝ) = 0 := congrArg Subtype.val h
  norm_num [halfInterval] at this

private theorem halfInterval_symm : unitInterval.symm halfInterval = halfInterval := by
  ext
  norm_num [halfInterval]

@[simp, grind =]
theorem mix_zero (x y : M) : mix x y 0 = y := by
  have h1 : mix x (mix y y halfInterval) 0 =
      mix (mix x y (mixRatio 0 halfInterval)) y (mixCombine 0 halfInterval) :=
    mix_assoc x y y 0 halfInterval (Or.inr halfInterval_ne_zero)
  have hratio : mixRatio 0 halfInterval = 0 := by
    apply Subtype.ext
    rw [coe_mixRatio (Or.inr halfInterval_ne_zero)]
    simp
  have hcomb : mixCombine 0 halfInterval = halfInterval := by
    apply Subtype.ext
    rw [coe_mixCombine]
    norm_num [halfInterval]
  rw [mix_self, hratio, hcomb] at h1
  have h2 : mix y (mix x y 0) halfInterval = mix x y 0 := by
    calc mix y (mix x y 0) halfInterval
        = mix (mix x y 0) y (unitInterval.symm halfInterval) := mix_symm y (mix x y 0) halfInterval
      _ = mix (mix x y 0) y halfInterval := by rw [halfInterval_symm]
      _ = mix x y 0 := h1.symm
  have h3 : mix y (mix x y 0) halfInterval = mix (mix x y 0) (mix x y 0) halfInterval := by
    rw [h2, mix_self]
  exact (mix_left_cancel y (mix x y 0) (mix x y 0) halfInterval halfInterval_ne_zero h3).symm

@[simp, grind =]
theorem mix_one (x y : M) : mix x y 1 = x := by
  rw [mix_symm, symm_one, mix_zero]

theorem mix_right_cancel {x y z : M} {α : unitInterval} (hα : α ≠ 1)
    (h : mix z x α = mix z y α) : x = y := by
  rw [mix_symm z x α, mix_symm z y α] at h
  exact mix_left_cancel x y z (unitInterval.symm α) (fun hs ↦ hα (symm_eq_zero.mp hs)) h

@[simp]
theorem mix_mix_left (x y : M) (α β : unitInterval) :
    mix (mix x y α) y β =
      mix x y ⟨(α : ℝ) * (β : ℝ), unitInterval.mul_mem α.2 β.2⟩ := by
  by_cases hα : α = 0
  · subst hα
    have hz : (⟨((0 : unitInterval) : ℝ) * (β : ℝ),
        unitInterval.mul_mem (0 : unitInterval).2 β.2⟩ : unitInterval) = 0 := by
      apply Subtype.ext
      simp
    rw [mix_zero, mix_self, hz, mix_zero]
  · by_cases hα1 : α = 1
    · subst hα1
      have hβeq : (⟨((1 : unitInterval) : ℝ) * (β : ℝ),
          unitInterval.mul_mem (1 : unitInterval).2 β.2⟩ : unitInterval) = β := by
        apply Subtype.ext
        simp
      rw [mix_one, hβeq]
    · have hcomb : mixCombine (unitInterval.symm β) (unitInterval.symm α) =
          unitInterval.symm ⟨(α : ℝ) * (β : ℝ), unitInterval.mul_mem α.2 β.2⟩ := by
        apply Subtype.ext
        rw [coe_mixCombine, coe_symm_eq, coe_symm_eq, coe_symm_eq]
        ring
      have hne : unitInterval.symm β ≠ 0 ∨ unitInterval.symm α ≠ 0 :=
        Or.inr (fun hs ↦ hα1 (symm_eq_zero.mp hs))
      calc mix (mix x y α) y β
          = mix y (mix y x (unitInterval.symm α)) (unitInterval.symm β) := by
            rw [mix_symm (mix x y α) y β, mix_symm x y α]
        _ = mix (mix y y (mixRatio (unitInterval.symm β) (unitInterval.symm α))) x
              (mixCombine (unitInterval.symm β) (unitInterval.symm α)) :=
            mix_assoc y y x (unitInterval.symm β) (unitInterval.symm α) hne
        _ = mix y x (unitInterval.symm ⟨(α : ℝ) * (β : ℝ), unitInterval.mul_mem α.2 β.2⟩) := by
            rw [mix_self, hcomb]
        _ = mix x y ⟨(α : ℝ) * (β : ℝ), unitInterval.mul_mem α.2 β.2⟩ := by
            rw [← mix_symm x y _]

@[simp]
theorem mix_mix_right (x y : M) (α β : unitInterval) :
    mix x (mix x y β) α =
      mix x y ⟨(α : ℝ) + (1 - (α : ℝ)) * (β : ℝ),
        ⟨by linarith [α.2.1, mul_nonneg (sub_nonneg.mpr α.2.2) β.2.1],
         by linarith [α.2.2, mul_le_of_le_one_right (sub_nonneg.mpr α.2.2) β.2.2]⟩⟩ := by
  calc mix x (mix x y β) α
      = mix (mix y x (unitInterval.symm β)) x (unitInterval.symm α) := by
        rw [mix_symm x (mix x y β) α, mix_symm x y β]
    _ = mix y x ⟨((unitInterval.symm β : unitInterval) : ℝ) *
          ((unitInterval.symm α : unitInterval) : ℝ),
          unitInterval.mul_mem (unitInterval.symm β).2 (unitInterval.symm α).2⟩ :=
        mix_mix_left y x (unitInterval.symm β) (unitInterval.symm α)
    _ = mix x y _ := by
        rw [mix_symm]
        congr 1
        ext
        simp only [coe_symm_eq]
        ring

theorem mix_assoc' (x y z : M) {α β γ δ : unitInterval}
    (h1 : (γ : ℝ) = (α : ℝ) + (β : ℝ) - (α : ℝ) * (β : ℝ))
    (h2 : (δ : ℝ) * (γ : ℝ) = (α : ℝ)) :
    mix x (mix y z β) α = mix (mix x y δ) z γ := by
  by_cases hαβ : α = 0 ∧ β = 0
  · rcases hαβ with ⟨rfl, rfl⟩
    have hγ : γ = 0 := Subtype.ext (by simpa using h1)
    subst hγ
    simp
  · rw [not_and_or] at hαβ
    rw [mix_assoc x y z α β hαβ]
    have hγ : mixCombine α β = γ := by
      ext
      rw [coe_mixCombine, h1]
    have hγpos : (0 : ℝ) < γ := by
      rw [← hγ]
      exact mixCombine_pos hαβ
    have hδ : mixRatio α β = δ := by
      ext
      rw [coe_mixRatio hαβ, ← h1, div_eq_iff hγpos.ne', h2]
    rw [hγ, hδ]

theorem mix_mix_combo (x y : M) (α β γ : unitInterval) :
    mix (mix x y α) (mix x y β) γ =
      mix x y ⟨(γ : ℝ) * (α : ℝ) + (1 - (γ : ℝ)) * (β : ℝ),
        ⟨by linarith [mul_nonneg γ.2.1 α.2.1, mul_nonneg (sub_nonneg.mpr γ.2.2) β.2.1],
         by linarith [mul_le_of_le_one_right γ.2.1 α.2.2,
           mul_le_of_le_one_right (sub_nonneg.mpr γ.2.2) β.2.2]⟩⟩ := by
  by_cases hαβ : α = β
  · subst hαβ
    rw [mix_self]
    congr 1
    ext
    ring
  · wlog hlt : α < β
    · have hgt : β < α := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hαβ)
      have hsym := this x y β α (unitInterval.symm γ) (Ne.symm hαβ) hgt
      rw [mix_symm (mix x y α) (mix x y β) γ, hsym]
      congr 1
      ext
      change (1 - (γ : ℝ)) * (β : ℝ) + (1 - (1 - (γ : ℝ))) * (α : ℝ) =
        (γ : ℝ) * (α : ℝ) + (1 - (γ : ℝ)) * (β : ℝ)
      ring
    · have hβpos : (0 : ℝ) < β := lt_of_le_of_lt α.2.1 hlt
      let r : unitInterval := ⟨(α : ℝ) / (β : ℝ),
        ⟨div_nonneg α.2.1 hβpos.le, (div_le_one hβpos).mpr hlt.le⟩⟩
      have hαeq : mix x y α = mix (mix x y β) y r := by
        rw [mix_mix_left]
        congr 1
        apply Subtype.ext
        simp only [r]
        field_simp
      have hfin : (⟨(β : ℝ) * ((unitInterval.symm
          ⟨((unitInterval.symm r : unitInterval) : ℝ) * (γ : ℝ),
            unitInterval.mul_mem (unitInterval.symm r).2 γ.2⟩ : unitInterval) : ℝ),
          unitInterval.mul_mem β.2 (unitInterval.symm _).2⟩ : unitInterval) =
          ⟨(γ : ℝ) * (α : ℝ) + (1 - (γ : ℝ)) * (β : ℝ),
            ⟨by linarith [mul_nonneg γ.2.1 α.2.1, mul_nonneg (sub_nonneg.mpr γ.2.2) β.2.1],
             by linarith [mul_le_of_le_one_right γ.2.1 α.2.2,
               mul_le_of_le_one_right (sub_nonneg.mpr γ.2.2) β.2.2]⟩⟩ := by
        apply Subtype.ext
        change (β : ℝ) * ((unitInterval.symm
          ⟨((unitInterval.symm r : unitInterval) : ℝ) * (γ : ℝ),
            unitInterval.mul_mem (unitInterval.symm r).2 γ.2⟩ : unitInterval) : ℝ) =
          (γ : ℝ) * (α : ℝ) + (1 - (γ : ℝ)) * (β : ℝ)
        rw [coe_symm_eq]
        change (β : ℝ) * (1 - ((unitInterval.symm r : unitInterval) : ℝ) * (γ : ℝ)) =
          (γ : ℝ) * (α : ℝ) + (1 - (γ : ℝ)) * (β : ℝ)
        rw [coe_symm_eq]
        simp only [r]
        field_simp
        ring
      calc mix (mix x y α) (mix x y β) γ
          = mix (mix (mix x y β) y r) (mix x y β) γ := by rw [hαeq]
        _ = mix (mix y (mix x y β) (unitInterval.symm r)) (mix x y β) γ := by
            rw [mix_symm (mix x y β) y r]
        _ = mix y (mix x y β) ⟨((unitInterval.symm r : unitInterval) : ℝ) * (γ : ℝ),
              unitInterval.mul_mem (unitInterval.symm r).2 γ.2⟩ :=
            mix_mix_left y (mix x y β) (unitInterval.symm r) γ
        _ = mix (mix x y β) y (unitInterval.symm
              ⟨((unitInterval.symm r : unitInterval) : ℝ) * (γ : ℝ),
                unitInterval.mul_mem (unitInterval.symm r).2 γ.2⟩) :=
            mix_symm y (mix x y β) _
        _ = mix x y ⟨(γ : ℝ) * (α : ℝ) + (1 - (γ : ℝ)) * (β : ℝ),
              ⟨by linarith [mul_nonneg γ.2.1 α.2.1, mul_nonneg (sub_nonneg.mpr γ.2.2) β.2.1],
               by linarith [mul_le_of_le_one_right γ.2.1 α.2.2,
                 mul_le_of_le_one_right (sub_nonneg.mpr γ.2.2) β.2.2]⟩⟩ := by
            rw [mix_mix_left, hfin]

end Basic

/-! ### Canonical Instances and Module Compatibility -/

section Instances

/-- Every nonempty convex subset of a real vector space is a mixture space. -/
@[instance_reducible]
def ofConvex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} (hs : Convex ℝ s) (hne : s.Nonempty) : MixtureSpace s where
  nonempty := hne.to_subtype
  mix x y α := ⟨(α : ℝ) • x.1 + (1 - (α : ℝ)) • y.1,
    hs x.2 y.2 α.2.1 (sub_nonneg.mpr α.2.2) (add_sub_cancel _ _)⟩
  mix_symm x y α := by
    ext
    change (α : ℝ) • x.1 + (1 - (α : ℝ)) • y.1 =
      (1 - (α : ℝ)) • y.1 + (1 - (1 - (α : ℝ))) • x.1
    rw [sub_sub_cancel, add_comm]
  mix_self x α := by
    ext
    change (α : ℝ) • x.1 + (1 - (α : ℝ)) • x.1 = x.1
    rw [← add_smul, add_sub_cancel, one_smul]
  mix_left_cancel x y z α hα h := by
    ext
    have hval : (α : ℝ) • x.1 + (1 - (α : ℝ)) • z.1 =
        (α : ℝ) • y.1 + (1 - (α : ℝ)) • z.1 := congrArg Subtype.val h
    have hα0 : (α : ℝ) ≠ 0 := fun hz ↦ hα (Subtype.ext hz)
    exact smul_right_inj hα0 |>.mp (add_right_cancel hval)
  mix_assoc x y z α β h := by
    ext
    change (α : ℝ) • x.1 + (1 - (α : ℝ)) • ((β : ℝ) • y.1 + (1 - (β : ℝ)) • z.1) =
      ((mixCombine α β : unitInterval) : ℝ) •
        (((mixRatio α β : unitInterval) : ℝ) • x.1 +
          (1 - ((mixRatio α β : unitInterval) : ℝ)) • y.1) +
      (1 - ((mixCombine α β : unitInterval) : ℝ)) • z.1
    rw [coe_mixRatio h, coe_mixCombine]
    have hd : (α : ℝ) + (β : ℝ) - (α : ℝ) * (β : ℝ) ≠ 0 := by
      rw [← coe_mixCombine]
      exact (mixCombine_pos h).ne'
    have h1 : ((α : ℝ) + (β : ℝ) - (α : ℝ) * (β : ℝ)) *
        ((α : ℝ) / ((α : ℝ) + (β : ℝ) - (α : ℝ) * (β : ℝ))) = (α : ℝ) := by
      field_simp
    have h2 : ((α : ℝ) + (β : ℝ) - (α : ℝ) * (β : ℝ)) *
        (1 - (α : ℝ) / ((α : ℝ) + (β : ℝ) - (α : ℝ) * (β : ℝ))) =
        (1 - (α : ℝ)) * (β : ℝ) := by
      field_simp
      ring
    have h3 : 1 - ((α : ℝ) + (β : ℝ) - (α : ℝ) * (β : ℝ)) =
        (1 - (α : ℝ)) * (1 - (β : ℝ)) := by
      ring
    simp only [smul_add, smul_smul, h1, h2, h3]
    abel

theorem ofConvex_mix_val {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} (hs : Convex ℝ s) (hne : s.Nonempty) (x y : s) (α : unitInterval) :
    ((@mix s (ofConvex hs hne) x y α : s) : E) = (α : ℝ) • x.1 + (1 - (α : ℝ)) • y.1 :=
  rfl

/-- Any real vector space is a mixture space under linear convex combinations.
Not registered as a global instance to avoid diamonds with `Prod`/`Pi`/`Subtype`. -/
@[instance_reducible]
def ofModule {V : Type*} [AddCommGroup V] [Module ℝ V] : MixtureSpace V where
  nonempty := ⟨0⟩
  mix v w α := (α : ℝ) • v + (1 - (α : ℝ)) • w
  mix_symm v w α := by
    change (α : ℝ) • v + (1 - (α : ℝ)) • w = (1 - (α : ℝ)) • w + (1 - (1 - (α : ℝ))) • v
    rw [sub_sub_cancel, add_comm]
  mix_self v α := by
    rw [← add_smul, add_sub_cancel, one_smul]
  mix_left_cancel u v w α hα h :=
    smul_right_inj (fun hz ↦ hα (Subtype.ext hz)) |>.mp (add_right_cancel h)
  mix_assoc u v w α β h := by
    rw [coe_mixRatio h, coe_mixCombine]
    have hd : (α : ℝ) + (β : ℝ) - (α : ℝ) * (β : ℝ) ≠ 0 := by
      rw [← coe_mixCombine]
      exact (mixCombine_pos h).ne'
    have h1 : ((α : ℝ) + (β : ℝ) - (α : ℝ) * (β : ℝ)) *
        ((α : ℝ) / ((α : ℝ) + (β : ℝ) - (α : ℝ) * (β : ℝ))) = (α : ℝ) := by
      field_simp
    have h2 : ((α : ℝ) + (β : ℝ) - (α : ℝ) * (β : ℝ)) *
        (1 - (α : ℝ) / ((α : ℝ) + (β : ℝ) - (α : ℝ) * (β : ℝ))) =
        (1 - (α : ℝ)) * (β : ℝ) := by
      field_simp
      ring
    have h3 : 1 - ((α : ℝ) + (β : ℝ) - (α : ℝ) * (β : ℝ)) =
        (1 - (α : ℝ)) * (1 - (β : ℝ)) := by
      ring
    simp only [smul_add, smul_smul, h1, h2, h3]
    abel

theorem ofModule_mix_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (v w : V) (α : unitInterval) :
    @mix V ofModule v w α = (α : ℝ) • v + (1 - (α : ℝ)) • w :=
  rfl

/-- Typeclass asserting that the `MixtureSpace` structure on a real vector space coincides with
linear convex combinations. -/
class IsModuleMixtureSpace (V : Type*) [AddCommGroup V] [Module ℝ V] [MixtureSpace V] : Prop where
  /-- Mixing coincides with `(α : ℝ) • v + (1 - (α : ℝ)) • w`. -/
  mix_eq (v w : V) (α : unitInterval) :
    mix v w α = (α : ℝ) • v + (1 - (α : ℝ)) • w

@[simp, grind =]
theorem module_mix_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    [MixtureSpace V] [IsModuleMixtureSpace V] (v w : V) (α : unitInterval) :
    mix v w α = (α : ℝ) • v + (1 - (α : ℝ)) • w :=
  IsModuleMixtureSpace.mix_eq v w α

theorem isModuleMixtureSpace_ofModule (V : Type*) [AddCommGroup V] [Module ℝ V] :
    @IsModuleMixtureSpace V _ _ ofModule :=
  @IsModuleMixtureSpace.mk V _ _ ofModule fun _ _ _ ↦ rfl

/-- Canonical mixture structure on `ℝ`. -/
instance instMixtureSpaceReal : MixtureSpace ℝ := ofModule

instance instIsModuleMixtureSpaceReal : IsModuleMixtureSpace ℝ :=
  isModuleMixtureSpace_ofModule ℝ

/-- Product of two mixture spaces with componentwise mixing. -/
instance instProd (M₁ M₂ : Type*) [MixtureSpace M₁] [MixtureSpace M₂] :
    MixtureSpace (M₁ × M₂) where
  nonempty := ⟨(Classical.arbitrary M₁, Classical.arbitrary M₂)⟩
  mix p q α := (mix p.1 q.1 α, mix p.2 q.2 α)
  mix_symm p q α := Prod.ext (mix_symm p.1 q.1 α) (mix_symm p.2 q.2 α)
  mix_self p α := Prod.ext (mix_self p.1 α) (mix_self p.2 α)
  mix_left_cancel p q r α hα h :=
    Prod.ext (mix_left_cancel p.1 q.1 r.1 α hα (congrArg Prod.fst h))
      (mix_left_cancel p.2 q.2 r.2 α hα (congrArg Prod.snd h))
  mix_assoc p q r α β h :=
    Prod.ext (mix_assoc p.1 q.1 r.1 α β h) (mix_assoc p.2 q.2 r.2 α β h)

@[simp, grind =]
theorem prod_mix_eq {M₁ M₂ : Type*} [MixtureSpace M₁] [MixtureSpace M₂]
    (p q : M₁ × M₂) (α : unitInterval) :
    mix p q α = (mix p.1 q.1 α, mix p.2 q.2 α) :=
  rfl

instance instIsModuleMixtureSpaceProd {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module ℝ V₁] [MixtureSpace V₁] [IsModuleMixtureSpace V₁]
    [AddCommGroup V₂] [Module ℝ V₂] [MixtureSpace V₂] [IsModuleMixtureSpace V₂] :
    IsModuleMixtureSpace (V₁ × V₂) where
  mix_eq p q α := by
    ext <;> simp

/-- Dependent product of mixture spaces with pointwise mixing. -/
instance instPi {ι : Type*} (M : ι → Type*) [∀ i, MixtureSpace (M i)] :
    MixtureSpace (∀ i, M i) where
  nonempty := ⟨fun i ↦ Classical.arbitrary (M i)⟩
  mix f g α i := mix (f i) (g i) α
  mix_symm f g α := funext fun i ↦ mix_symm (f i) (g i) α
  mix_self f α := funext fun i ↦ mix_self (f i) α
  mix_left_cancel f g h α hα heq :=
    funext fun i ↦ mix_left_cancel (f i) (g i) (h i) α hα (congrFun heq i)
  mix_assoc f g h α β hab := funext fun i ↦ mix_assoc (f i) (g i) (h i) α β hab

@[simp, grind =]
theorem pi_mix_eq {ι : Type*} (M : ι → Type*) [∀ i, MixtureSpace (M i)]
    (f g : ∀ i, M i) (α : unitInterval) (i : ι) :
    mix f g α i = mix (f i) (g i) α :=
  rfl

instance instIsModuleMixtureSpacePi {ι : Type*} (V : ι → Type*)
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
    [∀ i, MixtureSpace (V i)] [∀ i, IsModuleMixtureSpace (V i)] :
    IsModuleMixtureSpace (∀ i, V i) where
  mix_eq f g α := by
    ext i
    simp

/-- Mixture structure on `Convexity.StdSimplex ℝ X` for nonempty `X`, using
`Convexity.convexCombPair`. -/
noncomputable instance instMixtureSpaceStdSimplex {X : Type*} [Nonempty X] :
    MixtureSpace (Convexity.StdSimplex ℝ X) where
  nonempty := ⟨Convexity.StdSimplex.single (Classical.arbitrary X)⟩
  mix p q α :=
    Convexity.convexCombPair (α : ℝ) (1 - (α : ℝ)) α.2.1 (sub_nonneg.mpr α.2.2)
      (add_sub_cancel _ _) p q
  mix_symm p q α := by
    ext x
    simp only [Convexity.StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, coe_symm_eq]
    ring
  mix_self p α := by
    ext x
    simp only [Convexity.StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  mix_left_cancel p q r α hα h := by
    ext x
    have hx : (Convexity.convexCombPair (α : ℝ) (1 - (α : ℝ)) α.2.1 (sub_nonneg.mpr α.2.2)
          (add_sub_cancel _ _) p r).weights x =
        (Convexity.convexCombPair (α : ℝ) (1 - (α : ℝ)) α.2.1 (sub_nonneg.mpr α.2.2)
          (add_sub_cancel _ _) q r).weights x :=
      congrArg (fun s : Convexity.StdSimplex ℝ X ↦ s.weights x) h
    simp only [Convexity.StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx
    have hα0 : (α : ℝ) ≠ 0 := fun hz ↦ hα (Subtype.ext hz)
    have hsub : (α : ℝ) * (p.weights x - q.weights x) = 0 := by linarith
    rcases mul_eq_zero.mp hsub with h0 | h0
    · exact absurd h0 hα0
    · linarith
  mix_assoc p q r α β hab := by
    ext x
    simp only [Convexity.StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [coe_mixRatio hab, coe_mixCombine]
    have hd : (α : ℝ) + (β : ℝ) - (α : ℝ) * (β : ℝ) ≠ 0 := by
      have hpos := mixCombine_pos hab
      rw [coe_mixCombine] at hpos
      exact hpos.ne'
    field_simp
    ring

theorem stdSimplex_mix_weights {X : Type*} [Nonempty X]
    (p q : Convexity.StdSimplex ℝ X) (α : unitInterval) :
    (mix p q α).weights = (α : ℝ) • p.weights + (1 - (α : ℝ)) • q.weights := by
  change (Convexity.convexCombPair (α : ℝ) (1 - (α : ℝ)) α.2.1 (sub_nonneg.mpr α.2.2)
    (add_sub_cancel _ _) p q).weights = _
  rw [Convexity.StdSimplex.weights_convexCombPair]

@[simp]
theorem stdSimplex_mix_apply {X : Type*} [Nonempty X]
    (p q : Convexity.StdSimplex ℝ X) (α : unitInterval) (x : X) :
    (mix p q α).weights x = (α : ℝ) * p.weights x + (1 - (α : ℝ)) * q.weights x := by
  rw [stdSimplex_mix_weights]
  rfl

/-- The open interval `(0, 1)` equipped with its convex-subset mixture structure. -/
noncomputable instance instMixtureSpaceIoo : MixtureSpace (Set.Ioo (0 : ℝ) 1) :=
  ofConvex (convex_Ioo (0 : ℝ) 1) ⟨1 / 2, by norm_num, by norm_num⟩

@[simp]
theorem Ioo_mix_val (x y : Set.Ioo (0 : ℝ) 1) (α : unitInterval) :
    ((mix x y α : Set.Ioo (0 : ℝ) 1) : ℝ) = (α : ℝ) * x.1 + (1 - (α : ℝ)) * y.1 :=
  rfl

end Instances

end MixtureSpace

/-! ### Mixture-Preserving Maps and Equivalences -/

/-- A mixture-preserving function between mixture spaces. -/
structure MixtureHom (M M' : Type*) [MixtureSpace M] [MixtureSpace M'] where
  /-- Underlying function. -/
  toFun : M → M'
  /-- Preservation of mixing: `toFun (mix x y α) = mix (toFun x) (toFun y) α`. -/
  map_mix' : ∀ (x y : M) (α : unitInterval),
    toFun (MixtureSpace.mix x y α) = MixtureSpace.mix (toFun x) (toFun y) α

namespace MixtureHom

/-- The identity mixture homomorphism. -/
@[simps]
def id (M : Type*) [MixtureSpace M] : MixtureHom M M where
  toFun x := x
  map_mix' _ _ _ := rfl

/-- Constant mixture homomorphism. -/
@[simps]
def const (M : Type*) {M' : Type*} [MixtureSpace M] [MixtureSpace M']
    (c : M') : MixtureHom M M' where
  toFun _ := c
  map_mix' _ _ α := (MixtureSpace.mix_self c α).symm

section Basic

variable {M M' M'' : Type*} [MixtureSpace M] [MixtureSpace M'] [MixtureSpace M'']

instance : FunLike (MixtureHom M M') M M' where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {f g : MixtureHom M M'} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp, grind =]
theorem map_mix (f : MixtureHom M M') (x y : M) (α : unitInterval) :
    f (MixtureSpace.mix x y α) = MixtureSpace.mix (f x) (f y) α :=
  f.map_mix' x y α

/-- Composition of mixture homomorphisms. -/
@[simps]
def comp (g : MixtureHom M' M'') (f : MixtureHom M M') : MixtureHom M M'' where
  toFun x := g (f x)
  map_mix' x y α := by simp

end Basic

section ZeroCodomain

variable {M V : Type*} [MixtureSpace M] [Zero V] [MixtureSpace V]

instance : Zero (MixtureHom M V) := ⟨const M 0⟩

@[simp, grind =] theorem zero_apply (x : M) : (0 : MixtureHom M V) x = 0 := rfl

end ZeroCodomain

section ModuleCodomain

variable {M V : Type*} [MixtureSpace M] [AddCommGroup V] [Module ℝ V]
  [MixtureSpace V] [MixtureSpace.IsModuleMixtureSpace V]

instance : Add (MixtureHom M V) where
  add f g :=
    { toFun := fun x ↦ f x + g x
      map_mix' := fun x y α ↦ by
        rw [map_mix, map_mix]
        simp only [MixtureSpace.module_mix_eq, smul_add]
        abel }
instance : Neg (MixtureHom M V) where
  neg f :=
    { toFun := fun x ↦ -f x
      map_mix' := fun x y α ↦ by
        rw [map_mix]
        simp only [MixtureSpace.module_mix_eq, smul_neg, neg_add] }
instance : Sub (MixtureHom M V) where
  sub f g :=
    { toFun := fun x ↦ f x - g x
      map_mix' := fun x y α ↦ by
        rw [map_mix, map_mix]
        simp only [MixtureSpace.module_mix_eq, smul_sub]
        abel }
instance : SMul ℕ (MixtureHom M V) where
  smul n f :=
    { toFun := fun x ↦ n • f x
      map_mix' := fun x y α ↦ by
        rw [map_mix]
        simp only [MixtureSpace.module_mix_eq, smul_add, smul_comm n] }
instance : SMul ℤ (MixtureHom M V) where
  smul n f :=
    { toFun := fun x ↦ n • f x
      map_mix' := fun x y α ↦ by
        rw [map_mix]
        simp only [MixtureSpace.module_mix_eq, smul_add, smul_comm n] }
instance : SMul ℝ (MixtureHom M V) where
  smul c f :=
    { toFun := fun x ↦ c • f x
      map_mix' := fun x y α ↦ by
        rw [map_mix]
        simp only [MixtureSpace.module_mix_eq, smul_add, smul_comm c] }

@[simp, grind =] theorem add_apply (f g : MixtureHom M V) (x : M) : (f + g) x = f x + g x := rfl
@[simp, grind =] theorem neg_apply (f : MixtureHom M V) (x : M) : (-f) x = -f x := rfl
@[simp, grind =] theorem sub_apply (f g : MixtureHom M V) (x : M) : (f - g) x = f x - g x := rfl
@[simp, grind =] theorem smul_apply (c : ℝ) (f : MixtureHom M V) (x : M) :
    (c • f) x = c • f x := rfl

instance : AddCommGroup (MixtureHom M V) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℝ (MixtureHom M V) :=
  DFunLike.coe_injective.module ℝ
    { toFun := fun f x ↦ f x, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

end ModuleCodomain

end MixtureHom

/-- A mixture-preserving bijection between mixture spaces. -/
structure MixtureEquiv (M M' : Type*) [MixtureSpace M] [MixtureSpace M'] extends M ≃ M' where
  /-- Preservation of mixing. -/
  map_mix' : ∀ (x y : M) (α : unitInterval),
    toFun (MixtureSpace.mix x y α) = MixtureSpace.mix (toFun x) (toFun y) α

namespace MixtureEquiv

variable {M M' : Type*} [MixtureSpace M] [MixtureSpace M']

instance : EquivLike (MixtureEquiv M M') M M' where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁; cases e₂; congr; exact Equiv.coe_fn_injective h₁

@[ext]
theorem ext {e₁ e₂ : MixtureEquiv M M'} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =]
theorem map_mix (e : MixtureEquiv M M') (x y : M) (α : unitInterval) :
    e (MixtureSpace.mix x y α) = MixtureSpace.mix (e x) (e y) α :=
  e.map_mix' x y α

@[simp]
theorem apply_symm_apply (e : MixtureEquiv M M') (y : M') : e (e.symm y) = y :=
  e.right_inv y

@[simp]
theorem symm_apply_apply (e : MixtureEquiv M M') (x : M) : e.symm (e x) = x :=
  e.left_inv x

/-- Underlying `MixtureHom` of a `MixtureEquiv`. -/
def toMixtureHom (e : MixtureEquiv M M') : MixtureHom M M' where
  toFun := e
  map_mix' := e.map_mix'

/-- Inverse of a `MixtureEquiv`. -/
def symm (e : MixtureEquiv M M') : MixtureEquiv M' M where
  toEquiv := e.toEquiv.symm
  map_mix' y₁ y₂ α := by
    apply e.injective
    change e (e.toEquiv.symm (MixtureSpace.mix y₁ y₂ α)) =
      e (MixtureSpace.mix (e.toEquiv.symm y₁) (e.toEquiv.symm y₂) α)
    rw [e.map_mix]
    simp

end MixtureEquiv

/-- The open interval `(0, 1)` is a mixture space, yet it is not mixture-isomorphic to
`Convexity.StdSimplex ℝ Bool` (`\label{n:SB DMO}`). -/
theorem isEmpty_mixtureEquiv_Ioo_stdSimplexBool :
    IsEmpty (MixtureEquiv (Set.Ioo (0 : ℝ) 1) (Convexity.StdSimplex ℝ Bool)) := by
  refine ⟨fun e ↦ ?_⟩
  let x : Set.Ioo (0 : ℝ) 1 := e.symm (Convexity.StdSimplex.single true)
  let δ : ℝ := min x.1 (1 - x.1) / 2
  have hδ_pos : 0 < δ := by
    have hx0 : 0 < x.1 := x.2.1
    have hx1 : 0 < 1 - x.1 := sub_pos.mpr x.2.2
    positivity
  have hδ_le1 : δ ≤ x.1 / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hδ_le2 : δ ≤ (1 - x.1) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  let a : Set.Ioo (0 : ℝ) 1 := ⟨x.1 - δ, by linarith [x.2.1], by linarith [x.2.2]⟩
  let b : Set.Ioo (0 : ℝ) 1 := ⟨x.1 + δ, by linarith [x.2.1], by linarith [x.2.2]⟩
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hmix : MixtureSpace.mix a b half = x := by
    ext
    change (1 / 2 : ℝ) * (x.1 - δ) + (1 - (1 / 2 : ℝ)) * (x.1 + δ) = x.1
    ring
  have he_mix : MixtureSpace.mix (e a) (e b) half = Convexity.StdSimplex.single true := by
    calc MixtureSpace.mix (e a) (e b) half
        = e (MixtureSpace.mix a b half) := (e.map_mix a b half).symm
      _ = e x := by rw [hmix]
      _ = Convexity.StdSimplex.single true := e.apply_symm_apply _
  have hval : (1 / 2 : ℝ) * (e a).weights true + (1 / 2 : ℝ) * (e b).weights true = 1 := by
    have h1 := congrArg (fun p : Convexity.StdSimplex ℝ Bool ↦ p.weights true) he_mix
    rw [MixtureSpace.stdSimplex_mix_apply] at h1
    simp only [Convexity.StdSimplex.weights_single, Finsupp.single_eq_same] at h1
    norm_num [half] at h1
    linarith
  have hsum_a : (e a).weights true + (e a).weights false = 1 := by
    have hs := (e a).total_of_fintype
    rwa [Fintype.sum_bool] at hs
  have hsum_b : (e b).weights true + (e b).weights false = 1 := by
    have hs := (e b).total_of_fintype
    rwa [Fintype.sum_bool] at hs
  have ha_le : (e a).weights true ≤ 1 := by linarith [(e a).weights_nonneg false]
  have hb_le : (e b).weights true ≤ 1 := by linarith [(e b).weights_nonneg false]
  have ha_true : (e a).weights true = 1 := by linarith
  have ha_false : (e a).weights false = 0 := by linarith
  have hea_eq : e a = Convexity.StdSimplex.single true := by
    ext c
    cases c <;> simp [ha_true, ha_false]
  have hax : a = x := e.injective (hea_eq.trans (e.apply_symm_apply _).symm)
  have hval_ax : x.1 - δ = x.1 := congrArg Subtype.val hax
  linarith

end Papers.arxiv_2102_06898
