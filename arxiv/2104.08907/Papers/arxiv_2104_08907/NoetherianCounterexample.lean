module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surdive Atamewoue Tsafack, Arnaud Fobasso
   Tchinda, Yuming Feng, Selestin Ndjeya, "A non commutative generalization BL-rings",
   arXiv:2104.08907v1, https://arxiv.org/abs/2104.08907v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Artinian.Module
public import Papers.arxiv_2104_08907.MatrixQuotient
public import Papers.arxiv_2104_08907.WeylOreSubring

/-!
# Noncommutative Noetherian Multiplication-Ring Counterexample to Example 3.11(1)

This module constructs the counterexample documenting why Example 3.11(1) of Tsafack, Tchinda,
Feng, and Ndjeya, *A non commutative generalization BL-rings* (`arXiv:2104.08907`, line 281),
requires commutativity of the Noetherian multiplication ring `R`:

1. Using the noncommutative left and right Noetherian subring `ratSubringWeyl = ℚ + weylOreRing * X`
   from `Papers.arxiv_2104_08907.WeylOreSubring`, the fiber product
   `noethMultFiberRing = {(a, b) ∈ ratSubringWeyl × ratSubringWeyl |
     ratConstProj a = ratConstProj b}`
   over `ℚ` is a noncommutative, left and right Noetherian unital multiplication ring
   (`noethMultFiberRing_not_comm`, `isNoetherianRing_noethMultFiberRing`,
   `isNoetherianRing_op_noethMultFiberRing`, `isMultiplicationRing_noethMultFiberRing`) with five
   two-sided ideals `{⊥, fiberIdealL, fiberIdealR, fiberIdealL ⊔ fiberIdealR, ⊤}` that fails
   `PBLR-2`
   (`impL fiberIdealL fiberIdealR ⊔ impL fiberIdealR fiberIdealL = fiberIdealL ⊔ fiberIdealR ≠ ⊤`).
2. For every nonempty finite index type `n` with `[DecidableEq n]`, `Matrix n n noethMultFiberRing`
   is a noncommutative, left and right Noetherian unital multiplication ring that is not a pseudo
   BL-ring (`counterexample_example_3_11_noncomm_noetherian_multiplication`).

## Main declarations

- `Papers.arxiv_2104_08907.noethMultFiberRing`.
- `Papers.arxiv_2104_08907.noethMultFiberRing_not_comm`.
- `Papers.arxiv_2104_08907.isNoetherianRing_noethMultFiberRing`,
  `Papers.arxiv_2104_08907.isNoetherianRing_op_noethMultFiberRing`.
- `Papers.arxiv_2104_08907.isMultiplicationRing_noethMultFiberRing`.
- `Papers.arxiv_2104_08907.counterexample_example_3_11_noncomm_noetherian_multiplication`.

## Source correspondence

- `A_Non_Commutative_generalization_BL-ring.tex`
  (`arXiv:2104.08907`), Example 3.11(1) (line 281):
  `counterexample_example_3_11_noncomm_noetherian_multiplication`.

## Formalization Notes

See `README.md` (`## Formalization Notes`) for full documentation.
-/

@[expose] public section

namespace Papers.arxiv_2104_08907

noncomputable section NoethMultFiberRingSection

open TauCeti TauCeti.OreExtension

/-- Fiber product `{(a, b) ∈ ratSubringWeyl × ratSubringWeyl | ratConstProj a = ratConstProj b}`
over `ℚ`. -/
def noethMultFiberRing : Subring (ratSubringWeyl × ratSubringWeyl) where
  carrier := {p | ratConstProj p.1 = ratConstProj p.2}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq] at ha hb ⊢
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, ha, hb]
  zero_mem' := rfl
  add_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq] at ha hb ⊢
    simp only [Prod.fst_add, Prod.snd_add, map_add, ha, hb]
  neg_mem' {a} ha := by
    rw [Set.mem_ofPred_eq] at ha ⊢
    simp only [Prod.fst_neg, Prod.snd_neg, map_neg, ha]

private lemma mem_noethMultFiberRing_iff (p : ratSubringWeyl × ratSubringWeyl) :
    p ∈ noethMultFiberRing ↔ ratConstProj p.1 = ratConstProj p.2 :=
  Iff.rfl

private lemma noethMultFiberRing_ext {a b : noethMultFiberRing}
    (h1 : a.1.1 = b.1.1) (h2 : a.1.2 = b.1.2) : a = b :=
  Subtype.ext (Prod.ext h1 h2)

private lemma fst_zero_mem_fiber {a : ratSubringWeyl} (ha : a ∈ ratMaxIdeal) :
    ((a, 0) : ratSubringWeyl × ratSubringWeyl) ∈ noethMultFiberRing := by
  rw [mem_noethMultFiberRing_iff, (mem_ratMaxIdeal_iff a).mp ha, map_zero]

private lemma zero_snd_mem_fiber {b : ratSubringWeyl} (hb : b ∈ ratMaxIdeal) :
    ((0, b) : ratSubringWeyl × ratSubringWeyl) ∈ noethMultFiberRing := by
  rw [mem_noethMultFiberRing_iff, map_zero, (mem_ratMaxIdeal_iff b).mp hb]

private def inlFiber {a : ratSubringWeyl} (ha : a ∈ ratMaxIdeal) : noethMultFiberRing :=
  ⟨(a, 0), fst_zero_mem_fiber ha⟩

private def inrFiber {b : ratSubringWeyl} (hb : b ∈ ratMaxIdeal) : noethMultFiberRing :=
  ⟨(0, b), zero_snd_mem_fiber hb⟩

private lemma inlFiber_add {x y : ratSubringWeyl} (hx : x ∈ ratMaxIdeal) (hy : y ∈ ratMaxIdeal) :
    inlFiber (ratMaxIdeal.add_mem hx hy) = inlFiber hx + inlFiber hy :=
  noethMultFiberRing_ext rfl (zero_add 0).symm

private lemma inlFiber_neg {x : ratSubringWeyl} (hx : x ∈ ratMaxIdeal) :
    inlFiber (ratMaxIdeal.neg_mem hx) = -inlFiber hx :=
  noethMultFiberRing_ext rfl neg_zero.symm

private lemma inrFiber_add {x y : ratSubringWeyl} (hx : x ∈ ratMaxIdeal) (hy : y ∈ ratMaxIdeal) :
    inrFiber (ratMaxIdeal.add_mem hx hy) = inrFiber hx + inrFiber hy :=
  noethMultFiberRing_ext (zero_add 0).symm rfl

private lemma inrFiber_neg {x : ratSubringWeyl} (hx : x ∈ ratMaxIdeal) :
    inrFiber (ratMaxIdeal.neg_mem hx) = -inrFiber hx :=
  noethMultFiberRing_ext neg_zero.symm rfl

private def fiberFst : noethMultFiberRing →+* ratSubringWeyl where
  toFun p := p.1.1
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private def fiberSnd : noethMultFiberRing →+* ratSubringWeyl where
  toFun p := p.1.2
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma fiberFst_surjective : Function.Surjective fiberFst := fun a ↦
  ⟨⟨(a, ⟨C (algebraMap ℚ _ (ratConstProj a)), C_rat_mem_ratSubringWeyl _⟩),
    by rw [mem_noethMultFiberRing_iff, ratConstProj_C_rat]⟩, rfl⟩

private lemma fiberSnd_surjective : Function.Surjective fiberSnd := fun b ↦
  ⟨⟨(⟨C (algebraMap ℚ _ (ratConstProj b)), C_rat_mem_ratSubringWeyl _⟩, b),
    by rw [mem_noethMultFiberRing_iff, ratConstProj_C_rat]⟩, rfl⟩

/-- `noethMultFiberRing` is noncommutative. -/
theorem noethMultFiberRing_not_comm : ∃ a b : noethMultFiberRing, a * b ≠ b * a := by
  let a₁ : ratSubringWeyl := ⟨X, X_mem_ratSubringWeyl⟩
  let b₁ : ratSubringWeyl := ⟨C RatFunc.X * X, mul_X_mem_ratSubringWeyl (C RatFunc.X)⟩
  have haM : a₁ ∈ ratMaxIdeal := X_mem_ratMaxIdeal
  have hbM : b₁ ∈ ratMaxIdeal := by
    rw [mem_ratMaxIdeal_iff, ratConstProj_eq_zero_iff]; exact coeff_mul_X_zero _ _
  refine ⟨inlFiber haM, inlFiber hbM, fun h ↦ ?_⟩
  have heq1 : a₁ * b₁ = b₁ * a₁ := congrArg (fun p : noethMultFiberRing ↦ p.1.1) h
  have heq : (X : weylOreRing) * (C RatFunc.X * X) = (C RatFunc.X * X) * X :=
    congrArg Subtype.val heq1
  have hXt : (X : weylOreRing) * C RatFunc.X = C RatFunc.X * X + 1 := by
    rw [X_mul_C, AlgHom.id_apply, weylDiffRat_X, C_one]
  have hX_ne : (X : weylOreRing) ≠ 0 := fun h0 ↦ by
    have := congrArg (fun p : weylOreRing ↦ coeff p 1) h0
    simp at this
  exact hX_ne <| by
    calc
      (X : weylOreRing) = (C RatFunc.X * X + 1) * X - (C RatFunc.X * X) * X := by
        rw [add_mul, one_mul, add_sub_cancel_left]
      _ = X * (C RatFunc.X * X) - (C RatFunc.X * X) * X := by rw [← mul_assoc, hXt]
      _ = 0 := sub_eq_zero.mpr heq

private lemma ideal_fg_of_subring_pair (I : Ideal noethMultFiberRing)
    (h1 : IsNoetherianRing ratSubringWeyl) : I.FG := by
  classical
  let _ := h1
  let I₁ : Ideal ratSubringWeyl :=
    { carrier := {a : ratSubringWeyl | ∃ p ∈ I, fiberFst p = a}
      zero_mem' := ⟨0, I.zero_mem, map_zero _⟩
      add_mem' := by
        rintro _ _ ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, rfl⟩
        exact ⟨p₁ + p₂, I.add_mem hp₁ hp₂, map_add _ _ _⟩
      smul_mem' := by
        rintro r _ ⟨p, hp, rfl⟩
        obtain ⟨s, rfl⟩ := fiberFst_surjective r
        exact ⟨s * p, I.smul_mem s hp, map_mul _ _ _⟩ }
  let I₂ : Ideal ratSubringWeyl :=
    { carrier := {b : ratSubringWeyl | ∃ p ∈ I, fiberFst p = 0 ∧ fiberSnd p = b}
      zero_mem' := ⟨0, I.zero_mem, map_zero _, map_zero _⟩
      add_mem' := by
        rintro _ _ ⟨p₁, hp₁, h1₁, rfl⟩ ⟨p₂, hp₂, h1₂, rfl⟩
        exact ⟨p₁ + p₂, I.add_mem hp₁ hp₂, by rw [map_add, h1₁, h1₂, add_zero], map_add _ _ _⟩
      smul_mem' := by
        rintro r _ ⟨p, hp, h1p, rfl⟩
        obtain ⟨s, rfl⟩ := fiberSnd_surjective r
        exact ⟨s * p, I.smul_mem s hp, by rw [map_mul, h1p, mul_zero], map_mul _ _ _⟩ }
  obtain ⟨t₁, ht₁⟩ := IsNoetherian.noetherian I₁
  obtain ⟨t₂, ht₂⟩ := IsNoetherian.noetherian I₂
  let lift₁ : ratSubringWeyl → noethMultFiberRing := fun a ↦
    if ha : a ∈ I₁ then ha.choose else 0
  let lift₂ : ratSubringWeyl → noethMultFiberRing := fun b ↦
    if hb : b ∈ I₂ then hb.choose else 0
  have h₁_mem : ∀ a ∈ t₁, lift₁ a ∈ I := fun a ha ↦ by
    have haI : a ∈ I₁ := ht₁ ▸ Ideal.subset_span ha
    simp only [lift₁, haI, ↓reduceDIte]
    exact haI.choose_spec.1
  have h₁_val : ∀ a ∈ t₁, fiberFst (lift₁ a) = a := fun a ha ↦ by
    have haI : a ∈ I₁ := ht₁ ▸ Ideal.subset_span ha
    simp only [lift₁, haI, ↓reduceDIte]
    exact haI.choose_spec.2
  have h₂_mem : ∀ b ∈ t₂, lift₂ b ∈ I := fun b hb ↦ by
    have hbI : b ∈ I₂ := ht₂ ▸ Ideal.subset_span hb
    simp only [lift₂, hbI, ↓reduceDIte]
    exact hbI.choose_spec.1
  have h₂_fst : ∀ b ∈ t₂, fiberFst (lift₂ b) = 0 := fun b hb ↦ by
    have hbI : b ∈ I₂ := ht₂ ▸ Ideal.subset_span hb
    simp only [lift₂, hbI, ↓reduceDIte]
    exact hbI.choose_spec.2.1
  have h₂_snd : ∀ b ∈ t₂, fiberSnd (lift₂ b) = b := fun b hb ↦ by
    have hbI : b ∈ I₂ := ht₂ ▸ Ideal.subset_span hb
    simp only [lift₂, hbI, ↓reduceDIte]
    exact hbI.choose_spec.2.2
  refine ⟨t₁.image lift₁ ∪ t₂.image lift₂, le_antisymm (Submodule.span_le.mpr ?_) fun p hp ↦ ?_⟩
  · intro x hx
    rw [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image,
      Finset.mem_coe, Finset.mem_image] at hx
    rcases hx with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact h₁_mem a ha
    · exact h₂_mem b hb
  · have hp₁ : fiberFst p ∈ Submodule.span ratSubringWeyl (t₁ : Set ratSubringWeyl) := by
      rw [ht₁]; exact ⟨p, hp, rfl⟩
    have hspan₁ : ∀ a ∈ Submodule.span ratSubringWeyl (t₁ : Set ratSubringWeyl),
        ∃ q ∈ Ideal.span (t₁.image lift₁ : Set noethMultFiberRing), fiberFst q = a := by
      intro a ha
      induction ha using Submodule.span_induction with
      | mem g hg =>
        exact ⟨lift₁ g, Submodule.subset_span (Finset.mem_coe.mp
          (Finset.mem_image_of_mem lift₁ (Finset.mem_coe.mp hg))), h₁_val g hg⟩
      | zero => exact ⟨0, Submodule.zero_mem _, map_zero _⟩
      | add _ _ _ _ ha hb =>
        rcases ha with ⟨qa, hqa, hqa1⟩
        rcases hb with ⟨qb, hqb, hqb1⟩
        exact ⟨qa + qb, Submodule.add_mem _ hqa hqb, by rw [map_add, hqa1, hqb1]⟩
      | smul r g _ hg =>
        rcases hg with ⟨qg, hqg, hqg1⟩
        obtain ⟨s, rfl⟩ := fiberFst_surjective r
        exact ⟨s • qg, Submodule.smul_mem _ s hqg,
          by rw [smul_eq_mul, map_mul, hqg1, smul_eq_mul]⟩
    obtain ⟨q, hq_span, hq_fst⟩ := hspan₁ (fiberFst p) hp₁
    have hq_I : q ∈ I := (Submodule.span_le.mpr fun x hx ↦ by
      rw [Finset.mem_coe, Finset.mem_image] at hx
      rcases hx with ⟨a, ha, rfl⟩
      exact h₁_mem a ha) hq_span
    have hpq_I : p - q ∈ I := I.sub_mem hp hq_I
    have hpq_fst : fiberFst (p - q) = 0 := by rw [map_sub, hq_fst, sub_self]
    have hpq₂ : fiberSnd (p - q) ∈ Submodule.span ratSubringWeyl (t₂ : Set ratSubringWeyl) := by
      rw [ht₂]; exact ⟨p - q, hpq_I, hpq_fst, rfl⟩
    have hspan₂ : ∀ b ∈ Submodule.span ratSubringWeyl (t₂ : Set ratSubringWeyl),
        ∃ w ∈ Ideal.span (t₂.image lift₂ : Set noethMultFiberRing),
          fiberFst w = 0 ∧ fiberSnd w = b := by
      intro b hb
      induction hb using Submodule.span_induction with
      | mem g hg =>
        exact ⟨lift₂ g, Submodule.subset_span (Finset.mem_coe.mp
          (Finset.mem_image_of_mem lift₂ (Finset.mem_coe.mp hg))), h₂_fst g hg, h₂_snd g hg⟩
      | zero => exact ⟨0, Submodule.zero_mem _, map_zero _, map_zero _⟩
      | add _ _ _ _ ha hb =>
        rcases ha with ⟨wa, hwa, hwa1, hwa2⟩
        rcases hb with ⟨wb, hwb, hwb1, hwb2⟩
        exact ⟨wa + wb, Submodule.add_mem _ hwa hwb,
          by rw [map_add, hwa1, hwb1, add_zero], by rw [map_add, hwa2, hwb2]⟩
      | smul r g _ hg =>
        rcases hg with ⟨wg, hwg, hwg1, hwg2⟩
        obtain ⟨s, rfl⟩ := fiberSnd_surjective r
        exact ⟨s • wg, Submodule.smul_mem _ s hwg,
          by rw [smul_eq_mul, map_mul, hwg1, mul_zero],
          by rw [smul_eq_mul, map_mul, hwg2, smul_eq_mul]⟩
    obtain ⟨w, hw_span, hw_fst, hw_snd⟩ := hspan₂ (fiberSnd (p - q)) hpq₂
    have hpq_eq : p - q = w := noethMultFiberRing_ext
      (by have : fiberFst (p - q) = fiberFst w := hpq_fst.trans hw_fst.symm; exact this)
      hw_snd.symm
    have hsub₁ : Ideal.span (t₁.image lift₁ : Set noethMultFiberRing) ≤
        Submodule.span noethMultFiberRing ((t₁.image lift₁ ∪ t₂.image lift₂ : Finset _) : Set _) :=
      Submodule.span_mono (by simp)
    have hsub₂ : Ideal.span (t₂.image lift₂ : Set noethMultFiberRing) ≤
        Submodule.span noethMultFiberRing ((t₁.image lift₁ ∪ t₂.image lift₂ : Finset _) : Set _) :=
      Submodule.span_mono (by simp)
    have hp_eq : p = q + w := eq_add_of_sub_eq' hpq_eq
    rw [hp_eq]
    exact Submodule.add_mem _ (hsub₁ hq_span) (hsub₂ hw_span)

/-- `noethMultFiberRing` is left Noetherian. -/
theorem isNoetherianRing_noethMultFiberRing : IsNoetherianRing noethMultFiberRing :=
  isNoetherianRing_iff.mpr ⟨fun I ↦ ideal_fg_of_subring_pair I isNoetherianRing_ratSubringWeyl⟩

private lemma fiberFstOp_surjective : Function.Surjective fiberFst.op := fun r ↦ by
  obtain ⟨s, hs⟩ := fiberFst_surjective r.unop
  exact ⟨MulOpposite.op s, congrArg MulOpposite.op hs⟩

private lemma fiberSndOp_surjective : Function.Surjective fiberSnd.op := fun r ↦ by
  obtain ⟨s, hs⟩ := fiberSnd_surjective r.unop
  exact ⟨MulOpposite.op s, congrArg MulOpposite.op hs⟩

private lemma ideal_fg_of_op_subring_pair (I : Ideal noethMultFiberRingᵐᵒᵖ)
    (h1 : IsNoetherianRing ratSubringWeylᵐᵒᵖ) : I.FG := by
  classical
  let _ := h1
  let I₁ : Ideal ratSubringWeylᵐᵒᵖ :=
    { carrier := {a : ratSubringWeylᵐᵒᵖ | ∃ p ∈ I, fiberFst.op p = a}
      zero_mem' := ⟨0, I.zero_mem, map_zero _⟩
      add_mem' := by
        rintro _ _ ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, rfl⟩
        exact ⟨p₁ + p₂, I.add_mem hp₁ hp₂, map_add _ _ _⟩
      smul_mem' := by
        rintro r _ ⟨p, hp, rfl⟩
        obtain ⟨s, rfl⟩ := fiberFstOp_surjective r
        exact ⟨s * p, I.smul_mem s hp, map_mul _ _ _⟩ }
  let I₂ : Ideal ratSubringWeylᵐᵒᵖ :=
    { carrier := {b : ratSubringWeylᵐᵒᵖ | ∃ p ∈ I, fiberFst.op p = 0 ∧ fiberSnd.op p = b}
      zero_mem' := ⟨0, I.zero_mem, map_zero _, map_zero _⟩
      add_mem' := by
        rintro _ _ ⟨p₁, hp₁, h1₁, rfl⟩ ⟨p₂, hp₂, h1₂, rfl⟩
        exact ⟨p₁ + p₂, I.add_mem hp₁ hp₂, by rw [map_add, h1₁, h1₂, add_zero], map_add _ _ _⟩
      smul_mem' := by
        rintro r _ ⟨p, hp, h1p, rfl⟩
        obtain ⟨s, rfl⟩ := fiberSndOp_surjective r
        exact ⟨s * p, I.smul_mem s hp, by rw [map_mul, h1p, mul_zero], map_mul _ _ _⟩ }
  obtain ⟨t₁, ht₁⟩ := IsNoetherian.noetherian I₁
  obtain ⟨t₂, ht₂⟩ := IsNoetherian.noetherian I₂
  let lift₁ : ratSubringWeylᵐᵒᵖ → noethMultFiberRingᵐᵒᵖ := fun a ↦
    if ha : a ∈ I₁ then ha.choose else 0
  let lift₂ : ratSubringWeylᵐᵒᵖ → noethMultFiberRingᵐᵒᵖ := fun b ↦
    if hb : b ∈ I₂ then hb.choose else 0
  have h₁_mem : ∀ a ∈ t₁, lift₁ a ∈ I := fun a ha ↦ by
    have haI : a ∈ I₁ := ht₁ ▸ Ideal.subset_span ha
    simp only [lift₁, haI, ↓reduceDIte]
    exact haI.choose_spec.1
  have h₁_val : ∀ a ∈ t₁, fiberFst.op (lift₁ a) = a := fun a ha ↦ by
    have haI : a ∈ I₁ := ht₁ ▸ Ideal.subset_span ha
    simp only [lift₁, haI, ↓reduceDIte]
    exact haI.choose_spec.2
  have h₂_mem : ∀ b ∈ t₂, lift₂ b ∈ I := fun b hb ↦ by
    have hbI : b ∈ I₂ := ht₂ ▸ Ideal.subset_span hb
    simp only [lift₂, hbI, ↓reduceDIte]
    exact hbI.choose_spec.1
  have h₂_fst : ∀ b ∈ t₂, fiberFst.op (lift₂ b) = 0 := fun b hb ↦ by
    have hbI : b ∈ I₂ := ht₂ ▸ Ideal.subset_span hb
    simp only [lift₂, hbI, ↓reduceDIte]
    exact hbI.choose_spec.2.1
  have h₂_snd : ∀ b ∈ t₂, fiberSnd.op (lift₂ b) = b := fun b hb ↦ by
    have hbI : b ∈ I₂ := ht₂ ▸ Ideal.subset_span hb
    simp only [lift₂, hbI, ↓reduceDIte]
    exact hbI.choose_spec.2.2
  refine ⟨t₁.image lift₁ ∪ t₂.image lift₂, le_antisymm (Submodule.span_le.mpr ?_) fun p hp ↦ ?_⟩
  · intro x hx
    rw [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image,
      Finset.mem_coe, Finset.mem_image] at hx
    rcases hx with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact h₁_mem a ha
    · exact h₂_mem b hb
  · have hp₁ : fiberFst.op p ∈ Submodule.span ratSubringWeylᵐᵒᵖ (t₁ : Set ratSubringWeylᵐᵒᵖ) := by
      rw [ht₁]; exact ⟨p, hp, rfl⟩
    have hspan₁ : ∀ a ∈ Submodule.span ratSubringWeylᵐᵒᵖ (t₁ : Set ratSubringWeylᵐᵒᵖ),
        ∃ q ∈ Ideal.span (t₁.image lift₁ : Set noethMultFiberRingᵐᵒᵖ), fiberFst.op q = a := by
      intro a ha
      induction ha using Submodule.span_induction with
      | mem g hg =>
        exact ⟨lift₁ g, Submodule.subset_span (Finset.mem_coe.mp
          (Finset.mem_image_of_mem lift₁ (Finset.mem_coe.mp hg))), h₁_val g hg⟩
      | zero => exact ⟨0, Submodule.zero_mem _, map_zero _⟩
      | add _ _ _ _ ha hb =>
        rcases ha with ⟨qa, hqa, hqa1⟩
        rcases hb with ⟨qb, hqb, hqb1⟩
        exact ⟨qa + qb, Submodule.add_mem _ hqa hqb, by rw [map_add, hqa1, hqb1]⟩
      | smul r g _ hg =>
        rcases hg with ⟨qg, hqg, hqg1⟩
        obtain ⟨s, rfl⟩ := fiberFstOp_surjective r
        exact ⟨s • qg, Submodule.smul_mem _ s hqg,
          by rw [smul_eq_mul, map_mul, hqg1, smul_eq_mul]⟩
    obtain ⟨q, hq_span, hq_fst⟩ := hspan₁ (fiberFst.op p) hp₁
    have hq_I : q ∈ I := (Submodule.span_le.mpr fun x hx ↦ by
      rw [Finset.mem_coe, Finset.mem_image] at hx
      rcases hx with ⟨a, ha, rfl⟩
      exact h₁_mem a ha) hq_span
    have hpq_I : p - q ∈ I := I.sub_mem hp hq_I
    have hpq_fst : fiberFst.op (p - q) = 0 := by rw [map_sub, hq_fst, sub_self]
    have hpq₂ : fiberSnd.op (p - q) ∈
        Submodule.span ratSubringWeylᵐᵒᵖ (t₂ : Set ratSubringWeylᵐᵒᵖ) := by
      rw [ht₂]; exact ⟨p - q, hpq_I, hpq_fst, rfl⟩
    have hspan₂ : ∀ b ∈ Submodule.span ratSubringWeylᵐᵒᵖ (t₂ : Set ratSubringWeylᵐᵒᵖ),
        ∃ w ∈ Ideal.span (t₂.image lift₂ : Set noethMultFiberRingᵐᵒᵖ),
          fiberFst.op w = 0 ∧ fiberSnd.op w = b := by
      intro b hb
      induction hb using Submodule.span_induction with
      | mem g hg =>
        exact ⟨lift₂ g, Submodule.subset_span (Finset.mem_coe.mp
          (Finset.mem_image_of_mem lift₂ (Finset.mem_coe.mp hg))), h₂_fst g hg, h₂_snd g hg⟩
      | zero => exact ⟨0, Submodule.zero_mem _, map_zero _, map_zero _⟩
      | add _ _ _ _ ha hb =>
        rcases ha with ⟨wa, hwa, hwa1, hwa2⟩
        rcases hb with ⟨wb, hwb, hwb1, hwb2⟩
        exact ⟨wa + wb, Submodule.add_mem _ hwa hwb,
          by rw [map_add, hwa1, hwb1, add_zero], by rw [map_add, hwa2, hwb2]⟩
      | smul r g _ hg =>
        rcases hg with ⟨wg, hwg, hwg1, hwg2⟩
        obtain ⟨s, rfl⟩ := fiberSndOp_surjective r
        exact ⟨s • wg, Submodule.smul_mem _ s hwg,
          by rw [smul_eq_mul, map_mul, hwg1, mul_zero],
          by rw [smul_eq_mul, map_mul, hwg2, smul_eq_mul]⟩
    obtain ⟨w, hw_span, hw_fst, hw_snd⟩ := hspan₂ (fiberSnd.op (p - q)) hpq₂
    have hfst_eq : (p - q).unop.1.1 = w.unop.1.1 :=
      congrArg MulOpposite.unop (hpq_fst.trans hw_fst.symm)
    have hsnd_eq : (p - q).unop.1.2 = w.unop.1.2 :=
      congrArg MulOpposite.unop hw_snd.symm
    have hpq_eq : p - q = w := MulOpposite.unop_injective (noethMultFiberRing_ext hfst_eq hsnd_eq)
    have hsub₁ : Ideal.span (t₁.image lift₁ : Set noethMultFiberRingᵐᵒᵖ) ≤
        Submodule.span noethMultFiberRingᵐᵒᵖ
          ((t₁.image lift₁ ∪ t₂.image lift₂ : Finset _) : Set _) :=
      Submodule.span_mono (by simp)
    have hsub₂ : Ideal.span (t₂.image lift₂ : Set noethMultFiberRingᵐᵒᵖ) ≤
        Submodule.span noethMultFiberRingᵐᵒᵖ
          ((t₁.image lift₁ ∪ t₂.image lift₂ : Finset _) : Set _) :=
      Submodule.span_mono (by simp)
    have hp_eq : p = q + w := eq_add_of_sub_eq' hpq_eq
    rw [hp_eq]
    exact Submodule.add_mem _ (hsub₁ hq_span) (hsub₂ hw_span)

/-- `noethMultFiberRing` is right Noetherian. -/
theorem isNoetherianRing_op_noethMultFiberRing : IsNoetherianRing noethMultFiberRingᵐᵒᵖ :=
  isNoetherianRing_iff.mpr
    ⟨fun I ↦ ideal_fg_of_op_subring_pair I isNoetherianRing_op_ratSubringWeyl⟩

private def fiberIdealL : TwoSidedIdeal noethMultFiberRing :=
  TwoSidedIdeal.mk' {p : noethMultFiberRing | p.1.1 ∈ ratMaxIdeal ∧ p.1.2 = 0}
    ⟨ratMaxIdeal.zero_mem, rfl⟩
    (fun ha hb ↦ ⟨ratMaxIdeal.add_mem ha.1 hb.1, by simp [ha.2, hb.2]⟩)
    (fun ha ↦ ⟨ratMaxIdeal.neg_mem ha.1, by simp [ha.2]⟩)
    (fun ha ↦ ⟨ratMaxIdeal.mul_mem_left _ _ ha.1, by simp [ha.2]⟩)
    (fun ha ↦ ⟨ratMaxIdeal.mul_mem_right _ _ ha.1, by simp [ha.2]⟩)

private def fiberIdealR : TwoSidedIdeal noethMultFiberRing :=
  TwoSidedIdeal.mk' {p : noethMultFiberRing | p.1.1 = 0 ∧ p.1.2 ∈ ratMaxIdeal}
    ⟨rfl, ratMaxIdeal.zero_mem⟩
    (fun ha hb ↦ ⟨by simp [ha.1, hb.1], ratMaxIdeal.add_mem ha.2 hb.2⟩)
    (fun ha ↦ ⟨by simp [ha.1], ratMaxIdeal.neg_mem ha.2⟩)
    (fun ha ↦ ⟨by simp [ha.1], ratMaxIdeal.mul_mem_left _ _ ha.2⟩)
    (fun ha ↦ ⟨by simp [ha.1], ratMaxIdeal.mul_mem_right _ _ ha.2⟩)

private lemma mem_fiberIdealL_iff (p : noethMultFiberRing) :
    p ∈ fiberIdealL ↔ p.1.1 ∈ ratMaxIdeal ∧ p.1.2 = 0 :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ p

private lemma mem_fiberIdealR_iff (p : noethMultFiberRing) :
    p ∈ fiberIdealR ↔ p.1.1 = 0 ∧ p.1.2 ∈ ratMaxIdeal :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ p

private def fstIdealPreimage (J : TwoSidedIdeal noethMultFiberRing) :
    TwoSidedIdeal ratSubringWeyl :=
  TwoSidedIdeal.mk' {x : ratSubringWeyl | ∃ hx : x ∈ ratMaxIdeal, inlFiber hx ∈ J}
    ⟨ratMaxIdeal.zero_mem, J.zero_mem⟩
    (fun ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ ↦
      ⟨ratMaxIdeal.add_mem hx1 hy1, (inlFiber_add hx1 hy1).symm ▸ J.add_mem hx2 hy2⟩)
    (fun ⟨hx1, hx2⟩ ↦ ⟨ratMaxIdeal.neg_mem hx1, (inlFiber_neg hx1).symm ▸ J.neg_mem hx2⟩)
    (fun {r x} ⟨hx1, hx2⟩ ↦ by
      refine ⟨ratMaxIdeal.mul_mem_left r x hx1, ?_⟩
      obtain ⟨s, hr⟩ := fiberFst_surjective r
      have heq : s * inlFiber hx1 = inlFiber (ratMaxIdeal.mul_mem_left r x hx1) :=
        noethMultFiberRing_ext (by rw [← hr]; rfl) (mul_zero _)
      exact heq ▸ J.mul_mem_left s _ hx2)
    (fun {x r} ⟨hx1, hx2⟩ ↦ by
      refine ⟨ratMaxIdeal.mul_mem_right x r hx1, ?_⟩
      obtain ⟨s, hr⟩ := fiberFst_surjective r
      have heq : inlFiber hx1 * s = inlFiber (ratMaxIdeal.mul_mem_right x r hx1) :=
        noethMultFiberRing_ext (by rw [← hr]; rfl) (zero_mul _)
      exact heq ▸ J.mul_mem_right _ s hx2)

private lemma mem_fstIdealPreimage_iff {J : TwoSidedIdeal noethMultFiberRing} (x : ratSubringWeyl) :
    x ∈ fstIdealPreimage J ↔ ∃ hx : x ∈ ratMaxIdeal, inlFiber hx ∈ J :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x

private def sndIdealPreimage (J : TwoSidedIdeal noethMultFiberRing) :
    TwoSidedIdeal ratSubringWeyl :=
  TwoSidedIdeal.mk' {y : ratSubringWeyl | ∃ hy : y ∈ ratMaxIdeal, inrFiber hy ∈ J}
    ⟨ratMaxIdeal.zero_mem, J.zero_mem⟩
    (fun ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ ↦
      ⟨ratMaxIdeal.add_mem hx1 hy1, (inrFiber_add hx1 hy1).symm ▸ J.add_mem hx2 hy2⟩)
    (fun ⟨hx1, hx2⟩ ↦ ⟨ratMaxIdeal.neg_mem hx1, (inrFiber_neg hx1).symm ▸ J.neg_mem hx2⟩)
    (fun {r x} ⟨hx1, hx2⟩ ↦ by
      refine ⟨ratMaxIdeal.mul_mem_left r x hx1, ?_⟩
      obtain ⟨s, hr⟩ := fiberSnd_surjective r
      have heq : s * inrFiber hx1 = inrFiber (ratMaxIdeal.mul_mem_left r x hx1) :=
        noethMultFiberRing_ext (mul_zero _) (by rw [← hr]; rfl)
      exact heq ▸ J.mul_mem_left s _ hx2)
    (fun {x r} ⟨hx1, hx2⟩ ↦ by
      refine ⟨ratMaxIdeal.mul_mem_right x r hx1, ?_⟩
      obtain ⟨s, hr⟩ := fiberSnd_surjective r
      have heq : inrFiber hx1 * s = inrFiber (ratMaxIdeal.mul_mem_right x r hx1) :=
        noethMultFiberRing_ext (zero_mul _) (by rw [← hr]; rfl)
      exact heq ▸ J.mul_mem_right _ s hx2)

private lemma mem_sndIdealPreimage_iff {J : TwoSidedIdeal noethMultFiberRing} (y : ratSubringWeyl) :
    y ∈ sndIdealPreimage J ↔ ∃ hy : y ∈ ratMaxIdeal, inrFiber hy ∈ J :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ y

private lemma fiberIdealL_le_of_exists_fst {I : TwoSidedIdeal noethMultFiberRing}
    {a : ratSubringWeyl} (ha0 : a ≠ 0) (haM : a ∈ ratMaxIdeal) (hmem : inlFiber haM ∈ I) :
    fiberIdealL ≤ I := by
  have hK_ne : fstIdealPreimage I ≠ ⊥ := fun hbot ↦ ha0 <| by
    have hmemK : a ∈ fstIdealPreimage I := (mem_fstIdealPreimage_iff a).mpr ⟨haM, hmem⟩
    rwa [hbot, TwoSidedIdeal.mem_bot] at hmemK
  have hKM : ratMaxIdeal ≤ fstIdealPreimage I := ratMaxIdeal_le_of_ne_bot hK_ne
  intro p hp
  rw [mem_fiberIdealL_iff] at hp
  have hpK := (mem_fstIdealPreimage_iff p.1.1).mp (hKM hp.1)
  have hp_eq : p = inlFiber hpK.1 := noethMultFiberRing_ext rfl hp.2
  exact hp_eq ▸ hpK.2

private lemma fiberIdealR_le_of_exists_snd {I : TwoSidedIdeal noethMultFiberRing}
    {b : ratSubringWeyl} (hb0 : b ≠ 0) (hbM : b ∈ ratMaxIdeal) (hmem : inrFiber hbM ∈ I) :
    fiberIdealR ≤ I := by
  have hK_ne : sndIdealPreimage I ≠ ⊥ := fun hbot ↦ hb0 <| by
    have hmemK : b ∈ sndIdealPreimage I := (mem_sndIdealPreimage_iff b).mpr ⟨hbM, hmem⟩
    rwa [hbot, TwoSidedIdeal.mem_bot] at hmemK
  have hKM : ratMaxIdeal ≤ sndIdealPreimage I := ratMaxIdeal_le_of_ne_bot hK_ne
  intro p hp
  rw [mem_fiberIdealR_iff] at hp
  have hpK := (mem_sndIdealPreimage_iff p.1.2).mp (hKM hp.2)
  have hp_eq : p = inrFiber hpK.1 := noethMultFiberRing_ext hp.1 rfl
  exact hp_eq ▸ hpK.2

private lemma fiber_ideal_classification (I : TwoSidedIdeal noethMultFiberRing) :
    I = ⊥ ∨ I = fiberIdealL ∨ I = fiberIdealR ∨ I = fiberIdealL ⊔ fiberIdealR ∨ I = ⊤ := by
  let xR : ratSubringWeyl := ⟨X, X_mem_ratSubringWeyl⟩
  have hxR_ne : xR ≠ 0 := fun h0 ↦ by
    have := congrArg (fun p : weylOreRing ↦ coeff p 1) (congrArg Subtype.val h0)
    simp [xR] at this
  have hxR1_ne : xR.1 ≠ 0 := fun h0 ↦ hxR_ne (Subtype.ext h0)
  let xL : noethMultFiberRing := inlFiber X_mem_ratMaxIdeal
  let xR' : noethMultFiberRing := inrFiber X_mem_ratMaxIdeal
  by_cases htop : ∃ p ∈ I, p.1.1 ∉ ratMaxIdeal
  · right; right; right; right
    have hmap_top : I.map fiberFst = ⊤ :=
      (ratSubringWeyl_ideal_trichotomy (I.map fiberFst)).elim
        (fun hbot ↦ by
          rcases htop with ⟨p, hpI, hpM⟩
          have : fiberFst p ∈ (⊥ : TwoSidedIdeal ratSubringWeyl) :=
            hbot ▸ (TwoSidedIdeal.mem_map_iff_of_surjective fiberFst
              fiberFst_surjective).mpr ⟨p, hpI, rfl⟩
          rw [TwoSidedIdeal.mem_bot] at this
          exact False.elim (hpM (by rw [show p.1.1 = 0 from this]; exact ratMaxIdeal.zero_mem)))
        (fun h ↦ h.elim
          (fun hM ↦ by
            rcases htop with ⟨p, hpI, hpM⟩
            exact False.elim (hpM (hM ▸ (TwoSidedIdeal.mem_map_iff_of_surjective fiberFst
              fiberFst_surjective).mpr ⟨p, hpI, rfl⟩)))
          id)
    have h1_map : (1 : ratSubringWeyl) ∈ I.map fiberFst := hmap_top ▸ TwoSidedIdeal.mem_top _
    obtain ⟨p, hpI, hp1⟩ :=
      (TwoSidedIdeal.mem_map_iff_of_surjective fiberFst fiberFst_surjective).mp h1_map
    have hp1' : p.1.1 = 1 := hp1
    have hp2_M : 1 - p.1.2 ∈ ratMaxIdeal := by
      rw [mem_ratMaxIdeal_iff, map_sub, map_one, ← p.2, hp1', map_one, sub_self]
    have hp2_ne : p.1.2 ≠ 0 := fun h0 ↦ by
      have hproj := p.2
      change ratConstProj p.1.1 = ratConstProj p.1.2 at hproj
      rw [hp1', h0, map_one, map_zero] at hproj
      exact one_ne_zero hproj
    have hR_le : fiberIdealR ≤ I := by
      have hmul_mem : p * xR' ∈ I := I.mul_mem_right p xR' hpI
      have h2M : p.1.2 * xR ∈ ratMaxIdeal := ratMaxIdeal.mul_mem_left p.1.2 xR X_mem_ratMaxIdeal
      have hm_eq : p * xR' = inrFiber h2M := noethMultFiberRing_ext (mul_zero _) rfl
      have h2_mem : inrFiber h2M ∈ I := hm_eq ▸ hmul_mem
      have h2_ne : p.1.2 * xR ≠ 0 := fun h0 ↦ by
        rcases mul_eq_zero.mp (congrArg Subtype.val h0) with h2 | hx
        · exact hp2_ne (Subtype.ext h2)
        · exact hxR1_ne hx
      exact fiberIdealR_le_of_exists_snd h2_ne h2M h2_mem
    have h1_I : (1 : noethMultFiberRing) ∈ I := by
      let rem : noethMultFiberRing := inrFiber hp2_M
      have hrem_I : rem ∈ I := hR_le ((mem_fiberIdealR_iff rem).mpr ⟨rfl, hp2_M⟩)
      have h1_eq : (1 : noethMultFiberRing) = p + rem :=
        noethMultFiberRing_ext (by change (1 : ratSubringWeyl) = p.1.1 + 0; rw [hp1', add_zero])
          (by change (1 : ratSubringWeyl) = p.1.2 + (1 - p.1.2); exact (add_sub_cancel _ _).symm)
      exact h1_eq ▸ I.add_mem hpI hrem_I
    exact (TwoSidedIdeal.one_mem_iff I).mp h1_I
  · push Not at htop
    have hI_le : I ≤ fiberIdealL ⊔ fiberIdealR := fun p hpI ↦ by
      have hp1 : p.1.1 ∈ ratMaxIdeal := htop p hpI
      have hp2 : p.1.2 ∈ ratMaxIdeal := by
        rw [mem_ratMaxIdeal_iff, ← p.2]
        exact (mem_ratMaxIdeal_iff p.1.1).mp hp1
      have hp_eq : p = inlFiber hp1 + inrFiber hp2 :=
        noethMultFiberRing_ext (add_zero _).symm (zero_add _).symm
      rw [hp_eq]
      exact TwoSidedIdeal.add_mem _
        (TwoSidedIdeal.mem_sup_left ((mem_fiberIdealL_iff _).mpr ⟨hp1, rfl⟩))
        (TwoSidedIdeal.mem_sup_right ((mem_fiberIdealR_iff _).mpr ⟨rfl, hp2⟩))
    by_cases h1 : ∃ p ∈ I, p.1.1 ≠ 0
    · by_cases h2 : ∃ q ∈ I, q.1.2 ≠ 0
      · right; right; right; left
        rcases h1 with ⟨p, hpI, hp0⟩
        rcases h2 with ⟨q, hqI, hq0⟩
        have hL_le : fiberIdealL ≤ I := by
          have hpM := ratMaxIdeal.mul_mem_left xR p.1.1 (htop p hpI)
          refine fiberIdealL_le_of_exists_fst (fun h0 ↦ hp0 (Subtype.ext (mul_eq_zero.mp
            (congrArg Subtype.val h0) |>.resolve_left hxR1_ne))) hpM ?_
          have heq : xL * p = inlFiber hpM := noethMultFiberRing_ext rfl (zero_mul _)
          exact heq ▸ I.mul_mem_left xL p hpI
        have hR_le : fiberIdealR ≤ I := by
          have hq2M : q.1.2 ∈ ratMaxIdeal := by
            rw [mem_ratMaxIdeal_iff, ← q.2]; exact (mem_ratMaxIdeal_iff q.1.1).mp (htop q hqI)
          have hqM := ratMaxIdeal.mul_mem_left xR q.1.2 hq2M
          refine fiberIdealR_le_of_exists_snd (fun h0 ↦ hq0 (Subtype.ext (mul_eq_zero.mp
            (congrArg Subtype.val h0) |>.resolve_left hxR1_ne))) hqM ?_
          have heq : xR' * q = inrFiber hqM := noethMultFiberRing_ext (zero_mul _) rfl
          exact heq ▸ I.mul_mem_left xR' q hqI
        exact le_antisymm hI_le (sup_le hL_le hR_le)
      · right; left
        push Not at h2
        rcases h1 with ⟨p, hpI, hp0⟩
        have hp2_0 : p.1.2 = 0 := h2 p hpI
        have hL_le : fiberIdealL ≤ I := by
          refine fiberIdealL_le_of_exists_fst hp0 (htop p hpI) ?_
          have hp_eq : p = inlFiber (htop p hpI) := noethMultFiberRing_ext rfl hp2_0
          exact hp_eq ▸ hpI
        exact le_antisymm (fun q hqI ↦ (mem_fiberIdealL_iff q).mpr ⟨htop q hqI, h2 q hqI⟩) hL_le
    · push Not at h1
      by_cases h2 : ∃ q ∈ I, q.1.2 ≠ 0
      · right; right; left
        rcases h2 with ⟨q, hqI, hq0⟩
        have hq1_0 : q.1.1 = 0 := h1 q hqI
        have hqM : q.1.2 ∈ ratMaxIdeal := by
          rw [mem_ratMaxIdeal_iff, ← q.2]; exact (mem_ratMaxIdeal_iff q.1.1).mp (htop q hqI)
        have hR_le : fiberIdealR ≤ I := by
          refine fiberIdealR_le_of_exists_snd hq0 hqM ?_
          have hq_eq : q = inrFiber hqM := noethMultFiberRing_ext hq1_0 rfl
          exact hq_eq ▸ hqI
        refine le_antisymm (fun r hrI ↦ (mem_fiberIdealR_iff r).mpr ⟨h1 r hrI, ?_⟩) hR_le
        rw [mem_ratMaxIdeal_iff, ← r.2]; exact (mem_ratMaxIdeal_iff r.1.1).mp (htop r hrI)
      · left
        push Not at h2
        exact TwoSidedIdeal.ext fun p ↦ ⟨fun hpI ↦ (TwoSidedIdeal.mem_bot _).mpr <|
          noethMultFiberRing_ext (h1 p hpI) (h2 p hpI),
          fun hp0 ↦ (TwoSidedIdeal.mem_bot _).mp hp0 ▸ I.zero_mem⟩

private lemma fiberIdealL_mul_self : fiberIdealL * fiberIdealL = fiberIdealL := by
  refine le_antisymm TwoSidedIdeal.mul_le_left fun p hp ↦ ?_
  rw [mem_fiberIdealL_iff] at hp
  have hp_mem : p.1.1 ∈ ratMaxIdeal * ratMaxIdeal := ratMaxIdeal_mul_self.symm ▸ hp.1
  have hmul_le : ratMaxIdeal * ratMaxIdeal ≤ fstIdealPreimage (fiberIdealL * fiberIdealL) := by
    refine TwoSidedIdeal.mul_le.mpr fun a ha b hb ↦ ?_
    rw [mem_fstIdealPreimage_iff]
    refine ⟨ratMaxIdeal.mul_mem_left a b hb, ?_⟩
    have heq : inlFiber ha * inlFiber hb = inlFiber (ratMaxIdeal.mul_mem_left a b hb) :=
      noethMultFiberRing_ext rfl (mul_zero _)
    exact heq ▸ TwoSidedIdeal.mul_mem_mul ((mem_fiberIdealL_iff _).mpr ⟨ha, rfl⟩)
      ((mem_fiberIdealL_iff _).mpr ⟨hb, rfl⟩)
  have hpK := (mem_fstIdealPreimage_iff p.1.1).mp (hmul_le hp_mem)
  have hp_eq : p = inlFiber hpK.1 := noethMultFiberRing_ext rfl hp.2
  exact hp_eq ▸ hpK.2

private lemma fiberIdealR_mul_self : fiberIdealR * fiberIdealR = fiberIdealR := by
  refine le_antisymm TwoSidedIdeal.mul_le_left fun p hp ↦ ?_
  rw [mem_fiberIdealR_iff] at hp
  have hp_mem : p.1.2 ∈ ratMaxIdeal * ratMaxIdeal := ratMaxIdeal_mul_self.symm ▸ hp.2
  have hmul_le : ratMaxIdeal * ratMaxIdeal ≤ sndIdealPreimage (fiberIdealR * fiberIdealR) := by
    refine TwoSidedIdeal.mul_le.mpr fun a ha b hb ↦ ?_
    rw [mem_sndIdealPreimage_iff]
    refine ⟨ratMaxIdeal.mul_mem_left a b hb, ?_⟩
    have heq : inrFiber ha * inrFiber hb = inrFiber (ratMaxIdeal.mul_mem_left a b hb) :=
      noethMultFiberRing_ext (mul_zero _) rfl
    exact heq ▸ TwoSidedIdeal.mul_mem_mul ((mem_fiberIdealR_iff _).mpr ⟨rfl, ha⟩)
      ((mem_fiberIdealR_iff _).mpr ⟨rfl, hb⟩)
  have hpK := (mem_sndIdealPreimage_iff p.1.2).mp (hmul_le hp_mem)
  have hp_eq : p = inrFiber hpK.1 := noethMultFiberRing_ext hp.1 rfl
  exact hp_eq ▸ hpK.2

private lemma fiberIdealL_mul_fiberIdealR : fiberIdealL * fiberIdealR = ⊥ := by
  refine le_bot_iff.mp (TwoSidedIdeal.mul_le.mpr fun a ha b hb ↦ ?_)
  rw [mem_fiberIdealL_iff] at ha
  rw [mem_fiberIdealR_iff] at hb
  rw [TwoSidedIdeal.mem_bot]
  exact noethMultFiberRing_ext (by change a.1.1 * b.1.1 = 0; rw [hb.1, mul_zero])
    (by change a.1.2 * b.1.2 = 0; rw [ha.2, zero_mul])

private lemma fiberIdealR_mul_fiberIdealL : fiberIdealR * fiberIdealL = ⊥ := by
  refine le_bot_iff.mp (TwoSidedIdeal.mul_le.mpr fun a ha b hb ↦ ?_)
  rw [mem_fiberIdealR_iff] at ha
  rw [mem_fiberIdealL_iff] at hb
  rw [TwoSidedIdeal.mem_bot]
  exact noethMultFiberRing_ext (by change a.1.1 * b.1.1 = 0; rw [ha.1, zero_mul])
    (by change a.1.2 * b.1.2 = 0; rw [hb.2, mul_zero])

private lemma fiberIdealL_not_le_R : ¬ fiberIdealL ≤ fiberIdealR := fun h ↦ by
  let xL : noethMultFiberRing := inlFiber X_mem_ratMaxIdeal
  have hxL : xL ∈ fiberIdealL := (mem_fiberIdealL_iff xL).mpr ⟨X_mem_ratMaxIdeal, rfl⟩
  have hxR := (mem_fiberIdealR_iff xL).mp (h hxL)
  have hX_ne : (X : weylOreRing) ≠ 0 := fun h0 ↦ by
    have := congrArg (fun p : weylOreRing ↦ coeff p 1) h0
    simp at this
  exact hX_ne (congrArg Subtype.val hxR.1)

private lemma fiberIdealR_not_le_L : ¬ fiberIdealR ≤ fiberIdealL := fun h ↦ by
  let xR : noethMultFiberRing := inrFiber X_mem_ratMaxIdeal
  have hxR : xR ∈ fiberIdealR := (mem_fiberIdealR_iff xR).mpr ⟨rfl, X_mem_ratMaxIdeal⟩
  have hxL := (mem_fiberIdealL_iff xR).mp (h hxR)
  have hX_ne : (X : weylOreRing) ≠ 0 := fun h0 ↦ by
    have := congrArg (fun p : weylOreRing ↦ coeff p 1) h0
    simp at this
  exact hX_ne (congrArg Subtype.val hxL.2)

private lemma fiberIdealL_sup_R_ne_top : fiberIdealL ⊔ fiberIdealR ≠ ⊤ := fun htop ↦ by
  have h1 : (1 : noethMultFiberRing) ∈ fiberIdealL ⊔ fiberIdealR := htop ▸ TwoSidedIdeal.mem_top _
  rcases TwoSidedIdeal.mem_sup.mp h1 with ⟨a, ha, b, hb, hab⟩
  rw [mem_fiberIdealL_iff] at ha
  rw [mem_fiberIdealR_iff] at hb
  have h1_eq : (1 : ratSubringWeyl) = a.1.1 := by
    have h11 : (a + b).1.1 = (1 : noethMultFiberRing).1.1 :=
      congrArg (fun p : noethMultFiberRing ↦ p.1.1) hab
    change a.1.1 + b.1.1 = 1 at h11
    rw [hb.1, add_zero] at h11
    exact h11.symm
  have h1M : (1 : ratSubringWeyl) ∈ ratMaxIdeal := h1_eq ▸ ha.1
  rw [mem_ratMaxIdeal_iff, map_one] at h1M
  exact one_ne_zero h1M

/-- `noethMultFiberRing` is a multiplication ring (`IsMultiplicationRing`). -/
theorem isMultiplicationRing_noethMultFiberRing : IsMultiplicationRing noethMultFiberRing := by
  intro I J hIJ
  have hL12 : (fiberIdealL ⊔ fiberIdealR) * fiberIdealL = fiberIdealL := by
    rw [TwoSidedIdeal.sup_mul, fiberIdealL_mul_self, fiberIdealR_mul_fiberIdealL, sup_bot_eq]
  have h12L : fiberIdealL * (fiberIdealL ⊔ fiberIdealR) = fiberIdealL := by
    rw [TwoSidedIdeal.mul_sup, fiberIdealL_mul_self, fiberIdealL_mul_fiberIdealR, sup_bot_eq]
  have hR12 : (fiberIdealL ⊔ fiberIdealR) * fiberIdealR = fiberIdealR := by
    rw [TwoSidedIdeal.sup_mul, fiberIdealL_mul_fiberIdealR, fiberIdealR_mul_self, bot_sup_eq]
  have h12R : fiberIdealR * (fiberIdealL ⊔ fiberIdealR) = fiberIdealR := by
    rw [TwoSidedIdeal.mul_sup, fiberIdealR_mul_fiberIdealL, fiberIdealR_mul_self, bot_sup_eq]
  rcases fiber_ideal_classification I with rfl | rfl | rfl | rfl | rfl
  · exact ⟨⊥, ⊥, (TwoSidedIdeal.mul_bot J).symm, (TwoSidedIdeal.bot_mul J).symm⟩
  · rcases fiber_ideal_classification J with rfl | rfl | rfl | rfl | rfl
    · exfalso; exact fiberIdealL_not_le_R (hIJ.trans bot_le)
    · exact ⟨⊤, ⊤, (TwoSidedIdeal.mul_top _).symm, (TwoSidedIdeal.top_mul _).symm⟩
    · exfalso; exact fiberIdealL_not_le_R hIJ
    · exact ⟨fiberIdealL, fiberIdealL, hL12.symm, h12L.symm⟩
    · exact ⟨fiberIdealL, fiberIdealL, (TwoSidedIdeal.top_mul _).symm,
        (TwoSidedIdeal.mul_top _).symm⟩
  · rcases fiber_ideal_classification J with rfl | rfl | rfl | rfl | rfl
    · exfalso; exact fiberIdealR_not_le_L (hIJ.trans bot_le)
    · exfalso; exact fiberIdealR_not_le_L hIJ
    · exact ⟨⊤, ⊤, (TwoSidedIdeal.mul_top _).symm, (TwoSidedIdeal.top_mul _).symm⟩
    · exact ⟨fiberIdealR, fiberIdealR, hR12.symm, h12R.symm⟩
    · exact ⟨fiberIdealR, fiberIdealR, (TwoSidedIdeal.top_mul _).symm,
        (TwoSidedIdeal.mul_top _).symm⟩
  · rcases fiber_ideal_classification J with rfl | rfl | rfl | rfl | rfl
    · exfalso; exact fiberIdealL_not_le_R (le_sup_left.trans (hIJ.trans bot_le))
    · exfalso; exact fiberIdealR_not_le_L (le_sup_right.trans hIJ)
    · exfalso; exact fiberIdealL_not_le_R (le_sup_left.trans hIJ)
    · exact ⟨⊤, ⊤, (TwoSidedIdeal.mul_top _).symm, (TwoSidedIdeal.top_mul _).symm⟩
    · exact ⟨fiberIdealL ⊔ fiberIdealR, fiberIdealL ⊔ fiberIdealR, (TwoSidedIdeal.top_mul _).symm,
        (TwoSidedIdeal.mul_top _).symm⟩
  · have hJt : J = ⊤ := top_le_iff.mp hIJ
    subst hJt
    exact ⟨⊤, ⊤, (TwoSidedIdeal.top_mul ⊤).symm, (TwoSidedIdeal.top_mul ⊤).symm⟩

private lemma impL_fiberIdealL_R : impL fiberIdealL fiberIdealR = fiberIdealR := by
  have hmul : impL fiberIdealL fiberIdealR * fiberIdealL ≤ fiberIdealR :=
    (impL_mul_le_inf fiberIdealL fiberIdealR).trans inf_le_right
  have hR_le : fiberIdealR ≤ impL fiberIdealL fiberIdealR :=
    le_impL_iff.mpr (by rw [fiberIdealR_mul_fiberIdealL]; exact bot_le)
  rcases fiber_ideal_classification (impL fiberIdealL fiberIdealR) with
    heq | heq | heq | heq | heq
  · exfalso; exact fiberIdealR_not_le_L ((heq ▸ hR_le).trans bot_le)
  · exfalso; rw [heq, fiberIdealL_mul_self] at hmul; exact fiberIdealL_not_le_R hmul
  · exact heq
  · exfalso
    rw [heq, TwoSidedIdeal.sup_mul, fiberIdealL_mul_self, fiberIdealR_mul_fiberIdealL,
      sup_bot_eq] at hmul
    exact fiberIdealL_not_le_R hmul
  · exfalso; rw [heq, TwoSidedIdeal.top_mul] at hmul; exact fiberIdealL_not_le_R hmul

private lemma impL_fiberIdealR_L : impL fiberIdealR fiberIdealL = fiberIdealL := by
  have hmul : impL fiberIdealR fiberIdealL * fiberIdealR ≤ fiberIdealL :=
    (impL_mul_le_inf fiberIdealR fiberIdealL).trans inf_le_right
  have hL_le : fiberIdealL ≤ impL fiberIdealR fiberIdealL :=
    le_impL_iff.mpr (by rw [fiberIdealL_mul_fiberIdealR]; exact bot_le)
  rcases fiber_ideal_classification (impL fiberIdealR fiberIdealL) with
    heq | heq | heq | heq | heq
  · exfalso; exact fiberIdealL_not_le_R ((heq ▸ hL_le).trans bot_le)
  · exact heq
  · exfalso; rw [heq, fiberIdealR_mul_self] at hmul; exact fiberIdealR_not_le_L hmul
  · exfalso
    rw [heq, TwoSidedIdeal.sup_mul, fiberIdealL_mul_fiberIdealR, fiberIdealR_mul_self,
      bot_sup_eq] at hmul
    exact fiberIdealR_not_le_L hmul
  · exfalso; rw [heq, TwoSidedIdeal.top_mul] at hmul; exact fiberIdealR_not_le_L hmul

/-- Complete counterexample to noncommutative Example 3.11(1) (`arXiv:2104.08907`, line 281):
for every nonempty finite index type `n`, `Matrix n n noethMultFiberRing` is a noncommutative,
left and right Noetherian unital multiplication ring (`IsMultiplicationRing`) that fails
`PBLR-2` (`SatisfiesPBLR2`) and hence is not a pseudo BL-ring (`IsPseudoBLRing`). -/
theorem counterexample_example_3_11_noncomm_noetherian_multiplication
    (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n] :
    (∃ A B : Matrix n n noethMultFiberRing, A * B ≠ B * A) ∧
      IsNoetherianRing (Matrix n n noethMultFiberRing) ∧
      IsNoetherianRing (Matrix n n noethMultFiberRing)ᵐᵒᵖ ∧
      IsMultiplicationRing (Matrix n n noethMultFiberRing) ∧
      ¬ SatisfiesPBLR2 (Matrix n n noethMultFiberRing) ∧
      ¬ IsPseudoBLRing (Matrix n n noethMultFiberRing) := by
  have _ : IsNoetherianRing noethMultFiberRing := isNoetherianRing_noethMultFiberRing
  have _ : IsNoetherianRing noethMultFiberRingᵐᵒᵖ := isNoetherianRing_op_noethMultFiberRing
  have hnoethL : IsNoetherianRing (Matrix n n noethMultFiberRing) := inferInstance
  have hnoethR : IsNoetherianRing (Matrix n n noethMultFiberRing)ᵐᵒᵖ :=
    isNoetherianRing_of_ringEquiv (Matrix n n noethMultFiberRingᵐᵒᵖ) RingEquiv.mopMatrix
  have hpblr2_not : ¬ SatisfiesPBLR2 (Matrix n n noethMultFiberRing) := by
    intro hp2
    have htop' : impL (fiberIdealL.matrix n) (fiberIdealR.matrix n) ⊔
        impL (fiberIdealR.matrix n) (fiberIdealL.matrix n) = ⊤ :=
      (hp2 (fiberIdealL.matrix n) (fiberIdealR.matrix n)).1
    rw [← matrix_impL, ← matrix_impL, ← matrix_sup, impL_fiberIdealL_R, impL_fiberIdealR_L,
      sup_comm, ← TwoSidedIdeal.matrix_top n] at htop'
    have hinj := (TwoSidedIdeal.orderIsoMatrix (R := noethMultFiberRing) (n := n)).injective htop'
    exact fiberIdealL_sup_R_ne_top hinj
  refine ⟨?_, hnoethL, hnoethR, isMultiplicationRing_noethMultFiberRing.matrix, hpblr2_not,
    fun hpbl ↦ hpblr2_not hpbl.satisfiesPBLR2⟩
  obtain ⟨a, b, hab⟩ := noethMultFiberRing_not_comm
  let i₀ : n := Classical.arbitrary n
  refine ⟨Matrix.diagonal (fun _ ↦ a), Matrix.diagonal (fun _ ↦ b), fun h ↦ hab ?_⟩
  have h00 := congrArg (fun M : Matrix n n noethMultFiberRing ↦ M i₀ i₀) h
  simpa [Matrix.diagonal_mul_diagonal] using h00

end NoethMultFiberRingSection

end Papers.arxiv_2104_08907
