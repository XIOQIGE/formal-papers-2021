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

public import Mathlib.Data.Finsupp.Lex
public import Papers.arxiv_2102_06898.ArchimedeanFaces
public import Papers.arxiv_2102_06898.MixturePreorder
public import Papers.arxiv_2102_06898.MixtureSpace
import Mathlib.Data.Rat.Encodable

/-!
# Lexicographic Function-Space Mixture Preorder

This module formalizes the lexicographic mixture preorder on finitely supported real-valued
functions `S →₀ ℝ` (`LexFinsupp S`) from McCarthy, Mikkola, and Thomas (`arXiv:2102.06898v1`,
Section 3.1, Example `\ref{ex:LFS}` and accompanying remark):
1. Vector-space, `MixtureSpace.ofModule`, `IsModuleMixtureSpace`, and lexicographic
   `IsMixturePreorder` instances on `LexFinsupp S`.
2. Least differing coordinate `firstDiff`, weak-domination characterization
   (`firstDiff hgf ≤ firstDiff hkh`), unit basis vectors `basisVec`, and the order isomorphism
   `{c : ArchimedeanClass (LexFinsupp S) // c ≠ ⊤} ≃o S`.
3. Characterizations of `Ar` (`Subsingleton S`), `SD` (`IsEmpty S ∨ ∃ s₀, ∀ s, s₀ ≤ s`), and
   `CD` (countable coinitial subset of `S`), together with concrete witnesses on `ℕ` and `ℝ`.
4. Counterexample `not_isMixtureContinuous_fin_two` showing that mixture continuity `MC` fails
   in general (`Fin 2` with `x = basisVec 0`, `y = 0`, `z = basisVec 1`).

## Main declarations

* `LexFinsupp`, `LexFinsupp.instIsMixturePreorder`: lexicographic mixture preorder on `S →₀ ℝ`.
* `LexFinsupp.firstDiff`, `LexFinsupp.weaklyDominates_iff_firstDiff_le`,
  `LexFinsupp.strictArchimedeanClassOrderIso`: Example `\ref{ex:LFS}`.
* `LexFinsupp.isArchimedeanDom_iff`, `LexFinsupp.hasSingletonDomination_iff`,
  `LexFinsupp.hasCountableDomination_iff`: `Ar`/`SD`/`CD` characterizations.
* `LexFinsupp.hasSingletonDomination_nat`, `LexFinsupp.not_hasSingletonDomination_real`,
  `LexFinsupp.hasCountableDomination_real`: `ℕ` and `ℝ` instantiations.
* `LexFinsupp.not_isMixtureContinuous_fin_two`: failure of `MC` (`main.tex` line 1237).

## Source correspondence

* `main.tex`:
  * Section 3.1 (lines 1235–1249): `Example \ref{ex:LFS}` and accompanying `MC` remark.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_06898

open Set unitInterval

/-- Lexicographically ordered finitely supported functions `S →₀ ℝ` (`Example \ref{ex:LFS}`). -/
@[ext]
structure LexFinsupp (S : Type*) where
  /-- Underlying finitely supported function `S →₀ ℝ`. -/
  toFinsupp : S →₀ ℝ

namespace LexFinsupp

section Core

variable {S : Type*}

instance instFunLike : FunLike (LexFinsupp S) S ℝ where
  coe f := f.toFinsupp
  coe_injective f g h := by
    cases f
    cases g
    congr 1
    exact DFunLike.coe_injective h

instance instZero : Zero (LexFinsupp S) := ⟨⟨0⟩⟩
noncomputable instance instAdd : Add (LexFinsupp S) := ⟨fun f g ↦ ⟨f.toFinsupp + g.toFinsupp⟩⟩
noncomputable instance instNeg : Neg (LexFinsupp S) := ⟨fun f ↦ ⟨-f.toFinsupp⟩⟩
noncomputable instance instSub : Sub (LexFinsupp S) := ⟨fun f g ↦ ⟨f.toFinsupp - g.toFinsupp⟩⟩
noncomputable instance instSMulNat : SMul ℕ (LexFinsupp S) := ⟨fun n f ↦ ⟨n • f.toFinsupp⟩⟩
noncomputable instance instSMulInt : SMul ℤ (LexFinsupp S) := ⟨fun z f ↦ ⟨z • f.toFinsupp⟩⟩
noncomputable instance instSMulReal : SMul ℝ (LexFinsupp S) := ⟨fun c f ↦ ⟨c • f.toFinsupp⟩⟩

@[simp] theorem toFinsupp_zero : (0 : LexFinsupp S).toFinsupp = 0 := rfl
@[simp] theorem toFinsupp_add (f g : LexFinsupp S) :
    (f + g).toFinsupp = f.toFinsupp + g.toFinsupp := rfl
@[simp] theorem toFinsupp_neg (f : LexFinsupp S) : (-f).toFinsupp = -f.toFinsupp := rfl
@[simp] theorem toFinsupp_sub (f g : LexFinsupp S) :
    (f - g).toFinsupp = f.toFinsupp - g.toFinsupp := rfl
@[simp] theorem toFinsupp_smul (c : ℝ) (f : LexFinsupp S) :
    (c • f).toFinsupp = c • f.toFinsupp := rfl

@[simp] theorem mk_apply (f : S →₀ ℝ) (s : S) : (⟨f⟩ : LexFinsupp S) s = f s := rfl
@[simp] theorem zero_apply (s : S) : (0 : LexFinsupp S) s = 0 := rfl
@[simp] theorem add_apply (f g : LexFinsupp S) (s : S) : (f + g) s = f s + g s := rfl
@[simp] theorem neg_apply (f : LexFinsupp S) (s : S) : (-f) s = -f s := rfl
@[simp] theorem sub_apply (f g : LexFinsupp S) (s : S) : (f - g) s = f s - g s := rfl
@[simp] theorem smul_apply (c : ℝ) (f : LexFinsupp S) (s : S) : (c • f) s = c * f s := rfl

noncomputable instance instAddCommGroup : AddCommGroup (LexFinsupp S) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

noncomputable instance instModule : Module ℝ (LexFinsupp S) :=
  DFunLike.coe_injective.module ℝ
    { toFun := fun f s ↦ f s, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

noncomputable instance instMixtureSpace : MixtureSpace (LexFinsupp S) :=
  MixtureSpace.ofModule

instance instIsModuleMixtureSpace :
    MixtureSpace.IsModuleMixtureSpace (LexFinsupp S) :=
  MixtureSpace.isModuleMixtureSpace_ofModule (LexFinsupp S)

theorem mix_apply (x y : LexFinsupp S) (α : unitInterval) (s : S) :
    MixtureSpace.mix x y α s = (α : ℝ) * x s + (1 - (α : ℝ)) * y s := by
  rw [MixtureSpace.module_mix_eq]
  rfl

/-- Standard unit basis vector supported at `s` in `LexFinsupp S`. -/
noncomputable def basisVec (s : S) : LexFinsupp S := by
  classical
  exact ⟨Finsupp.single s (1 : ℝ)⟩

@[simp]
theorem basisVec_apply [DecidableEq S] (s t : S) :
    basisVec s t = if s = t then 1 else 0 := by
  classical
  change Finsupp.single s (1 : ℝ) t = if s = t then 1 else 0
  simp [Finsupp.single_apply]

@[instance_reducible]
instance instPreorder [LinearOrder S] : Preorder (LexFinsupp S) :=
  Preorder.lift (fun f : LexFinsupp S ↦ (toLex f.toFinsupp : Lex (S →₀ ℝ)))

theorem le_iff_toLex [LinearOrder S] {g f : LexFinsupp S} :
    g ≤ f ↔ (toLex g.toFinsupp : Lex (S →₀ ℝ)) ≤ toLex f.toFinsupp :=
  Iff.rfl

theorem lt_iff_toLex [LinearOrder S] {g f : LexFinsupp S} :
    g < f ↔ (toLex g.toFinsupp : Lex (S →₀ ℝ)) < toLex f.toFinsupp :=
  Iff.rfl

theorem lt_iff [LinearOrder S] {g f : LexFinsupp S} :
    g < f ↔ ∃ s : S, (∀ t < s, g t = f t) ∧ g s < f s :=
  lt_iff_toLex.trans Finsupp.Lex.lt_iff

theorem le_iff [LinearOrder S] {g f : LexFinsupp S} :
    g ≤ f ↔ g = f ∨ g < f := by
  rw [le_iff_toLex, lt_iff_toLex, le_iff_eq_or_lt]
  refine or_congr_left ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  cases g
  cases f
  congr 1

theorem zero_lt_iff_pos_smul [LinearOrder S] (u : S →₀ ℝ) {c : ℝ} (hc : 0 < c) :
    (toLex (0 : S →₀ ℝ) : Lex (S →₀ ℝ)) < toLex (c • u) ↔
      (toLex (0 : S →₀ ℝ) : Lex (S →₀ ℝ)) < toLex u := by
  rw [Finsupp.Lex.lt_iff, Finsupp.Lex.lt_iff]
  constructor
  · rintro ⟨s, hzero, hpos⟩
    refine ⟨s, fun t ht ↦ ?_, ?_⟩
    · have ht0 := hzero t ht
      change (0 : ℝ) = c * u t at ht0
      rcases mul_eq_zero.mp ht0.symm with hc0 | hut
      · exact absurd hc0 hc.ne'
      · exact hut.symm
    · change (0 : ℝ) < c * u s at hpos
      exact pos_of_mul_pos_right hpos hc.le
  · rintro ⟨s, hzero, hpos⟩
    refine ⟨s, fun t ht ↦ ?_, ?_⟩
    · change (0 : ℝ) = c * u t
      have ht0 := hzero t ht
      change (0 : ℝ) = u t at ht0
      rw [← ht0, mul_zero]
    · change (0 : ℝ) < c * u s
      exact mul_pos hc hpos

instance instIsMixturePreorder [LinearOrder S] : IsMixturePreorder (LexFinsupp S) where
  mix_le_mix_iff x y z α h0 _ := by
    have hα : (0 : ℝ) < α := h0
    have hiff : ∀ u v : S →₀ ℝ,
        (toLex u : Lex (S →₀ ℝ)) ≤ toLex v ↔
          u = v ∨ (toLex (0 : S →₀ ℝ) : Lex (S →₀ ℝ)) < toLex (v - u) := by
      intro u v
      rw [le_iff_eq_or_lt, Finsupp.Lex.lt_iff, Finsupp.Lex.lt_iff]
      refine or_congr ⟨congrArg ofLex, congrArg toLex⟩
        ⟨fun ⟨s, h1, h2⟩ ↦ ⟨s, fun t ht ↦ ?_, ?_⟩,
         fun ⟨s, h1, h2⟩ ↦ ⟨s, fun t ht ↦ ?_, ?_⟩⟩
      · have h1t : u t = v t := h1 t ht
        change (0 : ℝ) = v t - u t
        rw [h1t, sub_self]
      · exact sub_pos.mpr h2
      · have h1t : (0 : ℝ) = v t - u t := h1 t ht
        exact (sub_eq_zero.mp h1t.symm).symm
      · exact sub_pos.mp h2
    rw [le_iff_toLex, le_iff_toLex, hiff x.toFinsupp y.toFinsupp,
      hiff (MixtureSpace.mix x z α).toFinsupp (MixtureSpace.mix y z α).toFinsupp]
    have hmix_to : ∀ u v : LexFinsupp S,
        (MixtureSpace.mix u v α).toFinsupp =
          (α : ℝ) • u.toFinsupp + (1 - (α : ℝ)) • v.toFinsupp := fun u v ↦ by
      rw [MixtureSpace.module_mix_eq, toFinsupp_add, toFinsupp_smul, toFinsupp_smul]
    have hsub_eq : (MixtureSpace.mix y z α).toFinsupp - (MixtureSpace.mix x z α).toFinsupp =
        (α : ℝ) • (y.toFinsupp - x.toFinsupp) := by
      rw [hmix_to y z, hmix_to x z, smul_sub]
      abel
    rw [hsub_eq, zero_lt_iff_pos_smul _ hα]
    refine or_congr_left ⟨fun hxy ↦ ?_, fun hmix ↦ ?_⟩
    · cases x
      cases y
      simp only at hxy
      subst hxy
      rfl
    · have h1 : (α : ℝ) • (y.toFinsupp - x.toFinsupp) = 0 := by
        rw [← hsub_eq, hmix, sub_self]
      rw [smul_eq_zero] at h1
      rcases h1 with h0 | h0
      · exact False.elim (hα.ne' h0)
      · exact (sub_eq_zero.mp h0).symm

end Core

/-! ### Archimedean Structure and Domination Axioms (`Example \ref{ex:LFS}`) -/

section FirstDiff

variable {S : Type*} [LinearOrder S]

/-- The least coordinate `s(f, g) = min {s ∈ S | f(s) ≠ g(s)}` when `g < f` in `LexFinsupp S`. -/
noncomputable def firstDiff {f g : LexFinsupp S} (hgf : g < f) : S :=
  Classical.choose (lt_iff.mp hgf)

theorem firstDiff_spec {f g : LexFinsupp S} (hgf : g < f) :
    (∀ t < firstDiff hgf, g t = f t) ∧ g (firstDiff hgf) < f (firstDiff hgf) :=
  Classical.choose_spec (lt_iff.mp hgf)

theorem firstDiff_unique {f g : LexFinsupp S} (hgf : g < f) {s : S}
    (heq : ∀ t < s, g t = f t) (hlt : g s < f s) :
    firstDiff hgf = s := by
  rcases lt_trichotomy (firstDiff hgf) s with h1 | rfl | h2
  · exact False.elim ((firstDiff_spec hgf).2.ne (heq _ h1))
  · rfl
  · exact False.elim (hlt.ne ((firstDiff_spec hgf).1 s h2))

/-- Weak dominance on strict pairs of `LexFinsupp S` reduces to `s(f, g) ≤ s(h, k)`
(`Example \ref{ex:LFS}`). -/
theorem weaklyDominates_iff_firstDiff_le {f g h k : LexFinsupp S}
    (hgf : g < f) (hkh : k < h) :
    WeaklyDominates (LexFinsupp S) (f, g) (h, k) ↔ firstDiff hgf ≤ firstDiff hkh := by
  rw [Papers.arxiv_2102_06898.weaklyDominates_iff]
  set s₁ := firstDiff hgf
  set s₂ := firstDiff hkh
  obtain ⟨h1_eq, h1_lt⟩ := firstDiff_spec hgf
  obtain ⟨h2_eq, h2_lt⟩ := firstDiff_spec hkh
  constructor
  · rintro ⟨α, _, hα1, hmix⟩
    by_contra! hs21
    have h1α : (0 : ℝ) < 1 - (α : ℝ) := sub_pos.mpr hα1
    have hlt_mix : MixtureSpace.mix f k α < MixtureSpace.mix g h α := by
      rw [lt_iff]
      refine ⟨s₂, fun t ht ↦ ?_, ?_⟩
      · have h1t := h1_eq t (ht.trans hs21)
        have h2t := h2_eq t ht
        rw [mix_apply, mix_apply, h1t, h2t]
      · have h1s := h1_eq s₂ hs21
        rw [mix_apply, mix_apply, h1s]
        nlinarith
    exact (not_lt_of_ge hmix) hlt_mix
  · intro hs12
    rcases lt_or_eq_of_le hs12 with hs_lt | hs_eq
    · let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
      refine ⟨half, by change (0 : ℝ) < 1 / 2; norm_num,
        by change (1 / 2 : ℝ) < 1; norm_num, ?_⟩
      rw [le_iff]
      right
      rw [lt_iff]
      refine ⟨s₁, fun t ht ↦ ?_, ?_⟩
      · have h1t := h1_eq t ht
        have h2t := h2_eq t (ht.trans hs_lt)
        rw [mix_apply, mix_apply, h1t, h2t]
      · have h2s := h2_eq s₁ hs_lt
        rw [mix_apply, mix_apply, h2s]
        change (1 / 2 : ℝ) * g s₁ + (1 - (1 / 2 : ℝ)) * h s₁ <
          (1 / 2 : ℝ) * f s₁ + (1 - (1 / 2 : ℝ)) * h s₁
        linarith
    · have hfg_pos : 0 < f s₁ - g s₁ := sub_pos.mpr h1_lt
      have hhk_pos : 0 < h s₁ - k s₁ := sub_pos.mpr (hs_eq ▸ h2_lt)
      let M0 : ℝ := (h s₁ - k s₁) / (f s₁ - g s₁) + 1
      have hM0_pos : 0 < M0 := by positivity
      let α : unitInterval := ⟨M0 / (1 + M0),
        ⟨div_nonneg hM0_pos.le (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩⟩
      refine ⟨α, by change (0 : ℝ) < M0 / (1 + M0); positivity,
        by change M0 / (1 + M0) < 1; rw [div_lt_one (by linarith)]; linarith, ?_⟩
      rw [le_iff]
      right
      rw [lt_iff]
      refine ⟨s₁, fun t ht ↦ ?_, ?_⟩
      · have h1t := h1_eq t ht
        have h2t := h2_eq t (lt_of_lt_of_eq ht hs_eq)
        rw [mix_apply, mix_apply, h1t, h2t]
      · simp only [mix_apply]
        have h1M0 : 1 + M0 ≠ 0 := by linarith
        have hαval : (α : ℝ) = M0 / (1 + M0) := rfl
        have h1α : 1 - (α : ℝ) = 1 / (1 + M0) := by
          rw [hαval]
          field_simp [h1M0]
          ring
        have hstrict_M0 : h s₁ - k s₁ < M0 * (f s₁ - g s₁) := by
          have h1 : ((h s₁ - k s₁) / (f s₁ - g s₁)) * (f s₁ - g s₁) = h s₁ - k s₁ :=
            div_mul_cancel₀ _ hfg_pos.ne'
          calc h s₁ - k s₁
              < (h s₁ - k s₁) + (f s₁ - g s₁) := by linarith
            _ = M0 * (f s₁ - g s₁) := by
                simp only [M0, add_mul, one_mul, h1]
        have hdiv : (1 - (α : ℝ)) * (h s₁ - k s₁) < (α : ℝ) * (f s₁ - g s₁) := by
          rw [hαval, h1α]
          calc (1 / (1 + M0)) * (h s₁ - k s₁)
              < (1 / (1 + M0)) * (M0 * (f s₁ - g s₁)) :=
                mul_lt_mul_of_pos_left hstrict_M0 (by positivity)
            _ = (M0 / (1 + M0)) * (f s₁ - g s₁) := by ring
        linarith

theorem single_pos (s : S) : (0 : LexFinsupp S) < basisVec s := by
  rw [lt_iff]
  refine ⟨s, fun t ht ↦ ?_, ?_⟩
  · simp [ht.ne']
  · simp

theorem lt_of_archimedeanClass_ne_top
    (p : PreorderGraph (LexFinsupp S)) (hp : archimedeanClassMk p ≠ ⊤) :
    p.1.2 < p.1.1 := by
  rcases le_iff.mp p.2 with heq | hlt
  · exfalso
    apply hp
    apply archimedeanClassMk_sound
    · exact weaklyDominates_diag p (Classical.arbitrary (LexFinsupp S))
    · let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
      refine ⟨half, by change (0 : ℝ) < 1 / 2; norm_num,
        by change (1 / 2 : ℝ) < 1; norm_num, ?_⟩
      change MixtureSpace.mix (Classical.arbitrary (LexFinsupp S)) p.1.1 half ≤
        MixtureSpace.mix (Classical.arbitrary (LexFinsupp S)) p.1.2 half
      rw [← heq]
  · exact hlt

theorem singleton_ne_top (s : S) :
    archimedeanClassMk
      (⟨(basisVec s, 0), le_of_lt (single_pos s)⟩ : PreorderGraph (LexFinsupp S)) ≠ ⊤ := by
  intro htop
  let p : PreorderGraph (LexFinsupp S) := ⟨(basisVec s, 0), le_of_lt (single_pos s)⟩
  have hle : (⊤ : ArchimedeanClass (LexFinsupp S)) ≤ archimedeanClassMk p := le_of_eq htop.symm
  rcases hle with ⟨α, hα0, hα1, hmix⟩
  change MixtureSpace.mix (Classical.arbitrary (LexFinsupp S)) (basisVec s) α ≤
    MixtureSpace.mix (Classical.arbitrary (LexFinsupp S)) (0 : LexFinsupp S) α at hmix
  have hle0 := (mix_le_mix_iff_right (basisVec s) (0 : LexFinsupp S)
    (Classical.arbitrary (LexFinsupp S)) hα0 hα1).mpr hmix
  exact (not_lt_of_ge hle0) (single_pos s)

end FirstDiff

section DominationAxioms

/-- Example `\ref{ex:LFS}`: on `LexFinsupp S`, the strict Archimedean classes
`{c : ArchimedeanClass (LexFinsupp S) // c ≠ ⊤}` are order-isomorphic to `S` via
`[(f, g)] ↦ s(f, g)`. -/
noncomputable def strictArchimedeanClassOrderIso (S : Type*) [LinearOrder S] :
    {c : ArchimedeanClass (LexFinsupp S) // c ≠ ⊤} ≃o S where
  toFun c :=
    let p := Classical.choose (archimedeanClass_exists_rep c.1)
    have hp_lt : p.1.2 < p.1.1 :=
      lt_of_archimedeanClass_ne_top p
        (by rw [Classical.choose_spec (archimedeanClass_exists_rep c.1)]; exact c.2)
    firstDiff hp_lt
  invFun s :=
    ⟨archimedeanClassMk ⟨(basisVec s, 0), le_of_lt (single_pos s)⟩, singleton_ne_top s⟩
  left_inv c := by
    apply Subtype.ext
    have hc_rep := Classical.choose_spec (archimedeanClass_exists_rep c.1)
    let p := Classical.choose (archimedeanClass_exists_rep c.1)
    have hp_lt : p.1.2 < p.1.1 :=
      lt_of_archimedeanClass_ne_top p (by rw [hc_rep]; exact c.2)
    let s := firstDiff hp_lt
    let q : PreorderGraph (LexFinsupp S) := ⟨(basisVec s, 0), le_of_lt (single_pos s)⟩
    have hq_lt : q.1.2 < q.1.1 := single_pos s
    have hq_s : firstDiff hq_lt = s := by
      dsimp only [q]
      exact firstDiff_unique (single_pos s) (fun t ht ↦ by simp [ht.ne']) (by simp)
    have heq_mk : archimedeanClassMk q = archimedeanClassMk p := by
      apply archimedeanClassMk_sound
      · exact (weaklyDominates_iff_firstDiff_le hq_lt hp_lt).mpr hq_s.le
      · exact (weaklyDominates_iff_firstDiff_le hp_lt hq_lt).mpr hq_s.ge
    exact heq_mk.trans hc_rep
  right_inv s := by
    let p : PreorderGraph (LexFinsupp S) := ⟨(basisVec s, 0), le_of_lt (single_pos s)⟩
    let c : {c : ArchimedeanClass (LexFinsupp S) // c ≠ ⊤} :=
      ⟨archimedeanClassMk p, singleton_ne_top s⟩
    have hc_rep := Classical.choose_spec (archimedeanClass_exists_rep c.1)
    let q := Classical.choose (archimedeanClass_exists_rep c.1)
    have hq_lt : q.1.2 < q.1.1 :=
      lt_of_archimedeanClass_ne_top q (by rw [hc_rep]; exact c.2)
    have hp_lt : p.1.2 < p.1.1 := single_pos s
    have hp_s : firstDiff hp_lt = s := by
      dsimp only [p]
      exact firstDiff_unique (single_pos s) (fun t ht ↦ by simp [ht.ne']) (by simp)
    have hdom := archimedeanClassMk_exact hc_rep
    exact (le_antisymm ((weaklyDominates_iff_firstDiff_le hq_lt hp_lt).mp hdom.1)
      ((weaklyDominates_iff_firstDiff_le hp_lt hq_lt).mp hdom.2)).trans hp_s
  map_rel_iff' {a b} := by
    have ha_rep := Classical.choose_spec (archimedeanClass_exists_rep a.1)
    have hb_rep := Classical.choose_spec (archimedeanClass_exists_rep b.1)
    let p := Classical.choose (archimedeanClass_exists_rep a.1)
    let q := Classical.choose (archimedeanClass_exists_rep b.1)
    have hp_lt : p.1.2 < p.1.1 :=
      lt_of_archimedeanClass_ne_top p (by rw [ha_rep]; exact a.2)
    have hq_lt : q.1.2 < q.1.1 :=
      lt_of_archimedeanClass_ne_top q (by rw [hb_rep]; exact b.2)
    change firstDiff hp_lt ≤ firstDiff hq_lt ↔ a.1 ≤ b.1
    rw [← ha_rep, ← hb_rep, archimedeanClassMk_le_iff,
      weaklyDominates_iff_firstDiff_le hp_lt hq_lt]

/-- On `LexFinsupp S`, `Ar` holds iff `|S| ≤ 1` (`Example \ref{ex:LFS}`). -/
theorem isArchimedeanDom_iff (S : Type*) [LinearOrder S] :
    IsArchimedeanDom (LexFinsupp S) ↔ Subsingleton S := by
  classical
  rw [isArchimedeanDom_iff_mk_archimedeanClass_le_two]
  let iso := strictArchimedeanClassOrderIso S
  have heqv : ({c : ArchimedeanClass (LexFinsupp S) // c ≠ ⊤} ⊕ Unit) ≃
      ArchimedeanClass (LexFinsupp S) :=
    { toFun := Sum.elim Subtype.val (fun _ ↦ ⊤)
      invFun := fun c ↦ if h : c = ⊤ then Sum.inr () else Sum.inl ⟨c, h⟩
      left_inv := by
        rintro (⟨c, hc⟩ | ⟨⟩)
        · simp [hc]
        · simp
      right_inv := fun c ↦ by
        by_cases h : c = ⊤
        · subst h; simp
        · simp [h] }
  have hmk : Cardinal.mk (ArchimedeanClass (LexFinsupp S)) = Cardinal.mk S + 1 := by
    rw [← Cardinal.mk_congr heqv, Cardinal.mk_sum, Cardinal.mk_punit,
      Cardinal.mk_congr iso.toEquiv]
    simp
  rw [hmk]
  constructor
  · intro hle
    refine ⟨fun a b ↦ ?_⟩
    by_contra hab
    have hinj :
        Function.Injective (fun i : ULift (Fin 2) ↦ if i.down = 0 then a else b) := by
      intro ⟨i⟩ ⟨j⟩ hij
      congr 1
      fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
    have h2 : (2 : Cardinal) ≤ Cardinal.mk S := calc
      (2 : Cardinal) = Cardinal.mk (ULift (Fin 2)) := by simp
      _ ≤ Cardinal.mk S := Cardinal.mk_le_of_injective hinj
    have : (3 : Cardinal) ≤ 2 := calc
      (3 : Cardinal) = 2 + 1 := by norm_num
      _ ≤ Cardinal.mk S + 1 := add_le_add_left h2 1
      _ ≤ 2 := hle
    norm_num at this
  · intro hsub
    have h1 : Cardinal.mk S ≤ 1 := Cardinal.le_one_iff_subsingleton.mpr hsub
    calc Cardinal.mk S + 1 ≤ 1 + 1 := add_le_add_left h1 1
      _ = 2 := by norm_num

/-- On `LexFinsupp S`, `SD` holds iff `S` is empty or has a minimum element
(`Example \ref{ex:LFS}`). -/
theorem hasSingletonDomination_iff (S : Type*) [LinearOrder S] :
    HasSingletonDomination (LexFinsupp S) ↔ IsEmpty S ∨ ∃ s₀ : S, ∀ s : S, s₀ ≤ s := by
  rw [hasSingletonDomination_iff_exists_min_archimedeanClass]
  let iso := strictArchimedeanClassOrderIso S
  constructor
  · rintro ⟨m, hm⟩
    by_cases hm_top : m = ⊤
    · subst hm_top
      left
      refine ⟨fun s ↦ ?_⟩
      let c := iso.symm s
      have hle := hm c.1
      exact c.2 (top_unique hle)
    · right
      refine ⟨iso ⟨m, hm_top⟩, fun s ↦ ?_⟩
      have hle :
          (⟨m, hm_top⟩ : {c : ArchimedeanClass (LexFinsupp S) // c ≠ ⊤}) ≤ iso.symm s :=
        hm (iso.symm s).1
      rw [← iso.map_rel_iff, iso.apply_symm_apply] at hle
      exact hle
  · rintro (hempty | ⟨s₀, hs₀⟩)
    · refine ⟨⊤, fun c ↦ ?_⟩
      by_contra hle
      have hc_top : c ≠ ⊤ := fun htop ↦ hle (htop ▸ le_rfl)
      exact hempty.false (iso ⟨c, hc_top⟩)
    · refine ⟨(iso.symm s₀).1, fun c ↦ ?_⟩
      by_cases hc_top : c = ⊤
      · subst hc_top; exact le_top
      · have hle : iso.symm s₀ ≤ ⟨c, hc_top⟩ := by
          rw [← iso.map_rel_iff, iso.apply_symm_apply]
          exact hs₀ _
        exact hle

/-- On `LexFinsupp S`, `CD` holds iff `S` has a countable coinitial subset
(`Example \ref{ex:LFS}`). -/
theorem hasCountableDomination_iff (S : Type*) [LinearOrder S] :
    HasCountableDomination (LexFinsupp S) ↔
      ∃ T : Set S, T.Countable ∧ ∀ s : S, ∃ t ∈ T, t ≤ s := by
  rw [hasCountableDomination_iff_exists_countable_coinitial]
  let iso := strictArchimedeanClassOrderIso S
  constructor
  · rintro ⟨U, hUcount, hcoinit⟩
    let U' : Set {c : ArchimedeanClass (LexFinsupp S) // c ≠ ⊤} := Subtype.val ⁻¹' U
    have hU'count : U'.Countable := hUcount.preimage Subtype.coe_injective
    refine ⟨iso '' U', hU'count.image iso, fun s ↦ ?_⟩
    rcases hcoinit (iso.symm s).1 with ⟨d, hdU, hdc⟩
    have hd_top : d ≠ ⊤ := fun htop ↦ (iso.symm s).2 (top_unique (htop ▸ hdc))
    refine ⟨iso ⟨d, hd_top⟩, ⟨⟨d, hd_top⟩, hdU, rfl⟩, ?_⟩
    have hle :
        (⟨d, hd_top⟩ : {c : ArchimedeanClass (LexFinsupp S) // c ≠ ⊤}) ≤ iso.symm s := hdc
    rw [← iso.map_rel_iff, iso.apply_symm_apply] at hle
    exact hle
  · rintro ⟨T, hTcount, hcoinit⟩
    refine ⟨insert ⊤ ((fun s : S ↦ (iso.symm s).1) '' T),
      (hTcount.image _).insert ⊤, fun c ↦ ?_⟩
    by_cases hc_top : c = ⊤
    · subst hc_top; exact ⟨⊤, Set.mem_insert ⊤ _, le_rfl⟩
    · rcases hcoinit (iso ⟨c, hc_top⟩) with ⟨t, htT, hts⟩
      refine ⟨(iso.symm t).1, Set.mem_insert_of_mem _ ⟨t, htT, rfl⟩, ?_⟩
      have hle : iso.symm t ≤ ⟨c, hc_top⟩ := by
        rw [← iso.map_rel_iff, iso.apply_symm_apply]
        exact hts
      exact hle

/-- `LexFinsupp ℕ` satisfies `SD` (`Example \ref{ex:LFS}`). -/
theorem hasSingletonDomination_nat : HasSingletonDomination (LexFinsupp ℕ) :=
  (hasSingletonDomination_iff ℕ).mpr (Or.inr ⟨0, Nat.zero_le⟩)

/-- `LexFinsupp ℝ` does not satisfy `SD` (`Example \ref{ex:LFS}`). -/
theorem not_hasSingletonDomination_real : ¬ HasSingletonDomination (LexFinsupp ℝ) := by
  rw [hasSingletonDomination_iff]
  push Not
  exact ⟨inferInstance, fun x ↦ ⟨x - 1, by linarith⟩⟩

/-- `LexFinsupp ℝ` satisfies `CD` via `ℚ ⊆ ℝ` (`Example \ref{ex:LFS}`). -/
theorem hasCountableDomination_real : HasCountableDomination (LexFinsupp ℝ) := by
  rw [hasCountableDomination_iff]
  refine ⟨Set.range (Rat.cast : ℚ → ℝ), Set.countable_range _, fun x ↦ ?_⟩
  obtain ⟨q, hq⟩ := exists_rat_lt x
  exact ⟨q, ⟨q, rfl⟩, hq.le⟩

/-- Remark (`main.tex` line 1237): `MC` fails on `LexFinsupp S` whenever `S` has two comparable
distinct elements `s₀ < s₁`, witnessed by `x = basisVec s₀`, `y = 0`, and `z = basisVec s₁`. -/
theorem not_isMixtureContinuous_of_lt {S : Type*} [LinearOrder S] {s₀ s₁ : S} (hs : s₀ < s₁) :
    ¬ IsMixtureContinuous (LexFinsupp S) := by
  rw [isMixtureContinuous_iff]
  intro hmc
  have hlt : ∀ α : unitInterval,
      0 < α → basisVec s₁ < MixtureSpace.mix (basisVec s₀) 0 α := by
    intro α hα
    rw [lt_iff]
    refine ⟨s₀, fun t ht ↦ ?_, ?_⟩
    · rw [mix_apply, basisVec_apply, basisVec_apply, zero_apply]
      have ht0 : s₀ ≠ t := ht.ne'
      have ht1 : s₁ ≠ t := (ht.trans hs).ne'
      simp [ht0, ht1]
    · rw [mix_apply, basisVec_apply, basisVec_apply, zero_apply]
      have h01 : s₁ ≠ s₀ := hs.ne'
      have hα' : (0 : ℝ) < α := hα
      simp [h01, hα']
  have hle : basisVec s₁ ≤ (0 : LexFinsupp S) := hmc (basisVec s₀) 0 (basisVec s₁) hlt
  exact (not_lt_of_ge hle) (single_pos s₁)

/-- Remark (`main.tex` line 1237): `MC` fails on `LexFinsupp (Fin 2)` using `x = basisVec 0`,
`y = 0`, and `z = basisVec 1`. -/
theorem not_isMixtureContinuous_fin_two : ¬ IsMixtureContinuous (LexFinsupp (Fin 2)) :=
  not_isMixtureContinuous_of_lt (by decide : (0 : Fin 2) < 1)

end DominationAxioms

end LexFinsupp

end Papers.arxiv_2102_06898
