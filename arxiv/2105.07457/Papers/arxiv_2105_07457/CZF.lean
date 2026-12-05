module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Curi, "Constructive Strong
   Regularity and the extension property of a compactification", arXiv:2105.07457 (Ann. Pure
   Appl. Logic, 2023, DOI: https://doi.org/10.1016/j.apal.2022.103154),
   https://arxiv.org/abs/2105.07457. Original paper copyright (c) 2021-2023 Giovanni Curi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md. -/

public import Papers.arxiv_2105_07457.CZFAxioms

/-!
# Constructive Set Theory: Inductive and Coinductive Definitions

Formalization of Aczel's Class Inductive Definition Theorem, Weak Regularity
and the Set Inductive Definition Theorem, RRS-$\bigcup$REA and the Set
Coinduction Theorem, set-existence of the largest interpolative subrelation, and concrete
`ZFSet.{u}` realizations via
`ZFSet.hereditarilyLt` from Section 1 and the Appendix of Giovanni Curi,
*Constructive Strong Regularity and the extension property of a compactification*
(`arXiv:2105.07457`).

## Main declarations

- `Papers.arxiv_2105_07457.SetTheory.IsIndClosed`,
  `Papers.arxiv_2105_07457.SetTheory.indClass`,
  `Papers.arxiv_2105_07457.SetTheory.ModelsCZFMinus.exists_least_indClosed`: Aczel's Class
  Inductive Definition Theorem in $\mathrm{CZF}^-$ using constructive $\Phi$-witnesses.
- `Papers.arxiv_2105_07457.SetTheory.IsWeaklyRegularSet`,
  `Papers.arxiv_2105_07457.SetTheory.ModelsWREA`,
  `Papers.arxiv_2105_07457.SetTheory.IsIndBound`,
  `Papers.arxiv_2105_07457.SetTheory.IsBoundedIndDef`,
  `Papers.arxiv_2105_07457.SetTheory.ModelsCZF.indClass_isSet_of_isBounded`,
  `Papers.arxiv_2105_07457.SetTheory.phiFin`,
  `Papers.arxiv_2105_07457.SetTheory.ModelsCZF.powFinSet_isSet`,
  `Papers.arxiv_2105_07457.SetTheory.powFinSet`: the Bounded Induction Scheme (Set Inductive
  Definition Theorem) in $\mathrm{CZF} + \mathrm{wREA}$ and finite powersets.
- `Papers.arxiv_2105_07457.SetTheory.IsRegularSet`,
  `Papers.arxiv_2105_07457.SetTheory.IsStronglyRegularSet`,
  `Papers.arxiv_2105_07457.SetTheory.IsRRSStronglyRegularSet`,
  `Papers.arxiv_2105_07457.SetTheory.ModelsRRSUnionREA`,
  `Papers.arxiv_2105_07457.SetTheory.gammaOp`,
  `Papers.arxiv_2105_07457.SetTheory.coindClass`,
  `Papers.arxiv_2105_07457.SetTheory.ModelsCZF.coindClass_isSet_of_rrsUnionREA`,
  `Papers.arxiv_2105_07457.SetTheory.IsInterpolativeSetRel`,
  `Papers.arxiv_2105_07457.SetTheory.largestInterpolative`,
  `Papers.arxiv_2105_07457.SetTheory.ModelsCZF.largestInterpolative_isSet_of_rrsUnionREA`: the
  Set Coinduction Theorem in $\mathrm{CZF} + \mathrm{RRS}\text{-}\bigcup\mathrm{REA}$ and
  set-existence of the largest interpolative subrelation.
- `Papers.arxiv_2105_07457.ZFSet.modelsCZF_univ`,
  `Papers.arxiv_2105_07457.ZFSet.modelsWREA_univ`,
  `Papers.arxiv_2105_07457.ZFSet.modelsRRSUnionREA_univ`: concrete non-degenerate realizations on
  `ZFSet.{u}` via regular uncountable hereditary stages `H_ κ`.

## Source correspondence

- `main.tex`:
  - Section 1 (`\label{preliminaries}`, lines 149--236):
    `Papers.arxiv_2105_07457.SetTheory.IsIndClosed`,
    `Papers.arxiv_2105_07457.SetTheory.phiFin`,
    `Papers.arxiv_2105_07457.SetTheory.ModelsCZF.powFinSet_isSet`,
    `Papers.arxiv_2105_07457.SetTheory.powFinSet`,
    `Papers.arxiv_2105_07457.SetTheory.gammaOp`,
    `Papers.arxiv_2105_07457.SetTheory.coindClass`,
    `Papers.arxiv_2105_07457.SetTheory.IsInterpolativeSetRel`,
    `Papers.arxiv_2105_07457.SetTheory.largestInterpolative`,
    `Papers.arxiv_2105_07457.SetTheory.ModelsCZF.largestInterpolative_isSet_of_rrsUnionREA`.
  - Appendix (`\label{CST}`, lines 917--995):
    `Papers.arxiv_2105_07457.SetTheory.ModelsCZFMinus.exists_least_indClosed`,
    `Papers.arxiv_2105_07457.SetTheory.IsWeaklyRegularSet`,
    `Papers.arxiv_2105_07457.SetTheory.ModelsWREA`,
    `Papers.arxiv_2105_07457.SetTheory.IsIndBound`,
    `Papers.arxiv_2105_07457.SetTheory.IsBoundedIndDef`,
    `Papers.arxiv_2105_07457.SetTheory.ModelsCZF.indClass_isSet_of_isBounded`,
    `Papers.arxiv_2105_07457.SetTheory.IsRegularSet`,
    `Papers.arxiv_2105_07457.SetTheory.IsStronglyRegularSet`,
    `Papers.arxiv_2105_07457.SetTheory.IsRRSStronglyRegularSet`,
    `Papers.arxiv_2105_07457.SetTheory.ModelsRRSUnionREA`,
    `Papers.arxiv_2105_07457.SetTheory.ModelsCZF.coindClass_isSet_of_rrsUnionREA`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_07457

open Set
open _root_.SetTheory

universe u

namespace SetTheory

private lemma finCons1 {α : Type u} {n : ℕ} (x : α) (xs : Fin (n + 1) → α) :
    (Fin.cons x xs : Fin (n + 2) → α) 1 = xs 0 := rfl
private lemma finCons2 {α : Type u} {n : ℕ} (x : α) (xs : Fin (n + 2) → α) :
    (Fin.cons x xs : Fin (n + 3) → α) 2 = xs 1 := rfl
private lemma finCons3 {α : Type u} {n : ℕ} (x : α) (xs : Fin (n + 3) → α) :
    (Fin.cons x xs : Fin (n + 4) → α) 3 = xs 2 := rfl
private lemma finCons4 {α : Type u} {n : ℕ} (x : α) (xs : Fin (n + 4) → α) :
    (Fin.cons x xs : Fin (n + 5) → α) 4 = xs 3 := rfl
private lemma finCons5 {α : Type u} {n : ℕ} (x : α) (xs : Fin (n + 5) → α) :
    (Fin.cons x xs : Fin (n + 6) → α) 5 = xs 4 := rfl
private lemma finCons6 {α : Type u} {n : ℕ} (x : α) (xs : Fin (n + 6) → α) :
    (Fin.cons x xs : Fin (n + 7) → α) 6 = xs 5 := rfl

section PrivateHelpers

variable {V : Type u} [Membership V V] (hV : ModelsCZFMinus V)



private noncomputable def setFunApp (f u : V) : V :=
  @dite _ (∃ s p : V, p ∈ f ∧ IsKuratowskiPair p u s) (Classical.dec _)
    (fun h ↦ Classical.choose h) (fun _ ↦ czfEmpty hV)

private lemma setFunApp_eq {f u s p : V}
    (huniq : ∀ s₁ s₂ p₁ p₂ : V, p₁ ∈ f → p₂ ∈ f →
      IsKuratowskiPair p₁ u s₁ → IsKuratowskiPair p₂ u s₂ → s₁ = s₂)
    (hp : p ∈ f) (hkp : IsKuratowskiPair p u s) : setFunApp hV f u = s := by
  have hex : ∃ s' p' : V, p' ∈ f ∧ IsKuratowskiPair p' u s' := ⟨s, p, hp, hkp⟩
  obtain ⟨p', hp', hkp'⟩ := Classical.choose_spec hex
  dsimp only [setFunApp]
  simp only [dite_eq_left hex]
  exact huniq _ s p' p hp' hp hkp' hkp

private lemma unpackPairSet {P : V → V → Prop} {W : V}
    (hW : ∀ w : V, w ∈ W → ∃ a b : V, w = czfKuratowskiPair hV a b ∧ P a b) :
    ∃ T G : V,
      (∀ a b : V, czfKuratowskiPair hV a b ∈ W → a ∈ T ∧ b ∈ G) ∧
      (∀ a : V, a ∈ T → ∃ b : V, czfKuratowskiPair hV a b ∈ W ∧ P a b) ∧
      (∀ b : V, b ∈ G → ∃ a : V, czfKuratowskiPair hV a b ∈ W ∧ P a b) := by
  have h1 : ∀ w : V, w ∈ W → ∃ a b : V, w = czfKuratowskiPair hV a b :=
    fun w hw ↦ let ⟨a, b, h, _⟩ := hW w hw; ⟨a, b, h⟩
  have h2 : ∀ w : V, w ∈ W → ∃ b a : V, w = czfKuratowskiPair hV a b :=
    fun w hw ↦ let ⟨a, b, h, _⟩ := hW w hw; ⟨b, a, h⟩
  let T := Classical.choose (hV.strongCollection _ W h1)
  have hT := Classical.choose_spec (hV.strongCollection _ W h1)
  let G := Classical.choose (hV.strongCollection _ W h2)
  have hG := Classical.choose_spec (hV.strongCollection _ W h2)
  refine ⟨T, G, ?_, ?_, ?_⟩
  · intro a b hab
    obtain ⟨a', ha'T, _, heq1⟩ := hT.1 _ hab
    obtain ⟨b'', hb''G, _, heq2⟩ := hG.1 _ hab
    exact ⟨(czfKuratowskiPair_inj hV heq1).1 ▸ ha'T,
      (czfKuratowskiPair_inj hV heq2).2 ▸ hb''G⟩
  · intro a haT; obtain ⟨w, hwW, b, hweq⟩ := hT.2 a haT
    obtain ⟨a', b', hweq', hP⟩ := hW w hwW
    obtain ⟨rfl, rfl⟩ := czfKuratowskiPair_inj hV (hweq.symm.trans hweq')
    exact ⟨b, hweq ▸ hwW, hP⟩
  · intro b hbG; obtain ⟨w, hwW, a, hweq⟩ := hG.2 b hbG
    obtain ⟨a', b', hweq', hP⟩ := hW w hwW
    obtain ⟨rfl, rfl⟩ := czfKuratowskiPair_inj hV (hweq.symm.trans hweq')
    exact ⟨a, hweq ▸ hwW, hP⟩

end PrivateHelpers

/-! ### Class Inductive Definition Theorem ($\mathrm{CZF}^-$) -/

section CIDT

/-- A class `A : Set V` is *`Φ`-closed* if whenever `Φ a X` and every element of `X` belongs to
`A`, then `a ∈ A`. -/
def IsIndClosed {V : Type u} [Membership V V] (Φ : V → V → Prop) (A : Set V) : Prop :=
  ∀ a X : V, Φ a X → (∀ x : V, x ∈ X → x ∈ A) → a ∈ A

@[grind =] theorem isIndClosed_iff {V : Type u} [Membership V V] {Φ : V → V → Prop} {A : Set V} :
    IsIndClosed Φ A ↔ ∀ a X : V, Φ a X → (∀ x : V, x ∈ X → x ∈ A) → a ∈ A := Iff.rfl

/-- Aczel's constructive `Φ`-witness `(t, f)` in `(V, ∈)`: `t` is a transitive set and `f` is a
function on `t` assigning to each `u ∈ t` a set `s` whose elements are `Φ`-derivable from
`⋃_{v ∈ u} f(v)`. -/
def IsPhiWitness {V : Type u} [Membership V V] (Φ : V → V → Prop) (t f : V) : Prop :=
  IsTransitiveSet t ∧
  ((∀ p : V, p ∈ f → ∃ u : V, u ∈ t ∧ ∃ s : V, IsKuratowskiPair p u s) ∧
   (∀ u : V, u ∈ t → ∃ s p : V, p ∈ f ∧ IsKuratowskiPair p u s) ∧
   (∀ u s₁ s₂ p₁ p₂ : V, p₁ ∈ f → p₂ ∈ f →
     IsKuratowskiPair p₁ u s₁ → IsKuratowskiPair p₂ u s₂ → s₁ = s₂)) ∧
  ∀ u s p : V, u ∈ t → p ∈ f → IsKuratowskiPair p u s →
    ∀ a : V, a ∈ s → ∃ X : V, Φ a X ∧
      ∀ y : V, y ∈ X → ∃ v : V, v ∈ u ∧ ∃ s' p' : V,
        p' ∈ f ∧ IsKuratowskiPair p' v s' ∧ y ∈ s'

/-- The constructively defined least `Φ`-closed class $I(\Phi)$ generated by Aczel's
`Φ`-witnesses `(t, f)`. -/
def indClass (V : Type u) [Membership V V] (Φ : V → V → Prop) : Set V :=
  {a : V | ∃ t f : V, IsPhiWitness Φ t f ∧
    ∃ u : V, u ∈ t ∧ ∃ s p : V, p ∈ f ∧ IsKuratowskiPair p u s ∧ a ∈ s}

theorem mem_indClass_iff {V : Type u} [Membership V V] {Φ : V → V → Prop} {a : V} :
    a ∈ indClass V Φ ↔
      ∃ t f : V, IsPhiWitness Φ t f ∧
        ∃ u : V, u ∈ t ∧ ∃ s p : V, p ∈ f ∧ IsKuratowskiPair p u s ∧ a ∈ s := Iff.rfl

/-- Any `Φ`-closed class `A : Set V` contains `indClass V Φ` (proved via Set Induction). -/
theorem ModelsCZFMinus.indClass_subset_of_isIndClosed {V : Type u} [Membership V V]
    (hV : ModelsCZFMinus V) {Φ : V → V → Prop} {A : Set V} (hA : IsIndClosed Φ A) :
    indClass V Φ ⊆ A := by
  rintro a ⟨t, f, hf, u, hut, s, p, hpf, hp, has⟩
  have hind : ∀ x : V, x ∈ t → ∀ s₀ p₀ : V,
      p₀ ∈ f → IsKuratowskiPair p₀ x s₀ → ∀ b : V, b ∈ s₀ → b ∈ A := by
    refine hV.setInduction (fun x ↦ x ∈ t → ∀ s₀ p₀ : V,
      p₀ ∈ f → IsKuratowskiPair p₀ x s₀ → ∀ b : V, b ∈ s₀ → b ∈ A) ?_
    intro x ih hxt s₀ p₀ hp₀f hp₀ b hbs₀
    obtain ⟨X, hΦ, hX⟩ := hf.2.2 x s₀ p₀ hxt hp₀f hp₀ b hbs₀
    refine hA b X hΦ fun y hyX ↦ ?_
    obtain ⟨v, hvx, s', p', hp'f, hp', hys'⟩ := hX y hyX
    exact ih v hvx (hf.1 hxt hvx) s' p' hp'f hp' y hys'
  exact hind u hut s p hpf hp a has

/-- In any $\mathrm{CZF}^-$ universe `V`, the class `indClass V Φ` is `Φ`-closed. -/
theorem ModelsCZFMinus.indClass_isIndClosed {V : Type u} [Membership V V]
    (hV : ModelsCZFMinus V) (Φ : V → V → Prop) : IsIndClosed Φ (indClass V Φ) := by
  intro a X hΦaX hX
  let WitP : V → V → Prop := fun z w ↦ ∃ t' f' : V, w = czfKuratowskiPair hV t' f' ∧
    IsPhiWitness Φ t' f' ∧ ∃ u : V, u ∈ t' ∧ ∃ s p : V, p ∈ f' ∧ IsKuratowskiPair p u s ∧ z ∈ s
  obtain ⟨W, hW₁, hW₂⟩ := hV.strongCollection WitP X fun z hzX ↦
    let ⟨t', f', hf', u, hut', s, p, hpf', hp', hzs⟩ := hX z hzX
    ⟨czfKuratowskiPair hV t' f', t', f', rfl, hf', u, hut', s, p, hpf', hp', hzs⟩
  obtain ⟨T_fam, F_fam, hTF_mem, hT_mem, hF_mem⟩ := unpackPairSet hV (W := W)
    (P := fun t' f' ↦ IsPhiWitness Φ t' f') fun w hwW ↦
      let ⟨_, _, t', f', hweq, hf', _⟩ := hW₂ w hwW; ⟨t', f', hweq, hf'⟩
  let t₀ := czfSUnion hV T_fam
  have ht₀_trans : IsTransitiveSet t₀ := fun u v hu hvu ↦ by
    obtain ⟨t', ht'T, hut'⟩ := (mem_czfSUnion_iff hV).mp hu
    obtain ⟨f', _, hf'⟩ := hT_mem t' ht'T
    exact (mem_czfSUnion_iff hV).mpr ⟨t', ht'T, hf'.1 hut' hvu⟩
  let F_all := czfSUnion hV F_fam
  let gVal : V → V := fun u ↦
    let F_u := czfRestrictedSep hV (Delta0Formula.isFirstProj 0 1) F_all ![u]
    have hS_tot : ∀ p : V, p ∈ F_u → ∃ s : V, IsKuratowskiPair p u s := fun p hp ↦ by
      simpa [finCons1] using ((mem_czfRestrictedSep_iff hV).mp hp).2
    czfSUnion hV (Classical.choose (hV.strongCollection (fun p s ↦ IsKuratowskiPair p u s) F_u
      hS_tot))
  have hgVal_mem : ∀ u b : V, b ∈ gVal u ↔
      ∃ s p : V, p ∈ F_all ∧ IsKuratowskiPair p u s ∧ b ∈ s := by
    intro u b; dsimp only [gVal]
    let F_u := czfRestrictedSep hV (Delta0Formula.isFirstProj 0 1) F_all ![u]
    have hS_tot : ∀ p : V, p ∈ F_u → ∃ s : V, IsKuratowskiPair p u s := fun p hp ↦ by
      simpa [finCons1] using ((mem_czfRestrictedSep_iff hV).mp hp).2
    have hS := Classical.choose_spec
      (hV.strongCollection (fun p s ↦ IsKuratowskiPair p u s) F_u hS_tot)
    rw [mem_czfSUnion_iff]; constructor
    · rintro ⟨s, hsS, hbs⟩; obtain ⟨p, hpF_u, hp⟩ := hS.2 s hsS
      exact ⟨s, p, ((mem_czfRestrictedSep_iff hV).mp hpF_u).1, hp, hbs⟩
    · rintro ⟨s, p, hpF, hp, hbs⟩
      have hpF_u : p ∈ F_u := (mem_czfRestrictedSep_iff hV).mpr
        ⟨hpF, by simp only [Delta0Formula.realize_isFirstProj, Fin.cons_zero, finCons1]
                 exact ⟨s, hp⟩⟩
      obtain ⟨s', hs'S, hp'⟩ := hS.1 p hpF_u
      obtain ⟨_, hss'⟩ := isKuratowskiPair_inj hV hp hp'
      exact ⟨s', hs'S, hss' ▸ hbs⟩
  let t := czfUnion hV t₀ (czfSingleton hV t₀)
  let gFunc := czfImage hV t₀ fun u ↦ czfKuratowskiPair hV u (gVal u)
  let f := czfUnion hV gFunc (czfSingleton hV (czfKuratowskiPair hV t₀ (czfSingleton hV a)))
  have hPhi : IsPhiWitness Φ t f := by
    refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro x y hx hyx; rw [mem_czfUnion_iff]
      rcases (mem_czfUnion_iff hV).mp hx with hxt₀ | hx_eq
      · exact Or.inl (ht₀_trans hxt₀ hyx)
      · rw [(mem_czfSingleton_iff hV).mp hx_eq] at hyx; exact Or.inl hyx
    · intro p hpf; rcases (mem_czfUnion_iff hV).mp hpf with hpg | hp_top
      · obtain ⟨u, hut₀, rfl⟩ := (mem_czfImage_iff hV).mp hpg
        exact ⟨u, (mem_czfUnion_iff hV).mpr (Or.inl hut₀), gVal u,
          isKuratowskiPair_czfKuratowskiPair hV u _⟩
      · rw [(mem_czfSingleton_iff hV).mp hp_top]
        exact ⟨t₀, (mem_czfUnion_iff hV).mpr (Or.inr ((mem_czfSingleton_iff hV).mpr rfl)),
          czfSingleton hV a, isKuratowskiPair_czfKuratowskiPair hV t₀ _⟩
    · intro u hut; rcases (mem_czfUnion_iff hV).mp hut with hut₀ | hu_eq
      · exact ⟨gVal u, czfKuratowskiPair hV u (gVal u),
          (mem_czfUnion_iff hV).mpr (Or.inl ((mem_czfImage_iff hV).mpr ⟨u, hut₀, rfl⟩)),
          isKuratowskiPair_czfKuratowskiPair hV u _⟩
      · rw [(mem_czfSingleton_iff hV).mp hu_eq]
        exact ⟨czfSingleton hV a, czfKuratowskiPair hV t₀ (czfSingleton hV a),
          (mem_czfUnion_iff hV).mpr (Or.inr ((mem_czfSingleton_iff hV).mpr rfl)),
          isKuratowskiPair_czfKuratowskiPair hV t₀ _⟩
    · intro u s₁ s₂ p₁ p₂ hp₁ hp₂ hkp₁ hkp₂
      rcases (mem_czfUnion_iff hV).mp hp₁ with hp₁g | hp₁t <;>
        rcases (mem_czfUnion_iff hV).mp hp₂ with hp₂g | hp₂t
      · obtain ⟨u₁, _, rfl⟩ := (mem_czfImage_iff hV).mp hp₁g
        obtain ⟨u₂, _, rfl⟩ := (mem_czfImage_iff hV).mp hp₂g
        obtain ⟨rfl, rfl⟩ :=
          isKuratowskiPair_inj hV hkp₁ (isKuratowskiPair_czfKuratowskiPair hV u₁ _)
        obtain ⟨hu, rfl⟩ :=
          isKuratowskiPair_inj hV hkp₂ (isKuratowskiPair_czfKuratowskiPair hV u₂ _)
        subst hu; rfl
      · obtain ⟨u₁, hu₁t₀, rfl⟩ := (mem_czfImage_iff hV).mp hp₁g
        rw [(mem_czfSingleton_iff hV).mp hp₂t] at hkp₂
        obtain ⟨rfl, _⟩ := isKuratowskiPair_inj hV hkp₁ (isKuratowskiPair_czfKuratowskiPair hV u₁ _)
        obtain ⟨rfl, _⟩ := isKuratowskiPair_inj hV hkp₂ (isKuratowskiPair_czfKuratowskiPair hV t₀ _)
        exact (hV.notMem_self t₀ hu₁t₀).elim
      · obtain ⟨u₂, hu₂t₀, rfl⟩ := (mem_czfImage_iff hV).mp hp₂g
        rw [(mem_czfSingleton_iff hV).mp hp₁t] at hkp₁
        obtain ⟨rfl, _⟩ := isKuratowskiPair_inj hV hkp₁ (isKuratowskiPair_czfKuratowskiPair hV t₀ _)
        obtain ⟨rfl, _⟩ := isKuratowskiPair_inj hV hkp₂ (isKuratowskiPair_czfKuratowskiPair hV u₂ _)
        exact (hV.notMem_self t₀ hu₂t₀).elim
      · rw [(mem_czfSingleton_iff hV).mp hp₁t] at hkp₁
        rw [(mem_czfSingleton_iff hV).mp hp₂t] at hkp₂
        obtain ⟨_, rfl⟩ := isKuratowskiPair_inj hV hkp₁ (isKuratowskiPair_czfKuratowskiPair hV t₀ _)
        obtain ⟨_, rfl⟩ := isKuratowskiPair_inj hV hkp₂ (isKuratowskiPair_czfKuratowskiPair hV t₀ _)
        rfl
    · intro u s p _ hpf hkp b hbs
      rcases (mem_czfUnion_iff hV).mp hpf with hpg | hpt
      · obtain ⟨u', _, rfl⟩ := (mem_czfImage_iff hV).mp hpg
        obtain ⟨huu', hs_eq⟩ :=
          isKuratowskiPair_inj hV hkp (isKuratowskiPair_czfKuratowskiPair hV u' _)
        obtain ⟨s₀, p₀, hp₀F, hkp₀, hbs₀⟩ := (hgVal_mem u' b).mp (hs_eq ▸ hbs)
        obtain ⟨f', hf'F, hp₀f'⟩ := (mem_czfSUnion_iff hV).mp hp₀F
        obtain ⟨t', hw', hf'⟩ := hF_mem f' hf'F
        obtain ⟨u'', hu''t', _, hkp''⟩ := hf'.2.1.1 p₀ hp₀f'
        obtain ⟨hu_eq, hs₀_eq⟩ := isKuratowskiPair_inj hV hkp₀ hkp''
        have hkp₀' : IsKuratowskiPair p₀ u'' s₀ := by rw [← hu_eq]; exact hkp₀
        obtain ⟨Y, hΦbY, hY⟩ := hf'.2.2 u'' s₀ p₀ hu''t' hp₀f' hkp₀' b hbs₀
        refine ⟨Y, hΦbY, fun y hyY ↦ ?_⟩
        obtain ⟨v, hvu'', s', p', hp'f', hkp', hys'⟩ := hY y hyY
        have hvt₀ : v ∈ t₀ :=
          (mem_czfSUnion_iff hV).mpr ⟨t', (hTF_mem t' f' hw').1, hf'.1 hu''t' hvu''⟩
        have hp'F : p' ∈ F_all := (mem_czfSUnion_iff hV).mpr ⟨f', hf'F, hp'f'⟩
        exact ⟨v, huu'.symm ▸ hu_eq ▸ hvu'', gVal v, czfKuratowskiPair hV v (gVal v),
          (mem_czfUnion_iff hV).mpr (Or.inl ((mem_czfImage_iff hV).mpr ⟨v, hvt₀, rfl⟩)),
          isKuratowskiPair_czfKuratowskiPair hV v _, (hgVal_mem v y).mpr ⟨s', p', hp'F, hkp', hys'⟩⟩
      · rw [(mem_czfSingleton_iff hV).mp hpt] at hkp
        obtain ⟨rfl, rfl⟩ :=
          isKuratowskiPair_inj hV hkp (isKuratowskiPair_czfKuratowskiPair hV t₀ _)
        rw [(mem_czfSingleton_iff hV).mp hbs]
        refine ⟨X, hΦaX, fun z hzX ↦ ?_⟩
        obtain ⟨w, hwW, t', f', hweq, _, u', hu't', s', p', hp'f', hkp', hzs'⟩ := hW₁ z hzX
        rw [hweq] at hwW
        have hu't₀ : u' ∈ t₀ := (mem_czfSUnion_iff hV).mpr ⟨t', (hTF_mem t' f' hwW).1, hu't'⟩
        have hp'F : p' ∈ F_all := (mem_czfSUnion_iff hV).mpr ⟨f', (hTF_mem t' f' hwW).2, hp'f'⟩
        exact ⟨u', hu't₀, gVal u', czfKuratowskiPair hV u' (gVal u'),
          (mem_czfUnion_iff hV).mpr (Or.inl ((mem_czfImage_iff hV).mpr ⟨u', hu't₀, rfl⟩)),
          isKuratowskiPair_czfKuratowskiPair hV u' _,
          (hgVal_mem u' z).mpr ⟨s', p', hp'F, hkp', hzs'⟩⟩
  exact ⟨t, f, hPhi, t₀, (mem_czfUnion_iff hV).mpr (Or.inr ((mem_czfSingleton_iff hV).mpr rfl)),
    czfSingleton hV a, czfKuratowskiPair hV t₀ (czfSingleton hV a),
    (mem_czfUnion_iff hV).mpr (Or.inr ((mem_czfSingleton_iff hV).mpr rfl)),
    isKuratowskiPair_czfKuratowskiPair hV t₀ _, (mem_czfSingleton_iff hV).mpr rfl⟩

/-- **Class Inductive Definition Theorem ($\mathrm{CZF}^-$)**: for any class `Φ : V → V → Prop` of
ordered pairs, there exists a least `Φ`-closed class `I : Set V`. -/
theorem ModelsCZFMinus.exists_least_indClosed {V : Type u} [Membership V V]
    (hV : ModelsCZFMinus V) (Φ : V → V → Prop) :
    ∃ I : Set V, IsIndClosed Φ I ∧ ∀ A : Set V, IsIndClosed Φ A → I ⊆ A :=
  ⟨indClass V Φ, hV.indClass_isIndClosed Φ, fun _ hA ↦ hV.indClass_subset_of_isIndClosed hA⟩

end CIDT

/-! ### Weak Regularity, Bounded Induction Scheme, and $\mathcal{P}_{\mathrm{fin}}$ -/

section SIDT

/-- A set `c : V` is *weakly regular* if it is transitive, inhabited, and reflects every total
set-relation `R ⊆ u × c` (`u ∈ c`) into some element `v ∈ c` covering all `x ∈ u`. -/
def IsWeaklyRegularSet {V : Type u} [Membership V V] (c : V) : Prop :=
  IsTransitiveSet c ∧ (∃ z : V, z ∈ c) ∧
  ∀ u R : V, u ∈ c →
    (∀ p : V, p ∈ R → ∃ x : V, x ∈ u ∧ ∃ y : V, y ∈ c ∧ IsKuratowskiPair p x y) →
    (∀ x : V, x ∈ u → ∃ y : V, ∃ p : V, p ∈ R ∧ IsKuratowskiPair p x y) →
    ∃ v : V, v ∈ c ∧ ∀ x : V, x ∈ u → ∃ y : V, y ∈ v ∧ ∃ p : V, p ∈ R ∧ IsKuratowskiPair p x y

/-- Weak Regular Extension Axiom (`wREA`): every set is a subset of a weakly regular set. -/
def ModelsWREA (V : Type u) [Membership V V] : Prop :=
  ∀ s : V, ∃ c : V, IsWeaklyRegularSet c ∧ ∀ x : V, x ∈ s → x ∈ c

/-- A class `K : Set V` is a *bound* for an inductive definition `Φ : V → V → Prop` if for every
`(x, X) ∈ Φ` there exist `k ∈ K` and an onto set-function `f : k ↠ X`. -/
def IsIndBound {V : Type u} [Membership V V] (Φ : V → V → Prop) (K : Set V) : Prop :=
  ∀ x X : V, Φ x X → ∃ k : V, k ∈ K ∧ ∃ f : V, IsSetSurjection V f k X

/-- An inductive definition `Φ : V → V → Prop` is *bounded* if `{x | Φ x X}` is a set for every
set `X : V` and `Φ` is bounded by some set `K : V`. -/
def IsBoundedIndDef {V : Type u} [Membership V V] (Φ : V → V → Prop) : Prop :=
  (∀ X : V, ∃ s : V, ∀ x : V, x ∈ s ↔ Φ x X) ∧ ∃ K : V, IsIndBound Φ {k : V | k ∈ K}

private def IsRecFun {V : Type u} [Membership V V] (step : V → V) (t g : V) : Prop :=
  IsTransitiveSet t ∧
  ((∀ p : V, p ∈ g → ∃ u : V, u ∈ t ∧ ∃ s : V, IsKuratowskiPair p u s) ∧
   (∀ u : V, u ∈ t → ∃ s p : V, p ∈ g ∧ IsKuratowskiPair p u s) ∧
   (∀ u s₁ s₂ p₁ p₂ : V, p₁ ∈ g → p₂ ∈ g →
     IsKuratowskiPair p₁ u s₁ → IsKuratowskiPair p₂ u s₂ → s₁ = s₂)) ∧
  ∀ u s p : V, u ∈ t → p ∈ g → IsKuratowskiPair p u s →
    ∃ S : V, (∀ z : V, z ∈ S ↔ ∃ v : V, v ∈ u ∧ ∃ s' p' : V,
      p' ∈ g ∧ IsKuratowskiPair p' v s' ∧ z ∈ s') ∧ s = step S

private lemma recFun_agree {V : Type u} [Membership V V] (hV : ModelsCZFMinus V) (step : V → V)
    {t₁ g₁ t₂ g₂ : V} (h₁ : IsRecFun step t₁ g₁) (h₂ : IsRecFun step t₂ g₂) :
    ∀ u : V, u ∈ t₁ → u ∈ t₂ → ∀ s₁ s₂ p₁ p₂ : V,
      p₁ ∈ g₁ → p₂ ∈ g₂ → IsKuratowskiPair p₁ u s₁ → IsKuratowskiPair p₂ u s₂ → s₁ = s₂ := by
  refine hV.setInduction (fun u ↦ u ∈ t₁ → u ∈ t₂ → ∀ s₁ s₂ p₁ p₂ : V,
    p₁ ∈ g₁ → p₂ ∈ g₂ → IsKuratowskiPair p₁ u s₁ → IsKuratowskiPair p₂ u s₂ → s₁ = s₂) ?_
  intro u ih hut₁ hut₂ s₁ s₂ p₁ p₂ hp₁ hp₂ hkp₁ hkp₂
  obtain ⟨S₁, hS₁, rfl⟩ := h₁.2.2 u s₁ p₁ hut₁ hp₁ hkp₁
  obtain ⟨S₂, hS₂, rfl⟩ := h₂.2.2 u s₂ p₂ hut₂ hp₂ hkp₂
  congr 1; apply hV.ext; intro z; rw [hS₁ z, hS₂ z]; constructor
  · rintro ⟨v, hvu, s₁', p₁', hp₁', hkp₁', hzs₁'⟩
    obtain ⟨s₂', p₂', hp₂', hkp₂'⟩ := h₂.2.1.2.1 v (h₂.1 hut₂ hvu)
    rw [ih v hvu (h₁.1 hut₁ hvu) (h₂.1 hut₂ hvu) s₁' s₂' p₁' p₂' hp₁' hp₂' hkp₁' hkp₂'] at hzs₁'
    exact ⟨v, hvu, s₂', p₂', hp₂', hkp₂', hzs₁'⟩
  · rintro ⟨v, hvu, s₂', p₂', hp₂', hkp₂', hzs₂'⟩
    obtain ⟨s₁', p₁', hp₁', hkp₁'⟩ := h₁.2.1.2.1 v (h₁.1 hut₁ hvu)
    rw [← ih v hvu (h₁.1 hut₁ hvu) (h₂.1 hut₂ hvu) s₁' s₂' p₁' p₂' hp₁' hp₂' hkp₁' hkp₂'] at hzs₂'
    exact ⟨v, hvu, s₁', p₁', hp₁', hkp₁', hzs₂'⟩

private lemma union_recFun {V : Type u} [Membership V V] (hV : ModelsCZFMinus V) (step : V → V)
    {W : V} (hW : ∀ w : V, w ∈ W → ∃ t' g' : V,
      w = czfKuratowskiPair hV t' g' ∧ IsRecFun step t' g') :
    ∃ T₀ G₀ : V, IsRecFun step T₀ G₀ ∧
      ∀ t' g' : V, czfKuratowskiPair hV t' g' ∈ W →
        (∀ x : V, x ∈ t' → x ∈ T₀) ∧ (∀ p : V, p ∈ g' → p ∈ G₀) := by
  obtain ⟨T_fam, G_fam, hTG_mem, hT_mem, hG_mem⟩ := unpackPairSet hV hW
  let T₀ := czfSUnion hV T_fam
  let G₀ := czfSUnion hV G_fam
  have hG₀_uniq : ∀ u s₁ s₂ p₁ p₂ : V, p₁ ∈ G₀ → p₂ ∈ G₀ →
      IsKuratowskiPair p₁ u s₁ → IsKuratowskiPair p₂ u s₂ → s₁ = s₂ := by
    intro u s₁ s₂ p₁ p₂ hp₁ hp₂ hkp₁ hkp₂
    obtain ⟨g₁, hg₁G, hp₁g₁⟩ := (mem_czfSUnion_iff hV).mp hp₁
    obtain ⟨t₁, _, hg₁⟩ := hG_mem g₁ hg₁G
    obtain ⟨g₂, hg₂G, hp₂g₂⟩ := (mem_czfSUnion_iff hV).mp hp₂
    obtain ⟨t₂, _, hg₂⟩ := hG_mem g₂ hg₂G
    obtain ⟨u₁, hu₁t₁, _, hkp₁'⟩ := hg₁.2.1.1 p₁ hp₁g₁
    obtain ⟨huu₁, _⟩ := isKuratowskiPair_inj hV hkp₁ hkp₁'
    obtain ⟨u₂, hu₂t₂, _, hkp₂'⟩ := hg₂.2.1.1 p₂ hp₂g₂
    obtain ⟨huu₂, _⟩ := isKuratowskiPair_inj hV hkp₂ hkp₂'
    exact recFun_agree hV step hg₁ hg₂ u (huu₁ ▸ hu₁t₁) (huu₂ ▸ hu₂t₂) s₁ s₂ p₁ p₂
      hp₁g₁ hp₂g₂ hkp₁ hkp₂
  refine ⟨T₀, G₀, ⟨?_, ⟨?_, ?_, hG₀_uniq⟩, ?_⟩, fun t' g' hw ↦ ?_⟩
  · intro u v hu hvu; obtain ⟨t', ht'T, hut'⟩ := (mem_czfSUnion_iff hV).mp hu
    obtain ⟨g', _, hg'⟩ := hT_mem t' ht'T
    exact (mem_czfSUnion_iff hV).mpr ⟨t', ht'T, hg'.1 hut' hvu⟩
  · intro p hpG₀; obtain ⟨g', hg'G, hpg'⟩ := (mem_czfSUnion_iff hV).mp hpG₀
    obtain ⟨t', hw', hg'⟩ := hG_mem g' hg'G; obtain ⟨u, hut', s, hkp⟩ := hg'.2.1.1 p hpg'
    exact ⟨u, (mem_czfSUnion_iff hV).mpr ⟨t', (hTG_mem t' g' hw').1, hut'⟩, s, hkp⟩
  · intro u huT₀; obtain ⟨t', ht'T, hut'⟩ := (mem_czfSUnion_iff hV).mp huT₀
    obtain ⟨g', hw', hg'⟩ := hT_mem t' ht'T; obtain ⟨s, p, hpg', hkp⟩ := hg'.2.1.2.1 u hut'
    exact ⟨s, p, (mem_czfSUnion_iff hV).mpr ⟨g', (hTG_mem t' g' hw').2, hpg'⟩, hkp⟩
  · intro u s p _ hpG₀ hkp
    obtain ⟨g', hg'G, hpg'⟩ := (mem_czfSUnion_iff hV).mp hpG₀
    obtain ⟨t', _, hg'⟩ := hG_mem g' hg'G
    obtain ⟨u', hu't', _, hkp'⟩ := hg'.2.1.1 p hpg'
    obtain ⟨huu', _⟩ := isKuratowskiPair_inj hV hkp hkp'
    obtain ⟨S, hS, rfl⟩ := hg'.2.2 u' s p hu't' hpg' (huu' ▸ hkp)
    refine ⟨S, fun z ↦ ?_, rfl⟩; rw [hS z]; constructor
    · rintro ⟨v, hvu', s', p', hp'g', hkp'', hzs'⟩
      exact ⟨v, huu' ▸ hvu', s', p', (mem_czfSUnion_iff hV).mpr ⟨g', hg'G, hp'g'⟩, hkp'', hzs'⟩
    · rintro ⟨v, hvu, s', p', hp'G₀, hkp'', hzs'⟩
      have hvu' : v ∈ u' := huu' ▸ hvu
      obtain ⟨s'', p'', hp''g', hkp'''⟩ := hg'.2.1.2.1 v (hg'.1 hu't' hvu')
      have hp''G₀ : p'' ∈ G₀ := (mem_czfSUnion_iff hV).mpr ⟨g', hg'G, hp''g'⟩
      rw [hG₀_uniq v s' s'' p' p'' hp'G₀ hp''G₀ hkp'' hkp'''] at hzs'
      exact ⟨v, hvu', s'', p'', hp''g', hkp''', hzs'⟩
  · exact ⟨fun x hx ↦ (mem_czfSUnion_iff hV).mpr ⟨t', (hTG_mem t' g' hw).1, hx⟩,
      fun p hp ↦ (mem_czfSUnion_iff hV).mpr ⟨g', (hTG_mem t' g' hw).2, hp⟩⟩

private lemma exists_recFun_at {V : Type u} [Membership V V] (hV : ModelsCZFMinus V)
    (step : V → V) : ∀ c : V, ∃ t g : V, c ∈ t ∧ IsRecFun step t g := by
  refine hV.setInduction (fun c ↦ ∃ t g : V, c ∈ t ∧ IsRecFun step t g) ?_
  intro c ih
  let WRel : V → V → Prop := fun d w ↦ ∃ t' g' : V, w = czfKuratowskiPair hV t' g' ∧
    d ∈ t' ∧ IsRecFun step t' g'
  obtain ⟨W, hW₁, hW₂⟩ := hV.strongCollection WRel c fun d hdc ↦
    let ⟨t', g', hdt', hg'⟩ := ih d hdc; ⟨czfKuratowskiPair hV t' g', t', g', rfl, hdt', hg'⟩
  obtain ⟨t₀, g₀, hg₀, hTG_sub⟩ := union_recFun hV step (W := W) fun w hwW ↦
    let ⟨_, _, t', g', hweq, _, hg'⟩ := hW₂ w hwW; ⟨t', g', hweq, hg'⟩
  have hc_sub : ∀ d : V, d ∈ c → d ∈ t₀ := fun d hdc ↦
    let ⟨w, hwW, t', g', hweq, hdt', _⟩ := hW₁ d hdc; (hTG_sub t' g' (hweq ▸ hwW)).1 d hdt'
  let S_c := czfSUnion hV (czfImage hV c (setFunApp hV g₀))
  have hS_c_mem : ∀ z : V, z ∈ S_c ↔
      ∃ d : V, d ∈ c ∧ ∃ s p : V, p ∈ g₀ ∧ IsKuratowskiPair p d s ∧ z ∈ s := by
    intro z; rw [mem_czfSUnion_iff]; constructor
    · rintro ⟨s, hs, hzs⟩; obtain ⟨d, hdc, rfl⟩ := (mem_czfImage_iff hV).mp hs
      obtain ⟨s', p, hpg₀, hkp⟩ := hg₀.2.1.2.1 d (hc_sub d hdc)
      exact ⟨d, hdc, s', p, hpg₀, hkp, (setFunApp_eq hV (hg₀.2.1.2.2 d) hpg₀ hkp) ▸ hzs⟩
    · rintro ⟨d, hdc, s, p, hpg₀, hkp, hzs⟩
      exact ⟨setFunApp hV g₀ d, (mem_czfImage_iff hV).mpr ⟨d, hdc, rfl⟩,
        (setFunApp_eq hV (hg₀.2.1.2.2 d) hpg₀ hkp).symm ▸ hzs⟩
  let val_c := step S_c
  let t := czfUnion hV t₀ (czfSingleton hV c)
  let g := czfUnion hV g₀ (czfSingleton hV (czfKuratowskiPair hV c val_c))
  have hval_agree : ∀ s p : V, p ∈ g₀ → IsKuratowskiPair p c s → s = val_c := by
    intro s p hpg₀ hkp
    obtain ⟨u, hut₀, _, hkp'⟩ := hg₀.2.1.1 p hpg₀
    obtain ⟨hcu, _⟩ := isKuratowskiPair_inj hV hkp hkp'
    obtain ⟨S, hS, rfl⟩ := hg₀.2.2 u s p hut₀ hpg₀ (hcu ▸ hkp)
    congr 1; apply hV.ext; intro z; rw [hS z, hS_c_mem z]; constructor
    · rintro ⟨v, hvu, s', p', hp'g₀, hkp_v, hzs'⟩
      exact ⟨v, hcu ▸ hvu, s', p', hp'g₀, hkp_v, hzs'⟩
    · rintro ⟨d, hdc, s', p', hp'g₀, hkp_d, hzs'⟩
      exact ⟨d, hcu ▸ hdc, s', p', hp'g₀, hkp_d, hzs'⟩
  refine ⟨t, g, (mem_czfUnion_iff hV).mpr (Or.inr ((mem_czfSingleton_iff hV).mpr rfl)),
    ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x y hx hyx; rw [mem_czfUnion_iff]
    rcases (mem_czfUnion_iff hV).mp hx with hxt₀ | hxc
    · exact Or.inl (hg₀.1 hxt₀ hyx)
    · rw [(mem_czfSingleton_iff hV).mp hxc] at hyx; exact Or.inl (hc_sub y hyx)
  · intro p hpg; rcases (mem_czfUnion_iff hV).mp hpg with hpg₀ | hpc
    · obtain ⟨u, hut₀, s, hkp⟩ := hg₀.2.1.1 p hpg₀
      exact ⟨u, (mem_czfUnion_iff hV).mpr (Or.inl hut₀), s, hkp⟩
    · rw [(mem_czfSingleton_iff hV).mp hpc]
      exact ⟨c, (mem_czfUnion_iff hV).mpr (Or.inr ((mem_czfSingleton_iff hV).mpr rfl)), val_c,
        isKuratowskiPair_czfKuratowskiPair hV c val_c⟩
  · intro u hut; rcases (mem_czfUnion_iff hV).mp hut with hut₀ | huc
    · obtain ⟨s, p, hpg₀, hkp⟩ := hg₀.2.1.2.1 u hut₀
      exact ⟨s, p, (mem_czfUnion_iff hV).mpr (Or.inl hpg₀), hkp⟩
    · rw [(mem_czfSingleton_iff hV).mp huc]
      exact ⟨val_c, czfKuratowskiPair hV c val_c,
        (mem_czfUnion_iff hV).mpr (Or.inr ((mem_czfSingleton_iff hV).mpr rfl)),
        isKuratowskiPair_czfKuratowskiPair hV c val_c⟩
  · intro u s₁ s₂ p₁ p₂ hp₁ hp₂ hkp₁ hkp₂
    rcases (mem_czfUnion_iff hV).mp hp₁ with hp₁g₀ | hp₁c <;>
      rcases (mem_czfUnion_iff hV).mp hp₂ with hp₂g₀ | hp₂c
    · exact hg₀.2.1.2.2 u s₁ s₂ p₁ p₂ hp₁g₀ hp₂g₀ hkp₁ hkp₂
    · rw [(mem_czfSingleton_iff hV).mp hp₂c] at hkp₂
      obtain ⟨rfl, rfl⟩ := isKuratowskiPair_inj hV hkp₂ (isKuratowskiPair_czfKuratowskiPair hV c _)
      exact hval_agree s₁ p₁ hp₁g₀ hkp₁
    · rw [(mem_czfSingleton_iff hV).mp hp₁c] at hkp₁
      obtain ⟨rfl, rfl⟩ := isKuratowskiPair_inj hV hkp₁ (isKuratowskiPair_czfKuratowskiPair hV c _)
      exact (hval_agree s₂ p₂ hp₂g₀ hkp₂).symm
    · rw [(mem_czfSingleton_iff hV).mp hp₁c] at hkp₁
      rw [(mem_czfSingleton_iff hV).mp hp₂c] at hkp₂
      obtain ⟨_, rfl⟩ := isKuratowskiPair_inj hV hkp₁ (isKuratowskiPair_czfKuratowskiPair hV c _)
      obtain ⟨_, rfl⟩ := isKuratowskiPair_inj hV hkp₂ (isKuratowskiPair_czfKuratowskiPair hV c _)
      rfl
  · intro u s p _ hpg hkp; rcases (mem_czfUnion_iff hV).mp hpg with hpg₀ | hpc
    · obtain ⟨u', hu't₀, _, hkp'⟩ := hg₀.2.1.1 p hpg₀
      obtain ⟨huu', _⟩ := isKuratowskiPair_inj hV hkp hkp'
      obtain ⟨S, hS, rfl⟩ := hg₀.2.2 u' s p hu't₀ hpg₀ (huu' ▸ hkp)
      refine ⟨S, fun z ↦ ?_, rfl⟩; rw [hS z]; constructor
      · rintro ⟨v, hvu', s', p', hp'g₀, hkp'', hzs'⟩
        exact ⟨v, huu' ▸ hvu', s', p', (mem_czfUnion_iff hV).mpr (Or.inl hp'g₀), hkp'', hzs'⟩
      · rintro ⟨v, hvu, s', p', hp'g, hkp'', hzs'⟩
        have hvu' : v ∈ u' := huu' ▸ hvu
        rcases (mem_czfUnion_iff hV).mp hp'g with hp'g₀ | hp'c
        · exact ⟨v, hvu', s', p', hp'g₀, hkp'', hzs'⟩
        · rw [(mem_czfSingleton_iff hV).mp hp'c] at hkp''
          obtain ⟨hvc, hs'val⟩ :=
            isKuratowskiPair_inj hV hkp'' (isKuratowskiPair_czfKuratowskiPair hV c _)
          have hcu' : c ∈ u' := hvc ▸ hvu'
          obtain ⟨s₀, p₀, hp₀g₀, hkp₀⟩ := hg₀.2.1.2.1 c (hg₀.1 hu't₀ hcu')
          rw [hs'val, ← hval_agree s₀ p₀ hp₀g₀ hkp₀] at hzs'
          exact ⟨c, hcu', s₀, p₀, hp₀g₀, hkp₀, hzs'⟩
    · rw [(mem_czfSingleton_iff hV).mp hpc] at hkp
      obtain ⟨huc, hsval⟩ :=
        isKuratowskiPair_inj hV hkp (isKuratowskiPair_czfKuratowskiPair hV c _)
      refine ⟨S_c, fun z ↦ ?_, hsval⟩; rw [hS_c_mem z]; constructor
      · rintro ⟨d, hdc, s', p', hp'g₀, hkp', hzs'⟩
        exact ⟨d, huc ▸ hdc, s', p', (mem_czfUnion_iff hV).mpr (Or.inl hp'g₀), hkp', hzs'⟩
      · rintro ⟨d, hdu, s', p', hp'g, hkp', hzs'⟩
        have hdc : d ∈ c := huc ▸ hdu
        rcases (mem_czfUnion_iff hV).mp hp'g with hp'g₀ | hp'c
        · exact ⟨d, hdc, s', p', hp'g₀, hkp', hzs'⟩
        · rw [(mem_czfSingleton_iff hV).mp hp'c] at hkp'
          obtain ⟨hd_eq, _⟩ :=
            isKuratowskiPair_inj hV hkp' (isKuratowskiPair_czfKuratowskiPair hV c _)
          exact (hV.notMem_self c (hd_eq ▸ hdc)).elim

private lemma exists_recFun_on {V : Type u} [Membership V V] (hV : ModelsCZFMinus V)
    (step : V → V) (C : V) :
    ∃ T G : V, IsRecFun step T G ∧ ∀ c : V, c ∈ C → c ∈ T := by
  let WRel : V → V → Prop := fun c w ↦ ∃ t' g' : V, w = czfKuratowskiPair hV t' g' ∧
    c ∈ t' ∧ IsRecFun step t' g'
  obtain ⟨W, hW₁, hW₂⟩ := hV.strongCollection WRel C fun c _ ↦
    let ⟨t', g', hct', hg'⟩ := exists_recFun_at hV step c
    ⟨czfKuratowskiPair hV t' g', t', g', rfl, hct', hg'⟩
  obtain ⟨T, G, hTG, hsub⟩ := union_recFun hV step (W := W) fun w hwW ↦
    let ⟨_, _, t', g', hweq, _, hg'⟩ := hW₂ w hwW; ⟨t', g', hweq, hg'⟩
  exact ⟨T, G, hTG, fun c hcC ↦
    let ⟨w, hwW, t', g', hweq, hct', _⟩ := hW₁ c hcC; (hsub t' g' (hweq ▸ hwW)).1 c hct'⟩

/-- **Set Inductive Definition Theorem** ($\mathrm{CZF} + \mathrm{wREA}$): if `Φ : V → V → Prop`
is a bounded inductive definition, then `indClass V Φ` is a set in `V`. -/
theorem ModelsCZF.indClass_isSet_of_isBounded {V : Type u} [Membership V V]
    (hV : ModelsCZF V) (hW : ModelsWREA V) {Φ : V → V → Prop} (hΦ : IsBoundedIndDef Φ) :
    ∃ s : V, ∀ x : V, x ∈ s ↔ x ∈ indClass V Φ := by
  let hM := hV.toModelsCZFMinus
  obtain ⟨hPreSet, K, hBound⟩ := hΦ
  let preSet : V → V := fun X ↦ Classical.choose (hPreSet X)
  have hpreSet_mem : ∀ X a : V, a ∈ preSet X ↔ Φ a X := fun X a ↦
    Classical.choose_spec (hPreSet X) a
  let ranSet : V → V → V := fun S g ↦
    czfRestrictedSep hM (Delta0Formula.exPairFst 1 0 (Delta0Formula.eq 0 0)) S ![g]
  have hranSet_mem : ∀ S g y : V, y ∈ ranSet S g ↔
      y ∈ S ∧ ∃ x q : V, q ∈ g ∧ IsKuratowskiPair q x y := by
    intro S g y; dsimp only [ranSet]
    rw [mem_czfRestrictedSep_iff, Delta0Formula.realize_exPairFst]
    simp only [Delta0Formula.realize_eq, and_true, Fin.cons_zero, finCons1]; rfl
  let step : V → V := fun S ↦
    czfSUnion hM (czfImage hM K fun k ↦
      czfSUnion hM (czfImage hM (czfFunSpace hV k S) fun g ↦ preSet (ranSet S g)))
  have hstep_mem : ∀ S a : V, a ∈ step S ↔ ∃ X : V, Φ a X ∧ ∀ z : V, z ∈ X → z ∈ S := by
    intro S a; dsimp only [step]; rw [mem_czfSUnion_iff]; constructor
    · rintro ⟨B, hB, haB⟩
      obtain ⟨k, _, rfl⟩ := (mem_czfImage_iff hM).mp hB
      obtain ⟨A, hA, haA⟩ := (mem_czfSUnion_iff hM).mp haB
      obtain ⟨g, _, rfl⟩ := (mem_czfImage_iff hM).mp hA
      exact ⟨ranSet S g, (hpreSet_mem _ _).mp haA, fun z hz ↦ ((hranSet_mem S g z).mp hz).1⟩
    · rintro ⟨X, hΦaX, hXS⟩
      obtain ⟨k, hkK, g, hg_fun, hg_onto⟩ := hBound a X hΦaX
      have hg_S : IsSetFunction V g k S :=
        ⟨fun p hpg ↦ let ⟨x, hxk, y, hyX, hkp⟩ := hg_fun.1 p hpg; ⟨x, hxk, y, hXS y hyX, hkp⟩,
         fun x hxk ↦ let ⟨p, hpf, y, hyX, hkp⟩ := hg_fun.2.1 x hxk; ⟨p, hpf, y, hXS y hyX, hkp⟩,
         fun p₁ p₂ x y₁ y₂ h₁ h₂ hx _ _ hkp₁ hkp₂ ↦
           hg_fun.2.2 p₁ p₂ x y₁ y₂ h₁ h₂ hx
             (let ⟨_, _, _, hy, h⟩ := hg_fun.1 p₁ h₁; (isKuratowskiPair_inj hM hkp₁ h).2 ▸ hy)
             (let ⟨_, _, _, hy, h⟩ := hg_fun.1 p₂ h₂; (isKuratowskiPair_inj hM hkp₂ h).2 ▸ hy)
             hkp₁ hkp₂⟩
      have hran_eq : ranSet S g = X := by
        apply hM.ext; intro y; rw [hranSet_mem]; constructor
        · rintro ⟨_, x, q, hqg, hkp⟩
          obtain ⟨_, _, y', hy'X, hkp'⟩ := hg_fun.1 q hqg
          exact (isKuratowskiPair_inj hM hkp hkp').2 ▸ hy'X
        · intro hyX; obtain ⟨x, _, q, hqg, hkp⟩ := hg_onto y hyX; exact ⟨hXS y hyX, x, q, hqg, hkp⟩
      refine ⟨czfSUnion hM (czfImage hM (czfFunSpace hV k S) fun g' ↦ preSet (ranSet S g')),
        (mem_czfImage_iff hM).mpr ⟨k, hkK, rfl⟩,
        (mem_czfSUnion_iff hM).mpr ⟨preSet (ranSet S g),
          (mem_czfImage_iff hM).mpr ⟨g, (mem_czfFunSpace_iff hV).mpr hg_S, rfl⟩,
          (hpreSet_mem _ _).mpr (hran_eq.symm ▸ hΦaX)⟩⟩
  obtain ⟨C, hC_wreg, hK_sub⟩ := hW K
  obtain ⟨T, G, hG, hC_sub⟩ := exists_recFun_on hM step C
  let I_tot := czfSUnion hM (czfImage hM C (setFunApp hM G))
  have hI_mem : ∀ a : V, a ∈ I_tot ↔
      ∃ c : V, c ∈ C ∧ ∃ s p : V, p ∈ G ∧ IsKuratowskiPair p c s ∧ a ∈ s := by
    intro a; rw [mem_czfSUnion_iff]; constructor
    · rintro ⟨s, hs, has⟩; obtain ⟨c, hcC, rfl⟩ := (mem_czfImage_iff hM).mp hs
      obtain ⟨s', p, hpG, hkp⟩ := hG.2.1.2.1 c (hC_sub c hcC)
      exact ⟨c, hcC, s', p, hpG, hkp, (setFunApp_eq hM (hG.2.1.2.2 c) hpG hkp) ▸ has⟩
    · rintro ⟨c, hcC, s, p, hpG, hkp, has⟩
      exact ⟨setFunApp hM G c, (mem_czfImage_iff hM).mpr ⟨c, hcC, rfl⟩,
        (setFunApp_eq hM (hG.2.1.2.2 c) hpG hkp).symm ▸ has⟩
  have hI_sub : ∀ x : V, x ∈ I_tot → x ∈ indClass V Φ := by
    have hrec_ind : ∀ c : V, c ∈ T → ∀ s p : V,
        p ∈ G → IsKuratowskiPair p c s → ∀ a : V, a ∈ s → a ∈ indClass V Φ := by
      refine hM.setInduction (fun c ↦ c ∈ T → ∀ s p : V,
        p ∈ G → IsKuratowskiPair p c s → ∀ a : V, a ∈ s → a ∈ indClass V Φ) ?_
      intro c ih hcT s p hpG hkp a has
      obtain ⟨S, hS, rfl⟩ := hG.2.2 c s p hcT hpG hkp
      obtain ⟨X, hΦaX, hXS⟩ := (hstep_mem S a).mp has
      refine hM.indClass_isIndClosed Φ a X hΦaX fun z hzX ↦ ?_
      obtain ⟨v, hvc, s', p', hp'G, hkp', hzs'⟩ := (hS z).mp (hXS z hzX)
      exact ih v hvc (hG.1 hcT hvc) s' p' hp'G hkp' z hzs'
    intro a haI; obtain ⟨c, hcC, s, p, hpG, hkp, has⟩ := (hI_mem a).mp haI
    exact hrec_ind c (hC_sub c hcC) s p hpG hkp a has
  have hI_closed : IsIndClosed Φ {a : V | a ∈ I_tot} := by
    intro a X hΦaX hXI
    obtain ⟨k, hkK, g, hg_fun, hg_onto⟩ := hBound a X hΦaX
    let φ_R : Delta0Formula 4 :=
      Delta0Formula.exPairSnd 2 0 (Delta0Formula.exPairSnd 4 2 (Delta0Formula.mem 1 0))
    let R := czfProdSep hM k C φ_R ![g, G]
    have hR_mem : ∀ p : V, p ∈ R ↔
        ∃ x d : V, x ∈ k ∧ d ∈ C ∧ IsKuratowskiPair p x d ∧
          ∃ y : V, (∃ q₁ : V, q₁ ∈ g ∧ IsKuratowskiPair q₁ x y) ∧
            ∃ S : V, (∃ q₂ : V, q₂ ∈ G ∧ IsKuratowskiPair q₂ d S) ∧ y ∈ S := by
      intro p; dsimp only [R, φ_R]; rw [mem_czfProdSep_iff]
      have h1 : (![g, G] : Fin 2 → V) 1 = G := rfl
      simp only [Delta0Formula.realize_exPairSnd, Delta0Formula.realize_mem, Fin.cons_zero,
        Matrix.cons_val_zero, h1, finCons1, finCons2, finCons3, finCons4]
    obtain ⟨v, hvC, hv⟩ := hC_wreg.2.2 k R (hK_sub k hkK)
      (fun p hpR ↦ let ⟨x, d, hxk, hdC, hkp, _⟩ := (hR_mem p).mp hpR; ⟨x, hxk, d, hdC, hkp⟩)
      (fun x hxk ↦ by
        obtain ⟨q₁, hq₁g, y, hyX, hkp₁⟩ := hg_fun.2.1 x hxk
        obtain ⟨d, hdC, S, q₂, hq₂G, hkp₂, hyS⟩ := (hI_mem y).mp (hXI y hyX)
        exact ⟨d, czfKuratowskiPair hM x d, (hR_mem _).mpr
          ⟨x, d, hxk, hdC, isKuratowskiPair_czfKuratowskiPair hM x d, y, ⟨q₁, hq₁g, hkp₁⟩,
            S, ⟨q₂, hq₂G, hkp₂⟩, hyS⟩, isKuratowskiPair_czfKuratowskiPair hM x d⟩)
    obtain ⟨s_v, p_v, hp_vG, hkp_v⟩ := hG.2.1.2.1 v (hC_sub v hvC)
    obtain ⟨S_v, hS_v, rfl⟩ := hG.2.2 v s_v p_v (hC_sub v hvC) hp_vG hkp_v
    have hXS_v : ∀ y : V, y ∈ X → y ∈ S_v := by
      intro y hyX
      obtain ⟨x, hxk, q_y, hq_yg, hkp_y⟩ := hg_onto y hyX
      obtain ⟨d, hdv, p_R, hp_R, hkp_R⟩ := hv x hxk
      obtain ⟨x', d', _, _, hkp_R', y', ⟨q₁, hq₁g, hkp₁⟩, S_d, ⟨q₂, hq₂G, hkp₂⟩, hy'S_d⟩ :=
        (hR_mem p_R).mp hp_R
      obtain ⟨hxx', hdd'⟩ := isKuratowskiPair_inj hM hkp_R hkp_R'
      obtain ⟨_, _, y₁, hy₁X, hkp_y'⟩ := hg_fun.1 q_y hq_yg
      obtain ⟨_, hyy₁⟩ := isKuratowskiPair_inj hM hkp_y hkp_y'
      obtain ⟨_, _, y₂, hy₂X, hkp₁'⟩ := hg_fun.1 q₁ hq₁g
      obtain ⟨_, hyy₂⟩ := isKuratowskiPair_inj hM (hxx' ▸ hkp₁) hkp₁'
      have hy_eq := hg_fun.2.2 q_y q₁ x y₁ y₂ hq_yg hq₁g hxk hy₁X hy₂X
        (hyy₁ ▸ hkp_y) (hyy₂ ▸ hxx' ▸ hkp₁)
      have hy'_eq : y' = y := hyy₂.trans (hy_eq.symm.trans hyy₁.symm)
      exact (hS_v y).mpr ⟨d, hdv, S_d, q₂, hq₂G, hdd' ▸ hkp₂, hy'_eq ▸ hy'S_d⟩
    exact (hI_mem a).mpr ⟨v, hvC, step S_v, p_v, hp_vG, hkp_v,
      (hstep_mem S_v a).mpr ⟨X, hΦaX, hXS_v⟩⟩
  exact ⟨I_tot, fun x ↦ ⟨hI_sub x, fun hx ↦ hM.indClass_subset_of_isIndClosed hI_closed hx⟩⟩

/-- In particular, in $\mathrm{CZF} + \mathrm{wREA}$, if `Φset : V` is a set of ordered pairs
`⟨x, X⟩`, then `indClass V (fun x X ↦ ∃ p ∈ Φset, IsKuratowskiPair p x X)` is a set in `V`. -/
theorem ModelsCZF.indClass_isSet_of_set_of_wREA {V : Type u} [Membership V V]
    (hV : ModelsCZF V) (hW : ModelsWREA V) (Φset : V) :
    ∃ s : V, ∀ x : V,
      x ∈ s ↔ x ∈ indClass V (fun a X ↦ ∃ p : V, p ∈ Φset ∧ IsKuratowskiPair p a X) := by
  let hM := hV.toModelsCZFMinus
  let Φ : V → V → Prop := fun a X ↦ ∃ p : V, p ∈ Φset ∧ IsKuratowskiPair p a X
  refine hV.indClass_isSet_of_isBounded hW ⟨fun X ↦ ?_, ?_⟩
  · let sub := czfRestrictedSep hM (Delta0Formula.isSecondProj 0 1) Φset ![X]
    have htot : ∀ p : V, p ∈ sub → ∃ a : V, IsKuratowskiPair p a X := fun p hp ↦ by
      simpa [finCons1] using ((mem_czfRestrictedSep_iff hM).mp hp).2
    let s := Classical.choose (hM.strongCollection (fun p a ↦ IsKuratowskiPair p a X) sub htot)
    have hs := Classical.choose_spec
      (hM.strongCollection (fun p a ↦ IsKuratowskiPair p a X) sub htot)
    refine ⟨s, fun a ↦ ⟨fun ha ↦ ?_, fun ⟨p, hpΦ, hkp⟩ ↦ ?_⟩⟩
    · obtain ⟨p, hp_sub, hkp⟩ := hs.2 a ha
      exact ⟨p, ((mem_czfRestrictedSep_iff hM).mp hp_sub).1, hkp⟩
    · have hp_sub : p ∈ sub := (mem_czfRestrictedSep_iff hM).mpr
        ⟨hpΦ, by simp only [Delta0Formula.realize_isSecondProj, Fin.cons_zero, finCons1]
                 exact ⟨a, hkp⟩⟩
      obtain ⟨a', ha's, hkp'⟩ := hs.1 p hp_sub
      exact (isKuratowskiPair_inj hM hkp hkp').1 ▸ ha's
  · have hK_tot : ∀ p : V, p ∈ Φset → ∃ X : V, (∃ a : V, IsKuratowskiPair p a X) ∨
        ((¬ ∃ a b : V, IsKuratowskiPair p a b) ∧ X = czfEmpty hM) := fun p _ ↦ by
      classical
      by_cases h : ∃ a b : V, IsKuratowskiPair p a b
      · obtain ⟨a, b, hab⟩ := h; exact ⟨b, Or.inl ⟨a, hab⟩⟩
      · exact ⟨czfEmpty hM, Or.inr ⟨h, rfl⟩⟩
    let K := Classical.choose (hM.strongCollection _ Φset hK_tot)
    have hK := Classical.choose_spec (hM.strongCollection _ Φset hK_tot)
    refine ⟨K, fun a X ⟨p, hpΦ, hkp⟩ ↦ ?_⟩
    obtain ⟨X', hX'K, hX'⟩ := hK.1 p hpΦ
    have hX_eq : X' = X := by
      rcases hX' with ⟨_, hkp'⟩ | ⟨hnot, _⟩
      · exact (isKuratowskiPair_inj hM hkp' hkp).2
      · exact (hnot ⟨a, X, hkp⟩).elim
    subst hX_eq
    refine ⟨X', hX'K, czfImage hM X' fun z ↦ czfKuratowskiPair hM z z, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro q hq; obtain ⟨z, hzX, rfl⟩ := (mem_czfImage_iff hM).mp hq
      exact ⟨z, hzX, z, hzX, isKuratowskiPair_czfKuratowskiPair hM z z⟩
    · intro z hzX; exact ⟨czfKuratowskiPair hM z z, (mem_czfImage_iff hM).mpr ⟨z, hzX, rfl⟩,
        z, hzX, isKuratowskiPair_czfKuratowskiPair hM z z⟩
    · intro q₁ q₂ _ y₁ y₂ hq₁ hq₂ _ _ _ hkp₁ hkp₂
      obtain ⟨z₁, _, rfl⟩ := (mem_czfImage_iff hM).mp hq₁
      obtain ⟨z₂, _, rfl⟩ := (mem_czfImage_iff hM).mp hq₂
      obtain ⟨rfl, rfl⟩ :=
        isKuratowskiPair_inj hM hkp₁ (isKuratowskiPair_czfKuratowskiPair hM z₁ _)
      obtain ⟨hz, rfl⟩ :=
        isKuratowskiPair_inj hM hkp₂ (isKuratowskiPair_czfKuratowskiPair hM z₂ _)
      exact hz
    · intro z hzX; exact ⟨z, hzX, czfKuratowskiPair hM z z,
        (mem_czfImage_iff hM).mpr ⟨z, hzX, rfl⟩, isKuratowskiPair_czfKuratowskiPair hM z z⟩

/-- Inductive definition $\Phi_{\mathrm{fin}}(S)$ generating $\mathcal{P}_{\mathrm{fin}}(S)$
of finite subsets of `S`: `(∅, ∅)` together with `(U ∪ {y}, {U})` for `U ⊆ S`, `y ∈ S`. -/
def phiFin (V : Type u) [Membership V V] (S : V) (a X : V) : Prop :=
  ((∀ z : V, z ∉ a) ∧ (∀ z : V, z ∉ X)) ∨
  ∃ U y : V, (∀ z : V, z ∈ U → z ∈ S) ∧ y ∈ S ∧
    (∀ z : V, z ∈ a ↔ z ∈ U ∨ z = y) ∧ (∀ z : V, z ∈ X ↔ z = U)

/-- In $\mathrm{CZF} + \mathrm{wREA}$, the class $\mathcal{P}_{\mathrm{fin}}(S)$ of finite subsets
of any set `S : V` is a set in `V`. -/
theorem ModelsCZF.powFinSet_isSet {V : Type u} [Membership V V]
    (hV : ModelsCZF V) (hW : ModelsWREA V) (S : V) :
    ∃ s : V, ∀ x : V, x ∈ s ↔ x ∈ indClass V (phiFin V S) := by
  let hM := hV.toModelsCZFMinus
  refine hV.indClass_isSet_of_isBounded hW ⟨fun X ↦ ?_, ?_⟩
  · classical
    by_cases hEmp : ∀ z : V, z ∉ X
    · refine ⟨czfSingleton hM (czfEmpty hM), fun a ↦ ?_⟩; rw [mem_czfSingleton_iff]; constructor
      · rintro rfl; exact Or.inl ⟨notMem_czfEmpty hM, hEmp⟩
      · rintro (⟨ha, _⟩ | ⟨U, _, _, _, _, hX⟩)
        · exact hM.ext fun z ↦ ⟨fun h ↦ (ha z h).elim, fun h ↦ (notMem_czfEmpty hM z h).elim⟩
        · exact (hEmp U ((hX U).mpr rfl)).elim
    · by_cases hSing : ∃ U : V, (∀ z : V, z ∈ U → z ∈ S) ∧ ∀ z : V, z ∈ X ↔ z = U
      · obtain ⟨U, hUS, hXU⟩ := hSing
        refine ⟨czfImage hM S fun y ↦ czfUnion hM U (czfSingleton hM y), fun a ↦ ?_⟩
        rw [mem_czfImage_iff]; constructor
        · rintro ⟨y, hyS, rfl⟩; exact Or.inr ⟨U, y, hUS, hyS, fun z ↦ by simp, hXU⟩
        · rintro (⟨_, hX⟩ | ⟨U', y, _, hyS, ha, hXU'⟩)
          · exact (hEmp (fun z hz ↦ hX z hz)).elim
          · have hUU' : U = U' := (hXU' U).mp ((hXU U).mpr rfl)
            subst hUU'; exact ⟨y, hyS, hM.ext fun z ↦ by simp [ha]⟩
      · refine ⟨czfEmpty hM, fun a ↦ ⟨fun h ↦ (notMem_czfEmpty hM a h).elim, ?_⟩⟩
        rintro (⟨_, hX⟩ | ⟨U, _, hUS, _, _, hXU⟩)
        · exact (hEmp hX).elim
        · exact (hSing ⟨U, hUS, hXU⟩).elim
  · let e := czfEmpty hM; let one := czfSingleton hM e
    refine ⟨czfPair hM e one, fun a X hΦ ↦ ?_⟩
    rcases hΦ with ⟨_, hX⟩ | ⟨U, _, _, _, _, hXU⟩
    · refine ⟨e, (mem_czfPair_iff hM).mpr (Or.inl rfl), e, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro p hp; exact (notMem_czfEmpty hM p hp).elim
      · intro x hx; exact (notMem_czfEmpty hM x hx).elim
      · intro p₁ _ _ _ _ hp₁; exact (notMem_czfEmpty hM p₁ hp₁).elim
      · intro y hy; exact (hX y hy).elim
    · refine ⟨one, (mem_czfPair_iff hM).mpr (Or.inr rfl),
        czfSingleton hM (czfKuratowskiPair hM e U), ⟨?_, ?_, ?_⟩, ?_⟩
      · intro p hp; rw [(mem_czfSingleton_iff hM).mp hp]
        exact ⟨e, (mem_czfSingleton_iff hM).mpr rfl, U, (hXU U).mpr rfl,
          isKuratowskiPair_czfKuratowskiPair hM e U⟩
      · intro x hx; rw [(mem_czfSingleton_iff hM).mp hx]
        exact ⟨czfKuratowskiPair hM e U, (mem_czfSingleton_iff hM).mpr rfl,
          U, (hXU U).mpr rfl, isKuratowskiPair_czfKuratowskiPair hM e U⟩
      · intro _ _ _ y₁ y₂ _ _ _ hy₁ hy₂ _ _
        exact ((hXU y₁).mp hy₁).trans ((hXU y₂).mp hy₂).symm
      · intro y hy; rw [(hXU y).mp hy]
        exact ⟨e, (mem_czfSingleton_iff hM).mpr rfl, czfKuratowskiPair hM e U,
          (mem_czfSingleton_iff hM).mpr rfl, isKuratowskiPair_czfKuratowskiPair hM e U⟩

/-- The set $\mathcal{P}_{\mathrm{fin}}(S)$ of finite subsets of `S : V` in `CZF + wREA`. -/
noncomputable def powFinSet {V : Type u} [Membership V V] (hV : ModelsCZF V) (hW : ModelsWREA V)
    (S : V) : V :=
  Classical.choose (hV.powFinSet_isSet hW S)

@[simp, grind =]
theorem mem_powFinSet_iff {V : Type u} [Membership V V] (hV : ModelsCZF V) (hW : ModelsWREA V)
    {S x : V} : x ∈ powFinSet hV hW S ↔ x ∈ indClass V (phiFin V S) :=
  Classical.choose_spec (hV.powFinSet_isSet hW S) x

end SIDT

/-! ### Regularity, RRS-$\bigcup$REA, Set Coinduction Theorem, and Largest Interpolative Relation -/

section SCDT

/-- A set `c : V` is *regular* if it is transitive, inhabited, and reflects every total
set-relation `R ⊆ u × c` (`u ∈ c`) onto an exact image set `v ∈ c`. -/
def IsRegularSet {V : Type u} [Membership V V] (c : V) : Prop :=
  IsTransitiveSet c ∧ (∃ z : V, z ∈ c) ∧
  ∀ u R : V, u ∈ c →
    (∀ p : V, p ∈ R → ∃ x : V, x ∈ u ∧ ∃ y : V, y ∈ c ∧ IsKuratowskiPair p x y) →
    (∀ x : V, x ∈ u → ∃ y : V, ∃ p : V, p ∈ R ∧ IsKuratowskiPair p x y) →
    ∃ v : V, v ∈ c ∧
      (∀ x : V, x ∈ u → ∃ y : V, y ∈ v ∧ ∃ p : V, p ∈ R ∧ IsKuratowskiPair p x y) ∧
      (∀ y : V, y ∈ v → ∃ x : V, x ∈ u ∧ ∃ p : V, p ∈ R ∧ IsKuratowskiPair p x y)

/-- Every regular set is weakly regular. -/
theorem IsRegularSet.isWeaklyRegularSet {V : Type u} [Membership V V] {c : V}
    (hc : IsRegularSet c) : IsWeaklyRegularSet c :=
  ⟨hc.1, hc.2.1, fun u R hu hsub htot ↦
    let ⟨v, hv, hv₁, _⟩ := hc.2.2 u R hu hsub htot; ⟨v, hv, hv₁⟩⟩

/-- A regular set `c : V` is *strongly regular* if it is closed under set union `x ↦ ⋃ x`. -/
def IsStronglyRegularSet {V : Type u} [Membership V V] (c : V) : Prop :=
  IsRegularSet c ∧
  ∀ x : V, x ∈ c → ∃ u : V, u ∈ c ∧ ∀ z : V, z ∈ u ↔ ∃ y : V, y ∈ x ∧ z ∈ y

/-- A strongly regular set `c : V` is *RRS-strongly regular* if every total binary set-relation
`R ⊆ A' × A'` on a subset `A' ⊆ c` with `a₀ ∈ A'` reflects to an element `A₀ ∈ c` with
`a₀ ∈ A₀ ⊆ A'`. -/
def IsRRSStronglyRegularSet {V : Type u} [Membership V V] (c : V) : Prop :=
  IsStronglyRegularSet c ∧
  ∀ A' R a₀ : V,
    (∀ x : V, x ∈ A' → x ∈ c) →
    (∀ p : V, p ∈ R → ∃ x : V, x ∈ A' ∧ ∃ y : V, y ∈ A' ∧ IsKuratowskiPair p x y) →
    a₀ ∈ A' →
    (∀ x : V, x ∈ A' → ∃ y : V, y ∈ A' ∧ ∃ p : V, p ∈ R ∧ IsKuratowskiPair p x y) →
    ∃ A₀ : V, A₀ ∈ c ∧ a₀ ∈ A₀ ∧ (∀ x : V, x ∈ A₀ → x ∈ A') ∧
      ∀ x : V, x ∈ A₀ → ∃ y : V, y ∈ A₀ ∧ ∃ p : V, p ∈ R ∧ IsKuratowskiPair p x y

/-- The RRS-$\bigcup$REA axiom: every set is a subset of an RRS-strongly regular set. -/
def ModelsRRSUnionREA (V : Type u) [Membership V V] : Prop :=
  ∀ s : V, ∃ c : V, IsRRSStronglyRegularSet c ∧ ∀ x : V, x ∈ s → x ∈ c

/-- RRS-$\bigcup$REA implies the Weak Regular Extension Axiom `wREA`. -/
theorem ModelsRRSUnionREA.modelsWREA {V : Type u} [Membership V V] (h : ModelsRRSUnionREA V) :
    ModelsWREA V :=
  fun s ↦ let ⟨c, hc, hsc⟩ := h s; ⟨c, hc.1.1.isWeaklyRegularSet, hsc⟩

/-- The monotone coinductive operator $\Gamma_\Phi(C) = \{ x \mid \exists X,\, (x, X) \in \Phi
\land X \subseteq C \}$. -/
def gammaOp (V : Type u) [Membership V V] (Φ : V → V → Prop) (C : Set V) : Set V :=
  {x : V | ∃ X : V, Φ x X ∧ ∀ y : V, y ∈ X → y ∈ C}

theorem mem_gammaOp_iff {V : Type u} [Membership V V] {Φ : V → V → Prop} {C : Set V} {x : V} :
    x ∈ gammaOp V Φ C ↔ ∃ X : V, Φ x X ∧ ∀ y : V, y ∈ X → y ∈ C := Iff.rfl

/-- The class $C(\Phi) = \bigcup \{ Y \in \mathcal{P}(S) \mid Y \subseteq \Gamma_\Phi(Y) \}$
coinductively defined by `Φ` on `S`. -/
def coindClass (V : Type u) [Membership V V] (S : V) (Φ : V → V → Prop) : Set V :=
  {x : V | ∃ Y : V, (∀ z : V, z ∈ Y → z ∈ S) ∧
    (∀ z : V, z ∈ Y → z ∈ gammaOp V Φ {w : V | w ∈ Y}) ∧ x ∈ Y}

theorem mem_coindClass_iff {V : Type u} [Membership V V] {S : V} {Φ : V → V → Prop} {x : V} :
    x ∈ coindClass V S Φ ↔
      ∃ Y : V, (∀ z : V, z ∈ Y → z ∈ S) ∧
        (∀ z : V, z ∈ Y → z ∈ gammaOp V Φ {w : V | w ∈ Y}) ∧ x ∈ Y := Iff.rfl

/-- Every element of `coindClass V S Φ` belongs to `S`. -/
theorem coindClass_subset {V : Type u} [Membership V V] {S : V} {Φ : V → V → Prop}
    {x : V} (hx : x ∈ coindClass V S Φ) : x ∈ S :=
  let ⟨_, hYS, _, hxY⟩ := hx; hYS x hxY

/-- `coindClass V S Φ` is `Φ`-inclusive (`coindClass V S Φ ⊆ gammaOp V Φ (coindClass V S Φ)`). -/
theorem coindClass_inclusive {V : Type u} [Membership V V] (S : V) (Φ : V → V → Prop) :
    coindClass V S Φ ⊆ gammaOp V Φ (coindClass V S Φ) := by
  rintro x ⟨Y, hYS, hYincl, hxY⟩
  obtain ⟨X, hΦ, hXY⟩ := hYincl x hxY
  exact ⟨X, hΦ, fun y hyX ↦ ⟨Y, hYS, hYincl, hXY y hyX⟩⟩

private lemma singleton_mem_of_isRegularSet {V : Type u} [Membership V V] (hM : ModelsCZFMinus V)
    {A q : V} (hA : IsRegularSet A) (hsingE : czfSingleton hM (czfEmpty hM) ∈ A) (hqA : q ∈ A) :
    czfSingleton hM q ∈ A := by
  let e := czfEmpty hM
  let R_s := czfSingleton hM (czfKuratowskiPair hM e q)
  obtain ⟨v, hvA, hv₁, hv₂⟩ := hA.2.2 (czfSingleton hM e) R_s hsingE
    (fun p hp ↦ by
      rw [(mem_czfSingleton_iff hM).mp hp]
      exact ⟨e, (mem_czfSingleton_iff hM).mpr rfl, q, hqA,
        isKuratowskiPair_czfKuratowskiPair hM e q⟩)
    (fun x hx ↦ by
      rw [(mem_czfSingleton_iff hM).mp hx]
      exact ⟨q, czfKuratowskiPair hM e q, (mem_czfSingleton_iff hM).mpr rfl,
        isKuratowskiPair_czfKuratowskiPair hM e q⟩)
  have hveq : v = czfSingleton hM q := by
    apply hM.ext; intro y; rw [mem_czfSingleton_iff]; constructor
    · intro hyv; obtain ⟨_, _, p, hpR, hkp⟩ := hv₂ y hyv
      rw [(mem_czfSingleton_iff hM).mp hpR] at hkp
      exact (isKuratowskiPair_inj hM hkp (isKuratowskiPair_czfKuratowskiPair hM e q)).2
    · intro hyq
      obtain ⟨y', hy'v, p, hpR, hkp⟩ := hv₁ e ((mem_czfSingleton_iff hM).mpr rfl)
      rw [(mem_czfSingleton_iff hM).mp hpR] at hkp
      have hy'q := (isKuratowskiPair_inj hM hkp (isKuratowskiPair_czfKuratowskiPair hM e q)).2
      exact hyq ▸ hy'q ▸ hy'v
  exact hveq ▸ hvA

private lemma regular_image_exists {V : Type u} [Membership V V] (hM : ModelsCZFMinus V)
    {A u : V} (hA : IsRegularSet A) (huA : u ∈ A) {n : ℕ}
    (φ : Delta0Formula (n + 2)) (ps : Fin n → V)
    (htot : ∀ x : V, x ∈ u → ∃ y : V, y ∈ A ∧ φ.Realize V (Fin.cons x (Fin.cons y ps))) :
    ∃ v : V, v ∈ A ∧
      (∀ x : V, x ∈ u → ∃ y : V, y ∈ v ∧ φ.Realize V (Fin.cons x (Fin.cons y ps))) ∧
      (∀ y : V, y ∈ v → ∃ x : V, x ∈ u ∧ φ.Realize V (Fin.cons x (Fin.cons y ps))) := by
  let R := czfProdSep hM u A φ ps
  obtain ⟨v, hvA, hv₁, hv₂⟩ := hA.2.2 u R huA
    (fun p hp ↦ let ⟨x, y, hxu, hyA, hkp, _⟩ := (mem_czfProdSep_iff hM).mp hp
      ⟨x, hxu, y, hyA, hkp⟩)
    (fun x hxu ↦ let ⟨y, hyA, hφ⟩ := htot x hxu
      ⟨y, czfKuratowskiPair hM x y, (mem_czfProdSep_iff hM).mpr
        ⟨x, y, hxu, hyA, isKuratowskiPair_czfKuratowskiPair hM x y, hφ⟩,
        isKuratowskiPair_czfKuratowskiPair hM x y⟩)
  refine ⟨v, hvA, fun x hxu ↦ ?_, fun y hyv ↦ ?_⟩
  · obtain ⟨y, hyv, p, hpR, hkp⟩ := hv₁ x hxu
    obtain ⟨x', y', _, _, hkp', hφ⟩ := (mem_czfProdSep_iff hM).mp hpR
    obtain ⟨rfl, rfl⟩ := isKuratowskiPair_inj hM hkp hkp'
    exact ⟨y, hyv, hφ⟩
  · obtain ⟨x, hxu, p, hpR, hkp⟩ := hv₂ y hyv
    obtain ⟨x', y', _, _, hkp', hφ⟩ := (mem_czfProdSep_iff hM).mp hpR
    obtain ⟨rfl, rfl⟩ := isKuratowskiPair_inj hM hkp hkp'
    exact ⟨x, hxu, hφ⟩

/-- **Set Coinduction Theorem ($\mathrm{CZF} + \mathrm{RRS}\text{-}\bigcup\mathrm{REA}$)**: when `S`
and `Φ` (encoded as a set of Kuratowski ordered pairs `⟨x, X⟩`) are sets in `V`, `coindClass V S Φ`
is a set in `V`. -/
theorem ModelsCZF.coindClass_isSet_of_rrsUnionREA {V : Type u} [Membership V V]
    (hV : ModelsCZF V) (hRRS : ModelsRRSUnionREA V) (S Φ : V) :
    ∃ c : V, ∀ x : V,
      x ∈ c ↔ x ∈ coindClass V S (fun a X ↦ ∃ p : V, p ∈ Φ ∧ IsKuratowskiPair p a X) := by
  let hM := hV.toModelsCZFMinus
  let Φrel : V → V → Prop := fun a X ↦ ∃ p : V, p ∈ Φ ∧ IsKuratowskiPair p a X
  let Φ' := czfRestrictedSep hM (Delta0Formula.exUnpackPair 0
    (Delta0Formula.and (Delta0Formula.mem 0 3) (Delta0Formula.subset 1 3))) Φ ![S]
  have hΦ'_mem : ∀ p : V, p ∈ Φ' ↔
      p ∈ Φ ∧ ∃ x X : V, IsKuratowskiPair p x X ∧ x ∈ S ∧ ∀ z : V, z ∈ X → z ∈ S := by
    intro p; dsimp only [Φ']
    rw [mem_czfRestrictedSep_iff, Delta0Formula.realize_exUnpackPair]
    simp only [Delta0Formula.realize_and, Delta0Formula.realize_mem, Delta0Formula.realize_subset,
      Fin.cons_zero, Matrix.cons_val_zero, finCons1, finCons2, finCons3]
  let Φ'rel : V → V → Prop := fun a X ↦ ∃ p : V, p ∈ Φ' ∧ IsKuratowskiPair p a X
  have hcoind_eq : ∀ x : V, x ∈ coindClass V S Φrel ↔ x ∈ coindClass V S Φ'rel := by
    intro x; constructor <;> rintro ⟨Y, hYS, hYincl, hxY⟩ <;> refine ⟨Y, hYS, fun z hzY ↦ ?_, hxY⟩
    · obtain ⟨X, ⟨p, hpΦ, hkp⟩, hXY⟩ := hYincl z hzY
      exact ⟨X, ⟨p, (hΦ'_mem p).mpr ⟨hpΦ, z, X, hkp, hYS z hzY, fun w hw ↦ hYS w (hXY w hw)⟩,
        hkp⟩, hXY⟩
    · obtain ⟨X, ⟨p, hpΦ', hkp⟩, hXY⟩ := hYincl z hzY
      exact ⟨X, ⟨p, ((hΦ'_mem p).mp hpΦ').1, hkp⟩, hXY⟩
  let singE := czfSingleton hM (czfEmpty hM)
  obtain ⟨A, hA_rrs, hBA⟩ :=
    hRRS (czfUnion hM (czfUnion hM S Φ') (czfSingleton hM singE))
  have hS_subA : ∀ z : V, z ∈ S → z ∈ A := fun z hz ↦
    hBA z ((mem_czfUnion_iff hM).mpr (Or.inl ((mem_czfUnion_iff hM).mpr (Or.inl hz))))
  have hΦ'_subA : ∀ p : V, p ∈ Φ' → p ∈ A := fun p hp ↦
    hBA p ((mem_czfUnion_iff hM).mpr (Or.inl ((mem_czfUnion_iff hM).mpr (Or.inr hp))))
  have hsingE_A : singE ∈ A :=
    hBA singE ((mem_czfUnion_iff hM).mpr (Or.inr ((mem_czfSingleton_iff hM).mpr rfl)))
  let C_A := czfRestrictedSep hM (Delta0Formula.and (Delta0Formula.subset 0 1)
    (Delta0Formula.allMem 0 (Delta0Formula.exPairSnd 3 0 (Delta0Formula.subset 0 2)))) A ![S, Φ']
  have hC_A_mem : ∀ Y : V, Y ∈ C_A ↔
      Y ∈ A ∧ (∀ z : V, z ∈ Y → z ∈ S) ∧
        ∀ z : V, z ∈ Y → z ∈ gammaOp V Φ'rel {w : V | w ∈ Y} := by
    intro Y; dsimp only [C_A]
    rw [mem_czfRestrictedSep_iff, Delta0Formula.realize_and, Delta0Formula.realize_subset,
      Delta0Formula.realize_allMem]
    have h1 : (![S, Φ'] : Fin 2 → V) 1 = Φ' := rfl
    simp only [Delta0Formula.realize_exPairSnd, Delta0Formula.realize_subset,
      Fin.cons_zero, Matrix.cons_val_zero, h1, finCons1, finCons2, finCons3]; rfl
  refine ⟨czfSUnion hM C_A, fun x ↦ ?_⟩
  rw [hcoind_eq x, mem_czfSUnion_iff, mem_coindClass_iff]
  constructor
  · rintro ⟨Y, hYC_A, hxY⟩; obtain ⟨_, hYS, hYincl⟩ := (hC_A_mem Y).mp hYC_A
    exact ⟨Y, hYS, hYincl, hxY⟩
  · rintro ⟨Y, hYS, hYincl, ha₀Y⟩
    obtain ⟨X₀, ⟨p₀, hp₀Φ', hkp₀⟩, hX₀Y⟩ := hYincl x ha₀Y
    let v₀ := czfSingleton hM p₀
    let A' := czfRestrictedSep hM (Delta0Formula.allMem 0 (Delta0Formula.and
      (Delta0Formula.mem 0 2) (Delta0Formula.exUnpackPair 0 (Delta0Formula.and
        (Delta0Formula.mem 0 5) (Delta0Formula.subset 1 5))))) A ![Φ', Y]
    have hA'_mem : ∀ v : V, v ∈ A' ↔ v ∈ A ∧ ∀ q : V, q ∈ v → q ∈ Φ' ∧
        ∃ z Z : V, IsKuratowskiPair q z Z ∧ z ∈ Y ∧ ∀ w : V, w ∈ Z → w ∈ Y := by
      intro v; dsimp only [A']; rw [mem_czfRestrictedSep_iff, Delta0Formula.realize_allMem]
      have h1 : (![Φ', Y] : Fin 2 → V) 1 = Y := rfl
      simp only [Delta0Formula.realize_and, Delta0Formula.realize_mem,
        Delta0Formula.realize_exUnpackPair, Delta0Formula.realize_subset,
        Fin.cons_zero, Matrix.cons_val_zero, h1, finCons1, finCons2, finCons3, finCons4, finCons5]
    have hv₀A' : v₀ ∈ A' := (hA'_mem v₀).mpr
      ⟨singleton_mem_of_isRegularSet hM hA_rrs.1.1 hsingE_A (hΦ'_subA p₀ hp₀Φ'), fun q hq ↦ by
        rw [(mem_czfSingleton_iff hM).mp hq]; exact ⟨hp₀Φ', x, X₀, hkp₀, ha₀Y, hX₀Y⟩⟩
    let R := czfProdSep hM A' A' (Delta0Formula.allMem 0 <| Delta0Formula.allUnpackPair 0 <|
      Delta0Formula.allMem 1 <| Delta0Formula.exMem 5 <| Delta0Formula.isFirstProj 0 1) ![]
    have hR_mem : ∀ p : V, p ∈ R ↔ ∃ v w : V, v ∈ A' ∧ w ∈ A' ∧ IsKuratowskiPair p v w ∧
        ∀ q : V, q ∈ v → ∀ y X : V, IsKuratowskiPair q y X →
          ∀ z : V, z ∈ X → ∃ q' : V, q' ∈ w ∧ ∃ Z : V, IsKuratowskiPair q' z Z := by
      intro p; dsimp only [R]; rw [mem_czfProdSep_iff]
      simp only [Delta0Formula.realize_allMem, Delta0Formula.realize_allUnpackPair,
        Delta0Formula.realize_exMem, Delta0Formula.realize_isFirstProj,
        Fin.cons_zero, finCons1, finCons2, finCons3, finCons4, finCons5]
    have hR_tot : ∀ v : V, v ∈ A' → ∃ w : V, w ∈ A' ∧
        ∃ p : V, p ∈ R ∧ IsKuratowskiPair p v w := by
      intro v hvA'; obtain ⟨hvA, hv_wit⟩ := (hA'_mem v).mp hvA'
      obtain ⟨W, hWA, hW₁, hW₂⟩ := regular_image_exists hM hA_rrs.1.1 hvA
        (Delta0Formula.isSecondProj 0 1) ![] fun q hqv ↦ by
          obtain ⟨hqΦ', z, Z, hkpq, _⟩ := hv_wit q hqv
          rcases (isKuratowskiPair_def q z Z).mp hkpq with ⟨_, t, _, ht, hp⟩
          have hZA := hA_rrs.1.1.1 (hA_rrs.1.1.1 (hΦ'_subA q hqΦ') ((hp t).mpr (Or.inr rfl)))
            ((ht Z).mpr (Or.inr rfl))
          exact ⟨Z, hZA, by rw [Delta0Formula.realize_isSecondProj]; exact ⟨z, hkpq⟩⟩
      simp only [Delta0Formula.realize_isSecondProj, Fin.cons_zero, finCons1] at hW₁ hW₂
      obtain ⟨U_v, hU_vA, hU_v_mem⟩ := hA_rrs.1.2 W hWA
      have hU_vY : ∀ z : V, z ∈ U_v → z ∈ Y := fun z hz ↦ by
        obtain ⟨X, hXW, hzX⟩ := (hU_v_mem z).mp hz
        obtain ⟨q, hqv, y, hkpq⟩ := hW₂ X hXW
        obtain ⟨_, z₀, Z₀, hkpq₀, _, hZ₀Y⟩ := hv_wit q hqv
        exact ((isKuratowskiPair_inj hM hkpq hkpq₀).2 ▸ hZ₀Y) z hzX
      let φ_Z : Delta0Formula 4 := Delta0Formula.and (Delta0Formula.mem 1 2)
        (Delta0Formula.exUnpackPair 1 (Delta0Formula.and (Delta0Formula.eq 0 2)
          (Delta0Formula.subset 1 5)))
      obtain ⟨w, hwA, hw₁, hw₂⟩ := regular_image_exists hM hA_rrs.1.1 hU_vA φ_Z ![Φ', Y]
        fun z hzU ↦ by
          obtain ⟨Z, ⟨q, hqΦ', hkpq⟩, hZY⟩ := hYincl z (hU_vY z hzU)
          refine ⟨q, hΦ'_subA q hqΦ', ?_⟩
          simp only [φ_Z, Delta0Formula.realize_and, Delta0Formula.realize_mem,
            Delta0Formula.realize_exUnpackPair, Delta0Formula.realize_eq,
            Delta0Formula.realize_subset, Fin.cons_zero, Matrix.cons_val_zero,
            finCons1, finCons2, finCons4, finCons5]
          exact ⟨hqΦ', z, Z, hkpq, rfl, hZY⟩
      simp only [φ_Z, Delta0Formula.realize_and, Delta0Formula.realize_mem,
        Delta0Formula.realize_exUnpackPair, Delta0Formula.realize_eq,
        Delta0Formula.realize_subset, Fin.cons_zero, Matrix.cons_val_zero,
        finCons1, finCons2, finCons4, finCons5] at hw₁ hw₂
      have hwA' : w ∈ A' := (hA'_mem w).mpr ⟨hwA, fun q hqw ↦
        let ⟨z, hzU, hqΦ', z', Z, hkpq, hz', hZY⟩ := hw₂ q hqw
        ⟨hqΦ', z, Z, hz' ▸ hkpq, hU_vY z hzU, hZY⟩⟩
      refine ⟨w, hwA', czfKuratowskiPair hM v w, (hR_mem _).mpr
        ⟨v, w, hvA', hwA', isKuratowskiPair_czfKuratowskiPair hM v w,
          fun q hqv y X hkpq z hzX ↦ ?_⟩,
        isKuratowskiPair_czfKuratowskiPair hM v w⟩
      obtain ⟨X', hX'W, y', hkpq'⟩ := hW₁ q hqv
      have hXeq := (isKuratowskiPair_inj hM hkpq hkpq').2
      obtain ⟨q', hq'w, _, z', Z, hkpq'', hz'z, _⟩ :=
        hw₁ z ((hU_v_mem z).mpr ⟨X', hX'W, hXeq ▸ hzX⟩)
      exact ⟨q', hq'w, Z, hz'z ▸ hkpq''⟩
    obtain ⟨A₀, hA₀A, hv₀A₀, hA₀_sub, hA₀_tot⟩ := hA_rrs.2 A' R v₀
      (fun v hv ↦ ((hA'_mem v).mp hv).1)
      (fun p hpR ↦ let ⟨v, w, hv, hw, hkp, _⟩ := (hR_mem p).mp hpR; ⟨v, hv, w, hw, hkp⟩)
      hv₀A' hR_tot
    obtain ⟨V₀, hV₀A, hV₀_mem⟩ := hA_rrs.1.2 A₀ hA₀A
    obtain ⟨Y₀, hY₀A, hY₀₁, hY₀₂⟩ := regular_image_exists hM hA_rrs.1.1 hV₀A
      (Delta0Formula.isFirstProj 0 1) ![] fun q hqV₀ ↦ by
        obtain ⟨v, hvA₀, hqv⟩ := (hV₀_mem q).mp hqV₀
        obtain ⟨_, z, Z, hkpq, hzY, _⟩ := ((hA'_mem v).mp (hA₀_sub v hvA₀)).2 q hqv
        exact ⟨z, hS_subA z (hYS z hzY),
          by rw [Delta0Formula.realize_isFirstProj]; exact ⟨Z, hkpq⟩⟩
    simp only [Delta0Formula.realize_isFirstProj, Fin.cons_zero, finCons1] at hY₀₁ hY₀₂
    have hY₀Y : ∀ y : V, y ∈ Y₀ → y ∈ Y := fun y hyY₀ ↦ by
      obtain ⟨q, hqV₀, Z, hkpq⟩ := hY₀₂ y hyY₀
      obtain ⟨v, hvA₀, hqv⟩ := (hV₀_mem q).mp hqV₀
      obtain ⟨_, z, Z', hkpq', hzY, _⟩ := ((hA'_mem v).mp (hA₀_sub v hvA₀)).2 q hqv
      exact (isKuratowskiPair_inj hM hkpq hkpq').1 ▸ hzY
    have hY₀_C_A : Y₀ ∈ C_A := (hC_A_mem Y₀).mpr
      ⟨hY₀A, fun z hz ↦ hYS z (hY₀Y z hz), fun y hyY₀ ↦ by
      obtain ⟨q, hqV₀, Z, hkpq⟩ := hY₀₂ y hyY₀
      obtain ⟨v, hvA₀, hqv⟩ := (hV₀_mem q).mp hqV₀
      obtain ⟨hqΦ', _, Z', hkpq', _, _⟩ := ((hA'_mem v).mp (hA₀_sub v hvA₀)).2 q hqv
      obtain ⟨_, rfl⟩ := isKuratowskiPair_inj hM hkpq hkpq'
      obtain ⟨w, hwA₀, p_R, hp_R, hkp_R⟩ := hA₀_tot v hvA₀
      obtain ⟨v', w', _, _, hkp_R', hstep⟩ := (hR_mem p_R).mp hp_R
      obtain ⟨rfl, rfl⟩ := isKuratowskiPair_inj hM hkp_R hkp_R'
      refine ⟨Z, ⟨q, hqΦ', hkpq⟩, fun u huZ ↦ ?_⟩
      obtain ⟨q'', hq''w, Z'', hkpq''⟩ := hstep q hqv y Z hkpq u huZ
      obtain ⟨u', hu'Y₀, Z''', hkpq'''⟩ := hY₀₁ q'' ((hV₀_mem q'').mpr ⟨w, hwA₀, hq''w⟩)
      exact (isKuratowskiPair_inj hM hkpq'' hkpq''').1 ▸ hu'Y₀⟩
    have hxY₀ : x ∈ Y₀ := by
      obtain ⟨x', hx'Y₀, Z, hkpq⟩ := hY₀₁ p₀
        ((hV₀_mem p₀).mpr ⟨v₀, hv₀A₀, (mem_czfSingleton_iff hM).mpr rfl⟩)
      exact (isKuratowskiPair_inj hM hkp₀ hkpq).1 ▸ hx'Y₀
    exact ⟨Y₀, hY₀_C_A, hxY₀⟩

/-- A binary set-relation `Y ⊆ A × A` is *interpolative* if for every `(x, y) ∈ Y`, there exists
`z ∈ A` with `(x, z) ∈ Y` and `(z, y) ∈ Y`. -/
def IsInterpolativeSetRel {V : Type u} [Membership V V] (A Y : V) : Prop :=
  ∀ p x y : V, p ∈ Y → IsKuratowskiPair p x y →
    ∃ z : V, z ∈ A ∧ (∃ p₁ : V, p₁ ∈ Y ∧ IsKuratowskiPair p₁ x z) ∧
      (∃ p₂ : V, p₂ ∈ Y ∧ IsKuratowskiPair p₂ z y)

/-- The union of all interpolative binary set-relations on `A` contained in `R`. -/
def largestInterpolative (V : Type u) [Membership V V] (A R : V) : Set V :=
  {p : V | ∃ Y : V, (∀ q : V, q ∈ Y → q ∈ R) ∧ IsInterpolativeSetRel A Y ∧ p ∈ Y}

/-- **Largest Interpolative Subrelation
($\mathrm{CZF} + \mathrm{RRS}\text{-}\bigcup\mathrm{REA}$)**:
if `A` and `R ⊆ A × A` are sets in `V`, then the largest interpolative relation contained in `R`
is a set in `V`. -/
theorem ModelsCZF.largestInterpolative_isSet_of_rrsUnionREA {V : Type u} [Membership V V]
    (hV : ModelsCZF V) (hRRS : ModelsRRSUnionREA V) {A R : V}
    (hR : ∀ p : V, p ∈ R → ∃ x : V, x ∈ A ∧ ∃ y : V, y ∈ A ∧ IsKuratowskiPair p x y) :
    ∃ R₀ : V, (∀ p : V, p ∈ R₀ ↔ p ∈ largestInterpolative V A R) ∧
      (∀ p : V, p ∈ R₀ → p ∈ R) ∧ IsInterpolativeSetRel A R₀ := by
  let hM := hV.toModelsCZFMinus
  let φ_tr : Delta0Formula 3 :=
    Delta0Formula.exUnpackPair 1 <| Delta0Formula.exMem 4 <| Delta0Formula.exMem 5 <|
      Delta0Formula.exMem 6 <| Delta0Formula.and (Delta0Formula.kuratowskiPair 5 2 0)
        (Delta0Formula.and (Delta0Formula.kuratowskiPair 3 2 1)
          (Delta0Formula.kuratowskiPair 4 1 0))
  let sub := czfProdSep hM R (czfProd hM R R) φ_tr ![A]
  have hsub_mem : ∀ t : V, t ∈ sub ↔
      ∃ p q r : V, p ∈ R ∧ q ∈ R ∧ r ∈ R ∧ IsKuratowskiPair t p (czfKuratowskiPair hM q r) ∧
        ∃ x y z : V, x ∈ A ∧ y ∈ A ∧ z ∈ A ∧
          IsKuratowskiPair p x z ∧ IsKuratowskiPair q x y ∧ IsKuratowskiPair r y z := by
    intro t; dsimp only [sub, φ_tr]; rw [mem_czfProdSep_iff]
    simp only [Delta0Formula.realize_exUnpackPair, Delta0Formula.realize_exMem,
      Delta0Formula.realize_and, Delta0Formula.realize_kuratowskiPair, Fin.cons_zero,
      Matrix.cons_val_zero, finCons1, finCons2, finCons3, finCons4, finCons5, finCons6]
    constructor
    · rintro ⟨p, qr, hpR, hqr, hkpt, q, r, hkpqr, x, hxA, y, hyA, z, hzA, hkp, hkq, hkr⟩
      obtain ⟨q', hq'R, r', hr'R, hkpqr'⟩ := (mem_czfProd_iff hM).mp hqr
      obtain ⟨hqq', hrr'⟩ := isKuratowskiPair_inj hM hkpqr hkpqr'
      exact ⟨p, q', r', hpR, hq'R, hr'R, (isKuratowskiPair_iff_eq_czf hM).mpr (by
        rw [(isKuratowskiPair_iff_eq_czf hM).mp hkpt,
          (isKuratowskiPair_iff_eq_czf hM).mp hkpqr, hqq', hrr']),
        x, y, z, hxA, hyA, hzA, hkp, hqq' ▸ hkq, hrr' ▸ hkr⟩
    · rintro ⟨p, q, r, hpR, hqR, hrR, hkpt, x, y, z, hxA, hyA, hzA, hkp, hkq, hkr⟩
      exact ⟨p, czfKuratowskiPair hM q r, hpR,
        (mem_czfProd_iff hM).mpr ⟨q, hqR, r, hrR, isKuratowskiPair_czfKuratowskiPair hM q r⟩,
        hkpt, q, r, isKuratowskiPair_czfKuratowskiPair hM q r,
        x, hxA, y, hyA, z, hzA, hkp, hkq, hkr⟩
  let toPhiPair : V → V := fun t ↦
    @dite _ (∃ p q r : V, IsKuratowskiPair t p (czfKuratowskiPair hM q r)) (Classical.dec _)
      (fun h ↦ czfKuratowskiPair hM (Classical.choose h)
        (czfPair hM (Classical.choose (Classical.choose_spec h))
          (Classical.choose (Classical.choose_spec (Classical.choose_spec h)))))
      (fun _ ↦ czfEmpty hM)
  have hPhi_eq : ∀ t p q r : V, IsKuratowskiPair t p (czfKuratowskiPair hM q r) →
      toPhiPair t = czfKuratowskiPair hM p (czfPair hM q r) := by
    intro t p q r hkpt
    have hex : ∃ p q r : V, IsKuratowskiPair t p (czfKuratowskiPair hM q r) := ⟨p, q, r, hkpt⟩
    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
    obtain ⟨hp_eq, hqr⟩ := isKuratowskiPair_inj hM hspec hkpt
    obtain ⟨hq_eq, hr_eq⟩ := czfKuratowskiPair_inj hM hqr
    dsimp only [toPhiPair]
    simp only [dite_eq_left hex]
    exact congr (congrArg (czfKuratowskiPair hM) hp_eq) (congr (congrArg (czfPair hM) hq_eq) hr_eq)
  let Φ_set := czfImage hM sub toPhiPair
  have hΦ_mem : ∀ w : V, w ∈ Φ_set ↔
      ∃ p q r : V, p ∈ R ∧ q ∈ R ∧ r ∈ R ∧ w = czfKuratowskiPair hM p (czfPair hM q r) ∧
        ∃ x y z : V, x ∈ A ∧ y ∈ A ∧ z ∈ A ∧
          IsKuratowskiPair p x z ∧ IsKuratowskiPair q x y ∧ IsKuratowskiPair r y z := by
    intro w; rw [mem_czfImage_iff]; constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨p, q, r, hpR, hqR, hrR, hkpt, x, y, z, hxA, hyA, hzA, hkp, hkq, hkr⟩ :=
        (hsub_mem t).mp ht
      exact ⟨p, q, r, hpR, hqR, hrR, hPhi_eq t p q r hkpt,
        x, y, z, hxA, hyA, hzA, hkp, hkq, hkr⟩
    · rintro ⟨p, q, r, hpR, hqR, hrR, rfl, x, y, z, hxA, hyA, hzA, hkp, hkq, hkr⟩
      let t := czfKuratowskiPair hM p (czfKuratowskiPair hM q r)
      have hkpt : IsKuratowskiPair t p (czfKuratowskiPair hM q r) :=
        isKuratowskiPair_czfKuratowskiPair hM p _
      exact ⟨t, (hsub_mem t).mpr ⟨p, q, r, hpR, hqR, hrR, hkpt,
        x, y, z, hxA, hyA, hzA, hkp, hkq, hkr⟩, hPhi_eq t p q r hkpt⟩
  obtain ⟨R₀, hR₀_mem⟩ := hV.coindClass_isSet_of_rrsUnionREA hRRS R Φ_set
  have hR₀_sub : ∀ p : V, p ∈ R₀ → p ∈ R := fun p hp ↦ coindClass_subset ((hR₀_mem p).mp hp)
  have hR₀_interp : IsInterpolativeSetRel A R₀ := by
    intro p x z hpR₀ hkp
    obtain ⟨Z, hZR, hZincl, hpZ⟩ := (hR₀_mem p).mp hpR₀
    obtain ⟨X, ⟨w, hwΦ, hkpw⟩, hXZ⟩ := hZincl p hpZ
    obtain ⟨p', q, r, _, _, _, rfl, _, y, _, _, hyA, _, hkp', hkq, hkr⟩ := (hΦ_mem w).mp hwΦ
    obtain ⟨rfl, rfl⟩ := isKuratowskiPair_inj hM hkpw
      (isKuratowskiPair_czfKuratowskiPair hM p' (czfPair hM q r))
    obtain ⟨rfl, rfl⟩ := isKuratowskiPair_inj hM hkp hkp'
    exact ⟨y, hyA,
      ⟨q, (hR₀_mem q).mpr ⟨Z, hZR, hZincl, hXZ q ((mem_czfPair_iff hM).mpr (Or.inl rfl))⟩, hkq⟩,
      ⟨r, (hR₀_mem r).mpr ⟨Z, hZR, hZincl, hXZ r ((mem_czfPair_iff hM).mpr (Or.inr rfl))⟩, hkr⟩⟩
  refine ⟨R₀, fun p ↦ ⟨fun hp ↦ ⟨R₀, hR₀_sub, hR₀_interp, hp⟩, ?_⟩, hR₀_sub, hR₀_interp⟩
  rintro ⟨Y, hYR, hYinterp, hpY⟩
  refine (hR₀_mem p).mpr ⟨Y, hYR, fun p' hp'Y ↦ ?_, hpY⟩
  obtain ⟨x, hxA, z, hzA, hkp⟩ := hR p' (hYR p' hp'Y)
  obtain ⟨y, hyA, ⟨q, hqY, hkq⟩, ⟨r, hrY, hkr⟩⟩ := hYinterp p' x z hp'Y hkp
  refine ⟨czfPair hM q r, ⟨czfKuratowskiPair hM p' (czfPair hM q r), (hΦ_mem _).mpr
    ⟨p', q, r, hYR p' hp'Y, hYR q hqY, hYR r hrY, rfl, x, y, z, hxA, hyA, hzA, hkp, hkq, hkr⟩,
    isKuratowskiPair_czfKuratowskiPair hM p' _⟩, fun u hu ↦ ?_⟩
  rcases (mem_czfPair_iff hM).mp hu with rfl | rfl <;> assumption

end SCDT

end SetTheory

/-! ### Concrete non-degenerate realization on `ZFSet.{u}` -/

section ZFWitnesses

open _root_.Papers.arxiv_2105_07457.SetTheory

private lemma zfset_isKuratowskiPair_iff {p a b : ZFSet.{u}} :
    IsKuratowskiPair p a b ↔ p = ZFSet.pair a b := by
  rw [isKuratowskiPair_def]; constructor
  · rintro ⟨s, t, hs, ht, hp⟩
    have hs_eq : s = ({a} : ZFSet.{u}) := ZFSet.ext fun z ↦ by simp [hs]
    have ht_eq : t = ({a, b} : ZFSet.{u}) := ZFSet.ext fun z ↦ by simp [ht]
    exact ZFSet.ext fun z ↦ by simp [hp, hs_eq, ht_eq, ZFSet.pair]
  · rintro rfl
    exact ⟨{a}, {a, b}, fun _ ↦ ZFSet.mem_singleton, fun _ ↦ ZFSet.mem_pair,
      fun _ ↦ by rw [ZFSet.pair, ZFSet.mem_pair]⟩

namespace ZFSet

/-- `ZFSet.{u}` is a model of full $\mathrm{CZF}$. -/
theorem modelsCZF_univ : ModelsCZF ZFSet.{u} where
  extensionality := satisfiesZFMinus_zfset_univ.extensionality
  empty := satisfiesZFMinus_zfset_univ.empty
  pairing := satisfiesZFMinus_zfset_univ.pairing
  union := satisfiesZFMinus_zfset_univ.union
  infinity := satisfiesZFMinus_zfset_univ.infinity
  restrictedSep _ φ a p :=
    ⟨a.sep fun y ↦ φ.Realize ZFSet.{u} (Fin.cons y p), fun _ ↦ ZFSet.mem_sep⟩
  strongCollection P a hP := by
    classical
    let f : ZFSet.{u} → ZFSet.{u} := fun x ↦
      if h : ∃ y, P x y then Classical.choose h else ∅
    refine ⟨@ZFSet.image f (Classical.allZFSetDefinable _) a, ?_, ?_⟩
    · intro x hxa; have hex : ∃ y, P x y := hP x hxa
      exact ⟨f x, (@ZFSet.mem_image f (Classical.allZFSetDefinable _)).mpr ⟨x, hxa, rfl⟩,
        by simp only [f, dite_eq_left hex]; exact Classical.choose_spec hex⟩
    · intro y hy
      obtain ⟨x, hxa, rfl⟩ := (@ZFSet.mem_image f (Classical.allZFSetDefinable _)).mp hy
      have hex : ∃ y', P x y' := hP x hxa
      exact ⟨x, hxa, by simp only [f, dite_eq_left hex]; exact Classical.choose_spec hex⟩
  setInduction P hP a := ZFSet.inductionOn a hP
  subsetCollection P a b := by
    refine ⟨ZFSet.powerset b, fun u hu ↦ ⟨b.sep fun y ↦ ∃ x ∈ a, P x y u,
      ZFSet.mem_powerset.mpr fun _ h ↦ (ZFSet.mem_sep.mp h).1, ?_, ?_⟩⟩
    · intro x hxa; obtain ⟨y, hyb, hP⟩ := hu x hxa
      exact ⟨y, ZFSet.mem_sep.mpr ⟨hyb, x, hxa, hP⟩, hP⟩
    · intro y hy; obtain ⟨_, x, hxa, hP⟩ := ZFSet.mem_sep.mp hy; exact ⟨x, hxa, hP⟩

private lemma isRRSStronglyRegularSet_hereditarilyLt {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (hκ_unc : Cardinal.aleph0 < κ) :
    IsRRSStronglyRegularSet (ZFSet.hereditarilyLt κ) := by
  classical
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · exact (isTransitiveSet_iff).mpr fun x _ hx hy ↦
      ZFSet.isTransitive_hereditarilyLt κ x hx hy
  · exact ⟨∅, ZFSet.empty_mem_hereditarilyLt hκ.aleph0_le⟩
  · intro u R hu hR_sub hR_tot
    let f : ZFSet.{u} → ZFSet.{u} := fun x ↦
      if h : ∃ y : ZFSet.{u}, y ∈ ZFSet.hereditarilyLt κ ∧ ZFSet.pair x y ∈ R then
        Classical.choose h
      else ∅
    have hf_spec : ∀ x ∈ u, f x ∈ ZFSet.hereditarilyLt κ ∧ ZFSet.pair x (f x) ∈ R := by
      intro x hxu; obtain ⟨y, p, hpR, hkp⟩ := hR_tot x hxu
      obtain ⟨x', _, y', hy'H, hkp'⟩ := hR_sub p hpR
      have hkp_eq := zfset_isKuratowskiPair_iff.mp hkp
      have hp_eq := zfset_isKuratowskiPair_iff.mp hkp'
      obtain ⟨hx_eq, hy_eq⟩ := ZFSet.pair_inj.mp (hkp_eq.symm.trans hp_eq)
      have hex : ∃ y, y ∈ ZFSet.hereditarilyLt κ ∧ ZFSet.pair x y ∈ R :=
        ⟨y', hy_eq ▸ hy'H, by rw [← hy_eq, ← hkp_eq]; exact hpR⟩
      simp only [f, dite_eq_left hex]; exact Classical.choose_spec hex
    let v := @ZFSet.image f (Classical.allZFSetDefinable _) u
    have hv_H : v ∈ ZFSet.hereditarilyLt κ := by
      rw [ZFSet.mem_hereditarilyLt_iff_hereditarily hκ, ZFSet.hereditarily_iff]
      refine ⟨(@ZFSet.card_image_le u f (Classical.allZFSetDefinable _)).trans_lt
        (ZFSet.card_lt_of_mem_hereditarilyLt hu), fun y hy ↦ ?_⟩
      obtain ⟨x, hxu, rfl⟩ := (@ZFSet.mem_image f (Classical.allZFSetDefinable _)).mp hy
      exact ZFSet.hereditarily_card_lt_of_mem_hereditarilyLt (hf_spec x hxu).1
    refine ⟨v, hv_H, fun x hxu ↦ ?_, fun y hyv ↦ ?_⟩
    · exact ⟨f x, (@ZFSet.mem_image f (Classical.allZFSetDefinable _)).mpr ⟨x, hxu, rfl⟩,
        ZFSet.pair x (f x), (hf_spec x hxu).2, zfset_isKuratowskiPair_iff.mpr rfl⟩
    · obtain ⟨x, hxu, rfl⟩ := (@ZFSet.mem_image f (Classical.allZFSetDefinable _)).mp hyv
      exact ⟨x, hxu, ZFSet.pair x (f x), (hf_spec x hxu).2, zfset_isKuratowskiPair_iff.mpr rfl⟩
  · exact fun x hx ↦ ⟨ZFSet.sUnion x, ZFSet.sUnion_mem_hereditarilyLt hx, fun _ ↦ ZFSet.mem_sUnion⟩
  · intro A' R a₀ hA'_sub _ ha₀ hR_tot
    let f : ZFSet.{u} → ZFSet.{u} := fun x ↦
      if h : ∃ y : ZFSet.{u}, y ∈ A' ∧ ZFSet.pair x y ∈ R then Classical.choose h else ∅
    have hf_spec : ∀ x ∈ A', f x ∈ A' ∧ ZFSet.pair x (f x) ∈ R := fun x hxA' ↦ by
      obtain ⟨y, hyA', p, hpR, hkp⟩ := hR_tot x hxA'
      have hex : ∃ y, y ∈ A' ∧ ZFSet.pair x y ∈ R :=
        ⟨y, hyA', (zfset_isKuratowskiPair_iff.mp hkp) ▸ hpR⟩
      simp only [f, dite_eq_left hex]; exact Classical.choose_spec hex
    let seq : ℕ → ZFSet.{u} := Nat.rec a₀ (fun _ prev ↦ f prev)
    have hseq_mem : ∀ n : ℕ, seq n ∈ A' := fun n ↦ by
      induction n with
      | zero => exact ha₀
      | succ n ih => exact (hf_spec _ ih).1
    let A₀ := ZFSet.range fun n : ULift.{u} ℕ ↦ seq n.down
    have hA₀_H : A₀ ∈ ZFSet.hereditarilyLt κ := by
      rw [ZFSet.mem_hereditarilyLt_iff_hereditarily hκ, ZFSet.hereditarily_iff]
      refine ⟨((Cardinal.lift_le.1 ZFSet.lift_card_range_le.{u, u}).trans_eq
        (by simp)).trans_lt hκ_unc, fun z hz ↦ ?_⟩
      obtain ⟨⟨n⟩, rfl⟩ := ZFSet.mem_range.1 hz
      exact ZFSet.hereditarily_card_lt_of_mem_hereditarilyLt (hA'_sub _ (hseq_mem n))
    refine ⟨A₀, hA₀_H, ZFSet.mem_range.2 ⟨ULift.up 0, rfl⟩, ?_, ?_⟩
    · intro x hx; obtain ⟨⟨n⟩, rfl⟩ := ZFSet.mem_range.1 hx; exact hseq_mem n
    · intro x hx; obtain ⟨⟨n⟩, rfl⟩ := ZFSet.mem_range.1 hx
      exact ⟨seq (n + 1), ZFSet.mem_range.2 ⟨ULift.up (n + 1), rfl⟩,
        ZFSet.pair (seq n) (seq (n + 1)), (hf_spec _ (hseq_mem n)).2,
        zfset_isKuratowskiPair_iff.mpr rfl⟩

/-- `ZFSet.{u}` satisfies `RRS-⋃REA`, witnessed by `ZFSet.hereditarilyLt κ` for regular
uncountable cardinals `κ`. -/
theorem modelsRRSUnionREA_univ : ModelsRRSUnionREA ZFSet.{u} := by
  intro s
  let κ : Cardinal.{u} := Order.succ (max Cardinal.aleph0 s.transitiveClosure.card)
  have hκ : κ.IsRegular := Cardinal.isRegular_succ (le_max_left _ _)
  have hκ_unc : Cardinal.aleph0 < κ := (le_max_left _ _).trans_lt (Order.lt_succ _)
  refine ⟨ZFSet.hereditarilyLt κ, isRRSStronglyRegularSet_hereditarilyLt hκ hκ_unc, fun x hx ↦ ?_⟩
  exact ZFSet.mem_hereditarilyLt_iff.2 <|
    (ZFSet.card_mono (ZFSet.transitiveClosure_subset_of_mem hx)).trans_lt
      ((le_max_right _ _).trans_lt (Order.lt_succ _))

/-- `ZFSet.{u}` satisfies `wREA`, deduced from `ZFSet.modelsRRSUnionREA_univ`. -/
theorem modelsWREA_univ : ModelsWREA ZFSet.{u} :=
  modelsRRSUnionREA_univ.modelsWREA

end ZFSet

end ZFWitnesses

end Papers.arxiv_2105_07457

end
