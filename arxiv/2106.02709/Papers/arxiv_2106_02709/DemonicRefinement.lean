module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaš Šemrl, "Domain Range Semigroups and
   Finite Representations", arXiv:2106.02709, https://arxiv.org/abs/2106.02709. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02709.Defs

/-!
# Syntactic Demonic Refinement

Formalization of Section 4 ("Demonic Refinement", `main.tex:261-303`) of Jaš Šemrl,
*Domain Range Semigroups and Finite Representations* (`arXiv:2106.02709`).

## Main definitions

* `Papers.arxiv_2106_02709.DemonicRefinesBase`: base relation `s ≼₁ t` (`main.tex:277`).
* `Papers.arxiv_2106_02709.DemonicRefinesStep`: staged inductive levels `≼ₙ` (`main.tex:278-281`).
* `Papers.arxiv_2106_02709.DemonicRefines`: inductive monotone-transitive closure `≼`
  (`main.tex:275,283`).

## Main results

* `Papers.arxiv_2106_02709.demonicRefines_sound`: the unnamed Lemma at `main.tex:285-295`,
  showing that `s ≼ t` implies `θ s ⊑ θ t` for every `{D, R, *}`-representation `θ`.
* `Papers.arxiv_2106_02709.not_representable_of_demonicRefines_cycle`: any `{D, R, *}`-structure
  with distinct elements `a ≠ b` satisfying `a ≼ b` and `b ≼ a` is not representable.
-/

public section

namespace Papers.arxiv_2106_02709

open FirstOrder SetRel

universe u v

variable {S : Type u} [drLang.Structure S]

/-- Base syntactic demonic refinement predicate `s ≼₁ t` (`main.tex:277`):
`∃ u v, D(u * v) = u * v ∧ s = R(u * D(v)) ∧ t = (s * v) * u`. -/
def DemonicRefinesBase (s t : S) : Prop :=
  ∃ u v : S,
    drDom (drComp u v) = drComp u v ∧
    s = drRan (drComp u (drDom v)) ∧
    t = drComp (drComp s v) u

/-- Introduction lemma for `DemonicRefinesBase`. -/
theorem DemonicRefinesBase.intro {s t : S} (u v : S)
    (huv : drDom (drComp u v) = drComp u v)
    (hs : s = drRan (drComp u (drDom v)))
    (ht : t = drComp (drComp s v) u) : DemonicRefinesBase s t :=
  ⟨u, v, huv, hs, ht⟩

/-- Literal finite-stage relation `≼_{n+1}` (`main.tex:277-281`), indexed with stage `0` equal to
`DemonicRefinesBase` (`≼₁`). -/
def DemonicRefinesStep : ℕ → S → S → Prop
  | 0, s, t => DemonicRefinesBase s t
  | n + 1, s, t =>
      (∃ s' t' u v : S,
        DemonicRefinesStep n s' t' ∧
        s = drComp (drComp u s') v ∧
        t = drComp (drComp u t') v) ∨
      (∃ v : S, DemonicRefinesStep n s v ∧ DemonicRefinesStep n v t)

/-- Inductive closure `≼` of `DemonicRefinesBase` under two-sided composition monotonicity and
transitivity (`main.tex:275-283`). -/
inductive DemonicRefines : S → S → Prop
  /-- Base clause `s ≼₁ t`. -/
  | base {s t : S} : DemonicRefinesBase s t → DemonicRefines s t
  /-- Two-sided composition monotonicity `s' ≼ t' → u * s' * v ≼ u * t' * v`. -/
  | comp {s' t' : S} (u v : S) :
      DemonicRefines s' t' →
      DemonicRefines (drComp (drComp u s') v) (drComp (drComp u t') v)
  /-- Transitivity `s ≼ v → v ≼ t → s ≼ t`. -/
  | trans {s v t : S} : DemonicRefines s v → DemonicRefines v t → DemonicRefines s t

/-- Every literal staged refinement `DemonicRefinesStep n s t` implies `DemonicRefines s t`. -/
theorem demonicRefines_of_step {n : ℕ} {s t : S} (h : DemonicRefinesStep n s t) :
    DemonicRefines s t := by
  induction n generalizing s t with
  | zero => exact .base h
  | succ n ih =>
    rcases h with ⟨s', t', u, v, hst', rfl, rfl⟩ | ⟨v, hsv, hvt⟩
    · exact .comp u v (ih hst')
    · exact .trans (ih hsv) (ih hvt)

/-- Soundness of the base clause `s ≼₁ t` in any `{D, R, *}`-representation (`main.tex:291-292`). -/
theorem demonicRefinesBase_sound {X : Type v} (θ : DRRepresentation S X) {s t : S}
    (h : DemonicRefinesBase s t) : relDRefines (θ s) (θ t) := by
  rcases h with ⟨u, v, huv, rfl, rfl⟩
  have hU : relDom (relDComp (θ u) (θ v)) = relDComp (θ u) (θ v) := by
    rw [← θ.coe_comp, ← θ.coe_dom, huv]
  have hSubUV : ∀ x y, (x, y) ∈ relDComp (θ u) (θ v) → x = y := by
    intro x y hxy
    rw [← hU] at hxy
    exact eq_of_mem_relDom hxy
  have hS : θ (drRan (drComp u (drDom v))) = relRan (relDComp (θ u) (relDom (θ v))) := by
    rw [θ.coe_ran, θ.coe_comp, θ.coe_dom]
  have hT : θ (drComp (drComp (drRan (drComp u (drDom v))) v) u) =
      relDComp (relDComp (θ (drRan (drComp u (drDom v)))) (θ v)) (θ u) := by
    rw [θ.coe_comp, θ.coe_comp]
  set R_s := θ (drRan (drComp u (drDom v)))
  set R_t := θ (drComp (drComp (drRan (drComp u (drDom v))) v) u)
  have hRs_sub_id : ∀ x y, (x, y) ∈ R_s → x = y := by
    intro x y hxy
    rw [hS] at hxy
    exact eq_of_mem_relRan hxy
  rw [relDRefines_iff]
  constructor
  · -- `relDom R_t ⊆ relDom R_s`
    rintro ⟨x, y⟩ hxy
    rw [mem_relDom_iff] at hxy ⊢
    rcases hxy with ⟨rfl, y', hy'⟩
    rw [hT, mem_relDComp_iff] at hy'
    rcases hy' with ⟨⟨w, hxw, _⟩, _⟩
    rw [mem_relDComp_iff] at hxw
    rcases hxw with ⟨⟨z, hxz, _⟩, _⟩
    exact ⟨rfl, z, hxz⟩
  · -- `relDom R_t ○ R_s ⊆ R_t`
    rintro ⟨x, y⟩ ⟨x', hx', hx'y⟩
    rw [mem_relDom_iff] at hx'
    rcases hx' with ⟨hx, y', hy'⟩
    subst hx
    have hxy : x = y := hRs_sub_id x y hx'y
    subst hxy
    rw [hT, mem_relDComp_iff] at hy' ⊢
    rcases hy' with ⟨⟨w', hxw', _⟩, hdomU⟩
    rw [mem_relDComp_iff] at hxw'
    rcases hxw' with ⟨_, hdomV⟩
    obtain ⟨z, hxz⟩ := hdomV x hx'y
    have hxS := hx'y
    rw [hS, mem_relRan_diag_iff] at hxS
    obtain ⟨a, hax⟩ := hxS
    rw [mem_relDComp_iff] at hax
    rcases hax with ⟨⟨b, hab, hbx⟩, haDomV⟩
    have hbx_eq : b = x := eq_of_mem_relDom hbx
    rw [hbx_eq] at hab
    have haz : (a, z) ∈ relDComp (θ u) (θ v) := by
      rw [mem_relDComp_iff]
      refine ⟨⟨x, hab, hxz⟩, ?_⟩
      intro c hac
      obtain ⟨_, hc⟩ := haDomV c hac
      rw [mem_relDom_iff] at hc
      exact hc.2
    have haz_eq : a = z := hSubUV a z haz
    rw [haz_eq] at hab
    have hxz_sv : (x, z) ∈ relDComp R_s (θ v) := by
      rw [mem_relDComp_iff]
      exact ⟨⟨x, hx'y, hxz⟩, hdomV⟩
    exact ⟨⟨z, hxz_sv, hab⟩, hdomU⟩

/-- Unnamed Lemma (`main.tex:285-295`): for any `s, t ∈ S`, if `s ≼ t`, then for every
`{D, R, *}`-representation `θ`, `θ s ⊑ θ t`. -/
theorem demonicRefines_sound {X : Type v} (θ : DRRepresentation S X) {s t : S}
    (h : DemonicRefines s t) : relDRefines (θ s) (θ t) := by
  induction h with
  | base hb => exact demonicRefinesBase_sound θ hb
  | comp u v _ ih =>
    rw [θ.coe_comp, θ.coe_comp, θ.coe_comp, θ.coe_comp]
    exact relDComp_mono_left (relDComp_mono_right ih)
  | trans _ _ ih₁ ih₂ => exact relDRefines_trans ih₁ ih₂

/-- Corollary of the Lemma at `main.tex:285-295` for the literal staged relation `≼_{n+1}`. -/
theorem demonicRefinesStep_sound {X : Type v} (θ : DRRepresentation S X) {n : ℕ} {s t : S}
    (h : DemonicRefinesStep n s t) : relDRefines (θ s) (θ t) :=
  demonicRefines_sound θ (demonicRefines_of_step h)

/-- If a `{D, R, *}`-structure contains distinct elements `a ≠ b` with `a ≼ b` and `b ≼ a`,
then it admits no `{D, R, *}`-representation (`main.tex:268`). -/
theorem not_representable_of_demonicRefines_cycle {a b : S} (hab_ne : a ≠ b)
    (hab : DemonicRefines a b) (hba : DemonicRefines b a) : ¬ DRRepresentable S := by
  intro hrep
  rcases drRepresentable_iff.mp hrep with ⟨X, ⟨θ⟩⟩
  have heq : θ a = θ b :=
    relDRefines_antisymm (demonicRefines_sound θ hab) (demonicRefines_sound θ hba)
  exact hab_ne (θ.coe_injective heq)

end Papers.arxiv_2106_02709
