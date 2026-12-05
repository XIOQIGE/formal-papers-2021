module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uli Fahrenberg, Christian Johnsen, Georg
   Struth, Krzysztof Ziemiański, "lr-Multisemigroups and Modal Convolution Algebras",
   arXiv:2105.00188 (v1), https://arxiv.org/abs/2105.00188. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00188.Convolution
public import Papers.arxiv_2105_00188.FinitaryConvolution
public import Papers.arxiv_2105_00188.ModalQuantale
public import Papers.arxiv_2105_00188.ValueQuantales

/-!
# Quantitative Modal Algebras and Liberal Modal Operators

Formalizes Section 11 of *$\ell r$-Multisemigroups and Modal Convolution
Algebras* (`arXiv:2105.00188v1`, lines 2636–2858 and 2958–3059): modal diamonds/boxes on modal
quantales, `DomElem Q`, and modal semirings; Boolean modal De Morgan and conjugation laws;
convolution modalities; and liberal domain/codomain over unital quantales.

## Formalization Notes

- `chantale.tex` line 2794 (`ρ ⊔ |α] σ = 1 ↔ [α| σ ⊔ ρ = 1`) swaps `ρ` and `σ`; we prove the
  repaired conjugation `σ ⊔ bbox a ρ = 1 ↔ fbox a σ ⊔ ρ = 1`.
- `chantale.tex` lines 2842–2844 fail outside `leftUnits X` and for `g ∉ domElements`: we prove
  `bbox f g = ⊥` off `leftUnits X` and `⨅_{ℓ w = e} bbox (f w) (g (r w))` on `e ∈ leftUnits X`.
-/

public section

namespace Papers.arxiv_2105_00188

open Multimagma (mcomp)
open LRMultimagma (leftMap rightMap)

universe u v

/-! ### 1. Modal Diamonds and Boxes on Modal Prequantales and Quantales -/

namespace ModalPrequantale
open NonUnitalPrequantale (mul_bot bot_mul mul_mono_left mul_mono_right
  mul_iSup_distrib iSup_mul_distrib mul_sup_distrib sup_mul_distrib)
section BasicOps
variable {Q : Type u} [CompleteLattice Q] [ModalPrequantale Q]

/-- Forward modal diamond `|a⟩ b = dom (a * b)` in a modal prequantale. -/
def fdia (a b : Q) : Q := dom (a * b)
lemma fdia_def : (fdia (Q := Q)) = fun a b ↦ dom (a * b) := by rfl
lemma fdia_apply (a b : Q) : fdia a b = dom (a * b) := by rfl
/-- Backward modal diamond `⟨a| b = cod (b * a)` in a modal prequantale. -/
def bdia (a b : Q) : Q := cod (b * a)
lemma bdia_def : (bdia (Q := Q)) = fun a b ↦ cod (b * a) := by rfl
lemma bdia_apply (a b : Q) : bdia a b = cod (b * a) := by rfl
/-- Forward modal box `[a| b = ⨆ {s ∈ domElements Q | |a⟩ s ≤ b}` in a modal prequantale. -/
def fbox (a b : Q) : Q := sSup {s : Q | s ∈ domElements Q ∧ fdia a s ≤ b}
lemma fbox_def : (fbox (Q := Q)) = fun a b ↦ sSup {s | s ∈ domElements Q ∧ fdia a s ≤ b} := by rfl
lemma fbox_apply (a b : Q) : fbox a b = sSup {s | s ∈ domElements Q ∧ fdia a s ≤ b} := by rfl
/-- Backward modal box `|a] b = ⨆ {s ∈ domElements Q | ⟨a| s ≤ b}` in a modal prequantale. -/
def bbox (a b : Q) : Q := sSup {s : Q | s ∈ domElements Q ∧ bdia a s ≤ b}
lemma bbox_def : (bbox (Q := Q)) = fun a b ↦ sSup {s | s ∈ domElements Q ∧ bdia a s ≤ b} := by rfl
lemma bbox_apply (a b : Q) : bbox a b = sSup {s | s ∈ domElements Q ∧ bdia a s ≤ b} := by rfl

/-- Closure of `domElements Q` under diamonds, boxes, and nonempty infima. -/
theorem fdia_mem_domElements (a b : Q) : fdia a b ∈ domElements Q := by
  rw [mem_domElements_iff, fdia_apply, dom_dom]
theorem bdia_mem_domElements (a b : Q) : bdia a b ∈ domElements Q := by
  rw [mem_domElements_iff, bdia_apply, dom_cod]
private lemma sSup_mem_domElements_of_subset {S : Set Q} (hS : S ⊆ domElements Q) :
    sSup S ∈ domElements Q := mem_domElements_iff.mpr <| dom_sSup (Q := Q) S ▸ le_antisymm
  (iSup₂_le fun _ hs ↦ (mem_domElements_iff.mp (hS hs)).le.trans (le_sSup hs))
  (sSup_le fun _ hs ↦ (mem_domElements_iff.mp (hS hs)).ge.trans (le_biSup dom hs))
theorem fbox_mem_domElements (a b : Q) : fbox a b ∈ domElements Q :=
  sSup_mem_domElements_of_subset fun _ h ↦ h.1
theorem bbox_mem_domElements (a b : Q) : bbox a b ∈ domElements Q :=
  sSup_mem_domElements_of_subset fun _ h ↦ h.1
theorem sInf_mem_domElements {S : Set Q} (hne : S.Nonempty) (hS : S ⊆ domElements Q) :
    sInf S ∈ domElements Q := by
  obtain ⟨s₀, hs₀⟩ := hne
  have hs01 := mem_subidentities_iff.mp (domElements_subset_subidentities (hS hs₀))
  exact mem_domElements_iff.mpr <| le_antisymm
    (le_sInf fun s hs ↦ (dom_mono (sInf_le hs)).trans_eq (mem_domElements_iff.mp (hS hs)))
    ((le_dom_mul _).trans ((mul_mono_right _ ((sInf_le hs₀).trans hs01)).trans_eq (mul_one _)))

/-- Forward and backward diamonds preserve arbitrary suprema and `⊥`. -/
theorem fdia_sSup (a : Q) (S : Set Q) : fdia a (sSup S) = ⨆ b ∈ S, fdia a b := by
  rw [fdia_apply, Prequantale.mul_sSup_distrib, dom_iSup]; exact iSup_congr fun _ ↦ dom_iSup _
theorem fdia_iSup {ι : Sort*} (a : Q) (f : ι → Q) : fdia a (⨆ i, f i) = ⨆ i, fdia a (f i) := by
  rw [fdia_apply, mul_iSup_distrib, dom_iSup]; rfl
theorem fdia_sup (a b c : Q) : fdia a (b ⊔ c) = fdia a b ⊔ fdia a c := by
  rw [fdia_apply, mul_sup_distrib, dom_sup]; rfl
@[simp] theorem fdia_bot (a : Q) : fdia a ⊥ = ⊥ := by rw [fdia_apply, mul_bot, dom_bot]
theorem bdia_sSup (a : Q) (S : Set Q) : bdia a (sSup S) = ⨆ b ∈ S, bdia a b := by
  rw [bdia_apply, Prequantale.sSup_mul_distrib, cod_iSup]; exact iSup_congr fun _ ↦ cod_iSup _
theorem bdia_iSup {ι : Sort*} (a : Q) (f : ι → Q) : bdia a (⨆ i, f i) = ⨆ i, bdia a (f i) := by
  rw [bdia_apply, iSup_mul_distrib, cod_iSup]; rfl
theorem bdia_sup (a b c : Q) : bdia a (b ⊔ c) = bdia a b ⊔ bdia a c := by
  rw [bdia_apply, sup_mul_distrib, cod_sup]; rfl
@[simp] theorem bdia_bot (a : Q) : bdia a ⊥ = ⊥ := by rw [bdia_apply, bot_mul, cod_bot]

/-- Raw Galois adjunctions between diamonds and boxes for `ρ ∈ domElements Q`. -/
theorem fdia_le_iff_le_fbox {a ρ b : Q} (hρ : ρ ∈ domElements Q) :
    fdia a ρ ≤ b ↔ ρ ≤ fbox a b :=
  ⟨fun h ↦ le_sSup ⟨hρ, h⟩, fun h ↦ (dom_mono (mul_mono_right a h)).trans <| by
    change fdia a (fbox a b) ≤ b; rw [fbox_apply, fdia_sSup]; exact iSup₂_le fun _ hs ↦ hs.2⟩
theorem bdia_le_iff_le_bbox {a ρ b : Q} (hρ : ρ ∈ domElements Q) :
    bdia a ρ ≤ b ↔ ρ ≤ bbox a b :=
  ⟨fun h ↦ le_sSup ⟨hρ, h⟩, fun h ↦ (cod_mono (mul_mono_left h a)).trans <| by
    change bdia a (bbox a b) ≤ b; rw [bbox_apply, bdia_sSup]; exact iSup₂_le fun _ hs ↦ hs.2⟩
end BasicOps

section WeaklyLocalOps
variable {Q : Type u} [CompleteLattice Q] [WeaklyLocalModalQuantale Q]
/-- Weak locality and weak composition inequalities in a weakly local modal quantale. -/
theorem fdia_le_fdia_dom (a b : Q) : fdia a b ≤ fdia a (dom b) :=
  WeaklyLocalModalQuantale.dom_mul_le a b
theorem bdia_le_bdia_cod (a b : Q) : bdia a b ≤ bdia a (cod b) :=
  WeaklyLocalModalQuantale.cod_mul_le b a
theorem fdia_mul_le (a b c : Q) : fdia (a * b) c ≤ fdia a (fdia b c) := by
  rw [fdia_apply, mul_assoc]; exact WeaklyLocalModalQuantale.dom_mul_le a (b * c)
theorem bdia_mul_le (a b c : Q) : bdia (a * b) c ≤ bdia b (bdia a c) := by
  rw [bdia_apply, ← mul_assoc]; exact WeaklyLocalModalQuantale.cod_mul_le (c * a) b
end WeaklyLocalOps

section ModalQuantaleOps
variable {Q : Type u} [CompleteLattice Q] [ModalQuantale Q]
/-- `a * b = ⊥ ↔ a * dom b = ⊥`, `cod a * b = ⊥ ↔ a * b = ⊥`, and diamond conjugation. -/
theorem mul_dom_eq_bot_iff (a b : Q) : a * b = ⊥ ↔ a * dom b = ⊥ :=
  ⟨fun h ↦ by rw [← dom_eq_bot_iff, ModalQuantale.dom_locality, h, dom_bot],
   fun h ↦ by rw [← dom_mul_self b, ← mul_assoc, h, bot_mul]⟩
theorem cod_mul_eq_bot_iff (a b : Q) : cod a * b = ⊥ ↔ a * b = ⊥ :=
  ⟨fun h ↦ by rw [← mul_cod_self a, mul_assoc, h, mul_bot],
   fun h ↦ by rw [← cod_eq_bot_iff, ModalQuantale.cod_locality, h, cod_bot]⟩
theorem dia_conj (a ρ σ : Q) : ρ * fdia a σ = ⊥ ↔ bdia a ρ * σ = ⊥ := by
  rw [fdia_apply, ← mul_dom_eq_bot_iff, ← mul_assoc, ← cod_mul_eq_bot_iff, bdia_apply]
/-- Diamond locality and composition laws in any modal quantale. -/
theorem fdia_dom (a b : Q) : fdia a b = fdia a (dom b) := by
  rw [fdia_apply, fdia_apply, ModalQuantale.dom_locality]
theorem bdia_cod (a b : Q) : bdia a b = bdia a (cod b) := by
  rw [bdia_apply, bdia_apply, ModalQuantale.cod_locality]
theorem fdia_mul (a b c : Q) : fdia (a * b) c = fdia a (fdia b c) := by
  rw [fdia_apply, mul_assoc, ← ModalQuantale.dom_locality]; rfl
theorem bdia_mul (a b c : Q) : bdia (a * b) c = bdia b (bdia a c) := by
  rw [bdia_apply, ← mul_assoc, ← ModalQuantale.cod_locality]; rfl

private lemma eq_of_dom_le {x y : Q} (hx : x ∈ domElements Q) (hy : y ∈ domElements Q)
    (h : ∀ ρ ∈ domElements Q, ρ ≤ x ↔ ρ ≤ y) : x = y :=
  le_antisymm ((h x hx).mp le_rfl) ((h y hy).mpr le_rfl)
/-- Composition laws for backward and forward boxes:
`|a * b] = |a] ∘ |b]` and `[a * b| = [b| ∘ [a|`. -/
theorem bbox_mul (a b c : Q) : bbox (a * b) c = bbox a (bbox b c) :=
  eq_of_dom_le (bbox_mem_domElements _ _) (bbox_mem_domElements _ _) fun ρ hρ ↦ by
    rw [← bdia_le_iff_le_bbox hρ, bdia_mul, bdia_le_iff_le_bbox (bdia_mem_domElements _ _),
      bdia_le_iff_le_bbox hρ]
theorem fbox_mul (a b c : Q) : fbox (a * b) c = fbox b (fbox a c) :=
  eq_of_dom_le (fbox_mem_domElements _ _) (fbox_mem_domElements _ _) fun ρ hρ ↦ by
    rw [← fdia_le_iff_le_fbox hρ, fdia_mul, fdia_le_iff_le_fbox (fdia_mem_domElements _ _),
      fdia_le_iff_le_fbox hρ]

/-- Demodulation laws `|a⟩ ρ ≤ σ ↔ a * ρ ≤ σ * a` and `⟨a| ρ ≤ σ ↔ ρ * a ≤ a * σ`. -/
theorem fdia_le_iff_mul_le {a ρ σ : Q} (hρ : ρ ∈ domElements Q) (hσ : σ ∈ domElements Q) :
    fdia a ρ ≤ σ ↔ a * ρ ≤ σ * a := by
  have hρ1 := mem_subidentities_iff.mp (domElements_subset_subidentities hρ)
  have hσd := mem_domElements_iff.mp hσ
  refine ⟨fun h ↦ ?_, fun h ↦ (dom_mono h).trans ?_⟩
  · have h1 := (dom_mul_self (a * ρ)).symm.le.trans (mul_mono_left h _)
    rw [← mul_assoc] at h1; exact h1.trans ((mul_mono_right _ hρ1).trans_eq (mul_one _))
  · rw [← hσd, dom_export, hσd]; exact (mul_mono_right σ (dom_le_one a)).trans_eq (mul_one σ)
theorem bdia_le_iff_mul_le {a ρ σ : Q} (hρ : ρ ∈ domElements Q) (hσ : σ ∈ domElements Q) :
    bdia a ρ ≤ σ ↔ ρ * a ≤ a * σ := by
  have hρ1 := mem_subidentities_iff.mp (domElements_subset_subidentities hρ)
  have hσc : cod σ = σ := mem_codElements_iff.mp (domElements_eq_codElements (Q := Q) ▸ hσ)
  refine ⟨fun h ↦ ?_, fun h ↦ (cod_mono h).trans ?_⟩
  · have h1 := (mul_cod_self (ρ * a)).symm.le.trans (mul_mono_right _ h)
    rw [mul_assoc] at h1; exact h1.trans ((mul_mono_left hρ1 _).trans_eq (one_mul _))
  · rw [← hσc, cod_export, hσc]; exact (mul_mono_left (cod_le_one a) σ).trans_eq (one_mul σ)
theorem le_bbox_iff_mul_le {a ρ σ : Q} (hρ : ρ ∈ domElements Q) (hσ : σ ∈ domElements Q) :
    ρ ≤ bbox a σ ↔ ρ * a ≤ a * σ := by rw [← bdia_le_iff_le_bbox hρ, bdia_le_iff_mul_le hρ hσ]
theorem le_fbox_iff_mul_le {a ρ σ : Q} (hρ : ρ ∈ domElements Q) (hσ : σ ∈ domElements Q) :
    ρ ≤ fbox a σ ↔ a * ρ ≤ σ * a := by rw [← fdia_le_iff_le_fbox hρ, fdia_le_iff_mul_le hρ hσ]

/-- Extremal (`sSup`/`sInf`) characterizations of boxes and diamonds via demodulation. -/
theorem bbox_eq_sSup_mul_le (a : Q) {σ : Q} (hσ : σ ∈ domElements Q) :
    bbox a σ = sSup {ρ | ρ ∈ domElements Q ∧ ρ * a ≤ a * σ} := by
  rw [bbox_apply]; congr 1; ext ρ; exact and_congr_right fun hρ ↦ bdia_le_iff_mul_le hρ hσ
theorem fbox_eq_sSup_mul_le (a : Q) {σ : Q} (hσ : σ ∈ domElements Q) :
    fbox a σ = sSup {ρ | ρ ∈ domElements Q ∧ a * ρ ≤ σ * a} := by
  rw [fbox_apply]; congr 1; ext ρ; exact and_congr_right fun hρ ↦ fdia_le_iff_mul_le hρ hσ
theorem fdia_eq_sInf_mul_le (a : Q) {ρ : Q} (hρ : ρ ∈ domElements Q) :
    fdia a ρ = sInf {σ | σ ∈ domElements Q ∧ a * ρ ≤ σ * a} := le_antisymm
  (le_sInf fun _ ⟨hσ, hm⟩ ↦ (fdia_le_iff_mul_le hρ hσ).mpr hm)
  (sInf_le ⟨fdia_mem_domElements a ρ, (fdia_le_iff_mul_le hρ (fdia_mem_domElements a ρ)).mp le_rfl⟩)
theorem bdia_eq_sInf_mul_le (a : Q) {ρ : Q} (hρ : ρ ∈ domElements Q) :
    bdia a ρ = sInf {σ | σ ∈ domElements Q ∧ ρ * a ≤ a * σ} := le_antisymm
  (le_sInf fun _ ⟨hσ, hm⟩ ↦ (bdia_le_iff_mul_le hρ hσ).mpr hm)
  (sInf_le ⟨bdia_mem_domElements a ρ, (bdia_le_iff_mul_le hρ (bdia_mem_domElements a ρ)).mp le_rfl⟩)
end ModalQuantaleOps
end ModalPrequantale

namespace DomElem
section ModalOps
variable {Q : Type u} [CompleteLattice Q] [ModalPrequantale Q]

/-- Forward diamond `|a⟩`, backward diamond `⟨a|`, forward box `[a|`, and backward box `|a]`
on `DomElem Q`. -/
def fdia (a : Q) (ρ : DomElem Q) : DomElem Q :=
  ⟨ModalPrequantale.fdia a ρ.val, ModalPrequantale.fdia_mem_domElements a ρ.val⟩
lemma fdia_def (a : Q) : fdia a = fun ρ ↦
    ⟨ModalPrequantale.fdia a ρ.val, ModalPrequantale.fdia_mem_domElements a ρ.val⟩ := by rfl
@[simp] lemma val_fdia (a : Q) (ρ) : (fdia a ρ).val = ModalPrequantale.fdia a ρ.val := by rfl
/-- Backward diamond `⟨a|` on `DomElem Q`. -/
def bdia (a : Q) (ρ : DomElem Q) : DomElem Q :=
  ⟨ModalPrequantale.bdia a ρ.val, ModalPrequantale.bdia_mem_domElements a ρ.val⟩
lemma bdia_def (a : Q) : bdia a = fun ρ ↦
    ⟨ModalPrequantale.bdia a ρ.val, ModalPrequantale.bdia_mem_domElements a ρ.val⟩ := by rfl
@[simp] lemma val_bdia (a : Q) (ρ) : (bdia a ρ).val = ModalPrequantale.bdia a ρ.val := by rfl
/-- Forward box `[a|` on `DomElem Q`. -/
def fbox (a : Q) (ρ : DomElem Q) : DomElem Q :=
  ⟨ModalPrequantale.fbox a ρ.val, ModalPrequantale.fbox_mem_domElements a ρ.val⟩
lemma fbox_def (a : Q) : fbox a = fun ρ ↦
    ⟨ModalPrequantale.fbox a ρ.val, ModalPrequantale.fbox_mem_domElements a ρ.val⟩ := by rfl
@[simp] lemma val_fbox (a : Q) (ρ) : (fbox a ρ).val = ModalPrequantale.fbox a ρ.val := by rfl
/-- Backward box `|a]` on `DomElem Q`. -/
def bbox (a : Q) (ρ : DomElem Q) : DomElem Q :=
  ⟨ModalPrequantale.bbox a ρ.val, ModalPrequantale.bbox_mem_domElements a ρ.val⟩
lemma bbox_def (a : Q) : bbox a = fun ρ ↦
    ⟨ModalPrequantale.bbox a ρ.val, ModalPrequantale.bbox_mem_domElements a ρ.val⟩ := by rfl
@[simp] lemma val_bbox (a : Q) (ρ) : (bbox a ρ).val = ModalPrequantale.bbox a ρ.val := by rfl

private lemma val_iSup {ι : Sort*} (f : ι → DomElem Q) : (⨆ i, f i).val = ⨆ i, (f i).val :=
  le_antisymm (sSup_le fun _ ⟨_, ⟨i, hi⟩, hb⟩ ↦ hb ▸ hi ▸ le_iSup (fun j ↦ (f j).val) i)
    (iSup_le fun i ↦ val_le_val.mpr (le_iSup f i))
private lemma map_sSup_eq {F : DomElem Q → DomElem Q} {G : Q → Q}
    (hFG : ∀ ρ, (F ρ).val = G ρ.val) (hG : ∀ S, G (sSup S) = ⨆ b ∈ S, G b)
    (S : Set (DomElem Q)) : F (sSup S) = ⨆ ρ ∈ S, F ρ := by
  ext; rw [hFG, val_sSup, hG]; simp only [val_iSup, hFG]; exact le_antisymm
    (iSup₂_le fun _ ⟨(ρ : DomElem Q), hρ, hb⟩ ↦ hb ▸ le_biSup (fun τ ↦ G τ.val) hρ)
    (iSup₂_le fun (ρ : DomElem Q) hρ ↦ le_iSup₂_of_le ρ.val ⟨ρ, hρ, rfl⟩ le_rfl)

/-- `DomElem.fdia a` and `DomElem.bdia a` preserve arbitrary suprema and `⊥`. -/
theorem fdia_sSup (a : Q) (S : Set (DomElem Q)) : fdia a (sSup S) = ⨆ ρ ∈ S, fdia a ρ :=
  map_sSup_eq (val_fdia a) (ModalPrequantale.fdia_sSup a) S
theorem fdia_iSup {ι : Sort*} (a : Q) (f : ι → DomElem Q) :
    fdia a (⨆ i, f i) = ⨆ i, fdia a (f i) := by rw [iSup, fdia_sSup, iSup_range]
theorem fdia_sup (a : Q) (ρ σ : DomElem Q) : fdia a (ρ ⊔ σ) = fdia a ρ ⊔ fdia a σ := by
  ext; simp [ModalPrequantale.fdia_sup]
@[simp] theorem fdia_bot (a : Q) : fdia a ⊥ = ⊥ := by ext; simp
theorem bdia_sSup (a : Q) (S : Set (DomElem Q)) : bdia a (sSup S) = ⨆ ρ ∈ S, bdia a ρ :=
  map_sSup_eq (val_bdia a) (ModalPrequantale.bdia_sSup a) S
theorem bdia_iSup {ι : Sort*} (a : Q) (f : ι → DomElem Q) :
    bdia a (⨆ i, f i) = ⨆ i, bdia a (f i) := by rw [iSup, bdia_sSup, iSup_range]
theorem bdia_sup (a : Q) (ρ σ : DomElem Q) : bdia a (ρ ⊔ σ) = bdia a ρ ⊔ bdia a σ := by
  ext; simp [ModalPrequantale.bdia_sup]
@[simp] theorem bdia_bot (a : Q) : bdia a ⊥ = ⊥ := by ext; simp

/-- Galois adjunctions `|a⟩ ⊣ [a|` and `⟨a| ⊣ |a]` on `DomElem Q`. -/
theorem fdia_galois (a : Q) : GaloisConnection (fdia a) (fbox a) := fun ρ _ ↦ by
  rw [← val_le_val, ← val_le_val]; exact ModalPrequantale.fdia_le_iff_le_fbox ρ.prop
theorem bdia_galois (a : Q) : GaloisConnection (bdia a) (bbox a) := fun ρ _ ↦ by
  rw [← val_le_val, ← val_le_val]; exact ModalPrequantale.bdia_le_iff_le_bbox ρ.prop
end ModalOps

section ModalQuantaleDomElem
variable {Q : Type u} [CompleteLattice Q] [ModalQuantale Q]
/-- Diamond conjugation, composition, and demodulation on `DomElem Q`. -/
theorem dia_conj (a : Q) (ρ σ : DomElem Q) : ρ ⊓ fdia a σ = ⊥ ↔ bdia a ρ ⊓ σ = ⊥ := by
  rw [DomElem.ext_iff, DomElem.ext_iff]; exact ModalPrequantale.dia_conj a ρ.val σ.val
theorem fdia_mul (a b : Q) (ρ : DomElem Q) : fdia (a * b) ρ = fdia a (fdia b ρ) := by
  ext; simp [ModalPrequantale.fdia_mul]
theorem bdia_mul (a b : Q) (ρ : DomElem Q) : bdia (a * b) ρ = bdia b (bdia a ρ) := by
  ext; simp [ModalPrequantale.bdia_mul]
theorem bbox_mul (a b : Q) (ρ : DomElem Q) : bbox (a * b) ρ = bbox a (bbox b ρ) := by
  ext; simp [ModalPrequantale.bbox_mul]
theorem fbox_mul (a b : Q) (ρ : DomElem Q) : fbox (a * b) ρ = fbox b (fbox a ρ) := by
  ext; simp [ModalPrequantale.fbox_mul]
theorem fdia_le_iff_mul_le {a : Q} {ρ σ : DomElem Q} : fdia a ρ ≤ σ ↔ a * ρ.val ≤ σ.val * a :=
  ModalPrequantale.fdia_le_iff_mul_le ρ.prop σ.prop
theorem bdia_le_iff_mul_le {a : Q} {ρ σ : DomElem Q} : bdia a ρ ≤ σ ↔ ρ.val * a ≤ a * σ.val :=
  ModalPrequantale.bdia_le_iff_mul_le ρ.prop σ.prop
theorem le_bbox_iff_mul_le {a : Q} {ρ σ : DomElem Q} : ρ ≤ bbox a σ ↔ ρ.val * a ≤ a * σ.val :=
  ModalPrequantale.le_bbox_iff_mul_le ρ.prop σ.prop
theorem le_fbox_iff_mul_le {a : Q} {ρ σ : DomElem Q} : ρ ≤ fbox a σ ↔ a * ρ.val ≤ σ.val * a :=
  ModalPrequantale.le_fbox_iff_mul_le ρ.prop σ.prop
end ModalQuantaleDomElem
end DomElem

namespace ModalSemiring
open DomainSemiring (dom dom_zero dom_add dom_mul_dom dom_mul_self dom_eq_zero_iff)
open CodomainSemiring (cod cod_zero cod_add cod_cod_mul cod_add_one add_mul_cod)
section
attribute [local instance] DomainSemiring.toIdemSemiring
variable {S : Type u} [ModalSemiring S]

/-- Forward modal diamond `|a⟩ b = dom (a * b)` in a modal semiring. -/
def fdia (a b : S) : S := dom (a * b)
lemma fdia_def : (fdia (S := S)) = fun a b ↦ dom (a * b) := by rfl
lemma fdia_apply (a b : S) : fdia a b = dom (a * b) := by rfl
/-- Backward modal diamond `⟨a| b = cod (b * a)` in a modal semiring. -/
def bdia (a b : S) : S := cod (b * a)
lemma bdia_def : (bdia (S := S)) = fun a b ↦ cod (b * a) := by rfl
lemma bdia_apply (a b : S) : bdia a b = cod (b * a) := by rfl

/-- Strictness, finite additivity, zero-annihilation, and conjugation in a modal semiring. -/
@[simp] theorem fdia_zero (a : S) : fdia a 0 = 0 := by rw [fdia_apply, mul_zero, dom_zero]
@[simp] theorem bdia_zero (a : S) : bdia a 0 = 0 := by rw [bdia_apply, zero_mul, cod_zero]
theorem fdia_add (a b c : S) : fdia a (b + c) = fdia a b + fdia a c := by
  rw [fdia_apply, mul_add, dom_add, fdia_apply, fdia_apply]
theorem bdia_add (a b c : S) : bdia a (b + c) = bdia a b + bdia a c := by
  rw [bdia_apply, add_mul, cod_add, bdia_apply, bdia_apply]
private lemma cod_mul_self_semiring (a : S) : a * cod a = a := le_antisymm
  ((mul_le_mul_right (add_eq_right_iff_le.mp (cod_add_one a)) a).trans_eq (mul_one a))
  (add_eq_right_iff_le.mp (add_mul_cod a))
private lemma cod_eq_zero_iff_semiring {a : S} : cod a = 0 ↔ a = 0 :=
  ⟨fun h ↦ by rw [← cod_mul_self_semiring a, h, mul_zero], fun h ↦ by rw [h, cod_zero]⟩
theorem mul_dom_eq_zero_iff (a b : S) : a * b = 0 ↔ a * dom b = 0 :=
  ⟨fun h ↦ by rw [← dom_eq_zero_iff, dom_mul_dom, h, dom_zero],
   fun h ↦ by rw [← dom_mul_self b, ← mul_assoc, h, zero_mul]⟩
theorem cod_mul_eq_zero_iff (a b : S) : cod a * b = 0 ↔ a * b = 0 :=
  ⟨fun h ↦ by rw [← cod_mul_self_semiring a, mul_assoc, h, mul_zero],
   fun h ↦ by rw [← cod_eq_zero_iff_semiring, cod_cod_mul, h, cod_zero]⟩
theorem dia_conj (a ρ σ : S) : ρ * fdia a σ = 0 ↔ bdia a ρ * σ = 0 := by
  rw [fdia_apply, ← mul_dom_eq_zero_iff, ← mul_assoc, ← cod_mul_eq_zero_iff, bdia_apply]
end
end ModalSemiring

/-! ### 2. Boolean Modal Quantales and Boolean Modal Semirings -/

section DomComplHelpers
variable {Q : Type u} [BooleanAlgebra Q] [One Q]
/-- Relative domain complement `1 \ x` in a Boolean prequantale or Boolean modal semiring. -/
@[expose] def domCompl (x : Q) : Q := 1 \ x
lemma domCompl_def : (domCompl (Q := Q)) = fun x ↦ 1 \ x := by rfl
lemma domCompl_apply (x : Q) : domCompl x = 1 \ x := by rfl
private lemma bool_inf_compl_eq_bot_iff {α : Type*} [BooleanAlgebra α] {a b : α} :
    a ⊓ bᶜ = ⊥ ↔ a ≤ b := disjoint_iff.symm.trans disjoint_compl_right_iff
private lemma domCompl_le_one {x : Q} : domCompl x ≤ 1 := sdiff_le
private lemma domCompl_domCompl {x : Q} (hx : x ≤ 1) : domCompl (domCompl x) = x := by
  rw [domCompl_apply, domCompl_apply, sdiff_sdiff_right_self, inf_of_le_right hx]
private lemma le_domCompl_iff_inf_eq_bot {x y : Q} (hx : x ≤ 1) : x ≤ domCompl y ↔ x ⊓ y = ⊥ := by
  rw [domCompl_apply, sdiff_eq, le_inf_iff, and_iff_right hx, ← bool_inf_compl_eq_bot_iff,
    compl_compl]
private lemma le_iff_inf_domCompl_eq_bot {x y : Q} (hx : x ≤ 1) : x ≤ y ↔ x ⊓ domCompl y = ⊥ := by
  rw [domCompl_apply, sdiff_eq, ← inf_assoc, inf_of_le_left hx, bool_inf_compl_eq_bot_iff]
end DomComplHelpers

namespace DomElem
section BooleanDomElem
variable {Q : Type u} [CompleteBooleanAlgebra Q] [ModalQuantale Q]

lemma mem_domElements_of_le_one {x : Q} (hx : x ≤ 1) : x ∈ domElements Q := by
  rw [domElements_eq_subidentities, mem_subidentities_iff]; exact hx
lemma le_one (ρ : DomElem Q) : ρ.val ≤ 1 :=
  mem_subidentities_iff.mp (domElements_subset_subidentities ρ.prop)

/-- Complete Boolean algebra structure on `DomElem Q` extending its complete lattice structure. -/
instance instCompleteBooleanAlgebra : CompleteBooleanAlgebra (DomElem Q) where
  __ := (inferInstance : CompleteLattice (DomElem Q))
  compl ρ := ⟨domCompl ρ.val, mem_domElements_of_le_one sdiff_le⟩
  sdiff ρ σ := ⟨ρ.val \ σ.val, mem_domElements_of_le_one (sdiff_le.trans (le_one ρ))⟩
  himp ρ σ := ⟨domCompl ρ.val ⊔ σ.val, mem_domElements_of_le_one (sup_le sdiff_le (le_one σ))⟩
  le_sup_inf ρ σ τ := (inferInstance : DistribLattice (DomElem Q)).le_sup_inf ρ σ τ
  inf_compl_le_bot ρ := by
    change ρ.val * domCompl ρ.val ≤ ⊥
    rw [domCompl_apply, mul_eq_inf_of_le_one (le_one ρ) sdiff_le, inf_sdiff_self_right]
  top_le_sup_compl ρ := (sup_sdiff_cancel_right (le_one ρ)).symm.le
  sdiff_eq ρ σ := ext <| by
    change ρ.val \ σ.val = ρ.val * (1 \ σ.val)
    rw [mul_eq_inf_of_le_one (le_one ρ) sdiff_le, sdiff_eq, sdiff_eq, ← inf_assoc,
      inf_of_le_left (le_one ρ)]
  himp_eq ρ σ := ext (sup_comm (domCompl ρ.val) σ.val)

@[simp] lemma val_compl (ρ : DomElem Q) : (ρᶜ).val = domCompl ρ.val := by rfl
@[simp] lemma val_sdiff (ρ σ : DomElem Q) : (ρ \ σ).val = ρ.val \ σ.val := by rfl

/-- De Morgan dualities and repaired box conjugation on `DomElem Q`. -/
theorem bbox_eq_compl_fdia_compl (a : Q) (ρ : DomElem Q) : bbox a ρ = (fdia a ρᶜ)ᶜ :=
  eq_of_forall_le_iff fun τ ↦ by rw [← bdia_galois a τ ρ, ← bool_inf_compl_eq_bot_iff,
    ← dia_conj, ← compl_compl (fdia a ρᶜ), bool_inf_compl_eq_bot_iff, compl_compl]
theorem fbox_eq_compl_bdia_compl (a : Q) (ρ : DomElem Q) : fbox a ρ = (bdia a ρᶜ)ᶜ :=
  eq_of_forall_le_iff fun τ ↦ by rw [← fdia_galois a τ ρ, ← bool_inf_compl_eq_bot_iff,
    inf_comm, dia_conj, inf_comm, ← compl_compl (bdia a ρᶜ), bool_inf_compl_eq_bot_iff, compl_compl]
theorem box_conj (a : Q) (ρ σ : DomElem Q) : σ ⊔ bbox a ρ = ⊤ ↔ fbox a σ ⊔ ρ = ⊤ := by
  have hsup (u v : DomElem Q) : u ⊔ v = ⊤ ↔ uᶜ ⊓ vᶜ = ⊥ := by
    rw [DomElem.ext_iff, DomElem.ext_iff, val_sup, val_top, val_inf, val_compl, val_compl,
      val_bot, mul_eq_inf_of_le_one (Q := Q) domCompl_le_one domCompl_le_one, domCompl_apply,
      domCompl_apply, ← sdiff_sup, sdiff_eq, bool_inf_compl_eq_bot_iff]
    exact ⟨fun h ↦ h ▸ le_rfl, fun h ↦ le_antisymm (sup_le (le_one u) (le_one v)) h⟩
  rw [hsup, hsup, bbox_eq_compl_fdia_compl, fbox_eq_compl_bdia_compl, compl_compl, compl_compl]
  exact dia_conj a σᶜ ρᶜ
end BooleanDomElem
end DomElem

namespace ModalPrequantale
section BooleanModalQuantale
variable {Q : Type u} [CompleteBooleanAlgebra Q] [ModalQuantale Q]
/-- Raw De Morgan dualities and repaired box conjugation in a Boolean modal quantale. -/
theorem bbox_eq_compl_fdia_compl {a ρ : Q} (hρ : ρ ∈ domElements Q) :
    bbox a ρ = domCompl (fdia a (domCompl ρ)) :=
  congrArg Subtype.val (DomElem.bbox_eq_compl_fdia_compl a ⟨ρ, hρ⟩)
theorem fbox_eq_compl_bdia_compl {a ρ : Q} (hρ : ρ ∈ domElements Q) :
    fbox a ρ = domCompl (bdia a (domCompl ρ)) :=
  congrArg Subtype.val (DomElem.fbox_eq_compl_bdia_compl a ⟨ρ, hρ⟩)
theorem box_conj {a ρ σ : Q} (hρ : ρ ∈ domElements Q) (hσ : σ ∈ domElements Q) :
    σ ⊔ bbox a ρ = 1 ↔ fbox a σ ⊔ ρ = 1 := by
  have h := DomElem.box_conj a ⟨ρ, hρ⟩ ⟨σ, hσ⟩; rw [DomElem.ext_iff, DomElem.ext_iff] at h; exact h
end BooleanModalQuantale
end ModalPrequantale

namespace BooleanModalSemiring
open DomainSemiring (dom dom_add_one)
open CodomainSemiring (cod cod_add_one)
open ModalSemiring (fdia bdia fdia_apply bdia_apply dia_conj)
variable {S : Type u} [BooleanModalSemiring S]

/-- Subidentity and monotonicity lemmas in a Boolean modal semiring. -/
theorem dom_le_one (a : S) : dom a ≤ 1 :=
  sup_eq_right.mp ((add_eq_sup _ _).symm.trans (dom_add_one a))
theorem cod_le_one (a : S) : cod a ≤ 1 :=
  sup_eq_right.mp ((add_eq_sup _ _).symm.trans (cod_add_one a))
theorem mul_mono_left {a b : S} (h : a ≤ b) (c : S) : a * c ≤ b * c :=
  sup_eq_right.mp (by rw [← sup_mul_distrib, sup_eq_right.mpr h])
theorem mul_mono_right (a : S) {b c : S} (h : b ≤ c) : a * b ≤ a * c :=
  sup_eq_right.mp (by rw [← mul_sup_distrib, sup_eq_right.mpr h])
theorem mul_self_of_le_one {x : S} (hx : x ≤ 1) : x * x = x := by
  have h0 : x * (1 \ x) ≤ ⊥ := (le_inf ((mul_mono_right x sdiff_le).trans_eq (mul_one x))
    ((mul_mono_left hx _).trans_eq (one_mul _))).trans_eq inf_sdiff_self_right
  refine le_antisymm ((mul_mono_right x hx).trans_eq (mul_one x)) ?_
  conv_lhs => rw [← mul_one x, ← sup_sdiff_cancel_right hx, mul_sup_distrib]
  exact sup_le le_rfl (h0.trans bot_le)
theorem mul_eq_inf_of_le_one {x y : S} (hx : x ≤ 1) (hy : y ≤ 1) : x * y = x ⊓ y :=
  le_antisymm (le_inf ((mul_mono_right x hy).trans_eq (mul_one x))
    ((mul_mono_left hx y).trans_eq (one_mul y))) <| (mul_self_of_le_one (inf_le_left.trans hx))
      |>.symm.le.trans ((mul_mono_right _ inf_le_right).trans (mul_mono_left inf_le_left y))
/-- Backward box operator `|a] ρ = 1 \ (|a⟩ (1 \ ρ))` in a Boolean modal semiring. -/
def bbox (a ρ : S) : S := domCompl (fdia a (domCompl ρ))
lemma bbox_def : (bbox (S := S)) = fun a ρ ↦ domCompl (fdia a (domCompl ρ)) := by rfl
lemma bbox_apply (a ρ : S) : bbox a ρ = domCompl (fdia a (domCompl ρ)) := by rfl
/-- Forward box operator `[a| ρ = 1 \ (⟨a| (1 \ ρ))` in a Boolean modal semiring. -/
def fbox (a ρ : S) : S := domCompl (bdia a (domCompl ρ))
lemma fbox_def : (fbox (S := S)) = fun a ρ ↦ domCompl (bdia a (domCompl ρ)) := by rfl
lemma fbox_apply (a ρ : S) : fbox a ρ = domCompl (bdia a (domCompl ρ)) := by rfl

/-- Galois adjunctions, De Morgan dualities, and repaired conjugation
in a Boolean modal semiring. -/
theorem fdia_le_iff_le_fbox {a τ ρ : S} (hτ : τ ≤ 1) (_hρ : ρ ≤ 1) :
    fdia a τ ≤ ρ ↔ τ ≤ fbox a ρ := by
  have hd : fdia a τ ≤ 1 := (fdia_apply a τ).symm ▸ dom_le_one (a * τ)
  rw [fbox_apply, le_domCompl_iff_inf_eq_bot hτ, le_iff_inf_domCompl_eq_bot hd, inf_comm τ _,
    inf_comm (fdia a τ) _, ← mul_eq_inf_of_le_one domCompl_le_one hd,
    ← mul_eq_inf_of_le_one ((bdia_apply a _).symm ▸ cod_le_one _) hτ, ← zero_eq_bot, dia_conj]
theorem bdia_le_iff_le_bbox {a τ ρ : S} (hτ : τ ≤ 1) (_hρ : ρ ≤ 1) :
    bdia a τ ≤ ρ ↔ τ ≤ bbox a ρ := by
  have hc : bdia a τ ≤ 1 := (bdia_apply a τ).symm ▸ cod_le_one (τ * a)
  rw [bbox_apply, le_domCompl_iff_inf_eq_bot hτ, le_iff_inf_domCompl_eq_bot hc,
    ← mul_eq_inf_of_le_one hτ ((fdia_apply a _).symm ▸ dom_le_one _),
    ← mul_eq_inf_of_le_one hc domCompl_le_one, ← zero_eq_bot, dia_conj]
theorem bbox_eq_compl_fdia_compl (a ρ : S) : bbox a ρ = domCompl (fdia a (domCompl ρ)) := by rfl
theorem fbox_eq_compl_bdia_compl (a ρ : S) : fbox a ρ = domCompl (bdia a (domCompl ρ)) := by rfl
theorem box_conj {a ρ σ : S} (hρ : ρ ≤ 1) (hσ : σ ≤ 1) :
    σ ⊔ bbox a ρ = 1 ↔ fbox a σ ⊔ ρ = 1 := by
  have hsup {u v : S} (hu : u ≤ 1) (hv : v ≤ 1) : u ⊔ v = 1 ↔ domCompl u ⊓ domCompl v = ⊥ := by
    rw [le_antisymm_iff, and_iff_right (sup_le hu hv), le_iff_inf_domCompl_eq_bot le_rfl,
      domCompl_apply, inf_of_le_right sdiff_le, sdiff_sup]; rfl
  have hd : fdia a (domCompl ρ) ≤ 1 := (fdia_apply a _).symm ▸ dom_le_one _
  have hc : bdia a (domCompl σ) ≤ 1 := (bdia_apply a _).symm ▸ cod_le_one _
  rw [bbox_apply, fbox_apply, hsup hσ domCompl_le_one, hsup domCompl_le_one hρ,
    domCompl_domCompl hd, domCompl_domCompl hc, ← mul_eq_inf_of_le_one domCompl_le_one hd,
    ← mul_eq_inf_of_le_one hc domCompl_le_one, ← zero_eq_bot, dia_conj]
end BooleanModalSemiring

/-! ### 3. Modal Operators in Convolution Quantales -/

namespace Conv
open ModalPrequantale (fdia bdia fbox bbox bdia_le_iff_le_bbox fdia_le_iff_le_fbox
  dom_mono cod_mono bbox_mem_domElements fbox_mem_domElements)
variable {X : Type u} {Q : Type v} [CompleteLattice Q] [ModalPrequantale Q]
/-- Pointwise forward and backward diamonds and basis expansion in `Conv X Q`. -/
theorem fdia_apply [LRMultimagma X] (f g : Conv X Q) (x : X) :
    fdia f g x = ⨆ (y : X) (z : X) (_ : x ∈ leftImage (mcomp y z)), fdia (f y) (g z) := by
  rw [ModalPrequantale.fdia_apply, dom_apply]; simp only [mul_apply, ModalPrequantale.dom_iSup]
  exact le_antisymm (iSup₂_le fun w hw ↦ iSup₂_le fun y z ↦ iSup_le fun h ↦
      le_iSup₂_of_le y z (le_iSup_of_le (mem_leftImage_iff.mpr ⟨w, h, hw⟩) le_rfl))
    (iSup₂_le fun y z ↦ iSup_le fun hx ↦ let ⟨w, h, hw⟩ := mem_leftImage_iff.mp hx
      le_iSup₂_of_le w hw (le_iSup₂_of_le y z (le_iSup_of_le h le_rfl)))
theorem fdia_apply_leftMap [LocalLRMultisemigroup X] (f g : Conv X Q) (x : X) :
    fdia f g x =
      ⨆ (y : X) (z : X) (_ : x ∈ leftImage (mcomp y (leftMap z))), fdia (f y) (g z) := by
  rw [fdia_apply]; exact iSup_congr fun y ↦ iSup_congr fun z ↦ by rw [locality_left]
theorem bdia_apply [LRMultimagma X] (f g : Conv X Q) (x : X) :
    bdia f g x = ⨆ (y : X) (z : X) (_ : x ∈ rightImage (mcomp z y)), bdia (f y) (g z) := by
  rw [ModalPrequantale.bdia_apply, cod_apply]; simp only [mul_apply, ModalPrequantale.cod_iSup]
  exact le_antisymm (iSup₂_le fun w hw ↦ iSup₂_le fun z y ↦ iSup_le fun h ↦
      le_iSup₂_of_le y z (le_iSup_of_le (mem_rightImage_iff.mpr ⟨w, h, hw⟩) le_rfl))
    (iSup₂_le fun y z ↦ iSup_le fun hx ↦ let ⟨w, h, hw⟩ := mem_rightImage_iff.mp hx
      le_iSup₂_of_le w hw (le_iSup₂_of_le z y (le_iSup_of_le h le_rfl)))
theorem fdia_eq_iSup_sdelta [LRMultimagma X] (f g : Conv X Q) :
    fdia f g = ⨆ (x : X) (y : X) (z : X),
      sdelta x (fdia (f y) (g z) * propVal Q (x ∈ leftImage (mcomp y z))) := by
  rw [eq_iSup_sdelta (fdia f g)]; refine iSup_congr fun x ↦ ?_
  simp only [fdia_apply, sdelta_iSup]
  exact iSup_congr fun y ↦ iSup_congr fun z ↦ by
    by_cases h : x ∈ leftImage (mcomp y z) <;> simp [h]

private lemma iInf_mem_domElements (p : X → Prop) (h : X → Q) (hne : ∃ a, p a)
    (hf : ∀ a, p a → h a ∈ domElements Q) : (⨅ (a : X) (_ : p a), h a) ∈ domElements Q := by
  rw [show (⨅ (a : X) (_ : p a), h a) = sInf (h '' {a | p a}) from le_antisymm
    (le_sInf fun _ ⟨a, ha, hfa⟩ ↦ hfa ▸ iInf₂_le a ha) (le_iInf₂ fun a ha ↦ sInf_le ⟨a, ha, rfl⟩)]
  exact ModalPrequantale.sInf_mem_domElements (hne.elim fun a ha ↦ ⟨h a, a, ha, rfl⟩)
    (Set.image_subset_iff.mpr hf)
private lemma sdelta_mem_domElements [LRMultimagma X] {e : X} (he : e ∈ leftUnits X) {r : Q}
    (hr : r ∈ domElements Q) : sdelta e r ∈ domElements (Conv X Q) :=
  mem_domElements_iff.mpr ⟨fun _ hx ↦ sdelta_apply_of_ne (by rintro rfl; exact hx he) r,
    fun e' _ ↦ by rcases eq_or_ne e' e with rfl | h <;>
      [simpa using hr; simp [sdelta_apply_of_ne h, ModalPrequantale.dom_bot]]⟩

/-- Pointwise backward and forward box formulas in `Conv X Q` (vanishing outside `leftUnits X`). -/
theorem bbox_apply_not_mem_leftUnits [LRMultimagma X] (f g : Conv X Q) {x : X}
    (hx : x ∉ leftUnits X) : bbox f g x = ⊥ :=
  (mem_domElements_iff.mp (bbox_mem_domElements f g)).1 x hx
theorem bbox_apply_mem_leftUnits [LRMultimagma X] (f g : Conv X Q) {e : X}
    (he : e ∈ leftUnits X) :
    bbox f g e = ⨅ (w : X) (_ : leftMap w = e), bbox (f w) (g (rightMap w)) := by
  let R := ⨅ (w : X) (_ : leftMap w = e), bbox (f w) (g (rightMap w))
  have hR : R ∈ domElements Q := iInf_mem_domElements _ _ ⟨e, mem_leftUnits_iff.mp he⟩
    fun _ _ ↦ bbox_mem_domElements _ _
  refine le_antisymm ?_ ((by simp [R] : R ≤ sdelta e R e).trans
    ((le_sSup ⟨sdelta_mem_domElements he hR, fun y ↦ ?_⟩ : sdelta e R ≤ bbox f g) e))
  · rw [ModalPrequantale.bbox_apply, sSup_apply]
    refine iSup₂_le fun ρ ⟨hρ, hρg⟩ ↦ le_iInf₂ fun w (hw : leftMap w = e) ↦ ?_
    rw [← bdia_le_iff_le_bbox ((mem_domElements_iff.mp hρ).2 e he)]
    have hm : ρ e * f w ≤ (ρ * f) w := le_iSup₂_of_le e w (le_iSup_of_le
      (by rw [← hw, LRMultimagma.leftMap_mcomp_self]; exact Set.mem_singleton w) le_rfl)
    have hle := hρg (rightMap w); rw [ModalPrequantale.bdia_apply, cod_apply] at hle
    exact (cod_mono hm).trans (hle.trans' (le_iSup₂_of_le w rfl le_rfl))
  · rw [ModalPrequantale.bdia_apply, cod_apply]; simp only [mul_apply, ModalPrequantale.cod_iSup]
    refine iSup₂_le fun w hw ↦ iSup₂_le fun u v ↦ iSup_le fun hwuv ↦ ?_
    by_cases hue : u = e
    · subst hue; rcases (mem_mcomp_of_mem_leftUnits he).mp hwuv with ⟨hev, rfl⟩
      simpa [ModalPrequantale.bdia_apply] using
        (bdia_le_iff_le_bbox hR).mpr (hw ▸ iInf₂_le w hev.symm)
    · simp [sdelta_apply_of_ne hue, NonUnitalPrequantale.bot_mul]
theorem bbox_apply_mem_leftUnits_of_mem_domElements [LRMultimagma X] (f : Conv X Q) {g : Conv X Q}
    (hg : g ∈ domElements (Conv X Q)) {e : X} (he : e ∈ leftUnits X) :
    bbox f g e = ⨅ (w : X) (_ : leftMap w = e),
      bbox (f w) (ModalPrequantale.dom (g (rightMap w))) := by
  rw [bbox_apply_mem_leftUnits f g he]; refine iInf_congr fun w ↦ iInf_congr fun _ ↦ ?_
  rw [Papers.arxiv_2105_00188.mem_domElements_iff.mp
    ((mem_domElements_iff.mp hg).2 _ (leftUnits_eq_rightUnits (X := X) ▸ by simp))]
theorem fbox_apply_not_mem_leftUnits [LRMultimagma X] (f g : Conv X Q) {x : X}
    (hx : x ∉ leftUnits X) : fbox f g x = ⊥ :=
  (mem_domElements_iff.mp (fbox_mem_domElements f g)).1 x hx
theorem fbox_apply_mem_leftUnits [LRMultimagma X] (f g : Conv X Q) {e : X}
    (he : e ∈ leftUnits X) :
    fbox f g e = ⨅ (w : X) (_ : rightMap w = e), fbox (f w) (g (leftMap w)) := by
  have her : e ∈ rightUnits X := leftUnits_eq_rightUnits (X := X) ▸ he
  let R := ⨅ (w : X) (_ : rightMap w = e), fbox (f w) (g (leftMap w))
  have hR : R ∈ domElements Q := iInf_mem_domElements _ _ ⟨e, mem_rightUnits_iff.mp her⟩
    fun _ _ ↦ fbox_mem_domElements _ _
  refine le_antisymm ?_ ((by simp [R] : R ≤ sdelta e R e).trans
    ((le_sSup ⟨sdelta_mem_domElements he hR, fun y ↦ ?_⟩ : sdelta e R ≤ fbox f g) e))
  · rw [ModalPrequantale.fbox_apply, sSup_apply]
    refine iSup₂_le fun ρ ⟨hρ, hρg⟩ ↦ le_iInf₂ fun w (hw : rightMap w = e) ↦ ?_
    rw [← fdia_le_iff_le_fbox ((mem_domElements_iff.mp hρ).2 e he)]
    have hm : f w * ρ e ≤ (f * ρ) w := le_iSup₂_of_le w e (le_iSup_of_le
      (by rw [← hw, LRMultimagma.self_mcomp_rightMap]; exact Set.mem_singleton w) le_rfl)
    have hle := hρg (leftMap w); rw [ModalPrequantale.fdia_apply, dom_apply] at hle
    exact (dom_mono hm).trans (hle.trans' (le_iSup₂_of_le w rfl le_rfl))
  · rw [ModalPrequantale.fdia_apply, dom_apply]; simp only [mul_apply, ModalPrequantale.dom_iSup]
    refine iSup₂_le fun w hw ↦ iSup₂_le fun u v ↦ iSup_le fun hwuv ↦ ?_
    by_cases hve : v = e
    · subst hve; rcases (mem_mcomp_of_mem_rightUnits her).mp hwuv with ⟨heu, rfl⟩
      simpa [ModalPrequantale.fdia_apply] using
        (fdia_le_iff_le_fbox hR).mpr (hw ▸ iInf₂_le w heu.symm)
    · simp [sdelta_apply_of_ne hve, NonUnitalPrequantale.mul_bot]
theorem fbox_apply_mem_leftUnits_of_mem_domElements [LRMultimagma X] (f : Conv X Q) {g : Conv X Q}
    (hg : g ∈ domElements (Conv X Q)) {e : X} (he : e ∈ leftUnits X) :
    fbox f g e = ⨅ (w : X) (_ : rightMap w = e),
      fbox (f w) (ModalPrequantale.dom (g (leftMap w))) := by
  rw [fbox_apply_mem_leftUnits f g he]; refine iInf_congr fun w ↦ iInf_congr fun _ ↦ ?_
  rw [Papers.arxiv_2105_00188.mem_domElements_iff.mp ((mem_domElements_iff.mp hg).2 _ (by simp))]
end Conv

/-! ### 4. Liberal Domain and Codomain over Unital Quantales -/

section LiberalDomCod
private lemma lib_delta_eq {X : Type u} {Q : Type v} [CompleteLattice Q] [Prequantale Q]
    (p : X → X) (f : Conv X Q) (x : X) :
    (⨆ (y : X) (_ : p y = x), f y) = ⨆ y : X, f y * Conv.delta (p y) x :=
  le_antisymm (iSup₂_le fun y hy ↦ le_iSup_of_le y (by simp [hy])) (iSup_le fun y ↦ by
    by_cases h : x = p y <;> [exact le_iSup₂_of_le y h.symm (by simp [h]);
      simp [Conv.delta_apply, Conv.propVal_neg h]])
private lemma lib_comp_eq {X : Type u} {Q : Type v} [CompleteLattice Q] {p₁ p₂ q : X → X}
    (hcomp : ∀ x, p₁ (p₂ x) = q x) (f : X → Q) (y : X) :
    (⨆ (x : X) (_ : p₁ x = y), ⨆ (z : X) (_ : p₂ z = x), f z) = ⨆ (z : X) (_ : q z = y), f z :=
  le_antisymm (iSup₂_le fun _ hx ↦ iSup₂_le fun z hz ↦ le_iSup₂_of_le z
    (by rw [← hx, ← hz, hcomp]) le_rfl) (iSup₂_le fun z hz ↦ le_iSup₂_of_le (p₂ z)
    (by rw [hcomp, hz]) (le_iSup₂_of_le z rfl le_rfl))
private lemma lib_sSup_eq {X : Type u} {Q : Type v} [CompleteLattice Q] (p : X → X)
    (S : Set (Conv X Q)) (y : X) :
    (⨆ (x : X) (_ : p x = y), sSup S x) = ⨆ f ∈ S, ⨆ (x : X) (_ : p x = y), f x := by
  simp only [Conv.sSup_apply]; exact le_antisymm
    (iSup₂_le fun x hx ↦ iSup₂_le fun f hf ↦ le_iSup₂_of_le f hf (le_iSup₂_of_le x hx le_rfl))
    (iSup₂_le fun f hf ↦ iSup₂_le fun x hx ↦ le_iSup₂_of_le x hx (le_iSup₂_of_le f hf le_rfl))
private lemma lib_mul_iSup {X : Type u} {Q : Type v} [CompleteLattice Q]
    (r : X → X → Set X) (p : X → X) (F : X → X → Q) (v : X) :
    (⨆ x, ⨆ (_ : p x = v), ⨆ y, ⨆ z, ⨆ (_ : x ∈ r y z), F y z) =
      ⨆ y, ⨆ z, ⨆ (_ : v ∈ p '' r y z), F y z := le_antisymm
  (iSup₂_le fun x hx ↦ iSup₂_le fun y z ↦ iSup_le fun h ↦ le_iSup₂_of_le y z
    (le_iSup_of_le ⟨x, h, hx⟩ le_rfl)) (iSup₂_le fun y z ↦ iSup_le fun ⟨x, h, hx⟩ ↦
    le_iSup₂_of_le x hx (le_iSup₂_of_le y z (le_iSup_of_le h le_rfl)))
section LiberalDefsAndBasic
variable {X : Type u} {Q : Type v} [LRMultimagma X] [CompleteLattice Q]

/-- Liberal domain `Dom(f) = ⨆ x, δ_{ℓ x}^{f x}` on `Conv X Q` without internal `dom` weights. -/
noncomputable def libDom (f : Conv X Q) : Conv X Q := Conv.convDom leftMap id f
lemma libDom_def (f : Conv X Q) : libDom f = Conv.convDom leftMap id f := by rfl
@[simp] lemma libDom_apply (f : Conv X Q) (y : X) :
    libDom f y = ⨆ (x : X) (_ : leftMap x = y), f x := Conv.convDom_apply leftMap id f y
/-- Liberal codomain `Cod(f) = ⨆ x, δ_{r x}^{f x}` on `Conv X Q`. -/
noncomputable def libCod (f : Conv X Q) : Conv X Q := Conv.convCod rightMap id f
lemma libCod_def (f : Conv X Q) : libCod f = Conv.convCod rightMap id f := by rfl
@[simp] lemma libCod_apply (f : Conv X Q) (y : X) :
    libCod f y = ⨆ (x : X) (_ : rightMap x = y), f x := Conv.convCod_apply rightMap id f y

/-- Pointwise delta formulas, suprema, unit, idempotence, and absorption for `libDom`/`libCod`. -/
theorem libDom_apply_eq_iSup_mul_delta [Prequantale Q] (f : Conv X Q) (x : X) :
    libDom f x = ⨆ y : X, f y * Conv.delta (leftMap y) x :=
  (libDom_apply f x).trans (lib_delta_eq leftMap f x)
theorem libCod_apply_eq_iSup_mul_delta [Prequantale Q] (f : Conv X Q) (x : X) :
    libCod f x = ⨆ y : X, f y * Conv.delta (rightMap y) x :=
  (libCod_apply f x).trans (lib_delta_eq rightMap f x)
theorem libDom_sSup (S : Set (Conv X Q)) : libDom (sSup S) = ⨆ f ∈ S, libDom f := by
  apply Conv.ext; funext y; simp only [libDom_apply, Conv.iSup_apply]; exact lib_sSup_eq leftMap S y
theorem libCod_sSup (S : Set (Conv X Q)) : libCod (sSup S) = ⨆ f ∈ S, libCod f :=
  Conv.ext <| funext fun y ↦ by simp only [libCod_apply, Conv.iSup_apply, lib_sSup_eq]
@[simp] theorem libDom_bot : libDom (⊥ : Conv X Q) = ⊥ := by ext y; simp
@[simp] theorem libCod_bot : libCod (⊥ : Conv X Q) = ⊥ := by ext y; simp
private lemma lib_one_eq [One Q] {p : X → X} (hp : ∀ x, x ∈ leftUnits X ↔ p x = x) (y : X) :
    (⨆ (x : X) (_ : p x = y), (1 : Conv X Q) x) = (1 : Conv X Q) y := by
  simp only [Conv.one_apply]; by_cases hy : y ∈ leftUnits X
  · rw [Conv.propVal_pos hy]; refine le_antisymm (iSup₂_le fun x _ ↦ ?_)
      (le_iSup₂_of_le y ((hp y).mp hy) (by rw [Conv.propVal_pos hy]))
    by_cases hx : x ∈ leftUnits X <;> simp [Conv.propVal_pos, Conv.propVal_neg, hx]
  · rw [Conv.propVal_neg hy]; exact le_antisymm (iSup₂_le fun x hx ↦ by
      rw [Conv.propVal_neg fun h ↦ hy (by have hpx := (hp x).mp h; rwa [← hx, hpx])]) bot_le
@[simp] theorem libDom_one [One Q] : libDom (1 : Conv X Q) = 1 :=
  Conv.ext <| funext fun y ↦ (libDom_apply 1 y).trans (lib_one_eq (fun _ ↦ mem_leftUnits_iff) y)
@[simp] theorem libCod_one [One Q] : libCod (1 : Conv X Q) = 1 := Conv.ext <| funext fun y ↦
  (libCod_apply 1 y).trans <|
    lib_one_eq (fun _ ↦ leftUnits_eq_rightUnits (X := X) ▸ mem_rightUnits_iff) y
@[simp] theorem libDom_idem (f : Conv X Q) : libDom (libDom f) = libDom f := by
  apply Conv.ext; funext y; simp only [libDom_apply]; exact lib_comp_eq leftMap_idem f y
@[simp] theorem libCod_idem (f : Conv X Q) : libCod (libCod f) = libCod f := by
  apply Conv.ext; funext y; simp only [libCod_apply]; exact lib_comp_eq rightMap_idem f y
@[simp] theorem libDom_cod (f : Conv X Q) : libDom (libCod f) = libCod f :=
  Conv.ext <| funext fun y ↦ by simp only [libDom_apply, libCod_apply, lib_comp_eq leftMap_rightMap]
@[simp] theorem libCod_dom (f : Conv X Q) : libCod (libDom f) = libDom f :=
  Conv.ext <| funext fun y ↦ by simp only [libCod_apply, libDom_apply, lib_comp_eq rightMap_leftMap]

/-- Fixed points of `libDom` are functions supported on `leftUnits X` and close under `sSup`/`⊔`. -/
theorem mem_libDom_fixed_iff {f : Conv X Q} : libDom f = f ↔ ∀ x ∉ leftUnits X, f x = ⊥ :=
  ⟨fun h x hx ↦ by rw [← h, libDom_def]; exact Conv.convDom_apply_of_not_mem_leftUnits id f hx,
   fun h ↦ Conv.ext <| funext fun x ↦ by
     by_cases hx : x ∈ leftUnits X
     · exact Conv.convDom_apply_of_mem_leftUnits rfl h hx
     · rw [libDom_def, Conv.convDom_apply_of_not_mem_leftUnits id f hx, h x hx]⟩
theorem libDom_fixed_sSup_mem {S : Set (Conv X Q)} (hS : ∀ f ∈ S, libDom f = f) :
    libDom (sSup S) = sSup S := by
  rw [libDom_sSup, sSup_eq_iSup]; exact iSup_congr fun f ↦ iSup_congr fun hf ↦ hS f hf
theorem libDom_fixed_sup_mem {f g : Conv X Q} (hf : libDom f = f) (hg : libDom g = g) :
    libDom (f ⊔ g) = f ⊔ g := by
  simpa [sSup_pair] using libDom_fixed_sSup_mem (S := {f, g}) (by simp [hf, hg])
end LiberalDefsAndBasic

section LiberalQuantaleLaws
variable {X : Type u} {Q : Type v} [LocalLRMultisemigroup X] [CompleteLattice Q] [UnitalQuantale Q]
omit [LocalLRMultisemigroup X] in
private lemma iSup_mul_reidx_left (P : X → X → Prop) (p : X → X) (f g : X → Q) :
    (⨆ y, ⨆ z, ⨆ (_ : P y z), (⨆ w, ⨆ (_ : p w = y), f w) * g z) =
      ⨆ w, ⨆ z, ⨆ (_ : P (p w) z), f w * g z := by
  simp only [NonUnitalPrequantale.iSup_mul_distrib]; exact le_antisymm (iSup₂_le fun _ z ↦
    iSup_le fun h ↦ iSup₂_le fun w hw ↦ le_iSup₂_of_le w z (le_iSup_of_le (hw.symm ▸ h) le_rfl))
    (iSup₂_le fun w z ↦ iSup_le fun h ↦
      le_iSup₂_of_le (p w) z (le_iSup_of_le h (le_iSup₂_of_le w rfl le_rfl)))
omit [LocalLRMultisemigroup X] in
private lemma iSup_mul_reidx_right (P : X → X → Prop) (p : X → X) (f g : X → Q) :
    (⨆ y, ⨆ z, ⨆ (_ : P y z), f y * (⨆ w, ⨆ (_ : p w = z), g w)) =
      ⨆ y, ⨆ w, ⨆ (_ : P y (p w)), f y * g w := by
  simp only [NonUnitalPrequantale.mul_iSup_distrib]; exact le_antisymm (iSup₂_le fun y _ ↦
    iSup_le fun h ↦ iSup₂_le fun w hw ↦ le_iSup₂_of_le y w (le_iSup_of_le (hw.symm ▸ h) le_rfl))
    (iSup₂_le fun y w ↦ iSup_le fun h ↦
      le_iSup₂_of_le y (p w) (le_iSup_of_le h (le_iSup₂_of_le w rfl le_rfl)))

/-- Locality and export laws for `libDom` and `libCod` over any unital quantale `Q`. -/
theorem libDom_locality (f g : Conv X Q) : libDom (f * libDom g) = libDom (f * g) := by
  apply Conv.ext; funext v; simp only [libDom_apply, Conv.mul_apply]
  rw [lib_mul_iSup, iSup_mul_reidx_right]; simp only [← leftImage_def, ← locality_left]
  simp only [leftImage_def]; exact (lib_mul_iSup _ _ _ _).symm
theorem libCod_locality (f g : Conv X Q) : libCod (libCod f * g) = libCod (f * g) := by
  apply Conv.ext; funext v; simp only [libCod_apply, Conv.mul_apply]
  rw [lib_mul_iSup, iSup_mul_reidx_left]; simp only [← rightImage_def, ← locality_right]
  simp only [rightImage_def]; exact (lib_mul_iSup _ _ _ _).symm
theorem libDom_export (f g : Conv X Q) : libDom (libDom f * g) = libDom f * libDom g := by
  apply Conv.ext; funext v; simp only [libDom_apply, Conv.mul_apply]
  rw [lib_mul_iSup, iSup_mul_reidx_left, iSup_mul_reidx_left, iSup_mul_reidx_right]
  simp only [← leftImage_def, leftImage_mcomp_leftMap]
theorem libCod_export (f g : Conv X Q) : libCod (f * libCod g) = libCod f * libCod g := by
  apply Conv.ext; funext v; simp only [libCod_apply, Conv.mul_apply]
  rw [lib_mul_iSup, iSup_mul_reidx_right, iSup_mul_reidx_left, iSup_mul_reidx_right]
  simp only [← rightImage_def, rightImage_mcomp_rightMap]

/-- Multiplication closure, pointwise product on `leftUnits X`, and lifted commutativity. -/
theorem libDom_fixed_mul_mem {f g : Conv X Q} (hf : libDom f = f) (hg : libDom g = g) :
    libDom (f * g) = f * g := by rw [← hf, libDom_export, hf, hg]
theorem libDom_fixed_mul_apply_of_mem_leftUnits {f g : Conv X Q} (hf : libDom f = f)
    (_hg : libDom g = g) {e : X} (he : e ∈ leftUnits X) : (f * g) e = f e * g e := by
  rw [Conv.mul_apply]; refine le_antisymm (iSup₂_le fun y z ↦ iSup_le fun heyz ↦ ?_) ?_
  · by_cases hy : y ∈ leftUnits X
    · rcases (mem_mcomp_of_mem_leftUnits hy).mp heyz with ⟨hyz, rfl⟩
      rw [hyz, mem_leftUnits_iff.mp he]
    · rw [mem_libDom_fixed_iff.mp hf y hy, NonUnitalPrequantale.bot_mul]; exact bot_le
  · have hmem : e ∈ mcomp (leftMap e) e := LRMultimagma.leftMap_mcomp_self e ▸ Set.mem_singleton e
    rw [mem_leftUnits_iff.mp he] at hmem; exact le_iSup₂_of_le e e (le_iSup_of_le hmem le_rfl)
theorem libDom_fixed_mul_comm (hcomm : ∀ a b : Q, a * b = b * a) {f g : Conv X Q}
    (hf : libDom f = f) (hg : libDom g = g) : f * g = g * f := by
  apply Conv.ext; funext x; by_cases hx : x ∈ leftUnits X
  · rw [libDom_fixed_mul_apply_of_mem_leftUnits hf hg hx,
      libDom_fixed_mul_apply_of_mem_leftUnits hg hf hx, hcomm]
  · rw [mem_libDom_fixed_iff.mp (libDom_fixed_mul_mem hf hg) x hx,
      mem_libDom_fixed_iff.mp (libDom_fixed_mul_mem hg hf) x hx]
end LiberalQuantaleLaws

section LiberalCounterexample
/-- Trivial `LRMultisemigroup` on `Unit` used to refute absorption and idempotency of `libDom`. -/
local instance instUnitLR : LRMultisemigroup Unit where
  mcomp _ _ := {()}; leftMap _ := (); rightMap _ := ()
  defined_imp_right_eq_left _ _ _ := rfl; leftMap_mcomp_self _ := rfl
  self_mcomp_rightMap _ := rfl; mcomp_assoc _ _ _ := rfl

/-- Non-absorption and non-idempotency of `libDom` in `Conv Unit ProbUnitQuantale`. -/
theorem libDom_not_absorptive_and_not_idempotent :
    let f : Conv Unit ProbUnitQuantale :=
      Conv.ofFun fun _ ↦ ProbUnitQuantale.ofUnitInterval ⟨1 / 2, by norm_num, by norm_num⟩
    f * f ≠ f ∧ ¬(f ≤ libDom f * f) := by
  intro f
  have hlib : libDom f = f :=
    mem_libDom_fixed_iff.mpr fun _ h ↦ absurd (mem_leftUnits_iff.mpr rfl) h
  have hmul : (f * f) () = ProbUnitQuantale.ofUnitInterval ⟨1 / 4, by norm_num, by norm_num⟩ := by
    rw [Conv.mul_apply, show (⨆ y : Unit, ⨆ z : Unit, ⨆ (_ : () ∈ mcomp y z), f y * f z) =
      f () * f () from le_antisymm (iSup₂_le fun _ _ ↦ iSup_le fun _ ↦ le_rfl)
        (le_iSup₂_of_le () () (le_iSup_of_le (Set.mem_singleton ()) le_rfl))]
    ext; norm_num [f]
  have hnle : ¬(f ≤ libDom f * f) := fun hle ↦ by
    have h := hle (); rw [hlib, hmul, ProbUnitQuantale.le_iff, ← Subtype.coe_le_coe] at h
    norm_num [f] at h
  exact ⟨fun heq ↦ hnle (by rw [hlib, heq]), hnle⟩
end LiberalCounterexample
end LiberalDomCod
end Papers.arxiv_2105_00188
