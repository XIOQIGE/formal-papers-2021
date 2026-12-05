module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Grosshans, Pierre Mckenzie, Luc
   Segoufin, "Tameness and the power of programs over monoids in DA", arXiv:2101.07495,
   https://arxiv.org/abs/2101.07495, DOI: https://doi.org/10.46298/lmcs-18(3:14)2022. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07495.CharacterizationDA
public import Papers.arxiv_2101_07495.LocallyDACategory

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Recognizing Valid `FinCat`-Paths in `SUL_r` (`arXiv:2101.07495`, Section 4)

Under standard Lean axioms, this module proves that for every finite category `C : FinCat` whose
local endomorphism monoids `endMon C p` belong to `DA`, every path-evaluation fibre on valid
`C`-paths over a finite edge alphabet `Γ` is recognized on valid paths by a strongly unambiguous
language `L' ∈ SUL_r` (`exists_isSUL_validPath_of_locallyDA`).
-/

public section

namespace Papers.arxiv_2101_07495

open PaperLib PaperLib.Monoid Cslib

private lemma comp_congr_left {C : FinCat} {f₁ f₂ g : C.Mor} (hf : f₁ = f₂)
    (h₁ : C.dst f₁ = C.src g) (h₂ : C.dst f₂ = C.src g) :
    C.comp f₁ g h₁ = C.comp f₂ g h₂ := by
  subst hf; rfl

private lemma comp_congr_right {C : FinCat} {f g₁ g₂ : C.Mor} (hg : g₁ = g₂)
    (h₁ : C.dst f = C.src g₁) (h₂ : C.dst f = C.src g₂) :
    C.comp f g₁ h₁ = C.comp f g₂ h₂ := by
  subst hg; rfl

private lemma comp_congr {C : FinCat} {f₁ f₂ g₁ g₂ : C.Mor} (hf : f₁ = f₂) (hg : g₁ = g₂)
    (h₁ : C.dst f₁ = C.src g₁) (h₂ : C.dst f₂ = C.src g₂) :
    C.comp f₁ g₁ h₁ = C.comp f₂ g₂ h₂ := by
  subst hf; subst hg; rfl

/-- Predicate asserting that `W : List Γ` is a composable path from `p` to `q` in `C` under
`edge : Γ → C.Mor`. -/
@[expose]
def IsValidPath (C : FinCat) {Γ : Type} (edge : Γ → C.Mor) :
    C.Ob → C.Ob → List Γ → Prop
  | p, q, [] => p = q
  | p, q, a :: rest => C.src (edge a) = p ∧ IsValidPath C edge (C.dst (edge a)) q rest

@[simp]
theorem isValidPath_nil (C : FinCat) {Γ : Type} (edge : Γ → C.Mor) (p q : C.Ob) :
    IsValidPath C edge p q [] ↔ p = q :=
  Iff.rfl

/-- Cons step for `IsValidPath`. -/
theorem isValidPath_cons (C : FinCat) {Γ : Type} (edge : Γ → C.Mor) (p q : C.Ob)
    (a : Γ) (rest : List Γ) :
    IsValidPath C edge p q (a :: rest) ↔
      C.src (edge a) = p ∧ IsValidPath C edge (C.dst (edge a)) q rest :=
  Iff.rfl

/-- Helper evaluating a valid path together with its source/destination invariants. -/
@[expose]
def evalValidPathAux (C : FinCat) {Γ : Type} (edge : Γ → C.Mor) :
    ∀ {p q : C.Ob} (W : List Γ), IsValidPath C edge p q W →
      {m : C.Mor // C.src m = p ∧ C.dst m = q}
  | p, _, [], h => ⟨C.idMor p, C.id_src p, (C.id_dst p).trans h⟩
  | _, _, a :: rest, ⟨hsrc, hrest⟩ =>
    let sub := evalValidPathAux C edge rest hrest
    ⟨C.comp (edge a) sub.1 sub.2.1.symm,
      (C.comp_src _ _ _).trans hsrc,
      (C.comp_dst _ _ _).trans sub.2.2⟩

/-- Composite morphism in `C` obtained by evaluating a valid path `IsValidPath C edge p q W`. -/
@[expose]
def evalValidPath (C : FinCat) {Γ : Type} (edge : Γ → C.Mor)
    {p q : C.Ob} {W : List Γ} (hW : IsValidPath C edge p q W) : C.Mor :=
  (evalValidPathAux C edge W hW).1

theorem evalValidPath_src_dst (C : FinCat) {Γ : Type} (edge : Γ → C.Mor)
    {p q : C.Ob} {W : List Γ} (hW : IsValidPath C edge p q W) :
    C.src (evalValidPath C edge hW) = p ∧ C.dst (evalValidPath C edge hW) = q :=
  (evalValidPathAux C edge W hW).2

theorem evalValidPath_cons (C : FinCat) {Γ : Type} (edge : Γ → C.Mor)
    {p q : C.Ob} {a : Γ} {W : List Γ} (hW : IsValidPath C edge p q (a :: W)) :
    evalValidPath C edge hW =
      C.comp (edge a) (evalValidPath C edge hW.2) (evalValidPath_src_dst C edge hW.2).1.symm :=
  rfl

theorem evalValidPath_congr_endpoints (C : FinCat) {Γ : Type} (edge : Γ → C.Mor)
    {p₁ p₂ q₁ q₂ : C.Ob} (hp : p₁ = p₂) (hq : q₁ = q₂) {W : List Γ}
    (h₁ : IsValidPath C edge p₁ q₁ W) (h₂ : IsValidPath C edge p₂ q₂ W) :
    evalValidPath C edge h₁ = evalValidPath C edge h₂ := by
  subst hp; subst hq; rfl

theorem validPath_append (C : FinCat) {Γ : Type} (edge : Γ → C.Mor) :
    ∀ {p r : C.Ob} {W₁ W₂ : List Γ},
      IsValidPath C edge p r (W₁ ++ W₂) ↔
        ∃ q : C.Ob, IsValidPath C edge p q W₁ ∧ IsValidPath C edge q r W₂
  | p, r, [], W₂ =>
    ⟨fun h ↦ ⟨p, rfl, h⟩, fun ⟨_, h1, h2⟩ ↦ h1 ▸ h2⟩
  | p, r, a :: W₁, W₂ => by
    dsimp [IsValidPath]
    rw [validPath_append C edge (W₁ := W₁)]
    exact ⟨fun ⟨h1, q, h2, h3⟩ ↦ ⟨q, ⟨h1, h2⟩, h3⟩,
      fun ⟨q, ⟨h1, h2⟩, h3⟩ ↦ ⟨h1, q, h2, h3⟩⟩

theorem evalValidPath_append (C : FinCat) {Γ : Type} (edge : Γ → C.Mor) :
    ∀ {p q r : C.Ob} {W₁ W₂ : List Γ}
      (h₁ : IsValidPath C edge p q W₁) (h₂ : IsValidPath C edge q r W₂),
      evalValidPath C edge ((validPath_append C edge).mpr ⟨q, h₁, h₂⟩) =
        C.comp (evalValidPath C edge h₁) (evalValidPath C edge h₂)
          ((evalValidPath_src_dst C edge h₁).2.trans (evalValidPath_src_dst C edge h₂).1.symm)
  | _, _, _, [], _, h₁, h₂ => by
    subst h₁
    exact (C.id_comp _ _ _).symm
  | _, _, _, a :: W₁, W₂, ⟨hsrc, h₁⟩, h₂ => by
    have ha12 : IsValidPath C edge _ _ (a :: (W₁ ++ W₂)) :=
      ⟨hsrc, (validPath_append C edge).mpr ⟨_, h₁, h₂⟩⟩
    have ha1 : IsValidPath C edge _ _ (a :: W₁) := ⟨hsrc, h₁⟩
    have ih := evalValidPath_append C edge h₁ h₂
    refine (evalValidPath_cons C edge ha12).trans ?_
    refine (comp_congr_right ih _
      (by rw [C.comp_src]; exact (evalValidPath_src_dst C edge h₁).1.symm)).trans ?_
    refine (C.comp_assoc (edge a) (evalValidPath C edge h₁) (evalValidPath C edge h₂)
      (evalValidPath_src_dst C edge h₁).1.symm
      ((evalValidPath_src_dst C edge h₁).2.trans
        (evalValidPath_src_dst C edge h₂).1.symm)).symm.trans ?_
    exact comp_congr_left (evalValidPath_cons C edge ha1).symm _ _

theorem evalValidPath_congr (C : FinCat) {Γ : Type} (edge : Γ → C.Mor)
    {p q : C.Ob} {W₁ W₂ : List Γ} (hEq : W₁ = W₂)
    (h₁ : IsValidPath C edge p q W₁) (h₂ : IsValidPath C edge p q W₂) :
    evalValidPath C edge h₁ = evalValidPath C edge h₂ := by
  subst hEq
  rfl

private lemma validPath_split_mid (C : FinCat) {Γ : Type} (edge : Γ → C.Mor)
    {p q : C.Ob} {w₁ w₂ : List Γ} {a : Γ}
    (hW : IsValidPath C edge p q (w₁ ++ [a] ++ w₂)) :
    ∃ (hw₁ : IsValidPath C edge p (C.src (edge a)) w₁)
      (hw₂ : IsValidPath C edge (C.dst (edge a)) q w₂),
      evalValidPath C edge hW =
        C.comp (C.comp (evalValidPath C edge hw₁) (edge a)
          (evalValidPath_src_dst C edge hw₁).2)
          (evalValidPath C edge hw₂)
          ((C.comp_dst _ _ _).trans (evalValidPath_src_dst C edge hw₂).1.symm) := by
  have hEq_list : w₁ ++ [a] ++ w₂ = w₁ ++ (a :: w₂) := by simp [List.append_assoc]
  have hW' : IsValidPath C edge p q (w₁ ++ (a :: w₂)) := hEq_list ▸ hW
  obtain ⟨q_mid, hw₁, haw₂⟩ := (validPath_append C edge).mp hW'
  dsimp [IsValidPath] at haw₂
  rcases haw₂ with ⟨hq_eq, hw₂⟩
  subst hq_eq
  refine ⟨hw₁, hw₂, ?_⟩
  have ha_w₂ : IsValidPath C edge (C.src (edge a)) q (a :: w₂) := ⟨rfl, hw₂⟩
  refine (evalValidPath_congr C edge hEq_list hW
    ((validPath_append C edge).mpr ⟨_, hw₁, ha_w₂⟩)).trans ?_
  refine (evalValidPath_append C edge hw₁ ha_w₂).trans ?_
  refine (comp_congr_right (evalValidPath_cons C edge ha_w₂) _
    ((evalValidPath_src_dst C edge hw₁).2.trans (C.comp_src _ _ _).symm)).trans ?_
  exact (C.comp_assoc (evalValidPath C edge hw₁) (edge a) (evalValidPath C edge hw₂)
    (evalValidPath_src_dst C edge hw₁).2 (evalValidPath_src_dst C edge hw₂).1.symm).symm

@[irreducible]
private noncomputable def cMorCard (C : FinCat) : ℕ :=
  let _ : Finite C.Mor := C.instFinMor
  @Fintype.card C.Mor (Fintype.ofFinite C.Mor)

@[irreducible]
private noncomputable def rCardCat (C : FinCat) (u : C.Mor) : ℕ :=
  let _ : Finite C.Mor := C.instFinMor
  let _ : Fintype C.Mor := Fintype.ofFinite C.Mor
  let _ : DecidablePred (fun z ↦ LeRCat C z u) := Classical.decPred _
  (Finset.univ.filter (fun z ↦ LeRCat C z u)).card

@[irreducible]
private noncomputable def lCardCat (C : FinCat) (v : C.Mor) : ℕ :=
  let _ : Finite C.Mor := C.instFinMor
  let _ : Fintype C.Mor := Fintype.ofFinite C.Mor
  let _ : DecidablePred (fun z ↦ LeLCat C z v) := Classical.decPred _
  (Finset.univ.filter (fun z ↦ LeLCat C z v)).card

@[irreducible]
private noncomputable def jCardCat (C : FinCat) (x : C.Mor) : ℕ :=
  let _ : Finite C.Mor := C.instFinMor
  let _ : Fintype C.Mor := Fintype.ofFinite C.Mor
  let _ : DecidablePred (fun z ↦ LeJCat C z x) := Classical.decPred _
  (Finset.univ.filter (fun z ↦ LeJCat C z x)).card

private lemma rCardCat_le_cMorCard (C : FinCat) (x : C.Mor) : rCardCat C x ≤ cMorCard C := by
  unfold rCardCat cMorCard
  let _ : Finite C.Mor := C.instFinMor
  let _ : Fintype C.Mor := Fintype.ofFinite C.Mor
  let _ : DecidablePred (fun z ↦ LeRCat C z x) := Classical.decPred _
  exact Finset.card_le_univ _

private lemma lCardCat_le_cMorCard (C : FinCat) (x : C.Mor) : lCardCat C x ≤ cMorCard C := by
  unfold lCardCat cMorCard
  let _ : Finite C.Mor := C.instFinMor
  let _ : Fintype C.Mor := Fintype.ofFinite C.Mor
  let _ : DecidablePred (fun z ↦ LeLCat C z x) := Classical.decPred _
  exact Finset.card_le_univ _

private lemma jCardCat_le_cMorCard (C : FinCat) (x : C.Mor) : jCardCat C x ≤ cMorCard C := by
  unfold jCardCat cMorCard
  let _ : Finite C.Mor := C.instFinMor
  let _ : Fintype C.Mor := Fintype.ofFinite C.Mor
  let _ : DecidablePred (fun z ↦ LeJCat C z x) := Classical.decPred _
  exact Finset.card_le_univ _

private lemma rCardCat_pos (C : FinCat) (u : C.Mor) : 1 ≤ rCardCat C u := by
  unfold rCardCat
  classical
  let _ : Finite C.Mor := C.instFinMor
  let _ : Fintype C.Mor := Fintype.ofFinite C.Mor
  exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, leRCat_refl C u⟩⟩

private lemma lCardCat_pos (C : FinCat) (v : C.Mor) : 1 ≤ lCardCat C v := by
  unfold lCardCat
  classical
  let _ : Finite C.Mor := C.instFinMor
  let _ : Fintype C.Mor := Fintype.ofFinite C.Mor
  exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, leLCat_refl C v⟩⟩

private lemma rCardCat_lt_of_ltR {C : FinCat} {u₂ u₁ : C.Mor}
    (h : LtRCat C u₂ u₁) : rCardCat C u₁ < rCardCat C u₂ := by
  unfold rCardCat
  classical
  let _ : Finite C.Mor := C.instFinMor
  let _ : Fintype C.Mor := Fintype.ofFinite C.Mor
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun z hz ↦ ?_, fun hEq ↦ h.2 ⟨h.1, ?_⟩⟩
  · rw [Finset.mem_filter] at hz ⊢
    exact ⟨Finset.mem_univ z, leRCat_trans hz.2 h.1⟩
  · have hmem : u₂ ∈ Finset.univ.filter (fun z ↦ LeRCat C z u₂) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u₂, leRCat_refl C u₂⟩
    rw [← hEq, Finset.mem_filter] at hmem
    exact hmem.2

private lemma lCardCat_lt_of_ltL {C : FinCat} {v₂ v₁ : C.Mor}
    (h : LtLCat C v₂ v₁) : lCardCat C v₁ < lCardCat C v₂ := by
  unfold lCardCat
  classical
  let _ : Finite C.Mor := C.instFinMor
  let _ : Fintype C.Mor := Fintype.ofFinite C.Mor
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun z hz ↦ ?_, fun hEq ↦ h.2 ⟨h.1, ?_⟩⟩
  · rw [Finset.mem_filter] at hz ⊢
    exact ⟨Finset.mem_univ z, leLCat_trans hz.2 h.1⟩
  · have hmem : v₂ ∈ Finset.univ.filter (fun z ↦ LeLCat C z v₂) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v₂, leLCat_refl C v₂⟩
    rw [← hEq, Finset.mem_filter] at hmem
    exact hmem.2

private lemma jCardCat_lt_of_ltJ {C : FinCat} {a b : C.Mor}
    (h1 : LeJCat C b a) (h2 : ¬ LeJCat C a b) : jCardCat C b < jCardCat C a := by
  unfold jCardCat
  classical
  let _ : Finite C.Mor := C.instFinMor
  let _ : Fintype C.Mor := Fintype.ofFinite C.Mor
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun z hz ↦ ?_, fun hEq ↦ h2 ?_⟩
  · rw [Finset.mem_filter] at hz ⊢
    exact ⟨Finset.mem_univ z, leJCat_trans hz.2 h1⟩
  · have hmem : a ∈ Finset.univ.filter (fun z ↦ LeJCat C z a) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, leJCat_refl C a⟩
    rw [← hEq, Finset.mem_filter] at hmem
    exact hmem.2

private lemma jCardCat_eq_of_eqJ {C : FinCat} {a b : C.Mor}
    (h1 : LeJCat C a b) (h2 : LeJCat C b a) : jCardCat C a = jCardCat C b := by
  unfold jCardCat
  dsimp only
  classical
  let _ : Finite C.Mor := C.instFinMor
  let _ : Fintype C.Mor := Fintype.ofFinite C.Mor
  congr 1
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hz ↦ leJCat_trans hz h1, fun hz ↦ leJCat_trans hz h2⟩

private lemma isSUL_exists_fintype {Γ : Type} {ι : Type*} [Fintype ι]
    {k_of : ι → ℕ} {L_of : ι → _root_.Language Γ}
    (h : ∀ i : ι, IsSUL Γ (k_of i) (L_of i)) :
    IsSUL Γ ((Finset.univ : Finset ι).sup k_of)
      ({w | ∃ i : ι, w ∈ L_of i} : _root_.Language Γ) := by
  classical
  let K := (Finset.univ : Finset ι).sup k_of
  let L_fin (T : Finset ι) : _root_.Language Γ := {w | ∃ i ∈ T, w ∈ L_of i}
  have hfin : ∀ T : Finset ι, IsSUL Γ K (L_fin T) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have hEq : L_fin ∅ = 0 := by
        ext w; change (∃ i ∈ (∅ : Finset ι), w ∈ L_of i) ↔ False; simp
      rw [hEq]
      exact isSUL_zero Γ K
    | @insert a T _ ih =>
      have hEq : L_fin (insert a T) = L_of a + L_fin T := by
        ext w
        rw [_root_.Language.mem_add]
        change (∃ i ∈ insert a T, w ∈ L_of i) ↔ w ∈ L_of a ∨ ∃ i ∈ T, w ∈ L_of i
        simp
      rw [hEq]
      exact .add ((h a).mono (Finset.le_sup (Finset.mem_univ a))) ih
  have hEq : ({w : List Γ | ∃ i : ι, w ∈ L_of i} : _root_.Language Γ) = L_fin Finset.univ := by
    ext w; simp [L_fin]
  rw [hEq]
  exact hfin Finset.univ

@[irreducible]
private noncomputable def reachMor (C : FinCat) {Γ : Type} (edge : Γ → C.Mor)
    (S : Finset Γ) (p q : C.Ob) : Finset C.Mor :=
  let _ : Finite C.Mor := C.instFinMor
  let _ : Fintype C.Mor := Fintype.ofFinite C.Mor
  let _ : DecidablePred (fun m ↦ ∃ (W : List Γ) (hW : IsValidPath C edge p q W),
    (∀ x ∈ W, x ∈ S) ∧ evalValidPath C edge hW = m) := Classical.decPred _
  Finset.univ.filter fun m ↦ ∃ (W : List Γ) (hW : IsValidPath C edge p q W),
    (∀ x ∈ W, x ∈ S) ∧ evalValidPath C edge hW = m

private lemma mem_reachMor_iff {C : FinCat} {Γ : Type} {edge : Γ → C.Mor}
    {S : Finset Γ} {p q : C.Ob} {m : C.Mor} :
    m ∈ reachMor C edge S p q ↔
      ∃ (W : List Γ) (hW : IsValidPath C edge p q W),
        (∀ x ∈ W, x ∈ S) ∧ evalValidPath C edge hW = m := by
  unfold reachMor
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma reachMor_src_dst {C : FinCat} {Γ : Type} {edge : Γ → C.Mor}
    {S : Finset Γ} {p q : C.Ob} {m : C.Mor} (hm : m ∈ reachMor C edge S p q) :
    C.src m = p ∧ C.dst m = q := by
  obtain ⟨W, hW, _, rfl⟩ := mem_reachMor_iff.mp hm
  exact evalValidPath_src_dst C edge hW

private def sandwichMor (C : FinCat) (u m v : C.Mor)
    (h1 : C.dst u = C.src m) (h2 : C.dst m = C.src v) : C.Mor :=
  C.comp (C.comp u m h1) v ((C.comp_dst u m h1).trans h2)

private lemma sandwich_split_mid_R {C : FinCat} (u v e m₁ m₂ m : C.Mor)
    (hu₁ : C.dst u = C.src m₁) (hm₁e : C.dst m₁ = C.src e) (hem₂ : C.dst e = C.src m₂)
    (hm₂v : C.dst m₂ = C.src v) (hum : C.dst u = C.src m) (hmv : C.dst m = C.src v)
    (hm : m = C.comp (C.comp m₁ e hm₁e) m₂ ((C.comp_dst m₁ e hm₁e).trans hem₂)) :
    let u' := C.comp (C.comp u m₁ hu₁) e ((C.comp_dst u m₁ hu₁).trans hm₁e)
    sandwichMor C u' m₂ v ((C.comp_dst _ e _).trans hem₂) hm₂v =
      sandwichMor C u m v hum hmv := by
  subst hm
  dsimp [sandwichMor]
  refine comp_congr_left ?_ _ _
  exact (C.comp_assoc (C.comp u m₁ hu₁) e m₂ ((C.comp_dst u m₁ hu₁).trans hm₁e) hem₂).trans
    ((C.comp_assoc u m₁ (C.comp e m₂ hem₂) hu₁ (hm₁e.trans (C.comp_src e m₂ hem₂).symm)).trans
      (comp_congr_right (C.comp_assoc m₁ e m₂ hm₁e hem₂).symm _ hum))

private lemma sandwich_split_mid_L {C : FinCat} (u v e m₁ m₂ m : C.Mor)
    (hu₁ : C.dst u = C.src m₁) (hm₁e : C.dst m₁ = C.src e) (hem₂ : C.dst e = C.src m₂)
    (hm₂v : C.dst m₂ = C.src v) (hum : C.dst u = C.src m) (hmv : C.dst m = C.src v)
    (hm : m = C.comp (C.comp m₁ e hm₁e) m₂ ((C.comp_dst m₁ e hm₁e).trans hem₂)) :
    let v' := C.comp e (C.comp m₂ v hm₂v) (hem₂.trans (C.comp_src m₂ v hm₂v).symm)
    sandwichMor C u m₁ v' hu₁ (hm₁e.trans (C.comp_src e _ _).symm) =
      sandwichMor C u m v hum hmv := by
  subst hm
  dsimp [sandwichMor]
  refine (C.comp_assoc (C.comp u m₁ hu₁) e (C.comp m₂ v hm₂v)
    ((C.comp_dst u m₁ hu₁).trans hm₁e) (hem₂.trans (C.comp_src m₂ v hm₂v).symm)).symm.trans ?_
  refine (C.comp_assoc (C.comp (C.comp u m₁ hu₁) e ((C.comp_dst u m₁ hu₁).trans hm₁e)) m₂ v
    ((C.comp_dst _ e _).trans hem₂) hm₂v).symm.trans ?_
  refine comp_congr_left ?_ _ _
  exact (C.comp_assoc (C.comp u m₁ hu₁) e m₂ ((C.comp_dst u m₁ hu₁).trans hm₁e) hem₂).trans
    ((C.comp_assoc u m₁ (C.comp e m₂ hem₂) hu₁ (hm₁e.trans (C.comp_src e m₂ hem₂).symm)).trans
      (comp_congr_right (C.comp_assoc m₁ e m₂ hm₁e hem₂).symm _ hum))

private noncomputable def innerPotCat (C : FinCat) {Γ : Type} (edge : Γ → C.Mor)
    (S : Finset Γ) (u v : C.Mor) : ℕ :=
  2 * cMorCard C * ((reachMor C edge S (C.dst u) (C.src v)).attach.sup fun m ↦
    cMorCard C - jCardCat C (sandwichMor C u m.1 v (reachMor_src_dst m.2).1.symm
      (reachMor_src_dst m.2).2)) +
    (rCardCat C u - 1) + (lCardCat C v - 1)

private def IsBadRCat (C : FinCat) {Γ : Type} (edge : Γ → C.Mor) (u : C.Mor) (a : Γ) : Prop :=
  ∃ (u' : C.Mor) (hu' : C.dst u' = C.src (edge a)),
    EqRCat C u u' ∧ LtRCat C u' (C.comp u' (edge a) hu')

private def IsBadLCat (C : FinCat) {Γ : Type} (edge : Γ → C.Mor) (v : C.Mor) (a : Γ) : Prop :=
  ∃ (v' : C.Mor) (hv' : C.dst (edge a) = C.src v'),
    EqLCat C v v' ∧ LtLCat C v' (C.comp (edge a) v' hv')

private def HasValidPathSUL (C : FinCat) {Γ : Type} (edge : Γ → C.Mor)
    (S : Finset Γ) (u v t : C.Mor) : Prop :=
  ∃ (k : ℕ) (L' : _root_.Language Γ),
    IsSUL Γ k L' ∧ (∀ W ∈ L', ∀ x ∈ W, x ∈ S) ∧
    ∀ (W : List Γ) (hW : IsValidPath C edge (C.dst u) (C.src v) W),
      W ∈ L' ↔ (∀ x ∈ W, x ∈ S) ∧
        sandwichMor C u (evalValidPath C edge hW) v
          (evalValidPath_src_dst C edge hW).1.symm
          (evalValidPath_src_dst C edge hW).2 = t

private lemma noBadR_reach_eqR {C : FinCat} {Γ : Type} {edge : Γ → C.Mor}
    {u : C.Mor} (T_sub : Finset Γ) (hno : ∀ b ∈ T_sub, ¬ IsBadRCat C edge u b) :
    ∀ {q : C.Ob} {W : List Γ} (hW : IsValidPath C edge (C.dst u) q W),
      (∀ x ∈ W, x ∈ T_sub) →
      EqRCat C u (C.comp u (evalValidPath C edge hW)
        (evalValidPath_src_dst C edge hW).1.symm) := by
  intro q W
  induction W using List.reverseRecOn generalizing q with
  | nil =>
    intro hW _
    subst hW
    let hW₀ : IsValidPath C edge (C.dst u) (C.dst u) [] := rfl
    have heq : C.comp u (evalValidPath C edge hW₀) (evalValidPath_src_dst C edge hW₀).1.symm = u :=
      (comp_congr_right (rfl : evalValidPath C edge hW₀ = C.idMor (C.dst u)) _
        (C.id_src (C.dst u)).symm).trans (C.comp_id u (C.dst u) (C.id_src (C.dst u)).symm)
    change EqRCat C u (C.comp u (evalValidPath C edge hW₀)
      (evalValidPath_src_dst C edge hW₀).1.symm)
    rw [heq]
    exact ⟨leRCat_refl C u, leRCat_refl C u⟩
  | append_singleton W a ihw =>
    intro hW hWT
    obtain ⟨q_mid, hW₁, ha_path⟩ := (validPath_append C edge).mp hW
    dsimp [IsValidPath] at ha_path
    have hprev := ihw hW₁ (fun x hx ↦ hWT x (List.mem_append_left [a] hx))
    have haT : a ∈ T_sub := hWT a (by simp)
    let u₁ := C.comp u (evalValidPath C edge hW₁) (evalValidPath_src_dst C edge hW₁).1.symm
    have hu₁_dst : C.dst u₁ = C.src (edge a) :=
      ((C.comp_dst _ _ _).trans (evalValidPath_src_dst C edge hW₁).2).trans ha_path.1.symm
    have heq_a : EqRCat C u₁ (C.comp u₁ (edge a) hu₁_dst) := by
      by_contra hnot
      exact hno a haT ⟨u₁, hu₁_dst, hprev, ⟨edge a, hu₁_dst, rfl⟩,
        fun hs ↦ hnot ⟨hs.2, hs.1⟩⟩
    have ha_v : IsValidPath C edge q_mid q [a] := ⟨ha_path.1, ha_path.2⟩
    have hev_eq : evalValidPath C edge hW =
        C.comp (evalValidPath C edge hW₁) (edge a)
          ((evalValidPath_src_dst C edge hW₁).2.trans ha_path.1.symm) := by
      have h2 := evalValidPath_append C edge hW₁ ha_v
      have ha_eq : evalValidPath C edge ha_v = edge a :=
        (evalValidPath_cons C edge ha_v).trans (C.comp_id _ _ _)
      exact h2.trans (comp_congr_right ha_eq _
        ((evalValidPath_src_dst C edge hW₁).2.trans ha_path.1.symm))
    have hcomp_eq : C.comp u (evalValidPath C edge hW)
          (evalValidPath_src_dst C edge hW).1.symm =
        C.comp u₁ (edge a) hu₁_dst :=
      (comp_congr_right hev_eq _
        ((evalValidPath_src_dst C edge hW₁).1.symm.trans (C.comp_src _ _ _).symm)).trans
        (C.comp_assoc u _ (edge a)
          (evalValidPath_src_dst C edge hW₁).1.symm
          ((evalValidPath_src_dst C edge hW₁).2.trans ha_path.1.symm)).symm
    rw [hcomp_eq]
    exact ⟨leRCat_trans hprev.1 heq_a.1, leRCat_trans heq_a.2 hprev.2⟩

private lemma noBadL_reach_eqL {C : FinCat} {Γ : Type} {edge : Γ → C.Mor}
    {v : C.Mor} (T_sub : Finset Γ) (hno : ∀ b ∈ T_sub, ¬ IsBadLCat C edge v b) :
    ∀ {p : C.Ob} {W : List Γ} (hW : IsValidPath C edge p (C.src v) W),
      (∀ x ∈ W, x ∈ T_sub) →
      EqLCat C v (C.comp (evalValidPath C edge hW) v
        (evalValidPath_src_dst C edge hW).2) := by
  intro p W
  induction W generalizing p with
  | nil =>
    intro hW _
    subst hW
    let hW₀ : IsValidPath C edge (C.src v) (C.src v) [] := rfl
    have heq : C.comp (evalValidPath C edge hW₀) v (evalValidPath_src_dst C edge hW₀).2 = v :=
      (comp_congr_left (rfl : evalValidPath C edge hW₀ = C.idMor (C.src v)) _
        (C.id_dst (C.src v))).trans (C.id_comp (C.src v) v (C.id_dst (C.src v)))
    change EqLCat C v (C.comp (evalValidPath C edge hW₀) v (evalValidPath_src_dst C edge hW₀).2)
    rw [heq]
    exact ⟨leLCat_refl C v, leLCat_refl C v⟩
  | cons a W ihw =>
    intro ⟨hsrc, hW⟩ hWT
    have hnext := ihw hW (fun x hx ↦ hWT x (List.mem_cons_of_mem a hx))
    have haT : a ∈ T_sub := hWT a List.mem_cons_self
    let v₁ := C.comp (evalValidPath C edge hW) v (evalValidPath_src_dst C edge hW).2
    have hv₁_src : C.dst (edge a) = C.src v₁ :=
      ((C.comp_src _ _ _).trans (evalValidPath_src_dst C edge hW).1).symm
    have heq_a : EqLCat C v₁ (C.comp (edge a) v₁ hv₁_src) := by
      by_contra hnot
      exact hno a haT ⟨v₁, hv₁_src, hnext, ⟨edge a, hv₁_src, rfl⟩,
        fun hs ↦ hnot ⟨hs.2, hs.1⟩⟩
    have haW_path : IsValidPath C edge p (C.src v) (a :: W) := ⟨hsrc, hW⟩
    have hcomp_eq : C.comp (evalValidPath C edge haW_path) v
          (evalValidPath_src_dst C edge haW_path).2 =
        C.comp (edge a) v₁ hv₁_src :=
      C.comp_assoc (edge a) (evalValidPath C edge hW) v
        (evalValidPath_src_dst C edge hW).1.symm
        (evalValidPath_src_dst C edge hW).2
    rw [hcomp_eq]
    exact ⟨leLCat_trans hnext.1 heq_a.1, leLCat_trans heq_a.2 hnext.2⟩

private lemma locallyDA_step_badR {C : FinCat} (hDA : ∀ p : C.Ob, IsDA (endMon C p))
    {Γ : Type} [Finite Γ] {edge : Γ → C.Mor} {S : Finset Γ} {u v : C.Mor}
    (hCase1 : ∃ a ∈ S, IsBadRCat C edge u a)
    (ih_sc : ∀ S' : Finset Γ, S'.card < S.card → ∀ u' v' t' : C.Mor,
      HasValidPathSUL C edge S' u' v' t')
    (ih_P : ∀ u' v' : C.Mor, innerPotCat C edge S u' v' < innerPotCat C edge S u v →
      ∀ t' : C.Mor, HasValidPathSUL C edge S u' v' t')
    (t : C.Mor) : HasValidPathSUL C edge S u v t := by
  classical
  let GoodR := S.filter fun b ↦ ¬ IsBadRCat C edge u b
  let BadR := S.filter (IsBadRCat C edge u)
  have hGood_lt : GoodR.card < S.card := by
    obtain ⟨a₀, ha₀S, ha₀B⟩ := hCase1
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ S, fun hEq ↦ ?_⟩
    have ha₀G : a₀ ∈ GoodR := hEq.symm ▸ ha₀S
    exact (Finset.mem_filter.mp ha₀G).2 ha₀B
  obtain ⟨k₀, L₀, hk₀, hL₀_sub, hL₀_iff⟩ := ih_sc GoodR hGood_lt u v t
  let Idx := Σ a : {x : Γ // x ∈ BadR},
    {m : C.Mor // m ∈ reachMor C edge GoodR (C.dst u) (C.src (edge a.1))}
  have h₁_ex : ∀ p : Idx,
      HasValidPathSUL C edge GoodR (C.idMor (C.dst u)) (C.idMor (C.src (edge p.1.1))) p.2.1 :=
    fun p ↦ ih_sc GoodR hGood_lt (C.idMor (C.dst u)) (C.idMor (C.src (edge p.1.1))) p.2.1
  let k₁ : Idx → ℕ := fun p ↦ Classical.choose (h₁_ex p)
  let L₁ : Idx → _root_.Language Γ :=
    fun p ↦ Classical.choose (Classical.choose_spec (h₁_ex p))
  have hL₁_spec : ∀ p : Idx,
      IsSUL Γ (k₁ p) (L₁ p) ∧ (∀ W ∈ L₁ p, ∀ x ∈ W, x ∈ GoodR) ∧
      ∀ (W : List Γ) (hW : IsValidPath C edge (C.dst (C.idMor (C.dst u)))
        (C.src (C.idMor (C.src (edge p.1.1)))) W),
        W ∈ L₁ p ↔ (∀ x ∈ W, x ∈ GoodR) ∧
          sandwichMor C (C.idMor (C.dst u)) (evalValidPath C edge hW)
            (C.idMor (C.src (edge p.1.1)))
            (evalValidPath_src_dst C edge hW).1.symm
            (evalValidPath_src_dst C edge hW).2 = p.2.1 :=
    fun p ↦ Classical.choose_spec (Classical.choose_spec (h₁_ex p))
  let u' : Idx → C.Mor := fun p ↦
    C.comp (C.comp u p.2.1 (reachMor_src_dst p.2.2).1.symm) (edge p.1.1)
      ((C.comp_dst _ _ _).trans (reachMor_src_dst p.2.2).2)
  have hpot_lt : ∀ p : Idx, innerPotCat C edge S (u' p) v < innerPotCat C edge S u v := fun p ↦ by
    obtain ⟨w₁_wit, hw₁_wit, hw₁G, hw₁_ev⟩ := mem_reachMor_iff.mp p.2.2
    have hu_m₁ : EqRCat C u (C.comp u p.2.1 (reachMor_src_dst p.2.2).1.symm) := by
      have h0 := noBadR_reach_eqR GoodR (fun b hb ↦ (Finset.mem_filter.mp hb).2) hw₁_wit hw₁G
      rwa [comp_congr_right hw₁_ev _ (reachMor_src_dst p.2.2).1.symm] at h0
    let u₁ := C.comp u p.2.1 (reachMor_src_dst p.2.2).1.symm
    have hu₁_dst : C.dst u₁ = C.src (edge p.1.1) :=
      (C.comp_dst _ _ _).trans (reachMor_src_dst p.2.2).2
    have ha_bad : IsBadRCat C edge u p.1.1 := (Finset.mem_filter.mp p.1.2).2
    have haS : p.1.1 ∈ S := (Finset.mem_filter.mp p.1.2).1
    have hltR_u' : LtRCat C u (u' p) := by
      refine ⟨leRCat_trans ⟨edge p.1.1, hu₁_dst, rfl⟩ hu_m₁.2, fun hEq ↦ ?_⟩
      rcases ha_bad with ⟨u_b, hu_b_dst, hu_ub, hlt_ub⟩
      have hu₁_ub : EqRCat C u₁ u_b :=
        ⟨leRCat_trans hu_m₁.2 hu_ub.1, leRCat_trans hu_ub.2 hu_m₁.1⟩
      have hu'_u₁ : EqRCat C (u' p) u₁ :=
        ⟨leRCat_trans hEq.1 hu_m₁.1, leRCat_trans hu_m₁.2 hEq.2⟩
      have hub_r := greens_cat_da_R hDA hu₁_dst hu_b_dst hu₁_ub hu'_u₁
      exact hlt_ub.2 ⟨leRCat_trans hub_r.1 hu₁_ub.1, leRCat_trans hu₁_ub.2 hub_r.2⟩
    have hsup_le :
        ((reachMor C edge S (C.dst (u' p)) (C.src v)).attach.sup fun m ↦
          cMorCard C - jCardCat C (sandwichMor C (u' p) m.1 v (reachMor_src_dst m.2).1.symm
            (reachMor_src_dst m.2).2)) ≤
        ((reachMor C edge S (C.dst u) (C.src v)).attach.sup fun m ↦
          cMorCard C - jCardCat C (sandwichMor C u m.1 v (reachMor_src_dst m.2).1.symm
            (reachMor_src_dst m.2).2)) := by
      apply Finset.sup_le
      rintro ⟨m₂, hm₂⟩ _
      obtain ⟨w₂, hw₂, hw₂S, hm₂_ev⟩ := mem_reachMor_iff.mp hm₂
      have hw_comb_S : ∀ x ∈ w₁_wit ++ [p.1.1] ++ w₂, x ∈ S := fun x hx ↦ by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with (h1 | rfl) | h2
        · exact (Finset.mem_filter.mp (hw₁G x h1)).1
        · exact haS
        · exact hw₂S x h2
      have hw₂_adj : IsValidPath C edge (C.dst (edge p.1.1)) (C.src v) w₂ := by
        dsimp [u'] at hw₂; rwa [C.comp_dst] at hw₂
      have hw_comb_path : IsValidPath C edge (C.dst u) (C.src v)
          (w₁_wit ++ [p.1.1] ++ w₂) := by
        rw [List.append_assoc]
        exact (validPath_append C edge).mpr ⟨C.src (edge p.1.1), hw₁_wit, rfl, hw₂_adj⟩
      let m_comb := evalValidPath C edge hw_comb_path
      have hm_comb : m_comb ∈ reachMor C edge S (C.dst u) (C.src v) :=
        mem_reachMor_iff.mpr ⟨_, hw_comb_path, hw_comb_S, rfl⟩
      obtain ⟨hw₁', hw₂', hev_sp⟩ := validPath_split_mid C edge hw_comb_path
      have hev1 : evalValidPath C edge hw₁' = p.2.1 := hw₁_ev
      have hev2 : evalValidPath C edge hw₂' = evalValidPath C edge hw₂ :=
        evalValidPath_congr_endpoints C edge (by dsimp [u']; rw [C.comp_dst]) rfl hw₂' hw₂
      have hem₂_eq : C.dst (edge p.1.1) = C.src (evalValidPath C edge hw₂) :=
        (C.comp_dst _ _ _).symm.trans (evalValidPath_src_dst C edge hw₂).1.symm
      have hm_eq : m_comb =
          C.comp (C.comp p.2.1 (edge p.1.1) (reachMor_src_dst p.2.2).2)
            (evalValidPath C edge hw₂) ((C.comp_dst _ _ _).trans hem₂_eq) :=
        hev_sp.trans (comp_congr (comp_congr_left hev1 _ _) hev2 _ _)
      have hsand_m₂ :
          sandwichMor C (u' p) m₂ v (reachMor_src_dst hm₂).1.symm (reachMor_src_dst hm₂).2 =
          sandwichMor C (u' p) (evalValidPath C edge hw₂) v
            ((C.comp_dst _ _ _).trans hem₂_eq) (evalValidPath_src_dst C edge hw₂).2 :=
        comp_congr_left (comp_congr_right hm₂_ev.symm _ _) _ _
      have hsand_eq := sandwich_split_mid_R u v (edge p.1.1) p.2.1 (evalValidPath C edge hw₂)
        m_comb (reachMor_src_dst p.2.2).1.symm (reachMor_src_dst p.2.2).2 hem₂_eq
        (evalValidPath_src_dst C edge hw₂).2
        (reachMor_src_dst hm_comb).1.symm (reachMor_src_dst hm_comb).2 hm_eq
      dsimp only
      rw [hsand_m₂, hsand_eq]
      exact Finset.le_sup
        (f := fun m₀ : {x // x ∈ reachMor C edge S (C.dst u) (C.src v)} ↦
          cMorCard C - jCardCat C (sandwichMor C u m₀.1 v (reachMor_src_dst m₀.2).1.symm
            (reachMor_src_dst m₀.2).2))
        (Finset.mem_attach _ ⟨m_comb, hm_comb⟩)
    have hr_lt := rCardCat_lt_of_ltR hltR_u'
    have hr_pos := rCardCat_pos C (u' p)
    have hmul := Nat.mul_le_mul_left (2 * cMorCard C) hsup_le
    dsimp [innerPotCat]
    omega
  have h₂_ex : ∀ p : Idx, HasValidPathSUL C edge S (u' p) v t :=
    fun p ↦ ih_P (u' p) v (hpot_lt p) t
  let k₂ : Idx → ℕ := fun p ↦ Classical.choose (h₂_ex p)
  let L₂ : Idx → _root_.Language Γ :=
    fun p ↦ Classical.choose (Classical.choose_spec (h₂_ex p))
  have hL₂_spec : ∀ p : Idx,
      IsSUL Γ (k₂ p) (L₂ p) ∧ (∀ W ∈ L₂ p, ∀ x ∈ W, x ∈ S) ∧
      ∀ (W : List Γ) (hW : IsValidPath C edge (C.dst (u' p)) (C.src v) W),
        W ∈ L₂ p ↔ (∀ x ∈ W, x ∈ S) ∧
          sandwichMor C (u' p) (evalValidPath C edge hW) v
            (evalValidPath_src_dst C edge hW).1.symm
            (evalValidPath_src_dst C edge hW).2 = t :=
    fun p ↦ Classical.choose_spec (Classical.choose_spec (h₂_ex p))
  let Lp : Idx → _root_.Language Γ := fun p ↦ markedConcat (L₁ p) p.1.1 (L₂ p)
  have hLp_sul : ∀ p : Idx, IsSUL Γ (k₁ p + k₂ p + 1) (Lp p) := fun p ↦
    isSUL_markedConcat_left p.1.1 (hL₁_spec p).1 (hL₂_spec p).1
      (fun z hz haz ↦
        (Finset.mem_filter.mp ((hL₁_spec p).2.1 z hz p.1.1 haz)).2
          (Finset.mem_filter.mp p.1.2).2)
  let L_union : _root_.Language Γ := {w | ∃ p : Idx, w ∈ Lp p}
  let K_union := (Finset.univ : Finset Idx).sup fun p ↦ k₁ p + k₂ p + 1
  have hL_union_sul : IsSUL Γ K_union L_union := isSUL_exists_fintype hLp_sul
  refine ⟨max k₀ K_union, L₀ + L_union,
    .add (hk₀.mono (Nat.le_max_left _ _)) (hL_union_sul.mono (Nat.le_max_right _ _)),
    fun W hW_mem x hx ↦ ?_, fun W hW ↦ ?_⟩
  · rcases (_root_.Language.mem_add L₀ L_union W).mp hW_mem with
      h0 | ⟨p, w₁, hw₁, w₂, hw₂, rfl⟩
    · exact (Finset.mem_filter.mp (hL₀_sub W h0 x hx)).1
    · simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with (hx₁ | rfl) | hx₂
      · exact (Finset.mem_filter.mp ((hL₁_spec p).2.1 w₁ hw₁ x hx₁)).1
      · exact (Finset.mem_filter.mp p.1.2).1
      · exact (hL₂_spec p).2.1 w₂ hw₂ x hx₂
  · rw [_root_.Language.mem_add]
    constructor
    · rintro (h0 | ⟨p, w₁, hw₁, w₂, hw₂, rfl⟩)
      · obtain ⟨hWG, hsand⟩ := (hL₀_iff W hW).mp h0
        exact ⟨fun x hx ↦ (Finset.mem_filter.mp (hWG x hx)).1, hsand⟩
      · obtain ⟨hw₁_p, hw₂_p, hev_sp⟩ := validPath_split_mid C edge hW
        have hw₁_id : IsValidPath C edge (C.dst (C.idMor (C.dst u)))
            (C.src (C.idMor (C.src (edge p.1.1)))) w₁ := by
          rw [C.id_dst, C.id_src]; exact hw₁_p
        have hm₁_eq : evalValidPath C edge hw₁_p = p.2.1 := by
          have h := ((hL₁_spec p).2.2 w₁ hw₁_id).mp hw₁ |>.2
          dsimp [sandwichMor] at h
          rw [C.comp_id, C.id_comp,
            evalValidPath_congr_endpoints C edge (C.id_dst _) (C.id_src _) hw₁_id hw₁_p] at h
          exact h
        have hw₂_u' : IsValidPath C edge (C.dst (u' p)) (C.src v) w₂ := by
          dsimp [u']; rw [C.comp_dst]; exact hw₂_p
        have hsand₂ := ((hL₂_spec p).2.2 w₂ hw₂_u').mp hw₂ |>.2
        refine ⟨fun x hx ↦ ?_, ?_⟩
        · simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with (hx₁ | rfl) | hx₂
          · exact (Finset.mem_filter.mp ((hL₁_spec p).2.1 w₁ hw₁ x hx₁)).1
          · exact (Finset.mem_filter.mp p.1.2).1
          · exact (hL₂_spec p).2.1 w₂ hw₂ x hx₂
        · have hev₂_eq : evalValidPath C edge hw₂_p = evalValidPath C edge hw₂_u' :=
            evalValidPath_congr_endpoints C edge (by dsimp [u']; rw [C.comp_dst]) rfl
              hw₂_p hw₂_u'
          have hem₂_eq : C.dst (edge p.1.1) = C.src (evalValidPath C edge hw₂_u') :=
            (C.comp_dst _ _ _).symm.trans (evalValidPath_src_dst C edge hw₂_u').1.symm
          have hm_eq : evalValidPath C edge hW =
              C.comp (C.comp p.2.1 (edge p.1.1) (reachMor_src_dst p.2.2).2)
                (evalValidPath C edge hw₂_u') ((C.comp_dst _ _ _).trans hem₂_eq) :=
            hev_sp.trans (comp_congr (comp_congr_left hm₁_eq _ _) hev₂_eq _ _)
          exact (sandwich_split_mid_R u v (edge p.1.1) p.2.1 (evalValidPath C edge hw₂_u')
            (evalValidPath C edge hW) (reachMor_src_dst p.2.2).1.symm (reachMor_src_dst p.2.2).2
            hem₂_eq (evalValidPath_src_dst C edge hw₂_u').2
            (evalValidPath_src_dst C edge hW).1.symm
            (evalValidPath_src_dst C edge hW).2 hm_eq).symm.trans hsand₂
    · rintro ⟨hWS, hsand⟩
      by_cases hhas_bad : ∃ x ∈ W, IsBadRCat C edge u x
      · obtain ⟨w₁, a₀, w₂, rfl, ha₀_bad, hno_w₁⟩ :=
          first_split_of_mem (IsBadRCat C edge u) hhas_bad
        obtain ⟨hw₁_p, hw₂_p, hev_sp⟩ := validPath_split_mid C edge hW
        have hw₁G : ∀ x ∈ w₁, x ∈ GoodR := fun x hx ↦
          Finset.mem_filter.mpr ⟨hWS x (by simp [hx]), hno_w₁ x hx⟩
        have ha₀B : a₀ ∈ BadR :=
          Finset.mem_filter.mpr ⟨hWS a₀ (by simp), ha₀_bad⟩
        have hw₂S : ∀ x ∈ w₂, x ∈ S := fun x hx ↦ hWS x (by simp [hx])
        let m₁ := evalValidPath C edge hw₁_p
        have hm₁_reach : m₁ ∈ reachMor C edge GoodR (C.dst u) (C.src (edge a₀)) :=
          mem_reachMor_iff.mpr ⟨w₁, hw₁_p, hw₁G, rfl⟩
        let p : Idx := ⟨⟨a₀, ha₀B⟩, ⟨m₁, hm₁_reach⟩⟩
        right
        refine ⟨p, w₁, ?_, w₂, ?_, rfl⟩
        · have hw₁_id : IsValidPath C edge (C.dst (C.idMor (C.dst u)))
              (C.src (C.idMor (C.src (edge a₀)))) w₁ := by
            rw [C.id_dst, C.id_src]; exact hw₁_p
          refine ((hL₁_spec p).2.2 w₁ hw₁_id).mpr ⟨hw₁G, ?_⟩
          dsimp [sandwichMor, p, m₁]
          rw [C.comp_id, C.id_comp]
          exact evalValidPath_congr_endpoints C edge (C.id_dst _) (C.id_src _) hw₁_id hw₁_p
        · have hw₂_u' : IsValidPath C edge (C.dst (u' p)) (C.src v) w₂ := by
            dsimp [u', p]; rw [C.comp_dst]; exact hw₂_p
          refine ((hL₂_spec p).2.2 w₂ hw₂_u').mpr ⟨hw₂S, ?_⟩
          have hev₂_eq : evalValidPath C edge hw₂_p = evalValidPath C edge hw₂_u' :=
            evalValidPath_congr_endpoints C edge (by dsimp [u', p]; rw [C.comp_dst])
              rfl hw₂_p hw₂_u'
          have hem₂_eq : C.dst (edge p.1.1) = C.src (evalValidPath C edge hw₂_u') :=
            (C.comp_dst _ _ _).symm.trans (evalValidPath_src_dst C edge hw₂_u').1.symm
          have hm_eq : evalValidPath C edge hW =
              C.comp (C.comp p.2.1 (edge p.1.1) (reachMor_src_dst p.2.2).2)
                (evalValidPath C edge hw₂_u') ((C.comp_dst _ _ _).trans hem₂_eq) :=
            hev_sp.trans (comp_congr_right hev₂_eq _ _)
          exact (sandwich_split_mid_R u v (edge p.1.1) p.2.1 (evalValidPath C edge hw₂_u')
            (evalValidPath C edge hW) (reachMor_src_dst p.2.2).1.symm (reachMor_src_dst p.2.2).2
            hem₂_eq (evalValidPath_src_dst C edge hw₂_u').2
            (evalValidPath_src_dst C edge hW).1.symm
            (evalValidPath_src_dst C edge hW).2 hm_eq).trans hsand
      · left
        refine (hL₀_iff W hW).mpr ⟨fun x hx ↦ ?_, hsand⟩
        exact Finset.mem_filter.mpr ⟨hWS x hx, fun hb ↦ hhas_bad ⟨x, hx, hb⟩⟩

private lemma locallyDA_step_badL {C : FinCat} (hDA : ∀ p : C.Ob, IsDA (endMon C p))
    {Γ : Type} [Finite Γ] {edge : Γ → C.Mor} {S : Finset Γ} {u v : C.Mor}
    (hCase2 : ∃ a ∈ S, IsBadLCat C edge v a)
    (ih_sc : ∀ S' : Finset Γ, S'.card < S.card → ∀ u' v' t' : C.Mor,
      HasValidPathSUL C edge S' u' v' t')
    (ih_P : ∀ u' v' : C.Mor, innerPotCat C edge S u' v' < innerPotCat C edge S u v →
      ∀ t' : C.Mor, HasValidPathSUL C edge S u' v' t')
    (t : C.Mor) : HasValidPathSUL C edge S u v t := by
  classical
  let GoodL := S.filter fun b ↦ ¬ IsBadLCat C edge v b
  let BadL := S.filter (IsBadLCat C edge v)
  have hGood_lt : GoodL.card < S.card := by
    obtain ⟨a₀, ha₀S, ha₀B⟩ := hCase2
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ S, fun hEq ↦ ?_⟩
    have ha₀G : a₀ ∈ GoodL := hEq.symm ▸ ha₀S
    exact (Finset.mem_filter.mp ha₀G).2 ha₀B
  obtain ⟨k₀, L₀, hk₀, hL₀_sub, hL₀_iff⟩ := ih_sc GoodL hGood_lt u v t
  let Idx := Σ a : {x : Γ // x ∈ BadL},
    {m : C.Mor // m ∈ reachMor C edge GoodL (C.dst (edge a.1)) (C.src v)}
  have h₂_ex : ∀ p : Idx,
      HasValidPathSUL C edge GoodL (C.idMor (C.dst (edge p.1.1))) (C.idMor (C.src v)) p.2.1 :=
    fun p ↦ ih_sc GoodL hGood_lt (C.idMor (C.dst (edge p.1.1))) (C.idMor (C.src v)) p.2.1
  let k₂ : Idx → ℕ := fun p ↦ Classical.choose (h₂_ex p)
  let L₂ : Idx → _root_.Language Γ :=
    fun p ↦ Classical.choose (Classical.choose_spec (h₂_ex p))
  have hL₂_spec : ∀ p : Idx,
      IsSUL Γ (k₂ p) (L₂ p) ∧ (∀ W ∈ L₂ p, ∀ x ∈ W, x ∈ GoodL) ∧
      ∀ (W : List Γ) (hW : IsValidPath C edge
        (C.dst (C.idMor (C.dst (edge p.1.1))))
        (C.src (C.idMor (C.src v))) W),
        W ∈ L₂ p ↔ (∀ x ∈ W, x ∈ GoodL) ∧
          sandwichMor C (C.idMor (C.dst (edge p.1.1))) (evalValidPath C edge hW)
            (C.idMor (C.src v))
            (evalValidPath_src_dst C edge hW).1.symm
            (evalValidPath_src_dst C edge hW).2 = p.2.1 :=
    fun p ↦ Classical.choose_spec (Classical.choose_spec (h₂_ex p))
  let v' : Idx → C.Mor := fun p ↦
    C.comp (edge p.1.1) (C.comp p.2.1 v (reachMor_src_dst p.2.2).2)
      ((reachMor_src_dst p.2.2).1.symm.trans (C.comp_src _ _ _).symm)
  have hpot_lt : ∀ p : Idx, innerPotCat C edge S u (v' p) < innerPotCat C edge S u v := fun p ↦ by
    obtain ⟨w₂_wit, hw₂_wit, hw₂G, hw₂_ev⟩ := mem_reachMor_iff.mp p.2.2
    have hv_m₂ : EqLCat C v (C.comp p.2.1 v (reachMor_src_dst p.2.2).2) := by
      have h0 := noBadL_reach_eqL GoodL (fun b hb ↦ (Finset.mem_filter.mp hb).2) hw₂_wit hw₂G
      rwa [comp_congr_left hw₂_ev _ (reachMor_src_dst p.2.2).2] at h0
    let v₁ := C.comp p.2.1 v (reachMor_src_dst p.2.2).2
    have hv₁_src : C.dst (edge p.1.1) = C.src v₁ :=
      ((C.comp_src _ _ _).trans (reachMor_src_dst p.2.2).1).symm
    have ha_bad : IsBadLCat C edge v p.1.1 := (Finset.mem_filter.mp p.1.2).2
    have haS : p.1.1 ∈ S := (Finset.mem_filter.mp p.1.2).1
    have hltL_v' : LtLCat C v (v' p) := by
      refine ⟨leLCat_trans ⟨edge p.1.1, hv₁_src, rfl⟩ hv_m₂.2, fun hEq ↦ ?_⟩
      rcases ha_bad with ⟨v_b, hv_b_src, hv_vb, hlt_vb⟩
      have hv₁_vb : EqLCat C v₁ v_b :=
        ⟨leLCat_trans hv_m₂.2 hv_vb.1, leLCat_trans hv_vb.2 hv_m₂.1⟩
      have hv'_v₁ : EqLCat C (v' p) v₁ :=
        ⟨leLCat_trans hEq.1 hv_m₂.1, leLCat_trans hv_m₂.2 hEq.2⟩
      have hvb_l := greens_cat_da_L hDA hv₁_src hv_b_src hv₁_vb hv'_v₁
      exact hlt_vb.2 ⟨leLCat_trans hvb_l.1 hv₁_vb.1, leLCat_trans hv₁_vb.2 hvb_l.2⟩
    have hsup_le :
        ((reachMor C edge S (C.dst u) (C.src (v' p))).attach.sup fun m ↦
          cMorCard C - jCardCat C (sandwichMor C u m.1 (v' p) (reachMor_src_dst m.2).1.symm
            (reachMor_src_dst m.2).2)) ≤
        ((reachMor C edge S (C.dst u) (C.src v)).attach.sup fun m ↦
          cMorCard C - jCardCat C (sandwichMor C u m.1 v (reachMor_src_dst m.2).1.symm
            (reachMor_src_dst m.2).2)) := by
      apply Finset.sup_le
      rintro ⟨m₁, hm₁⟩ _
      obtain ⟨w₁, hw₁, hw₁S, hm₁_ev⟩ := mem_reachMor_iff.mp hm₁
      have hw_comb_S : ∀ x ∈ w₁ ++ [p.1.1] ++ w₂_wit, x ∈ S := fun x hx ↦ by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with (h1 | rfl) | h2
        · exact hw₁S x h1
        · exact haS
        · exact (Finset.mem_filter.mp (hw₂G x h2)).1
      have hw₁_adj : IsValidPath C edge (C.dst u) (C.src (edge p.1.1)) w₁ := by
        dsimp [v'] at hw₁; rwa [C.comp_src] at hw₁
      have hw_comb_path : IsValidPath C edge (C.dst u) (C.src v)
          (w₁ ++ [p.1.1] ++ w₂_wit) := by
        rw [List.append_assoc]
        exact (validPath_append C edge).mpr ⟨C.src (edge p.1.1), hw₁_adj, rfl, hw₂_wit⟩
      let m_comb := evalValidPath C edge hw_comb_path
      have hm_comb : m_comb ∈ reachMor C edge S (C.dst u) (C.src v) :=
        mem_reachMor_iff.mpr ⟨_, hw_comb_path, hw_comb_S, rfl⟩
      obtain ⟨hw₁', hw₂', hev_sp⟩ := validPath_split_mid C edge hw_comb_path
      have hev1 : evalValidPath C edge hw₁' = evalValidPath C edge hw₁ :=
        evalValidPath_congr_endpoints C edge rfl (by dsimp [v']; rw [C.comp_src]) hw₁' hw₁
      have hev2 : evalValidPath C edge hw₂' = p.2.1 := hw₂_ev
      have hm₁e_eq : C.dst (evalValidPath C edge hw₁) = C.src (edge p.1.1) :=
        (evalValidPath_src_dst C edge hw₁).2.trans (C.comp_src _ _ _)
      have hm_eq : m_comb =
          C.comp (C.comp (evalValidPath C edge hw₁) (edge p.1.1) hm₁e_eq) p.2.1
            ((C.comp_dst _ _ _).trans (reachMor_src_dst p.2.2).1.symm) :=
        hev_sp.trans (comp_congr (comp_congr_left hev1 _ _) hev2 _ _)
      have hsand_m₁ :
          sandwichMor C u m₁ (v' p) (reachMor_src_dst hm₁).1.symm (reachMor_src_dst hm₁).2 =
          sandwichMor C u (evalValidPath C edge hw₁) (v' p)
            (evalValidPath_src_dst C edge hw₁).1.symm
            (hm₁e_eq.trans (C.comp_src _ _ _).symm) :=
        comp_congr_left (comp_congr_right hm₁_ev.symm _ _) _ _
      have hsand_eq := sandwich_split_mid_L u v (edge p.1.1) (evalValidPath C edge hw₁) p.2.1
        m_comb (evalValidPath_src_dst C edge hw₁).1.symm hm₁e_eq
        (reachMor_src_dst p.2.2).1.symm (reachMor_src_dst p.2.2).2
        (reachMor_src_dst hm_comb).1.symm (reachMor_src_dst hm_comb).2 hm_eq
      dsimp only
      rw [hsand_m₁, hsand_eq]
      exact Finset.le_sup
        (f := fun m₀ : {x // x ∈ reachMor C edge S (C.dst u) (C.src v)} ↦
          cMorCard C - jCardCat C (sandwichMor C u m₀.1 v (reachMor_src_dst m₀.2).1.symm
            (reachMor_src_dst m₀.2).2))
        (Finset.mem_attach _ ⟨m_comb, hm_comb⟩)
    have hl_lt := lCardCat_lt_of_ltL hltL_v'
    have hl_pos := lCardCat_pos C (v' p)
    have hmul := Nat.mul_le_mul_left (2 * cMorCard C) hsup_le
    dsimp [innerPotCat]
    omega
  have h₁_ex : ∀ p : Idx, HasValidPathSUL C edge S u (v' p) t :=
    fun p ↦ ih_P u (v' p) (hpot_lt p) t
  let k₁ : Idx → ℕ := fun p ↦ Classical.choose (h₁_ex p)
  let L₁ : Idx → _root_.Language Γ :=
    fun p ↦ Classical.choose (Classical.choose_spec (h₁_ex p))
  have hL₁_spec : ∀ p : Idx,
      IsSUL Γ (k₁ p) (L₁ p) ∧ (∀ W ∈ L₁ p, ∀ x ∈ W, x ∈ S) ∧
      ∀ (W : List Γ) (hW : IsValidPath C edge (C.dst u) (C.src (v' p)) W),
        W ∈ L₁ p ↔ (∀ x ∈ W, x ∈ S) ∧
          sandwichMor C u (evalValidPath C edge hW) (v' p)
            (evalValidPath_src_dst C edge hW).1.symm
            (evalValidPath_src_dst C edge hW).2 = t :=
    fun p ↦ Classical.choose_spec (Classical.choose_spec (h₁_ex p))
  let Lp : Idx → _root_.Language Γ := fun p ↦ markedConcat (L₁ p) p.1.1 (L₂ p)
  have hLp_sul : ∀ p : Idx, IsSUL Γ (k₁ p + k₂ p + 1) (Lp p) := fun p ↦
    isSUL_markedConcat_right p.1.1 (hL₁_spec p).1 (hL₂_spec p).1
      (fun z hz haz ↦
        (Finset.mem_filter.mp ((hL₂_spec p).2.1 z hz p.1.1 haz)).2
          (Finset.mem_filter.mp p.1.2).2)
  let L_union : _root_.Language Γ := {w | ∃ p : Idx, w ∈ Lp p}
  let K_union := (Finset.univ : Finset Idx).sup fun p ↦ k₁ p + k₂ p + 1
  have hL_union_sul : IsSUL Γ K_union L_union := isSUL_exists_fintype hLp_sul
  refine ⟨max k₀ K_union, L₀ + L_union,
    .add (hk₀.mono (Nat.le_max_left _ _)) (hL_union_sul.mono (Nat.le_max_right _ _)),
    fun W hW_mem x hx ↦ ?_, fun W hW ↦ ?_⟩
  · rcases (_root_.Language.mem_add L₀ L_union W).mp hW_mem with
      h0 | ⟨p, w₁, hw₁, w₂, hw₂, rfl⟩
    · exact (Finset.mem_filter.mp (hL₀_sub W h0 x hx)).1
    · simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with (hx₁ | rfl) | hx₂
      · exact (hL₁_spec p).2.1 w₁ hw₁ x hx₁
      · exact (Finset.mem_filter.mp p.1.2).1
      · exact (Finset.mem_filter.mp ((hL₂_spec p).2.1 w₂ hw₂ x hx₂)).1
  · rw [_root_.Language.mem_add]
    constructor
    · rintro (h0 | ⟨p, w₁, hw₁, w₂, hw₂, rfl⟩)
      · obtain ⟨hWG, hsand⟩ := (hL₀_iff W hW).mp h0
        exact ⟨fun x hx ↦ (Finset.mem_filter.mp (hWG x hx)).1, hsand⟩
      · obtain ⟨hw₁_p, hw₂_p, hev_sp⟩ := validPath_split_mid C edge hW
        have hw₂_id : IsValidPath C edge
            (C.dst (C.idMor (C.dst (edge p.1.1))))
            (C.src (C.idMor (C.src v))) w₂ := by
          rw [C.id_dst, C.id_src]; exact hw₂_p
        have hm₂_eq : evalValidPath C edge hw₂_p = p.2.1 := by
          have h := ((hL₂_spec p).2.2 w₂ hw₂_id).mp hw₂ |>.2
          dsimp [sandwichMor] at h
          rw [C.comp_id, C.id_comp,
            evalValidPath_congr_endpoints C edge (C.id_dst _) (C.id_src _) hw₂_id hw₂_p] at h
          exact h
        have hw₁_v' : IsValidPath C edge (C.dst u) (C.src (v' p)) w₁ := by
          dsimp [v']; rw [C.comp_src]; exact hw₁_p
        have hsand₁ := ((hL₁_spec p).2.2 w₁ hw₁_v').mp hw₁ |>.2
        refine ⟨fun x hx ↦ ?_, ?_⟩
        · simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with (hx₁ | rfl) | hx₂
          · exact (hL₁_spec p).2.1 w₁ hw₁ x hx₁
          · exact (Finset.mem_filter.mp p.1.2).1
          · exact (Finset.mem_filter.mp ((hL₂_spec p).2.1 w₂ hw₂ x hx₂)).1
        · have hev₁_eq : evalValidPath C edge hw₁_p = evalValidPath C edge hw₁_v' :=
            evalValidPath_congr_endpoints C edge rfl (by dsimp [v']; rw [C.comp_src])
              hw₁_p hw₁_v'
          have hm₁e_eq : C.dst (evalValidPath C edge hw₁_v') = C.src (edge p.1.1) :=
            (evalValidPath_src_dst C edge hw₁_v').2.trans (C.comp_src _ _ _)
          have hm_eq : evalValidPath C edge hW =
              C.comp (C.comp (evalValidPath C edge hw₁_v') (edge p.1.1) hm₁e_eq) p.2.1
                ((C.comp_dst _ _ _).trans (reachMor_src_dst p.2.2).1.symm) :=
            hev_sp.trans (comp_congr (comp_congr_left hev₁_eq _ _) hm₂_eq _ _)
          exact (sandwich_split_mid_L u v (edge p.1.1) (evalValidPath C edge hw₁_v') p.2.1
            (evalValidPath C edge hW) (evalValidPath_src_dst C edge hw₁_v').1.symm hm₁e_eq
            (reachMor_src_dst p.2.2).1.symm (reachMor_src_dst p.2.2).2
            (evalValidPath_src_dst C edge hW).1.symm
            (evalValidPath_src_dst C edge hW).2 hm_eq).symm.trans hsand₁
    · rintro ⟨hWS, hsand⟩
      by_cases hhas_bad : ∃ x ∈ W, IsBadLCat C edge v x
      · obtain ⟨w₁, a₀, w₂, rfl, ha₀_bad, hno_w₂⟩ :=
          last_split_of_mem (IsBadLCat C edge v) hhas_bad
        obtain ⟨hw₁_p, hw₂_p, hev_sp⟩ := validPath_split_mid C edge hW
        have hw₂G : ∀ x ∈ w₂, x ∈ GoodL := fun x hx ↦
          Finset.mem_filter.mpr ⟨hWS x (by simp [hx]), hno_w₂ x hx⟩
        have ha₀B : a₀ ∈ BadL :=
          Finset.mem_filter.mpr ⟨hWS a₀ (by simp), ha₀_bad⟩
        have hw₁S : ∀ x ∈ w₁, x ∈ S := fun x hx ↦ hWS x (by simp [hx])
        let m₂ := evalValidPath C edge hw₂_p
        have hm₂_reach : m₂ ∈ reachMor C edge GoodL (C.dst (edge a₀)) (C.src v) :=
          mem_reachMor_iff.mpr ⟨w₂, hw₂_p, hw₂G, rfl⟩
        let p : Idx := ⟨⟨a₀, ha₀B⟩, ⟨m₂, hm₂_reach⟩⟩
        right
        refine ⟨p, w₁, ?_, w₂, ?_, rfl⟩
        · have hw₁_v' : IsValidPath C edge (C.dst u) (C.src (v' p)) w₁ := by
            dsimp [v', p]; rw [C.comp_src]; exact hw₁_p
          refine ((hL₁_spec p).2.2 w₁ hw₁_v').mpr ⟨hw₁S, ?_⟩
          have hev₁_eq : evalValidPath C edge hw₁_p = evalValidPath C edge hw₁_v' :=
            evalValidPath_congr_endpoints C edge rfl (by dsimp [v', p]; rw [C.comp_src])
              hw₁_p hw₁_v'
          have hm₁e_eq : C.dst (evalValidPath C edge hw₁_v') = C.src (edge p.1.1) :=
            (evalValidPath_src_dst C edge hw₁_v').2.trans (C.comp_src _ _ _)
          have hm_eq : evalValidPath C edge hW =
              C.comp (C.comp (evalValidPath C edge hw₁_v') (edge p.1.1) hm₁e_eq) p.2.1
                ((C.comp_dst _ _ _).trans (reachMor_src_dst p.2.2).1.symm) :=
            hev_sp.trans (comp_congr_left (comp_congr_left hev₁_eq _ _) _ _)
          exact (sandwich_split_mid_L u v (edge p.1.1) (evalValidPath C edge hw₁_v') p.2.1
            (evalValidPath C edge hW) (evalValidPath_src_dst C edge hw₁_v').1.symm hm₁e_eq
            (reachMor_src_dst p.2.2).1.symm (reachMor_src_dst p.2.2).2
            (evalValidPath_src_dst C edge hW).1.symm
            (evalValidPath_src_dst C edge hW).2 hm_eq).trans hsand
        · have hw₂_id : IsValidPath C edge
              (C.dst (C.idMor (C.dst (edge a₀))))
              (C.src (C.idMor (C.src v))) w₂ := by
            rw [C.id_dst, C.id_src]; exact hw₂_p
          refine ((hL₂_spec p).2.2 w₂ hw₂_id).mpr ⟨hw₂G, ?_⟩
          dsimp [sandwichMor, p, m₂]
          rw [C.comp_id, C.id_comp]
          exact evalValidPath_congr_endpoints C edge (C.id_dst _) (C.id_src _) hw₂_id hw₂_p
      · left
        refine (hL₀_iff W hW).mpr ⟨fun x hx ↦ ?_, hsand⟩
        exact Finset.mem_filter.mpr ⟨hWS x hx, fun hb ↦ hhas_bad ⟨x, hx, hb⟩⟩

private lemma locallyDA_step_drop_v {C : FinCat} (hDA : ∀ p : C.Ob, IsDA (endMon C p))
    {Γ : Type} {edge : Γ → C.Mor} {S : Finset Γ} {u v : C.Mor}
    (hall_um : ∀ (m : C.Mor) (hm : m ∈ reachMor C edge S (C.dst u) (C.src v)),
      EqRCat C u (C.comp u m (reachMor_src_dst hm).1.symm))
    (hCase3 : ∃ (m₀ : C.Mor) (hm₀ : m₀ ∈ reachMor C edge S (C.dst u) (C.src v)),
      ¬ EqRCat C u (sandwichMor C u m₀ v (reachMor_src_dst hm₀).1.symm
        (reachMor_src_dst hm₀).2))
    (ih_P : ∀ u' v' : C.Mor, innerPotCat C edge S u' v' < innerPotCat C edge S u v →
      ∀ t' : C.Mor, HasValidPathSUL C edge S u' v' t')
    (t : C.Mor) : HasValidPathSUL C edge S u v t := by
  classical
  let _ : Finite C.Mor := C.instFinMor
  let v_id := C.idMor (C.src v)
  have hv_id_src : C.src v_id = C.src v := C.id_src (C.src v)
  have hpot_lt : innerPotCat C edge S u v_id < innerPotCat C edge S u v := by
    obtain ⟨m₀, hm₀, hnot_eqR⟩ := hCase3
    let sand₀ := sandwichMor C u m₀ v (reachMor_src_dst hm₀).1.symm (reachMor_src_dst hm₀).2
    have hleR₀ : LeRCat C sand₀ u :=
      leRCat_trans ⟨v, ((C.comp_dst _ _ _).trans (reachMor_src_dst hm₀).2), rfl⟩
        (hall_um m₀ hm₀).2
    have hnot_leJ₀ : ¬ LeJCat C u sand₀ := fun hJ ↦
      hnot_eqR ⟨(eqRCat_of_leRCat_of_leJCat hDA hleR₀ hJ).2, hleR₀⟩
    have hj_lt : jCardCat C sand₀ < jCardCat C u :=
      jCardCat_lt_of_ltJ (leJCat_of_leRCat hleR₀) hnot_leJ₀
    have hj_u_le : jCardCat C u ≤ cMorCard C := jCardCat_le_cMorCard C u
    have hsup_old_ge : cMorCard C - jCardCat C sand₀ ≤
        ((reachMor C edge S (C.dst u) (C.src v)).attach.sup fun m ↦
          cMorCard C - jCardCat C (sandwichMor C u m.1 v (reachMor_src_dst m.2).1.symm
            (reachMor_src_dst m.2).2)) :=
      Finset.le_sup
        (f := fun m : {x // x ∈ reachMor C edge S (C.dst u) (C.src v)} ↦
          cMorCard C - jCardCat C (sandwichMor C u m.1 v (reachMor_src_dst m.2).1.symm
            (reachMor_src_dst m.2).2))
        (Finset.mem_attach _ ⟨m₀, hm₀⟩)
    have hsup_new_le :
        ((reachMor C edge S (C.dst u) (C.src v_id)).attach.sup fun m ↦
          cMorCard C - jCardCat C (sandwichMor C u m.1 v_id (reachMor_src_dst m.2).1.symm
            (reachMor_src_dst m.2).2)) ≤ cMorCard C - jCardCat C u := by
      apply Finset.sup_le
      rintro ⟨m, hm⟩ _
      have hm' : m ∈ reachMor C edge S (C.dst u) (C.src v) := by rwa [hv_id_src] at hm
      have hsand_id : sandwichMor C u m v_id (reachMor_src_dst hm).1.symm
          (reachMor_src_dst hm).2 =
          C.comp u m (reachMor_src_dst hm').1.symm := by
        dsimp [sandwichMor, v_id]; exact C.comp_id _ _ _
      have heqR_m := hall_um m hm'
      have hj_eq : jCardCat C (sandwichMor C u m v_id (reachMor_src_dst hm).1.symm
          (reachMor_src_dst hm).2) = jCardCat C u := by
        rw [hsand_id]
        exact jCardCat_eq_of_eqJ (leJCat_of_leRCat heqR_m.2) (leJCat_of_leRCat heqR_m.1)
      rw [hj_eq]
    have hl_vid_le : lCardCat C v_id ≤ cMorCard C := lCardCat_le_cMorCard C v_id
    have hl_vid_pos : 1 ≤ lCardCat C v_id := lCardCat_pos C v_id
    have hcM_pos : 1 ≤ cMorCard C := le_trans hl_vid_pos hl_vid_le
    dsimp [innerPotCat]
    have hsup_lt : ((reachMor C edge S (C.dst u) (C.src v_id)).attach.sup fun m ↦
        cMorCard C - jCardCat C (sandwichMor C u m.1 v_id (reachMor_src_dst m.2).1.symm
          (reachMor_src_dst m.2).2)) + 1 ≤
        ((reachMor C edge S (C.dst u) (C.src v)).attach.sup fun m ↦
          cMorCard C - jCardCat C (sandwichMor C u m.1 v (reachMor_src_dst m.2).1.symm
            (reachMor_src_dst m.2).2)) := by omega
    have hmul := Nat.mul_le_mul_left (2 * cMorCard C) hsup_lt
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  let IdxT := {t' : C.Mor // ∃ h : C.dst t' = C.src v, C.comp t' v h = t}
  let _ : Fintype IdxT := Fintype.ofFinite IdxT
  have ht_ex : ∀ t' : IdxT, HasValidPathSUL C edge S u v_id t'.1 :=
    fun t' ↦ ih_P u v_id hpot_lt t'.1
  let kt : IdxT → ℕ := fun t' ↦ Classical.choose (ht_ex t')
  let Lt : IdxT → _root_.Language Γ :=
    fun t' ↦ Classical.choose (Classical.choose_spec (ht_ex t'))
  have hLt_spec : ∀ t' : IdxT,
      IsSUL Γ (kt t') (Lt t') ∧ (∀ W ∈ Lt t', ∀ x ∈ W, x ∈ S) ∧
      ∀ (W : List Γ) (hW : IsValidPath C edge (C.dst u) (C.src v_id) W),
        W ∈ Lt t' ↔ (∀ x ∈ W, x ∈ S) ∧
          sandwichMor C u (evalValidPath C edge hW) v_id
            (evalValidPath_src_dst C edge hW).1.symm
            (evalValidPath_src_dst C edge hW).2 = t'.1 :=
    fun t' ↦ Classical.choose_spec (Classical.choose_spec (ht_ex t'))
  refine ⟨(Finset.univ : Finset IdxT).sup kt,
    {w | ∃ t' : IdxT, w ∈ Lt t'},
    isSUL_exists_fintype (fun t' ↦ (hLt_spec t').1),
    fun W ⟨t', hWt'⟩ x hx ↦ (hLt_spec t').2.1 W hWt' x hx,
    fun W hW ↦ ?_⟩
  have hW_id : IsValidPath C edge (C.dst u) (C.src v_id) W := by
    rw [hv_id_src]; exact hW
  have hsand_id : sandwichMor C u (evalValidPath C edge hW_id) v_id
      (evalValidPath_src_dst C edge hW_id).1.symm
      (evalValidPath_src_dst C edge hW_id).2 =
      C.comp u (evalValidPath C edge hW)
        (evalValidPath_src_dst C edge hW).1.symm := by
    dsimp [sandwichMor, v_id]
    rw [C.comp_id]
    exact comp_congr_right (evalValidPath_congr_endpoints C edge rfl hv_id_src hW_id hW) _ _
  change (∃ t' : IdxT, W ∈ Lt t') ↔ _
  constructor
  · rintro ⟨t', hWt'⟩
    obtain ⟨hWS, ht'_eq⟩ := ((hLt_spec t').2.2 W hW_id).mp hWt'
    rw [hsand_id] at ht'_eq
    rcases t'.2 with ⟨hdst_t', hcomp_t'⟩
    refine ⟨hWS, ?_⟩
    dsimp [sandwichMor]
    exact (comp_congr_left ht'_eq _ hdst_t').trans hcomp_t'
  · rintro ⟨hWS, hsand⟩
    let t'_val := C.comp u (evalValidPath C edge hW) (evalValidPath_src_dst C edge hW).1.symm
    have hdst_t' : C.dst t'_val = C.src v :=
      (C.comp_dst _ _ _).trans (evalValidPath_src_dst C edge hW).2
    let t' : IdxT := ⟨t'_val, hdst_t', hsand⟩
    refine ⟨t', ((hLt_spec t').2.2 W hW_id).mpr ⟨hWS, ?_⟩⟩
    rw [hsand_id]

private lemma locallyDA_step_drop_u {C : FinCat} (hDA : ∀ p : C.Ob, IsDA (endMon C p))
    {Γ : Type} {edge : Γ → C.Mor} {S : Finset Γ} {u v : C.Mor}
    (hall_mv : ∀ (m : C.Mor) (hm : m ∈ reachMor C edge S (C.dst u) (C.src v)),
      EqLCat C v (C.comp m v (reachMor_src_dst hm).2))
    (hCase4 : ∃ (m₀ : C.Mor) (hm₀ : m₀ ∈ reachMor C edge S (C.dst u) (C.src v)),
      ¬ EqLCat C v (sandwichMor C u m₀ v (reachMor_src_dst hm₀).1.symm
        (reachMor_src_dst hm₀).2))
    (ih_P : ∀ u' v' : C.Mor, innerPotCat C edge S u' v' < innerPotCat C edge S u v →
      ∀ t' : C.Mor, HasValidPathSUL C edge S u' v' t')
    (t : C.Mor) : HasValidPathSUL C edge S u v t := by
  classical
  let _ : Finite C.Mor := C.instFinMor
  let u_id := C.idMor (C.dst u)
  have hu_id_dst : C.dst u_id = C.dst u := C.id_dst (C.dst u)
  have hpot_lt : innerPotCat C edge S u_id v < innerPotCat C edge S u v := by
    obtain ⟨m₀, hm₀, hnot_eqL⟩ := hCase4
    let sand₀ := sandwichMor C u m₀ v (reachMor_src_dst hm₀).1.symm (reachMor_src_dst hm₀).2
    have hsand₀_assoc : sand₀ =
        C.comp u (C.comp m₀ v (reachMor_src_dst hm₀).2)
          ((reachMor_src_dst hm₀).1.symm.trans (C.comp_src _ _ _).symm) :=
      C.comp_assoc u m₀ v (reachMor_src_dst hm₀).1.symm (reachMor_src_dst hm₀).2
    have hleL₀ : LeLCat C sand₀ v :=
      leLCat_trans
        ⟨u, (reachMor_src_dst hm₀).1.symm.trans (C.comp_src _ _ _).symm, hsand₀_assoc⟩
        (hall_mv m₀ hm₀).2
    have hnot_leJ₀ : ¬ LeJCat C v sand₀ := fun hJ ↦
      hnot_eqL ⟨(eqLCat_of_leLCat_of_leJCat hDA hleL₀ hJ).2, hleL₀⟩
    have hj_lt : jCardCat C sand₀ < jCardCat C v :=
      jCardCat_lt_of_ltJ (leJCat_of_leLCat hleL₀) hnot_leJ₀
    have hj_v_le : jCardCat C v ≤ cMorCard C := jCardCat_le_cMorCard C v
    have hsup_old_ge : cMorCard C - jCardCat C sand₀ ≤
        ((reachMor C edge S (C.dst u) (C.src v)).attach.sup fun m ↦
          cMorCard C - jCardCat C (sandwichMor C u m.1 v (reachMor_src_dst m.2).1.symm
            (reachMor_src_dst m.2).2)) :=
      Finset.le_sup
        (f := fun m : {x // x ∈ reachMor C edge S (C.dst u) (C.src v)} ↦
          cMorCard C - jCardCat C (sandwichMor C u m.1 v (reachMor_src_dst m.2).1.symm
            (reachMor_src_dst m.2).2))
        (Finset.mem_attach _ ⟨m₀, hm₀⟩)
    have hsup_new_le :
        ((reachMor C edge S (C.dst u_id) (C.src v)).attach.sup fun m ↦
          cMorCard C - jCardCat C (sandwichMor C u_id m.1 v (reachMor_src_dst m.2).1.symm
            (reachMor_src_dst m.2).2)) ≤ cMorCard C - jCardCat C v := by
      apply Finset.sup_le
      rintro ⟨m, hm⟩ _
      have hm' : m ∈ reachMor C edge S (C.dst u) (C.src v) := by rwa [hu_id_dst] at hm
      have hsand_id : sandwichMor C u_id m v (reachMor_src_dst hm).1.symm
          (reachMor_src_dst hm).2 =
          C.comp m v (reachMor_src_dst hm').2 := by
        dsimp [sandwichMor, u_id]
        exact (C.comp_assoc u_id m v (reachMor_src_dst hm).1.symm
          (reachMor_src_dst hm).2).trans (C.id_comp _ _ _)
      have heqL_m := hall_mv m hm'
      have hj_eq : jCardCat C (sandwichMor C u_id m v (reachMor_src_dst hm).1.symm
          (reachMor_src_dst hm).2) = jCardCat C v := by
        rw [hsand_id]
        exact jCardCat_eq_of_eqJ (leJCat_of_leLCat heqL_m.2) (leJCat_of_leLCat heqL_m.1)
      rw [hj_eq]
    have hr_uid_le : rCardCat C u_id ≤ cMorCard C := rCardCat_le_cMorCard C u_id
    have hr_uid_pos : 1 ≤ rCardCat C u_id := rCardCat_pos C u_id
    have hcM_pos : 1 ≤ cMorCard C := le_trans hr_uid_pos hr_uid_le
    dsimp [innerPotCat]
    have hsup_lt : ((reachMor C edge S (C.dst u_id) (C.src v)).attach.sup fun m ↦
        cMorCard C - jCardCat C (sandwichMor C u_id m.1 v (reachMor_src_dst m.2).1.symm
          (reachMor_src_dst m.2).2)) + 1 ≤
        ((reachMor C edge S (C.dst u) (C.src v)).attach.sup fun m ↦
          cMorCard C - jCardCat C (sandwichMor C u m.1 v (reachMor_src_dst m.2).1.symm
            (reachMor_src_dst m.2).2)) := by omega
    have hmul := Nat.mul_le_mul_left (2 * cMorCard C) hsup_lt
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  let IdxT := {t' : C.Mor // ∃ h : C.dst u = C.src t', C.comp u t' h = t}
  let _ : Fintype IdxT := Fintype.ofFinite IdxT
  have ht_ex : ∀ t' : IdxT, HasValidPathSUL C edge S u_id v t'.1 :=
    fun t' ↦ ih_P u_id v hpot_lt t'.1
  let kt : IdxT → ℕ := fun t' ↦ Classical.choose (ht_ex t')
  let Lt : IdxT → _root_.Language Γ :=
    fun t' ↦ Classical.choose (Classical.choose_spec (ht_ex t'))
  have hLt_spec : ∀ t' : IdxT,
      IsSUL Γ (kt t') (Lt t') ∧ (∀ W ∈ Lt t', ∀ x ∈ W, x ∈ S) ∧
      ∀ (W : List Γ) (hW : IsValidPath C edge (C.dst u_id) (C.src v) W),
        W ∈ Lt t' ↔ (∀ x ∈ W, x ∈ S) ∧
          sandwichMor C u_id (evalValidPath C edge hW) v
            (evalValidPath_src_dst C edge hW).1.symm
            (evalValidPath_src_dst C edge hW).2 = t'.1 :=
    fun t' ↦ Classical.choose_spec (Classical.choose_spec (ht_ex t'))
  refine ⟨(Finset.univ : Finset IdxT).sup kt,
    {w | ∃ t' : IdxT, w ∈ Lt t'},
    isSUL_exists_fintype (fun t' ↦ (hLt_spec t').1),
    fun W ⟨t', hWt'⟩ x hx ↦ (hLt_spec t').2.1 W hWt' x hx,
    fun W hW ↦ ?_⟩
  have hW_id : IsValidPath C edge (C.dst u_id) (C.src v) W := by
    rw [hu_id_dst]; exact hW
  have hsand_id : sandwichMor C u_id (evalValidPath C edge hW_id) v
      (evalValidPath_src_dst C edge hW_id).1.symm
      (evalValidPath_src_dst C edge hW_id).2 =
      C.comp (evalValidPath C edge hW) v
        (evalValidPath_src_dst C edge hW).2 := by
    dsimp [sandwichMor, u_id]
    refine (C.comp_assoc (C.idMor (C.dst u)) (evalValidPath C edge hW_id) v
      (evalValidPath_src_dst C edge hW_id).1.symm
      (evalValidPath_src_dst C edge hW_id).2).trans ?_
    refine (C.id_comp (C.dst u) _ _).trans ?_
    exact comp_congr_left (evalValidPath_congr_endpoints C edge hu_id_dst rfl hW_id hW) _ _
  change (∃ t' : IdxT, W ∈ Lt t') ↔ _
  constructor
  · rintro ⟨t', hWt'⟩
    obtain ⟨hWS, ht'_eq⟩ := ((hLt_spec t').2.2 W hW_id).mp hWt'
    rw [hsand_id] at ht'_eq
    rcases t'.2 with ⟨hsrc_t', hcomp_t'⟩
    refine ⟨hWS, ?_⟩
    dsimp [sandwichMor]
    refine (C.comp_assoc u (evalValidPath C edge hW) v
      (evalValidPath_src_dst C edge hW).1.symm
      (evalValidPath_src_dst C edge hW).2).trans ?_
    exact (comp_congr_right ht'_eq _ hsrc_t').trans hcomp_t'
  · rintro ⟨hWS, hsand⟩
    let t'_val := C.comp (evalValidPath C edge hW) v (evalValidPath_src_dst C edge hW).2
    have hsrc_t' : C.dst u = C.src t'_val :=
      (evalValidPath_src_dst C edge hW).1.symm.trans (C.comp_src _ _ _).symm
    have hcomp_t' : C.comp u t'_val hsrc_t' = t := by
      dsimp [t'_val]
      exact (C.comp_assoc u (evalValidPath C edge hW) v
        (evalValidPath_src_dst C edge hW).1.symm
        (evalValidPath_src_dst C edge hW).2).symm.trans hsand
    let t' : IdxT := ⟨t'_val, hsrc_t', hcomp_t'⟩
    refine ⟨t', ((hLt_spec t').2.2 W hW_id).mpr ⟨hWS, ?_⟩⟩
    rw [hsand_id]

private lemma locallyDA_step_const {C : FinCat} (hDA : ∀ p : C.Ob, IsDA (endMon C p))
    {Γ : Type} {edge : Γ → C.Mor} {S : Finset Γ} {u v : C.Mor}
    (hNonempty : (reachMor C edge S (C.dst u) (C.src v)).Nonempty)
    (hAllR : ∀ (m : C.Mor) (hm : m ∈ reachMor C edge S (C.dst u) (C.src v)),
      EqRCat C u (sandwichMor C u m v (reachMor_src_dst hm).1.symm (reachMor_src_dst hm).2))
    (hAllL : ∀ (m : C.Mor) (hm : m ∈ reachMor C edge S (C.dst u) (C.src v)),
      EqLCat C v (sandwichMor C u m v (reachMor_src_dst hm).1.symm (reachMor_src_dst hm).2))
    (t : C.Mor) : HasValidPathSUL C edge S u v t := by
  obtain ⟨m₀, hm₀⟩ := hNonempty
  have hconst : ∀ (m : C.Mor) (hm : m ∈ reachMor C edge S (C.dst u) (C.src v)),
      sandwichMor C u m v (reachMor_src_dst hm).1.symm (reachMor_src_dst hm).2 =
      sandwichMor C u m₀ v (reachMor_src_dst hm₀).1.symm (reachMor_src_dst hm₀).2 :=
    fun m hm ↦ by
      have hR_m := hAllR m hm
      have hR_0 := hAllR m₀ hm₀
      have hL_m := hAllL m hm
      have hL_0 := hAllL m₀ hm₀
      exact eq_of_eqRCat_of_eqLCat hDA
        ⟨leRCat_trans hR_m.2 hR_0.1, leRCat_trans hR_0.2 hR_m.1⟩
        ⟨leLCat_trans hL_m.2 hL_0.1, leLCat_trans hL_0.2 hL_m.1⟩
  by_cases ht_eq :
      sandwichMor C u m₀ v (reachMor_src_dst hm₀).1.symm (reachMor_src_dst hm₀).2 = t
  · refine ⟨0, starSetLang (S : Set Γ), .of_sum (.base _),
      fun _ h x hx ↦ h x hx, fun W hW ↦ ?_⟩
    change (∀ x ∈ W, x ∈ S) ↔ _
    refine ⟨fun hWS ↦ ⟨hWS, ?_⟩, fun h ↦ h.1⟩
    have hm : evalValidPath C edge hW ∈ reachMor C edge S (C.dst u) (C.src v) :=
      mem_reachMor_iff.mpr ⟨W, hW, hWS, rfl⟩
    exact (hconst _ hm).trans ht_eq
  · refine ⟨0, 0, isSUL_zero Γ 0, fun _ h ↦ False.elim h, fun W hW ↦ ?_⟩
    refine ⟨fun h ↦ False.elim h, fun ⟨hWS, hsand⟩ ↦ ?_⟩
    have hm : evalValidPath C edge hW ∈ reachMor C edge S (C.dst u) (C.src v) :=
      mem_reachMor_iff.mpr ⟨W, hW, hWS, rfl⟩
    exact ht_eq ((hconst _ hm).symm.trans hsand)

theorem exists_isSUL_validPath_of_locallyDA (C : FinCat)
    (hDA : ∀ p : C.Ob, IsDA (endMon C p)) {Γ : Type} [Finite Γ] (edge : Γ → C.Mor) :
    ∀ (p q : C.Ob) (t : C.Mor),
      ∃ (r : ℕ) (L' : _root_.Language Γ), IsSUL Γ r L' ∧
        ∀ (W : List Γ) (hW : IsValidPath C edge p q W),
          W ∈ L' ↔ evalValidPath C edge hW = t := by
  classical
  have hmain : ∀ (sc : ℕ) (S : Finset Γ), S.card = sc →
      ∀ (P : ℕ) (u v : C.Mor), innerPotCat C edge S u v = P →
        ∀ t : C.Mor, HasValidPathSUL C edge S u v t := by
    intro sc
    induction sc using Nat.strongRecOn with
    | ind sc ih_sc =>
      intro S hSc P
      induction P using Nat.strongRecOn with
      | ind P ih_P =>
        intro u v hP t
        have ih_sc' : ∀ S' : Finset Γ, S'.card < S.card → ∀ u' v' t' : C.Mor,
            HasValidPathSUL C edge S' u' v' t' :=
          fun S' hlt u' v' t' ↦ ih_sc S'.card (hSc ▸ hlt) S' rfl _ u' v' rfl t'
        have ih_P' : ∀ u' v' : C.Mor,
            innerPotCat C edge S u' v' < innerPotCat C edge S u v →
            ∀ t' : C.Mor, HasValidPathSUL C edge S u' v' t' :=
          fun u' v' hlt t' ↦ ih_P _ (hP ▸ hlt) u' v' rfl t'
        by_cases hEmptyReach : (reachMor C edge S (C.dst u) (C.src v)).Nonempty
        · by_cases hCase1 : ∃ a ∈ S, IsBadRCat C edge u a
          · exact locallyDA_step_badR hDA hCase1 ih_sc' ih_P' t
          · by_cases hCase2 : ∃ a ∈ S, IsBadLCat C edge v a
            · exact locallyDA_step_badL hDA hCase2 ih_sc' ih_P' t
            · have hnoR : ∀ b ∈ S, ¬ IsBadRCat C edge u b := fun b hb hB ↦ hCase1 ⟨b, hb, hB⟩
              have hnoL : ∀ b ∈ S, ¬ IsBadLCat C edge v b := fun b hb hB ↦ hCase2 ⟨b, hb, hB⟩
              have hall_um : ∀ (m : C.Mor) (hm : m ∈ reachMor C edge S (C.dst u) (C.src v)),
                  EqRCat C u (C.comp u m (reachMor_src_dst hm).1.symm) := fun m hm ↦ by
                obtain ⟨W, hW, hWS, rfl⟩ := mem_reachMor_iff.mp hm
                exact noBadR_reach_eqR S hnoR hW hWS
              have hall_mv : ∀ (m : C.Mor) (hm : m ∈ reachMor C edge S (C.dst u) (C.src v)),
                  EqLCat C v (C.comp m v (reachMor_src_dst hm).2) := fun m hm ↦ by
                obtain ⟨W, hW, hWS, rfl⟩ := mem_reachMor_iff.mp hm
                exact noBadL_reach_eqL S hnoL hW hWS
              by_cases hCase3 : ∃ (m₀ : C.Mor)
                  (hm₀ : m₀ ∈ reachMor C edge S (C.dst u) (C.src v)),
                  ¬ EqRCat C u (sandwichMor C u m₀ v (reachMor_src_dst hm₀).1.symm
                    (reachMor_src_dst hm₀).2)
              · exact locallyDA_step_drop_v hDA hall_um hCase3 ih_P' t
              · by_cases hCase4 : ∃ (m₀ : C.Mor)
                    (hm₀ : m₀ ∈ reachMor C edge S (C.dst u) (C.src v)),
                    ¬ EqLCat C v (sandwichMor C u m₀ v (reachMor_src_dst hm₀).1.symm
                      (reachMor_src_dst hm₀).2)
                · exact locallyDA_step_drop_u hDA hall_mv hCase4 ih_P' t
                · exact locallyDA_step_const hDA hEmptyReach
                    (fun m hm ↦ by_contra fun h ↦ hCase3 ⟨m, hm, h⟩)
                    (fun m hm ↦ by_contra fun h ↦ hCase4 ⟨m, hm, h⟩) t
        · refine ⟨0, 0, isSUL_zero Γ 0, fun _ h ↦ False.elim h, fun W hW ↦ ?_⟩
          refine ⟨fun h ↦ False.elim h, fun ⟨hWS, _⟩ ↦ ?_⟩
          exact False.elim (hEmptyReach ⟨evalValidPath C edge hW,
            mem_reachMor_iff.mpr ⟨W, hW, hWS, rfl⟩⟩)
  let _ : Fintype Γ := Fintype.ofFinite Γ
  intro p q t
  obtain ⟨k, L', hk, _, hiff⟩ :=
    hmain (Finset.univ : Finset Γ).card Finset.univ rfl _ (C.idMor p) (C.idMor q) rfl t
  refine ⟨k, L', hk, fun W hW ↦ ?_⟩
  have hW_id : IsValidPath C edge (C.dst (C.idMor p)) (C.src (C.idMor q)) W := by
    rw [C.id_dst, C.id_src]; exact hW
  refine (hiff W hW_id).trans ?_
  dsimp [sandwichMor]
  rw [C.comp_id, C.id_comp, evalValidPath_congr_endpoints C edge (C.id_dst p) (C.id_src q) hW_id hW]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun _ _ ↦ Finset.mem_univ _, h⟩⟩

end Papers.arxiv_2101_07495
