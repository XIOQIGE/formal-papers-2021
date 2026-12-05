/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Zhang, "On the Relational Translation
   Method for Propositional Modal Logics", arXiv:2112.14605, https://arxiv.org/abs/2112.14605.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14605.Defs
public import Papers.arxiv_2112_14605.FiniteModelProperty
public import Cslib.Logics.Modal.Unary.Basic
import Mathlib.Tactic.FinCases

/-!
# Modal Logic Benchmarks, Countermodels, Minimality, and Section 3 Notes

This module formalizes all modal logic validity theorems, minimal countermodels, and
repaired equivalences in Sections 1, 3, and 5 of `arXiv:2112.14605`:

* **Section 1 & Section 3**: Ohlbach–Weidenbach `◇□p ↔ ◇□◇□p` (and split directions) in `KD45`.
* **Problem Set 1 (Catach)**: `□□p ↔ ◇□p` (and split directions) in `KD45`.
* **Problem Set 2 (Demri)**: Multi-modal Three Wise Men puzzle (formula `4`, plus the 1-world
  countermodel when `□_c PC` is replaced by `□_b PB`), repaired `S4`/`S5` theorems
  (`5`, `6a`, `9a`), 1-world countermodels for typo versions (`6`, `9`), and the public disproof
  theorem `refutes_line178_s5_s4_satisfiability_claim` refuting the literal claim at `main.tex:178`
  paired with its sharp repairs from `FiniteModelProperty`.
* **Problem Set 3 (Goré–Heinle–Heuerding)**: `M → Pt` valid in `K4`, all 6 non-`K`-valid formulas
  with exact countermodels and minimality proofs (`M → Pt`, `H → L`, `H⁺ → L⁺`, `L → L⁺`,
  `L⁺⁺ → L⁺`, `Dum4 → Dum`), `Dum2 → Dum` and `□Dum2 → Dum` in `KT`, and the `K`-theorem
  `φ₁ ∧ φ₂ ∧ □Dum2 → Dum`.
* **Section 5**: Axiom `4` (`□p → □□p`) exact 2-world countermodel table and minimality.
-/

public section

namespace Papers.arxiv_2112_14605

open Cslib Cslib.Logic Cslib.Logic.Modal
open scoped InferenceSystem Proposition Satisfies

universe u v w

/-! ### Section 1 & Section 3: Ohlbach–Weidenbach Example and Problem Set 1 -/

/-- Ohlbach–Weidenbach formula `◇□p ↔ ◇□◇□p`. -/
def ohlbachWeidenbach {Atom : Type v} (p : Atom) : Unimodal.Proposition Atom :=
  (◇□(Proposition.atom p)) ↔ (◇□◇□(Proposition.atom p))

/-- Forward implication `◇□p → ◇□◇□p` of Ohlbach–Weidenbach. -/
def ohlbachWeidenbachFwd {Atom : Type v} (p : Atom) : Unimodal.Proposition Atom :=
  (◇□(Proposition.atom p)) → (◇□◇□(Proposition.atom p))

/-- Backward implication `◇□◇□p → ◇□p` of Ohlbach–Weidenbach. -/
def ohlbachWeidenbachBwd {Atom : Type v} (p : Atom) : Unimodal.Proposition Atom :=
  (◇□◇□(Proposition.atom p)) → (◇□(Proposition.atom p))

/-- Forward direction of Ohlbach–Weidenbach is valid in `KD45`. -/
theorem ohlbachWeidenbachFwd_valid_KD45 (World : Type w) {Atom : Type v} (p : Atom) :
    (ohlbachWeidenbachFwd p) ∈ ModalSystem.D45.cslibLogic World Atom := by
  rw [ModalSystem.D45.mem_cslibLogic_iff]
  rintro m ⟨_, htrans, heucl⟩ w
  dsimp only [ohlbachWeidenbachFwd]
  rw [derivation_def, Satisfies.imp_iff_imp, Satisfies.diamond_iff_exists,
    Satisfies.diamond_iff_exists]
  rintro ⟨u, hwu, hbu⟩
  refine ⟨u, hwu, ?_⟩
  rw [Satisfies.box_iff_forall]
  intro v huv
  rw [Satisfies.diamond_iff_exists]
  have hwv : m.rel w v := htrans.trans w u v hwu huv
  have hvu : m.rel v u := heucl.rightEuclidean hwv hwu
  exact ⟨u, hvu, hbu⟩

/-- Backward direction of Ohlbach–Weidenbach is valid in `KD45`. -/
theorem ohlbachWeidenbachBwd_valid_KD45 (World : Type w) {Atom : Type v} (p : Atom) :
    (ohlbachWeidenbachBwd p) ∈ ModalSystem.D45.cslibLogic World Atom := by
  rw [ModalSystem.D45.mem_cslibLogic_iff]
  rintro m ⟨hser, htrans, _⟩ w
  dsimp only [ohlbachWeidenbachBwd]
  rw [derivation_def, Satisfies.imp_iff_imp, Satisfies.diamond_iff_exists,
    Satisfies.diamond_iff_exists]
  rintro ⟨u, hwu, hbu⟩
  rw [Satisfies.box_iff_forall] at hbu
  obtain ⟨v, huv⟩ := hser.serial u
  have hv := hbu v huv
  rw [Satisfies.diamond_iff_exists] at hv
  obtain ⟨a, hva, hba⟩ := hv
  exact ⟨a, htrans.trans w u a hwu (htrans.trans u v a huv hva), hba⟩

/-- **Ohlbach–Weidenbach (`main.tex:61`)**: `◇□p ↔ ◇□◇□p` is valid in `KD45`. -/
theorem ohlbachWeidenbach_valid_KD45 (World : Type w) {Atom : Type v} (p : Atom) :
    (ohlbachWeidenbach p) ∈ ModalSystem.D45.cslibLogic World Atom := by
  have h1 := (ModalSystem.D45.mem_cslibLogic_iff (ohlbachWeidenbachFwd p)).mp
    (ohlbachWeidenbachFwd_valid_KD45 World p)
  have h2 := (ModalSystem.D45.mem_cslibLogic_iff (ohlbachWeidenbachBwd p)).mp
    (ohlbachWeidenbachBwd_valid_KD45 World p)
  rw [ModalSystem.D45.mem_cslibLogic_iff]
  intro m hm w
  dsimp only [ohlbachWeidenbach]
  rw [derivation_def, Satisfies.iff_iff_iff]
  have h1w := h1 m hm w
  have h2w := h2 m hm w
  dsimp only [ohlbachWeidenbachFwd] at h1w
  dsimp only [ohlbachWeidenbachBwd] at h2w
  rw [derivation_def, Satisfies.imp_iff_imp] at h1w h2w
  exact ⟨h1w, h2w⟩

/-- Catach / Problem Set 1 formula `□□p ↔ ◇□p`. -/
def catachFormula {Atom : Type v} (p : Atom) : Unimodal.Proposition Atom :=
  (□□(Proposition.atom p)) ↔ (◇□(Proposition.atom p))

/-- Forward implication `□□p → ◇□p` is valid in `KD45` (and even `KD`). -/
theorem catachFormula_fwd_valid_KD45 (World : Type w) {Atom : Type v} (p : Atom) :
    ((□□(Proposition.atom p)) → (◇□(Proposition.atom p))) ∈
      ModalSystem.D45.cslibLogic World Atom := by
  rw [ModalSystem.D45.mem_cslibLogic_iff]
  rintro m ⟨hser, _, _⟩ w
  rw [derivation_def, Satisfies.imp_iff_imp, Satisfies.box_iff_forall, Satisfies.diamond_iff_exists]
  intro hbb
  obtain ⟨u, hwu⟩ := hser.serial w
  exact ⟨u, hwu, hbb u hwu⟩

/-- Backward implication `◇□p → □□p` is valid in `KD45` (and even `K45`). -/
theorem catachFormula_bwd_valid_KD45 (World : Type w) {Atom : Type v} (p : Atom) :
    ((◇□(Proposition.atom p)) → (□□(Proposition.atom p))) ∈
      ModalSystem.D45.cslibLogic World Atom := by
  rw [ModalSystem.D45.mem_cslibLogic_iff]
  rintro m ⟨_, htrans, heucl⟩ w
  rw [derivation_def, Satisfies.imp_iff_imp, Satisfies.diamond_iff_exists, Satisfies.box_iff_forall]
  rintro ⟨u, hwu, hbu⟩ v hwv
  rw [Satisfies.box_iff_forall] at hbu ⊢
  intro z hvz
  exact hbu z (heucl.rightEuclidean hwu (htrans.trans w v z hwv hvz))

/-- **Problem Set 1 (`main.tex:154`)**: `□□p ↔ ◇□p` is valid in `KD45`. -/
theorem catachFormula_valid_KD45 (World : Type w) {Atom : Type v} (p : Atom) :
    (catachFormula p) ∈ ModalSystem.D45.cslibLogic World Atom := by
  have h1 := (ModalSystem.D45.mem_cslibLogic_iff _).mp (catachFormula_fwd_valid_KD45 World p)
  have h2 := (ModalSystem.D45.mem_cslibLogic_iff _).mp (catachFormula_bwd_valid_KD45 World p)
  rw [ModalSystem.D45.mem_cslibLogic_iff]
  intro m hm w
  dsimp only [catachFormula]
  rw [derivation_def, Satisfies.iff_iff_iff]
  have h1w := h1 m hm w
  have h2w := h2 m hm w
  rw [derivation_def, Satisfies.imp_iff_imp] at h1w h2w
  exact ⟨h1w, h2w⟩

/-! ### Section 3, Problem Set 2: Multi-Modal Three Wise Men and S4/S5 Formulas -/

/-- Agents in McCarthy's Three Wise Men puzzle (`a`, `b`, `c`, where `c` is wisest). -/
inductive WiseMan : Type
  | a
  | b
  | c
  deriving DecidableEq

/-- Propositional atoms in McCarthy's Three Wise Men puzzle (`PA`, `PB`, `PC`). -/
inductive WiseAtom : Type
  | pa
  | pb
  | pc
  deriving DecidableEq

/-- Multi-modal unary signature for the Three Wise Men puzzle. -/
abbrev wiseManSig : PFunctor := PFunctor.mkUnary WiseMan

/-- Multi-modal Three Wise Men formula (Problem Set 2, item 4, `main.tex:161-167`). -/
def threeWiseMenFormula : Proposition wiseManSig WiseAtom :=
  let pa : Proposition wiseManSig WiseAtom := Proposition.atom .pa
  let pb : Proposition wiseManSig WiseAtom := Proposition.atom .pb
  let pc : Proposition wiseManSig WiseAtom := Proposition.atom .pc
  (d[WiseMan.c]((¬pc) → d[WiseMan.b](¬pc))) ∧
    (d[WiseMan.c](d[WiseMan.b](d[WiseMan.a](pc ∨ pb ∨ pa)))) ∧
    (d[WiseMan.c](d[WiseMan.b]((¬pb) → d[WiseMan.a](¬pb)))) ∧
    (d[WiseMan.c](d[WiseMan.b]((¬pc) → d[WiseMan.a](¬pc)))) ∧
    (d[WiseMan.c](¬d[WiseMan.b]pb)) ∧
    (d[WiseMan.c](d[WiseMan.b](¬d[WiseMan.a]pa))) →
    (d[WiseMan.c]pc)

/-- Variant of formula (4) replacing consequent `□_c PC` with `□_b PB` (`main.tex:182`). -/
def threeWiseMenSwappedFormula : Proposition wiseManSig WiseAtom :=
  let pa : Proposition wiseManSig WiseAtom := Proposition.atom .pa
  let pb : Proposition wiseManSig WiseAtom := Proposition.atom .pb
  let pc : Proposition wiseManSig WiseAtom := Proposition.atom .pc
  (d[WiseMan.c]((¬pc) → d[WiseMan.b](¬pc))) ∧
    (d[WiseMan.c](d[WiseMan.b](d[WiseMan.a](pc ∨ pb ∨ pa)))) ∧
    (d[WiseMan.c](d[WiseMan.b]((¬pb) → d[WiseMan.a](¬pb)))) ∧
    (d[WiseMan.c](d[WiseMan.b]((¬pc) → d[WiseMan.a](¬pc)))) ∧
    (d[WiseMan.c](¬d[WiseMan.b]pb)) ∧
    (d[WiseMan.c](d[WiseMan.b](¬d[WiseMan.a]pa))) →
    (d[WiseMan.b]pb)

/-- Three Wise Men formula (4) is valid in every multi-modal Kripke model (hence in multi-modal
`K` and `S4`). -/
theorem threeWiseMen_valid_multimodal_K {World : Type w}
    (m : Model World wiseManSig WiseAtom) (w : World) :
    Satisfies m w threeWiseMenFormula := by
  dsimp only [threeWiseMenFormula]
  rw [derivation_def, Satisfies.imp_iff_imp, Satisfies.and_iff_and, Satisfies.and_iff_and,
    Satisfies.and_iff_and, Satisfies.and_iff_and, Satisfies.and_iff_and]
  rintro ⟨h1, h2, h3, h4, h5, h6⟩
  rw [Satisfies.dynBox_iff_forall]
  intro wc hwc
  by_contra hnc
  have h5c : ¬ Satisfies m wc (d[WiseMan.b](Proposition.atom WiseAtom.pb)) := by
    rw [Satisfies.dynBox_iff_forall] at h5
    have h5' := h5 wc hwc
    rw [Satisfies.not_iff_not] at h5'
    exact h5'
  rw [derivation_def, Satisfies.dynBox_iff_forall] at h5c
  push Not at h5c
  obtain ⟨wb, hwcb, hnb⟩ := h5c
  have hnc_b : ¬ Satisfies m wb (Proposition.atom WiseAtom.pc) := by
    rw [Satisfies.dynBox_iff_forall] at h1
    have h1c := h1 wc hwc
    rw [Satisfies.imp_iff_imp, Satisfies.not_iff_not, Satisfies.dynBox_iff_forall] at h1c
    have h1b := h1c hnc wb hwcb
    rw [Satisfies.not_iff_not] at h1b
    exact h1b
  have h6b : ¬ Satisfies m wb (d[WiseMan.a](Proposition.atom WiseAtom.pa)) := by
    rw [Satisfies.dynBox_iff_forall] at h6
    have h6c := h6 wc hwc
    rw [Satisfies.dynBox_iff_forall] at h6c
    have h6' := h6c wb hwcb
    rw [Satisfies.not_iff_not] at h6'
    exact h6'
  rw [derivation_def, Satisfies.dynBox_iff_forall] at h6b
  push Not at h6b
  obtain ⟨wa, hwba, hna⟩ := h6b
  have hnb_a : ¬ Satisfies m wa (Proposition.atom WiseAtom.pb) := by
    rw [Satisfies.dynBox_iff_forall] at h3
    have h3c := h3 wc hwc
    rw [Satisfies.dynBox_iff_forall] at h3c
    have h3b := h3c wb hwcb
    rw [Satisfies.imp_iff_imp, Satisfies.not_iff_not, Satisfies.dynBox_iff_forall] at h3b
    have h3a := h3b hnb wa hwba
    rw [Satisfies.not_iff_not] at h3a
    exact h3a
  have hnc_a : ¬ Satisfies m wa (Proposition.atom WiseAtom.pc) := by
    rw [Satisfies.dynBox_iff_forall] at h4
    have h4c := h4 wc hwc
    rw [Satisfies.dynBox_iff_forall] at h4c
    have h4b := h4c wb hwcb
    rw [Satisfies.imp_iff_imp, Satisfies.not_iff_not, Satisfies.dynBox_iff_forall] at h4b
    have h4a := h4b hnc_b wa hwba
    rw [Satisfies.not_iff_not] at h4a
    exact h4a
  have hdisj : Satisfies m wa
      (Proposition.atom WiseAtom.pc ∨ Proposition.atom WiseAtom.pb ∨
        Proposition.atom WiseAtom.pa) := by
    rw [Satisfies.dynBox_iff_forall] at h2
    have h2c := h2 wc hwc
    rw [Satisfies.dynBox_iff_forall] at h2c
    have h2b := h2c wb hwcb
    rw [Satisfies.dynBox_iff_forall] at h2b
    exact h2b wa hwba
  rw [derivation_def, Satisfies.or_iff_or, Satisfies.or_iff_or] at hdisj
  rcases hdisj with hc | hb | ha
  · exact hnc_a hc
  · exact hnb_a hb
  · exact hna ha

/-- Specialization of Three Wise Men validity to multi-modal **S4** (reflexive and transitive
relations for every agent). -/
theorem threeWiseMen_valid_multimodal_S4 {World : Type w}
    (rel : WiseMan → World → World → Prop)
    (_hrefl : ∀ op, Std.Refl (rel op)) (_htrans : ∀ op, IsTrans World (rel op))
    (val : World → WiseAtom → Prop) (w : World) :
    Satisfies ⟨Frame.ofRelations rel, val⟩ w threeWiseMenFormula :=
  threeWiseMen_valid_multimodal_K ⟨Frame.ofRelations rel, val⟩ w

/-- **1-World S4/S5 Countermodel for swapped Three Wise Men (`main.tex:182`)**: replacing
`□_c PC` with `□_b PB` yields a 1-world S5 (hence S4) countermodel. -/
theorem threeWiseMenSwapped_one_world_countermodel :
    ∃ (rel : WiseMan → Unit → Unit → Prop) (val : Unit → WiseAtom → Prop),
      (∀ op, Std.Refl (rel op) ∧ IsTrans Unit (rel op) ∧ Relation.RightEuclidean (rel op)) ∧
        ¬ Satisfies ⟨Frame.ofRelations rel, val⟩ () threeWiseMenSwappedFormula := by
  let rel : WiseMan → Unit → Unit → Prop := fun _ _ _ => True
  let val : Unit → WiseAtom → Prop := fun _ a =>
    match a with | .pc => True | .pa | .pb => False
  refine ⟨rel, val, fun _ => ⟨⟨fun _ => trivial⟩, ⟨fun _ _ _ _ _ => trivial⟩,
    ⟨fun _ _ => trivial⟩⟩, ?_⟩
  let m : Model Unit wiseManSig WiseAtom := ⟨Frame.ofRelations rel, val⟩
  intro hsat
  change Satisfies m () threeWiseMenSwappedFormula at hsat
  dsimp only [threeWiseMenSwappedFormula] at hsat
  rw [derivation_def, Satisfies.imp_iff_imp] at hsat
  have hprem : Satisfies m ()
      ((d[WiseMan.c]((¬Proposition.atom WiseAtom.pc) →
        d[WiseMan.b](¬Proposition.atom WiseAtom.pc))) ∧
      (d[WiseMan.c](d[WiseMan.b](d[WiseMan.a]
        (Proposition.atom WiseAtom.pc ∨ Proposition.atom WiseAtom.pb ∨
          Proposition.atom WiseAtom.pa)))) ∧
      (d[WiseMan.c](d[WiseMan.b]((¬Proposition.atom WiseAtom.pb) →
        d[WiseMan.a](¬Proposition.atom WiseAtom.pb)))) ∧
      (d[WiseMan.c](d[WiseMan.b]((¬Proposition.atom WiseAtom.pc) →
        d[WiseMan.a](¬Proposition.atom WiseAtom.pc)))) ∧
      (d[WiseMan.c](¬d[WiseMan.b](Proposition.atom WiseAtom.pb))) ∧
      (d[WiseMan.c](d[WiseMan.b](¬d[WiseMan.a](Proposition.atom WiseAtom.pa))))) := by
    rw [derivation_def, Satisfies.and_iff_and, Satisfies.and_iff_and, Satisfies.and_iff_and,
      Satisfies.and_iff_and, Satisfies.and_iff_and]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Satisfies.dynBox_iff_forall]; intro _ _
      rw [Satisfies.imp_iff_imp, Satisfies.not_iff_not]
      intro h; exact absurd trivial h
    · rw [Satisfies.dynBox_iff_forall]; intro _ _
      rw [Satisfies.dynBox_iff_forall]; intro _ _
      rw [Satisfies.dynBox_iff_forall]; intro _ _
      rw [Satisfies.or_iff_or]
      exact Or.inl trivial
    · rw [Satisfies.dynBox_iff_forall]; intro _ _
      rw [Satisfies.dynBox_iff_forall]; intro _ _
      rw [Satisfies.imp_iff_imp]; intro _
      rw [Satisfies.dynBox_iff_forall]; intro _ _
      rw [Satisfies.not_iff_not]; exact id
    · rw [Satisfies.dynBox_iff_forall]; intro _ _
      rw [Satisfies.dynBox_iff_forall]; intro _ _
      rw [Satisfies.imp_iff_imp, Satisfies.not_iff_not]
      intro h; exact absurd trivial h
    · rw [Satisfies.dynBox_iff_forall]; intro _ _
      rw [Satisfies.not_iff_not, Satisfies.dynBox_iff_forall]
      intro h; exact h () trivial
    · rw [Satisfies.dynBox_iff_forall]; intro _ _
      rw [Satisfies.dynBox_iff_forall]; intro _ _
      rw [Satisfies.not_iff_not, Satisfies.dynBox_iff_forall]
      intro h; exact h () trivial
  have hcon := hsat hprem
  rw [Satisfies.dynBox_iff_forall] at hcon
  exact hcon () trivial

/-- Demri formula (5) (`main.tex:168`): `◇□(□(p ∨ □q) ↔ (□p ∨ □q))`. -/
def demri5 {Atom : Type v} (p q : Atom) : Unimodal.Proposition Atom :=
  ◇□((□((Proposition.atom p) ∨ □(Proposition.atom q))) ↔
    ((□(Proposition.atom p)) ∨ (□(Proposition.atom q))))

/-- Demri (5) is obtained from an **S5**-valid core schema, then lifted to **S4** via
`s5_valid_iff_s4_diamond_box_valid`. -/
theorem demri5_core_valid_S5 (World : Type v) {Atom : Type v} (p q : Atom) :
    ((□((Proposition.atom p) ∨ □(Proposition.atom q))) ↔
      ((□(Proposition.atom p)) ∨ (□(Proposition.atom q)))) ∈
      ModalSystem.S5.cslibLogic World Atom := by
  rw [ModalSystem.S5.mem_cslibLogic_iff]
  rintro m ⟨ht, htrans, heucl⟩ w
  rw [derivation_def, Satisfies.iff_iff_iff, Satisfies.or_iff_or, Satisfies.box_iff_forall,
    Satisfies.box_iff_forall, Satisfies.box_iff_forall]
  constructor
  · intro h
    by_cases hbq : ∀ u, m.rel w u → m.v u q
    · exact Or.inr hbq
    · push Not at hbq
      obtain ⟨u, hwu, hnq⟩ := hbq
      refine Or.inl fun z hwz => ?_
      have hz := h z hwz
      rw [Satisfies.or_iff_or] at hz
      rcases hz with hpz | hqz
      · exact hpz
      · have hzu : m.rel z u := htrans.trans z w u (heucl.rightEuclidean hwz (ht.refl w)) hwu
        rw [Satisfies.box_iff_forall] at hqz
        exact False.elim (hnq (hqz u hzu))
  · intro h z hwz
    rw [Satisfies.or_iff_or]
    rcases h with hbp | hbq
    · exact Or.inl (hbp z hwz)
    · refine Or.inr ?_
      rw [Satisfies.box_iff_forall]
      intro y hzy
      exact hbq y (htrans.trans w z y hwz hzy)

/-- **Problem Set 2, Formula (5) (`main.tex:168`)**: `demri5` is valid in **S4**. -/
theorem demri5_valid_S4 (World : Type v) {Atom : Type v} (p q : Atom) :
    (demri5 p q) ∈ ModalSystem.S4.cslibLogic World Atom :=
  (s5_valid_iff_s4_diamond_box_valid _).mp (fun W => demri5_core_valid_S5 W p q) World

/-- Auxiliary connective `F(A, B) := ¬A ∨ ¬◇(A ∧ B) ∨ (B ∧ ◇(A ∧ ¬B))` (`main.tex:170`). -/
def demriF {Atom : Type v} (A B : Unimodal.Proposition Atom) : Unimodal.Proposition Atom :=
  (¬A) ∨ (¬◇(A ∧ B)) ∨ (B ∧ ◇(A ∧ ¬B))

/-- Demri formula (6) (original version with typo, `main.tex:169`). -/
def demri6 {Atom : Type v} (p q : Atom) : Unimodal.Proposition Atom :=
  ◇□(((Proposition.atom p) → (Proposition.atom q)) ↔
    demriF (Proposition.atom q) (demriF (Proposition.atom p) (Proposition.atom q)))

/-- Repaired Demri formula (6a) (`main.tex:175`). -/
def demri6a {Atom : Type v} (p q : Atom) : Unimodal.Proposition Atom :=
  ◇□(((Proposition.atom p) → (Proposition.atom q)) ↔
    demriF (Proposition.atom p) (demriF (Proposition.atom p) (Proposition.atom q)))

/-- **1-World Countermodel for Formula (6) (`main.tex:169, 182`)**: falsified in a 1-world S5
(hence S4) model whenever `p ≠ q`. -/
theorem demri6_one_world_countermodel {Atom : Type v} {p q : Atom} (hpq : p ≠ q) :
    ∃ (m : Unimodal.Model Unit Atom),
      ModalSystem.S5.ModelCond m ∧ ¬ Satisfies m () (demri6 p q) := by
  let m : Unimodal.Model Unit Atom :=
    { toFrame := Frame.ofRelations (fun _ _ _ => True)
      v := fun _ a => a = p }
  have hm : ModalSystem.S5.ModelCond m :=
    ⟨⟨fun _ => trivial⟩, ⟨fun _ _ _ _ _ => trivial⟩, ⟨fun _ _ => trivial⟩⟩
  refine ⟨m, hm, ?_⟩
  intro hsat
  dsimp only [demri6] at hsat
  rw [derivation_def, Satisfies.diamond_iff_exists] at hsat
  obtain ⟨_, _, hbox⟩ := hsat
  rw [Satisfies.box_iff_forall] at hbox
  have hcur := hbox () trivial
  rw [Satisfies.iff_iff_iff, Satisfies.imp_iff_imp] at hcur
  have hF : Satisfies m () (demriF (Proposition.atom q)
      (demriF (Proposition.atom p) (Proposition.atom q))) := by
    dsimp only [demriF]
    rw [derivation_def, Satisfies.or_iff_or]
    refine Or.inl ?_
    rw [Satisfies.not_iff_not]
    exact fun heq => hpq heq.symm
  have himp : Satisfies m () (Proposition.atom p) → Satisfies m () (Proposition.atom q) :=
    hcur.mpr hF
  exact hpq (himp rfl).symm

/-- Core of Formula (6a) is valid in **S5**. -/
theorem demri6a_core_valid_S5 (World : Type v) {Atom : Type v} (p q : Atom) :
    (((Proposition.atom p) → (Proposition.atom q)) ↔
      demriF (Proposition.atom p) (demriF (Proposition.atom p) (Proposition.atom q))) ∈
      ModalSystem.S5.cslibLogic World Atom := by
  rw [ModalSystem.S5.mem_cslibLogic_iff]
  rintro m ⟨ht, htrans, heucl⟩ w
  have hsymm : ∀ a b, m.rel a b → m.rel b a :=
    fun a b hab => heucl.rightEuclidean hab (ht.refl a)
  rw [derivation_def, Satisfies.iff_iff_iff, Satisfies.imp_iff_imp]
  by_cases hp : m.v w p
  · have hE1 : ∀ u, m.rel w u →
        ((∃ z, m.rel u z ∧ m.v z p ∧ m.v z q) ↔ (∃ z, m.rel w z ∧ m.v z p ∧ m.v z q)) :=
      fun u hwu =>
        ⟨fun ⟨z, huz, hz⟩ => ⟨z, htrans.trans w u z hwu huz, hz⟩,
         fun ⟨z, hwz, hz⟩ => ⟨z, htrans.trans u w z (hsymm w u hwu) hwz, hz⟩⟩
    have hE2 : ∀ u, m.rel w u →
        ((∃ z, m.rel u z ∧ m.v z p ∧ ¬ m.v z q) ↔ (∃ z, m.rel w z ∧ m.v z p ∧ ¬ m.v z q)) :=
      fun u hwu =>
        ⟨fun ⟨z, huz, hz⟩ => ⟨z, htrans.trans w u z hwu huz, hz⟩,
         fun ⟨z, hwz, hz⟩ => ⟨z, htrans.trans u w z (hsymm w u hwu) hwz, hz⟩⟩
    have hB : ∀ u, m.rel w u →
        (Satisfies m u (demriF (Proposition.atom p) (Proposition.atom q)) ↔
          ¬ m.v u p ∨ ¬ (∃ z, m.rel w z ∧ m.v z p ∧ m.v z q) ∨
            (m.v u q ∧ ∃ z, m.rel w z ∧ m.v z p ∧ ¬ m.v z q)) := by
      intro u hwu
      rw [derivation_def]
      simp only [demriF, Satisfies.or_iff_or, Satisfies.and_iff_and, Satisfies.not_iff_not,
        Satisfies.diamond_iff_exists, Satisfies.atom_iff, hE1 u hwu, hE2 u hwu]
    conv_rhs => rw [demriF]
    rw [Satisfies.or_iff_or, Satisfies.or_iff_or, Satisfies.not_iff_not,
      Satisfies.not_iff_not, Satisfies.diamond_iff_exists, Satisfies.and_iff_and,
      Satisfies.diamond_iff_exists]
    constructor
    · intro hpq
      have hqw : m.v w q := hpq hp
      have hex1 : ∃ z, m.rel w z ∧ m.v z p ∧ m.v z q := ⟨w, ht.refl w, hp, hqw⟩
      by_cases hex2 : ∃ z, m.rel w z ∧ m.v z p ∧ ¬ m.v z q
      · obtain ⟨z, hwz, hzp, hznq⟩ := hex2
        refine Or.inr (Or.inr ⟨?_, ?_⟩)
        · exact (hB w (ht.refl w)).mpr (Or.inr (Or.inr ⟨hqw, z, hwz, hzp, hznq⟩))
        · refine ⟨z, hwz, ?_⟩
          rw [Satisfies.and_iff_and, Satisfies.not_iff_not]
          refine ⟨hzp, fun hzsat => ?_⟩
          have hzB := (hB z hwz).mp hzsat
          rcases hzB with hnp | hnex1 | ⟨hzq, _⟩
          · exact hnp hzp
          · exact hnex1 hex1
          · exact hznq hzq
      · refine Or.inr (Or.inl fun ⟨u, hwu, hsat⟩ => ?_)
        rw [Satisfies.and_iff_and] at hsat
        have hBu := (hB u hwu).mp hsat.2
        rcases hBu with hnp | hnex1 | ⟨_, hex2'⟩
        · exact hnp hsat.1
        · exact hnex1 hex1
        · exact hex2 hex2'
    · intro hF _
      by_contra hnq
      have hex2 : ∃ z, m.rel w z ∧ m.v z p ∧ ¬ m.v z q := ⟨w, ht.refl w, hp, hnq⟩
      rcases hF with hnp | hndia | ⟨hBw, hdia⟩
      · exact hnp hp
      · by_cases hex1 : ∃ z, m.rel w z ∧ m.v z p ∧ m.v z q
        · obtain ⟨z, hwz, hzp, hzq⟩ := hex1
          apply hndia
          refine ⟨z, hwz, ?_⟩
          rw [Satisfies.and_iff_and]
          exact ⟨hzp, (hB z hwz).mpr (Or.inr (Or.inr ⟨hzq, hex2⟩))⟩
        · apply hndia
          refine ⟨w, ht.refl w, ?_⟩
          rw [Satisfies.and_iff_and]
          exact ⟨hp, (hB w (ht.refl w)).mpr (Or.inr (Or.inl hex1))⟩
      · obtain ⟨u, hwu, hsat⟩ := hdia
        rw [Satisfies.and_iff_and, Satisfies.not_iff_not] at hsat
        have hnBu : ¬ Satisfies m u (demriF (Proposition.atom p) (Proposition.atom q)) := hsat.2
        rw [hB u hwu] at hnBu
        have hnex1 : ¬ ∃ z, m.rel w z ∧ m.v z p ∧ m.v z q := fun hex1 => by
          rcases (hB w (ht.refl w)).mp hBw with hnp | hnex | ⟨hqw, _⟩
          · exact hnp hp
          · exact hnex hex1
          · exact hnq hqw
        exact hnBu (Or.inr (Or.inl hnex1))
  · refine iff_of_true (fun h => absurd h hp) ?_
    dsimp only [demriF]
    rw [Satisfies.or_iff_or, Satisfies.not_iff_not]
    exact Or.inl hp

/-- **Problem Set 2, Formula (6a) (`main.tex:175`)**: `demri6a` is valid in **S4**. -/
theorem demri6a_valid_S4 (World : Type v) {Atom : Type v} (p q : Atom) :
    (demri6a p q) ∈ ModalSystem.S4.cslibLogic World Atom :=
  (s5_valid_iff_s4_diamond_box_valid _).mp (fun W => demri6a_core_valid_S5 W p q) World

/-- Demri formula (9) (original version with typo, `main.tex:171`). -/
def demri9 {Atom : Type v} (p q r : Atom) : Unimodal.Proposition Atom :=
  □(□(□(Proposition.atom p) → □(□(Proposition.atom q) → □(Proposition.atom r))) →
    □(□(□(Proposition.atom p) → □(Proposition.atom q)) → □(Proposition.atom r)))

/-- Repaired Demri formula (9a) (`main.tex:176`). -/
def demri9a {Atom : Type v} (p q r : Atom) : Unimodal.Proposition Atom :=
  □(□(□(Proposition.atom p) → □(□(Proposition.atom q) → □(Proposition.atom r))) →
    □(□(□(Proposition.atom p) ∧ □(Proposition.atom q)) → □(Proposition.atom r)))

/-- **1-World Countermodel for Formula (9) (`main.tex:171, 182`)**: falsified in a 1-world S5
(hence S4) model with all atoms false. -/
theorem demri9_one_world_countermodel {Atom : Type v} (p q r : Atom) :
    ∃ (m : Unimodal.Model Unit Atom),
      ModalSystem.S5.ModelCond m ∧ ¬ Satisfies m () (demri9 p q r) := by
  let m : Unimodal.Model Unit Atom :=
    { toFrame := Frame.ofRelations (fun _ _ _ => True)
      v := fun _ _ => False }
  refine ⟨m, ⟨⟨fun _ => trivial⟩, ⟨fun _ _ _ _ _ => trivial⟩, ⟨fun _ _ => trivial⟩⟩, ?_⟩
  intro hsat
  dsimp only [demri9] at hsat
  rw [derivation_def, Satisfies.box_iff_forall] at hsat
  have h0 := hsat () trivial
  rw [Satisfies.imp_iff_imp] at h0
  have hprem : Satisfies m ()
      (□(□(Proposition.atom p) → □(□(Proposition.atom q) → □(Proposition.atom r)))) := by
    rw [derivation_def, Satisfies.box_iff_forall]; intro _ _
    rw [Satisfies.imp_iff_imp, Satisfies.box_iff_forall]
    intro hp; exact False.elim (hp () trivial)
  have hcon := h0 hprem
  rw [Satisfies.box_iff_forall] at hcon
  have h1 := hcon () trivial
  rw [Satisfies.imp_iff_imp] at h1
  have hinner : Satisfies m () (□(□(Proposition.atom p) → □(Proposition.atom q))) := by
    rw [derivation_def, Satisfies.box_iff_forall]; intro _ _
    rw [Satisfies.imp_iff_imp, Satisfies.box_iff_forall]
    intro hp; exact False.elim (hp () trivial)
  have hbr := h1 hinner
  rw [Satisfies.box_iff_forall] at hbr
  exact hbr () trivial

/-- **Problem Set 2, Formula (9a) (`main.tex:176`)**: `demri9a` is valid in **S4** (and `KT`). -/
theorem demri9a_valid_S4 (World : Type w) {Atom : Type v} (p q r : Atom) :
    (demri9a p q r) ∈ ModalSystem.S4.cslibLogic World Atom := by
  rw [ModalSystem.S4.mem_cslibLogic_iff]
  rintro m ⟨ht, _⟩ w
  dsimp only [demri9a]
  rw [derivation_def, Satisfies.box_iff_forall]
  intro u _
  rw [Satisfies.imp_iff_imp, Satisfies.box_iff_forall]
  intro hprem
  rw [Satisfies.box_iff_forall]
  intro v huv
  rw [Satisfies.imp_iff_imp, Satisfies.box_iff_forall]
  intro hpq
  have hp : Satisfies m v (□(Proposition.atom p)) ∧ Satisfies m v (□(Proposition.atom q)) := by
    have hv := hpq v (ht.refl v)
    rw [Satisfies.and_iff_and] at hv
    exact hv
  have hstep := hprem v huv
  rw [Satisfies.imp_iff_imp] at hstep
  have hqr := hstep hp.1
  rw [Satisfies.box_iff_forall] at hqr
  have hqr' := hqr v (ht.refl v)
  rw [Satisfies.imp_iff_imp] at hqr'
  exact hqr' hp.2

/-! ### Disproof of Literal Satisfiability Equivalence Claim (`main.tex:178`) -/

/-- **Counterexample refuting `main.tex:178`**: literally `main.tex:178` asserts that `φ` is
satisfiable in **S5** iff `◇□φ` is satisfiable in **S4**. The witness `φ = p ∧ ◇(¬p)` is
satisfiable in **S5** on a 2-world universal frame, while `◇□φ` is unsatisfiable in **S4**
(even in **T**). -/
theorem refutes_line178_s5_s4_satisfiability_claim :
    let φ : Unimodal.Proposition Unit := (Proposition.atom ()) ∧ (◇(¬(Proposition.atom ())))
    (∃ (m : Unimodal.Model (Fin 2) Unit) (w : Fin 2),
      ModalSystem.S5.ModelCond m ∧ Satisfies m w φ) ∧
    (∀ {World : Type w} (m : Unimodal.Model World Unit) (w : World),
      ModalSystem.S4.ModelCond m → ¬ Satisfies m w (◇□φ)) := by
  intro φ
  constructor
  · let m : Unimodal.Model (Fin 2) Unit :=
      { toFrame := Frame.ofRelations (fun _ _ _ => True)
        v := fun w _ => w = 1 }
    refine ⟨m, 1, ⟨⟨fun _ => trivial⟩, ⟨fun _ _ _ _ _ => trivial⟩, ⟨fun _ _ => trivial⟩⟩, ?_⟩
    rw [derivation_def, Satisfies.and_iff_and, Satisfies.diamond_iff_exists]
    refine ⟨rfl, 0, trivial, ?_⟩
    rw [Satisfies.not_iff_not]
    change ¬ ((0 : Fin 2) = 1)
    decide
  · intro World m w ⟨ht, _⟩ hsat
    rw [derivation_def, Satisfies.diamond_iff_exists] at hsat
    obtain ⟨u, _, hbu⟩ := hsat
    rw [Satisfies.box_iff_forall] at hbu
    have hu := hbu u (ht.refl u)
    rw [Satisfies.and_iff_and, Satisfies.diamond_iff_exists] at hu
    obtain ⟨_, z, huz, hnz⟩ := hu
    have hz := hbu z huz
    rw [Satisfies.and_iff_and] at hz
    rw [Satisfies.not_iff_not] at hnz
    exact hnz hz.1

/-- Paired sharp repairs of `main.tex:178` from `FiniteModelProperty`. -/
theorem line178_sharp_repairs {Atom : Type v} (φ : Unimodal.Proposition Atom) :
    ((∀ (World : Type v), φ ∈ ModalSystem.S5.cslibLogic World Atom) ↔
      (∀ (World : Type v), (◇□φ) ∈ ModalSystem.S4.cslibLogic World Atom)) ∧
    ((∃ (World : Type v) (m : Unimodal.Model World Atom) (w : World),
      ModalSystem.S5.ModelCond m ∧ Satisfies m w φ) ↔
      (∃ (World : Type v) (m : Unimodal.Model World Atom) (w : World),
        ModalSystem.S4.ModelCond m ∧ Satisfies m w (□◇φ))) :=
  ⟨s5_valid_iff_s4_diamond_box_valid φ, s5_sat_iff_s4_box_diamond_sat φ⟩

/-! ### Section 3, Problem Set 3: Goré–Heinle–Heuerding Formulas, Countermodels, Minimality -/

/-- `M := □◇p → ◇□p` (`main.tex:212`). -/
def ghhM {Atom : Type v} (p : Atom) : Unimodal.Proposition Atom :=
  (□◇(Proposition.atom p)) → (◇□(Proposition.atom p))

/-- `Pt := □(p ∨ ◇p) → ◇(p ∧ □p)` (`main.tex:212`). -/
def ghhPt {Atom : Type v} (p : Atom) : Unimodal.Proposition Atom :=
  (□((Proposition.atom p) ∨ ◇(Proposition.atom p))) →
    (◇((Proposition.atom p) ∧ □(Proposition.atom p)))

/-- `H := (□(p ∨ q) ∧ □(□p ∨ q) ∧ □(p ∨ □q)) → (□p ∨ □q)` (`main.tex:240`). -/
def ghhH {Atom : Type v} (p q : Atom) : Unimodal.Proposition Atom :=
  (□((Proposition.atom p) ∨ (Proposition.atom q))) ∧
    (□((□(Proposition.atom p)) ∨ (Proposition.atom q))) ∧
    (□((Proposition.atom p) ∨ (□(Proposition.atom q)))) →
    ((□(Proposition.atom p)) ∨ (□(Proposition.atom q)))

/-- `H⁺ := (□(□p ∨ q) ∧ □(p ∨ □q)) → (□p ∨ □q)` (`main.tex:241`). -/
def ghhHPlus {Atom : Type v} (p q : Atom) : Unimodal.Proposition Atom :=
  (□((□(Proposition.atom p)) ∨ (Proposition.atom q))) ∧
    (□((Proposition.atom p) ∨ (□(Proposition.atom q)))) →
    ((□(Proposition.atom p)) ∨ (□(Proposition.atom q)))

/-- `L := □((p ∧ □p) → q) ∨ □((q ∧ □q) → p)` (`main.tex:242`). -/
def ghhL {Atom : Type v} (p q : Atom) : Unimodal.Proposition Atom :=
  (□(((Proposition.atom p) ∧ (□(Proposition.atom p))) → (Proposition.atom q))) ∨
    (□(((Proposition.atom q) ∧ (□(Proposition.atom q))) → (Proposition.atom p)))

/-- `L⁺ := □(□p → q) ∨ □(□q → p)` (`main.tex:243`). -/
def ghhLPlus {Atom : Type v} (p q : Atom) : Unimodal.Proposition Atom :=
  (□((□(Proposition.atom p)) → (Proposition.atom q))) ∨
    (□((□(Proposition.atom q)) → (Proposition.atom p)))

/-- `L⁺⁺ := □(□p → □q) ∨ □(□q → □p)` (`main.tex:244`). -/
def ghhLPlusPlus {Atom : Type v} (p q : Atom) : Unimodal.Proposition Atom :=
  (□((□(Proposition.atom p)) → (□(Proposition.atom q)))) ∨
    (□((□(Proposition.atom q)) → (□(Proposition.atom p))))

/-- `Dum := □(□(p → □p) → p) → (◇□p → p)` (`main.tex:245`). -/
def ghhDum {Atom : Type v} (p : Atom) : Unimodal.Proposition Atom :=
  (□((□((Proposition.atom p) → (□(Proposition.atom p)))) → (Proposition.atom p))) →
    ((◇□(Proposition.atom p)) → (Proposition.atom p))

/-- `Dum4 := □(□(p → □p) → p) → (◇□p → (p ∨ □p))` (`main.tex:246`). -/
def ghhDum4 {Atom : Type v} (p : Atom) : Unimodal.Proposition Atom :=
  (□((□((Proposition.atom p) → (□(Proposition.atom p)))) → (Proposition.atom p))) →
    ((◇□(Proposition.atom p)) → ((Proposition.atom p) ∨ (□(Proposition.atom p))))

/-- `Dum2 := □(□(p → □p) → □p) → (◇□p → p)` (`main.tex:252`). -/
def ghhDum2 {Atom : Type v} (p : Atom) : Unimodal.Proposition Atom :=
  (□((□((Proposition.atom p) → (□(Proposition.atom p)))) → (□(Proposition.atom p)))) →
    ((◇□(Proposition.atom p)) → (Proposition.atom p))

/-- **Problem Set 3 (`main.tex:209`)**: `M → Pt` is valid in **K4**. -/
theorem ghh_M_imp_Pt_valid_K4 (World : Type w) {Atom : Type v} (p : Atom) :
    ((ghhM p) → (ghhPt p)) ∈ ModalSystem.Four.cslibLogic World Atom := by
  rw [ModalSystem.Four.mem_cslibLogic_iff]
  intro m htrans w
  rw [derivation_def, Satisfies.imp_iff_imp]
  intro hM
  dsimp only [ghhPt]
  rw [Satisfies.imp_iff_imp, Satisfies.box_iff_forall, Satisfies.diamond_iff_exists]
  intro hPt
  by_cases hdb : ∃ v, m.rel w v ∧ Satisfies m v (□(Proposition.atom p))
  · obtain ⟨v, hwv, hbv⟩ := hdb
    rw [derivation_def, Satisfies.box_iff_forall] at hbv
    by_cases hvp : m.v v p
    · refine ⟨v, hwv, ?_⟩
      rw [Satisfies.and_iff_and, Satisfies.box_iff_forall]
      exact ⟨hvp, hbv⟩
    · have hvp_or := hPt v hwv
      rw [Satisfies.or_iff_or, Satisfies.diamond_iff_exists] at hvp_or
      rcases hvp_or with hvp' | ⟨z, hvz, hzp⟩
      · exact absurd hvp' hvp
      · refine ⟨z, htrans.trans w v z hwv hvz, ?_⟩
        rw [Satisfies.and_iff_and, Satisfies.box_iff_forall]
        exact ⟨hzp, fun y hzy => hbv y (htrans.trans v z y hvz hzy)⟩
  · dsimp only [ghhM] at hM
    rw [Satisfies.imp_iff_imp, Satisfies.box_iff_forall, Satisfies.diamond_iff_exists] at hM
    have hnbd : ¬ ∀ u, m.rel w u → Satisfies m u (◇(Proposition.atom p)) :=
      fun hbd => hdb (hM hbd)
    push Not at hnbd
    obtain ⟨u, hwu, hnu⟩ := hnbd
    rw [derivation_def, Satisfies.diamond_iff_exists] at hnu
    have hup_or := hPt u hwu
    rw [Satisfies.or_iff_or] at hup_or
    rcases hup_or with hup | hdia
    · refine ⟨u, hwu, ?_⟩
      rw [Satisfies.and_iff_and, Satisfies.box_iff_forall]
      refine ⟨hup, fun y huy => ?_⟩
      have hyp_or := hPt y (htrans.trans w u y hwu huy)
      rw [Satisfies.or_iff_or, Satisfies.diamond_iff_exists] at hyp_or
      rcases hyp_or with hyp | ⟨z, hyz, hzp⟩
      · exact False.elim (hnu ⟨y, huy, hyp⟩)
      · exact False.elim (hnu ⟨z, htrans.trans u y z huy hyz, hzp⟩)
    · rw [Satisfies.diamond_iff_exists] at hdia
      exact False.elim (hnu hdia)

/-! #### Countermodels and Exact Minimality for Table `main.tex:220-236` -/

/-- Countermodel of size 2 for `M → Pt` and proof of minimality (no 1-world K-countermodel). -/
theorem table_M_imp_Pt_min_countermodel {Atom : Type v} (p : Atom) :
    (∃ (m : Unimodal.Model (Fin 2) Atom) (w : Fin 2), ¬ Satisfies m w ((ghhM p) → (ghhPt p))) ∧
    (∀ (m : Unimodal.Model (Fin 1) Atom) (w : Fin 1), Satisfies m w ((ghhM p) → (ghhPt p))) := by
  constructor
  · let m : Unimodal.Model (Fin 2) Atom :=
      { toFrame := Frame.ofRelations (fun _ i j => i ≠ j)
        v := fun w _ => w = 1 }
    refine ⟨m, 0, ?_⟩
    intro hsat
    rw [derivation_def, Satisfies.imp_iff_imp] at hsat
    have hM : Satisfies m (0 : Fin 2) (ghhM p) := by
      dsimp only [ghhM]
      rw [derivation_def, Satisfies.imp_iff_imp, Satisfies.box_iff_forall]
      intro hbd
      have h1 := hbd 1 (show (0 : Fin 2) ≠ 1 by decide)
      rw [Satisfies.diamond_iff_exists] at h1
      obtain ⟨z, h1z, hzp⟩ := h1
      change (1 : Fin 2) ≠ z at h1z
      fin_cases z
      · change (0 : Fin 2) = 1 at hzp
        exact absurd hzp (by decide)
      · exact absurd h1z (by decide)
    have hPt := hsat hM
    dsimp only [ghhPt] at hPt
    rw [Satisfies.imp_iff_imp, Satisfies.box_iff_forall] at hPt
    have hprem : ∀ v : Fin 2, m.rel 0 v →
        Satisfies m v ((Proposition.atom p) ∨ ◇(Proposition.atom p)) := by
      intro v h0v
      change (0 : Fin 2) ≠ v at h0v
      rw [derivation_def, Satisfies.or_iff_or]
      fin_cases v
      · exact absurd h0v (by decide)
      · exact Or.inl rfl
    have hdia := hPt hprem
    rw [Satisfies.diamond_iff_exists] at hdia
    obtain ⟨v, h0v, hv⟩ := hdia
    change (0 : Fin 2) ≠ v at h0v
    rw [Satisfies.and_iff_and, Satisfies.box_iff_forall] at hv
    fin_cases v
    · exact absurd h0v (by decide)
    · have h0 := hv.2 0 (show (1 : Fin 2) ≠ 0 by decide)
      change (0 : Fin 2) = 1 at h0
      exact absurd h0 (by decide)
  · intro m w
    rw [derivation_def, Satisfies.imp_iff_imp]
    intro hM
    dsimp only [ghhPt]
    rw [Satisfies.imp_iff_imp, Satisfies.box_iff_forall, Satisfies.diamond_iff_exists]
    intro hPt
    by_cases hw : m.rel w w
    · have hptw := hPt w hw
      rw [Satisfies.or_iff_or, Satisfies.diamond_iff_exists] at hptw
      rcases hptw with hp | ⟨z, _, hzp⟩
      · refine ⟨w, hw, ?_⟩
        rw [Satisfies.and_iff_and, Satisfies.box_iff_forall]
        exact ⟨hp, fun z _ => Subsingleton.elim w z ▸ hp⟩
      · refine ⟨w, hw, ?_⟩
        rw [Satisfies.and_iff_and, Satisfies.box_iff_forall]
        exact ⟨Subsingleton.elim z w ▸ hzp, fun y _ => Subsingleton.elim z y ▸ hzp⟩
    · dsimp only [ghhM] at hM
      rw [Satisfies.imp_iff_imp, Satisfies.box_iff_forall, Satisfies.diamond_iff_exists] at hM
      have hbd : ∀ u, m.rel w u → Satisfies m u (◇(Proposition.atom p)) := fun u hwu =>
        absurd (Subsingleton.elim u w ▸ hwu) hw
      obtain ⟨u, hwu, _⟩ := hM hbd
      exact absurd (Subsingleton.elim u w ▸ hwu) hw

/-- Countermodel of size 3 for `H → L` and proof of minimality (no 1- or 2-world
K-countermodel). -/
theorem table_H_imp_L_min_countermodel {Atom : Type v} {p q : Atom} (hpq : p ≠ q) :
    (∃ (m : Unimodal.Model (Fin 3) Atom) (w : Fin 3), ¬ Satisfies m w ((ghhH p q) → (ghhL p q))) ∧
    (∀ (n : ℕ), 0 < n → n < 3 → ∀ (m : Unimodal.Model (Fin n) Atom) (w : Fin n),
      Satisfies m w ((ghhH p q) → (ghhL p q))) := by
  constructor
  · let m : Unimodal.Model (Fin 3) Atom :=
      { toFrame := Frame.ofRelations (fun _ i j => i = 0)
        v := fun w a => (w = 1 ∧ a = p) ∨ (w = 2 ∧ a = q) }
    refine ⟨m, 0, ?_⟩
    intro hsat
    rw [derivation_def, Satisfies.imp_iff_imp] at hsat
    have hH : Satisfies m (0 : Fin 3) (ghhH p q) := by
      dsimp only [ghhH]
      rw [derivation_def, Satisfies.imp_iff_imp, Satisfies.and_iff_and, Satisfies.and_iff_and]
      rintro ⟨h1, _, _⟩
      rw [Satisfies.box_iff_forall] at h1
      have h0 := h1 0 rfl
      rw [Satisfies.or_iff_or] at h0
      rcases h0 with h0p | h0q
      · simp [m] at h0p
      · simp [m] at h0q
    have hL := hsat hH
    dsimp only [ghhL] at hL
    rw [Satisfies.or_iff_or] at hL
    rcases hL with hL1 | hL2
    · rw [Satisfies.box_iff_forall] at hL1
      have h1 := hL1 1 rfl
      rw [Satisfies.imp_iff_imp, Satisfies.and_iff_and] at h1
      have hp1 : Satisfies m (1 : Fin 3) (Proposition.atom p) ∧
          Satisfies m (1 : Fin 3) (□(Proposition.atom p)) :=
        ⟨Or.inl ⟨rfl, rfl⟩, by
          rw [derivation_def, Satisfies.box_iff_forall]
          intro z h1z
          change (1 : Fin 3) = 0 at h1z
          exact absurd h1z (by decide)⟩
      have hq1 := h1 hp1
      change ((1 : Fin 3) = 1 ∧ q = p) ∨ ((1 : Fin 3) = 2 ∧ q = q) at hq1
      rcases hq1 with ⟨_, hqp⟩ | ⟨h12, _⟩
      · exact hpq hqp.symm
      · exact absurd h12 (by decide)
    · rw [Satisfies.box_iff_forall] at hL2
      have h2 := hL2 2 rfl
      rw [Satisfies.imp_iff_imp, Satisfies.and_iff_and] at h2
      have hq2 : Satisfies m (2 : Fin 3) (Proposition.atom q) ∧
          Satisfies m (2 : Fin 3) (□(Proposition.atom q)) :=
        ⟨Or.inr ⟨rfl, rfl⟩, by
          rw [derivation_def, Satisfies.box_iff_forall]
          intro z h2z
          change (2 : Fin 3) = 0 at h2z
          exact absurd h2z (by decide)⟩
      have hp2 := h2 hq2
      change ((2 : Fin 3) = 1 ∧ p = p) ∨ ((2 : Fin 3) = 2 ∧ p = q) at hp2
      rcases hp2 with ⟨h21, _⟩ | ⟨_, hpq'⟩
      · exact absurd h21 (by decide)
      · exact hpq hpq'
  · intro n hn hlt m w
    rw [derivation_def, Satisfies.imp_iff_imp]
    intro hH
    by_contra hnL
    dsimp only [ghhL] at hnL
    rw [Satisfies.or_iff_or] at hnL
    push Not at hnL
    obtain ⟨hnL1, hnL2⟩ := hnL
    rw [Satisfies.box_iff_forall] at hnL1 hnL2
    push Not at hnL1 hnL2
    obtain ⟨u, hwu, hnu⟩ := hnL1
    obtain ⟨v, hwv, hnv⟩ := hnL2
    rw [Satisfies.imp_iff_imp, Satisfies.and_iff_and] at hnu hnv
    push Not at hnu hnv
    rcases hnu with ⟨⟨hpu, hbu⟩, hnq⟩
    rcases hnv with ⟨⟨hqv, hbv⟩, hnp⟩
    have huv : u ≠ v := fun heq => hnp (heq ▸ hpu)
    have hcover : ∀ z : Fin n, z = u ∨ z = v := by
      intro z
      by_cases hzu : z = u
      · exact Or.inl hzu
      · by_cases hzv : z = v
        · exact Or.inr hzv
        · have : Fintype.card (Fin n) ≥ 3 := by
            have hsub : ({z, u, v} : Finset (Fin n)).card ≤ Fintype.card (Fin n) :=
              Finset.card_le_univ _
            have h3 : ({z, u, v} : Finset (Fin n)).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair huv]
              simp [hzu, hzv]
            omega
          simp at this
          omega
    dsimp only [ghhH] at hH
    rw [Satisfies.imp_iff_imp] at hH
    have hH_ant : Satisfies m w
        ((□((Proposition.atom p) ∨ (Proposition.atom q))) ∧
          (□((□(Proposition.atom p)) ∨ (Proposition.atom q))) ∧
          (□((Proposition.atom p) ∨ (□(Proposition.atom q))))) := by
      rw [derivation_def, Satisfies.and_iff_and, Satisfies.and_iff_and]
      refine ⟨?_, ?_, ?_⟩
      · rw [Satisfies.box_iff_forall]
        intro z _
        rw [Satisfies.or_iff_or]
        rcases hcover z with rfl | rfl
        · exact Or.inl hpu
        · exact Or.inr hqv
      · rw [Satisfies.box_iff_forall]
        intro z _
        rw [Satisfies.or_iff_or]
        rcases hcover z with rfl | rfl
        · exact Or.inl hbu
        · exact Or.inr hqv
      · rw [Satisfies.box_iff_forall]
        intro z _
        rw [Satisfies.or_iff_or]
        rcases hcover z with rfl | rfl
        · exact Or.inl hpu
        · exact Or.inr hbv
    have hcon := hH hH_ant
    rw [Satisfies.or_iff_or, Satisfies.box_iff_forall, Satisfies.box_iff_forall] at hcon
    rcases hcon with hbp | hbq
    · exact hnp (hbp v hwv)
    · exact hnq (hbq u hwu)

private theorem ghh_LPlus_no_fin1 {Atom : Type v} (p q : Atom)
    (m : Unimodal.Model (Fin 1) Atom) (w : Fin 1) :
    Satisfies m w (ghhLPlus p q) := by
  by_contra hnot
  dsimp only [ghhLPlus] at hnot
  rw [derivation_def, Satisfies.or_iff_or] at hnot
  push Not at hnot
  obtain ⟨hn1, hn2⟩ := hnot
  rw [Satisfies.box_iff_forall] at hn1 hn2
  push Not at hn1 hn2
  obtain ⟨u, hwu, hnu⟩ := hn1
  obtain ⟨v, hwv, hnv⟩ := hn2
  rw [Satisfies.imp_iff_imp, Satisfies.box_iff_forall] at hnu hnv
  push Not at hnu hnv
  have huv : m.rel u v := Subsingleton.elim w u ▸ hwv
  exact hnv.2 (hnu.1 v huv)

private def fin2Countermodel {Atom : Type v} : Unimodal.Model (Fin 2) Atom where
  toFrame := Frame.ofRelations (fun _ i _ => i = 0)
  v := fun _ _ => False

private theorem fin2Countermodel_not_LPlus {Atom : Type v} (p q : Atom) :
    ¬ Satisfies (fin2Countermodel : Unimodal.Model (Fin 2) Atom) 0 (ghhLPlus p q) := by
  intro hL
  dsimp only [ghhLPlus] at hL
  rw [derivation_def, Satisfies.or_iff_or] at hL
  rcases hL with h1 | h2
  · rw [Satisfies.box_iff_forall] at h1
    have h1' := h1 1 rfl
    rw [Satisfies.imp_iff_imp, Satisfies.box_iff_forall] at h1'
    exact h1' (fun z h1z => by change (1 : Fin 2) = 0 at h1z; exact absurd h1z (by decide))
  · rw [Satisfies.box_iff_forall] at h2
    have h2' := h2 1 rfl
    rw [Satisfies.imp_iff_imp, Satisfies.box_iff_forall] at h2'
    exact h2' (fun z h1z => by change (1 : Fin 2) = 0 at h1z; exact absurd h1z (by decide))

/-- Countermodel of size 2 for `H⁺ → L⁺`, `L → L⁺`, `L⁺⁺ → L⁺` and exact size-1 minimality
for all three (`main.tex:230-232`). -/
theorem table_HPlus_L_LPP_imp_LPlus_min_countermodels {Atom : Type v} (p q : Atom) :
    (∃ (m : Unimodal.Model (Fin 2) Atom) (w : Fin 2),
      ¬ Satisfies m w ((ghhHPlus p q) → (ghhLPlus p q)) ∧
      ¬ Satisfies m w ((ghhL p q) → (ghhLPlus p q)) ∧
      ¬ Satisfies m w ((ghhLPlusPlus p q) → (ghhLPlus p q))) ∧
    (∀ (m : Unimodal.Model (Fin 1) Atom) (w : Fin 1),
      Satisfies m w ((ghhHPlus p q) → (ghhLPlus p q)) ∧
      Satisfies m w ((ghhL p q) → (ghhLPlus p q)) ∧
      Satisfies m w ((ghhLPlusPlus p q) → (ghhLPlus p q))) := by
  constructor
  · refine ⟨fin2Countermodel, 0, ?_, ?_, ?_⟩
    · intro hsat
      rw [derivation_def, Satisfies.imp_iff_imp] at hsat
      apply fin2Countermodel_not_LPlus p q
      apply hsat
      dsimp only [ghhHPlus]
      rw [Satisfies.imp_iff_imp, Satisfies.and_iff_and]
      rintro ⟨h1, _⟩
      rw [Satisfies.box_iff_forall] at h1
      have h0 := h1 0 rfl
      rw [Satisfies.or_iff_or] at h0
      rw [Satisfies.or_iff_or]
      rcases h0 with hbp | hq
      · exact Or.inl hbp
      · exact False.elim hq
    · intro hsat
      rw [derivation_def, Satisfies.imp_iff_imp] at hsat
      apply fin2Countermodel_not_LPlus p q
      apply hsat
      dsimp only [ghhL]
      rw [Satisfies.or_iff_or]
      refine Or.inl ?_
      rw [Satisfies.box_iff_forall]
      intro z _
      rw [Satisfies.imp_iff_imp, Satisfies.and_iff_and]
      intro h; exact False.elim h.1
    · intro hsat
      rw [derivation_def, Satisfies.imp_iff_imp] at hsat
      apply fin2Countermodel_not_LPlus p q
      apply hsat
      dsimp only [ghhLPlusPlus]
      rw [Satisfies.or_iff_or]
      refine Or.inl ?_
      rw [Satisfies.box_iff_forall]
      intro z _
      rw [Satisfies.imp_iff_imp, Satisfies.box_iff_forall, Satisfies.box_iff_forall]
      fin_cases z
      · intro hbp; exact False.elim (hbp 0 rfl)
      · intro _ y h1y
        change (1 : Fin 2) = 0 at h1y
        exact absurd h1y (by decide)
  · intro m w
    have hL := ghh_LPlus_no_fin1 p q m w
    refine ⟨?_, ?_, ?_⟩ <;> (rw [derivation_def, Satisfies.imp_iff_imp]; exact fun _ => hL)

/-- Countermodel of size 2 for `Dum4 → Dum` and proof of minimality (`main.tex:233`). -/
theorem table_Dum4_imp_Dum_min_countermodel {Atom : Type v} (p : Atom) :
    (∃ (m : Unimodal.Model (Fin 2) Atom) (w : Fin 2),
      ¬ Satisfies m w ((ghhDum4 p) → (ghhDum p))) ∧
    (∀ (m : Unimodal.Model (Fin 1) Atom) (w : Fin 1),
      Satisfies m w ((ghhDum4 p) → (ghhDum p))) := by
  constructor
  · let m : Unimodal.Model (Fin 2) Atom :=
      { toFrame := Frame.ofRelations (fun _ i j => i = 0 ∧ j = 1)
        v := fun w _ => w = 1 }
    refine ⟨m, 0, ?_⟩
    intro hsat
    rw [derivation_def, Satisfies.imp_iff_imp] at hsat
    have hDum4 : Satisfies m (0 : Fin 2) (ghhDum4 p) := by
      dsimp only [ghhDum4]
      rw [derivation_def, Satisfies.imp_iff_imp]
      intro _
      rw [Satisfies.imp_iff_imp]
      intro _
      rw [Satisfies.or_iff_or]
      refine Or.inr ?_
      rw [Satisfies.box_iff_forall]
      intro z h0z
      change (0 : Fin 2) = 0 ∧ z = 1 at h0z
      exact h0z.2
    have hDum := hsat hDum4
    dsimp only [ghhDum] at hDum
    rw [Satisfies.imp_iff_imp] at hDum
    have hprem : Satisfies m (0 : Fin 2)
        (□((□((Proposition.atom p) → (□(Proposition.atom p)))) → (Proposition.atom p))) := by
      rw [derivation_def, Satisfies.box_iff_forall]
      intro z h0z
      change (0 : Fin 2) = 0 ∧ z = 1 at h0z
      rw [Satisfies.imp_iff_imp]
      intro _; exact h0z.2
    have hcon := hDum hprem
    rw [Satisfies.imp_iff_imp] at hcon
    have hdb : Satisfies m (0 : Fin 2) (◇□(Proposition.atom p)) := by
      rw [derivation_def, Satisfies.diamond_iff_exists]
      refine ⟨1, ⟨rfl, rfl⟩, ?_⟩
      rw [Satisfies.box_iff_forall]
      intro z h1z
      change (1 : Fin 2) = 0 ∧ z = 1 at h1z
      exact absurd h1z.1 (by decide)
    have hp0 := hcon hdb
    change (0 : Fin 2) = 1 at hp0
    exact absurd hp0 (by decide)
  · intro m w
    rw [derivation_def, Satisfies.imp_iff_imp]
    intro _
    dsimp only [ghhDum]
    rw [Satisfies.imp_iff_imp]
    intro _
    rw [Satisfies.imp_iff_imp, Satisfies.diamond_iff_exists]
    rintro ⟨u, hwu, hbu⟩
    rw [Satisfies.box_iff_forall] at hbu
    have huu : m.rel u u := Subsingleton.elim w u ▸ hwu
    exact Subsingleton.elim w u ▸ hbu u huu

/-- **Problem Set 3 (`main.tex:254-255`)**: `Dum2 → Dum` is valid in **KT**. -/
theorem ghh_Dum2_imp_Dum_valid_KT (World : Type w) {Atom : Type v} (p : Atom) :
    ((ghhDum2 p) → (ghhDum p)) ∈ ModalSystem.T.cslibLogic World Atom := by
  rw [ModalSystem.T.mem_cslibLogic_iff]
  intro m ht w
  rw [derivation_def, Satisfies.imp_iff_imp]
  intro hDum2
  dsimp only [ghhDum2] at hDum2
  dsimp only [ghhDum]
  rw [Satisfies.imp_iff_imp] at hDum2 ⊢
  intro hDum_ant
  apply hDum2
  rw [Satisfies.box_iff_forall] at hDum_ant ⊢
  intro v hwv
  have hv := hDum_ant v hwv
  rw [Satisfies.imp_iff_imp] at hv ⊢
  intro hb_imp
  have hpv : Satisfies m v (Proposition.atom p) := hv hb_imp
  rw [Satisfies.box_iff_forall] at hb_imp
  have himp := hb_imp v (ht.refl v)
  rw [Satisfies.imp_iff_imp] at himp
  exact himp hpv

/-- **Problem Set 3 (`main.tex:255`)**: `□Dum2 → Dum` is valid in **KT**. -/
theorem ghh_box_Dum2_imp_Dum_valid_KT (World : Type w) {Atom : Type v} (p : Atom) :
    ((□(ghhDum2 p)) → (ghhDum p)) ∈ ModalSystem.T.cslibLogic World Atom := by
  rw [ModalSystem.T.mem_cslibLogic_iff]
  intro m ht w
  rw [derivation_def, Satisfies.imp_iff_imp]
  intro hbox
  rw [Satisfies.box_iff_forall] at hbox
  have hDum2 : Satisfies m w (ghhDum2 p) := hbox w (ht.refl w)
  have hKT := (ModalSystem.T.mem_cslibLogic_iff _).mp (ghh_Dum2_imp_Dum_valid_KT World p) m ht w
  rw [derivation_def, Satisfies.imp_iff_imp] at hKT
  exact hKT hDum2

/-- **Problem Set 3 (`main.tex:250`)**: `φ₁ ∧ φ₂ ∧ □Dum2 → Dum` is valid in **K**, where
`φ₁ := □Dum2 → Dum2` is an instance of `T` and `φ₂ := □(□(p → □p) → (p → □p))` is an instance
of `□T`. -/
theorem ghh_K_modalised_Dum2_imp_Dum (World : Type w) {Atom : Type v} (p : Atom) :
    let φ₁ : Unimodal.Proposition Atom := (□(ghhDum2 p)) → (ghhDum2 p)
    let φ₂ : Unimodal.Proposition Atom :=
      □((□((Proposition.atom p) → (□(Proposition.atom p)))) →
        ((Proposition.atom p) → (□(Proposition.atom p))))
    (φ₁ ∧ φ₂ ∧ (□(ghhDum2 p)) → (ghhDum p)) ∈ ModalSystem.K.cslibLogic World Atom := by
  intro φ₁ φ₂
  rw [ModalSystem.K.mem_cslibLogic_iff]
  intro m _ w
  rw [derivation_def, Satisfies.imp_iff_imp, Satisfies.and_iff_and, Satisfies.and_iff_and]
  rintro ⟨h1, h2, hbox⟩
  rw [Satisfies.imp_iff_imp] at h1
  have hDum2 := h1 hbox
  dsimp only [ghhDum2] at hDum2
  dsimp only [ghhDum]
  rw [Satisfies.imp_iff_imp] at hDum2 ⊢
  intro hDum_ant
  apply hDum2
  rw [Satisfies.box_iff_forall] at hDum_ant h2 ⊢
  intro v hwv
  have hv1 := hDum_ant v hwv
  have hv2 := h2 v hwv
  rw [Satisfies.imp_iff_imp] at hv1 hv2 ⊢
  intro hbox_imp
  have hpv := hv1 hbox_imp
  have himp := hv2 hbox_imp
  rw [Satisfies.imp_iff_imp] at himp
  exact himp hpv

/-! ### Section 5: Axiom `4` Exact 2-World Countermodel and Minimality -/

/-- **Section 5 (`main.tex:290-301`)**: Axiom `4` (`□p → □□p`) fails in the exact 2-world model
from the Section 5 table (`w₀, w₁`, `R = {(w₀, w₁), (w₁, w₀)}`, `p(w₀) = False`, `p(w₁) = True`),
and has no 1-world **K**-countermodel. -/
theorem axiom4_min_two_world_countermodel {Atom : Type v} (p : Atom) :
    (let m : Unimodal.Model (Fin 2) Atom :=
      { toFrame := Frame.ofRelations (fun _ i j => i ≠ j)
        v := fun w _ => w = 1 }
    ¬ Satisfies m 0 ((□(Proposition.atom p)) → (□□(Proposition.atom p)))) ∧
    (∀ (m : Unimodal.Model (Fin 1) Atom) (w : Fin 1),
      Satisfies m w ((□(Proposition.atom p)) → (□□(Proposition.atom p)))) := by
  constructor
  · dsimp only
    intro hsat
    rw [derivation_def, Satisfies.imp_iff_imp, Satisfies.box_iff_forall] at hsat
    have hp : ∀ v : Fin 2, (0 : Fin 2) ≠ v → (v = 1) := by decide
    have hbb := hsat hp
    rw [Satisfies.box_iff_forall] at hbb
    have h1 := hbb 1 (show (0 : Fin 2) ≠ 1 by decide)
    rw [Satisfies.box_iff_forall] at h1
    have h0 := h1 0 (show (1 : Fin 2) ≠ 0 by decide)
    change (0 : Fin 2) = 1 at h0
    exact absurd h0 (by decide)
  · intro m w
    rw [derivation_def, Satisfies.imp_iff_imp, Satisfies.box_iff_forall, Satisfies.box_iff_forall]
    intro hbox u _
    rw [Satisfies.box_iff_forall]
    intro v hwv
    exact hbox v (Subsingleton.elim u w ▸ hwv)

end Papers.arxiv_2112_14605
