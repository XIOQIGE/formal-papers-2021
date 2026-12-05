module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuma Imamura, Shuya Matsumoto, Shin
   Quawai, "Hypersequent Calculi for Intermediate Predicate Logics", arXiv:2109.09591v1,
   https://arxiv.org/abs/2109.09591. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Intuitionistic.Hypersequent

/-!
# Propositional Hypersequent Calculi (`HLK`, `HLJ`, `HLJ'`, Communication, and Splitting)

Formalization of the propositional hypersequent calculi, splitting systems `HLJ' + (rs)` and
`HLJ' + (ls)`, soundness/completeness theorems, strong soundness vs. communication/splitting
counterexamples, and Table 1 rule discrepancy witnesses from Sections 1, 2, and 3 of
*Hypersequent Calculi for Intermediate Predicate Logics* (`arXiv:2109.09591v1`).

## Main declarations

- `Papers.arxiv_2109_09591.fact_1_1_hlk`, `Papers.arxiv_2109_09591.fact_1_2_hlj`,
  `Papers.arxiv_2109_09591.fact_1_3_hlj_com`: Section 1 soundness/completeness of `HLK`,
  `HLJ`/`HLJ'`, and `+(com)` (`CL`, `INT`, `GD`) and derivation of `LIN` in `HLJ + (com)`.
- `Papers.arxiv_2109_09591.PropSplitRules`, `Papers.arxiv_2109_09591.hlj'RsRules`,
  `Papers.arxiv_2109_09591.hlj'LsRules`, `Papers.arxiv_2109_09591.PropSplitDeriv`,
  `Papers.arxiv_2109_09591.PropSplitProves`, `Papers.arxiv_2109_09591.PropSplitDeriv.mono`,
  `Papers.arxiv_2109_09591.PropSplitProves.mono`,
  `Papers.arxiv_2109_09591.PropHyperRules.toSplit`,
  `Papers.arxiv_2109_09591.PropHyperDeriv.toSplit`: Section 2 splitting calculi
  `HLJ' + (rs)` and `HLJ' + (ls)`, monotonicity, and embeddings from `PropHyperDeriv`.
- `Papers.arxiv_2109_09591.hlj'RsSwap`, `Papers.arxiv_2109_09591.hlj'RsDummett`,
  `Papers.arxiv_2109_09591.thm_2_1_prop_rs`, `Papers.arxiv_2109_09591.cor_2_2_prop_rs`,
  `Papers.arxiv_2109_09591.PropSplitDeriv.eval_eq_top`,
  `Papers.arxiv_2109_09591.thm_2_3_prop_rs`: `LIN` derivation, completeness, and `GD` /
  upward-linear Kripke soundness for `HLJ' + (rs)`.
- `Papers.arxiv_2109_09591.hlj'LsGdm`, `Papers.arxiv_2109_09591.thm_2_4_prop_ls`,
  `Papers.arxiv_2109_09591.hlj'LsSwap`, `Papers.arxiv_2109_09591.hlj'LsDummett`,
  `Papers.arxiv_2109_09591.cor_2_5_prop_ls`, `Papers.arxiv_2109_09591.thm_2_6_prop_ls`:
  cut-free `GDM` derivation, `LIN` derivation, completeness, and soundness for `HLJ' + (ls)`.
- `Papers.arxiv_2109_09591.rem_3_5_prop_strong_soundness`,
  `Papers.arxiv_2109_09591.rem_3_5_prop_not_strong_sound`: Remark 3.5 strong soundness for
  `HLK`, `HLJ`, `HLJ'` vs. counterexamples for `+(com)`, `+(rs)`, `+(ls)`.
- `Papers.arxiv_2109_09591.errata_ieL_literal_unsound`,
  `Papers.arxiv_2109_09591.errata_andL_literal_unsound`: Table 1 literal-rule counterexamples.

## Source correspondence

- `proc.tex` (`arXiv:2109.09591v1`):
  - Section 1 (``): Facts 1.1–1.3 (`fact_1_1_hlk`, `fact_1_2_hlj`,
    `fact_1_3_hlj_com`).
  - Section 2 (``): `(rs)` and `(ls)` calculi, Theorems 2.1(1), 2.3(1), 2.4,
    2.6(1), Corollaries 2.2(1), 2.5(1).
  - Section 3 (``): Remark 3.5 (`rem_3_5_prop_strong_soundness`,
    `rem_3_5_prop_not_strong_sound`).

## Formalization Notes

In Table 1 (`proc.tex` lines 184 and 196, `arXiv:2109.09591v1`), `(ie-L)` prints
`Γ₁, ψ, ψ, Γ₂ ⇒ Δ | G` instead of `Γ₁, ψ, φ, Γ₂ ⇒ Δ | G` (`errata_ieL_literal_unsound`), and
`(∧ᵢ-L)` omits `Γ` in `φ₁ ∧ φ₂ ⇒ Δ | G` (`errata_andL_literal_unsound`). Both use standard rules
in `PaperLib.Logic.Intuitionistic.Hypersequent`; see `README.md#formalization-notes`.
-/

public section

universe u

namespace Papers.arxiv_2109_09591

open IntFormula

/-! ### 1. Section 1 Propositional Facts (`HLK`, `HLJ`, `HLJ'`, and Communication) -/

section Section1Facts
variable {P : Type u}

/-- **Fact 1.1** (`arXiv:2109.09591v1`, Section 1): Soundness and completeness of `HLK` with
respect to classical propositional logic `CL` (deductively and in `Bool`). -/
theorem fact_1_1_hlk :
    (∀ G : Hypersequent P, PropHyperProves hlkRules G →
      ClassicIntProvable (∅ : Set (IntFormula P)) G.toFormula ∧ HeytingValid Bool G.toFormula) ∧
    (∀ φ : IntFormula P,
      (ClassicIntProvable (∅ : Set (IntFormula P)) φ ∨ HeytingValid Bool φ) →
      PropHyperProves hlkRules [([], [φ])]) :=
  ⟨fun _ h ↦ ⟨hlk_sound h, hlk_sound_bool h⟩, fun _ h ↦ h.elim hlk_complete hlk_complete_bool⟩

/-- **Fact 1.2** (`arXiv:2109.09591v1`, Section 1): Soundness and completeness of `HLJ` and `HLJ'`
with respect to intuitionistic propositional logic `INT`. -/
theorem fact_1_2_hlj :
    (∀ G : Hypersequent P, PropHyperProves hljRules G →
      IntProvable (∅ : Set (IntFormula P)) G.toFormula) ∧
    (∀ G : Hypersequent P, PropHyperProves hlj'Rules G →
      IntProvable (∅ : Set (IntFormula P)) G.toFormula) ∧
    (∀ φ : IntFormula P, IntProvable (∅ : Set (IntFormula P)) φ →
      PropHyperProves hljRules [([], [φ])] ∧ PropHyperProves hlj'Rules [([], [φ])]) :=
  ⟨fun _ h ↦ hlj_sound h, fun _ h ↦ hlj'_sound h, fun _ h ↦ ⟨hlj_complete h, hlj'_complete h⟩⟩

/-- **Fact 1.3** (`arXiv:2109.09591v1`, Section 1, ``):
`HLJ + (com)` proves `LIN`, and `HLJ + (com)` / `HLJ' + (com)` are sound and complete for `GD`. -/
theorem fact_1_3_hlj_com :
    (∀ φ ψ : IntFormula P, PropHyperProves hljComRules [([], [IntFormula.dummett φ ψ])]) ∧
    (∀ G : Hypersequent P, PropHyperProves hljComRules G →
      GDProvable (∅ : Set (IntFormula P)) G.toFormula) ∧
    (∀ G : Hypersequent P, PropHyperProves hlj'ComRules G →
      GDProvable (∅ : Set (IntFormula P)) G.toFormula) ∧
    (∀ φ : IntFormula P, GDProvable (∅ : Set (IntFormula P)) φ →
      PropHyperProves hljComRules [([], [φ])] ∧ PropHyperProves hlj'ComRules [([], [φ])]) :=
  ⟨fun φ ψ ↦ ⟨hljComDummett φ ψ⟩, fun _ h ↦ hljCom_sound h, fun _ h ↦ hlj'Com_sound h,
   fun _ h ↦ ⟨hljCom_complete h, hlj'Com_complete h⟩⟩

end Section1Facts

/-! ### 2. Section 2 Splitting Hypersequent Calculi (`HLJ' + (rs)` and `HLJ' + (ls)`) -/

section SplitCalculi

/-- Configuration flags selecting a propositional hypersequent calculus subsystem with splitting
rules `(rs)` and `(ls)`. -/
@[ext]
structure PropSplitRules where
  /-- Restrict sequents to single-conclusion (`Δ.length ≤ 1`). -/
  singleConclusion : Bool
  /-- Restrict `(→-R)` to empty side succedent (`Δ = []`). -/
  restrictedImpR : Bool
  /-- Enable Avron's communication rule `(com)`. -/
  allowCom : Bool := false
  /-- Enable the right split rule `(rs)`. -/
  allowRs : Bool := false
  /-- Enable the left split rule `(ls)`. -/
  allowLs : Bool := false
  deriving DecidableEq

namespace PropSplitRules

/-- Subsystem ordering on `PropSplitRules`: `r₁ ≤ r₂` iff every rule available in `r₁` is
available in `r₂`. -/
instance instLE : LE PropSplitRules where
  le r₁ r₂ := (r₂.singleConclusion = true → r₁.singleConclusion = true) ∧
    (r₂.restrictedImpR = true → r₁.restrictedImpR = true) ∧
    (r₁.allowCom = true → r₂.allowCom = true) ∧
    (r₁.allowRs = true → r₂.allowRs = true) ∧ (r₁.allowLs = true → r₂.allowLs = true)

@[simp, grind =] lemma le_iff {r₁ r₂ : PropSplitRules} : r₁ ≤ r₂ ↔
    (r₂.singleConclusion = true → r₁.singleConclusion = true) ∧
    (r₂.restrictedImpR = true → r₁.restrictedImpR = true) ∧
    (r₁.allowCom = true → r₂.allowCom = true) ∧ (r₁.allowRs = true → r₂.allowRs = true) ∧
    (r₁.allowLs = true → r₂.allowLs = true) := Iff.rfl

/-- Partial order instance on `PropSplitRules`. -/
instance instPartialOrder : PartialOrder PropSplitRules where
  le_refl _ := ⟨id, id, id, id, id⟩
  le_trans _ _ _ a b := ⟨fun h ↦ a.1 (b.1 h), fun h ↦ a.2.1 (b.2.1 h), fun h ↦ b.2.2.1 (a.2.2.1 h),
    fun h ↦ b.2.2.2.1 (a.2.2.2.1 h), fun h ↦ b.2.2.2.2 (a.2.2.2.2 h)⟩
  le_antisymm _ _ a b := by
    ext <;> apply Bool.eq_iff_iff.mpr
    exacts [⟨b.1, a.1⟩, ⟨b.2.1, a.2.1⟩, ⟨a.2.2.1, b.2.2.1⟩,
      ⟨a.2.2.2.1, b.2.2.2.1⟩, ⟨a.2.2.2.2, b.2.2.2.2⟩]

end PropSplitRules

/-- `HLJ' + (rs)`: multi-conclusion sequents, restricted `(→-R')`, and right splitting `(rs)`. -/
def hlj'RsRules : PropSplitRules := ⟨false, true, false, true, false⟩
lemma hlj'RsRules_def : hlj'RsRules = ⟨false, true, false, true, false⟩ := by rfl

/-- `HLJ' + (ls)`: multi-conclusion sequents, restricted `(→-R')`, and left splitting `(ls)`. -/
def hlj'LsRules : PropSplitRules := ⟨false, true, false, false, true⟩
lemma hlj'LsRules_def : hlj'LsRules = ⟨false, true, false, false, true⟩ := by rfl

/-- Embeds a `PropHyperRules` configuration into `PropSplitRules` with `(rs)` and `(ls)`
disabled. -/
def PropHyperRules.toSplit (r : PropHyperRules) : PropSplitRules :=
  ⟨r.singleConclusion, r.restrictedImpR, r.allowCom, false, false⟩
lemma PropHyperRules.toSplit_def (r : PropHyperRules) : PropHyperRules.toSplit r =
    ⟨r.singleConclusion, r.restrictedImpR, r.allowCom, false, false⟩ := by rfl

variable {P : Type u}

/-- Derivation trees in propositional hypersequent calculi parameterized by `r : PropSplitRules`
(Table 1 rules together with `(com)`, `(rs)`, and `(ls)`). -/
inductive PropSplitDeriv (r : PropSplitRules) : Hypersequent P → Type u where
  /-- Identity axiom `φ ⇒ φ`. -/
  | id (φ : IntFormula P) : PropSplitDeriv r [([φ], [φ])]
  /-- Falsum axiom `⊥ ⇒ φ`. -/
  | bot (φ : IntFormula P) : PropSplitDeriv r [([.bot], [φ])]
  /-- External weakening `(ew)`. -/
  | ew (S : Sequent P) {G : Hypersequent P} : (r.singleConclusion = true → S.2.length ≤ 1) →
      PropSplitDeriv r G → PropSplitDeriv r (S :: G)
  /-- External contraction `(ec)`. -/
  | ec {S} {G} : PropSplitDeriv r (S :: S :: G) → PropSplitDeriv r (S :: G)
  /-- External exchange `(ee)`. -/
  | ee (G₁ : Hypersequent P) (S T : Sequent P) (G₂ : Hypersequent P) :
      PropSplitDeriv r (G₁ ++ S :: T :: G₂) → PropSplitDeriv r (G₁ ++ T :: S :: G₂)
  /-- Internal left weakening `(iw-L)`. -/
  | iwL (φ : IntFormula P) {Γ Δ : List (IntFormula P)} {G : Hypersequent P} :
      PropSplitDeriv r ((Γ, Δ) :: G) → PropSplitDeriv r ((φ :: Γ, Δ) :: G)
  /-- Internal right weakening `(iw-R)`. -/
  | iwR (ψ : IntFormula P) {Γ Δ} {G} : (r.singleConclusion = true → Δ = []) →
      PropSplitDeriv r ((Γ, Δ) :: G) → PropSplitDeriv r ((Γ, Δ ++ [ψ]) :: G)
  /-- Internal left contraction `(ic-L)`. -/
  | icL (φ : IntFormula P) {Γ Δ : List (IntFormula P)} {G : Hypersequent P} :
      PropSplitDeriv r ((φ :: φ :: Γ, Δ) :: G) → PropSplitDeriv r ((φ :: Γ, Δ) :: G)
  /-- Internal right contraction `(ic-R)`. -/
  | icR (ψ : IntFormula P) {Γ Δ} {G} : r.singleConclusion = false →
      PropSplitDeriv r ((Γ, Δ ++ [ψ, ψ]) :: G) → PropSplitDeriv r ((Γ, Δ ++ [ψ]) :: G)
  /-- Internal left exchange `(ie-L)`. -/
  | ieL (Γ₁ Γ₂ : List (IntFormula P)) (φ ψ : IntFormula P) {Δ : List (IntFormula P)}
      {G : Hypersequent P} : PropSplitDeriv r ((Γ₁ ++ φ :: ψ :: Γ₂, Δ) :: G) →
      PropSplitDeriv r ((Γ₁ ++ ψ :: φ :: Γ₂, Δ) :: G)
  /-- Internal right exchange `(ie-R)`. -/
  | ieR {Γ} (Δ₁ Δ₂ : List (IntFormula P)) (φ ψ : IntFormula P) {G} :
      r.singleConclusion = false → PropSplitDeriv r ((Γ, Δ₁ ++ φ :: ψ :: Δ₂) :: G) →
      PropSplitDeriv r ((Γ, Δ₁ ++ ψ :: φ :: Δ₂) :: G)
  /-- Cut rule `(cut)`. -/
  | cut (δ : IntFormula P) {Γ₀ Γ₁ Δ₀ Δ₁ : List (IntFormula P)} {G : Hypersequent P} :
      (r.singleConclusion = true → Δ₀ = []) → PropSplitDeriv r ((Γ₀, Δ₀ ++ [δ]) :: G) →
      PropSplitDeriv r ((δ :: Γ₁, Δ₁) :: G) → PropSplitDeriv r ((Γ₀ ++ Γ₁, Δ₀ ++ Δ₁) :: G)
  /-- Left conjunction rule `(∧₁-L)`. -/
  | andL₁ (φ₁ φ₂ : IntFormula P) {Γ Δ : List (IntFormula P)} {G : Hypersequent P} :
      PropSplitDeriv r ((φ₁ :: Γ, Δ) :: G) → PropSplitDeriv r ((φ₁.and φ₂ :: Γ, Δ) :: G)
  /-- Left conjunction rule `(∧₂-L)`. -/
  | andL₂ (φ₁ φ₂ : IntFormula P) {Γ Δ : List (IntFormula P)} {G : Hypersequent P} :
      PropSplitDeriv r ((φ₂ :: Γ, Δ) :: G) → PropSplitDeriv r ((φ₁.and φ₂ :: Γ, Δ) :: G)
  /-- Right conjunction rule `(∧-R)`. -/
  | andR (φ₁ φ₂ : IntFormula P) {Γ Δ : List (IntFormula P)} {G : Hypersequent P} :
      (r.singleConclusion = true → Δ = []) → PropSplitDeriv r ((Γ, Δ ++ [φ₁]) :: G) →
      PropSplitDeriv r ((Γ, Δ ++ [φ₂]) :: G) → PropSplitDeriv r ((Γ, Δ ++ [φ₁.and φ₂]) :: G)
  /-- Left disjunction rule `(∨-L)`. -/
  | orL (φ₁ φ₂ : IntFormula P) {Γ Δ : List (IntFormula P)} {G : Hypersequent P} :
      PropSplitDeriv r ((φ₁ :: Γ, Δ) :: G) → PropSplitDeriv r ((φ₂ :: Γ, Δ) :: G) →
      PropSplitDeriv r ((φ₁.or φ₂ :: Γ, Δ) :: G)
  /-- Right disjunction rule `(∨₁-R)`. -/
  | orR₁ (φ₁ φ₂ : IntFormula P) {Γ Δ} {G} : (r.singleConclusion = true → Δ = []) →
      PropSplitDeriv r ((Γ, Δ ++ [φ₁]) :: G) → PropSplitDeriv r ((Γ, Δ ++ [φ₁.or φ₂]) :: G)
  /-- Right disjunction rule `(∨₂-R)`. -/
  | orR₂ (φ₁ φ₂ : IntFormula P) {Γ Δ} {G} : (r.singleConclusion = true → Δ = []) →
      PropSplitDeriv r ((Γ, Δ ++ [φ₂]) :: G) → PropSplitDeriv r ((Γ, Δ ++ [φ₁.or φ₂]) :: G)
  /-- Left implication rule `(→-L)`. -/
  | impL (φ ψ : IntFormula P) {Γ Δ : List (IntFormula P)} {G : Hypersequent P} :
      PropSplitDeriv r ((Γ, (if r.singleConclusion then [] else Δ) ++ [φ]) :: G) →
      PropSplitDeriv r ((ψ :: Γ, Δ) :: G) → PropSplitDeriv r ((φ.imp ψ :: Γ, Δ) :: G)
  /-- Right implication rule `(→-R)`. -/
  | impR (φ ψ : IntFormula P) {Γ Δ : List (IntFormula P)} {G : Hypersequent P} :
      (r.restrictedImpR = true ∨ r.singleConclusion = true → Δ = []) →
      PropSplitDeriv r ((φ :: Γ, Δ ++ [ψ]) :: G) → PropSplitDeriv r ((Γ, Δ ++ [φ.imp ψ]) :: G)
  /-- Avron's communication rule `(com)`. -/
  | com (Γ Δ Γ' Δ' Θ Θ' : List (IntFormula P)) {G : Hypersequent P} : r.allowCom = true →
      PropSplitDeriv r ((Γ ++ Δ, Θ) :: G) → PropSplitDeriv r ((Γ' ++ Δ', Θ') :: G) →
      PropSplitDeriv r ((Γ ++ Δ', Θ) :: (Γ' ++ Δ, Θ') :: G)
  /-- Right split rule `(rs)`. -/
  | rs (Γ Δ₁ Δ₂ : List (IntFormula P)) {G : Hypersequent P} : r.allowRs = true →
      PropSplitDeriv r ((Γ, Δ₁ ++ Δ₂) :: G) → PropSplitDeriv r ((Γ, Δ₁) :: (Γ, Δ₂) :: G)
  /-- Left split rule `(ls)`. -/
  | ls (Γ₁ Γ₂ Δ : List (IntFormula P)) {G : Hypersequent P} : r.allowLs = true →
      PropSplitDeriv r ((Γ₁ ++ Γ₂, Δ) :: G) → PropSplitDeriv r ((Γ₁, Δ) :: (Γ₂, Δ) :: G)

/-- Provability of a hypersequent `G` in the splitting calculus configuration `r`. -/
def PropSplitProves (r : PropSplitRules) (G : Hypersequent P) : Prop :=
  Nonempty (PropSplitDeriv r G)

lemma propSplitProves_def (r : PropSplitRules) (G : Hypersequent P) :
    PropSplitProves r G = Nonempty (PropSplitDeriv r G) := by rfl

@[simp, grind =] theorem propSplitProves_iff {r : PropSplitRules} {G : Hypersequent P} :
    PropSplitProves r G ↔ Nonempty (PropSplitDeriv r G) := by rw [propSplitProves_def]

private def bubbleLeft {r : PropSplitRules} (hr : r.singleConclusion = false)
    {Γ : List (IntFormula P)} {G : Hypersequent P} (x : IntFormula P) :
    ∀ (pre Θ post : List (IntFormula P)),
    PropSplitDeriv r ((Γ, pre ++ (Θ ++ x :: post)) :: G) →
    PropSplitDeriv r ((Γ, pre ++ x :: (Θ ++ post)) :: G)
  | _, [], _, d => d
  | pre, y :: Θ, post, d => .ieR pre (Θ ++ post) y x hr <| by
    simpa [List.append_assoc] using bubbleLeft hr x (pre ++ [y]) Θ post
      (by simpa [List.append_assoc] using d)

private def weakRList {r : PropSplitRules} (hr : r.singleConclusion = false)
    {Γ : List (IntFormula P)} {G : Hypersequent P} :
    ∀ (Δ₁ : List (IntFormula P)) {Δ₂ : List (IntFormula P)},
    PropSplitDeriv r ((Γ, Δ₂) :: G) → PropSplitDeriv r ((Γ, Δ₁ ++ Δ₂) :: G)
  | [], _, d => d
  | x :: Δ₁, Δ₂, d =>
    (by simp : ((Γ, [] ++ x :: ((Δ₁ ++ Δ₂) ++ [])) :: G) = ((Γ, (x :: Δ₁) ++ Δ₂) :: G)) ▸
      bubbleLeft hr x [] (Δ₁ ++ Δ₂) [] (.iwR x (by simp [hr]) (weakRList hr Δ₁ d))

private lemma sc_false {b₁ b₂ : Bool} (h₁ : b₁ = false) (hle : b₂ = true → b₁ = true) :
    b₂ = false := by cases b₂ <;> simp_all

private def mkImpL {r : PropSplitRules} {b₁ : Bool} (hb : r.singleConclusion = true → b₁ = true)
    {φ ψ : IntFormula P} {Γ Δ : List (IntFormula P)} {G : Hypersequent P}
    (d₁ : PropSplitDeriv r ((Γ, (if b₁ then [] else Δ) ++ [φ]) :: G))
    (d₂ : PropSplitDeriv r ((ψ :: Γ, Δ) :: G)) : PropSplitDeriv r ((φ.imp ψ :: Γ, Δ) :: G) := by
  cases hb₁ : b₁ <;> cases hr : r.singleConclusion
  · exact .impL φ ψ (by simpa [hb₁, hr] using d₁) d₂
  · exact absurd (hb₁.symm.trans (hb hr)) Bool.false_ne_true
  · exact .impL φ ψ (by simpa [hr] using weakRList hr Δ (by simpa [hb₁] using d₁)) d₂
  · exact .impL φ ψ (by simpa [hb₁, hr] using d₁) d₂

/-- Subsystem monotonicity for `PropSplitDeriv`: any derivation in `r₁` yields a derivation in
`r₂` when `r₁ ≤ r₂`. -/
def PropSplitDeriv.mono {r₁ r₂ : PropSplitRules} (hle : r₁ ≤ r₂)
    {G : Hypersequent P} : PropSplitDeriv r₁ G → PropSplitDeriv r₂ G
  | .id φ => .id φ | .bot φ => .bot φ | .ec d => .ec (d.mono hle)
  | .ew S h d => .ew S (fun h₂ ↦ h (hle.1 h₂)) (d.mono hle)
  | .ee G₁ S T G₂ d => .ee G₁ S T G₂ (d.mono hle)
  | .iwL φ d => .iwL φ (d.mono hle) | .icL φ d => .icL φ (d.mono hle)
  | .iwR ψ h d => .iwR ψ (fun h₂ ↦ h (hle.1 h₂)) (d.mono hle)
  | .icR ψ h d => .icR ψ (sc_false h hle.1) (d.mono hle)
  | .ieL Γ₁ Γ₂ φ ψ d => .ieL Γ₁ Γ₂ φ ψ (d.mono hle)
  | .ieR Δ₁ Δ₂ φ ψ h d => .ieR Δ₁ Δ₂ φ ψ (sc_false h hle.1) (d.mono hle)
  | .cut δ h d₁ d₂ => .cut δ (fun h₂ ↦ h (hle.1 h₂)) (d₁.mono hle) (d₂.mono hle)
  | .andL₁ φ₁ φ₂ d => .andL₁ φ₁ φ₂ (d.mono hle) | .andL₂ φ₁ φ₂ d => .andL₂ φ₁ φ₂ (d.mono hle)
  | .andR φ₁ φ₂ h d₁ d₂ => .andR φ₁ φ₂ (fun h₂ ↦ h (hle.1 h₂)) (d₁.mono hle) (d₂.mono hle)
  | .orL φ₁ φ₂ d₁ d₂ => .orL φ₁ φ₂ (d₁.mono hle) (d₂.mono hle)
  | .orR₁ φ₁ φ₂ h d => .orR₁ φ₁ φ₂ (fun h₂ ↦ h (hle.1 h₂)) (d.mono hle)
  | .orR₂ φ₁ φ₂ h d => .orR₂ φ₁ φ₂ (fun h₂ ↦ h (hle.1 h₂)) (d.mono hle)
  | .impL _ _ d₁ d₂ => mkImpL hle.1 (d₁.mono hle) (d₂.mono hle)
  | .impR φ ψ h d =>
    .impR φ ψ (fun h₂ ↦ h (h₂.elim (fun hr ↦ .inl (hle.2.1 hr)) (.inr ∘ hle.1))) (d.mono hle)
  | .com Γ Δ Γ' Δ' Θ Θ' h d₁ d₂ => .com Γ Δ Γ' Δ' Θ Θ' (hle.2.2.1 h) (d₁.mono hle) (d₂.mono hle)
  | .rs Γ Δ₁ Δ₂ h d => .rs Γ Δ₁ Δ₂ (hle.2.2.2.1 h) (d.mono hle)
  | .ls Γ₁ Γ₂ Δ h d => .ls Γ₁ Γ₂ Δ (hle.2.2.2.2 h) (d.mono hle)

/-- Subsystem monotonicity for `PropSplitProves` under `r₁ ≤ r₂`. -/
theorem PropSplitProves.mono {r₁ r₂ : PropSplitRules} (hle : r₁ ≤ r₂) {G : Hypersequent P}
    (h : PropSplitProves r₁ G) : PropSplitProves r₂ G := h.elim fun d ↦ ⟨d.mono hle⟩

/-- Embeds any `PropHyperDeriv r₁ G` (`HLJ`, `HLJ'`, `HLJ + (com)`, or `HLK`) into
`PropSplitDeriv r₂ G` whenever `PropHyperRules.toSplit r₁ ≤ r₂`. -/
def PropHyperDeriv.toSplit {r₁ : PropHyperRules} {r₂ : PropSplitRules}
    (hle : PropHyperRules.toSplit r₁ ≤ r₂) {G : Hypersequent P} :
    PropHyperDeriv r₁ G → PropSplitDeriv r₂ G
  | .id φ => .id φ | .bot φ => .bot φ | .ec d => .ec (toSplit hle d)
  | .ew S h d => .ew S (fun h₂ ↦ h (hle.1 h₂)) (toSplit hle d)
  | .ee G₁ S T G₂ d => .ee G₁ S T G₂ (toSplit hle d)
  | .iwL φ d => .iwL φ (toSplit hle d) | .icL φ d => .icL φ (toSplit hle d)
  | .iwR ψ h d => .iwR ψ (fun h₂ ↦ h (hle.1 h₂)) (toSplit hle d)
  | .icR ψ h d => .icR ψ (sc_false h hle.1) (toSplit hle d)
  | .ieL Γ₁ Γ₂ φ ψ d => .ieL Γ₁ Γ₂ φ ψ (toSplit hle d)
  | .ieR Δ₁ Δ₂ φ ψ h d => .ieR Δ₁ Δ₂ φ ψ (sc_false h hle.1) (toSplit hle d)
  | .cut δ h d₁ d₂ => .cut δ (fun h₂ ↦ h (hle.1 h₂)) (toSplit hle d₁) (toSplit hle d₂)
  | .andL₁ φ₁ φ₂ d => .andL₁ φ₁ φ₂ (toSplit hle d) | .andL₂ φ₁ φ₂ d => .andL₂ φ₁ φ₂ (toSplit hle d)
  | .andR φ₁ φ₂ h d₁ d₂ => .andR φ₁ φ₂ (fun h₂ ↦ h (hle.1 h₂)) (toSplit hle d₁) (toSplit hle d₂)
  | .orL φ₁ φ₂ d₁ d₂ => .orL φ₁ φ₂ (toSplit hle d₁) (toSplit hle d₂)
  | .orR₁ φ₁ φ₂ h d => .orR₁ φ₁ φ₂ (fun h₂ ↦ h (hle.1 h₂)) (toSplit hle d)
  | .orR₂ φ₁ φ₂ h d => .orR₂ φ₁ φ₂ (fun h₂ ↦ h (hle.1 h₂)) (toSplit hle d)
  | .impL _ _ d₁ d₂ => mkImpL hle.1 (toSplit hle d₁) (toSplit hle d₂)
  | .impR φ ψ h d =>
    .impR φ ψ (fun h₂ ↦ h (h₂.elim (fun hr ↦ .inl (hle.2.1 hr)) (.inr ∘ hle.1))) (toSplit hle d)
  | .com a b c d e f h x y => .com a b c d e f (hle.2.2.1 h) (toSplit hle x) (toSplit hle y)

private def splitMp {r : PropSplitRules} {φ ψ : IntFormula P}
    (d₁ : PropSplitDeriv r [([], [φ.imp ψ])]) (d₂ : PropSplitDeriv r [([], [φ])]) :
    PropSplitDeriv r [([], [ψ])] :=
  .cut (φ.imp ψ) (Γ₀ := []) (Γ₁ := []) (Δ₀ := []) (Δ₁ := [ψ]) (fun _ ↦ rfl) d₁
    (.impL φ ψ (by cases hr : r.singleConclusion; exacts [weakRList hr [ψ] d₂, d₂]) (.id ψ))

private def finishDummett {r : PropSplitRules} {φ ψ : IntFormula P}
    (d : PropSplitDeriv r [([ψ], [φ]), ([φ], [ψ])]) :
    PropSplitDeriv r [([], [IntFormula.dummett φ ψ])] :=
  .ec (.orR₂ (φ.imp ψ) (ψ.imp φ) (fun _ ↦ rfl) (.ee [] _ _ [] (.orR₁ (φ.imp ψ) (ψ.imp φ)
    (fun _ ↦ rfl) (.impR φ ψ (fun _ ↦ rfl) (.ee [] _ _ [] (.impR ψ φ (fun _ ↦ rfl) d))))))

end SplitCalculi

/-! ### 3. Section 2 Splitting Theorems and Corollaries -/

section Section2Theorems
variable {P : Type u}

/-- Explicit `HLJ' + (rs)` derivation of the swapped component hypersequent `φ ⇒ ψ | ψ ⇒ φ`. -/
def hlj'RsSwap (φ ψ : IntFormula P) :
    PropSplitDeriv hlj'RsRules [([φ], [ψ]), ([ψ], [φ])] :=
  have drs : PropSplitDeriv hlj'RsRules [([φ.or ψ], [φ]), ([φ.or ψ], [ψ])] :=
    .rs [φ.or ψ] [φ] [ψ] rfl (.orL φ ψ (.iwR ψ (fun h ↦ by cases h) (.id φ))
      (.ieR [] [] ψ φ rfl (.iwR φ (fun h ↦ by cases h) (.id ψ))))
  have dc1 : PropSplitDeriv hlj'RsRules [([ψ], [φ]), ([φ.or ψ], [ψ])] :=
    .cut (φ.or ψ) (Γ₀ := [ψ]) (Γ₁ := []) (Δ₀ := []) (Δ₁ := [φ]) (fun h ↦ by cases h)
      (.ee [] _ _ [] (.ew ([φ.or ψ], [ψ]) (fun h ↦ by cases h)
        (.orR₂ (Δ := []) φ ψ (fun h ↦ by cases h) (.id ψ)))) drs
  .cut (φ.or ψ) (Γ₀ := [φ]) (Γ₁ := []) (Δ₀ := []) (Δ₁ := [ψ]) (fun h ↦ by cases h)
    (.ee [] _ _ [] (.ew ([ψ], [φ]) (fun h ↦ by cases h)
      (.orR₁ (Δ := []) φ ψ (fun h ↦ by cases h) (.id φ)))) (.ee [] _ _ [] dc1)

/-- Explicit `HLJ' + (rs)` derivation of Dummett's prelinearity axiom `(φ → ψ) ∨ (ψ → φ)`
(`proc.tex` line 412). -/
def hlj'RsDummett (φ ψ : IntFormula P) :
    PropSplitDeriv hlj'RsRules [([], [IntFormula.dummett φ ψ])] :=
  finishDummett (hlj'RsSwap ψ φ)

/-- **Theorem 2.1(1)** (`arXiv:2109.09591v1`, Section 2): `HLJ' + (rs)` proves Dummett's linearity
axiom `LIN : (φ → ψ) ∨ (ψ → φ)`. -/
theorem thm_2_1_prop_rs (φ ψ : IntFormula P) :
    PropSplitProves hlj'RsRules [([], [IntFormula.dummett φ ψ])] := ⟨hlj'RsDummett φ ψ⟩

/-- Explicit cut-free `HLJ' + (ls)` derivation of the generalized De Morgan law
`GDM : ((γ₁ ∧ γ₂) → δ) → (γ₁ → δ) ∨ (γ₂ → δ)` (`proc.tex` line 457). -/
def hlj'LsGdm (γ₁ γ₂ δ : IntFormula P) :
    PropSplitDeriv hlj'LsRules [([], [((γ₁.and γ₂).imp δ).imp ((γ₁.imp δ).or (γ₂.imp δ))])] :=
  let θ := (γ₁.and γ₂).imp δ
  have dand : PropSplitDeriv hlj'LsRules [([γ₁, γ₂], [δ, γ₁.and γ₂])] :=
    .ieR [] [] (γ₁.and γ₂) δ rfl (.iwR δ (fun h ↦ by cases h)
      (.andR (Δ := []) γ₁ γ₂ (fun h ↦ by cases h)
        (.ieL [] [] γ₂ γ₁ (.iwL γ₂ (.id γ₁))) (.iwL γ₁ (.id γ₂))))
  have dcons : PropSplitDeriv hlj'LsRules [([δ, γ₁, γ₂], [δ])] :=
    .ieL [] [γ₂] γ₁ δ (.ieL [γ₁] [] γ₂ δ (.iwL γ₁ (.iwL γ₂ (.id δ))))
  have dimp : PropSplitDeriv hlj'LsRules [([θ, γ₁, γ₂], [δ])] := .impL (γ₁.and γ₂) δ dand dcons
  have dswap : PropSplitDeriv hlj'LsRules [([γ₁, θ, γ₂, θ], [δ])] :=
    .ieL [γ₁, θ] [] θ γ₂ (.ieL [] [θ, γ₂] θ γ₁ (.ieL [θ] [γ₂] θ γ₁ (.iwL θ dimp)))
  have dr1 : PropSplitDeriv hlj'LsRules [([θ], [γ₁.imp δ]), ([γ₂, θ], [δ])] :=
    .impR γ₁ δ (fun _ ↦ rfl) (.ls [γ₁, θ] [γ₂, θ] [δ] rfl dswap)
  have dor2 : PropSplitDeriv hlj'LsRules [([θ], [(γ₁.imp δ).or (γ₂.imp δ)]), ([θ], [γ₁.imp δ])] :=
    .orR₂ (γ₁.imp δ) (γ₂.imp δ) (fun _ ↦ rfl) (.impR γ₂ δ (fun _ ↦ rfl) (.ee [] _ _ [] dr1))
  .impR θ ((γ₁.imp δ).or (γ₂.imp δ)) (fun _ ↦ rfl)
    (.ec (.orR₁ (γ₁.imp δ) (γ₂.imp δ) (fun _ ↦ rfl) (.ee [] _ _ [] dor2)))

/-- **Theorem 2.4** (`arXiv:2109.09591v1`, Section 2): `HLJ' + (ls)` proves the generalized De
Morgan law `GDM : ((γ₁ ∧ γ₂) → δ) → (γ₁ → δ) ∨ (γ₂ → δ)`. -/
theorem thm_2_4_prop_ls (γ₁ γ₂ δ : IntFormula P) :
    PropSplitProves hlj'LsRules [([], [((γ₁.and γ₂).imp δ).imp ((γ₁.imp δ).or (γ₂.imp δ))])] :=
  ⟨hlj'LsGdm γ₁ γ₂ δ⟩

/-- Explicit `HLJ' + (ls)` derivation of the swapped component hypersequent `φ ⇒ ψ | ψ ⇒ φ`. -/
def hlj'LsSwap (φ ψ : IntFormula P) :
    PropSplitDeriv hlj'LsRules [([φ], [ψ]), ([ψ], [φ])] :=
  have dls : PropSplitDeriv hlj'LsRules [([φ], [φ.and ψ]), ([ψ], [φ.and ψ])] :=
    .ls [φ] [ψ] [φ.and ψ] rfl (.andR (Δ := []) φ ψ (fun h ↦ by cases h)
      (.ieL [] [] ψ φ (.iwL ψ (.id φ))) (.iwL φ (.id ψ)))
  have dc1 : PropSplitDeriv hlj'LsRules [([φ], [ψ]), ([ψ], [φ.and ψ])] :=
    .cut (φ.and ψ) (Γ₀ := [φ]) (Γ₁ := []) (Δ₀ := []) (Δ₁ := [ψ]) (fun h ↦ by cases h) dls
      (.ee [] _ _ [] (.ew ([ψ], [φ.and ψ]) (fun h ↦ by cases h) (.andL₂ φ ψ (.id ψ))))
  .ee [] _ _ [] (.cut (φ.and ψ) (Γ₀ := [ψ]) (Γ₁ := []) (Δ₀ := []) (Δ₁ := [φ]) (fun h ↦ by cases h)
    (.ee [] _ _ [] dc1) (.ee [] _ _ [] (.ew ([φ], [ψ]) (fun h ↦ by cases h) (.andL₁ φ ψ (.id φ)))))

/-- Explicit `HLJ' + (ls)` derivation of Dummett's prelinearity axiom `(φ → ψ) ∨ (ψ → φ)`. -/
def hlj'LsDummett (φ ψ : IntFormula P) :
    PropSplitDeriv hlj'LsRules [([], [IntFormula.dummett φ ψ])] :=
  finishDummett (hlj'LsSwap ψ φ)

private theorem gd_complete_of_dummett {r : PropSplitRules}
    (hr : PropHyperRules.toSplit hljRules ≤ r)
    (hdum : ∀ α β : IntFormula P, PropSplitDeriv r [([], [IntFormula.dummett α β])])
    {φ : IntFormula P} (h : GDProvable (∅ : Set (IntFormula P)) φ) :
    PropSplitProves r [([], [φ])] := by
  induction h with
  | hyp hm => rcases hm with hmem | ⟨α, β, rfl⟩; exacts [False.elim hmem, ⟨hdum α β⟩]
  | mp _ _ ih₁ ih₂ => rcases ih₁ with ⟨d₁⟩; rcases ih₂ with ⟨d₂⟩; exact ⟨splitMp d₁ d₂⟩
  | _ => exact (hlj_complete (by
      first | exact .axI1 _ _ | exact .axI2 _ _ _ | exact .axC1 _ _ | exact .axC2 _ _ |
        exact .axC3 _ _ | exact .axD1 _ _ | exact .axD2 _ _ | exact .axD3 _ _ _ |
        exact .axEFQ _)).elim fun d ↦ ⟨PropHyperDeriv.toSplit hr d⟩

/-- **Corollary 2.2(1)** (`arXiv:2109.09591v1`, Section 2): Completeness of `HLJ' + (rs)` for
Gödel–Dummett propositional logic `GD`: if `φ` is `GD`-valid, then `HLJ' + (rs) ⊢ (⇒ φ)`. -/
theorem cor_2_2_prop_rs (φ : IntFormula P) (h : GDProvable (∅ : Set (IntFormula P)) φ) :
    PropSplitProves hlj'RsRules [([], [φ])] :=
  gd_complete_of_dummett (by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide) hlj'RsDummett h

/-- **Corollary 2.5(1)** (`arXiv:2109.09591v1`, Section 2): Completeness of `HLJ' + (ls)` for
Gödel–Dummett propositional logic `GD`: if `φ` is `GD`-valid, then `HLJ' + (ls) ⊢ (⇒ φ)`. -/
theorem cor_2_5_prop_ls (φ : IntFormula P) (h : GDProvable (∅ : Set (IntFormula P)) φ) :
    PropSplitProves hlj'LsRules [([], [φ])] :=
  gd_complete_of_dummett (by refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide) hlj'LsDummett h

section HeytingInequalities
private abbrev ev {H : Type*} [HeytingAlgebra H] (v : P → H) (Γ Δ : List (IntFormula P)) : H :=
  (Sequent.toFormula (Γ, Δ)).eval v
variable {H : Type*} [HeytingAlgebra H] (v : P → H)

private lemma eval_iwL_le (φ : IntFormula P) (Γ Δ : List (IntFormula P)) :
    ev v Γ Δ ≤ ev v (φ :: Γ) Δ := by
  simp only [ev, Sequent.eval_toFormula, eval_bigAndList_cons]
  exact himp_le_himp_right inf_le_right
private lemma eval_icL_eq (φ : IntFormula P) (Γ Δ : List (IntFormula P)) :
    ev v (φ :: φ :: Γ) Δ = ev v (φ :: Γ) Δ := by
  simp only [ev, Sequent.eval_toFormula, eval_bigAndList_cons, ← inf_assoc, inf_idem]
private lemma eval_ieL_eq (Γ₁ Γ₂ : List (IntFormula P)) (φ ψ : IntFormula P)
    (Δ : List (IntFormula P)) :
    ev v (Γ₁ ++ φ :: ψ :: Γ₂) Δ = ev v (Γ₁ ++ ψ :: φ :: Γ₂) Δ := by
  simp only [ev, Sequent.eval_toFormula]
  rw [eval_bigAndList_perm v ((List.Perm.swap φ ψ Γ₂).append_left Γ₁)]
private lemma eval_ieR_eq (Γ Δ₁ Δ₂ : List (IntFormula P)) (φ ψ : IntFormula P) :
    ev v Γ (Δ₁ ++ φ :: ψ :: Δ₂) = ev v Γ (Δ₁ ++ ψ :: φ :: Δ₂) := by
  simp only [ev, Sequent.eval_toFormula]
  rw [eval_bigOrList_perm v ((List.Perm.swap φ ψ Δ₂).append_left Δ₁)]
private lemma eval_cut_le (δ : IntFormula P) (Γ₀ Γ₁ Δ₀ Δ₁ : List (IntFormula P)) :
    ev v Γ₀ (Δ₀ ++ [δ]) ⊓ ev v (δ :: Γ₁) Δ₁ ≤ ev v (Γ₀ ++ Γ₁) (Δ₀ ++ Δ₁) := by
  simp only [ev, Sequent.eval_toFormula, eval_bigAndList_append, eval_bigAndList_cons,
    eval_bigOrList_append, bigOrList_singleton, le_himp_iff]
  set g₀ := (bigAndList Γ₀).eval v; set g₁ := (bigAndList Γ₁).eval v
  set d₀ := (bigOrList Δ₀).eval v; set d₁ := (bigOrList Δ₁).eval v; set e := δ.eval v
  calc ((g₀ ⇨ d₀ ⊔ e) ⊓ (e ⊓ g₁ ⇨ d₁)) ⊓ (g₀ ⊓ g₁)
      = ((g₀ ⇨ d₀ ⊔ e) ⊓ g₀) ⊓ g₁ ⊓ (e ⊓ g₁ ⇨ d₁) := by ac_rfl
    _ ≤ (d₀ ⊔ e) ⊓ g₁ ⊓ (e ⊓ g₁ ⇨ d₁) := inf_le_inf_right _ (inf_le_inf_right _ himp_inf_le)
    _ ≤ d₀ ⊔ d₁ := by
        rw [inf_sup_right, inf_sup_right]; exact sup_le
          ((inf_le_left.trans inf_le_left).trans le_sup_left) (inf_himp_le.trans le_sup_right)
private lemma eval_andL₁_le (φ₁ φ₂ : IntFormula P) (Γ Δ : List (IntFormula P)) :
    ev v (φ₁ :: Γ) Δ ≤ ev v (φ₁.and φ₂ :: Γ) Δ := by
  simp only [ev, Sequent.eval_toFormula, eval_bigAndList_cons, eval_and]
  exact himp_le_himp_right (inf_le_inf_right _ inf_le_left)
private lemma eval_andL₂_le (φ₁ φ₂ : IntFormula P) (Γ Δ : List (IntFormula P)) :
    ev v (φ₂ :: Γ) Δ ≤ ev v (φ₁.and φ₂ :: Γ) Δ := by
  simp only [ev, Sequent.eval_toFormula, eval_bigAndList_cons, eval_and]
  exact himp_le_himp_right (inf_le_inf_right _ inf_le_right)
private lemma eval_andR_le (φ₁ φ₂ : IntFormula P) (Γ Δ : List (IntFormula P)) :
    ev v Γ (Δ ++ [φ₁]) ⊓ ev v Γ (Δ ++ [φ₂]) ≤ ev v Γ (Δ ++ [φ₁.and φ₂]) := by
  simp only [ev, Sequent.eval_toFormula, eval_bigOrList_append, bigOrList_singleton, eval_and,
    le_himp_iff, sup_inf_left]
  exact le_inf ((inf_le_inf_right _ inf_le_left).trans himp_inf_le)
    ((inf_le_inf_right _ inf_le_right).trans himp_inf_le)
private lemma eval_orL_le (φ₁ φ₂ : IntFormula P) (Γ Δ : List (IntFormula P)) :
    ev v (φ₁ :: Γ) Δ ⊓ ev v (φ₂ :: Γ) Δ ≤ ev v (φ₁.or φ₂ :: Γ) Δ := by
  simp only [ev, Sequent.eval_toFormula, eval_bigAndList_cons, eval_or, le_himp_iff,
    inf_sup_right, inf_sup_left]
  exact sup_le ((inf_le_inf_right _ inf_le_left).trans himp_inf_le)
    ((inf_le_inf_right _ inf_le_right).trans himp_inf_le)
private lemma eval_orR₁_le (φ₁ φ₂ : IntFormula P) (Γ Δ : List (IntFormula P)) :
    ev v Γ (Δ ++ [φ₁]) ≤ ev v Γ (Δ ++ [φ₁.or φ₂]) := by
  simp only [ev, Sequent.eval_toFormula, eval_bigOrList_append, bigOrList_singleton, eval_or]
  exact himp_le_himp_left (sup_le_sup_left le_sup_left _)
private lemma eval_orR₂_le (φ₁ φ₂ : IntFormula P) (Γ Δ : List (IntFormula P)) :
    ev v Γ (Δ ++ [φ₂]) ≤ ev v Γ (Δ ++ [φ₁.or φ₂]) := by
  simp only [ev, Sequent.eval_toFormula, eval_bigOrList_append, bigOrList_singleton, eval_or]
  exact himp_le_himp_left (sup_le_sup_left le_sup_right _)
private lemma eval_impL_le (b : Bool) (φ ψ : IntFormula P) (Γ Δ : List (IntFormula P)) :
    ev v Γ ((if b then [] else Δ) ++ [φ]) ⊓ ev v (ψ :: Γ) Δ ≤ ev v (φ.imp ψ :: Γ) Δ := by
  simp only [ev, Sequent.eval_toFormula, eval_bigAndList_cons, eval_bigOrList_append,
    bigOrList_singleton, eval_imp, le_himp_iff]
  set g := (bigAndList Γ).eval v; set d := (bigOrList Δ).eval v
  set d' := (bigOrList (if b then [] else Δ)).eval v; set a := φ.eval v; set c := ψ.eval v
  have hΔ : d' ≤ d := by dsimp [d', d]; cases b <;> simp
  calc ((g ⇨ d' ⊔ a) ⊓ (c ⊓ g ⇨ d)) ⊓ ((a ⇨ c) ⊓ g)
      = ((g ⇨ d' ⊔ a) ⊓ g) ⊓ (a ⇨ c) ⊓ g ⊓ (c ⊓ g ⇨ d) := by rw [← inf_idem g]; ac_rfl
    _ ≤ (d' ⊔ a) ⊓ (a ⇨ c) ⊓ g ⊓ (c ⊓ g ⇨ d) :=
        inf_le_inf_right _ (inf_le_inf_right _ (inf_le_inf_right _ himp_inf_le))
    _ ≤ (d' ⊔ c) ⊓ g ⊓ (c ⊓ g ⇨ d) := by
        rw [inf_sup_right]; exact inf_le_inf_right _ (inf_le_inf_right _
          (sup_le (inf_le_left.trans le_sup_left) (inf_himp_le.trans le_sup_right)))
    _ ≤ d := by rw [inf_sup_right, inf_sup_right]
                exact sup_le (inf_le_left.trans (inf_le_left.trans hΔ)) inf_himp_le
private lemma eval_impR_le {b₁ b₂ : Bool} (φ ψ : IntFormula P) (Γ Δ : List (IntFormula P))
    (h : b₁ = true ∨ b₂ = true → Δ = [])
    (hImp : b₁ = false → b₂ = false → ∀ a b c : H, a ⇨ (b ⊔ c) ≤ b ⊔ (a ⇨ c)) :
    ev v (φ :: Γ) (Δ ++ [ψ]) ≤ ev v Γ (Δ ++ [φ.imp ψ]) := by
  simp only [ev, Sequent.eval_toFormula, eval_bigAndList_cons, eval_bigOrList_append,
    bigOrList_singleton, eval_imp, le_himp_iff]
  have h1 : (φ.eval v ⊓ (bigAndList Γ).eval v ⇨ (bigOrList Δ).eval v ⊔ ψ.eval v) ⊓
      (bigAndList Γ).eval v ≤ φ.eval v ⇨ (bigOrList Δ).eval v ⊔ ψ.eval v := by
    rw [le_himp_iff, inf_assoc, inf_comm ((bigAndList Γ).eval v) (φ.eval v)]; exact himp_inf_le
  by_cases hb : b₁ = true ∨ b₂ = true
  · simp only [h hb, bigOrList_nil, eval_bot, bot_sup_eq] at h1 ⊢; exact h1
  · rw [not_or, Bool.not_eq_true, Bool.not_eq_true] at hb; exact h1.trans (hImp hb.1 hb.2 _ _ _)
private lemma inf_top_split_le {a x y b c : H} (hpre : (x ⇨ y) ⊔ (y ⇨ x) = ⊤)
    (h₁ : a ⊓ (x ⇨ y) ≤ b) (h₂ : a ⊓ (y ⇨ x) ≤ c) : a ≤ b ⊔ c :=
  calc a = (a ⊓ (x ⇨ y)) ⊔ (a ⊓ (y ⇨ x)) := by rw [← inf_sup_left, hpre, inf_top_eq]
    _ ≤ b ⊔ c := sup_le_sup h₁ h₂
private lemma eval_com_le (hpre : ∀ a b : H, (a ⇨ b) ⊔ (b ⇨ a) = ⊤)
    (Γ Δ Γ' Δ' Θ Θ' : List (IntFormula P)) :
    ev v (Γ ++ Δ) Θ ⊓ ev v (Γ' ++ Δ') Θ' ≤ ev v (Γ ++ Δ') Θ ⊔ ev v (Γ' ++ Δ) Θ' := by
  simp only [ev, Sequent.eval_toFormula, eval_bigAndList_append]
  set g₁ := (bigAndList Γ).eval v; set d₁ := (bigAndList Δ).eval v
  set g₂ := (bigAndList Γ').eval v; set d₂ := (bigAndList Δ').eval v
  set t₁ := (bigOrList Θ).eval v; set t₂ := (bigOrList Θ').eval v
  refine inf_top_split_le (hpre d₂ d₁) ?_ ?_ <;> rw [le_himp_iff]
  · rw [show ((g₁ ⊓ d₁ ⇨ t₁) ⊓ (g₂ ⊓ d₂ ⇨ t₂) ⊓ (d₂ ⇨ d₁)) ⊓ (g₁ ⊓ d₂) =
      ((g₁ ⊓ d₁ ⇨ t₁) ⊓ (g₁ ⊓ ((d₂ ⇨ d₁) ⊓ d₂))) ⊓ (g₂ ⊓ d₂ ⇨ t₂) by ac_rfl]
    exact (inf_le_left.trans (inf_le_inf_left _ (inf_le_inf_left _ himp_inf_le))).trans himp_inf_le
  · rw [show ((g₁ ⊓ d₁ ⇨ t₁) ⊓ (g₂ ⊓ d₂ ⇨ t₂) ⊓ (d₁ ⇨ d₂)) ⊓ (g₂ ⊓ d₁) =
      ((g₂ ⊓ d₂ ⇨ t₂) ⊓ (g₂ ⊓ ((d₁ ⇨ d₂) ⊓ d₁))) ⊓ (g₁ ⊓ d₁ ⇨ t₁) by ac_rfl]
    exact (inf_le_left.trans (inf_le_inf_left _ (inf_le_inf_left _ himp_inf_le))).trans himp_inf_le
private lemma eval_rs_le (hpre : ∀ a b : H, (a ⇨ b) ⊔ (b ⇨ a) = ⊤)
    (Γ Δ₁ Δ₂ : List (IntFormula P)) : ev v Γ (Δ₁ ++ Δ₂) ≤ ev v Γ Δ₁ ⊔ ev v Γ Δ₂ := by
  simp only [ev, Sequent.eval_toFormula, eval_bigOrList_append]
  set g := (bigAndList Γ).eval v; set d₁ := (bigOrList Δ₁).eval v; set d₂ := (bigOrList Δ₂).eval v
  refine inf_top_split_le (hpre d₂ d₁) ?_ ?_ <;> rw [le_himp_iff]
  · rw [show ((g ⇨ d₁ ⊔ d₂) ⊓ (d₂ ⇨ d₁)) ⊓ g = ((g ⇨ d₁ ⊔ d₂) ⊓ g) ⊓ (d₂ ⇨ d₁) by ac_rfl]
    refine (inf_le_inf_right _ himp_inf_le).trans ?_; rw [inf_sup_right]
    exact sup_le inf_le_left inf_himp_le
  · rw [show ((g ⇨ d₁ ⊔ d₂) ⊓ (d₁ ⇨ d₂)) ⊓ g = ((g ⇨ d₁ ⊔ d₂) ⊓ g) ⊓ (d₁ ⇨ d₂) by ac_rfl]
    refine (inf_le_inf_right _ himp_inf_le).trans ?_; rw [inf_sup_right]
    exact sup_le inf_himp_le inf_le_left
private lemma eval_ls_le (hpre : ∀ a b : H, (a ⇨ b) ⊔ (b ⇨ a) = ⊤)
    (Γ₁ Γ₂ Δ : List (IntFormula P)) : ev v (Γ₁ ++ Γ₂) Δ ≤ ev v Γ₁ Δ ⊔ ev v Γ₂ Δ := by
  simp only [ev, Sequent.eval_toFormula, eval_bigAndList_append]
  set g₁ := (bigAndList Γ₁).eval v; set g₂ := (bigAndList Γ₂).eval v; set d := (bigOrList Δ).eval v
  refine inf_top_split_le (hpre g₁ g₂) ?_ ?_ <;> rw [le_himp_iff]
  · rw [show ((g₁ ⊓ g₂ ⇨ d) ⊓ (g₁ ⇨ g₂)) ⊓ g₁ = (g₁ ⊓ g₂ ⇨ d) ⊓ (g₁ ⊓ (g₁ ⇨ g₂)) by ac_rfl]
    exact (inf_le_inf_left _ (le_inf inf_le_left inf_himp_le)).trans himp_inf_le
  · rw [show ((g₁ ⊓ g₂ ⇨ d) ⊓ (g₂ ⇨ g₁)) ⊓ g₂ = (g₁ ⊓ g₂ ⇨ d) ⊓ (g₂ ⊓ (g₂ ⇨ g₁)) by ac_rfl]
    exact (inf_le_inf_left _ (le_inf inf_himp_le inf_le_left)).trans himp_inf_le
private lemma eval_step1 {S S' : Sequent P} {G : Hypersequent P}
    (hle : S'.toFormula.eval v ≤ S.toFormula.eval v)
    (h : (Hypersequent.toFormula (S' :: G)).eval v = ⊤) :
    (Hypersequent.toFormula (S :: G)).eval v = ⊤ := by
  simp only [Hypersequent.eval_toFormula_cons] at h ⊢; exact top_unique (h ▸ sup_le_sup_right hle _)
private lemma eval_step2 {S₁ S₂ S : Sequent P} {G : Hypersequent P}
    (hle : S₁.toFormula.eval v ⊓ S₂.toFormula.eval v ≤ S.toFormula.eval v)
    (h₁ : (Hypersequent.toFormula (S₁ :: G)).eval v = ⊤)
    (h₂ : (Hypersequent.toFormula (S₂ :: G)).eval v = ⊤) :
    (Hypersequent.toFormula (S :: G)).eval v = ⊤ := by
  simp only [Hypersequent.eval_toFormula_cons] at h₁ h₂ ⊢
  rw [eq_top_iff]; refine le_trans ?_ (sup_le_sup_right hle _)
  rw [sup_inf_right, h₁, h₂, top_inf_eq]

end HeytingInequalities

/-- Algebraic soundness of `PropSplitDeriv r G` in any Heyting algebra `H` satisfying classical
implication exportation (when `(→-R)` is unrestricted) and prelinearity (when `(com)`, `(rs)`, or
`(ls)` is enabled). -/
theorem PropSplitDeriv.eval_eq_top {r : PropSplitRules} {G : Hypersequent P}
    (d : PropSplitDeriv r G) {H : Type*} [HeytingAlgebra H] (v : P → H)
    (hImp : r.restrictedImpR = false → r.singleConclusion = false →
      ∀ a b c : H, a ⇨ (b ⊔ c) ≤ b ⊔ (a ⇨ c))
    (hPre : (r.allowCom = true ∨ r.allowRs = true ∨ r.allowLs = true) →
      ∀ a b : H, (a ⇨ b) ⊔ (b ⇨ a) = ⊤) :
    G.toFormula.eval v = ⊤ := by
  induction d with
  | id _ | bot _ => simp [Sequent.toFormula_def]
  | ew _ _ _ ih => simp [ih]
  | ec _ ih =>
    simp only [Hypersequent.eval_toFormula_cons] at ih ⊢; rwa [← sup_assoc, sup_idem] at ih
  | ee G₁ S T G₂ _ ih =>
    rw [Hypersequent.toFormula_def,
      eval_bigOrList_perm v (((List.Perm.swap S T G₂).append_left G₁).map Sequent.toFormula)]
    simpa only [Hypersequent.toFormula_def] using ih
  | iwL φ _ ih => exact eval_step1 v (eval_iwL_le v φ _ _) ih
  | iwR _ _ _ ih => exact eval_step1 v (by simp) ih
  | icL _ _ ih => exact eval_step1 v (eval_icL_eq v _ _ _).le ih
  | icR _ _ _ ih => exact eval_step1 v (by simp) ih
  | ieL Γ₁ Γ₂ φ ψ _ ih => exact eval_step1 v (eval_ieL_eq v Γ₁ Γ₂ φ ψ _).le ih
  | ieR Δ₁ Δ₂ φ ψ _ _ ih => exact eval_step1 v (eval_ieR_eq v _ Δ₁ Δ₂ φ ψ).le ih
  | cut δ _ _ _ ih₁ ih₂ => exact eval_step2 v (eval_cut_le v δ _ _ _ _) ih₁ ih₂
  | andL₁ φ₁ φ₂ _ ih => exact eval_step1 v (eval_andL₁_le v φ₁ φ₂ _ _) ih
  | andL₂ φ₁ φ₂ _ ih => exact eval_step1 v (eval_andL₂_le v φ₁ φ₂ _ _) ih
  | andR φ₁ φ₂ _ _ _ ih₁ ih₂ => exact eval_step2 v (eval_andR_le v φ₁ φ₂ _ _) ih₁ ih₂
  | orL φ₁ φ₂ _ _ ih₁ ih₂ => exact eval_step2 v (eval_orL_le v φ₁ φ₂ _ _) ih₁ ih₂
  | orR₁ φ₁ φ₂ _ _ ih => exact eval_step1 v (eval_orR₁_le v φ₁ φ₂ _ _) ih
  | orR₂ φ₁ φ₂ _ _ ih => exact eval_step1 v (eval_orR₂_le v φ₁ φ₂ _ _) ih
  | impL φ ψ _ _ ih₁ ih₂ => exact eval_step2 v (eval_impL_le v _ φ ψ _ _) ih₁ ih₂
  | impR φ ψ h _ ih => exact eval_step1 v (eval_impR_le v φ ψ _ _ h hImp) ih
  | com Γ Δ Γ' Δ' Θ Θ' hc _ _ ih₁ ih₂ =>
    simp only [Hypersequent.eval_toFormula_cons] at ih₁ ih₂ ⊢; rw [← sup_assoc, eq_top_iff]
    refine le_trans ?_ (sup_le_sup_right (eval_com_le v (hPre (.inl hc)) Γ Δ Γ' Δ' Θ Θ') _)
    rw [sup_inf_right, ih₁, ih₂, top_inf_eq]
  | rs Γ Δ₁ Δ₂ h _ ih =>
    simp only [Hypersequent.eval_toFormula_cons] at ih ⊢; rw [← sup_assoc]
    exact top_unique (ih ▸ sup_le_sup_right (eval_rs_le v (hPre (.inr (.inl h))) Γ Δ₁ Δ₂) _)
  | ls Γ₁ Γ₂ Δ h _ ih =>
    simp only [Hypersequent.eval_toFormula_cons] at ih ⊢; rw [← sup_assoc]
    exact top_unique (ih ▸ sup_le_sup_right (eval_ls_le v (hPre (.inr (.inr h))) Γ₁ Γ₂ Δ) _)

private lemma propSplitProves_sound_gd {r : PropSplitRules}
    (hr : r.restrictedImpR = true ∨ r.singleConclusion = true) {G : Hypersequent P}
    (h : PropSplitProves r G) : GDProvable (∅ : Set (IntFormula P)) G.toFormula := by
  rcases h with ⟨d⟩; refine GDProvable.iff_forall_prelinear_eval_eq_top.mpr fun H _ hpre v _ ↦
    d.eval_eq_top v (fun h1 h2 ↦ False.elim <| hr.elim (fun h' ↦ Bool.false_ne_true
      (h1.symm.trans h')) (fun h' ↦ Bool.false_ne_true (h2.symm.trans h'))) (fun _ ↦ hpre)

/-- **Theorem 2.3(1)** (`arXiv:2109.09591v1`, Section 2): Soundness of `HLJ' + (rs)` for
Gödel–Dummett propositional logic `GD`: if `HLJ' + (rs) ⊢ G`, then `G.toFormula` is `GD`-valid
(and Kripke-valid on all upward-linear posets). -/
theorem thm_2_3_prop_rs (G : Hypersequent P) (h : PropSplitProves hlj'RsRules G) :
    GDProvable (∅ : Set (IntFormula P)) G.toFormula ∧
      ∀ (W : Type u) [PartialOrder W], Order.IsUpwardLinear W → KripkeValidOn W G.toFormula := by
  have hgd := propSplitProves_sound_gd (Or.inl rfl) h
  exact ⟨hgd, fun W _ hlin ↦ hgd.kripkeValidOn hlin⟩

/-- **Theorem 2.6(1)** (`arXiv:2109.09591v1`, Section 2): Soundness of `HLJ' + (ls)` for
Gödel–Dummett propositional logic `GD`: if `HLJ' + (ls) ⊢ G`, then `G.toFormula` is `GD`-valid
(and Kripke-valid on all upward-linear posets). -/
theorem thm_2_6_prop_ls (G : Hypersequent P) (h : PropSplitProves hlj'LsRules G) :
    GDProvable (∅ : Set (IntFormula P)) G.toFormula ∧
      ∀ (W : Type u) [PartialOrder W], Order.IsUpwardLinear W → KripkeValidOn W G.toFormula := by
  have hgd := propSplitProves_sound_gd (Or.inl rfl) h
  exact ⟨hgd, fun W _ hlin ↦ hgd.kripkeValidOn hlin⟩

end Section2Theorems

/-! ### 4. Remark 3.5: Propositional Strong Soundness and Counterexamples -/

section Remark35
variable {P : Type u}

private def AllEvalTop (C : ∀ (H : Type u), [HeytingAlgebra H] → Prop) (S : Sequent P) : Prop :=
  ∀ (H : Type u) [HeytingAlgebra H], C H → ∀ v : P → H, S.toFormula.eval v = ⊤

private lemma strong_step1 {S S' : Sequent P} {G : Hypersequent P}
    {C : ∀ (H : Type u), [HeytingAlgebra H] → Prop} (ih : ∃ T ∈ S' :: G, AllEvalTop C T)
    (hle : ∀ (H : Type u) [HeytingAlgebra H], C H →
      ∀ v : P → H, S'.toFormula.eval v ≤ S.toFormula.eval v) :
    ∃ T ∈ S :: G, AllEvalTop C T := by
  rcases ih with ⟨T, hT, hv⟩; rcases List.mem_cons.mp hT with rfl | hT'
  exacts [⟨S, List.mem_cons_self, fun H _ hC v ↦ top_unique ((hv H hC v) ▸ hle H hC v)⟩,
    ⟨T, List.mem_cons_of_mem _ hT', hv⟩]

private lemma strong_step2 {S₁ S₂ S : Sequent P} {G : Hypersequent P}
    {C : ∀ (H : Type u), [HeytingAlgebra H] → Prop}
    (ih₁ : ∃ T ∈ S₁ :: G, AllEvalTop C T) (ih₂ : ∃ T ∈ S₂ :: G, AllEvalTop C T)
    (hle : ∀ (H : Type u) [HeytingAlgebra H], C H →
      ∀ v : P → H, S₁.toFormula.eval v ⊓ S₂.toFormula.eval v ≤ S.toFormula.eval v) :
    ∃ T ∈ S :: G, AllEvalTop C T := by
  rcases ih₁ with ⟨T₁, hT₁, hv₁⟩; rcases ih₂ with ⟨T₂, hT₂, hv₂⟩
  rcases List.mem_cons.mp hT₁ with h1 | hT₁'
  · rcases List.mem_cons.mp hT₂ with h2 | hT₂'
    · subst h1; subst h2; exact ⟨S, List.mem_cons_self, fun H _ hC v ↦ top_unique <|
        (by rw [hv₁ H hC v, hv₂ H hC v, top_inf_eq] :
          T₁.toFormula.eval v ⊓ T₂.toFormula.eval v = ⊤) ▸ hle H hC v⟩
    · exact ⟨T₂, List.mem_cons_of_mem _ hT₂', hv₂⟩
  · exact ⟨T₁, List.mem_cons_of_mem _ hT₁', hv₁⟩

private theorem propHyperDeriv_strong_sound {r : PropHyperRules} (hno : r.allowCom = false)
    (C : ∀ (H : Type u), [HeytingAlgebra H] → Prop)
    (hImp : r.restrictedImpR = false → r.singleConclusion = false →
      ∀ (H : Type u) [HeytingAlgebra H], C H → ∀ a b c : H, a ⇨ (b ⊔ c) ≤ b ⊔ (a ⇨ c))
    {G : Hypersequent P} (d : PropHyperDeriv r G) : ∃ S ∈ G, AllEvalTop C S := by
  induction d with
  | id _ | bot _ => exact ⟨_, List.mem_cons_self, fun _ _ _ _ ↦ by simp [Sequent.toFormula_def]⟩
  | ew T _ _ ih => rcases ih with ⟨S, hS, hv⟩; exact ⟨S, List.mem_cons_of_mem T hS, hv⟩
  | ec _ ih => rcases ih with ⟨T, hT, hv⟩; rcases List.mem_cons.mp hT with rfl | hT'
               exacts [⟨T, List.mem_cons_self, hv⟩, ⟨T, hT', hv⟩]
  | ee _ _ _ _ _ ih => rcases ih with ⟨U, hU, hv⟩; exact ⟨U, by
      simpa [List.mem_append, List.mem_cons, or_left_comm, or_assoc] using hU, hv⟩
  | iwL φ _ ih => exact strong_step1 ih fun _ _ _ v ↦ eval_iwL_le v φ _ _
  | iwR _ _ _ ih => exact strong_step1 ih fun _ _ _ v ↦ by simp
  | icL _ _ ih => exact strong_step1 ih fun _ _ _ v ↦ (eval_icL_eq v _ _ _).le
  | icR _ _ _ ih => exact strong_step1 ih fun _ _ _ v ↦ by simp
  | ieL Γ₁ Γ₂ φ ψ _ ih => exact strong_step1 ih fun _ _ _ v ↦ (eval_ieL_eq v Γ₁ Γ₂ φ ψ _).le
  | ieR Δ₁ Δ₂ φ ψ _ _ ih => exact strong_step1 ih fun _ _ _ v ↦ (eval_ieR_eq v _ Δ₁ Δ₂ φ ψ).le
  | cut δ _ _ _ ih₁ ih₂ => exact strong_step2 ih₁ ih₂ fun _ _ _ v ↦ eval_cut_le v δ _ _ _ _
  | andL₁ φ₁ φ₂ _ ih => exact strong_step1 ih fun _ _ _ v ↦ eval_andL₁_le v φ₁ φ₂ _ _
  | andL₂ φ₁ φ₂ _ ih => exact strong_step1 ih fun _ _ _ v ↦ eval_andL₂_le v φ₁ φ₂ _ _
  | andR φ₁ φ₂ _ _ _ ih₁ ih₂ => exact strong_step2 ih₁ ih₂ fun _ _ _ v ↦ eval_andR_le v φ₁ φ₂ _ _
  | orL φ₁ φ₂ _ _ ih₁ ih₂ => exact strong_step2 ih₁ ih₂ fun _ _ _ v ↦ eval_orL_le v φ₁ φ₂ _ _
  | orR₁ φ₁ φ₂ _ _ ih => exact strong_step1 ih fun _ _ _ v ↦ eval_orR₁_le v φ₁ φ₂ _ _
  | orR₂ φ₁ φ₂ _ _ ih => exact strong_step1 ih fun _ _ _ v ↦ eval_orR₂_le v φ₁ φ₂ _ _
  | impL φ ψ _ _ ih₁ ih₂ => exact strong_step2 ih₁ ih₂ fun _ _ _ v ↦ eval_impL_le v _ φ ψ _ _
  | impR φ ψ h _ ih =>
    exact strong_step1 ih fun H _ hC v ↦ eval_impR_le v φ ψ _ _ h fun h1 h2 ↦ hImp h1 h2 H hC
  | com _ _ _ _ _ _ hc _ _ _ _ => exact False.elim (Bool.false_ne_true (hno.symm.trans hc))

/-- **Remark 3.5 (Propositional Strong Soundness)** (`arXiv:2109.09591v1`, Section 3):
`HLK`, `HLJ`, and `HLJ'` enjoy strong soundness: any derivable hypersequent contains at least
one component sequent valid in `CL` (respectively `INT`). -/
theorem rem_3_5_prop_strong_soundness :
    (∀ G : Hypersequent P, PropHyperProves hlkRules G →
      ∃ S ∈ G, ClassicIntProvable (∅ : Set (IntFormula P)) S.toFormula) ∧
    (∀ G : Hypersequent P, PropHyperProves hljRules G →
      ∃ S ∈ G, IntProvable (∅ : Set (IntFormula P)) S.toFormula) ∧
    (∀ G : Hypersequent P, PropHyperProves hlj'Rules G →
      ∃ S ∈ G, IntProvable (∅ : Set (IntFormula P)) S.toFormula) := by
  have hInt : ∀ {r : PropHyperRules}, r.allowCom = false → r.restrictedImpR = true →
      ∀ G : Hypersequent P, PropHyperProves r G →
        ∃ S ∈ G, IntProvable (∅ : Set (IntFormula P)) S.toFormula := fun hno hrr G ⟨d⟩ ↦
    let ⟨S, hS, hv⟩ := propHyperDeriv_strong_sound hno (fun _ _ ↦ True)
      (fun h ↦ absurd h (by simp [hrr])) d
    ⟨S, hS, IntProvable.iff_forall_eval_eq_top.mpr fun H _ v _ ↦ hv H trivial v⟩
  refine ⟨fun G ⟨d⟩ ↦ ?_, hInt rfl rfl, hInt rfl rfl⟩
  obtain ⟨S, hS, hv⟩ := propHyperDeriv_strong_sound (r := hlkRules) rfl
    (fun H _ ↦ ∀ a b c : H, a ⇨ (b ⊔ c) ≤ b ⊔ (a ⇨ c)) (fun _ _ _ _ hC ↦ hC) d
  refine ⟨S, hS, ClassicIntProvable.iff_forall_eval_eq_top.mpr fun B _ v _ ↦ hv B ?_ v⟩
  intro a b c; rw [BooleanAlgebra.himp_eq, BooleanAlgebra.himp_eq]; exact le_of_eq (by ac_rfl)

/-- **Remark 3.5 (Failure of Strong Soundness with Communication / Splitting)**
(`arXiv:2109.09591v1`, Section 3): for distinct variables `p ≠ q`, the hypersequent `p ⇒ q | q ⇒ p`
is derivable in `HLJ + (com)`, `HLJ' + (com)`, `HLJ' + (rs)`, and `HLJ' + (ls)`, yet neither
component sequent is classically or intuitionistically valid. -/
theorem rem_3_5_prop_not_strong_sound {p q : P} (hpq : p ≠ q) :
    let G : Hypersequent P := [([IntFormula.var p], [IntFormula.var q]),
      ([IntFormula.var q], [IntFormula.var p])]
    PropHyperProves hljComRules G ∧ PropHyperProves hlj'ComRules G ∧
    PropSplitProves hlj'RsRules G ∧ PropSplitProves hlj'LsRules G ∧
    (∀ S ∈ G, ¬ ClassicIntProvable (∅ : Set (IntFormula P)) S.toFormula ∧
      ¬ IntProvable (∅ : Set (IntFormula P)) S.toFormula) := by
  classical
  intro G
  have hcom : PropHyperProves hljComRules G :=
    ⟨.com [] [.var q] [] [.var p] [.var q] [.var p] rfl (.id (.var q)) (.id (.var p))⟩
  have hnot_cl : ∀ S ∈ G, ¬ ClassicIntProvable (∅ : Set (IntFormula P)) S.toFormula := by
    intro S hS hc
    have hv (v : P → Bool) : S.toFormula.eval v = true := hc.eval_eq_top (modelsTheory_empty v)
    rcases show S = ([.var p], [.var q]) ∨ S = ([.var q], [.var p]) by simpa [G] using hS with
      rfl | rfl
    · simpa [Sequent.toFormula_mk, hpq.symm, BooleanAlgebra.himp_eq] using hv fun x ↦ decide (x = p)
    · simpa [Sequent.toFormula_mk, hpq, BooleanAlgebra.himp_eq] using hv fun x ↦ decide (x = q)
  exact ⟨hcom, hcom.mono hljComRules_le_hlj'ComRules, ⟨hlj'RsSwap (.var p) (.var q)⟩,
    ⟨hlj'LsSwap (.var p) (.var q)⟩, fun S hS ↦ ⟨hnot_cl S hS, fun hi ↦ hnot_cl S hS hi.toClassic⟩⟩

end Remark35

/-! ### 5. Table 1 Typographical Discrepancy Counterexamples -/

section Table1Errata
variable {P : Type u}

private lemma bool_false_refutes {φ : IntFormula P} (hf : φ.eval (fun _ : P ↦ false) = false) :
    ¬ HeytingValid Bool φ ∧ ¬ ClassicIntProvable (∅ : Set (IntFormula P)) φ ∧
      ¬ IntProvable (∅ : Set (IntFormula P)) φ :=
  have hb : ¬ HeytingValid Bool φ := fun hv ↦ Bool.false_ne_true (hf.symm.trans (hv fun _ ↦ false))
  ⟨hb, fun h ↦ hb ((heytingValid_bool_iff_classicIntProvable _).mpr h),
    fun hi ↦ hb ((heytingValid_bool_iff_classicIntProvable _).mpr hi.toClassic)⟩

/-- **Table 1 `(ie-L)` Erratum Counterexample** (`proc.tex` line 184, `arXiv:2109.09591v1`):
taking `Γ₁ = []`, `φ = ⊥`, `ψ = ⊤`, `Γ₂ = []`, and `Δ = [⊥]`, `[⊥, ⊤] ⇒ [⊥]` is `INT`- and
`CL`-valid, whereas the literal printed conclusion `[⊤, ⊤] ⇒ [⊥]` fails in `Bool`, `CL`, and
`INT`. -/
theorem errata_ieL_literal_unsound :
    let S_prem : Sequent P := ([.bot, .top], [.bot])
    let S_literal : Sequent P := ([.top, .top], [.bot])
    IntProvable (∅ : Set (IntFormula P)) S_prem.toFormula ∧ HeytingValid Bool S_prem.toFormula ∧
    ¬ HeytingValid Bool S_literal.toFormula ∧
    ¬ ClassicIntProvable (∅ : Set (IntFormula P)) S_literal.toFormula ∧
    ¬ IntProvable (∅ : Set (IntFormula P)) S_literal.toFormula := by
  intro S_prem S_literal
  have hprem : IntProvable (∅ : Set (IntFormula P)) S_prem.toFormula :=
    IntProvable.iff_forall_eval_eq_top.mpr fun _ _ v _ ↦ by
      simp [S_prem, Sequent.toFormula_mk, eval_top]
  exact ⟨hprem, (heytingValid_bool_iff_classicIntProvable _).mpr hprem.toClassic,
    bool_false_refutes (φ := S_literal.toFormula) (by
      simp [S_literal, Sequent.toFormula_mk, eval_top, BooleanAlgebra.himp_eq])⟩

/-- **Table 1 `(∧ᵢ-L)` Erratum Counterexample** (`proc.tex` line 196, `arXiv:2109.09591v1`):
taking `φ₁ = ⊤`, `φ₂ = ⊤`, `Γ = [⊥]`, and `Δ = [⊥]`, `[⊤, ⊥] ⇒ [⊥]` is derivable in `HLJ` and
`HLK`, whereas the literal printed conclusion `[⊤ ∧ ⊤] ⇒ [⊥]` (omitting `Γ`) fails in `Bool`,
`CL`, and `INT`. -/
theorem errata_andL_literal_unsound :
    let G_prem : Hypersequent P := [([.top, .bot], [.bot])]
    let G_literal : Hypersequent P := [([IntFormula.and .top .top], [.bot])]
    PropHyperProves hljRules G_prem ∧ PropHyperProves hlkRules G_prem ∧
    ¬ HeytingValid Bool G_literal.toFormula ∧
    ¬ ClassicIntProvable (∅ : Set (IntFormula P)) G_literal.toFormula ∧
    ¬ IntProvable (∅ : Set (IntFormula P)) G_literal.toFormula := by
  intro G_prem G_literal
  have hprem : PropHyperProves hljRules G_prem := ⟨.iwL .top (.bot .bot)⟩
  exact ⟨hprem, hprem.mono hljRules_le_hlkRules, bool_false_refutes (φ := G_literal.toFormula) (by
    simp [G_literal, Sequent.toFormula_mk, eval_top, BooleanAlgebra.himp_eq])⟩

end Table1Errata

end Papers.arxiv_2109_09591
