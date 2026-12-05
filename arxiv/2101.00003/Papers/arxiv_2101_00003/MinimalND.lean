module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Hermann Haeusler, "Yet another
   argument in favour of NP=CoNP", arXiv:2101.00003, https://arxiv.org/abs/2101.00003. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_00003.Defs
public import Mathlib.Data.Finset.Basic
import Mathlib.Order.Lattice.Nat

/-!
# Minimal Implicational Natural Deduction and Proposition 2 (`prop:EquivSuperSuper`)

Formalizes the purely implicational minimal logic $\mathbf{M}_{\supset}$ formula language,
Prawitz-style natural deduction proof-trees, finite-alphabet injective string encodings, and
Definitions 1--3 (`def:unlimited`, `def:FuncaoF`, `def:Superpoly`) together with the formal
refutation and sharp repair of **Proposition 2** (`\label{prop:EquivSuperSuper}`) from
Edward Hermann Haeusler, *Yet another argument in favour of NP=CoNP* (`arXiv:2101.00003`,
`Dez14-MainNPcoNP.tex:414-440`).

## Main definitions

* `Papers.«arxiv-2101.00003».MImpFormula`: purely implicational formulas of $\mathbf{M}_{\supset}$.
* `Papers.«arxiv-2101.00003».MImpND`, `MImpProofTree`: Prawitz natural deduction proof-trees for
  $\mathbf{M}_{\supset}$, with `IsClosed`, `IsNormal`, `height`, `nodeCount`, and injective
  finite-alphabet string size `proofSize`.
* `Papers.«arxiv-2101.00003».IsUnlimitedNDSet`: **Definition 1** (`\label{def:unlimited}`).
* `Papers.«arxiv-2101.00003».ndFiber`, `minNDProofSize`: **Definition 2** (`\label{def:FuncaoF}`).
* `Papers.«arxiv-2101.00003».IsSuperpolyNDSetLiteral`, `IsSuperpolyNDSet`: **Definition 3**
  (`\label{def:Superpoly}`), in both its verbatim compiled form and its charitable quantifier
  reordering.

## Main results

* `Papers.«arxiv-2101.00003».MImpND.sound`: closed $\mathbf{M}_{\supset}$ derivations are
  classical (and minimal) tautologies.
* `Papers.«arxiv-2101.00003».isSuperpolyNDSetLiteral_iff_empty`: the literal predicate of
  Definition 3 holds iff `S = ∅`.
* `Papers.«arxiv-2101.00003».exists_unlimited_closed_normal_linearHeight`: non-vacuity of the
  standing hypotheses (`IsUnlimitedNDSet` on closed, normal, linearly height-bounded trees).
* `Papers.«arxiv-2101.00003».refute_prop_equivSuperSuper_literal`: unconditional standard-axiom
  disproof of **Proposition 2** (`\label{prop:EquivSuperSuper}`, `Dez14-MainNPcoNP.tex:437-440`)
  under literal Definition 3 (even restricted to closed, normal, linearly height-bounded sets).
* `Papers.«arxiv-2101.00003».refute_prop_equivSuperSuper_charitable`: unconditional disproof of
  **Proposition 2** even under the charitable quantifier-repaired Definition 3 (via closed,
  normal Church-numeral proof-trees of a single fixed formula).
* `Papers.«arxiv-2101.00003».refute_prop_equivSuperSuper_notPolyBounded`: unconditional disproof
  even with nonempty fibers at every size `m ≥ 21` under `IsNotPolyBounded`.
* `Papers.«arxiv-2101.00003».prop_equivSuperSuper_repaired`: sharp repaired equivalence when
  charitable Definition 3, eventual fiber nonemptiness, and eventual super-polynomiality are
  all assumed.
-/

public section

namespace Papers.arxiv_2101_00003

universe u

/-! ### Purely Implicational Minimal Logic $\mathbf{M}_{\supset}$ -/

/-- Purely implicational formulas of minimal logic $\mathbf{M}_{\supset}$
(`Dez14-MainNPcoNP.tex:222, 398`). -/
inductive MImpFormula (Atom : Type u) : Type u where
  /-- Propositional variable / atom. -/
  | atom (a : Atom) : MImpFormula Atom
  /-- Implication `A ⊃ B`. -/
  | imp (A B : MImpFormula Atom) : MImpFormula Atom
  deriving DecidableEq

/-- Five-symbol finite alphabet used to serialize `MImpFormula ℕ` as unambiguous strings
(`Dez14-MainNPcoNP.tex:314-317`). -/
inductive MImpChar : Type where
  /-- Base variable letter `p`. -/
  | p
  /-- Prime suffix `'` distinguishing variables `p, p', p'', ...`. -/
  | prime
  /-- Opening parenthesis `(`. -/
  | lparen
  /-- Closing parenthesis `)`. -/
  | rparen
  /-- Implication connective `⊃`. -/
  | arrow
  deriving DecidableEq

/-- Canonical finite-alphabet string encoding of a formula in `MImpFormula ℕ`. -/
def MImpFormula.encode : MImpFormula ℕ → List MImpChar
  | .atom k => .p :: List.replicate k .prime
  | .imp A B => [.lparen] ++ A.encode ++ [.arrow] ++ B.encode ++ [.rparen]

/-- String length of a formula in `MImpFormula ℕ` (`Dez14-MainNPcoNP.tex:317`). -/
def MImpFormula.size (A : MImpFormula ℕ) : ℕ :=
  A.encode.length

@[simp]
theorem MImpFormula.size_atom (k : ℕ) : (MImpFormula.atom k).size = k + 1 := by
  simp [MImpFormula.size, MImpFormula.encode]

@[simp]
theorem MImpFormula.size_imp (A B : MImpFormula ℕ) :
    (A.imp B).size = A.size + B.size + 3 := by
  simp only [MImpFormula.size, MImpFormula.encode, List.length_append, List.length_cons,
    List.length_nil]
  omega

/-- Prefix-uniqueness of `MImpFormula.encode` for tails not beginning with `.prime`. -/
private theorem MImpFormula.encode_append_inj :
    ∀ (A B : MImpFormula ℕ) (r₁ r₂ : List MImpChar),
      r₁.head? ≠ some .prime → r₂.head? ≠ some .prime →
      A.encode ++ r₁ = B.encode ++ r₂ → A = B ∧ r₁ = r₂ := by
  intro A
  induction A with
  | atom k =>
    intro B r₁ r₂ hr₁ hr₂ h
    cases B with
    | imp B₁ B₂ =>
      simp [MImpFormula.encode] at h
    | atom j =>
      simp only [MImpFormula.encode, List.cons_append, List.cons.injEq, true_and] at h
      have hrep : ∀ (k j : ℕ) (r₁ r₂ : List MImpChar),
          r₁.head? ≠ some .prime → r₂.head? ≠ some .prime →
          List.replicate k .prime ++ r₁ = List.replicate j .prime ++ r₂ → k = j ∧ r₁ = r₂ := by
        intro k
        induction k with
        | zero =>
          intro j r₁ r₂ hr₁ _hr₂ h'
          cases j with
          | zero => simpa using h'
          | succ j' =>
            simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
              List.cons_append] at h'
            exact absurd (by simp [h']) hr₁
        | succ k' ihk =>
          intro j r₁ r₂ hr₁ hr₂ h'
          cases j with
          | zero =>
            simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
              List.cons_append] at h'
            exact absurd (by simp [← h']) hr₂
          | succ j' =>
            simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h'
            obtain ⟨hk, hr⟩ := ihk j' r₁ r₂ hr₁ hr₂ h'
            exact ⟨congrArg Nat.succ hk, hr⟩
      obtain ⟨hk, hr⟩ := hrep k j r₁ r₂ hr₁ hr₂ h
      exact ⟨congrArg MImpFormula.atom hk, hr⟩
  | imp A₁ A₂ ih₁ ih₂ =>
    intro B r₁ r₂ _hr₁ _hr₂ h
    cases B with
    | atom _ =>
      simp [MImpFormula.encode] at h
    | imp B₁ B₂ =>
      simp only [MImpFormula.encode, List.cons_append, List.append_assoc,
        List.cons.injEq, true_and] at h
      obtain ⟨h1, htail1⟩ := ih₁ B₁ _ _ (by simp) (by simp) h
      simp only [List.cons.injEq, true_and] at htail1
      obtain ⟨h2, htail2⟩ := ih₂ B₂ _ _ (by simp) (by simp) htail1
      simp only [List.cons.injEq, true_and] at htail2
      exact ⟨by rw [h1, h2], htail2⟩

/-- The finite-alphabet formula encoding `MImpFormula.encode` is injective. -/
theorem MImpFormula.encode_injective : Function.Injective MImpFormula.encode := by
  intro A B h
  exact (MImpFormula.encode_append_inj A B [] [] (by simp) (by simp) (by simpa using h)).1

/-- Boolean valuation of a purely implicational formula. -/
def MImpFormula.eval {Atom : Type u} (v : Atom → Bool) : MImpFormula Atom → Bool
  | .atom a => v a
  | .imp A B => !A.eval v || B.eval v

/-! ### Prawitz Natural Deduction Proof-Trees for $\mathbf{M}_{\supset}$ -/

/-- Prawitz-style natural deduction proof-trees for $\mathbf{M}_{\supset}$
(`Dez14-MainNPcoNP.tex:222, 414-440`): assumption leaves, implication introduction (discharging
occurrences of the introduced antecedent), and implication elimination (modus ponens). -/
inductive MImpND {Atom : Type u} : MImpFormula Atom → Type u where
  /-- Assumption leaf of formula `A`. -/
  | ass (A : MImpFormula Atom) : MImpND A
  /-- Implication introduction discharging `A` from a proof of `B`. -/
  | impI (A : MImpFormula Atom) {B : MImpFormula Atom} (π : MImpND B) : MImpND (A.imp B)
  /-- Implication elimination (modus ponens) from `A ⊃ B` and `A` to `B`. -/
  | impE {A B : MImpFormula Atom} (π₁ : MImpND (A.imp B)) (π₂ : MImpND A) : MImpND B

namespace MImpND

/-- The finset of undischarged assumptions of a derivation. -/
def openAssumptions {Atom : Type u} [DecidableEq Atom] :
    {A : MImpFormula Atom} → MImpND A → Finset (MImpFormula Atom)
  | _, .ass A => {A}
  | _, .impI A π => π.openAssumptions.erase A
  | _, .impE π₁ π₂ => π₁.openAssumptions ∪ π₂.openAssumptions

/-- A derivation is **closed** when it has no undischarged assumptions. -/
def IsClosed {Atom : Type u} [DecidableEq Atom] {A : MImpFormula Atom} (π : MImpND A) : Prop :=
  π.openAssumptions = ∅

/-- A derivation is **normal** (Prawitz 1965) when no `impI` stands immediately above the major
premise of an `impE`. -/
def IsNormal {Atom : Type u} : {A : MImpFormula Atom} → MImpND A → Prop
  | _, .ass _ => True
  | _, .impI _ π => π.IsNormal
  | _, .impE π₁ π₂ =>
    (match π₁ with
      | .impI _ _ => False
      | _ => True) ∧ π₁.IsNormal ∧ π₂.IsNormal

/-- Tree height `H(π)` of a derivation (`Dez14-MainNPcoNP.tex:119, 398`). -/
def height {Atom : Type u} : {A : MImpFormula Atom} → MImpND A → ℕ
  | _, .ass _ => 0
  | _, .impI _ π => π.height + 1
  | _, .impE π₁ π₂ => max π₁.height π₂.height + 1

/-- Number of nodes (formula occurrences / rule applications) in a derivation tree. -/
def nodeCount {Atom : Type u} : {A : MImpFormula Atom} → MImpND A → ℕ
  | _, .ass _ => 1
  | _, .impI _ π => π.nodeCount + 1
  | _, .impE π₁ π₂ => π₁.nodeCount + π₂.nodeCount + 1

/-- Soundness with open assumptions: every valuation satisfying all undischarged assumptions
satisfies the conclusion. -/
theorem sound_open {Atom : Type u} [DecidableEq Atom] {A : MImpFormula Atom} (π : MImpND A)
    (v : Atom → Bool) (h : ∀ H ∈ π.openAssumptions, H.eval v = true) : A.eval v = true := by
  induction π with
  | ass B =>
    exact h B (by simp [openAssumptions])
  | impI B π' ih =>
    simp only [MImpFormula.eval, Bool.or_eq_true, Bool.not_eq_true']
    by_cases hB : B.eval v = true
    · right
      refine ih fun H hH => ?_
      by_cases hHB : H = B
      · exact hHB ▸ hB
      · exact h H (by simp [openAssumptions, hH, hHB])
    · left
      cases hv : B.eval v
      · rfl
      · exact absurd hv hB
  | impE π₁ π₂ ih₁ ih₂ =>
    have h1 := ih₁ fun H hH => h H (by simp [openAssumptions, hH])
    have h2 := ih₂ fun H hH => h H (by simp [openAssumptions, hH])
    simp only [MImpFormula.eval, h2, Bool.not_true, Bool.false_or] at h1
    exact h1

/-- **Soundness of closed $\mathbf{M}_{\supset}$ derivations**: every closed natural deduction
proof-tree derives a propositional tautology. -/
theorem sound {Atom : Type u} [DecidableEq Atom] {A : MImpFormula Atom} {π : MImpND A}
    (hclosed : π.IsClosed) (v : Atom → Bool) : A.eval v = true :=
  π.sound_open v (by rw [hclosed]; simp)

end MImpND

/-- Nine-symbol finite alphabet for serializing `MImpND` proof-trees over `MImpFormula ℕ`. -/
inductive MImpProofChar : Type where
  /-- Formula alphabet symbol. -/
  | fchar (c : MImpChar)
  /-- Assumption-node tag. -/
  | assTag
  /-- Implication-introduction tag. -/
  | introTag
  /-- Implication-elimination tag. -/
  | elimTag
  /-- Delimiter separating a serialized formula from what follows. -/
  | sep
  deriving DecidableEq

/-- Canonical finite-alphabet serialization of an `MImpND` derivation tree. -/
def MImpND.encode : {A : MImpFormula ℕ} → MImpND A → List MImpProofChar
  | _, .ass A => [.assTag] ++ A.encode.map .fchar ++ [.sep]
  | _, .impI A π => [.introTag] ++ A.encode.map .fchar ++ [.sep] ++ π.encode
  | _, .impE π₁ π₂ => [.elimTag] ++ π₁.encode ++ π₂.encode

/-- String length `|π|` of a serialized natural deduction proof-tree
(`Dez14-MainNPcoNP.tex:317, 415`). -/
def MImpND.proofSize {A : MImpFormula ℕ} (π : MImpND A) : ℕ :=
  π.encode.length

@[simp]
theorem MImpND.proofSize_ass (A : MImpFormula ℕ) :
    (MImpND.ass A).proofSize = A.size + 2 := by
  simp [MImpND.proofSize, MImpND.encode, MImpFormula.size]

@[simp]
theorem MImpND.proofSize_impI (A : MImpFormula ℕ) {B : MImpFormula ℕ} (π : MImpND B) :
    (MImpND.impI A π).proofSize = A.size + π.proofSize + 2 := by
  simp only [MImpND.proofSize, MImpND.encode, MImpFormula.size, List.length_append,
    List.length_map, List.length_cons, List.length_nil]
  omega

@[simp]
theorem MImpND.proofSize_impE {A B : MImpFormula ℕ} (π₁ : MImpND (A.imp B)) (π₂ : MImpND A) :
    (MImpND.impE π₁ π₂).proofSize = π₁.proofSize + π₂.proofSize + 1 := by
  simp only [MImpND.proofSize, MImpND.encode, List.length_append, List.length_cons, List.length_nil]
  omega

/-- Every derivation's serialized string length is at least its node count. -/
theorem MImpND.nodeCount_le_proofSize {A : MImpFormula ℕ} (π : MImpND A) :
    π.nodeCount ≤ π.proofSize := by
  induction π with
  | ass A =>
    simp [nodeCount]
  | impI A π' ih =>
    simp only [nodeCount, proofSize_impI]
    omega
  | impE π₁ π₂ ih₁ ih₂ =>
    simp only [nodeCount, proofSize_impE]
    omega

/-- Bundled natural deduction proof-tree of $\mathbf{M}_{\supset}$ carrying its conclusion formula
and derivation (`Dez14-MainNPcoNP.tex:414-440`). -/
structure MImpProofTree where
  /-- Conclusion formula `c(T)`. -/
  conclusion : MImpFormula ℕ
  /-- Derivation tree witnessing `conclusion`. -/
  derivation : MImpND conclusion

namespace MImpProofTree

/-- String size `|T|` of a bundled proof-tree. -/
def size (T : MImpProofTree) : ℕ :=
  T.derivation.proofSize

/-- Height `H(T)` of a bundled proof-tree. -/
def height (T : MImpProofTree) : ℕ :=
  T.derivation.height

/-- Whether a bundled proof-tree has no undischarged assumptions. -/
def IsClosed (T : MImpProofTree) : Prop :=
  T.derivation.IsClosed

/-- Whether a bundled proof-tree is normal (Prawitz 1965). -/
def IsNormal (T : MImpProofTree) : Prop :=
  T.derivation.IsNormal

/-- Helper: splitting a formula-character list at the first `.sep` delimiter. -/
private theorem map_fchar_sep_inj :
    ∀ (l₁ l₂ : List MImpChar) (r₁ r₂ : List MImpProofChar),
      l₁.map MImpProofChar.fchar ++ .sep :: r₁ = l₂.map MImpProofChar.fchar ++ .sep :: r₂ →
      l₁ = l₂ ∧ r₁ = r₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ r₁ r₂ h
    cases l₂ with
    | nil => simpa using h
    | cons _ _ => simp at h
  | cons a l₁' ih =>
    intro l₂ r₁ r₂ h
    cases l₂ with
    | nil => simp at h
    | cons b l₂' =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq,
        MImpProofChar.fchar.injEq] at h
      obtain ⟨hl, hr⟩ := ih l₂' r₁ r₂ h.2
      exact ⟨by rw [h.1, hl], hr⟩

/-- Prefix-uniqueness of `MImpND.encode`. -/
private theorem encode_append_inj :
    ∀ (T₁ T₂ : MImpProofTree) (r₁ r₂ : List MImpProofChar),
      T₁.derivation.encode ++ r₁ = T₂.derivation.encode ++ r₂ → T₁ = T₂ ∧ r₁ = r₂ := by
  rintro ⟨A₁, π₁⟩
  induction π₁ with
  | ass A =>
    rintro ⟨B₁, π₂⟩ r₁ r₂ h
    cases π₂ with
    | impI _ _ => simp [MImpND.encode] at h
    | impE _ _ => simp [MImpND.encode] at h
    | ass =>
      simp only [MImpND.encode, List.cons_append, List.append_assoc,
        List.cons.injEq, true_and] at h
      obtain ⟨hEnc, hr⟩ := map_fchar_sep_inj A.encode B₁.encode r₁ r₂ h
      obtain rfl := MImpFormula.encode_injective hEnc
      exact ⟨rfl, hr⟩
  | impI A π' ih =>
    rintro ⟨B₁, π₂⟩ r₁ r₂ h
    cases π₂ with
    | ass => simp [MImpND.encode] at h
    | impE _ _ => simp [MImpND.encode] at h
    | impI B π₂' =>
      simp only [MImpND.encode, List.cons_append, List.append_assoc,
        List.cons.injEq, true_and] at h
      obtain ⟨hEnc, htail⟩ := map_fchar_sep_inj A.encode B.encode _ _ h
      obtain rfl := MImpFormula.encode_injective hEnc
      obtain ⟨hπ, hr⟩ := ih ⟨_, π₂'⟩ r₁ r₂ htail
      cases hπ
      exact ⟨rfl, hr⟩
  | impE π₁' π₁'' ih₁ ih₂ =>
    rintro ⟨B₁, π₂⟩ r₁ r₂ h
    cases π₂ with
    | ass => simp [MImpND.encode] at h
    | impI _ _ => simp [MImpND.encode] at h
    | impE π₂' π₂'' =>
      simp only [MImpND.encode, List.cons_append, List.append_assoc,
        List.cons.injEq, true_and] at h
      obtain ⟨h1, htail⟩ := ih₁ ⟨_, π₂'⟩ _ _ h
      cases h1
      obtain ⟨h2, hr⟩ := ih₂ ⟨_, π₂''⟩ r₁ r₂ htail
      cases h2
      exact ⟨rfl, hr⟩

/-- The finite-alphabet serialization of bundled `MImpProofTree`s is injective. -/
theorem encode_injective : Function.Injective (fun T : MImpProofTree => T.derivation.encode) := by
  intro T₁ T₂ h
  exact (encode_append_inj T₁ T₂ [] [] (by simpa using h)).1

end MImpProofTree

/-! ### Definitions 1, 2, and 3 (`Dez14-MainNPcoNP.tex:414-433`) -/

/-- **Definition 1 (`\label{def:unlimited}`, `Dez14-MainNPcoNP.tex:414-416`)**: a set `S` of
natural deduction proof-trees is *unlimited* iff for every `n > 0` there is `T ∈ S` with
`|T| > n`. -/
def IsUnlimitedNDSet (S : Set MImpProofTree) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ T ∈ S, n < T.size

/-- The fiber predicate `S_m(T)` (`Dez14-MainNPcoNP.tex:421`): `T ∈ S ∧ |c(T)| = m`. -/
def ndFiber (S : Set MImpProofTree) (m : ℕ) : Set MImpProofTree :=
  {T | T ∈ S ∧ T.conclusion.size = m}

/-- **Definition 2 (`\label{def:FuncaoF}`, `Dez14-MainNPcoNP.tex:420-427`)**: `F_S(0) = 0`, and
for `m > 0`, `F_S(m) = min { |T| : T ∈ S ∧ |c(T)| = m }` (totalized to `0` via `sInf` when the
fiber `S_m` is empty). -/
noncomputable def minNDProofSize (S : Set MImpProofTree) (m : ℕ) : ℕ :=
  if m = 0 then 0 else sInf (MImpProofTree.size '' ndFiber S m)

/-- If `T ∈ S` has conclusion size `m > 0`, then `minNDProofSize S m ≤ T.size`. -/
theorem minNDProofSize_le {S : Set MImpProofTree} {m : ℕ} {T : MImpProofTree}
    (hm : 0 < m) (hT : T ∈ ndFiber S m) : minNDProofSize S m ≤ T.size := by
  simp only [minNDProofSize, Nat.ne_of_gt hm, ↓reduceIte]
  exact Nat.sInf_le ⟨T, hT, rfl⟩

/-- If every `T ∈ S` with conclusion size `m > 0` satisfies `k ≤ T.size`, and the fiber is
nonempty, then `k ≤ minNDProofSize S m`. -/
theorem le_minNDProofSize {S : Set MImpProofTree} {m k : ℕ} (hm : 0 < m)
    (hne : (ndFiber S m).Nonempty) (hle : ∀ T ∈ ndFiber S m, k ≤ T.size) :
    k ≤ minNDProofSize S m := by
  simp only [minNDProofSize, Nat.ne_of_gt hm, ↓reduceIte]
  refine le_csInf (hne.image MImpProofTree.size) ?_
  rintro _ ⟨T, hT, rfl⟩
  exact hle T hT

/-- When the fiber `ndFiber S m` is empty, `minNDProofSize S m = 0`. -/
theorem minNDProofSize_eq_zero_of_empty {S : Set MImpProofTree} {m : ℕ}
    (he : ndFiber S m = ∅) : minNDProofSize S m = 0 := by
  by_cases hm : m = 0
  · simp [minNDProofSize, hm]
  · simp [minNDProofSize, hm, he]

/-- **Definition 3 (verbatim, `\label{def:Superpoly}`, `Dez14-MainNPcoNP.tex:430-433`)**:
`T ∈ S ↔ (∀ p > 0, ∃ n₀, ∀ n > n₀, |c(T)| = n ∧ |T| > n ^ p)`. -/
def IsSuperpolyNDSetLiteral (S : Set MImpProofTree) : Prop :=
  ∀ T : MImpProofTree,
    T ∈ S ↔ (∀ p : ℕ, 0 < p → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ < n → T.conclusion.size = n ∧ n ^ p < T.size)

/-- The literal predicate of Definition 3 holds if and only if `S = ∅`, because a fixed proof-tree
`T` has a fixed conclusion size `|c(T)|` that cannot equal all `n > n₀`. -/
theorem isSuperpolyNDSetLiteral_iff_empty (S : Set MImpProofTree) :
    IsSuperpolyNDSetLiteral S ↔ S = ∅ := by
  constructor
  · intro h
    ext T
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hT
    obtain ⟨n₀, hn₀⟩ := ((h T).mp hT) 1 (by omega)
    have h1 := (hn₀ (n₀ + 1) (by omega)).1
    have h2 := (hn₀ (n₀ + 2) (by omega)).1
    omega
  · rintro rfl T
    simp only [Set.mem_empty_iff_false, false_iff]
    intro h
    obtain ⟨n₀, hn₀⟩ := h 1 (by omega)
    have h1 := (hn₀ (n₀ + 1) (by omega)).1
    have h2 := (hn₀ (n₀ + 2) (by omega)).1
    omega

/-- **Definition 3 (charitable quantifier reordering)**: every proof `T ∈ S` whose conclusion
has size `n` beyond a threshold `n₀` satisfies `|T| > n ^ p`. -/
def IsSuperpolyNDSet (S : Set MImpProofTree) : Prop :=
  ∀ p : ℕ, 0 < p → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ < n → ∀ T ∈ S, T.conclusion.size = n → n ^ p < T.size

/-! ### Explicit Closed, Normal $\mathbf{M}_{\supset}$ Proof-Tree Families -/

/-- Base formula `p₀ ⊃ (p₀ ⊃ p₀)` of size `9`. -/
def baseImp : MImpFormula ℕ :=
  .imp (.atom 0) (.imp (.atom 0) (.atom 0))

/-- Family of closed-provable formulas
`ψ_k := (p₀ ⊃ (p₀ ⊃ p₀)) ⊃ (p₀ ⊃ (p_k ⊃ p₀))` of exact string length `k + 21`. -/
def psiFormula (k : ℕ) : MImpFormula ℕ :=
  .imp baseImp (.imp (.atom 0) (.imp (.atom k) (.atom 0)))

/-- Exact string length of `psiFormula k`. -/
theorem size_psiFormula (k : ℕ) : (psiFormula k).size = k + 21 := by
  simp only [psiFormula, baseImp, MImpFormula.size_imp, MImpFormula.size_atom]
  omega

/-- Balanced binary elimination tree of depth `d` deriving `p₀` from open assumptions
`{p₀ ⊃ (p₀ ⊃ p₀), p₀}`: normal, height `2 * d`, and node count `≥ 2 ^ d`. -/
def binaryTreeDeriv : (d : ℕ) → MImpND (.atom 0)
  | 0 => .ass (.atom 0)
  | d + 1 => .impE (.impE (.ass baseImp) (binaryTreeDeriv d)) (binaryTreeDeriv d)

/-- All open assumptions of `binaryTreeDeriv d` lie in `{baseImp, p₀}`. -/
theorem binaryTreeDeriv_openAssumptions_subset (d : ℕ) :
    (binaryTreeDeriv d).openAssumptions ⊆ {baseImp, .atom 0} := by
  induction d with
  | zero =>
    intro H hH
    simp only [binaryTreeDeriv, MImpND.openAssumptions, Finset.mem_singleton] at hH
    simp [hH]
  | succ d ih =>
    intro H hH
    simp only [binaryTreeDeriv, MImpND.openAssumptions, Finset.mem_union,
      Finset.mem_singleton] at hH
    rcases hH with (rfl | hH) | hH
    · simp [baseImp]
    · exact ih hH
    · exact ih hH

/-- Every balanced binary tree derivation `binaryTreeDeriv d` is normal. -/
theorem binaryTreeDeriv_isNormal (d : ℕ) : (binaryTreeDeriv d).IsNormal := by
  induction d with
  | zero => trivial
  | succ d ih =>
    exact ⟨trivial, ⟨trivial, trivial, ih⟩, ih⟩

/-- Height of `binaryTreeDeriv d` equals `2 * d`. -/
theorem binaryTreeDeriv_height (d : ℕ) : (binaryTreeDeriv d).height = 2 * d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [binaryTreeDeriv, MImpND.height, ih]
    omega

/-- Node count of `binaryTreeDeriv d` is at least `2 ^ d`. -/
theorem two_pow_le_binaryTreeDeriv_nodeCount (d : ℕ) :
    2 ^ d ≤ (binaryTreeDeriv d).nodeCount := by
  induction d with
  | zero => simp [binaryTreeDeriv, MImpND.nodeCount]
  | succ d ih =>
    simp only [binaryTreeDeriv, MImpND.nodeCount, Nat.pow_succ]
    omega

/-- Closed, normal, linearly height-bounded proof-tree of `psiFormula k` using the balanced binary
tree of depth `d`. -/
def hugePsiTree (k d : ℕ) : MImpProofTree where
  conclusion := psiFormula k
  derivation := .impI baseImp (.impI (.atom 0) (.impI (.atom k) (binaryTreeDeriv d)))

/-- `hugePsiTree k d` has no undischarged assumptions. -/
theorem hugePsiTree_isClosed (k d : ℕ) : (hugePsiTree k d).IsClosed := by
  simp only [MImpProofTree.IsClosed, hugePsiTree, MImpND.IsClosed, MImpND.openAssumptions]
  ext H
  simp only [Finset.mem_erase, Finset.notMem_empty, iff_false, not_and]
  intro h1 h2 h3 hH
  have hmem := binaryTreeDeriv_openAssumptions_subset d hH
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl
  · exact h1 rfl
  · exact h2 rfl

/-- `hugePsiTree k d` is normal. -/
theorem hugePsiTree_isNormal (k d : ℕ) : (hugePsiTree k d).IsNormal :=
  binaryTreeDeriv_isNormal d

/-- Exact height of `hugePsiTree k d`. -/
theorem hugePsiTree_height (k d : ℕ) : (hugePsiTree k d).height = 2 * d + 3 := by
  simp only [MImpProofTree.height, hugePsiTree, MImpND.height, binaryTreeDeriv_height]

/-- Serialized size of `hugePsiTree k d` is at least `2 ^ d`. -/
theorem two_pow_le_hugePsiTree_size (k d : ℕ) : 2 ^ d ≤ (hugePsiTree k d).size := by
  have h1 := two_pow_le_binaryTreeDeriv_nodeCount d
  have h2 := (hugePsiTree k d).derivation.nodeCount_le_proofSize
  have h3 : (binaryTreeDeriv d).nodeCount ≤ (hugePsiTree k d).derivation.nodeCount := by
    simp only [hugePsiTree, MImpND.nodeCount]
    omega
  exact h1.trans (h3.trans h2)

/-- Small closed, normal, constant-height proof-tree of `psiFormula k` (`λ g x y. x`). -/
def smallPsiTree (k : ℕ) : MImpProofTree where
  conclusion := psiFormula k
  derivation := .impI baseImp (.impI (.atom 0) (.impI (.atom k) (.ass (.atom 0))))

/-- `smallPsiTree k` has no undischarged assumptions. -/
theorem smallPsiTree_isClosed (k : ℕ) : (smallPsiTree k).IsClosed := by
  simp only [MImpProofTree.IsClosed, smallPsiTree, MImpND.IsClosed, MImpND.openAssumptions]
  ext H
  simp only [Finset.mem_erase, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
  intro _ h2 _ hH
  exact h2 hH

/-- `smallPsiTree k` is normal. -/
theorem smallPsiTree_isNormal (k : ℕ) : (smallPsiTree k).IsNormal := by
  simp [MImpProofTree.IsNormal, smallPsiTree, MImpND.IsNormal]

/-- Exact serialized size of `smallPsiTree k`. -/
theorem smallPsiTree_size (k : ℕ) : (smallPsiTree k).size = k + 20 := by
  change (MImpND.impI baseImp (.impI (.atom 0) (.impI (.atom k) (.ass (.atom 0))))).proofSize =
    k + 20
  simp only [MImpND.proofSize_impI, MImpND.proofSize_ass, baseImp, MImpFormula.size_imp,
    MImpFormula.size_atom]
  omega

/-- Fixed formula `(p₀ ⊃ p₀) ⊃ (p₀ ⊃ p₀)` of constant size `13`, whose Church-numeral proofs form
an unlimited set of closed, normal derivations of a single formula. -/
def churchFormula : MImpFormula ℕ :=
  .imp (.imp (.atom 0) (.atom 0)) (.imp (.atom 0) (.atom 0))

/-- Inner body of the `j`-th Church numeral deriving `p₀` from `{p₀ ⊃ p₀, p₀}`. -/
def churchBody : (j : ℕ) → MImpND (.atom 0)
  | 0 => .ass (.atom 0)
  | j + 1 => .impE (.ass (.imp (.atom 0) (.atom 0))) (churchBody j)

/-- The `j`-th Church numeral as a closed, normal $\mathbf{M}_{\supset}$ proof-tree of
`churchFormula`. -/
def churchTree (j : ℕ) : MImpProofTree where
  conclusion := churchFormula
  derivation := .impI (.imp (.atom 0) (.atom 0)) (.impI (.atom 0) (churchBody j))

/-- `churchTree j` has no undischarged assumptions. -/
theorem churchTree_isClosed (j : ℕ) : (churchTree j).IsClosed := by
  have hsub : (churchBody j).openAssumptions ⊆ {.imp (.atom 0) (.atom 0), .atom 0} := by
    induction j with
    | zero =>
      intro H hH
      simp only [churchBody, MImpND.openAssumptions, Finset.mem_singleton] at hH
      simp [hH]
    | succ j ih =>
      intro H hH
      simp only [churchBody, MImpND.openAssumptions, Finset.mem_union,
        Finset.mem_singleton] at hH
      rcases hH with rfl | hH
      · simp
      · exact ih hH
  simp only [MImpProofTree.IsClosed, churchTree, MImpND.IsClosed, MImpND.openAssumptions]
  ext H
  simp only [Finset.mem_erase, Finset.notMem_empty, iff_false, not_and]
  intro h1 h2 hH
  have hmem := hsub hH
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl
  · exact h1 rfl
  · exact h2 rfl

/-- `churchTree j` is normal. -/
theorem churchTree_isNormal (j : ℕ) : (churchTree j).IsNormal := by
  change (churchBody j).IsNormal
  induction j with
  | zero => trivial
  | succ j ih => exact ⟨trivial, trivial, ih⟩

/-- Serialized size of `churchTree j` strictly exceeds `j`. -/
theorem lt_churchTree_size (j : ℕ) : j < (churchTree j).size := by
  have hnode : j < (churchBody j).nodeCount := by
    induction j with
    | zero => simp [churchBody, MImpND.nodeCount]
    | succ j ih =>
      simp only [churchBody, MImpND.nodeCount]
      omega
  have hle := (churchTree j).derivation.nodeCount_le_proofSize
  have hup : (churchBody j).nodeCount ≤ (churchTree j).derivation.nodeCount := by
    simp only [churchTree, MImpND.nodeCount]
    omega
  exact lt_of_lt_of_le hnode (hup.trans hle)

/-! ### Standing-Hypothesis Non-Vacuity and Refutations of Proposition 2 -/

/-- The family of balanced-binary-tree proofs `{hugePsiTree k (k + 21) | k : ℕ}`: closed, normal,
linearly height-bounded, hitting every conclusion length `m ≥ 21` with size `≥ 2 ^ m`. -/
def exponentialPsiSet : Set MImpProofTree :=
  {T | ∃ k : ℕ, T = hugePsiTree k (k + 21)}

/-- `exponentialPsiSet` is unlimited (`Definition 1`). -/
theorem isUnlimitedNDSet_exponentialPsiSet : IsUnlimitedNDSet exponentialPsiSet := by
  intro n _hn
  refine ⟨hugePsiTree n (n + 21), ⟨n, rfl⟩, ?_⟩
  have h1 : n < 2 ^ (n + 21) := lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by omega) (by omega))
  exact lt_of_lt_of_le h1 (two_pow_le_hugePsiTree_size n (n + 21))

/-- Every tree in `exponentialPsiSet` is closed, normal, and linearly height-bounded. -/
theorem exponentialPsiSet_wellFormed :
    ∀ T ∈ exponentialPsiSet, T.IsClosed ∧ T.IsNormal ∧ T.height ≤ 3 * T.conclusion.size := by
  rintro _ ⟨k, rfl⟩
  refine ⟨hugePsiTree_isClosed k (k + 21), hugePsiTree_isNormal k (k + 21), ?_⟩
  rw [hugePsiTree_height]
  simp only [hugePsiTree, size_psiFormula]
  omega

/-- **Non-vacuity of the standing hypotheses of Proposition 2**: there exists an unlimited set of
closed, normal, linearly height-bounded $\mathbf{M}_{\supset}$ proof-trees
(`height ≤ 3 * |c(T)|`). -/
theorem exists_unlimited_closed_normal_linearHeight :
    ∃ S : Set MImpProofTree,
      IsUnlimitedNDSet S ∧
      (∀ T ∈ S, T.IsClosed ∧ T.IsNormal ∧ T.height ≤ 3 * T.conclusion.size) :=
  ⟨exponentialPsiSet, isUnlimitedNDSet_exponentialPsiSet, exponentialPsiSet_wellFormed⟩

/-- `minNDProofSize exponentialPsiSet` dominates `2 ^ m` for every `m ≥ 21`, hence is eventually
super-polynomial. -/
theorem isEventuallySuperpoly_minNDProofSize_exponentialPsiSet :
    IsEventuallySuperpoly (minNDProofSize exponentialPsiSet) := by
  refine isEventuallySuperpoly_of_two_pow_le (m₀ := 21) fun m hm => ?_
  have hne : (ndFiber exponentialPsiSet m).Nonempty := by
    refine ⟨hugePsiTree (m - 21) m, ⟨m - 21, by congr 1; omega⟩, ?_⟩
    simp only [hugePsiTree, size_psiFormula]
    omega
  refine le_minNDProofSize (by omega) hne ?_
  rintro _ ⟨⟨k, rfl⟩, hsz⟩
  simp only [hugePsiTree, size_psiFormula] at hsz
  have hkm : k + 21 = m := hsz
  rw [← hkm]
  exact two_pow_le_hugePsiTree_size k (k + 21)

/-- **Disproof of Proposition 2 (`\label{prop:EquivSuperSuper}`, `Dez14-MainNPcoNP.tex:437-440`)
under literal Definition 3 (`\label{def:Superpoly}`)**: even restricted to unlimited sets of
closed, normal, linearly height-bounded $\mathbf{M}_{\supset}$ proof-trees, literal Definition 3
is NOT equivalent to `IsEventuallySuperpoly (minNDProofSize S)`. -/
theorem refute_prop_equivSuperSuper_literal :
    ¬(∀ S : Set MImpProofTree,
        IsUnlimitedNDSet S →
        (∀ T ∈ S, T.IsClosed ∧ T.IsNormal ∧ T.height ≤ 3 * T.conclusion.size) →
        (IsSuperpolyNDSetLiteral S ↔ IsEventuallySuperpoly (minNDProofSize S))) := by
  intro h
  have hlit : IsSuperpolyNDSetLiteral exponentialPsiSet :=
    (h exponentialPsiSet isUnlimitedNDSet_exponentialPsiSet exponentialPsiSet_wellFormed).mpr
      isEventuallySuperpoly_minNDProofSize_exponentialPsiSet
  have hempty : exponentialPsiSet = ∅ :=
    (isSuperpolyNDSetLiteral_iff_empty exponentialPsiSet).mp hlit
  have hmem : hugePsiTree 0 21 ∈ exponentialPsiSet := ⟨0, rfl⟩
  rw [hempty] at hmem
  exact hmem

/-- **Disproof of Proposition 2 (`\label{prop:EquivSuperSuper}`) under literal Definition 3 and
`IsNotPolyBounded`**: literal Definition 3 also fails to be equivalent to `IsNotPolyBounded`. -/
theorem refute_prop_equivSuperSuper_literal_notPolyBounded :
    ¬(∀ S : Set MImpProofTree,
        IsUnlimitedNDSet S →
        (∀ T ∈ S, T.IsClosed ∧ T.IsNormal ∧ T.height ≤ 3 * T.conclusion.size) →
        (IsSuperpolyNDSetLiteral S ↔ IsNotPolyBounded (minNDProofSize S))) := by
  intro h
  have hlit : IsSuperpolyNDSetLiteral exponentialPsiSet :=
    (h exponentialPsiSet isUnlimitedNDSet_exponentialPsiSet exponentialPsiSet_wellFormed).mpr
      isEventuallySuperpoly_minNDProofSize_exponentialPsiSet.isNotPolyBounded
  have hempty : exponentialPsiSet = ∅ :=
    (isSuperpolyNDSetLiteral_iff_empty exponentialPsiSet).mp hlit
  have hmem : hugePsiTree 0 21 ∈ exponentialPsiSet := ⟨0, rfl⟩
  rw [hempty] at hmem
  exact hmem

/-- **Disproof of Proposition 2 (`\label{prop:EquivSuperSuper}`) under charitable Definition 3**:
even when Definition 3 is repaired to the charitable quantifier order (`IsSuperpolyNDSet`), the
equivalence fails for unlimited sets of closed, normal $\mathbf{M}_{\supset}$ proof-trees. The
Church-numeral set `{churchTree j | j : ℕ}` is unlimited, satisfies `IsSuperpolyNDSet` vacuously
(all conclusions have constant size `13`), yet `minNDProofSize` vanishes for all `m > 13`. -/
theorem refute_prop_equivSuperSuper_charitable :
    ¬(∀ S : Set MImpProofTree,
        IsUnlimitedNDSet S →
        (∀ T ∈ S, T.IsClosed ∧ T.IsNormal) →
        (IsSuperpolyNDSet S ↔ IsEventuallySuperpoly (minNDProofSize S))) := by
  intro h
  let S : Set MImpProofTree := {T | ∃ j : ℕ, T = churchTree j}
  have hunlim : IsUnlimitedNDSet S :=
    fun n _ => ⟨churchTree n, ⟨n, rfl⟩, lt_churchTree_size n⟩
  have hwf : ∀ T ∈ S, T.IsClosed ∧ T.IsNormal := by
    rintro _ ⟨j, rfl⟩
    exact ⟨churchTree_isClosed j, churchTree_isNormal j⟩
  have hsuper : IsSuperpolyNDSet S := by
    intro p _
    refine ⟨churchFormula.size, fun n hn _ hT hsz => ?_⟩
    obtain ⟨j, rfl⟩ := hT
    exact absurd hsz (by change churchFormula.size ≠ n; omega)
  have hF : IsEventuallySuperpoly (minNDProofSize S) := (h S hunlim hwf).mp hsuper
  have hzero : ∀ m, churchFormula.size < m → minNDProofSize S m = 0 := by
    intro m hm
    apply minNDProofSize_eq_zero_of_empty
    ext T
    simp only [ndFiber, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨j, rfl⟩
    change churchFormula.size ≠ m
    omega
  exact not_isNotPolyBounded_of_eventually_zero hzero hF.isNotPolyBounded

/-- **Disproof of Proposition 2 under `IsNotPolyBounded` even with nonempty fibers**: the
alternating set of closed, normal, linearly height-bounded proof-trees with small proofs at even
sizes `m ≥ 22` and exponential proofs at odd sizes `m ≥ 21` has nonempty fibers at every `m ≥ 21`
and non-polynomially-bounded `minNDProofSize`, yet fails `IsSuperpolyNDSet`. -/
theorem refute_prop_equivSuperSuper_notPolyBounded :
    ¬(∀ S : Set MImpProofTree,
        IsUnlimitedNDSet S →
        (∀ T ∈ S, T.IsClosed ∧ T.IsNormal ∧ T.height ≤ 3 * T.conclusion.size) →
        (∀ m ≥ 21, (ndFiber S m).Nonempty) →
        (IsSuperpolyNDSet S ↔ IsNotPolyBounded (minNDProofSize S))) := by
  intro h
  let S : Set MImpProofTree :=
    {T | ∃ k : ℕ, ((k + 21) % 2 = 0 ∧ T = smallPsiTree k) ∨
      ((k + 21) % 2 = 1 ∧ T = hugePsiTree k (k + 21))}
  have hunlim : IsUnlimitedNDSet S := by
    intro n _
    let k := 2 * n
    have hodd : (k + 21) % 2 = 1 := by omega
    refine ⟨hugePsiTree k (k + 21), ⟨k, Or.inr ⟨hodd, rfl⟩⟩, ?_⟩
    have h1 : n < 2 ^ (k + 21) := lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by omega) (by omega))
    exact lt_of_lt_of_le h1 (two_pow_le_hugePsiTree_size k (k + 21))
  have hwf : ∀ T ∈ S, T.IsClosed ∧ T.IsNormal ∧ T.height ≤ 3 * T.conclusion.size := by
    rintro _ ⟨k, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
    · refine ⟨smallPsiTree_isClosed k, smallPsiTree_isNormal k, ?_⟩
      simp only [MImpProofTree.height, smallPsiTree, MImpND.height, size_psiFormula]
      omega
    · refine ⟨hugePsiTree_isClosed k (k + 21), hugePsiTree_isNormal k (k + 21), ?_⟩
      rw [hugePsiTree_height]
      simp only [hugePsiTree, size_psiFormula]
      omega
  have hfib : ∀ m ≥ 21, (ndFiber S m).Nonempty := by
    intro m hm
    by_cases hev : m % 2 = 0
    · refine ⟨smallPsiTree (m - 21), ⟨m - 21, Or.inl ⟨by omega, rfl⟩⟩, ?_⟩
      simp only [smallPsiTree, size_psiFormula]
      omega
    · refine ⟨hugePsiTree (m - 21) m,
        ⟨m - 21, Or.inr ⟨by omega, by congr 1; omega⟩⟩, ?_⟩
      simp only [hugePsiTree, size_psiFormula]
      omega
  have hnpb : IsNotPolyBounded (minNDProofSize S) := by
    intro p hp n₀
    obtain ⟨m₀, hm₀⟩ := isEventuallySuperpoly_two_pow p hp
    let m := 2 * (max m₀ (max n₀ 21)) + 1
    have hodd : m % 2 = 1 := by omega
    have hm21 : 21 ≤ m := by omega
    have hle : 2 ^ m ≤ minNDProofSize S m := by
      refine le_minNDProofSize (by omega) (hfib m hm21) ?_
      rintro _ ⟨⟨k, ⟨hev, rfl⟩ | ⟨_, rfl⟩⟩, hsz⟩
      · simp only [smallPsiTree, size_psiFormula] at hsz
        omega
      · simp only [hugePsiTree, size_psiFormula] at hsz
        rw [← hsz]
        exact two_pow_le_hugePsiTree_size k (k + 21)
    exact ⟨m, by omega, lt_of_lt_of_le (hm₀ m (by omega)) hle⟩
  have hsuper : IsSuperpolyNDSet S := (h S hunlim hwf hfib).mpr hnpb
  obtain ⟨n₀, hn₀⟩ := hsuper 2 (by omega)
  let m := 2 * (max n₀ 21)
  have hm_gt : n₀ < m := by omega
  have hm21 : 21 ≤ m := by omega
  have hsmall : smallPsiTree (m - 21) ∈ S :=
    ⟨m - 21, Or.inl ⟨by omega, rfl⟩⟩
  have hlt := hn₀ m hm_gt (smallPsiTree (m - 21)) hsmall (by
    simp only [smallPsiTree, size_psiFormula]
    omega)
  rw [smallPsiTree_size] at hlt
  have hsq : m ^ 2 = m * m := Nat.pow_two m
  rw [hsq] at hlt
  have hm42 : 42 ≤ m := by omega
  have hbound : m - 21 + 20 ≤ m := by omega
  have hlt' : m * m < m := lt_of_lt_of_le hlt hbound
  have hle_mul : m * 1 ≤ m * m := Nat.mul_le_mul_left m (by omega)
  omega

/-- **Sharp repair of Proposition 2 (`\label{prop:EquivSuperSuper}`)**: under the charitable
quantifier order of Definition 3 (`IsSuperpolyNDSet`), eventual nonemptiness of every size fiber
`ndFiber S m`, and eventual super-polynomiality (`IsEventuallySuperpoly`), the equivalence holds. -/
theorem prop_equivSuperSuper_repaired {S : Set MImpProofTree}
    (hfib : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ < m → (ndFiber S m).Nonempty) :
    IsSuperpolyNDSet S ↔ IsEventuallySuperpoly (minNDProofSize S) := by
  obtain ⟨m₀, hm₀⟩ := hfib
  constructor
  · intro h p hp
    obtain ⟨n₀, hn₀⟩ := h p hp
    refine ⟨max n₀ m₀, fun m hm => ?_⟩
    have hm_pos : 0 < m := by omega
    have hne := hm₀ m (lt_of_le_of_lt (le_max_right _ _) hm)
    exact le_minNDProofSize hm_pos hne fun T hT =>
      Nat.succ_le_of_lt (hn₀ m (lt_of_le_of_lt (le_max_left _ _) hm) T hT.1 hT.2)
  · intro h p hp
    obtain ⟨n₀, hn₀⟩ := h p hp
    refine ⟨n₀, fun m hm T hT hsz => ?_⟩
    exact lt_of_lt_of_le (hn₀ m hm) (minNDProofSize_le (by omega) ⟨hT, hsz⟩)

end Papers.arxiv_2101_00003
