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

public import PaperLib.SetTheory.CumulativeHierarchy.RelativeHierarchy
public import PaperLib.SetTheory.CumulativeHierarchy.Hereditarily
public import PaperLib.SetTheory.CumulativeHierarchy.Reflection

/-!
# Constructive Set Theory: $\Delta_0$ Formulas, $\mathrm{CZF}^-$/$\mathrm{CZF}$ Axioms,
# and Internal Sets

This module formalizes the restricted ($\Delta_0$) formula language, the axiom systems
$\mathrm{CZF}^-$ (`Papers.arxiv_2105_07457.SetTheory.ModelsCZFMinus`) and $\mathrm{CZF}$
(`Papers.arxiv_2105_07457.SetTheory.ModelsCZF`), and the internal set-forming operations (empty
set, unordered/Kuratowski pairs, singletons, unions, restricted separation, collection images,
Cartesian products, bounded product separation, and function spaces) from Section 1 and the
Appendix of Giovanni Curi, *Constructive Strong Regularity and the extension
property of a compactification* (`arXiv:2105.07457`).

## Main declarations

- `Papers.arxiv_2105_07457.SetTheory.Delta0Formula`,
  `Papers.arxiv_2105_07457.SetTheory.Delta0Formula.Realize`: syntax and semantics of restricted
  ($\Delta_0$) formulas over `(V : Type u) [Membership V V]`.
- `Papers.arxiv_2105_07457.SetTheory.ModelsRestrictedSep`,
  `Papers.arxiv_2105_07457.SetTheory.ModelsStrongCollection`,
  `Papers.arxiv_2105_07457.SetTheory.ModelsSubsetCollection`,
  `Papers.arxiv_2105_07457.SetTheory.ModelsSetInduction`,
  `Papers.arxiv_2105_07457.SetTheory.ModelsCZFMinus`,
  `Papers.arxiv_2105_07457.SetTheory.ModelsCZF`: axiom systems $\mathrm{CZF}^-$ and
  $\mathrm{CZF}$, reusing `SatisfiesExtensionality`, `SatisfiesEmpty`, `SatisfiesPairing`,
  `SatisfiesUnion`, and `SatisfiesInfinity` on `Set.univ`.
- `Papers.arxiv_2105_07457.SetTheory.czfEmpty`, `Papers.arxiv_2105_07457.SetTheory.czfPair`,
  `Papers.arxiv_2105_07457.SetTheory.czfSingleton`,
  `Papers.arxiv_2105_07457.SetTheory.czfSUnion`, `Papers.arxiv_2105_07457.SetTheory.czfUnion`,
  `Papers.arxiv_2105_07457.SetTheory.czfRestrictedSep`,
  `Papers.arxiv_2105_07457.SetTheory.czfKuratowskiPair`,
  `Papers.arxiv_2105_07457.SetTheory.czfImage`, `Papers.arxiv_2105_07457.SetTheory.czfProd`,
  `Papers.arxiv_2105_07457.SetTheory.czfProdSep`,
  `Papers.arxiv_2105_07457.SetTheory.IsSetFunction`,
  `Papers.arxiv_2105_07457.SetTheory.IsSetSurjection`,
  `Papers.arxiv_2105_07457.SetTheory.czfFunSpace`: internal set-forming operations in
  $\mathrm{CZF}^-$ and exponentiation from Subset Collection in $\mathrm{CZF}$.

## Source correspondence

- `main.tex`:
  - Section 1 (`\label{preliminaries}`, lines 97--148):
    `Papers.arxiv_2105_07457.SetTheory.Delta0Formula`,
    `Papers.arxiv_2105_07457.SetTheory.ModelsRestrictedSep`,
    `Papers.arxiv_2105_07457.SetTheory.ModelsStrongCollection`,
    `Papers.arxiv_2105_07457.SetTheory.czfRestrictedSep`,
    `Papers.arxiv_2105_07457.SetTheory.czfImage`.
  - Appendix (`\label{CST}`, lines 870--914):
    `Papers.arxiv_2105_07457.SetTheory.ModelsSubsetCollection`,
    `Papers.arxiv_2105_07457.SetTheory.ModelsSetInduction`,
    `Papers.arxiv_2105_07457.SetTheory.ModelsCZFMinus`,
    `Papers.arxiv_2105_07457.SetTheory.ModelsCZF`,
    `Papers.arxiv_2105_07457.SetTheory.czfFunSpace`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_07457

open Set
open _root_.SetTheory

universe u

namespace SetTheory

/-! ### Restricted ($\Delta_0$) set-theory formulas -/

/-- Restricted ($\Delta_0$) formulas in the language of set theory with `n` free variables,
allowing only bounded universal and bounded existential quantification. -/
inductive Delta0Formula : ℕ → Type where
  /-- Atomic membership `xᵢ ∈ xⱼ`. -/
  | mem {n : ℕ} (i j : Fin n) : Delta0Formula n
  /-- Atomic equality `xᵢ = xⱼ`. -/
  | eq {n : ℕ} (i j : Fin n) : Delta0Formula n
  /-- Falsity `⊥`. -/
  | bot {n : ℕ} : Delta0Formula n
  /-- Implication `φ → ψ`. -/
  | imp {n : ℕ} (φ ψ : Delta0Formula n) : Delta0Formula n
  /-- Conjunction `φ ∧ ψ`. -/
  | and {n : ℕ} (φ ψ : Delta0Formula n) : Delta0Formula n
  /-- Disjunction `φ ∨ ψ`. -/
  | or {n : ℕ} (φ ψ : Delta0Formula n) : Delta0Formula n
  /-- Bounded universal quantification `∀ x ∈ x_b, φ(x, ...)`. -/
  | allMem {n : ℕ} (b : Fin n) (φ : Delta0Formula (n + 1)) : Delta0Formula n
  /-- Bounded existential quantification `∃ x ∈ x_b, φ(x, ...)`. -/
  | exMem {n : ℕ} (b : Fin n) (φ : Delta0Formula (n + 1)) : Delta0Formula n
  deriving DecidableEq

/-- Semantics of a restricted (`Delta0Formula`) formula in `(V, ∈)` under variable assignment
`xs : Fin n → V`, where bounded quantifiers bind index `0` via `Fin.cons`. -/
def Delta0Formula.Realize (V : Type u) [Membership V V] :
    {n : ℕ} → Delta0Formula n → (Fin n → V) → Prop
  | _, .mem i j, xs => xs i ∈ xs j
  | _, .eq i j, xs => xs i = xs j
  | _, .bot, _ => False
  | _, .imp φ ψ, xs => φ.Realize V xs → ψ.Realize V xs
  | _, .and φ ψ, xs => φ.Realize V xs ∧ ψ.Realize V xs
  | _, .or φ ψ, xs => φ.Realize V xs ∨ ψ.Realize V xs
  | _, .allMem b φ, xs => ∀ x : V, x ∈ xs b → φ.Realize V (Fin.cons x xs)
  | _, .exMem b φ, xs => ∃ x : V, x ∈ xs b ∧ φ.Realize V (Fin.cons x xs)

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
private lemma finCons7 {α : Type u} {n : ℕ} (x : α) (xs : Fin (n + 7) → α) :
    (Fin.cons x xs : Fin (n + 8) → α) 7 = xs 6 := rfl
private lemma finCons8 {α : Type u} {n : ℕ} (x : α) (xs : Fin (n + 8) → α) :
    (Fin.cons x xs : Fin (n + 9) → α) 8 = xs 7 := rfl

private lemma fin_cons_comp_lift {V : Type u} {m n : ℕ} (x : V) (xs : Fin n → V)
    (ρ : Fin m → Fin n) :
    Fin.cons x xs ∘ Fin.cons 0 (fun i ↦ (ρ i).succ) = Fin.cons x (xs ∘ ρ) := by
  ext i; exact Fin.cases rfl (fun _ ↦ rfl) i

private lemma fin_cons_comp_unpack {V : Type u} {n : ℕ} (y x t s : V) (xs : Fin n → V) :
    Fin.cons y (Fin.cons x (Fin.cons t (Fin.cons s xs))) ∘
      Fin.cons 1 (Fin.cons 0 fun i ↦ i.succ.succ.succ.succ) =
    Fin.cons x (Fin.cons y xs) := by
  ext i; exact Fin.cases rfl (Fin.cases rfl (fun _ ↦ rfl)) i

private lemma fin_cons_comp_triple {V : Type u} {n : ℕ} (x t q : V) (xs : Fin n → V) :
    Fin.cons x (Fin.cons t (Fin.cons q xs)) ∘ Fin.cons 0 (fun i ↦ i.succ.succ.succ) =
      Fin.cons x xs := by
  ext i; exact Fin.cases rfl (fun _ ↦ rfl) i

private lemma fin_cons_comp_drop2 {V : Type u} {n : ℕ} (x y p : V) (xs : Fin n → V) :
    Fin.cons x (Fin.cons y (Fin.cons p xs)) ∘ Fin.cons 0 (Fin.cons 1 fun i ↦ i.succ.succ.succ) =
      Fin.cons x (Fin.cons y xs) := by
  ext i; exact Fin.cases rfl (Fin.cases rfl (fun _ ↦ rfl)) i

namespace Delta0Formula

section RealizeLemmas

variable {V : Type u} [Membership V V]

@[simp, grind =] theorem realize_mem {n : ℕ} (i j : Fin n) (xs : Fin n → V) :
    (mem i j).Realize V xs ↔ xs i ∈ xs j := Iff.rfl
@[simp, grind =] theorem realize_eq {n : ℕ} (i j : Fin n) (xs : Fin n → V) :
    (eq i j).Realize V xs ↔ xs i = xs j := Iff.rfl
@[simp, grind =] theorem realize_bot {n : ℕ} (xs : Fin n → V) :
    (bot : Delta0Formula n).Realize V xs ↔ False := Iff.rfl
@[simp, grind =] theorem realize_imp {n : ℕ} (φ ψ : Delta0Formula n) (xs : Fin n → V) :
    (imp φ ψ).Realize V xs ↔ (φ.Realize V xs → ψ.Realize V xs) := Iff.rfl
@[simp, grind =] theorem realize_and {n : ℕ} (φ ψ : Delta0Formula n) (xs : Fin n → V) :
    (and φ ψ).Realize V xs ↔ (φ.Realize V xs ∧ ψ.Realize V xs) := Iff.rfl
@[simp, grind =] theorem realize_or {n : ℕ} (φ ψ : Delta0Formula n) (xs : Fin n → V) :
    (or φ ψ).Realize V xs ↔ (φ.Realize V xs ∨ ψ.Realize V xs) := Iff.rfl
@[simp, grind =] theorem realize_allMem {n : ℕ} (b : Fin n) (φ : Delta0Formula (n + 1))
    (xs : Fin n → V) :
    (allMem b φ).Realize V xs ↔ ∀ x : V, x ∈ xs b → φ.Realize V (Fin.cons x xs) := Iff.rfl
@[simp, grind =] theorem realize_exMem {n : ℕ} (b : Fin n) (φ : Delta0Formula (n + 1))
    (xs : Fin n → V) :
    (exMem b φ).Realize V xs ↔ ∃ x : V, x ∈ xs b ∧ φ.Realize V (Fin.cons x xs) := Iff.rfl

/-- Negation `¬ φ` of a restricted formula, defined as `φ → ⊥`. -/
def neg {n : ℕ} (φ : Delta0Formula n) : Delta0Formula n := imp φ bot

@[simp, grind =] theorem realize_neg {n : ℕ} (φ : Delta0Formula n) (xs : Fin n → V) :
    φ.neg.Realize V xs ↔ ¬ φ.Realize V xs := Iff.rfl

/-- Reindexing free variables of a restricted formula along `ρ : Fin m → Fin n`. -/
def reindex : {m n : ℕ} → (Fin m → Fin n) → Delta0Formula m → Delta0Formula n
  | _, _, ρ, .mem i j => .mem (ρ i) (ρ j)
  | _, _, ρ, .eq i j => .eq (ρ i) (ρ j)
  | _, _, _, .bot => .bot
  | _, _, ρ, .imp φ ψ => .imp (φ.reindex ρ) (ψ.reindex ρ)
  | _, _, ρ, .and φ ψ => .and (φ.reindex ρ) (ψ.reindex ρ)
  | _, _, ρ, .or φ ψ => .or (φ.reindex ρ) (ψ.reindex ρ)
  | _, _, ρ, .allMem b φ => .allMem (ρ b) (φ.reindex (Fin.cons 0 fun i ↦ (ρ i).succ))
  | _, _, ρ, .exMem b φ => .exMem (ρ b) (φ.reindex (Fin.cons 0 fun i ↦ (ρ i).succ))

/-- Semantics of reindexing free variables in a restricted formula. -/
@[simp]
theorem realize_reindex :
    ∀ {m n : ℕ} (ρ : Fin m → Fin n) (φ : Delta0Formula m) (xs : Fin n → V),
      (φ.reindex ρ).Realize V xs ↔ φ.Realize V (xs ∘ ρ)
  | _, _, ρ, .mem i j, xs => by simp [reindex]
  | _, _, ρ, .eq i j, xs => by simp [reindex]
  | _, _, _, .bot, _ => by simp [reindex]
  | _, _, ρ, .imp φ ψ, xs => by simp [reindex, realize_reindex ρ φ xs, realize_reindex ρ ψ xs]
  | _, _, ρ, .and φ ψ, xs => by simp [reindex, realize_reindex ρ φ xs, realize_reindex ρ ψ xs]
  | _, _, ρ, .or φ ψ, xs => by simp [reindex, realize_reindex ρ φ xs, realize_reindex ρ ψ xs]
  | _, _, ρ, .allMem b φ, xs => by
      simp only [reindex, realize_allMem, Function.comp_apply]
      refine forall_congr' fun x ↦ imp_congr_right fun _ ↦ ?_
      rw [realize_reindex _ φ (Fin.cons x xs), fin_cons_comp_lift]
  | _, _, ρ, .exMem b φ, xs => by
      simp only [reindex, realize_exMem, Function.comp_apply]
      refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
      rw [realize_reindex _ φ (Fin.cons x xs), fin_cons_comp_lift]

/-- Restricted formula expressing `∀ z ∈ xs a, z ∈ xs b`. -/
def subset {n : ℕ} (a b : Fin n) : Delta0Formula n :=
  (allMem 0 (mem 0 2)).reindex ![a, b]

@[simp, grind =] theorem realize_subset {n : ℕ} (a b : Fin n) (xs : Fin n → V) :
    (subset a b).Realize V xs ↔ ∀ z : V, z ∈ xs a → z ∈ xs b := by
  simp [subset, finCons2]

/-- Restricted formula expressing `IsKuratowskiPair (xs p) (xs a) (xs b)`. -/
def kuratowskiPair {n : ℕ} (p a b : Fin n) : Delta0Formula n :=
  (exMem 0 <| exMem 1 <|
    and (allMem 1 (eq 0 4)) <| and (mem 3 1) <|
    and (allMem 0 (or (eq 0 4) (eq 0 5))) <| and (mem 3 0) <| and (mem 4 0) <|
    (allMem 2 (or (eq 0 2) (eq 0 1)))).reindex ![p, a, b]

@[simp, grind =]
theorem realize_kuratowskiPair {n : ℕ} (p a b : Fin n) (xs : Fin n → V) :
    (kuratowskiPair p a b).Realize V xs ↔ IsKuratowskiPair (xs p) (xs a) (xs b) := by
  rw [kuratowskiPair, realize_reindex, isKuratowskiPair_def]
  simp only [realize_exMem, realize_and, realize_allMem, realize_eq, realize_mem, realize_or,
    Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    finCons1, finCons2, finCons3, finCons4, finCons5]
  constructor
  · rintro ⟨s, hsp, t, htp, hs₁, hs₂, ht₁, ht₂, ht₃, hp⟩
    exact ⟨s, t, fun z ↦ ⟨hs₁ z, fun hza ↦ hza ▸ hs₂⟩,
      fun z ↦ ⟨ht₁ z, fun hz ↦ hz.elim (· ▸ ht₂) (· ▸ ht₃)⟩,
      fun z ↦ ⟨hp z, fun hz ↦ hz.elim (· ▸ hsp) (· ▸ htp)⟩⟩
  · rintro ⟨s, t, hs, ht, hp⟩
    exact ⟨s, (hp s).mpr (Or.inl rfl), t, (hp t).mpr (Or.inr rfl),
      fun z hzs ↦ (hs z).mp hzs, (hs _).mpr rfl,
      fun z hzt ↦ (ht z).mp hzt, (ht _).mpr (Or.inl rfl), (ht _).mpr (Or.inr rfl),
      fun z hzp ↦ (hp z).mp hzp⟩

/-- Restricted formula expressing `∃ b : V, IsKuratowskiPair (xs p) (xs a) b`. -/
def isFirstProj {n : ℕ} (p a : Fin n) : Delta0Formula n :=
  (exMem 0 <| exMem 0 <| kuratowskiPair 2 3 0).reindex ![p, a]

@[simp, grind =]
theorem realize_isFirstProj {n : ℕ} (p a : Fin n) (xs : Fin n → V) :
    (isFirstProj p a).Realize V xs ↔ ∃ b : V, IsKuratowskiPair (xs p) (xs a) b := by
  rw [isFirstProj, realize_reindex]
  simp only [realize_exMem, realize_kuratowskiPair, Function.comp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, finCons2, finCons3]
  refine ⟨fun ⟨_, _, b, _, h⟩ ↦ ⟨b, h⟩, fun ⟨b, h⟩ ↦ ?_⟩
  rcases (isKuratowskiPair_def (xs p) (xs a) b).mp h with ⟨_, t, _, ht, hp⟩
  exact ⟨t, (hp t).mpr (Or.inr rfl), b, (ht b).mpr (Or.inr rfl), h⟩

/-- Restricted formula expressing `∃ a : V, IsKuratowskiPair (xs p) a (xs b)`. -/
def isSecondProj {n : ℕ} (p b : Fin n) : Delta0Formula n :=
  (exMem 0 <| exMem 0 <| kuratowskiPair 2 0 3).reindex ![p, b]

@[simp, grind =]
theorem realize_isSecondProj {n : ℕ} (p b : Fin n) (xs : Fin n → V) :
    (isSecondProj p b).Realize V xs ↔ ∃ a : V, IsKuratowskiPair (xs p) a (xs b) := by
  rw [isSecondProj, realize_reindex]
  simp only [realize_exMem, realize_kuratowskiPair, Function.comp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, finCons2, finCons3]
  refine ⟨fun ⟨_, _, a, _, h⟩ ↦ ⟨a, h⟩, fun ⟨a, h⟩ ↦ ?_⟩
  rcases (isKuratowskiPair_def (xs p) a (xs b)).mp h with ⟨s, _, hs, _, hp⟩
  exact ⟨s, (hp s).mpr (Or.inl rfl), a, (hs a).mpr rfl, h⟩

/-- Restricted formula unpacking a Kuratowski pair `xs p = ⟨x, y⟩` inside `ψ x y`. -/
def exUnpackPair {n : ℕ} (p : Fin n) (ψ : Delta0Formula (n + 2)) : Delta0Formula n :=
  exMem p <| exMem p.succ <| exMem 1 <| exMem 1 <|
    and (kuratowskiPair p.succ.succ.succ.succ 1 0)
      (ψ.reindex (Fin.cons 1 (Fin.cons 0 fun i ↦ i.succ.succ.succ.succ)))

@[simp, grind =]
theorem realize_exUnpackPair {n : ℕ} (p : Fin n) (ψ : Delta0Formula (n + 2)) (xs : Fin n → V) :
    (exUnpackPair p ψ).Realize V xs ↔
      ∃ x y : V, IsKuratowskiPair (xs p) x y ∧ ψ.Realize V (Fin.cons x (Fin.cons y xs)) := by
  rw [exUnpackPair]
  simp only [realize_exMem, realize_and, realize_kuratowskiPair, realize_reindex,
    Fin.cons_zero, Fin.cons_succ, fin_cons_comp_unpack]
  constructor
  · rintro ⟨_, _, _, _, x, _, y, _, hkp, hψ⟩; exact ⟨x, y, hkp, hψ⟩
  · rintro ⟨x, y, hkp, hψ⟩
    rcases (isKuratowskiPair_def (xs p) x y).mp hkp with ⟨s, t, hs, ht, hp⟩
    exact ⟨s, (hp s).mpr (Or.inl rfl), t, (hp t).mpr (Or.inr rfl),
      x, (hs x).mpr rfl, y, (ht y).mpr (Or.inr rfl), hkp, hψ⟩

/-- Restricted formula universally quantifying over components `x, y` of `xs p = ⟨x, y⟩`. -/
def allUnpackPair {n : ℕ} (p : Fin n) (ψ : Delta0Formula (n + 2)) : Delta0Formula n :=
  allMem p <| allMem p.succ <| allMem 1 <| allMem 1 <|
    imp (kuratowskiPair p.succ.succ.succ.succ 1 0)
      (ψ.reindex (Fin.cons 1 (Fin.cons 0 fun i ↦ i.succ.succ.succ.succ)))

@[simp, grind =]
theorem realize_allUnpackPair {n : ℕ} (p : Fin n) (ψ : Delta0Formula (n + 2)) (xs : Fin n → V) :
    (allUnpackPair p ψ).Realize V xs ↔
      ∀ x y : V, IsKuratowskiPair (xs p) x y → ψ.Realize V (Fin.cons x (Fin.cons y xs)) := by
  rw [allUnpackPair]
  simp only [realize_allMem, realize_imp, realize_kuratowskiPair, realize_reindex,
    Fin.cons_zero, Fin.cons_succ, fin_cons_comp_unpack]
  constructor
  · intro h x y hkp
    rcases (isKuratowskiPair_def (xs p) x y).mp hkp with ⟨s, t, hs, ht, hp⟩
    exact h s ((hp s).mpr (Or.inl rfl)) t ((hp t).mpr (Or.inr rfl))
      x ((hs x).mpr rfl) y ((ht y).mpr (Or.inr rfl)) hkp
  · exact fun h _ _ _ _ x _ y _ hkp ↦ h x y hkp

/-- Restricted formula expressing `∃ y : V, (∃ q ∈ xs rel, IsKuratowskiPair q (xs a) y) ∧ ψ y`. -/
def exPairSnd {n : ℕ} (rel a : Fin n) (ψ : Delta0Formula (n + 1)) : Delta0Formula n :=
  exMem rel <| exMem 0 <| exMem 0 <|
    and (kuratowskiPair 2 a.succ.succ.succ 0)
      (ψ.reindex (Fin.cons 0 fun i ↦ i.succ.succ.succ))

@[simp, grind =]
theorem realize_exPairSnd {n : ℕ} (rel a : Fin n) (ψ : Delta0Formula (n + 1)) (xs : Fin n → V) :
    (exPairSnd rel a ψ).Realize V xs ↔
      ∃ y : V, (∃ q : V, q ∈ xs rel ∧ IsKuratowskiPair q (xs a) y) ∧
        ψ.Realize V (Fin.cons y xs) := by
  rw [exPairSnd]
  simp only [realize_exMem, realize_and, realize_kuratowskiPair, realize_reindex,
    Fin.cons_zero, Fin.cons_succ, finCons2, fin_cons_comp_triple]
  constructor
  · rintro ⟨q, hq, _, _, y, _, hkp, hψ⟩; exact ⟨y, ⟨q, hq, hkp⟩, hψ⟩
  · rintro ⟨y, ⟨q, hq, hkp⟩, hψ⟩
    rcases (isKuratowskiPair_def q (xs a) y).mp hkp with ⟨_, t, _, ht, hp⟩
    exact ⟨q, hq, t, (hp t).mpr (Or.inr rfl), y, (ht y).mpr (Or.inr rfl), hkp, hψ⟩

/-- Restricted formula expressing `∃ x : V, (∃ q ∈ xs rel, IsKuratowskiPair q x (xs b)) ∧ ψ x`. -/
def exPairFst {n : ℕ} (rel b : Fin n) (ψ : Delta0Formula (n + 1)) : Delta0Formula n :=
  exMem rel <| exMem 0 <| exMem 0 <|
    and (kuratowskiPair 2 0 b.succ.succ.succ)
      (ψ.reindex (Fin.cons 0 fun i ↦ i.succ.succ.succ))

@[simp, grind =]
theorem realize_exPairFst {n : ℕ} (rel b : Fin n) (ψ : Delta0Formula (n + 1)) (xs : Fin n → V) :
    (exPairFst rel b ψ).Realize V xs ↔
      ∃ x : V, (∃ q : V, q ∈ xs rel ∧ IsKuratowskiPair q x (xs b)) ∧
        ψ.Realize V (Fin.cons x xs) := by
  rw [exPairFst]
  simp only [realize_exMem, realize_and, realize_kuratowskiPair, realize_reindex,
    Fin.cons_zero, Fin.cons_succ, finCons2, fin_cons_comp_triple]
  constructor
  · rintro ⟨q, hq, _, _, x, _, hkp, hψ⟩; exact ⟨x, ⟨q, hq, hkp⟩, hψ⟩
  · rintro ⟨x, ⟨q, hq, hkp⟩, hψ⟩
    rcases (isKuratowskiPair_def q x (xs b)).mp hkp with ⟨s, _, hs, _, hp⟩
    exact ⟨q, hq, s, (hp s).mpr (Or.inl rfl), x, (hs x).mpr rfl, hkp, hψ⟩

end RealizeLemmas

end Delta0Formula

/-! ### Axioms of $\mathrm{CZF}^-$ and $\mathrm{CZF}$ -/

section Axioms

variable (V : Type u) [Membership V V]

/-- Restricted Separation scheme in `(V, ∈)`: every bounded (`Delta0Formula`) subclass of a set
in `V` is a set in `V`. -/
def ModelsRestrictedSep : Prop :=
  ∀ (n : ℕ) (φ : Delta0Formula (n + 1)) (a : V) (p : Fin n → V),
    ∃ b : V, ∀ y : V, y ∈ b ↔ y ∈ a ∧ φ.Realize V (Fin.cons y p)

/-- Strong Collection scheme in `(V, ∈)`: every total class relation on a set `a : V` is
simultaneously reflected into a codomain set `b : V`. -/
def ModelsStrongCollection : Prop :=
  ∀ (P : V → V → Prop) (a : V),
    (∀ x : V, x ∈ a → ∃ y : V, P x y) →
    ∃ b : V, (∀ x : V, x ∈ a → ∃ y : V, y ∈ b ∧ P x y) ∧
      (∀ y : V, y ∈ b → ∃ x : V, x ∈ a ∧ P x y)

/-- Subset Collection scheme in `(V, ∈)`: for any relation `P x y u` and sets `a b : V`, there is
a set `c : V` collecting total witness subsets `d ∈ c` uniformly across parameters `u : V`. -/
def ModelsSubsetCollection : Prop :=
  ∀ (P : V → V → V → Prop) (a b : V),
    ∃ c : V, ∀ u : V,
      (∀ x : V, x ∈ a → ∃ y : V, y ∈ b ∧ P x y u) →
      ∃ d : V, d ∈ c ∧
        (∀ x : V, x ∈ a → ∃ y : V, y ∈ d ∧ P x y u) ∧
        (∀ y : V, y ∈ d → ∃ x : V, x ∈ a ∧ P x y u)

/-- Set Induction scheme in `(V, ∈)`: structural induction along membership `∈`. -/
def ModelsSetInduction : Prop :=
  ∀ (P : V → Prop), (∀ a : V, (∀ x : V, x ∈ a → P x) → P a) → ∀ a : V, P a

/-- A universe `(V, ∈)` satisfies $\mathrm{CZF}^-$ (Constructive Zermelo–Fraenkel Set Theory
without Subset Collection). -/
structure ModelsCZFMinus : Prop where
  /-- Axiom of Extensionality on `Set.univ : Set V`. -/
  extensionality : SatisfiesExtensionality (univ : Set V)
  /-- Axiom of Empty Set on `Set.univ : Set V`. -/
  empty : SatisfiesEmpty (univ : Set V)
  /-- Axiom of Pairing on `Set.univ : Set V`. -/
  pairing : SatisfiesPairing (univ : Set V)
  /-- Axiom of Union on `Set.univ : Set V`. -/
  union : SatisfiesUnion (univ : Set V)
  /-- Restricted ($\Delta_0$) Separation scheme on `V`. -/
  restrictedSep : ModelsRestrictedSep V
  /-- Strong Collection scheme on `V`. -/
  strongCollection : ModelsStrongCollection V
  /-- Axiom of Infinity on `Set.univ : Set V`. -/
  infinity : SatisfiesInfinity (univ : Set V)
  /-- Set Induction scheme on `V`. -/
  setInduction : ModelsSetInduction V

theorem modelsCZFMinus_iff :
    ModelsCZFMinus V ↔
      SatisfiesExtensionality (univ : Set V) ∧ SatisfiesEmpty (univ : Set V) ∧
      SatisfiesPairing (univ : Set V) ∧ SatisfiesUnion (univ : Set V) ∧
      ModelsRestrictedSep V ∧ ModelsStrongCollection V ∧
      SatisfiesInfinity (univ : Set V) ∧ ModelsSetInduction V :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- A universe `(V, ∈)` satisfies $\mathrm{CZF}$ (Constructive Zermelo–Fraenkel Set Theory,
extending $\mathrm{CZF}^-$ with Subset Collection). -/
structure ModelsCZF : Prop extends ModelsCZFMinus V where
  /-- Subset Collection scheme on `V`. -/
  subsetCollection : ModelsSubsetCollection V

theorem modelsCZF_iff :
    ModelsCZF V ↔ ModelsCZFMinus V ∧ ModelsSubsetCollection V :=
  ⟨fun h ↦ ⟨h.toModelsCZFMinus, h.subsetCollection⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

end Axioms

/-! ### Internal set-forming operations in $\mathrm{CZF}^-$ and $\mathrm{CZF}$ -/

section InternalCZF

variable {V : Type u} [Membership V V] (hV : ModelsCZFMinus V)

include hV in
/-- Ambient extensionality in a $\mathrm{CZF}^-$ universe `V`. -/
theorem ModelsCZFMinus.ext {x y : V} (h : ∀ z : V, z ∈ x ↔ z ∈ y) : x = y :=
  hV.extensionality x trivial y trivial fun z _ ↦ h z

include hV in
/-- No set is a member of itself in a $\mathrm{CZF}^-$ universe `V` (by Set Induction). -/
theorem ModelsCZFMinus.notMem_self (a : V) : a ∉ a :=
  hV.setInduction (fun x ↦ x ∉ x) (fun _ ih hself ↦ ih _ hself hself) a

include hV in
/-- The Axiom of Infinity implies the inhabited upward-unbounded form
`∃ a, (∃ x, x ∈ a) ∧ ∀ x ∈ a, ∃ y ∈ a, x ∈ y`. -/
theorem ModelsCZFMinus.infinity_upward :
    ∃ a : V, (∃ x : V, x ∈ a) ∧ ∀ x : V, x ∈ a → ∃ y : V, y ∈ a ∧ x ∈ y := by
  obtain ⟨I, -, ⟨e, -, heI, _⟩, hsucc⟩ := hV.infinity
  refine ⟨I, ⟨e, heI⟩, fun x hxI ↦ ?_⟩
  obtain ⟨s, -, hsI, hs⟩ := hsucc x trivial hxI
  exact ⟨s, hsI, (hs x trivial).mpr (Or.inr rfl)⟩

/-- The unique empty set in a $\mathrm{CZF}^-$ universe `V`. -/
noncomputable def czfEmpty : V := Classical.choose hV.empty

/-- No element belongs to `czfEmpty hV`. -/
theorem notMem_czfEmpty (z : V) : z ∉ czfEmpty hV :=
  (Classical.choose_spec hV.empty).2 z trivial

/-- The unordered pair `{x, y}` in a $\mathrm{CZF}^-$ universe `V`. -/
noncomputable def czfPair (x y : V) : V :=
  Classical.choose (hV.pairing x trivial y trivial)

@[simp, grind =] theorem mem_czfPair_iff {x y z : V} : z ∈ czfPair hV x y ↔ z = x ∨ z = y :=
  (Classical.choose_spec (hV.pairing x trivial y trivial)).2 z trivial

/-- The singleton `{x}` in a $\mathrm{CZF}^-$ universe `V`. -/
noncomputable def czfSingleton (x : V) : V := czfPair hV x x

@[simp, grind =] theorem mem_czfSingleton_iff {x z : V} : z ∈ czfSingleton hV x ↔ z = x := by
  simp [czfSingleton]

/-- The union `⋃ x` in a $\mathrm{CZF}^-$ universe `V`. -/
noncomputable def czfSUnion (x : V) : V := Classical.choose (hV.union x trivial)

@[simp, grind =] theorem mem_czfSUnion_iff {x z : V} :
    z ∈ czfSUnion hV x ↔ ∃ y : V, y ∈ x ∧ z ∈ y := by
  simpa [czfSUnion] using (Classical.choose_spec (hV.union x trivial)).2 z trivial

/-- The binary union `x ∪ y` in a $\mathrm{CZF}^-$ universe `V`. -/
noncomputable def czfUnion (x y : V) : V := czfSUnion hV (czfPair hV x y)

@[simp, grind =] theorem mem_czfUnion_iff {x y z : V} :
    z ∈ czfUnion hV x y ↔ z ∈ x ∨ z ∈ y := by
  simp [czfUnion]

/-- Restricted ($\Delta_0$) separation `{y ∈ a | φ(y, p)}` in a $\mathrm{CZF}^-$ universe `V`. -/
noncomputable def czfRestrictedSep {n : ℕ} (φ : Delta0Formula (n + 1)) (a : V) (p : Fin n → V) :
    V :=
  Classical.choose (hV.restrictedSep n φ a p)

@[simp, grind =] theorem mem_czfRestrictedSep_iff {n : ℕ} {φ : Delta0Formula (n + 1)} {a : V}
    {p : Fin n → V} {y : V} :
    y ∈ czfRestrictedSep hV φ a p ↔ y ∈ a ∧ φ.Realize V (Fin.cons y p) :=
  Classical.choose_spec (hV.restrictedSep n φ a p) y

/-- The Kuratowski ordered pair `{{a}, {a, b}}` inside a $\mathrm{CZF}^-$ universe `V`. -/
noncomputable def czfKuratowskiPair (a b : V) : V :=
  czfPair hV (czfSingleton hV a) (czfPair hV a b)

/-- `czfKuratowskiPair hV a b` satisfies `IsKuratowskiPair`. -/
theorem isKuratowskiPair_czfKuratowskiPair (a b : V) :
    IsKuratowskiPair (czfKuratowskiPair hV a b) a b :=
  ⟨czfSingleton hV a, czfPair hV a b,
    fun _ ↦ mem_czfSingleton_iff hV, fun _ ↦ mem_czfPair_iff hV, fun _ ↦ mem_czfPair_iff hV⟩

theorem isKuratowskiPair_iff_eq_czf {p a b : V} :
    IsKuratowskiPair p a b ↔ p = czfKuratowskiPair hV a b := by
  constructor
  · rintro ⟨s, t, hs, ht, hp⟩
    have hs_eq : s = czfSingleton hV a := hV.ext fun z ↦ by simp [hs]
    have ht_eq : t = czfPair hV a b := hV.ext fun z ↦ by simp [ht]
    exact hV.ext fun z ↦ by simp [hp, hs_eq, ht_eq, czfKuratowskiPair]
  · rintro rfl; exact isKuratowskiPair_czfKuratowskiPair hV a b

theorem czfKuratowskiPair_inj {a₁ b₁ a₂ b₂ : V}
    (h : czfKuratowskiPair hV a₁ b₁ = czfKuratowskiPair hV a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hs_mem : czfSingleton hV a₁ ∈ czfKuratowskiPair hV a₂ b₂ :=
    h ▸ (mem_czfPair_iff hV).mpr (Or.inl rfl)
  have ht_mem : czfPair hV a₁ b₁ ∈ czfKuratowskiPair hV a₂ b₂ :=
    h ▸ (mem_czfPair_iff hV).mpr (Or.inr rfl)
  have ha : a₁ = a₂ := by
    rcases (mem_czfPair_iff hV).mp hs_mem with h1 | h2
    · exact ((mem_czfSingleton_iff hV).mp (h1 ▸ (mem_czfSingleton_iff hV).mpr rfl)).symm
    · exact ((mem_czfSingleton_iff hV).mp (h2 ▸ (mem_czfPair_iff hV).mpr (Or.inl rfl))).symm
  subst ha; refine ⟨rfl, ?_⟩
  have hmem_b1 : b₁ = a₁ ∨ b₁ = b₂ := by
    rcases (mem_czfPair_iff hV).mp ht_mem with h1 | h2
    · exact Or.inl ((mem_czfSingleton_iff hV).mp (h1 ▸ (mem_czfPair_iff hV).mpr (Or.inr rfl)))
    · exact (mem_czfPair_iff hV).mp (h2 ▸ (mem_czfPair_iff hV).mpr (Or.inr rfl))
  have ht2_mem : czfPair hV a₁ b₂ ∈ czfKuratowskiPair hV a₁ b₁ :=
    h.symm ▸ (mem_czfPair_iff hV).mpr (Or.inr rfl)
  have hmem_b2 : b₂ = a₁ ∨ b₂ = b₁ := by
    rcases (mem_czfPair_iff hV).mp ht2_mem with h1 | h2
    · exact Or.inl ((mem_czfSingleton_iff hV).mp (h1 ▸ (mem_czfPair_iff hV).mpr (Or.inr rfl)))
    · exact (mem_czfPair_iff hV).mp (h2 ▸ (mem_czfPair_iff hV).mpr (Or.inr rfl))
  rcases hmem_b1 with h1 | h1 <;> rcases hmem_b2 with h2 | h2
  · exact h1.trans h2.symm
  · exact h2.symm
  · exact h1
  · exact h1

include hV in
theorem isKuratowskiPair_inj {p a₁ b₁ a₂ b₂ : V}
    (h₁ : IsKuratowskiPair p a₁ b₁) (h₂ : IsKuratowskiPair p a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ :=
  czfKuratowskiPair_inj hV
    (((isKuratowskiPair_iff_eq_czf hV).mp h₁).symm.trans
      ((isKuratowskiPair_iff_eq_czf hV).mp h₂))

/-- Functional image `{f x | x ∈ a}` in a $\mathrm{CZF}^-$ universe `V` (via Strong Collection). -/
noncomputable def czfImage (a : V) (f : V → V) : V :=
  Classical.choose (hV.strongCollection (fun x y ↦ y = f x) a fun x _ ↦ ⟨f x, rfl⟩)

@[simp, grind =]
theorem mem_czfImage_iff {a : V} {f : V → V} {y : V} :
    y ∈ czfImage hV a f ↔ ∃ x : V, x ∈ a ∧ f x = y := by
  have hspec := Classical.choose_spec
    (hV.strongCollection (fun x y ↦ y = f x) a fun x _ ↦ ⟨f x, rfl⟩)
  constructor
  · intro hy; obtain ⟨x, hxa, hyx⟩ := hspec.2 y hy; exact ⟨x, hxa, hyx.symm⟩
  · rintro ⟨x, hxa, rfl⟩; obtain ⟨y', hy'b, rfl⟩ := hspec.1 x hxa; exact hy'b

/-- Cartesian product `a × b = {⟨x, y⟩ | x ∈ a, y ∈ b}` in a $\mathrm{CZF}^-$ universe `V`. -/
noncomputable def czfProd (a b : V) : V :=
  czfSUnion hV (czfImage hV a fun x ↦ czfImage hV b fun y ↦ czfKuratowskiPair hV x y)

@[simp, grind =]
theorem mem_czfProd_iff {a b p : V} :
    p ∈ czfProd hV a b ↔ ∃ x : V, x ∈ a ∧ ∃ y : V, y ∈ b ∧ IsKuratowskiPair p x y := by
  rw [czfProd, mem_czfSUnion_iff]
  constructor
  · rintro ⟨s, hs, hps⟩
    obtain ⟨x, hxa, rfl⟩ := (mem_czfImage_iff hV).mp hs
    obtain ⟨y, hyb, rfl⟩ := (mem_czfImage_iff hV).mp hps
    exact ⟨x, hxa, y, hyb, isKuratowskiPair_czfKuratowskiPair hV x y⟩
  · rintro ⟨x, hxa, y, hyb, hp⟩
    rw [(isKuratowskiPair_iff_eq_czf hV).mp hp]
    exact ⟨czfImage hV b (fun y ↦ czfKuratowskiPair hV x y),
      (mem_czfImage_iff hV).mpr ⟨x, hxa, rfl⟩, (mem_czfImage_iff hV).mpr ⟨y, hyb, rfl⟩⟩

/-- Bounded product separation `{(x, y) ∈ a × b | φ(x, y, ps)}`. -/
noncomputable def czfProdSep {n : ℕ} (a b : V) (φ : Delta0Formula (n + 2))
    (ps : Fin n → V) : V :=
  czfRestrictedSep hV (Delta0Formula.exUnpackPair 0
    (φ.reindex (Fin.cons 0 (Fin.cons 1 fun i ↦ i.succ.succ.succ)))) (czfProd hV a b) ps

@[simp, grind =]
theorem mem_czfProdSep_iff {n : ℕ} {a b : V} {φ : Delta0Formula (n + 2)} {ps : Fin n → V}
    {q : V} :
    q ∈ czfProdSep hV a b φ ps ↔
      ∃ x y : V, x ∈ a ∧ y ∈ b ∧ IsKuratowskiPair q x y ∧
        φ.Realize V (Fin.cons x (Fin.cons y ps)) := by
  rw [czfProdSep, mem_czfRestrictedSep_iff, mem_czfProd_iff, Delta0Formula.realize_exUnpackPair]
  simp only [Delta0Formula.realize_reindex, fin_cons_comp_drop2]
  constructor
  · rintro ⟨⟨x, hxa, y, hyb, hkp⟩, x', y', hkp', hφ⟩
    obtain ⟨rfl, rfl⟩ := isKuratowskiPair_inj hV hkp hkp'
    exact ⟨x, y, hxa, hyb, hkp, hφ⟩
  · rintro ⟨x, y, hxa, hyb, hkp, hφ⟩
    exact ⟨⟨x, hxa, y, hyb, hkp⟩, x, y, hkp, hφ⟩

end InternalCZF

section SetFunctions

/-- Predicate stating that `f : V` encodes a total single-valued function `a → b` as a set of
Kuratowski ordered pairs in `(V, ∈)`. -/
def IsSetFunction (V : Type u) [Membership V V] (f a b : V) : Prop :=
  (∀ p : V, p ∈ f → ∃ x : V, x ∈ a ∧ ∃ y : V, y ∈ b ∧ IsKuratowskiPair p x y) ∧
  (∀ x : V, x ∈ a → ∃ p : V, p ∈ f ∧ ∃ y : V, y ∈ b ∧ IsKuratowskiPair p x y) ∧
  (∀ p₁ p₂ x y₁ y₂ : V, p₁ ∈ f → p₂ ∈ f → x ∈ a → y₁ ∈ b → y₂ ∈ b →
    IsKuratowskiPair p₁ x y₁ → IsKuratowskiPair p₂ x y₂ → y₁ = y₂)

/-- Predicate stating that `f : V` encodes an onto function `a ↠ b` in `(V, ∈)`. -/
def IsSetSurjection (V : Type u) [Membership V V] (f a b : V) : Prop :=
  IsSetFunction V f a b ∧
  ∀ y : V, y ∈ b → ∃ x : V, x ∈ a ∧ ∃ p : V, p ∈ f ∧ IsKuratowskiPair p x y

/-- Restricted formula expressing `IsSetFunction V (xs f) (xs a) (xs b)`. -/
def Delta0Formula.isSetFunction {n : ℕ} (f a b : Fin n) : Delta0Formula n :=
  (and (allMem 0 (exMem 2 (exMem 4 (kuratowskiPair 2 1 0))))
    (and (allMem 1 (exMem 1 (exMem 4 (kuratowskiPair 1 2 0))))
      (allMem 0 (allMem 1 (allMem 3 (allMem 5 (allMem 6
        (imp (kuratowskiPair 4 2 1) (imp (kuratowskiPair 3 2 0) (eq 1 0)))))))))).reindex
    ![f, a, b]

@[simp, grind =]
theorem Delta0Formula.realize_isSetFunction {V : Type u} [Membership V V] {n : ℕ}
    (f a b : Fin n) (xs : Fin n → V) :
    (Delta0Formula.isSetFunction f a b).Realize V xs ↔
      IsSetFunction V (xs f) (xs a) (xs b) := by
  rw [Delta0Formula.isSetFunction, Delta0Formula.realize_reindex]
  have h1 : (![f, a, b] : Fin 3 → Fin n) 1 = a := rfl
  have h2 : (![f, a, b] : Fin 3 → Fin n) 2 = b := rfl
  simp only [Delta0Formula.realize_and, Delta0Formula.realize_allMem, Delta0Formula.realize_exMem,
    Delta0Formula.realize_kuratowskiPair, Delta0Formula.realize_imp, Delta0Formula.realize_eq,
    Function.comp_apply, Matrix.cons_val_zero, h1, h2, Fin.cons_zero,
    finCons1, finCons2, finCons3, finCons4, finCons5, finCons6]
  refine ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, fun p₁ p₂ x y₁ y₂ hp₁ hp₂ hx hy₁ hy₂ ↦
      h₃ p₁ hp₁ p₂ hp₂ x hx y₁ hy₁ y₂ hy₂⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, fun p₁ hp₁ p₂ hp₂ x hx y₁ hy₁ y₂ hy₂ ↦
      h₃ p₁ p₂ x y₁ y₂ hp₁ hp₂ hx hy₁ hy₂⟩⟩

/-- The function space `b^a` of all set functions `a → b` in a $\mathrm{CZF}$ universe `V`,
constructed from Subset Collection and Restricted Separation. -/
noncomputable def czfFunSpace {V : Type u} [Membership V V] (hV : ModelsCZF V) (a b : V) : V :=
  let hM := hV.toModelsCZFMinus
  let P : V → V → V → Prop := fun x p u ↦ ∃ y : V, IsKuratowskiPair p x y ∧ p ∈ u
  let c := Classical.choose (hV.subsetCollection P a (czfProd hM a b))
  czfRestrictedSep hM (Delta0Formula.isSetFunction 0 1 2) c ![a, b]

@[simp, grind =]
theorem mem_czfFunSpace_iff {V : Type u} [Membership V V] (hV : ModelsCZF V) {a b f : V} :
    f ∈ czfFunSpace hV a b ↔ IsSetFunction V f a b := by
  let hM := hV.toModelsCZFMinus
  let P : V → V → V → Prop := fun x p u ↦ ∃ y : V, IsKuratowskiPair p x y ∧ p ∈ u
  have hc := Classical.choose_spec (hV.subsetCollection P a (czfProd hM a b))
  rw [czfFunSpace]; dsimp only
  rw [mem_czfRestrictedSep_iff, Delta0Formula.realize_isSetFunction]
  simp only [Fin.cons_zero, finCons1, finCons2, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨fun h ↦ h.2, fun hf ↦ ⟨?_, hf⟩⟩
  have htot : ∀ x : V, x ∈ a → ∃ p : V, p ∈ czfProd hM a b ∧ P x p f := fun x hxa ↦
    let ⟨p, hpf, y, hyb, hp⟩ := hf.2.1 x hxa
    ⟨p, (mem_czfProd_iff hM).mpr ⟨x, hxa, y, hyb, hp⟩, y, hp, hpf⟩
  obtain ⟨d, hdc, hd₁, hd₂⟩ := hc f htot
  have hdf : d = f := by
    apply hM.ext; intro p; constructor
    · intro hpd; obtain ⟨_, _, _, _, hpf⟩ := hd₂ p hpd; exact hpf
    · intro hpf
      obtain ⟨x, hxa, y, hyb, hp⟩ := hf.1 p hpf
      obtain ⟨p', hp'd, y', hp', hp'f⟩ := hd₁ x hxa
      obtain ⟨_, _, _, hy''b, hp''⟩ := hf.1 p' hp'f
      obtain ⟨rfl, rfl⟩ := isKuratowskiPair_inj hM hp' hp''
      have hy_eq : y = y' := hf.2.2 p p' x y y' hpf hp'f hxa hyb hy''b hp hp'
      have hp_eq : p = p' := by
        rw [(isKuratowskiPair_iff_eq_czf hM).mp hp, (isKuratowskiPair_iff_eq_czf hM).mp hp', hy_eq]
      exact hp_eq ▸ hp'd
  exact hdf ▸ hdc

end SetFunctions


end SetTheory

open _root_.Papers.arxiv_2105_07457.SetTheory

end Papers.arxiv_2105_07457
