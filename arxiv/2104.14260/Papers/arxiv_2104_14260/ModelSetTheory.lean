module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence C. Paulson, "A Machine-Assisted
   Proof of G\"odel's Incompleteness Theorems for the Theory of Hereditarily Finite Sets",
   arXiv:2104.14260, https://arxiv.org/abs/2104.14260, DOI:
   https://doi.org/10.1017/S1755020314000112. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14260.HFSet
public import Papers.arxiv_2104_14260.Syntax

/-!
# Model Theory and Internal Set Theory of Hereditarily Finite Sets

This module develops two parts for Lawrence C. Paulson's formalization of Gödel's incompleteness
theorems over hereditarily finite sets (`arxiv-2104.14260`):
1. Concrete operations on `Papers.arxiv_2104_14260.HFSet`: finite element enumeration
   `HFSet.elems`, Ackermann's exponential sum $f(x) = \sum_{y \in x} 2^{f(y)}$, strict linear order
   `HFSet.ackermannLT`, and Kirby's generalized set addition `HFSet.hadd`.
2. Internal set theory in any model `M` of Świerczkowski's axioms `(HF1)`--`(HF3)`
   (`Papers.arxiv_2104_14260.IsHFModel`): extensionality, definable `∈`-induction, foundation,
   definable separation, binary union, transitive supersets, Kuratowski pairs and triples, internal
   von Neumann ordinals (`IsOrdIn`, `isOrdForm`), ordinal trichotomy and strong induction, finite
   `k`-element sequences (`IsSeqIn`, `isSeqForm`), and internal ordinal addition (`OrdAddIn`,
   `ordAddForm`).

## Main declarations

* `Papers.arxiv_2104_14260.HFSet.elems`, `Papers.arxiv_2104_14260.HFSet.ackermannCode_eq_sum`,
  `Papers.arxiv_2104_14260.HFSet.ackermannLT`, `Papers.arxiv_2104_14260.HFSet.hadd`:
  concrete `HFSet` operations.
* `Papers.arxiv_2104_14260.IsHFModel`, `Papers.arxiv_2104_14260.IsDefinablePred`,
  `Papers.arxiv_2104_14260.IsHFModel.induction_on_definable`: first-order models and definable
  induction.
* `Papers.arxiv_2104_14260.ext_mem`, `Papers.arxiv_2104_14260.subsetIn`,
  `Papers.arxiv_2104_14260.mem_induction_of_definable`,
  `Papers.arxiv_2104_14260.exists_mem_disjoint`,
  `Papers.arxiv_2104_14260.exists_sep_of_definable`,
  `Papers.arxiv_2104_14260.exists_unionIn`, `Papers.arxiv_2104_14260.IsTransIn`,
  `Papers.arxiv_2104_14260.exists_isTransIn_superset`: internal set-theoretic foundations.
* `Papers.arxiv_2104_14260.succIn`, `Papers.arxiv_2104_14260.singletonIn`,
  `Papers.arxiv_2104_14260.upairIn`, `Papers.arxiv_2104_14260.pairIn`,
  `Papers.arxiv_2104_14260.tuple3In`, `Papers.arxiv_2104_14260.ofNatIn`: internal constructors.
* `Papers.arxiv_2104_14260.IsOrdIn`, `Papers.arxiv_2104_14260.isOrdForm`,
  `Papers.arxiv_2104_14260.IsOrdIn.trichotomy`,
  `Papers.arxiv_2104_14260.IsOrdIn.eq_zero_or_exists_succIn`,
  `Papers.arxiv_2104_14260.IsOrdIn.strong_induction_of_definable`: internal von Neumann ordinals.
* `Papers.arxiv_2104_14260.IsSeqIn`, `Papers.arxiv_2104_14260.isSeqForm`,
  `Papers.arxiv_2104_14260.OrdAddIn`, `Papers.arxiv_2104_14260.ordAddForm`,
  `Papers.arxiv_2104_14260.exists_ordAddIn`, `Papers.arxiv_2104_14260.OrdAddIn.unique`,
  `Papers.arxiv_2104_14260.OrdAddIn.lt_left`, `Papers.arxiv_2104_14260.OrdAddIn.lt_right`:
  sequences and ordinal sum.

## Source correspondence

* `logic-paper.tex`: Section 3 (`sec:basics`, lines 238--251) and
  Section 7 (`sec:HF`, lines 680--688, 708--750).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_14260

/-! ### Part I: Concrete `HFSet` operations, Ackermann order, and Kirby addition -/

namespace HFSet

private lemma lt_of_testBit_true {m n : ℕ} (h : m.testBit n = true) : n < m :=
  Nat.lt_two_pow_self.trans_le (Nat.ge_two_pow_of_testBit h)

private lemma lor_two_pow_eq_add {m k : ℕ} (h : m.testBit k = false) :
    m ||| 2 ^ k = m + 2 ^ k := by
  induction k generalizing m with
  | zero =>
    have hm : m % 2 = 0 := by
      have ht : decide (m % 2 = 1) = false := by rwa [Nat.testBit_zero] at h
      simp only [decide_eq_false_iff_not] at ht; omega
    change m ||| 1 = m + 1
    rw [← Nat.mod_add_div (m ||| 1) 2, Nat.or_mod_two, Nat.or_div_two, hm]
    have hd : (1 : ℕ) / 2 = 0 := by decide
    have hr : (0 : ℕ) ||| 1 % 2 = 1 := by decide
    rw [hd, hr, Nat.or_zero]; omega
  | succ k ih =>
    have hk : (m / 2).testBit k = false := by
      rw [← Nat.shiftRight_eq_div_pow (m := m) (n := 1), Nat.testBit_shiftRight, Nat.add_comm]
      exact h
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [← Nat.mod_add_div (m ||| 2 ^ (k + 1)) 2, Nat.or_mod_two, Nat.or_div_two, hp]
    have hm2 : (2 * 2 ^ k) % 2 = 0 := by omega
    have hd2 : (2 * 2 ^ k) / 2 = 2 ^ k := by omega
    rw [hm2, hd2, Nat.or_zero, ih hk]; omega

private lemma testBit_sum_two_pow (s : Finset ℕ) :
    ∀ i : ℕ, (∑ k ∈ s, 2 ^ k).testBit i = decide (i ∈ s) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro i; simp
  | insert a s ha ih =>
    intro i; rw [Finset.sum_insert ha, Nat.add_comm]
    have hfalse : (∑ k ∈ s, 2 ^ k).testBit a = false := by rw [ih a]; simp [ha]
    rw [← lor_two_pow_eq_add hfalse, Nat.testBit_or, ih i, Nat.testBit_two_pow]
    by_cases hai : a = i
    · subst hai; simp
    · simp [hai, Ne.symm hai]

/-- Finite `Finset` of elements of `x : HFSet`, decoded from set bits of `ackermannCode x`. -/
noncomputable def elems (x : HFSet) : Finset HFSet :=
  ((Finset.range (ackermannCode x)).filter fun n ↦ (ackermannCode x).testBit n).map
    ⟨ofAckermann, ofAckermann_injective⟩
theorem elems_def (x : HFSet) :
    x.elems = ((Finset.range (ackermannCode x)).filter fun n ↦ (ackermannCode x).testBit n).map
      ⟨ofAckermann, ofAckermann_injective⟩ := by rfl

@[simp, grind =] theorem mem_elems {u x : HFSet} : u ∈ x.elems ↔ u ∈ x := by
  rw [elems_def, Finset.mem_map]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨n, hn, rfl⟩; rw [Finset.mem_filter, Finset.mem_range] at hn
    change ofAckermann n ∈ x
    rw [← ofAckermann_ackermannCode x, ofAckermann_mem_ofAckermann_iff]; exact hn.2
  · have hbit : (ackermannCode x).testBit (ackermannCode u) = true := testBit_ackermannCode_iff.2 h
    exact ⟨ackermannCode u, Finset.mem_filter.2 ⟨Finset.mem_range.2 (lt_of_testBit_true hbit),
      hbit⟩, ofAckermann_ackermannCode u⟩

@[simp, grind =] theorem elems_zero : (0 : HFSet).elems = ∅ := by ext u; simp
@[simp, grind =] theorem elems_eats (x y : HFSet) : (x ◁ y).elems = insert y x.elems := by
  ext u; simp [or_comm]

/-- Assemble a hereditarily finite set from a `Finset HFSet` via Ackermann coding. -/
noncomputable def ofFinset (s : Finset HFSet) : HFSet :=
  ofAckermann (∑ y ∈ s, 2 ^ ackermannCode y)
theorem ofFinset_def (s : Finset HFSet) :
    ofFinset s = ofAckermann (∑ y ∈ s, 2 ^ ackermannCode y) := by rfl

@[simp, grind =] theorem mem_ofFinset {u : HFSet} {s : Finset HFSet} : u ∈ ofFinset s ↔ u ∈ s := by
  have hmap : (∑ y ∈ s, 2 ^ ackermannCode y) =
      ∑ k ∈ s.map ⟨ackermannCode, ackermannCode_injective⟩, 2 ^ k := by simp
  rw [ofFinset_def, ← testBit_ackermannCode_iff, ackermannCode_ofAckermann, hmap,
    testBit_sum_two_pow, decide_eq_true_eq, Finset.mem_map]
  exact ⟨fun ⟨_, hy, heq⟩ ↦ ackermannCode_injective heq ▸ hy, fun hu ↦ ⟨u, hu, rfl⟩⟩

/-- Explicit exponential-sum representation of Ackermann's bijection:
$f(x) = \sum_{y \in x} 2^{f(y)}$. -/
theorem ackermannCode_eq_sum (x : HFSet) :
    ackermannCode x = ∑ y ∈ x.elems, 2 ^ ackermannCode y := by
  have hx : ofFinset x.elems = x := ext_mem fun u ↦ by simp
  simpa only [ofFinset_def, ackermannCode_ofAckermann] using congrArg ackermannCode hx.symm

/-- Strict linear order on `HFSet` induced by Ackermann codes: $x < y \iff f(x) < f(y)$. -/
def ackermannLT (x y : HFSet) : Prop := ackermannCode x < ackermannCode y
theorem ackermannLT_def (x y : HFSet) : ackermannLT x y ↔ ackermannCode x < ackermannCode y :=
  Iff.rfl
@[simp, grind =] theorem ackermannLT_iff {x y : HFSet} :
    ackermannLT x y ↔ ackermannCode x < ackermannCode y := Iff.rfl

/-- `ackermannLT` is a strict total order on `HFSet`. -/
instance instIsStrictTotalOrderAckermannLT : IsStrictTotalOrder HFSet ackermannLT where
  trichotomous _ _ hxy hyx :=
    ackermannCode_injective (Nat.le_antisymm (Nat.not_lt.1 hyx) (Nat.not_lt.1 hxy))
  irrefl x := Nat.lt_irrefl (ackermannCode x)
  trans _ _ _ := Nat.lt_trans

/-- Explicit trichotomy of `ackermannLT` on `HFSet`. -/
theorem ackermannLT_trichotomy (x y : HFSet) :
    ackermannLT x y ∨ x = y ∨ ackermannLT y x :=
  (lt_trichotomy (ackermannCode x) (ackermannCode y)).elim Or.inl
    fun h ↦ h.elim (fun heq ↦ Or.inr (Or.inl (ackermannCode_injective heq))) (Or.inr ∘ Or.inr)

/-- `ackermannLT` is well-founded on `HFSet`. -/
theorem ackermannLT_wf : WellFounded ackermannLT := InvImage.wf ackermannCode Nat.lt_wfRel.wf

/-- Every element of `y` has strictly smaller Ackermann code than `y`. -/
theorem mem_imp_ackermannLT {x y : HFSet} (h : x ∈ y) : ackermannLT x y :=
  lt_of_testBit_true (testBit_ackermannCode_iff.2 h)

/-- Kirby's generalized set addition $x + y = x \cup \{x + v \mid v \in y\}$ on `HFSet`. -/
noncomputable def hadd (x y : HFSet) : HFSet :=
  ofFinset (x.elems ∪ y.elems.attach.image fun v ↦ hadd x v.1)
termination_by ackermannCode y
decreasing_by exact mem_imp_ackermannLT (mem_elems.1 v.2)
theorem hadd_def (x y : HFSet) :
    hadd x y = ofFinset (x.elems ∪ y.elems.attach.image fun v ↦ hadd x v.1) := by rw [hadd]

@[simp, grind =] theorem mem_hadd_iff {u x y : HFSet} :
    u ∈ hadd x y ↔ u ∈ x ∨ ∃ v ∈ y, u = hadd x v := by
  rw [hadd_def, mem_ofFinset, Finset.mem_union, mem_elems, Finset.mem_image]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨⟨v, hv⟩, _, rfl⟩; exact ⟨v, mem_elems.1 hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩; exact ⟨⟨v, mem_elems.2 hv⟩, Finset.mem_attach _ _, rfl⟩

@[simp, grind =] theorem hadd_zero (x : HFSet) : hadd x 0 = x := ext_mem fun u ↦ by simp
@[simp, grind =] theorem hadd_eats (x y z : HFSet) : hadd x (y ◁ z) = hadd x y ◁ hadd x z :=
  ext_mem fun u ↦ by simp [or_assoc, exists_or, or_and_right]

@[simp] theorem zero_hadd (x : HFSet) : hadd 0 x = x := by
  induction x using induction_on_eats with
  | h0 => simp
  | heats _ _ ihy ihz => simp [ihy, ihz]

@[simp, grind =] theorem ofNat_hadd_ofNat (m n : ℕ) :
    hadd (ofNat m) (ofNat n) = ofNat (m + n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ofNat_succ, succ_def, hadd_eats, ih, Nat.add_succ, ofNat_succ, succ_def]

/-- Kirby's generalized set addition is associative on all hereditarily finite sets. -/
theorem hadd_assoc (x y z : HFSet) : hadd (hadd x y) z = hadd x (hadd y z) := by
  induction z using induction_on_eats with
  | h0 => simp
  | heats _ _ ih₁ ih₂ => simp [ih₁, ih₂]

end HFSet

/-! ### Part II: First-order models `IsHFModel` and definable predicates -/

/-- A first-order structure `M` interpreting `(0, ◁, ∈)` is a model of Świerczkowski's theory `HF`
when it satisfies `(HF1)`, `(HF2)`, and the induction schema `(HF3)` with arbitrary parameters. -/
class IsHFModel (M : Type*) [HFStructure M] : Prop where
  /-- Axiom `(HF1)`: `z = 0` iff `z` has no elements. -/
  hf1 (z : M) : z = HFStructure.zero ↔ ∀ x : M, ¬ HFStructure.mem x z
  /-- Axiom `(HF2)`: `z = x ◁ y` iff the elements of `z` are those of `x` together with `y`. -/
  hf2 (x y z : M) : z = HFStructure.eats x y ↔
    ∀ u : M, HFStructure.mem u z ↔ HFStructure.mem u x ∨ u = y
  /-- Axiom schema `(HF3)`: first-order induction with parameters over `0` and `◁`. -/
  hf3 (A : HFFormula) (i : HFName) (e : HFName → M) :
    A.evalIn M (Function.update e i HFStructure.zero) →
    (∀ a b : M, A.evalIn M (Function.update e i a) → A.evalIn M (Function.update e i b) →
      A.evalIn M (Function.update e i (HFStructure.eats a b))) →
    ∀ x : M, A.evalIn M (Function.update e i x)

/-- A unary predicate `P : M → Prop` is first-order definable (with parameters in `M`) when it is
represented by an `HFFormula` `A`, a distinguished variable `i`, and a parameter environment `e`. -/
def IsDefinablePred (M : Type*) [HFStructure M] (P : M → Prop) : Prop :=
  ∃ (A : HFFormula) (i : HFName) (e : HFName → M),
    ∀ x : M, P x ↔ A.evalIn M (Function.update e i x)
theorem isDefinablePred_def (M : Type*) [HFStructure M] (P : M → Prop) :
    IsDefinablePred M P ↔ ∃ (A : HFFormula) (i : HFName) (e : HFName → M),
      ∀ x : M, P x ↔ A.evalIn M (Function.update e i x) := Iff.rfl

/-- Induction principle `(HF3)` phrased directly for any `IsDefinablePred M P`. -/
theorem IsHFModel.induction_on_definable {M : Type*} [HFStructure M] [IsHFModel M]
    {P : M → Prop} (hP : IsDefinablePred M P) (h0 : P HFStructure.zero)
    (heats : ∀ x y : M, P x → P y → P (HFStructure.eats x y)) (x : M) : P x := by
  obtain ⟨A, i, e, hA⟩ := hP
  exact (hA x).2 (IsHFModel.hf3 A i e ((hA _).1 h0)
    (fun a b ha hb ↦ (hA _).1 (heats a b ((hA a).2 ha) ((hA b).2 hb))) x)

private abbrev fv (n : ℕ) : HFTerm := .var (HFName.ofNat n)

section DefinabilityClosure

private def dbTermRename (ρ : HFName → HFName) : DBTerm → DBTerm
  | .zero => .zero | .fvar k => .fvar (ρ k) | .bvar n => .bvar n
  | .eats t₁ t₂ => .eats (dbTermRename ρ t₁) (dbTermRename ρ t₂)

private def dbFormulaRename (ρ : HFName → HFName) : DBFormula → DBFormula
  | .mem t₁ t₂ => .mem (dbTermRename ρ t₁) (dbTermRename ρ t₂)
  | .eq t₁ t₂ => .eq (dbTermRename ρ t₁) (dbTermRename ρ t₂)
  | .disj φ ψ => .disj (dbFormulaRename ρ φ) (dbFormulaRename ρ ψ)
  | .neg φ => .neg (dbFormulaRename ρ φ) | .ex φ => .ex (dbFormulaRename ρ φ)

private lemma dbFormulaRename_lcAt (ρ : HFName → HFName) :
    ∀ (φ : DBFormula) (d : ℕ), (dbFormulaRename ρ φ).lcAt d ↔ φ.lcAt d := by
  have ht : ∀ (t : DBTerm) (d : ℕ), (dbTermRename ρ t).lcAt d ↔ t.lcAt d :=
    fun t ↦ by induction t <;> simp_all [dbTermRename]
  intro φ; induction φ <;> simp_all [dbFormulaRename]

private lemma dbFormulaRename_evalIn {M : Type*} [HFStructure M] (ρ : HFName → HFName)
    (e : HFName → M) : ∀ (φ : DBFormula) (b : List M),
      (dbFormulaRename ρ φ).evalIn M e b ↔ φ.evalIn M (e ∘ ρ) b := by
  have ht : ∀ (t : DBTerm) (b : List M), (dbTermRename ρ t).evalIn M e b = t.evalIn M (e ∘ ρ) b :=
    fun t b ↦ by induction t <;> simp_all [dbTermRename]
  intro φ; induction φ <;> simp_all [dbFormulaRename]

variable {M : Type*} [HFStructure M]

private lemma evalIn_subst_var_of_notMem {C : HFFormula} {z : HFName} (hz : z ∉ C.supp)
    (k : HFName) (env : HFName → M) (v : M) :
    (C.subst k (.var z)).evalIn M (Function.update env z v) ↔
      C.evalIn M (Function.update env k v) := by
  rw [HFFormula.evalIn_subst, HFTerm.evalIn_var, Function.update_self]
  refine HFFormula.evalIn_congr M fun u hu ↦ ?_
  by_cases huk : u = k
  · subst huk; simp
  · simp [Function.update_of_ne huk, Function.update_of_ne (show u ≠ z from fun h ↦ hz (h ▸ hu))]

private lemma align_definable_pred {P Q : M → Prop}
    (hP : IsDefinablePred M P) (hQ : IsDefinablePred M Q) :
    ∃ (A B : HFFormula) (i : HFName) (e : HFName → M),
      (∀ x : M, P x ↔ A.evalIn M (Function.update e i x)) ∧
      (∀ x : M, Q x ↔ B.evalIn M (Function.update e i x)) := by
  obtain ⟨A, i, e₁, hA⟩ := hP; obtain ⟨B₀, j, e₂, hB₀⟩ := hQ
  let avoid := A.supp ∪ {i}; let N := (avoid.sup HFName.idx) + 1
  let ρ : HFName → HFName := fun k ↦ if k = j then i else HFName.ofNat (N + k.idx)
  let e : HFName → M := fun u ↦ if u ∈ avoid then e₁ u else e₂ (HFName.ofNat (u.idx - N))
  let B : HFFormula := HFFormula.equivLocallyClosedDB.symm
    ⟨dbFormulaRename ρ B₀.toDB, (dbFormulaRename_lcAt ρ B₀.toDB 0).2 B₀.toDB_lcAt⟩
  refine ⟨A, B, i, e, fun x ↦ (hA x).trans ?_, fun x ↦ (hB₀ x).trans ?_⟩
  · refine HFFormula.evalIn_congr M fun u hu ↦ ?_
    by_cases hui : u = i
    · subst hui; simp
    · have huAv : u ∈ avoid := Finset.mem_union_left _ hu
      simp [Function.update_of_ne hui, e, huAv]
  · dsimp only [B]
    rw [HFFormula.evalIn_def M (Function.update e i x),
      HFFormula.toDB_equivLocallyClosedDB_symm, dbFormulaRename_evalIn, ← HFFormula.evalIn_def]
    refine HFFormula.evalIn_congr M fun k _ ↦ ?_
    by_cases hkj : k = j
    · subst hkj; simp [ρ]
    · have hnotAv : HFName.ofNat (N + k.idx) ∉ avoid := fun hav ↦ by
        have hle : (HFName.ofNat (N + k.idx)).idx ≤ avoid.sup HFName.idx := Finset.le_sup hav
        simp only [HFName.idx_ofNat] at hle; omega
      have hne_i : HFName.ofNat (N + k.idx) ≠ i :=
        fun hi ↦ hnotAv (hi ▸ Finset.mem_union_right _ (Finset.mem_singleton_self i))
      simp [ρ, hkj, Function.update_of_ne hne_i, e, hnotAv]

/-- Every constant proposition `fun _ ↦ c` is first-order definable over `M`. -/
theorem IsDefinablePred.const (c : Prop) : IsDefinablePred M (fun _ ↦ c) := by
  by_cases hc : c
  · exact ⟨.tru, .ofNat 0, fun _ ↦ HFStructure.zero, fun _ ↦ by simp [hc]⟩
  · exact ⟨.fls, .ofNat 0, fun _ ↦ HFStructure.zero, fun _ ↦ by simp [hc]⟩

/-- Logical equivalence preserves `IsDefinablePred`. -/
theorem IsDefinablePred.congr {P Q : M → Prop} (hP : IsDefinablePred M P)
    (hPQ : ∀ x : M, P x ↔ Q x) : IsDefinablePred M Q :=
  let ⟨A, i, e, hA⟩ := hP; ⟨A, i, e, fun x ↦ (hPQ x).symm.trans (hA x)⟩

/-- `IsDefinablePred` is closed under negation. -/
theorem IsDefinablePred.not {P : M → Prop} (hP : IsDefinablePred M P) :
    IsDefinablePred M (fun x ↦ ¬ P x) :=
  let ⟨A, i, e, hA⟩ := hP; ⟨A.neg, i, e, fun x ↦ by simp [hA x]⟩

/-- `IsDefinablePred` is closed under disjunction. -/
theorem IsDefinablePred.or {P Q : M → Prop} (hP : IsDefinablePred M P)
    (hQ : IsDefinablePred M Q) : IsDefinablePred M (fun x ↦ P x ∨ Q x) :=
  let ⟨A, B, i, e, hA, hB⟩ := align_definable_pred hP hQ
  ⟨A.disj B, i, e, fun x ↦ by simp [hA x, hB x]⟩

/-- `IsDefinablePred` is closed under conjunction. -/
theorem IsDefinablePred.and {P Q : M → Prop} (hP : IsDefinablePred M P)
    (hQ : IsDefinablePred M Q) : IsDefinablePred M (fun x ↦ P x ∧ Q x) :=
  let ⟨A, B, i, e, hA, hB⟩ := align_definable_pred hP hQ
  ⟨A.conj B, i, e, fun x ↦ by simp [hA x, hB x]⟩

/-- `IsDefinablePred` is closed under implication. -/
theorem IsDefinablePred.imp {P Q : M → Prop} (hP : IsDefinablePred M P)
    (hQ : IsDefinablePred M Q) : IsDefinablePred M (fun x ↦ P x → Q x) :=
  let ⟨A, B, i, e, hA, hB⟩ := align_definable_pred hP hQ
  ⟨A.imp B, i, e, fun x ↦ by simp [hA x, hB x]⟩

/-- `IsDefinablePred` is closed under biconditional equivalence. -/
theorem IsDefinablePred.iff {P Q : M → Prop} (hP : IsDefinablePred M P)
    (hQ : IsDefinablePred M Q) : IsDefinablePred M (fun x ↦ P x ↔ Q x) :=
  let ⟨A, B, i, e, hA, hB⟩ := align_definable_pred hP hQ
  ⟨A.iff B, i, e, fun x ↦ by simp [hA x, hB x]⟩

/-- `fun x ↦ HFStructure.mem x a` is definable for every parameter `a : M`. -/
theorem isDefinablePred_mem_const (a : M) : IsDefinablePred M (fun x ↦ HFStructure.mem x a) :=
  ⟨.mem (fv 0) (fv 1), .ofNat 0, fun _ ↦ a, fun _ ↦ by simp⟩

/-- `fun x ↦ HFStructure.mem a x` is definable for every parameter `a : M`. -/
theorem isDefinablePred_const_mem (a : M) : IsDefinablePred M (fun x ↦ HFStructure.mem a x) :=
  ⟨.mem (fv 1) (fv 0), .ofNat 0, fun _ ↦ a, fun _ ↦ by simp⟩

/-- `fun x ↦ x = a` is definable for every parameter `a : M`. -/
theorem isDefinablePred_eq_const (a : M) : IsDefinablePred M (fun x ↦ x = a) :=
  ⟨.eq (fv 0) (fv 1), .ofNat 0, fun _ ↦ a, fun _ ↦ by simp⟩

end DefinabilityClosure

/-! ### Part III.1: Basic membership, subset inclusion, and extensionality in `IsHFModel` -/

/-- Internal subset relation `x ⊆ y` in any `HFStructure M`. -/
def subsetIn (M : Type*) [HFStructure M] (x y : M) : Prop :=
  ∀ u : M, HFStructure.mem u x → HFStructure.mem u y
theorem subsetIn_def (M : Type*) [HFStructure M] (x y : M) :
    subsetIn M x y ↔ ∀ u : M, HFStructure.mem u x → HFStructure.mem u y := Iff.rfl
@[simp] theorem subsetIn_refl {M : Type*} [HFStructure M] (x : M) : subsetIn M x x :=
  fun _ hu ↦ hu

/-- Transitivity of internal subset inclusion `subsetIn`. -/
theorem subsetIn_trans {M : Type*} [HFStructure M] {x y z : M}
    (hxy : subsetIn M x y) (hyz : subsetIn M y z) : subsetIn M x z := fun u hu ↦ hyz u (hxy u hu)

section BasicModelTheory

variable {M : Type*} [HFStructure M] [IsHFModel M]

/-- No element belongs to `HFStructure.zero` in an `IsHFModel`. -/
@[simp, grind .] theorem not_mem_zero (x : M) : ¬ HFStructure.mem x HFStructure.zero :=
  (IsHFModel.hf1 HFStructure.zero).1 rfl x

/-- Characterization `(HF1)` of `HFStructure.zero` by emptiness. -/
theorem eq_zero_iff_forall_not_mem {z : M} :
    z = HFStructure.zero ↔ ∀ x : M, ¬ HFStructure.mem x z := IsHFModel.hf1 z

/-- Membership in `HFStructure.eats x y` reduces to membership in `x` or equality with `y`. -/
@[simp, grind =] theorem mem_eats_iff {u x y : M} :
    HFStructure.mem u (HFStructure.eats x y) ↔ HFStructure.mem u x ∨ u = y :=
  (IsHFModel.hf2 x y (HFStructure.eats x y)).1 rfl u

/-- `y` always belongs to `HFStructure.eats x y`. -/
theorem mem_eats_self (x y : M) : HFStructure.mem y (HFStructure.eats x y) :=
  mem_eats_iff.2 (Or.inr rfl)

/-- Every element of `x` belongs to `HFStructure.eats x y`. -/
theorem mem_eats_of_mem {u x : M} (y : M) (hu : HFStructure.mem u x) :
    HFStructure.mem u (HFStructure.eats x y) := mem_eats_iff.2 (Or.inl hu)

@[simp] theorem eats_ne_zero (x y : M) : HFStructure.eats x y ≠ HFStructure.zero :=
  fun h ↦ not_mem_zero y (h ▸ mem_eats_self x y)

/-- Set-theoretic extensionality in any `IsHFModel M`, proved by `(HF3)` induction on `y`. -/
theorem ext_mem {x y : M} (h : ∀ u : M, HFStructure.mem u x ↔ HFStructure.mem u y) : x = y := by
  have hdef : IsDefinablePred M
      (fun z ↦ (∀ u : M, HFStructure.mem u x ↔ HFStructure.mem u z) → x = z) :=
    ⟨.imp (.all (.ofNat 2) (.iff (.mem (fv 2) (fv 1)) (.mem (fv 2) (fv 0)))) (.eq (fv 1) (fv 0)),
      .ofNat 0, fun _ ↦ x, fun _ ↦ by simp⟩
  refine IsHFModel.induction_on_definable hdef
    (fun h0 ↦ (IsHFModel.hf1 x).2 fun u hux ↦ not_mem_zero u ((h0 u).1 hux))
    (fun a b _ _ hab ↦ (IsHFModel.hf2 a b x).2 fun u ↦ (hab u).trans mem_eats_iff) y h

@[simp] theorem zero_subsetIn (x : M) : subsetIn M HFStructure.zero x :=
  fun u hu ↦ False.elim (not_mem_zero u hu)
@[simp, grind =] theorem eats_subsetIn_iff {x y z : M} :
    subsetIn M (HFStructure.eats x y) z ↔ subsetIn M x z ∧ HFStructure.mem y z := by
  simp only [subsetIn_def, mem_eats_iff, or_imp, forall_and, forall_eq]

/-- Mutual-inclusion characterization of equality in any `IsHFModel M`. -/
theorem eq_iff_subsetIn_and_subsetIn {x y : M} :
    x = y ↔ subsetIn M x y ∧ subsetIn M y x :=
  ⟨fun h ↦ h ▸ ⟨subsetIn_refl x, subsetIn_refl x⟩,
    fun ⟨hxy, hyx⟩ ↦ ext_mem fun u ↦ ⟨hxy u, hyx u⟩⟩

/-! ### Part III.2: Definable `∈`-induction, foundation, separation, union, transitive sets -/

/-- Unrestricted definable `∈`-induction in any `IsHFModel M`. -/
theorem mem_induction_of_definable {Φ : M → Prop} (hΦ : IsDefinablePred M Φ)
    (hstep : ∀ x : M, (∀ y : M, HFStructure.mem y x → Φ y) → Φ x) (x : M) : Φ x := by
  have hforall : IsDefinablePred M (fun z ↦ ∀ u : M, HFStructure.mem u z → Φ u) := by
    obtain ⟨A, i, e, hA⟩ := hΦ; let u := HFName.fresh (A.supp ∪ {i})
    have hu : u ≠ i ∧ u ∉ A.supp := by simpa [u] using HFName.fresh_notMem (A.supp ∪ {i})
    refine ⟨.all2 u (.var i) (A.subst i (.var u)), i, e, fun z ↦ ?_⟩
    rw [HFFormula.evalIn_all2_of_notMem_supp M _ (by simp [hu.1])]
    simp only [HFTerm.evalIn_var, Function.update_self]
    exact forall_congr' fun a ↦ imp_congr_right fun _ ↦ by
      rw [evalIn_subst_var_of_notMem hu.2, Function.update_idem, hA a]
  refine (IsHFModel.induction_on_definable (hΦ.and hforall) ?_ ?_ x).1
  · exact ⟨hstep _ fun y hy ↦ False.elim (not_mem_zero y hy),
      fun y hy ↦ False.elim (not_mem_zero y hy)⟩
  · rintro a b ⟨_, ha_mem⟩ ⟨hb, _⟩
    have hab : ∀ u : M, HFStructure.mem u (HFStructure.eats a b) → Φ u :=
      fun u hu ↦ (mem_eats_iff.1 hu).elim (ha_mem u) (fun hub ↦ hub ▸ hb)
    exact ⟨hstep _ hab, hab⟩

/-- Foundation (regularity) in any `IsHFModel M`: every non-zero `z : M` contains an `∈`-minimal
element disjoint from `z`. -/
theorem exists_mem_disjoint (z : M) (hz : z ≠ HFStructure.zero) :
    ∃ y : M, HFStructure.mem y z ∧ ∀ w : M, HFStructure.mem w y → ¬ HFStructure.mem w z := by
  by_contra! h
  exact hz (eq_zero_iff_forall_not_mem.2 (mem_induction_of_definable
    (isDefinablePred_mem_const z).not fun y ih hyz ↦ let ⟨w, hwy, hwz⟩ := h y hyz; ih w hwy hwz))

/-- Irreflexivity of internal membership in any `IsHFModel M`. -/
@[simp] theorem not_mem_self (x : M) : ¬ HFStructure.mem x x := fun hxx ↦ by
  obtain ⟨y, hy, hdisj⟩ :=
    exists_mem_disjoint (HFStructure.eats HFStructure.zero x) (eats_ne_zero _ _)
  have hyx : y = x := (mem_eats_iff.1 hy).resolve_left (not_mem_zero y)
  subst hyx; exact hdisj y hxx (mem_eats_self _ y)

/-- Asymmetry of internal membership in any `IsHFModel M`. -/
theorem not_mem_and_mem {x y : M} : ¬ (HFStructure.mem x y ∧ HFStructure.mem y x) := by
  rintro ⟨hxy, hyx⟩
  obtain ⟨u, hu, hdisj⟩ := exists_mem_disjoint
    (HFStructure.eats (HFStructure.eats HFStructure.zero x) y) (eats_ne_zero _ _)
  rcases mem_eats_iff.1 hu with hux | hu_eq
  · have hux' : u = x := (mem_eats_iff.1 hux).resolve_left (not_mem_zero u)
    subst hux'; exact hdisj y hyx (mem_eats_self _ y)
  · subst hu_eq; exact hdisj x hxy (mem_eats_of_mem _ (mem_eats_self _ x))

/-- Definable separation in any `IsHFModel M`. -/
theorem exists_sep_of_definable {P : M → Prop} (hP : IsDefinablePred M P) (x : M) :
    ∃ z : M, ∀ u : M, HFStructure.mem u z ↔ HFStructure.mem u x ∧ P u := by
  have hdef : IsDefinablePred M
      (fun w ↦ ∃ z : M, ∀ u : M, HFStructure.mem u z ↔ HFStructure.mem u w ∧ P u) := by
    obtain ⟨A, i, e, hA⟩ := hP; let av := A.supp ∪ {i}
    let vw := HFName.freshN av 1; let vz := HFName.freshN av 2; let vu := HFName.freshN av 3
    have hvw : vw ≠ i ∧ vw ∉ A.supp := by simpa [vw, av] using HFName.freshN_notMem av 1
    have hvz : vz ≠ i ∧ vz ∉ A.supp := by simpa [vz, av] using HFName.freshN_notMem av 2
    have hvu : vu ≠ i ∧ vu ∉ A.supp := by simpa [vu, av] using HFName.freshN_notMem av 3
    refine ⟨.ex vz (.all vu (.iff (.mem (.var vu) (.var vz))
      (.conj (.mem (.var vu) (.var vw)) (A.subst i (.var vu))))), vw, e, fun w ↦ ?_⟩
    simp only [HFFormula.evalIn_ex, HFFormula.evalIn_all, HFFormula.evalIn_iff,
      HFFormula.evalIn_conj, HFFormula.evalIn_mem, HFTerm.evalIn_var]
    refine exists_congr fun z ↦ forall_congr' fun u ↦ ?_
    have hevalA : (A.subst i (.var vu)).evalIn M
        (Function.update (Function.update (Function.update e vw w) vz z) vu u) ↔ P u := by
      rw [evalIn_subst_var_of_notMem hvu.2, hA u]
      refine HFFormula.evalIn_congr M fun k hk ↦ ?_
      by_cases hki : k = i
      · subst hki; simp
      · simp [Function.update_of_ne hki,
          Function.update_of_ne (show k ≠ vz from fun h ↦ hvz.2 (h ▸ hk)),
          Function.update_of_ne (show k ≠ vw from fun h ↦ hvw.2 (h ▸ hk))]
    rw [hevalA]; simp [vw, vz, vu]
  refine IsHFModel.induction_on_definable hdef ⟨HFStructure.zero, fun u ↦ by simp⟩ ?_ x
  rintro a b ⟨za, hza⟩ _
  by_cases hPb : P b
  · refine ⟨HFStructure.eats za b, fun u ↦ ?_⟩
    rw [mem_eats_iff, mem_eats_iff, hza u]
    exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨Or.inl h1, h2⟩) (fun hub ↦ ⟨Or.inr hub, hub ▸ hPb⟩),
      fun ⟨h1, h2⟩ ↦ h1.elim (fun ha ↦ Or.inl ⟨ha, h2⟩) Or.inr⟩
  · refine ⟨za, fun u ↦ ?_⟩
    rw [mem_eats_iff, hza u]
    exact ⟨fun ⟨ha, hPu⟩ ↦ ⟨Or.inl ha, hPu⟩,
      fun ⟨hab, hPu⟩ ↦ ⟨hab.resolve_right (fun hub ↦ hPb (hub ▸ hPu)), hPu⟩⟩

/-- Existence of internal binary unions in any `IsHFModel M`. -/
theorem exists_unionIn (x y : M) :
    ∃ z : M, ∀ u : M, HFStructure.mem u z ↔ HFStructure.mem u x ∨ HFStructure.mem u y := by
  have hdef : IsDefinablePred M
      (fun w ↦ ∃ z : M, ∀ u : M, HFStructure.mem u z ↔ HFStructure.mem u x ∨ HFStructure.mem u w) :=
    ⟨.ex (.ofNat 2) (.all (.ofNat 3) (.iff (.mem (fv 3) (fv 2))
      (.disj (.mem (fv 3) (fv 1)) (.mem (fv 3) (fv 0))))), .ofNat 0, fun _ ↦ x, fun _ ↦ by simp⟩
  refine IsHFModel.induction_on_definable hdef ⟨x, fun u ↦ by simp⟩ ?_ y
  rintro a b ⟨za, hza⟩ _
  exact ⟨HFStructure.eats za b, fun u ↦ by rw [mem_eats_iff, mem_eats_iff, hza u, or_assoc]⟩

end BasicModelTheory

/-- Internal transitivity predicate on `M`: every element of `T` is an internal subset of `T`. -/
def IsTransIn (M : Type*) [HFStructure M] (T : M) : Prop :=
  ∀ u : M, HFStructure.mem u T → subsetIn M u T
theorem isTransIn_def (M : Type*) [HFStructure M] (T : M) :
    IsTransIn M T ↔ ∀ u : M, HFStructure.mem u T → subsetIn M u T := Iff.rfl

/-- Concrete bounded first-order formula expressing `IsTransIn` on `t`. -/
def isTransForm (t : HFTerm) : HFFormula :=
  HFFormula.all2 (HFName.fresh t.supp) t (HFFormula.subset (.var (HFName.fresh t.supp)) t)
theorem isTransForm_def (t : HFTerm) :
    isTransForm t =
      HFFormula.all2 (HFName.fresh t.supp) t (HFFormula.subset (.var (HFName.fresh t.supp)) t) :=
  by rfl

private lemma dbTerm_abst_ofHFTerm {t : HFTerm} {z : HFName} (hz : z ∉ t.supp) (d : ℕ) :
    (DBTerm.ofHFTerm t).abst z d = DBTerm.ofHFTerm t := by induction t <;> simp_all
@[simp] private lemma dbTerm_abst_fresh_supp (t : HFTerm) (d : ℕ) :
    (DBTerm.ofHFTerm t).abst (HFName.fresh t.supp) d = DBTerm.ofHFTerm t :=
  dbTerm_abst_ofHFTerm (HFName.fresh_notMem t.supp) d
@[simp] private lemma dbTerm_abst_fresh_insert (u : HFName) (t : HFTerm) (d : ℕ) :
    (DBTerm.ofHFTerm t).abst (HFName.fresh (insert u t.supp)) d = DBTerm.ofHFTerm t :=
  dbTerm_abst_ofHFTerm (fun h ↦ HFName.fresh_notMem _ (Finset.mem_insert_of_mem h)) d

private def transDB (dt : DBTerm) : DBFormula :=
  .neg (.ex (.neg (.disj (.neg (.mem (.bvar 0) dt))
    (.neg (.ex (.neg (.disj (.neg (.mem (.bvar 0) (.bvar 1))) (.mem (.bvar 0) dt))))))))

private lemma toDB_isTransForm (t : HFTerm) : (isTransForm t).toDB = transDB (.ofHFTerm t) := by
  have hz : HFName.fresh (insert (HFName.fresh t.supp) t.supp) ≠ HFName.fresh t.supp := fun h ↦ by
    have hm := HFName.fresh_notMem (insert (HFName.fresh t.supp) t.supp)
    rw [h] at hm; exact hm (Finset.mem_insert_self _ _)
  rw [isTransForm_def, HFFormula.subset_def]
  simp [transDB, HFFormula.all2_def, HFFormula.all_def, HFFormula.imp_def, hz]

@[simp, grind =] theorem supp_isTransForm (t : HFTerm) : (isTransForm t).supp = t.supp := by
  rw [HFFormula.supp_def, toDB_isTransForm]; simp [transDB]

@[simp, grind =] theorem subst_isTransForm (t : HFTerm) (i : HFName) (x : HFTerm) :
    (isTransForm t).subst i x = isTransForm (t.subst i x) := by
  ext; rw [HFFormula.toDB_subst, toDB_isTransForm, toDB_isTransForm]; simp [transDB]

@[simp, grind =] theorem evalIn_isTransForm (M : Type*) [HFStructure M] (e : HFName → M)
    (t : HFTerm) : (isTransForm t).evalIn M e ↔ IsTransIn M (t.evalIn M e) := by
  have hu : HFName.fresh t.supp ∉ t.supp := HFName.fresh_notMem t.supp
  rw [isTransForm_def, HFFormula.evalIn_all2_of_notMem_supp M e hu, isTransIn_def]
  refine forall_congr' fun a ↦ imp_congr_right fun _ ↦ ?_
  rw [HFFormula.evalIn_subset, subsetIn_def]; simp only [HFTerm.evalIn_var, Function.update_self]
  rw [HFTerm.evalIn_congr M fun k hk ↦
    Function.update_of_ne (fun hku : k = HFName.fresh t.supp ↦ hu (hku ▸ hk)) a e]

section TransitiveSuperset

variable {M : Type*} [HFStructure M] [IsHFModel M]

@[simp] theorem isTransIn_zero : IsTransIn M HFStructure.zero :=
  fun u hu ↦ False.elim (not_mem_zero u hu)

/-- Every element `x : M` in an `IsHFModel` is contained in a transitive set `T : M`. -/
theorem exists_isTransIn_superset (x : M) : ∃ T : M, IsTransIn M T ∧ subsetIn M x T := by
  have hdef : IsDefinablePred M (fun w ↦ ∃ T : M, IsTransIn M T ∧ subsetIn M w T) :=
    ⟨.ex (.ofNat 1) (.conj (isTransForm (fv 1)) (.subset (fv 0) (fv 1))),
      .ofNat 0, fun _ ↦ HFStructure.zero, fun _ ↦ by simp [subsetIn_def]⟩
  refine IsHFModel.induction_on_definable hdef ⟨HFStructure.zero, isTransIn_zero, subsetIn_refl _⟩
    ?_ x
  rintro a b ⟨Ta, hTa, haSub⟩ ⟨Tb, hTb, hbSub⟩
  let Tb' := HFStructure.eats Tb b
  have hTb' : IsTransIn M Tb' := fun u hu w hwu ↦
    (mem_eats_iff.1 hu).elim (fun huTb ↦ mem_eats_of_mem b (hTb u huTb w hwu))
      (fun hub ↦ mem_eats_of_mem b (hbSub w (hub ▸ hwu)))
  obtain ⟨T, hT⟩ := exists_unionIn Ta Tb'
  refine ⟨T, fun u hu w hwu ↦ ?_, eats_subsetIn_iff.2 ⟨fun u hu ↦ (hT u).2 (Or.inl (haSub u hu)),
    (hT b).2 (Or.inr (mem_eats_self Tb b))⟩⟩
  exact ((hT u).1 hu).elim (fun huTa ↦ (hT w).2 (Or.inl (hTa u huTa w hwu)))
    (fun huTb' ↦ (hT w).2 (Or.inr (hTb' u huTb' w hwu)))

end TransitiveSuperset

/-! ### Part III.3: Internal Kuratowski pairs, triples, numerals, and `HFTerm.evalIn` bridges -/

/-- Internal von Neumann successor `x ◁ x` in `M`. -/
def succIn {M : Type*} [HFStructure M] (x : M) : M := HFStructure.eats x x
theorem succIn_def {M : Type*} [HFStructure M] (x : M) : succIn x = HFStructure.eats x x := by rfl

/-- Internal singleton `{x} = 0 ◁ x` in `M`. -/
def singletonIn {M : Type*} [HFStructure M] (x : M) : M := HFStructure.eats HFStructure.zero x
theorem singletonIn_def {M : Type*} [HFStructure M] (x : M) :
    singletonIn x = HFStructure.eats HFStructure.zero x := by rfl

/-- Internal unordered pair `{x, y} = (0 ◁ x) ◁ y` in `M`. -/
def upairIn {M : Type*} [HFStructure M] (x y : M) : M := HFStructure.eats (singletonIn x) y
theorem upairIn_def {M : Type*} [HFStructure M] (x y : M) :
    upairIn x y = HFStructure.eats (singletonIn x) y := by rfl

/-- Internal Kuratowski ordered pair `⟨x, y⟩ = {{x}, {x, y}}` in `M`. -/
def pairIn {M : Type*} [HFStructure M] (x y : M) : M := upairIn (singletonIn x) (upairIn x y)
theorem pairIn_def {M : Type*} [HFStructure M] (x y : M) :
    pairIn x y = upairIn (singletonIn x) (upairIn x y) := by rfl

/-- Internal ordered triple `⟨x, y, z⟩ = pairIn x (pairIn y z)` in `M`. -/
def tuple3In {M : Type*} [HFStructure M] (x y z : M) : M := pairIn x (pairIn y z)
theorem tuple3In_def {M : Type*} [HFStructure M] (x y z : M) :
    tuple3In x y z = pairIn x (pairIn y z) := by rfl

/-- Internal von Neumann numeral `SUCC^n 0` in `M`. -/
def ofNatIn (M : Type*) [HFStructure M] : ℕ → M
  | 0 => HFStructure.zero | n + 1 => succIn (ofNatIn M n)
theorem ofNatIn_def (M : Type*) [HFStructure M] (n : ℕ) :
    ofNatIn M n = match n with | 0 => HFStructure.zero | n + 1 => succIn (ofNatIn M n) :=
  ofNatIn.eq_def M n
@[simp, grind =] theorem ofNatIn_zero (M : Type*) [HFStructure M] :
    ofNatIn M 0 = HFStructure.zero := by rfl
@[simp, grind =] theorem ofNatIn_succ (M : Type*) [HFStructure M] (n : ℕ) :
    ofNatIn M (n + 1) = succIn (ofNatIn M n) := by rfl

namespace HFTerm

section EvalInBridges

variable (M : Type*) [HFStructure M]

/-- Evaluating `t.succ` in `M` equals `succIn (t.evalIn M e)`. -/
theorem evalIn_succ_eq_succIn (e : HFName → M) (t : HFTerm) :
    t.succ.evalIn M e = succIn (t.evalIn M e) := by rw [evalIn_succ, succIn_def]

/-- Evaluating `t.singleton` in `M` equals `singletonIn (t.evalIn M e)`. -/
theorem evalIn_singleton_eq_singletonIn (e : HFName → M) (t : HFTerm) :
    t.singleton.evalIn M e = singletonIn (t.evalIn M e) := by rw [evalIn_singleton, singletonIn_def]

/-- Evaluating `t.upair u` in `M` equals `upairIn (t.evalIn M e) (u.evalIn M e)`. -/
theorem evalIn_upair_eq_upairIn (e : HFName → M) (t u : HFTerm) :
    (t.upair u).evalIn M e = upairIn (t.evalIn M e) (u.evalIn M e) := by
  rw [evalIn_upair, upairIn_def, singletonIn_def]

@[simp, grind =] theorem evalIn_pair (e : HFName → M) (t u : HFTerm) :
    (t.pair u).evalIn M e = pairIn (t.evalIn M e) (u.evalIn M e) := by
  rw [pair_def, evalIn_upair, evalIn_singleton, evalIn_upair, pairIn_def, upairIn_def,
    singletonIn_def, singletonIn_def, upairIn_def, singletonIn_def]

@[simp, grind =] theorem evalIn_tuple3 (e : HFName → M) (t u v : HFTerm) :
    (t.tuple3 u v).evalIn M e = tuple3In (t.evalIn M e) (u.evalIn M e) (v.evalIn M e) := by
  rw [tuple3_def, evalIn_pair, evalIn_pair, tuple3In_def]

@[simp, grind =] theorem evalIn_ofNat (e : HFName → M) (n : ℕ) :
    (HFTerm.ofNat n).evalIn M e = ofNatIn M n := by
  induction n with
  | zero => simp
  | succ _ ih => rw [HFTerm.ofNat_succ, evalIn_succ, ih, ofNatIn_succ, succIn_def]

end EvalInBridges

end HFTerm

section PairsInModel

variable {M : Type*} [HFStructure M] [IsHFModel M]

@[simp, grind =] theorem mem_succIn_iff {u x : M} :
    HFStructure.mem u (succIn x) ↔ HFStructure.mem u x ∨ u = x := by rw [succIn_def, mem_eats_iff]
@[simp] theorem succIn_ne_zero (x : M) : succIn x ≠ HFStructure.zero := by
  rw [succIn_def]; exact eats_ne_zero x x

/-- `succIn` is injective in any `IsHFModel M`. -/
theorem succIn_injective : Function.Injective (succIn : M → M) := fun x y h ↦ by
  by_contra hne
  exact not_mem_and_mem ⟨(mem_succIn_iff.1 (h ▸ mem_succIn_iff.2 (Or.inr rfl))).resolve_right hne,
    (mem_succIn_iff.1 (h.symm ▸ mem_succIn_iff.2 (Or.inr rfl))).resolve_right (Ne.symm hne)⟩
@[simp] theorem succIn_inj {x y : M} : succIn x = succIn y ↔ x = y := succIn_injective.eq_iff

@[simp, grind =] theorem mem_singletonIn_iff {u x : M} :
    HFStructure.mem u (singletonIn x) ↔ u = x := by simp [singletonIn_def]
@[simp] theorem singletonIn_ne_zero (x : M) : singletonIn x ≠ HFStructure.zero := by
  rw [singletonIn_def]; exact eats_ne_zero _ _
@[simp] theorem singletonIn_inj {x y : M} : singletonIn x = singletonIn y ↔ x = y :=
  ⟨fun h ↦ mem_singletonIn_iff.1 (h ▸ mem_singletonIn_iff.2 rfl), fun h ↦ h ▸ rfl⟩

@[simp, grind =] theorem mem_upairIn_iff {u x y : M} :
    HFStructure.mem u (upairIn x y) ↔ u = x ∨ u = y := by simp [upairIn_def]
@[simp] theorem upairIn_self (x : M) : upairIn x x = singletonIn x := ext_mem fun _ ↦ by simp

/-- Symmetry of internal unordered pairs. -/
theorem upairIn_comm (x y : M) : upairIn x y = upairIn y x := ext_mem fun _ ↦ by simp [or_comm]

@[simp] theorem upairIn_eq_singletonIn_iff {x y z : M} :
    upairIn x y = singletonIn z ↔ x = z ∧ y = z :=
  ⟨fun h ↦ ⟨mem_singletonIn_iff.1 (h ▸ mem_upairIn_iff.2 (Or.inl rfl)),
      mem_singletonIn_iff.1 (h ▸ mem_upairIn_iff.2 (Or.inr rfl))⟩,
    fun ⟨hx, hy⟩ ↦ by rw [hx, hy, upairIn_self]⟩
@[simp] theorem singletonIn_eq_upairIn_iff {x y z : M} :
    singletonIn x = upairIn y z ↔ x = y ∧ x = z := by
  rw [eq_comm, upairIn_eq_singletonIn_iff]; simp [eq_comm]

/-- Equality criterion for internal unordered pairs `upairIn`. -/
@[simp] theorem upairIn_eq_iff {x₁ y₁ x₂ y₂ : M} :
    upairIn x₁ y₁ = upairIn x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ ∨ x₁ = y₂ ∧ y₁ = x₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun ⟨hx, hy⟩ ↦ by rw [hx, hy])
    (fun ⟨hx, hy⟩ ↦ by rw [hx, hy, upairIn_comm])⟩
  have hx₁ := mem_upairIn_iff.1 (h ▸ mem_upairIn_iff.2 (Or.inl rfl))
  have hy₁ := mem_upairIn_iff.1 (h ▸ mem_upairIn_iff.2 (Or.inr rfl))
  have hx₂ := mem_upairIn_iff.1 (h.symm ▸ mem_upairIn_iff.2 (Or.inl rfl))
  have hy₂ := mem_upairIn_iff.1 (h.symm ▸ mem_upairIn_iff.2 (Or.inr rfl))
  rcases hx₁ with rfl | rfl <;> rcases hy₁ with rfl | rfl
  · rcases hy₂ with rfl | rfl <;> exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · rcases hx₂ with rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

@[simp, grind =] theorem mem_pairIn_iff {u x y : M} :
    HFStructure.mem u (pairIn x y) ↔ u = singletonIn x ∨ u = upairIn x y := by simp [pairIn_def]
@[simp] theorem pairIn_ne_zero (x y : M) : pairIn x y ≠ HFStructure.zero := by
  rw [pairIn_def, upairIn_def]; exact eats_ne_zero _ _

@[simp] theorem pairIn_inj {x₁ y₁ x₂ y₂ : M} :
    pairIn x₁ y₁ = pairIn x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  rw [pairIn_def, pairIn_def, upairIn_eq_iff]
  refine ⟨?_, fun ⟨hx, hy⟩ ↦ Or.inl (by rw [hx, hy]; exact ⟨rfl, rfl⟩)⟩
  rintro (⟨hs, hu⟩ | ⟨hsu, hus⟩)
  · obtain rfl := singletonIn_inj.1 hs
    rcases upairIn_eq_iff.1 hu with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := singletonIn_eq_upairIn_iff.1 hsu
    exact ⟨rfl, (upairIn_eq_singletonIn_iff.1 hus).2⟩

theorem mem_singletonIn_pairIn_iff {i j v : M} :
    HFStructure.mem (singletonIn i) (pairIn j v) ↔ i = j := by
  rw [mem_pairIn_iff, singletonIn_inj, singletonIn_eq_upairIn_iff]
  exact ⟨fun h ↦ h.elim id And.left, Or.inl⟩

@[simp] theorem tuple3In_ne_zero (x y z : M) : tuple3In x y z ≠ HFStructure.zero := by
  rw [tuple3In_def]; exact pairIn_ne_zero _ _
@[simp] theorem tuple3In_inj {x₁ y₁ z₁ x₂ y₂ z₂ : M} :
    tuple3In x₁ y₁ z₁ = tuple3In x₂ y₂ z₂ ↔ x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by
  rw [tuple3In_def, tuple3In_def, pairIn_inj, pairIn_inj]

end PairsInModel

/-! ### Part III.4: Internal von Neumann ordinals (`IsOrdIn`, `isOrdForm`) and ordinal induction -/

/-- Internal von Neumann ordinal predicate in `M`. -/
def IsOrdIn (M : Type*) [HFStructure M] (k : M) : Prop :=
  IsTransIn M k ∧ ∀ u : M, HFStructure.mem u k → IsTransIn M u
theorem isOrdIn_def (M : Type*) [HFStructure M] (k : M) :
    IsOrdIn M k ↔ IsTransIn M k ∧ ∀ u : M, HFStructure.mem u k → IsTransIn M u := Iff.rfl

/-- Every element of an internal von Neumann ordinal is an internal von Neumann ordinal. -/
theorem IsOrdIn.of_mem {M : Type*} [HFStructure M] {k u : M} (hk : IsOrdIn M k)
    (hu : HFStructure.mem u k) : IsOrdIn M u :=
  ⟨hk.2 u hu, fun w hwu ↦ hk.2 w (hk.1 u hu w hwu)⟩

/-- Concrete bounded first-order formula expressing `IsOrdIn` on `t`. -/
def isOrdForm (t : HFTerm) : HFFormula :=
  HFFormula.conj (isTransForm t)
    (HFFormula.all2 (HFName.fresh t.supp) t (isTransForm (.var (HFName.fresh t.supp))))
theorem isOrdForm_def (t : HFTerm) :
    isOrdForm t = HFFormula.conj (isTransForm t)
      (HFFormula.all2 (HFName.fresh t.supp) t (isTransForm (.var (HFName.fresh t.supp)))) := by rfl

private def ordDB (dt : DBTerm) : DBFormula :=
  .neg (.disj (.neg (transDB dt)) (.neg (.neg (.ex (.neg (.disj (.neg (.mem (.bvar 0) dt))
    (.neg (.ex (.neg (.disj (.neg (.mem (.bvar 0) (.bvar 1)))
      (.neg (.ex (.neg (.disj (.neg (.mem (.bvar 0) (.bvar 1)))
        (.mem (.bvar 0) (.bvar 2))))))))))))))))

private lemma toDB_isOrdForm (t : HFTerm) : (isOrdForm t).toDB = ordDB (.ofHFTerm t) := by
  rw [isOrdForm_def]
  simp [ordDB, transDB, HFFormula.conj_def, HFFormula.all2_def, HFFormula.all_def,
    HFFormula.imp_def, toDB_isTransForm]

@[simp, grind =] theorem supp_isOrdForm (t : HFTerm) : (isOrdForm t).supp = t.supp := by
  rw [HFFormula.supp_def, toDB_isOrdForm]; simp [ordDB, transDB]

@[simp, grind =] theorem subst_isOrdForm (t : HFTerm) (i : HFName) (x : HFTerm) :
    (isOrdForm t).subst i x = isOrdForm (t.subst i x) := by
  ext; rw [HFFormula.toDB_subst, toDB_isOrdForm, toDB_isOrdForm]; simp [ordDB, transDB]

@[simp, grind =] theorem evalIn_isOrdForm (M : Type*) [HFStructure M] (e : HFName → M)
    (t : HFTerm) : (isOrdForm t).evalIn M e ↔ IsOrdIn M (t.evalIn M e) := by
  have hu : HFName.fresh t.supp ∉ t.supp := HFName.fresh_notMem t.supp
  rw [isOrdForm_def, HFFormula.evalIn_conj, evalIn_isTransForm,
    HFFormula.evalIn_all2_of_notMem_supp M e hu, isOrdIn_def]
  exact and_congr_right' (forall_congr' fun a ↦ imp_congr_right fun _ ↦ by simp)

/-- `IsOrdIn M` is first-order definable over any `HFStructure M`. -/
theorem isDefinablePred_isOrdIn (M : Type*) [HFStructure M] : IsDefinablePred M (IsOrdIn M) :=
  ⟨isOrdForm (fv 0), .ofNat 0, fun _ ↦ HFStructure.zero, fun _ ↦ by simp⟩

section OrdinalsInModel

variable {M : Type*} [HFStructure M] [IsHFModel M]

@[simp] theorem isOrdIn_zero : IsOrdIn M HFStructure.zero :=
  ⟨isTransIn_zero, fun u hu ↦ False.elim (not_mem_zero u hu)⟩

/-- If `x` is internally transitive, then `succIn x` is internally transitive. -/
theorem IsTransIn.succIn {x : M} (hx : IsTransIn M x) :
    IsTransIn M (Papers.arxiv_2104_14260.succIn x) :=
  fun u hu w hwu ↦ (mem_succIn_iff.1 hu).elim
    (fun hux ↦ mem_succIn_iff.2 (Or.inl (hx u hux w hwu)))
    (fun hux ↦ mem_succIn_iff.2 (Or.inl (hux ▸ hwu)))

/-- If `k` is an internal von Neumann ordinal, then `succIn k` is an internal ordinal. -/
theorem IsOrdIn.succIn {k : M} (hk : IsOrdIn M k) :
    IsOrdIn M (Papers.arxiv_2104_14260.succIn k) :=
  ⟨hk.1.succIn, fun u hu ↦ (mem_succIn_iff.1 hu).elim (hk.2 u) fun huk ↦ huk ▸ hk.1⟩

@[simp] theorem isOrdIn_ofNatIn (n : ℕ) : IsOrdIn M (ofNatIn M n) := by
  induction n with
  | zero => exact isOrdIn_zero
  | succ _ ih => exact ih.succIn

/-- `ofNatIn M : ℕ → M` is injective in any `IsHFModel M`. -/
theorem ofNatIn_injective : Function.Injective (ofNatIn M)
  | 0, 0, _ => rfl
  | 0, n + 1, h => False.elim (succIn_ne_zero (ofNatIn M n) h.symm)
  | m + 1, 0, h => False.elim (succIn_ne_zero (ofNatIn M m) h)
  | _ + 1, _ + 1, h => congrArg Nat.succ (ofNatIn_injective (succIn_injective h))
@[simp] theorem ofNatIn_inj {m n : ℕ} : ofNatIn M m = ofNatIn M n ↔ m = n :=
  ofNatIn_injective.eq_iff

/-- No Kuratowski ordered pair `pairIn x y` is an internal von Neumann ordinal. -/
@[simp] theorem not_isOrdIn_pairIn (x y : M) : ¬ IsOrdIn M (pairIn x y) := fun h ↦ by
  have hx_mem := h.1 (singletonIn x) (mem_pairIn_iff.2 (Or.inl rfl)) x (mem_singletonIn_iff.2 rfl)
  rcases mem_pairIn_iff.1 hx_mem with hsing | hupair
  · have hx : HFStructure.mem x (singletonIn x) := mem_singletonIn_iff.2 rfl
    rw [← hsing] at hx; exact not_mem_self x hx
  · have hx : HFStructure.mem x (upairIn x y) := mem_upairIn_iff.2 (Or.inl rfl)
    rw [← hupair] at hx; exact not_mem_self x hx

/-- Definable strong ordinal induction in any `IsHFModel M`. -/
theorem IsOrdIn.strong_induction_of_definable {Φ : M → Prop} (hΦ : IsDefinablePred M Φ)
    (hstep : ∀ k : M, IsOrdIn M k → (∀ j : M, HFStructure.mem j k → Φ j) → Φ k)
    {k : M} (hk : IsOrdIn M k) : Φ k :=
  mem_induction_of_definable ((isDefinablePred_isOrdIn M).imp hΦ)
    (fun x ih hx ↦ hstep x hx fun j hj ↦ ih j hj (hx.of_mem hj)) k hk

/-- Trichotomy (linearity) of internal membership across internal von Neumann ordinals. -/
theorem IsOrdIn.trichotomy {k₁ k₂ : M} (hk₁ : IsOrdIn M k₁) (hk₂ : IsOrdIn M k₂) :
    HFStructure.mem k₁ k₂ ∨ k₁ = k₂ ∨ HFStructure.mem k₂ k₁ := by
  have houter : IsDefinablePred M
      (fun a ↦ ∀ b : M, IsOrdIn M b → HFStructure.mem a b ∨ a = b ∨ HFStructure.mem b a) :=
    ⟨.all (.ofNat 1) (.imp (isOrdForm (fv 1))
      (.disj (.mem (fv 0) (fv 1)) (.disj (.eq (fv 0) (fv 1)) (.mem (fv 1) (fv 0))))),
      .ofNat 0, fun _ ↦ HFStructure.zero, fun _ ↦ by simp⟩
  refine IsOrdIn.strong_induction_of_definable houter (fun a ha iha b hb ↦ ?_) hk₁ k₂ hk₂
  have hinner : IsDefinablePred M (fun b' ↦ HFStructure.mem a b' ∨ a = b' ∨ HFStructure.mem b' a) :=
    (isDefinablePred_const_mem a).or
      ((isDefinablePred_eq_const a).congr (fun _ ↦ eq_comm) |>.or (isDefinablePred_mem_const a))
  refine IsOrdIn.strong_induction_of_definable hinner (fun c hc ihc ↦ ?_) hb
  by_cases hac : subsetIn M a c
  · by_cases hca : subsetIn M c a
    · exact Or.inr (Or.inl (eq_iff_subsetIn_and_subsetIn.2 ⟨hac, hca⟩))
    · simp only [subsetIn_def, not_forall] at hca; obtain ⟨u, huc, huna⟩ := hca
      exact (ihc u huc).elim (fun hau ↦ Or.inl (hc.1 u huc a hau))
        fun h ↦ h.elim (fun h ↦ Or.inl (h ▸ huc)) fun hua ↦ False.elim (huna hua)
  · simp only [subsetIn_def, not_forall] at hac; obtain ⟨u, hua, hunc⟩ := hac
    exact (iha u hua c hc).elim (fun huc ↦ False.elim (hunc huc))
      fun h ↦ h.elim (fun h ↦ Or.inr (Or.inr (h ▸ hua)))
        fun hcu ↦ Or.inr (Or.inr (ha.1 u hua c hcu))

/-- For internal ordinals, `k₁ ⊆ k₂` iff `k₁ ∈ k₂ ∨ k₁ = k₂`. -/
theorem IsOrdIn.subsetIn_iff_mem_or_eq {k₁ k₂ : M} (hk₁ : IsOrdIn M k₁) (hk₂ : IsOrdIn M k₂) :
    subsetIn M k₁ k₂ ↔ HFStructure.mem k₁ k₂ ∨ k₁ = k₂ :=
  ⟨fun hsub ↦ (hk₁.trichotomy hk₂).elim Or.inl fun h ↦ h.elim Or.inr
    fun h21 ↦ False.elim (not_mem_self k₂ (hsub k₂ h21)),
    fun h ↦ h.elim (hk₂.1 k₁) fun heq ↦ heq ▸ subsetIn_refl k₁⟩

/-- Strict monotonicity of `succIn` on internal ordinals: `j ∈ k → succIn j ∈ succIn k`. -/
theorem IsOrdIn.succIn_mem_succIn {j k : M} (hk : IsOrdIn M k) (hj : HFStructure.mem j k) :
    HFStructure.mem (Papers.arxiv_2104_14260.succIn j)
      (Papers.arxiv_2104_14260.succIn k) := by
  have hsub : subsetIn M (Papers.arxiv_2104_14260.succIn j) k := by
    rw [succIn_def, eats_subsetIn_iff]; exact ⟨hk.1 j hj, hj⟩
  exact mem_succIn_iff.2 (((hk.of_mem hj).succIn.subsetIn_iff_mem_or_eq hk).1 hsub)

private lemma exists_max_mem_of_forall_isOrdIn (x : M)
    (hx : ∀ u : M, HFStructure.mem u x → IsOrdIn M u) :
    x = HFStructure.zero ∨ ∃ m : M, HFStructure.mem m x ∧
      ∀ u : M, HFStructure.mem u x → subsetIn M u m := by
  have hdef : IsDefinablePred M (fun z ↦ (∀ u : M, HFStructure.mem u z → IsOrdIn M u) →
      z = HFStructure.zero ∨ ∃ m : M, HFStructure.mem m z ∧
        ∀ u : M, HFStructure.mem u z → subsetIn M u m) :=
    ⟨.imp (.all2 (.ofNat 1) (fv 0) (isOrdForm (fv 1)))
      (.disj (.eq (fv 0) .zero) (.ex2 (.ofNat 1) (fv 0)
        (.all2 (.ofNat 2) (fv 0) (.subset (fv 2) (fv 1))))),
      .ofNat 0, fun _ ↦ HFStructure.zero, fun _ ↦ by simp [subsetIn_def]⟩
  refine IsHFModel.induction_on_definable hdef (fun _ ↦ Or.inl rfl) (fun a b iha _ hab ↦ ?_) x hx
  have ha_ord : ∀ u : M, HFStructure.mem u a → IsOrdIn M u :=
    fun u hu ↦ hab u (mem_eats_of_mem b hu)
  have hb_ord : IsOrdIn M b := hab b (mem_eats_self a b)
  rcases iha ha_ord with rfl | ⟨ma, hma, hma_max⟩
  · exact Or.inr ⟨b, mem_eats_self _ b,
      fun u hu ↦ ((mem_eats_iff.1 hu).resolve_left (not_mem_zero u)) ▸ subsetIn_refl b⟩
  · have hma_ord : IsOrdIn M ma := ha_ord ma hma
    rcases hma_ord.trichotomy hb_ord with hmab | rfl | hbma
    · exact Or.inr ⟨b, mem_eats_self a b, fun u hu ↦ (mem_eats_iff.1 hu).elim
        (fun hua ↦ subsetIn_trans (hma_max u hua) (hb_ord.1 ma hmab))
        (fun hub ↦ hub ▸ subsetIn_refl b)⟩
    · exact Or.inr ⟨ma, mem_eats_self a ma, fun u hu ↦ (mem_eats_iff.1 hu).elim
        (hma_max u) (fun hum ↦ hum ▸ subsetIn_refl ma)⟩
    · exact Or.inr ⟨ma, mem_eats_of_mem b hma, fun u hu ↦ (mem_eats_iff.1 hu).elim
        (hma_max u) (fun hub ↦ hub ▸ hma_ord.1 b hbma)⟩

/-- Zero-or-successor classification of internal ordinals in any `IsHFModel M`. -/
theorem IsOrdIn.eq_zero_or_exists_succIn {k : M} (hk : IsOrdIn M k) :
    k = HFStructure.zero ∨ ∃ j : M, IsOrdIn M j ∧ k = Papers.arxiv_2104_14260.succIn j := by
  rcases exists_max_mem_of_forall_isOrdIn k (fun u hu ↦ hk.of_mem hu) with rfl | ⟨j, hjk, hjmax⟩
  · exact Or.inl rfl
  · have hj_ord : IsOrdIn M j := hk.of_mem hjk
    refine Or.inr ⟨j, hj_ord, eq_iff_subsetIn_and_subsetIn.2 ⟨fun u hu ↦ ?_, ?_⟩⟩
    · exact mem_succIn_iff.2 (((hk.of_mem hu).subsetIn_iff_mem_or_eq hj_ord).1 (hjmax u hu))
    · rw [succIn_def, eats_subsetIn_iff]; exact ⟨hk.1 j hjk, hjk⟩

end OrdinalsInModel

/-! ### Part III.5: Internal finite `k`-element sequences (`IsSeqIn`, `isSeqForm`) -/

/-- `s` is an internal `k`-element sequence in `M` when `k` is an internal ordinal and `s` is a
set of ordered pairs with domain `k` that is total and single-valued on `k`. -/
def IsSeqIn (M : Type*) [HFStructure M] (s k : M) : Prop :=
  IsOrdIn M k ∧
    (∀ p : M, HFStructure.mem p s → ∃ i v : M, HFStructure.mem i k ∧ p = pairIn i v) ∧
    (∀ i : M, HFStructure.mem i k → ∃ v : M, HFStructure.mem (pairIn i v) s) ∧
    (∀ i v₁ v₂ : M, HFStructure.mem (pairIn i v₁) s → HFStructure.mem (pairIn i v₂) s → v₁ = v₂)
theorem isSeqIn_def (M : Type*) [HFStructure M] (s k : M) :
    IsSeqIn M s k ↔ IsOrdIn M k ∧
      (∀ p : M, HFStructure.mem p s → ∃ i v : M, HFStructure.mem i k ∧ p = pairIn i v) ∧
      (∀ i : M, HFStructure.mem i k → ∃ v : M, HFStructure.mem (pairIn i v) s) ∧
      (∀ i v₁ v₂ : M, HFStructure.mem (pairIn i v₁) s →
        HFStructure.mem (pairIn i v₂) s → v₁ = v₂) := Iff.rfl

/-- Single-valuedness projection for an internal sequence `IsSeqIn M s k`. -/
theorem IsSeqIn.unique_val {M : Type*} [HFStructure M] {s k i v₁ v₂ : M} (hs : IsSeqIn M s k)
    (h₁ : HFStructure.mem (pairIn i v₁) s) (h₂ : HFStructure.mem (pairIn i v₂) s) : v₁ = v₂ :=
  hs.2.2.2 i v₁ v₂ h₁ h₂

/-- Concrete first-order formula (with all universal quantifiers bounded) expressing `IsSeqIn`. -/
def isSeqForm (s t_k : HFTerm) : HFFormula :=
  let av := s.supp ∪ t_k.supp
  let p₁ := HFName.freshN av 1; let p₂ := HFName.freshN av 2
  let i := HFName.freshN av 3; let v := HFName.freshN av 4
  .conj (isOrdForm t_k) (.conj
    (.all2 p₁ s (.ex2 i t_k (.ex v (.eq (.var p₁) ((HFTerm.var i).pair (.var v))))))
    (.conj (.all2 i t_k (.ex v (.mem ((HFTerm.var i).pair (.var v)) s)))
      (.all2 p₁ s (.all2 p₂ s (.all2 i t_k (.imp
        (.conj (.mem (HFTerm.singleton (.var i)) (.var p₁))
          (.mem (HFTerm.singleton (.var i)) (.var p₂))) (.eq (.var p₁) (.var p₂))))))))
theorem isSeqForm_def (s t_k : HFTerm) :
    isSeqForm s t_k =
      let av := s.supp ∪ t_k.supp
      let p₁ := HFName.freshN av 1; let p₂ := HFName.freshN av 2
      let i := HFName.freshN av 3; let v := HFName.freshN av 4
      .conj (isOrdForm t_k) (.conj
        (.all2 p₁ s (.ex2 i t_k (.ex v (.eq (.var p₁) ((HFTerm.var i).pair (.var v))))))
        (.conj (.all2 i t_k (.ex v (.mem ((HFTerm.var i).pair (.var v)) s)))
          (.all2 p₁ s (.all2 p₂ s (.all2 i t_k (.imp
            (.conj (.mem (HFTerm.singleton (.var i)) (.var p₁))
              (.mem (HFTerm.singleton (.var i)) (.var p₂))) (.eq (.var p₁) (.var p₂)))))))) :=
  by rfl

@[simp] private lemma dbTerm_abst_freshN_left (s t : HFTerm) (n d : ℕ) :
    (DBTerm.ofHFTerm s).abst (HFName.freshN (s.supp ∪ t.supp) n) d = DBTerm.ofHFTerm s :=
  dbTerm_abst_ofHFTerm (fun h ↦ HFName.freshN_notMem _ n (Finset.mem_union_left _ h)) d
@[simp] private lemma dbTerm_abst_freshN_right (s t : HFTerm) (n d : ℕ) :
    (DBTerm.ofHFTerm t).abst (HFName.freshN (s.supp ∪ t.supp) n) d = DBTerm.ofHFTerm t :=
  dbTerm_abst_ofHFTerm (fun h ↦ HFName.freshN_notMem _ n (Finset.mem_union_right _ h)) d

private def dbPair (a b : DBTerm) : DBTerm :=
  .eats (.eats .zero (.eats .zero a)) (.eats (.eats .zero a) b)

private def seqDBGen (d1 d2 dtk : DBTerm) : DBFormula :=
  .neg (.disj (.neg (ordDB dtk)) (.neg (.neg (.disj
    (.neg (.neg (.ex (.neg (.disj (.neg (.mem (.bvar 0) d1)) (.ex (.neg (.disj
      (.neg (.mem (.bvar 0) dtk)) (.neg (.ex (.eq (.bvar 2) (dbPair (.bvar 1) (.bvar 0)))))))))))))
    (.neg (.neg (.disj
      (.neg (.neg (.ex (.neg (.disj (.neg (.mem (.bvar 0) dtk))
        (.ex (.mem (dbPair (.bvar 1) (.bvar 0)) d2)))))))
      (.neg (.neg (.ex (.neg (.disj (.neg (.mem (.bvar 0) d1)) (.neg (.ex (.neg (.disj
        (.neg (.mem (.bvar 0) d2)) (.neg (.ex (.neg (.disj (.neg (.mem (.bvar 0) dtk))
          (.disj (.neg (.neg (.disj (.neg (.mem (.eats .zero (.bvar 0)) (.bvar 2)))
            (.neg (.mem (.eats .zero (.bvar 0)) (.bvar 1))))))
            (.eq (.bvar 2) (.bvar 1)))))))))))))))))))))))

private lemma toDB_isSeqForm (s t_k : HFTerm) :
    (isSeqForm s t_k).toDB = seqDBGen (.ofHFTerm s) (.ofHFTerm s) (.ofHFTerm t_k) := by
  rw [isSeqForm_def]
  simp [seqDBGen, dbPair, HFFormula.conj_def, HFFormula.all2_def, HFFormula.ex2_def,
    HFFormula.all_def, HFFormula.imp_def, HFTerm.pair_def, HFTerm.upair_def, HFTerm.singleton_def,
    toDB_isOrdForm]

@[simp, grind =] theorem supp_isSeqForm (s t_k : HFTerm) :
    (isSeqForm s t_k).supp = s.supp ∪ t_k.supp := by
  rw [HFFormula.supp_def, toDB_isSeqForm]; ext a; simp [seqDBGen, ordDB, transDB, dbPair]

@[simp, grind =] theorem subst_isSeqForm (s t_k : HFTerm) (j : HFName) (x : HFTerm) :
    (isSeqForm s t_k).subst j x = isSeqForm (s.subst j x) (t_k.subst j x) := by
  ext; rw [HFFormula.toDB_subst, toDB_isSeqForm, toDB_isSeqForm]
  simp [seqDBGen, ordDB, transDB, dbPair]

section SequencesInModel

variable {M : Type*} [HFStructure M] [IsHFModel M]

@[simp, grind =] theorem evalIn_isSeqForm (e : HFName → M) (s t_k : HFTerm) :
    (isSeqForm s t_k).evalIn M e ↔ IsSeqIn M (s.evalIn M e) (t_k.evalIn M e) := by
  let av := s.supp ∪ t_k.supp
  let p₁ := HFName.freshN av 1; let p₂ := HFName.freshN av 2
  let i := HFName.freshN av 3; let v := HFName.freshN av 4
  have hp₁ : p₁ ∉ s.supp ∧ p₁ ∉ t_k.supp := by simpa [p₁, av] using HFName.freshN_notMem av 1
  have hp₂ : p₂ ∉ s.supp ∧ p₂ ∉ t_k.supp := by simpa [p₂, av] using HFName.freshN_notMem av 2
  have hi : i ∉ s.supp ∧ i ∉ t_k.supp := by simpa [i, av] using HFName.freshN_notMem av 3
  have hv : v ∉ s.supp ∧ v ∉ t_k.supp := by simpa [v, av] using HFName.freshN_notMem av 4
  have hcs : ∀ (env : HFName → M), (∀ k ∈ s.supp, env k = e k) → s.evalIn M env = s.evalIn M e :=
    fun _ h ↦ HFTerm.evalIn_congr M h
  have hct : ∀ (env : HFName → M), (∀ k ∈ t_k.supp, env k = e k) →
      t_k.evalIn M env = t_k.evalIn M e := fun _ h ↦ HFTerm.evalIn_congr M h
  rw [isSeqForm_def, HFFormula.evalIn_conj, evalIn_isOrdForm, HFFormula.evalIn_conj,
    HFFormula.evalIn_conj, isSeqIn_def]
  refine and_congr_right' ?_
  have hc₂ : (HFFormula.all2 p₁ s (.ex2 i t_k (.ex v
      (.eq (.var p₁) ((HFTerm.var i).pair (.var v)))))).evalIn M e ↔
      (∀ p : M, HFStructure.mem p (s.evalIn M e) →
        ∃ a b : M, HFStructure.mem a (t_k.evalIn M e) ∧ p = pairIn a b) := by
    rw [HFFormula.evalIn_all2_of_notMem_supp M e hp₁.1]
    refine forall_congr' fun p ↦ imp_congr_right fun _ ↦ ?_
    rw [HFFormula.evalIn_ex2_of_notMem_supp M _ hi.2, hct _ fun k hk ↦
      Function.update_of_ne (fun hkp : k = p₁ ↦ hp₁.2 (hkp ▸ hk)) p e]
    exact exists_congr fun a ↦ by simp [p₁, i, v, exists_and_left]
  have hc₃ : (HFFormula.all2 i t_k
      (.ex v (.mem ((HFTerm.var i).pair (.var v)) s))).evalIn M e ↔
      (∀ a : M, HFStructure.mem a (t_k.evalIn M e) →
        ∃ b : M, HFStructure.mem (pairIn a b) (s.evalIn M e)) := by
    rw [HFFormula.evalIn_all2_of_notMem_supp M e hi.2]
    refine forall_congr' fun a ↦ imp_congr_right fun _ ↦ ?_
    simp only [HFFormula.evalIn_ex, HFFormula.evalIn_mem, HFTerm.evalIn_pair, HFTerm.evalIn_var]
    refine exists_congr fun b ↦ ?_
    rw [hcs _ fun k hk ↦ by
      simp [Function.update_of_ne (fun hkv : k = v ↦ hv.1 (hkv ▸ hk)),
        Function.update_of_ne (fun hki : k = i ↦ hi.1 (hki ▸ hk))]]; simp [i, v]
  have hc₄ : (HFFormula.all2 p₁ s (.all2 p₂ s (.all2 i t_k (.imp
      (.conj (.mem (HFTerm.singleton (.var i)) (.var p₁))
        (.mem (HFTerm.singleton (.var i)) (.var p₂)))
      (.eq (.var p₁) (.var p₂)))))).evalIn M e ↔
      (∀ q₁ : M, HFStructure.mem q₁ (s.evalIn M e) → ∀ q₂ : M, HFStructure.mem q₂ (s.evalIn M e) →
        ∀ a : M, HFStructure.mem a (t_k.evalIn M e) →
          HFStructure.mem (singletonIn a) q₁ ∧ HFStructure.mem (singletonIn a) q₂ → q₁ = q₂) := by
    rw [HFFormula.evalIn_all2_of_notMem_supp M e hp₁.1]
    refine forall_congr' fun q₁ ↦ imp_congr_right fun _ ↦ ?_
    rw [HFFormula.evalIn_all2_of_notMem_supp M _ hp₂.1, hcs _ fun k hk ↦
      Function.update_of_ne (fun hkp : k = p₁ ↦ hp₁.1 (hkp ▸ hk)) q₁ e]
    refine forall_congr' fun q₂ ↦ imp_congr_right fun _ ↦ ?_
    rw [HFFormula.evalIn_all2_of_notMem_supp M _ hi.2, hct _ fun k hk ↦ by
      simp [Function.update_of_ne (fun hkp : k = p₂ ↦ hp₂.2 (hkp ▸ hk)),
        Function.update_of_ne (fun hkp : k = p₁ ↦ hp₁.2 (hkp ▸ hk))]]
    exact forall_congr' fun a ↦ imp_congr_right fun _ ↦ by
      simp [p₁, p₂, i, HFTerm.evalIn_singleton, ← singletonIn_def]
  rw [hc₂, hc₃, hc₄]
  refine ⟨fun ⟨hdom, htot, huniq⟩ ↦ ⟨hdom, htot, fun a v₁ v₂ h₁ h₂ ↦ ?_⟩,
    fun ⟨hdom, htot, huniq⟩ ↦ ⟨hdom, htot, fun q₁ hq₁ q₂ hq₂ a _ ⟨hs₁, hs₂⟩ ↦ ?_⟩⟩
  · obtain ⟨a', _, ha_mem, heq⟩ := hdom _ h₁; obtain ⟨rfl, _⟩ := pairIn_inj.1 heq
    exact (pairIn_inj.1 (huniq _ h₁ _ h₂ a ha_mem
      ⟨mem_singletonIn_pairIn_iff.2 rfl, mem_singletonIn_pairIn_iff.2 rfl⟩)).2
  · obtain ⟨a₁, v₁, _, rfl⟩ := hdom q₁ hq₁; obtain ⟨a₂, v₂, _, rfl⟩ := hdom q₂ hq₂
    obtain rfl : a = a₁ := mem_singletonIn_pairIn_iff.1 hs₁
    obtain rfl : a = a₂ := mem_singletonIn_pairIn_iff.1 hs₂
    rw [huniq a v₁ v₂ hq₁ hq₂]

/-- `0` is the unique internal `0`-element sequence. -/
theorem isSeqIn_zero : IsSeqIn M HFStructure.zero HFStructure.zero :=
  ⟨isOrdIn_zero, fun p hp ↦ False.elim (not_mem_zero p hp),
    fun i hi ↦ False.elim (not_mem_zero i hi),
    fun _ _ _ h₁ _ ↦ False.elim (not_mem_zero _ h₁)⟩

@[simp] theorem isSeqIn_zero_right_iff {s : M} :
    IsSeqIn M s HFStructure.zero ↔ s = HFStructure.zero := by
  refine ⟨fun hs ↦ eq_zero_iff_forall_not_mem.2 fun p hp ↦ ?_, ?_⟩
  · obtain ⟨i, _, hi, _⟩ := hs.2.1 p hp; exact not_mem_zero i hi
  · rintro rfl; exact isSeqIn_zero

/-- No pair `(i, v)` in an internal `k`-element sequence `s` can have `i = k`. -/
theorem IsSeqIn.not_mem_pairIn_self {s k v : M} (hs : IsSeqIn M s k) :
    ¬ HFStructure.mem (pairIn k v) s := fun hp ↦ by
  obtain ⟨i, _, hik, heq⟩ := hs.2.1 _ hp
  obtain ⟨rfl, _⟩ := pairIn_inj.1 heq; exact not_mem_self k hik

/-- Appending `(k, v)` to a `k`-element sequence produces a `(succIn k)`-element sequence. -/
theorem IsSeqIn.snoc {s k : M} (hs : IsSeqIn M s k) (v : M) :
    IsSeqIn M (HFStructure.eats s (pairIn k v)) (succIn k) := by
  refine ⟨hs.1.succIn, fun p hp ↦ ?_, fun i hi ↦ ?_, fun i v₁ v₂ h₁ h₂ ↦ ?_⟩
  · rcases mem_eats_iff.1 hp with hps | rfl
    · obtain ⟨i, w, hik, rfl⟩ := hs.2.1 p hps
      exact ⟨i, w, mem_succIn_iff.2 (Or.inl hik), rfl⟩
    · exact ⟨k, v, mem_succIn_iff.2 (Or.inr rfl), rfl⟩
  · rcases mem_succIn_iff.1 hi with hik | rfl
    · obtain ⟨w, hw⟩ := hs.2.2.1 i hik; exact ⟨w, mem_eats_of_mem _ hw⟩
    · exact ⟨v, mem_eats_self _ _⟩
  · by_cases hik : i = k
    · subst hik
      have he₁ := (mem_eats_iff.1 h₁).resolve_left hs.not_mem_pairIn_self
      have he₂ := (mem_eats_iff.1 h₂).resolve_left hs.not_mem_pairIn_self
      exact (pairIn_inj.1 he₁).2.trans (pairIn_inj.1 he₂).2.symm
    · exact hs.unique_val ((mem_eats_iff.1 h₁).resolve_right fun h ↦ hik (pairIn_inj.1 h).1)
        ((mem_eats_iff.1 h₂).resolve_right fun h ↦ hik (pairIn_inj.1 h).1)

/-- Restricting a `k`-element sequence `s` to a strictly smaller ordinal `j ∈ k` yields a
`j`-element sub-sequence `s' ⊆ s`. -/
theorem IsSeqIn.restrict {s k j : M} (hs : IsSeqIn M s k) (hj : HFStructure.mem j k) :
    ∃ s' : M, subsetIn M s' s ∧ IsSeqIn M s' j ∧
      ∀ i v : M, HFStructure.mem i j →
        (HFStructure.mem (pairIn i v) s' ↔ HFStructure.mem (pairIn i v) s) := by
  have hdef : IsDefinablePred M (fun p ↦ ∃ i v : M, HFStructure.mem i j ∧ p = pairIn i v) :=
    ⟨.ex2 (.ofNat 2) (fv 1) (.ex (.ofNat 3) (.eq (fv 0) ((fv 2).pair (fv 3)))),
      .ofNat 0, fun _ ↦ j, fun _ ↦ by simp [exists_and_left]⟩
  obtain ⟨s', hs'⟩ := exists_sep_of_definable hdef s
  have hmp : ∀ i v : M, HFStructure.mem i j →
      (HFStructure.mem (pairIn i v) s' ↔ HFStructure.mem (pairIn i v) s) :=
    fun i v hij ↦ (hs' _).trans ⟨And.left, fun hps ↦ ⟨hps, i, v, hij, rfl⟩⟩
  refine ⟨s', fun p hp ↦ ((hs' p).1 hp).1, ⟨hs.1.of_mem hj, fun p hp ↦ ((hs' p).1 hp).2,
    fun i hij ↦ ?_, fun i v₁ v₂ h₁ h₂ ↦ hs.unique_val ((hs' _).1 h₁).1 ((hs' _).1 h₂).1⟩, hmp⟩
  obtain ⟨v, hv⟩ := hs.2.2.1 i (hs.1.1 j hj i hij)
  exact ⟨v, (hmp i v hij).2 hv⟩

end SequencesInModel

/-! ### Part III.6: Internal ordinal addition (`OrdAddIn`, `ordAddForm`) -/

/-- Internal ordinal addition `k₁ + k₂ = k` in `M` via a `(succIn k₂)`-length sequence `s`. -/
def OrdAddIn (M : Type*) [HFStructure M] (k₁ k₂ k : M) : Prop :=
  IsOrdIn M k₁ ∧ IsOrdIn M k₂ ∧
    ∃ s : M, IsSeqIn M s (succIn k₂) ∧ HFStructure.mem (pairIn HFStructure.zero k₁) s ∧
      HFStructure.mem (pairIn k₂ k) s ∧
      ∀ j v : M, HFStructure.mem j k₂ → HFStructure.mem (pairIn j v) s →
        HFStructure.mem (pairIn (succIn j) (succIn v)) s
theorem ordAddIn_def (M : Type*) [HFStructure M] (k₁ k₂ k : M) :
    OrdAddIn M k₁ k₂ k ↔ IsOrdIn M k₁ ∧ IsOrdIn M k₂ ∧
      ∃ s : M, IsSeqIn M s (succIn k₂) ∧ HFStructure.mem (pairIn HFStructure.zero k₁) s ∧
        HFStructure.mem (pairIn k₂ k) s ∧
        ∀ j v : M, HFStructure.mem j k₂ → HFStructure.mem (pairIn j v) s →
          HFStructure.mem (pairIn (succIn j) (succIn v)) s := Iff.rfl

/-- First summand of `OrdAddIn` is an internal ordinal. -/
theorem OrdAddIn.isOrdIn_left {M : Type*} [HFStructure M] {k₁ k₂ k : M}
    (h : OrdAddIn M k₁ k₂ k) : IsOrdIn M k₁ := h.1
/-- Second summand of `OrdAddIn` is an internal ordinal. -/
theorem OrdAddIn.isOrdIn_right {M : Type*} [HFStructure M] {k₁ k₂ k : M}
    (h : OrdAddIn M k₁ k₂ k) : IsOrdIn M k₂ := h.2.1

/-- Concrete first-order formula (with all universal quantifiers bounded) expressing `OrdAddIn`. -/
def ordAddForm (t₁ t₂ t : HFTerm) : HFFormula :=
  let av := t₁.supp ∪ t₂.supp ∪ t.supp
  let vs := HFName.freshN av 1; let vj := HFName.freshN av 2; let vv := HFName.freshN av 3
  .conj (isOrdForm t₁) (.conj (isOrdForm t₂) (.ex vs (.conj (isSeqForm (.var vs) t₂.succ)
    (.conj (.mem (HFTerm.zero.pair t₁) (.var vs)) (.conj (.mem (t₂.pair t) (.var vs))
      (.all2 vj t₂ (.ex vv (.conj (.mem ((HFTerm.var vj).pair (.var vv)) (.var vs))
        (.mem ((HFTerm.var vj).succ.pair (HFTerm.var vv).succ) (.var vs))))))))))
theorem ordAddForm_def (t₁ t₂ t : HFTerm) :
    ordAddForm t₁ t₂ t =
      let av := t₁.supp ∪ t₂.supp ∪ t.supp
      let vs := HFName.freshN av 1; let vj := HFName.freshN av 2; let vv := HFName.freshN av 3
      .conj (isOrdForm t₁) (.conj (isOrdForm t₂) (.ex vs (.conj (isSeqForm (.var vs) t₂.succ)
        (.conj (.mem (HFTerm.zero.pair t₁) (.var vs)) (.conj (.mem (t₂.pair t) (.var vs))
          (.all2 vj t₂ (.ex vv (.conj (.mem ((HFTerm.var vj).pair (.var vv)) (.var vs))
            (.mem ((HFTerm.var vj).succ.pair (HFTerm.var vv).succ) (.var vs)))))))))) := by rfl

@[simp] private lemma dbTerm_abst_freshN3_1 (t₁ t₂ t : HFTerm) (n d : ℕ) :
    (DBTerm.ofHFTerm t₁).abst (HFName.freshN (t₁.supp ∪ (t₂.supp ∪ t.supp)) n) d = .ofHFTerm t₁ :=
  dbTerm_abst_ofHFTerm (fun h ↦ HFName.freshN_notMem _ n (Finset.mem_union_left _ h)) d
@[simp] private lemma dbTerm_abst_freshN3_2 (t₁ t₂ t : HFTerm) (n d : ℕ) :
    (DBTerm.ofHFTerm t₂).abst (HFName.freshN (t₁.supp ∪ (t₂.supp ∪ t.supp)) n) d = .ofHFTerm t₂ :=
  dbTerm_abst_ofHFTerm
    (fun h ↦ HFName.freshN_notMem _ n (Finset.mem_union_right _ (Finset.mem_union_left _ h))) d
@[simp] private lemma dbTerm_abst_freshN3_3 (t₁ t₂ t : HFTerm) (n d : ℕ) :
    (DBTerm.ofHFTerm t).abst (HFName.freshN (t₁.supp ∪ (t₂.supp ∪ t.supp)) n) d = .ofHFTerm t :=
  dbTerm_abst_ofHFTerm
    (fun h ↦ HFName.freshN_notMem _ n (Finset.mem_union_right _ (Finset.mem_union_right _ h))) d

private def ordAddDB (dt₁ dt₂ dt : DBTerm) : DBFormula :=
  .neg (.disj (.neg (ordDB dt₁)) (.neg (.neg (.disj (.neg (ordDB dt₂)) (.neg (.ex
    (.neg (.disj (.neg (seqDBGen (.bvar 1) (.bvar 2) (.eats dt₂ dt₂)))
      (.neg (.neg (.disj (.neg (.mem (dbPair .zero dt₁) (.bvar 0)))
        (.neg (.neg (.disj (.neg (.mem (dbPair dt₂ dt) (.bvar 0)))
          (.neg (.neg (.ex (.neg (.disj (.neg (.mem (.bvar 0) dt₂)) (.ex (.neg (.disj
            (.neg (.mem (dbPair (.bvar 1) (.bvar 0)) (.bvar 2)))
            (.neg (.mem (dbPair (.eats (.bvar 1) (.bvar 1))
              (.eats (.bvar 0) (.bvar 0))) (.bvar 2)))))))))))))))))))))))))

private lemma toDB_ordAddForm (t₁ t₂ t : HFTerm) :
    (ordAddForm t₁ t₂ t).toDB = ordAddDB (.ofHFTerm t₁) (.ofHFTerm t₂) (.ofHFTerm t) := by
  rw [ordAddForm_def]
  simp [ordAddDB, seqDBGen, ordDB, transDB, dbPair, HFFormula.conj_def, HFFormula.all2_def,
    HFFormula.all_def, HFFormula.imp_def, toDB_isSeqForm, toDB_isOrdForm, HFTerm.pair_def,
    HFTerm.upair_def, HFTerm.singleton_def, HFTerm.succ_def]

@[simp, grind =] theorem supp_ordAddForm (t₁ t₂ t : HFTerm) :
    (ordAddForm t₁ t₂ t).supp = t₁.supp ∪ t₂.supp ∪ t.supp := by
  rw [HFFormula.supp_def, toDB_ordAddForm]
  ext a; simp [ordAddDB, seqDBGen, ordDB, transDB, dbPair]; grind

@[simp, grind =] theorem subst_ordAddForm (t₁ t₂ t : HFTerm) (i : HFName) (x : HFTerm) :
    (ordAddForm t₁ t₂ t).subst i x = ordAddForm (t₁.subst i x) (t₂.subst i x) (t.subst i x) := by
  ext; rw [HFFormula.toDB_subst, toDB_ordAddForm, toDB_ordAddForm]
  simp [ordAddDB, seqDBGen, ordDB, transDB, dbPair]

section OrdAddInModel

variable {M : Type*} [HFStructure M] [IsHFModel M]

@[simp, grind =] theorem evalIn_ordAddForm (e : HFName → M) (t₁ t₂ t : HFTerm) :
    (ordAddForm t₁ t₂ t).evalIn M e ↔
      OrdAddIn M (t₁.evalIn M e) (t₂.evalIn M e) (t.evalIn M e) := by
  let av := t₁.supp ∪ t₂.supp ∪ t.supp
  let vs := HFName.freshN av 1; let vj := HFName.freshN av 2; let vv := HFName.freshN av 3
  have hvs : vs ∉ t₁.supp ∧ vs ∉ t₂.supp ∧ vs ∉ t.supp := by
    simpa [vs, av] using HFName.freshN_notMem av 1
  have hvj : vj ∉ t₁.supp ∧ vj ∉ t₂.supp ∧ vj ∉ t.supp := by
    simpa [vj, av] using HFName.freshN_notMem av 2
  rw [ordAddForm_def, HFFormula.evalIn_conj, HFFormula.evalIn_conj, evalIn_isOrdForm,
    evalIn_isOrdForm, HFFormula.evalIn_ex, ordAddIn_def]
  refine and_congr_right' (and_congr_right' (exists_congr fun s ↦ ?_))
  have ht₁s : t₁.evalIn M (Function.update e vs s) = t₁.evalIn M e :=
    HFTerm.evalIn_congr M fun k hk ↦ Function.update_of_ne (fun h : k = vs ↦ hvs.1 (h ▸ hk)) s e
  have ht₂s : t₂.evalIn M (Function.update e vs s) = t₂.evalIn M e :=
    HFTerm.evalIn_congr M fun k hk ↦ Function.update_of_ne (fun h : k = vs ↦ hvs.2.1 (h ▸ hk)) s e
  have hts : t.evalIn M (Function.update e vs s) = t.evalIn M e :=
    HFTerm.evalIn_congr M fun k hk ↦ Function.update_of_ne (fun h : k = vs ↦ hvs.2.2 (h ▸ hk)) s e
  simp only [HFFormula.evalIn_conj, evalIn_isSeqForm, HFFormula.evalIn_mem, HFTerm.evalIn_pair,
    HFTerm.evalIn_succ, HFTerm.evalIn_zero, HFTerm.evalIn_var, Function.update_self, ← succIn_def]
  rw [ht₁s, ht₂s, hts]
  refine and_congr_right fun hs ↦ and_congr_right' (and_congr_right' ?_)
  rw [HFFormula.evalIn_all2_of_notMem_supp M _ hvj.2.1, ht₂s]
  have hstep_form : (∀ j : M, HFStructure.mem j (t₂.evalIn M e) →
      (HFFormula.ex vv (.conj (.mem ((HFTerm.var vj).pair (.var vv)) (.var vs))
        (.mem ((HFTerm.var vj).succ.pair (HFTerm.var vv).succ) (.var vs)))).evalIn M
          (Function.update (Function.update e vs s) vj j)) ↔
      (∀ j : M, HFStructure.mem j (t₂.evalIn M e) → ∃ v : M, HFStructure.mem (pairIn j v) s ∧
        HFStructure.mem (pairIn (succIn j) (succIn v)) s) :=
    forall_congr' fun j ↦ imp_congr_right fun _ ↦ by
      simp [vs, vj, vv, HFTerm.evalIn_succ, ← succIn_def]
  rw [hstep_form]
  refine ⟨fun h j v hj hv ↦ ?_, fun h j hj ↦ ?_⟩
  · obtain ⟨v', hv', hsucc⟩ := h j hj; exact (hs.unique_val hv hv') ▸ hsucc
  · obtain ⟨v, hv⟩ := hs.2.2.1 j (mem_succIn_iff.2 (Or.inl hj)); exact ⟨v, hv, h j v hj hv⟩

/-- Adding `0` on the right leaves any internal ordinal `k₁` unchanged. -/
theorem ordAddIn_zero {k₁ : M} (hk₁ : IsOrdIn M k₁) : OrdAddIn M k₁ HFStructure.zero k₁ := by
  refine ⟨hk₁, isOrdIn_zero, singletonIn (pairIn HFStructure.zero k₁), ?_,
    mem_singletonIn_iff.2 rfl, mem_singletonIn_iff.2 rfl,
    fun j _ hj _ ↦ False.elim (not_mem_zero j hj)⟩
  rw [singletonIn_def]; exact isSeqIn_zero.snoc k₁

/-- Right successor law for internal ordinal addition: `k₁ + succIn k₂ = succIn (k₁ + k₂)`. -/
theorem OrdAddIn.succ_right {k₁ k₂ k : M} (h : OrdAddIn M k₁ k₂ k) :
    OrdAddIn M k₁ (succIn k₂) (succIn k) := by
  obtain ⟨hk₁, hk₂, s, hs, h0, hk, hstep⟩ := h
  refine ⟨hk₁, hk₂.succIn, HFStructure.eats s (pairIn (succIn k₂) (succIn k)),
    hs.snoc (succIn k), mem_eats_of_mem _ h0, mem_eats_self _ _, fun j v hj hv ↦ ?_⟩
  have hne : j ≠ succIn k₂ := fun heq ↦ not_mem_self (succIn k₂) (heq ▸ hj)
  have hvs : HFStructure.mem (pairIn j v) s :=
    (mem_eats_iff.1 hv).resolve_right fun hp ↦ hne (pairIn_inj.1 hp).1
  rcases mem_succIn_iff.1 hj with hjk₂ | rfl
  · exact mem_eats_of_mem _ (hstep j v hjk₂ hvs)
  · obtain rfl : v = k := hs.unique_val hvs hk; exact mem_eats_self _ _

/-- Totality of internal ordinal addition on all pairs of internal ordinals. -/
theorem exists_ordAddIn {k₁ k₂ : M} (hk₁ : IsOrdIn M k₁) (hk₂ : IsOrdIn M k₂) :
    ∃ k : M, OrdAddIn M k₁ k₂ k := by
  have hdef : IsDefinablePred M (fun b ↦ ∃ k : M, OrdAddIn M k₁ b k) :=
    ⟨.ex (.ofNat 2) (ordAddForm (fv 1) (fv 0) (fv 2)), .ofNat 0, fun _ ↦ k₁, fun _ ↦ by simp⟩
  refine IsOrdIn.strong_induction_of_definable hdef (fun b hb ih ↦ ?_) hk₂
  rcases hb.eq_zero_or_exists_succIn with rfl | ⟨j, _, rfl⟩
  · exact ⟨k₁, ordAddIn_zero hk₁⟩
  · obtain ⟨k, hk⟩ := ih j (mem_succIn_iff.2 (Or.inr rfl)); exact ⟨succIn k, hk.succ_right⟩

/-- Single-valuedness (uniqueness) of internal ordinal addition. -/
theorem OrdAddIn.unique {k₁ k₂ k k' : M} (h : OrdAddIn M k₁ k₂ k)
    (h' : OrdAddIn M k₁ k₂ k') : k = k' := by
  obtain ⟨_, hk₂, s₁, hs₁, h0₁, hk_mem₁, hstep₁⟩ := h
  obtain ⟨_, _, s₂, hs₂, h0₂, hk_mem₂, hstep₂⟩ := h'
  have hdef : IsDefinablePred M (fun j ↦ HFStructure.mem j (succIn k₂) →
      ∀ v₁ v₂ : M, HFStructure.mem (pairIn j v₁) s₁ →
        HFStructure.mem (pairIn j v₂) s₂ → v₁ = v₂) := by
    let e : HFName → M := fun n ↦ match n.idx with | 1 => k₂ | 2 => s₁ | _ => s₂
    refine ⟨.imp (.mem (fv 0) (fv 1).succ) (.all (.ofNat 4) (.all (.ofNat 5)
      (.imp (.mem ((fv 0).pair (fv 4)) (fv 2)) (.imp (.mem ((fv 0).pair (fv 5)) (fv 3))
        (.eq (fv 4) (fv 5)))))), .ofNat 0, e, fun _ ↦ by simp [HFTerm.evalIn_succ, ← succIn_def, e]⟩
  have hagree : ∀ j : M, IsOrdIn M j → HFStructure.mem j (succIn k₂) →
      ∀ v₁ v₂ : M, HFStructure.mem (pairIn j v₁) s₁ →
        HFStructure.mem (pairIn j v₂) s₂ → v₁ = v₂ :=
    fun j hj ↦ IsOrdIn.strong_induction_of_definable hdef (fun m hm ih hm_mem v₁ v₂ hv₁ hv₂ ↦ by
      rcases hm.eq_zero_or_exists_succIn with rfl | ⟨i, _, rfl⟩
      · exact (hs₁.unique_val hv₁ h0₁).trans (hs₂.unique_val h0₂ hv₂)
      · have hi_k₂ : HFStructure.mem i k₂ := (mem_succIn_iff.1 hm_mem).elim
          (fun hsi ↦ hk₂.1 (succIn i) hsi i (mem_succIn_iff.2 (Or.inr rfl)))
          fun heq ↦ heq ▸ mem_succIn_iff.2 (Or.inr rfl)
        obtain ⟨w₁, hw₁⟩ := hs₁.2.2.1 i (mem_succIn_iff.2 (Or.inl hi_k₂))
        obtain ⟨w₂, hw₂⟩ := hs₂.2.2.1 i (mem_succIn_iff.2 (Or.inl hi_k₂))
        have hw := ih i (mem_succIn_iff.2 (Or.inr rfl)) (mem_succIn_iff.2 (Or.inl hi_k₂))
          w₁ w₂ hw₁ hw₂
        rw [hs₁.unique_val hv₁ (hstep₁ i w₁ hi_k₂ hw₁),
          hs₂.unique_val hv₂ (hstep₂ i w₂ hi_k₂ hw₂), hw]) hj
  exact hagree k₂ hk₂ (mem_succIn_iff.2 (Or.inr rfl)) k k' hk_mem₁ hk_mem₂

/-- Every sum produced by `OrdAddIn` is an internal von Neumann ordinal. -/
theorem OrdAddIn.isOrdIn_sum {k₁ k₂ k : M} (h : OrdAddIn M k₁ k₂ k) : IsOrdIn M k := by
  have hdef : IsDefinablePred M (fun b ↦ ∀ res : M, OrdAddIn M k₁ b res → IsOrdIn M res) :=
    ⟨.all (.ofNat 2) (.imp (ordAddForm (fv 1) (fv 0) (fv 2)) (isOrdForm (fv 2))),
      .ofNat 0, fun _ ↦ k₁, fun _ ↦ by simp⟩
  refine IsOrdIn.strong_induction_of_definable hdef (fun b hb ih res hres ↦ ?_) h.isOrdIn_right k h
  rcases hb.eq_zero_or_exists_succIn with rfl | ⟨j, hj, rfl⟩
  · exact (hres.unique (ordAddIn_zero h.isOrdIn_left)) ▸ h.isOrdIn_left
  · obtain ⟨sum_j, hsum_j⟩ := exists_ordAddIn h.isOrdIn_left hj
    obtain rfl : res = succIn sum_j := hres.unique hsum_j.succ_right
    exact (ih j (mem_succIn_iff.2 (Or.inr rfl)) sum_j hsum_j).succIn

/-- Strict right `<`-monotonicity of internal ordinal addition: if `j₂ ∈ k₂`, then
`k₁ + j₂ ∈ k₁ + k₂`. -/
theorem OrdAddIn.lt_right {k₁ k₂ j₂ sum₁ sum₂ : M} (h₁ : OrdAddIn M k₁ k₂ sum₁)
    (h₂ : OrdAddIn M k₁ j₂ sum₂) (hj : HFStructure.mem j₂ k₂) :
    HFStructure.mem sum₂ sum₁ := by
  have hdef : IsDefinablePred M (fun b ↦ ∀ s₁ : M,
      OrdAddIn M k₁ b s₁ → HFStructure.mem j₂ b → HFStructure.mem sum₂ s₁) := by
    let e : HFName → M := fun n ↦ match n.idx with | 1 => k₁ | 2 => j₂ | _ => sum₂
    refine ⟨.all (.ofNat 4) (.imp (ordAddForm (fv 1) (fv 0) (fv 4))
      (.imp (.mem (fv 2) (fv 0)) (.mem (fv 3) (fv 4)))), .ofNat 0, e, fun _ ↦ by simp [e]⟩
  refine IsOrdIn.strong_induction_of_definable hdef (fun b hb ih s₁ hs₁ hjb ↦ ?_)
    h₁.isOrdIn_right sum₁ h₁ hj
  rcases hb.eq_zero_or_exists_succIn with rfl | ⟨m, hm, rfl⟩
  · exact False.elim (not_mem_zero j₂ hjb)
  · obtain ⟨sm, hsm⟩ := exists_ordAddIn h₁.isOrdIn_left hm
    obtain rfl : s₁ = succIn sm := hs₁.unique hsm.succ_right
    exact (mem_succIn_iff.1 hjb).elim
      (fun hjm ↦ mem_succIn_iff.2 (Or.inl (ih m (mem_succIn_iff.2 (Or.inr rfl)) sm hsm hjm)))
      fun hjm ↦ mem_succIn_iff.2 (Or.inr (h₂.unique (hjm ▸ hsm)))

/-- Strict left `<`-monotonicity of internal ordinal addition: if `j₁ ∈ k₁`, then
`j₁ + k₂ ∈ k₁ + k₂`. -/
theorem OrdAddIn.lt_left {k₁ j₁ k₂ sum₁ sum₂ : M} (h₁ : OrdAddIn M k₁ k₂ sum₁)
    (h₂ : OrdAddIn M j₁ k₂ sum₂) (hj : HFStructure.mem j₁ k₁) :
    HFStructure.mem sum₂ sum₁ := by
  have hdef : IsDefinablePred M (fun b ↦ ∀ s₁ s₂ : M,
      OrdAddIn M k₁ b s₁ → OrdAddIn M j₁ b s₂ → HFStructure.mem s₂ s₁) := by
    let e : HFName → M := fun n ↦ if n.idx = 1 then k₁ else j₁
    refine ⟨.all (.ofNat 3) (.all (.ofNat 4) (.imp (ordAddForm (fv 1) (fv 0) (fv 3))
      (.imp (ordAddForm (fv 2) (fv 0) (fv 4)) (.mem (fv 4) (fv 3))))),
      .ofNat 0, e, fun _ ↦ by simp [e]⟩
  refine IsOrdIn.strong_induction_of_definable hdef (fun b hb ih s₁ s₂ hs₁ hs₂ ↦ ?_)
    h₁.isOrdIn_right sum₁ sum₂ h₁ h₂
  rcases hb.eq_zero_or_exists_succIn with rfl | ⟨m, hm, rfl⟩
  · exact (hs₁.unique (ordAddIn_zero h₁.isOrdIn_left)) ▸
      (hs₂.unique (ordAddIn_zero h₂.isOrdIn_left)) ▸ hj
  · obtain ⟨sm₁, hsm₁⟩ := exists_ordAddIn h₁.isOrdIn_left hm
    obtain ⟨sm₂, hsm₂⟩ := exists_ordAddIn h₂.isOrdIn_left hm
    obtain rfl : s₁ = succIn sm₁ := hs₁.unique hsm₁.succ_right
    obtain rfl : s₂ = succIn sm₂ := hs₂.unique hsm₂.succ_right
    exact hsm₁.isOrdIn_sum.succIn_mem_succIn
      (ih m (mem_succIn_iff.2 (Or.inr rfl)) sm₁ sm₂ hsm₁ hsm₂)

/-- Internal ordinal addition on numerals agrees with natural-number addition. -/
theorem ordAddIn_ofNatIn (m n : ℕ) :
    OrdAddIn M (ofNatIn M m) (ofNatIn M n) (ofNatIn M (m + n)) := by
  induction n with
  | zero => simpa using ordAddIn_zero (isOrdIn_ofNatIn m)
  | succ _ ih => exact ih.succ_right

end OrdAddInModel

private lemma nonvacuous_standard_model (m n : ℕ) :
    let _ : HFStructure HFSet := ⟨0, HFSet.eats, (· ∈ ·)⟩
    ∃ _ : IsHFModel HFSet, OrdAddIn HFSet (ofNatIn HFSet m) (ofNatIn HFSet n)
      (ofNatIn HFSet (m + n)) := by
  let _ : HFStructure HFSet := ⟨0, HFSet.eats, (· ∈ ·)⟩
  have _ : IsHFModel HFSet :=
    ⟨HFSet.hf1, HFSet.hf2, fun A i e h0 heats x ↦
      HFSet.induction_on_eats (P := fun z ↦ A.evalIn HFSet (Function.update e i z)) h0 heats x⟩
  exact ⟨inferInstance, ordAddIn_ofNatIn m n⟩

end Papers.arxiv_2104_14260
