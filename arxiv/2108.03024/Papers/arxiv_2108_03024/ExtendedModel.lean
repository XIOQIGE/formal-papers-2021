module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Sinnl,
   "An iterative exact algorithm for the weighted fair sequences problem",
   arXiv:2108.03024 (v1), https://arxiv.org/abs/2108.03024.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2108_03024.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Weighted Fair Sequences: Symmetry Breaking, Extended MIP, and Figure 1 Benchmark

This module formalizes the rotational and exchange symmetry-breaking inequalities
(``, ``), the occurrence-count extended MIP formulation
(``, ``), end-to-end exactness of the `\ineqs` and `\enhanced`
iterative exact algorithms (Section 3.2), and the worked Figure 1 (``)
benchmark with joint intended-domain non-vacuity from Markus Sinnl, *"An iterative exact
algorithm for the weighted fair sequences problem"*, `arXiv:2108.03024v1`
(`wfs-techreport.tex`).

## Main declarations

- **Symmetry-breaking inequalities and joint validity**:
  `Papers.arxiv_2108_03024.SatisfiesRotSymBreak`,
  `Papers.arxiv_2108_03024.SatisfiesExchSymBreak`,
  `Papers.arxiv_2108_03024.exists_symBreak_seq`,
  `Papers.arxiv_2108_03024.counterexample_eq_sym2_literal`.
- **Extended MIP formulation and ceiling-gap cuts**:
  `Papers.arxiv_2108_03024.IsExtendedMIPFeasible`,
  `Papers.arxiv_2108_03024.SatisfiesExtendedCut`,
  `Papers.arxiv_2108_03024.canonicalD`,
  `Papers.arxiv_2108_03024.exists_extended_mip_and_cut`,
  `Papers.arxiv_2108_03024.counterexample_eq_d2_without_onehot`.
- **Enhanced MIP formulations and end-to-end exactness**:
  `Papers.arxiv_2108_03024.liftedMinOcc`,
  `Papers.arxiv_2108_03024.liftedMaxOcc`,
  `Papers.arxiv_2108_03024.IsIneqsMIPFeasible`,
  `Papers.arxiv_2108_03024.IsEnhancedMIPFeasible`,
  `Papers.arxiv_2108_03024.ineqsIterVal`,
  `Papers.arxiv_2108_03024.enhancedIterVal`,
  `Papers.arxiv_2108_03024.ineqsIterVal_eq_wfsOptVal`,
  `Papers.arxiv_2108_03024.enhancedIterVal_eq_wfsOptVal`.
- **Figure 1 benchmark and joint non-vacuity**:
  `Papers.arxiv_2108_03024.fig1Weights`, `Papers.arxiv_2108_03024.fig1Demands`,
  `Papers.arxiv_2108_03024.fig1MaxLen`, `Papers.arxiv_2108_03024.fig1SeqA`,
  `Papers.arxiv_2108_03024.fig1SeqB`, `Papers.arxiv_2108_03024.fig1_wfsOptVal_eq_48`,
  `Papers.arxiv_2108_03024.fig1_joint_nonvacuity`.

## Source correspondence

Anchored to `wfs-techreport.tex`:

- Figure 1 worked instance (``, lines 117–137):
  `fig1Weights`, `fig1Demands`, `fig1MaxLen`, `fig1SeqA`, `fig1SeqB`, `fig1_wfsOptVal_eq_48`.
- Symmetry-breaking constraints (``, ``, lines 272–280):
  `SatisfiesRotSymBreak`, `SatisfiesExchSymBreak`, `exists_symBreak_seq`.
- Extended MIP model and valid cuts (``, ``, lines 282–299):
  `IsExtendedMIPFeasible`, `SatisfiesExtendedCut`, `canonicalD`, `exists_extended_mip_and_cut`.
- Algorithmic configurations `\ineqs` and `\enhanced` (Section 3.2, lines 322–330):
  `IsIneqsMIPFeasible`, `IsEnhancedMIPFeasible`, `ineqsIterVal_eq_wfsOptVal`,
  `enhancedIterVal_eq_wfsOptVal`.

## Formalization Notes

- In `\eqref{eq:sym2}` (`wfs-techreport.tex`, line 278), the summation on the left-hand side is
  printed as `\sum_{1 \leq t \leq \mathcal{T}'} x^t_\ell \geq x^t_{\ell+1}`, reusing the outer
  quantifier index `t` with upper limit `\mathcal{T}'` instead of the prefix sum
  `\sum_{1 \leq t' \leq t} x^{t'}_\ell \geq x^t_{\ell+1}` required by the accompanying text
  ("the one with smaller index must be placed first in the solution sequence"). Formalized via
  `SatisfiesExchSymBreak` with prefix upper bound `t' ≤ t`; the literal full-range sum is refuted
  in `counterexample_eq_sym2_literal`.
- In `\eqref{eq:d}`–`\eqref{eq:d2}` (`wfs-techreport.tex`, lines 286–295), the one-hot indicator
  constraint `\sum_{1 \leq j \leq M^*_i} d^j_i = 1` is stated in prose ("indicate the number of
  times symbol `a_i` is appearing") and omitted from the display equations;
  `counterexample_eq_d2_without_onehot` shows that `\eqref{eq:d2}` can fail without it.
-/

@[expose] public section

namespace Papers.arxiv_2108_03024

/-! ### 0. Computable Evaluation Bridge for Concrete `Fin`-Indexed Sequences -/

section ConcreteEval

private def evalOccPositions {n T' : ℕ} (S : Fin T' → Fin n) (a : Fin n) : List (Fin T') :=
  (List.finRange T').filter (fun t ↦ S t = a)

private lemma evalOccPositions_eq_occPositions {n T' : ℕ} (S : Fin T' → Fin n) (a : Fin n) :
    evalOccPositions S a = occPositions S a := by
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
    (((List.pairwise_lt_finRange T').filter _).imp le_of_lt)
    ((pairwise_lt_occPositions S a).imp le_of_lt) ?_
  refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange T').filter _)
    (pairwise_lt_occPositions S a).nodup).mpr fun t ↦ ?_
  simp

private def evalConsecDists {n T' : ℕ} (S : Fin T' → Fin n) (a : Fin n) : List ℕ :=
  match evalOccPositions S a with
  | [] => []
  | p₁ :: rest =>
      List.zipWith (fun p q : Fin T' ↦ q.val - p.val) (p₁ :: rest) rest ++
        [T' + p₁.val - ((p₁ :: rest).getLast (List.cons_ne_nil _ _)).val]

private lemma evalConsecDists_eq {n T' : ℕ} (S : Fin T' → Fin n) (a : Fin n) :
    evalConsecDists S a = symbolConsecDists S a := by
  simp only [evalConsecDists, symbolConsecDists_def, evalOccPositions_eq_occPositions]
  rfl

private def evalMaxDist {n T' : ℕ} (S : Fin T' → Fin n) (a : Fin n) : ℕ :=
  (evalConsecDists S a).foldr max 0

private lemma evalMaxDist_eq {n T' : ℕ} (S : Fin T' → Fin n) (a : Fin n) :
    evalMaxDist S a = maxSymbolDist S a := by
  simp only [evalMaxDist, maxSymbolDist_def, evalConsecDists_eq]

private def evalWfsObj {n T' : ℕ} (w : Fin n → ℕ) (S : Fin T' → Fin n) : ℕ :=
  (List.finRange n).foldr (fun a acc ↦ max (w a * evalMaxDist S a) acc) 0

private lemma evalWfsObj_eq {n T' : ℕ} (w : Fin n → ℕ) (S : Fin T' → Fin n) :
    evalWfsObj w S = wfsObj w S := by
  rw [wfsObj_def, evalWfsObj]
  have hfold : ∀ (l : List (Fin n)) (s : Finset (Fin n)),
      l.foldr (fun a acc ↦ max (w a * evalMaxDist S a) acc)
        (s.sup (fun a ↦ w a * maxSymbolDist S a)) =
      (l.toFinset ∪ s).sup (fun a ↦ w a * maxSymbolDist S a) := by
    intro l
    induction l with
    | nil => intro s; simp
    | cons a l ih =>
      intro s
      rw [List.foldr_cons, ih, evalMaxDist_eq, List.toFinset_cons, Finset.insert_union,
        Finset.sup_insert]
  have h0 : (0 : ℕ) = (∅ : Finset (Fin n)).sup (fun a ↦ w a * maxSymbolDist S a) := by simp
  rw [h0, hfold]
  congr 1
  ext a
  simp

private lemma occCount_fin_eq {n T' : ℕ} (S : Fin T' → Fin n) (a : Fin n) :
    occCount S a = (evalOccPositions S a).length := by
  rw [evalOccPositions_eq_occPositions, length_occPositions]

end ConcreteEval

/-! ### 1. Symmetry-Breaking Constraints and Joint Validity -/

section SymmetryBreaking

/-- Rotational symmetry-breaking constraint `\eqref{eq:sym}` fixing symbol `0` at position `0`. -/
def SatisfiesRotSymBreak {n T' : ℕ} (x : Fin (n + 1) → Fin (T' + 1) → ℤ) : Prop :=
  x 0 0 = 1

lemma satisfiesRotSymBreak_def {n T' : ℕ} (x : Fin (n + 1) → Fin (T' + 1) → ℤ) :
    SatisfiesRotSymBreak x = (x 0 0 = 1) := rfl

@[simp, grind =]
lemma satisfiesRotSymBreak_iff {n T' : ℕ} {x : Fin (n + 1) → Fin (T' + 1) → ℤ} :
    SatisfiesRotSymBreak x ↔ x 0 0 = 1 := Iff.rfl

lemma satisfiesRotSymBreak_canonicalX_iff {n T' : ℕ} (S : Fin (T' + 1) → Fin (n + 1)) :
    SatisfiesRotSymBreak (canonicalX S) ↔ S 0 = 0 := by
  rw [satisfiesRotSymBreak_iff]
  by_cases h : S 0 = 0 <;> simp [h]

/-- Exchange symmetry-breaking constraint `\eqref{eq:sym2}`: whenever adjacent symbols `ℓ` and
`ℓ + 1` share identical weight `w` and minimum demand `f`, `ℓ + 1` may appear at position `t`
only if `ℓ` has already appeared at some position `t' ≤ t`. -/
def SatisfiesExchSymBreak {n T' : ℕ} (w f : Fin n → ℕ) (x : Fin n → Fin T' → ℤ) : Prop :=
  ∀ (ℓ : Fin n) (hℓ : ℓ.val + 1 < n),
    w ℓ = w ⟨ℓ.val + 1, hℓ⟩ → f ℓ = f ⟨ℓ.val + 1, hℓ⟩ →
    ∀ t : Fin T', x ⟨ℓ.val + 1, hℓ⟩ t ≤ ∑ t' ∈ Finset.univ.filter (· ≤ t), x ℓ t'

lemma satisfiesExchSymBreak_def {n T' : ℕ} (w f : Fin n → ℕ) (x : Fin n → Fin T' → ℤ) :
    SatisfiesExchSymBreak w f x =
      (∀ (ℓ : Fin n) (hℓ : ℓ.val + 1 < n),
        w ℓ = w ⟨ℓ.val + 1, hℓ⟩ → f ℓ = f ⟨ℓ.val + 1, hℓ⟩ →
        ∀ t : Fin T', x ⟨ℓ.val + 1, hℓ⟩ t ≤ ∑ t' ∈ Finset.univ.filter (· ≤ t), x ℓ t') := rfl

@[simp, grind =]
lemma satisfiesExchSymBreak_iff {n T' : ℕ} {w f : Fin n → ℕ} {x : Fin n → Fin T' → ℤ} :
    SatisfiesExchSymBreak w f x ↔
      ∀ (ℓ : Fin n) (hℓ : ℓ.val + 1 < n),
        w ℓ = w ⟨ℓ.val + 1, hℓ⟩ → f ℓ = f ⟨ℓ.val + 1, hℓ⟩ →
        ∀ t : Fin T', x ⟨ℓ.val + 1, hℓ⟩ t ≤ ∑ t' ∈ Finset.univ.filter (· ≤ t), x ℓ t' := Iff.rfl

private noncomputable def firstOcc {T' : ℕ} {α : Type*} (S : Fin T' → α) (a : α) : ℕ :=
  if h : (occFinset S a).Nonempty then ((occFinset S a).min' h).val else T'

private lemma firstOcc_eq_zero_of_apply_zero {T' : ℕ} {α : Type*} {S : Fin (T' + 1) → α}
    {a : α} (h0 : S 0 = a) : firstOcc S a = 0 := by
  have hne : (occFinset S a).Nonempty := ⟨0, mem_occFinset_iff.mpr h0⟩
  simp only [firstOcc, hne, ↓reduceDIte]
  have hle : ((occFinset S a).min' hne).val ≤ (0 : Fin (T' + 1)).val :=
    Finset.min'_le _ 0 (mem_occFinset_iff.mpr h0)
  simp only [Fin.val_zero] at hle
  omega

private lemma firstOcc_comp_equiv {T' : ℕ} {α β : Type*} (e : α ≃ β) (S : Fin T' → α) (a : α) :
    firstOcc (e ∘ S) (e a) = firstOcc S a := by
  simp only [firstOcc, occFinset_comp_equiv]

private lemma satisfiesExchSymBreak_canonicalX_of_firstOcc {n T' : ℕ} {w f : Fin n → ℕ}
    {S : Fin T' → Fin n}
    (hfirst : ∀ (ℓ : Fin n) (hℓ : ℓ.val + 1 < n),
      w ℓ = w ⟨ℓ.val + 1, hℓ⟩ → f ℓ = f ⟨ℓ.val + 1, hℓ⟩ →
      firstOcc S ℓ ≤ firstOcc S ⟨ℓ.val + 1, hℓ⟩) :
    SatisfiesExchSymBreak w f (canonicalX S) := by
  intro ℓ hℓ hw hf t
  let ℓ' : Fin n := ⟨ℓ.val + 1, hℓ⟩
  have hnonneg : ∀ u : Fin T', 0 ≤ canonicalX S ℓ u := fun u ↦ (isBinaryInt_canonicalX S ℓ u).nonneg
  by_cases ht : S t = ℓ'
  · rw [canonicalX_of_eq ht]
    have hne' : (occFinset S ℓ').Nonempty := ⟨t, mem_occFinset_iff.mpr ht⟩
    have hf'_le : firstOcc S ℓ' ≤ t.val := by
      simp only [firstOcc, hne', ↓reduceDIte]
      exact Finset.min'_le _ t (mem_occFinset_iff.mpr ht)
    have hf_lt : firstOcc S ℓ < T' :=
      lt_of_le_of_lt (hfirst ℓ hℓ hw hf) (lt_of_le_of_lt hf'_le t.isLt)
    have hne : (occFinset S ℓ).Nonempty := by
      by_contra hempty
      have hT : firstOcc S ℓ = T' := by simp only [firstOcc, hempty, ↓reduceDIte]
      omega
    let t₀ : Fin T' := (occFinset S ℓ).min' hne
    have ht₀_eq : S t₀ = ℓ := mem_occFinset_iff.mp (Finset.min'_mem _ hne)
    have ht₀_val : firstOcc S ℓ = t₀.val := by simp only [firstOcc, hne, ↓reduceDIte]; rfl
    have ht₀_le : t₀ ≤ t := by
      change t₀.val ≤ t.val
      have h1 : firstOcc S ℓ ≤ firstOcc S ℓ' := hfirst ℓ hℓ hw hf
      omega
    have ht₀_mem : t₀ ∈ Finset.univ.filter (· ≤ t) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₀_le⟩
    calc
      (1 : ℤ) = canonicalX S ℓ t₀ := (canonicalX_of_eq ht₀_eq).symm
      _ ≤ ∑ t' ∈ Finset.univ.filter (· ≤ t), canonicalX S ℓ t' :=
        Finset.single_le_sum (fun u _ ↦ hnonneg u) ht₀_mem
  · rw [canonicalX_of_ne ht]
    exact Finset.sum_nonneg fun u _ ↦ hnonneg u

private noncomputable def fiberKey {m T' : ℕ} (S : Fin T' → Fin m) (a : Fin m) : ℕ :=
  firstOcc S a * m + a.val

private lemma fiberKey_injective {m T' : ℕ} (S : Fin T' → Fin m) :
    Function.Injective (fiberKey S) := by
  intro a b hab
  unfold fiberKey at hab
  have ha := a.isLt
  have hb := b.isLt
  have hf_eq : firstOcc S a = firstOcc S b := by
    rcases lt_trichotomy (firstOcc S a) (firstOcc S b) with hlt | heq | hgt
    · have hmul : firstOcc S a * m + m ≤ firstOcc S b * m := by
        simpa [Nat.succ_mul] using Nat.mul_le_mul_right m hlt
      omega
    · exact heq
    · have hmul : firstOcc S b * m + m ≤ firstOcc S a * m := by
        simpa [Nat.succ_mul] using Nat.mul_le_mul_right m hgt
      omega
  rw [hf_eq] at hab
  ext
  omega

private lemma fiberKey_lt_iff {m T' : ℕ} (S : Fin T' → Fin m) (a b : Fin m) :
    fiberKey S a < fiberKey S b ↔
      firstOcc S a < firstOcc S b ∨ (firstOcc S a = firstOcc S b ∧ a.val < b.val) := by
  unfold fiberKey
  have ha := a.isLt
  have hb := b.isLt
  rcases lt_trichotomy (firstOcc S a) (firstOcc S b) with hlt | heq | hgt
  · have hmul : firstOcc S a * m + m ≤ firstOcc S b * m := by
      simpa [Nat.succ_mul] using Nat.mul_le_mul_right m hlt
    omega
  · rw [heq]
    omega
  · have hmul : firstOcc S b * m + m ≤ firstOcc S a * m := by
      simpa [Nat.succ_mul] using Nat.mul_le_mul_right m hgt
    omega

private noncomputable def wfClass {m : ℕ} (w f : Fin m → ℕ) (p : ℕ × ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun a ↦ (w a, f a) = p)

private lemma mem_wfClass_iff {m : ℕ} {w f : Fin m → ℕ} {p : ℕ × ℕ} {a : Fin m} :
    a ∈ wfClass w f p ↔ (w a, f a) = p := by
  simp [wfClass]

private noncomputable def fiberOrderEquiv {m T' : ℕ} (w f : Fin m → ℕ) (S : Fin T' → Fin m)
    (p : ℕ × ℕ) : wfClass w f p ≃ wfClass w f p :=
  let C := wfClass w f p
  let K := C.image (fiberKey S)
  let hcard : C.card = K.card := (Finset.card_image_of_injective C (fiberKey_injective S)).symm
  let bijK : C ≃ K :=
    (Equiv.Set.image (fiberKey S) C (fiberKey_injective S)).trans
      { toFun := fun y ↦ ⟨y.1, by
          rcases y.2 with ⟨c, hc, hce⟩
          exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨c, hc, hce⟩)⟩
        invFun := fun y ↦ ⟨y.1, by
          rcases Finset.mem_image.mp (Finset.mem_coe.mp y.2) with ⟨c, hc, hce⟩
          exact ⟨c, hc, hce⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  let isoK : Fin C.card ≃o K := K.orderIsoOfFin hcard.symm
  let isoC : Fin C.card ≃o C := C.orderIsoOfFin rfl
  bijK.trans (isoK.symm.trans isoC).toEquiv

private lemma fiberOrderEquiv_lt_iff {m T' : ℕ} (w f : Fin m → ℕ) (S : Fin T' → Fin m)
    (p : ℕ × ℕ) (x y : wfClass w f p) :
    (fiberOrderEquiv w f S p x).1 < (fiberOrderEquiv w f S p y).1 ↔
      fiberKey S x.1 < fiberKey S y.1 := by
  let C := wfClass w f p
  let K := C.image (fiberKey S)
  let hcard : C.card = K.card := (Finset.card_image_of_injective C (fiberKey_injective S)).symm
  let iso : K ≃o C := (K.orderIsoOfFin hcard.symm).symm.trans (C.orderIsoOfFin rfl)
  exact iso.lt_iff_lt

private lemma fiberOrderEquiv_congr {m T' : ℕ} (w f : Fin m → ℕ) (S : Fin T' → Fin m)
    {p q : ℕ × ℕ} (hpq : p = q) (x : wfClass w f p) :
    (fiberOrderEquiv w f S p x).1 = (fiberOrderEquiv w f S q ⟨x.1, hpq ▸ x.2⟩).1 := by
  subst hpq; rfl

private lemma fiberOrderEquiv_symm_congr {m T' : ℕ} (w f : Fin m → ℕ) (S : Fin T' → Fin m)
    {p q : ℕ × ℕ} (hpq : p = q) (y : wfClass w f p) :
    ((fiberOrderEquiv w f S p).symm y).1 =
      ((fiberOrderEquiv w f S q).symm ⟨y.1, hpq ▸ y.2⟩).1 := by
  subst hpq; rfl

private noncomputable def sortInFibers {m T' : ℕ} (w f : Fin m → ℕ) (S : Fin T' → Fin m) :
    Fin m ≃ Fin m where
  toFun a := (fiberOrderEquiv w f S (w a, f a) ⟨a, mem_wfClass_iff.mpr rfl⟩).1
  invFun b := ((fiberOrderEquiv w f S (w b, f b)).symm ⟨b, mem_wfClass_iff.mpr rfl⟩).1
  left_inv a := by
    let p := (w a, f a)
    let y := fiberOrderEquiv w f S p ⟨a, mem_wfClass_iff.mpr rfl⟩
    have hp : (w y.1, f y.1) = p := mem_wfClass_iff.mp y.2
    change ((fiberOrderEquiv w f S (w y.1, f y.1)).symm ⟨y.1, mem_wfClass_iff.mpr rfl⟩).1 = a
    rw [fiberOrderEquiv_symm_congr w f S hp]
    exact congrArg Subtype.val ((fiberOrderEquiv w f S p).symm_apply_apply _)
  right_inv b := by
    let p := (w b, f b)
    let x := (fiberOrderEquiv w f S p).symm ⟨b, mem_wfClass_iff.mpr rfl⟩
    have hp : (w x.1, f x.1) = p := mem_wfClass_iff.mp x.2
    change (fiberOrderEquiv w f S (w x.1, f x.1) ⟨x.1, mem_wfClass_iff.mpr rfl⟩).1 = b
    rw [fiberOrderEquiv_congr w f S hp]
    exact congrArg Subtype.val ((fiberOrderEquiv w f S p).apply_symm_apply _)

private lemma sortInFibers_wf {m T' : ℕ} (w f : Fin m → ℕ) (S : Fin T' → Fin m) (a : Fin m) :
    (w (sortInFibers w f S a), f (sortInFibers w f S a)) = (w a, f a) :=
  mem_wfClass_iff.mp (fiberOrderEquiv w f S (w a, f a) ⟨a, mem_wfClass_iff.mpr rfl⟩).2

private lemma sortInFibers_lt_iff {m T' : ℕ} (w f : Fin m → ℕ) (S : Fin T' → Fin m)
    {a b : Fin m} (hw : w a = w b) (hf : f a = f b) :
    sortInFibers w f S a < sortInFibers w f S b ↔ fiberKey S a < fiberKey S b := by
  have hp : (w b, f b) = (w a, f a) := Prod.ext hw.symm hf.symm
  let p := (w a, f a)
  change (fiberOrderEquiv w f S p ⟨a, mem_wfClass_iff.mpr rfl⟩).1 <
    (fiberOrderEquiv w f S (w b, f b) ⟨b, mem_wfClass_iff.mpr rfl⟩).1 ↔ _
  rw [fiberOrderEquiv_congr w f S hp]
  exact fiberOrderEquiv_lt_iff w f S p _ _

private lemma sortInFibers_zero {n T' : ℕ} (w f : Fin (n + 1) → ℕ)
    (S : Fin (T' + 1) → Fin (n + 1)) (hS0 : S 0 = 0) :
    sortInFibers w f S 0 = 0 := by
  by_contra hne
  have hpos : (0 : Fin (n + 1)) < sortInFibers w f S 0 := Fin.pos_of_ne_zero hne
  let e := sortInFibers w f S
  let b := e.symm 0
  have heb : e b = 0 := e.apply_symm_apply 0
  have hwf : (w b, f b) = (w 0, f 0) := by
    have h1 := sortInFibers_wf w f S b
    rw [heb] at h1
    exact h1.symm
  have hlt : e b < e 0 := by rw [heb]; exact hpos
  have hkey := (sortInFibers_lt_iff w f S (Prod.mk.inj hwf).1 (Prod.mk.inj hwf).2).mp hlt
  have hk0 : fiberKey S 0 = 0 := by
    simp [fiberKey, firstOcc_eq_zero_of_apply_zero hS0]
  omega

/-- Joint validity of rotational `\eqref{eq:sym}` and exchange `\eqref{eq:sym2}` symmetry
breaking: every feasible sequence `S` (with `1 ≤ f 0`) admits an equivalent feasible sequence `S'`
with identical WFS objective value satisfying both `SatisfiesRotSymBreak` and
`SatisfiesExchSymBreak`. -/
theorem exists_symBreak_seq {n T' : ℕ} (w f : Fin (n + 1) → ℕ)
    {S : Fin (T' + 1) → Fin (n + 1)} (hS : IsFixedLenFeasible f S) (hf0 : 1 ≤ f 0) :
    ∃ S' : Fin (T' + 1) → Fin (n + 1),
      IsFixedLenFeasible f S' ∧
      wfsObj w S' = wfsObj w S ∧
      SatisfiesRotSymBreak (canonicalX S') ∧
      SatisfiesExchSymBreak w f (canonicalX S') := by
  have hpos0 : 0 < occCount S 0 := lt_of_lt_of_le hf0 (hS 0)
  obtain ⟨t₀, ht₀⟩ := occCount_pos_iff.mp hpos0
  let S₁ : Fin (T' + 1) → Fin (n + 1) := S ∘ cyclicShiftEquiv (T' + 1) t₀.val
  have hS₁_0 : S₁ 0 = 0 := by
    simp only [S₁, Function.comp_apply, cyclicShiftEquiv_apply, Fin.val_zero, zero_add,
      Nat.mod_eq_of_lt t₀.isLt, ht₀]
  have hS₁_feas : IsFixedLenFeasible f S₁ :=
    (isFixedLenFeasible_comp_cyclicShiftEquiv t₀.val).mpr hS
  have hS₁_obj : wfsObj w S₁ = wfsObj w S := wfsObj_comp_cyclicShiftEquiv w t₀.val S
  let e : Fin (n + 1) ≃ Fin (n + 1) := sortInFibers w f S₁
  let S' : Fin (T' + 1) → Fin (n + 1) := e ∘ S₁
  have hw_e : w ∘ e = w := funext fun a ↦ (Prod.mk.inj (sortInFibers_wf w f S₁ a)).1
  have hf_e : f ∘ e = f := funext fun a ↦ (Prod.mk.inj (sortInFibers_wf w f S₁ a)).2
  refine ⟨S', ?_, ?_, ?_, ?_⟩
  · exact (isFixedLenFeasible_comp_equiv e).mpr (by rw [hf_e]; exact hS₁_feas)
  · rw [wfsObj_comp_equiv e w S₁, hw_e, hS₁_obj]
  · rw [satisfiesRotSymBreak_canonicalX_iff]
    simp only [S', Function.comp_apply, hS₁_0, e, sortInFibers_zero w f S₁ hS₁_0]
  · refine satisfiesExchSymBreak_canonicalX_of_firstOcc fun ℓ hℓ hw hf ↦ ?_
    let ℓ' : Fin (n + 1) := ⟨ℓ.val + 1, hℓ⟩
    let a := e.symm ℓ
    let b := e.symm ℓ'
    have hea : e a = ℓ := e.apply_symm_apply ℓ
    have heb : e b = ℓ' := e.apply_symm_apply ℓ'
    have hwa : w a = w b :=
      calc
        w a = w (e a) := (congrFun hw_e a).symm
        _ = w ℓ := by rw [hea]
        _ = w ℓ' := hw
        _ = w (e b) := by rw [heb]
        _ = w b := congrFun hw_e b
    have hfa : f a = f b :=
      calc
        f a = f (e a) := (congrFun hf_e a).symm
        _ = f ℓ := by rw [hea]
        _ = f ℓ' := hf
        _ = f (e b) := by rw [heb]
        _ = f b := congrFun hf_e b
    have hlt_ab : e a < e b := by
      rw [hea, heb]; change ℓ.val < ℓ.val + 1; omega
    have hkey := (sortInFibers_lt_iff w f S₁ hwa hfa).mp hlt_ab
    have hfirst_ab : firstOcc S₁ a ≤ firstOcc S₁ b := by
      rw [fiberKey_lt_iff] at hkey
      rcases hkey with h | ⟨h, _⟩ <;> omega
    have h1 : firstOcc S' ℓ = firstOcc S₁ a := by
      calc
        firstOcc (e ∘ S₁) ℓ = firstOcc (e ∘ S₁) (e a) := by rw [hea]
        _ = firstOcc S₁ a := firstOcc_comp_equiv e S₁ a
    have h2 : firstOcc S' ℓ' = firstOcc S₁ b := by
      calc
        firstOcc (e ∘ S₁) ℓ' = firstOcc (e ∘ S₁) (e b) := by rw [heb]
        _ = firstOcc S₁ b := firstOcc_comp_equiv e S₁ b
    rw [h1, h2]
    exact hfirst_ab

/-- Counterexample refuting the literal misprint in `\eqref{eq:sym2}` where the left-hand side sums
over all positions `1 ≤ t' ≤ T'` instead of `t' ≤ t`: on `n = 2, T' = 2, w = ![1, 1], f = ![1, 1]`,
both `(0, 1)` and its exchange-symmetric partner `(1, 0)` satisfy the full-range inequality,
whereas `SatisfiesExchSymBreak` eliminates `(1, 0)` and retains `(0, 1)`. -/
theorem counterexample_eq_sym2_literal :
    let w : Fin 2 → ℕ := ![1, 1]
    let f : Fin 2 → ℕ := ![1, 1]
    let SGood : Fin 2 → Fin 2 := ![0, 1]
    let SBad : Fin 2 → Fin 2 := ![1, 0]
    SBad ≠ SGood ∧
    IsFixedLenFeasible f SGood ∧
    IsFixedLenFeasible f SBad ∧
    wfsObj w SBad = wfsObj w SGood ∧
    SatisfiesRotSymBreak (canonicalX SGood) ∧
    SatisfiesExchSymBreak w f (canonicalX SGood) ∧
    ¬ SatisfiesExchSymBreak w f (canonicalX SBad) ∧
    (∀ (ℓ : Fin 2) (hℓ : ℓ.val + 1 < 2),
      w ℓ = w ⟨ℓ.val + 1, hℓ⟩ → f ℓ = f ⟨ℓ.val + 1, hℓ⟩ →
      ∀ t : Fin 2, canonicalX SBad ⟨ℓ.val + 1, hℓ⟩ t ≤ ∑ t' : Fin 2, canonicalX SBad ℓ t') := by
  intro w f SGood SBad
  have hne : SBad ≠ SGood := by
    intro h; have h0 := congrFun h 0; revert h0; decide
  have hfeasG : IsFixedLenFeasible f SGood := by
    intro a; rw [occCount_fin_eq]; fin_cases a <;> decide
  have hfeasB : IsFixedLenFeasible f SBad := by
    intro a; rw [occCount_fin_eq]; fin_cases a <;> decide
  have hobj : wfsObj w SBad = wfsObj w SGood := by
    rw [← evalWfsObj_eq, ← evalWfsObj_eq]; decide
  have hrotG : SatisfiesRotSymBreak (canonicalX SGood) := by
    rw [satisfiesRotSymBreak_canonicalX_iff]; rfl
  have hexchG : SatisfiesExchSymBreak w f (canonicalX SGood) := by
    intro ℓ hℓ _ _ t
    fin_cases ℓ
    · fin_cases t
      · have h1 : canonicalX SGood 1 0 = 0 := canonicalX_of_ne (by decide)
        have hsum : ∑ u ∈ Finset.univ.filter (· ≤ (0 : Fin 2)), canonicalX SGood 0 u =
            canonicalX SGood 0 0 := by
          refine Finset.sum_eq_single 0 ?_ ?_
          · intro u hu hne0
            exfalso; apply hne0
            exact le_antisymm (Finset.mem_filter.mp hu).2 (Fin.zero_le u)
          · intro hnot
            exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl _⟩))
        have h0 : canonicalX SGood 0 0 = 1 := canonicalX_of_eq rfl
        change canonicalX SGood 1 0 ≤
          ∑ u ∈ Finset.univ.filter (· ≤ (0 : Fin 2)), canonicalX SGood 0 u
        rw [h1, hsum, h0]; omega
      · have h1 : canonicalX SGood 1 1 = 1 := canonicalX_of_eq rfl
        have h0 : canonicalX SGood 0 0 = 1 := canonicalX_of_eq rfl
        have hle : canonicalX SGood 0 0 ≤
            ∑ u ∈ Finset.univ.filter (· ≤ (1 : Fin 2)), canonicalX SGood 0 u :=
          Finset.single_le_sum (fun u _ ↦ (isBinaryInt_canonicalX SGood 0 u).nonneg)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.zero_le 1⟩)
        change canonicalX SGood 1 1 ≤
          ∑ u ∈ Finset.univ.filter (· ≤ (1 : Fin 2)), canonicalX SGood 0 u
        rw [h0] at hle
        rw [h1]
        exact hle
    · simp at hℓ
  have hexchB : ¬ SatisfiesExchSymBreak w f (canonicalX SBad) := by
    intro h
    have h0 := h 0 (by omega) rfl rfl 0
    have h1 : canonicalX SBad 1 0 = 1 := canonicalX_of_eq rfl
    have hsum : ∑ u ∈ Finset.univ.filter (· ≤ (0 : Fin 2)), canonicalX SBad 0 u = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ canonicalX_of_ne ?_
      have hu0 : u = 0 := le_antisymm (Finset.mem_filter.mp hu).2 (Fin.zero_le u)
      subst hu0; decide
    change canonicalX SBad 1 0 ≤
      ∑ u ∈ Finset.univ.filter (· ≤ (0 : Fin 2)), canonicalX SBad 0 u at h0
    rw [h1, hsum] at h0; omega
  have hlitB : ∀ (ℓ : Fin 2) (hℓ : ℓ.val + 1 < 2),
      w ℓ = w ⟨ℓ.val + 1, hℓ⟩ → f ℓ = f ⟨ℓ.val + 1, hℓ⟩ →
      ∀ t : Fin 2, canonicalX SBad ⟨ℓ.val + 1, hℓ⟩ t ≤ ∑ t' : Fin 2, canonicalX SBad ℓ t' := by
    intro ℓ hℓ _ _ t
    fin_cases ℓ
    · change canonicalX SBad 1 t ≤ ∑ t' : Fin 2, canonicalX SBad 0 t'
      have hsum : ∑ t' : Fin 2, canonicalX SBad 0 t' = 1 := by
        rw [sum_canonicalX_time, occCount_fin_eq]; rfl
      rw [hsum]
      exact (isBinaryInt_canonicalX SBad 1 t).le_one
    · simp at hℓ
  exact ⟨hne, hfeasG, hfeasB, hobj, hrotG, hexchG, hexchB, hlitB⟩

end SymmetryBreaking

/-! ### 2. Extended MIP Formulation and Ceiling-Gap Valid Cuts -/

section ExtendedMIP

/-- Feasibility of an extended mixed-integer assignment `(x, p, s, d, θ)` with occurrence-count
indicator variables `d i j ∈ {0, 1}` satisfying linking constraints `\eqref{eq:d}` and the
one-hot condition `∑ j, d i j = 1`. -/
def IsExtendedMIPFeasible {α : Type*} [Fintype α] (w f : α → ℕ) (T' : ℕ) (M : α → ℕ)
    (x : α → Fin T' → ℤ) (p s : α → Fin T' → Fin T' → ℤ)
    (d : ∀ i : α, Fin (M i) → ℤ) (θ : ℤ) : Prop :=
  IsFixedLenMIPFeasible w f T' x p s θ ∧
  (∀ i (j : Fin (M i)), IsBinaryInt (d i j)) ∧
  (∀ i, ∑ t : Fin T', x i t - ∑ j : Fin (M i), ((j.val + 1 : ℕ) : ℤ) * d i j = 0) ∧
  (∀ i, ∑ j : Fin (M i), d i j = 1)

lemma isExtendedMIPFeasible_def {α : Type*} [Fintype α] (w f : α → ℕ) (T' : ℕ) (M : α → ℕ)
    (x : α → Fin T' → ℤ) (p s : α → Fin T' → Fin T' → ℤ)
    (d : ∀ i : α, Fin (M i) → ℤ) (θ : ℤ) :
    IsExtendedMIPFeasible w f T' M x p s d θ =
      (IsFixedLenMIPFeasible w f T' x p s θ ∧
      (∀ i (j : Fin (M i)), IsBinaryInt (d i j)) ∧
      (∀ i, ∑ t : Fin T', x i t - ∑ j : Fin (M i), ((j.val + 1 : ℕ) : ℤ) * d i j = 0) ∧
      (∀ i, ∑ j : Fin (M i), d i j = 1)) := rfl

@[simp, grind =]
lemma isExtendedMIPFeasible_iff {α : Type*} [Fintype α] {w f : α → ℕ} {T' : ℕ} {M : α → ℕ}
    {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ}
    {d : ∀ i : α, Fin (M i) → ℤ} {θ : ℤ} :
    IsExtendedMIPFeasible w f T' M x p s d θ ↔
      IsFixedLenMIPFeasible w f T' x p s θ ∧
      (∀ i (j : Fin (M i)), IsBinaryInt (d i j)) ∧
      (∀ i, ∑ t : Fin T', x i t - ∑ j : Fin (M i), ((j.val + 1 : ℕ) : ℤ) * d i j = 0) ∧
      (∀ i, ∑ j : Fin (M i), d i j = 1) := Iff.rfl

lemma IsExtendedMIPFeasible.toFixedLenMIPFeasible {α : Type*} [Fintype α] {w f : α → ℕ} {T' : ℕ}
    {M : α → ℕ} {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ}
    {d : ∀ i : α, Fin (M i) → ℤ} {θ : ℤ}
    (h : IsExtendedMIPFeasible w f T' M x p s d θ) :
    IsFixedLenMIPFeasible w f T' x p s θ := h.1

lemma IsExtendedMIPFeasible.binary_d {α : Type*} [Fintype α] {w f : α → ℕ} {T' : ℕ}
    {M : α → ℕ} {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ}
    {d : ∀ i : α, Fin (M i) → ℤ} {θ : ℤ}
    (h : IsExtendedMIPFeasible w f T' M x p s d θ) (i : α) (j : Fin (M i)) :
    IsBinaryInt (d i j) := h.2.1 i j

lemma IsExtendedMIPFeasible.linking_eq {α : Type*} [Fintype α] {w f : α → ℕ} {T' : ℕ}
    {M : α → ℕ} {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ}
    {d : ∀ i : α, Fin (M i) → ℤ} {θ : ℤ}
    (h : IsExtendedMIPFeasible w f T' M x p s d θ) (i : α) :
    ∑ t : Fin T', x i t - ∑ j : Fin (M i), ((j.val + 1 : ℕ) : ℤ) * d i j = 0 := h.2.2.1 i

lemma IsExtendedMIPFeasible.sum_d_eq_one {α : Type*} [Fintype α] {w f : α → ℕ} {T' : ℕ}
    {M : α → ℕ} {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ}
    {d : ∀ i : α, Fin (M i) → ℤ} {θ : ℤ}
    (h : IsExtendedMIPFeasible w f T' M x p s d θ) (i : α) :
    ∑ j : Fin (M i), d i j = 1 := h.2.2.2 i

/-- Extended-formulation valid inequality `\eqref{eq:d2}` relating the objective variable `θ` and
upper bound `zStar` to the ceiling-gap bound `w_i ⌈T' / (j + 1)⌉` via `d_i^j`. -/
def SatisfiesExtendedCut {α : Type*} (w : α → ℕ) (T' : ℕ) (M : α → ℕ)
    (d : ∀ i : α, Fin (M i) → ℤ) (θ : ℤ) (zStar : ℕ) : Prop :=
  ∀ i : α, 0 ≤ θ - (zStar : ℤ) + ∑ j : Fin (M i),
    if w i * ((T' + (j.val + 1) - 1) / (j.val + 1)) ≤ zStar then
      ((zStar : ℤ) - (w i : ℤ) * (((T' + (j.val + 1) - 1) / (j.val + 1) : ℕ) : ℤ)) * d i j
    else 0

lemma satisfiesExtendedCut_def {α : Type*} (w : α → ℕ) (T' : ℕ) (M : α → ℕ)
    (d : ∀ i : α, Fin (M i) → ℤ) (θ : ℤ) (zStar : ℕ) :
    SatisfiesExtendedCut w T' M d θ zStar =
      (∀ i : α, 0 ≤ θ - (zStar : ℤ) + ∑ j : Fin (M i),
        if w i * ((T' + (j.val + 1) - 1) / (j.val + 1)) ≤ zStar then
          ((zStar : ℤ) - (w i : ℤ) * (((T' + (j.val + 1) - 1) / (j.val + 1) : ℕ) : ℤ)) * d i j
        else 0) := rfl

@[simp, grind =]
lemma satisfiesExtendedCut_iff {α : Type*} {w : α → ℕ} {T' : ℕ} {M : α → ℕ}
    {d : ∀ i : α, Fin (M i) → ℤ} {θ : ℤ} {zStar : ℕ} :
    SatisfiesExtendedCut w T' M d θ zStar ↔
      ∀ i : α, 0 ≤ θ - (zStar : ℤ) + ∑ j : Fin (M i),
        if w i * ((T' + (j.val + 1) - 1) / (j.val + 1)) ≤ zStar then
          ((zStar : ℤ) - (w i : ℤ) * (((T' + (j.val + 1) - 1) / (j.val + 1) : ℕ) : ℤ)) * d i j
        else 0 := Iff.rfl

/-- Canonical one-hot occurrence-count variables `d_i^j ∈ {0, 1}` associated with a sequence
`S : Fin T' → α`, equal to `1` when `j + 1 = occCount S i` and `0` otherwise. -/
noncomputable def canonicalD {T' : ℕ} {α : Type*} (S : Fin T' → α) (M : α → ℕ)
    (i : α) (j : Fin (M i)) : ℤ :=
  if j.val + 1 = occCount S i then 1 else 0

lemma canonicalD_def {T' : ℕ} {α : Type*} (S : Fin T' → α) (M : α → ℕ)
    (i : α) (j : Fin (M i)) :
    canonicalD S M i j = if j.val + 1 = occCount S i then 1 else 0 := rfl

@[simp]
lemma canonicalD_of_eq {T' : ℕ} {α : Type*} {S : Fin T' → α} {M : α → ℕ}
    {i : α} {j : Fin (M i)} (h : j.val + 1 = occCount S i) :
    canonicalD S M i j = 1 := by simp [canonicalD_def, h]

@[simp]
lemma canonicalD_of_ne {T' : ℕ} {α : Type*} {S : Fin T' → α} {M : α → ℕ}
    {i : α} {j : Fin (M i)} (h : j.val + 1 ≠ occCount S i) :
    canonicalD S M i j = 0 := by simp [canonicalD_def, h]

private theorem isFixedLenMIPFeasible_canonical {α : Type*} [Fintype α] (w f : α → ℕ) {T' : ℕ}
    {S : Fin T' → α} (hS : IsFixedLenFeasible f S) :
    IsFixedLenMIPFeasible w f T' (canonicalX S) (canonicalP S) (canonicalS S) (wfsObj w S) := by
  refine IsFixedLenMIPFeasible.mk'
    (fun i ↦ by rw [sum_canonicalX_time]; exact Int.ofNat_le.mpr (hS i))
    (fun t ↦ sum_canonicalX_sym S t)
    (fun i t ↦ by rw [sum_canonicalP_right, sub_self])
    (fun i t ↦ by rw [sum_canonicalS_right, sub_self])
    (fun i t t' ↦ by rw [canonicalS_eq_canonicalP, sub_self])
    (fun t ↦ ?_)
    (fun t ↦ ?_)
    (fun i t ↦ isBinaryInt_canonicalX S i t)
    (fun i t t' ↦ isBinaryInt_canonicalP S i t t')
    (fun i t t' ↦ isBinaryInt_canonicalS S i t t')
  · have hsum : ∑ i : α, ∑ t' : Fin T',
        (w i : ℤ) * (circDist t t' : ℤ) * canonicalP S i t t' =
        (w (S t) : ℤ) * (circDist t (circPred S t) : ℤ) := by
      rw [Finset.sum_eq_single (S t)]
      · rw [Finset.sum_eq_single (circPred S t)]
        · simp
        · intro t' _ ht'
          rw [canonicalP_of_not (fun h ↦ ht' h.2.symm), mul_zero]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      · intro i _ hi
        refine Finset.sum_eq_zero fun t' _ ↦ ?_
        rw [canonicalP_of_not (fun h ↦ hi h.1.symm), mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    rw [hsum, sub_nonneg]
    have hdist : circDist t (circPred S t) ≤ maxSymbolDist S (S t) := by
      rw [maxSymbolDist_eq_sup_circPred]
      exact Finset.le_sup (f := fun u ↦ circDist u (circPred S u)) (mem_occFinset_iff.mpr rfl)
    have hle : w (S t) * circDist t (circPred S t) ≤ wfsObj w S :=
      le_trans (Nat.mul_le_mul_left _ hdist) (mul_maxSymbolDist_le_wfsObj w S (S t))
    exact_mod_cast hle
  · have hsum : ∑ i : α, ∑ t' : Fin T',
        (w i : ℤ) * (circDist t' t : ℤ) * canonicalS S i t t' =
        (w (S t) : ℤ) * (circDist (circSucc S t) t : ℤ) := by
      rw [Finset.sum_eq_single (S t)]
      · rw [Finset.sum_eq_single (circSucc S t)]
        · simp
        · intro t' _ ht'
          rw [canonicalS_of_not (fun h ↦ ht' h.2.symm), mul_zero]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      · intro i _ hi
        refine Finset.sum_eq_zero fun t' _ ↦ ?_
        rw [canonicalS_of_not (fun h ↦ hi h.1.symm), mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    rw [hsum, sub_nonneg]
    have hdist : circDist (circSucc S t) t ≤ maxSymbolDist S (S t) := by
      rw [maxSymbolDist_eq_sup_circSucc]
      exact Finset.le_sup (f := fun u ↦ circDist (circSucc S u) u) (mem_occFinset_iff.mpr rfl)
    have hle : w (S t) * circDist (circSucc S t) t ≤ wfsObj w S :=
      le_trans (Nat.mul_le_mul_left _ hdist) (mul_maxSymbolDist_le_wfsObj w S (S t))
    exact_mod_cast hle

/-- Soundness of the extended MIP formulation `\eqref{eq:d}` and cut family `\eqref{eq:d2}`:
for any feasible sequence `S` whose occurrence counts satisfy `1 ≤ occCount S i ≤ M i`, the
canonical assignment `(canonicalX S, canonicalP S, canonicalS S, canonicalD S M, wfsObj w S)`
satisfies `IsExtendedMIPFeasible` and `SatisfiesExtendedCut` for every threshold `zStar : ℕ`. -/
theorem exists_extended_mip_and_cut {α : Type*} [Fintype α] (w f : α → ℕ) {T' : ℕ}
    (M : α → ℕ) {S : Fin T' → α} (hS : IsFixedLenFeasible f S)
    (hM : ∀ i, 1 ≤ occCount S i ∧ occCount S i ≤ M i) :
    IsExtendedMIPFeasible w f T' M
        (canonicalX S) (canonicalP S) (canonicalS S) (canonicalD S M) (wfsObj w S) ∧
      ∀ zStar : ℕ,
        SatisfiesExtendedCut w T' M (canonicalD S M) (wfsObj w S) zStar := by
  have hj₀ : ∀ i : α, ∃ j₀ : Fin (M i), j₀.val + 1 = occCount S i := by
    intro i
    obtain ⟨h1, h2⟩ := hM i
    exact ⟨⟨occCount S i - 1, by omega⟩, by dsimp only; omega⟩
  refine ⟨⟨isFixedLenMIPFeasible_canonical w f hS, ?_, ?_, ?_⟩, fun zStar i ↦ ?_⟩
  · intro i j
    by_cases h : j.val + 1 = occCount S i <;> simp [h]
  · intro i
    obtain ⟨j₀, hj₀_eq⟩ := hj₀ i
    rw [sum_canonicalX_time, Finset.sum_eq_single j₀]
    · simp [hj₀_eq]
    · intro j _ hj
      have hne : j.val + 1 ≠ occCount S i := fun heq ↦ hj (Fin.ext (by omega))
      simp [hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  · intro i
    obtain ⟨j₀, hj₀_eq⟩ := hj₀ i
    rw [Finset.sum_eq_single j₀]
    · simp [hj₀_eq]
    · intro j _ hj
      have hne : j.val + 1 ≠ occCount S i := fun heq ↦ hj (Fin.ext (by omega))
      simp [hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  · obtain ⟨j₀, hj₀_eq⟩ := hj₀ i
    have hsum : ∑ j : Fin (M i),
        (if w i * ((T' + (j.val + 1) - 1) / (j.val + 1)) ≤ zStar then
          ((zStar : ℤ) - (w i : ℤ) * (((T' + (j.val + 1) - 1) / (j.val + 1) : ℕ) : ℤ)) *
            canonicalD S M i j
        else 0) =
        if w i * ((T' + occCount S i - 1) / occCount S i) ≤ zStar then
          (zStar : ℤ) - (w i : ℤ) * (((T' + occCount S i - 1) / occCount S i : ℕ) : ℤ)
        else 0 := by
      rw [Finset.sum_eq_single j₀]
      · simp [hj₀_eq]
      · intro j _ hj
        have hne : j.val + 1 ≠ occCount S i := fun heq ↦ hj (Fin.ext (by omega))
        simp [hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    rw [hsum]
    have hceil : w i * ((T' + occCount S i - 1) / occCount S i) ≤ wfsObj w S :=
      le_trans (Nat.mul_le_mul_left _ (ceil_div_le_maxSymbolDist S i (hM i).1))
        (mul_maxSymbolDist_le_wfsObj w S i)
    split_ifs with hle
    · have hceil_z : (w i : ℤ) * (((T' + occCount S i - 1) / occCount S i : ℕ) : ℤ) ≤
          (wfsObj w S : ℤ) := by exact_mod_cast hceil
      omega
    · have hlt_z : (zStar : ℤ) < (wfsObj w S : ℤ) := by
        have hlt : zStar < wfsObj w S := lt_of_not_ge hle |>.trans_le hceil
        exact_mod_cast hlt
      omega

/-- Counterexample showing that omitting the one-hot constraint `∑ j, d i j = 1` allows binary
assignments `d` satisfying linking `\eqref{eq:d}` (such as `3 = 1 + 2`) to violate `\eqref{eq:d2}`
even at an optimal sequence `S = (0, 1, 0, 1, 0, 1)` with the trivial heuristic upper bound
`zStar = 16`. -/
theorem counterexample_eq_d2_without_onehot :
    let w : Fin 2 → ℕ := ![4, 1]
    let f : Fin 2 → ℕ := ![3, 3]
    let M : Fin 2 → ℕ := ![3, 3]
    let S : Fin 6 → Fin 2 := ![0, 1, 0, 1, 0, 1]
    let d : ∀ i : Fin 2, Fin (M i) → ℤ := fun i ↦
      match i with
      | ⟨0, _⟩ => (![1, 1, 0] : Fin 3 → ℤ)
      | ⟨1, _⟩ => (![0, 0, 1] : Fin 3 → ℤ)
      | ⟨k + 2, h⟩ => False.elim (by omega)
    let zStar : ℕ := wfsListObj w (trivialHeuristicList f)
    IsFixedLenFeasible f S ∧
    wfsObj w S = 8 ∧
    zStar = 16 ∧
    IsFixedLenMIPFeasible w f 6 (canonicalX S) (canonicalP S) (canonicalS S) 8 ∧
    (∀ i (j : Fin (M i)), IsBinaryInt (d i j)) ∧
    (∀ i, ∑ t : Fin 6, canonicalX S i t - ∑ j : Fin (M i), ((j.val + 1 : ℕ) : ℤ) * d i j = 0) ∧
    ¬ SatisfiesExtendedCut w 6 M d 8 zStar := by
  intro w f M S d zStar
  have hfeas : IsFixedLenFeasible f S := by
    intro a; rw [occCount_fin_eq]; fin_cases a <;> decide
  have hobj : wfsObj w S = 8 := by rw [← evalWfsObj_eq]; decide
  have hz : zStar = 16 := by
    change wfsObj w (trivialHeuristicList f).get = 16
    rw [← evalWfsObj_eq]; decide
  have hmip : IsFixedLenMIPFeasible w f 6 (canonicalX S) (canonicalP S) (canonicalS S) 8 := by
    have h := isFixedLenMIPFeasible_canonical w f hfeas
    rw [hobj] at h
    exact h
  have hbin : ∀ i (j : Fin (M i)), IsBinaryInt (d i j) := by
    intro i
    simp only [isBinaryInt_iff]
    fin_cases i <;> intro j <;> fin_cases j <;> decide
  have hlink : ∀ i, ∑ t : Fin 6, canonicalX S i t -
      ∑ j : Fin (M i), ((j.val + 1 : ℕ) : ℤ) * d i j = 0 := by
    intro i
    rw [sum_canonicalX_time, occCount_fin_eq]
    fin_cases i <;> decide
  have hcut : ¬ SatisfiesExtendedCut w 6 M d 8 zStar := by
    intro h
    have h0 := h 0
    rw [hz] at h0
    simp only [d, w, M, Matrix.cons_val_zero] at h0
    exact absurd h0 (by decide)
  exact ⟨hfeas, hobj, hz, hmip, hbin, hlink, hcut⟩

end ExtendedMIP

/-! ### 3. Algorithmic Enhancements (`\ineqs` and `\enhanced`) and Exactness -/

section EnhancedExactness

/-- Lifted minimum occurrence count `k^*_i = min {k ≥ f i | w i * ⌈T' / k⌉ < zStar}` from
Observation `obs:liftingrhs`, returning `max (f i) (T' + 1)` when no such `k ≤ T'` exists so that
`∑ i, liftedMinOcc w f T' zStar i > T'` triggers Observation `obs:skipping`. -/
noncomputable def liftedMinOcc {α : Type*} (w f : α → ℕ) (T' zStar : ℕ) (i : α) : ℕ :=
  @dite _ (∃ k, f i ≤ k ∧ k ≤ T' ∧ w i * ((T' + k - 1) / k) < zStar)
    (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (Classical.decPred _) h)
    (fun _ ↦ max (f i) (T' + 1))

lemma liftedMinOcc_le_of_valid {α : Type*} {w f : α → ℕ} {T' zStar : ℕ} {i : α} {k : ℕ}
    (hfk : f i ≤ k) (hkT : k ≤ T') (hw : w i * ((T' + k - 1) / k) < zStar) :
    liftedMinOcc w f T' zStar i ≤ k := by
  have hex : ∃ m, f i ≤ m ∧ m ≤ T' ∧ w i * ((T' + m - 1) / m) < zStar := ⟨k, hfk, hkT, hw⟩
  simp only [liftedMinOcc, hex, ↓reduceDIte]
  exact @Nat.find_min' _ (Classical.decPred _) hex _ ⟨hfk, hkT, hw⟩

lemma le_liftedMinOcc {α : Type*} (w f : α → ℕ) (T' zStar : ℕ) (i : α) :
    f i ≤ liftedMinOcc w f T' zStar i := by
  unfold liftedMinOcc
  split_ifs with hex
  · exact (@Nat.find_spec _ (Classical.decPred _) hex).1
  · exact le_max_left _ _

/-- Lifted occurrence upper bound `M^*_i = T' - K^* + k^*_i` from Observation `obs:ub2`,
where `K^* = ∑ j, liftedMinOcc w f T' zStar j`. -/
noncomputable def liftedMaxOcc {α : Type*} [Fintype α] (w f : α → ℕ) (T' zStar : ℕ) (i : α) : ℕ :=
  T' - (∑ j : α, liftedMinOcc w f T' zStar j) + liftedMinOcc w f T' zStar i

/-- Fixed-length MIP model under configuration `\ineqs` (Section 3.2): basic MIP with improving
cutoff `θ < zStar`, RHS lifting (`obs:liftingrhs`), objective variable fixing (`obs:objfixing`),
and rotational/exchange symmetry breaking (`\eqref{eq:sym}`, `\eqref{eq:sym2}`). -/
def IsIneqsMIPFeasible {n T' : ℕ} (w f : Fin (n + 1) → ℕ) (zStar : ℕ)
    (x : Fin (n + 1) → Fin (T' + 1) → ℤ)
    (p s : Fin (n + 1) → Fin (T' + 1) → Fin (T' + 1) → ℤ) (θ : ℤ) : Prop :=
  IsFixedLenMIPFeasible w f (T' + 1) x p s θ ∧
  θ < (zStar : ℤ) ∧
  (∀ i, (liftedMinOcc w f (T' + 1) zStar i : ℤ) ≤ ∑ t : Fin (T' + 1), x i t) ∧
  (∀ i t t', zStar ≤ w i * circDist t t' → p i t t' = 0) ∧
  (∀ i t t', zStar ≤ w i * circDist t' t → s i t t' = 0) ∧
  SatisfiesRotSymBreak x ∧
  SatisfiesExchSymBreak w f x

/-- Fixed-length MIP model under configuration `\enhanced` (Section 3.2): `\ineqs` augmented with
skipping check (`obs:skipping`), lifted upper bounds `\eqref{eq:ub2}` (`obs:ub2`), extended
variables with linking `\eqref{eq:d}` and one-hot constraints, and ceiling-gap cuts
`\eqref{eq:d2}`. -/
def IsEnhancedMIPFeasible {n T' : ℕ} (w f : Fin (n + 1) → ℕ) (zStar : ℕ)
    (x : Fin (n + 1) → Fin (T' + 1) → ℤ)
    (p s : Fin (n + 1) → Fin (T' + 1) → Fin (T' + 1) → ℤ)
    (d : ∀ i : Fin (n + 1), Fin (liftedMaxOcc w f (T' + 1) zStar i) → ℤ) (θ : ℤ) : Prop :=
  IsIneqsMIPFeasible w f zStar x p s θ ∧
  ∑ i : Fin (n + 1), liftedMinOcc w f (T' + 1) zStar i ≤ T' + 1 ∧
  (∀ i, ∑ t : Fin (T' + 1), x i t ≤ (liftedMaxOcc w f (T' + 1) zStar i : ℤ)) ∧
  IsExtendedMIPFeasible w f (T' + 1) (liftedMaxOcc w f (T' + 1) zStar) x p s d θ ∧
  SatisfiesExtendedCut w (T' + 1) (liftedMaxOcc w f (T' + 1) zStar) d θ zStar

lemma IsIneqsMIPFeasible.toFixedLenMIPFeasible {n T' : ℕ} {w f : Fin (n + 1) → ℕ} {zStar : ℕ}
    {x : Fin (n + 1) → Fin (T' + 1) → ℤ}
    {p s : Fin (n + 1) → Fin (T' + 1) → Fin (T' + 1) → ℤ} {θ : ℤ}
    (h : IsIneqsMIPFeasible w f zStar x p s θ) :
    IsFixedLenMIPFeasible w f (T' + 1) x p s θ := h.1

lemma IsEnhancedMIPFeasible.toIneqsMIPFeasible {n T' : ℕ} {w f : Fin (n + 1) → ℕ} {zStar : ℕ}
    {x : Fin (n + 1) → Fin (T' + 1) → ℤ}
    {p s : Fin (n + 1) → Fin (T' + 1) → Fin (T' + 1) → ℤ}
    {d : ∀ i : Fin (n + 1), Fin (liftedMaxOcc w f (T' + 1) zStar i) → ℤ} {θ : ℤ}
    (h : IsEnhancedMIPFeasible w f zStar x p s d θ) :
    IsIneqsMIPFeasible w f zStar x p s θ := h.1

/-- Soundness of `\ineqs` and `\enhanced` for any improving fixed-length sequence: if `S` is
feasible with `∀ i, 1 ≤ f i` and `wfsObj w S < zStar`, there exists a symmetry-broken sequence
`S'` with the same objective value satisfying `IsEnhancedMIPFeasible` (and `IsIneqsMIPFeasible`). -/
theorem exists_enhanced_mip_of_lt {n T' : ℕ} (w f : Fin (n + 1) → ℕ) (zStar : ℕ)
    {S : Fin (T' + 1) → Fin (n + 1)} (hS : IsFixedLenFeasible f S) (hf1 : ∀ i, 1 ≤ f i)
    (hlt : wfsObj w S < zStar) :
    ∃ S' : Fin (T' + 1) → Fin (n + 1),
      IsFixedLenFeasible f S' ∧
      wfsObj w S' = wfsObj w S ∧
      IsEnhancedMIPFeasible w f zStar (canonicalX S') (canonicalP S') (canonicalS S')
        (canonicalD S' (liftedMaxOcc w f (T' + 1) zStar)) (wfsObj w S') := by
  obtain ⟨S', hS', hobj', hrot', hexch'⟩ := exists_symBreak_seq w f hS (hf1 0)
  have hlt' : wfsObj w S' < zStar := hobj'.symm ▸ hlt
  have hocc_pos : ∀ i, 1 ≤ occCount S' i := fun i ↦ le_trans (hf1 i) (hS' i)
  have hocc_le_T : ∀ i, occCount S' i ≤ T' + 1 := fun i ↦ by
    rw [occCount_def]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have hk_le_occ : ∀ i, liftedMinOcc w f (T' + 1) zStar i ≤ occCount S' i := by
    intro i
    refine liftedMinOcc_le_of_valid (hS' i) (hocc_le_T i) ?_
    have h1 := Nat.mul_le_mul_left (w i) (ceil_div_le_maxSymbolDist S' i (hocc_pos i))
    exact lt_of_le_of_lt (le_trans h1 (mul_maxSymbolDist_le_wfsObj w S' i)) hlt'
  have hK_le : ∑ i : Fin (n + 1), liftedMinOcc w f (T' + 1) zStar i ≤ T' + 1 := by
    calc
      ∑ i : Fin (n + 1), liftedMinOcc w f (T' + 1) zStar i
        ≤ ∑ i : Fin (n + 1), occCount S' i := Finset.sum_le_sum fun i _ ↦ hk_le_occ i
      _ = T' + 1 := sum_occCount S'
  have hocc_le_M : ∀ i, occCount S' i ≤ liftedMaxOcc w f (T' + 1) zStar i := by
    intro i
    let kStar := liftedMinOcc w f (T' + 1) zStar
    have hsplit_k := Finset.add_sum_erase Finset.univ kStar (Finset.mem_univ i)
    have hsplit_occ := Finset.add_sum_erase Finset.univ (occCount S') (Finset.mem_univ i)
    have herase_le : ∑ j ∈ Finset.univ.erase i, kStar j ≤
        ∑ j ∈ Finset.univ.erase i, occCount S' j :=
      Finset.sum_le_sum fun j _ ↦ hk_le_occ j
    have hsum_occ : ∑ j : Fin (n + 1), occCount S' j = T' + 1 := sum_occCount S'
    change occCount S' i ≤ T' + 1 - ∑ j, kStar j + kStar i
    omega
  have hobjfix_p : ∀ i t t', zStar ≤ w i * circDist t t' → canonicalP S' i t t' = 0 := by
    intro i t t' hge
    refine canonicalP_of_not ?_
    rintro ⟨rfl, rfl⟩
    have hdist : circDist t (circPred S' t) ≤ maxSymbolDist S' (S' t) := by
      rw [maxSymbolDist_eq_sup_circPred]
      exact Finset.le_sup (f := fun u ↦ circDist u (circPred S' u)) (mem_occFinset_iff.mpr rfl)
    have h1 := le_trans (Nat.mul_le_mul_left _ hdist) (mul_maxSymbolDist_le_wfsObj w S' (S' t))
    omega
  have hobjfix_s : ∀ i t t', zStar ≤ w i * circDist t' t → canonicalS S' i t t' = 0 := by
    intro i t t' hge
    refine canonicalS_of_not ?_
    rintro ⟨rfl, rfl⟩
    have hdist : circDist (circSucc S' t) t ≤ maxSymbolDist S' (S' t) := by
      rw [maxSymbolDist_eq_sup_circSucc]
      exact Finset.le_sup (f := fun u ↦ circDist (circSucc S' u) u) (mem_occFinset_iff.mpr rfl)
    have h1 := le_trans (Nat.mul_le_mul_left _ hdist) (mul_maxSymbolDist_le_wfsObj w S' (S' t))
    omega
  obtain ⟨hext, hcut⟩ := exists_extended_mip_and_cut w f (liftedMaxOcc w f (T' + 1) zStar) hS'
    (fun i ↦ ⟨hocc_pos i, hocc_le_M i⟩)
  refine ⟨S', hS', hobj', ?_⟩
  refine ⟨⟨isFixedLenMIPFeasible_canonical w f hS', Int.ofNat_lt.mpr hlt', ?_,
    hobjfix_p, hobjfix_s, hrot', hexch'⟩, hK_le, ?_, hext, hcut zStar⟩
  · intro i; rw [sum_canonicalX_time]; exact Int.ofNat_le.mpr (hk_le_occ i)
  · intro i; rw [sum_canonicalX_time]; exact Int.ofNat_le.mpr (hocc_le_M i)

private lemma fixedLenOptVal_le_of_isFixedLenMIPFeasible {α : Type*} [Fintype α]
    {w f : α → ℕ} {T' : ℕ} {x : α → Fin T' → ℤ} {p s : α → Fin T' → Fin T' → ℤ} {θ : ℤ}
    (h : IsFixedLenMIPFeasible w f T' x p s θ) :
    fixedLenOptVal w f T' ≤ (θ.toNat : ℕ∞) := by
  classical
  have hex_i : ∀ t : Fin T', ∃ i : α, x i t = 1 := by
    intro t
    by_contra hall
    push Not at hall
    have hzero : ∑ i : α, x i t = 0 :=
      Finset.sum_eq_zero fun i _ ↦ (h.binary_x i t).eq_zero_of_ne_one (hall i)
    have hone := h.position t
    omega
  let S : Fin T' → α := fun t ↦ Classical.choose (hex_i t)
  have hSx : ∀ t, x (S t) t = 1 := fun t ↦ Classical.choose_spec (hex_i t)
  have hx_eq : ∀ i t, x i t = canonicalX S i t := by
    intro i t
    by_cases hi : S t = i
    · rw [canonicalX_of_eq hi, ← hi, hSx t]
    · rw [canonicalX_of_ne hi]
      refine (h.binary_x i t).eq_zero_of_ne_one fun h1 ↦ ?_
      have hsum : x i t + x (S t) t ≤ ∑ j : α, x j t :=
        Finset.add_le_sum (fun j _ ↦ (h.binary_x j t).nonneg)
          (Finset.mem_univ i) (Finset.mem_univ (S t)) (Ne.symm hi)
      have hxt := hSx t
      have hone := h.position t
      omega
  have hS_feas : IsFixedLenFeasible f S := by
    intro i
    have h1 := h.chosenmin i
    have hsum : ∑ t : Fin T', x i t = (occCount S i : ℤ) := by
      simp_rw [hx_eq]; exact sum_canonicalX_time S i
    omega
  have hobj_le : wfsObj w S ≤ θ.toNat := by
    rw [wfsObj_le_iff]
    intro i
    by_cases hocc : occCount S i = 0
    · rw [maxSymbolDist_eq_zero_iff.mpr hocc, mul_zero]; exact Nat.zero_le _
    · rw [maxSymbolDist_eq_sup_circPred]
      have h_all : ∀ t ∈ occFinset S i, w i * circDist t (circPred S t) ≤ θ.toNat := by
        intro t ht
        have hSt : S t = i := mem_occFinset_iff.mp ht
        have hxt : x i t = 1 := by rw [← hSt, hSx t]
        have hp_sum : ∑ t' : Fin T', p i t t' = 1 := by rw [h.sum_p i t, hxt]
        have hex_p : ∃ t' : Fin T', p i t t' = 1 := by
          by_contra hall; push Not at hall
          have hz : ∑ t' : Fin T', p i t t' = 0 :=
            Finset.sum_eq_zero fun t' _ ↦ (h.binary_p i t t').eq_zero_of_ne_one (hall t')
          omega
        obtain ⟨t', hpt'⟩ := hex_p
        have hSt' : S t' = i := by
          have hs1 : s i t' t = 1 := by rw [h.s_eq_p i t' t, hpt']
          have hle1 : s i t' t ≤ ∑ u : Fin T', s i t' u :=
            Finset.single_le_sum (fun u _ ↦ (h.binary_s i t' u).nonneg) (Finset.mem_univ t)
          rw [h.sum_s i t', hx_eq i t'] at hle1
          by_contra hne'
          rw [canonicalX_of_ne hne'] at hle1
          omega
        have hdist_le : circDist t (circPred S t) ≤ circDist t t' :=
          circDist_circPred_le_of_eq (hSt'.trans hSt.symm)
        have hterm_le : (w i : ℤ) * (circDist t t' : ℤ) ≤ θ := by
          have h1 : (w i : ℤ) * (circDist t t' : ℤ) * p i t t' ≤
              ∑ u : Fin T', (w i : ℤ) * (circDist t u : ℤ) * p i t u :=
            Finset.single_le_sum (f := fun u : Fin T' ↦ (w i : ℤ) * (circDist t u : ℤ) * p i t u)
              (fun u _ ↦ by have := (h.binary_p i t u).nonneg; positivity) (Finset.mem_univ t')
          have h2 : ∑ u : Fin T', (w i : ℤ) * (circDist t u : ℤ) * p i t u ≤
              ∑ a : α, ∑ u : Fin T', (w a : ℤ) * (circDist t u : ℤ) * p a t u :=
            Finset.single_le_sum
              (f := fun a : α ↦ ∑ u : Fin T', (w a : ℤ) * (circDist t u : ℤ) * p a t u)
              (fun a _ ↦ Finset.sum_nonneg fun u _ ↦ by
                have := (h.binary_p a t u).nonneg; positivity) (Finset.mem_univ i)
          have h3 := h.sum_objpred_le t
          rw [hpt', mul_one] at h1
          omega
        have hnat_le : w i * circDist t t' ≤ θ.toNat := by omega
        exact le_trans (Nat.mul_le_mul_left _ hdist_le) hnat_le
      have hsup_le : (occFinset S i).sup (fun t ↦ circDist t (circPred S t)) ≤
          θ.toNat / w i ∨ w i = 0 := by
        by_cases hw0 : w i = 0
        · exact Or.inr hw0
        · left
          refine Finset.sup_le fun t ht ↦ ?_
          exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hw0)).mpr
            (by rw [Nat.mul_comm]; exact h_all t ht)
      rcases hsup_le with hdiv | hw0
      · calc
          w i * (occFinset S i).sup (fun t ↦ circDist t (circPred S t))
            ≤ w i * (θ.toNat / w i) := Nat.mul_le_mul_left _ hdiv
          _ ≤ θ.toNat := Nat.mul_div_le _ _
      · rw [hw0, zero_mul]; exact Nat.zero_le _
  exact le_trans (sInf_le ⟨S, hS_feas, rfl⟩) (ENat.natCast_le_natCast.mpr hobj_le)

/-- Single fixed-length iteration step under configuration `\ineqs`. -/
noncomputable def stepIneqs {n : ℕ} (w f : Fin (n + 1) → ℕ) (z T' : ℕ) : ℕ :=
  @dite _ (∃ v, ∃ (k : ℕ), T' = k + 1 ∧
      ∃ (x : Fin (n + 1) → Fin (k + 1) → ℤ)
        (p s : Fin (n + 1) → Fin (k + 1) → Fin (k + 1) → ℤ) (θ : ℤ),
      IsIneqsMIPFeasible w f z x p s θ ∧ θ.toNat = v)
    (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (Classical.decPred _) h)
    (fun _ ↦ z)

/-- Single fixed-length iteration step under configuration `\enhanced`. -/
noncomputable def stepEnhanced {n : ℕ} (w f : Fin (n + 1) → ℕ) (z T' : ℕ) : ℕ :=
  @dite _ (∃ v, ∃ (k : ℕ), T' = k + 1 ∧
      ∃ (x : Fin (n + 1) → Fin (k + 1) → ℤ)
        (p s : Fin (n + 1) → Fin (k + 1) → Fin (k + 1) → ℤ)
        (d : ∀ i : Fin (n + 1), Fin (liftedMaxOcc w f (k + 1) z i) → ℤ) (θ : ℤ),
      IsEnhancedMIPFeasible w f z x p s d θ ∧ θ.toNat = v)
    (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (Classical.decPred _) h)
    (fun _ ↦ z)

/-- Iterative exact algorithm output under configuration `\ineqs` (Section 3.2), starting from
the trivial heuristic upper bound `wfsListObj w (trivialHeuristicList f)` and updating the
incumbent `z^*` across `T' ∈ [∑ i, f i, T]`. -/
noncomputable def ineqsIterVal {n : ℕ} (w f : Fin (n + 1) → ℕ) (T : ℕ) : ℕ :=
  (List.range (T + 1 - ∑ i, f i)).foldl
    (fun z offset ↦ stepIneqs w f z (∑ i, f i + offset))
    (wfsListObj w (trivialHeuristicList f))

/-- Iterative exact algorithm output under configuration `\enhanced` (Section 3.2), starting from
the trivial heuristic upper bound `wfsListObj w (trivialHeuristicList f)` and updating the
incumbent `z^*` across `T' ∈ [∑ i, f i, T]`. -/
noncomputable def enhancedIterVal {n : ℕ} (w f : Fin (n + 1) → ℕ) (T : ℕ) : ℕ :=
  (List.range (T + 1 - ∑ i, f i)).foldl
    (fun z offset ↦ stepEnhanced w f z (∑ i, f i + offset))
    (wfsListObj w (trivialHeuristicList f))

private lemma stepIneqs_le {n : ℕ} (w f : Fin (n + 1) → ℕ) (z T' : ℕ) :
    stepIneqs w f z T' ≤ z := by
  unfold stepIneqs
  split_ifs with hex
  · obtain ⟨k, _, x, p, s, θ, hmip, hv⟩ := @Nat.find_spec _ (Classical.decPred _) hex
    have hlt := hmip.2.1
    omega
  · exact le_refl z

private lemma stepEnhanced_le {n : ℕ} (w f : Fin (n + 1) → ℕ) (z T' : ℕ) :
    stepEnhanced w f z T' ≤ z := by
  unfold stepEnhanced
  split_ifs with hex
  · obtain ⟨k, _, x, p, s, d, θ, hmip, hv⟩ := @Nat.find_spec _ (Classical.decPred _) hex
    have hlt := hmip.1.2.1
    omega
  · exact le_refl z

private lemma stepIneqs_sound {n : ℕ} (w f : Fin (n + 1) → ℕ) (z T' : ℕ) :
    fixedLenOptVal w f T' ≤ (stepIneqs w f z T' : ℕ∞) ∨ stepIneqs w f z T' = z := by
  unfold stepIneqs
  split_ifs with hex
  · left
    obtain ⟨k, rfl, x, p, s, θ, hmip, hv⟩ := @Nat.find_spec _ (Classical.decPred _) hex
    rw [← hv]
    exact fixedLenOptVal_le_of_isFixedLenMIPFeasible hmip.toFixedLenMIPFeasible
  · right; rfl

private lemma stepEnhanced_sound {n : ℕ} (w f : Fin (n + 1) → ℕ) (z T' : ℕ) :
    fixedLenOptVal w f T' ≤ (stepEnhanced w f z T' : ℕ∞) ∨ stepEnhanced w f z T' = z := by
  unfold stepEnhanced
  split_ifs with hex
  · left
    obtain ⟨k, rfl, x, p, s, d, θ, hmip, hv⟩ := @Nat.find_spec _ (Classical.decPred _) hex
    rw [← hv]
    exact fixedLenOptVal_le_of_isFixedLenMIPFeasible hmip.toIneqsMIPFeasible.toFixedLenMIPFeasible
  · right; rfl

private lemma stepIneqs_complete {n : ℕ} (w f : Fin (n + 1) → ℕ) (z T' : ℕ) (hf1 : ∀ i, 1 ≤ f i)
    (hT_ge : ∑ i, f i ≤ T') :
    (stepIneqs w f z T' : ℕ∞) ≤ fixedLenOptVal w f T' := by
  have h1 : 1 ≤ T' := by
    have h0 : f 0 ≤ ∑ i : Fin (n + 1), f i :=
      Finset.single_le_sum (fun i _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
    have := hf1 0; omega
  obtain ⟨k, hk⟩ : ∃ k, T' = k + 1 := ⟨T' - 1, by omega⟩
  subst hk
  obtain ⟨S, hS, hSopt⟩ := exists_eq_fixedLenOptVal w f hT_ge
  rw [← hSopt, ENat.natCast_le_natCast]
  by_cases hlt : wfsObj w S < z
  · obtain ⟨S', hS', hobj', henh'⟩ := exists_enhanced_mip_of_lt w f z hS hf1 hlt
    have hex : ∃ v, ∃ (k' : ℕ), k + 1 = k' + 1 ∧
        ∃ (x : Fin (n + 1) → Fin (k' + 1) → ℤ)
          (p s : Fin (n + 1) → Fin (k' + 1) → Fin (k' + 1) → ℤ) (θ : ℤ),
        IsIneqsMIPFeasible w f z x p s θ ∧ θ.toNat = v :=
      ⟨wfsObj w S', k, rfl, canonicalX S', canonicalP S', canonicalS S', (wfsObj w S' : ℤ),
        henh'.toIneqsMIPFeasible, Int.toNat_natCast _⟩
    simp only [stepIneqs, hex, ↓reduceDIte, ← hobj']
    exact @Nat.find_min' _ (Classical.decPred _) hex _ ⟨k, rfl, canonicalX S', canonicalP S',
      canonicalS S', (wfsObj w S' : ℤ), henh'.toIneqsMIPFeasible, Int.toNat_natCast _⟩
  · exact le_trans (stepIneqs_le w f z (k + 1)) (Nat.not_lt.mp hlt)

private lemma stepEnhanced_complete {n : ℕ} (w f : Fin (n + 1) → ℕ) (z T' : ℕ) (hf1 : ∀ i, 1 ≤ f i)
    (hT_ge : ∑ i, f i ≤ T') :
    (stepEnhanced w f z T' : ℕ∞) ≤ fixedLenOptVal w f T' := by
  have h1 : 1 ≤ T' := by
    have h0 : f 0 ≤ ∑ i : Fin (n + 1), f i :=
      Finset.single_le_sum (fun i _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
    have := hf1 0; omega
  obtain ⟨k, hk⟩ : ∃ k, T' = k + 1 := ⟨T' - 1, by omega⟩
  subst hk
  obtain ⟨S, hS, hSopt⟩ := exists_eq_fixedLenOptVal w f hT_ge
  rw [← hSopt, ENat.natCast_le_natCast]
  by_cases hlt : wfsObj w S < z
  · obtain ⟨S', hS', hobj', henh'⟩ := exists_enhanced_mip_of_lt w f z hS hf1 hlt
    have hex : ∃ v, ∃ (k' : ℕ), k + 1 = k' + 1 ∧
        ∃ (x : Fin (n + 1) → Fin (k' + 1) → ℤ)
          (p s : Fin (n + 1) → Fin (k' + 1) → Fin (k' + 1) → ℤ)
          (d : ∀ i : Fin (n + 1), Fin (liftedMaxOcc w f (k' + 1) z i) → ℤ) (θ : ℤ),
        IsEnhancedMIPFeasible w f z x p s d θ ∧ θ.toNat = v :=
      ⟨wfsObj w S', k, rfl, canonicalX S', canonicalP S', canonicalS S',
        canonicalD S' (liftedMaxOcc w f (k + 1) z), (wfsObj w S' : ℤ),
        henh', Int.toNat_natCast _⟩
    simp only [stepEnhanced, hex, ↓reduceDIte, ← hobj']
    exact @Nat.find_min' _ (Classical.decPred _) hex _ ⟨k, rfl, canonicalX S', canonicalP S',
      canonicalS S', canonicalD S' (liftedMaxOcc w f (k + 1) z), (wfsObj w S' : ℤ),
      henh', Int.toNat_natCast _⟩
  · exact le_trans (stepEnhanced_le w f z (k + 1)) (Nat.not_lt.mp hlt)

/-- End-to-end exactness of the `\ineqs` iterative algorithm (Section 3.2): for every instance
with positive demands `1 ≤ f i` and `∑ i, f i ≤ T`, `ineqsIterVal w f T` equals the global
WFS optimum `wfsOptVal w f T`. -/
theorem ineqsIterVal_eq_wfsOptVal {n : ℕ} (w f : Fin (n + 1) → ℕ) {T : ℕ}
    (hf1 : ∀ i, 1 ≤ f i) (hT : ∑ i, f i ≤ T) :
    (ineqsIterVal w f T : ℕ∞) = wfsOptVal w f T := by
  let L₀ := ∑ i, f i
  have hinv : ∀ m ≤ T + 1 - L₀,
      let z := (List.range m).foldl (fun z offset ↦ stepIneqs w f z (L₀ + offset))
        (wfsListObj w (trivialHeuristicList f))
      wfsOptVal w f T ≤ (z : ℕ∞) ∧
        ∀ offset < m, (z : ℕ∞) ≤ fixedLenOptVal w f (L₀ + offset) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨?_, fun _ h0 ↦ False.elim (Nat.not_lt_zero _ h0)⟩
      exact sInf_le ⟨trivialHeuristicList f,
        isWFSFeasibleList_trivialHeuristicList f hT, rfl⟩
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨ih_ub, ih_lb⟩ := ih (Nat.le_of_succ_le hm)
      set z := (List.range m).foldl (fun z offset ↦ stepIneqs w f z (L₀ + offset))
        (wfsListObj w (trivialHeuristicList f))
      have hstep_le : (stepIneqs w f z (L₀ + m) : ℕ∞) ≤ (z : ℕ∞) :=
        ENat.natCast_le_natCast.mpr (stepIneqs_le w f z (L₀ + m))
      have hT'_le : L₀ + m ≤ T := by omega
      have hT'_ge : L₀ ≤ L₀ + m := Nat.le_add_right _ _
      refine ⟨?_, ?_⟩
      · rcases stepIneqs_sound w f z (L₀ + m) with hle | heq
        · have hmem : L₀ + m ∈ Finset.Icc L₀ T := Finset.mem_Icc.mpr ⟨hT'_ge, hT'_le⟩
          rw [← iterAlgVal_eq_wfsOptVal]
          exact le_trans (Finset.inf_le hmem) hle
        · rw [heq]; exact ih_ub
      · intro offset hoff
        rcases Nat.lt_succ_iff_lt_or_eq.mp hoff with hlt | heq
        · exact le_trans hstep_le (ih_lb offset hlt)
        · rw [heq]; exact stepIneqs_complete w f z (L₀ + m) hf1 hT'_ge
  obtain ⟨hub, hlb⟩ := hinv (T + 1 - L₀) (le_refl _)
  unfold ineqsIterVal
  dsimp only [L₀] at hub hlb
  apply le_antisymm _ hub
  rw [← iterAlgVal_eq_wfsOptVal]
  refine Finset.le_inf fun T' hT' ↦ ?_
  obtain ⟨hge, hle⟩ := Finset.mem_Icc.mp hT'
  have heq : (∑ i, f i) + (T' - ∑ i, f i) = T' := by omega
  rw [← heq]
  exact hlb (T' - ∑ i, f i) (by omega)

/-- End-to-end exactness of the `\enhanced` iterative algorithm (Section 3.2): for every instance
with positive demands `1 ≤ f i` and `∑ i, f i ≤ T`, `enhancedIterVal w f T` equals the global
WFS optimum `wfsOptVal w f T`. -/
theorem enhancedIterVal_eq_wfsOptVal {n : ℕ} (w f : Fin (n + 1) → ℕ) {T : ℕ}
    (hf1 : ∀ i, 1 ≤ f i) (hT : ∑ i, f i ≤ T) :
    (enhancedIterVal w f T : ℕ∞) = wfsOptVal w f T := by
  let L₀ := ∑ i, f i
  have hinv : ∀ m ≤ T + 1 - L₀,
      let z := (List.range m).foldl (fun z offset ↦ stepEnhanced w f z (L₀ + offset))
        (wfsListObj w (trivialHeuristicList f))
      wfsOptVal w f T ≤ (z : ℕ∞) ∧
        ∀ offset < m, (z : ℕ∞) ≤ fixedLenOptVal w f (L₀ + offset) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨?_, fun _ h0 ↦ False.elim (Nat.not_lt_zero _ h0)⟩
      exact sInf_le ⟨trivialHeuristicList f,
        isWFSFeasibleList_trivialHeuristicList f hT, rfl⟩
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨ih_ub, ih_lb⟩ := ih (Nat.le_of_succ_le hm)
      set z := (List.range m).foldl (fun z offset ↦ stepEnhanced w f z (L₀ + offset))
        (wfsListObj w (trivialHeuristicList f))
      have hstep_le : (stepEnhanced w f z (L₀ + m) : ℕ∞) ≤ (z : ℕ∞) :=
        ENat.natCast_le_natCast.mpr (stepEnhanced_le w f z (L₀ + m))
      have hT'_le : L₀ + m ≤ T := by omega
      have hT'_ge : L₀ ≤ L₀ + m := Nat.le_add_right _ _
      refine ⟨?_, ?_⟩
      · rcases stepEnhanced_sound w f z (L₀ + m) with hle | heq
        · have hmem : L₀ + m ∈ Finset.Icc L₀ T := Finset.mem_Icc.mpr ⟨hT'_ge, hT'_le⟩
          rw [← iterAlgVal_eq_wfsOptVal]
          exact le_trans (Finset.inf_le hmem) hle
        · rw [heq]; exact ih_ub
      · intro offset hoff
        rcases Nat.lt_succ_iff_lt_or_eq.mp hoff with hlt | heq
        · exact le_trans hstep_le (ih_lb offset hlt)
        · rw [heq]; exact stepEnhanced_complete w f z (L₀ + m) hf1 hT'_ge
  obtain ⟨hub, hlb⟩ := hinv (T + 1 - L₀) (le_refl _)
  unfold enhancedIterVal
  dsimp only [L₀] at hub hlb
  apply le_antisymm _ hub
  rw [← iterAlgVal_eq_wfsOptVal]
  refine Finset.le_inf fun T' hT' ↦ ?_
  obtain ⟨hge, hle⟩ := Finset.mem_Icc.mp hT'
  have heq : (∑ i, f i) + (T' - ∑ i, f i) = T' := by omega
  rw [← heq]
  exact hlb (T' - ∑ i, f i) (by omega)

end EnhancedExactness

/-! ### 4. Figure 1 Worked Benchmark and Joint Intended-Domain Non-Vacuity -/

section Figure1Benchmark

/-- Symbol weights `w = (10, 10, 7, 6, 3)` of the Figure 1 (``) instance. -/
def fig1Weights : Fin 5 → ℕ := ![10, 10, 7, 6, 3]

/-- Minimum occurrence demands `f_i = 1` of the Figure 1 (``) instance. -/
def fig1Demands : Fin 5 → ℕ := fun _ ↦ 1

/-- Maximum sequence length `T = 10` of the Figure 1 (``) instance. -/
def fig1MaxLen : ℕ := 10

/-- Candidate sequence `(a_2, a_1, a_5, a_4, a_3)` from Figure 1(a) (`0`-indexed). -/
def fig1SeqA : List (Fin 5) := [1, 0, 4, 3, 2]

/-- Optimal sequence `(a_2, a_1, a_3, a_5, a_2, a_1, a_4, a_3)` from Figure 1(b) (`0`-indexed). -/
def fig1SeqB : List (Fin 5) := [1, 0, 2, 4, 1, 0, 3, 2]

/-- Cyclic shift of Figure 1(b) starting at `a_1` (`0`):
`(a_1, a_3, a_5, a_2, a_1, a_4, a_3, a_2)`. -/
def fig1SeqBShift : Fin 8 → Fin 5 := ![0, 2, 4, 1, 0, 3, 2, 1]

/-- Figure 1(a) sequence `(a_2, a_1, a_5, a_4, a_3)` is globally feasible for `T = 10`. -/
theorem fig1SeqA_feasible : IsWFSFeasibleList fig1Demands fig1MaxLen fig1SeqA := by
  refine ⟨by decide, fun a ↦ ?_⟩
  rw [occCount_fin_eq]; fin_cases a <;> decide

/-- Figure 1(a) sequence `(a_2, a_1, a_5, a_4, a_3)` has WFS objective value `50`. -/
theorem fig1SeqA_obj : wfsListObj fig1Weights fig1SeqA = 50 := by
  rw [wfsListObj_def, ← evalWfsObj_eq]; decide

/-- Figure 1(b) sequence `(a_2, a_1, a_3, a_5, a_2, a_1, a_4, a_3)` is globally feasible for
`T = 10`. -/
theorem fig1SeqB_feasible : IsWFSFeasibleList fig1Demands fig1MaxLen fig1SeqB := by
  refine ⟨by decide, fun a ↦ ?_⟩
  rw [occCount_fin_eq]; fin_cases a <;> decide

/-- Figure 1(b) sequence `(a_2, a_1, a_3, a_5, a_2, a_1, a_4, a_3)` has WFS objective value `48`. -/
theorem fig1SeqB_obj : wfsListObj fig1Weights fig1SeqB = 48 := by
  rw [wfsListObj_def, ← evalWfsObj_eq]; decide

/-- Global optimality of Figure 1(b): the optimal WFS objective value on the Figure 1 instance
(`n = 5`, `T = 10`, `f = 1`, `w = (10, 10, 7, 6, 3)`) is exactly `48`. -/
theorem fig1_wfsOptVal_eq_48 : wfsOptVal fig1Weights fig1Demands fig1MaxLen = 48 := by
  apply le_antisymm
  · have hmem : ((48 : ℕ) : ℕ∞) ∈
        (fun L : List (Fin 5) ↦ (wfsListObj fig1Weights L : ℕ∞)) ''
          {L | IsWFSFeasibleList fig1Demands fig1MaxLen L} :=
      ⟨fig1SeqB, fig1SeqB_feasible, by simp [fig1SeqB_obj]⟩
    exact sInf_le hmem
  · rw [← iterAlgVal_eq_wfsOptVal]
    refine Finset.le_inf fun T' hT' ↦ ?_
    obtain ⟨hT_ge, hT_le⟩ := Finset.mem_Icc.mp hT'
    have hsum_dem : ∑ i : Fin 5, fig1Demands i = 5 := by decide
    rw [hsum_dem] at hT_ge
    refine le_sInf ?_
    rintro _ ⟨S, hS, rfl⟩
    change ((48 : ℕ) : ℕ∞) ≤ (wfsObj fig1Weights S : ℕ∞)
    rw [ENat.natCast_le_natCast]
    by_contra hlt
    rw [Nat.not_le] at hlt
    have hw0 : fig1Weights 0 = 10 := rfl
    have hw1 : fig1Weights 1 = 10 := rfl
    have hw2 : fig1Weights 2 = 7 := rfl
    have hw3 : fig1Weights 3 = 6 := rfl
    have hmaxLen : fig1MaxLen = 10 := rfl
    have h0 : 10 * maxSymbolDist S 0 ≤ 47 := by
      have := mul_maxSymbolDist_le_wfsObj fig1Weights S 0; rw [hw0] at this; omega
    have h1 : 10 * maxSymbolDist S 1 ≤ 47 := by
      have := mul_maxSymbolDist_le_wfsObj fig1Weights S 1; rw [hw1] at this; omega
    have h2 : 7 * maxSymbolDist S 2 ≤ 47 := by
      have := mul_maxSymbolDist_le_wfsObj fig1Weights S 2; rw [hw2] at this; omega
    have h3 : 6 * maxSymbolDist S 3 ≤ 47 := by
      have := mul_maxSymbolDist_le_wfsObj fig1Weights S 3; rw [hw3] at this; omega
    have hl0 : T' ≤ occCount S 0 * 4 :=
      (len_le_occCount_mul_maxSymbolDist S 0 (hS 0)).trans (Nat.mul_le_mul_left _ (by omega))
    have hl1 : T' ≤ occCount S 1 * 4 :=
      (len_le_occCount_mul_maxSymbolDist S 1 (hS 1)).trans (Nat.mul_le_mul_left _ (by omega))
    have hl2 : T' ≤ occCount S 2 * 6 :=
      (len_le_occCount_mul_maxSymbolDist S 2 (hS 2)).trans (Nat.mul_le_mul_left _ (by omega))
    have hl3 : T' ≤ occCount S 3 * 7 :=
      (len_le_occCount_mul_maxSymbolDist S 3 (hS 3)).trans (Nat.mul_le_mul_left _ (by omega))
    have hf4 : 1 ≤ occCount S 4 := hS 4
    have htot : occCount S 0 + occCount S 1 + occCount S 2 + occCount S 3 + occCount S 4 = T' := by
      have := sum_occCount S
      simp only [Fin.sum_univ_five] at this
      exact this
    omega

/-- Joint intended-domain non-vacuity on Figure 1(b) cyclically shifted to start with `a_1`:
all fixed-length MIP constraints, rotational `\eqref{eq:sym}` and exchange `\eqref{eq:sym2}`
symmetry-breaking inequalities, and extended MIP + cut constraints `\eqref{eq:d}`, `\eqref{eq:d2}`
hold simultaneously at the optimal value `θ = 48`. -/
theorem fig1_joint_nonvacuity :
    let M : Fin 5 → ℕ := fun _ ↦ 3
    IsFixedLenFeasible fig1Demands fig1SeqBShift ∧
    wfsObj fig1Weights fig1SeqBShift = 48 ∧
    IsFixedLenMIPFeasible fig1Weights fig1Demands 8
      (canonicalX fig1SeqBShift) (canonicalP fig1SeqBShift) (canonicalS fig1SeqBShift) 48 ∧
    SatisfiesRotSymBreak (canonicalX fig1SeqBShift) ∧
    SatisfiesExchSymBreak fig1Weights fig1Demands (canonicalX fig1SeqBShift) ∧
    IsExtendedMIPFeasible fig1Weights fig1Demands 8 M
      (canonicalX fig1SeqBShift) (canonicalP fig1SeqBShift) (canonicalS fig1SeqBShift)
      (canonicalD fig1SeqBShift M) 48 ∧
    ∀ zStar : ℕ,
      SatisfiesExtendedCut fig1Weights 8 M (canonicalD fig1SeqBShift M) 48 zStar := by
  intro M
  have hfeas : IsFixedLenFeasible fig1Demands fig1SeqBShift := by
    intro a; rw [occCount_fin_eq]; fin_cases a <;> decide
  have hobj : wfsObj fig1Weights fig1SeqBShift = 48 := by rw [← evalWfsObj_eq]; decide
  have hrot : SatisfiesRotSymBreak (canonicalX fig1SeqBShift) := by
    rw [satisfiesRotSymBreak_canonicalX_iff]; rfl
  have hexch : SatisfiesExchSymBreak fig1Weights fig1Demands (canonicalX fig1SeqBShift) := by
    intro ℓ hℓ hw hf t
    fin_cases ℓ
    · have h0 : canonicalX fig1SeqBShift 0 0 = 1 := canonicalX_of_eq rfl
      have hle0 : canonicalX fig1SeqBShift 0 0 ≤
          ∑ u ∈ Finset.univ.filter (· ≤ t), canonicalX fig1SeqBShift 0 u :=
        Finset.single_le_sum (fun u _ ↦ (isBinaryInt_canonicalX fig1SeqBShift 0 u).nonneg)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.zero_le t⟩)
      change canonicalX fig1SeqBShift 1 t ≤
        ∑ u ∈ Finset.univ.filter (· ≤ t), canonicalX fig1SeqBShift 0 u
      have hle1 : canonicalX fig1SeqBShift 1 t ≤ 1 :=
        (isBinaryInt_canonicalX fig1SeqBShift 1 t).le_one
      omega
    · simp [fig1Weights] at hw
    · simp [fig1Weights] at hw
    · simp [fig1Weights] at hw
    · simp at hℓ
  have hM : ∀ i : Fin 5, 1 ≤ occCount fig1SeqBShift i ∧ occCount fig1SeqBShift i ≤ M i := by
    intro i; rw [occCount_fin_eq]; fin_cases i <;> decide
  obtain ⟨hext, hcut⟩ := exists_extended_mip_and_cut fig1Weights fig1Demands M hfeas hM
  rw [hobj] at hext hcut
  exact ⟨hfeas, hobj, hext.toFixedLenMIPFeasible, hrot, hexch, hext, hcut⟩

end Figure1Benchmark

end Papers.arxiv_2108_03024
