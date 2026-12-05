module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuhair Al-Johar, "Towards an untyped proof
   of Con(NF)", arXiv:2107.11888, https://arxiv.org/abs/2107.11888. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.SetTheory.CumulativeHierarchy.Reflection

/-!
# Core Definitions for `arXiv:2107.11888`

This module defines the foundational first-order set-theoretic notions, interpreted membership
relations, finite axiomatization $\mathsf{Fin.SF}$, and stratified comprehension framework used
throughout Zuhair Al-Johar, *Towards an untyped proof of Con(NF)* (`arXiv:2107.11888`,
`main.tex`):

1. **First-Order Set-Theory Structures (`FirstOrder.Language.setTheory`)**:
   - `memM` and `subsetM` over an arbitrary first-order structure `(M : Type u)` with
     `[FirstOrder.Language.setTheory.Structure M]` (canonical `Language.setTheory` from
     `PaperLib.SetTheory.CumulativeHierarchy.Reflection`), avoiding the well-foundedness
     rigidity of `ZFSet.{u}` so non-standard models with rank-shifting automorphisms
     `j : M ≃[Language.setTheory] M` are genuinely representable while `ZFSet.{u}` remains a
     canonical standard instance (`isZermeloModel_zfSet`).
   - `IsZermeloModel M`: Extensionality (`Relation.IsExtensional`), Empty set, Pairing, Union,
     Power set, and pure `{∈}` first-order Separation (`BoundedFormula M 1`, matching
     `main.tex:22` that Separation does not use the external symbols `f, j`).
   - Internal set operations in any `IsZermeloModel M`: `emptyM`, `pairM`, `singletonM`,
     `sUnionM`, `powersetM`, `sepM`, `sdiffM`, `unionM`, `interM`, `singletonsM`,
     `unorderedPairsM`, `unorderedCompM`, `intersectingSubsetsM`, `swapZeroOneM`,
     `swapPairImageM` (the Zermelo construction of `main.tex:151`), and automorphism equivariance
     for `j : M ≃[Language.setTheory] M`.

2. **Interpreted Membership Relations (`main.tex:50–52, 128, 165`)**:
   - `memStarM`: Boffa's membership $y \in^* x \iff \exists a \in D, g(a) = x \land y \in a$
     (equivalently $y \in g^{-1}(x) \land x \in g``D$ when $g$ is injective on $D$).
   - `memPrimeM`: Al-Johar's $\mathsf{NF}$ membership $y \in' x \iff y \in j^{-1}(f(x))$.
   - `memFM`: recoded membership $y \in^f x \iff y \in f(x)$.

3. **$\mathsf{Fin.SF}$, $\mathsf{NF}$, $\mathsf{NFU}$, and Quine Stratification
   (`main.tex:54–77, 160–169`)**:
   - `IsRelPair`, `ComplementsAxiom`, `PairingAxiom`, `BooleanUnionAxiom`, `SingletonsAxiom`,
     `SetUnionAxiom`, `UnorderedCompositionAxiom`, `UnorderedIntersectionAxiom`, `FinSF`,
     `ExtensionalityAxiom`, `NFAxioms`, `NFUSetExtensionalityAxiom`, `NFUAxioms`.
   - `IsStratified` (Quine stratification for `Language.setTheory.BoundedFormula`) and
     `IsNFUModel` (Set-Extensionality on $\mathrm{Set} = \{y : y = \emptyset \lor \exists z,
     z \in y\}$ plus Stratified Comprehension).
-/

public section

universe u

namespace Papers.arxiv_2107_11888

open FirstOrder Language

/-! ### First-order set-theory membership and Zermelo models -/

/-- Binary membership relation in a `FirstOrder.Language.setTheory.Structure M`. -/
def memM {M : Type u} [Language.setTheory.Structure M] (x y : M) : Prop :=
  Language.Structure.RelMap Language.setTheory.memSymb ![x, y]

theorem memM_def {M : Type u} [Language.setTheory.Structure M] (x y : M) :
    memM x y = Language.Structure.RelMap Language.setTheory.memSymb ![x, y] := by rfl

@[simp]
theorem memM_zfSet_iff (x y : ZFSet.{u}) : memM x y ↔ x ∈ y :=
  ZFSet.relMap_setTheory_memSymb ![x, y]

/-- Extensional inclusion $x \subseteq_M y$ inside a `Language.setTheory.Structure M`. -/
def subsetM {M : Type u} [Language.setTheory.Structure M] (x y : M) : Prop :=
  ∀ z : M, memM z x → memM z y

theorem subsetM_def {M : Type u} [Language.setTheory.Structure M] (x y : M) :
    subsetM x y = (∀ z : M, memM z x → memM z y) := by rfl

@[simp]
theorem subsetM_iff {M : Type u} [Language.setTheory.Structure M] {x y : M} :
    subsetM x y ↔ ∀ z : M, memM z x → memM z y := by rfl

theorem subsetM_refl {M : Type u} [Language.setTheory.Structure M] (x : M) :
    subsetM x x := fun _ h => h

theorem subsetM_trans {M : Type u} [Language.setTheory.Structure M] {x y z : M}
    (hxy : subsetM x y) (hyz : subsetM y z) : subsetM x z :=
  fun w hw => hyz w (hxy w hw)

/-- Any `Language.setTheory` automorphism preserves `memM`. -/
@[simp]
theorem equiv_map_memM {M : Type u} [Language.setTheory.Structure M]
    (j : M ≃[Language.setTheory] M) (x y : M) :
    memM (j x) (j y) ↔ memM x y := by
  rw [memM_def, memM_def]
  have h := j.map_rel Language.setTheory.memSymb ![x, y]
  have heq : (j ∘ ![x, y]) = ![j x, j y] := by
    ext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  rwa [heq] at h

/-- Any `Language.setTheory` automorphism preserves `subsetM`. -/
theorem equiv_map_subsetM {M : Type u} [Language.setTheory.Structure M]
    (j : M ≃[Language.setTheory] M) (x y : M) :
    subsetM (j x) (j y) ↔ subsetM x y := by
  rw [subsetM_iff, subsetM_iff]
  constructor
  · intro h z hz
    exact (equiv_map_memM j z y).mp (h (j z) ((equiv_map_memM j z x).mpr hz))
  · intro h w hw
    have hw' : memM (j.symm w) x := by
      rw [← equiv_map_memM j, j.apply_symm_apply]
      exact hw
    have hy' : memM (j (j.symm w)) (j y) := (equiv_map_memM j _ _).mpr (h _ hw')
    rwa [j.apply_symm_apply] at hy'

/-- First-order Zermelo set theory in `Language.setTheory` (`main.tex:22`):
Extensionality, Empty set, Pairing, Union, Power set, and pure $\{\in\}$-definable first-order
Separation (with parameters in `M`, not using external symbols `f, j`). -/
def IsZermeloModel (M : Type u) [Language.setTheory.Structure M] : Prop :=
  Relation.IsExtensional (memM (M := M)) ∧
  (∃ e : M, ∀ z : M, ¬ memM z e) ∧
  (∀ a b : M, ∃ p : M, ∀ z : M, memM z p ↔ z = a ∨ z = b) ∧
  (∀ x : M, ∃ u : M, ∀ z : M, memM z u ↔ ∃ w : M, memM z w ∧ memM w x) ∧
  (∀ x : M, ∃ p : M, ∀ z : M, memM z p ↔ subsetM z x) ∧
  (∀ (a : M) (φ : Language.setTheory.BoundedFormula M 1),
    ∃ b : M, ∀ z : M, memM z b ↔ memM z a ∧ φ.Realize id ![z])

theorem isZermeloModel_def (M : Type u) [Language.setTheory.Structure M] :
    IsZermeloModel M =
      (Relation.IsExtensional (memM (M := M)) ∧
      (∃ e : M, ∀ z : M, ¬ memM z e) ∧
      (∀ a b : M, ∃ p : M, ∀ z : M, memM z p ↔ z = a ∨ z = b) ∧
      (∀ x : M, ∃ u : M, ∀ z : M, memM z u ↔ ∃ w : M, memM z w ∧ memM w x) ∧
      (∀ x : M, ∃ p : M, ∀ z : M, memM z p ↔ subsetM z x) ∧
      (∀ (a : M) (φ : Language.setTheory.BoundedFormula M 1),
        ∃ b : M, ∀ z : M, memM z b ↔ memM z a ∧ φ.Realize id ![z])) := by rfl

/-- Standard well-founded `ZFSet.{u}` is a canonical instance of `IsZermeloModel`. -/
theorem isZermeloModel_zfSet : IsZermeloModel ZFSet.{u} := by
  classical
  refine ⟨⟨fun {x y} h => ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · ext z
    simpa [memM_zfSet_iff] using h z
  · exact ⟨∅, fun z => by simp [memM_zfSet_iff]⟩
  · intro a b
    exact ⟨{a, b}, fun z => by simp [memM_zfSet_iff]⟩
  · intro x
    exact ⟨ZFSet.sUnion x, fun z => by
      simp [memM_zfSet_iff, and_comm]⟩
  · intro x
    exact ⟨x.powerset, fun z => by simp [memM_zfSet_iff, subsetM_iff, ZFSet.subset_def]⟩
  · intro a φ
    exact ⟨a.sep (fun z => φ.Realize id ![z]), fun z => by simp [memM_zfSet_iff]⟩

/-- Extensionality inside an `IsZermeloModel M`. -/
theorem extM {M : Type u} [Language.setTheory.Structure M] (hM : IsZermeloModel M)
    {x y : M} (h : ∀ z : M, memM z x ↔ memM z y) : x = y :=
  hM.1.extensional h

/-! ### Internal Zermelo operations and first-order formula combinators -/

/-- Atomic membership formula $t_1 \in t_2$ in `Language.setTheory.BoundedFormula M n`. -/
def memBF {M : Type u} {n : ℕ}
    (t₁ t₂ : Language.setTheory.Term (M ⊕ Fin n)) :
    Language.setTheory.BoundedFormula M n :=
  Language.BoundedFormula.rel Language.setTheory.memSymb ![t₁, t₂]

@[simp]
theorem realize_memBF {M : Type u} [Language.setTheory.Structure M] {n : ℕ}
    {t₁ t₂ : Language.setTheory.Term (M ⊕ Fin n)} {v : M → M} {xs : Fin n → M} :
    (memBF t₁ t₂).Realize v xs ↔
      memM (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  change Structure.RelMap Language.setTheory.memSymb
      (fun i : Fin 2 => (![t₁, t₂] i).realize (Sum.elim v xs)) ↔
    Structure.RelMap Language.setTheory.memSymb
      ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)]
  have h : (fun i : Fin 2 => (![t₁, t₂] i).realize (Sum.elim v xs)) =
      ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)] := by
    ext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  rw [h]

/-- Helper lifting a `Term (M ⊕ Fin n)` to `Term (M ⊕ Fin (n + 1))`. -/
def liftTerm {M : Type u} {n : ℕ}
    (t : Language.setTheory.Term (M ⊕ Fin n)) :
    Language.setTheory.Term (M ⊕ Fin (n + 1)) :=
  t.relabel (Sum.map id Fin.castSucc)

@[simp]
theorem realize_liftTerm {M : Type u} [Language.setTheory.Structure M] {n : ℕ}
    (t : Language.setTheory.Term (M ⊕ Fin n)) (v : M → M) (xs : Fin n → M) (a : M) :
    (liftTerm t).realize (Sum.elim v (Fin.snoc xs a)) = t.realize (Sum.elim v xs) := by
  simp only [liftTerm, Term.realize_relabel]
  congr 1
  ext x
  cases x with
  | inl m => rfl
  | inr i => simp

/-- First-order formula expressing `p = {a, b}`: $\forall z, z \in p \leftrightarrow z = a \lor
z = b$. -/
def eqPairBF {M : Type u} {n : ℕ}
    (p a b : Language.setTheory.Term (M ⊕ Fin n)) :
    Language.setTheory.BoundedFormula M n :=
  let z : Language.setTheory.Term (M ⊕ Fin (n + 1)) := Term.var (Sum.inr (Fin.last n))
  BoundedFormula.all
    ((memBF z (liftTerm p)).iff ((z.bdEqual (liftTerm a)) ⊔ (z.bdEqual (liftTerm b))))

@[simp]
theorem realize_eqPairBF {M : Type u} [Language.setTheory.Structure M] {n : ℕ}
    {p a b : Language.setTheory.Term (M ⊕ Fin n)} {v : M → M} {xs : Fin n → M} :
    (eqPairBF p a b).Realize v xs ↔
      ∀ z : M, memM z (p.realize (Sum.elim v xs)) ↔
        z = a.realize (Sum.elim v xs) ∨ z = b.realize (Sum.elim v xs) := by
  simp [eqPairBF, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual]

/-- First-order formula expressing `p = {a}`: $\forall z, z \in p \leftrightarrow z = a$. -/
def eqSingBF {M : Type u} {n : ℕ}
    (p a : Language.setTheory.Term (M ⊕ Fin n)) :
    Language.setTheory.BoundedFormula M n :=
  let z : Language.setTheory.Term (M ⊕ Fin (n + 1)) := Term.var (Sum.inr (Fin.last n))
  BoundedFormula.all ((memBF z (liftTerm p)).iff (z.bdEqual (liftTerm a)))

@[simp]
theorem realize_eqSingBF {M : Type u} [Language.setTheory.Structure M] {n : ℕ}
    {p a : Language.setTheory.Term (M ⊕ Fin n)} {v : M → M} {xs : Fin n → M} :
    (eqSingBF p a).Realize v xs ↔
      ∀ z : M, memM z (p.realize (Sum.elim v xs)) ↔ z = a.realize (Sum.elim v xs) := by
  simp [eqSingBF, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_bdEqual]

/-- First-order formula expressing that $b$ is the image of $a$ under the transposition of $e_0$
and $e_1$. -/
def eqSwapBF {M : Type u} {n : ℕ} (e0 e1 : M)
    (a b : Language.setTheory.Term (M ⊕ Fin n)) :
    Language.setTheory.BoundedFormula M n :=
  let t0 : Language.setTheory.Term (M ⊕ Fin n) := Term.var (Sum.inl e0)
  let t1 : Language.setTheory.Term (M ⊕ Fin n) := Term.var (Sum.inl e1)
  ((a.bdEqual t0) ⊓ (b.bdEqual t1)) ⊔
    (((a.bdEqual t1) ⊓ (b.bdEqual t0)) ⊔
      (((a.bdEqual t0).not ⊓ (a.bdEqual t1).not) ⊓ (b.bdEqual a)))

@[simp]
theorem realize_eqSwapBF {M : Type u} [Language.setTheory.Structure M] {n : ℕ}
    {e0 e1 : M} {a b : Language.setTheory.Term (M ⊕ Fin n)} {xs : Fin n → M} :
    (eqSwapBF e0 e1 a b).Realize id xs ↔
      (a.realize (Sum.elim id xs) = e0 ∧ b.realize (Sum.elim id xs) = e1) ∨
      (a.realize (Sum.elim id xs) = e1 ∧ b.realize (Sum.elim id xs) = e0) ∨
      (a.realize (Sum.elim id xs) ≠ e0 ∧ a.realize (Sum.elim id xs) ≠ e1 ∧
        b.realize (Sum.elim id xs) = a.realize (Sum.elim id xs)) := by
  simp [eqSwapBF, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, and_assoc]

/-- Empty set $\emptyset_M$ in an `IsZermeloModel M`. -/
noncomputable def emptyM {M : Type u} [Language.setTheory.Structure M] (hM : IsZermeloModel M) :
    M :=
  Classical.choose hM.2.1

@[simp]
theorem not_memM_emptyM {M : Type u} [Language.setTheory.Structure M] (hM : IsZermeloModel M)
    (z : M) : ¬ memM z (emptyM hM) :=
  Classical.choose_spec hM.2.1 z

/-- Unordered pair $\{a, b\}_M$ in an `IsZermeloModel M`. -/
noncomputable def pairM {M : Type u} [Language.setTheory.Structure M] (hM : IsZermeloModel M)
    (a b : M) : M :=
  Classical.choose (hM.2.2.1 a b)

@[simp]
theorem memM_pairM {M : Type u} [Language.setTheory.Structure M] (hM : IsZermeloModel M)
    {a b z : M} : memM z (pairM hM a b) ↔ z = a ∨ z = b :=
  Classical.choose_spec (hM.2.2.1 a b) z

theorem pairM_comm {M : Type u} [Language.setTheory.Structure M] (hM : IsZermeloModel M)
    (a b : M) : pairM hM a b = pairM hM b a := by
  apply extM hM
  intro z
  rw [memM_pairM, memM_pairM, or_comm]

/-- Singleton $\{a\}_M = \{a, a\}_M$ in an `IsZermeloModel M`. -/
noncomputable def singletonM {M : Type u} [Language.setTheory.Structure M] (hM : IsZermeloModel M)
    (a : M) : M :=
  pairM hM a a

theorem singletonM_def {M : Type u} [Language.setTheory.Structure M] (hM : IsZermeloModel M)
    (a : M) : singletonM hM a = pairM hM a a := by rfl

@[simp]
theorem memM_singletonM {M : Type u} [Language.setTheory.Structure M] (hM : IsZermeloModel M)
    {a z : M} : memM z (singletonM hM a) ↔ z = a := by
  rw [singletonM_def, memM_pairM, or_self]

theorem pairM_eq_singletonM_iff {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) {a b c : M} :
    pairM hM a b = singletonM hM c ↔ a = c ∧ b = c := by
  constructor
  · intro h
    have ha : a = c := (memM_singletonM hM).mp (h ▸ (memM_pairM hM).mpr (Or.inl rfl))
    have hb : b = c := (memM_singletonM hM).mp (h ▸ (memM_pairM hM).mpr (Or.inr rfl))
    exact ⟨ha, hb⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem singletonM_ne_emptyM {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) (a : M) : singletonM hM a ≠ emptyM hM := by
  intro h
  have ha : memM a (singletonM hM a) := (memM_singletonM hM).mpr rfl
  rw [h] at ha
  exact not_memM_emptyM hM a ha

/-- Set union $\bigcup_M x$ in an `IsZermeloModel M`. -/
noncomputable def sUnionM {M : Type u} [Language.setTheory.Structure M] (hM : IsZermeloModel M)
    (x : M) : M :=
  Classical.choose (hM.2.2.2.1 x)

@[simp]
theorem memM_sUnionM {M : Type u} [Language.setTheory.Structure M] (hM : IsZermeloModel M)
    {x z : M} : memM z (sUnionM hM x) ↔ ∃ w : M, memM z w ∧ memM w x :=
  Classical.choose_spec (hM.2.2.2.1 x) z

/-- Binary union $x \cup_M y = \bigcup_M \{x, y\}_M$ in an `IsZermeloModel M`. -/
noncomputable def unionM {M : Type u} [Language.setTheory.Structure M] (hM : IsZermeloModel M)
    (x y : M) : M :=
  sUnionM hM (pairM hM x y)

@[simp]
theorem memM_unionM {M : Type u} [Language.setTheory.Structure M] (hM : IsZermeloModel M)
    {x y z : M} : memM z (unionM hM x y) ↔ memM z x ∨ memM z y := by
  rw [unionM, memM_sUnionM]
  constructor
  · rintro ⟨w, hzw, hwp⟩
    rcases (memM_pairM hM).mp hwp with rfl | rfl
    · exact Or.inl hzw
    · exact Or.inr hzw
  · rintro (hzx | hzy)
    · exact ⟨x, hzx, (memM_pairM hM).mpr (Or.inl rfl)⟩
    · exact ⟨y, hzy, (memM_pairM hM).mpr (Or.inr rfl)⟩

/-- Power set $\mathcal{P}_M(x)$ in an `IsZermeloModel M`. -/
noncomputable def powersetM {M : Type u} [Language.setTheory.Structure M] (hM : IsZermeloModel M)
    (x : M) : M :=
  Classical.choose (hM.2.2.2.2.1 x)

@[simp]
theorem memM_powersetM {M : Type u} [Language.setTheory.Structure M] (hM : IsZermeloModel M)
    {x z : M} : memM z (powersetM hM x) ↔ subsetM z x :=
  Classical.choose_spec (hM.2.2.2.2.1 x) z

/-- First-order separation $\{z \in_M a : \varphi(z)\}$ in an `IsZermeloModel M`. -/
noncomputable def sepM {M : Type u} [Language.setTheory.Structure M] (hM : IsZermeloModel M)
    (a : M) (φ : Language.setTheory.BoundedFormula M 1) : M :=
  Classical.choose (hM.2.2.2.2.2 a φ)

@[simp]
theorem memM_sepM {M : Type u} [Language.setTheory.Structure M] (hM : IsZermeloModel M)
    {a z : M} {φ : Language.setTheory.BoundedFormula M 1} :
    memM z (sepM hM a φ) ↔ memM z a ∧ φ.Realize id ![z] :=
  Classical.choose_spec (hM.2.2.2.2.2 a φ) z

/-- Set difference $x \setminus_M y$ in an `IsZermeloModel M`. -/
noncomputable def sdiffM {M : Type u} [Language.setTheory.Structure M] (hM : IsZermeloModel M)
    (x y : M) : M :=
  sepM hM x (memBF (Term.var (Sum.inr 0)) (Term.var (Sum.inl y))).not

@[simp]
theorem memM_sdiffM {M : Type u} [Language.setTheory.Structure M] (hM : IsZermeloModel M)
    {x y z : M} : memM z (sdiffM hM x y) ↔ memM z x ∧ ¬ memM z y := by
  simp [sdiffM]

/-- Binary intersection $x \cap_M y$ in an `IsZermeloModel M`. -/
noncomputable def interM {M : Type u} [Language.setTheory.Structure M] (hM : IsZermeloModel M)
    (x y : M) : M :=
  sepM hM x (memBF (Term.var (Sum.inr 0)) (Term.var (Sum.inl y)))

@[simp]
theorem memM_interM {M : Type u} [Language.setTheory.Structure M] (hM : IsZermeloModel M)
    {x y z : M} : memM z (interM hM x y) ↔ memM z x ∧ memM z y := by
  simp [interM]

/-- Set of all singletons $\mathcal{P}_1(x) = \{\{a\}_M : a \in_M x\}$ in an
`IsZermeloModel M` (`main.tex:82, 138, 143`). -/
noncomputable def singletonsM {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) (x : M) : M :=
  let p : Language.setTheory.Term (M ⊕ Fin 2) := Term.var (Sum.inr 0)
  let a : Language.setTheory.Term (M ⊕ Fin 2) := Term.var (Sum.inr 1)
  let tx : Language.setTheory.Term (M ⊕ Fin 2) := Term.var (Sum.inl x)
  sepM hM (powersetM hM x) (BoundedFormula.ex ((memBF a tx) ⊓ (eqSingBF p a)))

@[simp]
theorem memM_singletonsM {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) {x p : M} :
    memM p (singletonsM hM x) ↔ ∃ a : M, memM a x ∧ p = singletonM hM a := by
  rw [singletonsM, memM_sepM, memM_powersetM]
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_memBF,
    realize_eqSingBF, Term.realize_var, Sum.elim_inl, Sum.elim_inr, id_eq]
  change (subsetM p x ∧ ∃ a : M, memM a x ∧ ∀ z : M, memM z p ↔ z = a) ↔ _
  constructor
  · rintro ⟨_, a, hax, hpa⟩
    refine ⟨a, hax, extM hM fun z => ?_⟩
    rw [hpa z, memM_singletonM]
  · rintro ⟨a, hax, rfl⟩
    refine ⟨fun z hz => ((memM_singletonM hM).mp hz) ▸ hax, a, hax, fun z => memM_singletonM hM⟩

@[simp]
theorem sUnionM_singletonsM {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) (x : M) : sUnionM hM (singletonsM hM x) = x := by
  apply extM hM
  intro z
  rw [memM_sUnionM]
  constructor
  · rintro ⟨p, hzp, hp⟩
    obtain ⟨a, hax, rfl⟩ := (memM_singletonsM hM).mp hp
    rwa [(memM_singletonM hM).mp hzp]
  · intro hzx
    exact ⟨singletonM hM z, (memM_singletonM hM).mpr rfl,
      (memM_singletonsM hM).mpr ⟨z, hzx, rfl⟩⟩

/-- Set of all unordered pairs $x^2 = \{\{a, b\}_M : a, b \in_M x\}$ in an `IsZermeloModel M`
(`main.tex:40, 119, 151`). -/
noncomputable def unorderedPairsM {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) (x : M) : M :=
  let p : Language.setTheory.Term (M ⊕ Fin 3) := Term.var (Sum.inr 0)
  let a : Language.setTheory.Term (M ⊕ Fin 3) := Term.var (Sum.inr 1)
  let b : Language.setTheory.Term (M ⊕ Fin 3) := Term.var (Sum.inr 2)
  let tx : Language.setTheory.Term (M ⊕ Fin 3) := Term.var (Sum.inl x)
  sepM hM (powersetM hM x)
    (BoundedFormula.ex (BoundedFormula.ex
      (((memBF a tx) ⊓ (memBF b tx)) ⊓ (eqPairBF p a b))))

@[simp]
theorem memM_unorderedPairsM {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) {x p : M} :
    memM p (unorderedPairsM hM x) ↔ ∃ a b : M, memM a x ∧ memM b x ∧ p = pairM hM a b := by
  rw [unorderedPairsM, memM_sepM, memM_powersetM]
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_memBF,
    realize_eqPairBF, Term.realize_var, Sum.elim_inl, Sum.elim_inr, id_eq]
  change (subsetM p x ∧ ∃ a b : M, (memM a x ∧ memM b x) ∧
    ∀ z : M, memM z p ↔ z = a ∨ z = b) ↔ _
  constructor
  · rintro ⟨_, a, b, ⟨hax, hbx⟩, hpab⟩
    refine ⟨a, b, hax, hbx, extM hM fun z => ?_⟩
    rw [hpab z, memM_pairM]
  · rintro ⟨a, b, hax, hbx, rfl⟩
    refine ⟨fun z hz => ?_, a, b, ⟨hax, hbx⟩, fun z => memM_pairM hM⟩
    rcases (memM_pairM hM).mp hz with rfl | rfl <;> assumption

theorem singletonsM_subset_unorderedPairsM {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) {x y : M} (hxy : subsetM x y) :
    subsetM (singletonsM hM x) (unorderedPairsM hM y) := by
  intro p hp
  obtain ⟨a, hax, rfl⟩ := (memM_singletonsM hM).mp hp
  exact (memM_unorderedPairsM hM).mpr ⟨a, a, hxy a hax, hxy a hax, rfl⟩

/-- Unordered composition $c \circ^* d = \{\{x, z\}_M : \exists y, \{x, y\}_M \in_M c \land
\{y, z\}_M \in_M d\}$ in an `IsZermeloModel M` (`main.tex:69, 101, 147`). -/
noncomputable def unorderedCompM {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) (c d : M) : M :=
  let p : Language.setTheory.Term (M ⊕ Fin 6) := Term.var (Sum.inr 0)
  let x : Language.setTheory.Term (M ⊕ Fin 6) := Term.var (Sum.inr 1)
  let z : Language.setTheory.Term (M ⊕ Fin 6) := Term.var (Sum.inr 2)
  let y : Language.setTheory.Term (M ⊕ Fin 6) := Term.var (Sum.inr 3)
  let pxy : Language.setTheory.Term (M ⊕ Fin 6) := Term.var (Sum.inr 4)
  let pyz : Language.setTheory.Term (M ⊕ Fin 6) := Term.var (Sum.inr 5)
  let tc : Language.setTheory.Term (M ⊕ Fin 6) := Term.var (Sum.inl c)
  let td : Language.setTheory.Term (M ⊕ Fin 6) := Term.var (Sum.inl d)
  let body : Language.setTheory.BoundedFormula M 6 :=
    (eqPairBF p x z) ⊓
      (((eqPairBF pxy x y) ⊓ (memBF pxy tc)) ⊓ ((eqPairBF pyz y z) ⊓ (memBF pyz td)))
  sepM hM (unorderedPairsM hM (unionM hM (sUnionM hM c) (sUnionM hM d)))
    body.ex.ex.ex.ex.ex

@[simp]
theorem memM_unorderedCompM {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) {c d p : M} :
    memM p (unorderedCompM hM c d) ↔
      ∃ x z : M, p = pairM hM x z ∧ ∃ y : M, memM (pairM hM x y) c ∧ memM (pairM hM y z) d := by
  rw [unorderedCompM, memM_sepM]
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_memBF,
    realize_eqPairBF, Term.realize_var, Sum.elim_inl, Sum.elim_inr, id_eq]
  change (memM p (unorderedPairsM hM (unionM hM (sUnionM hM c) (sUnionM hM d))) ∧
    ∃ x z y pxy pyz : M,
      (∀ w : M, memM w p ↔ w = x ∨ w = z) ∧
      ((∀ w : M, memM w pxy ↔ w = x ∨ w = y) ∧ memM pxy c) ∧
      ((∀ w : M, memM w pyz ↔ w = y ∨ w = z) ∧ memM pyz d)) ↔ _
  constructor
  · rintro ⟨_, x, z, y, pxy, pyz, hpxz, ⟨hpxy, hxyc⟩, ⟨hpyz, hyzd⟩⟩
    have hp : p = pairM hM x z := extM hM fun w => (hpxz w).trans (memM_pairM hM).symm
    have h1 : pxy = pairM hM x y := extM hM fun w => (hpxy w).trans (memM_pairM hM).symm
    have h2 : pyz = pairM hM y z := extM hM fun w => (hpyz w).trans (memM_pairM hM).symm
    exact ⟨x, z, hp, y, h1 ▸ hxyc, h2 ▸ hyzd⟩
  · rintro ⟨x, z, rfl, y, hxyc, hyzd⟩
    have hxU : memM x (unionM hM (sUnionM hM c) (sUnionM hM d)) :=
      (memM_unionM hM).mpr (Or.inl ((memM_sUnionM hM).mpr
        ⟨pairM hM x y, (memM_pairM hM).mpr (Or.inl rfl), hxyc⟩))
    have hzU : memM z (unionM hM (sUnionM hM c) (sUnionM hM d)) :=
      (memM_unionM hM).mpr (Or.inr ((memM_sUnionM hM).mpr
        ⟨pairM hM y z, (memM_pairM hM).mpr (Or.inr rfl), hyzd⟩))
    refine ⟨(memM_unorderedPairsM hM).mpr ⟨x, z, hxU, hzU, rfl⟩,
      x, z, y, pairM hM x y, pairM hM y z, fun w => memM_pairM hM,
      ⟨fun w => memM_pairM hM, hxyc⟩, ⟨fun w => memM_pairM hM, hyzd⟩⟩

/-- The set $\Pi(D) = \{\{a, b\}_M : a, b \in_M D \land \exists z, z \in_M a \land z \in_M b\}$
of unordered pairs of intersecting elements of $D$ in an `IsZermeloModel M` (`main.tex:149`). -/
noncomputable def intersectingSubsetsM {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) (D : M) : M :=
  let p : Language.setTheory.Term (M ⊕ Fin 4) := Term.var (Sum.inr 0)
  let a : Language.setTheory.Term (M ⊕ Fin 4) := Term.var (Sum.inr 1)
  let b : Language.setTheory.Term (M ⊕ Fin 4) := Term.var (Sum.inr 2)
  let z : Language.setTheory.Term (M ⊕ Fin 4) := Term.var (Sum.inr 3)
  let tD : Language.setTheory.Term (M ⊕ Fin 4) := Term.var (Sum.inl D)
  let body : Language.setTheory.BoundedFormula M 4 :=
    (((memBF a tD) ⊓ (memBF b tD)) ⊓ (eqPairBF p a b)) ⊓ ((memBF z a) ⊓ (memBF z b))
  sepM hM (unorderedPairsM hM D) body.ex.ex.ex

@[simp]
theorem memM_intersectingSubsetsM {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) {D p : M} :
    memM p (intersectingSubsetsM hM D) ↔
      ∃ a b : M, memM a D ∧ memM b D ∧ p = pairM hM a b ∧ ∃ z : M, memM z a ∧ memM z b := by
  rw [intersectingSubsetsM, memM_sepM]
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_memBF,
    realize_eqPairBF, Term.realize_var, Sum.elim_inl, Sum.elim_inr, id_eq]
  change (memM p (unorderedPairsM hM D) ∧
    ∃ a b z : M, ((memM a D ∧ memM b D) ∧ ∀ w : M, memM w p ↔ w = a ∨ w = b) ∧
      (memM z a ∧ memM z b)) ↔ _
  constructor
  · rintro ⟨_, a, b, z, ⟨⟨haD, hbD⟩, hpab⟩, hza, hzb⟩
    exact ⟨a, b, haD, hbD, extM hM fun w => (hpab w).trans (memM_pairM hM).symm, z, hza, hzb⟩
  · rintro ⟨a, b, haD, hbD, rfl, z, hza, hzb⟩
    exact ⟨(memM_unorderedPairsM hM).mpr ⟨a, b, haD, hbD, rfl⟩,
      a, b, z, ⟨⟨haD, hbD⟩, fun w => memM_pairM hM⟩, hza, hzb⟩

theorem intersectingSubsetsM_subset_unorderedPairsM {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) (D : M) :
    subsetM (intersectingSubsetsM hM D) (unorderedPairsM hM D) :=
  fun _ hp => ((memM_sepM hM).mp hp).1

/-- The transposition $g$ of $0_M = \emptyset_M$ and $1_M = \{\emptyset_M\}_M$ in an
`IsZermeloModel M` (`main.tex:151`). -/
noncomputable def swapZeroOneM {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) (x : M) : M := by
  classical
  exact if x = emptyM hM then singletonM hM (emptyM hM)
    else if x = singletonM hM (emptyM hM) then emptyM hM else x

@[simp]
theorem swapZeroOneM_empty {M : Type u} [Language.setTheory.Structure M] (hM : IsZermeloModel M) :
    swapZeroOneM hM (emptyM hM) = singletonM hM (emptyM hM) := by
  simp [swapZeroOneM]

@[simp]
theorem swapZeroOneM_one {M : Type u} [Language.setTheory.Structure M] (hM : IsZermeloModel M) :
    swapZeroOneM hM (singletonM hM (emptyM hM)) = emptyM hM := by
  simp [swapZeroOneM, singletonM_ne_emptyM hM]

theorem swapZeroOneM_of_ne {M : Type u} [Language.setTheory.Structure M] (hM : IsZermeloModel M)
    {x : M} (h0 : x ≠ emptyM hM) (h1 : x ≠ singletonM hM (emptyM hM)) :
    swapZeroOneM hM x = x := by
  simp [swapZeroOneM, h0, h1]

@[simp]
theorem swapZeroOneM_involutive {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) (x : M) :
    swapZeroOneM hM (swapZeroOneM hM x) = x := by
  by_cases h0 : x = emptyM hM
  · subst h0; simp
  · by_cases h1 : x = singletonM hM (emptyM hM)
    · subst h1; simp
    · rw [swapZeroOneM_of_ne hM h0 h1, swapZeroOneM_of_ne hM h0 h1]

theorem swapZeroOneM_injective {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) : Function.Injective (swapZeroOneM hM) :=
  Function.Involutive.injective (swapZeroOneM_involutive hM)

theorem swapZeroOneM_eq_iff {M : Type u} [Language.setTheory.Structure M] (hM : IsZermeloModel M)
    (a b : M) :
    swapZeroOneM hM a = b ↔
      (a = emptyM hM ∧ b = singletonM hM (emptyM hM)) ∨
      (a = singletonM hM (emptyM hM) ∧ b = emptyM hM) ∨
      (a ≠ emptyM hM ∧ a ≠ singletonM hM (emptyM hM) ∧ b = a) := by
  by_cases h0 : a = emptyM hM
  · subst h0
    have hne := singletonM_ne_emptyM hM (emptyM hM)
    simp [hne.symm, eq_comm]
  · by_cases h1 : a = singletonM hM (emptyM hM)
    · subst h1
      simp [h0, eq_comm]
    · simp [swapZeroOneM_of_ne hM h0 h1, h0, h1, eq_comm]

/-- Pure Zermelo construction (`main.tex:151`) of the pair-image
$\{\{g(a), g(b)\}_M : a, b \in_M D \land \{a, b\}_M \in_M S\}$ under the transposition
$g = \mathrm{swapZeroOneM}\ hM$, constructed by Separation inside
$\mathrm{unorderedPairsM}\ (\bigcup_M S \cup_M \{0_M, 1_M\}_M)$. -/
noncomputable def swapPairImageM {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) (D S : M) : M :=
  let e0 := emptyM hM
  let e1 := singletonM hM e0
  let p : Language.setTheory.Term (M ⊕ Fin 6) := Term.var (Sum.inr 0)
  let a : Language.setTheory.Term (M ⊕ Fin 6) := Term.var (Sum.inr 1)
  let b : Language.setTheory.Term (M ⊕ Fin 6) := Term.var (Sum.inr 2)
  let a' : Language.setTheory.Term (M ⊕ Fin 6) := Term.var (Sum.inr 3)
  let b' : Language.setTheory.Term (M ⊕ Fin 6) := Term.var (Sum.inr 4)
  let pab : Language.setTheory.Term (M ⊕ Fin 6) := Term.var (Sum.inr 5)
  let tD : Language.setTheory.Term (M ⊕ Fin 6) := Term.var (Sum.inl D)
  let tS : Language.setTheory.Term (M ⊕ Fin 6) := Term.var (Sum.inl S)
  let body : Language.setTheory.BoundedFormula M 6 :=
    ((((memBF a tD) ⊓ (memBF b tD)) ⊓ ((eqPairBF pab a b) ⊓ (memBF pab tS))) ⊓
      ((eqSwapBF e0 e1 a a') ⊓ (eqSwapBF e0 e1 b b'))) ⊓ (eqPairBF p a' b')
  sepM hM (unorderedPairsM hM (unionM hM (sUnionM hM S) (pairM hM e0 e1)))
    body.ex.ex.ex.ex.ex

@[simp]
theorem memM_swapPairImageM {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) {D S p : M} :
    memM p (swapPairImageM hM D S) ↔
      ∃ a b : M, memM a D ∧ memM b D ∧
        p = pairM hM (swapZeroOneM hM a) (swapZeroOneM hM b) ∧ memM (pairM hM a b) S := by
  rw [swapPairImageM, memM_sepM]
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_memBF,
    realize_eqPairBF, realize_eqSwapBF, Term.realize_var, Sum.elim_inl, Sum.elim_inr, id_eq]
  change (memM p (unorderedPairsM hM (unionM hM (sUnionM hM S)
      (pairM hM (emptyM hM) (singletonM hM (emptyM hM))))) ∧
    ∃ a b a' b' pab : M,
      (((memM a D ∧ memM b D) ∧ (∀ w : M, memM w pab ↔ w = a ∨ w = b) ∧ memM pab S) ∧
        ((a = emptyM hM ∧ a' = singletonM hM (emptyM hM)) ∨
          (a = singletonM hM (emptyM hM) ∧ a' = emptyM hM) ∨
          (a ≠ emptyM hM ∧ a ≠ singletonM hM (emptyM hM) ∧ a' = a)) ∧
        ((b = emptyM hM ∧ b' = singletonM hM (emptyM hM)) ∨
          (b = singletonM hM (emptyM hM) ∧ b' = emptyM hM) ∨
          (b ≠ emptyM hM ∧ b ≠ singletonM hM (emptyM hM) ∧ b' = b))) ∧
      (∀ w : M, memM w p ↔ w = a' ∨ w = b')) ↔ _
  constructor
  · rintro ⟨_, a, b, a', b', pab, ⟨⟨⟨haD, hbD⟩, hpab, hpabS⟩, ha', hb'⟩, hpa'b'⟩
    have h1 : pab = pairM hM a b := extM hM fun w => (hpab w).trans (memM_pairM hM).symm
    have h2 : swapZeroOneM hM a = a' := (swapZeroOneM_eq_iff hM a a').mpr ha'
    have h3 : swapZeroOneM hM b = b' := (swapZeroOneM_eq_iff hM b b').mpr hb'
    have h4 : p = pairM hM a' b' := extM hM fun w => (hpa'b' w).trans (memM_pairM hM).symm
    exact ⟨a, b, haD, hbD, by rw [h4, h2, h3], h1 ▸ hpabS⟩
  · rintro ⟨a, b, haD, hbD, rfl, habS⟩
    have hmemU : ∀ w : M, memM w (pairM hM a b) →
        memM (swapZeroOneM hM w) (unionM hM (sUnionM hM S)
          (pairM hM (emptyM hM) (singletonM hM (emptyM hM)))) := by
      intro w hw
      by_cases h0 : w = emptyM hM
      · rw [h0, swapZeroOneM_empty, memM_unionM]
        exact Or.inr ((memM_pairM hM).mpr (Or.inr rfl))
      · by_cases h1 : w = singletonM hM (emptyM hM)
        · rw [h1, swapZeroOneM_one, memM_unionM]
          exact Or.inr ((memM_pairM hM).mpr (Or.inl rfl))
        · rw [swapZeroOneM_of_ne hM h0 h1, memM_unionM]
          exact Or.inl ((memM_sUnionM hM).mpr ⟨pairM hM a b, hw, habS⟩)
    refine ⟨(memM_unorderedPairsM hM).mpr ⟨swapZeroOneM hM a, swapZeroOneM hM b,
        hmemU a ((memM_pairM hM).mpr (Or.inl rfl)),
        hmemU b ((memM_pairM hM).mpr (Or.inr rfl)), rfl⟩,
      a, b, swapZeroOneM hM a, swapZeroOneM hM b, pairM hM a b,
      ⟨⟨⟨haD, hbD⟩, fun w => memM_pairM hM, habS⟩,
        (swapZeroOneM_eq_iff hM a _).mp rfl, (swapZeroOneM_eq_iff hM b _).mp rfl⟩,
      fun w => memM_pairM hM⟩

/-- Separation of pairs in $x$ disjoint from $\{0_M, 1_M\}_M$ (`main.tex:151`). -/
noncomputable def disjointZeroOnePairsM {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) (x : M) : M :=
  let p : Language.setTheory.Term (M ⊕ Fin 1) := Term.var (Sum.inr 0)
  let t0 : Language.setTheory.Term (M ⊕ Fin 1) := Term.var (Sum.inl (emptyM hM))
  let t1 : Language.setTheory.Term (M ⊕ Fin 1) := Term.var (Sum.inl (singletonM hM (emptyM hM)))
  sepM hM x ((memBF t0 p).not ⊓ (memBF t1 p).not)

@[simp]
theorem memM_disjointZeroOnePairsM {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) {x p : M} :
    memM p (disjointZeroOnePairsM hM x) ↔
      memM p x ∧ ¬ memM (emptyM hM) p ∧ ¬ memM (singletonM hM (emptyM hM)) p := by
  simp [disjointZeroOnePairsM]

/-! ### Automorphism preservation of internal Zermelo operations -/

theorem equiv_memM_apply_iff {M : Type u} [Language.setTheory.Structure M]
    (j : M ≃[Language.setTheory] M) (z x : M) :
    memM z (j x) ↔ memM (j.symm z) x := by
  rw [← equiv_map_memM j (j.symm z) x, j.apply_symm_apply]

@[simp]
theorem equiv_map_emptyM {M : Type u} [Language.setTheory.Structure M] (hM : IsZermeloModel M)
    (j : M ≃[Language.setTheory] M) : j (emptyM hM) = emptyM hM := by
  apply extM hM
  intro z
  rw [equiv_memM_apply_iff j]
  simp

@[simp]
theorem equiv_map_pairM {M : Type u} [Language.setTheory.Structure M] (hM : IsZermeloModel M)
    (j : M ≃[Language.setTheory] M) (a b : M) :
    j (pairM hM a b) = pairM hM (j a) (j b) := by
  apply extM hM
  intro z
  rw [equiv_memM_apply_iff j, memM_pairM, memM_pairM]
  constructor
  · rintro (h | h) <;> [left; right] <;> rw [← h, j.apply_symm_apply]
  · rintro (rfl | rfl) <;> [left; right] <;> simp

@[simp]
theorem equiv_map_singletonM {M : Type u} [Language.setTheory.Structure M] (hM : IsZermeloModel M)
    (j : M ≃[Language.setTheory] M) (a : M) :
    j (singletonM hM a) = singletonM hM (j a) :=
  equiv_map_pairM hM j a a

@[simp]
theorem equiv_map_sUnionM {M : Type u} [Language.setTheory.Structure M] (hM : IsZermeloModel M)
    (j : M ≃[Language.setTheory] M) (x : M) :
    j (sUnionM hM x) = sUnionM hM (j x) := by
  apply extM hM
  intro z
  rw [equiv_memM_apply_iff j, memM_sUnionM, memM_sUnionM]
  constructor
  · rintro ⟨w, hzw, hwx⟩
    refine ⟨j w, ?_, (equiv_map_memM j _ _).mpr hwx⟩
    have := (equiv_map_memM j (j.symm z) w).mpr hzw
    rwa [j.apply_symm_apply] at this
  · rintro ⟨w, hzw, hwx⟩
    refine ⟨j.symm w, ?_, (equiv_memM_apply_iff j w x).mp hwx⟩
    rw [← equiv_map_memM j, j.apply_symm_apply, j.apply_symm_apply]
    exact hzw

@[simp]
theorem equiv_map_powersetM {M : Type u} [Language.setTheory.Structure M] (hM : IsZermeloModel M)
    (j : M ≃[Language.setTheory] M) (x : M) :
    j (powersetM hM x) = powersetM hM (j x) := by
  apply extM hM
  intro z
  rw [equiv_memM_apply_iff j, memM_powersetM, memM_powersetM,
    ← equiv_map_subsetM j (j.symm z) x, j.apply_symm_apply]

@[simp]
theorem equiv_map_unorderedPairsM {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) (j : M ≃[Language.setTheory] M) (x : M) :
    j (unorderedPairsM hM x) = unorderedPairsM hM (j x) := by
  apply extM hM
  intro p
  rw [equiv_memM_apply_iff j, memM_unorderedPairsM, memM_unorderedPairsM]
  constructor
  · rintro ⟨a, b, hax, hbx, hp⟩
    refine ⟨j a, j b, (equiv_map_memM j _ _).mpr hax, (equiv_map_memM j _ _).mpr hbx, ?_⟩
    rw [← equiv_map_pairM hM j, ← hp, j.apply_symm_apply]
  · rintro ⟨a, b, hax, hbx, rfl⟩
    refine ⟨j.symm a, j.symm b, (equiv_memM_apply_iff j a x).mp hax,
      (equiv_memM_apply_iff j b x).mp hbx, ?_⟩
    apply j.injective
    rw [j.apply_symm_apply, equiv_map_pairM hM j, j.apply_symm_apply, j.apply_symm_apply]

@[simp]
theorem equiv_map_intersectingSubsetsM {M : Type u} [Language.setTheory.Structure M]
    (hM : IsZermeloModel M) (j : M ≃[Language.setTheory] M) (D : M) :
    j (intersectingSubsetsM hM D) = intersectingSubsetsM hM (j D) := by
  apply extM hM
  intro p
  rw [equiv_memM_apply_iff j, memM_intersectingSubsetsM, memM_intersectingSubsetsM]
  constructor
  · rintro ⟨a, b, haD, hbD, hp, z, hza, hzb⟩
    refine ⟨j a, j b, (equiv_map_memM j _ _).mpr haD, (equiv_map_memM j _ _).mpr hbD, ?_,
      j z, (equiv_map_memM j _ _).mpr hza, (equiv_map_memM j _ _).mpr hzb⟩
    rw [← equiv_map_pairM hM j, ← hp, j.apply_symm_apply]
  · rintro ⟨a, b, haD, hbD, rfl, z, hza, hzb⟩
    refine ⟨j.symm a, j.symm b, (equiv_memM_apply_iff j a D).mp haD,
      (equiv_memM_apply_iff j b D).mp hbD, ?_, j.symm z, ?_, ?_⟩
    · apply j.injective
      rw [j.apply_symm_apply, equiv_map_pairM hM j, j.apply_symm_apply, j.apply_symm_apply]
    · rw [← equiv_map_memM j, j.apply_symm_apply, j.apply_symm_apply]; exact hza
    · rw [← equiv_map_memM j, j.apply_symm_apply, j.apply_symm_apply]; exact hzb

/-! ### Interpreted membership relations (`main.tex:50–52, 128, 165`) -/

/-- Boffa's interpreted membership relation $\in^*$ (`main.tex:50, 128`):
$$y \in^* x \iff \exists a \in_M D, g(a) = x \land y \in_M a$$
(which equals $y \in_M g^{-1}(x) \land x \in g``D$ whenever $g$ is injective on $D$). -/
def memStarM {M : Type u} [Language.setTheory.Structure M]
    (g : M → M) (D : M) (y x : M) : Prop :=
  ∃ a : M, memM a D ∧ g a = x ∧ memM y a

theorem memStarM_def {M : Type u} [Language.setTheory.Structure M]
    (g : M → M) (D : M) (y x : M) :
    memStarM g D y x = (∃ a : M, memM a D ∧ g a = x ∧ memM y a) := by rfl

@[simp]
theorem memStarM_iff {M : Type u} [Language.setTheory.Structure M]
    {g : M → M} {D y x : M} :
    memStarM g D y x ↔ ∃ a : M, memM a D ∧ g a = x ∧ memM y a := by rfl

theorem memStarM_apply {M : Type u} [Language.setTheory.Structure M]
    {g : M → M} {D a y : M}
    (hInj : ∀ x₁ x₂ : M, memM x₁ D → memM x₂ D → g x₁ = g x₂ → x₁ = x₂)
    (ha : memM a D) :
    memStarM g D y (g a) ↔ memM y a := by
  rw [memStarM_iff]
  constructor
  · rintro ⟨b, hb, hba, hyb⟩
    rwa [← hInj b a hb ha hba]
  · intro hya
    exact ⟨a, ha, rfl, hya⟩

/-- Al-Johar's re-coded $\mathsf{NF}$ membership relation $\in'$ (`main.tex:52`):
$$y \in' x \iff y \in_M j^{-1}(f(x)).$$ -/
def memPrimeM {M : Type u} [Language.setTheory.Structure M]
    (j : M ≃[Language.setTheory] M) (f : M → M) (y x : M) : Prop :=
  memM y (j.symm (f x))

theorem memPrimeM_def {M : Type u} [Language.setTheory.Structure M]
    (j : M ≃[Language.setTheory] M) (f : M → M) (y x : M) :
    memPrimeM j f y x = memM y (j.symm (f x)) := by rfl

@[simp]
theorem memPrimeM_iff {M : Type u} [Language.setTheory.Structure M]
    {j : M ≃[Language.setTheory] M} {f : M → M} {y x : M} :
    memPrimeM j f y x ↔ memM y (j.symm (f x)) := by rfl

/-- Bridge between $\in'$ and $\in^*$ (`main.tex:50–52`): when $f(x) \in j``D$,
$y \in' x \iff y \in^* f(x)$. -/
theorem memPrimeM_iff_memStarM {M : Type u} [Language.setTheory.Structure M]
    {j : M ≃[Language.setTheory] M} {f : M → M} {D y x : M}
    (hfx : ∃ a : M, memM a D ∧ j a = f x) :
    memPrimeM j f y x ↔ memStarM j D y (f x) := by
  obtain ⟨a, ha, hja⟩ := hfx
  rw [memPrimeM_iff, ← hja, j.symm_apply_apply]
  exact (memStarM_apply (fun _ _ _ _ h => j.injective h) ha).symm

/-- Recoded membership relation $\in^f$ of Section 6 (`main.tex:165, 169`):
$$y \in^f x \iff y \in_M f(x).$$ -/
def memFM {M : Type u} [Language.setTheory.Structure M] (f : M → M) (y x : M) : Prop :=
  memM y (f x)

theorem memFM_def {M : Type u} [Language.setTheory.Structure M] (f : M → M) (y x : M) :
    memFM f y x = memM y (f x) := by rfl

@[simp]
theorem memFM_iff {M : Type u} [Language.setTheory.Structure M] {f : M → M} {y x : M} :
    memFM f y x ↔ memM y (f x) := by rfl

/-! ### Finite axiomatization $\mathsf{Fin.SF}$, $\mathsf{NF}$, and $\mathsf{NFU}$
(`main.tex:54–77`) -/

/-- `p` is the `rel`-unordered pair of `a` and `b` over a domain `Dom : Set U`. -/
def IsRelPair {U : Type u} (Dom : Set U) (rel : U → U → Prop) (p a b : U) : Prop :=
  p ∈ Dom ∧ ∀ z ∈ Dom, rel z p ↔ z = a ∨ z = b

theorem isRelPair_def {U : Type u} (Dom : Set U) (rel : U → U → Prop) (p a b : U) :
    IsRelPair Dom rel p a b = (p ∈ Dom ∧ ∀ z ∈ Dom, rel z p ↔ z = a ∨ z = b) := by rfl

@[simp]
theorem isRelPair_iff {U : Type u} {Dom : Set U} {rel : U → U → Prop} {p a b : U} :
    IsRelPair Dom rel p a b ↔ p ∈ Dom ∧ ∀ z ∈ Dom, rel z p ↔ z = a ∨ z = b := by rfl

/-- **Complements** (`main.tex:58`):
$\forall x \in \mathrm{Dom} \, \exists y \in \mathrm{Dom} \, \forall z \in \mathrm{Dom} :
z \in y \iff z \notin x$. -/
def ComplementsAxiom {U : Type u} (Dom : Set U) (rel : U → U → Prop) : Prop :=
  ∀ x ∈ Dom, ∃ y ∈ Dom, ∀ z ∈ Dom, rel z y ↔ ¬ rel z x

@[simp]
theorem complementsAxiom_iff {U : Type u} {Dom : Set U} {rel : U → U → Prop} :
    ComplementsAxiom Dom rel ↔
      ∀ x ∈ Dom, ∃ y ∈ Dom, ∀ z ∈ Dom, rel z y ↔ ¬ rel z x := by rfl

/-- **Pairing** (`main.tex:60`):
$\forall a, b \in \mathrm{Dom} \, \exists p \in \mathrm{Dom} \, \forall z \in \mathrm{Dom} :
z \in p \iff z = a \lor z = b$. -/
def PairingAxiom {U : Type u} (Dom : Set U) (rel : U → U → Prop) : Prop :=
  ∀ a ∈ Dom, ∀ b ∈ Dom, ∃ p ∈ Dom, ∀ z ∈ Dom, rel z p ↔ z = a ∨ z = b

@[simp]
theorem pairingAxiom_iff {U : Type u} {Dom : Set U} {rel : U → U → Prop} :
    PairingAxiom Dom rel ↔
      ∀ a ∈ Dom, ∀ b ∈ Dom, ∃ p ∈ Dom, ∀ z ∈ Dom, rel z p ↔ z = a ∨ z = b := by rfl

/-- **Boolean Union** (`main.tex:133`):
$\forall x, y \in \mathrm{Dom} \, \exists u \in \mathrm{Dom} \, \forall z \in \mathrm{Dom} :
z \in u \iff z \in x \lor z \in y$. -/
def BooleanUnionAxiom {U : Type u} (Dom : Set U) (rel : U → U → Prop) : Prop :=
  ∀ x ∈ Dom, ∀ y ∈ Dom, ∃ u ∈ Dom, ∀ z ∈ Dom, rel z u ↔ rel z x ∨ rel z y

@[simp]
theorem booleanUnionAxiom_iff {U : Type u} {Dom : Set U} {rel : U → U → Prop} :
    BooleanUnionAxiom Dom rel ↔
      ∀ x ∈ Dom, ∀ y ∈ Dom, ∃ u ∈ Dom, ∀ z ∈ Dom, rel z u ↔ rel z x ∨ rel z y := by rfl

/-- **Singletons** (`main.tex:133`):
$\forall a \in \mathrm{Dom} \, \exists s \in \mathrm{Dom} \, \forall z \in \mathrm{Dom} :
z \in s \iff z = a$. -/
def SingletonsAxiom {U : Type u} (Dom : Set U) (rel : U → U → Prop) : Prop :=
  ∀ a ∈ Dom, ∃ s ∈ Dom, ∀ z ∈ Dom, rel z s ↔ z = a

@[simp]
theorem singletonsAxiom_iff {U : Type u} {Dom : Set U} {rel : U → U → Prop} :
    SingletonsAxiom Dom rel ↔
      ∀ a ∈ Dom, ∃ s ∈ Dom, ∀ z ∈ Dom, rel z s ↔ z = a := by rfl

theorem singletonsAxiom_of_pairingAxiom {U : Type u} {Dom : Set U} {rel : U → U → Prop}
    (h : PairingAxiom Dom rel) : SingletonsAxiom Dom rel := by
  intro a ha
  obtain ⟨s, hs, hspec⟩ := h a ha a ha
  exact ⟨s, hs, fun z hz => by simpa using hspec z hz⟩

/-- **Set Union** (`main.tex:62`):
$\forall x \in \mathrm{Dom} \, \exists y \in \mathrm{Dom} \, \forall z \in \mathrm{Dom} :
z \in y \iff \exists w \in \mathrm{Dom}, z \in w \land w \in x$. -/
def SetUnionAxiom {U : Type u} (Dom : Set U) (rel : U → U → Prop) : Prop :=
  ∀ x ∈ Dom, ∃ y ∈ Dom, ∀ z ∈ Dom, rel z y ↔ ∃ w ∈ Dom, rel z w ∧ rel w x

@[simp]
theorem setUnionAxiom_iff {U : Type u} {Dom : Set U} {rel : U → U → Prop} :
    SetUnionAxiom Dom rel ↔
      ∀ x ∈ Dom, ∃ y ∈ Dom, ∀ z ∈ Dom, rel z y ↔ ∃ w ∈ Dom, rel z w ∧ rel w x := by rfl

/-- **Unordered Composition** (`main.tex:64, 69`):
$\forall R, S \in \mathrm{Dom} \, \exists T \in \mathrm{Dom} \, \forall p \in \mathrm{Dom} :
p \in T \iff \exists x, z \in \mathrm{Dom}, p = \{x, z\} \land
\exists y \in \mathrm{Dom}, \{x, y\} \in R \land \{y, z\} \in S$. -/
def UnorderedCompositionAxiom {U : Type u} (Dom : Set U) (rel : U → U → Prop)
    (pairOp : U → U → U) : Prop :=
  ∀ R ∈ Dom, ∀ S ∈ Dom, ∃ T ∈ Dom, ∀ p ∈ Dom,
    rel p T ↔ ∃ x ∈ Dom, ∃ z ∈ Dom, p = pairOp x z ∧
      ∃ y ∈ Dom, rel (pairOp x y) R ∧ rel (pairOp y z) S

@[simp]
theorem unorderedCompositionAxiom_iff {U : Type u} {Dom : Set U} {rel : U → U → Prop}
    {pairOp : U → U → U} :
    UnorderedCompositionAxiom Dom rel pairOp ↔
      ∀ R ∈ Dom, ∀ S ∈ Dom, ∃ T ∈ Dom, ∀ p ∈ Dom,
        rel p T ↔ ∃ x ∈ Dom, ∃ z ∈ Dom, p = pairOp x z ∧
          ∃ y ∈ Dom, rel (pairOp x y) R ∧ rel (pairOp y z) S := by rfl

/-- **Unordered Intersection Relation Set** (`main.tex:66, 71`):
$\exists \Pi \in \mathrm{Dom} \, \forall p \in \mathrm{Dom} :
p \in \Pi \iff \exists x, y \in \mathrm{Dom}, p = \{x, y\} \land
\exists z \in \mathrm{Dom}, z \in x \land z \in y$. -/
def UnorderedIntersectionAxiom {U : Type u} (Dom : Set U) (rel : U → U → Prop)
    (pairOp : U → U → U) : Prop :=
  ∃ PiSet ∈ Dom, ∀ p ∈ Dom,
    rel p PiSet ↔ ∃ x ∈ Dom, ∃ y ∈ Dom, p = pairOp x y ∧
      ∃ z ∈ Dom, rel z x ∧ rel z y

@[simp]
theorem unorderedIntersectionAxiom_iff {U : Type u} {Dom : Set U} {rel : U → U → Prop}
    {pairOp : U → U → U} :
    UnorderedIntersectionAxiom Dom rel pairOp ↔
      ∃ PiSet ∈ Dom, ∀ p ∈ Dom,
        rel p PiSet ↔ ∃ x ∈ Dom, ∃ y ∈ Dom, p = pairOp x y ∧
          ∃ z ∈ Dom, rel z x ∧ rel z y := by rfl

/-- Finite axiomatization $\mathsf{Fin.SF}$ of Stratified Comprehension (`main.tex:56–77`). -/
def FinSF {U : Type u} (Dom : Set U) (rel : U → U → Prop) (pairOp : U → U → U) : Prop :=
  (∀ a ∈ Dom, ∀ b ∈ Dom, IsRelPair Dom rel (pairOp a b) a b) ∧
  ComplementsAxiom Dom rel ∧
  PairingAxiom Dom rel ∧
  SetUnionAxiom Dom rel ∧
  UnorderedCompositionAxiom Dom rel pairOp ∧
  UnorderedIntersectionAxiom Dom rel pairOp

@[simp]
theorem finSF_iff {U : Type u} {Dom : Set U} {rel : U → U → Prop} {pairOp : U → U → U} :
    FinSF Dom rel pairOp ↔
      (∀ a ∈ Dom, ∀ b ∈ Dom, IsRelPair Dom rel (pairOp a b) a b) ∧
      ComplementsAxiom Dom rel ∧
      PairingAxiom Dom rel ∧
      SetUnionAxiom Dom rel ∧
      UnorderedCompositionAxiom Dom rel pairOp ∧
      UnorderedIntersectionAxiom Dom rel pairOp := by rfl

/-- Full **Extensionality** on `(Dom, rel)` (`main.tex:75, 90, 164`). -/
def ExtensionalityAxiom {U : Type u} (Dom : Set U) (rel : U → U → Prop) : Prop :=
  ∀ x ∈ Dom, ∀ y ∈ Dom, (∀ z ∈ Dom, rel z x ↔ rel z y) → x = y

@[simp]
theorem extensionalityAxiom_iff {U : Type u} {Dom : Set U} {rel : U → U → Prop} :
    ExtensionalityAxiom Dom rel ↔
      ∀ x ∈ Dom, ∀ y ∈ Dom, (∀ z ∈ Dom, rel z x ↔ rel z y) → x = y := by rfl

/-- Equivalence between `ExtensionalityAxiom Dom rel` and `Relation.IsExtensional` on the
subrelation `Subrel rel (· ∈ Dom)`. -/
theorem extensionalityAxiom_iff_isExtensional_subrel {U : Type u} {Dom : Set U}
    {rel : U → U → Prop} :
    ExtensionalityAxiom Dom rel ↔ Relation.IsExtensional (Subrel rel (· ∈ Dom)) := by
  constructor
  · intro h
    refine ⟨fun {a b} hab => Subtype.ext (h a.1 a.2 b.1 b.2 fun z hz => hab ⟨z, hz⟩)⟩
  · intro h x hx y hy hxy
    have heq : (⟨x, hx⟩ : {u : U // u ∈ Dom}) = ⟨y, hy⟩ :=
      h.extensional (fun z => hxy z.1 z.2)
    exact congrArg Subtype.val heq

/-- Full $\mathsf{NF}$ axioms (`main.tex:75, 90–103`): Extensionality + $\mathsf{Fin.SF}$. -/
def NFAxioms {U : Type u} (Dom : Set U) (rel : U → U → Prop) (pairOp : U → U → U) : Prop :=
  ExtensionalityAxiom Dom rel ∧ FinSF Dom rel pairOp

@[simp]
theorem nfAxioms_iff {U : Type u} {Dom : Set U} {rel : U → U → Prop} {pairOp : U → U → U} :
    NFAxioms Dom rel pairOp ↔ ExtensionalityAxiom Dom rel ∧ FinSF Dom rel pairOp := by rfl

/-- **Set-Extensionality** for $\mathsf{NFU}$ on set sort `SetSort ⊆ Dom`
(`main.tex:50, 130, 162, 169`). -/
def NFUSetExtensionalityAxiom {U : Type u} (Dom SetSort : Set U) (rel : U → U → Prop) : Prop :=
  ∀ x ∈ SetSort, ∀ y ∈ SetSort, (∀ z ∈ Dom, rel z x ↔ rel z y) → x = y

@[simp]
theorem nfuSetExtensionalityAxiom_iff {U : Type u} {Dom SetSort : Set U} {rel : U → U → Prop} :
    NFUSetExtensionalityAxiom Dom SetSort rel ↔
      ∀ x ∈ SetSort, ∀ y ∈ SetSort, (∀ z ∈ Dom, rel z x ↔ rel z y) → x = y := by rfl

/-- $\mathsf{NFU}$ axioms (`main.tex:50, 84, 130, 169`): `SetSort ⊆ Dom`, Set-Extensionality on
`SetSort`, and $\mathsf{Fin.SF}$ on `Dom`. -/
def NFUAxioms {U : Type u} (Dom SetSort : Set U) (rel : U → U → Prop) (pairOp : U → U → U) :
    Prop :=
  SetSort ⊆ Dom ∧ NFUSetExtensionalityAxiom Dom SetSort rel ∧ FinSF Dom rel pairOp

@[simp]
theorem nfuAxioms_iff {U : Type u} {Dom SetSort : Set U} {rel : U → U → Prop}
    {pairOp : U → U → U} :
    NFUAxioms Dom SetSort rel pairOp ↔
      SetSort ⊆ Dom ∧ NFUSetExtensionalityAxiom Dom SetSort rel ∧ FinSF Dom rel pairOp := by rfl

/-! ### Quine stratification and first-order $\mathsf{NFU}$ models (`main.tex:159–170`) -/

/-- Type level of a term in `Language.setTheory` (which has no function symbols) under free- and
bound-variable level assignments `fv : α → ℕ` and `bv : Fin n → ℕ`. -/
def termLevel {α : Type*} {n : ℕ} (fv : α → ℕ) (bv : Fin n → ℕ) :
    Language.setTheory.Term (α ⊕ Fin n) → ℕ
  | .var (.inl a) => fv a
  | .var (.inr i) => bv i
  | .func f _ => isEmptyElim f

@[simp]
theorem termLevel_var_inl {α : Type*} {n : ℕ} (fv : α → ℕ) (bv : Fin n → ℕ) (a : α) :
    termLevel fv bv (Term.var (Sum.inl a)) = fv a := by rfl

@[simp]
theorem termLevel_var_inr {α : Type*} {n : ℕ} (fv : α → ℕ) (bv : Fin n → ℕ) (i : Fin n) :
    termLevel fv bv (Term.var (Sum.inr i)) = bv i := by rfl

/-- Quine stratification (Quine 1937, Reference [4] of `main.tex:190`) for
`Language.setTheory.BoundedFormula`: in every atomic `t₁ = t₂`, `t₁` and `t₂` receive equal
levels; in every atomic `t₁ ∈ t₂`, `t₂` has level one higher than `t₁`. -/
def IsStratified {α : Type*} :
    ∀ {n : ℕ}, Language.setTheory.BoundedFormula α n → (α → ℕ) → (Fin n → ℕ) → Prop
  | _, .falsum, _, _ => True
  | _, .equal t₁ t₂, fv, bv => termLevel fv bv t₁ = termLevel fv bv t₂
  | _, .rel Language.setTheoryRel.mem ts, fv, bv =>
      termLevel fv bv (ts 1) = termLevel fv bv (ts 0) + 1
  | _, .imp φ ψ, fv, bv => IsStratified φ fv bv ∧ IsStratified ψ fv bv
  | _, .all φ, fv, bv => ∃ k : ℕ, IsStratified φ fv (Fin.snoc bv k)

@[simp]
theorem isStratified_falsum {α : Type*} {n : ℕ} (fv : α → ℕ) (bv : Fin n → ℕ) :
    IsStratified (⊥ : Language.setTheory.BoundedFormula α n) fv bv := trivial

@[simp]
theorem isStratified_equal {α : Type*} {n : ℕ}
    {t₁ t₂ : Language.setTheory.Term (α ⊕ Fin n)} {fv : α → ℕ} {bv : Fin n → ℕ} :
    IsStratified (t₁.bdEqual t₂) fv bv ↔ termLevel fv bv t₁ = termLevel fv bv t₂ := by rfl

theorem isStratified_rel_mem {α : Type*} {n : ℕ}
    {ts : Fin 2 → Language.setTheory.Term (α ⊕ Fin n)} {fv : α → ℕ} {bv : Fin n → ℕ} :
    IsStratified (BoundedFormula.rel Language.setTheoryRel.mem ts) fv bv ↔
      termLevel fv bv (ts 1) = termLevel fv bv (ts 0) + 1 := by rfl

@[simp]
theorem isStratified_memBF {M : Type u} {n : ℕ}
    {t₁ t₂ : Language.setTheory.Term (M ⊕ Fin n)} {fv : M → ℕ} {bv : Fin n → ℕ} :
    IsStratified (memBF t₁ t₂) fv bv ↔ termLevel fv bv t₂ = termLevel fv bv t₁ + 1 := by rfl

@[simp]
theorem isStratified_imp {α : Type*} {n : ℕ}
    {φ ψ : Language.setTheory.BoundedFormula α n} {fv : α → ℕ} {bv : Fin n → ℕ} :
    IsStratified (φ.imp ψ) fv bv ↔ IsStratified φ fv bv ∧ IsStratified ψ fv bv := by rfl

@[simp]
theorem isStratified_not {α : Type*} {n : ℕ}
    {φ : Language.setTheory.BoundedFormula α n} {fv : α → ℕ} {bv : Fin n → ℕ} :
    IsStratified φ.not fv bv ↔ IsStratified φ fv bv := by
  change (IsStratified φ fv bv ∧ True) ↔ IsStratified φ fv bv
  simp

@[simp]
theorem isStratified_sup {α : Type*} {n : ℕ}
    {φ ψ : Language.setTheory.BoundedFormula α n} {fv : α → ℕ} {bv : Fin n → ℕ} :
    IsStratified (φ ⊔ ψ) fv bv ↔ IsStratified φ fv bv ∧ IsStratified ψ fv bv := by
  change ((IsStratified φ fv bv ∧ True) ∧ IsStratified ψ fv bv) ↔ _
  simp

@[simp]
theorem isStratified_inf {α : Type*} {n : ℕ}
    {φ ψ : Language.setTheory.BoundedFormula α n} {fv : α → ℕ} {bv : Fin n → ℕ} :
    IsStratified (φ ⊓ ψ) fv bv ↔ IsStratified φ fv bv ∧ IsStratified ψ fv bv := by
  change ((IsStratified φ fv bv ∧ (IsStratified ψ fv bv ∧ True)) ∧ True) ↔ _
  simp

@[simp]
theorem isStratified_iff {α : Type*} {n : ℕ}
    {φ ψ : Language.setTheory.BoundedFormula α n} {fv : α → ℕ} {bv : Fin n → ℕ} :
    IsStratified (φ.iff ψ) fv bv ↔ IsStratified φ fv bv ∧ IsStratified ψ fv bv := by
  simp only [BoundedFormula.iff, isStratified_inf, isStratified_imp]
  tauto

@[simp]
theorem isStratified_all {α : Type*} {n : ℕ}
    {φ : Language.setTheory.BoundedFormula α (n + 1)} {fv : α → ℕ} {bv : Fin n → ℕ} :
    IsStratified φ.all fv bv ↔ ∃ k : ℕ, IsStratified φ fv (Fin.snoc bv k) := by rfl

@[simp]
theorem isStratified_ex {α : Type*} {n : ℕ}
    {φ : Language.setTheory.BoundedFormula α (n + 1)} {fv : α → ℕ} {bv : Fin n → ℕ} :
    IsStratified φ.ex fv bv ↔ ∃ k : ℕ, IsStratified φ fv (Fin.snoc bv k) := by
  simp [BoundedFormula.ex]

@[simp]
theorem termLevel_liftTerm {M : Type u} {n : ℕ}
    (t : Language.setTheory.Term (M ⊕ Fin n)) (fv : M → ℕ) (bv : Fin n → ℕ) (k : ℕ) :
    termLevel fv (Fin.snoc bv k) (liftTerm t) = termLevel fv bv t := by
  cases t with
  | var x =>
    cases x with
    | inl m => rfl
    | inr i => simp [liftTerm]
  | func f _ => exact isEmptyElim f

@[simp]
theorem isStratified_eqPairBF {M : Type u} {n : ℕ}
    {p a b : Language.setTheory.Term (M ⊕ Fin n)} {fv : M → ℕ} {bv : Fin n → ℕ} :
    IsStratified (eqPairBF p a b) fv bv ↔
      termLevel fv bv p = termLevel fv bv a + 1 ∧ termLevel fv bv a = termLevel fv bv b := by
  simp only [eqPairBF, isStratified_all, isStratified_iff, isStratified_memBF, isStratified_sup,
    isStratified_equal, termLevel_liftTerm, termLevel_var_inr, Fin.snoc_last]
  constructor
  · rintro ⟨k, hp, ha, hb⟩
    omega
  · rintro ⟨hp, hab⟩
    exact ⟨termLevel fv bv a, hp, rfl, hab⟩

@[simp]
theorem isStratified_eqSingBF {M : Type u} {n : ℕ}
    {p a : Language.setTheory.Term (M ⊕ Fin n)} {fv : M → ℕ} {bv : Fin n → ℕ} :
    IsStratified (eqSingBF p a) fv bv ↔ termLevel fv bv p = termLevel fv bv a + 1 := by
  simp only [eqSingBF, isStratified_all, isStratified_iff, isStratified_memBF,
    isStratified_equal, termLevel_liftTerm, termLevel_var_inr, Fin.snoc_last]
  constructor
  · rintro ⟨k, hp, rfl⟩
    exact hp
  · intro hp
    exact ⟨termLevel fv bv a, hp, rfl⟩

/-- The set predicate `Set = {y : y = ∅ ∨ ∃ x, x ∈ y}` in $\mathsf{NFU}$ (`main.tex:162`). -/
def IsNFUSet {U : Type u} [Language.setTheory.Structure U] (emptySet y : U) : Prop :=
  y = emptySet ∨ ∃ z : U, memM z y

theorem isNFUSet_def {U : Type u} [Language.setTheory.Structure U] (emptySet y : U) :
    IsNFUSet emptySet y = (y = emptySet ∨ ∃ z : U, memM z y) := by rfl

@[simp]
theorem isNFUSet_iff {U : Type u} [Language.setTheory.Structure U] {emptySet y : U} :
    IsNFUSet emptySet y ↔ y = emptySet ∨ ∃ z : U, memM z y := by rfl

/-- First-order model of $\mathsf{NFU}$ (`main.tex:159–170`): designated empty set `emptySet`,
Set-Extensionality on `IsNFUSet emptySet`, and Quine Stratified Comprehension for every
stratified `Language.setTheory.BoundedFormula U 1`. -/
def IsNFUModel (U : Type u) [Language.setTheory.Structure U] (emptySet : U) : Prop :=
  (∀ z : U, ¬ memM z emptySet) ∧
  (∀ a b : U, IsNFUSet emptySet a → IsNFUSet emptySet b →
    (∀ z : U, memM z a ↔ memM z b) → a = b) ∧
  (∀ (φ : Language.setTheory.BoundedFormula U 1) (fv : U → ℕ) (bv : Fin 1 → ℕ),
    IsStratified φ fv bv →
    ∃ s : U, IsNFUSet emptySet s ∧ ∀ z : U, memM z s ↔ φ.Realize id ![z])

theorem isNFUModel_def (U : Type u) [Language.setTheory.Structure U] (emptySet : U) :
    IsNFUModel U emptySet =
      ((∀ z : U, ¬ memM z emptySet) ∧
      (∀ a b : U, IsNFUSet emptySet a → IsNFUSet emptySet b →
        (∀ z : U, memM z a ↔ memM z b) → a = b) ∧
      (∀ (φ : Language.setTheory.BoundedFormula U 1) (fv : U → ℕ) (bv : Fin 1 → ℕ),
        IsStratified φ fv bv →
        ∃ s : U, IsNFUSet emptySet s ∧ ∀ z : U, memM z s ↔ φ.Realize id ![z])) := by rfl

end Papers.arxiv_2107_11888
