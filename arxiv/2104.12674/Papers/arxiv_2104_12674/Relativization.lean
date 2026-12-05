module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence C. Paulson, "The Relative
   Consistency of the Axiom of Choice Mechanized Using Isabelle/ZF", arXiv:2104.12674,
   https://arxiv.org/abs/2104.12674, DOI: https://doi.org/10.1112/S1461157000000449. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.CumulativeHierarchy.RelativeHierarchy
public import PaperLib.SetTheory.FineStructureDeterminacy.RelDefinableCode
public import PaperLib.SetTheory.InnerModel.Basic

/-!
# Relativization Primitives and ZF Axiom Contexts (`arxiv-2104.12674`, §3.1–§3.4)

This module formalizes the relational set-theoretic language, relativized ZF axioms, and
`IsMTrivial` / `IsMBasic` axiom contexts relative to an arbitrary class `M : ZFClass.{u}`,
corresponding to Sections 3.1–3.4 of Paulson (*"The Relative Consistency of the Axiom of Choice
Mechanized Using Isabelle/ZF"*, `arXiv:2104.12674`). Elementary absoluteness and closure lemmas
(`§3.5–§3.7`) appear in `AbsolutenessBasics`.

## Main declarations

* Set-level operators on `ZFSet.{u}`: `zfSucc`, `isLimitOrd`, `isSuccOrd`, `zfInl`, `zfInr`,
  `zfSum`, `zfImage`, `zfConverse`, `zfPreImage`, `zfDomain`, `zfRange`, `zfField`, `zfRestrict`,
  `zfCompRel`, `zfMemrel`, `zfApply`, `zfRelation`, `zfFunction`.
* Relativized predicates on `M : ZFClass.{u}`: `isEmpty`, `isSubset`, `isUpair`, `isPair`,
  `isUnion`, `isBigUnion`, `isInter`, `isBigInter`, `isDiff`, `isCartProd`, `isImage`,
  `isConverse`, `isPreImage`, `isDomain`, `isRange`, `isField`, `isRestriction`,
  `isComposition`, `isPowerset`, `isSuccessor`, `isNumber1`, `isInl`, `isInr`, `isSum`,
  `isMemrel`, `isFunApply`, `isRelation`, `isFunction`, `isTypedFunction`, `isTransitiveSet`,
  `isOrdinal`, `isLimitOrdinal`, `isSuccessorOrdinal`, `isOmega`, `isFiniteOrdinal`,
  `isOrdIsoMap`, `isRtranClosureMem`.
* Relativized ZF axioms & contexts: `ExtensionalityAx`, `SeparationAx`, `UpairAx`, `UnionAx`,
  `PowerAx`, `FoundationAx`, `Univalent`, `ReplacementAx`, `StrongReplacementAx`, `IsMTrivial`,
  `IsMBasic`, bridges to `RelativeHierarchy` axioms, and `foundation_holds`.

## Source correspondence

* Section 3 (`sec:basics`): relational predicates (§3.1–§3.2), ZF axioms (§3.3), and
  `IsMTrivial` / `IsMBasic` locale specifications (§3.4–§3.6).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_12674

open ZFSet

universe u

/-! ### 1. Set-theoretic term operations on `ZFSet` -/

section SetOps

/-- Ordinal successor `a ∪ {a}` on `ZFSet.{u}`. -/
def zfSucc (a : ZFSet.{u}) : ZFSet.{u} :=
  insert a a

theorem zfSucc_def (a : ZFSet.{u}) : zfSucc a = insert a a := rfl

@[simp] theorem mem_zfSucc_iff {a z : ZFSet.{u}} : z ∈ zfSucc a ↔ z = a ∨ z ∈ a :=
  ZFSet.mem_insert_iff

theorem zfSucc_zfNat (n : ℕ) : zfSucc (zfNat.{u} n) = zfNat.{u} (n + 1) :=
  (zfNat_succ n).symm

/-- Predicate asserting that `a : ZFSet.{u}` is a nonzero limit ordinal. -/
def isLimitOrd (a : ZFSet.{u}) : Prop :=
  a.IsOrdinal ∧ a ≠ ∅ ∧ ∀ x ∈ a, zfSucc x ∈ a

theorem isLimitOrd_def (a : ZFSet.{u}) :
    isLimitOrd a = (a.IsOrdinal ∧ a ≠ ∅ ∧ ∀ x ∈ a, zfSucc x ∈ a) := rfl

/-- Characterization of `isLimitOrd` via `Ordinal.IsSuccLimit` of the rank. -/
theorem isLimitOrd_iff_isSuccLimit {a : ZFSet.{u}} :
    isLimitOrd a ↔ a.IsOrdinal ∧ Order.IsSuccLimit a.rank := by
  constructor
  · rintro ⟨ha, hne, hsucc⟩
    refine ⟨ha, ?_⟩
    rw [Ordinal.isSuccLimit_iff, Order.isSuccPrelimit_iff_forall_lt_nonempty_Ioo]
    refine ⟨fun hr ↦ hne ?_, fun b hb ↦ ?_⟩
    · rw [← ha.toZFSet_rank_eq, hr, Ordinal.toZFSet_zero]
    · refine ⟨b + 1, Order.lt_add_one_iff.mpr le_rfl, ?_⟩
      have hbmem : b.toZFSet ∈ a := by
        rw [← ha.toZFSet_rank_eq]
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hb
      have hs := hsucc b.toZFSet hbmem
      rw [zfSucc, ← Ordinal.toZFSet_add_one, ← ha.toZFSet_rank_eq,
        Ordinal.toZFSet_mem_toZFSet_iff] at hs
      exact hs
  · rintro ⟨ha, hlim⟩
    refine ⟨ha, fun h0 ↦ hlim.ne_bot (h0 ▸ ZFSet.rank_empty), fun x hx ↦ ?_⟩
    have hxord := ha.mem hx
    have hlt : x.rank < a.rank := ZFSet.rank_lt_of_mem hx
    rw [← hxord.toZFSet_rank_eq, ← ha.toZFSet_rank_eq, zfSucc, ← Ordinal.toZFSet_add_one,
      Ordinal.toZFSet_mem_toZFSet_iff]
    exact hlim.succ_lt hlt

/-- Predicate asserting that `a : ZFSet.{u}` is a successor ordinal. -/
def isSuccOrd (a : ZFSet.{u}) : Prop :=
  a.IsOrdinal ∧ a ≠ ∅ ∧ ¬ isLimitOrd a

theorem isSuccOrd_def (a : ZFSet.{u}) :
    isSuccOrd a = (a.IsOrdinal ∧ a ≠ ∅ ∧ ¬ isLimitOrd a) := rfl

theorem isSuccOrd_iff_exists_succ {a : ZFSet.{u}} :
    isSuccOrd a ↔ a.IsOrdinal ∧ ∃ b : ZFSet.{u}, b.IsOrdinal ∧ a = zfSucc b := by
  constructor
  · rintro ⟨ha, hne, hnlim⟩
    refine ⟨ha, ?_⟩
    have hnotlim : ¬ Order.IsSuccLimit a.rank :=
      fun h ↦ hnlim (isLimitOrd_iff_isSuccLimit.mpr ⟨ha, h⟩)
    have hrne : a.rank ≠ 0 := fun h0 ↦ hne (by rw [← ha.toZFSet_rank_eq, h0, Ordinal.toZFSet_zero])
    rcases Ordinal.zero_or_succ_or_isSuccLimit a.rank with h0 | ⟨b, hb⟩ | hlim
    · exact (hrne h0).elim
    · refine ⟨b.toZFSet, ZFSet.isOrdinal_toZFSet b, ?_⟩
      rw [← ha.toZFSet_rank_eq, ← hb, Order.succ_eq_add_one, Ordinal.toZFSet_add_one, zfSucc]
    · exact (hnotlim hlim).elim
  · rintro ⟨ha, b, _, rfl⟩
    refine ⟨ha, fun h0 ↦ ZFSet.notMem_empty b (h0 ▸ ZFSet.mem_insert b b), ?_⟩
    intro hlim
    have hmem := hlim.2.2 b (ZFSet.mem_insert b b)
    exact ZFSet.mem_irrefl (zfSucc b) hmem

/-- Left disjoint-sum tag `⟨∅, a⟩`. -/
def zfInl (a : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pair ∅ a

theorem zfInl_def (a : ZFSet.{u}) : zfInl a = ZFSet.pair ∅ a := rfl

/-- Right disjoint-sum tag `⟨{∅}, b⟩`. -/
def zfInr (b : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pair {∅} b

theorem zfInr_def (b : ZFSet.{u}) : zfInr b = ZFSet.pair {∅} b := rfl

@[simp] theorem zfInl_inj {a a' : ZFSet.{u}} : zfInl a = zfInl a' ↔ a = a' := by
  simp [zfInl]

@[simp] theorem zfInr_inj {b b' : ZFSet.{u}} : zfInr b = zfInr b' ↔ b = b' := by
  simp [zfInr]

theorem zfInl_ne_zfInr (a b : ZFSet.{u}) : zfInl a ≠ zfInr b := by
  intro h
  have h0 : (∅ : ZFSet.{u}) = {∅} := (ZFSet.pair_inj.mp h).1
  have hmem : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
  rw [← h0] at hmem
  exact ZFSet.notMem_empty ∅ hmem

/-- Disjoint sum `A + B = {Inl a | a ∈ A} ∪ {Inr b | b ∈ B}`. -/
noncomputable def zfSum (A B : ZFSet.{u}) : ZFSet.{u} :=
  (ZFSet.range fun x : A ↦ zfInl x.1) ∪ (ZFSet.range fun y : B ↦ zfInr y.1)

@[simp] theorem mem_zfSum_iff {A B z : ZFSet.{u}} :
    z ∈ zfSum A B ↔ (∃ a ∈ A, z = zfInl a) ∨ (∃ b ∈ B, z = zfInr b) := by
  simp [zfSum, eq_comm]

/-- Relational image `r `` A = {y | ∃ x ∈ A, ⟨x, y⟩ ∈ r}`. -/
def zfImage (r A : ZFSet.{u}) : ZFSet.{u} :=
  (⋃₀ (⋃₀ r)).sep fun y ↦ ∃ x ∈ A, ZFSet.pair x y ∈ r

theorem mem_sUnion_sUnion_of_pair_mem {r x y : ZFSet.{u}} (h : ZFSet.pair x y ∈ r) :
    x ∈ ⋃₀ (⋃₀ r) ∧ y ∈ ⋃₀ (⋃₀ r) := by
  refine ⟨ZFSet.mem_sUnion.mpr ⟨{x, y}, ZFSet.mem_sUnion.mpr ⟨ZFSet.pair x y, h, ?_⟩, ?_⟩,
    ZFSet.mem_sUnion.mpr ⟨{x, y}, ZFSet.mem_sUnion.mpr ⟨ZFSet.pair x y, h, ?_⟩, ?_⟩⟩
  all_goals simp [ZFSet.pair]

@[simp] theorem mem_zfImage_iff {r A y : ZFSet.{u}} :
    y ∈ zfImage r A ↔ ∃ x ∈ A, ZFSet.pair x y ∈ r := by
  rw [zfImage, ZFSet.mem_sep]
  exact ⟨fun h ↦ h.2, fun ⟨x, hx, hxy⟩ ↦ ⟨(mem_sUnion_sUnion_of_pair_mem hxy).2, x, hx, hxy⟩⟩

/-- Converse relation `converse r = {⟨y, x⟩ | ⟨x, y⟩ ∈ r}`. -/
def zfConverse (r : ZFSet.{u}) : ZFSet.{u} :=
  ((⋃₀ (⋃₀ r)).prod (⋃₀ (⋃₀ r))).sep fun p ↦ ∃ x y, p = ZFSet.pair y x ∧ ZFSet.pair x y ∈ r

theorem mem_zfConverse_iff {r p : ZFSet.{u}} :
    p ∈ zfConverse r ↔ ∃ x y, p = ZFSet.pair y x ∧ ZFSet.pair x y ∈ r := by
  rw [zfConverse, ZFSet.mem_sep]
  refine ⟨fun h ↦ h.2, fun ⟨x, y, hp, hxy⟩ ↦ ⟨?_, x, y, hp, hxy⟩⟩
  have ⟨hx, hy⟩ := mem_sUnion_sUnion_of_pair_mem hxy
  exact hp ▸ ZFSet.pair_mem_prod.mpr ⟨hy, hx⟩

@[simp] theorem pair_mem_zfConverse_iff {r x y : ZFSet.{u}} :
    ZFSet.pair y x ∈ zfConverse r ↔ ZFSet.pair x y ∈ r := by
  rw [mem_zfConverse_iff]
  refine ⟨fun ⟨x', y', h, hr⟩ ↦ ?_, fun h ↦ ⟨x, y, rfl, h⟩⟩
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp h
  exact hr

/-- Relational preimage `r -`` A = {x | ∃ y ∈ A, ⟨x, y⟩ ∈ r}`. -/
def zfPreImage (r A : ZFSet.{u}) : ZFSet.{u} :=
  zfImage (zfConverse r) A

@[simp] theorem mem_zfPreImage_iff {r A x : ZFSet.{u}} :
    x ∈ zfPreImage r A ↔ ∃ y ∈ A, ZFSet.pair x y ∈ r := by
  simp [zfPreImage, mem_zfConverse_iff]

/-- Domain of a relation `domain r = {x | ∃ y, ⟨x, y⟩ ∈ r}`. -/
def zfDomain (r : ZFSet.{u}) : ZFSet.{u} :=
  (⋃₀ (⋃₀ r)).sep fun x ↦ ∃ y, ZFSet.pair x y ∈ r

@[simp] theorem mem_zfDomain_iff {r x : ZFSet.{u}} :
    x ∈ zfDomain r ↔ ∃ y, ZFSet.pair x y ∈ r := by
  rw [zfDomain, ZFSet.mem_sep]
  exact ⟨fun h ↦ h.2, fun ⟨y, hxy⟩ ↦ ⟨(mem_sUnion_sUnion_of_pair_mem hxy).1, y, hxy⟩⟩

/-- Range of a relation `range r = {y | ∃ x, ⟨x, y⟩ ∈ r}`. -/
def zfRange (r : ZFSet.{u}) : ZFSet.{u} :=
  (⋃₀ (⋃₀ r)).sep fun y ↦ ∃ x, ZFSet.pair x y ∈ r

@[simp] theorem mem_zfRange_iff {r y : ZFSet.{u}} :
    y ∈ zfRange r ↔ ∃ x, ZFSet.pair x y ∈ r := by
  rw [zfRange, ZFSet.mem_sep]
  exact ⟨fun h ↦ h.2, fun ⟨x, hxy⟩ ↦ ⟨(mem_sUnion_sUnion_of_pair_mem hxy).2, x, hxy⟩⟩

/-- Field of a relation `field r = domain r ∪ range r`. -/
def zfField (r : ZFSet.{u}) : ZFSet.{u} :=
  zfDomain r ∪ zfRange r

theorem zfField_def (r : ZFSet.{u}) : zfField r = zfDomain r ∪ zfRange r := rfl

@[simp] theorem mem_zfField_iff {r x : ZFSet.{u}} :
    x ∈ zfField r ↔ (∃ y, ZFSet.pair x y ∈ r) ∨ (∃ y, ZFSet.pair y x ∈ r) := by
  simp [zfField]

/-- Restriction of a relation `restrict r A = {⟨x, y⟩ ∈ r | x ∈ A}`. -/
def zfRestrict (r A : ZFSet.{u}) : ZFSet.{u} :=
  r.sep fun p ↦ ∃ x ∈ A, ∃ y, p = ZFSet.pair x y

theorem mem_zfRestrict_iff {r A p : ZFSet.{u}} :
    p ∈ zfRestrict r A ↔ p ∈ r ∧ ∃ x ∈ A, ∃ y, p = ZFSet.pair x y :=
  ZFSet.mem_sep

@[simp] theorem pair_mem_zfRestrict_iff {r A x y : ZFSet.{u}} :
    ZFSet.pair x y ∈ zfRestrict r A ↔ x ∈ A ∧ ZFSet.pair x y ∈ r := by
  rw [mem_zfRestrict_iff]
  refine ⟨fun ⟨hr, x', hx', y', hp⟩ ↦ ?_, fun ⟨hx, hr⟩ ↦ ⟨hr, x, hx, y, rfl⟩⟩
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hp
  exact ⟨hx', hr⟩

/-- Relational composition `r O s = {⟨x, z⟩ | ∃ y, ⟨x, y⟩ ∈ s ∧ ⟨y, z⟩ ∈ r}`. -/
def zfCompRel (r s : ZFSet.{u}) : ZFSet.{u} :=
  ((zfDomain s).prod (zfRange r)).sep fun p ↦
    ∃ x y z, p = ZFSet.pair x z ∧ ZFSet.pair x y ∈ s ∧ ZFSet.pair y z ∈ r

theorem mem_zfCompRel_iff {r s p : ZFSet.{u}} :
    p ∈ zfCompRel r s ↔
      ∃ x y z, p = ZFSet.pair x z ∧ ZFSet.pair x y ∈ s ∧ ZFSet.pair y z ∈ r := by
  rw [zfCompRel, ZFSet.mem_sep]
  refine ⟨fun h ↦ h.2, fun ⟨x, y, z, hp, hxy, hyz⟩ ↦ ⟨?_, x, y, z, hp, hxy, hyz⟩⟩
  exact hp ▸ ZFSet.pair_mem_prod.mpr
    ⟨mem_zfDomain_iff.mpr ⟨y, hxy⟩, mem_zfRange_iff.mpr ⟨y, hyz⟩⟩

@[simp] theorem pair_mem_zfCompRel_iff {r s x z : ZFSet.{u}} :
    ZFSet.pair x z ∈ zfCompRel r s ↔ ∃ y, ZFSet.pair x y ∈ s ∧ ZFSet.pair y z ∈ r := by
  rw [mem_zfCompRel_iff]
  refine ⟨fun ⟨x', y, z', h, h1, h2⟩ ↦ ?_, fun ⟨y, h1, h2⟩ ↦ ⟨x, y, z, rfl, h1, h2⟩⟩
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp h
  exact ⟨y, h1, h2⟩

/-- Membership relation `Memrel A = {⟨x, y⟩ ∈ A × A | x ∈ y}`. -/
def zfMemrel (A : ZFSet.{u}) : ZFSet.{u} :=
  (A.prod A).sep fun p ↦ ∃ x y, p = ZFSet.pair x y ∧ x ∈ y

theorem mem_zfMemrel_iff {A p : ZFSet.{u}} :
    p ∈ zfMemrel A ↔ ∃ x ∈ A, ∃ y ∈ A, p = ZFSet.pair x y ∧ x ∈ y := by
  rw [zfMemrel, ZFSet.mem_sep, ZFSet.mem_prod]
  refine ⟨fun ⟨⟨a, ha, b, hb, hp⟩, x, y, hp', hxy⟩ ↦ ?_,
    fun ⟨x, hx, y, hy, hp, hxy⟩ ↦ ⟨⟨x, hx, y, hy, hp⟩, x, y, hp, hxy⟩⟩
  obtain rfl : a = x := (ZFSet.pair_inj.mp (hp.symm.trans hp')).1
  obtain rfl : b = y := (ZFSet.pair_inj.mp (hp.symm.trans hp')).2
  exact ⟨a, ha, b, hb, hp, hxy⟩

@[simp] theorem pair_mem_zfMemrel_iff {A x y : ZFSet.{u}} :
    ZFSet.pair x y ∈ zfMemrel A ↔ x ∈ A ∧ y ∈ A ∧ x ∈ y := by
  rw [mem_zfMemrel_iff]
  refine ⟨fun ⟨x', hx', y', hy', hp, hxy⟩ ↦ ?_, fun ⟨hx, hy, hxy⟩ ↦ ⟨x, hx, y, hy, rfl, hxy⟩⟩
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hp
  exact ⟨hx', hy', hxy⟩

/-- Isabelle/ZF totalized function application `f ` x = ⋃ (f `` {x})`. -/
def zfApply (f x : ZFSet.{u}) : ZFSet.{u} :=
  ⋃₀ (zfImage f {x})

theorem zfApply_def (f x : ZFSet.{u}) : zfApply f x = ⋃₀ (zfImage f {x}) := rfl

theorem mem_zfApply_iff {f x z : ZFSet.{u}} :
    z ∈ zfApply f x ↔ ∃ y, ZFSet.pair x y ∈ f ∧ z ∈ y := by
  simp [zfApply, mem_zfImage_iff]

/-- Single-valued function application evaluates to the unique paired value. -/
theorem zfApply_eq_of_pair_mem {f x y : ZFSet.{u}} (hf : ZFSet.pair x y ∈ f)
    (huniq : ∀ y', ZFSet.pair x y' ∈ f → y' = y) : zfApply f x = y := by
  ext z
  rw [mem_zfApply_iff]
  exact ⟨fun ⟨y', hy', hzy'⟩ ↦ huniq y' hy' ▸ hzy', fun hzy ↦ ⟨y, hf, hzy⟩⟩

/-- When `f` maps `A` into `B` (`ZFSet.IsFunc A B f`) and `a ∈ A`, `zfApply f a ∈ B` and
`pair a (zfApply f a) ∈ f`. -/
theorem pair_zfApply_mem_of_isFunc {A B f a : ZFSet.{u}} (hf : ZFSet.IsFunc A B f) (ha : a ∈ A) :
    ZFSet.pair a (zfApply f a) ∈ f ∧ zfApply f a ∈ B := by
  obtain ⟨b, hpb, hub⟩ := hf.2 a ha
  have heq : zfApply f a = b := zfApply_eq_of_pair_mem hpb fun y' hy' ↦ hub y' hy'
  rw [heq]
  exact ⟨hpb, (ZFSet.pair_mem_prod.mp (hf.1 hpb)).2⟩

@[simp] theorem zfApply_mkFn {A : ZFSet.{u}} {g : ZFSet.{u} → ZFSet.{u}} {a : ZFSet.{u}}
    (ha : a ∈ A) : zfApply (ZFSet.mkFn A g) a = g a :=
  zfApply_eq_of_pair_mem (ZFSet.pair_mem_mkFn_iff.mpr ⟨ha, rfl⟩) fun _ h ↦
    (ZFSet.pair_mem_mkFn_iff.mp h).2

/-- A set `r` is a set of Kuratowski pairs (`relation(r)`). -/
def zfRelation (r : ZFSet.{u}) : Prop :=
  ∀ p ∈ r, ∃ x y, p = ZFSet.pair x y

/-- A set `f` is single-valued on first coordinates (`function(f)`). -/
def zfFunction (f : ZFSet.{u}) : Prop :=
  ∀ x y₁ y₂, ZFSet.pair x y₁ ∈ f → ZFSet.pair x y₂ ∈ f → y₁ = y₂

theorem zfFunction_of_isFunc {A B f : ZFSet.{u}} (hf : ZFSet.IsFunc A B f) : zfFunction f := by
  intro x y₁ y₂ h1 h2
  have hx : x ∈ A := (ZFSet.pair_mem_prod.mp (hf.1 h1)).1
  exact (hf.2 x hx).unique h1 h2

end SetOps

/-! ### 2. Relativized predicates and ZF axioms on `M : ZFClass.{u}` -/

section RelPreds

variable (M : ZFClass.{u})

/-- `empty(M, z)`: `z` has no elements in `M`. -/
def isEmpty (z : ZFSet.{u}) : Prop :=
  ∀ x ∈ M, x ∉ z

/-- `subset(M, A, B)`: every element of `A` in `M` belongs to `B`. -/
def isSubset (A B : ZFSet.{u}) : Prop :=
  ∀ x ∈ M, x ∈ A → x ∈ B

/-- `upair(M, a, b, z)`: `z` is the unordered pair `{a, b}` relative to `M`. -/
def isUpair (a b z : ZFSet.{u}) : Prop :=
  a ∈ z ∧ b ∈ z ∧ ∀ x ∈ M, x ∈ z → x = a ∨ x = b

/-- `pair(M, a, b, z)`: `z` is the Kuratowski pair `⟨a, b⟩` relative to `M`. -/
def isPair (a b z : ZFSet.{u}) : Prop :=
  ∃ x ∈ M, isUpair M a a x ∧ ∃ y ∈ M, isUpair M a b y ∧ isUpair M x y z

/-- `union(M, a, b, z)`: `z` is the binary union `a ∪ b` relative to `M`. -/
def isUnion (a b z : ZFSet.{u}) : Prop :=
  ∀ x ∈ M, x ∈ z ↔ x ∈ a ∨ x ∈ b

/-- `big_union(M, A, z)`: `z` is `⋃ A` relative to `M`. -/
def isBigUnion (A z : ZFSet.{u}) : Prop :=
  ∀ x ∈ M, x ∈ z ↔ ∃ y ∈ M, y ∈ A ∧ x ∈ y

/-- `inter(M, a, b, z)`: `z` is `a ∩ b` relative to `M`. -/
def isInter (a b z : ZFSet.{u}) : Prop :=
  ∀ x ∈ M, x ∈ z ↔ x ∈ a ∧ x ∈ b

/-- `big_inter(M, A, z)`: `z` is `⋂ A` relative to `M` (totalized to `∅` when `A` has no member
in `M`). -/
def isBigInter (A z : ZFSet.{u}) : Prop :=
  ∀ x ∈ M, x ∈ z ↔ (∃ y ∈ M, y ∈ A) ∧ ∀ y ∈ M, y ∈ A → x ∈ y

theorem isBigInter_def (A z : ZFSet.{u}) :
    isBigInter M A z = ∀ x ∈ M, x ∈ z ↔ (∃ y ∈ M, y ∈ A) ∧ ∀ y ∈ M, y ∈ A → x ∈ y := rfl

/-- `diff(M, a, b, z)`: `z` is `a \ b` relative to `M`. -/
def isDiff (a b z : ZFSet.{u}) : Prop :=
  ∀ x ∈ M, x ∈ z ↔ x ∈ a ∧ x ∉ b

/-- `cartprod(M, A, B, z)`: `z` is `A × B` relative to `M`. -/
def isCartProd (A B z : ZFSet.{u}) : Prop :=
  ∀ u ∈ M, u ∈ z ↔ ∃ x ∈ M, x ∈ A ∧ ∃ y ∈ M, y ∈ B ∧ isPair M x y u

/-- `image(M, r, A, z)`: `z` is `r `` A` relative to `M`. -/
def isImage (r A z : ZFSet.{u}) : Prop :=
  ∀ y ∈ M, y ∈ z ↔ ∃ p ∈ M, p ∈ r ∧ ∃ x ∈ M, x ∈ A ∧ isPair M x y p

/-- `converse(M, r, z)`: `z` is `converse(r)` relative to `M`. -/
def isConverse (r z : ZFSet.{u}) : Prop :=
  ∀ z' ∈ M, z' ∈ z ↔ ∃ p ∈ M, p ∈ r ∧ ∃ x ∈ M, ∃ y ∈ M, isPair M x y p ∧ isPair M y x z'

/-- `pre_image(M, r, A, z)`: `z` is `r -`` A` relative to `M`. -/
def isPreImage (r A z : ZFSet.{u}) : Prop :=
  ∀ x ∈ M, x ∈ z ↔ ∃ p ∈ M, p ∈ r ∧ ∃ y ∈ M, y ∈ A ∧ isPair M x y p

/-- `is_domain(M, r, z)`: `z` is `domain(r)` relative to `M`. -/
def isDomain (r z : ZFSet.{u}) : Prop :=
  ∀ x ∈ M, x ∈ z ↔ ∃ w ∈ M, w ∈ r ∧ ∃ y ∈ M, isPair M x y w

/-- `is_range(M, r, z)`: `z` is `range(r)` relative to `M`. -/
def isRange (r z : ZFSet.{u}) : Prop :=
  ∀ y ∈ M, y ∈ z ↔ ∃ w ∈ M, w ∈ r ∧ ∃ x ∈ M, isPair M x y w

/-- `is_field(M, r, z)`: `z` is `field(r) = domain(r) ∪ range(r)` relative to `M`. -/
def isField (r z : ZFSet.{u}) : Prop :=
  ∃ d ∈ M, ∃ rng ∈ M, isDomain M r d ∧ isRange M r rng ∧ isUnion M d rng z

/-- `restriction(M, r, A, z)`: `z` is `r ↾ A` relative to `M`. -/
def isRestriction (r A z : ZFSet.{u}) : Prop :=
  ∀ p ∈ M, p ∈ z ↔ p ∈ r ∧ ∃ x ∈ M, x ∈ A ∧ ∃ y ∈ M, isPair M x y p

/-- `composition(M, r, s, z)`: `z` is `r O s` relative to `M`. -/
def isComposition (r s z : ZFSet.{u}) : Prop :=
  ∀ xz ∈ M, xz ∈ z ↔
    ∃ x ∈ M, ∃ y ∈ M, ∃ z' ∈ M, ∃ xy ∈ M, ∃ yz ∈ M,
      isPair M x z' xz ∧ isPair M x y xy ∧ isPair M y z' yz ∧ xy ∈ s ∧ yz ∈ r

/-- `powerset(M, A, z)`: `z` is `{x ∈ M | x ⊆ A}` relative to `M`. -/
def isPowerset (A z : ZFSet.{u}) : Prop :=
  ∀ x ∈ M, x ∈ z ↔ isSubset M x A

/-- `successor(M, a, z)`: `z` is `a ∪ {a}` relative to `M`. -/
def isSuccessor (a z : ZFSet.{u}) : Prop :=
  ∃ sa ∈ M, isUpair M a a sa ∧ isUnion M a sa z

/-- `number1(M, z)`: `z` represents `1 = succ 0` relative to `M`. -/
def isNumber1 (z : ZFSet.{u}) : Prop :=
  ∃ e ∈ M, isEmpty M e ∧ isSuccessor M e z

/-- `is_Inl(M, a, z)`: `z` represents `Inl(a) = ⟨0, a⟩` relative to `M`. -/
def isInl (a z : ZFSet.{u}) : Prop :=
  ∃ e ∈ M, isEmpty M e ∧ isPair M e a z

/-- `is_Inr(M, b, z)`: `z` represents `Inr(b) = ⟨1, b⟩` relative to `M`. -/
def isInr (b z : ZFSet.{u}) : Prop :=
  ∃ o ∈ M, isNumber1 M o ∧ isPair M o b z

/-- `is_sum(M, A, B, Z)`: `Z` is the disjoint union `A + B` relative to `M`. -/
def isSum (A B Z : ZFSet.{u}) : Prop :=
  ∀ z ∈ M, z ∈ Z ↔ (∃ a ∈ M, a ∈ A ∧ isInl M a z) ∨ (∃ b ∈ M, b ∈ B ∧ isInr M b z)

/-- `membership(M, A, z)`: `z` is `Memrel(A)` relative to `M`. -/
def isMemrel (A z : ZFSet.{u}) : Prop :=
  ∀ p ∈ M, p ∈ z ↔ ∃ x ∈ M, x ∈ A ∧ ∃ y ∈ M, y ∈ A ∧ isPair M x y p ∧ x ∈ y

/-- `fun_apply(M, f, x, y)`: `y` is `f ` x = ⋃(f `` {x})` relative to `M`. -/
def isFunApply (f x y : ZFSet.{u}) : Prop :=
  ∃ xs ∈ M, ∃ fxs ∈ M, isUpair M x x xs ∧ isImage M f xs fxs ∧ isBigUnion M fxs y

/-- `is_relation(M, r)`: every member of `r` in `M` is an ordered pair relative to `M`. -/
def isRelation (r : ZFSet.{u}) : Prop :=
  ∀ p ∈ M, p ∈ r → ∃ x ∈ M, ∃ y ∈ M, isPair M x y p

/-- `is_function(M, f)`: `f` is single-valued on first coordinates relative to `M`. -/
def isFunction (f : ZFSet.{u}) : Prop :=
  ∀ x ∈ M, ∀ y₁ ∈ M, ∀ y₂ ∈ M, ∀ p₁ ∈ M, ∀ p₂ ∈ M,
    isPair M x y₁ p₁ → isPair M x y₂ p₂ → p₁ ∈ f → p₂ ∈ f → y₁ = y₂

/-- `typed_function(M, A, B, f)`: `f` is a function from `A` to `B` relative to `M`. -/
def isTypedFunction (A B f : ZFSet.{u}) : Prop :=
  (∀ p ∈ M, p ∈ f → ∃ x ∈ M, x ∈ A ∧ ∃ y ∈ M, y ∈ B ∧ isPair M x y p) ∧
  (∀ x ∈ M, x ∈ A → ∃! y, y ∈ M ∧ ∃ p ∈ M, p ∈ f ∧ isPair M x y p)

/-- `transitive_set(M, a)`: every member of `a` in `M` is a subset of `a` relative to `M`. -/
def isTransitiveSet (a : ZFSet.{u}) : Prop :=
  ∀ x ∈ M, x ∈ a → isSubset M x a

/-- `ordinal(M, a)`: `a` is a transitive set of transitive sets relative to `M`. -/
def isOrdinal (a : ZFSet.{u}) : Prop :=
  isTransitiveSet M a ∧ ∀ x ∈ M, x ∈ a → isTransitiveSet M x

theorem isOrdinal_def (a : ZFSet.{u}) :
    isOrdinal M a = (isTransitiveSet M a ∧ ∀ x ∈ M, x ∈ a → isTransitiveSet M x) := rfl

/-- `limit_ordinal(M, a)`: `a` is a nonempty successor-closed ordinal relative to `M`. -/
def isLimitOrdinal (a : ZFSet.{u}) : Prop :=
  isOrdinal M a ∧ ¬ isEmpty M a ∧ ∀ x ∈ M, x ∈ a → ∃ y ∈ M, y ∈ a ∧ isSuccessor M x y

theorem isLimitOrdinal_def (a : ZFSet.{u}) :
    isLimitOrdinal M a =
      (isOrdinal M a ∧ ¬ isEmpty M a ∧ ∀ x ∈ M, x ∈ a → ∃ y ∈ M, y ∈ a ∧ isSuccessor M x y) :=
  rfl

/-- `successor_ordinal(M, a)`: `a` is a nonempty non-limit ordinal relative to `M`. -/
def isSuccessorOrdinal (a : ZFSet.{u}) : Prop :=
  isOrdinal M a ∧ ¬ isEmpty M a ∧ ¬ isLimitOrdinal M a

theorem isSuccessorOrdinal_def (a : ZFSet.{u}) :
    isSuccessorOrdinal M a = (isOrdinal M a ∧ ¬ isEmpty M a ∧ ¬ isLimitOrdinal M a) := rfl

/-- `omega(M, a)`: `a` is the least limit ordinal relative to `M`. -/
def isOmega (a : ZFSet.{u}) : Prop :=
  isLimitOrdinal M a ∧ ∀ x ∈ M, x ∈ a → ¬ isLimitOrdinal M x

/-- `finite_ordinal(M, n)`: `n` is a finite ordinal (`n ∈ ω`) relative to `M`. -/
def isFiniteOrdinal (n : ZFSet.{u}) : Prop :=
  isOrdinal M n ∧ ¬ isLimitOrdinal M n ∧ ∀ x ∈ M, x ∈ n → ¬ isLimitOrdinal M x

theorem isFiniteOrdinal_def (n : ZFSet.{u}) :
    isFiniteOrdinal M n =
      (isOrdinal M n ∧ ¬ isLimitOrdinal M n ∧ ∀ x ∈ M, x ∈ n → ¬ isLimitOrdinal M x) := rfl

/-- Relativized order-isomorphism from `pred(A, r, x)` to an ordinal `i` (used for order-type
absoluteness). -/
def isOrdIsoMap (A r x i f : ZFSet.{u}) : Prop :=
  isOrdinal M i ∧
  (∀ p ∈ M, p ∈ f → ∃ u ∈ M, ∃ v ∈ M, ∃ ux ∈ M,
    u ∈ A ∧ v ∈ i ∧ isPair M u x ux ∧ ux ∈ r ∧ isPair M u v p) ∧
  (∀ u ∈ M, u ∈ A → ∀ ux ∈ M, isPair M u x ux → ux ∈ r →
    ∃! v, v ∈ M ∧ ∃ p ∈ M, p ∈ f ∧ isPair M u v p) ∧
  (∀ v ∈ M, v ∈ i → ∃ u ∈ M, ∃ ux ∈ M, ∃ p ∈ M,
    u ∈ A ∧ isPair M u x ux ∧ ux ∈ r ∧ p ∈ f ∧ isPair M u v p) ∧
  (∀ u₁ ∈ M, ∀ u₂ ∈ M, ∀ v₁ ∈ M, ∀ v₂ ∈ M, ∀ p₁ ∈ M, ∀ p₂ ∈ M, ∀ u₁₂ ∈ M,
    p₁ ∈ f → p₂ ∈ f → isPair M u₁ v₁ p₁ → isPair M u₂ v₂ p₂ → isPair M u₁ u₂ u₁₂ →
    (u₁₂ ∈ r ↔ v₁ ∈ v₂))

/-- Relativized `rtran_closure_mem(M, A, r, p)`: `p` belongs to `rtrancl_alt(A, r)` in `M`. -/
def isRtranClosureMem (A r p : ZFSet.{u}) : Prop :=
  ∃ nnat ∈ M, ∃ n ∈ M, ∃ n' ∈ M,
    isOmega M nnat ∧ n ∈ nnat ∧ isSuccessor M n n' ∧
    ∃ f ∈ M, isTypedFunction M n' A f ∧
      (∃ x ∈ M, ∃ y ∈ M, ∃ zero ∈ M,
        isPair M x y p ∧ isEmpty M zero ∧
        isFunApply M f zero x ∧ isFunApply M f n y) ∧
      (∀ j ∈ M, j ∈ n →
        ∃ fj ∈ M, ∃ sj ∈ M, ∃ fsj ∈ M, ∃ ffp ∈ M,
          isFunApply M f j fj ∧ isSuccessor M j sj ∧
          isFunApply M f sj fsj ∧ isPair M fj fsj ffp ∧ ffp ∈ r)

end RelPreds

/-! ### 3. Relativized ZF axioms and model locales (`IsMTrivial`, `IsMBasic`) -/

section ZFAxioms

variable (M : ZFClass.{u})

/-- Relativized Axiom of Extensionality on `M`. -/
def ExtensionalityAx : Prop :=
  ∀ x ∈ M, ∀ y ∈ M, (∀ z ∈ M, z ∈ x ↔ z ∈ y) → x = y

/-- Relativized Separation (Comprehension) for predicate `P` on `M`. -/
def SeparationAx (P : ZFSet.{u} → Prop) : Prop :=
  ∀ z ∈ M, ∃ y ∈ M, ∀ x ∈ M, x ∈ y ↔ x ∈ z ∧ P x

/-- Relativized Unordered Pairing Axiom on `M`. -/
def UpairAx : Prop :=
  ∀ x ∈ M, ∀ y ∈ M, ∃ z ∈ M, isUpair M x y z

/-- Relativized Union Axiom on `M`. -/
def UnionAx : Prop :=
  ∀ x ∈ M, ∃ z ∈ M, isBigUnion M x z

/-- Relativized Powerset Axiom on `M`. -/
def PowerAx : Prop :=
  ∀ x ∈ M, ∃ z ∈ M, isPowerset M x z

/-- Relativized Foundation Axiom on `M`. -/
def FoundationAx : Prop :=
  ∀ x ∈ M, (∃ y ∈ M, y ∈ x) → ∃ y ∈ M, y ∈ x ∧ ¬ ∃ z ∈ M, z ∈ x ∧ z ∈ y

/-- Univalence of a binary predicate `P` on `A` relative to `M`. -/
def Univalent (A : ZFSet.{u}) (P : ZFSet.{u} → ZFSet.{u} → Prop) : Prop :=
  ∀ x ∈ M, x ∈ A → ∀ y ∈ M, ∀ z ∈ M, P x y → P x z → y = z

/-- Relativized Weak Replacement for `P` on `M`. -/
def ReplacementAx (P : ZFSet.{u} → ZFSet.{u} → Prop) : Prop :=
  ∀ A ∈ M, Univalent M A P → ∃ Y ∈ M, ∀ b ∈ M, (∃ x ∈ M, x ∈ A ∧ P x b) → b ∈ Y

/-- Relativized Strong Replacement for `P` on `M`. -/
def StrongReplacementAx (P : ZFSet.{u} → ZFSet.{u} → Prop) : Prop :=
  ∀ A ∈ M, Univalent M A P → ∃ Y ∈ M, ∀ b ∈ M, b ∈ Y ↔ ∃ x ∈ M, x ∈ A ∧ P x b

/-- Weak replacement plus separation yields strong replacement. -/
theorem strongReplacementAx_of_replacement_of_separation {M : ZFClass.{u}}
    {P : ZFSet.{u} → ZFSet.{u} → Prop} (hrep : ReplacementAx M P)
    (hsep : ∀ A ∈ M, SeparationAx M (fun b ↦ ∃ x ∈ M, x ∈ A ∧ P x b)) :
    StrongReplacementAx M P := by
  intro A hAM huniv
  obtain ⟨Y, hYM, hY⟩ := hrep A hAM huniv
  obtain ⟨Z, hZM, hZ⟩ := hsep A hAM Y hYM
  exact ⟨Z, hZM, fun b hbM ↦ ⟨fun hbZ ↦ ((hZ b hbM).mp hbZ).2,
    fun hex ↦ (hZ b hbM).mpr ⟨hY b hbM hex, hex⟩⟩⟩

/-- Paulson's `M_trivial` context: transitive class closed under pairing, union, powerset,
weak schematic replacement, and containing `ω`. -/
class IsMTrivial (M : ZFClass.{u}) : Prop where
  /-- Transitivity of the class `M`. -/
  transM : M.IsTransitiveClass
  /-- Relativized unordered pairing axiom. -/
  upairAx : UpairAx M
  /-- Relativized union axiom. -/
  unionAx : UnionAx M
  /-- Relativized powerset axiom. -/
  powerAx : PowerAx M
  /-- Schematic weak replacement axiom. -/
  replacement : ∀ P : ZFSet.{u} → ZFSet.{u} → Prop, ReplacementAx M P
  /-- `M` contains the infinite ordinal `ω`. -/
  omegaMem : (ZFSet.omega : ZFSet.{u}) ∈ M

/-- Paulson's `M_basic` context extending `IsMTrivial` with the separation instances required
for basic set operations, function spaces, order types, and transitive closures. -/
class IsMBasic (M : ZFClass.{u}) : Prop extends IsMTrivial M where
  /-- Separation for `Inter A`. -/
  interSep : ∀ A ∈ M, SeparationAx M (fun x ↦ ∀ y ∈ M, y ∈ A → x ∈ y)
  /-- Separation for `A \ B`. -/
  diffSep : ∀ B ∈ M, SeparationAx M (fun x ↦ x ∉ B)
  /-- Separation for `A × B`. -/
  cartprodSep : ∀ A ∈ M, ∀ B ∈ M,
    SeparationAx M (fun z ↦ ∃ x ∈ M, x ∈ A ∧ ∃ y ∈ M, y ∈ B ∧ isPair M x y z)
  /-- Separation for `r `` A`. -/
  imageSep : ∀ A ∈ M, ∀ r ∈ M,
    SeparationAx M (fun y ↦ ∃ p ∈ M, p ∈ r ∧ ∃ x ∈ M, x ∈ A ∧ isPair M x y p)
  /-- Separation for `converse r`. -/
  converseSep : ∀ r ∈ M,
    SeparationAx M (fun z ↦ ∃ p ∈ M, p ∈ r ∧ ∃ x ∈ M, ∃ y ∈ M, isPair M x y p ∧ isPair M y x z)
  /-- Separation for `r ↾ A`. -/
  restrictionSep : ∀ A ∈ M,
    SeparationAx M (fun z ↦ ∃ x ∈ M, x ∈ A ∧ ∃ y ∈ M, isPair M x y z)
  /-- Separation for `r O s`. -/
  compSep : ∀ r ∈ M, ∀ s ∈ M,
    SeparationAx M (fun xz ↦ ∃ x ∈ M, ∃ y ∈ M, ∃ z ∈ M, ∃ xy ∈ M, ∃ yz ∈ M,
      isPair M x z xz ∧ isPair M x y xy ∧ isPair M y z yz ∧ xy ∈ s ∧ yz ∈ r)
  /-- Separation for predecessors `{y ∈ A | ⟨y, x⟩ ∈ r}`. -/
  predSep : ∀ r ∈ M, ∀ x ∈ M,
    SeparationAx M (fun y ↦ ∃ p ∈ M, p ∈ r ∧ isPair M y x p)
  /-- Separation for `Memrel A`. -/
  memrelSep : SeparationAx M (fun z ↦ ∃ x ∈ M, ∃ y ∈ M, isPair M x y z ∧ x ∈ y)
  /-- Separation for finite function spaces `n → B`. -/
  funspaceSuccSep : ∀ n ∈ M, ∀ B ∈ M, SeparationAx M (fun f ↦ isTypedFunction M n B f)
  /-- Separation for transitive closure `rtrancl_alt(A, r)`. -/
  rtranclSep : ∀ A ∈ M, ∀ r ∈ M, SeparationAx M (fun p ↦ isRtranClosureMem M A r p)
  /-- Separation for well-order initial-segment order isomorphism existence. -/
  ordIsoSep : ∀ A ∈ M, ∀ r ∈ M,
    SeparationAx M (fun x ↦ ¬ ∃ i ∈ M, ∃ f ∈ M, isOrdIsoMap M A r x i f)
  /-- Separation for the graph `x ↦ i_x` of initial-segment order types. -/
  ordIsoImgSep : ∀ A ∈ M, ∀ r ∈ M,
    SeparationAx M (fun p ↦ ∃ x ∈ M, x ∈ A ∧ ∃ i ∈ M, ∃ f ∈ M,
      isOrdIsoMap M A r x i f ∧ isPair M x i p)

end ZFAxioms

/-! ### 4. Bridges with `RelativeHierarchy` axioms -/

section AxiomBridges

theorem extensionalityAx_iff_satisfiesExtensionality (M : ZFClass.{u}) :
    ExtensionalityAx M ↔ SetTheory.SatisfiesExtensionality M :=
  Iff.rfl

theorem foundationAx_iff_satisfiesFoundation (M : ZFClass.{u}) :
    FoundationAx M ↔ SetTheory.SatisfiesFoundation M := by
  refine forall₂_congr fun x _ ↦ imp_congr_right fun _ ↦
    exists_congr fun y ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  push Not
  exact forall₂_congr fun z _ ↦ ⟨fun h hzy hzx ↦ h hzx hzy, fun h hzx hzy ↦ h hzy hzx⟩

theorem isPair_iff_relKuratowskiPair {M : ZFClass.{u}}
    {a b z : ZFSet.{u}} (ha : a ∈ M) (hb : b ∈ M) :
    isPair M a b z ↔ SetTheory.RelKuratowskiPair M z a b := by
  constructor
  · rintro ⟨x, hxM, ⟨hax, _, hx⟩, y, hyM, ⟨hay, hby, hy⟩, ⟨hxz, hyz, hz'⟩⟩
    refine ⟨x, hxM, y, hyM,
      fun w hwM ↦ ⟨fun hwx ↦ (hx w hwM hwx).elim id id, fun hwa ↦ hwa ▸ hax⟩,
      fun w hwM ↦ ⟨hy w hwM, fun h ↦ h.elim (· ▸ hay) (· ▸ hby)⟩,
      fun w hwM ↦ ⟨hz' w hwM, fun h ↦ h.elim (· ▸ hxz) (· ▸ hyz)⟩⟩
  · rintro ⟨s, hsM, t, htM, hs, ht, hz'⟩
    refine ⟨s, hsM, ⟨(hs a ha).mpr rfl, (hs a ha).mpr rfl, fun w hwM hws ↦
      Or.inl ((hs w hwM).mp hws)⟩, t, htM,
      ⟨(ht a ha).mpr (Or.inl rfl), (ht b hb).mpr (Or.inr rfl), fun w hwM hwt ↦ (ht w hwM).mp hwt⟩,
      ⟨(hz' s hsM).mpr (Or.inl rfl), (hz' t htM).mpr (Or.inr rfl), fun w hwM hwz ↦
        (hz' w hwM).mp hwz⟩⟩


/-- Foundation holds in any class `M : ZFClass.{u}` because `ZFSet` membership is well-founded.
-/
theorem foundation_holds (M : ZFClass.{u}) : FoundationAx M := by
  intro x _ ⟨y₀, hy₀M, hy₀x⟩
  obtain ⟨y, ⟨hyM, hyx⟩, hmin⟩ := ZFSet.mem_wf.has_min {y : ZFSet.{u} | y ∈ M ∧ y ∈ x}
    ⟨y₀, hy₀M, hy₀x⟩
  exact ⟨y, hyM, hyx, fun ⟨z, hzM, hzx, hzy⟩ ↦ hmin z ⟨hzM, hzx⟩ hzy⟩

end AxiomBridges

end Papers.arxiv_2104_12674
