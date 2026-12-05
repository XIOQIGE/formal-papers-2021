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

public import Papers.arxiv_2104_12674.AbsolutenessBasics
public import PaperLib.SetTheory.FineStructureDeterminacy.InnerModelCardinals.Basic

/-!
# Absoluteness of Well-Orderings and Well-Founded Recursion (`arxiv-2104.12674`, §4)

This module formalizes Section 4 of Paulson (*"The Relative Consistency of the Axiom of Choice
Mechanized Using Isabelle/ZF"*, `arXiv:2104.12674`):

1. **§4.1 Well-orderings & order types**: set-level and relativized relation properties
   (`zfTransRel`, `zfLinearRel`, `zfIrreflRel`, `zfWellfoundedOn`, `zfWellOrd`, `transitiveRel`,
   `linearRel`, `wellfoundedOn`, `wellordered`), Kunen's Lemma IV 3.14 (`wellordered_of_zfWellOrd`),
   relativized well-founded induction (`wfIndRel`), Kunen's Theorem IV 5.4 (`wellordered_abs`),
   and canonical order types (`zfOrdertype`, `zfOrdertype_mem`, `ordertype_abs`).
2. **§4.2 Well-founded recursion absoluteness**: `zfTransitiveRel`, `zfWellfounded`,
   `wellfounded`, recursive-function specifications (`isRecfun`, `mIsRecfun`, `relation2`,
   `isWfrec`), existence/uniqueness in `M` (`exists_isRecfun_of_wellfounded`, `isRecfun_unique`,
   `isRecfun_unique_mem`), and absoluteness (`mIsRecfun_abs`, `isWfrec_abs`).
3. **§4.3 Transitive closures & `zfWfrec`**: finitary reflexive-transitive and transitive
   closures (`rtranclAlt`, `zfRtrancl`, `zfTrancl`), bridges to `Relation.ReflTransGen` and
   `Relation.TransGen`, closure and absoluteness (`isRtranClosure`, `isTranClosure`,
   `zfRtrancl_mem`, `rtranClosure_abs`, `zfTrancl_mem`, `tranClosure_abs`, `wellfounded_zfTrancl`),
   and `zfWfrec` absoluteness/closure (`zfWfrec`, `zfWfrec_eq`, `wfrecReplacement`, `wfrec_abs`,
   `wfrec_mem`, plus non-transitive `zfWfrec_eq_zfTrancl`, `wfrec_nontrans_abs`,
   `wfrec_nontrans_mem`). Unused `a ∈ M` / `zfRelation r` assumptions from the informal text are
   omitted in `mIsRecfun_abs`, `wfrec_abs`, and `wfrec_mem`, and `ordertype_abs` follows directly
   from `ZFSet.IsZFOrdRelIso f i A r`.

## Main declarations

* §4.1: `zfTransRel`, `zfLinearRel`, `zfIrreflRel`, `zfWellfoundedOn`, `zfWellOrd`,
  `zfWellOrd_iff_isWellOrder`, `transitiveRel`, `linearRel`, `wellfoundedOn`, `wellordered`,
  `transitiveRel_abs`, `linearRel_abs`, `wellfoundedOn_of_zfWellfoundedOn`,
  `wellordered_of_zfWellOrd`, `wfIndRel`, `wellordered_abs`, `zfOrdertype`,
  `isOrdinal_zfOrdertype`, `zfOrdertype_mem`, `ordertype_abs`.
* §4.2: `zfTransitiveRel`, `zfWellfounded`, `wellfounded`, `wellfounded_of_zfWellfounded`,
  `isRecfun`, `mIsRecfun`, `relation2`, `isWfrec`, `isRecfun_unique`, `isRecfun_unique_mem`,
  `exists_isRecfun_of_wellfounded`, `mIsRecfun_abs`, `isWfrec_abs`.
* §4.3: `rtranclAlt`, `zfRtrancl`, `zfTrancl`, `pair_mem_zfRtrancl_iff`, `pair_mem_zfTrancl_iff`,
  `zfTransitiveRel_zfTrancl`, `zfWf_zfTrancl`, `isRtranClosure`, `isTranClosure`, `zfRtrancl_mem`,
  `rtranClosure_abs`, `zfTrancl_mem`, `tranClosure_abs`, `wellfounded_zfTrancl`, `zfWfrec`,
  `zfWfrec_eq`, `wfrecReplacement`, `wfrec_abs`, `wfrec_mem`, `zfWfrec_eq_zfTrancl`,
  `wfrec_nontrans_abs`, `wfrec_nontrans_mem`.

## Source correspondence

* Section 4 (`sec:wfrec`): §4.1 (`paper.tex` lines 1111–1193), §4.2 (`sec:wfrec-abs`,
  lines 1195–1299), and §4.3 (`sec:wfrec_abs`, lines 1300–1429).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_12674

open ZFSet

universe u

/-! ### 1. Well-orderings and order types (§4.1) -/

section WellOrderings

/-- Set-level transitivity of `r` on `A` (`trans_on(A, r)`). -/
def zfTransRel (A r : ZFSet.{u}) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
    ZFSet.pair x y ∈ r → ZFSet.pair y z ∈ r → ZFSet.pair x z ∈ r

/-- Set-level linearity (trichotomy) of `r` on `A` (`linear(A, r)`). -/
def zfLinearRel (A r : ZFSet.{u}) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ZFSet.pair x y ∈ r ∨ x = y ∨ ZFSet.pair y x ∈ r

/-- Set-level irreflexivity of `r` on `A` (`irrefl(A, r)`). -/
def zfIrreflRel (A r : ZFSet.{u}) : Prop :=
  ∀ x ∈ A, ZFSet.pair x x ∉ r

/-- Set-level well-foundedness of `r` on `A`. -/
def zfWellfoundedOn (A r : ZFSet.{u}) : Prop :=
  ∀ x : ZFSet.{u}, x ≠ ∅ → x ⊆ A → ∃ y ∈ x, ¬ ∃ z ∈ x, ZFSet.pair z y ∈ r

/-- Set-level strict well-ordering `well_ord(A, r)` of `A` by `r`. -/
def zfWellOrd (A r : ZFSet.{u}) : Prop :=
  zfTransRel A r ∧ zfLinearRel A r ∧ zfWellfoundedOn A r

/-- Every well-founded relation on `A` is irreflexive on `A`. -/
theorem zfIrreflRel_of_zfWellfoundedOn {A r : ZFSet.{u}} (h : zfWellfoundedOn A r) :
    zfIrreflRel A r := fun x hxA hxx ↦
  let ⟨_y, hy, hmin⟩ := h {x} (fun h0 ↦ ZFSet.notMem_empty x (h0 ▸ ZFSet.mem_singleton.mpr rfl))
    (fun _ hz ↦ ZFSet.mem_singleton.mp hz ▸ hxA)
  hmin ⟨x, ZFSet.mem_singleton.mpr rfl, ZFSet.mem_singleton.mp hy ▸ hxx⟩

/-- Equivalence between `zfWellfoundedOn A r` and `WellFounded` on the subtype `A`. -/
theorem zfWellfoundedOn_iff_wellFounded {A r : ZFSet.{u}} :
    zfWellfoundedOn A r ↔ WellFounded (fun x y : A ↦ ZFSet.pair x.1 y.1 ∈ r) := by
  rw [WellFounded.wellFounded_iff_has_min]
  constructor
  · intro h S ⟨a, ha⟩
    let X := A.sep fun z ↦ ∃ hz : z ∈ A, (⟨z, hz⟩ : A) ∈ S
    have hXne : X ≠ ∅ := fun h0 ↦
      ZFSet.notMem_empty a.1 (h0 ▸ ZFSet.mem_sep.mpr ⟨a.2, a.2, ha⟩)
    obtain ⟨y, hyX, hmin⟩ := h X hXne ZFSet.sep_subset
    obtain ⟨hyA, _, hyS⟩ := ZFSet.mem_sep.mp hyX
    exact ⟨⟨y, hyA⟩, hyS, fun z hzS hzy ↦ hmin ⟨z.1, ZFSet.mem_sep.mpr ⟨z.2, z.2, hzS⟩, hzy⟩⟩
  · intro h X hXne hXA
    obtain ⟨a, haX⟩ := (ZFSet.eq_empty_or_nonempty X).resolve_left hXne
    obtain ⟨y, hyS, hmin⟩ := h {y : A | y.1 ∈ X} ⟨⟨a, hXA haX⟩, haX⟩
    exact ⟨y.1, hyS, fun ⟨z, hzX, hzy⟩ ↦ hmin ⟨z, hXA hzX⟩ hzX hzy⟩

/-- Equivalence between `zfWellOrd A r` and Mathlib's `IsWellOrder`. -/
theorem zfWellOrd_iff_isWellOrder {A r : ZFSet.{u}} :
    zfWellOrd A r ↔ IsWellOrder A (fun x y ↦ ZFSet.pair x.1 y.1 ∈ r) := by
  constructor
  · rintro ⟨_, hlin, hwf⟩
    let : Std.Trichotomous (fun x y : A ↦ ZFSet.pair x.1 y.1 ∈ r) :=
      ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ hxy hyx ↦ Subtype.ext <| by
        rcases hlin x hx y hy with h | rfl | h
        exacts [(hxy h).elim, rfl, (hyx h).elim]⟩
    let : WellFounded (fun x y : A ↦ ZFSet.pair x.1 y.1 ∈ r) :=
      zfWellfoundedOn_iff_wellFounded.mp hwf
    exact {}
  · intro hwo
    refine ⟨fun x hx y hy z hz hxy hyz ↦ IsTrans.trans (r := fun a b : A ↦ ZFSet.pair a.1 b.1 ∈ r)
      ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ hxy hyz, fun x hx y hy ↦ ?_,
      zfWellfoundedOn_iff_wellFounded.mpr hwo.wf⟩
    rcases trichotomous_of (fun a b : A ↦ ZFSet.pair a.1 b.1 ∈ r) ⟨x, hx⟩ ⟨y, hy⟩ with
      hxy | heq | hyx
    exacts [Or.inl hxy, Or.inr (Or.inl (congrArg Subtype.val heq)), Or.inr (Or.inr hyx)]

/-- Relativized transitivity `transitive_rel(M, A, r)`. -/
def transitiveRel (M : ZFClass.{u}) (A r : ZFSet.{u}) : Prop :=
  ∀ x ∈ M, x ∈ A → ∀ y ∈ M, y ∈ A → ∀ z ∈ M, z ∈ A →
    ZFSet.pair x y ∈ r → ZFSet.pair y z ∈ r → ZFSet.pair x z ∈ r

/-- Relativized linearity `linear_rel(M, A, r)`. -/
def linearRel (M : ZFClass.{u}) (A r : ZFSet.{u}) : Prop :=
  ∀ x ∈ M, x ∈ A → ∀ y ∈ M, y ∈ A →
    ZFSet.pair x y ∈ r ∨ x = y ∨ ZFSet.pair y x ∈ r

/-- Relativized well-foundedness `wellfounded_on(M, A, r)`. -/
def wellfoundedOn (M : ZFClass.{u}) (A r : ZFSet.{u}) : Prop :=
  ∀ x ∈ M, x ≠ ∅ → x ⊆ A → ∃ y ∈ M, y ∈ x ∧ ¬ ∃ z ∈ M, z ∈ x ∧ ZFSet.pair z y ∈ r

/-- Relativized well-ordering `wellordered(M, A, r)`. -/
def wellordered (M : ZFClass.{u}) (A r : ZFSet.{u}) : Prop :=
  transitiveRel M A r ∧ linearRel M A r ∧ wellfoundedOn M A r

section RelWellOrd

variable {M : ZFClass.{u}} [IsMTrivial M]

@[simp] theorem transitiveRel_abs {A r : ZFSet.{u}} (hA : A ∈ M) :
    transitiveRel M A r ↔ zfTransRel A r :=
  ⟨fun h x hx y hy z hz ↦ h x (transM hA hx) hx y (transM hA hy) hy z (transM hA hz) hz,
    fun h x _ hx y _ hy z _ hz ↦ h x hx y hy z hz⟩

@[simp] theorem linearRel_abs {A r : ZFSet.{u}} (hA : A ∈ M) :
    linearRel M A r ↔ zfLinearRel A r :=
  ⟨fun h x hx y hy ↦ h x (transM hA hx) hx y (transM hA hy) hy,
    fun h x _ hx y _ hy ↦ h x hx y hy⟩

/-- Every set-level well-founded relation is well-founded relative to `M`. -/
theorem wellfoundedOn_of_zfWellfoundedOn {A r : ZFSet.{u}} (h : zfWellfoundedOn A r) :
    wellfoundedOn M A r := fun x hxM hne hxA ↦
  let ⟨y, hyx, hmin⟩ := h x hne hxA
  ⟨y, transM hxM hyx, hyx, fun ⟨z, _, hzx, hzy⟩ ↦ hmin ⟨z, hzx, hzy⟩⟩

/-- Kunen Lemma IV 3.14: every true well-ordering is a relativized well-ordering. -/
theorem wellordered_of_zfWellOrd {A r : ZFSet.{u}} (h : zfWellOrd A r) :
    wellordered M A r :=
  ⟨fun x _ hx y _ hy z _ hz ↦ h.1 x hx y hy z hz,
    fun x _ hx y _ hy ↦ h.2.1 x hx y hy, wellfoundedOn_of_zfWellfoundedOn h.2.2⟩

private lemma wfIndRel_aux {A r a : ZFSet.{u}} {P : ZFSet.{u} → Prop} (ha : a ∈ A)
    (hwf : wellfoundedOn M A r) (hA : A ∈ M) (hsep : A.sep (fun x ↦ ¬ P x) ∈ M)
    (hind : ∀ x ∈ A, x ∈ M → (∀ y ∈ A, ZFSet.pair y x ∈ r → P y) → P x) : P a := by
  by_contra hna
  let X := A.sep fun x ↦ ¬ P x
  have hne : X ≠ ∅ := fun h0 ↦ ZFSet.notMem_empty a (h0 ▸ ZFSet.mem_sep.mpr ⟨ha, hna⟩)
  obtain ⟨x, hxM, hxX, hmin⟩ := hwf X hsep hne ZFSet.sep_subset
  obtain ⟨hxA, hnx⟩ := ZFSet.mem_sep.mp hxX
  exact hnx (hind x hxA hxM fun y hyA hyx ↦ by_contra fun hny ↦
    hmin ⟨y, transM hA hyA, ZFSet.mem_sep.mpr ⟨hyA, hny⟩, hyx⟩)

/-- Relativized well-founded induction (`wellfounded_on` induction principle). -/
theorem wfIndRel {A r a : ZFSet.{u}} {P : ZFSet.{u} → Prop} (ha : a ∈ A)
    (hwf : wellfoundedOn M A r) (hA : A ∈ M)
    (hsep : SeparationAx M (fun x ↦ x ∈ A → ¬ P x))
    (hind : ∀ x ∈ A, x ∈ M → (∀ y ∈ A, ZFSet.pair y x ∈ r → P y) → P x) : P a :=
  wfIndRel_aux ha hwf hA ((by ext x; simp only [ZFSet.mem_sep, and_congr_right_iff]; exact
    fun hxA ↦ ⟨fun h _ ↦ h, fun h ↦ h hxA⟩ : A.sep (fun x ↦ ¬ P x) =
    A.sep (fun x ↦ x ∈ A → ¬ P x)) ▸ sep_mem_of_separationAx hsep hA) hind

end RelWellOrd

private def predSet (A r x : ZFSet.{u}) : ZFSet.{u} :=
  A.sep fun u ↦ ZFSet.pair u x ∈ r

@[simp] private lemma mem_predSet_iff {A r x u : ZFSet.{u}} :
    u ∈ predSet A r x ↔ u ∈ A ∧ ZFSet.pair u x ∈ r := ZFSet.mem_sep

private lemma predSet_mem {M : ZFClass.{u}} [hMB : IsMBasic M] {A r x : ZFSet.{u}}
    (hA : A ∈ M) (hr : r ∈ M) (hx : x ∈ M) : predSet A r x ∈ M := by
  have heq : predSet A r x = A.sep fun u ↦ ∃ p ∈ M, p ∈ r ∧ isPair M u x p := by
    ext u
    rw [mem_predSet_iff, ZFSet.mem_sep]
    exact and_congr_right fun _ ↦
      ⟨fun hux ↦ ⟨ZFSet.pair u x, transM hr hux, hux, (pair_abs (transM hr hux)).mpr rfl⟩,
        fun ⟨_, hpM, hpr, hp⟩ ↦ (pair_abs hpM).mp hp ▸ hpr⟩
  exact heq ▸ sep_mem_of_separationAx (hMB.predSep r hr x hx) hA

private lemma isOrdIsoMap_to_iso {M : ZFClass.{u}} [IsMTrivial M]
    {A r x i f : ZFSet.{u}} (hlin : zfLinearRel A r) (hA : A ∈ M) (hx : x ∈ M)
    (hi : i ∈ M) (hf : f ∈ M) (h : isOrdIsoMap M A r x i f) :
    ZFSet.IsZFOrdRelIso (zfConverse f) i (predSet A r x) r ∧ zfRelation f := by
  rcases h with ⟨hiOrd, hsub, hfun, hsurj, hord⟩
  rw [ordinal_abs hi] at hiOrd
  have hfrel : zfRelation f := fun p hpf ↦
    let ⟨u, _, v, _, _, _, _, _, _, _, hp⟩ := hsub p (transM hf hpf) hpf
    ⟨u, v, (pair_abs (transM hf hpf)).mp hp⟩
  have hsub' : ∀ {p}, p ∈ f → ∃ u v, p = ZFSet.pair u v ∧ u ∈ predSet A r x ∧ v ∈ i := by
    intro p hpf
    obtain ⟨u, _, v, _, ux, huxM, huA, hvi, hux, huxr, hp⟩ := hsub p (transM hf hpf) hpf
    exact ⟨u, v, (pair_abs (transM hf hpf)).mp hp,
      mem_predSet_iff.mpr ⟨huA, (pair_abs huxM).mp hux ▸ huxr⟩, hvi⟩
  have hord' : ∀ {u₁ u₂ v₁ v₂}, ZFSet.pair u₁ v₁ ∈ f → ZFSet.pair u₂ v₂ ∈ f →
      (ZFSet.pair u₁ u₂ ∈ r ↔ v₁ ∈ v₂) := by
    intro u₁ u₂ v₁ v₂ h1 h2
    have hp1M := transM hf h1; have hp2M := transM hf h2
    obtain ⟨hu1M, hv1M⟩ := pair_mem_iff.mp hp1M
    obtain ⟨hu2M, hv2M⟩ := pair_mem_iff.mp hp2M
    exact hord u₁ hu1M u₂ hu2M v₁ hv1M v₂ hv2M _ hp1M _ hp2M _ (pair_mem hu1M hu2M)
      h1 h2 ((pair_abs hp1M).mpr rfl) ((pair_abs hp2M).mpr rfl)
      ((pair_abs (pair_mem hu1M hu2M)).mpr rfl)
  refine ⟨⟨hiOrd, ⟨fun p hp ↦ ?_, fun v hvi ↦ ?_⟩, fun u hu ↦ ?_, fun _ _ _ _ _ _ _ _ h1 h2 ↦ ?_⟩,
    hfrel⟩
  · obtain ⟨_, _, rfl, hpf⟩ := mem_zfConverse_iff.mp hp
    obtain ⟨_, _, heq, hu', hv'⟩ := hsub' hpf
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq
    exact ZFSet.pair_mem_prod.mpr ⟨hv', hu'⟩
  · obtain ⟨u, _, _, huxM, p, hpM, huA, hux, huxr, hpf, hp⟩ := hsurj v (transM hi hvi) hvi
    have hpf' : ZFSet.pair u v ∈ f := (pair_abs hpM).mp hp ▸ hpf
    refine ⟨u, pair_mem_zfConverse_iff.mpr hpf', fun u' hu' ↦ ?_⟩
    have hu'f : ZFSet.pair u' v ∈ f := pair_mem_zfConverse_iff.mp hu'
    obtain ⟨_, _, heq, hu'p, _⟩ := hsub' hu'f
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq
    rcases hlin u' (mem_predSet_iff.mp hu'p).1 u huA with hr1 | rfl | hr2
    · exact (ZFSet.mem_irrefl v ((hord' hu'f hpf').mp hr1)).elim
    · rfl
    · exact (ZFSet.mem_irrefl v ((hord' hpf' hu'f).mp hr2)).elim
  · obtain ⟨huA, huxr⟩ := mem_predSet_iff.mp hu
    have huxM := pair_mem (transM hA huA) hx
    obtain ⟨v, ⟨_, p, hpM, hpf, hp⟩, _⟩ :=
      hfun u (transM hA huA) huA _ huxM ((pair_abs huxM).mpr rfl) huxr
    have hpf' : ZFSet.pair u v ∈ f := (pair_abs hpM).mp hp ▸ hpf
    obtain ⟨_, _, heq, _, hvi⟩ := hsub' hpf'
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq
    exact ⟨v, hvi, pair_mem_zfConverse_iff.mpr hpf'⟩
  · exact (hord' (pair_mem_zfConverse_iff.mp h1) (pair_mem_zfConverse_iff.mp h2)).symm

private lemma iso_to_isOrdIsoMap {M : ZFClass.{u}} [IsMTrivial M]
    {A r x i f : ZFSet.{u}} (hA : A ∈ M) (hx : x ∈ M) (hi : i ∈ M) (hf : f ∈ M)
    (hfrel : zfRelation f) (hiso : ZFSet.IsZFOrdRelIso (zfConverse f) i (predSet A r x) r) :
    isOrdIsoMap M A r x i f := by
  rcases hiso with ⟨hiOrd, ⟨hsub, hfun⟩, hsurj, hord⟩
  have hmem : ∀ {u v}, ZFSet.pair u v ∈ f → u ∈ predSet A r x ∧ v ∈ i := fun hpf ↦
    let h := ZFSet.pair_mem_prod.mp (hsub (pair_mem_zfConverse_iff.mpr hpf))
    ⟨h.2, h.1⟩
  refine ⟨(ordinal_abs hi).mpr hiOrd, fun p hpM hpf ↦ ?_,
    fun u huM huA ux huxM hux huxr ↦ ?_, fun v _ hvi ↦ ?_,
    fun u₁ _ u₂ _ v₁ _ v₂ _ p₁ hp1M p₂ hp2M u12 hu12M hp1f hp2f hp1 hp2 hu12 ↦ ?_⟩
  · obtain ⟨u, v, rfl⟩ := hfrel p hpf
    obtain ⟨hu_pred, hvi⟩ := hmem hpf
    obtain ⟨huA, huxr⟩ := mem_predSet_iff.mp hu_pred
    obtain ⟨huM, hvM⟩ := pair_mem_iff.mp hpM
    have huxM := pair_mem huM hx
    exact ⟨u, huM, v, hvM, _, huxM, huA, hvi, (pair_abs huxM).mpr rfl, huxr, (pair_abs hpM).mpr rfl⟩
  · have hux_mem : ZFSet.pair u x ∈ r := (pair_abs huxM).mp hux ▸ huxr
    obtain ⟨v, hvi, hpv⟩ := hsurj u (mem_predSet_iff.mpr ⟨huA, hux_mem⟩)
    have hpf : ZFSet.pair u v ∈ f := pair_mem_zfConverse_iff.mp hpv
    have hpM := pair_mem huM (transM hi hvi)
    refine ⟨v, ⟨transM hi hvi, _, hpM, hpf, (pair_abs hpM).mpr rfl⟩,
      fun v' ⟨_, p', hp'M, hp'f, hp'⟩ ↦ ?_⟩
    have hpf' : ZFSet.pair u v' ∈ f := (pair_abs hp'M).mp hp' ▸ hp'f
    have hv'i := (hmem hpf').2
    have hu_pred := mem_predSet_iff.mpr ⟨huA, hux_mem⟩
    rcases (hiOrd.mem hv'i).mem_trichotomous (hiOrd.mem hvi) with hlt | rfl | hgt
    · exact (ZFSet.mem_irrefl v' ((hord v' hv'i v' hv'i u hu_pred u hu_pred
        (pair_mem_zfConverse_iff.mpr hpf') (pair_mem_zfConverse_iff.mpr hpf')).mpr
        ((hord v' hv'i v hvi u hu_pred u hu_pred
          (pair_mem_zfConverse_iff.mpr hpf') hpv).mp hlt))).elim
    · rfl
    · exact (ZFSet.mem_irrefl v ((hord v hvi v hvi u hu_pred u hu_pred hpv hpv).mpr
        ((hord v hvi v' hv'i u hu_pred u hu_pred
          hpv (pair_mem_zfConverse_iff.mpr hpf')).mp hgt))).elim
  · obtain ⟨u, hpu, _⟩ := hfun v hvi
    have hpf : ZFSet.pair u v ∈ f := pair_mem_zfConverse_iff.mp hpu
    have huA := (mem_predSet_iff.mp (hmem hpf).1).1
    have huxM := pair_mem (transM hA huA) hx
    exact ⟨u, transM hA huA, _, huxM, _, transM hf hpf, huA, (pair_abs huxM).mpr rfl,
      (mem_predSet_iff.mp (hmem hpf).1).2, hpf, (pair_abs (transM hf hpf)).mpr rfl⟩
  · have h1f : ZFSet.pair u₁ v₁ ∈ f := (pair_abs hp1M).mp hp1 ▸ hp1f
    have h2f : ZFSet.pair u₂ v₂ ∈ f := (pair_abs hp2M).mp hp2 ▸ hp2f
    rw [(pair_abs hu12M).mp hu12]
    exact (hord v₁ (hmem h1f).2 v₂ (hmem h2f).2 u₁ (hmem h1f).1 u₂ (hmem h2f).1
      (pair_mem_zfConverse_iff.mpr h1f) (pair_mem_zfConverse_iff.mpr h2f)).symm

private lemma isOrdIsoMap_unique {M : ZFClass.{u}} [IsMTrivial M]
    {A r x i₁ i₂ f₁ f₂ : ZFSet.{u}} (hlin : zfLinearRel A r) (hA : A ∈ M) (hx : x ∈ M)
    (hi1 : i₁ ∈ M) (hi2 : i₂ ∈ M) (hf1 : f₁ ∈ M) (hf2 : f₂ ∈ M)
    (h1 : isOrdIsoMap M A r x i₁ f₁) (h2 : isOrdIsoMap M A r x i₂ f₂) :
    i₁ = i₂ ∧ f₁ = f₂ := by
  obtain ⟨hiso1, hrel1⟩ := isOrdIsoMap_to_iso hlin hA hx hi1 hf1 h1
  obtain ⟨hiso2, hrel2⟩ := isOrdIsoMap_to_iso hlin hA hx hi2 hf2 h2
  obtain ⟨hi_eq, hc_eq⟩ := hiso1.unique hiso2
  refine ⟨hi_eq, ZFSet.ext fun p ↦ ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩⟩
  · obtain ⟨u, v, rfl⟩ := hrel1 p hp
    exact pair_mem_zfConverse_iff.mp (hc_eq ▸ pair_mem_zfConverse_iff.mpr hp)
  · obtain ⟨u, v, rfl⟩ := hrel2 p hp
    exact pair_mem_zfConverse_iff.mp (hc_eq.symm ▸ pair_mem_zfConverse_iff.mpr hp)

private lemma isOrdIsoMap_pair_mem_of_lt {M : ZFClass.{u}} [IsMTrivial M]
    {A r y₁ y₂ i₁ i₂ f₁ f₂ : ZFSet.{u}} (htr : zfTransRel A r) (hlin : zfLinearRel A r)
    (hA : A ∈ M) (hy1 : y₁ ∈ A) (hy2 : y₂ ∈ A) (hy12 : ZFSet.pair y₁ y₂ ∈ r)
    (hi1 : i₁ ∈ M) (hi2 : i₂ ∈ M) (hf1 : f₁ ∈ M) (hf2 : f₂ ∈ M)
    (h1 : isOrdIsoMap M A r y₁ i₁ f₁) (h2 : isOrdIsoMap M A r y₂ i₂ f₂) :
    i₁ ∈ i₂ ∧ ZFSet.pair y₁ i₁ ∈ f₂ := by
  obtain ⟨hiso1, _⟩ := isOrdIsoMap_to_iso hlin hA (transM hA hy1) hi1 hf1 h1
  obtain ⟨hiso2, _⟩ := isOrdIsoMap_to_iso hlin hA (transM hA hy2) hi2 hf2 h2
  obtain ⟨α, hαi2, hpy1⟩ := hiso2.2.2.1 y₁ (mem_predSet_iff.mpr ⟨hy1, hy12⟩)
  have hsubPred : predSet A r y₁ ⊆ predSet A r y₂ := fun u hu ↦
    let ⟨huA, huy1⟩ := mem_predSet_iff.mp hu
    mem_predSet_iff.mpr ⟨huA, htr u huA y₁ hy1 y₂ hy2 huy1 hy12⟩
  let f1' := zfRestrict f₂ (predSet A r y₁)
  have hiso1' : ZFSet.IsZFOrdRelIso (zfConverse f1') α (predSet A r y₁) r := by
    refine ⟨hiso2.1.mem hαi2, ⟨fun p hp ↦ ?_, fun β hβα ↦ ?_⟩, fun u hu ↦ ?_,
      fun _ _ _ _ _ _ _ _ h1' h2' ↦ ?_⟩
    · obtain ⟨u, v, rfl, hpf⟩ := mem_zfConverse_iff.mp hp
      obtain ⟨hu1, hf2uv⟩ := pair_mem_zfRestrict_iff.mp hpf
      have hv_i2 := (ZFSet.pair_mem_prod.mp (hiso2.2.1.1 (pair_mem_zfConverse_iff.mpr hf2uv))).1
      exact ZFSet.pair_mem_prod.mpr ⟨(hiso2.2.2.2 v hv_i2 α hαi2 u (hsubPred hu1) y₁
        (mem_predSet_iff.mpr ⟨hy1, hy12⟩) (pair_mem_zfConverse_iff.mpr hf2uv) hpy1).mpr
        (mem_predSet_iff.mp hu1).2, hu1⟩
    · obtain ⟨u, hpu, huniq⟩ := hiso2.2.1.2 β (hiso2.1.mem_trans hβα hαi2)
      have hu2 := (ZFSet.pair_mem_prod.mp (hiso2.2.1.1 hpu)).2
      have huy1 := (hiso2.2.2.2 β (hiso2.1.mem_trans hβα hαi2) α hαi2 u hu2 y₁
        (mem_predSet_iff.mpr ⟨hy1, hy12⟩) hpu hpy1).mp hβα
      exact ⟨u, pair_mem_zfConverse_iff.mpr (pair_mem_zfRestrict_iff.mpr
        ⟨mem_predSet_iff.mpr ⟨(mem_predSet_iff.mp hu2).1, huy1⟩,
          pair_mem_zfConverse_iff.mp hpu⟩),
        fun u' hu' ↦ huniq u' (pair_mem_zfConverse_iff.mpr
          (pair_mem_zfRestrict_iff.mp (pair_mem_zfConverse_iff.mp hu')).2)⟩
    · obtain ⟨β, hβi2, hpu⟩ := hiso2.2.2.1 u (hsubPred hu)
      exact ⟨β, (hiso2.2.2.2 β hβi2 α hαi2 u (hsubPred hu) y₁
        (mem_predSet_iff.mpr ⟨hy1, hy12⟩) hpu hpy1).mpr (mem_predSet_iff.mp hu).2,
        pair_mem_zfConverse_iff.mpr (pair_mem_zfRestrict_iff.mpr
          ⟨hu, pair_mem_zfConverse_iff.mp hpu⟩)⟩
    · have h1f2 := (pair_mem_zfRestrict_iff.mp (pair_mem_zfConverse_iff.mp h1')).2
      have h2f2 := (pair_mem_zfRestrict_iff.mp (pair_mem_zfConverse_iff.mp h2')).2
      have h1i2 := (ZFSet.pair_mem_prod.mp (hiso2.2.1.1 (pair_mem_zfConverse_iff.mpr h1f2))).1
      have h2i2 := (ZFSet.pair_mem_prod.mp (hiso2.2.1.1 (pair_mem_zfConverse_iff.mpr h2f2))).1
      exact hiso2.2.2.2 _ h1i2 _ h2i2
        _ (hsubPred (pair_mem_zfRestrict_iff.mp (pair_mem_zfConverse_iff.mp h1')).1)
        _ (hsubPred (pair_mem_zfRestrict_iff.mp (pair_mem_zfConverse_iff.mp h2')).1)
        (pair_mem_zfConverse_iff.mpr h1f2) (pair_mem_zfConverse_iff.mpr h2f2)
  obtain ⟨rfl, _⟩ := hiso1.unique hiso1'
  exact ⟨hαi2, pair_mem_zfConverse_iff.mp hpy1⟩

private lemma build_ordIso_on_downwardClosed {M : ZFClass.{u}} [hMB : IsMBasic M]
    {A B r : ZFSet.{u}} (hA : A ∈ M) (hr : r ∈ M) (htr : zfTransRel A r)
    (hlin : zfLinearRel A r) (hB : B ∈ M) (hBA : B ⊆ A)
    (hdown : ∀ y ∈ B, ∀ u ∈ A, ZFSet.pair u y ∈ r → u ∈ B)
    (hex : ∀ y ∈ B, ∃ i ∈ M, ∃ f ∈ M, isOrdIsoMap M A r y i f) :
    ∃ i ∈ M, ∃ f ∈ M, ZFSet.IsZFOrdRelIso (zfConverse f) i B r ∧ zfRelation f := by
  let P : ZFSet.{u} → ZFSet.{u} → Prop := fun y p ↦
    ∃ i ∈ M, ∃ f ∈ M, isOrdIsoMap M A r y i f ∧ isPair M y i p
  have huniv : Univalent M B P := by
    rintro y hyM _ p₁ hp₁M p₂ hp₂M ⟨i₁, hi₁M, f₁, hf₁M, h1, hp1⟩
      ⟨i₂, hi₂M, f₂, hf₂M, h2, hp2⟩
    rw [(pair_abs hp₁M).mp hp1, (pair_abs hp₂M).mp hp2,
      (isOrdIsoMap_unique hlin hA hyM hi₁M hi₂M hf₁M hf₂M h1 h2).1]
  obtain ⟨Y, hYM, hY⟩ := hMB.toIsMTrivial.replacement P B hB huniv
  let S := Y.sep fun p ↦ ∃ y ∈ M, y ∈ A ∧ ∃ i ∈ M, ∃ f ∈ M,
    isOrdIsoMap M A r y i f ∧ isPair M y i p
  let f := zfRestrict S B
  have hfM : f ∈ M := zfRestrict_mem (sep_mem_of_separationAx (hMB.ordIsoImgSep A hA r hr) hYM) hB
  let i := zfRange f
  have hf_mem : ∀ {p}, p ∈ f ↔ ∃ y ∈ B, ∃ j ∈ M, ∃ g ∈ M,
      isOrdIsoMap M A r y j g ∧ p = ZFSet.pair y j := by
    intro p
    rw [mem_zfRestrict_iff]
    constructor
    · rintro ⟨hpS, y, hyB, j, rfl⟩
      obtain ⟨_, _, _, _, i', hi'M, g, hgM, hg, hp'⟩ := ZFSet.mem_sep.mp hpS
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp ((pair_abs (transM hfM (mem_zfRestrict_iff.mpr
        ⟨hpS, y, hyB, j, rfl⟩))).mp hp')
      exact ⟨y, hyB, j, hi'M, g, hgM, hg, rfl⟩
    · rintro ⟨y, hyB, j, hjM, g, hgM, hg, rfl⟩
      have hpM := pair_mem (transM hB hyB) hjM
      exact ⟨ZFSet.mem_sep.mpr ⟨hY _ hpM ⟨y, transM hB hyB, hyB, j, hjM, g, hgM, hg,
        (pair_abs hpM).mpr rfl⟩, y, transM hB hyB, hBA hyB, j, hjM, g, hgM, hg,
        (pair_abs hpM).mpr rfl⟩, y, hyB, j, rfl⟩
  have hi_mem : ∀ {α}, α ∈ i ↔ ∃ y ∈ B, ∃ j ∈ M, ∃ g ∈ M,
      isOrdIsoMap M A r y j g ∧ α = j := fun {α} ↦ by
    rw [mem_zfRange_iff]
    constructor
    · rintro ⟨y, hyf⟩
      obtain ⟨y', hy'B, j, hjM, g, hgM, hg, heq⟩ := hf_mem.mp hyf
      exact ⟨y', hy'B, j, hjM, g, hgM, hg, (ZFSet.pair_inj.mp heq).2⟩
    · rintro ⟨y, hyB, j, hjM, g, hgM, hg, rfl⟩
      exact ⟨y, hf_mem.mpr ⟨y, hyB, α, hjM, g, hgM, hg, rfl⟩⟩
  have hiOrd : i.IsOrdinal := by
    rw [ZFSet.isOrdinal_iff_forall_mem_isTransitive]
    refine ⟨fun α hα β hβα ↦ ?_, fun α hα ↦ ?_⟩
    · obtain ⟨y, hyB, j, hjM, g, hgM, hg, rfl⟩ := hi_mem.mp hα
      obtain ⟨hiso, _⟩ := isOrdIsoMap_to_iso hlin hA (transM hB hyB) hjM hgM hg
      obtain ⟨u, hpu, _⟩ := hiso.2.1.2 β hβα
      have hu_pred : u ∈ predSet A r y := (ZFSet.pair_mem_prod.mp (hiso.2.1.1 hpu)).2
      obtain ⟨huA, huy⟩ := mem_predSet_iff.mp hu_pred
      have huB := hdown y hyB u huA huy
      obtain ⟨ju, hjuM, gu, hguM, hgu⟩ := hex u huB
      have hlt := isOrdIsoMap_pair_mem_of_lt htr hlin hA huA (hBA hyB) huy
        hjuM hjM hguM hgM hgu hg
      have hβ_eq : ju = β := by
        rcases (hiso.1.mem hlt.1).mem_trichotomous (hiso.1.mem hβα) with h1 | rfl | h2
        · exact (ZFSet.mem_irrefl ju ((hiso.2.2.2 ju hlt.1 ju hlt.1 u hu_pred u hu_pred
            (pair_mem_zfConverse_iff.mpr hlt.2) (pair_mem_zfConverse_iff.mpr hlt.2)).mpr
            ((hiso.2.2.2 ju hlt.1 β hβα u hu_pred u hu_pred
              (pair_mem_zfConverse_iff.mpr hlt.2) hpu).mp h1))).elim
        · rfl
        · exact (ZFSet.mem_irrefl β ((hiso.2.2.2 β hβα β hβα u hu_pred u hu_pred hpu hpu).mpr
            ((hiso.2.2.2 β hβα ju hlt.1 u hu_pred u hu_pred
              hpu (pair_mem_zfConverse_iff.mpr hlt.2)).mp h2))).elim
      exact hi_mem.mpr ⟨u, huB, ju, hjuM, gu, hguM, hgu, hβ_eq.symm⟩
    · obtain ⟨y, hyB, j, hjM, g, hgM, hg, rfl⟩ := hi_mem.mp hα
      exact (isOrdIsoMap_to_iso hlin hA (transM hB hyB) hjM hgM hg).1.1.isTransitive
  refine ⟨i, zfRange_mem hfM, f, hfM, ⟨hiOrd, ⟨fun p hp ↦ ?_, fun α hα ↦ ?_⟩, fun y hyB ↦ ?_,
    fun _ _ _ _ _ _ _ _ h1 h2 ↦ ?_⟩, fun p hp ↦
      let ⟨y, _, j, _, _, _, _, heq⟩ := hf_mem.mp hp; ⟨y, j, heq⟩⟩
  · obtain ⟨y, _, rfl, hpf⟩ := mem_zfConverse_iff.mp hp
    have hyB := let ⟨y', hy', _, _, _, _, _, heq⟩ := hf_mem.mp hpf; (ZFSet.pair_inj.mp heq).1 ▸ hy'
    exact ZFSet.pair_mem_prod.mpr ⟨mem_zfRange_iff.mpr ⟨y, hpf⟩, hyB⟩
  · obtain ⟨y, hyB, j, hjM, g, hgM, hg, rfl⟩ := hi_mem.mp hα
    refine ⟨y, pair_mem_zfConverse_iff.mpr (hf_mem.mpr ⟨y, hyB, α, hjM, g, hgM, hg, rfl⟩),
      fun y' hy' ↦ ?_⟩
    obtain ⟨y'', hy''B, j', hj'M, g', hg'M, hg', heq⟩ :=
      hf_mem.mp (pair_mem_zfConverse_iff.mp hy')
    obtain ⟨hy_eq, hj_eq⟩ := ZFSet.pair_inj.mp heq
    rw [← hy_eq] at hy''B hg'
    rw [← hj_eq] at hj'M hg'
    rcases hlin y' (hBA hy''B) y (hBA hyB) with hr1 | rfl | hr2
    · exact (ZFSet.mem_irrefl α (isOrdIsoMap_pair_mem_of_lt htr hlin hA (hBA hy''B) (hBA hyB)
        hr1 hj'M hjM hg'M hgM hg' hg).1).elim
    · rfl
    · exact (ZFSet.mem_irrefl α (isOrdIsoMap_pair_mem_of_lt htr hlin hA (hBA hyB) (hBA hy''B)
        hr2 hjM hj'M hgM hg'M hg hg').1).elim
  · obtain ⟨j, hjM, g, hgM, hg⟩ := hex y hyB
    exact ⟨j, hi_mem.mpr ⟨y, hyB, j, hjM, g, hgM, hg, rfl⟩,
      pair_mem_zfConverse_iff.mpr (hf_mem.mpr ⟨y, hyB, j, hjM, g, hgM, hg, rfl⟩)⟩
  · obtain ⟨u1, hu1B, j1, hj1M, g1, hg1M, hg1, heq1⟩ := hf_mem.mp (pair_mem_zfConverse_iff.mp h1)
    obtain ⟨u2, hu2B, j2, hj2M, g2, hg2M, hg2, heq2⟩ := hf_mem.mp (pair_mem_zfConverse_iff.mp h2)
    obtain ⟨hu1, hj1⟩ := ZFSet.pair_inj.mp heq1
    obtain ⟨hu2, hj2⟩ := ZFSet.pair_inj.mp heq2
    rw [hj1, hj2, hu1, hu2]
    constructor
    · intro h12
      rcases hlin u1 (hBA hu1B) u2 (hBA hu2B) with hr1 | heq | hr2
      · exact hr1
      · subst heq
        exact (ZFSet.mem_irrefl j1 ((isOrdIsoMap_unique hlin hA (transM hB hu1B) hj1M hj2M
          hg1M hg2M hg1 hg2).1 ▸ h12)).elim
      · exact (ZFSet.mem_asymm h12 (isOrdIsoMap_pair_mem_of_lt htr hlin hA (hBA hu2B) (hBA hu1B)
          hr2 hj2M hj1M hg2M hg1M hg2 hg1).1).elim
    · exact fun hr12 ↦ (isOrdIsoMap_pair_mem_of_lt htr hlin hA (hBA hu1B) (hBA hu2B)
        hr12 hj1M hj2M hg1M hg2M hg1 hg2).1

private lemma exists_ordIso_of_wellordered {M : ZFClass.{u}} [hMB : IsMBasic M]
    {A r : ZFSet.{u}} (hwo : wellordered M A r) (hA : A ∈ M) (hr : r ∈ M) :
    ∃ i ∈ M, ∃ f ∈ M, ZFSet.IsZFOrdRelIso f i A r := by
  have htr : zfTransRel A r := (transitiveRel_abs hA).mp hwo.1
  have hlin : zfLinearRel A r := (linearRel_abs hA).mp hwo.2.1
  have hex : ∀ x ∈ A, ∃ i ∈ M, ∃ f ∈ M, isOrdIsoMap M A r x i f := fun x hxA ↦ by
    refine wfIndRel_aux hxA hwo.2.2 hA
      (sep_mem_of_separationAx (hMB.ordIsoSep A hA r hr) hA) fun y hyA hyM ih ↦ ?_
    obtain ⟨i, hiM, f, hfM, hiso, hfrel⟩ := build_ordIso_on_downwardClosed hA hr htr hlin
      (predSet_mem hA hr hyM) ZFSet.sep_subset (fun u hu v hv huv ↦
        mem_predSet_iff.mpr ⟨hv, htr v hv u (mem_predSet_iff.mp hu).1 y hyA huv
          (mem_predSet_iff.mp hu).2⟩) (fun u hu ↦ ih u (mem_predSet_iff.mp hu).1
            (mem_predSet_iff.mp hu).2)
    exact ⟨i, hiM, f, hfM, iso_to_isOrdIsoMap hA hyM hiM hfM hfrel hiso⟩
  obtain ⟨i, hiM, f, hfM, hiso, _⟩ :=
    build_ordIso_on_downwardClosed hA hr htr hlin hA (fun _ h ↦ h) (fun _ _ _ huA _ ↦ huA) hex
  exact ⟨i, hiM, zfConverse f, zfConverse_mem hfM, hiso⟩

private lemma zfWellOrd_of_isZFOrdRelIso {f i A r : ZFSet.{u}}
    (h : ZFSet.IsZFOrdRelIso f i A r) : zfWellOrd A r := by
  rcases h with ⟨hiOrd, hf, hsurj, hord⟩
  refine ⟨fun x hx y hy z hz hxy hyz ↦ ?_, fun x hx y hy ↦ ?_, fun X hXne hXA ↦ ?_⟩
  · obtain ⟨α, hα, hαx⟩ := hsurj x hx; obtain ⟨β, hβ, hβy⟩ := hsurj y hy
    obtain ⟨γ, hγ, hγz⟩ := hsurj z hz
    exact (hord α hα γ hγ x hx z hz hαx hγz).mp (hiOrd.mem_trans'
      ((hord α hα β hβ x hx y hy hαx hβy).mpr hxy)
      ((hord β hβ γ hγ y hy z hz hβy hγz).mpr hyz) hγ)
  · obtain ⟨α, hα, hαx⟩ := hsurj x hx; obtain ⟨β, hβ, hβy⟩ := hsurj y hy
    rcases (hiOrd.mem hα).mem_trichotomous (hiOrd.mem hβ) with hlt | rfl | hgt
    · exact Or.inl ((hord α hα β hβ x hx y hy hαx hβy).mp hlt)
    · exact Or.inr (Or.inl ((hf.2 α hα).unique hαx hβy))
    · exact Or.inr (Or.inr ((hord β hβ α hα y hy x hx hβy hαx).mp hgt))
  · obtain ⟨x₀, hx₀⟩ := (ZFSet.eq_empty_or_nonempty X).resolve_left hXne
    obtain ⟨α₀, hα₀, hpx₀⟩ := hsurj x₀ (hXA hx₀)
    obtain ⟨α, ⟨hαi, x, hxX, hpx⟩, hmin⟩ := ZFSet.mem_wf.has_min
      {α : ZFSet.{u} | α ∈ i ∧ ∃ x ∈ X, ZFSet.pair α x ∈ f} ⟨α₀, hα₀, x₀, hx₀, hpx₀⟩
    exact ⟨x, hxX, fun ⟨z, hzX, hzx⟩ ↦ let ⟨β, hβi, hpz⟩ := hsurj z (hXA hzX)
      hmin β ⟨hβi, z, hzX, hpz⟩
        ((hord β hβi α hαi z (hXA hzX) x (hXA hxX) hpz hpx).mpr hzx)⟩

/-- Kunen Theorem IV 5.4: well-ordering is absolute for `IsMBasic` models. -/
theorem wellordered_abs {M : ZFClass.{u}} [IsMBasic M] {A r : ZFSet.{u}}
    (hA : A ∈ M) (hr : r ∈ M) : wellordered M A r ↔ zfWellOrd A r :=
  ⟨fun hwo ↦ let ⟨_, _, _, _, hiso⟩ := exists_ordIso_of_wellordered hwo hA hr
    zfWellOrd_of_isZFOrdRelIso hiso, wellordered_of_zfWellOrd⟩

/-- Canonical von Neumann ordinal order-type of `(A, r)` when `zfWellOrd A r` holds, else `∅`. -/
noncomputable def zfOrdertype (A r : ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact if h : ∃ i f : ZFSet.{u}, ZFSet.IsZFOrdRelIso f i A r then
    Classical.choose h else ∅

/-- `zfOrdertype A r` is always a von Neumann ordinal. -/
theorem isOrdinal_zfOrdertype (A r : ZFSet.{u}) : (zfOrdertype A r).IsOrdinal := by
  classical
  unfold zfOrdertype
  split_ifs with h
  · exact (Classical.choose_spec h).choose_spec.1
  · exact ZFSet.isOrdinal_empty

/-- If `zfWellOrd A r`, then `zfOrdertype A r` is order-isomorphic to `(A, r)`. -/
theorem exists_isZFOrdRelIso_zfOrdertype {A r : ZFSet.{u}} (hwo : zfWellOrd A r) :
    ∃ f : ZFSet.{u}, ZFSet.IsZFOrdRelIso f (zfOrdertype A r) A r := by
  classical
  obtain ⟨i, _, f, _, hiso⟩ := exists_ordIso_of_wellordered
    (wellordered_of_zfWellOrd (M := (Set.univ : ZFClass.{u})) hwo) (Set.mem_univ A) (Set.mem_univ r)
  have hex : ∃ j g : ZFSet.{u}, ZFSet.IsZFOrdRelIso g j A r := ⟨i, f, hiso⟩
  simp only [zfOrdertype, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

/-- `IsMBasic` models are closed under `zfOrdertype`. -/
theorem zfOrdertype_mem {M : ZFClass.{u}} [IsMBasic M] {A r : ZFSet.{u}}
    (hwo : wellordered M A r) (hA : A ∈ M) (hr : r ∈ M) : zfOrdertype A r ∈ M := by
  classical
  obtain ⟨i, hiM, f, _, hiso⟩ := exists_ordIso_of_wellordered hwo hA hr
  have hex : ∃ j g : ZFSet.{u}, ZFSet.IsZFOrdRelIso g j A r := ⟨i, f, hiso⟩
  obtain ⟨g, hg⟩ := Classical.choose_spec hex
  simp only [zfOrdertype, hex, ↓reduceDIte, (hg.unique hiso).1]
  exact hiM

/-- Order-type uniqueness / absoluteness: any ordinal `i` order-isomorphic to `(A, r)` equals
`zfOrdertype A r`. -/
theorem ordertype_abs {f i A r : ZFSet.{u}} (hf : ZFSet.IsZFOrdRelIso f i A r) :
    i = zfOrdertype A r := by
  classical
  have hex : ∃ j g : ZFSet.{u}, ZFSet.IsZFOrdRelIso g j A r := ⟨i, f, hf⟩
  obtain ⟨g, hg⟩ := Classical.choose_spec hex
  simp only [zfOrdertype, hex, ↓reduceDIte]
  exact (hf.unique hg).1

end WellOrderings

/-! ### 2. Well-founded recursion absoluteness (§4.2) -/

section WellFoundedRecursion

/-- Global transitivity of a set-relation `r` (`trans(r)`). -/
def zfTransitiveRel (r : ZFSet.{u}) : Prop :=
  ∀ x y z : ZFSet.{u}, ZFSet.pair x y ∈ r → ZFSet.pair y z ∈ r → ZFSet.pair x z ∈ r

/-- Global well-foundedness of a set-relation `r` (`wf(r)`). -/
def zfWellfounded (r : ZFSet.{u}) : Prop :=
  WellFounded (fun x y : ZFSet.{u} ↦ ZFSet.pair x y ∈ r)

/-- Relativized well-foundedness `wellfounded(M, r)`. -/
def wellfounded (M : ZFClass.{u}) (r : ZFSet.{u}) : Prop :=
  ∀ X ∈ M, X ≠ ∅ → ∃ y ∈ X, ¬ ∃ z ∈ X, ZFSet.pair z y ∈ r

/-- Every truly well-founded set-relation is well-founded relative to `M`. -/
theorem wellfounded_of_zfWellfounded {M : ZFClass.{u}} {r : ZFSet.{u}}
    (hwf : zfWellfounded r) : wellfounded M r := fun X _ hne ↦
  let ⟨y, hyX, hmin⟩ := hwf.has_min (X : Set ZFSet.{u})
    ((ZFSet.eq_empty_or_nonempty X).resolve_left hne)
  ⟨y, hyX, fun ⟨z, hzX, hzy⟩ ↦ hmin z hzX hzy⟩

/-- Specification `is_recfun(r, a, H, f)` of a partial recursive function below `a`. -/
def isRecfun (r a : ZFSet.{u}) (H : ZFSet.{u} → ZFSet.{u} → ZFSet.{u})
    (f : ZFSet.{u}) : Prop :=
  ∀ z : ZFSet.{u}, z ∈ f ↔
    ∃ x y, z = ZFSet.pair x y ∧ ZFSet.pair x a ∈ r ∧ y = H x (zfRestrict f (zfPreImage r {x}))

/-- Relativized recursive-function predicate `M_is_recfun(M, MH, r, a, f)`. -/
def mIsRecfun (M : ZFClass.{u}) (MH : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop)
    (r a f : ZFSet.{u}) : Prop :=
  ∀ z ∈ M, z ∈ f ↔
    ∃ x ∈ M, ∃ y ∈ M, ∃ xa ∈ M, ∃ sx ∈ M, ∃ r_sx ∈ M, ∃ f_r_sx ∈ M,
      isPair M x y z ∧ isPair M x a xa ∧ isUpair M x x sx ∧
      isPreImage M r sx r_sx ∧ isRestriction M f r_sx f_r_sx ∧
      xa ∈ r ∧ MH x f_r_sx y

/-- `relation2(M, isF, F)`: `isF` is the relational form of the binary operator `F` on `M`. -/
def relation2 (M : ZFClass.{u}) (isF : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop)
    (F : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) : Prop :=
  ∀ x ∈ M, ∀ y ∈ M, ∀ z ∈ M, isF x y z ↔ z = F x y

/-- Relativized well-founded recursion predicate `is_wfrec(M, MH, r, a, z)`. -/
def isWfrec (M : ZFClass.{u}) (MH : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop)
    (r a z : ZFSet.{u}) : Prop :=
  ∃ f ∈ M, mIsRecfun M MH r a f ∧ MH a f z

private lemma zfFunction_of_isRecfun {r a : ZFSet.{u}}
    {H : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} {f : ZFSet.{u}} (hf : isRecfun r a H f) :
    zfFunction f := fun _ _ _ h1 h2 ↦ by
  obtain ⟨_, _, hp1, _, hy1⟩ := (hf _).mp h1
  obtain ⟨_, _, hp2, _, hy2⟩ := (hf _).mp h2
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hp1
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hp2
  rw [hy1, hy2]

private lemma zfFunction_zfRestrict {f A : ZFSet.{u}} (hf : zfFunction f) :
    zfFunction (zfRestrict f A) := fun x y₁ y₂ h1 h2 ↦
  hf x y₁ y₂ (pair_mem_zfRestrict_iff.mp h1).2 (pair_mem_zfRestrict_iff.mp h2).2

private lemma mem_zfPreImage_singleton_iff {r a x : ZFSet.{u}} :
    x ∈ zfPreImage r {a} ↔ ZFSet.pair x a ∈ r := by
  simp [mem_zfPreImage_iff]

private lemma isRecfun_restrict_of_mem {r a b : ZFSet.{u}}
    {H : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} {f : ZFSet.{u}}
    (htr : zfTransitiveRel r) (hf : isRecfun r a H f) (hba : ZFSet.pair b a ∈ r) :
    isRecfun r b H (zfRestrict f (zfPreImage r {b})) := by
  let g := zfRestrict f (zfPreImage r {b})
  have hsub : ∀ {x}, ZFSet.pair x b ∈ r →
      zfRestrict g (zfPreImage r {x}) = zfRestrict f (zfPreImage r {x}) := fun {x} hxb ↦ by
    ext p
    simp only [mem_zfRestrict_iff, mem_zfPreImage_singleton_iff]
    constructor
    · rintro ⟨hpg, w, hwx, y, hp⟩
      exact ⟨(mem_zfRestrict_iff.mp hpg).1, w, hwx, y, hp⟩
    · rintro ⟨hpf, u, hux, v, hp⟩
      exact ⟨mem_zfRestrict_iff.mpr ⟨hpf, u, mem_zfPreImage_singleton_iff.mpr (htr u x b hux hxb),
        v, hp⟩, u, hux, v, hp⟩
  intro z
  rw [mem_zfRestrict_iff]
  constructor
  · rintro ⟨hzf, x, hxb, y, rfl⟩
    have hxb' := mem_zfPreImage_singleton_iff.mp hxb
    obtain ⟨_, _, heq, _, hy⟩ := (hf _).mp hzf
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq
    exact ⟨x, y, rfl, hxb', by rw [hy, hsub hxb']⟩
  · rintro ⟨x, y, rfl, hxb, rfl⟩
    exact ⟨(hf _).mpr ⟨x, H x (zfRestrict g (zfPreImage r {x})), rfl, htr x b a hxb hba,
      by rw [hsub hxb]⟩, x, mem_zfPreImage_singleton_iff.mpr hxb, _, rfl⟩

/-- Uniqueness of `isRecfun` for truly well-founded relations. -/
theorem isRecfun_unique {r a : ZFSet.{u}} {H : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    {f₁ f₂ : ZFSet.{u}} (hwf : zfWellfounded r)
    (hf1 : isRecfun r a H f₁) (hf2 : isRecfun r a H f₂) : f₁ = f₂ := by
  have hpt : ∀ x y, ZFSet.pair x y ∈ f₁ ↔ ZFSet.pair x y ∈ f₂ := fun x ↦ by
    induction x using hwf.induction with
    | h x ih =>
      intro y
      have hres : zfRestrict f₁ (zfPreImage r {x}) = zfRestrict f₂ (zfPreImage r {x}) := by
        ext p
        simp only [mem_zfRestrict_iff, mem_zfPreImage_singleton_iff]
        exact ⟨fun ⟨hp, u, hux, v, heq⟩ ↦ ⟨heq ▸ (ih u hux v).mp (heq ▸ hp), u, hux, v, heq⟩,
          fun ⟨hp, u, hux, v, heq⟩ ↦ ⟨heq ▸ (ih u hux v).mpr (heq ▸ hp), u, hux, v, heq⟩⟩
      rw [hf1, hf2]
      refine exists₂_congr fun x' y' ↦ and_congr_right fun hp ↦ and_congr_right fun _ ↦ ?_
      obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp hp
      rw [hres]
  ext p
  exact ⟨fun hp ↦ let ⟨x, y, heq, _⟩ := (hf1 p).mp hp; heq ▸ (hpt x y).mp (heq ▸ hp),
    fun hp ↦ let ⟨x, y, heq, _⟩ := (hf2 p).mp hp; heq ▸ (hpt x y).mpr (heq ▸ hp)⟩

/-- Uniqueness of `isRecfun` inside `IsMBasic` models from `wellfounded M r`. -/
theorem isRecfun_unique_mem {M : ZFClass.{u}} [IsMBasic M] {r a : ZFSet.{u}}
    {H : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} {f₁ f₂ : ZFSet.{u}}
    (hwf : wellfounded M r) (hf1M : f₁ ∈ M) (hf2M : f₂ ∈ M)
    (hf1 : isRecfun r a H f₁) (hf2 : isRecfun r a H f₂) : f₁ = f₂ := by
  by_contra hne
  let diff := (f₁ \ f₂) ∪ (f₂ \ f₁)
  let D := zfDomain diff
  have hDM : D ∈ M := zfDomain_mem (union_mem (sdiff_mem hf1M hf2M) (sdiff_mem hf2M hf1M))
  have hDne : D ≠ ∅ := fun hD0 ↦ hne (ZFSet.ext fun p ↦ by
    have hp_not : p ∉ diff := fun hpdiff ↦ by
      rcases ZFSet.mem_union.mp hpdiff with hp1 | hp2
      · obtain ⟨x, y, rfl, _⟩ := (hf1 p).mp (ZFSet.mem_sdiff.mp hp1).1
        exact ZFSet.notMem_empty x (hD0 ▸ mem_zfDomain_iff.mpr ⟨y, hpdiff⟩)
      · obtain ⟨x, y, rfl, _⟩ := (hf2 p).mp (ZFSet.mem_sdiff.mp hp2).1
        exact ZFSet.notMem_empty x (hD0 ▸ mem_zfDomain_iff.mpr ⟨y, hpdiff⟩)
    exact ⟨fun hp ↦ by_contra fun hp2 ↦ hp_not (ZFSet.mem_union.mpr (Or.inl
      (ZFSet.mem_sdiff.mpr ⟨hp, hp2⟩))), fun hp ↦ by_contra fun hp1 ↦
      hp_not (ZFSet.mem_union.mpr (Or.inr (ZFSet.mem_sdiff.mpr ⟨hp, hp1⟩)))⟩)
  obtain ⟨x, hxD, hmin⟩ := hwf D hDM hDne
  have hres : zfRestrict f₁ (zfPreImage r {x}) = zfRestrict f₂ (zfPreImage r {x}) := by
    ext p
    simp only [mem_zfRestrict_iff, mem_zfPreImage_singleton_iff]
    exact ⟨fun ⟨hp, u, hux, v, heq⟩ ↦ ⟨by_contra fun hp2 ↦ hmin ⟨u, mem_zfDomain_iff.mpr ⟨v,
        ZFSet.mem_union.mpr (Or.inl (ZFSet.mem_sdiff.mpr ⟨heq ▸ hp, heq ▸ hp2⟩))⟩, hux⟩,
        u, hux, v, heq⟩,
      fun ⟨hp, u, hux, v, heq⟩ ↦ ⟨by_contra fun hp1 ↦ hmin ⟨u, mem_zfDomain_iff.mpr ⟨v,
        ZFSet.mem_union.mpr (Or.inr (ZFSet.mem_sdiff.mpr ⟨heq ▸ hp, heq ▸ hp1⟩))⟩, hux⟩,
        u, hux, v, heq⟩⟩
  obtain ⟨v, hvdiff⟩ := mem_zfDomain_iff.mp hxD
  rcases ZFSet.mem_union.mp hvdiff with hv1 | hv2
  · obtain ⟨hv1', hv2'⟩ := ZFSet.mem_sdiff.mp hv1
    obtain ⟨x', y', heq, hxa, hy⟩ := (hf1 _).mp hv1'
    obtain ⟨hx_eq, hy_eq⟩ := ZFSet.pair_inj.mp heq
    rw [hx_eq, hy_eq] at hv2'
    exact hv2' ((hf2 _).mpr ⟨x', y', rfl, hxa, by rw [hy, ← hx_eq, hres]⟩)
  · obtain ⟨hv2', hv1'⟩ := ZFSet.mem_sdiff.mp hv2
    obtain ⟨x', y', heq, hxa, hy⟩ := (hf2 _).mp hv2'
    obtain ⟨hx_eq, hy_eq⟩ := ZFSet.pair_inj.mp heq
    rw [hx_eq, hy_eq] at hv1'
    exact hv1' ((hf1 _).mpr ⟨x', y', rfl, hxa, by rw [hy, ← hx_eq, hres]⟩)

/-- Existence of a recursive function `f ∈ M` satisfying `isRecfun r a H f` under `wellfounded M r`.
-/
theorem exists_isRecfun_of_wellfounded {M : ZFClass.{u}} [IsMBasic M]
    {r a : ZFSet.{u}} {H : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    (hwf : wellfounded M r) (htr : zfTransitiveRel r)
    (hsep : SeparationAx M (fun x ↦ ¬ ∃ f ∈ M, isRecfun r x H f))
    (hrep : StrongReplacementAx M (fun x z ↦
      ∃ y ∈ M, ∃ g ∈ M, z = ZFSet.pair x y ∧ isRecfun r x H g ∧ y = H x g))
    (hr : r ∈ M) (ha : a ∈ M)
    (hH : ∀ x ∈ M, ∀ g ∈ M, zfFunction g → H x g ∈ M) :
    ∃ f ∈ M, isRecfun r a H f := by
  by_contra hna
  let X := (insert a (zfPreImage r {a})).sep fun x ↦ ¬ ∃ f ∈ M, isRecfun r x H f
  have hXM : X ∈ M := sep_mem_of_separationAx hsep
    (insert_mem ha (zfPreImage_mem hr (singleton_mem ha)))
  have hXne : X ≠ ∅ := fun h0 ↦
    ZFSet.notMem_empty a (h0 ▸ ZFSet.mem_sep.mpr ⟨ZFSet.mem_insert a _, hna⟩)
  obtain ⟨x, hxX, hmin⟩ := hwf X hXM hXne
  have hxM : x ∈ M := transM hXM hxX
  obtain ⟨hxA, hnx⟩ := ZFSet.mem_sep.mp hxX
  have hpred : ∀ {y}, ZFSet.pair y x ∈ r → ∃ g ∈ M, isRecfun r y H g := fun {y} hyx ↦ by
    have hyA : y ∈ insert a (zfPreImage r {a}) := by
      rcases ZFSet.mem_insert_iff.mp hxA with rfl | hxa
      · exact ZFSet.mem_insert_of_mem _ (mem_zfPreImage_singleton_iff.mpr hyx)
      · exact ZFSet.mem_insert_of_mem _ (mem_zfPreImage_singleton_iff.mpr
          (htr y x a hyx (mem_zfPreImage_singleton_iff.mp hxa)))
    exact by_contra fun hny ↦ hmin ⟨y, ZFSet.mem_sep.mpr ⟨hyA, hny⟩, hyx⟩
  have huniv : Univalent M (zfPreImage r {x}) (fun x z ↦
      ∃ y ∈ M, ∃ g ∈ M, z = ZFSet.pair x y ∧ isRecfun r x H g ∧ y = H x g) := by
    rintro y _ _ z₁ _ z₂ _ ⟨_, _, g₁, hg1M, hz1, hg1, rfl⟩ ⟨_, _, g₂, hg2M, hz2, hg2, rfl⟩
    rw [hz1, hz2, isRecfun_unique_mem hwf hg1M hg2M hg1 hg2]
  obtain ⟨f, hfM, hf⟩ := hrep (zfPreImage r {x}) (zfPreImage_mem hr (singleton_mem hxM)) huniv
  have hres_eq : ∀ {y g}, ZFSet.pair y x ∈ r → g ∈ M → isRecfun r y H g →
      g = zfRestrict f (zfPreImage r {y}) := by
    intro y g hyx hgM hg
    ext p
    rw [mem_zfRestrict_iff]
    constructor
    · intro hpg
      obtain ⟨w, u, rfl, hwy, rfl⟩ := (hg _).mp hpg
      have hwx : ZFSet.pair w x ∈ r := htr w y x hwy hyx
      have hwM := (pair_mem_iff.mp (transM hr hwx)).1
      let gw := zfRestrict g (zfPreImage r {w})
      have hgwM : gw ∈ M := zfRestrict_mem hgM (zfPreImage_mem hr (singleton_mem hwM))
      have hgw : isRecfun r w H gw := isRecfun_restrict_of_mem htr hg hwy
      have huM := hH w hwM gw hgwM (zfFunction_of_isRecfun hgw)
      exact ⟨(hf _ (pair_mem hwM huM)).mpr ⟨w, hwM, mem_zfPreImage_singleton_iff.mpr hwx,
        H w gw, huM, gw, hgwM, rfl, hgw, rfl⟩, w, mem_zfPreImage_singleton_iff.mpr hwy, _, rfl⟩
    · rintro ⟨hpf, w, hwy, u, rfl⟩
      have hwy' := mem_zfPreImage_singleton_iff.mp hwy
      obtain ⟨w', hw'M, _, _, _, g', hg'M, heq, hg', rfl⟩ := (hf _ (transM hfM hpf)).mp hpf
      obtain ⟨hw_eq, hu_eq⟩ := ZFSet.pair_inj.mp heq
      let gw := zfRestrict g (zfPreImage r {w})
      have hgwM : gw ∈ M := zfRestrict_mem hgM (zfPreImage_mem hr (singleton_mem (hw_eq ▸ hw'M)))
      have hgw : isRecfun r w H gw := isRecfun_restrict_of_mem htr hg hwy'
      rw [← hw_eq] at hg' hu_eq
      rw [isRecfun_unique_mem hwf hg'M hgwM hg' hgw] at hu_eq
      exact (hg _).mpr ⟨w, u, rfl, hwy', hu_eq⟩
  refine hnx ⟨f, hfM, fun z ↦ ?_⟩
  constructor
  · intro hzf
    obtain ⟨y, _, hyD, _, _, g, hgM, hz, hg, rfl⟩ := (hf _ (transM hfM hzf)).mp hzf
    have hyx := mem_zfPreImage_singleton_iff.mp hyD
    exact ⟨y, H y g, hz, hyx, by rw [← hres_eq hyx hgM hg]⟩
  · rintro ⟨y, v, rfl, hyx, rfl⟩
    obtain ⟨g, hgM, hg⟩ := hpred hyx
    have hyM := (pair_mem_iff.mp (transM hr hyx)).1
    have hvg : H y (zfRestrict f (zfPreImage r {y})) = H y g := by rw [← hres_eq hyx hgM hg]
    have huM : H y g ∈ M := hH y hyM g hgM (zfFunction_of_isRecfun hg)
    rw [hvg]
    exact (hf _ (pair_mem hyM huM)).mpr ⟨y, hyM, mem_zfPreImage_singleton_iff.mpr hyx, H y g,
      huM, g, hgM, rfl, hg, rfl⟩

private lemma mIsRecfun_witness_abs {M : ZFClass.{u}} [IsMBasic M]
    {MH : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    {H : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} {r a f z x y : ZFSet.{u}}
    (hr : r ∈ M) (hf : f ∈ M) (hrel : relation2 M MH H) (hzM : z ∈ M)
    (hxM : x ∈ M) (hyM : y ∈ M)
    (hw : ∃ xa ∈ M, ∃ sx ∈ M, ∃ r_sx ∈ M, ∃ f_r_sx ∈ M,
      isPair M x y z ∧ isPair M x a xa ∧ isUpair M x x sx ∧
      isPreImage M r sx r_sx ∧ isRestriction M f r_sx f_r_sx ∧ xa ∈ r ∧ MH x f_r_sx y) :
    z = ZFSet.pair x y ∧ ZFSet.pair x a ∈ r ∧ y = H x (zfRestrict f (zfPreImage r {x})) := by
  obtain ⟨xa, hxaM, sx, hsxM, r_sx, hrsxM, f_r_sx, hfrsxM,
    hpz, hpxa, hsx, hrsx, hfrsx, hxr, hMH⟩ := hw
  have hsx_eq : sx = {x} := by rw [(upair_abs hsxM).mp hsx]; ext; simp
  have hrsx_eq : r_sx = zfPreImage r {x} := hsx_eq ▸ (preImage_abs hr hsxM hrsxM).mp hrsx
  have hfrsx_eq : f_r_sx = zfRestrict f (zfPreImage r {x}) :=
    hrsx_eq ▸ (restriction_abs hf hrsxM hfrsxM).mp hfrsx
  exact ⟨(pair_abs hzM).mp hpz, (pair_abs hxaM).mp hpxa ▸ hxr,
    hfrsx_eq ▸ (hrel x hxM f_r_sx hfrsxM y hyM).mp hMH⟩

/-- Absoluteness of `mIsRecfun` inside `IsMBasic` models. -/
theorem mIsRecfun_abs {M : ZFClass.{u}} [IsMBasic M]
    {MH : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    {H : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} {r a f : ZFSet.{u}}
    (hH : ∀ x ∈ M, ∀ g ∈ M, zfFunction g → H x g ∈ M)
    (hr : r ∈ M) (hf : f ∈ M) (hrel : relation2 M MH H) :
    mIsRecfun M MH r a f ↔ isRecfun r a H f := by
  have mk_w : ∀ {x y}, ZFSet.pair x y ∈ M → ZFSet.pair x a ∈ r →
      y = H x (zfRestrict f (zfPreImage r {x})) →
      ∃ x' ∈ M, ∃ y' ∈ M, ∃ xa ∈ M, ∃ sx ∈ M, ∃ r_sx ∈ M, ∃ f_r_sx ∈ M,
        isPair M x' y' (ZFSet.pair x y) ∧ isPair M x' a xa ∧ isUpair M x' x' sx ∧
        isPreImage M r sx r_sx ∧ isRestriction M f r_sx f_r_sx ∧ xa ∈ r ∧ MH x' f_r_sx y' := by
    intro x y hpM hxa hy
    obtain ⟨hxM, hyM⟩ := pair_mem_iff.mp hpM
    have hxaM := transM hr hxa; have hsxM := singleton_mem hxM
    have hrsxM := zfPreImage_mem hr hsxM; have hfrsxM := zfRestrict_mem hf hrsxM
    exact ⟨x, hxM, y, hyM, _, hxaM, {x}, hsxM, _, hrsxM, _, hfrsxM,
      (pair_abs hpM).mpr rfl, (pair_abs hxaM).mpr rfl, (upair_abs hsxM).mpr (by ext; simp),
      (preImage_abs hr hsxM hrsxM).mpr rfl, (restriction_abs hf hrsxM hfrsxM).mpr rfl, hxa,
      (hrel x hxM _ hfrsxM y hyM).mpr hy⟩
  constructor
  · intro hm
    have hf_fun : zfFunction f := fun x y₁ y₂ h1 h2 ↦ by
      obtain ⟨x1, hx1M, y1, hy1M, hw1⟩ := (hm _ (transM hf h1)).mp h1
      obtain ⟨x2, hx2M, y2, hy2M, hw2⟩ := (hm _ (transM hf h2)).mp h2
      obtain ⟨heq1, _, hy1⟩ := mIsRecfun_witness_abs hr hf hrel (transM hf h1) hx1M hy1M hw1
      obtain ⟨heq2, _, hy2⟩ := mIsRecfun_witness_abs hr hf hrel (transM hf h2) hx2M hy2M hw2
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq1
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq2
      rw [hy1, hy2]
    intro z
    constructor
    · intro hzf
      obtain ⟨x, hxM, y, hyM, hw⟩ := (hm z (transM hf hzf)).mp hzf
      exact ⟨x, y, mIsRecfun_witness_abs hr hf hrel (transM hf hzf) hxM hyM hw⟩
    · rintro ⟨x, y, rfl, hxa, rfl⟩
      have hxM := (pair_mem_iff.mp (transM hr hxa)).1
      have hfrsxM := zfRestrict_mem hf (zfPreImage_mem hr (singleton_mem hxM))
      have hyM := hH x hxM _ hfrsxM (zfFunction_zfRestrict hf_fun)
      exact (hm _ (pair_mem hxM hyM)).mpr (mk_w (pair_mem hxM hyM) hxa rfl)
  · intro his z hzM
    have hf_fun : zfFunction f := zfFunction_of_isRecfun his
    refine ⟨fun hzf ↦ ?_, fun ⟨x, hxM, y, hyM, hw⟩ ↦ ?_⟩
    · obtain ⟨x, _, rfl, hxa, rfl⟩ := (his z).mp hzf
      exact mk_w hzM hxa rfl
    · obtain ⟨heq, hxa, hy⟩ := mIsRecfun_witness_abs hr hf hrel hzM hxM hyM hw
      exact (his z).mpr ⟨x, y, heq, hxa, hy⟩

/-- Absoluteness of `isWfrec` inside `IsMBasic` models. -/
theorem isWfrec_abs {M : ZFClass.{u}} [IsMBasic M]
    {MH : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    {H : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} {r a z : ZFSet.{u}}
    (hH : ∀ x ∈ M, ∀ g ∈ M, zfFunction g → H x g ∈ M)
    (hr : r ∈ M) (ha : a ∈ M) (hz : z ∈ M) (hrel : relation2 M MH H) :
    isWfrec M MH r a z ↔ ∃ g ∈ M, isRecfun r a H g ∧ z = H a g :=
  exists_congr fun g ↦ and_congr_right fun hgM ↦ by
    rw [mIsRecfun_abs hH hr hgM hrel, hrel a ha g hgM z hz]

end WellFoundedRecursion

/-! ### 3. Transitive closures and `zfWfrec` (§4.3) -/

section TransitiveClosuresAndWfrec

/-- Finitary sequence characterization `rtrancl_alt(A, r)` of the reflexive-transitive closure. -/
def rtranclAlt (A r : ZFSet.{u}) : ZFSet.{u} :=
  (A.prod A).sep fun p ↦
    ∃ n ∈ ZFSet.omega, ∃ f ∈ ZFSet.funs (zfSucc n) A,
      (∃ x y, p = ZFSet.pair x y ∧ zfApply f ∅ = x ∧ zfApply f n = y) ∧
      (∀ i ∈ n, ZFSet.pair (zfApply f i) (zfApply f (zfSucc i)) ∈ r)

/-- Membership characterization for `rtranclAlt A r`. -/
theorem mem_rtranclAlt_iff {A r p : ZFSet.{u}} :
    p ∈ rtranclAlt A r ↔ p ∈ A.prod A ∧
      ∃ n ∈ ZFSet.omega, ∃ f ∈ ZFSet.funs (zfSucc n) A,
        (∃ x y, p = ZFSet.pair x y ∧ zfApply f ∅ = x ∧ zfApply f n = y) ∧
        (∀ i ∈ n, ZFSet.pair (zfApply f i) (zfApply f (zfSucc i)) ∈ r) :=
  ZFSet.mem_sep

/-- Reflexive-transitive closure `r^*` via `rtranclAlt (zfField r) r`. -/
def zfRtrancl (r : ZFSet.{u}) : ZFSet.{u} :=
  rtranclAlt (zfField r) r

/-- Transitive closure `r^+` via `r O r^*`. -/
def zfTrancl (r : ZFSet.{u}) : ZFSet.{u} :=
  zfCompRel r (zfRtrancl r)

/-- Bridge between `zfRtrancl r` and Mathlib's `Relation.ReflTransGen`. -/
theorem pair_mem_zfRtrancl_iff {r x y : ZFSet.{u}} :
    ZFSet.pair x y ∈ zfRtrancl r ↔
      x ∈ zfField r ∧ y ∈ zfField r ∧
        Relation.ReflTransGen (fun u v ↦ ZFSet.pair u v ∈ r) x y := by
  let R : ZFSet.{u} → ZFSet.{u} → Prop := fun u v ↦ ZFSet.pair u v ∈ r
  constructor
  · intro hp
    obtain ⟨hprod, n, hn, f, _, ⟨x', y', heq, h0, hn_val⟩, hstep⟩ := mem_rtranclAlt_iff.mp hp
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq
    obtain ⟨hxF, hyF⟩ := ZFSet.pair_mem_prod.mp hprod
    obtain ⟨k, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hn
    have hpath : ∀ m ≤ k, Relation.ReflTransGen R x (zfApply f (ZFSet.zfNat m)) := by
      intro m hm
      induction m with
      | zero => rw [ZFSet.zfNat_zero, h0]
      | succ m ih =>
        exact (ih (Nat.le_of_succ_le hm)).tail (zfSucc_zfNat m ▸ hstep _
          (ZFSet.zfNat_mem_zfNat_iff.mpr (Nat.lt_of_succ_le hm)))
    exact ⟨hxF, hyF, hn_val ▸ hpath k le_rfl⟩
  · rintro ⟨hxF, hyF, hrtg⟩
    have hbuild : ∀ {z}, Relation.ReflTransGen R x z → ∃ k : ℕ, ∃ g : ℕ → ZFSet.{u},
        g 0 = x ∧ g k = z ∧ (∀ i ≤ k, g i ∈ zfField r) ∧
        ∀ i < k, ZFSet.pair (g i) (g (i + 1)) ∈ r := by
      intro z hz
      induction hz with
      | refl => exact ⟨0, fun _ ↦ x, rfl, rfl, fun _ _ ↦ hxF, fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩
      | @tail b c _ hbc ih =>
        obtain ⟨k, g, hg0, hgk, hgf, hgstep⟩ := ih
        refine ⟨k + 1, fun i ↦ if i ≤ k then g i else c, ?_, ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
        · have h0 : 0 ≤ k := Nat.zero_le k; simp only [h0, ↓reduceIte, hg0]
        · have hk : ¬(k + 1 ≤ k) := Nat.not_succ_le_self k; simp only [hk, ↓reduceIte]
        · dsimp only; split_ifs with hle
          · exact hgf i hle
          · exact mem_zfField_iff.mpr (Or.inr ⟨b, hbc⟩)
        · have hi' : i ≤ k := Nat.lt_succ_iff.mp hi
          simp only [hi', ↓reduceIte]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · have hi1 : i + 1 ≤ k := hlt; simp only [hi1, ↓reduceIte]; exact hgstep i hlt
          · have hi1 : ¬(i + 1 ≤ i) := Nat.not_succ_le_self i
            simp only [hi1, ↓reduceIte, hgk]; exact hbc
    obtain ⟨k, g, hg0, hgk, hgf, hgstep⟩ := hbuild hrtg
    let f := ZFSet.mkFnPrefix (k + 1) g
    have hf_apply : ∀ i < k + 1, zfApply f (ZFSet.zfNat.{u} i) = g i := fun i hi ↦
      zfApply_eq_of_pair_mem (ZFSet.pair_mem_mkFnPrefix_iff.mpr ⟨hi, rfl⟩) fun _ h ↦
        (ZFSet.pair_mem_mkFnPrefix_iff.mp h).2
    have hf_funs : f ∈ ZFSet.funs (zfSucc (ZFSet.zfNat.{u} k)) (zfField r) := by
      rw [zfSucc_zfNat, ZFSet.mem_funs]
      refine ⟨fun p hp ↦ ?_, fun u hu ↦ ?_⟩
      · obtain ⟨i, hi, rfl⟩ := ZFSet.mem_mkFnPrefix_iff.mp hp
        exact ZFSet.pair_mem_prod.mpr
          ⟨ZFSet.zfNat_mem_zfNat_iff.mpr hi, hgf i (Nat.lt_succ_iff.mp hi)⟩
      · obtain ⟨i, hi, rfl⟩ := ZFSet.mem_zfNat_iff.mp hu
        exact ⟨g i, ZFSet.pair_mem_mkFnPrefix_iff.mpr ⟨hi, rfl⟩,
          fun w hw ↦ (ZFSet.pair_mem_mkFnPrefix_iff.mp hw).2⟩
    refine mem_rtranclAlt_iff.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hxF, hyF⟩, ZFSet.zfNat k,
      ZFSet.zfNat_mem_omega k, f, hf_funs, ⟨x, y, rfl, ?_, ?_⟩, fun i hi ↦ ?_⟩
    · rw [← ZFSet.zfNat_zero, hf_apply 0 (Nat.zero_lt_succ k), hg0]
    · rw [hf_apply k (Nat.lt_succ_self k), hgk]
    · obtain ⟨j, hj, rfl⟩ := ZFSet.mem_zfNat_iff.mp hi
      rw [zfSucc_zfNat, hf_apply j (Nat.lt_succ_of_lt hj), hf_apply (j + 1) (Nat.succ_lt_succ hj)]
      exact hgstep j hj

/-- Bridge between `zfTrancl r` and Mathlib's `Relation.TransGen`. -/
theorem pair_mem_zfTrancl_iff {r x z : ZFSet.{u}} :
    ZFSet.pair x z ∈ zfTrancl r ↔ Relation.TransGen (fun u v ↦ ZFSet.pair u v ∈ r) x z := by
  rw [zfTrancl, pair_mem_zfCompRel_iff, Relation.TransGen.tail'_iff]
  refine ⟨fun ⟨y, hxy, hyz⟩ ↦ ⟨y, (pair_mem_zfRtrancl_iff.mp hxy).2.2, hyz⟩,
    fun ⟨y, hxy, hyz⟩ ↦ ?_⟩
  have hyF : y ∈ zfField r := mem_zfField_iff.mpr (Or.inl ⟨z, hyz⟩)
  have hxF : x ∈ zfField r := by
    rcases hxy.cases_head with rfl | ⟨w, hxw, _⟩
    exacts [hyF, mem_zfField_iff.mpr (Or.inl ⟨w, hxw⟩)]
  exact ⟨y, pair_mem_zfRtrancl_iff.mpr ⟨hxF, hyF, hxy⟩, hyz⟩

/-- `zfTrancl r` is transitive. -/
theorem zfTransitiveRel_zfTrancl (r : ZFSet.{u}) : zfTransitiveRel (zfTrancl r) := by
  intro x y z hxy hyz
  rw [pair_mem_zfTrancl_iff] at hxy hyz ⊢
  exact hxy.trans hyz

/-- The transitive closure of a well-founded relation is well-founded. -/
theorem zfWf_zfTrancl {r : ZFSet.{u}} (hwf : zfWellfounded r) :
    zfWellfounded (zfTrancl r) :=
  hwf.transGen.mono fun _ _ h ↦ pair_mem_zfTrancl_iff.mp h

/-- Relativized reflexive-transitive closure `rtran_closure(M, r, s)`. -/
def isRtranClosure (M : ZFClass.{u}) (r s : ZFSet.{u}) : Prop :=
  ∀ A ∈ M, isField M r A → ∀ p ∈ M, p ∈ s ↔ isRtranClosureMem M A r p

/-- Relativized transitive closure `tran_closure(M, r, t)`. -/
def isTranClosure (M : ZFClass.{u}) (r t : ZFSet.{u}) : Prop :=
  ∃ s ∈ M, isRtranClosure M r s ∧ isComposition M r s t

section ClosureAbsoluteness

variable {M : ZFClass.{u}} [hMB : IsMBasic M]

private lemma isRtranClosureMem_abs {A r p : ZFSet.{u}} (hA : A ∈ M) (hp : p ∈ M) :
    isRtranClosureMem M A r p ↔ p ∈ rtranclAlt A r := by
  rw [mem_rtranclAlt_iff]
  constructor
  · rintro ⟨nnat, hnnat, n, hnM, n', hn'M, hom, hn_in, hsucc, f, hfM, htf,
      ⟨x, hxM, y, hyM, zero, hzeroM, hp_pair, hzero, hfx, hfy⟩, hstep⟩
    rw [omega_abs hnnat] at hom; subst hom
    rw [successor_abs hnM hn'M] at hsucc; subst hsucc
    rw [typedFunction_abs (succ_mem hnM) hA hfM] at htf
    rw [empty_abs hzeroM] at hzero; subst hzero
    rw [pair_abs hp] at hp_pair; subst hp_pair
    rw [funApply_abs hfM empty_mem hxM] at hfx
    rw [funApply_abs hfM hnM hyM] at hfy
    obtain ⟨k, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hn_in
    have h0_mem : (∅ : ZFSet.{u}) ∈ zfSucc (ZFSet.zfNat.{u} k) := by
      rw [← ZFSet.zfNat_zero, zfSucc_zfNat]
      exact ZFSet.zfNat_mem_zfNat_iff.mpr (Nat.zero_lt_succ k)
    refine ⟨ZFSet.pair_mem_prod.mpr ⟨hfx ▸ (pair_zfApply_mem_of_isFunc htf h0_mem).2,
      hfy ▸ (pair_zfApply_mem_of_isFunc htf (ZFSet.mem_insert _ _)).2⟩,
      ZFSet.zfNat k, hn_in, f, ZFSet.mem_funs.mpr htf, ⟨x, y, rfl, hfx.symm, hfy.symm⟩,
      fun i hi ↦ ?_⟩
    obtain ⟨fj, hfjM, sj, hsjM, fsj, hfsjM, ffp, hffpM, hfj, hsj, hfsj, hffp, hffpr⟩ :=
      hstep i (transM hnM hi) hi
    have hiM := transM hnM hi
    rw [funApply_abs hfM hiM hfjM] at hfj
    rw [successor_abs hiM hsjM] at hsj; subst hsj
    rw [funApply_abs hfM (succ_mem hiM) hfsjM] at hfsj
    rw [pair_abs hffpM] at hffp
    rw [← hfj, ← hfsj, ← hffp]
    exact hffpr
  · rintro ⟨_, n, hn_om, f, hf_funs, ⟨x, y, rfl, rfl, rfl⟩, hstep⟩
    obtain ⟨k, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hn_om
    have hsucc_om : zfSucc (ZFSet.zfNat.{u} k) ∈ ZFSet.omega := by
      rw [zfSucc_zfNat]; exact ZFSet.zfNat_mem_omega (k + 1)
    have hfM : f ∈ M := transM (typedFuns_nat_mem hsucc_om hA) hf_funs
    have hnM : ZFSet.zfNat.{u} k ∈ M := zfNat_mem k
    have hn'M : zfSucc (ZFSet.zfNat.{u} k) ∈ M := succ_mem hnM
    have hxM := funApply_mem hfM empty_mem
    have hyM := funApply_mem hfM hnM
    refine ⟨ZFSet.omega, hMB.omegaMem, ZFSet.zfNat k, hnM, zfSucc (ZFSet.zfNat k), hn'M,
      (omega_abs hMB.omegaMem).mpr rfl, hn_om, (successor_abs hnM hn'M).mpr rfl,
      f, hfM, (typedFunction_abs hn'M hA hfM).mpr (ZFSet.mem_funs.mp hf_funs),
      ⟨_, hxM, _, hyM, ∅, empty_mem, (pair_abs hp).mpr rfl, (empty_abs empty_mem).mpr rfl,
        (funApply_abs hfM empty_mem hxM).mpr rfl, (funApply_abs hfM hnM hyM).mpr rfl⟩,
      fun j hjM hj ↦ ?_⟩
    have hfjM := funApply_mem hfM hjM; have hsjM := succ_mem hjM
    have hfsjM := funApply_mem hfM hsjM; have hffpM := pair_mem hfjM hfsjM
    exact ⟨_, hfjM, zfSucc j, hsjM, _, hfsjM, _, hffpM,
      (funApply_abs hfM hjM hfjM).mpr rfl, (successor_abs hjM hsjM).mpr rfl,
      (funApply_abs hfM hsjM hfsjM).mpr rfl, (pair_abs hffpM).mpr rfl, hstep j hj⟩

/-- `IsMBasic` models are closed under `rtranclAlt`. -/
theorem rtranclAlt_mem {A r : ZFSet.{u}} (hA : A ∈ M) (hr : r ∈ M) : rtranclAlt A r ∈ M := by
  have heq : rtranclAlt A r = (A.prod A).sep (fun p ↦ isRtranClosureMem M A r p) := by
    ext p
    rw [ZFSet.mem_sep]
    exact ⟨fun hp ↦ ⟨(mem_rtranclAlt_iff.mp hp).1,
        (isRtranClosureMem_abs hA (transM (prod_mem hA hA) (mem_rtranclAlt_iff.mp hp).1)).mpr hp⟩,
      fun ⟨hp, hmem⟩ ↦ (isRtranClosureMem_abs hA (transM (prod_mem hA hA) hp)).mp hmem⟩
  exact heq ▸ sep_mem_of_separationAx (hMB.rtranclSep A hA r hr) (prod_mem hA hA)

/-- `IsMBasic` models are closed under `zfRtrancl`. -/
theorem zfRtrancl_mem {r : ZFSet.{u}} (hr : r ∈ M) : zfRtrancl r ∈ M :=
  rtranclAlt_mem (zfField_mem hr) hr

/-- Absoluteness of the reflexive-transitive closure predicate `isRtranClosure`. -/
@[simp] theorem rtranClosure_abs {r s : ZFSet.{u}} (hr : r ∈ M) (hs : s ∈ M) :
    isRtranClosure M r s ↔ s = zfRtrancl r := by
  constructor
  · intro h
    have hmem := h (zfField r) (zfField_mem hr) ((field_abs hr (zfField_mem hr)).mpr rfl)
    ext p
    exact ⟨fun hp ↦ (isRtranClosureMem_abs (zfField_mem hr) (transM hs hp)).mp
        ((hmem p (transM hs hp)).mp hp),
      fun hp ↦ (hmem p (transM (zfRtrancl_mem hr) hp)).mpr
        ((isRtranClosureMem_abs (zfField_mem hr) (transM (zfRtrancl_mem hr) hp)).mpr hp)⟩
  · rintro rfl A hAM hA p hpM
    rw [(field_abs hr hAM).mp hA, isRtranClosureMem_abs (zfField_mem hr) hpM]
    rfl

/-- `IsMBasic` models are closed under `zfTrancl`. -/
theorem zfTrancl_mem {r : ZFSet.{u}} (hr : r ∈ M) : zfTrancl r ∈ M :=
  zfCompRel_mem hr (zfRtrancl_mem hr)

/-- Absoluteness of the transitive closure predicate `isTranClosure`. -/
@[simp] theorem tranClosure_abs {r t : ZFSet.{u}} (hr : r ∈ M) (ht : t ∈ M) :
    isTranClosure M r t ↔ t = zfTrancl r := by
  constructor
  · rintro ⟨s, hsM, hrs, hcomp⟩
    rw [rtranClosure_abs hr hsM] at hrs; subst hrs
    exact (composition_abs hr (zfRtrancl_mem hr) ht).mp hcomp
  · rintro rfl
    exact ⟨zfRtrancl r, zfRtrancl_mem hr, (rtranClosure_abs hr (zfRtrancl_mem hr)).mpr rfl,
      (composition_abs hr (zfRtrancl_mem hr) (zfTrancl_mem hr)).mpr rfl⟩

/-- Transitive closure preserves relativized well-foundedness `wellfounded M r`. -/
theorem wellfounded_zfTrancl {r : ZFSet.{u}} (hwf : wellfounded M r) (hr : r ∈ M) :
    wellfounded M (zfTrancl r) := by
  intro X hXM hXne
  by_contra hnone
  push Not at hnone
  let W := (X ∪ zfImage (zfTrancl r) X) ∩ zfPreImage (zfTrancl r) X
  have htrM := zfTrancl_mem hr
  have hWM := inter_mem (union_mem hXM (zfImage_mem htrM hXM)) (zfPreImage_mem htrM hXM)
  have hWne : W ≠ ∅ := fun h0 ↦ by
    obtain ⟨x₀, hx₀⟩ := (ZFSet.eq_empty_or_nonempty X).resolve_left hXne
    obtain ⟨x₁, hx₁, hx10⟩ := hnone x₀ hx₀
    exact ZFSet.notMem_empty x₁ (h0 ▸ ZFSet.mem_inter.mpr ⟨ZFSet.mem_union.mpr (Or.inl hx₁),
      mem_zfPreImage_iff.mpr ⟨x₀, hx₀, hx10⟩⟩)
  obtain ⟨w, hwW, hmin⟩ := hwf W hWM hWne
  obtain ⟨hw1, hw2⟩ := ZFSet.mem_inter.mp hwW
  obtain ⟨y₀, hy₀, hwy₀⟩ := mem_zfPreImage_iff.mp hw2
  have hex : ∃ z ∈ X, ZFSet.pair z w ∈ zfTrancl r := by
    rcases ZFSet.mem_union.mp hw1 with hwX | hwImg
    · exact hnone w hwX
    · exact mem_zfImage_iff.mp hwImg
  obtain ⟨z, hzX, hzw⟩ := hex
  have hcases : ∃ v, (v = z ∨ Relation.TransGen (fun a b ↦ ZFSet.pair a b ∈ r) z v) ∧
      ZFSet.pair v w ∈ r := by
    cases h : pair_mem_zfTrancl_iff.mp hzw with
    | single hzw' => exact ⟨z, Or.inl rfl, hzw'⟩
    | tail hzv hvw => exact ⟨_, Or.inr hzv, hvw⟩
  obtain ⟨v, hzv, hvw⟩ := hcases
  refine hmin ⟨v, ZFSet.mem_inter.mpr ⟨ZFSet.mem_union.mpr ?_,
    mem_zfPreImage_iff.mpr ⟨y₀, hy₀, zfTransitiveRel_zfTrancl r v w y₀
      (pair_mem_zfTrancl_iff.mpr (.single hvw)) hwy₀⟩⟩, hvw⟩
  rcases hzv with rfl | hzv'
  exacts [Or.inl hzX, Or.inr (mem_zfImage_iff.mpr ⟨z, hzX, pair_mem_zfTrancl_iff.mpr hzv'⟩)]

end ClosureAbsoluteness

/-- Well-founded recursion operator `wfrec(r, a, H)` using `WellFounded.fix`. -/
noncomputable def zfWfrec (r a : ZFSet.{u})
    (H : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact if h : zfWellfounded r then
    h.fix (fun x ih ↦ H x (ZFSet.range fun y : zfPreImage r {x} ↦
      ZFSet.pair y.1 (ih y.1 (let ⟨w, hw, hyw⟩ := mem_zfPreImage_iff.mp y.2
        ZFSet.mem_singleton.mp hw ▸ hyw)))) a
  else ∅

/-- Unfolding equation for `zfWfrec` when `zfWellfounded r` holds. -/
theorem zfWfrec_eq {r a : ZFSet.{u}} {H : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    (hwf : zfWellfounded r) :
    zfWfrec r a H = H a (ZFSet.mkFn (zfPreImage r {a}) (fun x ↦ zfWfrec r x H)) := by
  classical
  let wf : WellFounded (fun u v : ZFSet.{u} ↦ ZFSet.pair u v ∈ r) := hwf
  have hfix : ∀ x, zfWfrec r x H =
      wf.fix (fun y ih ↦ H y (ZFSet.range fun z : zfPreImage r {y} ↦
        ZFSet.pair z.1 (ih z.1 (let ⟨w, hw, hzw⟩ := mem_zfPreImage_iff.mp z.2
          ZFSet.mem_singleton.mp hw ▸ hzw)))) x := fun x ↦ by
    simp only [zfWfrec, hwf, ↓reduceDIte]
  rw [hfix a, WellFounded.fix_eq]
  congr 1
  ext p
  simp only [ZFSet.mem_range, ZFSet.mem_mkFn_iff, Subtype.exists, exists_prop]
  exact exists_congr fun x ↦ and_congr_right fun _ ↦ by rw [hfix x, eq_comm]

private lemma isRecfun_mkFn_zfWfrec {r a : ZFSet.{u}}
    {H : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    (hwf : zfWellfounded r) (htr : zfTransitiveRel r) :
    isRecfun r a H (ZFSet.mkFn (zfPreImage r {a}) (fun x ↦ zfWfrec r x H)) := by
  let f := ZFSet.mkFn (zfPreImage r {a}) (fun x ↦ zfWfrec r x H)
  have hres : ∀ {x}, ZFSet.pair x a ∈ r →
      zfRestrict f (zfPreImage r {x}) =
        ZFSet.mkFn (zfPreImage r {x}) (fun y ↦ zfWfrec r y H) := fun {x} hxa ↦ by
    ext p
    simp only [f, mem_zfRestrict_iff, ZFSet.mem_mkFn_iff, mem_zfPreImage_singleton_iff]
    constructor
    · rintro ⟨⟨y, _, rfl⟩, u, hux, _, heq⟩
      obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp heq
      exact ⟨y, hux, rfl⟩
    · rintro ⟨y, hyx, rfl⟩
      exact ⟨⟨y, htr y x a hyx hxa, rfl⟩, y, hyx, _, rfl⟩
  intro z
  rw [ZFSet.mem_mkFn_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxa := mem_zfPreImage_singleton_iff.mp hx
    exact ⟨x, zfWfrec r x H, rfl, hxa, by rw [hres hxa, zfWfrec_eq hwf]⟩
  · rintro ⟨x, y, rfl, hxa, rfl⟩
    exact ⟨x, mem_zfPreImage_singleton_iff.mpr hxa, by rw [hres hxa, zfWfrec_eq hwf]⟩

/-- Replacement schema instance `wfrec_replacement(M, MH, r)` for well-founded recursion. -/
def wfrecReplacement (M : ZFClass.{u})
    (MH : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop) (r : ZFSet.{u}) : Prop :=
  StrongReplacementAx M (fun x z ↦ ∃ y ∈ M, isPair M x y z ∧ isWfrec M MH r x y)

section WfrecAbs

variable {M : ZFClass.{u}} [IsMBasic M]

private lemma wfrec_exists_recfun {MH : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    {H : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} {r a : ZFSet.{u}}
    (hwf : zfWellfounded r) (htr : zfTransitiveRel r) (hr : r ∈ M)
    (hrep : wfrecReplacement M MH r) (hrel : relation2 M MH H)
    (hH : ∀ x ∈ M, ∀ g ∈ M, zfFunction g → H x g ∈ M) :
    a ∈ M → ∃ f ∈ M, isRecfun r a H f := by
  induction a using hwf.induction with
  | h a ih =>
    intro ha
    let D := zfPreImage r {a}
    have huniv : Univalent M D (fun x z ↦ ∃ y ∈ M, isPair M x y z ∧ isWfrec M MH r x y) := by
      rintro x hxM _ z₁ hz1M z₂ hz2M ⟨y₁, hy1M, hp1, hw1⟩ ⟨y₂, hy2M, hp2, hw2⟩
      rw [isWfrec_abs hH hr hxM hy1M hrel] at hw1
      rw [isWfrec_abs hH hr hxM hy2M hrel] at hw2
      obtain ⟨g₁, _, hg1, rfl⟩ := hw1
      obtain ⟨g₂, _, hg2, rfl⟩ := hw2
      rw [(pair_abs hz1M).mp hp1, (pair_abs hz2M).mp hp2, isRecfun_unique hwf hg1 hg2]
    obtain ⟨f, hfM, hf⟩ := hrep D (zfPreImage_mem hr (singleton_mem ha)) huniv
    have hf_eq : f = ZFSet.mkFn D (fun x ↦ zfWfrec r x H) := by
      ext p
      rw [ZFSet.mem_mkFn_iff]
      constructor
      · intro hpf
        obtain ⟨x, hxM, hxD, y, hyM, hp_pair, hwy⟩ := (hf p (transM hfM hpf)).mp hpf
        have hxa : ZFSet.pair x a ∈ r := mem_zfPreImage_singleton_iff.mp hxD
        obtain ⟨g, _, hg⟩ := ih x hxa hxM
        rw [isWfrec_abs hH hr hxM hyM hrel] at hwy
        obtain ⟨g', _, hg', rfl⟩ := hwy
        have hy_wf : H x g' = zfWfrec r x H := by
          rw [isRecfun_unique hwf hg' hg,
            isRecfun_unique hwf hg (isRecfun_mkFn_zfWfrec hwf htr), zfWfrec_eq hwf]
        exact ⟨x, hxD, ((pair_abs (transM hfM hpf)).mp hp_pair).trans (hy_wf ▸ rfl)⟩
      · rintro ⟨x, hxD, rfl⟩
        have hxa : ZFSet.pair x a ∈ r := mem_zfPreImage_singleton_iff.mp hxD
        have hxM := (pair_mem_iff.mp (transM hr hxa)).1
        obtain ⟨g, hgM, hg⟩ := ih x hxa hxM
        have hval : zfWfrec r x H = H x g := by
          rw [zfWfrec_eq hwf, isRecfun_unique hwf hg (isRecfun_mkFn_zfWfrec hwf htr)]
        have hyM : zfWfrec r x H ∈ M := hval ▸ hH x hxM g hgM (zfFunction_of_isRecfun hg)
        refine (hf _ (pair_mem hxM hyM)).mpr
          ⟨x, hxM, hxD, _, hyM, (pair_abs (pair_mem hxM hyM)).mpr rfl, ?_⟩
        rw [isWfrec_abs hH hr hxM hyM hrel]
        exact ⟨g, hgM, hg, hval⟩
    exact ⟨f, hfM, hf_eq ▸ isRecfun_mkFn_zfWfrec hwf htr⟩

/-- Absoluteness of well-founded recursion: `isWfrec M MH r a z ↔ z = zfWfrec r a H`. -/
theorem wfrec_abs {MH : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    {H : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} {r a z : ZFSet.{u}}
    (hwf : zfWellfounded r) (htr : zfTransitiveRel r) (hr : r ∈ M) (ha : a ∈ M) (hz : z ∈ M)
    (hrep : wfrecReplacement M MH r) (hrel : relation2 M MH H)
    (hH : ∀ x ∈ M, ∀ g ∈ M, zfFunction g → H x g ∈ M) :
    isWfrec M MH r a z ↔ z = zfWfrec r a H := by
  rw [isWfrec_abs hH hr ha hz hrel]
  constructor
  · rintro ⟨g, _, hg, rfl⟩
    rw [isRecfun_unique hwf hg (isRecfun_mkFn_zfWfrec hwf htr), zfWfrec_eq hwf]
  · intro h
    obtain ⟨f, hfM, hf⟩ := wfrec_exists_recfun hwf htr hr hrep hrel hH ha
    exact ⟨f, hfM, hf, by
      rw [h, isRecfun_unique hwf hf (isRecfun_mkFn_zfWfrec hwf htr), zfWfrec_eq hwf]⟩

/-- Closure of `IsMBasic` models under well-founded recursion `zfWfrec r a H`. -/
theorem wfrec_mem {MH : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    {H : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} {r a : ZFSet.{u}}
    (hwf : zfWellfounded r) (htr : zfTransitiveRel r) (hr : r ∈ M) (ha : a ∈ M)
    (hrep : wfrecReplacement M MH r) (hrel : relation2 M MH H)
    (hH : ∀ x ∈ M, ∀ g ∈ M, zfFunction g → H x g ∈ M) :
    zfWfrec r a H ∈ M := by
  obtain ⟨f, hfM, hf⟩ := wfrec_exists_recfun hwf htr hr hrep hrel hH ha
  have hval : zfWfrec r a H = H a f := by
    rw [zfWfrec_eq hwf, isRecfun_unique hwf hf (isRecfun_mkFn_zfWfrec hwf htr)]
  exact hval ▸ hH a ha f hfM (zfFunction_of_isRecfun hf)

/-- Reduction of `zfWfrec` on an arbitrary well-founded relation `r` to `zfTrancl r`. -/
theorem zfWfrec_eq_zfTrancl {r a : ZFSet.{u}} {H : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    (hwf : zfWellfounded r) :
    zfWfrec r a H =
      zfWfrec (zfTrancl r) a (fun x g ↦ H x (zfRestrict g (zfPreImage r {x}))) := by
  induction a using hwf.induction with
  | h a ih =>
    rw [zfWfrec_eq hwf, zfWfrec_eq (zfWf_zfTrancl hwf)]
    congr 1
    ext p
    simp only [mem_zfRestrict_iff, ZFSet.mem_mkFn_iff, mem_zfPreImage_singleton_iff]
    constructor
    · rintro ⟨x, hxa, rfl⟩
      exact ⟨⟨x, pair_mem_zfTrancl_iff.mpr (.single hxa), by rw [ih x hxa]⟩, x, hxa, _, rfl⟩
    · rintro ⟨⟨x, _, rfl⟩, u, hua, _, heq⟩
      obtain ⟨hx_eq, _⟩ := ZFSet.pair_inj.mp heq
      rw [← hx_eq] at hua
      exact ⟨x, hua, by rw [ih x hua]⟩

/-- Absoluteness of `zfWfrec` without assuming `r` is transitive, via `zfTrancl r`. -/
theorem wfrec_nontrans_abs {MH' : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    {H : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} {r a z : ZFSet.{u}}
    (hwf : zfWellfounded r) (hr : r ∈ M) (ha : a ∈ M) (hz : z ∈ M)
    (hrep : wfrecReplacement M MH' (zfTrancl r))
    (hrel : relation2 M MH' (fun x g ↦ H x (zfRestrict g (zfPreImage r {x}))))
    (hH : ∀ x ∈ M, ∀ g ∈ M, zfFunction g → H x g ∈ M) :
    isWfrec M MH' (zfTrancl r) a z ↔ z = zfWfrec r a H := by
  rw [zfWfrec_eq_zfTrancl hwf]
  exact wfrec_abs (zfWf_zfTrancl hwf) (zfTransitiveRel_zfTrancl r) (zfTrancl_mem hr) ha hz
    hrep hrel fun x hxM g hgM hg ↦ hH x hxM _
      (zfRestrict_mem hgM (zfPreImage_mem hr (singleton_mem hxM))) (zfFunction_zfRestrict hg)

/-- Closure of `IsMBasic` models under `zfWfrec` without assuming `r` is transitive. -/
theorem wfrec_nontrans_mem {MH' : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    {H : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} {r a : ZFSet.{u}}
    (hwf : zfWellfounded r) (hr : r ∈ M) (ha : a ∈ M)
    (hrep : wfrecReplacement M MH' (zfTrancl r))
    (hrel : relation2 M MH' (fun x g ↦ H x (zfRestrict g (zfPreImage r {x}))))
    (hH : ∀ x ∈ M, ∀ g ∈ M, zfFunction g → H x g ∈ M) :
    zfWfrec r a H ∈ M := by
  rw [zfWfrec_eq_zfTrancl hwf]
  exact wfrec_mem (zfWf_zfTrancl hwf) (zfTransitiveRel_zfTrancl r) (zfTrancl_mem hr) ha
    hrep hrel fun x hxM g hgM hg ↦ hH x hxM _
      (zfRestrict_mem hgM (zfPreImage_mem hr (singleton_mem hxM))) (zfFunction_zfRestrict hg)

end WfrecAbs

end TransitiveClosuresAndWfrec

end Papers.arxiv_2104_12674
