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

public import Papers.arxiv_2104_12674.Relativization

/-!
# Absoluteness and Closure Basics in `IsMTrivial` and `IsMBasic` (`arxiv-2104.12674`, §3.5–§3.7)

This module establishes the elementary absoluteness (`*_abs`) and class-closure (`*_mem`)
lemmas inside Paulson's `IsMTrivial` and `IsMBasic` contexts, including finite function space
closure `typedFuns_nat_mem`, function-application absoluteness `funApply_abs`, and the
`IsMBasic (Set.univ : ZFClass.{u})` instance for the ambient universe `V`.

## Main declarations

* `IsMTrivial` absoluteness & closure: `transM`, `extensionality_holds`, `empty_abs`,
  `subset_abs`, `upair_abs`, `pair_abs`, `union_abs`, `bigUnion_abs`, `inter_abs`,
  `bigInter_abs`, `diff_abs`, `empty_mem`, `zfNat_mem`, `upair_mem`, `pair_mem`, `sUnion_mem`,
  `union_mem`, `insert_mem`, `succ_mem`, `sep_mem_of_separationAx`, `powerset_sep_mem`,
  `cartprod_abs`, `image_abs`, `converse_abs`, `preImage_abs`, `domain_abs`, `range_abs`,
  `restriction_abs`, `composition_abs`, `successor_abs`, `number1_abs`, `inl_abs`, `inr_abs`,
  `sum_abs`, `memrel_abs`, `relation_abs`, `function_abs`, `typedFunction_abs`,
  `transitiveSet_abs`, `ordinal_abs`, `limitOrdinal_abs`, `successorOrdinal_abs`, `omega_abs`,
  `finiteOrdinal_abs`.
* `IsMBasic` closure & absoluteness: `sdiff_mem`, `sInter_mem`, `inter_mem`, `prod_mem`,
  `zfSum_mem`, `zfImage_mem`, `zfConverse_mem`, `zfPreImage_mem`, `zfDomain_mem`,
  `zfRange_mem`, `zfField_mem`, `field_abs`, `zfRestrict_mem`, `zfCompRel_mem`,
  `zfMemrel_mem`, `funApply_mem`, `funApply_abs`, `typedFuns_nat_mem`.
* `instIsMBasicUniv`: `IsMBasic (Set.univ : ZFClass.{u})`.

## Source correspondence

* Section 3.5 (`sec:M_trivial`), Section 3.6 (`sec:M_basic`), Section 3.7.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_12674

open ZFSet

universe u

/-! ### 1. Absoluteness and closure inside `IsMTrivial` -/

section MTrivialTheory

variable {M : ZFClass.{u}} [hM : IsMTrivial M]

theorem transM {x y : ZFSet.{u}} (hx : x ∈ M) (hyx : y ∈ x) : y ∈ M :=
  hM.transM hx hyx

theorem extensionality_holds : ExtensionalityAx M := by
  intro x hx y hy h
  ext z
  exact ⟨fun hzx ↦ (h z (transM hx hzx)).mp hzx, fun hzy ↦ (h z (transM hy hzy)).mpr hzy⟩

@[simp] theorem empty_abs {z : ZFSet.{u}} (hz : z ∈ M) : isEmpty M z ↔ z = ∅ := by
  refine ⟨fun h ↦ ZFSet.ext fun x ↦ ⟨fun hxz ↦ (h x (transM hz hxz) hxz).elim,
    fun hx0 ↦ (ZFSet.notMem_empty x hx0).elim⟩, fun h x _ hxz ↦ ZFSet.notMem_empty x (h ▸ hxz)⟩

@[simp] theorem subset_abs {A B : ZFSet.{u}} (hA : A ∈ M) : isSubset M A B ↔ A ⊆ B :=
  ⟨fun h _ hxA ↦ h _ (transM hA hxA) hxA, fun h _ _ hxA ↦ h hxA⟩

@[simp] theorem upair_abs {a b z : ZFSet.{u}} (hz : z ∈ M) :
    isUpair M a b z ↔ z = ({a, b} : ZFSet.{u}) := by
  refine ⟨fun ⟨ha, hb, hall⟩ ↦ ZFSet.ext fun x ↦ ?_, fun h ↦ ?_⟩
  · simp only [ZFSet.mem_insert_iff, ZFSet.mem_singleton]
    exact ⟨fun hxz ↦ hall x (transM hz hxz) hxz, fun h ↦ h.elim (· ▸ ha) (· ▸ hb)⟩
  · rw [h]
    exact ⟨by simp, by simp, fun x _ hx ↦ by simpa using hx⟩

@[simp] theorem pair_abs {a b z : ZFSet.{u}} (hz : z ∈ M) :
    isPair M a b z ↔ z = ZFSet.pair a b := by
  constructor
  · rintro ⟨x, hxM, hx, y, hyM, hy, hz'⟩
    have hzx : z = {x, y} := (upair_abs hz).mp hz'
    have hxa : x = {a, a} := (upair_abs hxM).mp hx
    have hyb : y = {a, b} := (upair_abs hyM).mp hy
    rw [hzx, hxa, hyb, ZFSet.pair]
    congr 1
    ext; simp
  · intro h
    subst h
    have hs : ({a} : ZFSet.{u}) ∈ M := transM hz (ZFSet.mem_insert _ _)
    have ht : ({a, b} : ZFSet.{u}) ∈ M :=
      transM hz (ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.mpr rfl))
    refine ⟨{a}, hs, (upair_abs hs).mpr (by ext; simp), {a, b}, ht,
      (upair_abs ht).mpr rfl, (upair_abs hz).mpr rfl⟩

@[simp] theorem union_abs {a b z : ZFSet.{u}} (ha : a ∈ M) (hb : b ∈ M) (hz : z ∈ M) :
    isUnion M a b z ↔ z = a ∪ b := by
  refine ⟨fun h ↦ ZFSet.ext fun x ↦ ?_, fun h x _ ↦ by simp [h]⟩
  rw [ZFSet.mem_union]
  refine ⟨fun hxz ↦ (h x (transM hz hxz)).mp hxz, fun hxy ↦ ?_⟩
  rcases hxy with hxa | hxb
  · exact (h x (transM ha hxa)).mpr (Or.inl hxa)
  · exact (h x (transM hb hxb)).mpr (Or.inr hxb)

@[simp] theorem bigUnion_abs {A z : ZFSet.{u}} (hA : A ∈ M) (hz : z ∈ M) :
    isBigUnion M A z ↔ z = ⋃₀ A := by
  refine ⟨fun h ↦ ZFSet.ext fun x ↦ ?_, fun h x _ ↦ ?_⟩
  · rw [ZFSet.mem_sUnion]
    refine ⟨fun hxz ↦ ?_, fun ⟨y, hyA, hxy⟩ ↦ (h x (transM (transM hA hyA) hxy)).mpr
      ⟨y, transM hA hyA, hyA, hxy⟩⟩
    obtain ⟨y, _, hyA, hxy⟩ := (h x (transM hz hxz)).mp hxz
    exact ⟨y, hyA, hxy⟩
  · rw [h, ZFSet.mem_sUnion]
    exact ⟨fun ⟨y, hyA, hxy⟩ ↦ ⟨y, transM hA hyA, hyA, hxy⟩, fun ⟨y, _, hyA, hxy⟩ ↦ ⟨y, hyA, hxy⟩⟩

@[simp] theorem inter_abs {a b z : ZFSet.{u}} (ha : a ∈ M) (hz : z ∈ M) :
    isInter M a b z ↔ z = a ∩ b := by
  refine ⟨fun h ↦ ZFSet.ext fun x ↦ ?_, fun h x _ ↦ by simp [h]⟩
  rw [ZFSet.mem_inter]
  exact ⟨fun hxz ↦ (h x (transM hz hxz)).mp hxz, fun ⟨hxa, hxb⟩ ↦
    (h x (transM ha hxa)).mpr ⟨hxa, hxb⟩⟩

@[simp] theorem bigInter_abs {A z : ZFSet.{u}} (hA : A ∈ M) (hz : z ∈ M) :
    isBigInter M A z ↔ z = ⋂₀ A := by
  rcases ZFSet.eq_empty_or_nonempty A with rfl | hne
  · simp only [isBigInter_def, ZFSet.notMem_empty, and_false, exists_false, false_and,
      ZFSet.sInter_empty]
    exact ⟨fun h ↦ ZFSet.ext fun x ↦ ⟨fun hxz ↦ ((h x (transM hz hxz)).mp hxz).elim,
      fun hx0 ↦ (ZFSet.notMem_empty x hx0).elim⟩, fun h x _ ↦
        ⟨fun hxz ↦ ZFSet.notMem_empty x (h ▸ hxz), False.elim⟩⟩
  · obtain ⟨y₀, hy₀⟩ := hne
    have hneA : A.Nonempty := ⟨y₀, hy₀⟩
    have hneM : ∃ y ∈ M, y ∈ A := ⟨y₀, transM hA hy₀, hy₀⟩
    refine ⟨fun h ↦ ZFSet.ext fun x ↦ ?_, fun h x _ ↦ ?_⟩
    · rw [ZFSet.mem_sInter hneA]
      refine ⟨fun hxz y hyA ↦ ((h x (transM hz hxz)).mp hxz).2 y (transM hA hyA) hyA,
        fun hall ↦ ?_⟩
      have hxM := transM (transM hA hy₀) (hall y₀ hy₀)
      exact (h x hxM).mpr ⟨hneM, fun y _ hyA ↦ hall y hyA⟩
    · rw [h, ZFSet.mem_sInter hneA]
      exact ⟨fun hall ↦ ⟨hneM, fun y _ hyA ↦ hall y hyA⟩,
        fun ⟨_, hall⟩ y hyA ↦ hall y (transM hA hyA) hyA⟩

@[simp] theorem diff_abs {a b z : ZFSet.{u}} (ha : a ∈ M) (hz : z ∈ M) :
    isDiff M a b z ↔ z = a \ b := by
  refine ⟨fun h ↦ ZFSet.ext fun x ↦ ?_, fun h x _ ↦ by simp [h]⟩
  rw [ZFSet.mem_sdiff]
  exact ⟨fun hxz ↦ (h x (transM hz hxz)).mp hxz, fun ⟨hxa, hxb⟩ ↦
    (h x (transM ha hxa)).mpr ⟨hxa, hxb⟩⟩

theorem empty_mem : (∅ : ZFSet.{u}) ∈ M :=
  transM hM.omegaMem (ZFSet.zfNat_zero ▸ ZFSet.zfNat_mem_omega 0)

theorem zfNat_mem (n : ℕ) : ZFSet.zfNat.{u} n ∈ M :=
  transM hM.omegaMem (ZFSet.zfNat_mem_omega n)

theorem upair_mem {a b : ZFSet.{u}} (ha : a ∈ M) (hb : b ∈ M) : ({a, b} : ZFSet.{u}) ∈ M := by
  obtain ⟨z, hzM, hz⟩ := hM.upairAx a ha b hb
  exact (upair_abs hzM).mp hz ▸ hzM

@[simp] theorem upair_mem_iff {a b : ZFSet.{u}} :
    ({a, b} : ZFSet.{u}) ∈ M ↔ a ∈ M ∧ b ∈ M :=
  ⟨fun h ↦ ⟨transM h (by simp), transM h (by simp)⟩, fun ⟨ha, hb⟩ ↦ upair_mem ha hb⟩

theorem singleton_mem {a : ZFSet.{u}} (ha : a ∈ M) : ({a} : ZFSet.{u}) ∈ M := by
  have heq : ({a} : ZFSet.{u}) = {a, a} := by ext; simp
  exact heq ▸ upair_mem ha ha

theorem pair_mem {a b : ZFSet.{u}} (ha : a ∈ M) (hb : b ∈ M) : ZFSet.pair a b ∈ M :=
  upair_mem (singleton_mem ha) (upair_mem ha hb)

@[simp] theorem pair_mem_iff {a b : ZFSet.{u}} :
    ZFSet.pair a b ∈ M ↔ a ∈ M ∧ b ∈ M := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨ha, hb⟩ ↦ pair_mem ha hb⟩
  · have hs : ({a} : ZFSet.{u}) ∈ M := transM h (by simp [ZFSet.pair])
    exact transM hs (by simp)
  · have ht : ({a, b} : ZFSet.{u}) ∈ M := transM h (by simp [ZFSet.pair])
    exact transM ht (by simp)

theorem sUnion_mem {A : ZFSet.{u}} (hA : A ∈ M) : ⋃₀ A ∈ M := by
  obtain ⟨z, hzM, hz⟩ := hM.unionAx A hA
  exact (bigUnion_abs hA hzM).mp hz ▸ hzM

theorem union_mem {a b : ZFSet.{u}} (ha : a ∈ M) (hb : b ∈ M) : a ∪ b ∈ M := by
  have heq : ⋃₀ ({a, b} : ZFSet.{u}) = a ∪ b := by ext; simp
  exact heq ▸ sUnion_mem (upair_mem ha hb)

theorem insert_mem {a b : ZFSet.{u}} (ha : a ∈ M) (hb : b ∈ M) : insert a b ∈ M := by
  rw [ZFSet.insert_eq]
  exact union_mem (singleton_mem ha) hb

theorem succ_mem {a : ZFSet.{u}} (ha : a ∈ M) : zfSucc a ∈ M :=
  insert_mem ha ha

theorem singleton_empty_mem : ({(∅ : ZFSet.{u})} : ZFSet.{u}) ∈ M :=
  singleton_mem empty_mem

theorem sep_mem_of_separationAx {P : ZFSet.{u} → Prop} (hP : SeparationAx M P)
    {A : ZFSet.{u}} (hA : A ∈ M) : A.sep P ∈ M := by
  obtain ⟨y, hyM, hy⟩ := hP A hA
  have heq : y = A.sep P := ZFSet.ext fun x ↦ by
    rw [ZFSet.mem_sep]
    exact ⟨fun hxy ↦ (hy x (transM hyM hxy)).mp hxy, fun ⟨hxA, hPx⟩ ↦
      (hy x (transM hA hxA)).mpr ⟨hxA, hPx⟩⟩
  exact heq ▸ hyM

theorem powerset_sep_mem {A : ZFSet.{u}} (hA : A ∈ M) : A.powerset.sep (· ∈ M) ∈ M := by
  obtain ⟨z, hzM, hz⟩ := hM.powerAx A hA
  have heq : z = A.powerset.sep (· ∈ M) := ZFSet.ext fun x ↦ by
    rw [ZFSet.mem_sep, ZFSet.mem_powerset]
    refine ⟨fun hxz ↦ ?_, fun ⟨hxA, hxM⟩ ↦ (hz x hxM).mpr ((subset_abs hxM).mpr hxA)⟩
    have hxM := transM hzM hxz
    exact ⟨(subset_abs hxM).mp ((hz x hxM).mp hxz), hxM⟩
  exact heq ▸ hzM

theorem range_mem_of_strongReplacement {A : ZFSet.{u}} {f : ZFSet.{u} → ZFSet.{u}}
    (hA : A ∈ M) (hfM : ∀ x ∈ A, f x ∈ M)
    (hrep : StrongReplacementAx M (fun x y ↦ y = f x)) :
    (ZFSet.range fun x : A ↦ f x.1) ∈ M := by
  have huniv : Univalent M A (fun x y ↦ y = f x) := by
    intro _ _ _ _ _ _ _ h1 h2
    rw [h1, h2]
  obtain ⟨Y, hYM, hY⟩ := hrep A hA huniv
  have heq : Y = ZFSet.range (fun x : A ↦ f x.1) := ZFSet.ext fun b ↦ by
    rw [ZFSet.mem_range]
    refine ⟨fun hbY ↦ ?_, ?_⟩
    · obtain ⟨x, _, hxA, hfx⟩ := (hY b (transM hYM hbY)).mp hbY
      exact ⟨⟨x, hxA⟩, hfx.symm⟩
    · rintro ⟨⟨x, hxA⟩, rfl⟩
      exact (hY (f x) (hfM x hxA)).mpr ⟨x, transM hA hxA, hxA, rfl⟩
  exact heq ▸ hYM

@[simp] theorem cartprod_abs {A B z : ZFSet.{u}} (hA : A ∈ M) (hB : B ∈ M) (hz : z ∈ M) :
    isCartProd M A B z ↔ z = A.prod B := by
  refine ⟨fun h ↦ ZFSet.ext fun u ↦ ?_, fun h u huM ↦ ?_⟩
  · rw [ZFSet.mem_prod]
    refine ⟨fun huz ↦ ?_, fun ⟨x, hxA, y, hyB, hu⟩ ↦ ?_⟩
    · have huM := transM hz huz
      obtain ⟨x, _, hxA, y, _, hyB, hp⟩ := (h u huM).mp huz
      exact ⟨x, hxA, y, hyB, (pair_abs huM).mp hp⟩
    · subst hu
      have hxM := transM hA hxA
      have hyM := transM hB hyB
      have huM := pair_mem hxM hyM
      exact (h (ZFSet.pair x y) huM).mpr ⟨x, hxM, hxA, y, hyM, hyB, (pair_abs huM).mpr rfl⟩
  · subst h
    rw [ZFSet.mem_prod]
    refine ⟨fun ⟨x, hxA, y, hyB, hu⟩ ↦ ?_, fun ⟨x, _, hxA, y, _, hyB, hp⟩ ↦ ?_⟩
    · have hxM := transM hA hxA
      have hyM := transM hB hyB
      exact ⟨x, hxM, hxA, y, hyM, hyB, (pair_abs (hu ▸ pair_mem hxM hyM)).mpr hu⟩
    · exact ⟨x, hxA, y, hyB, (pair_abs huM).mp hp⟩

@[simp] theorem image_abs {r A z : ZFSet.{u}} (hr : r ∈ M) (hA : A ∈ M) (hz : z ∈ M) :
    isImage M r A z ↔ z = zfImage r A := by
  refine ⟨fun h ↦ ZFSet.ext fun y ↦ ?_, fun h y _ ↦ ?_⟩
  · rw [mem_zfImage_iff]
    refine ⟨fun hyz ↦ ?_, fun ⟨x, hxA, hxy⟩ ↦ ?_⟩
    · obtain ⟨p, hpM, hpr, x, _, hxA, hp⟩ := (h y (transM hz hyz)).mp hyz
      exact ⟨x, hxA, (pair_abs hpM).mp hp ▸ hpr⟩
    · have hpM := transM hr hxy
      have hyM := (pair_mem_iff.mp hpM).2
      exact (h y hyM).mpr ⟨ZFSet.pair x y, hpM, hxy, x, transM hA hxA, hxA, (pair_abs hpM).mpr rfl⟩
  · rw [h, mem_zfImage_iff]
    refine ⟨fun ⟨x, hxA, hxy⟩ ↦ ⟨ZFSet.pair x y, transM hr hxy, hxy, x, transM hA hxA, hxA,
      (pair_abs (transM hr hxy)).mpr rfl⟩, ?_⟩
    rintro ⟨p, hpM, hpr, x, _, hxA, hp⟩
    exact ⟨x, hxA, (pair_abs hpM).mp hp ▸ hpr⟩

@[simp] theorem converse_abs {r z : ZFSet.{u}} (hr : r ∈ M) (hz : z ∈ M) :
    isConverse M r z ↔ z = zfConverse r := by
  refine ⟨fun h ↦ ZFSet.ext fun z' ↦ ?_, fun h z' hz'M ↦ ?_⟩
  · rw [mem_zfConverse_iff]
    refine ⟨fun hz'z ↦ ?_, fun ⟨x, y, hz', hxy⟩ ↦ ?_⟩
    · have hz'M := transM hz hz'z
      obtain ⟨p, hpM, hpr, x, _, y, _, hp, hzp⟩ := (h z' hz'M).mp hz'z
      exact ⟨x, y, (pair_abs hz'M).mp hzp, (pair_abs hpM).mp hp ▸ hpr⟩
    · subst hz'
      have hpM := transM hr hxy
      obtain ⟨hxM, hyM⟩ := pair_mem_iff.mp hpM
      have hzpM := pair_mem hyM hxM
      exact (h (ZFSet.pair y x) hzpM).mpr ⟨ZFSet.pair x y, hpM, hxy, x, hxM, y, hyM,
        (pair_abs hpM).mpr rfl, (pair_abs hzpM).mpr rfl⟩
  · rw [h, mem_zfConverse_iff]
    refine ⟨fun ⟨x, y, hz', hxy⟩ ↦ ?_, ?_⟩
    · have hpM := transM hr hxy
      obtain ⟨hxM, hyM⟩ := pair_mem_iff.mp hpM
      exact ⟨ZFSet.pair x y, hpM, hxy, x, hxM, y, hyM, (pair_abs hpM).mpr rfl,
        (pair_abs (hz' ▸ pair_mem hyM hxM)).mpr hz'⟩
    · rintro ⟨p, hpM, hpr, x, _, y, _, hp, hzp⟩
      exact ⟨x, y, (pair_abs hz'M).mp hzp, (pair_abs hpM).mp hp ▸ hpr⟩

@[simp] theorem preImage_abs {r A z : ZFSet.{u}} (hr : r ∈ M) (hA : A ∈ M) (hz : z ∈ M) :
    isPreImage M r A z ↔ z = zfPreImage r A := by
  refine ⟨fun h ↦ ZFSet.ext fun x ↦ ?_, fun h x _ ↦ ?_⟩
  · rw [mem_zfPreImage_iff]
    refine ⟨fun hxz ↦ ?_, fun ⟨y, hyA, hxy⟩ ↦ ?_⟩
    · obtain ⟨p, hpM, hpr, y, _, hyA, hp⟩ := (h x (transM hz hxz)).mp hxz
      exact ⟨y, hyA, (pair_abs hpM).mp hp ▸ hpr⟩
    · have hpM := transM hr hxy
      have hxM := (pair_mem_iff.mp hpM).1
      exact (h x hxM).mpr ⟨ZFSet.pair x y, hpM, hxy, y, transM hA hyA, hyA, (pair_abs hpM).mpr rfl⟩
  · rw [h, mem_zfPreImage_iff]
    refine ⟨fun ⟨y, hyA, hxy⟩ ↦ ⟨ZFSet.pair x y, transM hr hxy, hxy, y, transM hA hyA, hyA,
      (pair_abs (transM hr hxy)).mpr rfl⟩, ?_⟩
    rintro ⟨p, hpM, hpr, y, _, hyA, hp⟩
    exact ⟨y, hyA, (pair_abs hpM).mp hp ▸ hpr⟩

@[simp] theorem domain_abs {r z : ZFSet.{u}} (hr : r ∈ M) (hz : z ∈ M) :
    isDomain M r z ↔ z = zfDomain r := by
  refine ⟨fun h ↦ ZFSet.ext fun x ↦ ?_, fun h x _ ↦ ?_⟩
  · rw [mem_zfDomain_iff]
    refine ⟨fun hxz ↦ ?_, fun ⟨y, hxy⟩ ↦ ?_⟩
    · obtain ⟨w, hwM, hwr, y, _, hp⟩ := (h x (transM hz hxz)).mp hxz
      exact ⟨y, (pair_abs hwM).mp hp ▸ hwr⟩
    · have hwM := transM hr hxy
      obtain ⟨hxM, hyM⟩ := pair_mem_iff.mp hwM
      exact (h x hxM).mpr ⟨ZFSet.pair x y, hwM, hxy, y, hyM, (pair_abs hwM).mpr rfl⟩
  · rw [h, mem_zfDomain_iff]
    refine ⟨fun ⟨y, hxy⟩ ↦ ?_, fun ⟨w, hwM, hwr, y, _, hp⟩ ↦ ⟨y, (pair_abs hwM).mp hp ▸ hwr⟩⟩
    have hwM := transM hr hxy
    exact ⟨ZFSet.pair x y, hwM, hxy, y, (pair_mem_iff.mp hwM).2, (pair_abs hwM).mpr rfl⟩

@[simp] theorem range_abs {r z : ZFSet.{u}} (hr : r ∈ M) (hz : z ∈ M) :
    isRange M r z ↔ z = zfRange r := by
  refine ⟨fun h ↦ ZFSet.ext fun y ↦ ?_, fun h y _ ↦ ?_⟩
  · rw [mem_zfRange_iff]
    refine ⟨fun hyz ↦ ?_, fun ⟨x, hxy⟩ ↦ ?_⟩
    · obtain ⟨w, hwM, hwr, x, _, hp⟩ := (h y (transM hz hyz)).mp hyz
      exact ⟨x, (pair_abs hwM).mp hp ▸ hwr⟩
    · have hwM := transM hr hxy
      obtain ⟨hxM, hyM⟩ := pair_mem_iff.mp hwM
      exact (h y hyM).mpr ⟨ZFSet.pair x y, hwM, hxy, x, hxM, (pair_abs hwM).mpr rfl⟩
  · rw [h, mem_zfRange_iff]
    refine ⟨fun ⟨x, hxy⟩ ↦ ?_, fun ⟨w, hwM, hwr, x, _, hp⟩ ↦ ⟨x, (pair_abs hwM).mp hp ▸ hwr⟩⟩
    have hwM := transM hr hxy
    exact ⟨ZFSet.pair x y, hwM, hxy, x, (pair_mem_iff.mp hwM).1, (pair_abs hwM).mpr rfl⟩

@[simp] theorem restriction_abs {r A z : ZFSet.{u}} (hr : r ∈ M) (hA : A ∈ M) (hz : z ∈ M) :
    isRestriction M r A z ↔ z = zfRestrict r A := by
  refine ⟨fun h ↦ ZFSet.ext fun p ↦ ?_, fun h p hpM ↦ ?_⟩
  · rw [mem_zfRestrict_iff]
    refine ⟨fun hpz ↦ ?_, fun ⟨hpr, x, hxA, y, hp⟩ ↦ ?_⟩
    · have hpM := transM hz hpz
      obtain ⟨hpr, x, _, hxA, y, _, hpx⟩ := (h p hpM).mp hpz
      exact ⟨hpr, x, hxA, y, (pair_abs hpM).mp hpx⟩
    · have hpM := transM hr hpr
      have hyM := (pair_mem_iff.mp (hp ▸ hpM)).2
      exact (h p hpM).mpr ⟨hpr, x, transM hA hxA, hxA, y, hyM, (pair_abs hpM).mpr hp⟩
  · rw [h, mem_zfRestrict_iff]
    refine ⟨fun ⟨hpr, x, hxA, y, hp⟩ ↦ ⟨hpr, x, transM hA hxA, hxA, y,
      (pair_mem_iff.mp (hp ▸ hpM)).2, (pair_abs hpM).mpr hp⟩, ?_⟩
    rintro ⟨hpr, x, _, hxA, y, _, hpx⟩
    exact ⟨hpr, x, hxA, y, (pair_abs hpM).mp hpx⟩

@[simp] theorem composition_abs {r s z : ZFSet.{u}} (hr : r ∈ M) (hs : s ∈ M) (hz : z ∈ M) :
    isComposition M r s z ↔ z = zfCompRel r s := by
  refine ⟨fun h ↦ ZFSet.ext fun xz ↦ ?_, fun h xz hxzM ↦ ?_⟩
  · rw [mem_zfCompRel_iff]
    refine ⟨fun hxz ↦ ?_, fun ⟨x, y, z', heq, hxy, hyz⟩ ↦ ?_⟩
    · have hxzM := transM hz hxz
      obtain ⟨x, _, y, _, z', _, xy, hxyM, yz, hyzM, hpxz, hpxy, hpyz, hsxy, hryz⟩ :=
        (h xz hxzM).mp hxz
      exact ⟨x, y, z', (pair_abs hxzM).mp hpxz,
        (pair_abs hxyM).mp hpxy ▸ hsxy, (pair_abs hyzM).mp hpyz ▸ hryz⟩
    · subst heq
      have hxyM := transM hs hxy
      have hyzM := transM hr hyz
      obtain ⟨hxM, hyM⟩ := pair_mem_iff.mp hxyM
      have hz'M := (pair_mem_iff.mp hyzM).2
      have hxzM := pair_mem hxM hz'M
      exact (h (ZFSet.pair x z') hxzM).mpr ⟨x, hxM, y, hyM, z', hz'M, ZFSet.pair x y, hxyM,
        ZFSet.pair y z', hyzM, (pair_abs hxzM).mpr rfl, (pair_abs hxyM).mpr rfl,
        (pair_abs hyzM).mpr rfl, hxy, hyz⟩
  · rw [h, mem_zfCompRel_iff]
    refine ⟨fun ⟨x, y, z', heq, hxy, hyz⟩ ↦ ?_, ?_⟩
    · have hxyM := transM hs hxy
      have hyzM := transM hr hyz
      obtain ⟨hxM, hyM⟩ := pair_mem_iff.mp hxyM
      have hz'M := (pair_mem_iff.mp hyzM).2
      exact ⟨x, hxM, y, hyM, z', hz'M, ZFSet.pair x y, hxyM, ZFSet.pair y z', hyzM,
        (pair_abs hxzM).mpr heq, (pair_abs hxyM).mpr rfl, (pair_abs hyzM).mpr rfl, hxy, hyz⟩
    · rintro ⟨x, _, y, _, z', _, xy, hxyM, yz, hyzM, hpxz, hpxy, hpyz, hsxy, hryz⟩
      exact ⟨x, y, z', (pair_abs hxzM).mp hpxz,
        (pair_abs hxyM).mp hpxy ▸ hsxy, (pair_abs hyzM).mp hpyz ▸ hryz⟩

@[simp] theorem successor_abs {a z : ZFSet.{u}} (ha : a ∈ M) (hz : z ∈ M) :
    isSuccessor M a z ↔ z = zfSucc a := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨sa, hsaM, hsa, hzu⟩
    rw [upair_abs hsaM] at hsa
    rw [union_abs ha hsaM hz] at hzu
    rw [hzu, hsa, zfSucc_def]
    ext x
    simp [or_comm]
  · subst h
    refine ⟨{a}, singleton_mem ha, (upair_abs (singleton_mem ha)).mpr (by ext; simp), ?_⟩
    rw [union_abs ha (singleton_mem ha) (succ_mem ha), zfSucc_def]
    ext x
    simp [or_comm]

@[simp] theorem number1_abs {z : ZFSet.{u}} (hz : z ∈ M) :
    isNumber1 M z ↔ z = ZFSet.zfNat 1 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨e, heM, he, hsucc⟩
    rw [empty_abs heM] at he
    rw [successor_abs heM hz] at hsucc
    rw [hsucc, he, ← ZFSet.zfNat_zero, zfSucc_zfNat]
  · refine ⟨∅, empty_mem, (empty_abs empty_mem).mpr rfl, ?_⟩
    rw [successor_abs empty_mem hz, ← ZFSet.zfNat_zero, zfSucc_zfNat]
    exact h

@[simp] theorem inl_abs {a z : ZFSet.{u}} (hz : z ∈ M) :
    isInl M a z ↔ z = zfInl a := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨e, heM, he, hp⟩
    rw [empty_abs heM] at he
    rw [pair_abs hz] at hp
    rw [hp, he, zfInl_def]
  · refine ⟨∅, empty_mem, (empty_abs empty_mem).mpr rfl, ?_⟩
    rw [pair_abs hz, h, zfInl_def]

@[simp] theorem inr_abs {b z : ZFSet.{u}} (hz : z ∈ M) :
    isInr M b z ↔ z = zfInr b := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨o, hoM, ho, hp⟩
    rw [number1_abs hoM] at ho
    rw [pair_abs hz] at hp
    rw [hp, ho, zfInr_def, ZFSet.zfNat_succ, ZFSet.zfNat_zero]
    simp
  · refine ⟨ZFSet.zfNat 1, zfNat_mem 1, (number1_abs (zfNat_mem 1)).mpr rfl, ?_⟩
    rw [pair_abs hz, h, zfInr_def, ZFSet.zfNat_succ, ZFSet.zfNat_zero]
    simp

@[simp] theorem sum_abs {A B Z : ZFSet.{u}} (hA : A ∈ M) (hB : B ∈ M) (hZ : Z ∈ M) :
    isSum M A B Z ↔ Z = zfSum A B := by
  refine ⟨fun h ↦ ZFSet.ext fun z ↦ ?_, fun h z hzM ↦ ?_⟩
  · rw [mem_zfSum_iff]
    refine ⟨fun hzZ ↦ ?_, ?_⟩
    · have hzM := transM hZ hzZ
      rcases (h z hzM).mp hzZ with ⟨a, _, haA, hinl⟩ | ⟨b, _, hbB, hinr⟩
      · exact Or.inl ⟨a, haA, (inl_abs hzM).mp hinl⟩
      · exact Or.inr ⟨b, hbB, (inr_abs hzM).mp hinr⟩
    · rintro (⟨a, haA, rfl⟩ | ⟨b, hbB, rfl⟩)
      · have haM := transM hA haA
        have hzM := pair_mem empty_mem haM
        exact (h (zfInl a) hzM).mpr (Or.inl ⟨a, haM, haA, (inl_abs hzM).mpr rfl⟩)
      · have hbM := transM hB hbB
        have hzM := pair_mem singleton_empty_mem hbM
        exact (h (zfInr b) hzM).mpr (Or.inr ⟨b, hbM, hbB, (inr_abs hzM).mpr rfl⟩)
  · rw [h, mem_zfSum_iff]
    refine ⟨?_, ?_⟩
    · rintro (⟨a, haA, rfl⟩ | ⟨b, hbB, rfl⟩)
      · exact Or.inl ⟨a, transM hA haA, haA, (inl_abs hzM).mpr rfl⟩
      · exact Or.inr ⟨b, transM hB hbB, hbB, (inr_abs hzM).mpr rfl⟩
    · rintro (⟨a, _, haA, hinl⟩ | ⟨b, _, hbB, hinr⟩)
      · exact Or.inl ⟨a, haA, (inl_abs hzM).mp hinl⟩
      · exact Or.inr ⟨b, hbB, (inr_abs hzM).mp hinr⟩

@[simp] theorem memrel_abs {A z : ZFSet.{u}} (hA : A ∈ M) (hz : z ∈ M) :
    isMemrel M A z ↔ z = zfMemrel A := by
  refine ⟨fun h ↦ ZFSet.ext fun p ↦ ?_, fun h p hpM ↦ ?_⟩
  · rw [mem_zfMemrel_iff]
    refine ⟨fun hpz ↦ ?_, fun ⟨x, hxA, y, hyA, hp, hxy⟩ ↦ ?_⟩
    · have hpM := transM hz hpz
      obtain ⟨x, _, hxA, y, _, hyA, hpx, hxy⟩ := (h p hpM).mp hpz
      exact ⟨x, hxA, y, hyA, (pair_abs hpM).mp hpx, hxy⟩
    · have hxM := transM hA hxA
      have hyM := transM hA hyA
      have hpM := hp ▸ pair_mem hxM hyM
      exact (h p hpM).mpr ⟨x, hxM, hxA, y, hyM, hyA, (pair_abs hpM).mpr hp, hxy⟩
  · rw [h, mem_zfMemrel_iff]
    refine ⟨fun ⟨x, hxA, y, hyA, hp, hxy⟩ ↦ ?_, ?_⟩
    · have hxM := transM hA hxA
      have hyM := transM hA hyA
      exact ⟨x, hxM, hxA, y, hyM, hyA, (pair_abs (hp ▸ pair_mem hxM hyM)).mpr hp, hxy⟩
    · rintro ⟨x, _, hxA, y, _, hyA, hpx, hxy⟩
      exact ⟨x, hxA, y, hyA, (pair_abs hpM).mp hpx, hxy⟩

@[simp] theorem relation_abs {r : ZFSet.{u}} (hr : r ∈ M) : isRelation M r ↔ zfRelation r := by
  refine ⟨fun h p hpr ↦ ?_, fun h p _ hpr ↦ ?_⟩
  · have hpM := transM hr hpr
    obtain ⟨x, _, y, _, hp⟩ := h p hpM hpr
    exact ⟨x, y, (pair_abs hpM).mp hp⟩
  · obtain ⟨x, y, rfl⟩ := h p hpr
    have hpM := transM hr hpr
    obtain ⟨hxM, hyM⟩ := pair_mem_iff.mp hpM
    exact ⟨x, hxM, y, hyM, (pair_abs hpM).mpr rfl⟩

@[simp] theorem function_abs {f : ZFSet.{u}} (hf : f ∈ M) : isFunction M f ↔ zfFunction f := by
  refine ⟨fun h x y₁ y₂ h1 h2 ↦ ?_, fun h x _ y₁ _ y₂ _ p₁ hp₁M p₂ hp₂M hpp₁ hpp₂ h1 h2 ↦ ?_⟩
  · have hp1 := transM hf h1
    have hp2 := transM hf h2
    obtain ⟨hxM, hy1M⟩ := pair_mem_iff.mp hp1
    have hy2M := (pair_mem_iff.mp hp2).2
    exact h x hxM y₁ hy1M y₂ hy2M (ZFSet.pair x y₁) hp1 (ZFSet.pair x y₂) hp2
      ((pair_abs hp1).mpr rfl) ((pair_abs hp2).mpr rfl) h1 h2
  · exact h x y₁ y₂ ((pair_abs hp₁M).mp hpp₁ ▸ h1) ((pair_abs hp₂M).mp hpp₂ ▸ h2)

@[simp] theorem typedFunction_abs {A B f : ZFSet.{u}} (hA : A ∈ M) (hB : B ∈ M) (hf : f ∈ M) :
    isTypedFunction M A B f ↔ ZFSet.IsFunc A B f := by
  constructor
  · rintro ⟨hsub, huniq⟩
    refine ⟨fun p hpf ↦ ?_, fun x hxA ↦ ?_⟩
    · have hpM := transM hf hpf
      obtain ⟨x, _, hxA, y, _, hyB, hp⟩ := hsub p hpM hpf
      exact ZFSet.mem_prod.mpr ⟨x, hxA, y, hyB, (pair_abs hpM).mp hp⟩
    · obtain ⟨y, ⟨_, p, hpM, hpf, hp⟩, hu⟩ := huniq x (transM hA hxA) hxA
      refine ⟨y, ?_, fun y' hy' ↦ ?_⟩
      · dsimp only
        rw [← (pair_abs hpM).mp hp]
        exact hpf
      · have hp'M := transM hf hy'
        have hy'M := (pair_mem_iff.mp hp'M).2
        exact hu y' ⟨hy'M, ZFSet.pair x y', hp'M, hy', (pair_abs hp'M).mpr rfl⟩
  · rintro ⟨hsub, huniq⟩
    refine ⟨fun p _ hpf ↦ ?_, fun x _ hxA ↦ ?_⟩
    · obtain ⟨x, hxA, y, hyB, rfl⟩ := ZFSet.mem_prod.mp (hsub hpf)
      exact ⟨x, transM hA hxA, hxA, y, transM hB hyB, hyB,
        (pair_abs (pair_mem (transM hA hxA) (transM hB hyB))).mpr rfl⟩
    · obtain ⟨y, hyf, hu⟩ := huniq x hxA
      have hpM := transM hf hyf
      have hyM := (pair_mem_iff.mp hpM).2
      refine ⟨y, ⟨hyM, ZFSet.pair x y, hpM, hyf, (pair_abs hpM).mpr rfl⟩, ?_⟩
      rintro y' ⟨_, p, hp'M, hp'f, hpp'⟩
      refine hu y' ?_
      dsimp only
      rw [← (pair_abs hp'M).mp hpp']
      exact hp'f

@[simp] theorem transitiveSet_abs {a : ZFSet.{u}} (ha : a ∈ M) :
    isTransitiveSet M a ↔ a.IsTransitive :=
  ⟨fun h x hxa ↦ (subset_abs (transM ha hxa)).mp (h x (transM ha hxa) hxa),
    fun h x _ hxa ↦ (subset_abs (transM ha hxa)).mpr (h x hxa)⟩

@[simp] theorem ordinal_abs {a : ZFSet.{u}} (ha : a ∈ M) : isOrdinal M a ↔ a.IsOrdinal := by
  rw [isOrdinal_def, transitiveSet_abs ha, ZFSet.isOrdinal_iff_forall_mem_isTransitive]
  refine and_congr_right fun _ ↦ ⟨fun h x hxa ↦ ?_, fun h x _ hxa ↦ ?_⟩
  · exact (transitiveSet_abs (transM ha hxa)).mp (h x (transM ha hxa) hxa)
  · exact (transitiveSet_abs (transM ha hxa)).mpr (h x hxa)

@[simp] theorem limitOrdinal_abs {a : ZFSet.{u}} (ha : a ∈ M) :
    isLimitOrdinal M a ↔ isLimitOrd a := by
  rw [isLimitOrdinal_def, isLimitOrd_def, ordinal_abs ha, empty_abs ha]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h x hxa ↦ ?_, fun h x _ hxa ↦ ?_⟩
  · obtain ⟨y, hyM, hya, hsy⟩ := h x (transM ha hxa) hxa
    exact (successor_abs (transM ha hxa) hyM).mp hsy ▸ hya
  · exact ⟨zfSucc x, succ_mem (transM ha hxa), h x hxa,
      (successor_abs (transM ha hxa) (succ_mem (transM ha hxa))).mpr rfl⟩

@[simp] theorem successorOrdinal_abs {a : ZFSet.{u}} (ha : a ∈ M) :
    isSuccessorOrdinal M a ↔ isSuccOrd a := by
  rw [isSuccessorOrdinal_def, isSuccOrd_def, ordinal_abs ha, empty_abs ha, limitOrdinal_abs ha]

@[simp] theorem omega_abs {a : ZFSet.{u}} (ha : a ∈ M) :
    isOmega M a ↔ a = ZFSet.omega := by
  constructor
  · rintro ⟨hlim, hno⟩
    rw [limitOrdinal_abs ha] at hlim
    obtain ⟨haOrd, hlimOrd⟩ := isLimitOrd_iff_isSuccLimit.mp hlim
    rcases lt_trichotomy a.rank Ordinal.omega0 with hlt | heq | hgt
    · exact ((Ordinal.omega0_le_of_isSuccLimit hlimOrd).not_gt hlt).elim
    · rw [← haOrd.toZFSet_rank_eq, heq, ZFSet.omega_eq_toZFSet_omega0]
    · have hmem : (ZFSet.omega : ZFSet.{u}) ∈ a := by
        rw [ZFSet.omega_eq_toZFSet_omega0, ← haOrd.toZFSet_rank_eq, Ordinal.toZFSet_mem_toZFSet_iff]
        exact hgt
      have homLim : isLimitOrd (ZFSet.omega : ZFSet.{u}) :=
        isLimitOrd_iff_isSuccLimit.mpr ⟨ZFSet.isOrdinal_omega,
          ZFSet.rank_omega ▸ Ordinal.isSuccLimit_omega0⟩
      exact (hno ZFSet.omega hM.omegaMem hmem
        ((limitOrdinal_abs hM.omegaMem).mpr homLim)).elim
  · rintro rfl
    refine ⟨(limitOrdinal_abs hM.omegaMem).mpr (isLimitOrd_iff_isSuccLimit.mpr
      ⟨ZFSet.isOrdinal_omega, ZFSet.rank_omega ▸ Ordinal.isSuccLimit_omega0⟩),
      fun x hxM hxom hxlim ↦ ?_⟩
    rw [limitOrdinal_abs hxM] at hxlim
    obtain ⟨_, hxLim⟩ := isLimitOrd_iff_isSuccLimit.mp hxlim
    have hxlt : x.rank < Ordinal.omega0 := ZFSet.rank_omega ▸ ZFSet.rank_lt_of_mem hxom
    exact ((Ordinal.omega0_le_of_isSuccLimit hxLim).not_gt hxlt).elim

@[simp] theorem finiteOrdinal_abs {n : ZFSet.{u}} (hn : n ∈ M) :
    isFiniteOrdinal M n ↔ n ∈ ZFSet.omega := by
  rw [isFiniteOrdinal_def, ordinal_abs hn, limitOrdinal_abs hn]
  constructor
  · rintro ⟨hnOrd, hnlim, hno⟩
    by_contra hnot
    rw [ZFSet.omega_eq_toZFSet_omega0, ← hnOrd.toZFSet_rank_eq, Ordinal.toZFSet_mem_toZFSet_iff,
      not_lt] at hnot
    rcases eq_or_lt_of_le hnot with heq | hgt
    · apply hnlim
      refine isLimitOrd_iff_isSuccLimit.mpr ⟨hnOrd, heq ▸ Ordinal.isSuccLimit_omega0⟩
    · have hmem : (ZFSet.omega : ZFSet.{u}) ∈ n := by
        rw [ZFSet.omega_eq_toZFSet_omega0, ← hnOrd.toZFSet_rank_eq, Ordinal.toZFSet_mem_toZFSet_iff]
        exact hgt
      have homLim : isLimitOrd (ZFSet.omega : ZFSet.{u}) :=
        isLimitOrd_iff_isSuccLimit.mpr ⟨ZFSet.isOrdinal_omega,
          ZFSet.rank_omega ▸ Ordinal.isSuccLimit_omega0⟩
      exact hno ZFSet.omega hM.omegaMem hmem ((limitOrdinal_abs hM.omegaMem).mpr homLim)
  · intro hnom
    have hnOrd : n.IsOrdinal := ZFSet.isOrdinal_omega.mem hnom
    have hnlt : n.rank < Ordinal.omega0 := ZFSet.rank_omega ▸ ZFSet.rank_lt_of_mem hnom
    refine ⟨hnOrd, fun hlim ↦ ?_, fun x hxM hxn hxlim ↦ ?_⟩
    · exact ((Ordinal.omega0_le_of_isSuccLimit (isLimitOrd_iff_isSuccLimit.mp hlim).2).not_gt
        hnlt).elim
    · rw [limitOrdinal_abs hxM] at hxlim
      have hxlt : x.rank < Ordinal.omega0 := (ZFSet.rank_lt_of_mem hxn).trans hnlt
      exact ((Ordinal.omega0_le_of_isSuccLimit (isLimitOrd_iff_isSuccLimit.mp hxlim).2).not_gt
        hxlt).elim

end MTrivialTheory

/-! ### 2. Closure and absoluteness inside `IsMBasic` -/

section MBasicTheory

variable {M : ZFClass.{u}} [hMB : IsMBasic M]

theorem sdiff_mem {a b : ZFSet.{u}} (ha : a ∈ M) (hb : b ∈ M) : a \ b ∈ M := by
  have heq : a \ b = a.sep (fun x ↦ x ∉ b) := ZFSet.ext fun x ↦ by simp [ZFSet.mem_sdiff]
  exact heq ▸ sep_mem_of_separationAx (hMB.diffSep b hb) ha

theorem sInter_mem {A : ZFSet.{u}} (hA : A ∈ M) : ⋂₀ A ∈ M := by
  rcases ZFSet.eq_empty_or_nonempty A with rfl | hne
  · simpa using (empty_mem (M := M))
  · obtain ⟨y₀, hy₀⟩ := hne
    have hneA : A.Nonempty := ⟨y₀, hy₀⟩
    have hy₀M := transM hA hy₀
    have heq : ⋂₀ A = y₀.sep (fun x ↦ ∀ y ∈ M, y ∈ A → x ∈ y) := ZFSet.ext fun x ↦ by
      rw [ZFSet.mem_sep, ZFSet.mem_sInter hneA]
      exact ⟨fun hall ↦ ⟨hall y₀ hy₀, fun y _ hyA ↦ hall y hyA⟩,
        fun ⟨_, hall⟩ y hyA ↦ hall y (transM hA hyA) hyA⟩
    exact heq ▸ sep_mem_of_separationAx (hMB.interSep A hA) hy₀M

theorem inter_mem {a b : ZFSet.{u}} (ha : a ∈ M) (hb : b ∈ M) : a ∩ b ∈ M := by
  have hne : ({a, b} : ZFSet.{u}).Nonempty := ⟨a, by simp⟩
  have heq : a ∩ b = ⋂₀ ({a, b} : ZFSet.{u}) := by
    ext x
    rw [ZFSet.mem_inter, ZFSet.mem_sInter hne]
    simp
  exact heq ▸ sInter_mem (upair_mem ha hb)

theorem prod_mem {A B : ZFSet.{u}} (hA : A ∈ M) (hB : B ∈ M) : A.prod B ∈ M := by
  have hU : A ∪ B ∈ M := union_mem hA hB
  have hP1 : (A ∪ B).powerset.sep (· ∈ M) ∈ M := powerset_sep_mem hU
  have hP2 : ((A ∪ B).powerset.sep (· ∈ M)).powerset.sep (· ∈ M) ∈ M := powerset_sep_mem hP1
  have hsub : A.prod B ⊆ ((A ∪ B).powerset.sep (· ∈ M)).powerset.sep (· ∈ M) := by
    intro p hp
    obtain ⟨x, hxA, y, hyB, rfl⟩ := ZFSet.mem_prod.mp hp
    have hxM := transM hA hxA
    have hyM := transM hB hyB
    have hxs : ({x} : ZFSet.{u}) ∈ (A ∪ B).powerset.sep (· ∈ M) :=
      ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr fun w hw ↦
        ZFSet.mem_union.mpr (Or.inl (ZFSet.mem_singleton.mp hw ▸ hxA)), singleton_mem hxM⟩
    have hxy : ({x, y} : ZFSet.{u}) ∈ (A ∪ B).powerset.sep (· ∈ M) :=
      ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr fun w hw ↦ by
        rcases ZFSet.mem_insert_iff.mp hw with rfl | hwy
        · exact ZFSet.mem_union.mpr (Or.inl hxA)
        · exact ZFSet.mem_union.mpr (Or.inr (ZFSet.mem_singleton.mp hwy ▸ hyB)), upair_mem hxM hyM⟩
    refine ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr fun w hw ↦ ?_, pair_mem hxM hyM⟩
    rw [ZFSet.pair, ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hw
    rcases hw with rfl | rfl
    exacts [hxs, hxy]
  have heq : A.prod B = (((A ∪ B).powerset.sep (· ∈ M)).powerset.sep (· ∈ M)).sep
      (fun z ↦ ∃ x ∈ M, x ∈ A ∧ ∃ y ∈ M, y ∈ B ∧ isPair M x y z) := ZFSet.ext fun u ↦ by
    rw [ZFSet.mem_sep]
    refine ⟨fun hu ↦ ⟨hsub hu, ?_⟩, ?_⟩
    · obtain ⟨x, hxA, y, hyB, rfl⟩ := ZFSet.mem_prod.mp hu
      have hxM := transM hA hxA
      have hyM := transM hB hyB
      exact ⟨x, hxM, hxA, y, hyM, hyB, (pair_abs (pair_mem hxM hyM)).mpr rfl⟩
    · rintro ⟨huP2, x, _, hxA, y, _, hyB, hpair⟩
      have hu_eq : u = ZFSet.pair x y := (pair_abs (transM hP2 huP2)).mp hpair
      rw [hu_eq]
      exact ZFSet.pair_mem_prod.mpr ⟨hxA, hyB⟩
  exact heq ▸ sep_mem_of_separationAx (hMB.cartprodSep A hA B hB) hP2

theorem zfSum_mem {A B : ZFSet.{u}} (hA : A ∈ M) (hB : B ∈ M) : zfSum A B ∈ M := by
  have heq : zfSum A B = (({(∅ : ZFSet.{u})} : ZFSet.{u}).prod A) ∪
      (({({(∅ : ZFSet.{u})} : ZFSet.{u})} : ZFSet.{u}).prod B) := ZFSet.ext fun z ↦ by
    rw [mem_zfSum_iff, ZFSet.mem_union, ZFSet.mem_prod, ZFSet.mem_prod]
    constructor
    · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact Or.inl ⟨∅, ZFSet.mem_singleton.mpr rfl, a, ha, rfl⟩
      · exact Or.inr ⟨{∅}, ZFSet.mem_singleton.mpr rfl, b, hb, rfl⟩
    · rintro (⟨u, hu, a, ha, rfl⟩ | ⟨v, hv, b, hb, rfl⟩)
      · rw [ZFSet.mem_singleton.mp hu]
        exact Or.inl ⟨a, ha, rfl⟩
      · rw [ZFSet.mem_singleton.mp hv]
        exact Or.inr ⟨b, hb, rfl⟩
  exact heq ▸ union_mem (prod_mem singleton_empty_mem hA)
    (prod_mem (singleton_mem singleton_empty_mem) hB)

theorem zfImage_mem {r A : ZFSet.{u}} (hr : r ∈ M) (hA : A ∈ M) : zfImage r A ∈ M := by
  have hU : ⋃₀ (⋃₀ r) ∈ M := sUnion_mem (sUnion_mem hr)
  have heq : zfImage r A = (⋃₀ (⋃₀ r)).sep
      (fun y ↦ ∃ p ∈ M, p ∈ r ∧ ∃ x ∈ M, x ∈ A ∧ isPair M x y p) := ZFSet.ext fun y ↦ by
    rw [ZFSet.mem_sep, mem_zfImage_iff]
    refine ⟨fun ⟨x, hxA, hxy⟩ ↦ ?_, fun ⟨_, p, hpM, hpr, x, _, hxA, hp⟩ ↦ ?_⟩
    · have hpM := transM hr hxy
      obtain ⟨_, hyU⟩ := mem_sUnion_sUnion_of_pair_mem hxy
      exact ⟨hyU, ZFSet.pair x y, hpM, hxy, x, transM hA hxA, hxA, (pair_abs hpM).mpr rfl⟩
    · exact ⟨x, hxA, (pair_abs hpM).mp hp ▸ hpr⟩
  exact heq ▸ sep_mem_of_separationAx (hMB.imageSep A hA r hr) hU

theorem zfConverse_mem {r : ZFSet.{u}} (hr : r ∈ M) : zfConverse r ∈ M := by
  have hU : (⋃₀ (⋃₀ r)).prod (⋃₀ (⋃₀ r)) ∈ M :=
    prod_mem (sUnion_mem (sUnion_mem hr)) (sUnion_mem (sUnion_mem hr))
  have heq : zfConverse r = ((⋃₀ (⋃₀ r)).prod (⋃₀ (⋃₀ r))).sep
      (fun z ↦ ∃ p ∈ M, p ∈ r ∧ ∃ x ∈ M, ∃ y ∈ M, isPair M x y p ∧ isPair M y x z) := by
    ext z
    rw [ZFSet.mem_sep, mem_zfConverse_iff]
    refine ⟨fun ⟨x, y, hz, hxy⟩ ↦ ?_, ?_⟩
    · have hpM := transM hr hxy
      obtain ⟨hxM, hyM⟩ := pair_mem_iff.mp hpM
      obtain ⟨hxU, hyU⟩ := mem_sUnion_sUnion_of_pair_mem hxy
      exact ⟨hz ▸ ZFSet.pair_mem_prod.mpr ⟨hyU, hxU⟩, ZFSet.pair x y, hpM, hxy, x, hxM, y, hyM,
        (pair_abs hpM).mpr rfl, (pair_abs (hz ▸ pair_mem hyM hxM)).mpr hz⟩
    · rintro ⟨hzU, p, hpM, hpr, x, _, y, _, hpxy, hzyx⟩
      exact ⟨x, y, (pair_abs (transM hU hzU)).mp hzyx, (pair_abs hpM).mp hpxy ▸ hpr⟩
  exact heq ▸ sep_mem_of_separationAx (hMB.converseSep r hr) hU

theorem zfPreImage_mem {r A : ZFSet.{u}} (hr : r ∈ M) (hA : A ∈ M) : zfPreImage r A ∈ M :=
  zfImage_mem (zfConverse_mem hr) hA

theorem zfDomain_mem {r : ZFSet.{u}} (hr : r ∈ M) : zfDomain r ∈ M := by
  have heq : zfDomain r = zfPreImage r (⋃₀ (⋃₀ r)) := ZFSet.ext fun x ↦ by
    rw [mem_zfDomain_iff, mem_zfPreImage_iff]
    exact ⟨fun ⟨y, hxy⟩ ↦ ⟨y, (mem_sUnion_sUnion_of_pair_mem hxy).2, hxy⟩,
      fun ⟨y, _, hxy⟩ ↦ ⟨y, hxy⟩⟩
  exact heq ▸ zfPreImage_mem hr (sUnion_mem (sUnion_mem hr))

theorem zfRange_mem {r : ZFSet.{u}} (hr : r ∈ M) : zfRange r ∈ M := by
  have heq : zfRange r = zfImage r (⋃₀ (⋃₀ r)) := ZFSet.ext fun y ↦ by
    rw [mem_zfRange_iff, mem_zfImage_iff]
    exact ⟨fun ⟨x, hxy⟩ ↦ ⟨x, (mem_sUnion_sUnion_of_pair_mem hxy).1, hxy⟩,
      fun ⟨x, _, hxy⟩ ↦ ⟨x, hxy⟩⟩
  exact heq ▸ zfImage_mem hr (sUnion_mem (sUnion_mem hr))

theorem zfField_mem {r : ZFSet.{u}} (hr : r ∈ M) : zfField r ∈ M :=
  union_mem (zfDomain_mem hr) (zfRange_mem hr)

@[simp] theorem field_abs {r z : ZFSet.{u}} (hr : r ∈ M) (hz : z ∈ M) :
    isField M r z ↔ z = zfField r := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨d, hdM, rng, hrngM, hd, hrng, hu⟩
    rw [domain_abs hr hdM] at hd
    rw [range_abs hr hrngM] at hrng
    rw [union_abs hdM hrngM hz] at hu
    rw [hu, hd, hrng, zfField_def]
  · refine ⟨zfDomain r, zfDomain_mem hr, zfRange r, zfRange_mem hr,
      (domain_abs hr (zfDomain_mem hr)).mpr rfl, (range_abs hr (zfRange_mem hr)).mpr rfl, ?_⟩
    rw [union_abs (zfDomain_mem hr) (zfRange_mem hr) hz]
    exact h

theorem zfRestrict_mem {r A : ZFSet.{u}} (hr : r ∈ M) (hA : A ∈ M) : zfRestrict r A ∈ M := by
  have heq : zfRestrict r A = r.sep (fun z ↦ ∃ x ∈ M, x ∈ A ∧ ∃ y ∈ M, isPair M x y z) := by
    ext p
    rw [ZFSet.mem_sep, mem_zfRestrict_iff]
    refine ⟨fun ⟨hpr, x, hxA, y, hp⟩ ↦ ?_, fun ⟨hpr, x, _, hxA, y, _, hp⟩ ↦ ?_⟩
    · have hpM := transM hr hpr
      exact ⟨hpr, x, transM hA hxA, hxA, y, (pair_mem_iff.mp (hp ▸ hpM)).2, (pair_abs hpM).mpr hp⟩
    · exact ⟨hpr, x, hxA, y, (pair_abs (transM hr hpr)).mp hp⟩
  exact heq ▸ sep_mem_of_separationAx (hMB.restrictionSep A hA) hr

theorem zfCompRel_mem {r s : ZFSet.{u}} (hr : r ∈ M) (hs : s ∈ M) : zfCompRel r s ∈ M := by
  have hB : (zfDomain s).prod (zfRange r) ∈ M := prod_mem (zfDomain_mem hs) (zfRange_mem hr)
  have heq : zfCompRel r s = ((zfDomain s).prod (zfRange r)).sep (fun xz ↦
      ∃ x ∈ M, ∃ y ∈ M, ∃ z ∈ M, ∃ xy ∈ M, ∃ yz ∈ M,
        isPair M x z xz ∧ isPair M x y xy ∧ isPair M y z yz ∧ xy ∈ s ∧ yz ∈ r) := by
    ext xz
    rw [ZFSet.mem_sep, mem_zfCompRel_iff]
    refine ⟨fun ⟨x, y, z', hxz, hxy, hyz⟩ ↦ ?_, ?_⟩
    · have hxyM := transM hs hxy
      have hyzM := transM hr hyz
      obtain ⟨hxM, hyM⟩ := pair_mem_iff.mp hxyM
      have hz'M := (pair_mem_iff.mp hyzM).2
      have hxzM := hxz ▸ pair_mem hxM hz'M
      exact ⟨hxz ▸ ZFSet.pair_mem_prod.mpr ⟨mem_zfDomain_iff.mpr ⟨y, hxy⟩,
          mem_zfRange_iff.mpr ⟨y, hyz⟩⟩,
        x, hxM, y, hyM, z', hz'M, ZFSet.pair x y, hxyM, ZFSet.pair y z', hyzM,
        (pair_abs hxzM).mpr hxz, (pair_abs hxyM).mpr rfl, (pair_abs hyzM).mpr rfl, hxy, hyz⟩
    · rintro ⟨hxzB, x, _, y, _, z', _, xy, hxyM, yz, hyzM, hpxz, hpxy, hpyz, hsxy, hryz⟩
      exact ⟨x, y, z', (pair_abs (transM hB hxzB)).mp hpxz,
        (pair_abs hxyM).mp hpxy ▸ hsxy, (pair_abs hyzM).mp hpyz ▸ hryz⟩
  exact heq ▸ sep_mem_of_separationAx (hMB.compSep r hr s hs) hB

theorem zfMemrel_mem {A : ZFSet.{u}} (hA : A ∈ M) : zfMemrel A ∈ M := by
  have heq : zfMemrel A = (A.prod A).sep
      (fun z ↦ ∃ x ∈ M, ∃ y ∈ M, isPair M x y z ∧ x ∈ y) := ZFSet.ext fun p ↦ by
    rw [ZFSet.mem_sep, mem_zfMemrel_iff, ZFSet.mem_prod]
    refine ⟨fun ⟨x, hxA, y, hyA, hp, hxy⟩ ↦ ?_, ?_⟩
    · have hxM := transM hA hxA
      have hyM := transM hA hyA
      exact ⟨⟨x, hxA, y, hyA, hp⟩, x, hxM, y, hyM, (pair_abs (hp ▸ pair_mem hxM hyM)).mpr hp, hxy⟩
    · rintro ⟨⟨a, haA, b, hbA, hp⟩, x, _, y, _, hpxy, hxy⟩
      have hpM := transM (prod_mem hA hA) (ZFSet.pair_mem_prod.mpr ⟨haA, hbA⟩)
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp (hp.symm.trans ((pair_abs (hp ▸ hpM)).mp hpxy))
      exact ⟨a, haA, b, hbA, hp, hxy⟩
  exact heq ▸ sep_mem_of_separationAx hMB.memrelSep (prod_mem hA hA)

theorem funApply_mem {f x : ZFSet.{u}} (hf : f ∈ M) (hx : x ∈ M) : zfApply f x ∈ M :=
  sUnion_mem (zfImage_mem hf (singleton_mem hx))

@[simp] theorem funApply_abs {f x y : ZFSet.{u}} (hf : f ∈ M) (hx : x ∈ M) (hy : y ∈ M) :
    isFunApply M f x y ↔ y = zfApply f x := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨xs, hxsM, fxs, hfxsM, hxs, hfxs, hyfxs⟩
    rw [upair_abs hxsM] at hxs
    have hxs_eq : xs = {x} := by rw [hxs]; ext; simp
    rw [image_abs hf hxsM hfxsM] at hfxs
    rw [bigUnion_abs hfxsM hy] at hyfxs
    rw [hyfxs, hfxs, hxs_eq, zfApply_def]
  · refine ⟨{x}, singleton_mem hx, zfImage f {x}, zfImage_mem hf (singleton_mem hx),
      (upair_abs (singleton_mem hx)).mpr (by ext; simp),
      (image_abs hf (singleton_mem hx) (zfImage_mem hf (singleton_mem hx))).mpr rfl, ?_⟩
    rw [bigUnion_abs (zfImage_mem hf (singleton_mem hx)) hy]
    exact h

theorem typedFuns_nat_mem {n B : ZFSet.{u}} (hn : n ∈ ZFSet.omega) (hB : B ∈ M) :
    ZFSet.funs n B ∈ M := by
  obtain ⟨k, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hn
  induction k with
  | zero =>
    have heq : ZFSet.funs (ZFSet.zfNat.{u} 0) B = {∅} := by
      ext f
      rw [ZFSet.mem_funs, ZFSet.mem_singleton, ZFSet.zfNat_zero]
      refine ⟨fun ⟨hsub, _⟩ ↦ ZFSet.ext fun q ↦ ⟨fun hq ↦ ?_, fun hq ↦
        (ZFSet.notMem_empty q hq).elim⟩, fun h ↦ ?_⟩
      · obtain ⟨x, hx0, _⟩ := ZFSet.mem_prod.mp (hsub hq)
        exact (ZFSet.notMem_empty x hx0).elim
      · subst h
        exact ⟨ZFSet.empty_subset _, fun z hz ↦ (ZFSet.notMem_empty z hz).elim⟩
    exact heq ▸ singleton_empty_mem
  | succ k ih =>
    have hS : ZFSet.funs (ZFSet.zfNat.{u} k) B ∈ M := ih (ZFSet.zfNat_mem_omega k)
    let k' := ZFSet.zfNat.{u} k
    let S := ZFSet.funs k' B
    let P : ZFSet.{u} → ZFSet.{u} → Prop := fun p y ↦
      ∃ b ∈ B, ∃ g ∈ S, p = ZFSet.pair b g ∧ y = insert (ZFSet.pair k' b) g
    have huniv : Univalent M (B.prod S) P := by
      rintro _ _ _ _ _ _ _ ⟨b₁, _, g₁, _, hp1, rfl⟩ ⟨b₂, _, g₂, _, hp2, rfl⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp (hp1.symm.trans hp2)
      rfl
    obtain ⟨Y, hYM, hY⟩ := hMB.toIsMTrivial.replacement P (B.prod S) (prod_mem hB hS) huniv
    have hsub : ZFSet.funs (ZFSet.zfNat.{u} (k + 1)) B ⊆ Y := by
      intro f hf
      rw [ZFSet.mem_funs, ZFSet.zfNat_succ] at hf
      let b := zfApply f k'
      let g := zfRestrict f k'
      have hbk : ZFSet.pair k' b ∈ f ∧ b ∈ B :=
        pair_zfApply_mem_of_isFunc hf (ZFSet.mem_insert k' k')
      have hgS : g ∈ S := by
        rw [ZFSet.mem_funs]
        refine ⟨fun q hq ↦ ?_, fun x hx ↦ ?_⟩
        · obtain ⟨hqf, x, hxk, y, hq⟩ := mem_zfRestrict_iff.mp hq
          obtain ⟨_, _, _, hyB, heq⟩ := ZFSet.mem_prod.mp (hf.1 hqf)
          obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp (hq.symm.trans heq)
          rw [hq]
          exact ZFSet.pair_mem_prod.mpr ⟨hxk, hyB⟩
        · obtain ⟨y, hyf, hu⟩ := hf.2 x (ZFSet.mem_insert_of_mem k' hx)
          exact ⟨y, pair_mem_zfRestrict_iff.mpr ⟨hx, hyf⟩,
            fun y' hy' ↦ hu y' (pair_mem_zfRestrict_iff.mp hy').2⟩
      have hfeq : f = insert (ZFSet.pair k' b) g := by
        ext q
        rw [ZFSet.mem_insert_iff]
        refine ⟨fun hqf ↦ ?_, fun hq ↦ hq.elim (· ▸ hbk.1) fun hqg ↦
          (mem_zfRestrict_iff.mp hqg).1⟩
        obtain ⟨x, hx, y, _, rfl⟩ := ZFSet.mem_prod.mp (hf.1 hqf)
        rcases ZFSet.mem_insert_iff.mp hx with rfl | hxk
        · obtain ⟨w, _, hu⟩ := hf.2 k' (ZFSet.mem_insert k' k')
          have hyw : y = w := hu y hqf
          have hbw : b = w := hu b hbk.1
          exact Or.inl (by rw [hyw, hbw])
        · exact Or.inr (pair_mem_zfRestrict_iff.mpr ⟨hxk, hqf⟩)
      have hbM := transM hB hbk.2
      have hgM := transM hS hgS
      have hfM : f ∈ M := hfeq ▸ insert_mem (pair_mem (zfNat_mem k) hbM) hgM
      exact hY f hfM ⟨ZFSet.pair b g, pair_mem hbM hgM,
        ZFSet.pair_mem_prod.mpr ⟨hbk.2, hgS⟩, b, hbk.2, g, hgS, rfl, hfeq⟩
    have heq : ZFSet.funs (ZFSet.zfNat.{u} (k + 1)) B =
        Y.sep (fun f ↦ isTypedFunction M (ZFSet.zfNat.{u} (k + 1)) B f) := by
      ext f
      rw [ZFSet.mem_sep, ZFSet.mem_funs]
      refine ⟨fun hf ↦ let hfm := ZFSet.mem_funs.mpr hf
        ⟨hsub hfm, (typedFunction_abs (zfNat_mem (k + 1)) hB
          (transM hYM (hsub hfm))).mpr hf⟩, fun ⟨hfY, htf⟩ ↦
        (typedFunction_abs (zfNat_mem (k + 1)) hB (transM hYM hfY)).mp htf⟩
    exact heq ▸ sep_mem_of_separationAx
      (hMB.funspaceSuccSep (ZFSet.zfNat.{u} (k + 1)) (zfNat_mem (k + 1)) B hB) hYM

end MBasicTheory

/-! ### 3. Canonical `IsMBasic` instance on `Set.univ` -/

section UnivInstance

private lemma univ_separationAx (P : ZFSet.{u} → Prop) :
    SeparationAx (Set.univ : ZFClass.{u}) P := fun z _ ↦
  ⟨z.sep P, Set.mem_univ _, fun _ _ ↦ ZFSet.mem_sep⟩

/-- `Set.univ` (the ambient universe `V`) satisfies Paulson's `IsMBasic` (and hence
`IsMTrivial`). -/
instance instIsMBasicUniv : IsMBasic (Set.univ : ZFClass.{u}) where
  transM := ZFClass.isTransitiveClass_univ
  upairAx x _ y _ := ⟨{x, y}, Set.mem_univ _, by simp, by simp, fun z _ hz ↦ by simpa using hz⟩
  unionAx x _ := ⟨⋃₀ x, Set.mem_univ _, fun z _ ↦ by
    rw [ZFSet.mem_sUnion]
    exact ⟨fun ⟨y, hyx, hzy⟩ ↦ ⟨y, Set.mem_univ _, hyx, hzy⟩, fun ⟨y, _, hyx, hzy⟩ ↦ ⟨y, hyx, hzy⟩⟩⟩
  powerAx x _ := ⟨x.powerset, Set.mem_univ _, fun z _ ↦ by
    rw [ZFSet.mem_powerset]
    exact ⟨fun hzx w _ hwz ↦ hzx hwz, fun h w hwz ↦ h w (Set.mem_univ _) hwz⟩⟩
  replacement P A _ _ := by
    classical
    let f : A → ZFSet.{u} := fun x ↦
      if h : ∃ b, P x.1 b then Classical.choose h else ∅
    refine ⟨ZFSet.range f, Set.mem_univ _, fun b _ ⟨x, _, hxA, hP⟩ ↦ ?_⟩
    rw [ZFSet.mem_range]
    have hex : ∃ b', P x b' := ⟨b, hP⟩
    have heq : Classical.choose hex = b := by
      have hun := ‹Univalent Set.univ A P› x (Set.mem_univ _) hxA
        (Classical.choose hex) (Set.mem_univ _) b (Set.mem_univ _)
        (Classical.choose_spec hex) hP
      exact hun
    exact ⟨⟨x, hxA⟩, by simp [f, hex, heq]⟩
  omegaMem := Set.mem_univ _
  interSep _ _ := univ_separationAx _
  diffSep _ _ := univ_separationAx _
  cartprodSep _ _ _ _ := univ_separationAx _
  imageSep _ _ _ _ := univ_separationAx _
  converseSep _ _ := univ_separationAx _
  restrictionSep _ _ := univ_separationAx _
  compSep _ _ _ _ := univ_separationAx _
  predSep _ _ _ _ := univ_separationAx _
  memrelSep := univ_separationAx _
  funspaceSuccSep _ _ _ _ := univ_separationAx _
  rtranclSep _ _ _ _ := univ_separationAx _
  ordIsoSep _ _ _ _ := univ_separationAx _
  ordIsoImgSep _ _ _ _ := univ_separationAx _

end UnivInstance

/-! ### 4. Higher-order syntax (`isLambda`, `Relation1`, `relation1`, `Relation2`) -/

section HigherOrderOps

/-- Relativized λ-abstraction `is_lambda(M, A, is_b, z)` (`§6.3`). -/
def isLambda (M : ZFClass.{u}) (A : ZFSet.{u}) (isB : ZFSet.{u} → ZFSet.{u} → Prop)
    (z : ZFSet.{u}) : Prop :=
  ∀ p ∈ M, p ∈ z ↔ ∃ u ∈ M, ∃ v ∈ M, u ∈ A ∧ isPair M u v p ∧ isB u v

theorem isLambda_def (M : ZFClass.{u}) (A : ZFSet.{u}) (isB : ZFSet.{u} → ZFSet.{u} → Prop)
    (z : ZFSet.{u}) :
    isLambda M A isB z =
      (∀ p ∈ M, p ∈ z ↔ ∃ u ∈ M, ∃ v ∈ M, u ∈ A ∧ isPair M u v p ∧ isB u v) :=
  rfl

/-- Domain-restricted unary relation equivalence `Relation1(M, A, is_f, f)` (`§6.3`). -/
def Relation1 (M : ZFClass.{u}) (A : ZFSet.{u}) (isF : ZFSet.{u} → ZFSet.{u} → Prop)
    (f : ZFSet.{u} → ZFSet.{u}) : Prop :=
  ∀ x ∈ M, ∀ y ∈ M, x ∈ A → (isF x y ↔ y = f x)

theorem relation1Domain_def (M : ZFClass.{u}) (A : ZFSet.{u}) (isF : ZFSet.{u} → ZFSet.{u} → Prop)
    (f : ZFSet.{u} → ZFSet.{u}) :
    Relation1 M A isF f = ∀ x ∈ M, ∀ y ∈ M, x ∈ A → (isF x y ↔ y = f x) :=
  rfl

/-- Unrestricted unary relation equivalence `relation1(M, is_f, f)` (`§7.1`). -/
def relation1 (M : ZFClass.{u}) (isF : ZFSet.{u} → ZFSet.{u} → Prop)
    (f : ZFSet.{u} → ZFSet.{u}) : Prop :=
  ∀ x ∈ M, ∀ y ∈ M, isF x y ↔ y = f x

theorem relation1_def (M : ZFClass.{u}) (isF : ZFSet.{u} → ZFSet.{u} → Prop)
    (f : ZFSet.{u} → ZFSet.{u}) :
    relation1 M isF f = ∀ x ∈ M, ∀ y ∈ M, isF x y ↔ y = f x :=
  rfl

/-- Domain-restricted binary relation equivalence `Relation2(M, A, B, is_f, f)` (`§6.3`, `§8.1`). -/
def Relation2 (M : ZFClass.{u}) (A B : ZFSet.{u}) (isF : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop)
    (f : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) : Prop :=
  ∀ x ∈ M, ∀ y ∈ M, ∀ z ∈ M, x ∈ A → y ∈ B → (isF x y z ↔ z = f x y)

theorem relation2Domain_def (M : ZFClass.{u}) (A B : ZFSet.{u})
    (isF : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop) (f : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) :
    Relation2 M A B isF f = ∀ x ∈ M, ∀ y ∈ M, ∀ z ∈ M, x ∈ A → y ∈ B → (isF x y z ↔ z = f x y) :=
  rfl

/-- Absoluteness of λ-abstraction (`§6.3`): `isLambda M A isB z ↔ z = mkFn A b`. -/
theorem lambda_abs {M : ZFClass.{u}} [IsMTrivial M] {A z : ZFSet.{u}}
    {isB : ZFSet.{u} → ZFSet.{u} → Prop} {b : ZFSet.{u} → ZFSet.{u}}
    (hrel : Relation1 M A isB b) (hA : A ∈ M) (hb : ∀ m ∈ M, m ∈ A → b m ∈ M) (hz : z ∈ M) :
    isLambda M A isB z ↔ z = ZFSet.mkFn A b := by
  constructor
  · intro hlam
    ext p
    rw [ZFSet.mem_mkFn_iff]
    constructor
    · intro hpz
      have hpM := transM hz hpz
      obtain ⟨u, huM, v, hvM, huA, hpair, hisB⟩ := (hlam p hpM).mp hpz
      have hp_eq : p = ZFSet.pair u v := (pair_abs hpM).mp hpair
      have hv_eq : v = b u := (hrel u huM v hvM huA).mp hisB
      exact ⟨u, huA, hp_eq.trans (hv_eq ▸ rfl)⟩
    · rintro ⟨u, huA, rfl⟩
      have huM := transM hA huA
      have hbuM := hb u huM huA
      have hpM := pair_mem huM hbuM
      exact (hlam _ hpM).mpr ⟨u, huM, b u, hbuM, huA, (pair_abs hpM).mpr rfl,
        (hrel u huM (b u) hbuM huA).mpr rfl⟩
  · rintro rfl p hpM
    rw [ZFSet.mem_mkFn_iff]
    constructor
    · rintro ⟨u, huA, rfl⟩
      have huM := transM hA huA
      have hbuM := hb u huM huA
      exact ⟨u, huM, b u, hbuM, huA, (pair_abs hpM).mpr rfl,
        (hrel u huM (b u) hbuM huA).mpr rfl⟩
    · rintro ⟨u, huM, v, hvM, huA, hpair, hisB⟩
      have hv_eq : v = b u := (hrel u huM v hvM huA).mp hisB
      exact ⟨u, huA, ((pair_abs hpM).mp hpair).trans (hv_eq ▸ rfl)⟩

/-- Closure of `IsMTrivial` under λ-abstraction from the corresponding strong replacement instance
(`§6.3`). -/
theorem lambda_mem {M : ZFClass.{u}} [IsMTrivial M] {A : ZFSet.{u}} {b : ZFSet.{u} → ZFSet.{u}}
    (hrep : StrongReplacementAx M (fun x y ↦ x ∈ A ∧ y = ZFSet.pair x (b x)))
    (hA : A ∈ M) (hb : ∀ m ∈ M, m ∈ A → b m ∈ M) :
    ZFSet.mkFn A b ∈ M := by
  have huniv : Univalent M A (fun x y ↦ x ∈ A ∧ y = ZFSet.pair x (b x)) :=
    fun _ _ _ _ _ _ _ h1 h2 ↦ h1.2.trans h2.2.symm
  obtain ⟨Y, hYM, hY⟩ := hrep A hA huniv
  have heq : ZFSet.mkFn A b = Y := by
    ext p
    rw [ZFSet.mem_mkFn_iff]
    constructor
    · rintro ⟨x, hxA, rfl⟩
      have hxM := transM hA hxA
      have hpM := pair_mem hxM (hb x hxM hxA)
      exact (hY _ hpM).mpr ⟨x, hxM, hxA, hxA, rfl⟩
    · intro hpY
      obtain ⟨x, _, hxA, _, hp_eq⟩ := (hY p (transM hYM hpY)).mp hpY
      exact ⟨x, hxA, hp_eq⟩
  exact heq ▸ hYM

end HigherOrderOps

end Papers.arxiv_2104_12674
