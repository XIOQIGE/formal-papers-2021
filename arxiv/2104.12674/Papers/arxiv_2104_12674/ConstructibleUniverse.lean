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

public import Papers.arxiv_2104_12674.WellFoundedRec
public import Papers.arxiv_2104_12674.FormulaSyntax
public import PaperLib.SetTheory.CumulativeHierarchy.TransitiveClosure
public import PaperLib.SetTheory.InnerModel.DefinablePowerset
public import PaperLib.SetTheory.InnerModel.Constructible

/-!
# Gödel's Constructible Universe `L` (`arxiv-2104.12674`, §5.5–§5.9)

This module formalizes Sections 5.5–5.9 of Paulson (*"The Relative Consistency of the Axiom of
Choice Mechanized Using Isabelle/ZF"*, `arXiv:2104.12674`):

1. **§5.5 Definable powerset (`dPow`)**: Boolean closure (`empty_mem_dPow`, `singleton_mem_dPow`,
   `sdiff_self_mem_dPow`, `inter_mem_dPow`, `union_mem_dPow`), `dPow_eq_powerset_of_finite`, and
   exact equality `dPow A = ZFSet.definablePowerset A`.
2. **§5.6 Ordinal definability**: `subsetFm`, `transsetFm`, `ordinalFm`, and
   `sep_isOrdinal_mem_dPow`.
3. **§5.7 Defining `L`**: `zfTransrec`, `lSet`, `lClass`, Kunen VI 1.6 transitivity/monotonicity,
   zero/successor/limit recursion equations, ordinal containment in `L`, and exact bridges
   `lSet α.toZFSet = ZFSet.constructible α` and `lClass = ZFSet.constructibleClass`.
4. **§5.8 Eliminating arity (`dPow'`)**: `dPow'`, `dPow_eq_dPow'`, `lSet_eq_transrec_dPow'`, and
   `sep_mem_dPow_of_sats`.
5. **§5.9 ZF axioms in `L` and `IsMTrivial lClass`**: closure of `L` under union, unordered pairs,
   ordered pairs, `lrank` and subset bounding, relativized powerset, weak schematic replacement,
   transitivity, foundation, and `instIsMTrivialLClass`.

## Main declarations

* `dPow`, `mem_dPow_iff`, `empty_mem_dPow`, `singleton_mem_dPow`, `sdiff_self_mem_dPow`,
  `inter_mem_dPow`, `union_mem_dPow`, `dPow_eq_powerset_of_finite`, `dPow_eq_definablePowerset`.
* `subsetFm`, `transsetFm`, `ordinalFm`, `sats_subsetFm_iff`, `sats_transsetFm_iff`,
  `sats_ordinalFm_iff`, `sep_isOrdinal_mem_dPow`.
* `zfTransrec`, `zfTransrec_eq`, `lSet`, `lClass`, `isTransitive_dPow`, `isTransitive_lSet`,
  `lSet_mono`, `lSet_zero`, `lSet_succ`, `lSet_limit`, `self_mem_lSet_succ`,
  `isOrdinal_mem_lClass`, `lSet_toZFSet_eq_constructible`, `lClass_eq_constructibleClass`.
* `dPow'`, `dPow_eq_dPow'`, `lSet_eq_transrec_dPow'`, `sep_mem_dPow_of_sats`.
* `lrank`, `mem_lSet_iff_mem_lClass_and_lrank_lt`, `exists_lSet_superset_of_forall_mem_lClass`,
  `powerset_sep_mem_lClass`, `replacement_lClass`, `instIsMTrivialLClass`.

## Source correspondence

* Sections 5.5–5.9 (`sec:DPow`, `sec:subset_fm`, `sec:no-arity`, `sec:lrank`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_12674

open ZFSet FirstOrder FirstOrder.Language

universe u

/-! ### 1. The definable powerset operator `dPow` (§5.5) -/

section DPowSection

/-- Paulson's definable powerset `DPow(A)` using internalized de Bruijn formulas and arity bounds
(`§5.5`). -/
noncomputable def dPow (A : ZFSet.{u}) : ZFSet.{u} :=
  A.powerset.sep fun X ↦
    ∃ env ∈ zfList A, ∃ p ∈ zfFormula,
      zfArity p ⊆ zfSucc (zfLength env) ∧ X = A.sep (fun x ↦ zfSats A p (zfCons x env))

theorem mem_dPow_iff {A X : ZFSet.{u}} :
    X ∈ dPow A ↔ X ⊆ A ∧
      ∃ env ∈ zfList A, ∃ p ∈ zfFormula,
        zfArity p ⊆ zfSucc (zfLength env) ∧ X = A.sep (fun x ↦ zfSats A p (zfCons x env)) := by
  rw [dPow, ZFSet.mem_sep, ZFSet.mem_powerset]

theorem dPow_subset_powerset (A : ZFSet.{u}) : dPow A ⊆ A.powerset :=
  ZFSet.sep_subset

theorem subset_of_mem_dPow {A X : ZFSet.{u}} (hX : X ∈ dPow A) : X ⊆ A :=
  (mem_dPow_iff.mp hX).1

/-- The empty set is in `dPow A` for every `A`. -/
theorem empty_mem_dPow (A : ZFSet.{u}) : (∅ : ZFSet.{u}) ∈ dPow A := by
  let p : ZFSet.{u} := zfNeg (zfEqual ∅ ∅)
  refine mem_dPow_iff.mpr ⟨ZFSet.empty_subset A, zfNil, zfNil_mem_zfList A, p,
    zfNeg_mem_zfFormula (zfEqual_mem_zfFormula (ZFSet.zfNat_zero ▸ ZFSet.zfNat_mem_omega 0)
      (ZFSet.zfNat_zero ▸ ZFSet.zfNat_mem_omega 0)), ?_, ?_⟩
  · have h0 : (∅ : ZFSet.{u}) ∈ ZFSet.omega := ZFSet.zfNat_zero ▸ ZFSet.zfNat_mem_omega 0
    rw [zfArity_neg (zfEqual_mem_zfFormula h0 h0), zfArity_equal ∅ ∅ h0 h0, zfLength_zfNil]
    exact fun z hz ↦ (ZFSet.mem_union.mp hz).elim id id
  · ext x
    simp only [ZFSet.notMem_empty, ZFSet.mem_sep, false_iff, not_and]
    intro hx
    have h0 : (∅ : ZFSet.{u}) ∈ ZFSet.omega := ZFSet.zfNat_zero ▸ ZFSet.zfNat_mem_omega 0
    have hcons : zfCons x zfNil ∈ zfList A := zfCons_mem_zfList_iff.mpr ⟨hx, zfNil_mem_zfList A⟩
    rw [sats_neg_iff (zfEqual_mem_zfFormula h0 h0) hcons, sats_equal_iff h0 h0 hcons]
    exact fun h ↦ h rfl

/-- Singleton subsets `{a}` (`a ∈ A`) belong to `dPow A`. -/
theorem singleton_mem_dPow {A a : ZFSet.{u}} (ha : a ∈ A) : ({a} : ZFSet.{u}) ∈ dPow A := by
  let env : ZFSet.{u} := toZFList [a]
  let p : ZFSet.{u} := zfEqual (ZFSet.zfNat 0) (ZFSet.zfNat 1)
  have h0 : ZFSet.zfNat.{u} 0 ∈ ZFSet.omega := ZFSet.zfNat_mem_omega 0
  have h1 : ZFSet.zfNat.{u} 1 ∈ ZFSet.omega := ZFSet.zfNat_mem_omega 1
  have henv : env ∈ zfList A := toZFList_mem_zfList fun z hz ↦ by
    simp only [List.mem_singleton] at hz; exact hz ▸ ha
  refine mem_dPow_iff.mpr ⟨fun z hz ↦ (ZFSet.mem_singleton.mp hz) ▸ ha, env, henv, p,
    zfEqual_mem_zfFormula h0 h1, ?_, ?_⟩
  · rw [zfArity_equal _ _ h0 h1, zfLength_toZFList, List.length_singleton, zfSucc_zfNat,
      zfSucc_zfNat, ← zfNat_max, Nat.max_eq_right (by omega)]
  · ext x
    simp only [ZFSet.mem_singleton, ZFSet.mem_sep]
    constructor
    · rintro rfl
      have hcons : zfCons x env ∈ zfList A := zfCons_mem_zfList_iff.mpr ⟨ha, henv⟩
      refine ⟨ha, ?_⟩
      rw [sats_equal_iff h0 h1 hcons, ← zfSucc_zfNat 0, zfNth_succ_zfCons, ZFSet.zfNat_zero,
        zfNth_zero_zfCons]
      dsimp only [env]
      rw [toZFList_cons, zfNth_zero_zfCons]
    · rintro ⟨hx, hsat⟩
      have hcons : zfCons x env ∈ zfList A := zfCons_mem_zfList_iff.mpr ⟨hx, henv⟩
      rw [sats_equal_iff h0 h1 hcons, ← zfSucc_zfNat 0, zfNth_succ_zfCons, ZFSet.zfNat_zero,
        zfNth_zero_zfCons] at hsat
      dsimp only [env] at hsat
      rw [toZFList_cons, zfNth_zero_zfCons] at hsat
      exact hsat

/-- Complement closure `X ∈ dPow A → A \ X ∈ dPow A`. -/
theorem sdiff_self_mem_dPow {A X : ZFSet.{u}} (hX : X ∈ dPow A) : A \ X ∈ dPow A := by
  obtain ⟨_, env, henv, p, hp, har, rfl⟩ := mem_dPow_iff.mp hX
  refine mem_dPow_iff.mpr ⟨fun _ hz ↦ (ZFSet.mem_sdiff.mp hz).1, env, henv, zfNeg p,
    zfNeg_mem_zfFormula hp, ?_, ?_⟩
  · rw [zfArity_neg hp]
    exact har
  · ext x
    simp only [ZFSet.mem_sdiff, ZFSet.mem_sep]
    constructor
    · rintro ⟨hx, hnot⟩
      have hcons : zfCons x env ∈ zfList A := zfCons_mem_zfList_iff.mpr ⟨hx, henv⟩
      exact ⟨hx, (sats_neg_iff hp hcons).mpr fun hs ↦ hnot ⟨hx, hs⟩⟩
    · rintro ⟨hx, hs⟩
      have hcons : zfCons x env ∈ zfList A := zfCons_mem_zfList_iff.mpr ⟨hx, henv⟩
      exact ⟨hx, fun ⟨_, hs'⟩ ↦ (sats_neg_iff hp hcons).mp hs hs'⟩

private lemma arity_incrBv1_le (q : ZFFormula) : (q.incrBv 1).arity ≤ q.arity + 1 := by
  rw [ZFFormula.arity_incrBv]
  split_ifs <;> omega

private lemma arity_iterate_incrBv1_le (q : ZFFormula) :
    ∀ n : ℕ, (ZFFormula.arity ((fun r ↦ r.incrBv 1)^[n] q)) ≤ q.arity + n
  | 0 => by simp
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact (arity_incrBv1_le _).trans (Nat.add_le_add_right (arity_iterate_incrBv1_le q n) 1)

private lemma toZFSet_iterate_incrBv1 (q : ZFFormula) :
    ∀ n : ℕ, incrBv1^[n] q.toZFSet = ((fun r ↦ r.incrBv 1)^[n] q).toZFSet
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', toZFSet_iterate_incrBv1 q n,
      incrBv1_toZFSet]

/-- Intersection closure `X ∈ dPow A → Y ∈ dPow A → X ∩ Y ∈ dPow A` via Paulson's renaming
argument (`§5.5`). -/
theorem inter_mem_dPow {A X Y : ZFSet.{u}} (hX : X ∈ dPow A) (hY : Y ∈ dPow A) :
    X ∩ Y ∈ dPow A := by
  obtain ⟨hXA, env₁, henv₁, p, hp, har₁, hXeq⟩ := mem_dPow_iff.mp hX
  obtain ⟨_, env₂, henv₂, q, hq, har₂, hYeq⟩ := mem_dPow_iff.mp hY
  obtain ⟨xs, hxs, rfl⟩ := mem_zfList_iff_exists_list.mp henv₁
  obtain ⟨ys, hys, rfl⟩ := mem_zfList_iff_exists_list.mp henv₂
  obtain ⟨p', rfl⟩ := mem_zfFormula_iff_exists_ZFFormula.mp hp
  obtain ⟨q', rfl⟩ := mem_zfFormula_iff_exists_ZFFormula.mp hq
  let env := zfAppend (toZFList xs) (toZFList ys)
  have henv : env ∈ zfList A := zfAppend_mem_zfList henv₁ henv₂
  let q₁ := incrBv1^[xs.length] q'.toZFSet
  have hq₁ : q₁ ∈ zfFormula := iterate_incrBv1_mem_zfFormula xs.length q'.toZFSet_mem_zfFormula
  let r := zfAnd p'.toZFSet q₁
  have hr : r ∈ zfFormula := zfAnd_mem_zfFormula p'.toZFSet_mem_zfFormula hq₁
  refine mem_dPow_iff.mpr ⟨fun _ hz ↦ hXA (ZFSet.mem_inter.mp hz).1, env, henv, r, hr, ?_, ?_⟩
  · have hlen_env : zfLength env = ZFSet.zfNat (xs.length + ys.length) := by
      simp [env, zfAppend_toZFList]
    have hp_ar : p'.arity ≤ xs.length + 1 := by
      rwa [zfArity_def, ofZFSet_toZFSet, zfLength_toZFList, zfSucc_zfNat, zfNat_subset_iff_le]
        at har₁
    have hq_ar : q'.arity ≤ ys.length + 1 := by
      rwa [zfArity_def, ofZFSet_toZFSet, zfLength_toZFList, zfSucc_zfNat, zfNat_subset_iff_le]
        at har₂
    have hq₁_ar : zfArity q₁ ⊆ zfSucc (zfLength env) := by
      simp only [q₁, toZFSet_iterate_incrBv1, zfArity_def, ofZFSet_toZFSet, hlen_env,
        zfSucc_zfNat, zfNat_subset_iff_le]
      exact (arity_iterate_incrBv1_le q' xs.length).trans (by omega)
    have hp_ar' : zfArity p'.toZFSet ⊆ zfSucc (zfLength env) := by
      simp only [zfArity_def, ofZFSet_toZFSet, hlen_env, zfSucc_zfNat, zfNat_subset_iff_le]
      omega
    rw [zfArity_and p'.toZFSet_mem_zfFormula hq₁]
    exact fun z hz ↦ (ZFSet.mem_union.mp hz).elim (fun h ↦ hp_ar' h) (fun h ↦ hq₁_ar h)
  · ext x
    rw [ZFSet.mem_inter, hXeq, hYeq, ZFSet.mem_sep, ZFSet.mem_sep, ZFSet.mem_sep]
    constructor
    · rintro ⟨⟨hxA, hsat1⟩, ⟨_, hsat2⟩⟩
      have hcons : zfCons x env ∈ zfList A := zfCons_mem_zfList_iff.mpr ⟨hxA, henv⟩
      refine ⟨hxA, (sats_and_iff p'.toZFSet_mem_zfFormula hq₁ hcons).mpr ⟨?_, ?_⟩⟩
      · have har1' : zfArity p'.toZFSet ⊆ zfLength (zfCons x (toZFList xs)) := by
          simpa [← toZFList_cons, zfLength_toZFList, zfSucc_zfNat] using har₁
        dsimp only [env]
        rw [← zfAppend_zfCons_left]
        exact (sats_append_of_arity_le har1' p'.toZFSet_mem_zfFormula
          (zfCons_mem_zfList_iff.mpr ⟨hxA, henv₁⟩) henv₂).mpr hsat1
      · exact (sats_iterate_incrBv1 q'.toZFSet_mem_zfFormula henv₁ hxA henv₂
          (zfLength_toZFList xs)).mpr hsat2
    · rintro ⟨hxA, hsat⟩
      have hcons : zfCons x env ∈ zfList A := zfCons_mem_zfList_iff.mpr ⟨hxA, henv⟩
      obtain ⟨hsat1, hsat2⟩ := (sats_and_iff p'.toZFSet_mem_zfFormula hq₁ hcons).mp hsat
      refine ⟨⟨hxA, ?_⟩, ⟨hxA, ?_⟩⟩
      · have har1' : zfArity p'.toZFSet ⊆ zfLength (zfCons x (toZFList xs)) := by
          simpa [← toZFList_cons, zfLength_toZFList, zfSucc_zfNat] using har₁
        dsimp only [env] at hsat1
        rw [← zfAppend_zfCons_left] at hsat1
        exact (sats_append_of_arity_le har1' p'.toZFSet_mem_zfFormula
          (zfCons_mem_zfList_iff.mpr ⟨hxA, henv₁⟩) henv₂).mp hsat1
      · exact (sats_iterate_incrBv1 q'.toZFSet_mem_zfFormula henv₁ hxA henv₂
          (zfLength_toZFList xs)).mp hsat2

/-- Union closure `X ∈ dPow A → Y ∈ dPow A → X ∪ Y ∈ dPow A`. -/
theorem union_mem_dPow {A X Y : ZFSet.{u}} (hX : X ∈ dPow A) (hY : Y ∈ dPow A) :
    X ∪ Y ∈ dPow A := by
  have heq : X ∪ Y = A \ ((A \ X) ∩ (A \ Y)) := by
    ext z
    simp only [ZFSet.mem_union, ZFSet.mem_sdiff, ZFSet.mem_inter]
    exact ⟨fun h ↦ h.elim (fun hzX ↦ ⟨subset_of_mem_dPow hX hzX, fun ⟨⟨_, hnx⟩, _⟩ ↦ hnx hzX⟩)
        (fun hzY ↦ ⟨subset_of_mem_dPow hY hzY, fun ⟨_, ⟨_, hny⟩⟩ ↦ hny hzY⟩),
      fun ⟨hzA, hnot⟩ ↦ by_contra fun hneither ↦
        hnot ⟨⟨hzA, fun hzX ↦ hneither (Or.inl hzX)⟩, ⟨hzA, fun hzY ↦ hneither (Or.inr hzY)⟩⟩⟩
  rw [heq]
  exact sdiff_self_mem_dPow (inter_mem_dPow (sdiff_self_mem_dPow hX) (sdiff_self_mem_dPow hY))

/-- Every finite subset of `A` belongs to `dPow A`. -/
theorem mem_dPow_of_subset_of_finite {A X : ZFSet.{u}} (hXA : X ⊆ A)
    (hfin : (X : Set ZFSet.{u}).Finite) : X ∈ dPow A := by
  suffices ∀ s : Set ZFSet.{u}, s.Finite →
      ∀ W : ZFSet.{u}, (W : Set ZFSet.{u}) = s → W ⊆ A → W ∈ dPow A from
    this (X : Set ZFSet.{u}) hfin X rfl hXA
  intro s hs
  refine Set.Finite.induction_on s hs (fun W hW0 _ ↦ ?_) (fun {c t} hct _ ih W hWt hWA ↦ ?_)
  · have hW : W = ∅ := by ext z; simpa using Set.ext_iff.mp hW0 z
    exact hW ▸ empty_mem_dPow A
  · have hcW : c ∈ W := by
      have hc : c ∈ (W : Set ZFSet.{u}) := hWt ▸ Set.mem_insert c t
      exact hc
    let W' : ZFSet.{u} := W \ {c}
    have hW't : (W' : Set ZFSet.{u}) = t := by
      ext z
      have hz := Set.ext_iff.mp hWt z
      simp only [W', SetLike.mem_coe, ZFSet.mem_sdiff, ZFSet.mem_singleton,
        Set.mem_insert_iff] at hz ⊢
      exact ⟨fun ⟨hzw, hzc⟩ ↦ (hz.mp hzw).resolve_left hzc,
        fun hzt ↦ ⟨hz.mpr (Or.inr hzt), fun hzc ↦ hct (hzc ▸ hzt)⟩⟩
    have hW_eq : W = {c} ∪ W' := by
      ext z
      simp only [W', ZFSet.mem_union, ZFSet.mem_singleton, ZFSet.mem_sdiff]
      by_cases hzc : z = c
      · subst hzc; simp [hcW]
      · simp [hzc]
    rw [hW_eq]
    exact union_mem_dPow (singleton_mem_dPow (hWA hcW))
      (ih W' hW't fun _ hz ↦ hWA (ZFSet.mem_sdiff.mp hz).1)

/-- For finite `A`, `dPow A = A.powerset` (`§5.5`). -/
theorem dPow_eq_powerset_of_finite {A : ZFSet.{u}} (hfin : (A : Set ZFSet.{u}).Finite) :
    dPow A = A.powerset :=
  _root_.subset_antisymm (dPow_subset_powerset A) fun _ hX ↦
    mem_dPow_of_subset_of_finite (ZFSet.mem_powerset.mp hX)
      (hfin.subset (ZFSet.coe_subset_coe.mpr (ZFSet.mem_powerset.mp hX)))

/-! ### 1b. Canonical bridge: `dPow A = ZFSet.definablePowerset A` -/

private noncomputable def zfFormulaToBounded {A : ZFSet.{u}} :
    ∀ {n : ℕ}, (ℕ → Language.set.Term ((A : ZFClass.{u}) ⊕ Fin n)) → ZFFormula →
      Language.set.BoundedFormula (A : ZFClass.{u}) n
  | _, env, .member x y => (env x).bdMem (env y)
  | _, env, .equal x y => (env x).bdEqual (env y)
  | _, env, .nand p q => (zfFormulaToBounded env p ⊓ zfFormulaToBounded env q).not
  | n, env, .forall' p =>
    let env' : ℕ → Language.set.Term ((A : ZFClass.{u}) ⊕ Fin (n + 1)) := fun
      | 0 => Term.var (Sum.inr (Fin.last n))
      | k + 1 => (env k).liftAt 1 n
    (zfFormulaToBounded env' p).all

private lemma map_val_getD {A : ZFSet.{u}} (a₀ : A) (l : List A) (i : ℕ) (hi : i < l.length) :
    (l.map Subtype.val).getD i ∅ = (l.getD i a₀).1 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]

private lemma realize_zfFormulaToBounded {A : ZFSet.{u}} (a₀ : A) (xs : List A) :
    ∀ (q : ZFFormula) {n : ℕ} (bvs : List A) (vs : Fin n → A)
      (env : ℕ → Language.set.Term ((A : ZFClass.{u}) ⊕ Fin n)),
      (∀ i < bvs.length + xs.length,
        ((env i).realize (Sum.elim id vs)).1 = ((bvs ++ xs).getD i a₀).1) →
      q.arity ≤ bvs.length + xs.length →
      ((zfFormulaToBounded env q).Realize id vs ↔
        q.eval A (toZFList ((bvs ++ xs).map Subtype.val)))
  | .member x y, n, bvs, vs, env, henv, har => by
    rw [ZFFormula.arity_member, max_le_iff] at har
    simp only [zfFormulaToBounded, Term.realize_bdMem, ZFClass.relMap_memSymb,
      Matrix.cons_val_zero, Matrix.cons_val_one, ZFFormula.eval_member, zfNth_zfNat_toZFList]
    have hx := henv x (Nat.lt_of_succ_le har.1)
    have hy := henv y (Nat.lt_of_succ_le har.2)
    have hgx := map_val_getD a₀ (bvs ++ xs) x (by simpa using Nat.lt_of_succ_le har.1)
    have hgy := map_val_getD a₀ (bvs ++ xs) y (by simpa using Nat.lt_of_succ_le har.2)
    rw [hx, hy, hgx, hgy]
  | .equal x y, n, bvs, vs, env, henv, har => by
    rw [ZFFormula.arity_equal, max_le_iff] at har
    simp only [zfFormulaToBounded, BoundedFormula.realize_bdEqual, Subtype.ext_iff,
      ZFFormula.eval_equal, zfNth_zfNat_toZFList]
    have hx := henv x (Nat.lt_of_succ_le har.1)
    have hy := henv y (Nat.lt_of_succ_le har.2)
    have hgx := map_val_getD a₀ (bvs ++ xs) x (by simpa using Nat.lt_of_succ_le har.1)
    have hgy := map_val_getD a₀ (bvs ++ xs) y (by simpa using Nat.lt_of_succ_le har.2)
    rw [hx, hy, hgx, hgy]
  | .nand p q, n, bvs, vs, env, henv, har => by
    rw [ZFFormula.arity_nand, max_le_iff] at har
    simp only [zfFormulaToBounded, BoundedFormula.realize_not, BoundedFormula.realize_inf,
      ZFFormula.eval_nand]
    exact not_congr (and_congr
      (realize_zfFormulaToBounded a₀ xs p bvs vs env henv har.1)
      (realize_zfFormulaToBounded a₀ xs q bvs vs env henv har.2))
  | .forall' p, n, bvs, vs, env, henv, har => by
    rw [ZFFormula.arity_forall'] at har
    simp only [zfFormulaToBounded, BoundedFormula.realize_all, ZFFormula.eval_forall']
    refine ⟨fun hall a haA ↦ ?_, fun hall a ↦ ?_⟩
    · have ha' : p.arity ≤ (⟨a, haA⟩ :: bvs).length + xs.length := by
        simp only [List.length_cons]; omega
      let env' : ℕ → Language.set.Term ((A : ZFClass.{u}) ⊕ Fin (n + 1)) := fun
        | 0 => Term.var (Sum.inr (Fin.last n))
        | k + 1 => (env k).liftAt 1 n
      have henv' : ∀ i < (⟨a, haA⟩ :: bvs).length + xs.length,
          ((env' i).realize (Sum.elim id (Fin.snoc vs ⟨a, haA⟩))).1 =
            (((⟨a, haA⟩ :: bvs) ++ xs).getD i a₀).1 := by
        intro i hi
        cases i with
        | zero => simp [env']
        | succ k =>
          simp only [List.length_cons, Nat.succ_add] at hi
          have hk : k < bvs.length + xs.length := Nat.lt_of_succ_lt_succ hi
          change ((env k).liftAt 1 n |>.realize (Sum.elim id (Fin.snoc vs ⟨a, haA⟩))).1 = _
          rw [Term.realize_liftAt_one_self (env k) id vs ⟨a, haA⟩, henv k hk]
          rfl
      rw [← toZFList_cons]
      exact (realize_zfFormulaToBounded a₀ xs p (⟨a, haA⟩ :: bvs) (Fin.snoc vs ⟨a, haA⟩)
        env' henv' ha').mp (hall ⟨a, haA⟩)
    · have ha' : p.arity ≤ (a :: bvs).length + xs.length := by
        simp only [List.length_cons]; omega
      let env' : ℕ → Language.set.Term ((A : ZFClass.{u}) ⊕ Fin (n + 1)) := fun
        | 0 => Term.var (Sum.inr (Fin.last n))
        | k + 1 => (env k).liftAt 1 n
      have henv' : ∀ i < (a :: bvs).length + xs.length,
          ((env' i).realize (Sum.elim id (Fin.snoc vs a))).1 =
            (((a :: bvs) ++ xs).getD i a₀).1 := by
        intro i hi
        cases i with
        | zero => simp [env']
        | succ k =>
          simp only [List.length_cons, Nat.succ_add] at hi
          have hk : k < bvs.length + xs.length := Nat.lt_of_succ_lt_succ hi
          change ((env k).liftAt 1 n |>.realize (Sum.elim id (Fin.snoc vs a))).1 = _
          rw [Term.realize_liftAt_one_self (env k) id vs a, henv k hk]
          rfl
      have hres := hall a.1 a.2
      rw [← toZFList_cons] at hres
      exact (realize_zfFormulaToBounded a₀ xs p (a :: bvs) (Fin.snoc vs a)
        env' henv' ha').mpr hres

private noncomputable def termParams {α : Type*} {n : ℕ} :
    Language.set.Term (α ⊕ Fin n) → List α
  | .var (Sum.inl a) => [a]
  | .var (Sum.inr _) => []
  | .func f _ => Empty.elim f

private noncomputable def boundedParams {α : Type*} :
    ∀ {n : ℕ}, Language.set.BoundedFormula α n → List α
  | _, .falsum => []
  | _, .equal t₁ t₂ => termParams t₁ ++ termParams t₂
  | _, .rel _ ts => (List.ofFn ts).flatMap termParams
  | _, .imp φ ψ => boundedParams φ ++ boundedParams ψ
  | _, .all ψ => boundedParams ψ

private noncomputable def termVarIdx {α : Type*} [DecidableEq α] {n : ℕ}
    (f : Fin n → ℕ) (xs : List α) (d : ℕ) : Language.set.Term (α ⊕ Fin n) → ℕ
  | .var (Sum.inl a) => d + xs.idxOf a
  | .var (Sum.inr i) => f i
  | .func g _ => Empty.elim g

private noncomputable def boundedToZFFormula {α : Type*} [DecidableEq α] :
    ∀ {n : ℕ}, (Fin n → ℕ) → List α → ℕ → Language.set.BoundedFormula α n → ZFFormula
  | _, _, _, _, .falsum => (ZFFormula.equal 0 0).neg
  | _, f, xs, d, .equal t₁ t₂ => ZFFormula.equal (termVarIdx f xs d t₁) (termVarIdx f xs d t₂)
  | _, f, xs, d, .rel .mem ts =>
    ZFFormula.member (termVarIdx f xs d (ts 0)) (termVarIdx f xs d (ts 1))
  | _, f, xs, d, .imp φ ψ =>
    (boundedToZFFormula f xs d φ).implies (boundedToZFFormula f xs d ψ)
  | n, f, xs, d, .all ψ =>
    ZFFormula.forall' (boundedToZFFormula (Fin.snoc (fun i : Fin n ↦ f i + 1) 0) xs (d + 1) ψ)

private lemma termVarIdx_lt {α : Type*} [DecidableEq α] {n : ℕ}
    (f : Fin n → ℕ) (xs : List α) (d : ℕ) (hf : ∀ i, f i < d)
    {t : Language.set.Term (α ⊕ Fin n)} (ht : ∀ a ∈ termParams t, a ∈ xs) :
    termVarIdx f xs d t < d + xs.length := by
  cases t with
  | var v =>
    rcases v with a | i
    · have ha : a ∈ xs := ht a (by simp [termParams])
      exact Nat.add_lt_add_left (List.idxOf_lt_length_of_mem ha) d
    · exact Nat.lt_of_lt_of_le (hf i) (Nat.le_add_right d xs.length)
  | func g _ => exact Empty.elim g

private lemma termVarIdx_eval {A : ZFSet.{u}} [DecidableEq A] {n : ℕ} (a₀ : A)
    (bvs : List A) (vs : Fin n → A) (f : Fin n → ℕ) (xs : List A)
    (hf : ∀ i, f i < bvs.length ∧ bvs.getD (f i) a₀ = vs i)
    {t : Language.set.Term ((A : ZFClass.{u}) ⊕ Fin n)}
    (ht : ∀ a ∈ termParams t, a ∈ xs) :
    zfNth (ZFSet.zfNat (termVarIdx f xs bvs.length t))
        (toZFList ((bvs ++ xs).map Subtype.val)) =
      (t.realize (Sum.elim id vs)).1 := by
  rw [zfNth_zfNat_toZFList]
  cases t with
  | var v =>
    rcases v with a | i
    · have ha : a ∈ xs := ht a (by simp [termParams])
      have hidx : xs.idxOf a < xs.length := List.idxOf_lt_length_of_mem ha
      have hlt : bvs.length + xs.idxOf a < ((bvs ++ xs).map Subtype.val).length := by
        simp [hidx]
      simp only [termVarIdx, Term.realize_var, Sum.elim_inl, id_eq,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
        List.getElem_map, List.getElem_append_right (Nat.le_add_right bvs.length _),
        Nat.add_sub_cancel_left, List.getElem_idxOf]
    · have hlt : f i < (bvs ++ xs).length := by
        simp only [List.length_append]
        exact Nat.lt_of_lt_of_le (hf i).1 (Nat.le_add_right _ _)
      have heq : (bvs ++ xs).getD (f i) a₀ = bvs.getD (f i) a₀ := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hf i).1]
      simp only [termVarIdx, Term.realize_var, Sum.elim_inr]
      rw [map_val_getD a₀ (bvs ++ xs) (f i) hlt, heq, (hf i).2]
  | func g _ => exact Empty.elim g

private lemma arity_boundedToZFFormula_le {α : Type*} [DecidableEq α] :
    ∀ {n : ℕ} (f : Fin n → ℕ) (xs : List α) (d : ℕ) (φ : Language.set.BoundedFormula α n),
      1 ≤ d → (∀ i, f i < d) → (∀ a ∈ boundedParams φ, a ∈ xs) →
      (boundedToZFFormula f xs d φ).arity ≤ d + xs.length
  | _, _, _, d, .falsum, hd, _, _ => by
    simp only [boundedToZFFormula, ZFFormula.neg, ZFFormula.arity, max_self]
    omega
  | _, f, xs, d, .equal t₁ t₂, _, hf, hsub => by
    simp only [boundedToZFFormula, ZFFormula.arity, max_le_iff]
    refine ⟨?_, ?_⟩
    · exact termVarIdx_lt f xs d hf fun a ha ↦ hsub a (by simp [boundedParams, ha])
    · exact termVarIdx_lt f xs d hf fun a ha ↦ hsub a (by simp [boundedParams, ha])
  | _, f, xs, d, .rel .mem ts, _, hf, hsub => by
    simp only [boundedToZFFormula, ZFFormula.arity, max_le_iff]
    refine ⟨?_, ?_⟩
    · exact termVarIdx_lt f xs d hf fun a ha ↦ hsub a (by
        simp only [boundedParams, List.mem_flatMap, List.mem_ofFn]
        exact ⟨ts 0, ⟨0, rfl⟩, ha⟩)
    · exact termVarIdx_lt f xs d hf fun a ha ↦ hsub a (by
        simp only [boundedParams, List.mem_flatMap, List.mem_ofFn]
        exact ⟨ts 1, ⟨1, rfl⟩, ha⟩)
  | _, f, xs, d, .imp φ ψ, hd, hf, hsub => by
    simp only [boundedToZFFormula, ZFFormula.implies, ZFFormula.neg, ZFFormula.arity, max_le_iff,
      max_self]
    exact ⟨arity_boundedToZFFormula_le f xs d φ hd hf
        fun a ha ↦ hsub a (by simp [boundedParams, ha]),
      arity_boundedToZFFormula_le f xs d ψ hd hf
        fun a ha ↦ hsub a (by simp [boundedParams, ha])⟩
  | n, f, xs, d, .all ψ, _, hf, hsub => by
    simp only [boundedToZFFormula, ZFFormula.arity]
    have hsub' : (boundedToZFFormula (Fin.snoc (fun i : Fin n ↦ f i + 1) 0) xs (d + 1) ψ).arity ≤
        (d + 1) + xs.length := by
      refine arity_boundedToZFFormula_le _ xs (d + 1) ψ (by omega) ?_ hsub
      intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp
      · simpa using Nat.succ_lt_succ (hf j)
    omega

private lemma eval_boundedToZFFormula_iff {A : ZFSet.{u}} [DecidableEq A] (a₀ : A) :
    ∀ {n : ℕ} (bvs : List A) (vs : Fin n → A) (f : Fin n → ℕ) (xs : List A)
      (φ : Language.set.BoundedFormula (A : ZFClass.{u}) n),
      (∀ i, f i < bvs.length ∧ bvs.getD (f i) a₀ = vs i) →
      (∀ a ∈ boundedParams φ, a ∈ xs) →
      ((boundedToZFFormula f xs bvs.length φ).eval A (toZFList ((bvs ++ xs).map Subtype.val)) ↔
        φ.Realize id vs)
  | _, bvs, vs, f, xs, .falsum, _, _ => by
    simp [boundedToZFFormula, ZFFormula.neg, ZFFormula.eval, BoundedFormula.Realize]
  | _, bvs, vs, f, xs, .equal t₁ t₂, hf, hsub => by
    simp only [boundedToZFFormula, ZFFormula.eval, BoundedFormula.Realize]
    rw [termVarIdx_eval a₀ bvs vs f xs hf fun a ha ↦ hsub a (by simp [boundedParams, ha]),
      termVarIdx_eval a₀ bvs vs f xs hf fun a ha ↦ hsub a (by simp [boundedParams, ha]),
      Subtype.ext_iff]
  | _, bvs, vs, f, xs, .rel .mem ts, hf, hsub => by
    have h0 : ∀ a ∈ termParams (ts 0), a ∈ xs := fun a ha ↦ hsub a (by
      simp only [boundedParams, List.mem_flatMap, List.mem_ofFn]; exact ⟨ts 0, ⟨0, rfl⟩, ha⟩)
    have h1 : ∀ a ∈ termParams (ts 1), a ∈ xs := fun a ha ↦ hsub a (by
      simp only [boundedParams, List.mem_flatMap, List.mem_ofFn]; exact ⟨ts 1, ⟨1, rfl⟩, ha⟩)
    simp only [boundedToZFFormula, ZFFormula.eval_member, BoundedFormula.Realize,
      ZFClass.relMap_memSymb]
    rw [termVarIdx_eval a₀ bvs vs f xs hf h0, termVarIdx_eval a₀ bvs vs f xs hf h1]
  | _, bvs, vs, f, xs, .imp φ ψ, hf, hsub => by
    simp only [boundedToZFFormula, ZFFormula.implies_def, ZFFormula.neg_def, ZFFormula.eval_nand,
      BoundedFormula.realize_imp]
    rw [eval_boundedToZFFormula_iff a₀ bvs vs f xs φ hf
        fun a ha ↦ hsub a (by simp [boundedParams, ha]),
      eval_boundedToZFFormula_iff a₀ bvs vs f xs ψ hf
        fun a ha ↦ hsub a (by simp [boundedParams, ha])]
    tauto
  | n, bvs, vs, f, xs, .all ψ, hf, hsub => by
    simp only [boundedToZFFormula, ZFFormula.eval_forall', BoundedFormula.realize_all]
    refine ⟨fun hall a ↦ ?_, fun hall a haA ↦ ?_⟩
    · have hf' : ∀ i : Fin (n + 1),
          (Fin.snoc (α := fun _ ↦ ℕ) (fun j : Fin n ↦ f j + 1) 0) i < (a :: bvs).length ∧
            (a :: bvs).getD
                (Fin.snoc (α := fun _ ↦ ℕ) (fun j : Fin n ↦ f j + 1) 0 i) a₀ =
              Fin.snoc (α := fun _ ↦ (A : ZFClass.{u})) vs a i := by
        intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp
        · simp only [Fin.snoc_castSucc, List.length_cons, Nat.succ_lt_succ_iff]
          exact ⟨(hf j).1, (hf j).2⟩
      have hres := hall a.1 a.2
      rw [← toZFList_cons] at hres
      exact (eval_boundedToZFFormula_iff a₀ (a :: bvs) (Fin.snoc vs a)
        (Fin.snoc (fun j : Fin n ↦ f j + 1) 0) xs ψ hf' hsub).mp hres
    · have hf' : ∀ i : Fin (n + 1),
          (Fin.snoc (α := fun _ ↦ ℕ) (fun j : Fin n ↦ f j + 1) 0) i <
              (⟨a, haA⟩ :: bvs).length ∧
            (⟨a, haA⟩ :: bvs).getD
                (Fin.snoc (α := fun _ ↦ ℕ) (fun j : Fin n ↦ f j + 1) 0 i) a₀ =
              Fin.snoc (α := fun _ ↦ (A : ZFClass.{u})) vs ⟨a, haA⟩ i := by
        intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp
        · simp only [Fin.snoc_castSucc, List.length_cons, Nat.succ_lt_succ_iff]
          exact ⟨(hf j).1, (hf j).2⟩
      rw [← toZFList_cons]
      exact (eval_boundedToZFFormula_iff a₀ (⟨a, haA⟩ :: bvs) (Fin.snoc vs ⟨a, haA⟩)
        (Fin.snoc (fun j : Fin n ↦ f j + 1) 0) xs ψ hf' hsub).mpr (hall ⟨a, haA⟩)

private lemma map_val_pmap {α : Type*} (P : α → Prop) :
    ∀ (l : List α) (h : ∀ x ∈ l, P x), (l.pmap Subtype.mk h).map Subtype.val = l
  | [], _ => rfl
  | _ :: xs, h => congrArg (_ :: ·) (map_val_pmap P xs fun y hy ↦ h y (List.mem_cons_of_mem _ hy))

/-- Exact bridge between Paulson's `dPow` and `PaperLib`'s `ZFSet.definablePowerset`. -/
theorem dPow_eq_definablePowerset (A : ZFSet.{u}) : dPow A = ZFSet.definablePowerset A := by
  classical
  rcases ZFSet.eq_empty_or_nonempty A with rfl | ⟨a₀, ha₀⟩
  · ext X
    rw [mem_dPow_iff, ZFSet.mem_definablePowerset_iff]
    constructor
    · rintro ⟨hX, _⟩
      have h0 : X = ∅ := _root_.subset_antisymm hX (ZFSet.empty_subset _)
      subst h0
      exact ZFSet.mem_definablePowerset_iff.mp (ZFSet.empty_mem_definablePowerset ∅)
    · rintro ⟨hX, _⟩
      have h0 : X = ∅ := _root_.subset_antisymm hX (ZFSet.empty_subset _)
      subst h0
      exact mem_dPow_iff.mp (empty_mem_dPow ∅)
  · let a₀' : (A : ZFClass.{u}) := ⟨a₀, ha₀⟩
    ext X
    rw [mem_dPow_iff, ZFSet.mem_definablePowerset_iff_boundedFormula]
    constructor
    · rintro ⟨hXA, env, henv, p, hp, har, rfl⟩
      refine ⟨hXA, ?_⟩
      obtain ⟨xs, hxs, rfl⟩ := mem_zfList_iff_exists_list.mp henv
      obtain ⟨q, rfl⟩ := mem_zfFormula_iff_exists_ZFFormula.mp hp
      have hq_ar : q.arity ≤ 1 + xs.length := by
        rw [zfArity_def, ofZFSet_toZFSet, zfLength_toZFList, zfSucc_zfNat, zfNat_subset_iff_le]
          at har
        omega
      let xsA : List (A : ZFClass.{u}) := xs.pmap Subtype.mk hxs
      have hxsA_map : xsA.map (@Subtype.val ZFSet.{u} (· ∈ A)) = xs :=
        map_val_pmap (· ∈ A) xs hxs
      let env₀ : ℕ → Language.set.Term ((A : ZFClass.{u}) ⊕ Fin 1) := fun
        | 0 => Term.var (Sum.inr 0)
        | k + 1 => Term.var (Sum.inl (xsA.getD k a₀'))
      refine ⟨zfFormulaToBounded env₀ q, fun z ↦ ?_⟩
      have hz_cons : zfCons z.1 (toZFList xs) ∈ zfList A := zfCons_mem_zfList_iff.mpr ⟨z.2, henv⟩
      have hzA : z.1 ∈ A := z.2
      rw [ZFSet.mem_sep, and_iff_right hzA, zfSats_iff_eval hz_cons]
      have henv₀ : ∀ i < [z].length + xsA.length,
          ((env₀ i).realize (Sum.elim id ![z])).1 = (([z] ++ xsA).getD i a₀').1 := by
        intro i hi
        cases i with
        | zero => simp [env₀]
        | succ k => simp [env₀]
      have har' : q.arity ≤ [z].length + xsA.length := by simpa [xsA] using hq_ar
      have hsub := (realize_zfFormulaToBounded a₀' xsA q [z] ![z] env₀ henv₀ har').symm
      rw [List.cons_append, List.nil_append, List.map_cons, hxsA_map, toZFList_cons] at hsub
      exact hsub
    · rintro ⟨hXA, φ, hφ⟩
      refine ⟨hXA, ?_⟩
      let xsA : List (A : ZFClass.{u}) := boundedParams φ
      let env : ZFSet.{u} := toZFList (xsA.map Subtype.val)
      have henv : env ∈ zfList A := toZFList_mem_zfList fun z hz ↦ by
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hz
        exact a.2
      let p : ZFFormula := boundedToZFFormula ![0] xsA 1 φ
      have har : zfArity p.toZFSet ⊆ zfSucc (zfLength env) := by
        rw [zfArity_def, ofZFSet_toZFSet, zfLength_toZFList, List.length_map, zfSucc_zfNat,
          zfNat_subset_iff_le]
        simpa [Nat.add_comm] using
          arity_boundedToZFFormula_le ![0] xsA 1 φ le_rfl
            (fun i ↦ by fin_cases i; exact Nat.zero_lt_one) (fun _ h ↦ h)
      refine ⟨env, henv, p.toZFSet, p.toZFSet_mem_zfFormula, har, ?_⟩
      ext z
      rw [ZFSet.mem_sep]
      constructor
      · intro hzX
        have hzA : z ∈ A := hXA hzX
        have hcons : zfCons z env ∈ zfList A := zfCons_mem_zfList_iff.mpr ⟨hzA, henv⟩
        refine ⟨hzA, (zfSats_iff_eval hcons).mpr ?_⟩
        have hreal := (hφ ⟨z, hzA⟩).mp hzX
        have hheq := (eval_boundedToZFFormula_iff a₀' [⟨z, hzA⟩] ![⟨z, hzA⟩] ![0] xsA φ
          (fun i ↦ by fin_cases i; exact ⟨Nat.zero_lt_one, rfl⟩) (fun _ h ↦ h)).mpr hreal
        simpa [env, p] using hheq
      · rintro ⟨hzA, hsat⟩
        have hcons : zfCons z env ∈ zfList A := zfCons_mem_zfList_iff.mpr ⟨hzA, henv⟩
        have heval := (zfSats_iff_eval hcons).mp hsat
        have hreal := (eval_boundedToZFFormula_iff a₀' [⟨z, hzA⟩] ![⟨z, hzA⟩] ![0] xsA φ
          (fun i ↦ by fin_cases i; exact ⟨Nat.zero_lt_one, rfl⟩)
          (fun _ h ↦ h)).mp (by simpa [env, p] using heval)
        exact (hφ ⟨z, hzA⟩).mpr hreal

end DPowSection

/-! ### 2. Ordinal definability (`subsetFm`, `transsetFm`, `ordinalFm`, §5.6) -/

section OrdinalDefinability

private lemma zfSucc_mem_omega {x : ZFSet.{u}} (hx : x ∈ ZFSet.omega) :
    zfSucc x ∈ ZFSet.omega := by
  obtain ⟨k, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hx
  rw [zfSucc_zfNat]
  exact ZFSet.zfNat_mem_omega (k + 1)

private lemma empty_mem_omega : (∅ : ZFSet.{u}) ∈ ZFSet.omega :=
  ZFSet.zfNat_zero ▸ ZFSet.zfNat_mem_omega 0

private lemma isOrdinal_zfSucc {i : ZFSet.{u}} (hi : i.IsOrdinal) : (zfSucc i).IsOrdinal :=
  ZFSet.isOrdinal_succ hi

/-- Internalized subset formula `subset_fm(x, y) = ∀ 0 ∈ x + 1 → 0 ∈ y + 1` (`§5.6`). -/
@[irreducible] def subsetFm (x y : ZFSet.{u}) : ZFSet.{u} :=
  zfForall (zfImplies (zfMember ∅ (zfSucc x)) (zfMember ∅ (zfSucc y)))

theorem subsetFm_mem_zfFormula {x y : ZFSet.{u}} (hx : x ∈ ZFSet.omega) (hy : y ∈ ZFSet.omega) :
    subsetFm x y ∈ zfFormula := by
  rw [subsetFm]
  exact zfForall_mem_zfFormula (zfImplies_mem_zfFormula
    (zfMember_mem_zfFormula empty_mem_omega (zfSucc_mem_omega hx))
    (zfMember_mem_zfFormula empty_mem_omega (zfSucc_mem_omega hy)))

theorem arity_subsetFm {x y : ZFSet.{u}} (hx : x ∈ ZFSet.omega) (hy : y ∈ ZFSet.omega) :
    zfArity (subsetFm x y) = zfSucc x ∪ zfSucc y := by
  obtain ⟨i, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hx
  obtain ⟨j, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hy
  let q := ZFFormula.forall'
    ((ZFFormula.member 0 (i + 1)).implies (ZFFormula.member 0 (j + 1)))
  have hq : subsetFm (ZFSet.zfNat i) (ZFSet.zfNat j) = q.toZFSet := by
    rw [subsetFm]
    simp [q, ZFFormula.implies_def, ZFFormula.neg_def, zfImplies_def, zfNeg_def, zfSucc_zfNat,
      ZFSet.zfNat_zero]
  rw [hq, zfArity_def, ofZFSet_toZFSet]
  simp only [q, ZFFormula.arity_forall', ZFFormula.arity_nand, ZFFormula.arity_member,
    ZFFormula.implies_def, ZFFormula.neg_def, max_self]
  have har : max (max (0 + 1) (i + 1 + 1)) (max (0 + 1) (j + 1 + 1)) - 1 = max (i + 1) (j + 1) := by
    omega
  rw [har, zfNat_max, zfSucc_zfNat, zfSucc_zfNat]

theorem sats_subsetFm_iff {A env x y : ZFSet.{u}} (hx : x ∈ zfLength env)
    (hy : y ∈ ZFSet.omega) (henv : env ∈ zfList A) (hA : A.IsTransitive) :
    zfSats A (subsetFm x y) env ↔ zfNth x env ⊆ zfNth y env := by
  obtain ⟨xs, hxs, rfl⟩ := mem_zfList_iff_exists_list.mp henv
  rw [zfLength_toZFList] at hx
  obtain ⟨i, hi, rfl⟩ := ZFSet.mem_zfNat_iff.mp hx
  obtain ⟨j, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hy
  have h0 : (∅ : ZFSet.{u}) ∈ ZFSet.omega := empty_mem_omega
  have hsi : zfSucc (ZFSet.zfNat.{u} i) ∈ ZFSet.omega := zfSucc_mem_omega (ZFSet.zfNat_mem_omega i)
  have hsj : zfSucc (ZFSet.zfNat.{u} j) ∈ ZFSet.omega := zfSucc_mem_omega (ZFSet.zfNat_mem_omega j)
  have hinner : zfImplies (zfMember ∅ (zfSucc (ZFSet.zfNat i)))
      (zfMember ∅ (zfSucc (ZFSet.zfNat j))) ∈ zfFormula :=
    zfImplies_mem_zfFormula (zfMember_mem_zfFormula h0 hsi) (zfMember_mem_zfFormula h0 hsj)
  rw [subsetFm, sats_forall_iff hinner (toZFList_mem_zfList hxs)]
  have hnth_mem : zfNth (ZFSet.zfNat i) (toZFList xs) ∈ A := zfNth_mem_of_lt hxs hi
  refine ⟨fun h z hz ↦ ?_, fun h a haA ↦ ?_⟩
  · have hzA : z ∈ A := hA.mem_trans hz hnth_mem
    have hcons := zfCons_mem_zfList_iff.mpr ⟨hzA, toZFList_mem_zfList hxs⟩
    have himp := (sats_implies_iff (zfMember_mem_zfFormula h0 hsi)
      (zfMember_mem_zfFormula h0 hsj) hcons).mp (h z hzA)
    rw [sats_member_iff h0 hsi hcons, sats_member_iff h0 hsj hcons, zfNth_zero_zfCons,
      zfNth_succ_zfCons, zfNth_succ_zfCons] at himp
    exact himp hz
  · have hcons := zfCons_mem_zfList_iff.mpr ⟨haA, toZFList_mem_zfList hxs⟩
    rw [sats_implies_iff (zfMember_mem_zfFormula h0 hsi) (zfMember_mem_zfFormula h0 hsj) hcons,
      sats_member_iff h0 hsi hcons, sats_member_iff h0 hsj hcons, zfNth_zero_zfCons,
      zfNth_succ_zfCons, zfNth_succ_zfCons]
    exact fun ha ↦ h ha

/-- Internalized transitive-set formula `transset_fm(x) = ∀ 0 ∈ x + 1 → subset_fm(0, x + 1)`
(`§5.6`). -/
@[irreducible] def transsetFm (x : ZFSet.{u}) : ZFSet.{u} :=
  zfForall (zfImplies (zfMember ∅ (zfSucc x)) (subsetFm ∅ (zfSucc x)))

theorem transsetFm_mem_zfFormula {x : ZFSet.{u}} (hx : x ∈ ZFSet.omega) :
    transsetFm x ∈ zfFormula := by
  rw [transsetFm]
  exact zfForall_mem_zfFormula (zfImplies_mem_zfFormula
    (zfMember_mem_zfFormula empty_mem_omega (zfSucc_mem_omega hx))
    (subsetFm_mem_zfFormula empty_mem_omega (zfSucc_mem_omega hx)))

theorem arity_transsetFm {x : ZFSet.{u}} (hx : x ∈ ZFSet.omega) :
    zfArity (transsetFm x) = zfSucc x := by
  obtain ⟨i, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hx
  have h0 : (∅ : ZFSet.{u}) ∈ ZFSet.omega := empty_mem_omega
  have hsi : zfSucc (ZFSet.zfNat.{u} i) ∈ ZFSet.omega := zfSucc_mem_omega (ZFSet.zfNat_mem_omega i)
  have hsub := subsetFm_mem_zfFormula h0 hsi
  have hmem := zfMember_mem_zfFormula h0 hsi
  have himp : zfImplies (zfMember ∅ (zfSucc (ZFSet.zfNat i)))
      (subsetFm ∅ (zfSucc (ZFSet.zfNat i))) ∈ zfFormula := zfImplies_mem_zfFormula hmem hsub
  have har_sub : zfArity (subsetFm ∅ (zfSucc (ZFSet.zfNat i))) = ZFSet.zfNat (i + 2) := by
    rw [arity_subsetFm h0 hsi, ← ZFSet.zfNat_zero, zfSucc_zfNat, zfSucc_zfNat, zfSucc_zfNat,
      ← zfNat_max, Nat.max_eq_right (by omega)]
  have har_imp : (ofZFSet (zfImplies (zfMember ∅ (zfSucc (ZFSet.zfNat i)))
      (subsetFm ∅ (zfSucc (ZFSet.zfNat i))))).arity = i + 2 := by
    have heq1 : zfArity (zfImplies (zfMember ∅ (zfSucc (ZFSet.zfNat i)))
        (subsetFm ∅ (zfSucc (ZFSet.zfNat i)))) = ZFSet.zfNat (i + 2) := by
      rw [zfImplies_def, zfArity_nand hmem (zfNeg_mem_zfFormula hsub), zfArity_neg hsub, har_sub,
        zfArity_member ∅ _ h0 hsi, ← ZFSet.zfNat_zero, zfSucc_zfNat, zfSucc_zfNat, zfSucc_zfNat,
        ← zfNat_max, Nat.max_eq_right (by omega)]
      ext z; simp
    rw [zfArity_def] at heq1
    exact ZFSet.zfNat_injective heq1
  rw [transsetFm, zfArity_forall himp, har_imp, show i + 2 - 1 = i + 1 from rfl, zfSucc_zfNat]

theorem sats_transsetFm_iff {A env x : ZFSet.{u}} (hx : x ∈ zfLength env)
    (henv : env ∈ zfList A) (hA : A.IsTransitive) :
    zfSats A (transsetFm x) env ↔ (zfNth x env).IsTransitive := by
  obtain ⟨xs, hxs, rfl⟩ := mem_zfList_iff_exists_list.mp henv
  rw [zfLength_toZFList] at hx
  obtain ⟨i, hi, rfl⟩ := ZFSet.mem_zfNat_iff.mp hx
  have h0 : (∅ : ZFSet.{u}) ∈ ZFSet.omega := empty_mem_omega
  have hsi : zfSucc (ZFSet.zfNat.{u} i) ∈ ZFSet.omega := zfSucc_mem_omega (ZFSet.zfNat_mem_omega i)
  have hmem := zfMember_mem_zfFormula h0 hsi
  have hsub := subsetFm_mem_zfFormula h0 hsi
  have himp := zfImplies_mem_zfFormula hmem hsub
  rw [transsetFm, sats_forall_iff himp (toZFList_mem_zfList hxs)]
  have hnth_mem : zfNth (ZFSet.zfNat i) (toZFList xs) ∈ A := zfNth_mem_of_lt hxs hi
  refine ⟨fun h y hy ↦ ?_, fun h a haA ↦ ?_⟩
  · have hyA : y ∈ A := hA.mem_trans hy hnth_mem
    have hcons := zfCons_mem_zfList_iff.mpr ⟨hyA, toZFList_mem_zfList hxs⟩
    have h0len : (∅ : ZFSet.{u}) ∈ zfLength (zfCons y (toZFList xs)) := by
      rw [← toZFList_cons, zfLength_toZFList, List.length_cons, ← ZFSet.zfNat_zero,
        zfNat_mem_iff_lt]
      omega
    have hres := (sats_implies_iff hmem hsub hcons).mp (h y hyA)
    rw [sats_member_iff h0 hsi hcons, sats_subsetFm_iff h0len hsi hcons hA,
      zfNth_zero_zfCons, zfNth_succ_zfCons] at hres
    exact hres hy
  · have hcons := zfCons_mem_zfList_iff.mpr ⟨haA, toZFList_mem_zfList hxs⟩
    have h0len : (∅ : ZFSet.{u}) ∈ zfLength (zfCons a (toZFList xs)) := by
      rw [← toZFList_cons, zfLength_toZFList, List.length_cons, ← ZFSet.zfNat_zero,
        zfNat_mem_iff_lt]
      omega
    rw [sats_implies_iff hmem hsub hcons, sats_member_iff h0 hsi hcons,
      sats_subsetFm_iff h0len hsi hcons hA, zfNth_zero_zfCons, zfNth_succ_zfCons]
    exact fun ha ↦ h.subset_of_mem ha

/-- Internalized ordinal formula `ordinal_fm(x) = transset_fm(x) ∧ ∀ 0 ∈ x + 1 → transset_fm(0)`
(`§5.6`). -/
@[irreducible] def ordinalFm (x : ZFSet.{u}) : ZFSet.{u} :=
  zfAnd (transsetFm x) (zfForall (zfImplies (zfMember ∅ (zfSucc x)) (transsetFm ∅)))

theorem ordinalFm_mem_zfFormula {x : ZFSet.{u}} (hx : x ∈ ZFSet.omega) :
    ordinalFm x ∈ zfFormula := by
  rw [ordinalFm]
  exact zfAnd_mem_zfFormula (transsetFm_mem_zfFormula hx) (zfForall_mem_zfFormula
    (zfImplies_mem_zfFormula
      (zfMember_mem_zfFormula empty_mem_omega (zfSucc_mem_omega hx))
      (transsetFm_mem_zfFormula empty_mem_omega)))

theorem arity_ordinalFm {x : ZFSet.{u}} (hx : x ∈ ZFSet.omega) :
    zfArity (ordinalFm x) = zfSucc x := by
  obtain ⟨i, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hx
  have h0 : (∅ : ZFSet.{u}) ∈ ZFSet.omega := empty_mem_omega
  have hsi : zfSucc (ZFSet.zfNat.{u} i) ∈ ZFSet.omega := zfSucc_mem_omega (ZFSet.zfNat_mem_omega i)
  have hmem := zfMember_mem_zfFormula h0 hsi
  have htr0 := transsetFm_mem_zfFormula h0
  have himp := zfImplies_mem_zfFormula hmem htr0
  have har_imp : (ofZFSet (zfImplies (zfMember ∅ (zfSucc (ZFSet.zfNat i)))
      (transsetFm ∅))).arity = i + 2 := by
    have heq : zfArity (zfImplies (zfMember ∅ (zfSucc (ZFSet.zfNat i))) (transsetFm ∅)) =
        ZFSet.zfNat (i + 2) := by
      rw [zfImplies_def, zfArity_nand hmem (zfNeg_mem_zfFormula htr0), zfArity_neg htr0,
        arity_transsetFm h0, zfArity_member ∅ _ h0 hsi, ← ZFSet.zfNat_zero, zfSucc_zfNat,
        zfSucc_zfNat, zfSucc_zfNat, ← zfNat_max, Nat.max_eq_right (by omega),
        ← zfNat_max, Nat.max_eq_left (by omega)]
    rw [zfArity_def] at heq
    exact ZFSet.zfNat_injective heq
  rw [ordinalFm, zfArity_and (transsetFm_mem_zfFormula (ZFSet.zfNat_mem_omega i))
      (zfForall_mem_zfFormula himp),
    arity_transsetFm (ZFSet.zfNat_mem_omega i), zfArity_forall himp, har_imp,
    show i + 2 - 1 = i + 1 from rfl, zfSucc_zfNat]
  ext z; simp

theorem sats_ordinalFm_iff {A env x : ZFSet.{u}} (hx : x ∈ zfLength env)
    (henv : env ∈ zfList A) (hA : A.IsTransitive) :
    zfSats A (ordinalFm x) env ↔ (zfNth x env).IsOrdinal := by
  rw [ZFSet.isOrdinal_iff_forall_mem_isTransitive]
  obtain ⟨xs, hxs, rfl⟩ := mem_zfList_iff_exists_list.mp henv
  have hxs_len := hx
  rw [zfLength_toZFList] at hx
  obtain ⟨i, hi, rfl⟩ := ZFSet.mem_zfNat_iff.mp hx
  have h0 : (∅ : ZFSet.{u}) ∈ ZFSet.omega := empty_mem_omega
  have hsi : zfSucc (ZFSet.zfNat.{u} i) ∈ ZFSet.omega := zfSucc_mem_omega (ZFSet.zfNat_mem_omega i)
  have hmem := zfMember_mem_zfFormula h0 hsi
  have htr0 := transsetFm_mem_zfFormula h0
  have himp := zfImplies_mem_zfFormula hmem htr0
  rw [ordinalFm, sats_and_iff (transsetFm_mem_zfFormula (ZFSet.zfNat_mem_omega i))
      (zfForall_mem_zfFormula himp) (toZFList_mem_zfList hxs),
    sats_transsetFm_iff hxs_len (toZFList_mem_zfList hxs) hA,
    sats_forall_iff himp (toZFList_mem_zfList hxs)]
  have hnth_mem : zfNth (ZFSet.zfNat i) (toZFList xs) ∈ A := zfNth_mem_of_lt hxs hi
  refine and_congr_right fun _ ↦ ⟨fun h y hy ↦ ?_, fun h a haA ↦ ?_⟩
  · have hyA : y ∈ A := hA.mem_trans hy hnth_mem
    have hcons := zfCons_mem_zfList_iff.mpr ⟨hyA, toZFList_mem_zfList hxs⟩
    have h0len : (∅ : ZFSet.{u}) ∈ zfLength (zfCons y (toZFList xs)) := by
      rw [← toZFList_cons, zfLength_toZFList, List.length_cons, ← ZFSet.zfNat_zero,
        zfNat_mem_iff_lt]
      omega
    have hres := (sats_implies_iff hmem htr0 hcons).mp (h y hyA)
    rw [sats_member_iff h0 hsi hcons, sats_transsetFm_iff h0len hcons hA, zfNth_zero_zfCons,
      zfNth_succ_zfCons] at hres
    exact hres hy
  · have hcons := zfCons_mem_zfList_iff.mpr ⟨haA, toZFList_mem_zfList hxs⟩
    have h0len : (∅ : ZFSet.{u}) ∈ zfLength (zfCons a (toZFList xs)) := by
      rw [← toZFList_cons, zfLength_toZFList, List.length_cons, ← ZFSet.zfNat_zero,
        zfNat_mem_iff_lt]
      omega
    rw [sats_implies_iff hmem htr0 hcons, sats_member_iff h0 hsi hcons,
      sats_transsetFm_iff h0len hcons hA, zfNth_zero_zfCons, zfNth_succ_zfCons]
    exact fun ha ↦ h a ha

/-- For any transitive set `A`, `{x ∈ A | x.IsOrdinal} ∈ dPow A` (`§5.6`). -/
theorem sep_isOrdinal_mem_dPow {A : ZFSet.{u}} (hA : A.IsTransitive) :
    A.sep ZFSet.IsOrdinal ∈ dPow A := by
  have h0 : (∅ : ZFSet.{u}) ∈ ZFSet.omega := empty_mem_omega
  refine mem_dPow_iff.mpr ⟨ZFSet.sep_subset, zfNil, zfNil_mem_zfList A, ordinalFm ∅,
    ordinalFm_mem_zfFormula h0, ?_, ?_⟩
  · rw [arity_ordinalFm h0, zfLength_zfNil]
  · ext x
    rw [ZFSet.mem_sep, ZFSet.mem_sep]
    refine and_congr_right fun hxA ↦ ?_
    have hcons : zfCons x zfNil ∈ zfList A := zfCons_mem_zfList_iff.mpr ⟨hxA, zfNil_mem_zfList A⟩
    have h0len : (∅ : ZFSet.{u}) ∈ zfLength (zfCons x zfNil) := by
      rw [← toZFList_nil, ← toZFList_cons, zfLength_toZFList, List.length_singleton,
        ← ZFSet.zfNat_zero, zfNat_mem_iff_lt]
      omega
    rw [sats_ordinalFm_iff h0len hcons hA, zfNth_zero_zfCons]

end OrdinalDefinability

/-! ### 3. Defining `lSet` and `lClass` (`§5.7`) and bridging to `PaperLib` -/

section LDefinition

/-- Transfinite `∈`-recursion operator `transrec(a, H) = wfrec(Memrel(eclose({a})), a, H)`
(`§5.7`, `§7.5`). -/
noncomputable def zfTransrec (a : ZFSet.{u}) (H : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) : ZFSet.{u} :=
  zfWfrec (zfMemrel (ZFSet.transitiveClosure {a})) a H

private lemma zfWellfounded_zfMemrel (S : ZFSet.{u}) : zfWellfounded (zfMemrel S) :=
  ZFSet.mem_wf.mono fun _ _ h ↦ (pair_mem_zfMemrel_iff.mp h).2.2

private lemma zfWfrec_zfMemrel_restrict {S T a : ZFSet.{u}}
    {H : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    (haS : a ∈ S) (haT : a ∈ T)
    (hS : S.IsTransitive) (hT : T.IsTransitive) :
    zfWfrec (zfMemrel S) a H = zfWfrec (zfMemrel T) a H := by
  induction a using ZFSet.mem_wf.induction with
  | h a ih =>
    rw [zfWfrec_eq (zfWellfounded_zfMemrel S), zfWfrec_eq (zfWellfounded_zfMemrel T)]
    have hpreS : zfPreImage (zfMemrel S) {a} = a := by
      ext x
      simp only [mem_zfPreImage_iff, ZFSet.mem_singleton, exists_eq_left, pair_mem_zfMemrel_iff]
      exact ⟨fun ⟨_, _, hxa⟩ ↦ hxa, fun hxa ↦ ⟨hS.mem_trans hxa haS, haS, hxa⟩⟩
    have hpreT : zfPreImage (zfMemrel T) {a} = a := by
      ext x
      simp only [mem_zfPreImage_iff, ZFSet.mem_singleton, exists_eq_left, pair_mem_zfMemrel_iff]
      exact ⟨fun ⟨_, _, hxa⟩ ↦ hxa, fun hxa ↦ ⟨hT.mem_trans hxa haT, haT, hxa⟩⟩
    rw [hpreS, hpreT]
    congr 1
    ext p
    simp only [ZFSet.mem_mkFn_iff]
    exact exists_congr fun x ↦ and_congr_right fun hxa ↦ by
      rw [ih x hxa (hS.mem_trans hxa haS) (hT.mem_trans hxa haT)]

/-- Unfolding equation `transrec(a, H) = H(a, λ x ∈ a. transrec(x, H))` (`§5.7`). -/
theorem zfTransrec_eq (a : ZFSet.{u}) (H : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) :
    zfTransrec a H = H a (ZFSet.mkFn a (fun x ↦ zfTransrec x H)) := by
  let S := ZFSet.transitiveClosure ({a} : ZFSet.{u})
  have haS : a ∈ S := ZFSet.mem_transitiveClosure_of_mem (ZFSet.mem_singleton.mpr rfl)
  have hS : S.IsTransitive := ZFSet.isTransitive_transitiveClosure {a}
  have hpre : zfPreImage (zfMemrel S) {a} = a := by
    ext x
    simp only [mem_zfPreImage_iff, ZFSet.mem_singleton, exists_eq_left, pair_mem_zfMemrel_iff]
    exact ⟨fun ⟨_, _, hxa⟩ ↦ hxa, fun hxa ↦ ⟨hS.mem_trans hxa haS, haS, hxa⟩⟩
  rw [zfTransrec, zfWfrec_eq (zfWellfounded_zfMemrel S), hpre]
  congr 1
  ext p
  simp only [ZFSet.mem_mkFn_iff]
  refine exists_congr fun x ↦ and_congr_right fun hxa ↦ ?_
  have hxT : x ∈ ZFSet.transitiveClosure ({x} : ZFSet.{u}) :=
    ZFSet.mem_transitiveClosure_of_mem (ZFSet.mem_singleton.mpr rfl)
  rw [zfTransrec, zfWfrec_zfMemrel_restrict (hS.mem_trans hxa haS) hxT hS
    (ZFSet.isTransitive_transitiveClosure {x})]

/-- Paulson's constructible stage `Lset(i) = transrec(i, λ x f. ⋃ y ∈ x. DPow(f ` y))` (`§5.7`).
-/
noncomputable def lSet (i : ZFSet.{u}) : ZFSet.{u} :=
  zfTransrec i fun x f ↦ ZFSet.iUnion fun y : x ↦ dPow (zfApply f y.1)

/-- Paulson's constructible universe predicate `L(x) ↔ ∃ i. Ord(i) ∧ x ∈ Lset(i)` (`§5.7`). -/
def lClass : ZFClass.{u} :=
  {x : ZFSet.{u} | ∃ i : ZFSet.{u}, i.IsOrdinal ∧ x ∈ lSet i}

theorem mem_lClass_iff {x : ZFSet.{u}} :
    x ∈ lClass ↔ ∃ i : ZFSet.{u}, i.IsOrdinal ∧ x ∈ lSet i :=
  Iff.rfl

theorem lSet_unfold (i : ZFSet.{u}) :
    lSet i = ZFSet.iUnion fun y : i ↦ dPow (lSet y.1) := by
  rw [lSet, zfTransrec_eq]
  ext z
  simp only [ZFSet.mem_iUnion]
  exact exists_congr fun y ↦ by rw [zfApply_mkFn y.2]; rfl

theorem mem_lSet_iff {i z : ZFSet.{u}} :
    z ∈ lSet i ↔ ∃ y ∈ i, z ∈ dPow (lSet y) := by
  rw [lSet_unfold, ZFSet.mem_iUnion]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y.1, y.2, hy⟩, fun ⟨y, hy, hz⟩ ↦ ⟨⟨y, hy⟩, hz⟩⟩

theorem isTransitive_dPow {A : ZFSet.{u}} (hA : A.IsTransitive) : (dPow A).IsTransitive := by
  rw [dPow_eq_definablePowerset]
  exact hA.definablePowerset

/-- Kunen Lemma VI 1.6: every `lSet i` is a transitive set (`§5.7`). -/
theorem isTransitive_lSet (i : ZFSet.{u}) : (lSet i).IsTransitive := by
  induction i using ZFSet.mem_wf.induction with
  | h i ih =>
    rw [lSet_unfold]
    intro X hX z hz
    obtain ⟨y, hy⟩ := ZFSet.mem_iUnion.mp hX
    exact ZFSet.mem_iUnion.mpr ⟨y, (isTransitive_dPow (ih y.1 y.2)).mem_trans hz hy⟩

/-- Every ordinal stage `lSet α.toZFSet` coincides with `PaperLib`'s `ZFSet.constructible α`.
-/
theorem lSet_toZFSet_eq_constructible (α : Ordinal.{u}) :
    lSet α.toZFSet = ZFSet.constructible α := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    rcases Ordinal.zero_or_succ_or_isSuccLimit α with rfl | ⟨γ, rfl⟩ | hlim
    · ext z
      rw [Ordinal.toZFSet_zero, mem_lSet_iff, ZFSet.constructible_zero]
      simp
    · ext z
      rw [Order.succ_eq_add_one, Ordinal.toZFSet_add_one, mem_lSet_iff,
        ZFSet.constructible_add_one, ← dPow_eq_definablePowerset]
      constructor
      · rintro ⟨y, hy, hz⟩
        rw [ZFSet.mem_insert_iff] at hy
        rcases hy with rfl | hyγ
        · rwa [ih γ (lt_add_one γ)] at hz
        · obtain ⟨β, hβγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hyγ
          have hlt : β < γ + 1 := hβγ.trans (lt_add_one γ)
          have hmem : z ∈ ZFSet.constructible (β + 1) := by
            rw [ZFSet.constructible_add_one, ← dPow_eq_definablePowerset, ← ih β hlt]
            exact hz
          have hsub : ZFSet.constructible (β + 1) ⊆ ZFSet.constructible (γ + 1) :=
            ZFSet.constructible_subset_of_le (add_le_add hβγ.le le_rfl)
          have hmem' := hsub hmem
          rwa [ZFSet.constructible_add_one, ← dPow_eq_definablePowerset] at hmem'
      · intro hz
        exact ⟨γ.toZFSet, ZFSet.mem_insert _ _, ih γ (lt_add_one γ) ▸ hz⟩
    · ext z
      rw [mem_lSet_iff, ZFSet.constructible_of_isSuccLimit hlim, ZFSet.mem_iUnion]
      constructor
      · rintro ⟨y, hy, hz⟩
        obtain ⟨β, hβα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
        refine ⟨⟨β + 1, hlim.succ_lt hβα⟩, ?_⟩
        rw [ZFSet.constructible_add_one, ← dPow_eq_definablePowerset, ← ih β hβα]
        exact hz
      · rintro ⟨⟨β, hβα⟩, hz⟩
        have hmem : z ∈ lSet β.toZFSet := (ih β hβα).symm ▸ hz
        obtain ⟨y, hy, hzy⟩ := mem_lSet_iff.mp hmem
        obtain ⟨δ, hδβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
        exact ⟨δ.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr (hδβ.trans hβα), hzy⟩

theorem lSet_eq_constructible_rank {i : ZFSet.{u}} (hi : i.IsOrdinal) :
    lSet i = ZFSet.constructible i.rank := by
  conv_lhs => rw [← hi.toZFSet_rank_eq, lSet_toZFSet_eq_constructible]

/-- Exact bridge: Paulson's `lClass` coincides with `PaperLib`'s `ZFSet.constructibleClass`. -/
theorem lClass_eq_constructibleClass : lClass.{u} = ZFSet.constructibleClass.{u} := by
  ext x
  rw [mem_lClass_iff, ZFSet.mem_constructibleClass_iff]
  constructor
  · rintro ⟨i, hi, hxi⟩
    exact ⟨i.rank, lSet_eq_constructible_rank hi ▸ hxi⟩
  · rintro ⟨α, hx⟩
    exact ⟨α.toZFSet, ZFSet.isOrdinal_toZFSet α, (lSet_toZFSet_eq_constructible α).symm ▸ hx⟩

theorem mem_lClass_iff_mem_constructibleClass {x : ZFSet.{u}} :
    x ∈ lClass ↔ x ∈ ZFSet.constructibleClass :=
  Set.ext_iff.mp lClass_eq_constructibleClass x

theorem lSet_mono {i j : ZFSet.{u}} (hij : i ⊆ j) : lSet i ⊆ lSet j := by
  intro z hz
  obtain ⟨y, hy, hzy⟩ := mem_lSet_iff.mp hz
  exact mem_lSet_iff.mpr ⟨y, hij hy, hzy⟩

@[simp] theorem lSet_zero : lSet (∅ : ZFSet.{u}) = ∅ := by
  conv_lhs => rw [← Ordinal.toZFSet_zero, lSet_toZFSet_eq_constructible, ZFSet.constructible_zero]

theorem lSet_succ {i : ZFSet.{u}} (hi : i.IsOrdinal) : lSet (zfSucc i) = dPow (lSet i) := by
  have hi' : (zfSucc i).IsOrdinal := isOrdinal_zfSucc hi
  have hrk : (zfSucc i).rank = i.rank + 1 := by
    have hs : zfSucc i = (i.rank + 1).toZFSet := by
      conv_lhs => rw [zfSucc_def, ← hi.toZFSet_rank_eq]
      rw [← Ordinal.toZFSet_add_one]
    rw [hs, Ordinal.rank_toZFSet]
  rw [lSet_eq_constructible_rank hi, lSet_eq_constructible_rank hi', hrk,
    ZFSet.constructible_add_one, dPow_eq_definablePowerset]

theorem lSet_limit {i : ZFSet.{u}} (hi : isLimitOrd i) :
    lSet i = ZFSet.iUnion fun y : i ↦ lSet y.1 := by
  obtain ⟨hiOrd, hlim⟩ := isLimitOrd_iff_isSuccLimit.mp hi
  rw [lSet_eq_constructible_rank hiOrd, ZFSet.constructible_of_isSuccLimit hlim]
  ext z
  simp only [ZFSet.mem_iUnion]
  constructor
  · rintro ⟨⟨β, hβ⟩, hz⟩
    refine ⟨⟨β.toZFSet, ?_⟩, ?_⟩
    · rw [← hiOrd.toZFSet_rank_eq]
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ
    · rwa [lSet_toZFSet_eq_constructible]
  · rintro ⟨⟨y, hy⟩, hz⟩
    have hyOrd := hiOrd.mem hy
    refine ⟨⟨y.rank, ZFSet.rank_lt_of_mem hy⟩, ?_⟩
    rwa [← lSet_eq_constructible_rank hyOrd]

theorem self_mem_lSet_succ {i : ZFSet.{u}} (hi : i.IsOrdinal) : i ∈ lSet (zfSucc i) := by
  rw [lSet_eq_constructible_rank (isOrdinal_zfSucc hi), zfSucc_def, ← hi.toZFSet_rank_eq,
    ← Ordinal.toZFSet_add_one, Ordinal.rank_toZFSet]
  exact ZFSet.toZFSet_mem_constructible_add_one i.rank

theorem isOrdinal_mem_lClass {i : ZFSet.{u}} (hi : i.IsOrdinal) : i ∈ lClass :=
  ⟨zfSucc i, isOrdinal_zfSucc hi, self_mem_lSet_succ hi⟩

end LDefinition

/-! ### 4. Eliminating the arity function (`dPow'`, §5.8) -/

section NoArity

/-- Definable powerset without the arity condition (`§5.8`). -/
noncomputable def dPow' (A : ZFSet.{u}) : ZFSet.{u} :=
  A.powerset.sep fun X ↦
    ∃ env ∈ zfList A, ∃ p ∈ zfFormula, X = A.sep (fun x ↦ zfSats A p (zfCons x env))

theorem mem_dPow'_iff {A X : ZFSet.{u}} :
    X ∈ dPow' A ↔ X ⊆ A ∧
      ∃ env ∈ zfList A, ∃ p ∈ zfFormula, X = A.sep (fun x ↦ zfSats A p (zfCons x env)) := by
  rw [dPow', ZFSet.mem_sep, ZFSet.mem_powerset]

private lemma getD_append_replicate_empty {α : Type*} (bvs : List α) (n k : ℕ) (d : α) :
    (bvs ++ List.replicate n d).getD k d = bvs.getD k d := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases hk : k < bvs.length
  · rw [List.getElem?_append_left hk]
  · have hge : bvs.length ≤ k := Nat.le_of_not_lt hk
    rw [List.getElem?_eq_none hge, Option.getD_none, List.getElem?_append_right hge]
    by_cases hlt : k - bvs.length < n
    · rw [List.getElem?_eq_getElem (by simpa using hlt), List.getElem_replicate, Option.getD_some]
    · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hlt), Option.getD_none]

private lemma eval_append_replicate_empty {A : ZFSet.{u}} :
    ∀ (q : ZFFormula) (bvs : List ZFSet.{u}) (n : ℕ),
      q.eval A (toZFList (bvs ++ List.replicate n ∅)) ↔ q.eval A (toZFList bvs)
  | .member x y, bvs, n => by
    simp only [ZFFormula.eval, zfNth_zfNat_toZFList, getD_append_replicate_empty]
  | .equal x y, bvs, n => by
    simp only [ZFFormula.eval, zfNth_zfNat_toZFList, getD_append_replicate_empty]
  | .nand p q, bvs, n => by
    simp only [ZFFormula.eval, eval_append_replicate_empty p bvs n,
      eval_append_replicate_empty q bvs n]
  | .forall' p, bvs, n => by
    simp only [ZFFormula.eval]
    refine forall₂_congr fun a _ ↦ ?_
    rw [← toZFList_cons, ← toZFList_cons, ← List.cons_append]
    exact eval_append_replicate_empty p (a :: bvs) n

/-- For any transitive set `A`, `dPow A = dPow' A` (`§5.8`). -/
theorem dPow_eq_dPow' {A : ZFSet.{u}} (hA : A.IsTransitive) : dPow A = dPow' A := by
  ext X
  rw [mem_dPow_iff, mem_dPow'_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨env, henv, p, hp, _, hX⟩
    exact ⟨env, henv, p, hp, hX⟩
  · rintro ⟨env, henv, p, hp, rfl⟩
    rcases ZFSet.eq_empty_or_nonempty A with rfl | ⟨a₀, ha₀⟩
    · exact (mem_dPow_iff.mp (empty_mem_dPow ∅)).2 |> fun ⟨env', henv', p', hp', har', _⟩ ↦
        ⟨env', henv', p', hp', har', by ext x; simp⟩
    · have hempty : (∅ : ZFSet.{u}) ∈ A := by
        obtain ⟨y, hyA, hmin⟩ := ZFSet.mem_wf.has_min (A : Set ZFSet.{u}) ⟨a₀, ha₀⟩
        have hy0 : y = ∅ := ZFSet.ext fun z ↦
          ⟨fun hz ↦ (hmin z (hA.mem_trans hz hyA) hz).elim, fun hz ↦ (ZFSet.notMem_empty z hz).elim⟩
        exact hy0 ▸ hyA
      obtain ⟨xs, hxs, rfl⟩ := mem_zfList_iff_exists_list.mp henv
      obtain ⟨q, rfl⟩ := mem_zfFormula_iff_exists_ZFFormula.mp hp
      let pad := List.replicate q.arity (∅ : ZFSet.{u})
      let env' := toZFList (xs ++ pad)
      have henv' : env' ∈ zfList A := toZFList_mem_zfList fun z hz ↦ by
        rcases List.mem_append.mp hz with hz1 | hz2
        · exact hxs z hz1
        · exact (List.mem_replicate.mp hz2).2 ▸ hempty
      refine ⟨env', henv', q.toZFSet, q.toZFSet_mem_zfFormula, ?_, ?_⟩
      · rw [zfArity_def, ofZFSet_toZFSet, zfLength_toZFList, List.length_append,
          List.length_replicate, zfSucc_zfNat, zfNat_subset_iff_le]
        omega
      · ext x
        rw [ZFSet.mem_sep, ZFSet.mem_sep]
        refine and_congr_right fun hxA ↦ ?_
        have h1 : zfCons x env' ∈ zfList A := zfCons_mem_zfList_iff.mpr ⟨hxA, henv'⟩
        have h2 : zfCons x (toZFList xs) ∈ zfList A := zfCons_mem_zfList_iff.mpr ⟨hxA, henv⟩
        rw [← toZFList_cons, ← List.cons_append] at h1
        rw [← toZFList_cons] at h2
        rw [← toZFList_cons, zfSats_iff_eval h2, ← toZFList_cons, ← List.cons_append,
          zfSats_iff_eval h1]
        exact (eval_append_replicate_empty q (x :: xs) q.arity).symm

/-- `lSet i` expressed via `dPow'` (`§5.8`). -/
theorem lSet_eq_transrec_dPow' (i : ZFSet.{u}) :
    lSet i = zfTransrec i (fun x f ↦ ZFSet.iUnion fun y : x ↦ dPow' (zfApply f y.1)) := by
  induction i using ZFSet.mem_wf.induction with
  | h i ih =>
    rw [lSet_unfold, zfTransrec_eq]
    ext z
    simp only [ZFSet.mem_iUnion]
    refine exists_congr fun y ↦ ?_
    rw [zfApply_mkFn y.2, ← ih y.1 y.2, dPow_eq_dPow' (isTransitive_lSet y.1)]

/-- Separation helper lemma into `dPow (lSet i)` without arity bounds (`§5.8`). -/
theorem sep_mem_dPow_of_sats {i : ZFSet.{u}} {P : ZFSet.{u} → Prop} {p env : ZFSet.{u}}
    (hp : p ∈ zfFormula) (henv : env ∈ zfList (lSet i))
    (hiff : ∀ x ∈ lSet i, P x ↔ zfSats (lSet i) p (zfCons x env)) :
    (lSet i).sep P ∈ dPow (lSet i) := by
  rw [dPow_eq_dPow' (isTransitive_lSet i), mem_dPow'_iff]
  refine ⟨ZFSet.sep_subset, env, henv, p, hp, ?_⟩
  ext x
  rw [ZFSet.mem_sep, ZFSet.mem_sep]
  exact and_congr_right fun hx ↦ hiff x hx

end NoArity

/-! ### 5. Closure of `L`, `lrank`, ZF axioms in `L`, and `IsMTrivial lClass` (§5.9) -/

section LPropertiesAndMTrivial

theorem sUnion_mem_lSet_succ {i X : ZFSet.{u}} (hi : i.IsOrdinal) (hX : X ∈ lSet i) :
    ⋃₀ X ∈ lSet (zfSucc i) := by
  rw [lSet_eq_constructible_rank (isOrdinal_zfSucc hi), zfSucc_def, ← hi.toZFSet_rank_eq,
    ← Ordinal.toZFSet_add_one, Ordinal.rank_toZFSet]
  exact ZFSet.sUnion_mem_constructible_add_one ((lSet_eq_constructible_rank hi) ▸ hX)

theorem sUnion_mem_lClass {X : ZFSet.{u}} (hX : X ∈ lClass) : ⋃₀ X ∈ lClass := by
  rw [mem_lClass_iff_mem_constructibleClass] at hX ⊢
  exact ZFSet.sUnion_mem_constructibleClass hX

theorem singleton_mem_lSet_succ {i a : ZFSet.{u}} (hi : i.IsOrdinal) (ha : a ∈ lSet i) :
    ({a} : ZFSet.{u}) ∈ lSet (zfSucc i) := by
  rw [lSet_succ hi]
  exact singleton_mem_dPow ha

theorem upair_mem_lSet_succ {i a b : ZFSet.{u}} (hi : i.IsOrdinal)
    (ha : a ∈ lSet i) (hb : b ∈ lSet i) : ({a, b} : ZFSet.{u}) ∈ lSet (zfSucc i) := by
  rw [lSet_eq_constructible_rank (isOrdinal_zfSucc hi), zfSucc_def, ← hi.toZFSet_rank_eq,
    ← Ordinal.toZFSet_add_one, Ordinal.rank_toZFSet]
  exact ZFSet.upair_mem_constructible_add_one
    ((lSet_eq_constructible_rank hi) ▸ ha) ((lSet_eq_constructible_rank hi) ▸ hb)

theorem upair_mem_lSet_of_limit {i a b : ZFSet.{u}} (hi : isLimitOrd i)
    (ha : a ∈ lSet i) (hb : b ∈ lSet i) : ({a, b} : ZFSet.{u}) ∈ lSet i := by
  rw [lSet_limit hi] at ha hb ⊢
  obtain ⟨⟨y₁, hy₁⟩, ha₁⟩ := ZFSet.mem_iUnion.mp ha
  obtain ⟨⟨y₂, hy₂⟩, hb₂⟩ := ZFSet.mem_iUnion.mp hb
  have hy_cases : (y₁ ∪ y₂ = y₂ ∧ y₂ ∈ i) ∨ (y₁ ∪ y₂ = y₁ ∧ y₁ ∈ i) := by
    rcases ZFSet.IsOrdinal.mem_trichotomous (hi.1.mem hy₁) (hi.1.mem hy₂) with h12 | rfl | h21
    · refine Or.inl ⟨ZFSet.ext fun z ↦ ⟨fun hz ↦ (ZFSet.mem_union.mp hz).elim
        (fun hz1 ↦ (hi.1.mem hy₂).isTransitive.mem_trans hz1 h12) id,
        fun hz ↦ ZFSet.mem_union.mpr (Or.inr hz)⟩, hy₂⟩
    · exact Or.inr ⟨ZFSet.ext fun z ↦ by simp, hy₁⟩
    · refine Or.inr ⟨ZFSet.ext fun z ↦ ⟨fun hz ↦ (ZFSet.mem_union.mp hz).elim
        id (fun hz2 ↦ (hi.1.mem hy₁).isTransitive.mem_trans hz2 h21),
        fun hz ↦ ZFSet.mem_union.mpr (Or.inl hz)⟩, hy₁⟩
  have hy_in : y₁ ∪ y₂ ∈ i :=
    hy_cases.elim (fun h ↦ by rw [h.1]; exact h.2) (fun h ↦ by rw [h.1]; exact h.2)
  have hy_ord : (y₁ ∪ y₂).IsOrdinal := hi.1.mem hy_in
  refine ZFSet.mem_iUnion.mpr ⟨⟨zfSucc (y₁ ∪ y₂), hi.2.2 _ hy_in⟩,
    upair_mem_lSet_succ hy_ord ?_ ?_⟩
  · exact lSet_mono (fun _ hz ↦ ZFSet.mem_union.mpr (Or.inl hz)) ha₁
  · exact lSet_mono (fun _ hz ↦ ZFSet.mem_union.mpr (Or.inr hz)) hb₂

theorem upair_mem_lClass {a b : ZFSet.{u}} (ha : a ∈ lClass) (hb : b ∈ lClass) :
    ({a, b} : ZFSet.{u}) ∈ lClass := by
  rw [mem_lClass_iff_mem_constructibleClass] at ha hb ⊢
  exact ZFSet.upair_mem_constructibleClass ha hb

theorem pair_mem_lSet_succ_succ {i a b : ZFSet.{u}} (hi : i.IsOrdinal)
    (ha : a ∈ lSet i) (hb : b ∈ lSet i) :
    ZFSet.pair a b ∈ lSet (zfSucc (zfSucc i)) := by
  have hs : ({a} : ZFSet.{u}) ∈ lSet (zfSucc i) := singleton_mem_lSet_succ hi ha
  have hp : ({a, b} : ZFSet.{u}) ∈ lSet (zfSucc i) := upair_mem_lSet_succ hi ha hb
  change ({{a}, {a, b}} : ZFSet.{u}) ∈ lSet (zfSucc (zfSucc i))
  exact upair_mem_lSet_succ (isOrdinal_zfSucc hi) hs hp

theorem pair_mem_lSet_of_limit {i a b : ZFSet.{u}} (hi : isLimitOrd i)
    (ha : a ∈ lSet i) (hb : b ∈ lSet i) : ZFSet.pair a b ∈ lSet i := by
  have hs : ({a} : ZFSet.{u}) ∈ lSet i := by
    have heq : ({a} : ZFSet.{u}) = {a, a} := by ext; simp
    exact heq ▸ upair_mem_lSet_of_limit hi ha ha
  exact upair_mem_lSet_of_limit hi hs (upair_mem_lSet_of_limit hi ha hb)

theorem pair_mem_lClass {a b : ZFSet.{u}} (ha : a ∈ lClass) (hb : b ∈ lClass) :
    ZFSet.pair a b ∈ lClass := by
  have hs : ({a} : ZFSet.{u}) ∈ lClass := by
    have heq : ({a} : ZFSet.{u}) = {a, a} := by ext; simp
    exact heq ▸ upair_mem_lClass ha ha
  exact upair_mem_lClass hs (upair_mem_lClass ha hb)

/-- `L`-rank `lrank(x) = μ i. x ∈ Lset(succ(i))` (`§5.9`). -/
noncomputable def lrank (x : ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact if h : ∃ α : Ordinal.{u}, x ∈ ZFSet.constructible (α + 1) then
    (sInf {α : Ordinal.{u} | x ∈ ZFSet.constructible (α + 1)}).toZFSet
  else ∅

theorem isOrdinal_lrank (x : ZFSet.{u}) : (lrank x).IsOrdinal := by
  classical
  unfold lrank
  split_ifs
  · exact ZFSet.isOrdinal_toZFSet _
  · exact ZFSet.isOrdinal_empty

theorem mem_lSet_succ_lrank {x : ZFSet.{u}} (hx : x ∈ lClass) :
    x ∈ lSet (zfSucc (lrank x)) := by
  classical
  rw [mem_lClass_iff_mem_constructibleClass, ZFSet.mem_constructibleClass_iff] at hx
  obtain ⟨α, hxα⟩ := hx
  have hex : ({γ : Ordinal.{u} | x ∈ ZFSet.constructible (γ + 1)}).Nonempty :=
    ⟨α, ZFSet.constructible_subset_of_le le_self_add hxα⟩
  have hmem :
      x ∈ ZFSet.constructible (sInf {γ : Ordinal.{u} | x ∈ ZFSet.constructible (γ + 1)} + 1) :=
    csInf_mem hex
  have hex' : ∃ γ : Ordinal.{u}, x ∈ ZFSet.constructible (γ + 1) := hex
  have hlrank :
      zfSucc (lrank x) =
        (sInf {γ : Ordinal.{u} | x ∈ ZFSet.constructible (γ + 1)} + 1).toZFSet := by
    rw [lrank]
    split_ifs
    rw [zfSucc_def, ← Ordinal.toZFSet_add_one]
  rwa [hlrank, lSet_toZFSet_eq_constructible]

theorem lrank_lt_of_mem_lSet {i x : ZFSet.{u}} (hi : i.IsOrdinal) (hx : x ∈ lSet i) :
    lrank x ∈ i := by
  classical
  have hx' : x ∈ ZFSet.constructible i.rank := lSet_eq_constructible_rank hi ▸ hx
  have hne_0 : i.rank ≠ 0 := fun h0 ↦ by
    rw [h0, ZFSet.constructible_zero] at hx'
    exact ZFSet.notMem_empty x hx'
  have hex : ∃ γ : Ordinal.{u}, x ∈ ZFSet.constructible (γ + 1) :=
    ⟨i.rank, ZFSet.constructible_subset_of_le le_self_add hx'⟩
  have hle : sInf {γ : Ordinal.{u} | x ∈ ZFSet.constructible (γ + 1)} < i.rank := by
    rcases Ordinal.zero_or_succ_or_isSuccLimit i.rank with h0 | ⟨γ, hγ⟩ | hlim
    · exact (hne_0 h0).elim
    · have hxγ : x ∈ ZFSet.constructible (γ + 1) := by
        rwa [← Order.succ_eq_add_one, hγ]
      have hmin : sInf {δ : Ordinal.{u} | x ∈ ZFSet.constructible (δ + 1)} ≤ γ :=
        csInf_le (α := Ordinal.{u}) (OrderBot.bddBelow _) hxγ
      exact hmin.trans_lt (by rw [← hγ]; exact Order.lt_succ γ)
    · rw [ZFSet.constructible_of_isSuccLimit hlim, ZFSet.mem_iUnion] at hx'
      obtain ⟨⟨γ, hγ⟩, hxγ⟩ := hx'
      have hxγ1 : x ∈ ZFSet.constructible (γ + 1) :=
        ZFSet.constructible_subset_of_le le_self_add hxγ
      have hmin : sInf {δ : Ordinal.{u} | x ∈ ZFSet.constructible (δ + 1)} ≤ γ :=
        csInf_le (α := Ordinal.{u}) (OrderBot.bddBelow _) hxγ1
      exact hmin.trans_lt hγ
  have hlrank :
      lrank x = (sInf {γ : Ordinal.{u} | x ∈ ZFSet.constructible (γ + 1)}).toZFSet := by
    rw [lrank]
    split_ifs
    rfl
  rw [hlrank, ← hi.toZFSet_rank_eq, Ordinal.toZFSet_mem_toZFSet_iff]
  exact hle

theorem mem_lSet_iff_mem_lClass_and_lrank_lt {i x : ZFSet.{u}} (hi : i.IsOrdinal) :
    x ∈ lSet i ↔ x ∈ lClass ∧ lrank x ∈ i := by
  constructor
  · intro hx
    exact ⟨⟨i, hi, hx⟩, lrank_lt_of_mem_lSet hi hx⟩
  · rintro ⟨hxL, hlt⟩
    have hsucc_sub : zfSucc (lrank x) ⊆ i := by
      intro z hz
      rcases mem_zfSucc_iff.mp hz with rfl | hzl
      · exact hlt
      · exact hi.isTransitive.mem_trans hzl hlt
    exact lSet_mono hsucc_sub (mem_lSet_succ_lrank hxL)

/-- Every set of constructible sets is contained in some `lSet i` (`§5.9`). -/
theorem exists_lSet_superset_of_forall_mem_lClass {A : ZFSet.{u}} (hA : ∀ x ∈ A, x ∈ lClass) :
    ∃ i : ZFSet.{u}, i.IsOrdinal ∧ A ⊆ lSet i := by
  have hsub : (A : ZFClass.{u}) ⊆ ZFSet.constructibleClass.{u} := fun x hx ↦
    mem_lClass_iff_mem_constructibleClass.mp (hA x hx)
  obtain ⟨b, hb, hAb⟩ := ZFSet.isAlmostUniversal_constructibleClass A hsub
  obtain ⟨α, hbα⟩ := ZFSet.mem_constructibleClass_iff.mp hb
  refine ⟨α.toZFSet, ZFSet.isOrdinal_toZFSet α, ?_⟩
  rw [lSet_toZFSet_eq_constructible]
  exact hAb.trans ((ZFSet.isTransitive_constructible α).subset_of_mem hbα)

/-- Relativized powerset holds in `L`: `L(X) → L({y ∈ Pow(X) | L(y)})` (`§5.9`). -/
theorem powerset_sep_mem_lClass {X : ZFSet.{u}} (hX : X ∈ lClass) :
    X.powerset.sep (· ∈ lClass) ∈ lClass := by
  rw [mem_lClass_iff_mem_constructibleClass] at hX ⊢
  have h := ZFSet.satisfiesPowerset_constructibleClass X hX
  simpa [lClass_eq_constructibleClass] using h

/-- Weak schematic replacement holds in `L` (`§5.9`). -/
theorem replacement_lClass (P : ZFSet.{u} → ZFSet.{u} → Prop) : ReplacementAx lClass P := by
  classical
  intro A _ huniv
  let Y₀ : ZFSet.{u} := ZFSet.range fun x : A ↦
    if h : ∃ b, b ∈ lClass ∧ x.1 ∈ lClass ∧ P x.1 b then Classical.choose h else ∅
  have hY₀ : ∀ b ∈ Y₀, b ∈ lClass := by
    intro b hb
    obtain ⟨x, rfl⟩ := ZFSet.mem_range.mp hb
    split_ifs with h
    · exact (Classical.choose_spec h).1
    · rw [← Ordinal.toZFSet_zero, mem_lClass_iff_mem_constructibleClass]
      exact ZFSet.toZFSet_mem_constructibleClass 0
  obtain ⟨i, hi, hi_sub⟩ := exists_lSet_superset_of_forall_mem_lClass hY₀
  have hlset_mem : lSet i ∈ lSet (zfSucc i) := by
    rw [lSet_succ hi, dPow_eq_definablePowerset]
    exact ZFSet.self_mem_definablePowerset (lSet i)
  refine ⟨lSet i, ⟨zfSucc i, isOrdinal_zfSucc hi, hlset_mem⟩,
    fun b hbL ⟨x, hxL, hxA, hP⟩ ↦ ?_⟩
  have hex : ∃ b', b' ∈ lClass ∧ x ∈ lClass ∧ P x b' := ⟨b, hbL, hxL, hP⟩
  have hun := huniv x hxL hxA (Classical.choose hex)
    (Classical.choose_spec hex).1 b hbL (Classical.choose_spec hex).2.2 hP
  have hmemY₀ : b ∈ Y₀ := ZFSet.mem_range.mpr ⟨⟨x, hxA⟩, by simp [hex, hun]⟩
  exact hi_sub hmemY₀

theorem isTransitiveClass_lClass : lClass.{u}.IsTransitiveClass :=
  lClass_eq_constructibleClass.symm ▸ ZFSet.isTransitiveClass_constructibleClass

theorem upairAx_lClass : UpairAx lClass.{u} := fun x hx y hy ↦
  ⟨{x, y}, upair_mem_lClass hx hy, by simp, by simp, fun z _ hz ↦ by simpa using hz⟩

theorem unionAx_lClass : UnionAx lClass.{u} := fun x hx ↦
  ⟨⋃₀ x, sUnion_mem_lClass hx, fun z _ ↦ by
    rw [ZFSet.mem_sUnion]
    exact ⟨fun ⟨w, hwx, hzw⟩ ↦ ⟨w, isTransitiveClass_lClass.mem_of_mem hx hwx, hwx, hzw⟩,
      fun ⟨w, _, hwx, hzw⟩ ↦ ⟨w, hwx, hzw⟩⟩⟩

theorem powerAx_lClass : PowerAx lClass.{u} := fun x hx ↦
  ⟨x.powerset.sep (· ∈ lClass), powerset_sep_mem_lClass hx, fun y hyL ↦ by
    rw [ZFSet.mem_sep, ZFSet.mem_powerset, and_iff_left hyL]
    exact ⟨fun hsub w _ hwy ↦ hsub hwy, fun hsub w hwy ↦
      hsub w (isTransitiveClass_lClass.mem_of_mem hyL hwy) hwy⟩⟩

theorem foundationAx_lClass : FoundationAx lClass.{u} :=
  foundation_holds lClass

/-- `lClass` instantiates Paulson's `IsMTrivial` context (`§5.9`). -/
instance instIsMTrivialLClass : IsMTrivial (lClass.{u}) where
  transM := isTransitiveClass_lClass
  upairAx := upairAx_lClass
  unionAx := unionAx_lClass
  powerAx := powerAx_lClass
  replacement := replacement_lClass
  omegaMem := mem_lClass_iff_mem_constructibleClass.mpr ZFSet.omega_mem_constructibleClass

end LPropertiesAndMTrivial

end Papers.arxiv_2104_12674

