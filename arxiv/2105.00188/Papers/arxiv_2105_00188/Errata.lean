module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uli Fahrenberg, Christian Johnsen, Georg
   Struth, Krzysztof Ziemiański, "lr-Multisemigroups and Modal Convolution Algebras",
   arXiv:2105.00188 (v1), https://arxiv.org/abs/2105.00188. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00188.Carriers
public import Papers.arxiv_2105_00188.PosetPathExamples
public import Papers.arxiv_2105_00188.TopologicalPathExamples
public import Papers.arxiv_2105_00188.ValueQuantales

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2105.00188v1`

Counterexamples for each statement discrepancy in `Papers/arxiv_2105_00188/README.md`.

## Main declarations
- `thresholdDom`, `thresholdDom_sSup_ne`, `int_convDom_locality_and_export_counterexample`,
  `fin3_finMul_not_assoc`, `FinCofinSet`, `finConv_nat_finCofinSet_no_domainSemiring`
- `ThreeUnitMagma`, `threeUnitMagma_conv_has_id`, `threeUnitMagma_no_lrMultimagma`,
  `aux_lemma_part1_fails_without_dom_bot`, `aux_lemma_part5_fails_for_non_idempotent_leftMap`
- `IsShuffle`, `word_weak_interchange`, `fifth_eckmann_hilton_counterexample`,
  `boolPair_box_conjugation_counterexample`, `conv_boolPair_bbox_formula_counterexample`
- `ErrataArrow`, `weightedPath_fdia_vertex_only_counterexample`
- `rawContPath_const_unit_fails_and_no_lrMultimagma`, `rawContDom`, `rawContCod`, `rawContMul`,
  `rawContPath_powDom_powCod_locality`, `rawConvDom`, `rawConvCod`, `rawConvMul`,
  `rawContPath_convDom_convCod_locality`, `formalContPath_not_assoc_yet_local`

## Source correspondence
- `chantale.tex` (`arXiv:2105.00188v1`): `\label{ex:multimon}`(8),
  Section 5, Section 9 (`\label{ex:continuous-paths}`, lines 2254–2273),
  Section 10, and Section 11 (`\label{ex:weighted-modal-relations}`(2)).

## Formalization Notes
Formalizes all counterexamples documented in `Papers/arxiv_2105_00188/README.md`.
-/
public section
namespace Papers.arxiv_2105_00188
private lemma boolQuantale_eq_iff_top {x y : BoolQuantale} : x = y ↔ (x = ⊤ ↔ y = ⊤) := by
  rcases BoolQuantale.eq_bot_or_eq_top x with rfl | rfl <;>
    rcases BoolQuantale.eq_bot_or_eq_top y with rfl | rfl <;> simp [BoolQuantale.top_ne_bot.symm]
private lemma iSup_eq_top_boolQ {ι : Sort*} {F : ι → BoolQuantale} :
    (⨆ i, F i) = ⊤ ↔ ∃ i, F i = ⊤ := by
  refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ top_unique (hi ▸ le_iSup F i)⟩; by_contra! hbot
  exact BoolQuantale.top_ne_bot (le_bot_iff.mp (h ▸ iSup_le fun i ↦
    ((BoolQuantale.eq_bot_or_eq_top (F i)).resolve_right (hbot i)).le))
private lemma propVal_eq_top_boolQ {P : Prop} : Conv.propVal BoolQuantale P = ⊤ ↔ P := by
  by_cases h : P <;> simp [BoolQuantale.one_def, BoolQuantale.top_ne_bot.symm, h]
/-! ### 1. Finitary Domain Axioms vs. Arbitrary Suprema (`UnitIntervalMinQuantale` and `ℤ`) -/
section ErrataFinitaryDomain
/-- Midpoint `1/2` in `UnitIntervalMinQuantale`. -/
noncomputable def halfUnitMin : UnitIntervalMinQuantale :=
  .ofUnitInterval ⟨1 / 2, by norm_num, by norm_num⟩
private lemma coe_halfUnitMin : (halfUnitMin.toUnitInterval : ℝ) = 1 / 2 := rfl
private lemma unitMin_le_iff {a b : UnitIntervalMinQuantale} :
    a ≤ b ↔ (a.toUnitInterval : ℝ) ≤ (b.toUnitInterval : ℝ) :=
  UnitIntervalMinQuantale.le_iff.trans Subtype.coe_le_coe.symm
private lemma unitMin_lt_iff {a b : UnitIntervalMinQuantale} :
    a < b ↔ (a.toUnitInterval : ℝ) < (b.toUnitInterval : ℝ) :=
  UnitIntervalMinQuantale.lt_iff.trans Subtype.coe_lt_coe.symm
/-- Threshold domain on `UnitIntervalMinQuantale` mapping `[0, 1/2)` to `x` and `[1/2, 1]` to 1. -/
noncomputable def thresholdDom (x : UnitIntervalMinQuantale) : UnitIntervalMinQuantale :=
  if x < halfUnitMin then x else 1
/-- `thresholdDom` satisfies all finitary domain quantale axioms on `UnitIntervalMinQuantale`. -/
@[instance_reducible] noncomputable def unitIntervalMinFinitaryDomain :
    FinitaryDomainQuantale UnitIntervalMinQuantale :=
  { dom := thresholdDom, dom_le_one := fun _ ↦ UnitIntervalMinQuantale.one_def ▸ le_top
    le_dom_mul := fun a ↦ by
      rw [UnitIntervalMinQuantale.mul_def, thresholdDom]
      split_ifs <;> simp [UnitIntervalMinQuantale.one_def]
    dom_mul_dom := fun a b ↦ by
      simp only [UnitIntervalMinQuantale.mul_def, thresholdDom]; by_cases hb : b < halfUnitMin
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hb h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb, UnitIntervalMinQuantale.one_def, inf_top_eq]
        by_cases ha : a < halfUnitMin
        · rw [inf_eq_left.mpr (ha.le.trans (not_lt.mp hb))]
        · simp [ha, not_lt.mpr (le_inf (not_lt.mp ha) (not_lt.mp hb))]
    dom_bot := ite_eq_left_iff.mpr fun h ↦ absurd (by
      rw [unitMin_lt_iff, UnitIntervalMinQuantale.toUnitInterval_bot, coe_halfUnitMin]; norm_num) h
    dom_sup := fun a b ↦ by
      simp only [thresholdDom, sup_lt_iff]; by_cases ha : a < halfUnitMin <;>
        by_cases hb : b < halfUnitMin <;> simp [ha, hb, UnitIntervalMinQuantale.one_def] }
/-- Additive `LRMultisemigroup` on `ℤ`. -/
local instance instErrataIntLR : LRMultisemigroup ℤ :=
  { mcomp := fun x y ↦ {x + y}, leftMap := fun _ ↦ 0, rightMap := fun _ ↦ 0
    defined_imp_right_eq_left := fun _ _ _ ↦ rfl
    leftMap_mcomp_self := fun x ↦ by simp, self_mcomp_rightMap := fun x ↦ by simp
    mcomp_assoc := fun a b c ↦ by ext; simp [Hyperop.hopRight_def, Hyperop.hopLeft_def, add_assoc] }
/-- Local `LRMultisemigroup` on `ℤ`. -/
local instance instErrataIntLocalLR : LocalLRMultisemigroup ℤ :=
  { lr_local := isLRLocal_iff.mpr fun x y _ ↦ defined_iff.mpr ⟨x + y, rfl⟩ }
@[simp] private lemma int_mcomp (x y : ℤ) : Multimagma.mcomp x y = {x + y} := rfl
@[simp] private lemma int_leftMap (x : ℤ) : LRMultimagma.leftMap x = 0 := rfl
/-- Sequence `n ↦ |n| / (2(|n| + 1)) < 1/2` in `Conv ℤ UnitIntervalMinQuantale` with sup `1/2`. -/
noncomputable def intSubHalfSeq : Conv ℤ UnitIntervalMinQuantale :=
  Conv.ofFun fun n ↦ .ofUnitInterval ⟨(n.natAbs : ℝ) / (2 * ((n.natAbs : ℝ) + 1)), by positivity,
    by rw [div_le_one (by positivity)]; linarith⟩
private lemma intSubHalfSeq_lt (n : ℤ) : intSubHalfSeq n < halfUnitMin := by
  rw [unitMin_lt_iff, coe_halfUnitMin]; dsimp [intSubHalfSeq]
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
private lemma iSup_intSubHalfSeq : (⨆ n : ℤ, intSubHalfSeq n) = halfUnitMin := by
  refine le_antisymm (iSup_le fun n ↦ (intSubHalfSeq_lt n).le) (le_of_not_gt fun hlt ↦ ?_)
  let s : ℝ := ((⨆ n : ℤ, intSubHalfSeq n).toUnitInterval : ℝ)
  have hs : s < 1 / 2 := unitMin_lt_iff.mp hlt; obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - 2 * s))
  have hk' := (div_lt_iff₀ (by linarith : 0 < 1 - 2 * s)).mp
    (hk.trans_le (by linarith : (k : ℝ) ≤ (k : ℝ) + 1))
  have hgt : s < ((k : ℤ).natAbs : ℝ) / (2 * (((k : ℤ).natAbs : ℝ) + 1)) := by
    simp only [Int.natAbs_natCast]; rw [lt_div_iff₀ (by positivity)]; nlinarith
  exact not_le_of_gt hgt (unitMin_le_iff.mp (le_iSup (fun n : ℤ ↦ intSubHalfSeq n) (k : ℤ)))
/-- `thresholdDom` does not preserve arbitrary suprema on `UnitIntervalMinQuantale`. -/
theorem thresholdDom_sSup_ne :
    thresholdDom (sSup {x : UnitIntervalMinQuantale | x < halfUnitMin}) ≠
      ⨆ x ∈ {x : UnitIntervalMinQuantale | x < halfUnitMin}, thresholdDom x := by
  let S := {x : UnitIntervalMinQuantale | x < halfUnitMin}
  have hsSup : sSup S = halfUnitMin := le_antisymm (sSup_le fun _ hx ↦ hx.le)
    (iSup_intSubHalfSeq ▸ iSup_le fun n ↦ le_sSup (intSubHalfSeq_lt n))
  have h2 : (⨆ x ∈ S, thresholdDom x) ≤ halfUnitMin := iSup₂_le fun x (hx : x < halfUnitMin) ↦ by
    rw [thresholdDom, ite_eq_left_iff.mpr fun h ↦ absurd hx h]; exact hx.le
  rw [hsSup, show thresholdDom halfUnitMin = 1 by simp [thresholdDom]]; intro heq
  rw [← heq, unitMin_le_iff, UnitIntervalMinQuantale.toUnitInterval_one, coe_halfUnitMin] at h2
  norm_num at h2
/-- Over `ℤ`, lifting `thresholdDom` via `Conv.convDom` fails both locality and export. -/
theorem int_convDom_locality_and_export_counterexample :
    let Dom := Conv.convDom (LRMultimagma.leftMap (X := ℤ)) thresholdDom
    let g : Conv ℤ UnitIntervalMinQuantale := ⊤
    Dom (intSubHalfSeq * Dom g) ≠ Dom (intSubHalfSeq * g) ∧
      Dom (Dom intSubHalfSeq * g) ≠ Dom intSubHalfSeq * Dom g := by
  intro Dom g; have hDomSeq0 : Dom intSubHalfSeq 0 = halfUnitMin := by
    have hfun : ∀ x : ℤ, thresholdDom (intSubHalfSeq x) = intSubHalfSeq x := fun x ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (intSubHalfSeq_lt x) h
    simp [Dom, Conv.convDom_apply, hfun, iSup_intSubHalfSeq]
  have hMulDomG_le : intSubHalfSeq * Dom g ≤ intSubHalfSeq := fun x ↦ by
    rw [Conv.mul_apply]; refine iSup₂_le fun y z ↦ iSup_le fun hxyz ↦ ?_
    rcases eq_or_ne z 0 with rfl | hz
    · simp only [int_mcomp, add_zero, Set.mem_singleton_iff] at hxyz
      subst hxyz; rw [UnitIntervalMinQuantale.mul_def]; exact inf_le_left
    · rw [show Dom g z = ⊥ by simp [Dom, Conv.convDom_apply, hz.symm], NonUnitalPrequantale.mul_bot]
      exact bot_le
  have hHalfLeSeqG : halfUnitMin ≤ (intSubHalfSeq * g) 0 := by
    rw [← iSup_intSubHalfSeq, Conv.mul_apply]
    refine iSup_le fun y ↦ le_iSup₂_of_le y (-y) (le_iSup_of_le (by simp) ?_)
    rw [Conv.top_apply, UnitIntervalMinQuantale.mul_def, inf_top_eq]
  have hHalfLeDomSeqG : halfUnitMin ≤ (Dom intSubHalfSeq * g) 0 := by
    rw [Conv.mul_apply]; refine le_iSup₂_of_le 0 0 (le_iSup_of_le (by simp) ?_)
    rw [hDomSeq0, Conv.top_apply, UnitIntervalMinQuantale.mul_def, inf_top_eq]
  have hOneNotLeHalf : ¬(1 : UnitIntervalMinQuantale) ≤ halfUnitMin := by
    rw [unitMin_le_iff, UnitIntervalMinQuantale.toUnitInterval_one, coe_halfUnitMin]; norm_num
  refine ⟨fun heq ↦ hOneNotLeHalf ?_, fun heq ↦ hOneNotLeHalf ?_⟩
  · have htop : (1 : UnitIntervalMinQuantale) ≤ Dom (intSubHalfSeq * g) 0 := by
      rw [Conv.convDom_apply]; refine le_iSup₂_of_le 0 (int_leftMap 0) ?_
      rw [thresholdDom, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hHalfLeSeqG)]
    rw [← heq, Conv.convDom_apply] at htop; refine htop.trans (iSup₂_le fun x _ ↦ ?_)
    have hxlt := (hMulDomG_le x).trans_lt (intSubHalfSeq_lt x)
    rw [thresholdDom, ite_eq_left_iff.mpr fun h ↦ absurd hxlt h]; exact hxlt.le
  · have htop : (1 : UnitIntervalMinQuantale) ≤ Dom (Dom intSubHalfSeq * g) 0 := by
      rw [Conv.convDom_apply]; refine le_iSup₂_of_le 0 (int_leftMap 0) ?_
      rw [thresholdDom, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hHalfLeDomSeqG)]
    rw [heq, Conv.mul_apply] at htop; refine htop.trans (iSup₂_le fun y _ ↦ iSup_le fun _ ↦ ?_)
    rcases eq_or_ne y 0 with rfl | hy
    · rw [hDomSeq0, UnitIntervalMinQuantale.mul_def]; exact inf_le_left
    · rw [show Dom intSubHalfSeq y = ⊥ by simp [Dom, Conv.convDom_apply, hy.symm],
        NonUnitalPrequantale.bot_mul]; exact bot_le
end ErrataFinitaryDomain
/-! ### 2. Non-Idempotent Semiring Convolution over `Fin 3` -/
section ErrataSemiringConv
/-- Multioperation on `Fin 3` with unit `0`, `1 ⊙ 1 = {1, 2}`, and remaining products `{2}`. -/
def fin3NonPartialOp (x y : Fin 3) : Set (Fin 3) :=
  if x = 0 then {y} else if y = 0 then {x} else if x = 1 ∧ y = 1 then {1, 2} else {2}
/-- Non-partial `LRMultisemigroup` on `Fin 3`. -/
local instance instErrataFin3LR : LRMultisemigroup (Fin 3) :=
  { mcomp := fin3NonPartialOp, leftMap := fun _ ↦ 0, rightMap := fun _ ↦ 0
    defined_imp_right_eq_left := fun _ _ _ ↦ rfl
    self_mcomp_rightMap := fun x ↦ by fin_cases x <;> rfl
    leftMap_mcomp_self := fun x ↦ by simp [fin3NonPartialOp]
    mcomp_assoc := fun a b c ↦ by
      ext z; simp only [Hyperop.mem_hopRight_iff, Hyperop.mem_hopLeft_iff, fin3NonPartialOp]
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases z <;> simp }
@[simp] private lemma fin3_mcomp (x y : Fin 3) : Multimagma.mcomp x y = fin3NonPartialOp x y := rfl
/-- Local `LRMultisemigroup` on `Fin 3`. -/
local instance instErrataFin3LocalLR : LocalLRMultisemigroup (Fin 3) :=
  { lr_local := isLRLocal_iff.mpr fun x y _ ↦ defined_iff.mpr
      ⟨if x = 0 then y else if y = 0 then x else 2, by
        fin_cases x <;> fin_cases y <;> simp [fin3NonPartialOp]⟩ }
/-- Commutativity and finite decomposability of `Fin 3` under `fin3NonPartialOp`. -/
theorem fin3NonPartial_comm_and_finitelyDecomposable :
    Hyperop.IsComm (Multimagma.mcomp (X := Fin 3)) ∧ IsFinitelyDecomposable (Fin 3) := by
  refine ⟨fun a b ↦ ?_, isFinitelyDecomposable_iff.mpr fun _ ↦ Set.toFinite _⟩
  ext z; fin_cases a <;> fin_cases b <;> fin_cases z <;> simp [fin3NonPartialOp]
/-- Over `Fin 3` and `ℕ`, `FinConv.finMul` is non-associative at `(δ₁, δ₁, δ₂)` and `2`. -/
theorem fin3_finMul_not_assoc :
    let hfd := fin3NonPartial_comm_and_finitelyDecomposable.2
    let f : FinConv (Fin 3) ℕ := .ofFun fun x ↦ if x = 1 then 1 else 0
    let g : FinConv (Fin 3) ℕ := .ofFun fun x ↦ if x = 1 then 1 else 0
    let h : FinConv (Fin 3) ℕ := .ofFun fun x ↦ if x = 2 then 1 else 0
    FinConv.finMul hfd (FinConv.finMul hfd f g) h 2 = 2 ∧
      FinConv.finMul hfd f (FinConv.finMul hfd g h) 2 = 1 ∧
      FinConv.finMul hfd (FinConv.finMul hfd f g) h ≠
        FinConv.finMul hfd f (FinConv.finMul hfd g h) := by
  intro hfd f g h
  have hdec : ∀ x : Fin 3, decompFinset hfd x = Finset.univ.filter fun p : Fin 3 × Fin 3 ↦
      if p.1 = 0 then x = p.2 else if p.2 = 0 then x = p.1
      else if p.1 = 1 ∧ p.2 = 1 then x = 1 ∨ x = 2 else x = 2 := fun x ↦ by
    ext ⟨a, b⟩; simp only [mem_decompFinset_iff, Finset.mem_filter, Finset.mem_univ, true_and,
      fin3_mcomp, fin3NonPartialOp]; split_ifs <;> simp
  exact ⟨by simp only [FinConv.finMul_apply, hdec, f, g, h]; decide,
    by simp only [FinConv.finMul_apply, hdec, f, g, h]; decide, fun heq ↦ by
      have h2 := congrArg (fun k : FinConv (Fin 3) ℕ ↦ k 2) heq
      simp only [FinConv.finMul_apply, hdec, f, g, h] at h2; revert h2; decide⟩
end ErrataSemiringConv
/-! ### 3. Infinite $\ell r$-Fibres in Finitely Decomposable `ℕ` and `FinCofinSet` -/
section ErrataModalSemiring
/-- Additive `LRMultisemigroup` on `ℕ`. -/
local instance instErrataNatLR : LRMultisemigroup ℕ :=
  { mcomp := fun n m ↦ {n + m}, leftMap := fun _ ↦ 0, rightMap := fun _ ↦ 0
    defined_imp_right_eq_left := fun _ _ _ ↦ rfl
    leftMap_mcomp_self := fun n ↦ by simp, self_mcomp_rightMap := fun n ↦ by simp
    mcomp_assoc := fun a b c ↦ by ext; simp [Hyperop.hopRight_def, Hyperop.hopLeft_def, add_assoc] }
/-- Local `LRMultisemigroup` on `ℕ`. -/
local instance instErrataNatLocalLR : LocalLRMultisemigroup ℕ :=
  { lr_local := isLRLocal_iff.mpr fun n m _ ↦ defined_iff.mpr ⟨n + m, rfl⟩ }
@[simp] private lemma nat_mcomp (n m : ℕ) : Multimagma.mcomp n m = {n + m} := rfl
@[simp] private lemma nat_leftMap (n : ℕ) : LRMultimagma.leftMap n = 0 := rfl
/-- `(ℕ, +)` is finitely decomposable. -/
theorem nat_isFinitelyDecomposable : IsFinitelyDecomposable ℕ := by
  rw [isFinitelyDecomposable_iff]; intro x
  refine ((Finset.Iic x ×ˢ Finset.Iic x).finite_toSet).subset fun ⟨a, b⟩ hab ↦ ?_
  simp only [Set.mem_ofPred_eq, nat_mcomp, Set.mem_singleton_iff] at hab
  simp only [Finset.coe_product, Finset.coe_Iic, Set.mem_prod, Set.mem_Iic]; omega
/-- `(ℕ, +)` does not have finite $\ell r$-fibres because `{y : ℕ | ℓ(y) = 0} = Set.univ`. -/
theorem nat_not_hasFiniteLRFibres : ¬HasFiniteLRFibres ℕ := fun h ↦
  Set.infinite_univ ((show {y : ℕ | LRMultimagma.leftMap y = 0} = Set.univ by ext; simp) ▸
    (hasFiniteLRFibres_iff.mp h).1 0)
/-- Finite-or-cofinite subsets `{A : Set ℕ | A.Finite ∨ Aᶜ.Finite}` of `ℕ`. -/
@[ext] structure FinCofinSet where
  /-- Underlying subset of `ℕ`. -/ val : Set ℕ
  /-- Witness that `val` is finite or cofinite. -/ property : val.Finite ∨ valᶜ.Finite
namespace FinCofinSet
/-- Empty set `0` in `FinCofinSet`. -/
instance instZero : Zero FinCofinSet := ⟨⟨∅, .inl Set.finite_empty⟩⟩
/-- Full set `1 = Set.univ` in `FinCofinSet`. -/
instance instOne : One FinCofinSet := ⟨⟨Set.univ, .inr (by simp)⟩⟩
/-- Set union `+` on `FinCofinSet`. -/
instance instAdd : Add FinCofinSet := ⟨fun A B ↦ ⟨A.val ∪ B.val, A.property.elim
  (fun hA ↦ B.property.elim (.inl ∘ hA.union) fun hB ↦
    .inr (hB.subset (Set.compl_union _ _ ▸ Set.inter_subset_right)))
  fun hA ↦ .inr (hA.subset (Set.compl_union _ _ ▸ Set.inter_subset_left))⟩⟩
/-- Set intersection `*` on `FinCofinSet`. -/
instance instMul : Mul FinCofinSet := ⟨fun A B ↦ ⟨A.val ∩ B.val, A.property.elim
  (fun hA ↦ .inl (hA.subset Set.inter_subset_left)) fun hA ↦ B.property.elim
    (fun hB ↦ .inl (hB.subset Set.inter_subset_right))
    fun hB ↦ .inr (Set.compl_inter _ _ ▸ hA.union hB)⟩⟩
/-- Natural scalar action on `FinCofinSet` consistent with union idempotence. -/
instance instSMulNat : SMul ℕ FinCofinSet := ⟨fun n A ↦ if n = 0 then 0 else A⟩
@[simp] lemma val_zero : (0 : FinCofinSet).val = ∅ := by rfl
@[simp] lemma val_one : (1 : FinCofinSet).val = Set.univ := by rfl
@[simp] lemma val_add (A B : FinCofinSet) : (A + B).val = A.val ∪ B.val := by rfl
@[simp] lemma val_mul (A B : FinCofinSet) : (A * B).val = A.val ∩ B.val := by rfl
/-- Boolean modal semiring structure on `FinCofinSet` with `+ = ∪`, `* = ∩`, `dom = cod = id`. -/
instance instModalSemiring : ModalSemiring FinCofinSet :=
  { add_assoc := fun _ _ _ ↦ FinCofinSet.ext (Set.union_assoc _ _ _)
    zero_add := fun _ ↦ FinCofinSet.ext (by simp), add_zero := fun _ ↦ FinCofinSet.ext (by simp)
    add_comm := fun _ _ ↦ FinCofinSet.ext (Set.union_comm _ _)
    nsmul := (· • ·), nsmul_zero := fun _ ↦ rfl, dom := id, cod := id
    nsmul_succ := fun n _ ↦ by
      cases n <;> exact FinCofinSet.ext (by ext; simp [HSMul.hSMul, SMul.smul])
    mul_assoc := fun _ _ _ ↦ FinCofinSet.ext (Set.inter_assoc _ _ _)
    one_mul := fun _ ↦ FinCofinSet.ext (by simp), mul_one := fun _ ↦ FinCofinSet.ext (by simp)
    zero_mul := fun _ ↦ FinCofinSet.ext (by simp), mul_zero := fun _ ↦ FinCofinSet.ext (by simp)
    left_distrib := fun _ _ _ ↦ FinCofinSet.ext (Set.inter_union_distrib_left _ _ _)
    right_distrib := fun _ _ _ ↦ FinCofinSet.ext (Set.union_inter_distrib_right _ _ _)
    dom_mul_dom := fun _ _ ↦ rfl, dom_zero := rfl, dom_add := fun _ _ ↦ rfl, dom_cod := fun _ ↦ rfl
    cod_cod_mul := fun _ _ ↦ rfl, cod_zero := rfl, cod_add := fun _ _ ↦ rfl, cod_dom := fun _ ↦ rfl
    add_dom_mul := fun _ ↦ (by ext; simp), dom_add_one := fun _ ↦ (by ext; simp)
    add_mul_cod := fun _ ↦ (by ext; simp), cod_add_one := fun _ ↦ (by ext; simp) }
end FinCofinSet
private lemma mem_sum_finCofinSet {ι : Type*} (s : Finset ι) (h : ι → FinCofinSet) (k : ℕ) :
    k ∈ (∑ i ∈ s, h i).val ↔ ∃ i ∈ s, k ∈ (h i).val := by
  classical induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]
/-- `(FinConv ℕ FinCofinSet, +, finMul, 0, finOne)` admits no `DomainSemiring` operator `Dom`. -/
theorem finConv_nat_finCofinSet_no_domainSemiring :
    ¬∃ Dom : FinConv ℕ FinCofinSet → FinConv ℕ FinCofinSet,
      (∀ f, f + FinConv.finMul nat_isFinitelyDecomposable (Dom f) f =
        FinConv.finMul nat_isFinitelyDecomposable (Dom f) f) ∧
      (∀ f g, Dom (FinConv.finMul nat_isFinitelyDecomposable f (Dom g)) =
        Dom (FinConv.finMul nat_isFinitelyDecomposable f g)) ∧
      (∀ f, Dom f + FinConv.finOne = FinConv.finOne) ∧
      Dom 0 = 0 ∧ (∀ f g, Dom (f + g) = Dom f + Dom g) := by
  rintro ⟨Dom, habs, hloc, hsub, hzero, -⟩
  have hDomPos : ∀ (g : FinConv ℕ FinCofinSet) (n : ℕ), n ≠ 0 → (Dom g n).val = ∅ := fun g n hn ↦ by
    have h1 := congrArg (fun k : FinConv ℕ FinCofinSet ↦ (k n).val) (hsub g)
    have hOneN : (FinConv.finOne : FinConv ℕ FinCofinSet) n = 0 := by simp [hn.symm]
    rwa [FinConv.add_apply, hOneN, FinCofinSet.val_add, FinCofinSet.val_zero, Set.union_empty] at h1
  let f : FinConv ℕ FinCofinSet := .ofFun fun m ↦ ⟨{2 * m}, .inl (Set.finite_singleton _)⟩
  have heven : ∀ m : ℕ, 2 * m ∈ (Dom f 0).val := fun m ↦ by
    have hm := congrArg (fun k : FinConv ℕ FinCofinSet ↦ (k m).val) (habs f)
    have hmem : 2 * m ∈ ((f + FinConv.finMul nat_isFinitelyDecomposable (Dom f) f) m).val := by
      simp [f]
    rw [hm, FinConv.finMul_apply, mem_sum_finCofinSet] at hmem
    rcases hmem with ⟨⟨a, _⟩, _, ha⟩; rw [FinCofinSet.val_mul] at ha
    rcases eq_or_ne a 0 with rfl | ha0; · exact ha.1
    · rw [hDomPos f a ha0] at ha; exact False.elim ha.1
  have hodd : ∀ m : ℕ, 2 * m + 1 ∈ ((Dom f 0).val)ᶜ := fun m hmem ↦ by
    let v : FinConv ℕ FinCofinSet :=
      .ofFun fun n ↦ if n = 0 then ⟨{2 * m + 1}, .inl (Set.finite_singleton _)⟩ else 0
    have hvMulF : FinConv.finMul nat_isFinitelyDecomposable v f = 0 :=
      FinConv.ext (funext fun n ↦ FinCofinSet.ext (by
        ext k; simp only [FinConv.finMul_apply, mem_sum_finCofinSet, mem_decompFinset_iff,
          nat_mcomp, Set.mem_singleton_iff, FinCofinSet.val_mul, Set.mem_inter_iff,
          FinConv.zero_apply, FinCofinSet.val_zero, Set.mem_empty_iff_false, iff_false, not_exists,
          not_and]
        rintro ⟨a, b⟩ _ hkv hkf; rcases eq_or_ne a 0 with rfl | ha0
        · simp only [v, ↓reduceIte, Set.mem_singleton_iff] at hkv
          simp only [f, Set.mem_singleton_iff] at hkf; omega
        · simp [v, ha0] at hkv))
    let w := FinConv.finMul nat_isFinitelyDecomposable v (Dom f)
    have hDomW : Dom w = 0 := by rw [hloc v f, hvMulF, hzero]
    have hMulZero : FinConv.finMul nat_isFinitelyDecomposable (0 : FinConv ℕ FinCofinSet) w = 0 :=
      FinConv.ext (funext fun _ ↦ FinCofinSet.ext (by ext; simp [FinConv.finMul_apply]))
    have hw0 : w = 0 := by have hw := habs w; rwa [hDomW, hMulZero, add_zero] at hw
    have hmemW : 2 * m + 1 ∈ (w 0).val := by
      rw [FinConv.finMul_apply, mem_sum_finCofinSet]; exact ⟨(0, 0), by simp, by simp [v, hmem]⟩
    rw [hw0] at hmemW; exact hmemW
  rcases (Dom f 0).property with hfin | hcofin
  · exact hfin.not_infinite (Set.infinite_coe_iff.mp (Infinite.of_injective
      (fun m : ℕ ↦ (⟨2 * m, heven m⟩ : ↥(Dom f 0).val))
      fun a b h ↦ by have := congrArg Subtype.val h; dsimp at this; omega))
  · exact hcofin.not_infinite (Set.infinite_coe_iff.mp (Infinite.of_injective
      (fun m : ℕ ↦ (⟨2 * m + 1, hodd m⟩ : ↥((Dom f 0).val)ᶜ))
      fun a b h ↦ by have := congrArg Subtype.val h; dsimp at this; omega))
end ErrataModalSemiring
/-! ### 4. Unital Convolution over Non-Associative `ThreeUnitMagma` -/
section ErrataUnitCorrespondence
/-- Three-element multimagma `{e, e', a}` with two distinct units `e` and `e'`. -/
inductive ThreeUnitMagma
  /-- First unit `e`. -/ | e /-- Second unit `e'`. -/ | e' /-- Non-unit element `a`. -/ | a
  deriving DecidableEq
/-- `ThreeUnitMagma` is non-empty, matching the standing assumption of `chantale.tex`. -/
instance : Nonempty ThreeUnitMagma := ⟨.e⟩
/-- Composition table of `ThreeUnitMagma`. -/
def threeUnitOp : ThreeUnitMagma → ThreeUnitMagma → Set ThreeUnitMagma
  | .e, .e => {.e} | .e', .e' => {.e'}
  | .e, .a | .e', .a | .a, .e' | .a, .a => {.a} | _, _ => ∅
/-- `ThreeUnitMagma` is a unital multimagma with unit set `{e, e'}`. -/
instance instUnitalMultimagmaThreeUnitMagma : UnitalMultimagma ThreeUnitMagma :=
  { mcomp := threeUnitOp, units := {.e, .e'}
    units_mcompLeft := fun x ↦ by
      ext z; cases x <;> cases z <;> simp [mcompRight_def, Hyperop.hopRight_def, threeUnitOp]
    mcompLeft_units := fun x ↦ by
      ext z; cases x <;> cases z <;> simp [mcompLeft_def, Hyperop.hopLeft_def, threeUnitOp] }
@[simp] private lemma threeUnit_units :
    UnitalMultimagma.units (X := ThreeUnitMagma) = {.e, .e'} := rfl
/-- `Conv.idSet {e, e'}` is a two-sided identity on `Conv ThreeUnitMagma BoolQuantale`. -/
theorem threeUnitMagma_conv_has_id :
    (1 : BoolQuantale) ≠ ⊥ ∧ ∀ f : Conv ThreeUnitMagma BoolQuantale,
      Conv.idSet {ThreeUnitMagma.e, ThreeUnitMagma.e'} * f = f ∧
        f * Conv.idSet {ThreeUnitMagma.e, ThreeUnitMagma.e'} = f := by
  refine ⟨BoolQuantale.one_ne_bot, fun f ↦ ⟨Conv.ext (funext fun x ↦
    boolQuantale_eq_iff_top.mpr ?_), Conv.ext (funext fun x ↦ boolQuantale_eq_iff_top.mpr ?_)⟩⟩
  · simp only [Conv.mul_apply, Conv.idSet_apply, BoolQuantale.mul_def, iSup_eq_top_boolQ,
      inf_eq_top_iff, propVal_eq_top_boolQ, exists_prop]
    refine ⟨fun ⟨y, z, hxyz, hy, hfz⟩ ↦ ?_, fun hfx ↦ ?_⟩
    · have hx := mem_mcompRight_iff.mpr ⟨y, threeUnit_units.symm ▸ hy, hxyz⟩
      rw [UnitalMultimagma.units_mcompLeft z, Set.mem_singleton_iff] at hx; exact hx ▸ hfz
    · have hx : x ∈ mcompRight UnitalMultimagma.units x := by
        rw [UnitalMultimagma.units_mcompLeft]; rfl
      rcases mem_mcompRight_iff.mp hx with ⟨u, hu, h⟩; exact ⟨u, x, h, threeUnit_units ▸ hu, hfx⟩
  · simp only [Conv.mul_apply, Conv.idSet_apply, BoolQuantale.mul_def, iSup_eq_top_boolQ,
      inf_eq_top_iff, propVal_eq_top_boolQ, exists_prop]
    refine ⟨fun ⟨y, z, hxyz, hfy, hz⟩ ↦ ?_, fun hfx ↦ ?_⟩
    · have hx := mem_mcompLeft_iff.mpr ⟨z, threeUnit_units.symm ▸ hz, hxyz⟩
      rw [UnitalMultimagma.mcompLeft_units y, Set.mem_singleton_iff] at hx; exact hx ▸ hfy
    · have hx : x ∈ mcompLeft x UnitalMultimagma.units := by
        rw [UnitalMultimagma.mcompLeft_units]; rfl
      rcases mem_mcompLeft_iff.mp hx with ⟨u, hu, h⟩; exact ⟨x, u, h, hfx, threeUnit_units ▸ hu⟩
/-- `ThreeUnitMagma` admits no `LRMultimagma` expansion compatible with `threeUnitOp`. -/
theorem threeUnitMagma_no_lrMultimagma :
    ¬∃ inst : LRMultimagma ThreeUnitMagma,
      inst.toMultimagma = instUnitalMultimagmaThreeUnitMagma.toMultimagma := by
  rintro ⟨inst, hcompat⟩
  have hmcomp : @Multimagma.mcomp _ inst.toMultimagma = threeUnitOp := by rw [hcompat]; rfl
  have hre : inst.rightMap .e = .e := by
    have h : (@Multimagma.mcomp _ inst.toMultimagma) .e (inst.rightMap .e) = {.e} :=
      inst.self_mcomp_rightMap .e
    rw [hmcomp] at h; cases hr : inst.rightMap .e <;> simp [threeUnitOp, hr] at h; rfl
  have hre' : inst.rightMap .e' = .e' := by
    have h : (@Multimagma.mcomp _ inst.toMultimagma) .e' (inst.rightMap .e') = {.e'} :=
      inst.self_mcomp_rightMap .e'
    rw [hmcomp] at h; cases hr : inst.rightMap .e' <;> simp [threeUnitOp, hr] at h; rfl
  have hdef1 : @Defined _ inst.toMultimagma .e .a := by rw [defined_iff, hmcomp]; exact ⟨.a, rfl⟩
  have hdef2 : @Defined _ inst.toMultimagma .e' .a := by rw [defined_iff, hmcomp]; exact ⟨.a, rfl⟩
  exact ThreeUnitMagma.noConfusion ((hre ▸ inst.defined_imp_right_eq_left hdef1).trans
    (hre' ▸ inst.defined_imp_right_eq_left hdef2).symm)
end ErrataUnitCorrespondence
/-! ### 5. Missing `dom ⊥ = ⊥` and Non-Idempotent `ℓ` in Auxiliary Delta Identities -/
section ErrataAuxDelta
/-- Left-zero multimagma on `Bool`. -/
local instance instErrataBoolLeftZero : Multimagma Bool := ⟨fun b₁ _ ↦ {b₁}⟩
@[simp] private lemma bool_leftZero_mcomp (b₁ b₂ : Bool) : Multimagma.mcomp b₁ b₂ = {b₁} := rfl
/-- Without `dom ⊥ = ⊥` (`dom _ = 1`), the first auxiliary delta identity fails on `Bool`. -/
theorem aux_lemma_part1_fails_without_dom_bot :
    let dom : BoolQuantale → BoolQuantale := fun _ ↦ 1
    dom ⊥ ≠ ⊥ ∧ Conv.convDom id dom (Conv.sdelta true (1 : BoolQuantale)) * Conv.sdelta true 1 ≠
      ⨆ y : Bool, Conv.sdelta y
        (dom 1 * 1 * Conv.propVal BoolQuantale (y ∈ Multimagma.mcomp (id true) true)) := by
  intro dom; refine ⟨BoolQuantale.one_ne_bot, fun heq ↦ ?_⟩
  have hf := boolQuantale_eq_iff_top.mp (congrArg (fun k : Conv Bool BoolQuantale ↦ k false) heq)
  have hlhs : ((Conv.convDom id dom (Conv.sdelta true (1 : BoolQuantale)) *
      Conv.sdelta true (1 : BoolQuantale)) : Conv Bool BoolQuantale) false = ⊤ := by
    simp only [Conv.mul_apply, Conv.convDom_apply, BoolQuantale.mul_def, iSup_eq_top_boolQ,
      inf_eq_top_iff, exists_prop]
    exact ⟨false, true, by simp, ⟨false, rfl, BoolQuantale.one_def⟩,
      by rw [Conv.sdelta_apply_self, BoolQuantale.one_def]⟩
  have hrhs : ¬(⨆ y : Bool, Conv.sdelta y
      (dom 1 * 1 * Conv.propVal BoolQuantale (y ∈ Multimagma.mcomp (id true) true))) false = ⊤ := by
    rw [Conv.iSup_apply, iSup_eq_top_boolQ]; rintro ⟨false | true, hy⟩
    · simp [BoolQuantale.top_ne_bot.symm] at hy
    · simp [Conv.sdelta_apply_of_ne Bool.false_ne_true, BoolQuantale.top_ne_bot.symm] at hy
  exact hrhs (hf.mp hlhs)
/-- For `dom = id` and non-idempotent `ℓ = Bool.not`, the fifth auxiliary delta identity fails. -/
theorem aux_lemma_part5_fails_for_non_idempotent_leftMap :
    ModalPrequantale.dom (⊥ : BoolQuantale) = ⊥ ∧ (Bool.not ∘ Bool.not) ≠ Bool.not ∧
      Conv.convDom Bool.not ModalPrequantale.dom
          (Conv.sdelta true (1 : BoolQuantale) * Conv.sdelta true 1) ≠
        ⨆ z : Bool, Conv.ofFun fun w ↦ ModalPrequantale.dom ((1 : BoolQuantale) * 1) *
          Conv.propVal BoolQuantale (z ∈ Bool.not '' Multimagma.mcomp true true) *
          Conv.delta (Bool.not z) w := by
  refine ⟨rfl, fun h ↦ Bool.false_ne_true.symm (congrFun h true), fun heq ↦ ?_⟩
  have hf := boolQuantale_eq_iff_top.mp (congrArg (fun k : Conv Bool BoolQuantale ↦ k false) heq)
  have hlhs : Conv.convDom Bool.not ModalPrequantale.dom
      (Conv.sdelta true (1 : BoolQuantale) * Conv.sdelta true 1) false = ⊤ := by
    simp only [Conv.convDom_apply, BoolQuantale.dom_apply, Conv.mul_apply, BoolQuantale.mul_def,
      iSup_eq_top_boolQ, inf_eq_top_iff, exists_prop]
    exact ⟨true, rfl, true, true, by simp, by rw [Conv.sdelta_apply_self, BoolQuantale.one_def],
      by rw [Conv.sdelta_apply_self, BoolQuantale.one_def]⟩
  have hrhs : ¬(⨆ z : Bool, Conv.ofFun fun w ↦ ModalPrequantale.dom ((1 : BoolQuantale) * 1) *
      Conv.propVal BoolQuantale (z ∈ Bool.not '' Multimagma.mcomp true true) *
      Conv.delta (Bool.not z) w) false = ⊤ := by
    rw [Conv.iSup_apply, iSup_eq_top_boolQ]
    rintro ⟨false | true, hz⟩ <;> simp [Conv.delta_apply, BoolQuantale.top_ne_bot.symm] at hz
  exact hrhs (hf.mp hlhs)
end ErrataAuxDelta
/-! ### 6. Word Shuffle vs. Concatenation and the Fifth Eckmann–Hilton Inequality -/
section ErrataInterchange
/-- Inductive shuffle relation `w ∈ u ⊙₁ v` on words over `α`. -/
inductive IsShuffle {α : Type*} : List α → List α → List α → Prop
  /-- Empty words shuffle to `[]`. -/ | nil : IsShuffle [] [] []
  /-- Left step. -/ | left (a : α) {u v w} : IsShuffle u v w → IsShuffle (a :: u) v (a :: w)
  /-- Right step. -/ | right (b : α) {u v w} : IsShuffle u v w → IsShuffle u (b :: v) (b :: w)
private lemma isShuffle_symm {α : Type*} {u v w : List α} (h : IsShuffle u v w) :
    IsShuffle v u w := by induction h with
  | nil => exact .nil | left a _ ih => exact .right a ih | right b _ ih => exact .left b ih
private lemma isShuffle_nil_left {α : Type*} {v w : List α} : IsShuffle [] v w ↔ w = v := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · induction v generalizing w with
    | nil => cases h; rfl
    | cons b v ih => cases h with | right _ h' => exact congrArg (b :: ·) (ih h')
  · rintro rfl; induction w with | nil => exact .nil | cons b _ ih => exact .right b ih
private lemma isShuffle_nil_right {α : Type*} {u w : List α} : IsShuffle u [] w ↔ w = u :=
  ⟨fun h ↦ isShuffle_nil_left.mp (isShuffle_symm h),
    fun h ↦ isShuffle_symm (isShuffle_nil_left.mpr h)⟩
private lemma isShuffle_assoc_mp {α : Type*} {u v w uv z : List α} (h₁ : IsShuffle u v uv)
    (h₂ : IsShuffle uv w z) : ∃ vw, IsShuffle v w vw ∧ IsShuffle u vw z := by
  induction h₂ generalizing u v with
  | nil => cases h₁; exact ⟨[], .nil, .nil⟩
  | left c _ ih =>
    cases h₁ with
    | left _ h₁' => rcases ih h₁' with ⟨vw, hvw, huvw⟩; exact ⟨vw, hvw, .left c huvw⟩
    | right _ h₁' => rcases ih h₁' with ⟨vw, hvw, huvw⟩; exact ⟨c :: vw, .left c hvw, .right c huvw⟩
  | right c _ ih => rcases ih h₁ with ⟨vw, hvw, huvw⟩; exact ⟨c :: vw, .right c hvw, .right c huvw⟩
private lemma isShuffle_append {α : Type*} {u₁ v₁ w₁ u₂ v₂ w₂ : List α}
    (h₁ : IsShuffle u₁ v₁ w₁) (h₂ : IsShuffle u₂ v₂ w₂) :
    IsShuffle (u₁ ++ u₂) (v₁ ++ v₂) (w₁ ++ w₂) := by induction h₁ with
  | nil => exact h₂ | left a _ ih => exact .left a ih | right b _ ih => exact .right b ih
/-- Language concatenation `W ·₀ X` on `PowQuantale (List Bool)`. -/
def concatPowMul (W X : PowQuantale (List Bool)) : PowQuantale (List Bool) :=
  .ofSet (Hyperop.hopSet (fun u v ↦ {u ++ v}) W.toSet X.toSet)
/-- Language shuffle `W ·₁ X` on `PowQuantale (List Bool)`. -/
def shufflePowMul (W X : PowQuantale (List Bool)) : PowQuantale (List Bool) :=
  .ofSet (Hyperop.hopSet (fun u v ↦ {w | IsShuffle u v w}) W.toSet X.toSet)
/-- Shared unit `{[]}` of concatenation and shuffle on `PowQuantale (List Bool)`. -/
def emptyWordPowOne : PowQuantale (List Bool) := .ofSet {[]}
@[instance_reducible] private def unitalQuantaleOfHop {X : Type*} (hop : X → X → Set X) (e : X)
    (hassoc : Hyperop.IsAssoc hop) (hl : ∀ x, hop e x = {x}) (hr : ∀ x, hop x e = {x}) :
    UnitalQuantale (PowQuantale X) :=
  { mul := fun A B ↦ .ofSet (Hyperop.hopSet hop A.toSet B.toSet), one := .ofSet {e}
    mul_assoc := fun A B C ↦ PowQuantale.ext (hassoc.hopSet_assoc A.toSet B.toSet C.toSet)
    one_mul := fun A ↦ PowQuantale.ext (by
      ext x; change x ∈ Hyperop.hopSet hop {e} A.toSet ↔ x ∈ A.toSet; simp [hl])
    mul_one := fun A ↦ PowQuantale.ext (by
      ext x; change x ∈ Hyperop.hopSet hop A.toSet {e} ↔ x ∈ A.toSet; simp [hr])
    mul_sSup_distrib := fun A S ↦ PowQuantale.ext (by
      ext x; change x ∈ Hyperop.hopSet hop A.toSet (sSup S).toSet ↔
        x ∈ (⨆ B ∈ S, PowQuantale.ofSet (Hyperop.hopSet hop A.toSet B.toSet)).toSet
      simp only [PowQuantale.toSet_sSup, PowQuantale.toSet_iSup, Hyperop.mem_hopSet_iff,
        Set.mem_iUnion, exists_prop]; tauto)
    sSup_mul_distrib := fun S B ↦ PowQuantale.ext (by
      ext x; change x ∈ Hyperop.hopSet hop (sSup S).toSet B.toSet ↔
        x ∈ (⨆ A ∈ S, PowQuantale.ofSet (Hyperop.hopSet hop A.toSet B.toSet)).toSet
      simp only [PowQuantale.toSet_sSup, PowQuantale.toSet_iSup, Hyperop.mem_hopSet_iff,
        Set.mem_iUnion, exists_prop]; tauto) }
/-- Concatenation and shuffle form unital quantales on `List Bool` languages with interchange. -/
theorem word_weak_interchange :
    (∃ (q₀ q₁ : UnitalQuantale (PowQuantale (List Bool))),
      q₀.mul = concatPowMul ∧ q₁.mul = shufflePowMul ∧
      q₀.one = emptyWordPowOne ∧ q₁.one = emptyWordPowOne) ∧
      ∀ W X Y Z : PowQuantale (List Bool),
        concatPowMul (shufflePowMul W X) (shufflePowMul Y Z) ≤
          shufflePowMul (concatPowMul W Y) (concatPowMul X Z) := by
  refine ⟨⟨unitalQuantaleOfHop (fun u v ↦ {u ++ v}) []
      (fun a b c ↦ by ext z; simp [Hyperop.hopRight_def, Hyperop.hopLeft_def, List.append_assoc])
      (fun x ↦ by simp) (fun x ↦ by simp),
    unitalQuantaleOfHop (fun u v ↦ {w | IsShuffle u v w}) []
      (fun a b c ↦ by
        ext z; simp only [Hyperop.mem_hopRight_iff, Hyperop.mem_hopLeft_iff, Set.mem_ofPred_eq]
        refine ⟨fun ⟨uv, h₁, h₂⟩ ↦ isShuffle_assoc_mp h₁ h₂, fun ⟨vw, h₁, h₂⟩ ↦ ?_⟩
        rcases isShuffle_assoc_mp (isShuffle_symm h₁) (isShuffle_symm h₂) with ⟨uv, huv₁, huv₂⟩
        exact ⟨uv, isShuffle_symm huv₁, isShuffle_symm huv₂⟩)
      (fun x ↦ by ext z; exact isShuffle_nil_left) (fun x ↦ by ext z; exact isShuffle_nil_right),
    rfl, rfl, rfl, rfl⟩, fun W X Y Z z hz ↦ ?_⟩
  simp only [concatPowMul, shufflePowMul, Hyperop.mem_hopSet_iff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq] at hz ⊢
  rcases hz with ⟨w₁, ⟨u₁, hu₁, v₁, hv₁, hs₁⟩, w₂, ⟨u₂, hu₂, v₂, hv₂, hs₂⟩, rfl⟩
  exact ⟨u₁ ++ u₂, ⟨u₁, hu₁, u₂, hu₂, rfl⟩, v₁ ++ v₂, ⟨v₁, hv₁, v₂, hv₂, rfl⟩,
    isShuffle_append hs₁ hs₂⟩
/-- Refutation of `α ·₀ (β ·₁ γ) ≤ β ·₀ (α ·₁ γ)` on `PowQuantale (List Bool)`. -/
theorem fifth_eckmann_hilton_counterexample :
    let α : PowQuantale (List Bool) := .ofSet {[true]}
    let β : PowQuantale (List Bool) := .ofSet {[false]}
    let γ : PowQuantale (List Bool) := emptyWordPowOne
    ¬(concatPowMul α (shufflePowMul β γ) ≤ concatPowMul β (shufflePowMul α γ)) := by
  intro α β γ hle; have hmem : [true, false] ∈ (concatPowMul α (shufflePowMul β γ)).toSet := by
    simp only [concatPowMul, shufflePowMul, α, β, γ, emptyWordPowOne, Hyperop.mem_hopSet_iff,
      Set.mem_singleton_iff, Set.mem_ofPred_eq]
    exact ⟨[true], rfl, [false], ⟨[false], rfl, [], rfl, isShuffle_nil_right.mpr rfl⟩, rfl⟩
  have hmem' := PowQuantale.le_iff.mp hle hmem
  simp only [concatPowMul, shufflePowMul, α, β, γ, emptyWordPowOne, Hyperop.mem_hopSet_iff,
    Set.mem_singleton_iff, Set.mem_ofPred_eq] at hmem'
  rcases hmem' with ⟨_, rfl, _, ⟨_, rfl, _, rfl, _⟩, heq⟩; cases heq
end ErrataInterchange
/-! ### 7. Boolean Box Conjugation and Convolution Backward Box over `Bool × Bool` -/
section ErrataModalBoxes
private lemma pair_mcomp_iff {p q r : Bool × Bool} :
    r ∈ Multimagma.mcomp p q ↔ p.2 = q.1 ∧ r = (p.1, q.2) := Iff.rfl
@[simp] private lemma pair_leftMap (p : Bool × Bool) : LRMultimagma.leftMap p = (p.1, p.1) := rfl
@[simp] private lemma pair_rightMap (p : Bool × Bool) : LRMultimagma.rightMap p = (p.2, p.2) := rfl
private lemma pext {A B : PowQuantale (Bool × Bool)}
    (h : ∀ u v, (u, v) ∈ A.toSet ↔ (u, v) ∈ B.toSet) : A = B :=
  PowQuantale.ext (Set.ext fun ⟨u, v⟩ ↦ h u v)
private lemma mp_mul (A B : PowQuantale (Bool × Bool)) (u v : Bool) :
    (u, v) ∈ (A * B).toSet ↔ ∃ b : Bool, (u, b) ∈ A.toSet ∧ (b, v) ∈ B.toSet := by
  rw [PowQuantale.toSet_mul, mem_pairGroupoid_mcompSet_iff]
private lemma mp_dom (A : PowQuantale (Bool × Bool)) (u v : Bool) :
    (u, v) ∈ (PowQuantale.powDom A).toSet ↔ u = v ∧ ∃ b : Bool, (u, b) ∈ A.toSet := by
  rw [PowQuantale.toSet_powDom, mem_pairGroupoid_leftImage_iff]
private lemma mp_cod (A : PowQuantale (Bool × Bool)) (u v : Bool) :
    (u, v) ∈ (PowQuantale.powCod A).toSet ↔ u = v ∧ ∃ a : Bool, (a, u) ∈ A.toSet := by
  rw [PowQuantale.toSet_powCod, mem_pairGroupoid_rightImage_iff]
private lemma mp_one (u v : Bool) : (u, v) ∈ (1 : PowQuantale (Bool × Bool)).toSet ↔ u = v := by
  simp [PowQuantale.toSet_one, mem_leftUnits_iff, Prod.ext_iff]
/-- Refutation of `ρ ⊔ |α] σ = 1 ↔ [α| σ ⊔ ρ = 1` on `PowQuantale (Bool × Bool)`. -/
theorem boolPair_box_conjugation_counterexample :
    let α : PowQuantale (Bool × Bool) := .ofSet {(false, true)}
    let ρ : PowQuantale (Bool × Bool) := .ofSet {(true, true)}
    let σ : PowQuantale (Bool × Bool) := ⊥
    ρ ∈ domElements (PowQuantale (Bool × Bool)) ∧ σ ∈ domElements (PowQuantale (Bool × Bool)) ∧
      ¬(ρ ⊔ ModalPrequantale.bbox α σ = 1 ↔ ModalPrequantale.fbox α σ ⊔ ρ = 1) := by
  intro α ρ σ; refine ⟨mem_domElements_iff.mpr (pext fun u v ↦ by simp [PowQuantale.dom_apply, ρ]),
    mem_domElements_iff.mpr ModalPrequantale.dom_bot, fun hiff ↦ ?_⟩
  have hrhs : ModalPrequantale.fbox α σ ⊔ ρ = 1 := le_antisymm
    (sup_le (ModalPrequantale.fbox_apply α σ ▸ sSup_le fun τ hτ ↦ by
        rw [← mem_domElements_iff.mp hτ.1]; exact ModalPrequantale.dom_le_one τ)
      fun _ h ↦ h ▸ (mp_one true true).mpr rfl)
    fun ⟨u, v⟩ huv ↦ by
      rw [mp_one] at huv; subst huv; cases u with
      | false =>
        have hle : PowQuantale.ofSet {(false, false)} ≤ ModalPrequantale.fbox α σ := by
          rw [ModalPrequantale.fbox_apply]
          exact le_sSup ⟨mem_domElements_iff.mpr (pext fun _ _ ↦ by
            simp [PowQuantale.dom_apply]), fun ⟨a, b⟩ hab ↦ by
              simp only [ModalPrequantale.fdia_apply, PowQuantale.dom_apply, mp_dom, mp_mul, α,
                Set.mem_singleton_iff, Prod.mk.injEq] at hab; grind⟩
        exact Or.inl (PowQuantale.le_iff.mp hle rfl)
      | true => exact Or.inr rfl
  have hff_mem : (false, false) ∈ (1 : PowQuantale (Bool × Bool)).toSet := (mp_one _ _).mpr rfl
  rw [← hiff.mpr hrhs] at hff_mem; rcases hff_mem with hff_ρ | hff_bbox
  · simp [ρ] at hff_ρ
  · rw [ModalPrequantale.bbox_apply, PowQuantale.toSet_sSup, Set.mem_iUnion₂] at hff_bbox
    rcases hff_bbox with ⟨τ, ⟨_, hτcod⟩, hff_τ⟩
    rw [ModalPrequantale.bdia_apply] at hτcod
    exact hτcod ((PowQuantale.cod_apply (τ * α)) ▸ (mp_cod _ true true).mpr
      ⟨rfl, false, (mp_mul _ _ false true).mpr ⟨false, hff_τ, rfl⟩⟩)
private lemma cext {f g : Conv (Bool × Bool) BoolQuantale}
    (h : ∀ u v, f (u, v) = ⊤ ↔ g (u, v) = ⊤) : f = g :=
  Conv.ext (funext fun ⟨u, v⟩ ↦ boolQuantale_eq_iff_top.mpr (h u v))
private lemma cle {f g : Conv (Bool × Bool) BoolQuantale}
    (h : ∀ u v, f (u, v) = ⊤ → g (u, v) = ⊤) : f ≤ g := fun ⟨u, v⟩ ↦ by
  rcases BoolQuantale.eq_bot_or_eq_top (f (u, v)) with hf | hf
  · rw [hf]; exact bot_le
  · rw [h u v hf]; exact le_top
private lemma cp_mul (f g : Conv (Bool × Bool) BoolQuantale) (u v : Bool) :
    (f * g) (u, v) = ⊤ ↔ ∃ b : Bool, f (u, b) = ⊤ ∧ g (b, v) = ⊤ := by
  simp only [Conv.mul_apply, BoolQuantale.mul_def, iSup_eq_top_boolQ, inf_eq_top_iff,
    pair_mcomp_iff, exists_prop]
  refine ⟨fun ⟨⟨a₁, a₂⟩, ⟨b₁, _⟩, ⟨hab, hmk⟩, hf, hg⟩ ↦ ?_,
    fun ⟨b, hf, hg⟩ ↦ ⟨(u, b), (b, v), ⟨rfl, rfl⟩, hf, hg⟩⟩
  subst hab; rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩; exact ⟨a₂, hf, hg⟩
private lemma cp_dom (f : Conv (Bool × Bool) BoolQuantale) (u v : Bool) :
    Conv.convDom LRMultimagma.leftMap ModalPrequantale.dom f (u, v) = ⊤ ↔
      u = v ∧ ∃ b : Bool, f (u, b) = ⊤ := by
  simp only [Conv.convDom_apply, BoolQuantale.dom_apply, iSup_eq_top_boolQ, pair_leftMap,
    Prod.mk.injEq, Prod.exists, exists_prop]; grind
private lemma cp_cod (f : Conv (Bool × Bool) BoolQuantale) (u v : Bool) :
    Conv.convCod LRMultimagma.rightMap ModalPrequantale.cod f (u, v) = ⊤ ↔
      u = v ∧ ∃ a : Bool, f (a, u) = ⊤ := by
  simp only [Conv.convCod_apply, BoolQuantale.cod_apply, iSup_eq_top_boolQ, pair_rightMap,
    Prod.mk.injEq, Prod.exists, exists_prop]; grind
private lemma cp_sup (S : Set (Conv (Bool × Bool) BoolQuantale)) (p : Bool × Bool) :
    (sSup S) p = ⊤ ↔ ∃ f ∈ S, f p = ⊤ := by simp [Conv.sSup_apply, iSup_eq_top_boolQ]
/-- Counterexample to the convolution backward-box formula on `Conv (Bool × Bool) BoolQuantale`. -/
theorem conv_boolPair_bbox_formula_counterexample :
    let x : Bool × Bool := (false, false)
    let f : Conv (Bool × Bool) BoolQuantale := Conv.delta (false, true)
    let g : Conv (Bool × Bool) BoolQuantale := Conv.delta (true, true)
    x ∈ leftUnits (Bool × Bool) ∧ ModalPrequantale.bbox f g x ≠
      ⨅ (y : Bool × Bool) (z : Bool × Bool) (_ : x ∈ leftImage (Multimagma.mcomp y z)),
        ModalPrequantale.bbox (f y) (g z) := by
  intro x f g; refine ⟨by simp [x], fun heq ↦ ?_⟩
  have hdelta : ∀ p q : Bool × Bool, (Conv.delta p : Conv _ BoolQuantale) q = ⊤ ↔ q = p :=
    fun p q ↦ by simp [Conv.delta_apply, propVal_eq_top_boolQ]
  have hlhs : ModalPrequantale.bbox f g x = 1 := by
    rw [BoolQuantale.one_def, ModalPrequantale.bbox_apply, cp_sup]
    refine ⟨Conv.delta (false, false), ⟨?_, cle fun u v h ↦ ?_⟩, (hdelta _ _).mpr rfl⟩
    · rw [mem_domElements_iff]; refine cext fun u v ↦ ?_
      simp only [Conv.dom_def, cp_dom, hdelta, Prod.mk.injEq]
      exact ⟨fun ⟨huv, _, hu, _⟩ ↦ ⟨hu, huv ▸ hu⟩,
        fun ⟨hu, hv⟩ ↦ ⟨hu.trans hv.symm, _, hu, rfl⟩⟩
    · rw [ModalPrequantale.bdia_apply, Conv.cod_def, cp_cod] at h
      rcases h with ⟨rfl, a, ha⟩
      rw [cp_mul] at ha; rcases ha with ⟨b, hb1, hb2⟩; rw [hdelta] at hb1 hb2
      rcases Prod.mk.inj hb1 with ⟨rfl, rfl⟩; rcases Prod.mk.inj hb2 with ⟨_, rfl⟩
      exact (hdelta _ _).mpr rfl
  have hrhs : (⨅ (y : Bool × Bool) (z : Bool × Bool) (_ : x ∈ leftImage (Multimagma.mcomp y z)),
      ModalPrequantale.bbox (f y) (g z)) = ⊥ := by
    rw [eq_bot_iff]; refine iInf₂_le_of_le (false, true) (true, false) (iInf_le_of_le ?_ ?_)
    · exact mem_leftImage_iff.mpr ⟨(false, false), pair_mcomp_iff.mpr ⟨rfl, rfl⟩, rfl⟩
    · have hgz : g (true, false) = ⊥ := by
        rw [Conv.delta_apply, Conv.propVal_neg (by decide : (true, false) ≠ (true, true))]
      rw [show f (false, true) = 1 by simp [f], hgz, ModalPrequantale.bbox_apply]
      exact sSup_le fun s hs ↦ by
        have hs2 := hs.2; simpa [ModalPrequantale.bdia_apply, BoolQuantale.cod_apply] using hs2
  rw [hlhs, hrhs] at heq; exact BoolQuantale.one_ne_bot heq
end ErrataModalBoxes

/-! ### 8. Weighted Path Forward Diamond Formula (`L2945–2946`) -/
section ErrataWeightedPathFdia
/-- Directed edge relation with a single arrow `false ⟶ true` on `Bool`. -/
inductive ErrataArrow : Bool → Bool → Type
  /-- Unique directed arrow from `false` to `true`. -/
  | edge : ErrataArrow false true
/-- Local quiver structure on `Bool` with a single directed edge `false ⟶ true`. -/
local instance instErrataBoolQuiver : Quiver Bool := ⟨ErrataArrow⟩
/-- Over `PathCat Bool` and `BoolQuantale`, the vertex-only weighted-path forward diamond
formula fails for `f = δ_{(false → true)}`, `g = 1`, and `x = idPath false`. -/
theorem weightedPath_fdia_vertex_only_counterexample :
    let f : Conv (PathCat Bool) BoolQuantale := Conv.delta ⟨false, true, Quiver.Path.nil.cons .edge⟩
    let g : Bool → BoolQuantale := fun _ ↦ 1
    let x : PathCat Bool := PathCat.idPath false
    f ≠ ⊥ ∧ (∀ v : Bool, g v = 1) ∧
      ModalPrequantale.fdia f (⨆ v : Bool, Conv.sdelta (PathCat.idPath v) (g v)) x = ⊤ ∧
      (⨆ v : Bool,
        ModalPrequantale.fdia (f (PathCat.idPath v)) (g (PathCat.idPath v).tgt) *
          Conv.delta (LRMultimagma.leftMap (PathCat.idPath v)) x) = ⊥ ∧
      ModalPrequantale.fdia f (⨆ v : Bool, Conv.sdelta (PathCat.idPath v) (g v)) x ≠
        ⨆ v : Bool,
          ModalPrequantale.fdia (f (PathCat.idPath v)) (g (PathCat.idPath v).tgt) *
            Conv.delta (LRMultimagma.leftMap (PathCat.idPath v)) x := by
  intro f g x
  let ePath : PathCat Bool := ⟨false, true, Quiver.Path.nil.cons .edge⟩
  have hne : ∀ v : Bool, PathCat.idPath v ≠ ePath := fun v h ↦
    Bool.false_ne_true (((PathCat.src_idPath v).symm.trans (congrArg PathCat.src h)).symm.trans
      ((PathCat.tgt_idPath v).symm.trans (congrArg PathCat.tgt h)))
  have hlhs :
      ModalPrequantale.fdia f (⨆ v : Bool, Conv.sdelta (PathCat.idPath v) (g v)) x = ⊤ := by
    rw [PathCat.conv_fdia_iSup_sdelta]
    refine top_unique (le_iSup_of_le ePath ?_)
    have hfe : f ePath = 1 := by simp [f, ePath]
    have hleft : LRMultimagma.leftMap ePath = x := by simp [PathCat.leftMap_eq, ePath, x]
    rw [hfe, hleft, Conv.delta_apply, Conv.propVal_pos rfl, mul_one,
      ModalPrequantale.fdia_apply, mul_one, BoolQuantale.dom_apply, BoolQuantale.one_def]
  have hrhs : (⨆ v : Bool,
      ModalPrequantale.fdia (f (PathCat.idPath v)) (g (PathCat.idPath v).tgt) *
        Conv.delta (LRMultimagma.leftMap (PathCat.idPath v)) x) = ⊥ := by
    refine eq_bot_iff.mpr (iSup_le fun v ↦ ?_)
    have hfv : f (PathCat.idPath v) = ⊥ := by
      rw [Conv.delta_apply, Conv.propVal_neg (hne v)]
    rw [hfv, ModalPrequantale.fdia_apply, NonUnitalPrequantale.bot_mul,
      ModalPrequantale.dom_bot, NonUnitalPrequantale.bot_mul]
  refine ⟨fun hf ↦ BoolQuantale.one_ne_bot ?_, fun _ ↦ rfl, hlhs, hrhs, fun heq ↦ ?_⟩
  · simpa [f, ePath] using congrArg (fun k : Conv (PathCat Bool) BoolQuantale ↦ k ePath) hf
  · exact BoolQuantale.top_ne_bot (hlhs.symm.trans (heq.trans hrhs))
end ErrataWeightedPathFdia

/-! ### 9. Continuous-Path LR-Magma Obstruction and Locality (`L2254–2273`) -/
section ErrataContinuousPaths
universe u v
/-- For `f(t) = t` on `[0, 1]`, midpoint concatenation with the constant start path
`const (f 0)` fails to equal `f`, and `C(unitInterval, ℝ)` with `contConcatMcomp` admits no
compatible `LRMultimagma` instance. -/
theorem rawContPath_const_unit_fails_and_no_lrMultimagma :
    (let f : C(unitInterval, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
     contConcat (ContinuousMap.const unitInterval (f 0)) f rfl ≠ f) ∧
      ¬∃ inst : LRMultimagma C(unitInterval, ℝ), inst.mcomp = contConcatMcomp := by
  refine ⟨fun heq ↦ ?_, contConcatMcomp_no_lrMultimagma⟩
  let f : C(unitInterval, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  change contConcat (ContinuousMap.const unitInterval (f 0)) f rfl = f at heq
  have hval := congrArg (fun p : C(unitInterval, ℝ) ↦ p ⟨3 / 4, by norm_num, by norm_num⟩) heq
  rw [contConcat_apply_ge (f := ContinuousMap.const unitInterval (f 0)) (g := f)
    rfl (by norm_num)] at hval
  dsimp [f] at hval; norm_num at hval
/-- Set-level domain image `{const (f 0) | f ∈ A}` for raw continuous paths in
`C(unitInterval, X)`. -/
def rawContDom {X : Type u} [TopologicalSpace X] (A : Set C(unitInterval, X)) :
    Set C(unitInterval, X) :=
  {ContinuousMap.const unitInterval (f 0) | f ∈ A}
/-- Definitional unfolding of `rawContDom`. -/
lemma rawContDom_def {X : Type u} [TopologicalSpace X] (A : Set C(unitInterval, X)) :
    rawContDom A = {ContinuousMap.const unitInterval (f 0) | f ∈ A} := by rfl
/-- Membership characterization for `rawContDom`. -/
@[simp]
lemma mem_rawContDom_iff {X : Type u} [TopologicalSpace X] {A : Set C(unitInterval, X)}
    {k : C(unitInterval, X)} :
    k ∈ rawContDom A ↔ ∃ f ∈ A, ContinuousMap.const unitInterval (f 0) = k := by rfl
/-- Set-level codomain image `{const (f 1) | f ∈ A}` for raw continuous paths in
`C(unitInterval, X)`. -/
def rawContCod {X : Type u} [TopologicalSpace X] (A : Set C(unitInterval, X)) :
    Set C(unitInterval, X) :=
  {ContinuousMap.const unitInterval (f 1) | f ∈ A}
/-- Definitional unfolding of `rawContCod`. -/
lemma rawContCod_def {X : Type u} [TopologicalSpace X] (A : Set C(unitInterval, X)) :
    rawContCod A = {ContinuousMap.const unitInterval (f 1) | f ∈ A} := by rfl
/-- Membership characterization for `rawContCod`. -/
@[simp]
lemma mem_rawContCod_iff {X : Type u} [TopologicalSpace X] {A : Set C(unitInterval, X)}
    {k : C(unitInterval, X)} :
    k ∈ rawContCod A ↔ ∃ f ∈ A, ContinuousMap.const unitInterval (f 1) = k := by rfl
/-- Setwise midpoint-concatenation product `Hyperop.hopSet contConcatMcomp A B` on
`C(unitInterval, X)`. -/
noncomputable def rawContMul {X : Type u} [TopologicalSpace X] (A B : Set C(unitInterval, X)) :
    Set C(unitInterval, X) :=
  Hyperop.hopSet contConcatMcomp A B
/-- Definitional unfolding of `rawContMul`. -/
lemma rawContMul_def {X : Type u} [TopologicalSpace X] (A B : Set C(unitInterval, X)) :
    rawContMul A B = Hyperop.hopSet contConcatMcomp A B := by rfl
/-- Membership characterization for `rawContMul`. -/
@[simp]
lemma mem_rawContMul_iff {X : Type u} [TopologicalSpace X] {A B : Set C(unitInterval, X)}
    {k : C(unitInterval, X)} :
    k ∈ rawContMul A B ↔
      ∃ a ∈ A, ∃ b ∈ B, ∃ h : a 1 = b 0, k = contConcat a b h := by
  rw [rawContMul_def, Hyperop.mem_hopSet_iff]
  simp only [mem_contConcatMcomp_iff]
/-- Although midpoint concatenation `contConcatMcomp` is non-associative on `C(unitInterval, ℝ)`,
full set-level domain and codomain locality hold for all `A, B : Set C(unitInterval, X)`. -/
theorem rawContPath_powDom_powCod_locality :
    ¬Hyperop.IsAssoc (contConcatMcomp (X := ℝ)) ∧
      ∀ (X : Type u) [TopologicalSpace X] (A B : Set C(unitInterval, X)),
        rawContDom (rawContMul A (rawContDom B)) = rawContDom (rawContMul A B) ∧
          rawContCod (rawContMul (rawContCod A) B) = rawContCod (rawContMul A B) := by
  refine ⟨contConcatMcomp_not_assoc, fun X _ A B ↦ ⟨?_, ?_⟩⟩
  · ext k; simp only [mem_rawContDom_iff, mem_rawContMul_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨p, ⟨a, ha, u, ⟨b, hb, rfl⟩, hau, rfl⟩, rfl⟩
      have h0 : a 1 = b 0 := hau
      refine ⟨contConcat a b h0, ⟨a, ha, b, hb, h0, rfl⟩, ?_⟩
      simp only [contConcat_apply_zero]
    · rintro ⟨p, ⟨a, ha, b, hb, hab, rfl⟩, rfl⟩
      have h0 : a 1 = (ContinuousMap.const unitInterval (b 0)) 0 := hab
      refine ⟨contConcat a (ContinuousMap.const unitInterval (b 0)) h0,
        ⟨a, ha, ContinuousMap.const unitInterval (b 0), ⟨b, hb, rfl⟩, h0, rfl⟩, ?_⟩
      simp only [contConcat_apply_zero]
  · ext k; simp only [mem_rawContCod_iff, mem_rawContMul_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨p, ⟨u, ⟨a, ha, rfl⟩, b, hb, hub, rfl⟩, rfl⟩
      have h1 : a 1 = b 0 := hub
      refine ⟨contConcat a b h1, ⟨a, ha, b, hb, h1, rfl⟩, ?_⟩
      simp only [contConcat_apply_one]
    · rintro ⟨p, ⟨a, ha, b, hb, hab, rfl⟩, rfl⟩
      have h1 : (ContinuousMap.const unitInterval (a 1)) 1 = b 0 := hab
      refine ⟨contConcat (ContinuousMap.const unitInterval (a 1)) b h1,
        ⟨ContinuousMap.const unitInterval (a 1), ⟨a, ha, rfl⟩, b, hb, h1, rfl⟩, ?_⟩
      simp only [contConcat_apply_one]
/-- Raw convolution domain `Conv.convDom (fun a ↦ const (a 0)) dom f` on
`Conv C(unitInterval, X) Q`. -/
noncomputable def rawConvDom {X : Type u} [TopologicalSpace X] {Q : Type v} [CompleteLattice Q]
    [ModalPrequantale Q] (f : Conv C(unitInterval, X) Q) : Conv C(unitInterval, X) Q :=
  Conv.convDom (fun a ↦ ContinuousMap.const unitInterval (a 0)) ModalPrequantale.dom f
/-- Definitional unfolding of `rawConvDom`. -/
lemma rawConvDom_def {X : Type u} [TopologicalSpace X] {Q : Type v} [CompleteLattice Q]
    [ModalPrequantale Q] (f : Conv C(unitInterval, X) Q) : rawConvDom f =
      Conv.convDom (fun a ↦ ContinuousMap.const unitInterval (a 0)) ModalPrequantale.dom f := by rfl
/-- Pointwise formula for `rawConvDom`. -/
lemma rawConvDom_apply {X : Type u} [TopologicalSpace X] {Q : Type v} [CompleteLattice Q]
    [ModalPrequantale Q] (f : Conv C(unitInterval, X) Q) (e : C(unitInterval, X)) :
    rawConvDom f e = ⨆ (a : C(unitInterval, X)) (_ : ContinuousMap.const unitInterval (a 0) = e),
      ModalPrequantale.dom (f a) := by rw [rawConvDom_def, Conv.convDom_apply]
/-- Raw convolution codomain `Conv.convCod (fun a ↦ const (a 1)) cod f` on
`Conv C(unitInterval, X) Q`. -/
noncomputable def rawConvCod {X : Type u} [TopologicalSpace X] {Q : Type v} [CompleteLattice Q]
    [ModalPrequantale Q] (f : Conv C(unitInterval, X) Q) : Conv C(unitInterval, X) Q :=
  Conv.convCod (fun a ↦ ContinuousMap.const unitInterval (a 1)) ModalPrequantale.cod f
/-- Definitional unfolding of `rawConvCod`. -/
lemma rawConvCod_def {X : Type u} [TopologicalSpace X] {Q : Type v} [CompleteLattice Q]
    [ModalPrequantale Q] (f : Conv C(unitInterval, X) Q) : rawConvCod f =
      Conv.convCod (fun a ↦ ContinuousMap.const unitInterval (a 1)) ModalPrequantale.cod f := by rfl
/-- Pointwise formula for `rawConvCod`. -/
lemma rawConvCod_apply {X : Type u} [TopologicalSpace X] {Q : Type v} [CompleteLattice Q]
    [ModalPrequantale Q] (f : Conv C(unitInterval, X) Q) (e : C(unitInterval, X)) :
    rawConvCod f e = ⨆ (a : C(unitInterval, X)) (_ : ContinuousMap.const unitInterval (a 1) = e),
      ModalPrequantale.cod (f a) := by rw [rawConvCod_def, Conv.convCod_apply]
/-- Raw convolution multiplication on `Conv C(unitInterval, X) Q` induced by `contConcatMcomp`. -/
noncomputable def rawConvMul {X : Type u} [TopologicalSpace X] {Q : Type v} [CompleteLattice Q]
    [Mul Q] (f g : Conv C(unitInterval, X) Q) : Conv C(unitInterval, X) Q :=
  Conv.ofFun fun p ↦
    ⨆ (a : C(unitInterval, X)) (b : C(unitInterval, X)) (_ : p ∈ contConcatMcomp a b),
      f a * g b
/-- Definitional unfolding of `rawConvMul`. -/
lemma rawConvMul_def {X : Type u} [TopologicalSpace X] {Q : Type v} [CompleteLattice Q] [Mul Q]
    (f g : Conv C(unitInterval, X) Q) : rawConvMul f g = Conv.ofFun fun p ↦
      ⨆ (a : C(unitInterval, X)) (b : C(unitInterval, X)) (_ : p ∈ contConcatMcomp a b),
        f a * g b := by rfl
/-- Pointwise formula for `rawConvMul`. -/
lemma rawConvMul_apply {X : Type u} [TopologicalSpace X] {Q : Type v} [CompleteLattice Q] [Mul Q]
    (f g : Conv C(unitInterval, X) Q) (p : C(unitInterval, X)) : rawConvMul f g p =
      ⨆ (a : C(unitInterval, X)) (b : C(unitInterval, X)) (_ : p ∈ contConcatMcomp a b),
        f a * g b := by rw [rawConvMul_def, Conv.ofFun_apply]
/-- For every topological space `X` and every modal quantale `Q`, raw continuous-path convolution
satisfies full domain and codomain locality despite non-associativity. -/
theorem rawContPath_convDom_convCod_locality {X : Type u} [TopologicalSpace X]
    {Q : Type v} [CompleteLattice Q] [ModalQuantale Q]
    (f g : Conv C(unitInterval, X) Q) :
    rawConvDom (rawConvMul f (rawConvDom g)) = rawConvDom (rawConvMul f g) ∧
      rawConvCod (rawConvMul (rawConvCod f) g) = rawConvCod (rawConvMul f g) := by
  refine ⟨Conv.ext (funext fun e ↦ ?_), Conv.ext (funext fun e ↦ ?_)⟩
  · rw [rawConvDom_apply, rawConvDom_apply]; apply le_antisymm
    · refine iSup₂_le fun p hp ↦ ?_
      conv_lhs =>
        rw [rawConvMul_apply]
        simp only [rawConvDom_apply, NonUnitalPrequantale.mul_iSup_distrib,
          ModalPrequantale.dom_iSup]
      refine iSup_le fun a ↦ iSup_le fun u ↦ iSup_le fun hpu ↦ iSup_le fun b ↦ iSup_le fun hub ↦ ?_
      subst hub; rcases mem_contConcatMcomp_iff.mp hpu with ⟨hau, rfl⟩
      have hab : a 1 = b 0 := hau
      let p' := contConcat a b hab
      have hp'e : ContinuousMap.const unitInterval (p' 0) = e := by
        simpa [p', contConcat_apply_zero] using hp
      rw [ModalQuantale.dom_locality]
      refine le_iSup₂_of_le p' hp'e (ModalPrequantale.dom_mono ?_)
      rw [rawConvMul_apply]
      exact le_iSup₂_of_le a b (le_iSup_of_le (mem_contConcatMcomp_iff.mpr ⟨hab, rfl⟩) le_rfl)
    · refine iSup₂_le fun p' hp' ↦ ?_
      conv_lhs => rw [rawConvMul_apply]; simp only [ModalPrequantale.dom_iSup]
      refine iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun hp'ab ↦ ?_
      rcases mem_contConcatMcomp_iff.mp hp'ab with ⟨hab, rfl⟩
      let u := ContinuousMap.const unitInterval (b 0)
      have hau : a 1 = u 0 := hab
      let p := contConcat a u hau
      have hpe : ContinuousMap.const unitInterval (p 0) = e := by
        simpa [p, contConcat_apply_zero] using hp'
      rw [← ModalQuantale.dom_locality]
      refine le_iSup₂_of_le p hpe (ModalPrequantale.dom_mono ?_)
      rw [rawConvMul_apply]
      refine le_iSup₂_of_le a u (le_iSup_of_le (mem_contConcatMcomp_iff.mpr ⟨hau, rfl⟩) ?_)
      refine NonUnitalPrequantale.mul_mono_right (f a) ?_
      rw [rawConvDom_apply]; exact le_iSup₂_of_le b rfl le_rfl
  · rw [rawConvCod_apply, rawConvCod_apply]; apply le_antisymm
    · refine iSup₂_le fun p hp ↦ ?_
      conv_lhs =>
        rw [rawConvMul_apply]
        simp only [rawConvCod_apply, NonUnitalPrequantale.iSup_mul_distrib,
          ModalPrequantale.cod_iSup]
      refine iSup_le fun u ↦ iSup_le fun b ↦ iSup_le fun hpu ↦ iSup_le fun a ↦ iSup_le fun hua ↦ ?_
      subst hua; rcases mem_contConcatMcomp_iff.mp hpu with ⟨hub, rfl⟩
      have hab : a 1 = b 0 := hub
      let p' := contConcat a b hab
      have hp'e : ContinuousMap.const unitInterval (p' 1) = e := by
        simpa [p', contConcat_apply_one] using hp
      rw [ModalQuantale.cod_locality]
      refine le_iSup₂_of_le p' hp'e (ModalPrequantale.cod_mono ?_)
      rw [rawConvMul_apply]
      exact le_iSup₂_of_le a b (le_iSup_of_le (mem_contConcatMcomp_iff.mpr ⟨hab, rfl⟩) le_rfl)
    · refine iSup₂_le fun p' hp' ↦ ?_
      conv_lhs => rw [rawConvMul_apply]; simp only [ModalPrequantale.cod_iSup]
      refine iSup_le fun a ↦ iSup_le fun b ↦ iSup_le fun hp'ab ↦ ?_
      rcases mem_contConcatMcomp_iff.mp hp'ab with ⟨hab, rfl⟩
      let u := ContinuousMap.const unitInterval (a 1)
      have hub : u 1 = b 0 := hab
      let p := contConcat u b hub
      have hpe : ContinuousMap.const unitInterval (p 1) = e := by
        simpa [p, contConcat_apply_one] using hp'
      rw [← ModalQuantale.cod_locality]
      refine le_iSup₂_of_le p hpe (ModalPrequantale.cod_mono ?_)
      rw [rawConvMul_apply]
      refine le_iSup₂_of_le u b (le_iSup_of_le (mem_contConcatMcomp_iff.mpr ⟨hub, rfl⟩) ?_)
      refine NonUnitalPrequantale.mul_mono_left ?_ (g b)
      rw [rawConvCod_apply]; exact le_iSup₂_of_le a rfl le_rfl
/-- Summary refutation for weighted continuous paths with adjoined length-0 units
`FormalContPath X`: composition on `FormalContPath ℝ`, `PowQuantale (FormalContPath ℝ)`, and
`Conv (FormalContPath ℝ) BoolQuantale` is non-associative, yet full domain and codomain locality
hold for every topological space `X` on `PowQuantale (FormalContPath X)` and on
`Conv (FormalContPath X) Q` for every modal quantale `Q`. -/
theorem formalContPath_not_assoc_yet_local :
    (¬Hyperop.IsAssoc (Multimagma.mcomp (X := FormalContPath ℝ)) ∧
      (∃ A B C : PowQuantale (FormalContPath ℝ), (A * B) * C ≠ A * (B * C)) ∧
      (∃ f g h : Conv (FormalContPath ℝ) BoolQuantale, (f * g) * h ≠ f * (g * h))) ∧
    (∀ (X : Type u) [TopologicalSpace X] (A B : PowQuantale (FormalContPath X)),
      PowQuantale.powDom (A * PowQuantale.powDom B) = PowQuantale.powDom (A * B) ∧
        PowQuantale.powCod (PowQuantale.powCod A * B) = PowQuantale.powCod (A * B)) ∧
    (∀ (X : Type u) [TopologicalSpace X] (Q : Type v) [CompleteLattice Q] [ModalQuantale Q]
        (f g : Conv (FormalContPath X) Q),
      ModalPrequantale.dom (f * ModalPrequantale.dom g) = ModalPrequantale.dom (f * g) ∧
        ModalPrequantale.cod (ModalPrequantale.cod f * g) = ModalPrequantale.cod (f * g)) :=
  ⟨formalContPath_not_assoc,
   fun _ _ A B ↦ ⟨formalContPath_powDom_locality A B, formalContPath_powCod_locality A B⟩,
   fun _ _ _ _ _ f g ↦ ⟨formalContPath_convDom_locality f g, formalContPath_convCod_locality f g⟩⟩
end ErrataContinuousPaths

end Papers.arxiv_2105_00188
