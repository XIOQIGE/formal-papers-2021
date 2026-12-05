module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgenii Reznichenko, "Functions on products
   of pseudocompact spaces", arXiv:2109.09716, https://arxiv.org/abs/2109.09716, DOI:
   https://doi.org/10.1016/j.topol.2021.107935. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.Compactness.Pseudocompact
public import PaperLib.Topology.ContinuousMap.PointwiseConvergence
public import Papers.arxiv_2109_09716.Defs

import PaperLib.Topology.Compactness.FeeblyCompact
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.Topology.UnitInterval
import Papers.arxiv_2109_09716.PreissSimon

/-!
# Section 1, Remark (b): Sharpness Witness for Separately Continuous Functions

Formalizes unconditionally under standard Lean axioms Section 1, Remark (b) (`scfps.tex`, lines
135–136) of Evgenii Reznichenko, *Functions on products of pseudocompact spaces*
(`arXiv:2109.09716`), via a self-contained symmetric-matrix construction of Shakhmatov's (1986)
pseudocompact Tychonoff space $X_1$ whose countable subsets are all closed and $C^*$-embedded,
together with $X_2 = C_p(X_1, [0, 1])$ and evaluation $\Phi(x, f) = f(x)$.

## Main declarations

- `exists_isPseudocompact_separatelyContinuous_not_extendsSeparatelyContinuous₂`: Section 1,
  Remark (b) (`scfps.tex`, lines 135–136).

## Source correspondence

- `scfps.tex`:
  - Section 1, Remark (b) (lines 135–136, citing Shakhmatov 1986):
    `exists_isPseudocompact_separatelyContinuous_not_extendsSeparatelyContinuous₂`.

## Formalization Notes

None.
-/

public section

open Filter Function Set Topology
open scoped Cardinal Topology

namespace Papers.arxiv_2109_09716

section ShakhmatovConstruction

private noncomputable def shakhmatovKappa : Cardinal.{0} :=
  Order.succ ((2 : Cardinal.{0}) ^ Cardinal.aleph0)

private lemma two_pow_aleph0_lt_shakhmatovKappa :
    (2 : Cardinal.{0}) ^ Cardinal.aleph0 < shakhmatovKappa :=
  Order.lt_succ_of_le le_rfl

private lemma aleph0_lt_two_pow_aleph0 :
    Cardinal.aleph0 < (2 : Cardinal.{0}) ^ Cardinal.aleph0 :=
  Cardinal.cantor Cardinal.aleph0

private lemma aleph0_lt_shakhmatovKappa : Cardinal.aleph0 < shakhmatovKappa :=
  aleph0_lt_two_pow_aleph0.trans two_pow_aleph0_lt_shakhmatovKappa

private lemma aleph0_le_shakhmatovKappa : Cardinal.aleph0 ≤ shakhmatovKappa :=
  aleph0_lt_shakhmatovKappa.le

private abbrev ShakhmatovIndex : Type := shakhmatovKappa.ord.ToType

private lemma mk_shakhmatovIndex : #ShakhmatovIndex = shakhmatovKappa :=
  Cardinal.mk_ord_toType shakhmatovKappa

private instance instNonemptyShakhmatovIndex : Nonempty ShakhmatovIndex :=
  Cardinal.mk_ne_zero_iff.mp (by
    rw [mk_shakhmatovIndex]
    exact (Cardinal.aleph0_pos.trans aleph0_lt_shakhmatovKappa).ne')

private instance instInfiniteShakhmatovIndex : Infinite ShakhmatovIndex :=
  Cardinal.infinite_iff.mpr (mk_shakhmatovIndex ▸ aleph0_le_shakhmatovKappa)

private lemma mk_Iio_shakhmatov_le (s : ShakhmatovIndex) :
    #(Set.Iio s) ≤ (2 : Cardinal.{0}) ^ Cardinal.aleph0 := by
  have hlt : #(Set.Iio s) < shakhmatovKappa :=
    (Cardinal.mk_Iio_lt s (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])).trans_eq
      (Cardinal.mk_ord_toType _)
  exact Order.lt_succ_iff.mp hlt

private lemma mk_Iic_shakhmatov_le (s : ShakhmatovIndex) :
    #(Set.Iic s) ≤ (2 : Cardinal.{0}) ^ Cardinal.aleph0 := by
  have hsub : Set.Iic s ⊆ insert s (Set.Iio s) := fun x hx ↦ by
    rcases lt_or_eq_of_le (Set.mem_Iic.mp hx) with hlt | rfl
    · exact Or.inr hlt
    · exact Or.inl rfl
  have h1 : #(Set.Iic s) ≤ #(insert s (Set.Iio s) : Set ShakhmatovIndex) :=
    Cardinal.mk_le_mk_of_subset hsub
  have h2 : #(insert s (Set.Iio s) : Set ShakhmatovIndex) ≤ #(Set.Iio s) + 1 :=
    Cardinal.mk_insert_le
  have h3 : #(Set.Iio s) + 1 ≤ (2 : Cardinal.{0}) ^ Cardinal.aleph0 + 1 :=
    add_le_add (mk_Iio_shakhmatov_le s) le_rfl
  have h4 : (2 : Cardinal.{0}) ^ Cardinal.aleph0 + 1 = (2 : Cardinal.{0}) ^ Cardinal.aleph0 :=
    Cardinal.add_one_eq aleph0_lt_two_pow_aleph0.le
  exact h1.trans (h2.trans (h3.trans_eq h4))

private lemma mk_Iic_shakhmatov_lt (s : ShakhmatovIndex) :
    #(Set.Iic s) < shakhmatovKappa :=
  (mk_Iic_shakhmatov_le s).trans_lt two_pow_aleph0_lt_shakhmatovKappa

private lemma exists_gt_of_countable_shakhmatov {S : Set ShakhmatovIndex} (hS : S.Countable) :
    ∃ β : ShakhmatovIndex, ∀ s ∈ S, s < β := by
  let B : Set ShakhmatovIndex := ⋃ s ∈ S, Set.Iic s
  let g : (Σ s : S, Set.Iic s.1) → B := fun ⟨s, x⟩ ↦ ⟨x.1, Set.mem_biUnion s.2 x.2⟩
  have hg_surj : Surjective g := by
    rintro ⟨x, hx⟩
    obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp hx
    exact ⟨⟨⟨s, hs⟩, ⟨x, hxs⟩⟩, rfl⟩
  have hle1 : #B ≤ #(Σ s : S, Set.Iic s.1) := Cardinal.mk_le_of_surjective hg_surj
  have hle2 : #(Σ s : S, Set.Iic s.1) = Cardinal.sum fun s : S ↦ #(Set.Iic s.1) :=
    Cardinal.mk_sigma _
  have hle3 : (Cardinal.sum fun s : S ↦ #(Set.Iic s.1)) ≤
      Cardinal.sum fun _ : S ↦ (2 : Cardinal.{0}) ^ Cardinal.aleph0 :=
    Cardinal.sum_le_sum _ _ fun s ↦ mk_Iic_shakhmatov_le s.1
  have hle4 : (Cardinal.sum fun _ : S ↦ (2 : Cardinal.{0}) ^ Cardinal.aleph0) =
      #S * ((2 : Cardinal.{0}) ^ Cardinal.aleph0) := by
    simp only [Cardinal.sum_const, Cardinal.lift_id]
  have hle5 : #S * ((2 : Cardinal.{0}) ^ Cardinal.aleph0) ≤
      Cardinal.aleph0 * ((2 : Cardinal.{0}) ^ Cardinal.aleph0) := by
    gcongr
    exact hS.le_aleph0
  have hle6 : Cardinal.aleph0 * ((2 : Cardinal.{0}) ^ Cardinal.aleph0) =
      (2 : Cardinal.{0}) ^ Cardinal.aleph0 :=
    Cardinal.mul_eq_right aleph0_lt_two_pow_aleph0.le aleph0_lt_two_pow_aleph0.le
      Cardinal.aleph0_ne_zero
  have hlt : #B < #ShakhmatovIndex := by
    rw [mk_shakhmatovIndex]
    exact (hle1.trans (hle2.trans_le (hle3.trans (hle4.trans_le
      (hle5.trans_eq hle6))))).trans_lt two_pow_aleph0_lt_shakhmatovKappa
  have hnot_univ : B ≠ Set.univ := by
    intro huniv
    have heq : #B = #ShakhmatovIndex := by
      rw [huniv, Cardinal.mk_univ]
    exact hlt.ne heq
  have hne : (Set.univ \ B).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
    exact hnot_univ (Set.univ_subset_iff.mp h)
  obtain ⟨β, -, hβB⟩ := hne
  refine ⟨β, fun s hs ↦ ?_⟩
  by_contra hle
  have hβs : β ≤ s := not_lt.mp hle
  exact hβB (Set.mem_biUnion hs hβs)

private abbrev ShakhmatovEnc : Type := ℕ → Option (ShakhmatovIndex × Bool)

private lemma mk_shakhmatovEnc_le : #ShakhmatovEnc ≤ shakhmatovKappa := by
  have hbound : ∀ p : ShakhmatovEnc, ∃ β : ShakhmatovIndex,
      ∀ n i b, p n = some (i, b) → i < β := by
    intro p
    let f : ℕ → ShakhmatovIndex := fun n ↦
      match p n with
      | some (i, _) => i
      | none => Classical.arbitrary ShakhmatovIndex
    obtain ⟨β, hβ⟩ := exists_gt_of_countable_shakhmatov (Set.countable_range f)
    refine ⟨β, fun n i b hpn ↦ hβ i ⟨n, ?_⟩⟩
    simp [f, hpn]
  let pack : (Σ β : ShakhmatovIndex, ℕ → Option (Set.Iio β × Bool)) → ShakhmatovEnc :=
    fun ⟨_, q⟩ n ↦ (q n).map fun ⟨⟨i, _⟩, b⟩ ↦ (i, b)
  have hsurj : Surjective pack := by
    intro p
    obtain ⟨β, hβ⟩ := hbound p
    let q : ℕ → Option (Set.Iio β × Bool) := fun n ↦
      match p n with
      | some (i, b) => if hi : i < β then some (⟨i, hi⟩, b) else none
      | none => none
    refine ⟨⟨β, q⟩, funext fun n ↦ ?_⟩
    dsimp only [pack, q]
    rcases hp : p n with _ | ⟨i, b⟩
    · rfl
    · simp [hβ n i b hp]
  have hle1 : #ShakhmatovEnc ≤ #(Σ β : ShakhmatovIndex, ℕ → Option (Set.Iio β × Bool)) :=
    Cardinal.mk_le_of_surjective hsurj
  have hterm : ∀ β : ShakhmatovIndex,
      #(ℕ → Option (Set.Iio β × Bool)) ≤ shakhmatovKappa := by
    intro β
    have hopt : #(Option (Set.Iio β × Bool)) ≤ (2 : Cardinal.{0}) ^ Cardinal.aleph0 := by
      have h1 : #(Option (Set.Iio β × Bool)) = #(Set.Iio β) * 2 + 1 := by
        simp [Cardinal.mk_option, Cardinal.mk_prod]
      have h2 : #(Set.Iio β) * 2 + 1 ≤ ((2 : Cardinal.{0}) ^ Cardinal.aleph0) * 2 + 1 := by
        gcongr
        exact mk_Iio_shakhmatov_le β
      have h3 : ((2 : Cardinal.{0}) ^ Cardinal.aleph0) * 2 + 1 =
          (2 : Cardinal.{0}) ^ Cardinal.aleph0 := by
        have h2_le : (2 : Cardinal.{0}) ≤ Cardinal.aleph0 := by simp
        have hle2 : (2 : Cardinal.{0}) ≤ (2 : Cardinal.{0}) ^ Cardinal.aleph0 :=
          h2_le.trans aleph0_lt_two_pow_aleph0.le
        rw [Cardinal.mul_eq_left aleph0_lt_two_pow_aleph0.le hle2 (by norm_num),
          Cardinal.add_one_eq aleph0_lt_two_pow_aleph0.le]
      exact (h1.trans_le h2).trans_eq h3
    have hpow : #(ℕ → Option (Set.Iio β × Bool)) =
        #(Option (Set.Iio β × Bool)) ^ Cardinal.aleph0 := by
      simp
    rw [hpow]
    calc (#(Option (Set.Iio β × Bool)) ^ Cardinal.aleph0)
        ≤ ((2 : Cardinal.{0}) ^ Cardinal.aleph0) ^ Cardinal.aleph0 :=
          Cardinal.power_le_power_right hopt
      _ = (2 : Cardinal.{0}) ^ (Cardinal.aleph0 * Cardinal.aleph0) := by
          rw [← Cardinal.power_mul]
      _ = (2 : Cardinal.{0}) ^ Cardinal.aleph0 := by
          rw [Cardinal.aleph0_mul_aleph0]
      _ ≤ shakhmatovKappa := two_pow_aleph0_lt_shakhmatovKappa.le
  have hle2 : #(Σ β : ShakhmatovIndex, ℕ → Option (Set.Iio β × Bool)) =
      Cardinal.sum fun β : ShakhmatovIndex ↦ #(ℕ → Option (Set.Iio β × Bool)) :=
    Cardinal.mk_sigma _
  have hle3 : (Cardinal.sum fun β : ShakhmatovIndex ↦ #(ℕ → Option (Set.Iio β × Bool))) ≤
      Cardinal.sum fun _ : ShakhmatovIndex ↦ shakhmatovKappa :=
    Cardinal.sum_le_sum _ _ hterm
  have hle4 : (Cardinal.sum fun _ : ShakhmatovIndex ↦ shakhmatovKappa) =
      #ShakhmatovIndex * shakhmatovKappa := by
    simp only [Cardinal.sum_const, Cardinal.lift_id]
  have hle5 : #ShakhmatovIndex * shakhmatovKappa = shakhmatovKappa := by
    rw [mk_shakhmatovIndex, Cardinal.mul_eq_self aleph0_le_shakhmatovKappa]
  exact hle1.trans (hle2.trans_le (hle3.trans_eq (hle4.trans hle5)))

private noncomputable def encEmbedding : ShakhmatovEnc ↪ ShakhmatovIndex :=
  Classical.choice <| (Cardinal.le_def ShakhmatovEnc ShakhmatovIndex).mp
    (mk_shakhmatovEnc_le.trans_eq mk_shakhmatovIndex.symm)

private noncomputable def encBase : ShakhmatovIndex → ShakhmatovEnc :=
  Function.invFun encEmbedding

private lemma surjective_encBase : Surjective encBase :=
  let _ : Nonempty ShakhmatovEnc := ⟨fun _ ↦ none⟩
  Function.invFun_surjective encEmbedding.injective

private noncomputable def pairEquiv : ShakhmatovIndex ≃ ShakhmatovIndex × ShakhmatovIndex :=
  Classical.choice <| Cardinal.eq.mp <| by
    simp only [Cardinal.mk_prod, Cardinal.lift_id, mk_shakhmatovIndex]
    exact (Cardinal.mul_eq_self aleph0_le_shakhmatovKappa).symm

private noncomputable def enc (γ : ShakhmatovIndex) : ShakhmatovEnc :=
  encBase (pairEquiv γ).1

private lemma cofinal_enc (β : ShakhmatovIndex) (p : ShakhmatovEnc) :
    ∃ γ : ShakhmatovIndex, β < γ ∧ enc γ = p := by
  obtain ⟨a, ha⟩ := surjective_encBase p
  let f : ShakhmatovIndex → ShakhmatovIndex := fun b ↦ pairEquiv.symm (a, b)
  have hf_inj : Injective f := fun b₁ b₂ h ↦ congrArg Prod.snd (pairEquiv.symm.injective h)
  by_contra hno
  push Not at hno
  let g : ShakhmatovIndex → Set.Iic β := fun b ↦
    ⟨f b, not_lt.mp fun hlt ↦ hno (f b) hlt (by simp [f, enc, ha])⟩
  have hg_inj : Injective g := fun b₁ b₂ h ↦ hf_inj (congrArg Subtype.val h)
  have hle : #ShakhmatovIndex ≤ #(Set.Iic β) := Cardinal.mk_le_of_injective hg_inj
  rw [mk_shakhmatovIndex] at hle
  exact (mk_Iic_shakhmatov_lt β).not_ge hle

private noncomputable def readEnc (p : ShakhmatovEnc) (α : ShakhmatovIndex) : Bool := by
  classical
  exact if h : ∃ n : ℕ, ∃ b : Bool, p n = some (α, b) then
    Classical.choose (Classical.choose_spec h)
  else false

private lemma readEnc_eq_of_unique {p : ShakhmatovEnc} {α : ShakhmatovIndex} {b : Bool}
    (hex : ∃ n : ℕ, p n = some (α, b))
    (huniq : ∀ n : ℕ, ∀ b' : Bool, p n = some (α, b') → b' = b) :
    readEnc p α = b := by
  classical
  have h : ∃ n : ℕ, ∃ b' : Bool, p n = some (α, b') :=
    let ⟨n, hn⟩ := hex
    ⟨n, b, hn⟩
  simp only [readEnc, h, ↓reduceDIte]
  exact huniq (Classical.choose h) _ (Classical.choose_spec (Classical.choose_spec h))

private noncomputable def shakhmatovMat (α β : ShakhmatovIndex) : Bool :=
  if α ≤ β then readEnc (enc β) α else readEnc (enc α) β

private lemma shakhmatovMat_symm (α β : ShakhmatovIndex) :
    shakhmatovMat α β = shakhmatovMat β α := by
  rcases lt_trichotomy α β with hlt | rfl | hgt
  · simp [shakhmatovMat, hlt.le, not_le.mpr hlt]
  · rfl
  · simp [shakhmatovMat, not_le.mpr hgt, hgt.le]

private lemma col_universal {S : Set ShakhmatovIndex} (hS : S.Countable)
    (g : ShakhmatovIndex → Bool) :
    ∃ γ : ShakhmatovIndex, ∀ s ∈ S, shakhmatovMat s γ = g s := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact ⟨Classical.arbitrary ShakhmatovIndex, fun _ hs ↦ False.elim hs⟩
  · have : Countable S := hS.to_subtype
    have : Nonempty S := hSne.to_subtype
    obtain ⟨enum, henum⟩ := exists_surjective_nat S
    let p : ShakhmatovEnc := fun n ↦ some ((enum n).1, g (enum n).1)
    obtain ⟨β, hβ⟩ := exists_gt_of_countable_shakhmatov hS
    obtain ⟨γ, hβγ, hγp⟩ := cofinal_enc β p
    refine ⟨γ, fun s hs ↦ ?_⟩
    have hsγ : s ≤ γ := ((hβ s hs).trans hβγ).le
    simp only [shakhmatovMat, hsγ, ↓reduceIte, hγp]
    refine readEnc_eq_of_unique ?_ ?_
    · obtain ⟨n, hn⟩ := henum ⟨s, hs⟩
      exact ⟨n, by simp [p, hn]⟩
    · intro n b' hb'
      simp only [p, Option.some.injEq, Prod.mk.injEq] at hb'
      rw [← hb'.2, hb'.1]

private lemma row_universal {S : Set ShakhmatovIndex} (hS : S.Countable)
    (g : ShakhmatovIndex → Bool) :
    ∃ γ : ShakhmatovIndex, ∀ s ∈ S, shakhmatovMat γ s = g s := by
  obtain ⟨γ, hγ⟩ := col_universal hS g
  exact ⟨γ, fun s hs ↦ (shakhmatovMat_symm γ s).trans (hγ s hs)⟩

end ShakhmatovConstruction

/-! ### Shakhmatov's space and its countable-subset and pseudocompactness properties -/

section ShakhmatovSpaceAPI

private structure ShakhmatovSpace where
  toIndex : ShakhmatovIndex

private lemma shakhmatovSpace_toIndex_injective : Injective ShakhmatovSpace.toIndex := by
  rintro ⟨a⟩ ⟨b⟩ h
  cases h
  rfl

private noncomputable def shakhmatovToBool (x : ShakhmatovSpace) : ShakhmatovIndex → Bool :=
  fun α ↦ shakhmatovMat x.toIndex α

private noncomputable instance instTopologicalSpaceShakhmatovSpace :
    TopologicalSpace ShakhmatovSpace :=
  TopologicalSpace.induced shakhmatovToBool inferInstance

private lemma injective_shakhmatovToBool : Injective shakhmatovToBool := by
  intro x₁ x₂ heq
  by_contra hne
  have hidx : x₁.toIndex ≠ x₂.toIndex := fun h ↦ hne (shakhmatovSpace_toIndex_injective h)
  let S : Set ShakhmatovIndex := {x₁.toIndex, x₂.toIndex}
  have hS : S.Countable := (Set.countable_singleton x₂.toIndex).insert x₁.toIndex
  obtain ⟨γ, hγ⟩ := col_universal hS (fun α ↦ decide (α = x₁.toIndex))
  have h1 : shakhmatovToBool x₁ γ = true := by
    simpa [shakhmatovToBool] using hγ x₁.toIndex (Set.mem_insert _ _)
  have h2 : shakhmatovToBool x₂ γ = false := by
    simpa [shakhmatovToBool, hidx.symm] using
      hγ x₂.toIndex (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have heq_γ := congrFun heq γ
  rw [h1, h2] at heq_γ
  cases heq_γ

private lemma isEmbedding_shakhmatovToBool : IsEmbedding shakhmatovToBool :=
  ⟨IsInducing.induced shakhmatovToBool, injective_shakhmatovToBool⟩

private lemma continuous_shakhmatovToBool : Continuous shakhmatovToBool :=
  continuous_induced_dom

private instance instT35SpaceShakhmatovSpace : T35Space ShakhmatovSpace :=
  isEmbedding_shakhmatovToBool.t35Space

private instance instNonemptyShakhmatovSpace : Nonempty ShakhmatovSpace :=
  ⟨⟨Classical.arbitrary ShakhmatovIndex⟩⟩

private instance instInfiniteShakhmatovSpace : Infinite ShakhmatovSpace :=
  Infinite.of_injective (fun idx : ShakhmatovIndex ↦ (⟨idx⟩ : ShakhmatovSpace)) fun _ _ h ↦ by
    cases h
    rfl

private lemma exists_finset_subset_of_isOpen {U : Set ShakhmatovSpace} (hUo : IsOpen U)
    {x : ShakhmatovSpace} (hx : x ∈ U) :
    ∃ F : Finset ShakhmatovIndex,
      {z : ShakhmatovSpace | ∀ α ∈ F, shakhmatovToBool z α = shakhmatovToBool x α} ⊆ U := by
  obtain ⟨V, hVo, hVU⟩ := isOpen_induced_iff.mp hUo
  have hxV : shakhmatovToBool x ∈ V := by
    rw [← hVU] at hx
    exact hx
  obtain ⟨F, u, hu, hsub⟩ := isOpen_pi_iff.mp hVo (shakhmatovToBool x) hxV
  refine ⟨F, fun z hz ↦ ?_⟩
  rw [← hVU]
  refine hsub fun α hαF ↦ ?_
  change shakhmatovToBool z α ∈ u α
  rw [hz α hαF]
  exact (hu α hαF).2

private theorem isClosed_of_countable_shakhmatov {S : Set ShakhmatovSpace} (hS : S.Countable) :
    IsClosed S := by
  classical
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro z hzS
  let T : Set ShakhmatovIndex := insert z.toIndex (ShakhmatovSpace.toIndex '' S)
  have hT : T.Countable := (hS.image ShakhmatovSpace.toIndex).insert z.toIndex
  obtain ⟨γ, hγ⟩ := col_universal hT (fun α ↦ decide (α = z.toIndex))
  let U : Set ShakhmatovSpace := {y : ShakhmatovSpace | shakhmatovToBool y γ = true}
  refine ⟨U, fun y hyU hyS ↦ ?_, ?_, ?_⟩
  · have hne : y.toIndex ≠ z.toIndex := fun h ↦
      hzS ((shakhmatovSpace_toIndex_injective h) ▸ hyS)
    have hfalse : shakhmatovToBool y γ = false := by
      simpa [shakhmatovToBool, hne] using
        hγ y.toIndex (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hyS))
    have htrue : shakhmatovToBool y γ = true := hyU
    rw [htrue] at hfalse
    cases hfalse
  · have heq : U = (fun y : ShakhmatovSpace ↦ shakhmatovToBool y γ) ⁻¹' {true} := by
      ext y
      simp [U]
    rw [heq]
    exact (isOpen_discrete {true}).preimage
      ((continuous_apply γ).comp continuous_shakhmatovToBool)
  · simpa [U, shakhmatovToBool] using hγ z.toIndex (Set.mem_insert _ _)

private theorem isPseudocompact_shakhmatov :
    TopologicalSpace.IsPseudocompact ShakhmatovSpace := by
  classical
  rw [← feeblyCompactSpace_iff_isPseudocompact, feeblyCompactSpace_iff_exists_clusterPt_open]
  intro U hUo hUne
  choose x hxU using hUne
  choose F hFU using fun n ↦ exists_finset_subset_of_isOpen (hUo n) (hxU n)
  let C : Set ShakhmatovIndex := ⋃ n : ℕ, (F n : Set ShakhmatovIndex)
  have hC : C.Countable := Set.countable_iUnion fun n ↦ (F n).finite_toSet.countable
  let seq : ℕ → (C → Bool) := fun n c ↦ shakhmatovToBool (x n) c.1
  obtain ⟨g₀, -, hg₀⟩ :=
    CountablyCompactSpace.isCountablyCompact_univ.seq_clusterPt seq
      (Eventually.of_forall fun _ ↦ Set.mem_univ _)
  let g : ShakhmatovIndex → Bool := fun α ↦ if hα : α ∈ C then g₀ ⟨α, hα⟩ else false
  obtain ⟨γ, hγ⟩ := row_universal hC g
  let y : ShakhmatovSpace := ⟨γ⟩
  refine ⟨y, fun W hWo hyW ↦ ?_⟩
  obtain ⟨K, hKW⟩ := exists_finset_subset_of_isOpen hWo hyW
  let K₀ : Finset C := K.subtype (· ∈ C)
  let O : Set (C → Bool) := ⋂ c ∈ K₀, (fun q : C → Bool ↦ q c) ⁻¹' {g₀ c}
  have hOo : IsOpen O := isOpen_biInter_finset fun c _ ↦
    (isOpen_discrete _).preimage (continuous_apply c)
  have hg₀O : g₀ ∈ O := by simp [O]
  have hfreq : ∃ᶠ n in atTop, seq n ∈ O :=
    mapClusterPt_iff_frequently.mp hg₀ O (hOo.mem_nhds hg₀O)
  refine (Nat.frequently_atTop_iff_infinite.mp hfreq).mono fun n hnO ↦ ?_
  let S : Set ShakhmatovIndex := ((F n ∪ K : Finset ShakhmatovIndex) : Set ShakhmatovIndex)
  have hS : S.Countable := (F n ∪ K).finite_toSet.countable
  let hfun : ShakhmatovIndex → Bool := fun α ↦
    if α ∈ C then shakhmatovToBool (x n) α else shakhmatovToBool y α
  obtain ⟨δ, hδ⟩ := row_universal hS hfun
  let z : ShakhmatovSpace := ⟨δ⟩
  have hzU : z ∈ U n := by
    refine hFU n fun α hαF ↦ ?_
    have hαS : α ∈ S := Finset.mem_coe.mpr (Finset.mem_union_left K hαF)
    have hαC : α ∈ C := Set.mem_iUnion.mpr ⟨n, hαF⟩
    dsimp only [shakhmatovToBool, z]
    rw [hδ α hαS]
    simp [shakhmatovToBool, hfun, hαC]
  have hzW : z ∈ W := by
    refine hKW fun α hαK ↦ ?_
    have hαS : α ∈ S := Finset.mem_coe.mpr (Finset.mem_union_right (F n) hαK)
    dsimp only [shakhmatovToBool, z]
    rw [hδ α hαS]
    by_cases hαC : α ∈ C
    · have hcK₀ : (⟨α, hαC⟩ : C) ∈ K₀ := Finset.mem_subtype.mpr hαK
      simp only [O, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff] at hnO
      have hseq := hnO ⟨α, hαC⟩ hcK₀
      have hgy : g₀ ⟨α, hαC⟩ = shakhmatovToBool y α := by
        simpa [shakhmatovToBool, g, hαC] using (hγ α hαC).symm
      simpa [shakhmatovToBool, hfun, hαC, seq] using hseq.trans hgy
    · simp [shakhmatovToBool, hfun, hαC]
  exact ⟨z, hzW, hzU⟩

private noncomputable def dyadicRem : ℕ → ℝ → ℝ
  | 0, t => t
  | k + 1, t =>
      let r := dyadicRem k t
      if (1 / 2 : ℝ) ^ (k + 1) ≤ r then r - (1 / 2 : ℝ) ^ (k + 1) else r

private noncomputable def dyadicBit (k : ℕ) (t : ℝ) : Bool :=
  decide ((1 / 2 : ℝ) ^ (k + 1) ≤ dyadicRem k t)

private lemma dyadicRem_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (k : ℕ) :
    0 ≤ dyadicRem k t ∧ dyadicRem k t ≤ (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simpa [dyadicRem] using ⟨ht0, ht1⟩
  | succ k ih =>
    dsimp only [dyadicRem]
    have hpow : (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) ^ (k + 1) := by ring
    split_ifs with h
    · constructor <;> linarith [ih.1, ih.2]
    · exact ⟨ih.1, le_of_not_ge h⟩

private lemma dyadicSum_eq (t : ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range N, if dyadicBit k t then (1 / 2 : ℝ) ^ (k + 1) else 0) =
      t - dyadicRem N t := by
  induction N with
  | zero => simp [dyadicRem]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : (1 / 2 : ℝ) ^ (N + 1) ≤ dyadicRem N t
    · simp only [dyadicBit, dyadicRem, h, decide_true, ↓reduceIte]
      ring
    · simp only [dyadicBit, dyadicRem, h, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]

private lemma hasSum_dyadicBit {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    HasSum (fun k : ℕ ↦ if dyadicBit k t then (1 / 2 : ℝ) ^ (k + 1) else 0) t := by
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by split_ifs <;> positivity) t).mpr ?_
  simp_rw [dyadicSum_eq]
  have htend : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hrem : Tendsto (fun N : ℕ ↦ dyadicRem N t) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
      (fun N ↦ (dyadicRem_bounds ht0 ht1 N).1)
      (fun N ↦ (dyadicRem_bounds ht0 ht1 N).2)
  simpa using tendsto_const_nhds.sub hrem

private theorem exists_continuous_unitInterval_ext_of_countable {S : Set ShakhmatovSpace}
    (hS : S.Countable) (h : S → unitInterval) :
    ∃ f : PointwiseContinuousMap ShakhmatovSpace unitInterval,
      ∀ s (hs : s ∈ S), f s = h ⟨s, hs⟩ := by
  classical
  let T : Set ShakhmatovIndex := ShakhmatovSpace.toIndex '' S
  have hT : T.Countable := hS.image ShakhmatovSpace.toIndex
  let g : ℕ → ShakhmatovIndex → Bool := fun k α ↦
    if hex : ∃ s ∈ S, s.toIndex = α then
      dyadicBit k (h ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩).1
    else false
  choose α hα using fun k : ℕ ↦ col_universal hT (g k)
  let term : ℕ → ShakhmatovSpace → ℝ := fun k x ↦
    if shakhmatovToBool x (α k) then (1 / 2 : ℝ) ^ (k + 1) else 0
  have hpow_eq : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) = fun k : ℕ ↦ (1 : ℝ) / 2 / 2 ^ k := by
    ext k
    simp only [inv_pow, div_eq_mul_inv, one_mul, pow_succ']
  have hsum_bound : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) := by
    rw [hpow_eq]
    exact summable_geometric_two' 1
  have htsum_bound : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
    rw [hpow_eq]
    exact tsum_geometric_two' 1
  have hterm_cont : ∀ k : ℕ, Continuous (term k) := fun k ↦ by
    have heq : term k = (fun b : Bool ↦ if b then (1 / 2 : ℝ) ^ (k + 1) else 0) ∘
        fun x : ShakhmatovSpace ↦ shakhmatovToBool x (α k) := rfl
    rw [heq]
    exact continuous_of_discreteTopology.comp
      ((continuous_apply (α k)).comp continuous_shakhmatovToBool)
  have hterm_norm : ∀ k (x : ShakhmatovSpace), ‖term k x‖ ≤ (1 / 2 : ℝ) ^ (k + 1) := by
    intro k x
    dsimp only [term]
    split_ifs
    · rw [Real.norm_of_nonneg (by positivity)]
    · rw [norm_zero]
      positivity
  have hF_cont : Continuous (fun x : ShakhmatovSpace ↦ ∑' k : ℕ, term k x) :=
    continuous_tsum hterm_cont hsum_bound hterm_norm
  have hF_mem : ∀ x : ShakhmatovSpace, (∑' k : ℕ, term k x) ∈ unitInterval := by
    intro x
    have hnn : ∀ k, 0 ≤ term k x := fun k ↦ by dsimp only [term]; split_ifs <;> positivity
    have hle : ∀ k, term k x ≤ (1 / 2 : ℝ) ^ (k + 1) := fun k ↦ by
      dsimp only [term]
      split_ifs
      · exact le_rfl
      · positivity
    have hsum_x : Summable fun k ↦ term k x :=
      Summable.of_nonneg_of_le hnn hle hsum_bound
    refine ⟨tsum_nonneg hnn, ?_⟩
    exact (hsum_x.tsum_le_tsum hle hsum_bound).trans_eq htsum_bound
  let fC : C(ShakhmatovSpace, unitInterval) :=
    ⟨fun x ↦ ⟨∑' k : ℕ, term k x, hF_mem x⟩, hF_cont.subtype_mk hF_mem⟩
  refine ⟨PointwiseContinuousMap.ofContinuousMap fC, fun s hs ↦ Subtype.ext ?_⟩
  have hterm_s : ∀ k : ℕ,
      term k s = if dyadicBit k (h ⟨s, hs⟩).1 then (1 / 2 : ℝ) ^ (k + 1) else 0 := by
    intro k
    have hsT : s.toIndex ∈ T := Set.mem_image_of_mem _ hs
    have hmat : shakhmatovToBool s (α k) = g k s.toIndex := hα k s.toIndex hsT
    have hex : ∃ s' ∈ S, s'.toIndex = s.toIndex := ⟨s, hs, rfl⟩
    have hch : Classical.choose hex = s :=
      shakhmatovSpace_toIndex_injective (Classical.choose_spec hex).2
    have hs_sub : (⟨Classical.choose hex, (Classical.choose_spec hex).1⟩ : S) = ⟨s, hs⟩ :=
      Subtype.ext hch
    have hg_eq : g k s.toIndex = dyadicBit k (h ⟨s, hs⟩).1 := by
      simp only [g, hex, ↓reduceDIte]
      rw [hs_sub]
    dsimp only [term]
    rw [hmat, hg_eq]
  change (∑' k : ℕ, term k s) = (h ⟨s, hs⟩).1
  simp_rw [hterm_s]
  exact (hasSum_dyadicBit (h ⟨s, hs⟩).2.1 (h ⟨s, hs⟩).2.2).tsum_eq

end ShakhmatovSpaceAPI

/-! ### Pseudocompactness of `C_p(X₁, [0, 1])` and Section 1, Remark (b) -/

section RemarkBProof

private lemma exists_finset_open_subset_pointwise {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {U : Set (PointwiseContinuousMap X Y)} (hUo : IsOpen U)
    {f : PointwiseContinuousMap X Y} (hf : f ∈ U) :
    ∃ (F : Finset X) (O : X → Set Y),
      (∀ x ∈ F, IsOpen (O x) ∧ f x ∈ O x) ∧
      {g : PointwiseContinuousMap X Y | ∀ x ∈ F, g x ∈ O x} ⊆ U := by
  obtain ⟨V, hVo, hVU⟩ :=
    PointwiseContinuousMap.isInducing_coeFn (X := X) (Y := Y) |>.isOpen_iff.mp hUo
  have hfV : (f : X → Y) ∈ V := by
    rw [← hVU] at hf
    exact hf
  obtain ⟨F, O, hO, hsub⟩ := isOpen_pi_iff.mp hVo (f : X → Y) hfV
  refine ⟨F, O, hO, fun g hg ↦ ?_⟩
  rw [← hVU]
  exact hsub fun x hxF ↦ hg x hxF

private theorem isPseudocompact_pointwiseContinuousMap_unitInterval_shakhmatov :
    TopologicalSpace.IsPseudocompact (PointwiseContinuousMap ShakhmatovSpace unitInterval) := by
  classical
  rw [← feeblyCompactSpace_iff_isPseudocompact, feeblyCompactSpace_iff_exists_clusterPt_open]
  intro U hUo hUne
  choose f hfU using hUne
  choose F O hFO hFOU using fun n ↦ exists_finset_open_subset_pointwise (hUo n) (hfU n)
  let S : Set ShakhmatovSpace := ⋃ n : ℕ, (F n : Set ShakhmatovSpace)
  have hS : S.Countable := Set.countable_iUnion fun n ↦ (F n).finite_toSet.countable
  let seq : ℕ → (S → unitInterval) := fun n s ↦ f n s.1
  obtain ⟨h₀, -, hh₀⟩ :=
    CountablyCompactSpace.isCountablyCompact_univ.seq_clusterPt seq
      (Eventually.of_forall fun _ ↦ Set.mem_univ _)
  obtain ⟨h, hh⟩ := exists_continuous_unitInterval_ext_of_countable hS h₀
  refine ⟨h, fun W hWo hhW ↦ ?_⟩
  obtain ⟨K, V, hKV, hKVW⟩ := exists_finset_open_subset_pointwise hWo hhW
  let K₀ : Finset S := K.subtype (· ∈ S)
  let Q : Set (S → unitInterval) := ⋂ s ∈ K₀, (fun q : S → unitInterval ↦ q s) ⁻¹' (V s.1)
  have hQo : IsOpen Q := isOpen_biInter_finset fun s hs ↦
    (hKV s.1 (Finset.mem_subtype.mp hs)).1.preimage (continuous_apply s)
  have hh₀Q : h₀ ∈ Q := by
    simp only [Q, Set.mem_iInter, Set.mem_preimage]
    intro s hsK₀
    have hsK : s.1 ∈ K := Finset.mem_subtype.mp hsK₀
    have hhs : h s.1 = h₀ s := by simpa using hh s.1 s.2
    rw [← hhs]
    exact (hKV s.1 hsK).2
  have hfreq : ∃ᶠ n in atTop, seq n ∈ Q :=
    mapClusterPt_iff_frequently.mp hh₀ Q (hQo.mem_nhds hh₀Q)
  refine (Nat.frequently_atTop_iff_infinite.mp hfreq).mono fun n hnQ ↦ ?_
  let T : Set ShakhmatovSpace := ((F n ∪ K : Finset ShakhmatovSpace) : Set ShakhmatovSpace)
  have hT : T.Countable := (F n ∪ K).finite_toSet.countable
  let φ : T → unitInterval := fun t ↦ if t.1 ∈ S then f n t.1 else h t.1
  obtain ⟨g, hg⟩ := exists_continuous_unitInterval_ext_of_countable hT φ
  have hgU : g ∈ U n := by
    refine hFOU n fun x hxF ↦ ?_
    have hxT : x ∈ T := Finset.mem_coe.mpr (Finset.mem_union_left K hxF)
    have hxS : x ∈ S := Set.mem_iUnion.mpr ⟨n, hxF⟩
    have hgx : g x = f n x := by simpa [φ, hxS] using hg x hxT
    rw [hgx]
    exact (hFO n x hxF).2
  have hgW : g ∈ W := by
    refine hKVW fun x hxK ↦ ?_
    have hxT : x ∈ T := Finset.mem_coe.mpr (Finset.mem_union_right (F n) hxK)
    by_cases hxS : x ∈ S
    · have hgx : g x = f n x := by simpa [φ, hxS] using hg x hxT
      have hsK₀ : (⟨x, hxS⟩ : S) ∈ K₀ := Finset.mem_subtype.mpr hxK
      simp only [Q, Set.mem_iInter, Set.mem_preimage] at hnQ
      rw [hgx]
      exact hnQ ⟨x, hxS⟩ hsK₀
    · have hgx : g x = h x := by simpa [φ, hxS] using hg x hxT
      rw [hgx]
      exact (hKV x hxK).2
  exact ⟨g, hgW, hgU⟩

/-- **Section 1, Remark (b) (`scfps.tex`, lines 135–136)**: there exist nonempty pseudocompact
Tychonoff spaces $X_1, X_2$ and a separately continuous function
$\Phi : X_1 \times X_2 \to \mathbb{R}$ (the evaluation map $\Phi(x, f) = f(x)$ on
$X_1 \times C_p(X_1, [0, 1])$) that does not extend to a separately continuous function on
$\beta X_1 \times \beta X_2$. -/
theorem exists_isPseudocompact_separatelyContinuous_not_extendsSeparatelyContinuous₂ :
    ∃ (X₁ X₂ : Type) (_ : TopologicalSpace X₁) (_ : TopologicalSpace X₂),
      T35Space X₁ ∧ T35Space X₂ ∧ Nonempty X₁ ∧ Nonempty X₂ ∧
      TopologicalSpace.IsPseudocompact X₁ ∧ TopologicalSpace.IsPseudocompact X₂ ∧
      ∃ Φ : X₁ × X₂ → ℝ,
        TopologicalSpace.SeparatelyContinuous Φ ∧ ¬ ExtendsSeparatelyContinuous₂ Φ := by
  classical
  let X₁ := ShakhmatovSpace
  let X₂ := PointwiseContinuousMap X₁ unitInterval
  let _ : TopologicalSpace.IsPseudocompact X₁ := isPseudocompact_shakhmatov
  let _ : TopologicalSpace.IsPseudocompact X₂ :=
    isPseudocompact_pointwiseContinuousMap_unitInterval_shakhmatov
  let _ : Nonempty X₂ := ⟨PointwiseContinuousMap.const X₁ 0⟩
  let Φ : X₁ × X₂ → ℝ := fun p ↦ (p.2 p.1).1
  have hΦ_sc : TopologicalSpace.SeparatelyContinuous Φ := by
    refine ⟨fun f ↦ ?_, fun x ↦ ?_⟩
    · exact continuous_subtype_val.comp f.continuous
    · exact continuous_subtype_val.comp (PointwiseContinuousMap.continuous_eval_const x)
  refine ⟨X₁, X₂, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, Φ, hΦ_sc, fun hext ↦ ?_⟩
  have hK : IsCompact (Set.range (curryPointwise₂ hΦ_sc)) :=
    isCompact_range_of_extends_both hΦ_sc hext
  let R : Set (PointwiseContinuousMap X₂ ℝ) := Set.range (curryPointwise₂ hΦ_sc)
  let _ : CompactSpace R := isCompact_iff_compactSpace.mp hK
  let x : ℕ ↪ X₁ := Infinite.natEmbedding X₁
  let rseq : ℕ → R := fun n ↦ ⟨curryPointwise₂ hΦ_sc (x n), x n, rfl⟩
  obtain ⟨rstar, -, hrstar⟩ :=
    CountablyCompactSpace.isCountablyCompact_univ.seq_clusterPt rseq
      (Eventually.of_forall fun _ ↦ Set.mem_univ _)
  obtain ⟨xstar, hxstar⟩ := rstar.2
  let S : Set X₁ := insert xstar (Set.range x)
  have hS : S.Countable := (Set.countable_range x).insert xstar
  let hfun : S → unitInterval := fun s ↦ if s.1 = xstar then 1 else 0
  obtain ⟨f, hf⟩ := exists_continuous_unitInterval_ext_of_countable hS hfun
  have hfxstar : (f xstar).1 = 1 := by
    have := hf xstar (Set.mem_insert _ _)
    simp [hfun] at this
    simpa using congrArg Subtype.val this
  have hfxn : ∀ n : ℕ, x n ≠ xstar → (f (x n)).1 = 0 := by
    intro n hne
    have := hf (x n) (Set.mem_insert_of_mem _ (Set.mem_range_self n))
    simp [hfun, hne] at this
    simpa using congrArg Subtype.val this
  let U : Set R := {q : R | (1 / 2 : ℝ) < q.1 f}
  have hUo : IsOpen U :=
    isOpen_lt continuous_const
      ((PointwiseContinuousMap.continuous_eval_const f).comp continuous_subtype_val)
  have hrstarU : rstar ∈ U := by
    change (1 / 2 : ℝ) < rstar.1 f
    rw [← hxstar, curryPointwise₂_apply]
    change (1 / 2 : ℝ) < (f xstar).1
    linarith [hfxstar]
  have hfreq : ∃ᶠ n in atTop, rseq n ∈ U :=
    mapClusterPt_iff_frequently.mp hrstar U (hUo.mem_nhds hrstarU)
  have hinf : {n : ℕ | rseq n ∈ U}.Infinite := Nat.frequently_atTop_iff_infinite.mp hfreq
  have hsub : {n : ℕ | rseq n ∈ U} ⊆ {n : ℕ | x n = xstar} := by
    intro n hn
    by_contra hne
    have hlt : (1 / 2 : ℝ) < (rseq n).1 f := hn
    dsimp only [rseq] at hlt
    rw [curryPointwise₂_apply] at hlt
    change (1 / 2 : ℝ) < (f (x n)).1 at hlt
    linarith [hfxn n hne]
  have hsub_ss : Set.Subsingleton {n : ℕ | x n = xstar} := fun a ha b hb ↦
    x.injective (ha.trans hb.symm)
  exact (hsub_ss.finite.subset hsub).not_infinite hinf

end RemarkBProof

end Papers.arxiv_2109_09716
