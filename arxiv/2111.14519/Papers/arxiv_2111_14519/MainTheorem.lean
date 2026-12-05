module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Marta Kossaczká and Luděk Zajíček, "On the set of points
at which an increasing continuous singular function has a nonzero finite
derivative", arXiv:2111.14519 (2021-11-29), https://arxiv.org/abs/2111.14519.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical definitions, statements, and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2111_14519.LocalFlatLemma

import PaperLib.Topology.Baire.BaireClassOne
import Papers.arxiv_2111_14519.FubiniMonotoneSeries

/-!
# Characterization of Sets of Nonzero Finite Differentiability of Increasing Singular Functions

Formalization of the main theorem of Marta Kossaczká and Luděk Zajíček, *On the set of points at
which an increasing continuous singular function has a nonzero finite derivative*
(`arXiv:2111.14519`, submitted 2021-11-29; `main.tex`). All
results are proved in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

For a subset `A ⊆ Set.Icc (0 : ℝ) 1`, there exists a strictly increasing continuous singular
function `f` on `Set.Icc 0 1` having a nonzero finite derivative within `Set.Icc 0 1` at every
point of `A` if and only if `A` is contained in a Lebesgue-null $F_\sigma$ set.

## Main declarations

* `exists_strictMonoOn_isSingularOn_imp_subset_isBoldfaceSigma0_null`: necessity direction
  `(i) → (ii)` of the main equivalence, constructed via a continuous extension `f*` to `ℝ`,
  the Baire class 1 representation of `deriv f` on the interior differentiability locus `E_f`,
  and the $F_\sigma$ preimage theorem for Baire class 1 maps.
* `exists_strictMonoOn_isSingularOn_of_subset_isBoldfaceSigma0_null`: sufficiency direction
  `(ii) → (i)` of the main equivalence, constructed by exhausting a dense $F_\sigma$ null
  superset `M = ⋃ n, F n` by closed null sets `{0, 1} ⊆ F₀ ⊆ F₁ ⊆ …`, applying the local flat
  singular approximation lemma on each `(F n, M \ F n)`, and summing `∑' n, (2 : ℝ)⁻¹ ^ (n + 1) *
  g n x`.
* `exists_strictMonoOn_isSingularOn_iff_subset_isBoldfaceSigma0_null`: full equivalence
  characterizing the subsets `A ⊆ Set.Icc 0 1` on which a strictly increasing continuous singular
  function can have nonzero finite derivatives.
* `exists_strictMonoOn_isSingularOn_iff_subset_isBoldfaceSigma0_Icc_null`: closed-interval
  variant requiring the covering $F_\sigma$ null set to lie inside `Set.Icc 0 1`.

## Source correspondence

Formalization of `main.tex` (`arXiv:2111.14519`, 2021-11-29):

* Section 1 (`Theorem \label{th}`, lines 139–146) and Section 2 (`Proof of Theorem`, lines
  244–298): `exists_strictMonoOn_isSingularOn_imp_subset_isBoldfaceSigma0_null`,
  `exists_strictMonoOn_isSingularOn_of_subset_isBoldfaceSigma0_null`,
  `exists_strictMonoOn_isSingularOn_iff_subset_isBoldfaceSigma0_null`, and
  `exists_strictMonoOn_isSingularOn_iff_subset_isBoldfaceSigma0_Icc_null`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_14519

open Filter MeasureTheory PaperLib Set TopologicalSpace Topology
open scoped Asymptotics ENNReal

/-! ### 1. Necessity: Baire Class 1 Representation of the Derivative -/

private lemma isBoldfaceSigma0_two_of_isClosed {s : Set ℝ} (hs : IsClosed s) :
    Descriptive.IsBoldfaceSigma0 2 s :=
  Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed.mpr
    ⟨fun _ ↦ s, fun _ ↦ hs, (Set.iUnion_const _).symm⟩

private lemma hasDerivWithinAt_Icc_nonneg_of_strictMonoOn {f : ℝ → ℝ}
    (hf_mono : StrictMonoOn f (Set.Icc (0 : ℝ) 1)) {x L : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hL : HasDerivWithinAt f L (Set.Icc (0 : ℝ) 1) x) :
    0 ≤ L := by
  have hderiv : HasDerivAt f L x := (hasDerivWithinAt_Icc_iff_hasDerivAt hx).mp hL
  let u : ℕ → ℝ := fun n ↦ (1 - x) / ((n : ℝ) + 2)
  have hu_pos : ∀ n : ℕ, 0 < u n := fun n ↦ div_pos (sub_pos.mpr hx.2) (by positivity)
  have hu_lt : ∀ n : ℕ, u n < 1 - x := fun n ↦ by
    dsimp [u]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [hx.2]
  have hu_tendsto : Tendsto u atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [u, div_eq_mul_inv] using tendsto_const_nhds.mul hinv
  have hu_nhds : Tendsto u atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tendsto
      (Eventually.of_forall fun n ↦ (hu_pos n).ne')
  have hslope :
      Tendsto (fun n : ℕ ↦ (u n)⁻¹ • (f (x + u n) - f x)) atTop (𝓝 L) :=
    hderiv.tendsto_slope_zero.comp hu_nhds
  refine ge_of_tendsto' hslope fun n ↦ ?_
  rw [smul_eq_mul]
  have hmem₁ : x ∈ Set.Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
  have hmem₂ : x + u n ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [hx.1, hu_pos n], by linarith [hu_lt n]⟩
  have hlt : x < x + u n := lt_add_of_pos_right x (hu_pos n)
  exact mul_nonneg (inv_nonneg.mpr (hu_pos n).le) (sub_nonneg.mpr (hf_mono hmem₁ hmem₂ hlt).le)

/-- Necessity in the characterization of sets of nonzero finite differentiability of increasing
singular functions on `[0, 1]`: if `A ⊆ Set.Icc 0 1` and there exists a strictly increasing
singular function `f` on `Set.Icc 0 1` having a nonzero finite derivative within `Set.Icc 0 1` at
every point of `A`, then `A` is contained in a Lebesgue-null $F_\sigma$ subset of `ℝ`. -/
theorem exists_strictMonoOn_isSingularOn_imp_subset_isBoldfaceSigma0_null
    {A : Set ℝ} (hA : A ⊆ Set.Icc (0 : ℝ) 1)
    {f : ℝ → ℝ} (hf_mono : StrictMonoOn f (Set.Icc (0 : ℝ) 1))
    (hf_sing : IsSingularOn f (Set.Icc (0 : ℝ) 1))
    (hf_deriv : ∀ x ∈ A, ∃ L : ℝ, L ≠ 0 ∧ HasDerivWithinAt f L (Set.Icc (0 : ℝ) 1) x) :
    ∃ M : Set ℝ, A ⊆ M ∧ Descriptive.IsBoldfaceSigma0 2 M ∧ MeasureTheory.volume M = 0 := by
  let fStar : ℝ → ℝ := fun x ↦ f (max 0 (min 1 x))
  have hclamp_mem : ∀ x : ℝ, max 0 (min 1 x) ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩
  have hfStar_cont : Continuous fStar :=
    hf_sing.continuousOn.comp_continuous
      (continuous_const.max (continuous_const.min continuous_id)) hclamp_mem
  have hfStar_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1, fStar x = f x := fun x hx ↦ by
    dsimp [fStar]
    rw [min_eq_right hx.2, max_eq_right hx.1]
  let Ef : Set ℝ := {x ∈ Set.Ioo (0 : ℝ) 1 | DifferentiableAt ℝ f x}
  let g : ℕ → ↥Ef → ℝ := fun n x ↦
    ((n : ℝ) + 1) * (fStar ((x : ℝ) + ((n : ℝ) + 1)⁻¹) - fStar (x : ℝ))
  have hg_cont : ∀ n : ℕ, Continuous (g n) := fun n ↦
    continuous_const.mul
      ((hfStar_cont.comp (continuous_subtype_val.add continuous_const)).sub
        (hfStar_cont.comp continuous_subtype_val))
  have hg_tendsto : ∀ x : ↥Ef, Tendsto (fun n : ℕ ↦ g n x) atTop (𝓝 (deriv f (x : ℝ))) := by
    intro x
    have hxIoo : (x : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := x.2.1
    have hevt : fStar =ᶠ[𝓝 (x : ℝ)] f :=
      Filter.eventually_of_mem (Ioo_mem_nhds hxIoo.1 hxIoo.2) fun y hy ↦
        hfStar_eq y (Ioo_subset_Icc_self hy)
    have hderiv_fStar : HasDerivAt fStar (deriv f (x : ℝ)) (x : ℝ) :=
      x.2.2.hasDerivAt.congr_of_eventuallyEq hevt
    let u : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    have hu_ne : ∀ n : ℕ, u n ≠ 0 := fun n ↦ by dsimp [u]; positivity
    have hu_tendsto : Tendsto u atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hu_nhds : Tendsto u atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tendsto
        (Eventually.of_forall hu_ne)
    have hslope := hderiv_fStar.tendsto_slope_zero.comp hu_nhds
    simpa [Function.comp_def, g, u, smul_eq_mul, inv_inv] using hslope
  have hbaire : IsBaireClassOne (fun x : ↥Ef ↦ deriv f (x : ℝ)) :=
    isBaireClassOne_iff.mpr ⟨g, hg_cont, hg_tendsto⟩
  obtain ⟨K, hK_closed, hK_eq⟩ := hbaire.exists_isClosed_iUnion_eq_preimage isOpen_Ioi
  have hF₀_ex : ∀ n : ℕ, ∃ F₀ : Set ℝ, IsClosed F₀ ∧ Subtype.val ⁻¹' F₀ = K n := fun n ↦
    isClosed_induced_iff.mp (hK_closed n)
  let F : ℕ → Set ℝ := fun n ↦ Classical.choose (hF₀_ex n) ∩ Set.Icc (0 : ℝ) 1
  have hF_closed : ∀ n : ℕ, IsClosed (F n) := fun n ↦
    (Classical.choose_spec (hF₀_ex n)).1.inter isClosed_Icc
  let H : Set ℝ := ⋃ n : ℕ, F n
  have hH_fs : Descriptive.IsBoldfaceSigma0 2 H :=
    Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed.mpr ⟨F, hF_closed, rfl⟩
  have hH_sub : H ⊆ Set.Icc (0 : ℝ) 1 := Set.iUnion_subset fun _ ↦ Set.inter_subset_right
  let P : Set ℝ := {x ∈ Ef | 0 < deriv f x}
  have hP_eq : P = Ef ∩ H := by
    ext x
    constructor
    · rintro ⟨hxEf, hpos⟩
      have hx_pre : (⟨x, hxEf⟩ : ↥Ef) ∈ (fun y : ↥Ef ↦ deriv f (y : ℝ)) ⁻¹' Set.Ioi 0 := hpos
      rw [hK_eq] at hx_pre
      obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx_pre
      rw [← (Classical.choose_spec (hF₀_ex n)).2] at hxn
      exact ⟨hxEf, Set.mem_iUnion.mpr ⟨n, hxn, Ioo_subset_Icc_self hxEf.1⟩⟩
    · rintro ⟨hxEf, hxH⟩
      obtain ⟨n, hxn, _⟩ := Set.mem_iUnion.mp hxH
      have hxn' : (⟨x, hxEf⟩ : ↥Ef) ∈ K n := by
        rw [← (Classical.choose_spec (hF₀_ex n)).2]
        exact hxn
      have hx_pre : (⟨x, hxEf⟩ : ↥Ef) ∈ (fun y : ↥Ef ↦ deriv f (y : ℝ)) ⁻¹' Set.Ioi 0 := by
        rw [hK_eq]
        exact Set.mem_iUnion.mpr ⟨n, hxn'⟩
      exact ⟨hxEf, hx_pre⟩
  have hae_zero : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.Ioo (0 : ℝ) 1 → HasDerivAt f 0 x :=
    (ae_restrict_iff' measurableSet_Ioo).mp (hf_sing.ae_hasDerivAt_Ioo zero_lt_one)
  have hIoo_diff_null : MeasureTheory.volume (Set.Ioo (0 : ℝ) 1 \ Ef) = 0 := by
    rw [MeasureTheory.ae_iff] at hae_zero
    refine measure_mono_null (fun x hx ↦ ?_) hae_zero
    simp only [Set.mem_ofPred_eq, not_imp]
    exact ⟨hx.1, fun hd ↦ hx.2 ⟨hx.1, hd.differentiableAt⟩⟩
  have hP_null : MeasureTheory.volume P = 0 := by
    rw [MeasureTheory.ae_iff] at hae_zero
    refine measure_mono_null (fun x hx ↦ ?_) hae_zero
    simp only [Set.mem_ofPred_eq, not_imp]
    refine ⟨hx.1.1, fun hd ↦ ?_⟩
    have h0 : deriv f x = 0 := hd.deriv
    linarith [hx.2]
  have hpair_null : MeasureTheory.volume ({0, 1} : Set ℝ) = 0 := by
    rw [Set.insert_eq, MeasureTheory.measure_union_null (by simp) (by simp)]
  have hIcc_diff_null : MeasureTheory.volume (Set.Icc (0 : ℝ) 1 \ Ef) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_)
      (MeasureTheory.measure_union_null hIoo_diff_null hpair_null)
    rcases eq_or_lt_of_le hx.1.1 with rfl | hx0
    · exact Or.inr (Set.mem_insert 0 _)
    · rcases eq_or_lt_of_le hx.1.2 with rfl | hx1
      · exact Or.inr (Set.mem_insert_of_mem 0 (Set.mem_singleton 1))
      · exact Or.inl ⟨⟨hx0, hx1⟩, hx.2⟩
  have hH_null : MeasureTheory.volume H = 0 := by
    refine measure_mono_null (fun x hxH ↦ ?_)
      (MeasureTheory.measure_union_null hP_null hIcc_diff_null)
    by_cases hxEf : x ∈ Ef
    · exact Or.inl (hP_eq ▸ ⟨hxEf, hxH⟩)
    · exact Or.inr ⟨hH_sub hxH, hxEf⟩
  let M : Set ℝ := H ∪ ({0, 1} : Set ℝ)
  have hpair_closed : IsClosed ({0, 1} : Set ℝ) := by
    rw [Set.insert_eq]
    exact isClosed_singleton.union isClosed_singleton
  have hpair_fs : Descriptive.IsBoldfaceSigma0 2 ({0, 1} : Set ℝ) :=
    Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed.mpr
      ⟨fun _ ↦ {0, 1}, fun _ ↦ hpair_closed, (Set.iUnion_const _).symm⟩
  refine ⟨M, fun x hxA ↦ ?_, hH_fs.union hpair_fs,
    MeasureTheory.measure_union_null hH_null hpair_null⟩
  have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := hA hxA
  rcases eq_or_lt_of_le hxIcc.1 with rfl | hx0
  · exact Or.inr (Set.mem_insert 0 _)
  · rcases eq_or_lt_of_le hxIcc.2 with rfl | hx1
    · exact Or.inr (Set.mem_insert_of_mem 0 (Set.mem_singleton 1))
    · obtain ⟨L, hL0, hL⟩ := hf_deriv x hxA
      have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx0, hx1⟩
      have hderiv_x : HasDerivAt f L x := (hasDerivWithinAt_Icc_iff_hasDerivAt hxIoo).mp hL
      have hL_nonneg : 0 ≤ L := hasDerivWithinAt_Icc_nonneg_of_strictMonoOn hf_mono hxIoo hL
      have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg hL0.symm
      have hxP : x ∈ P := ⟨⟨hxIoo, hderiv_x.differentiableAt⟩, by rwa [hderiv_x.deriv]⟩
      rw [hP_eq] at hxP
      exact Or.inl hxP.2

/-! ### 2. Sufficiency: Exhaustion by Closed Null Sets and Dyadic Series -/

private lemma exists_dense_exhaustion_isClosed_null {A M₀ : Set ℝ}
    (hA : A ⊆ Set.Icc (0 : ℝ) 1) (hAM : A ⊆ M₀)
    (hM₀_fs : Descriptive.IsBoldfaceSigma0 2 M₀) (hM₀_null : MeasureTheory.volume M₀ = 0) :
    ∃ (F : ℕ → Set ℝ) (M : Set ℝ),
      (∀ n : ℕ, IsClosed (F n)) ∧
      (∀ n : ℕ, ({0, 1} : Set ℝ) ⊆ F n) ∧
      (∀ n : ℕ, F n ⊆ Set.Icc (0 : ℝ) 1) ∧
      (∀ n : ℕ, MeasureTheory.volume (F n) = 0) ∧
      Monotone F ∧
      M = ⋃ n : ℕ, F n ∧
      Descriptive.IsBoldfaceSigma0 2 M ∧
      M ⊆ Set.Icc (0 : ℝ) 1 ∧
      MeasureTheory.volume M = 0 ∧
      A ⊆ M ∧
      ∀ {x y : ℝ}, 0 ≤ x → x < y → y ≤ 1 → ∃ a ∈ M, a ∈ Set.Ioo x y := by
  obtain ⟨K, hK_closed, rfl⟩ := Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed.mp hM₀_fs
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (Set.Icc (0 : ℝ) 1)
  let B : ℕ → Set ℝ := fun n ↦
    ((K n ∩ Set.Icc (0 : ℝ) 1) ∪ ({0, 1} : Set ℝ)) ∪ {(d n : ℝ)}
  have hpair_closed : IsClosed ({0, 1} : Set ℝ) := by
    rw [Set.insert_eq]
    exact isClosed_singleton.union isClosed_singleton
  have hpair_sub : ({0, 1} : Set ℝ) ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.insert_subset ⟨le_rfl, zero_le_one⟩ (Set.singleton_subset_iff.mpr ⟨zero_le_one, le_rfl⟩)
  have hpair_null : MeasureTheory.volume ({0, 1} : Set ℝ) = 0 := by
    rw [Set.insert_eq, MeasureTheory.measure_union_null (by simp) (by simp)]
  have hB_closed : ∀ n : ℕ, IsClosed (B n) := fun n ↦
    (((hK_closed n).inter isClosed_Icc).union hpair_closed).union isClosed_singleton
  have hB_sub : ∀ n : ℕ, B n ⊆ Set.Icc (0 : ℝ) 1 := fun n ↦
    Set.union_subset (Set.union_subset Set.inter_subset_right hpair_sub)
      (Set.singleton_subset_iff.mpr (d n).2)
  have hB_null : ∀ n : ℕ, MeasureTheory.volume (B n) = 0 := fun n ↦ by
    have hK_null : MeasureTheory.volume (K n ∩ Set.Icc (0 : ℝ) 1) = 0 :=
      measure_mono_null (Set.inter_subset_left.trans (Set.subset_iUnion K n)) hM₀_null
    exact MeasureTheory.measure_union_null
      (MeasureTheory.measure_union_null hK_null hpair_null) (by simp)
  let F : ℕ → Set ℝ := fun n ↦ ⋃ k ∈ Finset.range (n + 1), B k
  let M : Set ℝ := ⋃ n : ℕ, F n
  have hF_closed : ∀ n : ℕ, IsClosed (F n) := fun n ↦
    (Finset.finite_toSet _).isClosed_biUnion fun k _ ↦ hB_closed k
  have hB0_sub_F : ∀ n : ℕ, B 0 ⊆ F n := fun n ↦
    Set.subset_biUnion_of_mem (Finset.mem_range.mpr (Nat.zero_lt_succ n))
  have hF_ends : ∀ n : ℕ, ({0, 1} : Set ℝ) ⊆ F n := fun n ↦
    (Set.subset_union_right.trans Set.subset_union_left).trans (hB0_sub_F n)
  have hF_sub : ∀ n : ℕ, F n ⊆ Set.Icc (0 : ℝ) 1 := fun n ↦
    Set.iUnion₂_subset fun k _ ↦ hB_sub k
  have hF_null : ∀ n : ℕ, MeasureTheory.volume (F n) = 0 := fun n ↦
    (MeasureTheory.measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun k _ ↦ hB_null k
  have hF_mono : Monotone F := fun _ _ hmn ↦
    Set.biUnion_subset_biUnion_left (Finset.range_mono (Nat.add_le_add_right hmn 1))
  have hM_fs : Descriptive.IsBoldfaceSigma0 2 M :=
    Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed.mpr ⟨F, hF_closed, rfl⟩
  have hM_sub : M ⊆ Set.Icc (0 : ℝ) 1 := Set.iUnion_subset hF_sub
  have hM_null : MeasureTheory.volume M = 0 := MeasureTheory.measure_iUnion_null hF_null
  have hAM' : A ⊆ M := by
    intro x hxA
    obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp (hAM hxA)
    have hxB : x ∈ B n :=
      Set.mem_union_left _ (Set.mem_union_left _ ⟨hxn, hA hxA⟩)
    have hxF : x ∈ F n :=
      Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_self n)) hxB
    exact Set.mem_iUnion.mpr ⟨n, hxF⟩
  refine ⟨F, M, hF_closed, hF_ends, hF_sub, hF_null, hF_mono, rfl, hM_fs, hM_sub, hM_null, hAM',
    fun {x y} hx0 hxy hy1 ↦ ?_⟩
  let U : Set ↥(Set.Icc (0 : ℝ) 1) := Subtype.val ⁻¹' Set.Ioo x y
  have hU_open : IsOpen U := isOpen_Ioo.preimage continuous_subtype_val
  have hU_ne : U.Nonempty :=
    ⟨⟨(x + y) / 2, by linarith, by linarith⟩, by dsimp [U]; constructor <;> linarith⟩
  obtain ⟨_, hnU, n, rfl⟩ := hd.inter_open_nonempty U hU_open hU_ne
  have hdn_B : (d n : ℝ) ∈ B n := Set.mem_union_right _ (Set.mem_singleton _)
  have hdn_F : (d n : ℝ) ∈ F n :=
    Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_self n)) hdn_B
  exact ⟨(d n : ℝ), Set.mem_iUnion.mpr ⟨n, hdn_F⟩, hnU⟩

private lemma tail_hasDerivWithinAt_of_mem_F {F : ℕ → Set ℝ} (hF_mono : Monotone F)
    {g : ℕ → ℝ → ℝ} (hg_eq : ∀ n : ℕ, Set.EqOn (g n) id (F n))
    (hg_dist : ∀ n : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1, |g n x - x| ≤ (Metric.infDist x (F n)) ^ 2)
    (hg_mem : ∀ n : ℕ, ∀ x : ℝ, g n x ∈ Set.Icc (0 : ℝ) 1)
    {N : ℕ} {a : ℝ} (ha_FN : a ∈ F N) :
    let w : ℕ → ℝ := fun n ↦ (2 : ℝ)⁻¹ ^ (n + 1)
    let rN : ℝ → ℝ := fun x ↦ ∑' m : ℕ, w (m + N) * g (m + N) x
    let L : ℝ := ∑' m : ℕ, w (m + N)
    0 < L ∧ HasDerivWithinAt rN L (Set.Icc (0 : ℝ) 1) a := by
  intro w rN L
  have hw_pos : ∀ n : ℕ, 0 < w n := fun n ↦ by positivity
  have hw_summable : Summable w := by
    have hgeom : Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) :=
      summable_geometric_of_lt_one (by positivity) (by norm_num)
    simpa [w, pow_succ] using hgeom.mul_right (2 : ℝ)⁻¹
  have hL_summable : Summable (fun m : ℕ ↦ w (m + N)) :=
    hw_summable.comp_injective (add_left_injective N)
  have hL_pos : 0 < L :=
    hL_summable.tsum_pos (fun m ↦ (hw_pos (m + N)).le) 0 (hw_pos (0 + N))
  have hrN_summable : ∀ x : ℝ, Summable (fun m : ℕ ↦ w (m + N) * g (m + N) x) := fun x ↦
    Summable.of_nonneg_of_le
      (fun m ↦ mul_nonneg (hw_pos (m + N)).le (hg_mem (m + N) x).1)
      (fun m ↦ mul_le_of_le_one_right (hw_pos (m + N)).le (hg_mem (m + N) x).2)
      hL_summable
  have h_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖rN x - rN a - L * (x - a)‖ ≤ L * ‖x - a‖ ^ 2 := by
    intro x hx
    have h_diff_eq :
        rN x - rN a - L * (x - a) =
          ∑' m : ℕ, w (m + N) * (g (m + N) x - g (m + N) a - (x - a)) := by
      have h1 : rN x - rN a = ∑' m : ℕ, (w (m + N) * g (m + N) x - w (m + N) * g (m + N) a) :=
        ((hrN_summable x).tsum_sub (hrN_summable a)).symm
      have h2 : L * (x - a) = ∑' m : ℕ, w (m + N) * (x - a) :=
        (hL_summable.tsum_mul_right (x - a)).symm
      rw [h1, h2, ← ((hrN_summable x).sub (hrN_summable a)).tsum_sub
        (hL_summable.mul_right (x - a))]
      refine tsum_congr fun m ↦ ?_
      ring
    have h_term : ∀ m : ℕ,
        ‖w (m + N) * (g (m + N) x - g (m + N) a - (x - a))‖ ≤ w (m + N) * ‖x - a‖ ^ 2 := by
      intro m
      have ha_Fk : a ∈ F (m + N) := hF_mono (Nat.le_add_left N m) ha_FN
      have hga : g (m + N) a = a := hg_eq (m + N) ha_Fk
      have hdist_le : Metric.infDist x (F (m + N)) ≤ ‖x - a‖ := by
        simpa [Real.dist_eq, Real.norm_eq_abs] using Metric.infDist_le_dist_of_mem ha_Fk
      have hsq_le : (Metric.infDist x (F (m + N))) ^ 2 ≤ ‖x - a‖ ^ 2 :=
        pow_le_pow_left₀ Metric.infDist_nonneg hdist_le 2
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos (m + N)), hga]
      have hsub_eq : g (m + N) x - a - (x - a) = g (m + N) x - x := by ring
      rw [hsub_eq]
      exact mul_le_mul_of_nonneg_left ((hg_dist (m + N) x hx).trans hsq_le) (hw_pos (m + N)).le
    rw [h_diff_eq]
    have h_maj_summable : Summable (fun m : ℕ ↦ w (m + N) * ‖x - a‖ ^ 2) :=
      hL_summable.mul_right (‖x - a‖ ^ 2)
    have h_sum_term :
        Summable (fun m : ℕ ↦ ‖w (m + N) * (g (m + N) x - g (m + N) a - (x - a))‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) h_term h_maj_summable
    calc ‖∑' m : ℕ, w (m + N) * (g (m + N) x - g (m + N) a - (x - a))‖
        ≤ ∑' m : ℕ, ‖w (m + N) * (g (m + N) x - g (m + N) a - (x - a))‖ :=
          norm_tsum_le_tsum_norm h_sum_term
      _ ≤ ∑' m : ℕ, w (m + N) * ‖x - a‖ ^ 2 :=
          Summable.tsum_le_tsum h_term h_sum_term h_maj_summable
      _ = L * ‖x - a‖ ^ 2 := hL_summable.tsum_mul_right (‖x - a‖ ^ 2)
  refine ⟨hL_pos, ?_⟩
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hδ_pos : 0 < c / L := div_pos hc hL_pos
  have hball : Metric.ball a (c / L) ∈ 𝓝[Set.Icc (0 : ℝ) 1] a :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds a hδ_pos)
  filter_upwards [self_mem_nhdsWithin, hball] with x hxIcc hxball
  have hx_lt : ‖x - a‖ < c / L := by
    simpa [Metric.mem_ball, dist_eq_norm] using hxball
  have hLx_le : L * ‖x - a‖ ≤ c := by
    have hlt := (mul_lt_mul_iff_of_pos_left hL_pos).mpr hx_lt
    rw [mul_div_cancel₀ c hL_pos.ne'] at hlt
    exact hlt.le
  calc ‖rN x - rN a - (x - a) • L‖
      = ‖rN x - rN a - L * (x - a)‖ := by rw [smul_eq_mul, mul_comm]
    _ ≤ L * ‖x - a‖ ^ 2 := h_bound x hxIcc
    _ = (L * ‖x - a‖) * ‖x - a‖ := by ring
    _ ≤ c * ‖x - a‖ := mul_le_mul_of_nonneg_right hLx_le (norm_nonneg _)

/-- Sufficiency in the characterization of sets of nonzero finite differentiability of increasing
singular functions on `[0, 1]`: if `A ⊆ Set.Icc 0 1` is contained in a Lebesgue-null $F_\sigma$
subset of `ℝ`, then there exists a strictly increasing singular function `f` on `Set.Icc 0 1`
having a nonzero finite derivative within `Set.Icc 0 1` at every point of `A`. -/
theorem exists_strictMonoOn_isSingularOn_of_subset_isBoldfaceSigma0_null
    {A : Set ℝ} (hA : A ⊆ Set.Icc (0 : ℝ) 1)
    {M₀ : Set ℝ} (hAM : A ⊆ M₀) (hM₀_fs : Descriptive.IsBoldfaceSigma0 2 M₀)
    (hM₀_null : MeasureTheory.volume M₀ = 0) :
    ∃ f : ℝ → ℝ, StrictMonoOn f (Set.Icc (0 : ℝ) 1) ∧ IsSingularOn f (Set.Icc (0 : ℝ) 1) ∧
      ∀ x ∈ A, ∃ L : ℝ, L ≠ 0 ∧ HasDerivWithinAt f L (Set.Icc (0 : ℝ) 1) x := by
  classical
  obtain ⟨F, M, hF_closed, hF_ends, hF_sub, hF_null, hF_mono, hM_eq, hM_fs, hM_sub, hM_null,
    hAM', hM_dense⟩ := exists_dense_exhaustion_isClosed_null hA hAM hM₀_fs hM₀_null
  let Mn : ℕ → Set ℝ := fun n ↦ M \ F n
  have hMn_sub : ∀ n : ℕ, Mn n ⊆ Set.Ioo (0 : ℝ) 1 \ F n := by
    intro n x hx
    have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := hM_sub hx.1
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hx.2 (hF_ends n (Set.mem_insert 0 _))
    have hx1 : x ≠ 1 := by
      rintro rfl
      exact hx.2 (hF_ends n (Set.mem_insert_of_mem 0 (Set.mem_singleton 1)))
    exact ⟨⟨lt_of_le_of_ne hxIcc.1 hx0.symm, lt_of_le_of_ne hxIcc.2 hx1⟩, hx.2⟩
  have hMn_fs : ∀ n : ℕ, Descriptive.IsBoldfaceSigma0 2 (Mn n) := fun n ↦
    hM_fs.inter (Descriptive.isBoldfaceSigma0_one_iff.mpr (hF_closed n).isOpen_compl).succ
  have hMn_null : ∀ n : ℕ, MeasureTheory.volume (Mn n) = 0 := fun n ↦
    measure_mono_null Set.sdiff_subset hM_null
  have hg_ex : ∀ n : ℕ,
      ∃ g : ℝ → ℝ, Monotone g ∧ Continuous g ∧
        (∀ x ≤ 0, g x = 0) ∧ (∀ x ≥ 1, g x = 1) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1, g x ∈ Set.Icc (0 : ℝ) 1) ∧
        IsSingularOn g (Set.Icc (0 : ℝ) 1) ∧
        Set.EqOn g id (F n) ∧
        (∀ z ∈ Mn n, HasDerivWithinAt g 0 (Set.Icc (0 : ℝ) 1) z) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1, |g x - x| ≤ (Metric.infDist x (F n)) ^ 2) := fun n ↦
    exists_monotone_singularOn_Icc_eqOn_id_infDist_sq
      (hF_ends n) (hF_sub n) (hF_closed n) (hF_null n) (hMn_sub n) (hMn_fs n) (hMn_null n)
  let g : ℕ → ℝ → ℝ := fun n ↦ Classical.choose (hg_ex n)
  have hg_mono : ∀ n : ℕ, Monotone (g n) := fun n ↦ (Classical.choose_spec (hg_ex n)).1
  have hg_cont : ∀ n : ℕ, Continuous (g n) := fun n ↦ (Classical.choose_spec (hg_ex n)).2.1
  have hg_zero : ∀ n : ℕ, g n 0 = 0 := fun n ↦ (Classical.choose_spec (hg_ex n)).2.2.1 0 le_rfl
  have hg_one : ∀ n : ℕ, g n 1 = 1 := fun n ↦ (Classical.choose_spec (hg_ex n)).2.2.2.1 1 le_rfl
  have hg_Icc : ∀ n : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1, g n x ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
    (Classical.choose_spec (hg_ex n)).2.2.2.2.1
  have hg_sing : ∀ n : ℕ, IsSingularOn (g n) (Set.Icc (0 : ℝ) 1) := fun n ↦
    (Classical.choose_spec (hg_ex n)).2.2.2.2.2.1
  have hg_eq : ∀ n : ℕ, Set.EqOn (g n) id (F n) := fun n ↦
    (Classical.choose_spec (hg_ex n)).2.2.2.2.2.2.1
  have hg_deriv : ∀ n : ℕ, ∀ z ∈ Mn n, HasDerivWithinAt (g n) 0 (Set.Icc (0 : ℝ) 1) z := fun n ↦
    (Classical.choose_spec (hg_ex n)).2.2.2.2.2.2.2.1
  have hg_dist : ∀ n : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1, |g n x - x| ≤ (Metric.infDist x (F n)) ^ 2 :=
    fun n ↦ (Classical.choose_spec (hg_ex n)).2.2.2.2.2.2.2.2
  have hg_mem_all : ∀ n : ℕ, ∀ x : ℝ, g n x ∈ Set.Icc (0 : ℝ) 1 := by
    intro n x
    rcases le_total x 0 with hx0 | hx0
    · dsimp only [g]
      rw [(Classical.choose_spec (hg_ex n)).2.2.1 x hx0]
      exact ⟨le_rfl, zero_le_one⟩
    · rcases le_total x 1 with hx1 | hx1
      · exact hg_Icc n x ⟨hx0, hx1⟩
      · dsimp only [g]
        rw [(Classical.choose_spec (hg_ex n)).2.2.2.1 x hx1]
        exact ⟨zero_le_one, le_rfl⟩
  let w : ℕ → ℝ := fun n ↦ (2 : ℝ)⁻¹ ^ (n + 1)
  have hw_pos : ∀ n : ℕ, 0 < w n := fun n ↦ by positivity
  have hw_summable : Summable w := by
    have hgeom : Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) :=
      summable_geometric_of_lt_one (by positivity) (by norm_num)
    simpa [w, pow_succ] using hgeom.mul_right (2 : ℝ)⁻¹
  have hw_tsum : ∑' n : ℕ, w n = 1 := by
    simp_rw [w, pow_succ, tsum_mul_right,
      tsum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num)]
    norm_num
  let f : ℝ → ℝ := fun x ↦ ∑' n : ℕ, w n * g n x
  have hf_hasSum : ∀ x : ℝ, HasSum (fun n : ℕ ↦ w n * g n x) (f x) := fun x ↦
    (Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (hw_pos n).le (hg_mem_all n x).1)
      (fun n ↦ mul_le_of_le_one_right (hw_pos n).le (hg_mem_all n x).2)
      hw_summable).hasSum
  have hf_cont : Continuous f :=
    continuous_tsum (fun n ↦ continuous_const.mul (hg_cont n)) hw_summable fun n x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos n), abs_of_nonneg (hg_mem_all n x).1]
      exact mul_le_of_le_one_right (hw_pos n).le (hg_mem_all n x).2
  have hf_mono : Monotone f := fun x y hxy ↦
    (hf_hasSum x).summable.tsum_le_tsum
      (fun n ↦ mul_le_mul_of_nonneg_left (hg_mono n hxy) (hw_pos n).le)
      (hf_hasSum y).summable
  have hf_zero : f 0 = 0 := by simp [f, hg_zero]
  have hf_one : f 1 = 1 := by simp [f, hg_one, hw_tsum]
  have hf_sing : IsSingularOn f (Set.Icc (0 : ℝ) 1) := by
    refine (isSingularOn_Icc_iff_ae_hasDerivAt zero_lt_one).mpr
      ⟨hf_cont.continuousOn, ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩, ?_⟩
    · rw [hf_zero, hf_one]
      exact zero_ne_one
    · refine ae_hasDerivAt_tsum_zero_of_monotone_of_ae_hasDerivAt_zero
        (fun n ↦ (hg_mono n).const_mul (hw_pos n).le) hf_hasSum fun n ↦ ?_
      filter_upwards [(hg_sing n).ae_hasDerivAt_Ioo zero_lt_one] with x hx
      simpa using hx.const_mul (w n)
  have hf_deriv_M : ∀ a ∈ M, ∃ L : ℝ, 0 < L ∧ HasDerivWithinAt f L (Set.Icc (0 : ℝ) 1) a := by
    intro a haM
    have ha_ex : ∃ n : ℕ, a ∈ F n := Set.mem_iUnion.mp (hM_eq ▸ haM)
    let N : ℕ := Nat.find ha_ex
    have hN_mem : a ∈ F N := Nat.find_spec ha_ex
    have hN_min : ∀ k < N, a ∉ F k := fun k hk ↦ Nat.find_min ha_ex hk
    let sN : ℝ → ℝ := fun x ↦ ∑ k ∈ Finset.range N, w k * g k x
    let rN : ℝ → ℝ := fun x ↦ ∑' m : ℕ, w (m + N) * g (m + N) x
    have hf_split : f = fun x ↦ sN x + rN x := by
      ext x
      exact ((hf_hasSum x).summable.sum_add_tsum_nat_add N).symm
    have hsN_deriv : HasDerivWithinAt sN 0 (Set.Icc (0 : ℝ) 1) a := by
      have hsN_raw := HasDerivWithinAt.fun_sum fun k hk ↦
        (hg_deriv k a ⟨haM, hN_min k (Finset.mem_range.mp hk)⟩).const_mul (w k)
      simpa [sN] using hsN_raw
    obtain ⟨hL_pos, hrN_deriv⟩ :=
      tail_hasDerivWithinAt_of_mem_F hF_mono hg_eq hg_dist hg_mem_all hN_mem
    refine ⟨_, hL_pos, ?_⟩
    rw [hf_split]
    simpa only [zero_add] using hsN_deriv.fun_add hrN_deriv
  have hf_strictMono : StrictMonoOn f (Set.Icc (0 : ℝ) 1) := by
    intro x hx y hy hxy
    obtain ⟨a, haM, haIoo⟩ := hM_dense hx.1 hxy hy.2
    have haIoo' : x < a ∧ a < y := haIoo
    obtain ⟨L, hL_pos, hL⟩ := hf_deriv_M a haM
    have ha01 : a ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_lt hx.1 haIoo'.1, lt_of_lt_of_le haIoo'.2 hy.2⟩
    have hderiv : HasDerivAt f L a := (hasDerivWithinAt_Icc_iff_hasDerivAt ha01).mp hL
    let u : ℕ → ℝ := fun n ↦ (y - a) / ((n : ℝ) + 2)
    have hu_pos : ∀ n : ℕ, 0 < u n := fun n ↦ div_pos (sub_pos.mpr haIoo'.2) (by positivity)
    have hu_lt : ∀ n : ℕ, u n < y - a := fun n ↦ by
      dsimp [u]
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [haIoo'.2]
    have hu_tendsto : Tendsto u atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [u, div_eq_mul_inv] using tendsto_const_nhds.mul hinv
    have hu_nhds : Tendsto u atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tendsto
        (Eventually.of_forall fun n ↦ (hu_pos n).ne')
    have hslope := hderiv.tendsto_slope_zero.comp hu_nhds
    obtain ⟨n, hn⟩ := eventually_atTop.mp (hslope.eventually (Ioi_mem_nhds hL_pos))
    have hpos_slope : 0 < (u n)⁻¹ * (f (a + u n) - f a) := by
      simpa [smul_eq_mul] using hn n le_rfl
    have hu_pos_n : 0 < u n := hu_pos n
    have hfa_lt : f a < f (a + u n) := by
      have hdiff_pos : 0 < f (a + u n) - f a :=
        pos_of_mul_pos_right hpos_slope (inv_nonneg.mpr hu_pos_n.le)
      linarith
    calc f x ≤ f a := hf_mono haIoo'.1.le
      _ < f (a + u n) := hfa_lt
      _ ≤ f y := hf_mono (by linarith [hu_lt n])
  refine ⟨f, hf_strictMono, hf_sing, fun x hxA ↦ ?_⟩
  obtain ⟨L, hL_pos, hL⟩ := hf_deriv_M x (hAM' hxA)
  exact ⟨L, hL_pos.ne', hL⟩

/-! ### 3. Main Equivalence -/

/-- For a subset `A ⊆ Set.Icc 0 1`, there exists a strictly increasing continuous singular
function `f` on `Set.Icc 0 1` having a nonzero finite derivative within `Set.Icc 0 1` at every
point of `A` if and only if `A` is a subset of a Lebesgue-null $F_\sigma$ set. -/
theorem exists_strictMonoOn_isSingularOn_iff_subset_isBoldfaceSigma0_null
    {A : Set ℝ} (hA : A ⊆ Set.Icc (0 : ℝ) 1) :
    (∃ f : ℝ → ℝ, StrictMonoOn f (Set.Icc (0 : ℝ) 1) ∧ IsSingularOn f (Set.Icc (0 : ℝ) 1) ∧
      ∀ x ∈ A, ∃ L : ℝ, L ≠ 0 ∧ HasDerivWithinAt f L (Set.Icc (0 : ℝ) 1) x) ↔
    (∃ M : Set ℝ, A ⊆ M ∧ Descriptive.IsBoldfaceSigma0 2 M ∧ MeasureTheory.volume M = 0) :=
  ⟨fun ⟨_, hf_mono, hf_sing, hf_deriv⟩ ↦
      exists_strictMonoOn_isSingularOn_imp_subset_isBoldfaceSigma0_null hA hf_mono hf_sing hf_deriv,
    fun ⟨_, hAM, hM_fs, hM_null⟩ ↦
      exists_strictMonoOn_isSingularOn_of_subset_isBoldfaceSigma0_null hA hAM hM_fs hM_null⟩

/-- Closed-interval variant of the main theorem: for `A ⊆ Set.Icc 0 1`, existence of a strictly
increasing continuous singular function on `Set.Icc 0 1` with nonzero finite derivative at every
point of `A` is equivalent to `A` being contained in a Lebesgue-null $F_\sigma$ subset
`M ⊆ Set.Icc 0 1`. -/
theorem exists_strictMonoOn_isSingularOn_iff_subset_isBoldfaceSigma0_Icc_null
    {A : Set ℝ} (hA : A ⊆ Set.Icc (0 : ℝ) 1) :
    (∃ f : ℝ → ℝ, StrictMonoOn f (Set.Icc (0 : ℝ) 1) ∧ IsSingularOn f (Set.Icc (0 : ℝ) 1) ∧
      ∀ x ∈ A, ∃ L : ℝ, L ≠ 0 ∧ HasDerivWithinAt f L (Set.Icc (0 : ℝ) 1) x) ↔
    (∃ M : Set ℝ, A ⊆ M ∧ M ⊆ Set.Icc (0 : ℝ) 1 ∧
      Descriptive.IsBoldfaceSigma0 2 M ∧ MeasureTheory.volume M = 0) := by
  rw [exists_strictMonoOn_isSingularOn_iff_subset_isBoldfaceSigma0_null hA]
  constructor
  · rintro ⟨M, hAM, hM_fs, hM_null⟩
    refine ⟨M ∩ Set.Icc (0 : ℝ) 1, Set.subset_inter hAM hA, Set.inter_subset_right,
      hM_fs.inter (isBoldfaceSigma0_two_of_isClosed isClosed_Icc),
      measure_mono_null Set.inter_subset_left hM_null⟩
  · rintro ⟨M, hAM, _, hM_fs, hM_null⟩
    exact ⟨M, hAM, hM_fs, hM_null⟩

end Papers.arxiv_2111_14519
