module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleftherios N. Nikolidakis, Andreas G.
   Tolias, "An alternative approach to sharp $L^1$ estimates for the dyadic maximal operator",
   arXiv:2104.03585 (v2), https://arxiv.org/abs/2104.03585. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03585.MainTheorem1
public import Papers.arxiv_2104_03585.MainTheorem2

/-!
# Intended-Domain Witnesses and Source Erratum Verification

This module constructs the classical binary dyadic tree on the unit interval $[0, 1]$ equipped
with normalized Lebesgue measure to verify joint non-vacuity of the main definitions and
theorems (`Theorem \ref{T1}`, `Theorem \ref{T2}`, `Theorem \ref{T3}`) of Nikolidakis–Tolias
(`arXiv:2104.03585v2`), and provides compiling counterexamples for the boundary condition
$M_1 = f > M_2 \ge 0$ in `Theorem \ref{T1}` and `Proposition \ref{pr1}` (see `README.md`
`## Formalization Notes`).

## Main declarations

* `Papers.arxiv_2104_03585.unitIntervalMeasure`: Lebesgue measure restricted to $[0, 1]$.
* `Papers.arxiv_2104_03585.classicalDyadicTree`: the standard binary dyadic interval tree on
  $([0, 1], \mathcal{B}([0, 1]), \lambda|_{[0, 1]})$.
* `Papers.arxiv_2104_03585.classicalDyadicTree_nonvacuous_sharp_values`:
  non-vacuity and sharp value evaluation of `Theorem \ref{T1}` and `Theorem \ref{T2}` on
  `classicalDyadicTree`.
* `Papers.arxiv_2104_03585.hardyAdmissibleClass_eq_empty_of_eq_left`:
  emptiness of $\mathcal{A}(f, f, M_2)$ when $M_2 < f$.
* `Papers.arxiv_2104_03585.admissibleClassWithEssInf_eq_empty_of_eq_left`:
  emptiness of $\mathcal{C}_{X,\mathcal{T}}(f, f, M_2)$ when $M_2 < f$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology intervalIntegral
open scoped ENNReal NNReal

namespace Papers.arxiv_2104_03585

section ClassicalDyadicTree

/-- Normalized Lebesgue measure on the unit interval $[0, 1]$. -/
noncomputable def unitIntervalMeasure : Measure (Icc (0 : ℝ) 1) :=
  Measure.comap Subtype.val volume

lemma measurableEmbedding_Icc_unit :
    MeasurableEmbedding (Subtype.val : Icc (0 : ℝ) 1 → ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_Icc

lemma isProbabilityMeasure_unitInterval :
    IsProbabilityMeasure unitIntervalMeasure where
  measure_univ := by
    dsimp [unitIntervalMeasure]
    rw [measurableEmbedding_Icc_unit.comap_apply, image_univ, Subtype.range_coe,
      Real.volume_Icc]
    norm_num

lemma isAtomless_unitInterval : IsAtomless unitIntervalMeasure := by
  have : IsProbabilityMeasure unitIntervalMeasure := isProbabilityMeasure_unitInterval
  refine isAtomless_iff_nullSingletonClass.mpr ⟨fun x ↦ ?_⟩
  dsimp [unitIntervalMeasure]
  rw [measurableEmbedding_Icc_unit.comap_apply, image_singleton, Real.volume_singleton]

/-- The $k$-th binary dyadic subinterval $[k / 2^n, (k + 1) / 2^n] \subseteq [0, 1]$ at
generation $n$. -/
def dyadicCell (n k : ℕ) : Set (Icc (0 : ℝ) 1) :=
  {x : Icc (0 : ℝ) 1 | (k : ℝ) / (2 : ℝ) ^ n ≤ x.1 ∧ x.1 ≤ ((k : ℝ) + 1) / (2 : ℝ) ^ n}

lemma measurableSet_dyadicCell (n k : ℕ) : MeasurableSet (dyadicCell n k) :=
  (measurableSet_le measurable_const continuous_subtype_val.measurable).inter
    (measurableSet_le continuous_subtype_val.measurable measurable_const)

lemma dyadicCell_zero_zero : dyadicCell 0 0 = univ := by
  ext x
  simp only [dyadicCell, Nat.cast_zero, pow_zero, div_one, zero_add, mem_ofPred_eq,
    mem_univ, iff_true]
  exact x.2

lemma unitIntervalMeasure_dyadicCell {n k : ℕ} (hk : k < 2 ^ n) :
    unitIntervalMeasure (dyadicCell n k) = ENNReal.ofReal (1 / (2 : ℝ) ^ n) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hk_real : (k : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.succ_le_of_lt hk
  have ha0 : (0 : ℝ) ≤ (k : ℝ) / (2 : ℝ) ^ n := by positivity
  have hb1 : ((k : ℝ) + 1) / (2 : ℝ) ^ n ≤ 1 := (div_le_one hpow).mpr hk_real
  have hab : (k : ℝ) / (2 : ℝ) ^ n ≤ ((k : ℝ) + 1) / (2 : ℝ) ^ n := by
    gcongr; linarith
  have himg : Subtype.val '' dyadicCell n k =
      Icc ((k : ℝ) / (2 : ℝ) ^ n) (((k : ℝ) + 1) / (2 : ℝ) ^ n) := by
    ext y
    simp only [dyadicCell, mem_image, mem_ofPred_eq, Subtype.exists, mem_Icc]
    refine ⟨fun ⟨_, _, h, rfl⟩ ↦ h, fun hy ↦ ?_⟩
    exact ⟨y, ⟨ha0.trans hy.1, hy.2.trans hb1⟩, hy, rfl⟩
  dsimp [unitIntervalMeasure]
  rw [measurableEmbedding_Icc_unit.comap_apply, himg, Real.volume_Icc]
  congr 1; ring

lemma dyadicCell_injective {n₁ k₁ n₂ k₂ : ℕ} (hk₁ : k₁ < 2 ^ n₁) (hk₂ : k₂ < 2 ^ n₂)
    (heq : dyadicCell n₁ k₁ = dyadicCell n₂ k₂) : n₁ = n₂ ∧ k₁ = k₂ := by
  have hvol : unitIntervalMeasure (dyadicCell n₁ k₁) = unitIntervalMeasure (dyadicCell n₂ k₂) :=
    congrArg unitIntervalMeasure heq
  rw [unitIntervalMeasure_dyadicCell hk₁, unitIntervalMeasure_dyadicCell hk₂,
    ENNReal.ofReal_eq_ofReal_iff (show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ n₁ by positivity)
      (show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ n₂ by positivity)] at hvol
  have hn : n₁ = n₂ := by
    have hpow_eq : (2 : ℝ) ^ n₁ = (2 : ℝ) ^ n₂ := by
      have h1 : (0 : ℝ) < (2 : ℝ) ^ n₁ := by positivity
      have h2 : (0 : ℝ) < (2 : ℝ) ^ n₂ := by positivity
      field_simp [h1.ne', h2.ne'] at hvol
      exact hvol.symm
    exact Nat.pow_right_injective (show 2 ≤ 2 from le_rfl) (by exact_mod_cast hpow_eq)
  subst hn
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n₁ := by positivity
  have hk₁_r : (k₁ : ℝ) + 1 ≤ (2 : ℝ) ^ n₁ := by exact_mod_cast Nat.succ_le_of_lt hk₁
  have hk₂_r : (k₂ : ℝ) + 1 ≤ (2 : ℝ) ^ n₁ := by exact_mod_cast Nat.succ_le_of_lt hk₂
  let x₁ : Icc (0 : ℝ) 1 := ⟨(k₁ : ℝ) / (2 : ℝ) ^ n₁,
    ⟨by positivity, (div_le_one hpow).mpr (by linarith)⟩⟩
  let x₂ : Icc (0 : ℝ) 1 := ⟨(k₂ : ℝ) / (2 : ℝ) ^ n₁,
    ⟨by positivity, (div_le_one hpow).mpr (by linarith)⟩⟩
  have hx₁ : x₁ ∈ dyadicCell n₁ k₁ :=
    ⟨le_rfl, (div_le_div_iff_of_pos_right hpow).mpr (by linarith)⟩
  have hx₂ : x₂ ∈ dyadicCell n₁ k₂ :=
    ⟨le_rfl, (div_le_div_iff_of_pos_right hpow).mpr (by linarith)⟩
  rw [heq] at hx₁
  rw [← heq] at hx₂
  have hle1 : (k₂ : ℝ) ≤ (k₁ : ℝ) := (div_le_div_iff_of_pos_right hpow).mp hx₁.1
  have hle2 : (k₁ : ℝ) ≤ (k₂ : ℝ) := (div_le_div_iff_of_pos_right hpow).mp hx₂.1
  have hk_eq : k₁ = k₂ := Nat.le_antisymm (by exact_mod_cast hle2) (by exact_mod_cast hle1)
  exact ⟨rfl, hk_eq⟩

/-- The children correspondence for the classical binary dyadic tree on $[0, 1]$. -/
noncomputable def dyadicChildren (I : Set (Icc (0 : ℝ) 1)) : Set (Set (Icc (0 : ℝ) 1)) :=
  by
    classical
    exact if h : ∃ p : ℕ × ℕ, p.2 < 2 ^ p.1 ∧ I = dyadicCell p.1 p.2 then
      let p := Classical.choose h
      {dyadicCell (p.1 + 1) (2 * p.2), dyadicCell (p.1 + 1) (2 * p.2 + 1)}
    else ∅

lemma dyadicChildren_dyadicCell {n k : ℕ} (hk : k < 2 ^ n) :
    dyadicChildren (dyadicCell n k) =
      {dyadicCell (n + 1) (2 * k), dyadicCell (n + 1) (2 * k + 1)} := by
  classical
  have hex : ∃ p : ℕ × ℕ, p.2 < 2 ^ p.1 ∧ dyadicCell n k = dyadicCell p.1 p.2 :=
    ⟨(n, k), hk, rfl⟩
  simp only [dyadicChildren, hex, ↓reduceDIte]
  obtain ⟨h1, h2⟩ := dyadicCell_injective hk (Classical.choose_spec hex).1
    (Classical.choose_spec hex).2
  rw [← h1, ← h2]

lemma treeLevel_dyadicChildren (n : ℕ) :
    treeLevel dyadicChildren n = {I | ∃ k < 2 ^ n, I = dyadicCell n k} := by
  induction n with
  | zero =>
    ext I
    simp only [treeLevel_zero, pow_zero, Nat.lt_one_iff, exists_eq_left,
      dyadicCell_zero_zero, mem_singleton_iff, mem_ofPred_eq]
  | succ n ih =>
    ext I
    simp only [treeLevel_succ, ih, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨J, ⟨k, hk, rfl⟩, hIJ⟩
      rw [dyadicChildren_dyadicCell hk] at hIJ
      simp only [mem_insert_iff, mem_singleton_iff] at hIJ
      rcases hIJ with rfl | rfl
      · exact ⟨2 * k, by rw [pow_succ']; omega, rfl⟩
      · exact ⟨2 * k + 1, by rw [pow_succ']; omega, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      refine ⟨dyadicCell n (m / 2), ⟨m / 2, ?_, rfl⟩, ?_⟩
      · rw [pow_succ'] at hm; omega
      · rw [dyadicChildren_dyadicCell (show m / 2 < 2 ^ n by rw [pow_succ'] at hm; omega)]
        simp only [mem_insert_iff, mem_singleton_iff]
        rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · left; congr 1; omega
        · right; congr 1; omega

/-- Helper constructor for the classical binary dyadic tree on $([0, 1], \lambda|_{[0, 1]})$. -/
noncomputable def classicalDyadicTreeOf
    (_ : IsProbabilityMeasure unitIntervalMeasure) (_ : IsAtomless unitIntervalMeasure) :
    MeasurableTree unitIntervalMeasure where
  sets := ⋃ n : ℕ, treeLevel dyadicChildren n
  children := dyadicChildren
  measurableSet' I hI := by
    rw [mem_iUnion] at hI
    obtain ⟨n, hn⟩ := hI
    rw [treeLevel_dyadicChildren] at hn
    obtain ⟨k, _, rfl⟩ := hn
    exact measurableSet_dyadicCell n k
  univ_mem := by
    refine mem_iUnion.mpr ⟨0, ?_⟩
    rw [treeLevel_zero, mem_singleton_iff]
  pos_measure I hI := by
    rw [mem_iUnion] at hI
    obtain ⟨n, hn⟩ := hI
    rw [treeLevel_dyadicChildren] at hn
    obtain ⟨k, hk, rfl⟩ := hn
    rw [unitIntervalMeasure_dyadicCell hk]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  children_subset I hI := by
    rw [mem_iUnion] at hI
    obtain ⟨n, hn⟩ := hI
    rw [treeLevel_dyadicChildren] at hn
    obtain ⟨k, hk, rfl⟩ := hn
    rw [dyadicChildren_dyadicCell hk]
    intro J hJ
    refine mem_iUnion.mpr ⟨n + 1, ?_⟩
    rw [treeLevel_dyadicChildren]
    simp only [mem_insert_iff, mem_singleton_iff] at hJ
    rcases hJ with rfl | rfl
    · exact ⟨2 * k, by rw [pow_succ']; omega, rfl⟩
    · exact ⟨2 * k + 1, by rw [pow_succ']; omega, rfl⟩
  children_countable I hI := by
    rw [mem_iUnion] at hI
    obtain ⟨n, hn⟩ := hI
    rw [treeLevel_dyadicChildren] at hn
    obtain ⟨k, hk, rfl⟩ := hn
    rw [dyadicChildren_dyadicCell hk]
    exact (Set.finite_singleton _).insert _ |>.countable
  two_le_children I hI := by
    rw [mem_iUnion] at hI
    obtain ⟨n, hn⟩ := hI
    rw [treeLevel_dyadicChildren] at hn
    obtain ⟨k, hk, rfl⟩ := hn
    rw [dyadicChildren_dyadicCell hk]
    refine ⟨dyadicCell (n + 1) (2 * k), mem_insert _ _,
      dyadicCell (n + 1) (2 * k + 1), mem_insert_of_mem _ (mem_singleton _), fun heq ↦ ?_⟩
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
    have hk_r : (k : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.succ_le_of_lt hk
    let x₀ : Icc (0 : ℝ) 1 := ⟨((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1),
      ⟨by positivity, (div_le_one hpow).mpr (by
        push_cast; rw [pow_succ']; linarith)⟩⟩
    have hx₀ : x₀ ∈ dyadicCell (n + 1) (2 * k) :=
      ⟨le_rfl, (div_le_div_iff_of_pos_right hpow).mpr (by linarith)⟩
    rw [heq] at hx₀
    have hle : ((2 * k + 1 : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) :=
      (div_le_div_iff_of_pos_right hpow).mp hx₀.1
    push_cast at hle; linarith
  children_pairwise_aeDisjoint I hI := by
    have hnull : NullSingletonClass unitIntervalMeasure :=
      isAtomless_iff_nullSingletonClass.mp isAtomless_unitInterval
    rw [mem_iUnion] at hI
    obtain ⟨n, hn⟩ := hI
    rw [treeLevel_dyadicChildren] at hn
    obtain ⟨k, hk, rfl⟩ := hn
    rw [dyadicChildren_dyadicCell hk]
    intro J₁ hJ₁ J₂ hJ₂ hne
    simp only [mem_insert_iff, mem_singleton_iff] at hJ₁ hJ₂
    have hinter_null : unitIntervalMeasure
        (dyadicCell (n + 1) (2 * k) ∩ dyadicCell (n + 1) (2 * k + 1)) = 0 := by
      have hsub : dyadicCell (n + 1) (2 * k) ∩ dyadicCell (n + 1) (2 * k + 1) ⊆
          {x : Icc (0 : ℝ) 1 | x.1 = ((2 * k : ℝ) + 1) / (2 : ℝ) ^ (n + 1)} := by
        rintro x ⟨h1, h2⟩
        simp only [dyadicCell, mem_ofPred_eq] at h1 h2 ⊢
        push_cast at h1 h2
        linarith [h1.2, h2.1]
      refine nonpos_iff_eq_zero.mp ((measure_mono hsub).trans ?_)
      have hpow : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
      have hk_r : (k : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.succ_le_of_lt hk
      let mid : Icc (0 : ℝ) 1 := ⟨((2 * k : ℝ) + 1) / (2 : ℝ) ^ (n + 1),
        ⟨by positivity, (div_le_one hpow).mpr (by rw [pow_succ']; linarith)⟩⟩
      have hset : {x : Icc (0 : ℝ) 1 | x.1 = ((2 * k : ℝ) + 1) / (2 : ℝ) ^ (n + 1)} = {mid} := by
        ext x; simp [Subtype.ext_iff, mid]
      rw [hset]
      exact (hnull.measure_singleton mid).le
    rcases hJ₁ with rfl | rfl <;> rcases hJ₂ with rfl | rfl
    · exact (hne rfl).elim
    · exact hinter_null
    · rwa [AEDisjoint, inter_comm]
    · exact (hne rfl).elim
  sUnion_children I hI := by
    rw [mem_iUnion] at hI
    obtain ⟨n, hn⟩ := hI
    rw [treeLevel_dyadicChildren] at hn
    obtain ⟨k, hk, rfl⟩ := hn
    rw [dyadicChildren_dyadicCell hk]
    ext x
    simp only [sUnion_insert, sUnion_singleton, mem_union, dyadicCell, mem_ofPred_eq]
    have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hmid : (((2 * k : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (n + 1) =
        ((k : ℝ) + 1 / 2) / (2 : ℝ) ^ n := by
      push_cast; rw [pow_succ']; ring
    have hmid_r : ((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) =
        ((k : ℝ) + 1 / 2) / (2 : ℝ) ^ n := by
      push_cast; rw [pow_succ']; ring
    have hleft : ((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) = (k : ℝ) / (2 : ℝ) ^ n := by
      push_cast; rw [pow_succ']; ring
    have hright : (((2 * k + 1 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (n + 1) =
        ((k : ℝ) + 1) / (2 : ℝ) ^ n := by
      push_cast; rw [pow_succ']; ring
    rw [hleft, hmid, hmid_r, hright]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.trans ((div_le_div_iff_of_pos_right hpow).mpr (by linarith))⟩
      · exact ⟨((div_le_div_iff_of_pos_right hpow).mpr (by linarith)).trans h1, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases hx : x.1 ≤ ((k : ℝ) + 1 / 2) / (2 : ℝ) ^ n
      · exact Or.inl ⟨h1, hx⟩
      · exact Or.inr ⟨le_of_not_ge hx, h2⟩
  sets_eq_iUnion_level := rfl
  tendsto_iSup_measure_zero := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun _ : ℕ ↦ (0 : ℝ≥0∞)) (h := fun n : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ n))
      tendsto_const_nhds ?_ (fun _ ↦ zero_le) (fun n ↦ ?_)
    · rw [← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.tendsto 0 |>.comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    · refine iSup₂_le fun I hI ↦ ?_
      rw [treeLevel_dyadicChildren] at hI
      obtain ⟨k, hk, rfl⟩ := hI
      rw [unitIntervalMeasure_dyadicCell hk]
      simp only [one_div_pow, le_rfl]

/-- The classical binary dyadic tree $\mathcal{T}$ on $([0, 1], \mathcal{B}([0, 1]), \lambda)$. -/
noncomputable def classicalDyadicTree :
    @MeasurableTree (Icc (0 : ℝ) 1) _ unitIntervalMeasure
      isProbabilityMeasure_unitInterval isAtomless_unitInterval :=
  classicalDyadicTreeOf isProbabilityMeasure_unitInterval isAtomless_unitInterval

/-- Statement of sharp extremal values on `classicalDyadicTree` for `Theorem \ref{T1}` and
`Theorem \ref{T2}` with parameters $M_1 = 4 > f = 2 > M_2 = 1 \ge 0$ and $k = 3/4$. -/
noncomputable def classicalSharpValuesOf
    (_ : IsProbabilityMeasure unitIntervalMeasure) (_ : IsAtomless unitIntervalMeasure) : Prop :=
  (sSup {val : ℝ | ∃ ϕ ∈ AdmissibleClassWithEssInf unitIntervalMeasure 4 2 1,
    val = ∫ x, @dyadicTreeMaximalReal _ _ unitIntervalMeasure
      isProbabilityMeasure_unitInterval isAtomless_unitInterval
      classicalDyadicTree ϕ x ∂unitIntervalMeasure} =
    2 + Real.log 3) ∧
  (sSup {val : ℝ | ∃ ϕ ∈ AdmissibleClass unitIntervalMeasure 4 2,
    ∃ K : Set (Icc (0 : ℝ) 1), MeasurableSet K ∧
    unitIntervalMeasure K = ENNReal.ofReal (3 / 4) ∧
    val = ∫ x in K, @dyadicTreeMaximalReal _ _ unitIntervalMeasure
      isProbabilityMeasure_unitInterval isAtomless_unitInterval
      classicalDyadicTree ϕ x ∂unitIntervalMeasure} =
    2 + 2 * Real.log (3 / 2))

/-- Joint non-vacuity of `AdmissibleClassWithEssInf`, `Theorem \ref{T1}`, and `Theorem \ref{T2}`
on `classicalDyadicTree` with parameters $M_1 = 4 > f = 2 > M_2 = 1 \ge 0$ and $k = 3/4$. -/
theorem classicalDyadicTree_nonvacuous_sharp_values :
    classicalSharpValuesOf isProbabilityMeasure_unitInterval isAtomless_unitInterval := by
  have : IsProbabilityMeasure unitIntervalMeasure := isProbabilityMeasure_unitInterval
  have : IsAtomless unitIntervalMeasure := isAtomless_unitInterval
  refine ⟨?_, ?_⟩
  · have h1 := sSup_integral_dyadicTreeMaximal_withEssInf_eq
      classicalDyadicTree (M₁ := 4) (f := 2) (M₂ := 1) (by norm_num) (by norm_num) (by norm_num)
    norm_num at h1 ⊢
    linarith
  · have h2 := sSup_setIntegral_dyadicTreeMaximal_eq
      classicalDyadicTree (M := 4) (f := 2) (k := 3 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at h2 ⊢
    linarith

end ClassicalDyadicTree

section BoundaryErratumCounterexamples

/-- Counterexample for `Proposition \ref{pr1}` (`arXiv:2104.03585v2`, lines 312 and 339):
when $M_1 = f > M_2 \ge 0$, the Hardy admissible class $\mathcal{A}(f, f, M_2)$ is empty,
because an antitone function on $[0, 1]$ with $g(0) = f$ and $\int_0^1 g(t)\,dt = f$ must
equal $f$ throughout $[0, 1)$, contradicting left-continuity at $1$ when $g(1) = M_2 < f$. -/
theorem hardyAdmissibleClass_eq_empty_of_eq_left {f M₂ : ℝ} (hM₂ : M₂ < f) :
    HardyAdmissibleClass f f M₂ = ∅ := by
  ext g
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨hnonneg, ganti, gleft, _, hg0, hg1, hint⟩
  have hle_f : ∀ t ∈ Icc (0 : ℝ) 1, g t ≤ f := fun t ht ↦
    hg0 ▸ ganti (left_mem_Icc.mpr zero_le_one) ht ht.1
  have hint_Ioc : ∫ t in Ioc (0 : ℝ) 1, g t = f := by
    rwa [intervalIntegral.integral_of_le zero_le_one] at hint
  have hg_aes : AEStronglyMeasurable g (volume.restrict (Ioc (0 : ℝ) 1)) := by
    have hanti_sub : Antitone (fun x : Icc (0 : ℝ) 1 ↦ g x) := fun x y hxy ↦ ganti x.2 y.2 hxy
    have hmeas_ext : Measurable (Function.extend (Subtype.val : Icc (0 : ℝ) 1 → ℝ)
        (fun x : Icc (0 : ℝ) 1 ↦ g x) (fun _ ↦ (0 : ℝ))) :=
      measurableEmbedding_Icc_unit.measurable_extend hanti_sub.measurable measurable_const
    exact hmeas_ext.aemeasurable.aestronglyMeasurable.congr
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
        Subtype.val_injective.extend_apply (fun x : Icc (0 : ℝ) 1 ↦ g x) (fun _ ↦ (0 : ℝ))
          ⟨t, Ioc_subset_Icc_self ht⟩)
  have hg_intOn : IntegrableOn g (Ioc (0 : ℝ) 1) := by
    refine Integrable.mono' (g := fun _ ↦ f) (integrableOn_const (by simp)) hg_aes ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
    rw [Real.norm_of_nonneg (hnonneg t (Ioc_subset_Icc_self ht))]
    exact hle_f t (Ioc_subset_Icc_self ht)
  have hdiff_zero : ∫ t in Ioc (0 : ℝ) 1, (f - g t) = 0 := by
    rw [integral_sub (integrableOn_const (by simp)) hg_intOn, setIntegral_const, smul_eq_mul,
      Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal zero_le_one, one_mul,
      hint_Ioc, sub_self]
  have hae_eq : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)), g t = f := by
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
        sub_nonneg.mpr (hle_f t (Ioc_subset_Icc_self ht)))
      ((integrableOn_const (by simp)).sub hg_intOn)).mp hdiff_zero
    exact hae0.mono fun t ht ↦ sub_eq_zero.mp ht |>.symm
  have hall_Ioo : ∀ t ∈ Ioo (0 : ℝ) 1, g t = f := by
    intro t ht
    have hpos_meas : volume.restrict (Ioc (0 : ℝ) 1) (Ioo t 1) ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr (Ioo_subset_Ioc_self.trans
        (Ioc_subset_Ioc_left ht.1.le)), Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr ht.2)).ne'
    have hnonempty : (Ioo t 1 ∩ {s | g s = f}).Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      apply hpos_meas
      refine nonpos_iff_eq_zero.mp ((measure_mono fun s hs ↦ ?_).trans (ae_iff.mp hae_eq).le)
      exact fun hgs ↦ hemp.subset ⟨hs, hgs⟩
    obtain ⟨s, hsIoo, hgs⟩ := hnonempty
    exact le_antisymm (hle_f t (Ioo_subset_Icc_self ht))
      (hgs ▸ ganti (Ioo_subset_Icc_self ht) ⟨(ht.1.trans hsIoo.1).le, hsIoo.2.le⟩ hsIoo.1.le)
  have hlim_f : Tendsto g (𝓝[<] 1) (𝓝 f) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    exact (hall_Ioo t ht).symm
  have hlim_M₂ : Tendsto g (𝓝[<] 1) (𝓝 M₂) :=
    hg1 ▸ (gleft 1 (right_mem_Ioc.mpr zero_lt_one)).mono_left
      (nhdsWithin_mono 1 Iio_subset_Iic_self)
  exact hM₂.ne (tendsto_nhds_unique hlim_M₂ hlim_f)

/-- Counterexample for `Theorem \ref{T1}` (`arXiv:2104.03585v2`, lines 160 and 283):
on every probability space $(X, \mathcal{A}, \mu)$ and all $M_1 = f > M_2 \ge 0$, the admissible
class $\mathcal{C}_{X,\mathcal{T}}(f, f, M_2)$ is empty. -/
theorem admissibleClassWithEssInf_eq_empty_of_eq_left
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {f M₂ : ℝ} (hM₂0 : 0 ≤ M₂) (hM₂ : M₂ < f) :
    AdmissibleClassWithEssInf μ f f M₂ = ∅ := by
  ext ϕ
  simp only [mem_empty_iff_false, iff_false]
  intro hϕ
  obtain ⟨hg, _⟩ :=
    leftDecreasingRearrangement_mem_hardyAdmissibleClass (le_trans hM₂0 (le_of_lt hM₂)) hϕ
  rw [hardyAdmissibleClass_eq_empty_of_eq_left hM₂] at hg
  exact hg

/-- Concrete counterexample on $([0, 1], \lambda|_{[0, 1]})$ with $M_1 = f = 2 > M_2 = 1$:
both $\mathcal{C}_{[0,1],\mathcal{T}}(2, 2, 1)$ and $\mathcal{A}(2, 2, 1)$ are empty. -/
theorem unitInterval_boundary_counterexample :
    AdmissibleClassWithEssInf unitIntervalMeasure 2 2 1 = ∅ ∧
    HardyAdmissibleClass 2 2 1 = ∅ := by
  have : IsProbabilityMeasure unitIntervalMeasure := isProbabilityMeasure_unitInterval
  exact ⟨admissibleClassWithEssInf_eq_empty_of_eq_left unitIntervalMeasure zero_le_one one_lt_two,
   hardyAdmissibleClass_eq_empty_of_eq_left one_lt_two⟩

end BoundaryErratumCounterexamples

end Papers.arxiv_2104_03585
