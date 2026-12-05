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

public import Papers.arxiv_2104_03585.Trees

/-!
# Downward Proportional Tree Shell Partitions

Constructs, for any measurable tree $\mathcal{T}$ on an atomless probability space
$(X, \mathcal{A}, \mu)$ and any integer $N \ge 1$, a partition of $X$ into $N$ shells
$S_0, \dots, S_{N-1}$ of measure $1/N$ such that each cumulative set $A_m = \bigcup_{j < m} S_j$
($1 \le m \le N$) is covered by a countable pairwise a.e.-disjoint family
$\mathcal{F}_m \subseteq \mathcal{T}$ whose members satisfy
$\mu(I \cap S_j) = \frac{1}{m}\,\mu(I)$ for every $j < m$, and every member of $\mathcal{F}_r$
($1 \le r \le m$) is either contained in $I$ or a.e.-disjoint from $I$.
-/

namespace Papers.arxiv_2104_03585

open MeasureTheory Set Filter ENNReal
open scoped Topology

@[expose] public section

section TreeShellPartition

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] [IsAtomless μ]

/-- A downward proportional tree shell partition of $(X, \mathcal{T}, \mu)$ into $N \ge 1$ shells
$S_0, \dots, S_{N-1}$ of measure $1/N$ with cumulative sets $A_m = \bigcup_{j < m} S_j$ covered by
countable pairwise a.e.-disjoint families $\mathcal{F}_m \subseteq \mathcal{T}$ ($1 \le m \le N$)
satisfying $\mu(I \cap S_j) = \frac{1}{m}\,\mu(I)$ for every $I \in \mathcal{F}_m$ and $j < m$. -/
structure TreeShellPartition (T : MeasurableTree μ) (N : ℕ) where
  /-- Cumulative union $A_m = \bigcup_{j < m} S_j$ of the first $m$ shells. -/
  cumSet : ℕ → Set X
  /-- Disjoint shells $S_j = A_{j+1} \setminus A_j$ of measure $1/N$. -/
  shell : ℕ → Set X
  /-- Countable pairwise a.e.-disjoint tree covering family $\mathcal{F}_m \subseteq \mathcal{T}$
  of $A_m$. -/
  family : ℕ → Set (Set X)
  cumSet_zero : cumSet 0 = ∅
  cumSet_full : cumSet N = univ
  measurable_cumSet : ∀ m, MeasurableSet (cumSet m)
  cumSet_mono : ∀ {m₁ m₂}, m₁ ≤ m₂ → cumSet m₁ ⊆ cumSet m₂
  measure_cumSet : ∀ {m}, m ≤ N → μ (cumSet m) = ENNReal.ofReal ((m : ℝ) / (N : ℝ))
  shell_eq : ∀ j, shell j = cumSet (j + 1) \ cumSet j
  measurable_shell : ∀ j, MeasurableSet (shell j)
  shell_disjoint : Pairwise (Function.onFun Disjoint fun j : Fin N ↦ shell j)
  iUnion_shell : (⋃ j : Fin N, shell j) = univ
  measure_shell : ∀ j : Fin N, μ (shell j) = ENNReal.ofReal (1 / (N : ℝ))
  family_subset : ∀ {m}, 1 ≤ m → m ≤ N → family m ⊆ T.sets
  family_countable : ∀ {m}, 1 ≤ m → m ≤ N → (family m).Countable
  family_aeDisjoint : ∀ {m}, 1 ≤ m → m ≤ N → (family m).Pairwise (AEDisjoint μ)
  cumSet_eq_sUnion : ∀ {m}, 1 ≤ m → m ≤ N → cumSet m = ⋃₀ (family m)
  measure_inter_shell : ∀ {m}, 1 ≤ m → m ≤ N → ∀ I ∈ family m, ∀ j < m,
    μ (I ∩ shell j) = ENNReal.ofReal (1 / (m : ℝ)) * μ I
  sub_or_aeDisjoint_of_le : ∀ {r m}, 1 ≤ r → r ≤ m → m ≤ N →
    ∀ J ∈ family r, ∀ I ∈ family m, J ⊆ I ∨ AEDisjoint μ I J

private structure DownLevel (T : MeasurableTree μ) (N d : ℕ) where
  fam : Set (Set X)
  sub : fam ⊆ T.sets
  cnt : fam.Countable
  disj : fam.Pairwise (AEDisjoint μ)
  vol : d < N → μ (⋃₀ fam) = ENNReal.ofReal (((N - d : ℕ) : ℝ) / (N : ℝ))

private structure DownStep (T : MeasurableTree μ) (N d : ℕ) (prev : DownLevel T N d) where
  next : DownLevel T N (d + 1)
  sub_prev : ⋃₀ next.fam ⊆ ⋃₀ prev.fam
  inter_prev : ∀ I ∈ prev.fam, d + 1 < N →
    μ (I ∩ ⋃₀ next.fam) = ENNReal.ofReal (((N - (d + 1) : ℕ) : ℝ) / ((N - d : ℕ) : ℝ)) * μ I
  piecewise_sub : ∀ J ∈ next.fam, ∀ I ∈ prev.fam, J ⊆ I ∨ AEDisjoint μ I J

private noncomputable def buildDownStep
    (T : MeasurableTree μ) {N : ℕ} (d : ℕ) (prev : DownLevel T N d) :
    DownStep T N d prev := by
  by_cases hd : d + 1 < N
  · set m : ℕ := N - (d + 1)
    have hm1 : 1 ≤ m := by omega
    have hsub_eq : N - d = m + 1 := by omega
    have hα0 : 0 < 1 / ((m : ℝ) + 1) := by positivity
    have hα1 : 1 / ((m : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      linarith
    have hpick : ∀ I : prev.fam, ∃ 𝒢 : Set (Set X),
        𝒢 ⊆ T.sets ∧ 𝒢.Countable ∧ (∀ J ∈ 𝒢, J ⊆ I.1) ∧ 𝒢.Pairwise (AEDisjoint μ) ∧
          μ (⋃₀ 𝒢) = ENNReal.ofReal (1 - 1 / ((m : ℝ) + 1)) * μ I.1 ∧
          ∑' J : 𝒢, μ J.1 = ENNReal.ofReal (1 - 1 / ((m : ℝ) + 1)) * μ I.1 := by
      intro I
      have hI_pos : 0 < μ I.1 := T.pos_measure I.1 (prev.sub I.2)
      have hI_fin : μ I.1 ≠ ⊤ := measure_ne_top μ I.1
      have hβ0 : 0 < ENNReal.ofReal (1 - 1 / ((m : ℝ) + 1)) * μ I.1 :=
        ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (sub_pos.mpr hα1)).ne' hI_pos.ne'
      have hβlt : ENNReal.ofReal (1 - 1 / ((m : ℝ) + 1)) * μ I.1 < μ I.1 := by
        nth_rw 2 [← one_mul (μ I.1)]
        rw [mul_comm _ (μ I.1), mul_comm (1 : ℝ≥0∞) (μ I.1)]
        exact ENNReal.mul_lt_mul_right hI_pos.ne' hI_fin
          ((ENNReal.ofReal_lt_one).mpr (by linarith))
      exact T.exists_aeDisjoint_subfamily_measure_eq (prev.sub I.2) hβ0 hβlt
    let 𝒢 : prev.fam → Set (Set X) := fun I ↦ (hpick I).choose
    have h𝒢sub : ∀ I, 𝒢 I ⊆ T.sets := fun I ↦ (hpick I).choose_spec.1
    have h𝒢cnt : ∀ I, (𝒢 I).Countable := fun I ↦ (hpick I).choose_spec.2.1
    have h𝒢in : ∀ I, ∀ J ∈ 𝒢 I, J ⊆ I.1 := fun I ↦ (hpick I).choose_spec.2.2.1
    have h𝒢disj : ∀ I, (𝒢 I).Pairwise (AEDisjoint μ) := fun I ↦ (hpick I).choose_spec.2.2.2.1
    have h𝒢vol : ∀ I, μ (⋃₀ (𝒢 I)) = ENNReal.ofReal (1 - 1 / ((m : ℝ) + 1)) * μ I.1 :=
      fun I ↦ (hpick I).choose_spec.2.2.2.2.1
    let ℱ' : Set (Set X) := ⋃ I : prev.fam, 𝒢 I
    have hℱ'sub : ℱ' ⊆ T.sets := by
      rintro J hJ
      obtain ⟨I, hJI⟩ := mem_iUnion.mp hJ
      exact h𝒢sub I hJI
    have hℱ'cnt : ℱ'.Countable := by
      have : Countable prev.fam := prev.cnt.to_subtype
      exact countable_iUnion h𝒢cnt
    have hℱ'disj : ℱ'.Pairwise (AEDisjoint μ) := by
      intro J₁ hJ₁ J₂ hJ₂ hne
      obtain ⟨I₁, hJ₁I⟩ := mem_iUnion.mp hJ₁
      obtain ⟨I₂, hJ₂I⟩ := mem_iUnion.mp hJ₂
      by_cases hIeq : I₁ = I₂
      · subst hIeq
        exact h𝒢disj I₁ hJ₁I hJ₂I hne
      · have hI_ne : I₁.1 ≠ I₂.1 := fun h ↦ hIeq (Subtype.ext h)
        have hI_disj : μ (I₁.1 ∩ I₂.1) = 0 := prev.disj I₁.2 I₂.2 hI_ne
        exact nonpos_iff_eq_zero.mp
          ((measure_mono (inter_subset_inter (h𝒢in I₁ J₁ hJ₁I) (h𝒢in I₂ J₂ hJ₂I))).trans
            hI_disj.le)
    have hsUnion_eq : (⋃₀ ℱ') = ⋃ I : prev.fam, ⋃₀ (𝒢 I) := by
      ext x
      simp only [ℱ', mem_sUnion, mem_iUnion]
      constructor
      · rintro ⟨J, ⟨I, hJI⟩, hxJ⟩; exact ⟨I, J, hJI, hxJ⟩
      · rintro ⟨I, J, hJI, hxJ⟩; exact ⟨J, ⟨I, hJI⟩, hxJ⟩
    have hdisj_union : Pairwise (Function.onFun (AEDisjoint μ) fun I : prev.fam ↦ ⋃₀ (𝒢 I)) := by
      intro I₁ I₂ hI_ne
      have hI_ne' : I₁.1 ≠ I₂.1 := fun h ↦ hI_ne (Subtype.ext h)
      have hI_disj : μ (I₁.1 ∩ I₂.1) = 0 := prev.disj I₁.2 I₂.2 hI_ne'
      have hsub1 : ⋃₀ (𝒢 I₁) ⊆ I₁.1 := sUnion_subset (h𝒢in I₁)
      have hsub2 : ⋃₀ (𝒢 I₂) ⊆ I₂.1 := sUnion_subset (h𝒢in I₂)
      exact nonpos_iff_eq_zero.mp
        ((measure_mono (inter_subset_inter hsub1 hsub2)).trans hI_disj.le)
    have hmeas_union : ∀ I : prev.fam, MeasurableSet (⋃₀ (𝒢 I)) := fun I ↦
      MeasurableSet.sUnion (h𝒢cnt I) fun J hJ ↦ T.measurableSet' J (h𝒢sub I hJ)
    have : Countable prev.fam := prev.cnt.to_subtype
    have hℱ'vol :
        d + 1 < N → μ (⋃₀ ℱ') = ENNReal.ofReal (((N - (d + 1) : ℕ) : ℝ) / (N : ℝ)) := by
      intro _
      rw [hsUnion_eq, measure_iUnion₀ hdisj_union fun I ↦ (hmeas_union I).nullMeasurableSet]
      simp_rw [h𝒢vol]
      rw [ENNReal.tsum_mul_left, ← T.measure_sUnion_eq_tsum prev.sub prev.disj,
        prev.vol (Nat.lt_of_succ_lt hd), hsub_eq, ← ENNReal.ofReal_mul (sub_nonneg.mpr hα1.le)]
      congr 1
      dsimp only [m]
      push_cast
      field_simp
      ring
    have hsub_prev : ⋃₀ ℱ' ⊆ ⋃₀ prev.fam := by
      rintro x hx
      obtain ⟨J, hJ, hxJ⟩ := mem_sUnion.mp hx
      obtain ⟨I, hJI⟩ := mem_iUnion.mp hJ
      exact mem_sUnion.mpr ⟨I.1, I.2, h𝒢in I J hJI hxJ⟩
    have hinter_prev : ∀ I ∈ prev.fam, d + 1 < N →
        μ (I ∩ ⋃₀ ℱ') = ENNReal.ofReal (((N - (d + 1) : ℕ) : ℝ) / ((N - d : ℕ) : ℝ)) * μ I := by
      intro I hI _
      let I₀ : prev.fam := ⟨I, hI⟩
      have hsub1 : ⋃₀ (𝒢 I₀) ⊆ I ∩ ⋃₀ ℱ' := by
        intro x hx
        refine ⟨sUnion_subset (h𝒢in I₀) hx, ?_⟩
        rw [hsUnion_eq]
        exact mem_iUnion.mpr ⟨I₀, hx⟩
      have hsub2 : I ∩ ⋃₀ ℱ' ⊆ ⋃₀ (𝒢 I₀) ∪ ⋃ I' ∈ {I' : prev.fam | I' ≠ I₀}, (I ∩ I'.1) := by
        rintro x ⟨hxI, hxU⟩
        rw [hsUnion_eq] at hxU
        obtain ⟨I', hxI'⟩ := mem_iUnion.mp hxU
        by_cases hI'eq : I' = I₀
        · subst hI'eq; exact Or.inl hxI'
        · exact Or.inr (mem_iUnion.mpr
            ⟨I', mem_iUnion.mpr ⟨hI'eq, ⟨hxI, sUnion_subset (h𝒢in I') hxI'⟩⟩⟩)
      have hnull_err : μ (⋃ I' ∈ {I' : prev.fam | I' ≠ I₀}, (I ∩ I'.1)) = 0 := by
        rw [measure_biUnion_null_iff (to_countable _)]
        intro I' hI'ne
        exact prev.disj hI I'.2 fun heq ↦ hI'ne (Subtype.ext heq.symm)
      have heq_meas : μ (I ∩ ⋃₀ ℱ') = μ (⋃₀ (𝒢 I₀)) := by
        refine le_antisymm ?_ (measure_mono hsub1)
        calc μ (I ∩ ⋃₀ ℱ')
            ≤ μ (⋃₀ (𝒢 I₀) ∪ ⋃ I' ∈ {I' : prev.fam | I' ≠ I₀}, (I ∩ I'.1)) := measure_mono hsub2
          _ ≤ μ (⋃₀ (𝒢 I₀)) + μ (⋃ I' ∈ {I' : prev.fam | I' ≠ I₀}, (I ∩ I'.1)) :=
              measure_union_le _ _
          _ = μ (⋃₀ (𝒢 I₀)) := by rw [hnull_err, add_zero]
      rw [heq_meas, h𝒢vol I₀, hsub_eq]
      congr 1
      dsimp only [m]
      push_cast
      field_simp
      simp only [add_sub_cancel_right]
    have hpiece : ∀ J ∈ ℱ', ∀ I ∈ prev.fam, J ⊆ I ∨ AEDisjoint μ I J := by
      intro J hJ I hI
      obtain ⟨I', hJI'⟩ := mem_iUnion.mp hJ
      by_cases hIeq : I'.1 = I
      · left; exact hIeq ▸ h𝒢in I' J hJI'
      · right
        have hI_disj : μ (I ∩ I'.1) = 0 := prev.disj hI I'.2 (Ne.symm hIeq)
        exact nonpos_iff_eq_zero.mp
          ((measure_mono (inter_subset_inter Subset.rfl (h𝒢in I' J hJI'))).trans hI_disj.le)
    exact ⟨⟨ℱ', hℱ'sub, hℱ'cnt, hℱ'disj, hℱ'vol⟩, hsub_prev, hinter_prev, hpiece⟩
  · exact ⟨⟨prev.fam, prev.sub, prev.cnt, prev.disj, fun hlt ↦ (hd hlt).elim⟩,
      Subset.rfl, fun _ _ hlt ↦ (hd hlt).elim,
      fun J hJ I hI ↦ by
        by_cases hJI : J = I
        · left; exact hJI ▸ Subset.rfl
        · right; exact prev.disj hI hJ (Ne.symm hJI)⟩

/-- Existence of a `TreeShellPartition T N` for every $N \ge 1$ on an atomless probability space. -/
theorem exists_treeShellPartition
    (T : MeasurableTree μ) {N : ℕ} (hN : 1 ≤ N) :
    Nonempty (TreeShellPartition T N) := by
  let L0 : DownLevel T N 0 :=
    ⟨{univ}, singleton_subset_iff.mpr T.univ_mem, countable_singleton univ,
      pairwise_singleton _ _, fun _ ↦ by
        rw [sUnion_singleton, measure_univ, Nat.sub_zero,
          div_self (Nat.cast_ne_zero.mpr (by omega)), ENNReal.ofReal_one]⟩
  let seq : (d : ℕ) → DownLevel T N d := fun d ↦
    Nat.rec L0 (fun k prev ↦ (buildDownStep T k prev).next) d
  let cumSet : ℕ → Set X := fun m ↦ if m = 0 then ∅ else ⋃₀ (seq (N - m)).fam
  let shell : ℕ → Set X := fun j ↦ cumSet (j + 1) \ cumSet j
  let family : ℕ → Set (Set X) := fun m ↦ (seq (N - m)).fam
  have hcum0 : cumSet 0 = ∅ := by simp [cumSet]
  have hcumN : cumSet N = univ := by
    have hN0 : N ≠ 0 := by omega
    have hNN : N - N = 0 := Nat.sub_self N
    simp only [cumSet, ite_eq_right hN0]
    rw [hNN]
    exact sUnion_singleton univ
  have hfam_sub : ∀ {m}, 1 ≤ m → m ≤ N → family m ⊆ T.sets := fun {m} _ _ ↦ (seq (N - m)).sub
  have hfam_cnt : ∀ {m}, 1 ≤ m → m ≤ N → (family m).Countable := fun {m} _ _ ↦ (seq (N - m)).cnt
  have hfam_disj : ∀ {m}, 1 ≤ m → m ≤ N → (family m).Pairwise (AEDisjoint μ) :=
    fun {m} _ _ ↦ (seq (N - m)).disj
  have hcum_sUnion : ∀ {m}, 1 ≤ m → m ≤ N → cumSet m = ⋃₀ (family m) := by
    intro m hm1 _
    have hm0 : m ≠ 0 := by omega
    simp [cumSet, family, hm0]
  have hcum_meas : ∀ m, MeasurableSet (cumSet m) := by
    intro m
    by_cases hm : m = 0
    · simp [cumSet, hm]
    · simp only [cumSet, ite_eq_right hm]
      exact MeasurableSet.sUnion (seq (N - m)).cnt fun I hI ↦
        T.measurableSet' I ((seq (N - m)).sub hI)
  have hcum_succ : ∀ {m}, m < N → cumSet m ⊆ cumSet (m + 1) := by
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0; rw [hcum0]; exact empty_subset _
    · have hm1 : 1 ≤ m := by omega
      rw [hcum_sUnion hm1 hm.le, hcum_sUnion (by omega) (by omega)]
      have hidx : N - m = (N - (m + 1)) + 1 := by omega
      dsimp only [family]
      rw [hidx]
      exact (buildDownStep T (N - (m + 1)) (seq (N - (m + 1)))).sub_prev
  have hcum_mono_le : ∀ {m₁ m₂}, m₁ ≤ m₂ → m₂ ≤ N → cumSet m₁ ⊆ cumSet m₂ := by
    intro m₁ m₂ hm
    induction hm with
    | refl => intro _; exact Subset.rfl
    | step hle ih => intro hmN; exact (ih (by omega)).trans (hcum_succ (by omega))
  have hcum_mono : ∀ {m₁ m₂}, m₁ ≤ m₂ → cumSet m₁ ⊆ cumSet m₂ := by
    intro m₁ m₂ hm
    by_cases hm₂ : m₂ ≤ N
    · exact hcum_mono_le hm hm₂
    · have hm₂0 : m₂ ≠ 0 := by omega
      have hNsub : N - m₂ = 0 := by omega
      have hfull₂ : cumSet m₂ = univ := by
        simp only [cumSet, ite_eq_right hm₂0]
        rw [hNsub]
        exact sUnion_singleton univ
      rw [hfull₂]
      exact subset_univ _
  have hcum_vol : ∀ {m}, m ≤ N → μ (cumSet m) = ENNReal.ofReal ((m : ℝ) / (N : ℝ)) := by
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0; rw [hcum0, measure_empty, Nat.cast_zero, zero_div, ENNReal.ofReal_zero]
    · rw [hcum_sUnion (by omega) hm]
      have hd : N - m < N := by omega
      rw [(seq (N - m)).vol hd]
      have hsub_m : N - (N - m) = m := by omega
      rw [hsub_m]
  have hshell_meas : ∀ j, MeasurableSet (shell j) := fun j ↦
    (hcum_meas (j + 1)).diff (hcum_meas j)
  have hshell_disj : Pairwise (Function.onFun Disjoint fun j : Fin N ↦ shell j) := by
    intro j₁ j₂ hne
    wlog hlt : j₁ < j₂ generalizing j₁ j₂
    · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
    refine disjoint_iff_inter_eq_empty.mpr ?_
    ext x
    simp only [shell, mem_inter_iff, Set.mem_sdiff, mem_empty_iff_false, iff_false]
    rintro ⟨⟨hx1, _⟩, ⟨_, hnot2⟩⟩
    exact hnot2 (hcum_mono (Nat.succ_le_of_lt hlt) hx1)
  have hiUnion_shell : (⋃ j : Fin N, shell j) = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    have hxN : x ∈ cumSet N := hcumN.symm ▸ mem_univ x
    have hex : ∃ m ≤ N, x ∈ cumSet m := ⟨N, le_rfl, hxN⟩
    classical
    set m₀ := Nat.find hex
    have hm₀_spec : m₀ ≤ N ∧ x ∈ cumSet m₀ := Nat.find_spec hex
    have hm₀_pos : 1 ≤ m₀ := by
      by_contra h0
      have hm₀0 : m₀ = 0 := by omega
      rw [hm₀0, hcum0] at hm₀_spec
      exact hm₀_spec.2
    have hnot_prev : x ∉ cumSet (m₀ - 1) := by
      have hmin := Nat.find_min hex (show m₀ - 1 < m₀ by omega)
      exact fun hx ↦ hmin ⟨by omega, hx⟩
    refine ⟨⟨m₀ - 1, by omega⟩, ?_⟩
    dsimp only [shell]
    have hsucc_eq : m₀ - 1 + 1 = m₀ := by omega
    rw [hsucc_eq]
    exact ⟨hm₀_spec.2, hnot_prev⟩
  have hshell_vol : ∀ j : Fin N, μ (shell j) = ENNReal.ofReal (1 / (N : ℝ)) := by
    intro j
    dsimp only [shell]
    rw [measure_sdiff (hcum_mono (Nat.le_succ j.1)) (hcum_meas j.1).nullMeasurableSet
      (measure_ne_top μ _), hcum_vol (by omega), hcum_vol (by omega)]
    have hsplit : ENNReal.ofReal (((j.1 + 1 : ℕ) : ℝ) / (N : ℝ)) =
        ENNReal.ofReal ((j.1 : ℝ) / (N : ℝ)) + ENNReal.ofReal (1 / (N : ℝ)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      push_cast
      ring
    rw [hsplit]
    exact ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top
  have hstep_inter : ∀ {m}, 1 ≤ m → m + 1 ≤ N → ∀ I ∈ family (m + 1),
      μ (I ∩ cumSet m) = ENNReal.ofReal ((m : ℝ) / ((m : ℝ) + 1)) * μ I := by
    intro m hm1 hmN I hI
    rw [hcum_sUnion hm1 (by omega)]
    have hidx : N - m = (N - (m + 1)) + 1 := by omega
    dsimp only [family] at hI ⊢
    rw [hidx]
    have hd : (N - (m + 1)) + 1 < N := by omega
    rw [(buildDownStep T (N - (m + 1)) (seq (N - (m + 1)))).inter_prev I hI hd]
    have hsub1 : N - ((N - (m + 1)) + 1) = m := by omega
    have hsub2 : N - (N - (m + 1)) = m + 1 := by omega
    rw [hsub1, hsub2]
    congr 2
    push_cast
    ring
  have hinter_shell : ∀ m, 1 ≤ m → m ≤ N → ∀ I ∈ family m, ∀ s < m,
      μ (I ∩ shell s) = ENNReal.ofReal (1 / (m : ℝ)) * μ I := by
    intro m hm1
    induction m, hm1 using Nat.le_induction with
    | base =>
      intro hmN I hI s hs
      rcases Nat.lt_one_iff.mp hs with rfl
      have hS0 : shell 0 = cumSet 1 := by simp [shell, hcum0]
      have hIsub : I ⊆ cumSet 1 := by
        rw [hcum_sUnion le_rfl hmN]
        exact subset_sUnion_of_mem hI
      rw [hS0, inter_eq_left.mpr hIsub, Nat.cast_one, div_one, ENNReal.ofReal_one, one_mul]
    | succ k hk1 ih =>
      intro hmN I hI s hs
      have hmN' : k ≤ N := by omega
      have hI_meas : MeasurableSet I := T.measurableSet' I (hfam_sub (by omega) hmN hI)
      by_cases hsk : s = k
      · subst s
        have hIsub : I ⊆ cumSet (k + 1) := by
          rw [hcum_sUnion (by omega) hmN]
          exact subset_sUnion_of_mem hI
        have hIS : I ∩ shell k = I \ (I ∩ cumSet k) := by
          ext x
          simp only [shell, mem_inter_iff, Set.mem_sdiff]
          exact ⟨fun ⟨hxI, _, hnot⟩ ↦ ⟨hxI, fun h ↦ hnot h.2⟩,
            fun ⟨hxI, hnot⟩ ↦ ⟨hxI, hIsub hxI, fun hxC ↦ hnot ⟨hxI, hxC⟩⟩⟩
        rw [hIS, measure_sdiff inter_subset_left (hI_meas.inter (hcum_meas k)).nullMeasurableSet
          (measure_ne_top μ _), hstep_inter hk1 hmN I hI]
        have hsplit : μ I = ENNReal.ofReal ((k : ℝ) / ((k : ℝ) + 1)) * μ I +
            ENNReal.ofReal (1 / (((k + 1 : ℕ) : ℝ))) * μ I := by
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          have h1 : (k : ℝ) / ((k : ℝ) + 1) + 1 / (((k + 1 : ℕ) : ℝ)) = 1 := by
            push_cast; field_simp
          rw [h1, ENNReal.ofReal_one, one_mul]
        nth_rw 1 [hsplit]
        exact ENNReal.add_sub_cancel_left
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ I))
      · have hsl : s < k := by omega
        have hSsub : shell s ⊆ cumSet k := by
          dsimp only [shell]
          exact sdiff_subset.trans (hcum_mono (by omega))
        have hIS : I ∩ shell s = (I ∩ cumSet k) ∩ shell s := by
          ext x
          simp only [mem_inter_iff]
          exact ⟨fun ⟨hxI, hxS⟩ ↦ ⟨⟨hxI, hSsub hxS⟩, hxS⟩, fun ⟨⟨hxI, _⟩, hxS⟩ ↦ ⟨hxI, hxS⟩⟩
        let ℱ_I : Set (Set X) := {J ∈ family k | J ⊆ I}
        have hℱI_sub : ℱ_I ⊆ T.sets := fun J hJ ↦ hfam_sub hk1 hmN' hJ.1
        have hℱI_cnt : ℱ_I.Countable := (hfam_cnt hk1 hmN').mono (sep_subset _ _)
        have hℱI_disj : ℱ_I.Pairwise (AEDisjoint μ) :=
          (hfam_disj hk1 hmN').mono (sep_subset _ _)
        have hpiece_m : ∀ J ∈ family k, J ⊆ I ∨ AEDisjoint μ I J := by
          intro J hJ
          have hidx : N - k = (N - (k + 1)) + 1 := by omega
          dsimp only [family] at hJ hI
          rw [hidx] at hJ
          exact (buildDownStep T (N - (k + 1)) (seq (N - (k + 1)))).piecewise_sub J hJ I hI
        have hsub_sUnion : ⋃₀ ℱ_I ⊆ I ∩ cumSet k := by
          rintro x ⟨J, hJ, hxJ⟩
          rw [hcum_sUnion hk1 hmN']
          exact ⟨hJ.2 hxJ, mem_sUnion.mpr ⟨J, hJ.1, hxJ⟩⟩
        have hsub_cover : I ∩ cumSet k ⊆
            ⋃₀ ℱ_I ∪ ⋃ J ∈ {J ∈ family k | ¬ J ⊆ I}, (I ∩ J) := by
          rintro x ⟨hxI, hxC⟩
          rw [hcum_sUnion hk1 hmN'] at hxC
          obtain ⟨J, hJm, hxJ⟩ := mem_sUnion.mp hxC
          by_cases hJI : J ⊆ I
          · exact Or.inl ⟨J, ⟨hJm, hJI⟩, hxJ⟩
          · exact Or.inr (mem_iUnion.mpr ⟨J, mem_iUnion.mpr ⟨⟨hJm, hJI⟩, ⟨hxI, hxJ⟩⟩⟩)
        have hnull_rem : μ (⋃ J ∈ {J ∈ family k | ¬ J ⊆ I}, (I ∩ J)) = 0 := by
          rw [measure_biUnion_null_iff ((hfam_cnt hk1 hmN').mono (sep_subset _ _))]
          intro J hJ
          rcases hpiece_m J hJ.1 with hJI | hdisj
          · exact (hJ.2 hJI).elim
          · exact hdisj
        have hvol_ℱI : μ (⋃₀ ℱ_I) = μ (I ∩ cumSet k) := by
          refine le_antisymm (measure_mono hsub_sUnion) ?_
          calc μ (I ∩ cumSet k)
              ≤ μ (⋃₀ ℱ_I ∪ ⋃ J ∈ {J ∈ family k | ¬ J ⊆ I}, (I ∩ J)) := measure_mono hsub_cover
            _ ≤ μ (⋃₀ ℱ_I) + μ (⋃ J ∈ {J ∈ family k | ¬ J ⊆ I}, (I ∩ J)) := measure_union_le _ _
            _ = μ (⋃₀ ℱ_I) := by rw [hnull_rem, add_zero]
        have hvol_shell_eq : μ ((I ∩ cumSet k) ∩ shell s) = μ ((⋃₀ ℱ_I) ∩ shell s) := by
          refine le_antisymm ?_ (measure_mono (inter_subset_inter hsub_sUnion Subset.rfl))
          have hsub_sh : (I ∩ cumSet k) ∩ shell s ⊆
              ((⋃₀ ℱ_I) ∩ shell s) ∪ ⋃ J ∈ {J ∈ family k | ¬ J ⊆ I}, (I ∩ J) := by
            rintro x ⟨hxIC, hxS⟩
            rcases hsub_cover hxIC with hxF | hxR
            · exact Or.inl ⟨hxF, hxS⟩
            · exact Or.inr hxR
          calc μ ((I ∩ cumSet k) ∩ shell s)
              ≤ μ (((⋃₀ ℱ_I) ∩ shell s) ∪ ⋃ J ∈ {J ∈ family k | ¬ J ⊆ I}, (I ∩ J)) :=
                  measure_mono hsub_sh
            _ ≤ μ ((⋃₀ ℱ_I) ∩ shell s) + μ (⋃ J ∈ {J ∈ family k | ¬ J ⊆ I}, (I ∩ J)) :=
                  measure_union_le _ _
            _ = μ ((⋃₀ ℱ_I) ∩ shell s) := by rw [hnull_rem, add_zero]
        have hsUnion_sh : ((⋃₀ ℱ_I) ∩ shell s) = ⋃ J : ℱ_I, (J.1 ∩ shell s) := by
          ext x
          simp only [mem_inter_iff, mem_sUnion, mem_iUnion]
          constructor
          · rintro ⟨⟨J, hJF, hxJ⟩, hxS⟩; exact ⟨⟨J, hJF⟩, hxJ, hxS⟩
          · rintro ⟨J, hxJ, hxS⟩; exact ⟨⟨J.1, J.2, hxJ⟩, hxS⟩
        have hdisj_sh : Pairwise (Function.onFun (AEDisjoint μ) fun J : ℱ_I ↦ J.1 ∩ shell s) := by
          intro J₁ J₂ hne
          have hne' : J₁.1 ≠ J₂.1 := fun h ↦ hne (Subtype.ext h)
          exact nonpos_iff_eq_zero.mp
            ((measure_mono (inter_subset_inter inter_subset_left inter_subset_left)).trans
              (hℱI_disj J₁.2 J₂.2 hne').le)
        have : Countable ℱ_I := hℱI_cnt.to_subtype
        rw [hIS, hvol_shell_eq, hsUnion_sh,
          measure_iUnion₀ hdisj_sh fun J ↦
            ((T.measurableSet' J.1 (hℱI_sub J.2)).inter (hshell_meas s)).nullMeasurableSet]
        have hterm : ∀ J : ℱ_I, μ (J.1 ∩ shell s) = ENNReal.ofReal (1 / (k : ℝ)) * μ J.1 :=
          fun J ↦ ih hmN' J.1 J.2.1 s hsl
        simp_rw [hterm]
        rw [ENNReal.tsum_mul_left, ← T.measure_sUnion_eq_tsum hℱI_sub hℱI_disj,
          hvol_ℱI, hstep_inter hk1 hmN I hI, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        push_cast
        field_simp
  have hex_sup : ∀ {r m}, 1 ≤ r → r ≤ m → m ≤ N →
      ∀ J ∈ family r, ∃ I' ∈ family m, J ⊆ I' := by
    intro r m hr1 hrm
    induction hrm with
    | refl => intro _ J hJ; exact ⟨J, hJ, Subset.rfl⟩
    | @step k hrk ih =>
      intro hmN J hJ
      obtain ⟨K, hKfam, hJK⟩ := ih (by omega) J hJ
      have hidx : N - k = (N - (k + 1)) + 1 := by omega
      have hsub_k : ⋃₀ family k ⊆ ⋃₀ family (k + 1) := by
        dsimp only [family]
        rw [hidx]
        exact (buildDownStep T (N - (k + 1)) (seq (N - (k + 1)))).sub_prev
      have hxK_mem : K ⊆ cumSet k := by
        rw [hcum_sUnion (hr1.trans hrk) (by omega)]
        exact subset_sUnion_of_mem hKfam
      have hxK : K ⊆ cumSet (k + 1) := hxK_mem.trans (hcum_succ (by omega))
      have hpiece_k : ∀ I' ∈ family (k + 1), K ⊆ I' ∨ AEDisjoint μ I' K := by
        intro I' hI'
        dsimp only [family] at hKfam hI'
        rw [hidx] at hKfam
        exact (buildDownStep T (N - (k + 1)) (seq (N - (k + 1)))).piecewise_sub K hKfam I' hI'
      by_contra hnot
      push Not at hnot
      have hK_null : μ K = 0 := by
        have hcov : K ⊆ ⋃ I' ∈ family (k + 1), (I' ∩ K) := by
          intro x hx
          have hxC := hxK hx
          rw [hcum_sUnion (by omega) hmN] at hxC
          obtain ⟨I', hI'm, hxI'⟩ := mem_sUnion.mp hxC
          exact mem_iUnion.mpr ⟨I', mem_iUnion.mpr ⟨hI'm, hxI', hx⟩⟩
        rw [← nonpos_iff_eq_zero]
        refine (measure_mono hcov).trans ?_
        rw [nonpos_iff_eq_zero, measure_biUnion_null_iff (hfam_cnt (by omega) hmN)]
        intro I' hI'
        rcases hpiece_k I' hI' with hKI' | hdisj
        · exact (hnot I' hI' (hJK.trans hKI')).elim
        · exact hdisj
      exact (T.pos_measure K (hfam_sub (hr1.trans hrk) (by omega) hKfam)).ne' hK_null
  have hsub_or_disj : ∀ {r m}, 1 ≤ r → r ≤ m → m ≤ N →
      ∀ J ∈ family r, ∀ I ∈ family m, J ⊆ I ∨ AEDisjoint μ I J := by
    intro r m hr1 hrm hmN J hJ I hI
    obtain ⟨I', hI'm, hJI'⟩ := hex_sup hr1 hrm hmN J hJ
    by_cases hIeq : I' = I
    · left; exact hIeq ▸ hJI'
    · right
      have hI_disj : μ (I ∩ I') = 0 := hfam_disj (hr1.trans hrm) hmN hI hI'm (Ne.symm hIeq)
      exact nonpos_iff_eq_zero.mp
        ((measure_mono (inter_subset_inter Subset.rfl hJI')).trans hI_disj.le)
  exact ⟨⟨cumSet, shell, family, hcum0, hcumN, hcum_meas, hcum_mono, hcum_vol,
    fun _ ↦ rfl, hshell_meas, hshell_disj, hiUnion_shell, hshell_vol,
    hfam_sub, hfam_cnt, hfam_disj, hcum_sUnion, fun {m} ↦ hinter_shell m, hsub_or_disj⟩⟩

end TreeShellPartition

end

end Papers.arxiv_2104_03585
