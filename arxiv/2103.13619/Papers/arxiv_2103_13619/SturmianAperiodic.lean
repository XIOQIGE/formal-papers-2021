module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shigeki Akiyama, "Asymptotic formula for balanced
words", arXiv:2103.13619, https://arxiv.org/abs/2103.13619 (Journal of Number Theory, 2022,
https://doi.org/10.1016/j.jnt.2021.07.014). Original paper copyright (c) 2021-2022 Shigeki Akiyama,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author or licensor is implied. See README.md. -/

public import Papers.arxiv_2103_13619.MechanicalWords

/-!
# Aperiodic Balanced Words, Mechanical Complexity Bounds, and Irrational Slope Realization

This module develops the complexity, aperiodicity, recurrence, and irrational mechanical realization
ingredients underlying the Morse–Hedlund characterization of Sturmian words:

1. **Periodicity, recurrence, and irrational-slope aperiodicity**:
   `Papers.arxiv_2103_13619.oneSidedComplexity_le_of_eventuallyPeriodic`,
   `Papers.arxiv_2103_13619.not_isEventuallyPeriodic_of_isSturmian`,
   `Papers.arxiv_2103_13619.isRecurrent_of_isSturmian`, and
   `Papers.arxiv_2103_13619.not_isEventuallyPeriodic_of_irrational_mech`.
2. **Mechanical subword complexity bounds**:
   `Papers.arxiv_2103_13619.complexity_le_of_lowerMechSeq` and
   `Papers.arxiv_2103_13619.complexity_le_of_upperMechSeq`.
3. **Irrational mechanical realization of aperiodic balanced words**:
   `Papers.arxiv_2103_13619.exists_irrational_mech_of_balanced_aperiodic`.

## Main declarations

- `Papers.arxiv_2103_13619.oneSidedComplexity_le_of_eventuallyPeriodic`
- `Papers.arxiv_2103_13619.not_isEventuallyPeriodic_of_isSturmian`
- `Papers.arxiv_2103_13619.isRecurrent_of_isSturmian`
- `Papers.arxiv_2103_13619.not_isEventuallyPeriodic_of_irrational_mech`
- `Papers.arxiv_2103_13619.complexity_le_of_lowerMechSeq`
- `Papers.arxiv_2103_13619.complexity_le_of_upperMechSeq`
- `Papers.arxiv_2103_13619.exists_irrational_mech_of_balanced_aperiodic`

## Source correspondence

- `BalancedWords4.tex`, Section 1 (lines 46–58):
  - Bounded complexity of eventually periodic words, aperiodicity and recurrence of Sturmian
    words, and aperiodicity of irrational-slope mechanical words:
    `Papers.arxiv_2103_13619.oneSidedComplexity_le_of_eventuallyPeriodic`,
    `Papers.arxiv_2103_13619.not_isEventuallyPeriodic_of_isSturmian`,
    `Papers.arxiv_2103_13619.isRecurrent_of_isSturmian`,
    `Papers.arxiv_2103_13619.not_isEventuallyPeriodic_of_irrational_mech`.
  - Upper bound $p_w(n) \le n + 1$ on mechanical subword complexity and irrational mechanical
    realization of aperiodic balanced binary words:
    `Papers.arxiv_2103_13619.complexity_le_of_lowerMechSeq`,
    `Papers.arxiv_2103_13619.complexity_le_of_upperMechSeq`,
    `Papers.arxiv_2103_13619.exists_irrational_mech_of_balanced_aperiodic`.

## Formalization Notes

None.
-/

public section

open List Finset Set Real

namespace Papers.arxiv_2103_13619

section SturmianAperiodic

/-- An eventually periodic right-infinite binary word has uniformly bounded subword complexity. -/
theorem oneSidedComplexity_le_of_eventuallyPeriodic {w : ℕ → Bool}
    (hev : InfiniteWord.IsEventuallyPeriodicOneSided w) :
    ∃ B : ℕ, ∀ m : ℕ, InfiniteWord.oneSidedComplexity w m ≤ B := by
  obtain ⟨p, hp, N, hN⟩ := InfiniteWord.isEventuallyPeriodicOneSided_iff.1 hev
  refine ⟨N + p, fun m ↦ ?_⟩
  have hper : ∀ k i : ℕ, w (N + (i + k * p)) = w (N + i) := fun k ↦ by
    induction k with
    | zero => intro i; simp
    | succ k ih =>
      intro i
      have heq := hN (N + i + k * p) (by omega)
      rw [show N + (i + (k + 1) * p) = N + i + k * p + p by ring, heq]
      rw [show N + i + k * p = N + (i + k * p) by ring]
      exact ih i
  have hcov : InfiniteWord.oneSidedLanguageOfLength w m ⊆
      (fun j : Fin (N + p) ↦ InfiniteWord.infSlice w j m) '' Set.univ := by
    rintro _ hmem
    rw [InfiniteWord.mem_oneSidedLanguageOfLength_iff] at hmem
    rcases hmem with ⟨i, rfl⟩
    by_cases hiN : i < N
    · exact ⟨⟨i, by omega⟩, Set.mem_univ _, rfl⟩
    · have hmod := Nat.mod_lt (i - N) hp
      refine ⟨⟨N + (i - N) % p, by omega⟩, Set.mem_univ _, ?_⟩
      refine List.ext_getElem (by simp) fun r hr _ ↦ ?_
      simp only [InfiniteWord.length_infSlice] at hr
      rw [InfiniteWord.getElem_infSlice, InfiniteWord.getElem_infSlice]
      have hdiv := Nat.div_add_mod (i - N) p
      have hi_eq : i = N + ((i - N) % p + (i - N) / p * p) := by
        rw [Nat.mul_comm p ((i - N) / p)] at hdiv; omega
      have hidx : i + r = N + (((i - N) % p + r) + (i - N) / p * p) := by omega
      change w (N + (i - N) % p + r) = w (i + r)
      rw [hidx, show N + (i - N) % p + r = N + ((i - N) % p + r) by ring,
        hper ((i - N) / p) ((i - N) % p + r)]
  calc
    InfiniteWord.oneSidedComplexity w m
        = (InfiniteWord.oneSidedLanguageOfLength w m).ncard :=
            InfiniteWord.oneSidedComplexity_def w m
    _ ≤ ((fun j : Fin (N + p) ↦ InfiniteWord.infSlice w j m) '' Set.univ).ncard :=
        Set.ncard_le_ncard hcov (Set.finite_univ.image _)
    _ ≤ (Set.univ : Set (Fin (N + p))).ncard := Set.ncard_image_le Set.finite_univ
    _ = N + p := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Every Sturmian right-infinite binary word is not eventually periodic. -/
theorem not_isEventuallyPeriodic_of_isSturmian {w : ℕ → Bool}
    (hw : IsSturmianNatWord w) : ¬ InfiniteWord.IsEventuallyPeriodicOneSided w := by
  intro hev
  obtain ⟨B, hB⟩ := oneSidedComplexity_le_of_eventuallyPeriodic hev
  have hst := isSturmianNatWord_iff.1 hw B
  have hle := hB B
  omega

/-- Every Sturmian right-infinite binary word is recurrent. -/
theorem isRecurrent_of_isSturmian {w : ℕ → Bool} (hw : IsSturmianNatWord w) :
    InfiniteWord.IsRecurrentOneSided w := by
  rw [InfiniteWord.isRecurrentOneSided_iff]
  intro u hu N
  rw [InfiniteWord.mem_oneSidedWordFactors_iff] at hu
  rcases hu with ⟨i₀, hi₀⟩
  by_contra hnone
  push Not at hnone
  let w' : ℕ → Bool := fun k ↦ w (N + k)
  have hsub : InfiniteWord.oneSidedLanguageOfLength w' u.length ⊆
      InfiniteWord.oneSidedLanguageOfLength w u.length \ {u} := by
    rintro v hv
    rw [InfiniteWord.mem_oneSidedLanguageOfLength_iff] at hv
    rcases hv with ⟨j, rfl⟩
    refine ⟨InfiniteWord.mem_oneSidedLanguageOfLength_iff.2 ⟨N + j, ?_⟩, ?_⟩
    · refine List.ext_getElem (by simp) fun r hr _ ↦ ?_
      simp only [InfiniteWord.length_infSlice] at hr
      rw [InfiniteWord.getElem_infSlice, InfiniteWord.getElem_infSlice, Nat.add_assoc]
    · intro hEq
      have h' : InfiniteWord.infSlice w (N + j) u.length = u := by
        rw [← hEq]
        refine List.ext_getElem (by simp) fun r hr _ ↦ ?_
        simp only [InfiniteWord.length_infSlice] at hr
        rw [InfiniteWord.getElem_infSlice, InfiniteWord.getElem_infSlice, Nat.add_assoc]
      exact hnone (N + j) (by omega) h'
  have hfin := InfiniteWord.oneSidedLanguageOfLength_finite w u.length
  have hu_mem : u ∈ InfiniteWord.oneSidedLanguageOfLength w u.length :=
    InfiniteWord.mem_oneSidedLanguageOfLength_iff.2 ⟨i₀, hi₀⟩
  have hw_card : (InfiniteWord.oneSidedLanguageOfLength w u.length).ncard = u.length + 1 := by
    rw [← InfiniteWord.oneSidedComplexity_def]
    exact isSturmianNatWord_iff.1 hw u.length
  have hlt : (InfiniteWord.oneSidedLanguageOfLength w' u.length).ncard <
      (InfiniteWord.oneSidedLanguageOfLength w u.length).ncard := by
    calc
      (InfiniteWord.oneSidedLanguageOfLength w' u.length).ncard
          ≤ (InfiniteWord.oneSidedLanguageOfLength w u.length \ {u}).ncard :=
            Set.ncard_le_ncard hsub hfin.sdiff
      _ = (InfiniteWord.oneSidedLanguageOfLength w u.length).ncard - 1 :=
          Set.ncard_sdiff_singleton_of_mem hu_mem
      _ < (InfiniteWord.oneSidedLanguageOfLength w u.length).ncard := by omega
  rw [hw_card] at hlt
  have hlt' : InfiniteWord.oneSidedComplexity w' u.length ≤ u.length := by
    rw [InfiniteWord.oneSidedComplexity_def]; omega
  rcases (InfiniteWord.morse_hedlund_oneSided w' ⟨u.length, by omega⟩).1 with ⟨p, hp, M, hM⟩
  apply not_isEventuallyPeriodic_of_isSturmian hw
  refine InfiniteWord.isEventuallyPeriodicOneSided_iff.2 ⟨p, hp, N + M, fun i hi ↦ ?_⟩
  have := hM (i - N) (by omega)
  dsimp [w'] at this
  rwa [show N + (i - N + p) = i + p by omega, show N + (i - N) = i by omega] at this

/-- Any lower or upper mechanical sequence of irrational slope $\alpha \in [0, 1]$ is not
eventually periodic. -/
theorem not_isEventuallyPeriodic_of_irrational_mech {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hirr : Irrational α) (ρ : ℝ) (w : ℕ → Bool)
    (hw : w = lowerMechSeq α ρ ∨ w = upperMechSeq α ρ) :
    ¬ InfiniteWord.IsEventuallyPeriodicOneSided w := by
  intro hev
  obtain ⟨p, hp, N, hN⟩ := InfiniteWord.isEventuallyPeriodicOneSided_iff.1 hev
  have hbound : ∀ k : ℕ,
      |((InfiniteWord.infSlice w 0 k).countTrue : ℝ) - (k : ℝ) * α| ≤ 2 := fun k ↦ by
    rcases hw with rfl | rfl
    · have hc := countTrue_infSlice_lowerMechSeq hα ρ 0 k
      simp only [zero_add, Nat.cast_zero, mul_zero] at hc
      have hcast : ((InfiniteWord.infSlice (lowerMechSeq α ρ) 0 k).countTrue : ℝ) =
          (⌊α * (k : ℝ) + ρ⌋ : ℝ) - (⌊ρ⌋ : ℝ) := by exact_mod_cast hc
      have h2 : |(⌊α * (k : ℝ) + ρ⌋ : ℝ) - (α * (k : ℝ) + ρ)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [Int.floor_le (α * (k : ℝ) + ρ),
          Int.lt_floor_add_one (α * (k : ℝ) + ρ)]
      have h3 : |ρ - (⌊ρ⌋ : ℝ)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [Int.floor_le ρ, Int.lt_floor_add_one ρ]
      rw [hcast, show (⌊α * (k : ℝ) + ρ⌋ : ℝ) - (⌊ρ⌋ : ℝ) - (k : ℝ) * α =
          ((⌊α * (k : ℝ) + ρ⌋ : ℝ) - (α * (k : ℝ) + ρ)) + (ρ - (⌊ρ⌋ : ℝ)) by ring]
      exact (abs_add_le _ _).trans (by linarith)
    · have hc := countTrue_infSlice_upperMechSeq hα ρ 0 k
      simp only [zero_add, Nat.cast_zero, mul_zero] at hc
      have hcast : ((InfiniteWord.infSlice (upperMechSeq α ρ) 0 k).countTrue : ℝ) =
          (⌈α * (k : ℝ) + ρ⌉ : ℝ) - (⌈ρ⌉ : ℝ) := by exact_mod_cast hc
      have h2 : |(⌈α * (k : ℝ) + ρ⌉ : ℝ) - (α * (k : ℝ) + ρ)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [Int.le_ceil (α * (k : ℝ) + ρ),
          Int.ceil_lt_add_one (α * (k : ℝ) + ρ)]
      have h3 : |ρ - (⌈ρ⌉ : ℝ)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [Int.le_ceil ρ, Int.ceil_lt_add_one ρ]
      rw [hcast, show (⌈α * (k : ℝ) + ρ⌉ : ℝ) - (⌈ρ⌉ : ℝ) - (k : ℝ) * α =
          ((⌈α * (k : ℝ) + ρ⌉ : ℝ) - (α * (k : ℝ) + ρ)) + (ρ - (⌈ρ⌉ : ℝ)) by ring]
      exact (abs_add_le _ _).trans (by linarith)
  set s : ℕ → ℕ := fun k ↦ (InfiniteWord.infSlice w 0 k).countTrue
  set b : ℕ := (InfiniteWord.infSlice w N p).countTrue
  have hs_step : ∀ k : ℕ, s (N + k * p) = s N + k * b := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : InfiniteWord.infSlice w 0 (N + (k + 1) * p) =
          InfiniteWord.infSlice w 0 (N + k * p) ++ InfiniteWord.infSlice w (N + k * p) p := by
        rw [Nat.succ_mul, ← Nat.add_assoc, InfiniteWord.infSlice_add, zero_add]
      have hblk : InfiniteWord.infSlice w (N + k * p) p = InfiniteWord.infSlice w N p := by
        refine List.ext_getElem (by simp) fun r hr _ ↦ ?_
        rw [InfiniteWord.getElem_infSlice, InfiniteWord.getElem_infSlice]
        clear hbound ih hsplit
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [Nat.succ_mul, show N + (k * p + p) + r = (N + k * p + r) + p by ring,
            hN _ (by omega)]
          exact ihk (by simpa using hr)
      have hcnt := congrArg List.countTrue hsplit
      rw [List.countTrue_append, hblk] at hcnt
      change s (N + (k + 1) * p) = s (N + k * p) + b at hcnt
      rw [hcnt, ih, Nat.succ_mul]; ring
  have hdiff_ne : (p : ℝ) * α - (b : ℝ) ≠ 0 := fun h0 ↦ by
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
    exact hirr ⟨(b : ℚ) / (p : ℚ), by push_cast; rw [div_eq_iff hp0]; linarith⟩
  set δ : ℝ := |(p : ℝ) * α - (b : ℝ)|
  have hδ_pos : 0 < δ := abs_pos.2 hdiff_ne
  obtain ⟨k, hk⟩ := exists_nat_gt ((4 + |((s N : ℝ) - (N : ℝ) * α)|) / δ)
  have h1 := hbound (N + k * p)
  have h2 := hbound N
  have hEq : ((s (N + k * p) : ℝ) - ((N + k * p : ℕ) : ℝ) * α) =
      ((s N : ℝ) - (N : ℝ) * α) - (k : ℝ) * ((p : ℝ) * α - (b : ℝ)) := by
    rw [hs_step k]; push_cast; ring
  have h3 : (k : ℝ) * δ ≤ |((s (N + k * p) : ℝ) - ((N + k * p : ℕ) : ℝ) * α)| +
      |((s N : ℝ) - (N : ℝ) * α)| := by
    have h4 : (k : ℝ) * ((p : ℝ) * α - (b : ℝ)) =
        ((s N : ℝ) - (N : ℝ) * α) - ((s (N + k * p) : ℝ) - ((N + k * p : ℕ) : ℝ) * α) := by
      linarith
    have h5 : |(k : ℝ) * ((p : ℝ) * α - (b : ℝ))| = (k : ℝ) * δ := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    rw [← h5, h4]
    exact (abs_sub _ _).trans (by rw [add_comm])
  have hk_mul : 4 + |((s N : ℝ) - (N : ℝ) * α)| < (k : ℝ) * δ := by
    rwa [div_lt_iff₀ hδ_pos] at hk
  linarith

/-- The subword complexity of any lower mechanical sequence `lowerMechSeq α ρ` at length `n` is
at most `n + 1`. -/
theorem complexity_le_of_lowerMechSeq (α ρ : ℝ) (n : ℕ) :
    InfiniteWord.oneSidedComplexity (lowerMechSeq α ρ) n ≤ n + 1 := by
  classical
  let E : Finset ℝ := (Finset.range (n + 1)).image fun k : ℕ ↦ Int.fract (-(k : ℝ) * α)
  have h0E : (0 : ℝ) ∈ E := Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), by simp⟩
  have hE_card : E.card ≤ n + 1 := Finset.card_image_le.trans_eq (Finset.card_range (n + 1))
  let tag : ℕ → E := fun i ↦
    let x : ℝ := Int.fract (ρ + (i : ℝ) * α)
    let S : Finset ℝ := E.filter (· ≤ x)
    have hSne : S.Nonempty := ⟨0, Finset.mem_filter.2 ⟨h0E, Int.fract_nonneg _⟩⟩
    ⟨S.max' hSne, (Finset.mem_filter.1 (Finset.max'_mem S hSne)).1⟩
  have hshift : ∀ i : ℕ, InfiniteWord.infSlice (lowerMechSeq α ρ) i n =
      lowerMechWord n α (Int.fract (ρ + (i : ℝ) * α)) := fun i ↦ by
    refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
    simp only [InfiniteWord.length_infSlice] at hk
    rw [InfiniteWord.getElem_infSlice, getElem_lowerMechWord]
    have h1 : lowerMechSeq α ρ (i + k) = lowerMechSeq α (ρ + (i : ℝ) * α) k := by
      simp only [lowerMechSeq_apply, lowerMechInt_def]
      congr 2; push_cast; ring_nf
    rw [h1]
    have h2 := lowerMechSeq_add_int α (Int.fract (ρ + (i : ℝ) * α)) ⌊ρ + (i : ℝ) * α⌋ k
    rwa [Int.fract_add_floor] at h2
  have htag_eq : ∀ i₁ i₂ : ℕ, tag i₁ = tag i₂ →
      InfiniteWord.infSlice (lowerMechSeq α ρ) i₁ n =
        InfiniteWord.infSlice (lowerMechSeq α ρ) i₂ n := by
    intro i₁ i₂ hEq
    rw [hshift i₁, hshift i₂]
    set x₁ : ℝ := Int.fract (ρ + (i₁ : ℝ) * α)
    set x₂ : ℝ := Int.fract (ρ + (i₂ : ℝ) * α)
    wlog hle : x₁ ≤ x₂ generalizing i₁ i₂ x₁ x₂
    · exact (this i₂ i₁ hEq.symm (le_of_not_ge hle)).symm
    have hfl_eq : ∀ k ≤ n, ⌊α * (k : ℝ) + x₁⌋ = ⌊α * (k : ℝ) + x₂⌋ := fun k hk ↦ by
      by_contra hne
      have hmono : ⌊α * (k : ℝ) + x₁⌋ < ⌊α * (k : ℝ) + x₂⌋ :=
        lt_of_le_of_ne (Int.floor_mono (by linarith)) hne
      set m : ℤ := ⌊α * (k : ℝ) + x₂⌋
      have hm_le : (m : ℝ) ≤ α * (k : ℝ) + x₂ := Int.floor_le _
      have hm_gt : α * (k : ℝ) + x₁ < (m : ℝ) := by
        have hlt : α * (k : ℝ) + x₁ < (⌊α * (k : ℝ) + x₁⌋ : ℝ) + 1 :=
          Int.lt_floor_add_one _
        have hm1 : (⌊α * (k : ℝ) + x₁⌋ : ℝ) + 1 ≤ (m : ℝ) := by
          exact_mod_cast (by omega : ⌊α * (k : ℝ) + x₁⌋ + 1 ≤ m)
        linarith
      set e : ℝ := (m : ℝ) - (k : ℝ) * α
      have hx₁_nn : 0 ≤ x₁ := Int.fract_nonneg _
      have hx₂_lt : x₂ < 1 := Int.fract_lt_one _
      have he_Ico : e ∈ Set.Ico (0 : ℝ) 1 := ⟨by dsimp [e]; linarith, by dsimp [e]; linarith⟩
      have he_fr : e = Int.fract (-(k : ℝ) * α) := by
        rw [eq_comm, Int.fract_eq_iff]
        refine ⟨he_Ico.1, he_Ico.2, ⟨-m, ?_⟩⟩
        dsimp [e]; push_cast; ring
      have he_mem : e ∈ E := Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by omega), he_fr.symm⟩
      have he_filt2 : e ∈ E.filter (· ≤ x₂) := Finset.mem_filter.2 ⟨he_mem, by dsimp [e]; linarith⟩
      have hmax_eq : (tag i₁ : ℝ) = (tag i₂ : ℝ) := congrArg Subtype.val hEq
      have hle_max2 : e ≤ (tag i₂ : ℝ) := Finset.le_max' _ e he_filt2
      have hmax1_le_x1 : (tag i₁ : ℝ) ≤ x₁ :=
        (Finset.mem_filter.1 (Finset.max'_mem (E.filter (· ≤ x₁))
          ⟨0, Finset.mem_filter.2 ⟨h0E, Int.fract_nonneg _⟩⟩)).2
      dsimp [e] at hle_max2; linarith
    refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
    simp only [length_lowerMechWord] at hk
    rw [getElem_lowerMechWord, getElem_lowerMechWord, lowerMechSeq_apply, lowerMechSeq_apply,
      lowerMechInt_def, lowerMechInt_def, hfl_eq (k + 1) hk, hfl_eq k (by omega)]
  let φ : Set.range tag → List Bool := fun y ↦
    InfiniteWord.infSlice (lowerMechSeq α ρ) y.2.choose n
  have hcov : InfiniteWord.oneSidedLanguageOfLength (lowerMechSeq α ρ) n ⊆ Set.range φ := by
    rintro u hmem
    rw [InfiniteWord.mem_oneSidedLanguageOfLength_iff] at hmem
    rcases hmem with ⟨i, rfl⟩
    exact ⟨⟨tag i, i, rfl⟩,
      htag_eq _ i (Classical.choose_spec (⟨i, rfl⟩ : ∃ b, tag b = tag i))⟩
  calc
    InfiniteWord.oneSidedComplexity (lowerMechSeq α ρ) n
        = (InfiniteWord.oneSidedLanguageOfLength (lowerMechSeq α ρ) n).ncard :=
            InfiniteWord.oneSidedComplexity_def (lowerMechSeq α ρ) n
    _ ≤ (Set.range φ).ncard := Set.ncard_le_ncard hcov (Set.finite_range φ)
    _ ≤ Nat.card (Set.range tag) := by
        rw [← Set.image_univ]
        exact (Set.ncard_image_le Set.finite_univ).trans_eq (Set.ncard_univ _)
    _ = (Set.range tag).ncard := (Set.ncard_def _).symm
    _ ≤ (Set.univ : Set E).ncard := Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
    _ = E.card := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ n + 1 := hE_card

/-- The subword complexity of any upper mechanical sequence `upperMechSeq α ρ` at length `n` is
at most `n + 1`. -/
theorem complexity_le_of_upperMechSeq (α ρ : ℝ) (n : ℕ) :
    InfiniteWord.oneSidedComplexity (upperMechSeq α ρ) n ≤ n + 1 := by
  classical
  let E : Finset ℝ := (Finset.range (n + 1)).image fun k : ℕ ↦ Int.fract (-(k : ℝ) * α)
  have h0E : (0 : ℝ) ∈ E := Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), by simp⟩
  have hE_card : E.card ≤ n + 1 := Finset.card_image_le.trans_eq (Finset.card_range (n + 1))
  let tag : ℕ → E := fun i ↦
    let x : ℝ := Int.fract (ρ + (i : ℝ) * α)
    let S : Finset ℝ := E.filter (x ≤ ·)
    if hS : S.Nonempty then ⟨S.min' hS, (Finset.mem_filter.1 (Finset.min'_mem S hS)).1⟩
    else ⟨0, h0E⟩
  have hshift : ∀ i : ℕ, InfiniteWord.infSlice (upperMechSeq α ρ) i n =
      upperMechWord n α (Int.fract (ρ + (i : ℝ) * α)) := fun i ↦ by
    refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
    simp only [InfiniteWord.length_infSlice] at hk
    rw [InfiniteWord.getElem_infSlice, getElem_upperMechWord]
    have h1 : upperMechSeq α ρ (i + k) = upperMechSeq α (ρ + (i : ℝ) * α) k := by
      simp only [upperMechSeq_apply, upperMechInt_def]
      congr 2; push_cast; ring_nf
    rw [h1]
    have h2 := upperMechSeq_add_int α (Int.fract (ρ + (i : ℝ) * α)) ⌊ρ + (i : ℝ) * α⌋ k
    rwa [Int.fract_add_floor] at h2
  have hupper_no_cut : ∀ x₁ x₂ : ℝ, 0 ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ 1 →
      (∀ e ∈ E, ¬ (x₁ ≤ e ∧ e < x₂)) →
      ∀ k ≤ n, ⌈α * (k : ℝ) + x₁⌉ = ⌈α * (k : ℝ) + x₂⌉ := by
    intro x₁ x₂ _ _ _ hno k hk
    by_contra hne
    have hmono : ⌈α * (k : ℝ) + x₁⌉ < ⌈α * (k : ℝ) + x₂⌉ :=
      lt_of_le_of_ne (Int.ceil_mono (by linarith)) hne
    set m : ℤ := ⌈α * (k : ℝ) + x₁⌉
    have hm_ge : α * (k : ℝ) + x₁ ≤ (m : ℝ) := Int.le_ceil _
    have hm_lt : (m : ℝ) < α * (k : ℝ) + x₂ := by
      by_contra hge
      rw [not_lt] at hge
      have := Int.ceil_le.2 hge
      omega
    set e : ℝ := (m : ℝ) - (k : ℝ) * α
    have he_ge : x₁ ≤ e := by dsimp [e]; linarith
    have he_lt : e < x₂ := by dsimp [e]; linarith
    have he_fr : e = Int.fract (-(k : ℝ) * α) := by
      rw [eq_comm, Int.fract_eq_iff]
      refine ⟨by linarith, by linarith, ⟨-m, ?_⟩⟩
      dsimp [e]; push_cast; ring
    exact hno e (Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by omega), he_fr.symm⟩) ⟨he_ge, he_lt⟩
  have htag_eq : ∀ i₁ i₂ : ℕ, tag i₁ = tag i₂ →
      InfiniteWord.infSlice (upperMechSeq α ρ) i₁ n =
        InfiniteWord.infSlice (upperMechSeq α ρ) i₂ n := by
    intro i₁ i₂ hEq
    rw [hshift i₁, hshift i₂]
    set x₁ : ℝ := Int.fract (ρ + (i₁ : ℝ) * α)
    set x₂ : ℝ := Int.fract (ρ + (i₂ : ℝ) * α)
    wlog hle : x₁ ≤ x₂ generalizing i₁ i₂ x₁ x₂
    · exact (this i₂ i₁ hEq.symm (le_of_not_ge hle)).symm
    have hx₁_nn : 0 ≤ x₁ := Int.fract_nonneg _
    have hx₂_lt : x₂ < 1 := Int.fract_lt_one _
    let S₁ : Finset ℝ := E.filter (x₁ ≤ ·)
    let S₂ : Finset ℝ := E.filter (x₂ ≤ ·)
    by_cases hS₂ : S₂.Nonempty
    · have hS₁ : S₁.Nonempty :=
        let ⟨y, hy⟩ := hS₂; ⟨y, Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hy).1,
          hle.trans (Finset.mem_filter.1 hy).2⟩⟩
      have htag1 : (tag i₁ : ℝ) = S₁.min' hS₁ := by
        dsimp only [tag]; exact congrArg Subtype.val (dite_eq_left hS₁)
      have htag2 : (tag i₂ : ℝ) = S₂.min' hS₂ := by
        dsimp only [tag]; exact congrArg Subtype.val (dite_eq_left hS₂)
      have hmin_eq : S₁.min' hS₁ = S₂.min' hS₂ := by
        rw [← htag1, ← htag2, congrArg Subtype.val hEq]
      have hno : ∀ e ∈ E, ¬ (x₁ ≤ e ∧ e < x₂) := fun e he ⟨he1, he2⟩ ↦ by
        have hle_min : S₁.min' hS₁ ≤ e := Finset.min'_le S₁ e (Finset.mem_filter.2 ⟨he, he1⟩)
        have hx2_le_min : x₂ ≤ S₂.min' hS₂ := (Finset.mem_filter.1 (Finset.min'_mem S₂ hS₂)).2
        linarith
      have hcl_eq := hupper_no_cut x₁ x₂ hx₁_nn hle hx₂_lt.le hno
      refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
      simp only [length_upperMechWord] at hk
      rw [getElem_upperMechWord, getElem_upperMechWord, upperMechSeq_apply, upperMechSeq_apply,
        upperMechInt_def, upperMechInt_def, hcl_eq (k + 1) hk, hcl_eq k (by omega)]
    · by_cases hS₁ : S₁.Nonempty
      · have htag1 : (tag i₁ : ℝ) = S₁.min' hS₁ := by
          dsimp only [tag]; exact congrArg Subtype.val (dite_eq_left hS₁)
        have htag2 : (tag i₂ : ℝ) = 0 := by
          dsimp only [tag]; exact congrArg Subtype.val (dite_eq_right hS₂)
        have hhv := congrArg Subtype.val hEq
        have hmin0 : S₁.min' hS₁ = 0 := by linarith
        have hx1_le0 : x₁ ≤ 0 := by
          have := (Finset.mem_filter.1 (Finset.min'_mem S₁ hS₁)).2; linarith
        have hx1_eq0 : x₁ = 0 := le_antisymm hx1_le0 hx₁_nn
        have hno2 : ∀ e ∈ E, ¬ (x₂ ≤ e ∧ e < 1) := fun e he ⟨he1, _⟩ ↦
          hS₂ ⟨e, Finset.mem_filter.2 ⟨he, he1⟩⟩
        have hcl_eq := hupper_no_cut x₂ 1 (Int.fract_nonneg _) hx₂_lt.le le_rfl hno2
        refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
        simp only [length_upperMechWord] at hk
        rw [getElem_upperMechWord, getElem_upperMechWord, upperMechSeq_apply, upperMechSeq_apply,
          upperMechInt_def, upperMechInt_def, hx1_eq0, add_zero, add_zero, hcl_eq (k + 1) hk,
          hcl_eq k (by omega)]
        have hadd1 : ∀ r : ℕ, ⌈α * (r : ℝ) + 1⌉ = ⌈α * (r : ℝ)⌉ + 1 := fun r ↦ by
          rw [← Int.cast_one (R := ℝ), Int.ceil_add_intCast]
        rw [hadd1 (k + 1), hadd1 k]
        congr 1; exact propext (by omega)
      · have hno : ∀ e ∈ E, ¬ (x₁ ≤ e ∧ e < x₂) := fun e he ⟨he1, _⟩ ↦
          hS₁ ⟨e, Finset.mem_filter.2 ⟨he, he1⟩⟩
        have hcl_eq := hupper_no_cut x₁ x₂ hx₁_nn hle hx₂_lt.le hno
        refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
        simp only [length_upperMechWord] at hk
        rw [getElem_upperMechWord, getElem_upperMechWord, upperMechSeq_apply, upperMechSeq_apply,
          upperMechInt_def, upperMechInt_def, hcl_eq (k + 1) hk, hcl_eq k (by omega)]
  let φ : Set.range tag → List Bool := fun y ↦
    InfiniteWord.infSlice (upperMechSeq α ρ) y.2.choose n
  have hcov : InfiniteWord.oneSidedLanguageOfLength (upperMechSeq α ρ) n ⊆ Set.range φ := by
    rintro u hmem
    rw [InfiniteWord.mem_oneSidedLanguageOfLength_iff] at hmem
    rcases hmem with ⟨i, rfl⟩
    exact ⟨⟨tag i, i, rfl⟩,
      htag_eq _ i (Classical.choose_spec (⟨i, rfl⟩ : ∃ b, tag b = tag i))⟩
  calc
    InfiniteWord.oneSidedComplexity (upperMechSeq α ρ) n
        = (InfiniteWord.oneSidedLanguageOfLength (upperMechSeq α ρ) n).ncard :=
            InfiniteWord.oneSidedComplexity_def (upperMechSeq α ρ) n
    _ ≤ (Set.range φ).ncard := Set.ncard_le_ncard hcov (Set.finite_range φ)
    _ ≤ Nat.card (Set.range tag) := by
        rw [← Set.image_univ]
        exact (Set.ncard_image_le Set.finite_univ).trans_eq (Set.ncard_univ _)
    _ = (Set.range tag).ncard := (Set.ncard_def _).symm
    _ ≤ (Set.univ : Set E).ncard := Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
    _ = E.card := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ n + 1 := hE_card

/-- Every balanced, non-eventually-periodic right-infinite binary word is equal to either
`lowerMechSeq α ρ` or `upperMechSeq α ρ` for some irrational slope $\alpha \in (0, 1)$ and
intercept $\rho \in [0, 1)$. -/
theorem exists_irrational_mech_of_balanced_aperiodic {w : ℕ → Bool}
    (hbal : IsBalancedNatWord w) (haper : ¬ InfiniteWord.IsEventuallyPeriodicOneSided w) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1, Irrational α ∧ ∃ ρ ∈ Set.Ico (0 : ℝ) 1,
      w = lowerMechSeq α ρ ∨ w = upperMechSeq α ρ := by
  let p : ℕ → ℕ := fun k ↦ (InfiniteWord.infSlice w 0 k).countTrue
  have hp_sub : ∀ u v : ℕ, u ≤ v → p v = p u + (InfiniteWord.infSlice w u (v - u)).countTrue := by
    intro u v huv
    have hsp : InfiniteWord.infSlice w 0 v =
        InfiniteWord.infSlice w 0 u ++ InfiniteWord.infSlice w u (v - u) := by
      have hadd := InfiniteWord.infSlice_add w 0 u (v - u)
      rwa [zero_add, show u + (v - u) = v by omega] at hadd
    have hc := congrArg List.countTrue hsp
    rwa [List.countTrue_append] at hc
  have hp_step : ∀ u₁ v₁ u₂ v₂ : ℕ, u₁ < v₁ → u₂ < v₂ →
      (((p v₁ : ℝ) - (p u₁ : ℝ) - 1) / ((v₁ : ℝ) - (u₁ : ℝ))) <
        (((p v₂ : ℝ) - (p u₂ : ℝ) + 1) / ((v₂ : ℝ) - (u₂ : ℝ))) := by
    intro u₁ v₁ u₂ v₂ huv₁ huv₂
    let N := max v₁ v₂
    have hbalN : IsBalancedWord (InfiniteWord.infSlice w 0 N) := by
      rw [isBalancedWord_iff_slices]
      intro i j k hi hj
      rw [InfiniteWord.length_infSlice] at hi hj
      have hslice : ∀ m : ℕ, m + k ≤ N →
          ((InfiniteWord.infSlice w 0 N).drop m).take k = InfiniteWord.infSlice w m k := by
        intro m hm
        rw [InfiniteWord.infSlice_drop, InfiniteWord.infSlice_take, zero_add,
          Nat.min_eq_left (by omega)]
      rw [hslice i hi, hslice j hj]
      exact isBalancedNatWord_iff.1 hbal i j k
    have hineq := balanced_slope_ineq_aux (InfiniteWord.infSlice w 0 N) hbalN
      ((v₁ - u₁) + (v₂ - u₂)) u₁ (v₁ - u₁) u₂ (v₂ - u₂) rfl (by omega) (by omega)
      (by rw [InfiniteWord.length_infSlice]; omega) (by rw [InfiniteWord.length_infSlice]; omega)
    have hslice_eq : ∀ u v : ℕ, u < v → v ≤ N →
        (((InfiniteWord.infSlice w 0 N).drop u).take (v - u)).countTrue = p v - p u := by
      intro u v huv hvN
      rw [InfiniteWord.infSlice_drop, InfiniteWord.infSlice_take, zero_add,
        Nat.min_eq_left (by omega)]
      have := hp_sub u v huv.le
      omega
    rw [hslice_eq u₁ v₁ huv₁ (le_max_left _ _), hslice_eq u₂ v₂ huv₂ (le_max_right _ _)] at hineq
    have hle₁ : p u₁ ≤ p v₁ := by have := hp_sub u₁ v₁ huv₁.le; omega
    have hle₂ : p u₂ ≤ p v₂ := by have := hp_sub u₂ v₂ huv₂.le; omega
    have hden₁ : (0 : ℝ) < (v₁ : ℝ) - (u₁ : ℝ) := by
      have : (u₁ : ℝ) < (v₁ : ℝ) := Nat.cast_lt.2 huv₁; linarith
    have hden₂ : (0 : ℝ) < (v₂ : ℝ) - (u₂ : ℝ) := by
      have : (u₂ : ℝ) < (v₂ : ℝ) := Nat.cast_lt.2 huv₂; linarith
    rw [div_lt_div_iff₀ hden₁ hden₂]
    have hnat : (v₂ - u₂) * (p v₁ - p u₁) <
        (v₁ - u₁) * (p v₂ - p u₂) + (v₁ - u₁) + (v₂ - u₂) := hineq
    have hreal : ((v₂ - u₂ : ℕ) : ℝ) * ((p v₁ - p u₁ : ℕ) : ℝ) <
        ((v₁ - u₁ : ℕ) : ℝ) * ((p v₂ - p u₂ : ℕ) : ℝ) +
          ((v₁ - u₁ : ℕ) : ℝ) + ((v₂ - u₂ : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub huv₁.le, Nat.cast_sub huv₂.le, Nat.cast_sub hle₁, Nat.cast_sub hle₂] at hreal
    linarith
  let S : Set ℝ :=
    {x : ℝ | ∃ u v : ℕ, u < v ∧ x = ((p v : ℝ) - (p u : ℝ) - 1) / ((v : ℝ) - (u : ℝ))}
  have hSne : S.Nonempty := ⟨_, 0, 1, Nat.zero_lt_one, rfl⟩
  have hSbd : BddAbove S := by
    refine ⟨((p 1 : ℝ) - (p 0 : ℝ) + 1) / (((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)), ?_⟩
    rintro _ ⟨u, v, huv, rfl⟩
    exact (hp_step u v 0 1 huv Nat.zero_lt_one).le
  set α : ℝ := sSup S
  have hα_bounds : ∀ u v : ℕ, u < v →
      ((p v : ℝ) - (p u : ℝ) - 1) / ((v : ℝ) - (u : ℝ)) ≤ α ∧
      α ≤ ((p v : ℝ) - (p u : ℝ) + 1) / ((v : ℝ) - (u : ℝ)) := fun u v huv ↦ by
    refine ⟨le_csSup hSbd ⟨u, v, huv, rfl⟩, csSup_le hSne ?_⟩
    rintro _ ⟨u', v', huv', rfl⟩
    exact (hp_step u' v' u v huv' huv).le
  have hρ_diff : ∀ i j : ℕ, (p j : ℝ) - α * (j : ℝ) ≤ (p i : ℝ) - α * (i : ℝ) + 1 := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hlo := (hα_bounds i j hij).1
      have hden : (0 : ℝ) < (j : ℝ) - (i : ℝ) := by
        have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.2 hij; linarith
      rw [div_le_iff₀ hden, mul_sub] at hlo
      linarith
    · linarith
    · have hhi := (hα_bounds j i hji).2
      have hden : (0 : ℝ) < (i : ℝ) - (j : ℝ) := by
        have : (j : ℝ) < (i : ℝ) := Nat.cast_lt.2 hji; linarith
      rw [le_div_iff₀ hden, mul_sub] at hhi
      linarith
  let R : Set ℝ := {y : ℝ | ∃ j : ℕ, y = (p j : ℝ) - α * (j : ℝ)}
  have hRne : R.Nonempty := ⟨(p 0 : ℝ) - α * ((0 : ℕ) : ℝ), 0, rfl⟩
  have hRbd : BddAbove R := ⟨(p 0 : ℝ) - α * ((0 : ℕ) : ℝ) + 1, by
    rintro _ ⟨j, rfl⟩; simpa using hρ_diff 0 j⟩
  set ρ₀ : ℝ := sSup R
  have hρ₀_bounds : ∀ j : ℕ, (p j : ℝ) ≤ α * (j : ℝ) + ρ₀ ∧ α * (j : ℝ) + ρ₀ ≤ (p j : ℝ) + 1 := by
    intro j
    have h1 : (p j : ℝ) - α * (j : ℝ) ≤ ρ₀ := le_csSup hRbd ⟨j, rfl⟩
    have h2 : ρ₀ ≤ (p j : ℝ) - α * (j : ℝ) + 1 := csSup_le hRne (by
      rintro _ ⟨k, rfl⟩; exact hρ_diff j k)
    constructor <;> linarith
  have hirr : Irrational α := by
    rintro ⟨q, hq⟩
    have hα_eq : α = (q.num : ℝ) / (q.den : ℝ) := by rw [← hq, Rat.cast_def]
    have hden_pos : 0 < q.den := q.pos
    have hbal_den : ∀ i j : ℕ,
        |((p (i + q.den) : ℤ) - (p i : ℤ)) - ((p (j + q.den) : ℤ) - (p j : ℤ))| ≤ 1 := by
      intro i j
      have hbi := hp_sub i (i + q.den) (by omega)
      have hbj := hp_sub j (j + q.den) (by omega)
      rw [Nat.add_sub_cancel_left] at hbi hbj
      have h1 := isBalancedNatWord_iff.1 hbal i j q.den
      have hbi' : ((p (i + q.den) : ℤ) - (p i : ℤ)) =
          ((InfiniteWord.infSlice w i q.den).countTrue : ℤ) := by omega
      have hbj' : ((p (j + q.den) : ℤ) - (p j : ℤ)) =
          ((InfiniteWord.infSlice w j q.den).countTrue : ℤ) := by omega
      rwa [hbi', hbj']
    have hdiff_range : ∀ j : ℕ, (q.num : ℝ) - 1 ≤ ((p (j + q.den) : ℝ) - (p j : ℝ)) ∧
        ((p (j + q.den) : ℝ) - (p j : ℝ)) ≤ (q.num : ℝ) + 1 := fun j ↦ by
      have h1 := hρ₀_bounds j
      have h2 := hρ₀_bounds (j + q.den)
      have hmul : α * (q.den : ℝ) = (q.num : ℝ) := by
        rw [hα_eq, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hden_pos.ne')]
      have hcast : α * ((j + q.den : ℕ) : ℝ) = α * (j : ℝ) + (q.num : ℝ) := by
        push_cast; linarith
      constructor <;> linarith
    have hmono_or : (∀ j : ℕ, (p (j + q.den) : ℤ) - (p j : ℤ) ≤ q.num) ∨
        (∀ j : ℕ, q.num ≤ (p (j + q.den) : ℤ) - (p j : ℤ)) := by
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      have hi1 := (hdiff_range i).2
      have hj1 := (hdiff_range j).1
      have hri : (p (i + q.den) : ℤ) - (p i : ℤ) = q.num + 1 := by
        have : ((p (i + q.den) : ℤ) - (p i : ℤ) : ℝ) ≤ (q.num : ℝ) + 1 := by exact_mod_cast hi1
        have hle : (p (i + q.den) : ℤ) - (p i : ℤ) ≤ q.num + 1 := by exact_mod_cast this
        omega
      have hrj : (p (j + q.den) : ℤ) - (p j : ℤ) = q.num - 1 := by
        have : (q.num : ℝ) - 1 ≤ ((p (j + q.den) : ℤ) - (p j : ℤ) : ℝ) := by exact_mod_cast hj1
        have hge : q.num - 1 ≤ (p (j + q.den) : ℤ) - (p j : ℤ) := by exact_mod_cast this
        omega
      have hbal_ij := hbal_den i j
      rw [abs_le] at hbal_ij
      omega
    have hev_const : ∃ M : ℕ, ∀ j ≥ M, (p (j + q.den) : ℤ) - (p j : ℤ) = q.num := by
      have hres : ∀ r : Fin q.den, ∃ K : ℕ, ∀ k ≥ K,
          (p (r + (k + 1) * q.den) : ℤ) - (p (r + k * q.den) : ℤ) = q.num := fun r ↦ by
        let f : ℕ → ℤ := fun k ↦ (p (r + k * q.den) : ℤ) - (k : ℤ) * q.num
        have hstep : ∀ k : ℕ, f (k + 1) - f k =
            (p (r + (k + 1) * q.den) : ℤ) - (p (r + k * q.den) : ℤ) - q.num := fun k ↦ by
          dsimp [f]; ring
        have hf_bd : ∀ k : ℕ, α * (r : ℝ) + ρ₀ - 1 ≤ (f k : ℝ) ∧ (f k : ℝ) ≤ α * (r : ℝ) + ρ₀ := by
          intro k
          have hk := hρ₀_bounds (r + k * q.den)
          have hmul : α * (q.den : ℝ) = (q.num : ℝ) := by
            rw [hα_eq, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hden_pos.ne')]
          have hf_eq : (f k : ℝ) = (p (r + k * q.den) : ℝ) - α * ((r + k * q.den : ℕ) : ℝ) +
              α * (r : ℝ) := by
            dsimp [f]; push_cast
            calc
              (p ((r : ℕ) + k * q.den) : ℝ) - (k : ℝ) * (q.num : ℝ)
                  = (p ((r : ℕ) + k * q.den) : ℝ) - (k : ℝ) * (α * (q.den : ℝ)) := by rw [hmul]
              _ = (p ((r : ℕ) + k * q.den) : ℝ) -
                    α * ((r : ℝ) + (k : ℝ) * (q.den : ℝ)) + α * (r : ℝ) := by ring
          constructor <;> linarith
        rcases hmono_or with hle_all | hge_all
        · have hanti : Antitone f := antitone_nat_of_succ_le fun k ↦ by
            have := hstep k
            have hle' := hle_all (r + k * q.den)
            rw [show (r : ℕ) + k * q.den + q.den = r + (k + 1) * q.den by
              rw [Nat.succ_mul, Nat.add_assoc]] at hle'
            omega
          let M : ℕ := Int.toNat (f 0 - ⌊α * (r : ℝ) + ρ₀ - 1⌋)
          have hbdd : ∀ k : ℕ, f 0 - (M : ℤ) ≤ f k := fun k ↦ by
            have hk := (hf_bd k).1
            have hfl := Int.floor_le (α * (r : ℝ) + ρ₀ - 1)
            have hle_z : ⌊α * (r : ℝ) + ρ₀ - 1⌋ ≤ f k := by exact_mod_cast le_trans hfl hk
            have hf0 : ⌊α * (r : ℝ) + ρ₀ - 1⌋ ≤ f 0 := by
              exact_mod_cast le_trans hfl (hf_bd 0).1
            have hM_eq : (M : ℤ) = f 0 - ⌊α * (r : ℝ) + ρ₀ - 1⌋ := by
              dsimp [M]; omega
            omega
          have hconst : ∃ K : ℕ, ∀ k ≥ K, f k = f K := by
            by_contra hnot
            have hdrop : ∀ m : ℕ, ∃ k : ℕ, f k ≤ f 0 - (m : ℤ) := fun m ↦ by
              induction m with
              | zero => exact ⟨0, by simp⟩
              | succ m ih =>
                rcases ih with ⟨k, hk⟩
                have hnot' := hnot
                push Not at hnot'
                obtain ⟨k', hk', hne⟩ := hnot' k
                have hlt : f k' < f k := lt_of_le_of_ne (hanti hk') hne
                exact ⟨k', by omega⟩
            obtain ⟨k, hk⟩ := hdrop (M + 1)
            have := hbdd k
            omega
          rcases hconst with ⟨K, hK⟩
          refine ⟨K, fun k hk ↦ ?_⟩
          have h1 := hK k hk
          have h2 := hK (k + 1) (by omega)
          have hs := hstep k
          rw [h1, h2] at hs
          omega
        · have hmono : Monotone f := monotone_nat_of_le_succ fun k ↦ by
            have := hstep k
            have hge' := hge_all (r + k * q.den)
            rw [show (r : ℕ) + k * q.den + q.den = r + (k + 1) * q.den by
              rw [Nat.succ_mul, Nat.add_assoc]] at hge'
            omega
          let M : ℕ := Int.toNat (⌈α * (r : ℝ) + ρ₀⌉ - f 0)
          have hbdd : ∀ k : ℕ, f k ≤ f 0 + (M : ℤ) := fun k ↦ by
            have hk := (hf_bd k).2
            have hcl := Int.le_ceil (α * (r : ℝ) + ρ₀)
            have hle_z : f k ≤ ⌈α * (r : ℝ) + ρ₀⌉ := by exact_mod_cast le_trans hk hcl
            have hf0 : f 0 ≤ ⌈α * (r : ℝ) + ρ₀⌉ := by
              exact_mod_cast le_trans (hf_bd 0).2 hcl
            have hM_eq : (M : ℤ) = ⌈α * (r : ℝ) + ρ₀⌉ - f 0 := by
              dsimp [M]; omega
            omega
          have hconst : ∃ K : ℕ, ∀ k ≥ K, f k = f K := by
            by_contra hnot
            have hinc : ∀ m : ℕ, ∃ k : ℕ, f 0 + (m : ℤ) ≤ f k := fun m ↦ by
              induction m with
              | zero => exact ⟨0, by simp⟩
              | succ m ih =>
                rcases ih with ⟨k, hk⟩
                have hnot' := hnot
                push Not at hnot'
                obtain ⟨k', hk', hne⟩ := hnot' k
                have hlt : f k < f k' := lt_of_le_of_ne (hmono hk') (Ne.symm hne)
                exact ⟨k', by omega⟩
            obtain ⟨k, hk⟩ := hinc (M + 1)
            have := hbdd k
            omega
          rcases hconst with ⟨K, hK⟩
          refine ⟨K, fun k hk ↦ ?_⟩
          have h1 := hK k hk
          have h2 := hK (k + 1) (by omega)
          have hs := hstep k
          rw [h1, h2] at hs
          omega
      choose Ks hKs using hres
      let Kmax : ℕ := (Finset.univ : Finset (Fin q.den)).sup Ks
      refine ⟨Kmax * q.den, fun j hj ↦ ?_⟩
      let r : Fin q.den := ⟨j % q.den, Nat.mod_lt j hden_pos⟩
      have hj_eq : j = (r : ℕ) + (j / q.den) * q.den := by
        have hdiv := Nat.div_add_mod j q.den
        rw [Nat.mul_comm] at hdiv
        dsimp [r]; omega
      have hj_add : j + q.den = (r : ℕ) + (j / q.den + 1) * q.den := by
        rw [Nat.succ_mul, ← Nat.add_assoc, ← hj_eq]
      have hjk : Kmax ≤ j / q.den := by
        rw [Nat.le_div_iff_mul_le hden_pos]; exact hj
      have hK_le : Ks r ≤ Kmax := Finset.le_sup (Finset.mem_univ r)
      have hr_eq := hKs r (j / q.den) (hK_le.trans hjk)
      rwa [← hj_eq, ← hj_add] at hr_eq
    rcases hev_const with ⟨M, hM⟩
    apply haper
    refine InfiniteWord.isEventuallyPeriodicOneSided_iff.2 ⟨q.den, hden_pos, M, fun i hi ↦ ?_⟩
    have h1 := hM i hi
    have h2 := hM (i + 1) (by omega)
    have hp1 : p (i + 1) = p i + (if w i then 1 else 0) := by
      have := hp_sub i (i + 1) (by omega)
      rw [Nat.add_sub_cancel_left] at this
      simp only [InfiniteWord.infSlice_one, List.countTrue_cons, List.countTrue_nil] at this
      change p (i + 1) = p i + _ at this; omega
    have hp2 : p (i + q.den + 1) = p (i + q.den) + (if w (i + q.den) then 1 else 0) := by
      have := hp_sub (i + q.den) (i + q.den + 1) (by omega)
      rw [Nat.add_sub_cancel_left] at this
      simp only [InfiniteWord.infSlice_one, List.countTrue_cons, List.countTrue_nil] at this
      change p (i + q.den + 1) = p (i + q.den) + _ at this; omega
    rw [show i + 1 + q.den = i + q.den + 1 by omega] at h2
    have hite : (if w (i + q.den) then 1 else 0) = if w i then 1 else 0 := by omega
    cases hwi : w i <;> cases hwq : w (i + q.den) <;> simp [hwi, hwq] at hite ⊢
  have hα_01 : α ∈ Set.Ioo (0 : ℝ) 1 := by
    have hle1 : α ≤ 1 := by
      by_contra hgt
      rw [not_le] at hgt
      obtain ⟨k, hk⟩ := exists_nat_gt ((1 + |ρ₀|) / (α - 1))
      have h1 := hρ₀_bounds k
      have hpk : (p k : ℝ) ≤ (k : ℝ) := by
        have : p k ≤ k := by simpa [p] using (InfiniteWord.infSlice w 0 k).countTrue_le_length
        exact_mod_cast this
      have hk_mul : 1 + |ρ₀| < (k : ℝ) * (α - 1) := by rwa [div_lt_iff₀ (by linarith)] at hk
      have hρ_le : -|ρ₀| ≤ ρ₀ := neg_abs_le ρ₀
      linarith
    have hge0 : 0 ≤ α := by
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨k, hk⟩ := exists_nat_gt ((1 + |ρ₀|) / (-α))
      have h1 := hρ₀_bounds k
      have hk_mul : 1 + |ρ₀| < (k : ℝ) * (-α) := by rwa [div_lt_iff₀ (by linarith)] at hk
      have hpk0 : (0 : ℝ) ≤ (p k : ℝ) := Nat.cast_nonneg _
      have hρ_le : ρ₀ ≤ |ρ₀| := le_abs_self ρ₀
      linarith
    refine ⟨lt_of_le_of_ne hge0 (Ne.symm fun h0 ↦ hirr ⟨0, by simp [h0]⟩),
      lt_of_le_of_ne hle1 (fun h1 ↦ hirr ⟨1, by simp [h1]⟩)⟩
  let ρ : ℝ := Int.fract ρ₀
  let m : ℤ := ⌊ρ₀⌋
  have hρ_mem : ρ ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hρ_bounds : ∀ j : ℕ, ((p j : ℤ) - m : ℝ) ≤ α * (j : ℝ) + ρ ∧
      α * (j : ℝ) + ρ ≤ ((p j : ℤ) - m + 1 : ℝ) := fun j ↦ by
    have hb := hρ₀_bounds j
    have hfl : ρ + (m : ℝ) = ρ₀ := Int.fract_add_floor ρ₀
    exact ⟨by push_cast; linarith [hb.1], by push_cast; linarith [hb.2]⟩
  have hp_diff : ∀ j : ℕ,
      ((p (j + 1) : ℤ) - m) - ((p j : ℤ) - m) = if w j then 1 else 0 := fun j ↦ by
    have := hp_sub j (j + 1) (by omega)
    rw [Nat.add_sub_cancel_left] at this
    simp only [InfiniteWord.infSlice_one, List.countTrue_cons, List.countTrue_nil] at this
    change p (j + 1) = p j + (0 + if w j then 1 else 0) at this
    have hc : ((p (j + 1) : ℤ) - (p j : ℤ)) = ((if w j then 1 else 0 : ℕ) : ℤ) := by omega
    have hsw : ((p (j + 1) : ℤ) - m) - ((p j : ℤ) - m) = (p (j + 1) : ℤ) - (p j : ℤ) := by ring
    rw [hsw, hc]
    cases w j <;> simp
  have hw_of_floor : (∀ j : ℕ, ⌊α * (j : ℝ) + ρ⌋ = (p j : ℤ) - m) → w = lowerMechSeq α ρ := by
    intro hfl; funext j
    rw [lowerMechSeq_apply, lowerMechInt_def, hfl (j + 1), hfl j, hp_diff j]
    cases w j <;> simp
  have hw_of_ceil : (∀ j : ℕ, ⌈α * (j : ℝ) + ρ⌉ - 1 = (p j : ℤ) - m) → w = upperMechSeq α ρ := by
    intro hcl; funext j
    rw [upperMechSeq_apply, upperMechInt_def]
    have h1 := hcl (j + 1)
    have h2 := hcl j
    have hd : ⌈α * ((j + 1 : ℕ) : ℝ) + ρ⌉ - ⌈α * (j : ℝ) + ρ⌉ =
        ((p (j + 1) : ℤ) - m) - ((p j : ℤ) - m) := by omega
    rw [hd, hp_diff j]
    cases w j <;> simp
  refine ⟨α, hα_01, hirr, ρ, hρ_mem, ?_⟩
  by_cases hInt : ∃ j₀ : ℕ, ∃ z : ℤ, α * (j₀ : ℝ) + ρ = (z : ℝ)
  · rcases hInt with ⟨j₀, z, hj₀⟩
    have hj_uniq : ∀ j : ℕ, j ≠ j₀ → ∀ k : ℤ, α * (j : ℝ) + ρ ≠ (k : ℝ) := by
      intro j hne k hk
      have hj_diff : ((j : ℝ) - (j₀ : ℝ)) ≠ 0 := by
        exact_mod_cast (by omega : (j : ℤ) - (j₀ : ℤ) ≠ 0)
      exact hirr ⟨((k : ℚ) - (z : ℚ)) / ((j : ℚ) - (j₀ : ℚ)), by
        push_cast; rw [div_eq_iff hj_diff]; linarith⟩
    have hfl_ne : ∀ j : ℕ, j ≠ j₀ → ⌊α * (j : ℝ) + ρ⌋ = (p j : ℤ) - m := fun j hne ↦ by
      have hb := hρ_bounds j
      have hne_z : α * (j : ℝ) + ρ ≠ (((p j : ℤ) - m + 1 : ℤ) : ℝ) :=
        hj_uniq j hne ((p j : ℤ) - m + 1)
      have hlt2 : α * (j : ℝ) + ρ < (((p j : ℤ) - m + 1 : ℤ) : ℝ) :=
        lt_of_le_of_ne (by push_cast; exact hb.2) hne_z
      exact Int.floor_eq_iff.2 ⟨by push_cast; exact hb.1, by push_cast at hlt2 ⊢; linarith⟩
    have hcl_ne : ∀ j : ℕ, j ≠ j₀ → ⌈α * (j : ℝ) + ρ⌉ - 1 = (p j : ℤ) - m := fun j hne ↦ by
      have hb := hρ_bounds j
      have hne1 : α * (j : ℝ) + ρ ≠ (((p j : ℤ) - m : ℤ) : ℝ) := hj_uniq j hne ((p j : ℤ) - m)
      have hlt1 : (((p j : ℤ) - m : ℤ) : ℝ) < α * (j : ℝ) + ρ :=
        lt_of_le_of_ne (by push_cast; exact hb.1) hne1.symm
      have hcl_eq : ⌈α * (j : ℝ) + ρ⌉ = (p j : ℤ) - m + 1 :=
        Int.ceil_eq_iff.2 ⟨by push_cast at hlt1 ⊢; linarith, by push_cast; exact hb.2⟩
      omega
    have h0 := hρ_bounds j₀
    rw [hj₀] at h0
    have hz_range : (p j₀ : ℤ) - m ≤ z ∧ z ≤ (p j₀ : ℤ) - m + 1 :=
      ⟨by exact_mod_cast h0.1, by exact_mod_cast h0.2⟩
    rcases (by omega : (p j₀ : ℤ) - m = z ∨ (p j₀ : ℤ) - m + 1 = z) with hlow | hup
    · left; refine hw_of_floor fun j ↦ ?_
      by_cases hj : j = j₀
      · subst hj; rw [hj₀, Int.floor_intCast, hlow]
      · exact hfl_ne j hj
    · right; refine hw_of_ceil fun j ↦ ?_
      by_cases hj : j = j₀
      · subst hj; rw [hj₀, Int.ceil_intCast]; omega
      · exact hcl_ne j hj
  · push Not at hInt
    left; refine hw_of_floor fun j ↦ ?_
    have hb := hρ_bounds j
    have hne_z : α * (j : ℝ) + ρ ≠ (((p j : ℤ) - m + 1 : ℤ) : ℝ) := hInt j ((p j : ℤ) - m + 1)
    have hlt2 : α * (j : ℝ) + ρ < (((p j : ℤ) - m + 1 : ℤ) : ℝ) :=
      lt_of_le_of_ne (by push_cast; exact hb.2) hne_z
    exact Int.floor_eq_iff.2 ⟨by push_cast; exact hb.1, by push_cast at hlt2 ⊢; linarith⟩

end SturmianAperiodic

end Papers.arxiv_2103_13619
