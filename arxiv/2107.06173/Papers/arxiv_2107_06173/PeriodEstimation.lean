module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaik Basheeruddin Shah, Vijay Kumar
   Chakka, Arikatla Satyanarayana Reddy, "Orthogonal and Non-Orthogonal Signal Representations
   Using New Transformation Matrices Having NPM Structure", arXiv:2107.06173 (v1),
   https://arxiv.org/abs/2107.06173, DOI: https://doi.org/10.1109/TSP.2020.2971936. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2107_06173.Defs
public import Papers.arxiv_2107_06173.NestedPeriodicDFT
public import Papers.arxiv_2107_06173.NonOrthogonalNPM
public import Papers.arxiv_2107_06173.OrthogonalCCPT
import Papers.arxiv_2107_06173.ConjugatePairSums
import Papers.arxiv_2107_06173.OCCPTReinterpretation

/-!
# Divisor Period, Frequency, Phase Estimation, and CCS Band-Pass Equivalence

Formalization of Section VIII-A (divisor period strength, hidden-period LCM recovery,
non-divisor obstruction, CCS splitting, sinusoidal frequency/phase extraction, and the $N = 54$
examples) and Section VIII-D (equivalence of DFT, CCPT$^{(1)}$, CCPT$^{(2)}$, and OCCPT
band-pass filtering via orthogonal projection onto Complex Conjugate Subspaces).

## Main declarations

* `Papers.arxiv_2107_06173.divisorPeriodStrength`,
  `Papers.arxiv_2107_06173.npmBlockStrength`: energy strength of divisor period subspaces.
* `Papers.arxiv_2107_06173.parseval_occpt_eq_sum_strength`,
  `Papers.arxiv_2107_06173.IsNestedPeriodicMatrix.signalMinimalPeriod_eq_active_lcm`,
  `Papers.arxiv_2107_06173.signalMinimalPeriod_occpt_eq_lcm`,
  `Papers.arxiv_2107_06173.not_dvd_lcm_divisors_of_not_dvd`: exact hidden-period LCM recovery
  and non-divisor obstruction.
* `Papers.arxiv_2107_06173.toEuclid`, `Papers.arxiv_2107_06173.ccsSubspace_orthogonal`,
  `Papers.arxiv_2107_06173.realCosSignal`,
  `Papers.arxiv_2107_06173.neg_arctan_occptCoeff_realCosSignal`: CCS mutual orthogonality and
  exact sinusoidal amplitude/frequency/phase recovery.
* `Papers.arxiv_2107_06173.occptBandFilter`, `Papers.arxiv_2107_06173.ccpt1BandFilter`,
  `Papers.arxiv_2107_06173.ccpt2BandFilter`, `Papers.arxiv_2107_06173.dftBandFilter`,
  `Papers.arxiv_2107_06173.bandFilter_eq_starProjection`: unifying proof that all four
  band-pass filters equal the orthogonal projection onto `ccsBandSubspace`.

## Source correspondence

* `bare_jrnl.tex` (`arXiv:2107.06173v1`):
  Section VIII-A `` (lines 1813–1880) and Section VIII-D (lines 2061–2114).
-/

public section

namespace Papers.arxiv_2107_06173

open scoped BigOperators Matrix ComplexConjugate InnerProductSpace

/-! ### Section VIII-A (part 1): Divisor period strength and hidden-period LCM recovery -/

/-- Strength of divisor period `p` computed from OCCPT coefficient pairs `(β0, β1)`. -/
noncomputable def divisorPeriodStrength (_N : ℕ) (β0 β1 : ℕ → ℤ → ℂ) (p : ℕ) : ℝ :=
  ∑ k ∈ ccpsIndexSet p, (‖β0 p (k : ℤ)‖ ^ 2 + ‖β1 p (k : ℤ)‖ ^ 2)

theorem divisorPeriodStrength_def (N : ℕ) (β0 β1 : ℕ → ℤ → ℂ) (p : ℕ) :
    divisorPeriodStrength N β0 β1 p =
      ∑ k ∈ ccpsIndexSet p, (‖β0 p (k : ℤ)‖ ^ 2 + ‖β1 p (k : ℤ)‖ ^ 2) := by
  rfl

theorem divisorPeriodStrength_nonneg (N : ℕ) (β0 β1 : ℕ → ℤ → ℂ) (p : ℕ) :
    0 ≤ divisorPeriodStrength N β0 β1 p := by
  rw [divisorPeriodStrength_def]
  exact Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Strength of the `i`-th divisor block `s_{p_i}` for an NPM coefficient vector `β`. -/
noncomputable def npmBlockStrength (N : ℕ) (β : Fin N → ℂ) (i : Fin N.divisors.card) : ℝ :=
  ∑ j : Fin (divisorOrderEmb N i).totient, ‖β (divisorIndexEquiv N ⟨i, j⟩)‖ ^ 2

theorem npmBlockStrength_def (N : ℕ) (β : Fin N → ℂ) (i : Fin N.divisors.card) :
    npmBlockStrength N β i =
      ∑ j : Fin (divisorOrderEmb N i).totient, ‖β (divisorIndexEquiv N ⟨i, j⟩)‖ ^ 2 := by
  rfl

theorem npmBlockStrength_nonneg (N : ℕ) (β : Fin N → ℂ) (i : Fin N.divisors.card) :
    0 ≤ npmBlockStrength N β i := by
  rw [npmBlockStrength_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem npmBlockStrength_pos_iff (N : ℕ) (β : Fin N → ℂ) (i : Fin N.divisors.card) :
    0 < npmBlockStrength N β i ↔
      ∃ j : Fin (divisorOrderEmb N i).totient, β (divisorIndexEquiv N ⟨i, j⟩) ≠ 0 := by
  rw [npmBlockStrength_def]
  constructor
  · intro hpos
    by_contra hzero
    push Not at hzero
    have hsum : (∑ j : Fin (divisorOrderEmb N i).totient,
        ‖β (divisorIndexEquiv N ⟨i, j⟩)‖ ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hzero j, norm_zero, zero_pow (by decide)]
    linarith
  · rintro ⟨j, hj⟩
    have hj_pos : 0 < ‖β (divisorIndexEquiv N ⟨i, j⟩)‖ ^ 2 :=
      sq_pos_iff.mpr (norm_ne_zero_iff.mpr hj)
    have hj_le : ‖β (divisorIndexEquiv N ⟨i, j⟩)‖ ^ 2 ≤
        ∑ j' : Fin (divisorOrderEmb N i).totient,
          ‖β (divisorIndexEquiv N ⟨i, j'⟩)‖ ^ 2 :=
      Finset.single_le_sum (f := fun j' ↦ ‖β (divisorIndexEquiv N ⟨i, j'⟩)‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    exact lt_of_lt_of_le hj_pos hj_le

/-- Weighted Parseval energy identity in terms of `divisorPeriodStrength`. -/
theorem parseval_occpt_eq_sum_strength (N : ℕ) [NeZero N] (x : Fin N → ℂ) :
    (∑ n : Fin N, ‖x n‖ ^ 2) =
      ∑ p ∈ N.divisors, 2 * (N : ℝ) * ccpsScale p *
        divisorPeriodStrength N (occptCoeff0 N x) (occptCoeff1 N x) p := by
  rw [parseval_occpt N x]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [divisorPeriodStrength_def, Finset.mul_sum]

private lemma exists_divisorOrderEmb_eq {N p : ℕ} (hp : p ∈ N.divisors) :
    ∃ i : Fin N.divisors.card, divisorOrderEmb N i = p := by
  have hr : p ∈ Set.range (divisorOrderEmb N) := by
    rw [divisorOrderEmb_def, Finset.range_orderEmbOfFin]
    exact hp
  exact hr

private lemma npmBlockStrength_occptVecOfCoeff (N : ℕ) (x : Fin N → ℂ)
    (i : Fin N.divisors.card) :
    npmBlockStrength N (occptVecOfCoeff N (occptCoeff0 N x) (occptCoeff1 N x)) i =
      divisorPeriodStrength N (occptCoeff0 N x) (occptCoeff1 N x) (divisorOrderEmb N i) := by
  let p := divisorOrderEmb N i
  rw [npmBlockStrength_def, divisorPeriodStrength_def]
  by_cases hp3 : 3 ≤ p
  · have hp2 : ¬ p ≤ 2 := by omega
    have hccps : ccpsIndexSet p = strictCoprimeHalfSet p := by
      rw [ccpsIndexSet_def, ite_eq_right hp2]
    rw [hccps]
    have hsplit : (∑ j : Fin p.totient, ‖occptVecOfCoeff N (occptCoeff0 N x) (occptCoeff1 N x)
        (divisorIndexEquiv N ⟨i, j⟩)‖ ^ 2) =
        ∑ r : Fin (p.totient / 2),
          (‖occptCoeff0 N x p (halfCoprimeOrderEmb p hp3 r : ℤ)‖ ^ 2 +
            ‖occptCoeff1 N x p (halfCoprimeOrderEmb p hp3 r : ℤ)‖ ^ 2) := by
      have hev := two_mul_card_strictCoprimeHalfSet hp3
      rw [card_strictCoprimeHalfSet hp3] at hev
      let e : Fin (p.totient / 2) × Bool ≃ Fin p.totient :=
        { toFun := fun rb ↦ ⟨2 * rb.1.1 + if rb.2 then 1 else 0, by
            have := rb.1.2; cases rb.2 <;> dsimp <;> omega⟩
          invFun := fun j ↦ (⟨j.1 / 2, by omega⟩, decide (j.1 % 2 = 1))
          left_inv := fun ⟨r, b⟩ ↦ by
            cases b
            · exact Prod.ext (Fin.ext (by dsimp; omega)) (decide_eq_false (by dsimp; omega))
            · exact Prod.ext (Fin.ext (by dsimp; omega)) (decide_eq_true (by dsimp; omega))
          right_inv := fun j ↦ by
            ext; dsimp
            by_cases h : j.1 % 2 = 1 <;> simp [h] <;> omega }
      rw [← e.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Fintype.sum_bool, add_comm]
      have h0 : (e (r, false)).1 % 2 = 0 := by dsimp [e]; omega
      have h1 : (e (r, true)).1 % 2 ≠ 0 := by dsimp [e]; omega
      have hc0 : ccsFreqAt p hp3 (e (r, false)) = halfCoprimeOrderEmb p hp3 r := by
        rw [ccsFreqAt_def]; congr 1; ext; dsimp [e]; omega
      have hc1 : ccsFreqAt p hp3 (e (r, true)) = halfCoprimeOrderEmb p hp3 r := by
        rw [ccsFreqAt_def]; congr 1; ext; dsimp [e]; omega
      simp [p, hp3, h0, h1, hc0, hc1]
    rw [hsplit]
    exact Finset.sum_bij (fun r _ ↦ halfCoprimeOrderEmb p hp3 r)
      (fun r _ ↦ halfCoprimeOrderEmb_mem hp3 r)
      (fun _ _ _ _ h ↦ (halfCoprimeOrderEmb p hp3).injective h)
      (fun k hk ↦ by
        have hr : k ∈ Set.range (halfCoprimeOrderEmb p hp3) := by
          rw [halfCoprimeOrderEmb_def, Finset.range_orderEmbOfFin]; exact hk
        rcases hr with ⟨r, rfl⟩; exact ⟨r, Finset.mem_univ r, rfl⟩)
      (fun _ _ ↦ rfl)
  · have hp1 : 1 ≤ p := divisorOrderEmb_pos i
    have hp2 : p ≤ 2 := by omega
    have htot : p.totient = 1 := by rcases (by omega : p = 1 ∨ p = 2) with h | h <;> simp [h]
    rw [ccpsIndexSet_def, ite_eq_left hp2, Finset.sum_singleton, occptCoeff1_def,
      ite_eq_left hp2, norm_zero, zero_pow (by decide), add_zero]
    rw [← (finCongr htot).symm.sum_comp, Fin.sum_univ_one]
    simp [p, hp3]

/-- Decomposes `x = M *ᵥ β` into active divisor-block components in `divisorSubspace N blocks i`. -/
theorem IsNestedPeriodicMatrix.decomp_active_blocks {N : ℕ} [NeZero N]
    {blocks : ∀ i : Fin N.divisors.card, Matrix (Fin N) (Fin (divisorOrderEmb N i).totient) ℂ}
    {M : Matrix (Fin N) (Fin N) ℂ} (hM : IsNestedPeriodicMatrix N blocks M)
    {x β : Fin N → ℂ} (hx : x = M *ᵥ β) :
    let active := Finset.univ.filter (fun i : Fin N.divisors.card ↦ 0 < npmBlockStrength N β i)
    let y : Fin N.divisors.card → Fin N → ℂ :=
      fun i ↦ blocks i *ᵥ fun j ↦ β (divisorIndexEquiv N ⟨i, j⟩)
    x = ∑ i ∈ active, y i ∧
      ∀ i ∈ active, y i ∈ divisorSubspace N blocks i ∧ y i ≠ 0 := by
  intro active y
  have hx_sum : x = ∑ i : Fin N.divisors.card, y i := by
    ext n
    simp only [hx, Matrix.mulVec, dotProduct, Finset.sum_apply, y]
    rw [← (divisorIndexEquiv N).sum_comp, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hM.eq_assemble, assembleNPM_apply_equiv]
  have hy_zero : ∀ i : Fin N.divisors.card, i ∉ active → y i = 0 := by
    intro i hi
    have hnot : ¬ ∃ j, β (divisorIndexEquiv N ⟨i, j⟩) ≠ 0 := by
      rw [← npmBlockStrength_pos_iff]
      simpa [active] using hi
    push Not at hnot
    ext n
    simp [y, Matrix.mulVec, dotProduct, hnot]
  refine ⟨?_, fun i hi ↦ ⟨?_, ?_⟩⟩
  · rw [hx_sum, ← Finset.sum_subset (Finset.subset_univ active) fun i _ hi ↦ hy_zero i hi]
  · have hy_span : y i = ∑ j : Fin (divisorOrderEmb N i).totient,
        β (divisorIndexEquiv N ⟨i, j⟩) • fun n ↦ blocks i n j := by
      ext n
      simp [y, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [hy_span, divisorSubspace_def]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · have hpos : 0 < npmBlockStrength N β i := (Finset.mem_filter.mp hi).2
    obtain ⟨j, hj⟩ := (npmBlockStrength_pos_iff N β i).mp hpos
    have hli : LinearIndependent ℂ (blocks i).col :=
      linearIndependent_iff_card_eq_finrank_span.mpr (by
        rw [Set.finrank, ← Matrix.rank_eq_finrank_span_cols, hM.rank_block i, Fintype.card_fin])
    have hy_span : y i = ∑ j' : Fin (divisorOrderEmb N i).totient,
        β (divisorIndexEquiv N ⟨i, j'⟩) • (blocks i).col j' := by
      ext n
      simp [y, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm, Matrix.col_apply]
    intro hy0
    have hv0 := Fintype.linearIndependent_iff.mp hli
      (fun j' ↦ β (divisorIndexEquiv N ⟨i, j'⟩)) (hy_span ▸ hy0) j
    exact hj hv0

/-- Exact hidden-period LCM recovery for any Nested Periodic Matrix `M` (``). -/
theorem IsNestedPeriodicMatrix.signalMinimalPeriod_eq_active_lcm {N : ℕ} [NeZero N]
    {blocks : ∀ i : Fin N.divisors.card, Matrix (Fin N) (Fin (divisorOrderEmb N i).totient) ℂ}
    {M : Matrix (Fin N) (Fin N) ℂ} (hM : IsNestedPeriodicMatrix N blocks M)
    {x β : Fin N → ℂ} (hx : x = M *ᵥ β) :
    let active := Finset.univ.filter (fun i : Fin N.divisors.card ↦ 0 < npmBlockStrength N β i)
    signalMinimalPeriod x = active.lcm (divisorOrderEmb N) := by
  intro active
  obtain ⟨hdecomp, hmem⟩ := hM.decomp_active_blocks hx
  let y : ∀ i ∈ active, Fin N → ℂ :=
    fun i _ ↦ blocks i *ᵥ fun j ↦ β (divisorIndexEquiv N ⟨i, j⟩)
  have hx_att : x = ∑ i ∈ active.attach, y i.1 i.2 := by
    rw [hdecomp]
    exact (Finset.sum_attach active (fun i ↦ blocks i *ᵥ fun j ↦
      β (divisorIndexEquiv N ⟨i, j⟩))).symm
  rw [hx_att]
  exact hM.signalMinimalPeriod_sum_eq_lcm active y (fun i hi ↦ (hmem i hi).1)
    fun i hi ↦ hM.signalMinimalPeriod_eq_of_mem_divisorSubspace (hmem i hi).1 (hmem i hi).2

theorem occptPeriodStrength_pos_iff (N : ℕ) (x : Fin N → ℂ) (p : ℕ) :
    0 < divisorPeriodStrength N (occptCoeff0 N x) (occptCoeff1 N x) p ↔
      ∃ k ∈ ccpsIndexSet p, occptCoeff0 N x p (k : ℤ) ≠ 0 ∨ occptCoeff1 N x p (k : ℤ) ≠ 0 := by
  rw [divisorPeriodStrength_def]
  constructor
  · intro hpos
    by_contra hzero
    push Not at hzero
    have hsum : (∑ k ∈ ccpsIndexSet p,
        (‖occptCoeff0 N x p (k : ℤ)‖ ^ 2 + ‖occptCoeff1 N x p (k : ℤ)‖ ^ 2)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [(hzero k hk).1, (hzero k hk).2]
      simp
    linarith
  · rintro ⟨k, hk, hne⟩
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum
      (fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) hk)
    rcases hne with h0 | h1
    · exact lt_of_lt_of_le (sq_pos_iff.mpr (norm_ne_zero_iff.mpr h0)) (le_add_of_nonneg_right
        (sq_nonneg _))
    · exact lt_of_lt_of_le (sq_pos_iff.mpr (norm_ne_zero_iff.mpr h1)) (le_add_of_nonneg_left
        (sq_nonneg _))

/-- Hidden-period LCM recovery using OCCPT `divisorPeriodStrength` (`lines 1838–1845`). -/
theorem signalMinimalPeriod_occpt_eq_lcm (N : ℕ) [NeZero N] (x : Fin N → ℂ) :
    let S := N.divisors.filter
      (fun p ↦ 0 < divisorPeriodStrength N (occptCoeff0 N x) (occptCoeff1 N x) p)
    signalMinimalPeriod x = S.lcm id := by
  intro S
  let β := occptVecOfCoeff N (occptCoeff0 N x) (occptCoeff1 N x)
  have hx : x = occptMatrix N *ᵥ β := by
    rw [occptMatrix_mulVec_occptVecOfCoeff, occptSynth_occptCoeff]
  have hact := (isNestedPeriodicMatrix_occptMatrix N).signalMinimalPeriod_eq_active_lcm hx
  dsimp only at hact
  rw [hact]
  have hS : S = Finset.image (divisorOrderEmb N) (Finset.univ.filter
      fun i : Fin N.divisors.card ↦ 0 < npmBlockStrength N β i) := by
    ext p
    simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hp, hpos⟩
      obtain ⟨i, rfl⟩ := exists_divisorOrderEmb_eq hp
      refine ⟨i, ?_, rfl⟩
      rwa [npmBlockStrength_occptVecOfCoeff]
    · rintro ⟨i, hpos, rfl⟩
      refine ⟨divisorOrderEmb_mem N i, ?_⟩
      rwa [← npmBlockStrength_occptVecOfCoeff]
  rw [hS, Finset.lcm_image]
  rfl

private lemma lcm_three_nine_eighteen : ({3, 9, 18} : Finset ℕ).lcm id = 18 := by
  decide

/-- Concrete $N = 54$ two-component signal with hidden periods `9` and `18` has period `18`. -/
theorem signalMinimalPeriod_add_nine_eighteen_54
    {i₉ i₁₈ : Fin (54 : ℕ).divisors.card}
    (hi₉ : divisorOrderEmb 54 i₉ = 9) (hi₁₈ : divisorOrderEmb 54 i₁₈ = 18)
    {x₁ x₂ : Fin 54 → ℂ}
    (hx₁ : x₁ ∈ divisorSubspace 54 (occptBlock 54) i₉) (hx₁0 : x₁ ≠ 0)
    (hx₂ : x₂ ∈ divisorSubspace 54 (occptBlock 54) i₁₈) (hx₂0 : x₂ ≠ 0) :
    signalMinimalPeriod (x₁ + x₂) = 18 := by
  have hne : i₉ ≠ i₁₈ := fun h ↦ by rw [h, hi₁₈] at hi₉; norm_num at hi₉
  have hM := isNestedPeriodicMatrix_occptMatrix 54
  let S : Finset (Fin (54 : ℕ).divisors.card) := {i₉, i₁₈}
  let y : ∀ i ∈ S, Fin 54 → ℂ := fun i _ ↦ if i = i₉ then x₁ else x₂
  have hsum : x₁ + x₂ = ∑ i ∈ S.attach, y i.1 i.2 := by
    rw [Finset.sum_attach S (fun i ↦ if i = i₉ then x₁ else x₂), Finset.sum_pair hne]
    simp [hne.symm]
  rw [hsum, hM.signalMinimalPeriod_sum_eq_lcm S y]
  · rw [Finset.lcm_insert, Finset.lcm_singleton, hi₉, hi₁₈]
    decide
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · simpa [y] using hx₁
    · rcases Finset.mem_singleton.mp hi' with rfl
      simpa [y, hne.symm] using hx₂
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · simpa [y] using hM.signalMinimalPeriod_eq_of_mem_divisorSubspace hx₁ hx₁0
    · rcases Finset.mem_singleton.mp hi' with rfl
      simpa [y, hne.symm] using hM.signalMinimalPeriod_eq_of_mem_divisorSubspace hx₂ hx₂0

private lemma lcm_divisors_dvd {N : ℕ} {S : Finset ℕ} (hS : S ⊆ N.divisors) :
    S.lcm id ∣ N :=
  Finset.lcm_dvd fun _ hp ↦ Nat.dvd_of_mem_divisors (hS hp)

/-- Non-divisor obstruction (`lines 1847–1852`): if `¬ (d ∣ N)`, no subset of `N.divisors`
has an LCM divisible by `d` (nor equal to `d`). -/
theorem not_dvd_lcm_divisors_of_not_dvd {N d : ℕ} (hd : ¬ d ∣ N)
    {S : Finset ℕ} (hS : S ⊆ N.divisors) :
    ¬ d ∣ S.lcm id ∧ S.lcm id ≠ d := by
  have hdvd : S.lcm id ∣ N := lcm_divisors_dvd hS
  refine ⟨fun h ↦ hd (h.trans hdvd), fun heq ↦ hd (heq ▸ hdvd)⟩

/-- At `N = 54`, `40` does not divide `54`, so `40` cannot be recovered as an LCM of divisors. -/
theorem not_dvd_54_forty_and_ne_lcm :
    ¬ 40 ∣ 54 ∧ ∀ S ⊆ (54 : ℕ).divisors, S.lcm id ≠ 40 :=
  ⟨by decide, fun _ hS ↦ (not_dvd_lcm_divisors_of_not_dvd (by decide) hS).2⟩

/-! ### Section VIII-A (part 2): CCS splitting and sinusoidal frequency/phase extraction -/

/-- Canonical linear equivalence between `Fin N → ℂ` and `EuclideanSpace ℂ (Fin N)`. -/
noncomputable def toEuclid (N : ℕ) : (Fin N → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin N) :=
  (EuclideanSpace.equiv (Fin N) ℂ).symm.toLinearEquiv

theorem toEuclid_def (N : ℕ) :
    toEuclid N = (EuclideanSpace.equiv (Fin N) ℂ).symm.toLinearEquiv := by
  rfl

@[simp]
theorem toEuclid_apply (N : ℕ) (x : Fin N → ℂ) (n : Fin N) :
    toEuclid N x n = x n := by
  rfl

@[simp]
theorem toEuclid_symm_apply (N : ℕ) (y : EuclideanSpace ℂ (Fin N)) (n : Fin N) :
    (toEuclid N).symm y n = y n := by
  rfl

/-- Inner product on `EuclideanSpace ℂ (Fin N)` expressed as `dotProduct (star u) v`. -/
theorem inner_toEuclid_eq_dot (N : ℕ) (u v : Fin N → ℂ) :
    ⟪toEuclid N u, toEuclid N v⟫_ℂ = dotProduct (star u) v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, toEuclid_def]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma ccpsVec_orthogonal_of_ne {N p₁ p₂ k₁ k₂ : ℕ} [NeZero N]
    (hp₁ : p₁ ∈ N.divisors) (hp₂ : p₂ ∈ N.divisors)
    (hk₁ : k₁ ∈ ccpsIndexSet p₁) (hk₂ : k₂ ∈ ccpsIndexSet p₂) (hne : (p₁, k₁) ≠ (p₂, k₂)) :
    ∀ u ∈ ({ccps1Vec N p₁ (k₁ : ℤ), ccps2Vec N p₁ (k₁ : ℤ)} : Set (Fin N → ℂ)),
      ∀ v ∈ ({ccps1Vec N p₂ (k₂ : ℤ), ccps2Vec N p₂ (k₂ : ℤ)} : Set (Fin N → ℂ)),
        ⟪toEuclid N u, toEuclid N v⟫_ℂ = 0 := by
  have hdvd₁ := Nat.dvd_of_mem_divisors hp₁
  have hdvd₂ := Nat.dvd_of_mem_divisors hp₂
  have h1pos : 1 ≤ p₁ := Nat.pos_of_mem_divisors hp₁
  have h2pos : 1 ≤ p₂ := Nat.pos_of_mem_divisors hp₂
  have hneq : ¬ (p₁ = p₂ ∧ k₁ = k₂) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)
  have h11 : ⟪toEuclid N (ccps1Vec N p₁ (k₁ : ℤ)),
      toEuclid N (ccps1Vec N p₂ (k₂ : ℤ))⟫_ℂ = 0 := by
    rw [inner_toEuclid_eq_dot]
    have hs := congrArg (Complex.ofReal : ℝ → ℂ)
      (sum_fin_ccps1_mul_ccps1 hdvd₁ hdvd₂ hk₁ hk₂ 0 0)
    simp only [sub_zero, hneq, ↓reduceIte, Complex.ofReal_zero] at hs
    simpa [dotProduct, ccps1Vec_apply, Complex.star_def, Complex.conj_ofReal] using hs
  have h22 : ⟪toEuclid N (ccps2Vec N p₁ (k₁ : ℤ)),
      toEuclid N (ccps2Vec N p₂ (k₂ : ℤ))⟫_ℂ = 0 := by
    rw [inner_toEuclid_eq_dot]
    have hs := congrArg (Complex.ofReal : ℝ → ℂ)
      (sum_fin_ccps2_mul_ccps2 hdvd₁ hdvd₂ hk₁ hk₂ 0 0)
    simp only [sub_zero, hneq, ↓reduceIte, Complex.ofReal_zero] at hs
    simpa [dotProduct, ccps2Vec_apply, Complex.star_def, Complex.conj_ofReal] using hs
  have h12 : ⟪toEuclid N (ccps1Vec N p₁ (k₁ : ℤ)),
      toEuclid N (ccps2Vec N p₂ (k₂ : ℤ))⟫_ℂ = 0 := by
    by_cases hp₂3 : 3 ≤ p₂
    · rw [inner_toEuclid_eq_dot]
      have hs := congrArg (Complex.ofReal : ℝ → ℂ)
        (sum_fin_ccps1_mul_ccps2 hdvd₁ hdvd₂ hp₂3 hk₁ hk₂ 0 0)
      simp only [sub_zero, hneq, ↓reduceIte, Complex.ofReal_zero] at hs
      simpa [dotProduct, ccps1Vec_apply, ccps2Vec_apply, Complex.star_def,
        Complex.conj_ofReal] using hs
    · have hk₂_eq : ccps2Vec N p₂ (k₂ : ℤ) = ccps1Vec N p₂ (k₂ : ℤ) := by
        rcases mem_ccpsIndexSet_iff.mp hk₂ with ⟨_, rfl⟩ | ⟨_, _⟩
        · ext n
          simpa [ccps1Vec_apply, ccps2Vec_apply] using
            (ccps1_eq_ccps2_of_le_two h2pos (by omega) hk₂ (n : ℤ)).symm
        · omega
      rw [hk₂_eq]
      exact h11
  have h21 : ⟪toEuclid N (ccps2Vec N p₁ (k₁ : ℤ)),
      toEuclid N (ccps1Vec N p₂ (k₂ : ℤ))⟫_ℂ = 0 := by
    by_cases hp₁3 : 3 ≤ p₁
    · rw [← inner_conj_symm]
      have hs := congrArg (Complex.ofReal : ℝ → ℂ)
        (sum_fin_ccps1_mul_ccps2 hdvd₂ hdvd₁ hp₁3 hk₂ hk₁ 0 0)
      have hneq' : ¬ (p₂ = p₁ ∧ k₂ = k₁) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1.symm h2.symm)
      simp only [sub_zero, hneq', ↓reduceIte, Complex.ofReal_zero] at hs
      rw [inner_toEuclid_eq_dot]
      have hdot : (star (ccps1Vec N p₂ (k₂ : ℤ)) ⬝ᵥ ccps2Vec N p₁ (k₁ : ℤ)) = 0 := by
        simpa [dotProduct, ccps1Vec_apply, ccps2Vec_apply, Complex.star_def,
          Complex.conj_ofReal] using hs
      rw [hdot]; simp
    · have hk₁_eq : ccps2Vec N p₁ (k₁ : ℤ) = ccps1Vec N p₁ (k₁ : ℤ) := by
        rcases mem_ccpsIndexSet_iff.mp hk₁ with ⟨_, rfl⟩ | ⟨_, _⟩
        · ext n
          simpa [ccps1Vec_apply, ccps2Vec_apply] using
            (ccps1_eq_ccps2_of_le_two h1pos (by omega) hk₁ (n : ℤ)).symm
        · omega
      rw [hk₁_eq]
      exact h11
  rintro u (rfl | rfl) v (rfl | rfl)
  · exact h11
  · exact h12
  · exact h21
  · exact h22

/-- Distinct Complex Conjugate Subspaces `v_{p, k}` are mutually orthogonal in `EuclideanSpace`. -/
theorem ccsSubspace_orthogonal {N p₁ p₂ k₁ k₂ : ℕ} [NeZero N]
    (hp₁ : p₁ ∈ N.divisors) (hp₂ : p₂ ∈ N.divisors)
    (hk₁ : k₁ ∈ ccpsIndexSet p₁) (hk₂ : k₂ ∈ ccpsIndexSet p₂) (hne : (p₁, k₁) ≠ (p₂, k₂)) :
    (ccsSubspace N p₁ k₁).map (toEuclid N : (Fin N → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin N)) ⟂
      (ccsSubspace N p₂ k₂).map (toEuclid N : (Fin N → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin N)) := by
  have h1pos : 1 ≤ p₁ := Nat.pos_of_mem_divisors hp₁
  have h2pos : 1 ≤ p₂ := Nat.pos_of_mem_divisors hp₂
  rw [ccsSubspace_eq_ccpsSubspace_of_mem_ccpsIndexSet N h1pos hk₁,
    ccsSubspace_eq_ccpsSubspace_of_mem_ccpsIndexSet N h2pos hk₂,
    ccpsSubspace_def, ccpsSubspace_def, Submodule.map_span, Submodule.map_span]
  intro x hx y hy
  induction hx using Submodule.span_induction with
  | mem _ hu =>
    rcases hu with ⟨u, hu, rfl⟩
    induction hy using Submodule.span_induction with
    | mem _ hv =>
      rcases hv with ⟨v, hv, rfl⟩
      exact inner_eq_zero_symm.mp (ccpsVec_orthogonal_of_ne hp₁ hp₂ hk₁ hk₂ hne u hu v hv)
    | zero => simp
    | add _ _ _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul _ _ _ ha => rw [inner_smul_left, ha, mul_zero]
  | zero => simp
  | add _ _ _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
  | smul _ _ _ ha => rw [inner_smul_right, ha, mul_zero]

/-- For `p = 18`, `strictCoprimeHalfSet 18 = {1, 5, 7}` (`bare_jrnl.tex`, line 1859). -/
theorem strictCoprimeHalfSet_eighteen : strictCoprimeHalfSet 18 = {1, 5, 7} := by
  ext k
  rw [mem_strictCoprimeHalfSet_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨_, ⟨hk1, hk9⟩, hcop⟩
    interval_cases k <;> simp_all +decide
  · rintro (rfl | rfl | rfl) <;>
      exact ⟨by decide, ⟨by decide, by decide⟩, by decide⟩

/-- Splitting of `s_{18}` into `v_{18,1} ⊔ v_{18,5} ⊔ v_{18,7}` and mutual orthogonality
for `N = 54` (`bare_jrnl.tex`, line 1859). -/
theorem divisorSubspace_dftNPMBlock_54_eighteen
    {i₁₈ : Fin (54 : ℕ).divisors.card} (hi₁₈ : divisorOrderEmb 54 i₁₈ = 18) :
    divisorSubspace 54 (dftNPMBlock 54) i₁₈ =
      ccsSubspace 54 18 1 ⊔ ccsSubspace 54 18 5 ⊔ ccsSubspace 54 18 7 := by
  rw [divisorSubspace_dftNPMBlock_eq_biSup_ccsSubspace i₁₈ (by omega), hi₁₈,
    strictCoprimeHalfSet_eighteen, Finset.iSup_insert, Finset.iSup_insert,
    Finset.iSup_singleton, sup_assoc]

theorem ccsSubspace_54_eighteen_pairwise_orthogonal :
    (ccsSubspace 54 18 1).map (toEuclid 54 : (Fin 54 → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin 54)) ⟂
        (ccsSubspace 54 18 5).map
          (toEuclid 54 : (Fin 54 → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin 54)) ∧
      (ccsSubspace 54 18 1).map (toEuclid 54 : (Fin 54 → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin 54)) ⟂
        (ccsSubspace 54 18 7).map
          (toEuclid 54 : (Fin 54 → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin 54)) ∧
      (ccsSubspace 54 18 5).map (toEuclid 54 : (Fin 54 → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin 54)) ⟂
        (ccsSubspace 54 18 7).map
          (toEuclid 54 : (Fin 54 → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin 54)) := by
  have h18 : 18 ∈ (54 : ℕ).divisors := by decide
  have h1 : 1 ∈ ccpsIndexSet 18 :=
    mem_ccpsIndexSet_iff.mpr (Or.inr ⟨by decide, mem_strictCoprimeHalfSet_iff.mpr
      ⟨by decide, ⟨by decide, by decide⟩, by decide⟩⟩)
  have h5 : 5 ∈ ccpsIndexSet 18 :=
    mem_ccpsIndexSet_iff.mpr (Or.inr ⟨by decide, mem_strictCoprimeHalfSet_iff.mpr
      ⟨by decide, ⟨by decide, by decide⟩, by decide⟩⟩)
  have h7 : 7 ∈ ccpsIndexSet 18 :=
    mem_ccpsIndexSet_iff.mpr (Or.inr ⟨by decide, mem_strictCoprimeHalfSet_iff.mpr
      ⟨by decide, ⟨by decide, by decide⟩, by decide⟩⟩)
  exact ⟨ccsSubspace_orthogonal h18 h18 h1 h5 (by decide),
    ccsSubspace_orthogonal h18 h18 h1 h7 (by decide),
    ccsSubspace_orthogonal h18 h18 h5 h7 (by decide)⟩

/-- Real sinusoidal signal $A \cos(2\pi k n / p + \varphi)$ embedded in $\mathbb{C}^N$. -/
noncomputable def realCosSignal (N p k : ℕ) (A φ : ℝ) (n : Fin N) : ℂ :=
  ((A * Real.cos (2 * Real.pi * (k : ℝ) * (n : ℝ) / (p : ℝ) + φ) : ℝ) : ℂ)

theorem realCosSignal_def (N p k : ℕ) (A φ : ℝ) :
    realCosSignal N p k A φ =
      fun n : Fin N ↦ ((A * Real.cos (2 * Real.pi * (k : ℝ) * (n : ℝ) / (p : ℝ) + φ) : ℝ) : ℂ) :=
  funext fun _ ↦ rfl

@[simp]
theorem realCosSignal_apply (N p k : ℕ) (A φ : ℝ) (n : Fin N) :
    realCosSignal N p k A φ n =
      ((A * Real.cos (2 * Real.pi * (k : ℝ) * (n : ℝ) / (p : ℝ) + φ) : ℝ) : ℂ) := by
  rfl

/-- Expansion of `realCosSignal N p k A φ` in the CCPS basis `{ccps1Vec, ccps2Vec}` for
`p ≥ 3`. -/
theorem realCosSignal_eq_smul_ccps (N : ℕ) {p : ℕ} (hp3 : 3 ≤ p) (k : ℕ) (A φ : ℝ) :
    realCosSignal N p k A φ =
      ((A / 2 * Real.cos φ : ℝ) : ℂ) • ccps1Vec N p (k : ℤ) +
        ((-(A / 2 * Real.sin φ) : ℝ) : ℂ) • ccps2Vec N p (k : ℤ) := by
  ext n
  simp only [realCosSignal_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ccps1Vec_apply, ccps2Vec_apply, ccps1_def, ccps2_of_three_le hp3, ccpsScale_of_three_le hp3]
  rw [Real.cos_add]
  push_cast
  ring

private lemma occptSynth_realCosSignal {N p k : ℕ} [NeZero N]
    (hp : p ∣ N) (hp3 : 3 ≤ p) (hk : k ∈ strictCoprimeHalfSet p) (A φ : ℝ) :
    occptSynth N
      (fun p' k' ↦ if p' = p ∧ k' = (k : ℤ) then ((A / 2 * Real.cos φ : ℝ) : ℂ) else 0)
      (fun p' k' ↦ if p' = p ∧ k' = (k : ℤ) then ((-(A / 2 * Real.sin φ) : ℝ) : ℂ) else 0) =
      realCosSignal N p k A φ := by
  have hp_mem : p ∈ N.divisors := Nat.mem_divisors.mpr ⟨hp, NeZero.ne N⟩
  have hk_idx : k ∈ ccpsIndexSet p := mem_ccpsIndexSet_iff.mpr (Or.inr ⟨by omega, hk⟩)
  have hp2 : ¬ p ≤ 2 := by omega
  rw [realCosSignal_eq_smul_ccps N hp3 k A φ]
  ext n
  rw [occptSynth_def, Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single k]
    · simp [hp2]
    · intro k' _ hne
      have hneZ : (k' : ℤ) ≠ (k : ℤ) := by omega
      simp [hneZ]
    · exact fun hk_not ↦ absurd hk_idx hk_not
  · intro p' _ hne
    refine Finset.sum_eq_zero fun k' _ ↦ ?_
    simp [hne]
  · exact fun hp_not ↦ absurd hp_mem hp_not

/-- Exact Type-1 OCCPT coefficient of `realCosSignal N p k A φ`. -/
theorem occptCoeff0_realCosSignal {N p k : ℕ} [NeZero N]
    (hp : p ∣ N) (hp3 : 3 ≤ p) (hk : k ∈ strictCoprimeHalfSet p) (A φ : ℝ) :
    occptCoeff0 N (realCosSignal N p k A φ) p (k : ℤ) = ((A / 2 * Real.cos φ : ℝ) : ℂ) := by
  have hp_mem : p ∈ N.divisors := Nat.mem_divisors.mpr ⟨hp, NeZero.ne N⟩
  have hk_idx : k ∈ ccpsIndexSet p := mem_ccpsIndexSet_iff.mpr (Or.inr ⟨by omega, hk⟩)
  rw [← occptSynth_realCosSignal hp hp3 hk A φ]
  have h := occptCoeff0_occptSynth N
    (fun p' k' ↦ if p' = p ∧ k' = (k : ℤ) then ((A / 2 * Real.cos φ : ℝ) : ℂ) else 0)
    (fun p' k' ↦ if p' = p ∧ k' = (k : ℤ) then ((-(A / 2 * Real.sin φ) : ℝ) : ℂ) else 0)
    hp_mem hk_idx
  simpa using h

/-- Exact Type-2 OCCPT coefficient of `realCosSignal N p k A φ`. -/
theorem occptCoeff1_realCosSignal {N p k : ℕ} [NeZero N]
    (hp : p ∣ N) (hp3 : 3 ≤ p) (hk : k ∈ strictCoprimeHalfSet p) (A φ : ℝ) :
    occptCoeff1 N (realCosSignal N p k A φ) p (k : ℤ) = ((-(A / 2 * Real.sin φ) : ℝ) : ℂ) := by
  have hp_mem : p ∈ N.divisors := Nat.mem_divisors.mpr ⟨hp, NeZero.ne N⟩
  rw [← occptSynth_realCosSignal hp hp3 hk A φ]
  have h := occptCoeff1_occptSynth N
    (fun p' k' ↦ if p' = p ∧ k' = (k : ℤ) then ((A / 2 * Real.cos φ : ℝ) : ℂ) else 0)
    (fun p' k' ↦ if p' = p ∧ k' = (k : ℤ) then ((-(A / 2 * Real.sin φ) : ℝ) : ℂ) else 0)
    hp_mem hp3 hk
  simpa using h

/-- All other OCCPT coefficients `(p', k') ≠ (p, k)` of `realCosSignal N p k A φ` vanish. -/
theorem occptCoeff_realCosSignal_eq_zero_of_ne {N p k : ℕ} [NeZero N]
    (hp : p ∣ N) (hp3 : 3 ≤ p) (hk : k ∈ strictCoprimeHalfSet p) (A φ : ℝ)
    {p' k' : ℕ} (hp' : p' ∈ N.divisors) (hk' : k' ∈ ccpsIndexSet p')
    (hne : (p', k') ≠ (p, k)) :
    occptCoeff0 N (realCosSignal N p k A φ) p' (k' : ℤ) = 0 ∧
      occptCoeff1 N (realCosSignal N p k A φ) p' (k' : ℤ) = 0 := by
  have hneq : ¬ (p' = p ∧ k' = k) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)
  rw [← occptSynth_realCosSignal hp hp3 hk A φ]
  refine ⟨?_, ?_⟩
  · have h := occptCoeff0_occptSynth N
      (fun p' k' ↦ if p' = p ∧ k' = (k : ℤ) then ((A / 2 * Real.cos φ : ℝ) : ℂ) else 0)
      (fun p' k' ↦ if p' = p ∧ k' = (k : ℤ) then ((-(A / 2 * Real.sin φ) : ℝ) : ℂ) else 0)
      hp' hk'
    simpa [hneq] using h
  · by_cases hp'3 : 3 ≤ p'
    · have hk'3 : k' ∈ strictCoprimeHalfSet p' := by
        rcases mem_ccpsIndexSet_iff.mp hk' with ⟨_, _⟩ | ⟨_, hm⟩ <;> [omega; exact hm]
      have h := occptCoeff1_occptSynth N
        (fun p' k' ↦ if p' = p ∧ k' = (k : ℤ) then ((A / 2 * Real.cos φ : ℝ) : ℂ) else 0)
        (fun p' k' ↦ if p' = p ∧ k' = (k : ℤ) then ((-(A / 2 * Real.sin φ) : ℝ) : ℂ) else 0)
        hp' hp'3 hk'3
      simpa [hneq] using h
    · rw [occptCoeff1_def, ite_eq_left (by omega)]

/-- Exact amplitude recovery from OCCPT coefficients of `realCosSignal`. -/
theorem two_mul_sqrt_occptCoeff_realCosSignal {N p k : ℕ} [NeZero N]
    (hp : p ∣ N) (hp3 : 3 ≤ p) (hk : k ∈ strictCoprimeHalfSet p) (A φ : ℝ) :
    2 * Real.sqrt ((occptCoeff0 N (realCosSignal N p k A φ) p (k : ℤ)).re ^ 2 +
      (occptCoeff1 N (realCosSignal N p k A φ) p (k : ℤ)).re ^ 2) = |A| := by
  rw [occptCoeff0_realCosSignal hp hp3 hk, occptCoeff1_realCosSignal hp hp3 hk]
  simp only [Complex.ofReal_re]
  have hsq : (A / 2 * Real.cos φ) ^ 2 + (-(A / 2 * Real.sin φ)) ^ 2 = (A / 2) ^ 2 := by
    calc (A / 2 * Real.cos φ) ^ 2 + (-(A / 2 * Real.sin φ)) ^ 2
        = (A / 2) ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = (A / 2) ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = (A / 2) ^ 2 := mul_one _
  rw [hsq, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

/-- Phase compatibility identity for OCCPT coefficients of `realCosSignal`. -/
theorem occptCoeff_realCosSignal_phase_eqn {N p k : ℕ} [NeZero N]
    (hp : p ∣ N) (hp3 : 3 ≤ p) (hk : k ∈ strictCoprimeHalfSet p) (A φ : ℝ) :
    (occptCoeff0 N (realCosSignal N p k A φ) p (k : ℤ)).re * Real.sin φ +
      (occptCoeff1 N (realCosSignal N p k A φ) p (k : ℤ)).re * Real.cos φ = 0 := by
  rw [occptCoeff0_realCosSignal hp hp3 hk, occptCoeff1_realCosSignal hp hp3 hk]
  simp only [Complex.ofReal_re]
  ring

/-- Exact phase recovery `-arctan(β₁ / β₀) = φ` for `A > 0` and `φ ∈ (-π/2, π/2)`. -/
theorem neg_arctan_occptCoeff_realCosSignal {N p k : ℕ} [NeZero N]
    (hp : p ∣ N) (hp3 : 3 ≤ p) (hk : k ∈ strictCoprimeHalfSet p) {A φ : ℝ}
    (hA : 0 < A) (hφ₁ : -(Real.pi / 2) < φ) (hφ₂ : φ < Real.pi / 2) :
    -Real.arctan ((occptCoeff1 N (realCosSignal N p k A φ) p (k : ℤ)).re /
      (occptCoeff0 N (realCosSignal N p k A φ) p (k : ℤ)).re) = φ := by
  rw [occptCoeff0_realCosSignal hp hp3 hk, occptCoeff1_realCosSignal hp hp3 hk]
  simp only [Complex.ofReal_re]
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨hφ₁, hφ₂⟩
  have hdiv : -(A / 2 * Real.sin φ) / (A / 2 * Real.cos φ) = -Real.tan φ := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hA.ne', hcos.ne']
  rw [hdiv, Real.arctan_neg, neg_neg, Real.arctan_tan hφ₁ hφ₂]

/-- Non-vacuity witness at `N = 54, p = 18, k = 5, A = 3/5, φ = π/3` (`lines 1826, 1860–1865`). -/
theorem realCosSignal_54_18_5_witness :
    let x := realCosSignal 54 18 5 (3 / 5) (Real.pi / 3)
    occptCoeff0 54 x 18 5 = ((3 / 20 : ℝ) : ℂ) ∧
      occptCoeff1 54 x 18 5 = ((-(3 * Real.sqrt 3 / 20) : ℝ) : ℂ) ∧
      2 * Real.sqrt ((occptCoeff0 54 x 18 5).re ^ 2 + (occptCoeff1 54 x 18 5).re ^ 2) = 3 / 5 ∧
      -Real.arctan ((occptCoeff1 54 x 18 5).re / (occptCoeff0 54 x 18 5).re) = Real.pi / 3 := by
  intro x
  have hk : 5 ∈ strictCoprimeHalfSet 18 :=
    mem_strictCoprimeHalfSet_iff.mpr ⟨by decide, ⟨by decide, by decide⟩, by decide⟩
  have hdvd : 18 ∣ 54 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · change occptCoeff0 54 x 18 ((5 : ℕ) : ℤ) = _
    rw [occptCoeff0_realCosSignal hdvd (by decide) hk, Real.cos_pi_div_three]
    norm_num
  · change occptCoeff1 54 x 18 ((5 : ℕ) : ℤ) = _
    rw [occptCoeff1_realCosSignal hdvd (by decide) hk, Real.sin_pi_div_three]
    congr 1; ring
  · change 2 * Real.sqrt ((occptCoeff0 54 x 18 ((5 : ℕ) : ℤ)).re ^ 2 +
      (occptCoeff1 54 x 18 ((5 : ℕ) : ℤ)).re ^ 2) = 3 / 5
    rw [two_mul_sqrt_occptCoeff_realCosSignal hdvd (by decide) hk]
    norm_num
  · change -Real.arctan ((occptCoeff1 54 x 18 ((5 : ℕ) : ℤ)).re /
      (occptCoeff0 54 x 18 ((5 : ℕ) : ℤ)).re) = Real.pi / 3
    exact neg_arctan_occptCoeff_realCosSignal hdvd (by decide) hk (by norm_num)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

/-! ### Section VIII-D: Band-pass CCS orthogonal projection equivalence -/

/-- Set of all valid CCS frequency labels `(p, k)` for signal length `N`. -/
def ccsLabelSet (N : ℕ) : Finset (ℕ × ℕ) :=
  N.divisors.biUnion fun p ↦ (ccpsIndexSet p).image fun k ↦ (p, k)

theorem ccsLabelSet_def (N : ℕ) :
    ccsLabelSet N = N.divisors.biUnion fun p ↦ (ccpsIndexSet p).image fun k ↦ (p, k) := by
  rfl

@[simp]
theorem mem_ccsLabelSet_iff {N : ℕ} {pk : ℕ × ℕ} :
    pk ∈ ccsLabelSet N ↔ pk.1 ∈ N.divisors ∧ pk.2 ∈ ccpsIndexSet pk.1 := by
  simp only [ccsLabelSet, Finset.mem_biUnion, Finset.mem_image, Prod.ext_iff]
  constructor
  · rintro ⟨p, hp, k, hk, rfl, rfl⟩
    exact ⟨hp, hk⟩
  · rintro ⟨hp, hk⟩
    exact ⟨pk.1, hp, pk.2, hk, rfl, rfl⟩

/-- Band-pass subspace in `EuclideanSpace ℂ (Fin N)` spanned by CCSs with `(p, k) ∈ B`. -/
noncomputable def ccsBandSubspace (N : ℕ) (B : Finset (ℕ × ℕ)) :
    Submodule ℂ (EuclideanSpace ℂ (Fin N)) :=
  ⨆ pk ∈ B ∩ ccsLabelSet N,
    (ccsSubspace N pk.1 pk.2).map (toEuclid N : (Fin N → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin N))

theorem ccsBandSubspace_def (N : ℕ) (B : Finset (ℕ × ℕ)) :
    ccsBandSubspace N B =
      ⨆ pk ∈ B ∩ ccsLabelSet N,
        (ccsSubspace N pk.1 pk.2).map
          (toEuclid N : (Fin N → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin N)) := by
  rfl

/-- CCS label `(p_i, k)` assigned to column `j` of `ccpt1Block N i`, `ccpt2Block N i`, and
`occptBlock N i`. -/
def ccsOfDivisorCol (N : ℕ) (i : Fin N.divisors.card)
    (j : Fin (divisorOrderEmb N i).totient) : ℕ × ℕ :=
  (divisorOrderEmb N i,
    if hp3 : 3 ≤ divisorOrderEmb N i then ccsFreqAt (divisorOrderEmb N i) hp3 j else 1)

theorem ccsOfDivisorCol_def (N : ℕ) (i : Fin N.divisors.card)
    (j : Fin (divisorOrderEmb N i).totient) :
    ccsOfDivisorCol N i j =
      (divisorOrderEmb N i,
        if hp3 : 3 ≤ divisorOrderEmb N i then ccsFreqAt (divisorOrderEmb N i) hp3 j else 1) := by
  rfl

theorem ccsOfDivisorCol_mem_ccsLabelSet (N : ℕ) (i : Fin N.divisors.card)
    (j : Fin (divisorOrderEmb N i).totient) :
    ccsOfDivisorCol N i j ∈ ccsLabelSet N := by
  rw [mem_ccsLabelSet_iff, ccsOfDivisorCol_def]
  refine ⟨divisorOrderEmb_mem N i, ?_⟩
  dsimp only
  by_cases hp3 : 3 ≤ divisorOrderEmb N i
  · rw [dite_eq_left hp3, mem_ccpsIndexSet_iff]
    exact Or.inr ⟨by omega, ccsFreqAt_mem hp3 j⟩
  · rw [dite_eq_right hp3, mem_ccpsIndexSet_iff]
    exact Or.inl ⟨by omega, rfl⟩

/-- CCS label `(p_i, k)` assigned to column `j` of `dftNPMBlock N i`. -/
def ccsOfDftCol (N : ℕ) (i : Fin N.divisors.card)
    (j : Fin (divisorOrderEmb N i).totient) : ℕ × ℕ :=
  (divisorOrderEmb N i,
    if _hp3 : 3 ≤ divisorOrderEmb N i then
      let m := coprimeOrderEmb (divisorOrderEmb N i) (divisorOrderEmb_pos i) j
      if m ≤ divisorOrderEmb N i / 2 then m else divisorOrderEmb N i - m
    else 1)

theorem ccsOfDftCol_def (N : ℕ) (i : Fin N.divisors.card)
    (j : Fin (divisorOrderEmb N i).totient) :
    ccsOfDftCol N i j =
      (divisorOrderEmb N i,
        if _hp3 : 3 ≤ divisorOrderEmb N i then
          let m := coprimeOrderEmb (divisorOrderEmb N i) (divisorOrderEmb_pos i) j
          if m ≤ divisorOrderEmb N i / 2 then m else divisorOrderEmb N i - m
        else 1) := by
  rfl

theorem ccsOfDftCol_mem_ccsLabelSet (N : ℕ) (i : Fin N.divisors.card)
    (j : Fin (divisorOrderEmb N i).totient) :
    ccsOfDftCol N i j ∈ ccsLabelSet N := by
  rw [mem_ccsLabelSet_iff, ccsOfDftCol_def]
  refine ⟨divisorOrderEmb_mem N i, ?_⟩
  dsimp only
  have hp_pos := divisorOrderEmb_pos i
  by_cases hp3 : 3 ≤ divisorOrderEmb N i
  · rw [dite_eq_left hp3, mem_ccpsIndexSet_iff]
    right
    refine ⟨by omega, ?_⟩
    let m := coprimeOrderEmb (divisorOrderEmb N i) hp_pos j
    rcases mem_coprimeSet_iff.mp (coprimeOrderEmb_mem hp_pos j) with ⟨⟨hm1, hmp⟩, hcop⟩
    change (if m ≤ divisorOrderEmb N i / 2 then m else divisorOrderEmb N i - m) ∈
      strictCoprimeHalfSet (divisorOrderEmb N i)
    by_cases hm_half : m ≤ divisorOrderEmb N i / 2
    · rw [ite_eq_left hm_half, mem_strictCoprimeHalfSet_iff]
      exact ⟨by omega, ⟨hm1, hm_half⟩, hcop⟩
    · have hm_lt : m < divisorOrderEmb N i := lt_of_le_of_ne hmp fun h ↦ by
        have hc : m.Coprime (divisorOrderEmb N i) := hcop
        rw [h, Nat.coprime_self] at hc
        omega
      have hcop' : Nat.Coprime (divisorOrderEmb N i - m) (divisorOrderEmb N i) :=
        (Nat.coprime_self_sub_left (le_of_lt hm_lt)).mpr hcop
      rw [ite_eq_right hm_half, mem_strictCoprimeHalfSet_iff]
      refine ⟨by omega, ⟨by omega, ?_⟩, hcop'⟩
      by_cases hmid : divisorOrderEmb N i = 2 * (divisorOrderEmb N i - m)
      · exact absurd (Nat.eq_one_of_dvd_coprimes hcop' dvd_rfl ⟨2, by omega⟩) (by omega)
      · omega
  · rw [dite_eq_right hp3, mem_ccpsIndexSet_iff]
    exact Or.inl ⟨by omega, rfl⟩

/-- OCCPT band-pass filtered signal retaining only CCS pairs `(p, k) ∈ B`. -/
noncomputable def occptBandFilter (N : ℕ) (B : Finset (ℕ × ℕ)) (x : Fin N → ℂ) : Fin N → ℂ :=
  ∑ pk ∈ B ∩ ccsLabelSet N,
    (occptCoeff0 N x pk.1 (pk.2 : ℤ) • ccps1Vec N pk.1 (pk.2 : ℤ) +
      if pk.1 ≤ 2 then 0 else occptCoeff1 N x pk.1 (pk.2 : ℤ) • ccps2Vec N pk.1 (pk.2 : ℤ))

theorem occptBandFilter_def (N : ℕ) (B : Finset (ℕ × ℕ)) (x : Fin N → ℂ) :
    occptBandFilter N B x =
      ∑ pk ∈ B ∩ ccsLabelSet N,
        (occptCoeff0 N x pk.1 (pk.2 : ℤ) • ccps1Vec N pk.1 (pk.2 : ℤ) +
          if pk.1 ≤ 2 then 0 else
            occptCoeff1 N x pk.1 (pk.2 : ℤ) • ccps2Vec N pk.1 (pk.2 : ℤ)) := by
  rfl

@[simp]
theorem occptBandFilter_apply (N : ℕ) (B : Finset (ℕ × ℕ)) (x : Fin N → ℂ) (n : Fin N) :
    occptBandFilter N B x n =
      ∑ pk ∈ B ∩ ccsLabelSet N,
        (occptCoeff0 N x pk.1 (pk.2 : ℤ) * (ccps1 pk.1 (pk.2 : ℤ) (n : ℤ) : ℂ) +
          if pk.1 ≤ 2 then 0 else
            occptCoeff1 N x pk.1 (pk.2 : ℤ) * (ccps2 pk.1 (pk.2 : ℤ) (n : ℤ) : ℂ)) := by
  rw [occptBandFilter_def, Finset.sum_apply]
  refine Finset.sum_congr rfl fun pk _ ↦ ?_
  by_cases hp2 : pk.1 ≤ 2 <;> simp [hp2]

/-- CCPT$^{(1)}$ band-pass filtered signal retaining only CCS columns in `B`. -/
noncomputable def ccpt1BandFilter (N : ℕ) (B : Finset (ℕ × ℕ)) (x : Fin N → ℂ) : Fin N → ℂ :=
  ccpt1Matrix N *ᵥ fun J ↦
    if ccsOfDivisorCol N ((divisorIndexEquiv N).symm J).1 ((divisorIndexEquiv N).symm J).2 ∈ B
    then ((ccpt1Matrix N)⁻¹ *ᵥ x) J else 0

theorem ccpt1BandFilter_def (N : ℕ) (B : Finset (ℕ × ℕ)) (x : Fin N → ℂ) :
    ccpt1BandFilter N B x =
      ccpt1Matrix N *ᵥ fun J ↦
        if ccsOfDivisorCol N ((divisorIndexEquiv N).symm J).1
            ((divisorIndexEquiv N).symm J).2 ∈ B
        then ((ccpt1Matrix N)⁻¹ *ᵥ x) J else 0 := by
  rfl

@[simp]
theorem ccpt1BandFilter_apply (N : ℕ) (B : Finset (ℕ × ℕ)) (x : Fin N → ℂ) (n : Fin N) :
    ccpt1BandFilter N B x n =
      (ccpt1Matrix N *ᵥ fun J ↦
        if ccsOfDivisorCol N ((divisorIndexEquiv N).symm J).1
            ((divisorIndexEquiv N).symm J).2 ∈ B
        then ((ccpt1Matrix N)⁻¹ *ᵥ x) J else 0) n := by
  rfl

/-- CCPT$^{(2)}$ band-pass filtered signal retaining only CCS columns in `B`. -/
noncomputable def ccpt2BandFilter (N : ℕ) (B : Finset (ℕ × ℕ)) (x : Fin N → ℂ) : Fin N → ℂ :=
  ccpt2Matrix N *ᵥ fun J ↦
    if ccsOfDivisorCol N ((divisorIndexEquiv N).symm J).1 ((divisorIndexEquiv N).symm J).2 ∈ B
    then ((ccpt2Matrix N)⁻¹ *ᵥ x) J else 0

theorem ccpt2BandFilter_def (N : ℕ) (B : Finset (ℕ × ℕ)) (x : Fin N → ℂ) :
    ccpt2BandFilter N B x =
      ccpt2Matrix N *ᵥ fun J ↦
        if ccsOfDivisorCol N ((divisorIndexEquiv N).symm J).1
            ((divisorIndexEquiv N).symm J).2 ∈ B
        then ((ccpt2Matrix N)⁻¹ *ᵥ x) J else 0 := by
  rfl

@[simp]
theorem ccpt2BandFilter_apply (N : ℕ) (B : Finset (ℕ × ℕ)) (x : Fin N → ℂ) (n : Fin N) :
    ccpt2BandFilter N B x n =
      (ccpt2Matrix N *ᵥ fun J ↦
        if ccsOfDivisorCol N ((divisorIndexEquiv N).symm J).1
            ((divisorIndexEquiv N).symm J).2 ∈ B
        then ((ccpt2Matrix N)⁻¹ *ᵥ x) J else 0) n := by
  rfl

/-- Divisor-ordered DFT band-pass filtered signal retaining only CCS columns in `B`. -/
noncomputable def dftBandFilter (N : ℕ) (B : Finset (ℕ × ℕ)) (x : Fin N → ℂ) : Fin N → ℂ :=
  dftNPMMatrix N *ᵥ fun J ↦
    if ccsOfDftCol N ((divisorIndexEquiv N).symm J).1 ((divisorIndexEquiv N).symm J).2 ∈ B
    then ((dftNPMMatrix N)⁻¹ *ᵥ x) J else 0

theorem dftBandFilter_def (N : ℕ) (B : Finset (ℕ × ℕ)) (x : Fin N → ℂ) :
    dftBandFilter N B x =
      dftNPMMatrix N *ᵥ fun J ↦
        if ccsOfDftCol N ((divisorIndexEquiv N).symm J).1
            ((divisorIndexEquiv N).symm J).2 ∈ B
        then ((dftNPMMatrix N)⁻¹ *ᵥ x) J else 0 := by
  rfl

@[simp]
theorem dftBandFilter_apply (N : ℕ) (B : Finset (ℕ × ℕ)) (x : Fin N → ℂ) (n : Fin N) :
    dftBandFilter N B x n =
      (dftNPMMatrix N *ᵥ fun J ↦
        if ccsOfDftCol N ((divisorIndexEquiv N).symm J).1
            ((divisorIndexEquiv N).symm J).2 ∈ B
        then ((dftNPMMatrix N)⁻¹ *ᵥ x) J else 0) n := by
  rfl

/-- Filtering columns of `dftNPMMatrix N` agrees with filtering columns of `dftSynthMatrix N`
via the column permutation `dftNPMPerm N`. -/
theorem dftBandFilter_eq_dftSynthMatrix_filter (N : ℕ) [NeZero N]
    (B : Finset (ℕ × ℕ)) (x : Fin N → ℂ) :
    dftBandFilter N B x = dftSynthMatrix N *ᵥ fun K ↦
      if ccsOfDftCol N ((divisorIndexEquiv N).symm ((dftNPMPerm N).symm K)).1
          ((divisorIndexEquiv N).symm ((dftNPMPerm N).symm K)).2 ∈ B
      then ((dftSynthMatrix N)⁻¹ *ᵥ x) K else 0 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hinv_npm : (dftNPMMatrix N)⁻¹ = (N : ℂ)⁻¹ • (dftNPMMatrix N)ᴴ :=
    Matrix.inv_eq_left_inv (by
      rw [Matrix.smul_mul, conjTranspose_dftNPMMatrix_mul_self, smul_smul,
        inv_mul_cancel₀ hN0, one_smul])
  have hinv_synth : (dftSynthMatrix N)⁻¹ = (N : ℂ)⁻¹ • (dftSynthMatrix N)ᴴ :=
    Matrix.inv_eq_left_inv (by
      rw [Matrix.smul_mul, conjTranspose_dftSynthMatrix_mul_self, smul_smul,
        inv_mul_cancel₀ hN0, one_smul])
  have hcoeff : ∀ J : Fin N,
      ((dftNPMMatrix N)⁻¹ *ᵥ x) J = ((dftSynthMatrix N)⁻¹ *ᵥ x) (dftNPMPerm N J) := by
    intro J
    rw [hinv_npm, hinv_synth, Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply,
      dftNPMMatrix_eq_submatrix_dftSynthMatrix, Matrix.submatrix_apply, id_eq]
  ext n
  rw [dftBandFilter_def, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
  conv_rhs => rw [← (dftNPMPerm N).sum_comp]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [hcoeff J, dftNPMMatrix_eq_submatrix_dftSynthMatrix, Matrix.submatrix_apply, id_eq,
    Equiv.symm_apply_apply]

private lemma toEuclid_mem_ccsBandSubspace_compl {N : ℕ} [NeZero N] (B : Finset (ℕ × ℕ))
    {pk₀ : ℕ × ℕ} (hpk₀ : pk₀ ∈ ccsLabelSet N \ B) {v : Fin N → ℂ}
    (hv : v ∈ ccsSubspace N pk₀.1 pk₀.2) :
    toEuclid N v ∈ (ccsBandSubspace N B)ᗮ := by
  rw [ccsBandSubspace_def, Submodule.mem_orthogonal]
  intro w hw
  have hle : (⨆ pk ∈ B ∩ ccsLabelSet N,
      (ccsSubspace N pk.1 pk.2).map (toEuclid N : (Fin N → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin N))) ≤
      (ℂ ∙ toEuclid N v)ᗮ := by
    refine iSup₂_le fun pk hpk ↦ ?_
    have hpk_lbl : pk ∈ ccsLabelSet N := (Finset.mem_inter.mp hpk).2
    have hpk_B : pk ∈ B := (Finset.mem_inter.mp hpk).1
    have hpk₀_lbl : pk₀ ∈ ccsLabelSet N := (Finset.mem_sdiff.mp hpk₀).1
    have hpk₀_nB : pk₀ ∉ B := (Finset.mem_sdiff.mp hpk₀).2
    have hne : pk ≠ pk₀ := fun heq ↦ hpk₀_nB (heq ▸ hpk_B)
    have horth := ccsSubspace_orthogonal (mem_ccsLabelSet_iff.mp hpk_lbl).1
      (mem_ccsLabelSet_iff.mp hpk₀_lbl).1 (mem_ccsLabelSet_iff.mp hpk_lbl).2
      (mem_ccsLabelSet_iff.mp hpk₀_lbl).2 hne
    intro u hu
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact horth hu (toEuclid N v) (Submodule.mem_map_of_mem hv)
  have hw' := hle hw
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hw'
  exact inner_eq_zero_symm.mp hw'

private lemma toEuclid_mem_ccsBandSubspace {N : ℕ} (B : Finset (ℕ × ℕ))
    {pk : ℕ × ℕ} (hpk : pk ∈ B ∩ ccsLabelSet N) {v : Fin N → ℂ}
    (hv : v ∈ ccsSubspace N pk.1 pk.2) :
    toEuclid N v ∈ ccsBandSubspace N B := by
  rw [ccsBandSubspace_def]
  exact Submodule.mem_iSup_of_mem pk
    (Submodule.mem_iSup_of_mem hpk (Submodule.mem_map_of_mem hv))

private lemma npmColFilter_eq_starProjection {N : ℕ} [NeZero N]
    {blocks : ∀ i : Fin N.divisors.card, Matrix (Fin N) (Fin (divisorOrderEmb N i).totient) ℂ}
    {M : Matrix (Fin N) (Fin N) ℂ} (hM : IsNestedPeriodicMatrix N blocks M)
    (label : (i : Fin N.divisors.card) → Fin (divisorOrderEmb N i).totient → ℕ × ℕ)
    (hlabel_mem : ∀ i j, label i j ∈ ccsLabelSet N)
    (hcol_mem : ∀ i j, (fun n ↦ blocks i n j) ∈ ccsSubspace N (label i j).1 (label i j).2)
    (B : Finset (ℕ × ℕ)) (x : Fin N → ℂ) :
    let β := M⁻¹ *ᵥ x
    let y : Fin N → ℂ := M *ᵥ fun J ↦
      let ij := (divisorIndexEquiv N).symm J
      if label ij.1 ij.2 ∈ B then β J else 0
    toEuclid N y = (ccsBandSubspace N B).starProjection (toEuclid N x) := by
  intro β y
  let z : Fin N → ℂ := M *ᵥ fun J ↦
    let ij := (divisorIndexEquiv N).symm J
    if label ij.1 ij.2 ∈ B then 0 else β J
  have hsum : x = y + z := by
    have hxM : x = M *ᵥ β := (hM.eq_mulVec_iff x β).mpr rfl
    ext n
    simp only [hxM, y, z, Pi.add_apply, Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    split_ifs <;> ring
  have hcolJ : ∀ J : Fin N,
      M.col J ∈ ccsSubspace N (label ((divisorIndexEquiv N).symm J).1
        ((divisorIndexEquiv N).symm J).2).1
        (label ((divisorIndexEquiv N).symm J).1 ((divisorIndexEquiv N).symm J).2).2 := by
    intro J
    obtain ⟨⟨i, j⟩, rfl⟩ := (divisorIndexEquiv N).surjective J
    rw [Equiv.symm_apply_apply]
    have hcol_eq : M.col (divisorIndexEquiv N ⟨i, j⟩) = fun n ↦ blocks i n j := by
      ext n
      rw [Matrix.col_apply, hM.eq_assemble, assembleNPM_apply_equiv]
    rw [hcol_eq]
    exact hcol_mem i j
  have hy_mem : toEuclid N y ∈ ccsBandSubspace N B := by
    have hy_eq : y = ∑ J : Fin N, (if label ((divisorIndexEquiv N).symm J).1
        ((divisorIndexEquiv N).symm J).2 ∈ B then β J else 0) • M.col J := by
      ext n
      dsimp only [y]
      rw [Matrix.mulVec, dotProduct, Finset.sum_apply]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      dsimp only [Pi.smul_apply, smul_eq_mul, Matrix.col_apply]
      split_ifs <;> ring
    rw [hy_eq, map_sum]
    refine Submodule.sum_mem _ fun J _ ↦ ?_
    by_cases hB : label ((divisorIndexEquiv N).symm J).1 ((divisorIndexEquiv N).symm J).2 ∈ B
    · rw [ite_eq_left hB, map_smul]
      exact Submodule.smul_mem _ _ (toEuclid_mem_ccsBandSubspace B
        (Finset.mem_inter.mpr ⟨hB, hlabel_mem _ _⟩) (hcolJ J))
    · simp [hB]
  have hz_orth : toEuclid N z ∈ (ccsBandSubspace N B)ᗮ := by
    have hz_eq : z = ∑ J : Fin N, (if label ((divisorIndexEquiv N).symm J).1
        ((divisorIndexEquiv N).symm J).2 ∈ B then 0 else β J) • M.col J := by
      ext n
      dsimp only [z]
      rw [Matrix.mulVec, dotProduct, Finset.sum_apply]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      dsimp only [Pi.smul_apply, smul_eq_mul, Matrix.col_apply]
      split_ifs <;> ring
    rw [hz_eq, map_sum]
    refine Submodule.sum_mem _ fun J _ ↦ ?_
    by_cases hB : label ((divisorIndexEquiv N).symm J).1 ((divisorIndexEquiv N).symm J).2 ∈ B
    · simp [hB]
    · rw [ite_eq_right hB, map_smul]
      exact Submodule.smul_mem _ _ (toEuclid_mem_ccsBandSubspace_compl B
        (Finset.mem_sdiff.mpr ⟨hlabel_mem _ _, hB⟩) (hcolJ J))
  exact (Submodule.eq_starProjection_of_mem_orthogonal' hy_mem hz_orth
    (by rw [← map_add, hsum])).symm

private lemma ccpt1Block_col_mem_ccsSubspace {N : ℕ} [NeZero N] (i : Fin N.divisors.card)
    (j : Fin (divisorOrderEmb N i).totient) :
    (fun n ↦ ccpt1Block N i n j) ∈
      ccsSubspace N (ccsOfDivisorCol N i j).1 (ccsOfDivisorCol N i j).2 := by
  have hp_pos := divisorOrderEmb_pos i
  have hdvd := divisorOrderEmb_dvd i
  by_cases hp3 : 3 ≤ divisorOrderEmb N i
  · have hk := ccsFreqAt_mem hp3 j
    rw [ccsOfDivisorCol_def]
    simp only [hp3, ↓reduceDIte]
    rw [← span_ccps1_shift_eq_ccsSubspace hdvd hk]
    by_cases hev : j.1 % 2 = 0
    · have hcol : (fun n ↦ ccpt1Block N i n j) =
          ccps1Vec N (divisorOrderEmb N i) (ccsFreqAt (divisorOrderEmb N i) hp3 j) := by
        ext n; simp [hp3, hev]
      rw [hcol]
      exact Submodule.subset_span (Set.mem_insert _ _)
    · have hcol : (fun n ↦ ccpt1Block N i n j) =
          circDownshift 1 (ccps1Vec N (divisorOrderEmb N i)
            (ccsFreqAt (divisorOrderEmb N i) hp3 j)) := by
        ext n
        rw [ccpt1Block_apply, ccpt1GenBlock_apply, dite_eq_left hp3, ite_eq_right hev,
          ← circDownshift_one_ccps1Vec hdvd]
      rw [hcol]
      exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  · rw [ccsOfDivisorCol_def]
    simp only [hp3, ↓reduceDIte]
    rw [ccsSubspace_eq_ccpsSubspace_of_mem_ccpsIndexSet N hp_pos
      (mem_ccpsIndexSet_iff.mpr (Or.inl ⟨by omega, rfl⟩)), ccpsSubspace_def]
    have hcol : (fun n ↦ ccpt1Block N i n j) = ccps1Vec N (divisorOrderEmb N i) 1 := by
      ext n; simp [hp3]
    rw [hcol]
    exact Submodule.subset_span (Set.mem_insert _ _)

private lemma ccpt2Block_col_mem_ccsSubspace {N : ℕ} [NeZero N] (i : Fin N.divisors.card)
    (j : Fin (divisorOrderEmb N i).totient) :
    (fun n ↦ ccpt2Block N i n j) ∈
      ccsSubspace N (ccsOfDivisorCol N i j).1 (ccsOfDivisorCol N i j).2 := by
  have hp_pos := divisorOrderEmb_pos i
  have hdvd := divisorOrderEmb_dvd i
  by_cases hp3 : 3 ≤ divisorOrderEmb N i
  · have hk := ccsFreqAt_mem hp3 j
    rw [ccsOfDivisorCol_def]
    simp only [hp3, ↓reduceDIte]
    rw [← span_ccps2_shift_eq_ccsSubspace hdvd hk]
    by_cases hev : j.1 % 2 = 0
    · have hcol : (fun n ↦ ccpt2Block N i n j) =
          ccps2Vec N (divisorOrderEmb N i) (ccsFreqAt (divisorOrderEmb N i) hp3 j) := by
        ext n; simp [hp3, hev]
      rw [hcol]
      exact Submodule.subset_span (Set.mem_insert _ _)
    · have hcol : (fun n ↦ ccpt2Block N i n j) =
          circDownshift 1 (ccps2Vec N (divisorOrderEmb N i)
            (ccsFreqAt (divisorOrderEmb N i) hp3 j)) := by
        ext n
        rw [ccpt2Block_apply, ccpt2GenBlock_apply, dite_eq_left hp3, ite_eq_right hev,
          ← circDownshift_one_ccps2Vec hdvd]
      rw [hcol]
      exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  · rw [ccsOfDivisorCol_def]
    simp only [hp3, ↓reduceDIte]
    rw [ccsSubspace_eq_ccpsSubspace_of_mem_ccpsIndexSet N hp_pos
      (mem_ccpsIndexSet_iff.mpr (Or.inl ⟨by omega, rfl⟩)), ccpsSubspace_def]
    have hcol : (fun n ↦ ccpt2Block N i n j) = ccps2Vec N (divisorOrderEmb N i) 1 := by
      ext n; simp [hp3]
    rw [hcol]
    exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)

private lemma dftNPMBlock_col_mem_ccsSubspace {N : ℕ} (i : Fin N.divisors.card)
    (j : Fin (divisorOrderEmb N i).totient) :
    (fun n ↦ dftNPMBlock N i n j) ∈
      ccsSubspace N (ccsOfDftCol N i j).1 (ccsOfDftCol N i j).2 := by
  have hp_pos := divisorOrderEmb_pos i
  have hcol : (fun n ↦ dftNPMBlock N i n j) =
      dftVec N (divisorOrderEmb N i) (coprimeOrderEmb (divisorOrderEmb N i) hp_pos j : ℤ) := by
    ext n; simp
  rw [hcol, ccsOfDftCol_def]
  dsimp only
  by_cases hp3 : 3 ≤ divisorOrderEmb N i
  · rw [dite_eq_left hp3]
    by_cases hm_half :
        coprimeOrderEmb (divisorOrderEmb N i) hp_pos j ≤ divisorOrderEmb N i / 2
    · rw [ite_eq_left hm_half, ccsSubspace_def]
      exact Submodule.subset_span (Set.mem_insert _ _)
    · have hm_lt : coprimeOrderEmb (divisorOrderEmb N i) hp_pos j < divisorOrderEmb N i := by
        rcases mem_coprimeSet_iff.mp (coprimeOrderEmb_mem hp_pos j) with ⟨⟨_, hmp⟩, hcop⟩
        refine lt_of_le_of_ne hmp fun h ↦ ?_
        have hc := hcop
        rw [h, Nat.coprime_self] at hc
        omega
      rw [ite_eq_right hm_half, ccsSubspace_def,
        show ((divisorOrderEmb N i : ℤ) -
          ((divisorOrderEmb N i - coprimeOrderEmb (divisorOrderEmb N i) hp_pos j : ℕ) : ℤ)) =
          (coprimeOrderEmb (divisorOrderEmb N i) hp_pos j : ℤ) by omega]
      exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  · rw [dite_eq_right hp3]
    have hm1 : coprimeOrderEmb (divisorOrderEmb N i) hp_pos j = 1 := by
      rcases mem_coprimeSet_iff.mp (coprimeOrderEmb_mem hp_pos j) with ⟨⟨hm1, hmp⟩, hcop⟩
      by_contra hne
      have h2 : coprimeOrderEmb (divisorOrderEmb N i) hp_pos j = 2 ∧ divisorOrderEmb N i = 2 :=
        ⟨by omega, by omega⟩
      have hc := hcop
      rw [h2.1, h2.2] at hc
      norm_num at hc
    rw [hm1, ccsSubspace_def]
    exact Submodule.subset_span (Set.mem_insert _ _)

/-- OCCPT band-pass filtering equals orthogonal projection onto `ccsBandSubspace N B`. -/
theorem occptBandFilter_eq_starProjection (N : ℕ) [NeZero N]
    (B : Finset (ℕ × ℕ)) (x : Fin N → ℂ) :
    toEuclid N (occptBandFilter N B x) = (ccsBandSubspace N B).starProjection (toEuclid N x) := by
  let term : ℕ × ℕ → Fin N → ℂ := fun pk ↦
    occptCoeff0 N x pk.1 (pk.2 : ℤ) • ccps1Vec N pk.1 (pk.2 : ℤ) +
      if pk.1 ≤ 2 then 0 else occptCoeff1 N x pk.1 (pk.2 : ℤ) • ccps2Vec N pk.1 (pk.2 : ℤ)
  have hterm_mem : ∀ pk ∈ ccsLabelSet N, term pk ∈ ccsSubspace N pk.1 pk.2 := by
    intro pk hpk
    rcases mem_ccsLabelSet_iff.mp hpk with ⟨hp, hk⟩
    rw [ccsSubspace_eq_ccpsSubspace_of_mem_ccpsIndexSet N (Nat.pos_of_mem_divisors hp) hk,
      ccpsSubspace_def]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      ?_
    by_cases hp2 : pk.1 ≤ 2
    · rw [ite_eq_left hp2]; exact Submodule.zero_mem _
    · rw [ite_eq_right hp2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
  have hsynth : x = ∑ pk ∈ ccsLabelSet N, term pk := by
    symm
    calc (∑ pk ∈ ccsLabelSet N, term pk)
        = ∑ p ∈ N.divisors, ∑ k ∈ ccpsIndexSet p, term (p, k) := by
          rw [ccsLabelSet_def, Finset.sum_biUnion]
          · refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_image ?_
            intro k₁ _ k₂ _ heq
            exact congrArg Prod.snd heq
          · intro p₁ _ p₂ _ hne
            refine Finset.disjoint_left.mpr fun pk hpk₁ hpk₂ ↦ ?_
            rcases Finset.mem_image.mp hpk₁ with ⟨k₁, _, rfl⟩
            rcases Finset.mem_image.mp hpk₂ with ⟨k₂, _, heq⟩
            exact hne (congrArg Prod.fst heq).symm
      _ = occptSynth N (occptCoeff0 N x) (occptCoeff1 N x) := by
          ext n
          rw [occptSynth_def, Finset.sum_apply]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.sum_apply]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hp2 : p ≤ 2 <;> simp [term, hp2]
      _ = x := occptSynth_occptCoeff N x
  let x_out : Fin N → ℂ := ∑ pk ∈ ccsLabelSet N \ B, term pk
  have hsplit : x = occptBandFilter N B x + x_out := by
    have hfilt : occptBandFilter N B x = ∑ pk ∈ B ∩ ccsLabelSet N, term pk := rfl
    rw [hfilt]
    conv_lhs => rw [hsynth]
    have h1 : B ∩ ccsLabelSet N = (ccsLabelSet N).filter (· ∈ B) := by
      ext pk; simp [Finset.mem_inter, and_comm]
    have h2 : ccsLabelSet N \ B = (ccsLabelSet N).filter (· ∉ B) := by
      ext pk; simp [Finset.mem_sdiff]
    dsimp only [x_out]
    rw [h1, h2]
    exact (Finset.sum_filter_add_sum_filter_not (ccsLabelSet N) (· ∈ B) term).symm
  have hin_mem : toEuclid N (occptBandFilter N B x) ∈ ccsBandSubspace N B := by
    rw [occptBandFilter_def, map_sum]
    exact Submodule.sum_mem _ fun pk hpk ↦ toEuclid_mem_ccsBandSubspace B hpk
      (hterm_mem pk (Finset.mem_inter.mp hpk).2)
  have hout_orth : toEuclid N x_out ∈ (ccsBandSubspace N B)ᗮ := by
    rw [map_sum]
    exact Submodule.sum_mem _ fun pk hpk ↦ toEuclid_mem_ccsBandSubspace_compl B hpk
      (hterm_mem pk (Finset.mem_sdiff.mp hpk).1)
  exact (Submodule.eq_starProjection_of_mem_orthogonal' hin_mem hout_orth
    (by conv_lhs => rw [hsplit, map_add])).symm

/-- CCPT$^{(1)}$ band-pass filtering equals orthogonal projection onto `ccsBandSubspace N B`. -/
theorem ccpt1BandFilter_eq_starProjection (N : ℕ) [NeZero N]
    (B : Finset (ℕ × ℕ)) (x : Fin N → ℂ) :
    toEuclid N (ccpt1BandFilter N B x) = (ccsBandSubspace N B).starProjection (toEuclid N x) :=
  npmColFilter_eq_starProjection (isNestedPeriodicMatrix_ccpt1Matrix N) (ccsOfDivisorCol N)
    (ccsOfDivisorCol_mem_ccsLabelSet N) (ccpt1Block_col_mem_ccsSubspace) B x

/-- CCPT$^{(2)}$ band-pass filtering equals orthogonal projection onto `ccsBandSubspace N B`. -/
theorem ccpt2BandFilter_eq_starProjection (N : ℕ) [NeZero N]
    (B : Finset (ℕ × ℕ)) (x : Fin N → ℂ) :
    toEuclid N (ccpt2BandFilter N B x) = (ccsBandSubspace N B).starProjection (toEuclid N x) :=
  npmColFilter_eq_starProjection (isNestedPeriodicMatrix_ccpt2Matrix N) (ccsOfDivisorCol N)
    (ccsOfDivisorCol_mem_ccsLabelSet N) (ccpt2Block_col_mem_ccsSubspace) B x

/-- DFT band-pass filtering equals orthogonal projection onto `ccsBandSubspace N B`. -/
theorem dftBandFilter_eq_starProjection (N : ℕ) [NeZero N]
    (B : Finset (ℕ × ℕ)) (x : Fin N → ℂ) :
    toEuclid N (dftBandFilter N B x) = (ccsBandSubspace N B).starProjection (toEuclid N x) :=
  npmColFilter_eq_starProjection (isNestedPeriodicMatrix_dftNPMMatrix N) (ccsOfDftCol N)
    (ccsOfDftCol_mem_ccsLabelSet N) (dftNPMBlock_col_mem_ccsSubspace) B x

/-- Unifying Section VIII-D theorem (`lines 2085–2095`): all four band-pass filters (OCCPT,
CCPT$^{(1)}$, CCPT$^{(2)}$, and DFT) compute the exact same orthogonal projection onto
`ccsBandSubspace N B`, and hence produce identical filtered signals. -/
theorem bandFilter_eq_starProjection (N : ℕ) [NeZero N] (B : Finset (ℕ × ℕ)) (x : Fin N → ℂ) :
    toEuclid N (occptBandFilter N B x) = (ccsBandSubspace N B).starProjection (toEuclid N x) ∧
      toEuclid N (ccpt1BandFilter N B x) = (ccsBandSubspace N B).starProjection (toEuclid N x) ∧
      toEuclid N (ccpt2BandFilter N B x) = (ccsBandSubspace N B).starProjection (toEuclid N x) ∧
      toEuclid N (dftBandFilter N B x) = (ccsBandSubspace N B).starProjection (toEuclid N x) ∧
      occptBandFilter N B x = ccpt1BandFilter N B x ∧
      ccpt1BandFilter N B x = ccpt2BandFilter N B x ∧
      ccpt2BandFilter N B x = dftBandFilter N B x := by
  have h0 := occptBandFilter_eq_starProjection N B x
  have h1 := ccpt1BandFilter_eq_starProjection N B x
  have h2 := ccpt2BandFilter_eq_starProjection N B x
  have h3 := dftBandFilter_eq_starProjection N B x
  exact ⟨h0, h1, h2, h3,
    (toEuclid N).injective (h0.trans h1.symm),
    (toEuclid N).injective (h1.trans h2.symm),
    (toEuclid N).injective (h2.trans h3.symm)⟩

/-- Signals already lying in `ccsBandSubspace N B` are invariant under all four band-pass
filters. -/
theorem bandFilter_eq_self_of_mem_band {N : ℕ} [NeZero N] {B : Finset (ℕ × ℕ)}
    {x : Fin N → ℂ} (hx : toEuclid N x ∈ ccsBandSubspace N B) :
    occptBandFilter N B x = x ∧ ccpt1BandFilter N B x = x ∧
      ccpt2BandFilter N B x = x ∧ dftBandFilter N B x = x := by
  have hp : (ccsBandSubspace N B).starProjection (toEuclid N x) = toEuclid N x :=
    Submodule.starProjection_eq_self_iff.mpr hx
  obtain ⟨h0, h1, h2, h3, _⟩ := bandFilter_eq_starProjection N B x
  exact ⟨(toEuclid N).injective (h0.trans hp),
    (toEuclid N).injective (h1.trans hp),
    (toEuclid N).injective (h2.trans hp),
    (toEuclid N).injective (h3.trans hp)⟩

/-- Concrete $N = 18$ band-pass witness (`B = {(18, 5)}`): filtering `x + y` (with `x` in
`v_{18,5}` and `y` in `v_{9,1}`) isolates `x` identically across OCCPT, CCPT$^{(1)}$,
CCPT$^{(2)}$, and DFT. -/
theorem bandFilter_18_witness :
    let B : Finset (ℕ × ℕ) := {(18, 5)}
    let x := realCosSignal 18 18 5 (3 / 5) (Real.pi / 3)
    let y := ccps1Vec 18 9 1
    occptBandFilter 18 B (x + y) = x ∧
      ccpt1BandFilter 18 B (x + y) = x ∧
      ccpt2BandFilter 18 B (x + y) = x ∧
      dftBandFilter 18 B (x + y) = x := by
  intro B x y
  have h18_5 : (18, 5) ∈ B ∩ ccsLabelSet 18 := by
    rw [Finset.mem_inter, mem_ccsLabelSet_iff]
    refine ⟨Finset.mem_singleton_self _, by decide, ?_⟩
    rw [mem_ccpsIndexSet_iff]
    exact Or.inr ⟨by decide, mem_strictCoprimeHalfSet_iff.mpr
      ⟨by decide, ⟨by decide, by decide⟩, by decide⟩⟩
  have h9_1 : (9, 1) ∈ ccsLabelSet 18 \ B := by
    rw [Finset.mem_sdiff, mem_ccsLabelSet_iff]
    refine ⟨⟨by decide, ?_⟩, by decide⟩
    rw [mem_ccpsIndexSet_iff]
    exact Or.inr ⟨by decide, mem_strictCoprimeHalfSet_iff.mpr
      ⟨by decide, ⟨by decide, by decide⟩, by decide⟩⟩
  have hx_ccs : x ∈ ccsSubspace 18 18 5 := by
    dsimp only [x]
    rw [ccsSubspace_eq_ccpsSubspace 18 (by decide) 5, ccpsSubspace_def,
      realCosSignal_eq_smul_ccps 18 (p := 18) (by decide) 5 (3 / 5) (Real.pi / 3)]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  have hy_ccs : y ∈ ccsSubspace 18 9 1 := by
    rw [ccsSubspace_eq_ccpsSubspace 18 (by decide) 1, ccpsSubspace_def]
    exact Submodule.subset_span (Set.mem_insert _ _)
  have hx_mem : toEuclid 18 x ∈ ccsBandSubspace 18 B :=
    toEuclid_mem_ccsBandSubspace B h18_5 hx_ccs
  have hy_orth : toEuclid 18 y ∈ (ccsBandSubspace 18 B)ᗮ :=
    toEuclid_mem_ccsBandSubspace_compl B h9_1 hy_ccs
  have hproj : (ccsBandSubspace 18 B).starProjection (toEuclid 18 (x + y)) = toEuclid 18 x :=
    Submodule.eq_starProjection_of_mem_orthogonal' hx_mem hy_orth (map_add _ _ _)
  obtain ⟨h0, h1, h2, h3, _⟩ := bandFilter_eq_starProjection 18 B (x + y)
  exact ⟨(toEuclid 18).injective (h0.trans hproj),
    (toEuclid 18).injective (h1.trans hproj),
    (toEuclid 18).injective (h2.trans hproj),
    (toEuclid 18).injective (h3.trans hproj)⟩

end Papers.arxiv_2107_06173
