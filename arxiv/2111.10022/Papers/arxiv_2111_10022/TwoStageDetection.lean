module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: The Khai Nguyen, Ha H. Nguyen, Ebrahim
   Bedeer, "Concurrent Transmission and Multiuser Detection of LoRa Signals", arXiv:2111.10022
   (v1), https://arxiv.org/abs/2111.10022. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_10022.StageOneDetection
import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort

/-!
# Active Chirp Count Combinatorics, Error Bounds, and Stage 2 ML Detection

This module formalizes Lemma 1, the active chirp count distribution, the conditional and total
active-bin detection bounds, and the Stage 2 reduced-search-space maximum-likelihood detector in
Subsections IV-A and IV-B (``) of The Khai Nguyen, Ha H. Nguyen, and Ebrahim
Bedeer, *Concurrent Transmission and Multiuser Detection of LoRa Signals* (`arXiv:2111.10022v1`),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2111_10022.surjTupleCount`,
  `Papers.arxiv_2111_10022.surjTupleCount_eq_card_surjective`,
  `Papers.arxiv_2111_10022.surjTupleCount_eq_factorial_mul_stirlingSecond`, and
  `Papers.arxiv_2111_10022.activeChirpCountProb`: recursive surjection count (`Lemma 1`,
  `Eq. (26)`) and active chirp count probability mass function (`Eq. (25)`).
- `Papers.arxiv_2111_10022.activeBinExceedProb_Tuple`,
  `Papers.arxiv_2111_10022.probCorrectOfTuple`,
  `Papers.arxiv_2111_10022.probCorrectOfCount`, and
  `Papers.arxiv_2111_10022.probCorrect`: Gaussian conditional detection probability for a fixed
  symbol tuple with `i < N_u` active bins (`Eq. (23)`), conditional average over tuples with
  `#image = i`, and total correct-detection probability (`Eq. (16)`).
- `Papers.arxiv_2111_10022.probCorrectLowerBoundOfCount`,
  `Papers.arxiv_2111_10022.probCorrectLowerBound`,
  `Papers.arxiv_2111_10022.probErrorUpperBound`,
  `Papers.arxiv_2111_10022.probCorrectLowerBoundOfCount_le_probCorrectOfCount_of_L_eq_one`, and
  `Papers.arxiv_2111_10022.probCorrectLowerBound_le_probCorrect_of_L_eq_one`: conditional lower
  bound (`Eq. (24)`), total correct-detection lower bound (`Eq. (27)`), active-bin error upper
  bound (`Eq. (28)`), and proof of the lower-bound inequalities in the single-gateway (`L = 1`),
  positive-threshold (`0 < P_th`) regime.
- `Papers.arxiv_2111_10022.stage2Candidates`, `Papers.arxiv_2111_10022.fullStage2Metric`,
  `Papers.arxiv_2111_10022.activeStage2Metric`, and
  `Papers.arxiv_2111_10022.isStage2Maximizer_iff`: Stage 2 reduced search space `𝒮_d` of
  cardinality `(#𝒮_+)^{N_u}` and exact equivalence between full-spectrum (`Eq. (29)`) and
  active-bin (`Eq. (30)`) maximum-likelihood metrics.

## Source correspondence

- `main.tex`: Subsection IV-A (`Eq. (16)`, `Eqs. (23)`–`(28)`,
  `Lemma 1`) and Subsection IV-B (`Eqs. (29)`–`(30)`).

## Formalization Notes

- `main.tex:322` states that ordering end devices by `μ_g` (`Eq. (17)`) is equivalent to ordering
  them by `σ_g^2` (`Eq. (18)`), and `Eq. (24)` (`main.tex:326–330`) asserts that substituting the
  `i` smallest `μ_g` yields a lower bound on `Eq. (23)`. Both claims fail in general when `L ≥ 2`
  (proved on concrete `L = 2` `LoRaSystem` instances in `Papers/arxiv_2111_10022/Errata.lean`),
  whereas when `L = 1` and `0 < P_th` we have `σ_g^2 = μ_g^2` and the lower bound holds
  unconditionally (`probCorrectLowerBoundOfCount_le_probCorrectOfCount_of_L_eq_one`).
-/

public section

open scoped BigOperators Finset

namespace Papers.arxiv_2111_10022

/-! ### Lemma 1 and Active Chirp Count Distribution -/

/-- Recursive count `C_i` of `N_u`-tuples over a fixed set of `i` transmitted chirps such that
every one of the `i` chirps is transmitted by at least one end device. -/
def surjTupleCount (Nu : ℕ) : ℕ → ℕ
  | 0 => if Nu = 0 then 1 else 0
  | 1 => if Nu = 0 then 0 else 1
  | i + 2 =>
    if Nu = 0 then 0
    else (i + 2) ^ Nu -
      ∑ k ∈ (Finset.Ico 1 (i + 2)).attach,
        have : k.1 < i + 2 := (Finset.mem_Ico.mp k.2).2
        surjTupleCount Nu k.1 * Nat.choose (i + 2) k.1
termination_by i => i

/-- Base value of `surjTupleCount` at `i = 0`. -/
@[simp]
theorem surjTupleCount_zero (Nu : ℕ) :
    surjTupleCount Nu 0 = if Nu = 0 then 1 else 0 := by
  simp [surjTupleCount]

/-- Value of `surjTupleCount` at `i = 1` for arbitrary `N_u`. -/
theorem surjTupleCount_one_eq (Nu : ℕ) :
    surjTupleCount Nu 1 = if Nu = 0 then 0 else 1 := by
  simp [surjTupleCount]

/-- Base value `C_1 = 1` of `surjTupleCount` when `0 < N_u`. -/
theorem surjTupleCount_one {Nu : ℕ} (hNu : 0 < Nu) :
    surjTupleCount Nu 1 = 1 := by
  simp [surjTupleCount, hNu.ne']

/-- Step recurrence for `surjTupleCount Nu (i + 2)` when `0 < N_u`. -/
theorem surjTupleCount_add_two {Nu : ℕ} (hNu : 0 < Nu) (i : ℕ) :
    surjTupleCount Nu (i + 2) =
      (i + 2) ^ Nu - ∑ k ∈ Finset.Ico 1 (i + 2), surjTupleCount Nu k * Nat.choose (i + 2) k := by
  simp only [surjTupleCount, hNu.ne', ↓reduceIte]
  congr 1
  exact Finset.sum_attach (Finset.Ico 1 (i + 2)) fun k ↦
    surjTupleCount Nu k * Nat.choose (i + 2) k

/-- General recurrence `C_i = i^{N_u} - ∑_{k=1}^{i-1} C_k \binom{i}{k}` for `0 < N_u` and
`2 ≤ i`. -/
theorem surjTupleCount_recurrence {Nu i : ℕ} (hNu : 0 < Nu) (hi : 2 ≤ i) :
    surjTupleCount Nu i = i ^ Nu - ∑ k ∈ Finset.Ico 1 i, surjTupleCount Nu k * Nat.choose i k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact surjTupleCount_add_two hNu j

/-- Fiber cardinality of functions `Fin Nu → Fin M` whose exact image is a fixed
`S : Finset (Fin M)` equals the number of surjections `Fin Nu → Fin (#S)`. -/
private lemma card_filter_image_eq (Nu M : ℕ) (S : Finset (Fin M)) :
    #{f : Fin Nu → Fin M | Finset.univ.image f = S} =
      Fintype.card {g : Fin Nu → Fin (#S) // Function.Surjective g} := by
  let φ : {f : Fin Nu → Fin M // Finset.univ.image f = S} ≃
      {g : Fin Nu → S // Function.Surjective g} :=
    { toFun := fun f ↦
        ⟨fun a ↦ ⟨f.1 a,
            (Finset.ext_iff.mp f.2 (f.1 a)).mp
              (Finset.mem_image_of_mem f.1 (Finset.mem_univ a))⟩,
          by
            intro x
            have hx_img : (x : Fin M) ∈ Finset.univ.image f.1 :=
              (Finset.ext_iff.mp f.2 (x : Fin M)).mpr x.2
            obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hx_img
            exact ⟨a, Subtype.ext ha⟩⟩
      invFun := fun g ↦
        ⟨fun a ↦ (g.1 a : Fin M), by
          ext z
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨a, rfl⟩
            exact (g.1 a).2
          · intro hz
            obtain ⟨a, ha⟩ := g.2 ⟨z, hz⟩
            exact ⟨a, congr_arg Subtype.val ha⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let ψ : {g : Fin Nu → S // Function.Surjective g} ≃
      {g : Fin Nu → Fin (#S) // Function.Surjective g} :=
    Equiv.subtypeEquiv (Equiv.arrowCongr (Equiv.refl (Fin Nu)) S.equivFin) fun g ↦ by
      constructor
      · intro hg
        exact S.equivFin.surjective.comp hg
      · intro hg
        have hcomp : Function.Surjective (S.equivFin.symm ∘ (S.equivFin ∘ g)) :=
          S.equivFin.symm.surjective.comp hg
        simpa [Function.comp_def] using hcomp
  calc
    #{f : Fin Nu → Fin M | Finset.univ.image f = S}
      = Fintype.card {f : Fin Nu → Fin M // Finset.univ.image f = S} :=
        (Fintype.card_subtype _).symm
    _ = Fintype.card {g : Fin Nu → S // Function.Surjective g} :=
        Fintype.card_congr φ
    _ = Fintype.card {g : Fin Nu → Fin (#S) // Function.Surjective g} :=
        Fintype.card_congr ψ

/-- Cardinality of all `N_u`-tuples `Fin Nu → Fin M` whose image has exact size `k`. -/
lemma card_tuples_with_image_card (Nu M k : ℕ) :
    #{f : Fin Nu → Fin M | #(Finset.univ.image f) = k} =
      Fintype.card {g : Fin Nu → Fin k // Function.Surjective g} * Nat.choose M k := by
  let A : Finset (Fin Nu → Fin M) :=
    Finset.univ.filter fun f : Fin Nu → Fin M ↦ #(Finset.univ.image f) = k
  let B : Finset (Finset (Fin M)) :=
    Finset.univ.filter fun S : Finset (Fin M) ↦ #S = k
  have hmaps : (A : Set (Fin Nu → Fin M)).MapsTo (fun f ↦ Finset.univ.image f) B := by
    intro f hf
    simp only [A, B, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    exact hf
  have hpart := Finset.card_eq_sum_card_fiberwise hmaps
  change #A = _
  rw [hpart]
  have hinner :
      ∀ S ∈ B,
        #(A.filter fun f ↦ Finset.univ.image f = S) =
          Fintype.card {g : Fin Nu → Fin k // Function.Surjective g} := by
    intro S hS
    have hSk : #S = k := (Finset.mem_filter.mp hS).2
    have hfilt :
        (A.filter fun f ↦ Finset.univ.image f = S) =
          Finset.univ.filter fun f : Fin Nu → Fin M ↦ Finset.univ.image f = S := by
      ext f
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h ↦ h.2
      · intro hfS
        refine ⟨?_, hfS⟩
        rw [hfS, hSk]
    rw [hfilt]
    subst hSk
    exact card_filter_image_eq Nu M S
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hpow : B = (Finset.univ : Finset (Fin M)).powersetCard k := by
    ext S
    simp [B]
  simp [hpow]

/-- Combinatorial identity partitioning all `M^{N_u}` tuples `Fin Nu → Fin M` according to the
cardinality `k` of their image (`0 ≤ k ≤ M`). -/
private lemma pow_eq_sum_card_surjective (Nu M : ℕ) :
    M ^ Nu =
      ∑ k ∈ Finset.range (M + 1),
        Fintype.card {g : Fin Nu → Fin k // Function.Surjective g} * Nat.choose M k := by
  have hcard_univ : #(Finset.univ : Finset (Fin Nu → Fin M)) = M ^ Nu := by
    simp
  have hmaps :
      ((Finset.univ : Finset (Fin Nu → Fin M)) : Set (Fin Nu → Fin M)).MapsTo
        (fun f ↦ #(Finset.univ.image f)) (Finset.range (M + 1)) := by
    intro f _
    rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
    simpa using Finset.card_le_univ (Finset.univ.image f)
  have hpart := Finset.card_eq_sum_card_fiberwise hmaps
  rw [hcard_univ] at hpart
  rw [hpart]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simpa using card_tuples_with_image_card Nu M k

/-- Equality between `surjTupleCount Nu i` and the cardinality of surjective maps
`Fin Nu → Fin i`. -/
theorem surjTupleCount_eq_card_surjective (Nu i : ℕ) :
    surjTupleCount Nu i = Fintype.card {f : Fin Nu → Fin i // Function.Surjective f} := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases i with _ | _ | j
    · rw [surjTupleCount_zero]
      by_cases hNu : Nu = 0
      · subst hNu
        simp only [↓reduceIte]
        symm
        rw [Fintype.card_eq_one_iff]
        refine ⟨⟨Fin.elim0, fun y ↦ Fin.elim0 y⟩, fun f ↦ ?_⟩
        ext a
        exact Fin.elim0 a
      · simp only [hNu, ↓reduceIte]
        symm
        rw [Fintype.card_eq_zero_iff]
        refine ⟨fun f ↦ ?_⟩
        exact Fin.elim0 (f.1 ⟨0, Nat.pos_of_ne_zero hNu⟩)
    · rw [surjTupleCount_one_eq]
      by_cases hNu : Nu = 0
      · subst hNu
        simp only [↓reduceIte]
        symm
        rw [Fintype.card_eq_zero_iff]
        refine ⟨fun f ↦ ?_⟩
        obtain ⟨a, _⟩ := f.2 ⟨0, by omega⟩
        exact Fin.elim0 a
      · simp only [hNu, ↓reduceIte]
        symm
        rw [Fintype.card_eq_one_iff]
        refine ⟨⟨fun _ ↦ ⟨0, Nat.zero_lt_one⟩, fun y ↦ ?_⟩, fun f ↦ ?_⟩
        · exact ⟨⟨0, Nat.pos_of_ne_zero hNu⟩, Fin.ext (Nat.lt_one_iff.mp y.2).symm⟩
        · exact Subtype.ext (funext fun a ↦ Fin.ext (Nat.lt_one_iff.mp (f.1 a).2))
    · by_cases hNu : Nu = 0
      · subst hNu
        simp only [surjTupleCount, ↓reduceIte]
        symm
        rw [Fintype.card_eq_zero_iff]
        refine ⟨fun f ↦ ?_⟩
        obtain ⟨a, _⟩ := f.2 ⟨0, by omega⟩
        exact Fin.elim0 a
      · have hNu_pos : 0 < Nu := Nat.pos_of_ne_zero hNu
        have hpow := pow_eq_sum_card_surjective Nu (j + 2)
        rw [Finset.sum_range_succ] at hpow
        have hsplit0 :
            (∑ k ∈ Finset.range (j + 2),
                Fintype.card {g : Fin Nu → Fin k // Function.Surjective g} *
                  Nat.choose (j + 2) k) =
              Fintype.card {g : Fin Nu → Fin 0 // Function.Surjective g} *
                  Nat.choose (j + 2) 0 +
                ∑ k ∈ Finset.Ico 1 (j + 2),
                  Fintype.card {g : Fin Nu → Fin k // Function.Surjective g} *
                    Nat.choose (j + 2) k := by
          rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
        rw [hsplit0] at hpow
        have h0 :
            Fintype.card {g : Fin Nu → Fin 0 // Function.Surjective g} *
              Nat.choose (j + 2) 0 = 0 := by
          rw [← ih 0 (by omega), surjTupleCount_zero]
          simp [hNu]
        rw [h0, zero_add, Nat.choose_self, mul_one] at hpow
        have hico :
            (∑ k ∈ Finset.Ico 1 (j + 2),
                Fintype.card {g : Fin Nu → Fin k // Function.Surjective g} *
                  Nat.choose (j + 2) k) =
              ∑ k ∈ Finset.Ico 1 (j + 2), surjTupleCount Nu k * Nat.choose (j + 2) k := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [ih k (Finset.mem_Ico.mp hk).2]
        rw [hico] at hpow
        rw [surjTupleCount_add_two hNu_pos, hpow, Nat.add_sub_cancel_left]

/-- Closed-form Stirling representation `C_i = i! · S(N_u, i)` of `surjTupleCount`. -/
theorem surjTupleCount_eq_factorial_mul_stirlingSecond (Nu i : ℕ) :
    surjTupleCount Nu i = i.factorial * Nu.stirlingSecond i := by
  rw [surjTupleCount_eq_card_surjective, Fintype.card_surjective, Fintype.card_fin,
    Fintype.card_fin]

/-- Concrete values of `C_i` for `N_u = 5` (`C_1 = 1`, `C_2 = 30`, `C_3 = 150`, `C_4 = 240`,
`C_5 = 120`). -/
theorem surjTupleCount_five_values :
    surjTupleCount 5 1 = 1 ∧ surjTupleCount 5 2 = 30 ∧ surjTupleCount 5 3 = 150 ∧
      surjTupleCount 5 4 = 240 ∧ surjTupleCount 5 5 = 120 := by
  simp only [surjTupleCount_eq_factorial_mul_stirlingSecond]
  decide

/-- Positivity of `surjTupleCount Nu i` when `1 ≤ i` and `i ≤ N_u`. -/
lemma surjTupleCount_pos {Nu i : ℕ} (hi1 : 1 ≤ i) (hiNu : i ≤ Nu) :
    0 < surjTupleCount Nu i := by
  rw [surjTupleCount_eq_card_surjective]
  let f : Fin Nu → Fin i := fun a ↦
    if h : a.1 < i then ⟨a.1, h⟩ else ⟨0, hi1⟩
  have hf : Function.Surjective f := by
    intro y
    refine ⟨⟨y.1, lt_of_lt_of_le y.2 hiNu⟩, ?_⟩
    simp [f, y.2]
  exact Fintype.card_pos_iff.mpr ⟨⟨f, hf⟩⟩

/-- Probability `P(N^+ = i) = C_i \binom{M}{i} / M^{N_u}` that `N_u` end devices transmit
exactly `i` distinct chirps out of `M`. -/
noncomputable def activeChirpCountProb (M Nu i : ℕ) : ℝ :=
  (surjTupleCount Nu i * Nat.choose M i : ℝ) / (M : ℝ) ^ Nu

/-- Unfolding lemma for `activeChirpCountProb`. -/
lemma activeChirpCountProb_def (M Nu i : ℕ) :
    activeChirpCountProb M Nu i =
      (surjTupleCount Nu i * Nat.choose M i : ℝ) / (M : ℝ) ^ Nu := by
  unfold activeChirpCountProb
  rfl

/-- Non-negativity of `activeChirpCountProb`. -/
lemma activeChirpCountProb_nonneg (M Nu i : ℕ) :
    0 ≤ activeChirpCountProb M Nu i := by
  rw [activeChirpCountProb_def]
  positivity

/-- Normalization `∑_{i=1}^{N_u} P(N^+ = i) = 1` of the active chirp count distribution when
`0 < M`, `0 < N_u`, and `N_u ≤ M`. -/
theorem sum_activeChirpCountProb_eq_one {M Nu : ℕ} (hM : 0 < M) (hNu : 0 < Nu) (hNuM : Nu ≤ M) :
    ∑ i ∈ Finset.Icc 1 Nu, activeChirpCountProb M Nu i = 1 := by
  have hpow :
      M ^ Nu = ∑ i ∈ Finset.Icc 1 Nu, surjTupleCount Nu i * Nat.choose M i := by
    have h0 := pow_eq_sum_card_surjective Nu M
    have hrew :
        (∑ k ∈ Finset.range (M + 1),
            Fintype.card {g : Fin Nu → Fin k // Function.Surjective g} * Nat.choose M k) =
          ∑ k ∈ Finset.range (M + 1), surjTupleCount Nu k * Nat.choose M k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [surjTupleCount_eq_card_surjective]
    rw [hrew, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)] at h0
    have hbot : surjTupleCount Nu 0 * Nat.choose M 0 = 0 := by
      simp [hNu.ne']
    have hico : Finset.Ico 1 (M + 1) = Finset.Icc 1 M := by
      ext x
      simp
    rw [hbot, zero_add, hico] at h0
    rw [h0]
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hNuM) fun k hk hk_not ↦ ?_
    have hk_gt : Nu < k := by
      rw [Finset.mem_Icc] at hk hk_not
      omega
    rw [surjTupleCount_eq_factorial_mul_stirlingSecond,
      Nat.stirlingSecond_eq_zero_of_lt hk_gt, mul_zero, zero_mul]
  have hM_ne : ((M : ℝ) ^ Nu) ≠ 0 := pow_ne_zero Nu (Nat.cast_ne_zero.mpr hM.ne')
  simp_rw [activeChirpCountProb_def, ← Finset.sum_div]
  rw [div_eq_one_iff_eq hM_ne]
  exact_mod_cast hpow.symm

/-! ### Conditional Detection Probabilities, Lower Bounds, and Error Upper Bound -/

/-- Gaussian active-bin threshold exceedance probability `P(Υ[k] > U_0)` for frequency bin `k`
under symbol vector `m` (`totalBinPowerMean sys m k`, `totalBinPowerVar sys m k`). -/
noncomputable def activeBinExceedProb_Tuple (sys : LoRaSystem)
    (m : Fin sys.Nu → Fin sys.M) (k : Fin sys.M) (U0 : ℝ) : ℝ :=
  (1 / 2) - (1 / 2) * TauCeti.Real.erf
    ((U0 - totalBinPowerMean sys m k) / Real.sqrt (2 * totalBinPowerVar sys m k))

/-- Unfolding lemma for `activeBinExceedProb_Tuple`. -/
lemma activeBinExceedProb_Tuple_def (sys : LoRaSystem)
    (m : Fin sys.Nu → Fin sys.M) (k : Fin sys.M) (U0 : ℝ) :
    activeBinExceedProb_Tuple sys m k U0 =
      (1 / 2) - (1 / 2) * TauCeti.Real.erf
        ((U0 - totalBinPowerMean sys m k) / Real.sqrt (2 * totalBinPowerVar sys m k)) := by
  unfold activeBinExceedProb_Tuple
  rfl

/-- Strict positivity of `activeBinExceedProb_Tuple`. -/
theorem activeBinExceedProb_Tuple_pos (sys : LoRaSystem)
    (m : Fin sys.Nu → Fin sys.M) (k : Fin sys.M) (U0 : ℝ) :
    0 < activeBinExceedProb_Tuple sys m k U0 := by
  rw [activeBinExceedProb_Tuple_def]
  have herfc := TauCeti.Real.erfc_pos
    ((U0 - totalBinPowerMean sys m k) / Real.sqrt (2 * totalBinPowerVar sys m k))
  rw [TauCeti.Real.erfc_def] at herfc
  linarith

/-- Upper bound `activeBinExceedProb_Tuple < 1`. -/
theorem activeBinExceedProb_Tuple_lt_one (sys : LoRaSystem)
    (m : Fin sys.Nu → Fin sys.M) (k : Fin sys.M) (U0 : ℝ) :
    activeBinExceedProb_Tuple sys m k U0 < 1 := by
  rw [activeBinExceedProb_Tuple_def]
  have herfc := TauCeti.Real.erfc_lt_two
    ((U0 - totalBinPowerMean sys m k) / Real.sqrt (2 * totalBinPowerVar sys m k))
  rw [TauCeti.Real.erfc_def] at herfc
  linarith

/-- When bin `k` has a unique transmitting user `g` (`activeUsers m k = {g}`),
`activeBinExceedProb_Tuple sys m k U0` agrees with `activeBinExceedProb sys g U0`. -/
theorem activeBinExceedProb_Tuple_eq_single (sys : LoRaSystem)
    {m : Fin sys.Nu → Fin sys.M} {k : Fin sys.M} {g : Fin sys.Nu}
    (hact : activeUsers m k = {g}) (U0 : ℝ) :
    activeBinExceedProb_Tuple sys m k U0 = activeBinExceedProb sys g U0 := by
  have hρ : ∀ l : Fin sys.L, expectedBinPower sys m l k = singleEdBinPower sys g l := by
    intro l
    rw [expectedBinPower_def, hact, Finset.sum_singleton, singleEdBinPower_def]
    ring
  have hmean : totalBinPowerMean sys m k = (sys.L : ℝ) * avgActiveBinMean sys g := by
    rw [totalBinPowerMean_def, avgActiveBinMean_def]
    have hL_ne : (sys.L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr sys.L_ne_zero
    have hsum : (∑ l : Fin sys.L, expectedBinPower sys m l k) =
        ∑ l : Fin sys.L, singleEdBinPower sys g l :=
      Finset.sum_congr rfl fun l _ ↦ hρ l
    rw [hsum]
    field_simp [hL_ne]
  have hvar : 2 * totalBinPowerVar sys m k =
      2 * (sys.L : ℝ) * avgActiveBinVar sys g / (sys.Nt : ℝ) := by
    rw [totalBinPowerVar_def, avgActiveBinVar_def, ← Finset.sum_div]
    have hL_ne : (sys.L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr sys.L_ne_zero
    have hsum : (∑ l : Fin sys.L, (expectedBinPower sys m l k) ^ 2) =
        ∑ l : Fin sys.L, (singleEdBinPower sys g l) ^ 2 :=
      Finset.sum_congr rfl fun l _ ↦ by rw [hρ l]
    rw [hsum]
    field_simp [hL_ne]
  rw [activeBinExceedProb_Tuple_def, activeBinExceedProb_def, hmean, hvar]

/-- Conditional probability `P(correct | m)` for a fixed symbol vector `m` with `i < N_u` active
chirps: all `M - #image(m)` inactive bins lie below `P_th` while all `#image(m)` active bins
exceed `P_th`. -/
noncomputable def probCorrectOfTuple (sys : LoRaSystem)
    (m : Fin sys.Nu → Fin sys.M) (Pth : ℝ) : ℝ :=
  (inactiveBinBelowProb sys Pth) ^ (sys.M - #(Finset.univ.image m)) *
    ∏ k ∈ Finset.univ.image m, activeBinExceedProb_Tuple sys m k Pth

/-- Unfolding lemma for `probCorrectOfTuple`. -/
lemma probCorrectOfTuple_def (sys : LoRaSystem)
    (m : Fin sys.Nu → Fin sys.M) (Pth : ℝ) :
    probCorrectOfTuple sys m Pth =
      (inactiveBinBelowProb sys Pth) ^ (sys.M - #(Finset.univ.image m)) *
        ∏ k ∈ Finset.univ.image m, activeBinExceedProb_Tuple sys m k Pth := by
  unfold probCorrectOfTuple
  rfl

/-- Conditional probability `P(correct | N^+ = i)` for `i < N_u` active chirps, obtained by
averaging `probCorrectOfTuple` uniformly over all symbol vectors with `#image(m) = i`. -/
noncomputable def probCorrectOfCount (sys : LoRaSystem) (i : ℕ) (Pth : ℝ) : ℝ :=
  let S := Finset.univ.filter fun m : Fin sys.Nu → Fin sys.M ↦ #(Finset.univ.image m) = i
  if #S = 0 then 0
  else (∑ m ∈ S, probCorrectOfTuple sys m Pth) / (#S : ℝ)

/-- Unfolding lemma for `probCorrectOfCount`. -/
lemma probCorrectOfCount_def (sys : LoRaSystem) (i : ℕ) (Pth : ℝ) :
    probCorrectOfCount sys i Pth =
      let S := Finset.univ.filter fun m : Fin sys.Nu → Fin sys.M ↦ #(Finset.univ.image m) = i
      if #S = 0 then 0
      else (∑ m ∈ S, probCorrectOfTuple sys m Pth) / (#S : ℝ) := by
  unfold probCorrectOfCount
  rfl

/-- Total probability `P_correct` of correctly identifying the `N^+` active frequency bins. -/
noncomputable def probCorrect (sys : LoRaSystem) (Pth : ℝ) : ℝ :=
  probCorrectNu sys Pth * activeChirpCountProb sys.M sys.Nu sys.Nu +
    ∑ i ∈ Finset.Ico 1 sys.Nu,
      probCorrectOfCount sys i Pth * activeChirpCountProb sys.M sys.Nu i

/-- Unfolding lemma for `probCorrect`. -/
lemma probCorrect_def (sys : LoRaSystem) (Pth : ℝ) :
    probCorrect sys Pth =
      probCorrectNu sys Pth * activeChirpCountProb sys.M sys.Nu sys.Nu +
        ∑ i ∈ Finset.Ico 1 sys.Nu,
          probCorrectOfCount sys i Pth * activeChirpCountProb sys.M sys.Nu i := by
  unfold probCorrect
  rfl

/-- Lexicographic key sorting end devices by ascending `avgActiveBinMean` and index `g`. -/
private noncomputable def ascMeanKey (sys : LoRaSystem) (g : Fin sys.Nu) : ℝ ×ₗ Fin sys.Nu :=
  toLex (avgActiveBinMean sys g, g)

/-- Total preorder relation induced by `ascMeanKey`. -/
private def ascMeanRel (sys : LoRaSystem) (g₁ g₂ : Fin sys.Nu) : Prop :=
  ascMeanKey sys g₁ ≤ ascMeanKey sys g₂

private noncomputable instance instDecidableAscMeanRel (sys : LoRaSystem) :
    DecidableRel (ascMeanRel sys) :=
  Classical.decRel _

private instance instIsTransAscMeanRel (sys : LoRaSystem) :
    IsTrans (Fin sys.Nu) (ascMeanRel sys) where
  trans _ _ _ := le_trans

private instance instStdAntisymmAscMeanRel (sys : LoRaSystem) :
    Std.Antisymm (ascMeanRel sys) where
  antisymm _ _ h₁ h₂ := congr_arg (fun p ↦ (ofLex p).2) (le_antisymm h₁ h₂)

private instance instStdTotalAscMeanRel (sys : LoRaSystem) :
    Std.Total (ascMeanRel sys) where
  total _ _ := le_total _ _

/-- Sorted list of end devices in non-decreasing order of `avgActiveBinMean`. -/
private noncomputable def sortedEndDevices (sys : LoRaSystem) : List (Fin sys.Nu) :=
  (Finset.univ : Finset (Fin sys.Nu)).sort (ascMeanRel sys)

private lemma sortedEndDevices_injective (sys : LoRaSystem) :
    Function.Injective fun j : Fin sys.Nu ↦
      (sortedEndDevices sys)[j.1]'(by simp [sortedEndDevices, Finset.length_sort]) := by
  intro j₁ j₂ h
  have hnodup : (sortedEndDevices sys).Nodup := Finset.sort_nodup _ _
  have heq : j₁.1 = j₂.1 := (List.Nodup.getElem_inj_iff hnodup).mp h
  exact Fin.ext heq

/-- Permutation `Fin sys.Nu ≃ Fin sys.Nu` ordering end devices by non-decreasing
`avgActiveBinMean`. -/
noncomputable def activeBinOrder (sys : LoRaSystem) : Fin sys.Nu ≃ Fin sys.Nu :=
  Equiv.ofBijective
    (fun j : Fin sys.Nu ↦
      (sortedEndDevices sys)[j.1]'(by simp [sortedEndDevices, Finset.length_sort]))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨sortedEndDevices_injective sys, rfl⟩)

/-- Monotonicity of `avgActiveBinMean` along `activeBinOrder`. -/
theorem activeBinOrder_monotone (sys : LoRaSystem) :
    Monotone fun j : Fin sys.Nu ↦ avgActiveBinMean sys (activeBinOrder sys j) := by
  intro j₁ j₂ hj
  rcases eq_or_lt_of_le hj with rfl | hlt
  · exact le_rfl
  · have hpair : (sortedEndDevices sys).Pairwise (ascMeanRel sys) := Finset.pairwise_sort _ _
    have hrel : ascMeanRel sys (activeBinOrder sys j₁) (activeBinOrder sys j₂) :=
      (List.pairwise_iff_getElem.mp hpair) j₁.1 j₂.1
        (by simp [sortedEndDevices, Finset.length_sort])
        (by simp [sortedEndDevices, Finset.length_sort]) hlt
    change toLex (avgActiveBinMean sys (activeBinOrder sys j₁), activeBinOrder sys j₁) ≤
      toLex (avgActiveBinMean sys (activeBinOrder sys j₂), activeBinOrder sys j₂) at hrel
    rw [Prod.Lex.le_iff] at hrel
    rcases hrel with hlt' | ⟨heq, _⟩
    · exact hlt'.le
    · exact heq.le

/-- Subset `𝒮_i` of `i` end devices achieving the `i` smallest values of `μ_g`. -/
noncomputable def lowestMeanSet (sys : LoRaSystem) (i : ℕ) : Finset (Fin sys.Nu) :=
  (Finset.univ.filter fun j : Fin sys.Nu ↦ (j : ℕ) < i).image (activeBinOrder sys)

/-- Unfolding lemma for `lowestMeanSet`. -/
lemma lowestMeanSet_def (sys : LoRaSystem) (i : ℕ) :
    lowestMeanSet sys i =
      (Finset.univ.filter fun j : Fin sys.Nu ↦ (j : ℕ) < i).image (activeBinOrder sys) := by
  unfold lowestMeanSet
  rfl

/-- Cardinality `#𝒮_i = i` when `i ≤ N_u`. -/
theorem card_lowestMeanSet (sys : LoRaSystem) {i : ℕ} (hi : i ≤ sys.Nu) :
    #(lowestMeanSet sys i) = i := by
  rw [lowestMeanSet_def, Finset.card_image_of_injective _ (activeBinOrder sys).injective]
  have hfilter :
      (Finset.univ.filter fun j : Fin sys.Nu ↦ (j : ℕ) < i) =
        (Finset.range i).attachFin (fun _ hm ↦ lt_of_lt_of_le (Finset.mem_range.mp hm) hi) := by
    ext j
    simp
  rw [hfilter, Finset.card_attachFin, Finset.card_range]

/-- Conditional lower bound `P^{(LB)}(correct | N^+ = i)` on active-bin detection given `i < N_u`
transmitted chirps. -/
noncomputable def probCorrectLowerBoundOfCount (sys : LoRaSystem) (i : ℕ) (Pth : ℝ) : ℝ :=
  (inactiveBinBelowProb sys Pth) ^ (sys.M - i) *
    ∏ g ∈ lowestMeanSet sys i, activeBinExceedProb sys g Pth

/-- Unfolding lemma for `probCorrectLowerBoundOfCount`. -/
lemma probCorrectLowerBoundOfCount_def (sys : LoRaSystem) (i : ℕ) (Pth : ℝ) :
    probCorrectLowerBoundOfCount sys i Pth =
      (inactiveBinBelowProb sys Pth) ^ (sys.M - i) *
        ∏ g ∈ lowestMeanSet sys i, activeBinExceedProb sys g Pth := by
  unfold probCorrectLowerBoundOfCount
  rfl

/-- Non-negativity of `probCorrectLowerBoundOfCount`. -/
theorem probCorrectLowerBoundOfCount_nonneg (sys : LoRaSystem) (i : ℕ) (Pth : ℝ) :
    0 ≤ probCorrectLowerBoundOfCount sys i Pth := by
  rw [probCorrectLowerBoundOfCount_def]
  refine mul_nonneg (pow_nonneg (inactiveBinBelowProb_nonneg sys Pth) _) ?_
  exact Finset.prod_nonneg fun g _ ↦ (activeBinExceedProb_pos sys g Pth).le

/-- Upper bound `probCorrectLowerBoundOfCount ≤ 1`. -/
theorem probCorrectLowerBoundOfCount_le_one (sys : LoRaSystem) (i : ℕ) (Pth : ℝ) :
    probCorrectLowerBoundOfCount sys i Pth ≤ 1 := by
  rw [probCorrectLowerBoundOfCount_def]
  have h1 : (inactiveBinBelowProb sys Pth) ^ (sys.M - i) ≤ 1 :=
    pow_le_one₀ (inactiveBinBelowProb_nonneg sys Pth) (inactiveBinBelowProb_le_one sys Pth)
  have h2 : (∏ g ∈ lowestMeanSet sys i, activeBinExceedProb sys g Pth) ≤ 1 :=
    Finset.prod_le_one₀ (fun g _ ↦ (activeBinExceedProb_pos sys g Pth).le)
      (fun g _ ↦ (activeBinExceedProb_lt_one sys g Pth).le)
  have h2_nonneg : 0 ≤ ∏ g ∈ lowestMeanSet sys i, activeBinExceedProb sys g Pth :=
    Finset.prod_nonneg fun g _ ↦ (activeBinExceedProb_pos sys g Pth).le
  nlinarith

/-- Lower bound `P_{correct}^{(LB)}` on the overall probability of correctly identifying the
active frequency bins, wired directly to `probCorrectNu sys Pth`. -/
noncomputable def probCorrectLowerBound (sys : LoRaSystem) (Pth : ℝ) : ℝ :=
  probCorrectNu sys Pth * activeChirpCountProb sys.M sys.Nu sys.Nu +
    ∑ i ∈ Finset.Ico 1 sys.Nu,
      probCorrectLowerBoundOfCount sys i Pth * activeChirpCountProb sys.M sys.Nu i

/-- Unfolding lemma for `probCorrectLowerBound`. -/
lemma probCorrectLowerBound_def (sys : LoRaSystem) (Pth : ℝ) :
    probCorrectLowerBound sys Pth =
      probCorrectNu sys Pth * activeChirpCountProb sys.M sys.Nu sys.Nu +
        ∑ i ∈ Finset.Ico 1 sys.Nu,
          probCorrectLowerBoundOfCount sys i Pth * activeChirpCountProb sys.M sys.Nu i := by
  unfold probCorrectLowerBound
  rfl

/-- Upper bound `P_{error}^{(UB)} = 1 - P_{correct}^{(LB)}` on the active-bin identification error
probability. -/
noncomputable def probErrorUpperBound (sys : LoRaSystem) (Pth : ℝ) : ℝ :=
  1 - probCorrectLowerBound sys Pth

/-- Unfolding lemma for `probErrorUpperBound`. -/
lemma probErrorUpperBound_def (sys : LoRaSystem) (Pth : ℝ) :
    probErrorUpperBound sys Pth = 1 - probCorrectLowerBound sys Pth := by
  unfold probErrorUpperBound
  rfl

/-- Boundedness `probErrorUpperBound sys Pth ∈ [0, 1]` whenever `N_u ≤ M`. -/
theorem probErrorUpperBound_mem_Icc (sys : LoRaSystem) (hNuM : sys.Nu ≤ sys.M) (Pth : ℝ) :
    probErrorUpperBound sys Pth ∈ Set.Icc 0 1 := by
  rw [probErrorUpperBound_def, Set.mem_Icc]
  have hp0 := probCorrectNu_nonneg sys Pth
  have hp1 := probCorrectNu_le_one sys Pth
  have hlb_nonneg : 0 ≤ probCorrectLowerBound sys Pth := by
    rw [probCorrectLowerBound_def]
    refine add_nonneg (mul_nonneg hp0 (activeChirpCountProb_nonneg _ _ _)) ?_
    refine Finset.sum_nonneg fun i _ ↦ ?_
    exact mul_nonneg (probCorrectLowerBoundOfCount_nonneg sys i Pth)
      (activeChirpCountProb_nonneg _ _ _)
  have hlb_le_one : probCorrectLowerBound sys Pth ≤ 1 := by
    rw [probCorrectLowerBound_def]
    calc
      probCorrectNu sys Pth * activeChirpCountProb sys.M sys.Nu sys.Nu +
          ∑ i ∈ Finset.Ico 1 sys.Nu,
            probCorrectLowerBoundOfCount sys i Pth * activeChirpCountProb sys.M sys.Nu i
        ≤ 1 * activeChirpCountProb sys.M sys.Nu sys.Nu +
            ∑ i ∈ Finset.Ico 1 sys.Nu, 1 * activeChirpCountProb sys.M sys.Nu i := by
          refine add_le_add (mul_le_mul_of_nonneg_right hp1 (activeChirpCountProb_nonneg _ _ _)) ?_
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_right (probCorrectLowerBoundOfCount_le_one sys i Pth)
            (activeChirpCountProb_nonneg _ _ _)
      _ = (∑ i ∈ Finset.Ico 1 sys.Nu, activeChirpCountProb sys.M sys.Nu i) +
            activeChirpCountProb sys.M sys.Nu sys.Nu := by
          simp only [one_mul]
          ring
      _ = ∑ i ∈ Finset.Icc 1 sys.Nu, activeChirpCountProb sys.M sys.Nu i :=
          Finset.sum_Ico_add_eq_sum_Icc sys.hNu
      _ = 1 := sum_activeChirpCountProb_eq_one sys.hM sys.hNu hNuM
  constructor <;> linarith

/-! ### Valid-Regime Proof of the Single-Gateway Lower Bound (`L = 1`, `0 < P_th`) -/

/-- Product over any `i`-element subset of `Fin n` of a non-negative `Monotone` function is at
least the product over the first `i` indices. -/
private lemma prod_ge_prod_filter_lt_of_monotone {n : ℕ} {f : Fin n → ℝ}
    (hf0 : ∀ j, 0 ≤ f j) (hmono : Monotone f) (T : Finset (Fin n)) :
    (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < #T), f j) ≤ ∏ j ∈ T, f j := by
  let L : List (Fin n) := T.sort (· ≤ ·)
  have hlen : L.length = #T := Finset.length_sort (· ≤ ·)
  have hnodup : L.Nodup := Finset.sort_nodup _ _
  have hpair : L.Pairwise (· < ·) :=
    List.pairwise_iff_getElem.mpr fun a b ha hb hab ↦ by
      have hle : L[a] ≤ L[b] :=
        (List.pairwise_iff_getElem.mp (Finset.pairwise_sort _ _)) a b ha hb hab
      exact lt_of_le_of_ne hle fun heq ↦
        (ne_of_lt hab) ((List.Nodup.getElem_inj_iff hnodup).mp heq)
  have hidx : ∀ (r : ℕ) (hr : r < L.length), r ≤ (L[r]'hr).1 := by
    intro r
    induction r with
    | zero => intro _; exact Nat.zero_le _
    | succ r ih =>
      intro hr
      have hr0 : r < L.length := Nat.lt_of_succ_lt hr
      have hlt : (L[r]'hr0) < (L[r + 1]'hr) :=
        (List.pairwise_iff_getElem.mp hpair) r (r + 1) hr0 hr (Nat.lt_succ_self r)
      have hnat : (L[r]'hr0).1 < (L[r + 1]'hr).1 := hlt
      have ihr := ih hr0
      omega
  let φ : Fin n → Fin n := fun j ↦ if h : j.1 < L.length then L[j.1]'h else j
  have hT_eq : T = (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < #T).image φ := by
    ext x
    simp only [φ, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      have hxL : x ∈ L := (Finset.mem_sort _).mpr hx
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hxL
      have hrn : r < n := lt_of_le_of_lt (hidx r hr) (L[r]'hr).2
      refine ⟨⟨r, hrn⟩, ?_, ?_⟩
      · simpa [hlen] using hr
      · simp [hr]
    · rintro ⟨j, hj, rfl⟩
      have hjL : j.1 < L.length := by simpa [hlen] using hj
      simp only [hjL, ↓reduceDIte]
      exact (Finset.mem_sort _).mp (List.getElem_mem hjL)
  have hinj : Set.InjOn φ (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < #T) := by
    intro j₁ hj₁ j₂ hj₂ heq
    have h₁ : j₁.1 < L.length := by
      simpa [hlen] using (Finset.mem_filter.mp hj₁).2
    have h₂ : j₂.1 < L.length := by
      simpa [hlen] using (Finset.mem_filter.mp hj₂).2
    simp only [φ, h₁, h₂, ↓reduceDIte] at heq
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp heq)
  have hprod_T : (∏ j ∈ T, f j) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < #T), f (φ j) := by
    conv_lhs => rw [hT_eq]
    exact Finset.prod_image hinj
  rw [hprod_T]
  refine Finset.prod_le_prod₀ (fun j _ ↦ hf0 j) fun j hj ↦ ?_
  have hjL : j.1 < L.length := by
    simpa [hlen] using (Finset.mem_filter.mp hj).2
  simp only [φ, hjL, ↓reduceDIte]
  exact hmono (Fin.le_def.mpr (hidx j.1 hjL))

/-- In a single-gateway system (`L = 1`), `avgActiveBinVar sys g = (avgActiveBinMean sys g) ^ 2`. -/
theorem avgActiveBinVar_eq_sq_of_L_eq_one (sys : LoRaSystem) (hL : sys.L = 1) (g : Fin sys.Nu) :
    avgActiveBinVar sys g = (avgActiveBinMean sys g) ^ 2 := by
  have huniv : (Finset.univ : Finset (Fin sys.L)) = {⟨0, sys.hL⟩} := by
    ext l
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
    omega
  have hL_cast : (sys.L : ℝ) = 1 := by exact_mod_cast hL
  rw [avgActiveBinVar_def, avgActiveBinMean_def, huniv, Finset.sum_singleton, Finset.sum_singleton,
    hL_cast]
  ring

/-- In a single-gateway system (`L = 1`) with `0 ≤ U_0`, `(U_0 - μ_2) / μ_2 ≤ (U_0 - μ_1) / μ_1`
whenever `0 < μ_1 ≤ μ_2`. -/
private lemma div_sub_self_anti {U0 μ₁ μ₂ : ℝ} (hU0 : 0 ≤ U0) (hμ₁ : 0 < μ₁) (hle : μ₁ ≤ μ₂) :
    (U0 - μ₂) / μ₂ ≤ (U0 - μ₁) / μ₁ := by
  have hμ₂ : 0 < μ₂ := lt_of_lt_of_le hμ₁ hle
  have h1 : (U0 - μ₂) / μ₂ = U0 / μ₂ - 1 := by field_simp [hμ₂.ne']
  have h2 : (U0 - μ₁) / μ₁ = U0 / μ₁ - 1 := by field_simp [hμ₁.ne']
  rw [h1, h2]
  linarith [div_le_div_of_nonneg_left hU0 hμ₁ hle]

/-- Single-gateway (`L = 1`, `0 ≤ P_th`) conditional lower bound: for any symbol vector `m` with
`#image(m) = i`, `probCorrectLowerBoundOfCount sys i Pth ≤ probCorrectOfTuple sys m Pth`. -/
theorem probCorrectLowerBoundOfCount_le_probCorrectOfTuple_of_L_eq_one
    (sys : LoRaSystem) (hL : sys.L = 1) {Pth : ℝ} (hPth : 0 ≤ Pth)
    (m : Fin sys.Nu → Fin sys.M) :
    probCorrectLowerBoundOfCount sys #(Finset.univ.image m) Pth ≤ probCorrectOfTuple sys m Pth := by
  rw [probCorrectLowerBoundOfCount_def, probCorrectOfTuple_def]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (inactiveBinBelowProb_nonneg sys Pth) _)
  let l0 : Fin sys.L := ⟨0, sys.hL⟩
  have hunivL : (Finset.univ : Finset (Fin sys.L)) = {l0} := by
    ext l
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff, l0]
    omega
  have hL_cast : (sys.L : ℝ) = 1 := by exact_mod_cast hL
  have hNt_pos : (0 : ℝ) < sys.Nt := Nat.cast_pos.mpr sys.hNt
  have hsingle_exceed : ∀ g : Fin sys.Nu,
      activeBinExceedProb sys g Pth =
        (1 / 2) * TauCeti.Real.erfc
          (((Pth - avgActiveBinMean sys g) / avgActiveBinMean sys g) /
            Real.sqrt (2 / (sys.Nt : ℝ))) := by
    intro g
    rw [activeBinExceedProb_eq_half_erfc, avgActiveBinVar_eq_sq_of_L_eq_one sys hL g, hL_cast]
    have hμ : 0 < avgActiveBinMean sys g := avgActiveBinMean_pos sys g
    congr 2
    have hsq :
        Real.sqrt (2 * (1 : ℝ) * (avgActiveBinMean sys g) ^ 2 / (sys.Nt : ℝ)) =
          avgActiveBinMean sys g * Real.sqrt (2 / (sys.Nt : ℝ)) := by
      have heq :
          2 * (1 : ℝ) * (avgActiveBinMean sys g) ^ 2 / (sys.Nt : ℝ) =
            (avgActiveBinMean sys g) ^ 2 * (2 / (sys.Nt : ℝ)) := by ring
      rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hμ.le]
    simp only [one_mul]
    rw [hsq, div_mul_eq_div_div]
  have htuple_exceed : ∀ k : Fin sys.M,
      activeBinExceedProb_Tuple sys m k Pth =
        (1 / 2) * TauCeti.Real.erfc
          (((Pth - expectedBinPower sys m l0 k) / expectedBinPower sys m l0 k) /
            Real.sqrt (2 / (sys.Nt : ℝ))) := by
    intro k
    have hmean : totalBinPowerMean sys m k = expectedBinPower sys m l0 k := by
      rw [totalBinPowerMean_def, hunivL, Finset.sum_singleton]
    have hvar : totalBinPowerVar sys m k = (expectedBinPower sys m l0 k) ^ 2 / (sys.Nt : ℝ) := by
      rw [totalBinPowerVar_def, hunivL, Finset.sum_singleton]
    have hρ : 0 < expectedBinPower sys m l0 k := expectedBinPower_pos sys m l0 k
    have hsq :
        Real.sqrt (2 * ((expectedBinPower sys m l0 k) ^ 2 / (sys.Nt : ℝ))) =
          expectedBinPower sys m l0 k * Real.sqrt (2 / (sys.Nt : ℝ)) := by
      have heq :
          2 * ((expectedBinPower sys m l0 k) ^ 2 / (sys.Nt : ℝ)) =
            (expectedBinPower sys m l0 k) ^ 2 * (2 / (sys.Nt : ℝ)) := by ring
      rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hρ.le]
    rw [activeBinExceedProb_Tuple_def, hmean, hvar, hsq, div_mul_eq_div_div, TauCeti.Real.erfc_def]
    ring
  have hmono_exceed_of_mean : ∀ {g : Fin sys.Nu} {k : Fin sys.M},
      avgActiveBinMean sys g ≤ expectedBinPower sys m l0 k →
      activeBinExceedProb sys g Pth ≤ activeBinExceedProb_Tuple sys m k Pth := by
    intro g k hle
    rw [hsingle_exceed g, htuple_exceed k]
    have hdiv := div_sub_self_anti hPth (avgActiveBinMean_pos sys g) hle
    have hsqrt_pos : 0 < Real.sqrt (2 / (sys.Nt : ℝ)) :=
      Real.sqrt_pos.mpr (div_pos zero_lt_two hNt_pos)
    have harg := div_le_div_of_nonneg_right hdiv hsqrt_pos.le
    have herfc := TauCeti.Real.strictAnti_erfc.antitone harg
    linarith
  have hmono_order : Monotone fun j : Fin sys.Nu ↦
      activeBinExceedProb sys (activeBinOrder sys j) Pth := by
    intro j₁ j₂ hj
    have hle : avgActiveBinMean sys (activeBinOrder sys j₁) ≤
        avgActiveBinMean sys (activeBinOrder sys j₂) :=
      activeBinOrder_monotone sys hj
    change activeBinExceedProb sys (activeBinOrder sys j₁) Pth ≤
      activeBinExceedProb sys (activeBinOrder sys j₂) Pth
    rw [hsingle_exceed, hsingle_exceed]
    have hdiv := div_sub_self_anti hPth (avgActiveBinMean_pos sys _) hle
    have hsqrt_pos : 0 < Real.sqrt (2 / (sys.Nt : ℝ)) :=
      Real.sqrt_pos.mpr (div_pos zero_lt_two hNt_pos)
    have harg := div_le_div_of_nonneg_right hdiv hsqrt_pos.le
    have herfc := TauCeti.Real.strictAnti_erfc.antitone harg
    linarith
  have hchoose : ∀ k ∈ Finset.univ.image m, ∃ g : Fin sys.Nu, m g = k := by
    intro k hk
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hk
    exact ⟨g, rfl⟩
  let rep : (k : {k // k ∈ Finset.univ.image m}) → Fin sys.Nu :=
    fun k ↦ Classical.choose (hchoose k.1 k.2)
  have hrep : ∀ k : {k // k ∈ Finset.univ.image m}, m (rep k) = k.1 :=
    fun k ↦ Classical.choose_spec (hchoose k.1 k.2)
  have hrep_inj : Function.Injective rep := by
    intro k₁ k₂ h
    exact Subtype.ext (by rw [← hrep k₁, ← hrep k₂, h])
  let T_users : Finset (Fin sys.Nu) := (Finset.univ.image m).attach.image rep
  let T_idx : Finset (Fin sys.Nu) := T_users.image (activeBinOrder sys).symm
  have hcard_T : #T_idx = #(Finset.univ.image m) := by
    dsimp [T_idx, T_users]
    rw [Finset.card_image_of_injective _ (activeBinOrder sys).symm.injective,
      Finset.card_image_of_injective _ hrep_inj, Finset.card_attach]
  calc
    (∏ g ∈ lowestMeanSet sys #(Finset.univ.image m), activeBinExceedProb sys g Pth)
      = ∏ j ∈ Finset.univ.filter (fun j : Fin sys.Nu ↦ (j : ℕ) < #T_idx),
          activeBinExceedProb sys (activeBinOrder sys j) Pth := by
        rw [lowestMeanSet_def, hcard_T,
          Finset.prod_image fun _ _ _ _ h ↦ (activeBinOrder sys).injective h]
    _ ≤ ∏ j ∈ T_idx, activeBinExceedProb sys (activeBinOrder sys j) Pth :=
        prod_ge_prod_filter_lt_of_monotone
          (fun j ↦ (activeBinExceedProb_pos sys _ Pth).le) hmono_order T_idx
    _ = ∏ g ∈ T_users, activeBinExceedProb sys g Pth := by
        dsimp [T_idx]
        rw [Finset.prod_image fun _ _ _ _ h ↦ (activeBinOrder sys).symm.injective h]
        refine Finset.prod_congr rfl fun g _ ↦ ?_
        simp
    _ = ∏ k ∈ (Finset.univ.image m).attach, activeBinExceedProb sys (rep k) Pth := by
        dsimp [T_users]
        exact Finset.prod_image fun _ _ _ _ h ↦ hrep_inj h
    _ ≤ ∏ k ∈ (Finset.univ.image m).attach, activeBinExceedProb_Tuple sys m k.1 Pth := by
        refine Finset.prod_le_prod₀ (fun k _ ↦ (activeBinExceedProb_pos sys _ Pth).le) fun k _ ↦ ?_
        apply hmono_exceed_of_mean
        have hmean_g : avgActiveBinMean sys (rep k) = singleEdBinPower sys (rep k) l0 := by
          rw [avgActiveBinMean_def, hunivL, Finset.sum_singleton, hL_cast]
          norm_num
        rw [hmean_g, singleEdBinPower_def, expectedBinPower_def]
        have hmem_act : rep k ∈ activeUsers m k.1 := by
          rw [mem_activeUsers]
          exact hrep k
        have hle_sum :
            sys.β (rep k) l0 * sys.p (rep k) ≤
              ∑ g ∈ activeUsers m k.1, sys.β g l0 * sys.p g :=
          Finset.single_le_sum (fun g _ ↦ mul_nonneg (sys.hβ g l0).le (sys.hp g)) hmem_act
        have hM0 : (0 : ℝ) ≤ sys.M := Nat.cast_nonneg _
        nlinarith
    _ = ∏ k ∈ Finset.univ.image m, activeBinExceedProb_Tuple sys m k Pth :=
        Finset.prod_attach (Finset.univ.image m) fun k ↦ activeBinExceedProb_Tuple sys m k Pth

/-- Single-gateway (`L = 1`, `0 ≤ P_th`) conditional lower bound: for `1 ≤ i ≤ N_u` and `i ≤ M`,
`probCorrectLowerBoundOfCount sys i Pth ≤ probCorrectOfCount sys i Pth`. -/
theorem probCorrectLowerBoundOfCount_le_probCorrectOfCount_of_L_eq_one
    (sys : LoRaSystem) (hL : sys.L = 1) {Pth : ℝ} (hPth : 0 ≤ Pth)
    {i : ℕ} (hi1 : 1 ≤ i) (hiNu : i ≤ sys.Nu) (hiM : i ≤ sys.M) :
    probCorrectLowerBoundOfCount sys i Pth ≤ probCorrectOfCount sys i Pth := by
  rw [probCorrectOfCount_def]
  dsimp only
  let S := Finset.univ.filter fun m : Fin sys.Nu → Fin sys.M ↦ #(Finset.univ.image m) = i
  have hcard_pos : 0 < #S := by
    have hcard_eq : #S =
        Fintype.card {g : Fin sys.Nu → Fin i // Function.Surjective g} * Nat.choose sys.M i :=
      card_tuples_with_image_card sys.Nu sys.M i
    rw [hcard_eq, ← surjTupleCount_eq_card_surjective]
    exact Nat.mul_pos (surjTupleCount_pos hi1 hiNu) (Nat.choose_pos hiM)
  have hne : #S ≠ 0 := hcard_pos.ne'
  simp only [S, hne, ↓reduceIte]
  have hcard_real : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr hcard_pos
  rw [le_div_iff₀ hcard_real]
  calc
    probCorrectLowerBoundOfCount sys i Pth * (#S : ℝ)
      = ∑ _ ∈ S, probCorrectLowerBoundOfCount sys i Pth := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ m ∈ S, probCorrectOfTuple sys m Pth := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have himg : #(Finset.univ.image m) = i := (Finset.mem_filter.mp hm).2
        rw [← himg]
        exact probCorrectLowerBoundOfCount_le_probCorrectOfTuple_of_L_eq_one sys hL hPth m

/-- Single-gateway (`L = 1`, `0 ≤ P_th`, `N_u ≤ M`) total lower bound:
`probCorrectLowerBound sys Pth ≤ probCorrect sys Pth`. -/
theorem probCorrectLowerBound_le_probCorrect_of_L_eq_one
    (sys : LoRaSystem) (hL : sys.L = 1) (hNuM : sys.Nu ≤ sys.M) {Pth : ℝ} (hPth : 0 ≤ Pth) :
    probCorrectLowerBound sys Pth ≤ probCorrect sys Pth := by
  rw [probCorrectLowerBound_def, probCorrect_def]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i hi ↦ ?_)
  obtain ⟨hi1, hiNu⟩ := Finset.mem_Ico.mp hi
  exact mul_le_mul_of_nonneg_right
    (probCorrectLowerBoundOfCount_le_probCorrectOfCount_of_L_eq_one sys hL hPth hi1 hiNu.le
      (le_trans hiNu.le hNuM))
    (activeChirpCountProb_nonneg _ _ _)

/-! ### Stage 2: Reduced Search Space and Maximum-Likelihood Equivalence -/

/-- Reduced candidate set `𝒮_d = {m : Fin N_u → Fin M | ∀ g, m g ∈ 𝒮_+}` of `N_u`-tuples built
from the Stage 1 identified active bins `𝒮_+`. -/
def stage2Candidates {Nu M : ℕ} (Splus : Finset (Fin M)) : Finset (Fin Nu → Fin M) :=
  Finset.univ.filter fun m ↦ ∀ g, m g ∈ Splus

/-- Unfolding lemma for `stage2Candidates`. -/
lemma stage2Candidates_def {Nu M : ℕ} (Splus : Finset (Fin M)) :
    stage2Candidates Splus = Finset.univ.filter fun m : Fin Nu → Fin M ↦ ∀ g, m g ∈ Splus := by
  unfold stage2Candidates
  rfl

/-- Membership characterization for `stage2Candidates`. -/
@[simp]
lemma mem_stage2Candidates {Nu M : ℕ} (Splus : Finset (Fin M)) (m : Fin Nu → Fin M) :
    m ∈ stage2Candidates Splus ↔ ∀ g, m g ∈ Splus := by
  rw [stage2Candidates_def]
  simp

/-- Search space reduction `#𝒮_d = (#𝒮_+)^{N_u}`. -/
theorem card_stage2Candidates {Nu M : ℕ} (Splus : Finset (Fin M)) :
    #(stage2Candidates (Nu := Nu) Splus) = (#Splus) ^ Nu := by
  let φ : {m : Fin Nu → Fin M // ∀ g, m g ∈ Splus} ≃ (Fin Nu → Splus) :=
    { toFun := fun m g ↦ ⟨m.1 g, m.2 g⟩
      invFun := fun f ↦ ⟨fun g ↦ (f g : Fin M), fun g ↦ (f g).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [stage2Candidates_def, ← Fintype.card_subtype, Fintype.card_congr φ, Fintype.card_fun,
    Fintype.card_coe, Fintype.card_fin]

/-- Single-gateway, single-bin non-coherent log-likelihood term
`ln(r_{ℓ,k}^{N_t - 1} / ρ_{ℓ,k}^{N_t}) - r_{ℓ,k} / ρ_{ℓ,k}`. -/
noncomputable def binLogLikTerm (Nt : ℕ) (r ρ : ℝ) : ℝ :=
  Real.log (r ^ (Nt - 1) / ρ ^ Nt) - r / ρ

/-- Unfolding lemma for `binLogLikTerm`. -/
lemma binLogLikTerm_def (Nt : ℕ) (r ρ : ℝ) :
    binLogLikTerm Nt r ρ = Real.log (r ^ (Nt - 1) / ρ ^ Nt) - r / ρ := by
  unfold binLogLikTerm
  rfl

/-- Full-spectrum Stage 2 log-likelihood objective summed over all `M` frequency bins. -/
noncomputable def fullStage2Metric (sys : LoRaSystem)
    (r : Fin sys.L → Fin sys.M → ℝ) (m : Fin sys.Nu → Fin sys.M) : ℝ :=
  ∑ l : Fin sys.L, ∑ k : Fin sys.M, binLogLikTerm sys.Nt (r l k) (expectedBinPower sys m l k)

/-- Unfolding lemma for `fullStage2Metric`. -/
lemma fullStage2Metric_def (sys : LoRaSystem)
    (r : Fin sys.L → Fin sys.M → ℝ) (m : Fin sys.Nu → Fin sys.M) :
    fullStage2Metric sys r m =
      ∑ l : Fin sys.L, ∑ k : Fin sys.M,
        binLogLikTerm sys.Nt (r l k) (expectedBinPower sys m l k) := by
  unfold fullStage2Metric
  rfl

/-- Active-bin Stage 2 log-likelihood objective summed only over `k ∈ 𝒮_+`. -/
noncomputable def activeStage2Metric (sys : LoRaSystem)
    (r : Fin sys.L → Fin sys.M → ℝ) (Splus : Finset (Fin sys.M))
    (m : Fin sys.Nu → Fin sys.M) : ℝ :=
  ∑ l : Fin sys.L, ∑ k ∈ Splus, binLogLikTerm sys.Nt (r l k) (expectedBinPower sys m l k)

/-- Unfolding lemma for `activeStage2Metric`. -/
lemma activeStage2Metric_def (sys : LoRaSystem)
    (r : Fin sys.L → Fin sys.M → ℝ) (Splus : Finset (Fin sys.M))
    (m : Fin sys.Nu → Fin sys.M) :
    activeStage2Metric sys r Splus m =
      ∑ l : Fin sys.L, ∑ k ∈ Splus,
        binLogLikTerm sys.Nt (r l k) (expectedBinPower sys m l k) := by
  unfold activeStage2Metric
  rfl

/-- For any candidate tuple `m ∈ 𝒮_d` and any bin `k ∉ 𝒮_+`, no end device transmits on bin `k`
(`𝒰_k = ∅`). -/
theorem activeUsers_eq_empty_of_mem_stage2Candidates {Nu M : ℕ}
    {Splus : Finset (Fin M)} {m : Fin Nu → Fin M} (hm : m ∈ stage2Candidates Splus)
    {k : Fin M} (hk : k ∉ Splus) :
    activeUsers m k = ∅ := by
  ext g
  simp only [mem_activeUsers, Finset.notMem_empty, iff_false]
  rintro rfl
  exact hk ((mem_stage2Candidates Splus m).mp hm g)

/-- Exact inactive-bin contribution `fullStage2Metric - activeStage2Metric` for any candidate
`m ∈ 𝒮_d`. -/
theorem fullStage2Metric_sub_activeStage2Metric_eq (sys : LoRaSystem)
    (r : Fin sys.L → Fin sys.M → ℝ) {Splus : Finset (Fin sys.M)}
    {m : Fin sys.Nu → Fin sys.M} (hm : m ∈ stage2Candidates Splus) :
    fullStage2Metric sys r m - activeStage2Metric sys r Splus m =
      ∑ l : Fin sys.L, ∑ k ∈ Finset.univ \ Splus, binLogLikTerm sys.Nt (r l k) sys.σSq := by
  rw [fullStage2Metric_def, activeStage2Metric_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_sdiff_eq_sub (Finset.subset_univ Splus)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_not : k ∉ Splus := (Finset.mem_sdiff.mp hk).2
  rw [expectedBinPower_of_activeUsers_eq_empty sys m l k
    (activeUsers_eq_empty_of_mem_stage2Candidates hm hk_not)]

/-- For all `m_1, m_2 ∈ 𝒮_d`, the difference between the full-spectrum and active-bin Stage 2
metrics is identical. -/
theorem fullStage2Metric_sub_activeStage2Metric_const (sys : LoRaSystem)
    (r : Fin sys.L → Fin sys.M → ℝ) {Splus : Finset (Fin sys.M)}
    {m₁ m₂ : Fin sys.Nu → Fin sys.M}
    (hm₁ : m₁ ∈ stage2Candidates Splus) (hm₂ : m₂ ∈ stage2Candidates Splus) :
    fullStage2Metric sys r m₁ - activeStage2Metric sys r Splus m₁ =
      fullStage2Metric sys r m₂ - activeStage2Metric sys r Splus m₂ := by
  rw [fullStage2Metric_sub_activeStage2Metric_eq sys r hm₁,
    fullStage2Metric_sub_activeStage2Metric_eq sys r hm₂]

/-- Equivalence between maximizing `fullStage2Metric` over `𝒮_d` and maximizing
`activeStage2Metric` over `𝒮_d`. -/
theorem isStage2Maximizer_iff (sys : LoRaSystem) (r : Fin sys.L → Fin sys.M → ℝ)
    {Splus : Finset (Fin sys.M)} {m : Fin sys.Nu → Fin sys.M}
    (hm : m ∈ stage2Candidates Splus) :
    (∀ m' ∈ stage2Candidates Splus, fullStage2Metric sys r m' ≤ fullStage2Metric sys r m) ↔
      (∀ m' ∈ stage2Candidates Splus,
        activeStage2Metric sys r Splus m' ≤ activeStage2Metric sys r Splus m) := by
  constructor
  · intro hfull m' hm'
    have hconst := fullStage2Metric_sub_activeStage2Metric_const sys r hm' hm
    have hle := hfull m' hm'
    linarith
  · intro hact m' hm'
    have hconst := fullStage2Metric_sub_activeStage2Metric_const sys r hm' hm
    have hle := hact m' hm'
    linarith

end Papers.arxiv_2111_10022
