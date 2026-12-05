module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. D. Davis, "Benchmarks for quantum
   computers from Shor's algorithm", arXiv:2111.13856, https://arxiv.org/abs/2111.13856.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_13856.PeriodFinding

/-!
# General-Increment Period-Finding Success Probability (`arXiv:2111.13856`, §2.2–§2.3 & `eq:ro1`)

This module formalizes the useful-outcome sets (`eq:usefulx`), their exact counts, the
quantum measurement identity via `Cslib.Quantum.measureProb`, the unified exact success
probability formula `P_tot^(𝔮)` (`eq:Ptotqneg`, `eq:singlesum`, `eq:coefficientsum`,
`eq:genresult`), and the exact power-of-two evaluation `P_tot^(𝔮) = 1 - 1 / r` (`eq:ro1`)
from E. D. Davis, *Benchmarks for quantum computers from Shor's algorithm* (`arXiv:2111.13856`).

## Main definitions

- `Papers.arxiv_2111_13856.usefulOutcomesFor`: integer outcomes satisfying `eq:usefulx` for a
  given harmonic index `j`.
- `Papers.arxiv_2111_13856.usefulOutcomesZMod`: the corresponding measurement event in
  `ZMod (2 ^ m)`.
- `Papers.arxiv_2111_13856.totalSuccessProb`: total success probability `P_tot^(𝔮)`.
- `Papers.arxiv_2111_13856.endpointCorrection`: endpoint correction `ε_k(𝔮)`.

## Main results

- `Papers.arxiv_2111_13856.measureProb_qftPeriodState_usefulOutcomes`: the quantum QFT
  measurement probability on `usefulOutcomesZMod` equals `totalSuccessProb`.
- `Papers.arxiv_2111_13856.card_usefulOutcomesFor_of_pos`: exact solution counts `2^𝔮 - 1`
  (when `r_o ∣ j`) and `2^𝔮` (when `¬ r_o ∣ j`) for `𝔮 ≥ 1` (`main.tex:264-266`).
- `Papers.arxiv_2111_13856.totalSuccessProb_eq_genresult`: unified exact formula (`eq:genresult`)
  covering `𝔮 < 0`, `𝔮 = 0`, and `𝔮 > 0`.
- `Papers.arxiv_2111_13856.totalSuccessProb_eq_one_sub_inv_of_oddPart_eq_one`: exact reduction
  `P_tot^(𝔮) = 1 - 1 / r` when `r` is a power of two (`eq:ro1`).
-/

public section

namespace Papers.arxiv_2111_13856

open Real Finset Cslib.Quantum

/-- The finite set of useful integer outcomes `x` satisfying `|x - j * 2^m / r| < 2^(q - 1)`
for a given `j` (`eq:usefulx`, `main.tex:262`). -/
noncomputable def usefulOutcomesFor (m r : ℕ) (q : ℤ) (j : ℕ) : Finset ℤ :=
  (Finset.Icc (nearestFreq m r j - 2 ^ (q - 1).toNat - 1)
      (nearestFreq m r j + 2 ^ (q - 1).toNat + 1)).filter
    fun x ↦ |(x : ℝ) - (j : ℝ) * ((2 : ℝ) ^ m / (r : ℝ))| < (2 : ℝ) ^ (q - 1)

/-- Membership criterion for `usefulOutcomesFor` (`eq:usefulx`, `main.tex:262`). -/
theorem mem_usefulOutcomesFor {m r : ℕ} (hr : 0 < r) (hm : r < 2 ^ m) (q : ℤ) (j : ℕ) (x : ℤ) :
    x ∈ usefulOutcomesFor m r q j ↔
      |(x : ℝ) - (j : ℝ) * ((2 : ℝ) ^ m / (r : ℝ))| < (2 : ℝ) ^ (q - 1) := by
  unfold usefulOutcomesFor
  rw [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun h ↦ h.2, fun hx ↦ ⟨?_, hx⟩⟩
  have hxj := abs_nearestFreq_sub_lt_half hr hm j
  have hpow : (2 : ℝ) ^ (q - 1) ≤ (2 : ℝ) ^ (q - 1).toNat := by
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ (by norm_num) (Int.self_le_toNat _)
  rw [abs_lt] at hx hxj
  have hhi : x ≤ nearestFreq m r j + (2 : ℤ) ^ (q - 1).toNat + 1 := by
    have : (x : ℝ) < ((nearestFreq m r j + (2 : ℤ) ^ (q - 1).toNat + 1 : ℤ) : ℝ) := by
      push_cast; linarith
    exact le_of_lt (by exact_mod_cast this)
  have hlo : nearestFreq m r j - (2 : ℤ) ^ (q - 1).toNat - 1 ≤ x := by
    have : ((nearestFreq m r j - (2 : ℤ) ^ (q - 1).toNat - 1 : ℤ) : ℝ) < (x : ℝ) := by
      push_cast; linarith
    exact le_of_lt (by exact_mod_cast this)
  exact ⟨hlo, hhi⟩

/-- The set of useful measurement outcomes in `ZMod (2 ^ m)` (`eq:usefulx`). -/
noncomputable def usefulOutcomesZMod (m r : ℕ) (q : ℤ) : Finset (ZMod (2 ^ m)) :=
  ((Finset.Ico 1 r).biUnion (usefulOutcomesFor m r q)).image (fun x : ℤ ↦ (x : ZMod (2 ^ m)))

/-- Total success probability `P_tot^(𝔮)` obtained by summing `P(x | k)` over all useful
outcomes `x` for `j ∈ {1, …, r - 1}` (`eq:Ptotal`, `eq:usefulx`). -/
noncomputable def totalSuccessProb (m r k : ℕ) (q : ℤ) : ℝ :=
  ∑ j ∈ Finset.Ico 1 r, ∑ x ∈ usefulOutcomesFor m r q j, condMeasureProb m r k (x : ℝ)

/-- Endpoint correction `ε_k(𝔮) = H(𝔮) [S_k(2^(𝔮-1)) + S_k(-2^(𝔮-1))]` (`main.tex:366, 392`),
taking `H(𝔮) = 1` for `𝔮 > 0` and `0` for `𝔮 ≤ 0`. -/
noncomputable def endpointCorrection (m r k : ℕ) (q : ℤ) : ℝ :=
  if 0 < q then
    structureFactor m r k ((2 : ℝ) ^ (q - 1)) + structureFactor m r k (-((2 : ℝ) ^ (q - 1)))
  else 0

/-- Explicit formula for `endpointCorrection` (`main.tex:366, 392`). -/
theorem endpointCorrection_eq (m r k : ℕ) (q : ℤ) :
    endpointCorrection m r k q =
      if 0 < q then
        structureFactor m r k ((2 : ℝ) ^ (q - 1)) + structureFactor m r k (-((2 : ℝ) ^ (q - 1)))
      else 0 := by
  rfl

/-- For `m = minRegisterSize r q` and `q ≥ minIncrement r`, every useful outcome `x` lies in
`(0, 2^m)`, and the sets `usefulOutcomesFor m r q j` for distinct `j ∈ {1, …, r - 1}` are
pairwise disjoint, so `Cslib.Quantum.measureProb` on `usefulOutcomesZMod` equals
`totalSuccessProb`. -/
theorem measureProb_qftPeriodState_usefulOutcomes {r k : ℕ} (hr : 2 ≤ r) (hk : k < r)
    {q : ℤ} (hq : minIncrement r ≤ q) :
    Cslib.Quantum.measureProb (qftPeriodState (minRegisterSize r q) r k)
        (usefulOutcomesZMod (minRegisterSize r q) r q) =
      totalSuccessProb (minRegisterSize r q) r k q := by
  set m := minRegisterSize r q with hm_def
  have h2r : 2 * r ≤ 2 ^ m := (two_mul_le_pow_minRegisterSize_iff hr q).mpr hq
  have hr_pos : 0 < r := by omega
  have hr_lt : r < 2 ^ m := by omega
  have hk_lt : k < 2 ^ m := by omega
  have hmq : (2 : ℝ) ^ q * (r : ℝ) ^ 2 < (2 : ℝ) ^ m := zpow_mul_sq_lt_pow_minRegisterSize r q
  have hr_rpos : (0 : ℝ) < r := by positivity
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  have hspacing : (2 : ℝ) ^ q < (2 : ℝ) ^ m / (r : ℝ) := by
    rw [lt_div_iff₀ hr_rpos]
    calc
      (2 : ℝ) ^ q * (r : ℝ) ≤ (2 : ℝ) ^ q * (r : ℝ) ^ 2 := by
        have h1 : (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ < (2 : ℝ) ^ m := hmq
  have hhalf : (2 : ℝ) ^ (q - 1) = (2 : ℝ) ^ q / 2 := by
    rw [zpow_sub_one₀ (by norm_num)]; ring
  have hbounds : ∀ j ∈ Finset.Ico 1 r, ∀ x ∈ usefulOutcomesFor m r q j,
      0 ≤ x ∧ x < ((2 ^ m : ℕ) : ℤ) := by
    intro j hj x hx
    rw [Finset.mem_Ico] at hj
    rw [mem_usefulOutcomesFor hr_pos hr_lt] at hx
    rw [abs_lt] at hx
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
    have hj2 : (j : ℝ) ≤ (r : ℝ) - 1 := by
      have : j + 1 ≤ r := hj.2
      have : (j : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast this
      linarith
    have hlow : (0 : ℝ) < (x : ℝ) := by
      have h1 : (2 : ℝ) ^ m / (r : ℝ) ≤ (j : ℝ) * ((2 : ℝ) ^ m / (r : ℝ)) :=
        le_mul_of_one_le_left (by positivity) hj1
      linarith
    have hhi : (x : ℝ) < (((2 ^ m : ℕ) : ℤ) : ℝ) := by
      have h1 : (j : ℝ) * ((2 : ℝ) ^ m / (r : ℝ)) ≤ ((r : ℝ) - 1) * ((2 : ℝ) ^ m / (r : ℝ)) :=
        mul_le_mul_of_nonneg_right hj2 (by positivity)
      have h2 : ((r : ℝ) - 1) * ((2 : ℝ) ^ m / (r : ℝ)) = (2 : ℝ) ^ m - (2 : ℝ) ^ m / (r : ℝ) := by
        field_simp [hr_rpos.ne']
      push_cast
      linarith
    exact ⟨le_of_lt (by exact_mod_cast hlow), by exact_mod_cast hhi⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Ico 1 r : Set ℕ) (usefulOutcomesFor m r q) := by
    intro j₁ hj₁ j₂ hj₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [mem_usefulOutcomesFor hr_pos hr_lt] at hx₁ hx₂
    have hdiff : |(j₁ : ℝ) - (j₂ : ℝ)| * ((2 : ℝ) ^ m / (r : ℝ)) < (2 : ℝ) ^ q := by
      have heq : ((j₁ : ℝ) - (j₂ : ℝ)) * ((2 : ℝ) ^ m / (r : ℝ)) =
          ((x : ℝ) - (j₂ : ℝ) * ((2 : ℝ) ^ m / (r : ℝ))) -
            ((x : ℝ) - (j₁ : ℝ) * ((2 : ℝ) ^ m / (r : ℝ))) := by ring
      have habs : |((j₁ : ℝ) - (j₂ : ℝ)) * ((2 : ℝ) ^ m / (r : ℝ))| =
          |(j₁ : ℝ) - (j₂ : ℝ)| * ((2 : ℝ) ^ m / (r : ℝ)) := by
        rw [abs_mul, abs_of_pos (div_pos (by positivity) hr_rpos : (0 : ℝ) < (2 : ℝ) ^ m / (r : ℝ))]
      rw [← habs, heq]
      have htri := abs_sub ((x : ℝ) - (j₂ : ℝ) * ((2 : ℝ) ^ m / (r : ℝ)))
        ((x : ℝ) - (j₁ : ℝ) * ((2 : ℝ) ^ m / (r : ℝ)))
      linarith
    have hge1 : (1 : ℝ) ≤ |(j₁ : ℝ) - (j₂ : ℝ)| := by
      have hZ : (1 : ℤ) ≤ |(j₁ : ℤ) - (j₂ : ℤ)| := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [abs_of_neg (by omega)]; omega
        · rw [abs_of_pos (by omega)]; omega
      exact_mod_cast hZ
    have hge : (2 : ℝ) ^ m / (r : ℝ) ≤ |(j₁ : ℝ) - (j₂ : ℝ)| * ((2 : ℝ) ^ m / (r : ℝ)) :=
      le_mul_of_one_le_left (by positivity) hge1
    linarith
  have hinj : Set.InjOn (fun x : ℤ ↦ (x : ZMod (2 ^ m)))
      ((Finset.Ico 1 r).biUnion (usefulOutcomesFor m r q) : Set ℤ) := by
    intro x₁ hx₁ x₂ hx₂ heq
    rw [Finset.mem_coe, Finset.mem_biUnion] at hx₁ hx₂
    rcases hx₁ with ⟨j₁, hj₁, hxj₁⟩
    rcases hx₂ with ⟨j₂, hj₂, hxj₂⟩
    have hb₁ := hbounds j₁ hj₁ x₁ hxj₁
    have hb₂ := hbounds j₂ hj₂ x₂ hxj₂
    have hv := congrArg ZMod.val heq
    have h1lt : x₁.toNat < 2 ^ m := by omega
    have h2lt : x₂.toNat < 2 ^ m := by omega
    have h1 : (x₁ : ZMod (2 ^ m)).val = x₁.toNat := by
      have hnat : x₁ = (x₁.toNat : ℤ) := (Int.toNat_of_nonneg hb₁.1).symm
      conv_lhs => rw [hnat]
      rw [Int.cast_natCast, ZMod.val_natCast_of_lt h1lt]
    have h2 : (x₂ : ZMod (2 ^ m)).val = x₂.toNat := by
      have hnat : x₂ = (x₂.toNat : ℤ) := (Int.toNat_of_nonneg hb₂.1).symm
      conv_lhs => rw [hnat]
      rw [Int.cast_natCast, ZMod.val_natCast_of_lt h2lt]
    dsimp only at hv
    rw [h1, h2] at hv
    omega
  have hmp : ∀ S : Finset (ZMod (2 ^ m)),
      Cslib.Quantum.measureProb (qftPeriodState m r k) S =
        ∑ y ∈ S, Cslib.Quantum.measureProb (qftPeriodState m r k) {y} := by
    intro S
    unfold Cslib.Quantum.measureProb
    simp only [Finset.sum_singleton]
  rw [hmp, usefulOutcomesZMod, Finset.sum_image hinj, Finset.sum_biUnion hdisj]
  unfold totalSuccessProb
  refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun x hx ↦ ?_
  rw [measureProb_qftPeriodState_singleton hr_pos hk_lt]
  have hb := hbounds j hj x hx
  have hlt_nat : x.toNat < 2 ^ m := by omega
  have hval : ((x : ZMod (2 ^ m)).val : ℝ) = (x : ℝ) := by
    have hx_nat : x = (x.toNat : ℤ) := (Int.toNat_of_nonneg hb.1).symm
    have hv : (x : ZMod (2 ^ m)).val = x.toNat := by
      conv_lhs => rw [hx_nat]
      rw [Int.cast_natCast, ZMod.val_natCast_of_lt hlt_nat]
    rw [hv]
    exact_mod_cast hx_nat.symm
  rw [hval]

/-- Helper characterization of `|κ + Δ| < a` for `a ≥ 1` and `|Δ| < 1 / 2` (`eq:kappa0`,
`eq:kappanonzero`, `main.tex:336-350`). -/
private theorem abs_add_lt_nat_iff_mem_Icc {a : ℕ} (ha : 1 ≤ a) {Δ : ℝ} (hΔ : |Δ| < 1 / 2)
    (κ : ℤ) :
    |(κ : ℝ) + Δ| < (a : ℝ) ↔
      κ ∈ if Δ = 0 then Finset.Icc (-((a - 1 : ℕ) : ℤ)) ((a - 1 : ℕ) : ℤ)
          else if Δ < 0 then Finset.Icc (-((a - 1 : ℕ) : ℤ)) (a : ℤ)
          else Finset.Icc (-(a : ℤ)) ((a - 1 : ℕ) : ℤ) := by
  rw [abs_lt] at hΔ ⊢
  have ha1 : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by omega
  have ha1R : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by exact_mod_cast ha1
  split_ifs with h0 hneg
  · rw [Finset.mem_Icc, h0, add_zero, ha1]
    constructor
    · rintro ⟨h1, h2⟩
      have h1Z : -(a : ℤ) < κ := by exact_mod_cast h1
      have h2Z : κ < (a : ℤ) := by exact_mod_cast h2
      omega
    · rintro ⟨h1, h2⟩
      have h1R : -((a : ℝ) - 1) ≤ (κ : ℝ) := by
        have : (-(a : ℤ) + 1 : ℤ) ≤ κ := by omega
        have hR : ((-(a : ℤ) + 1 : ℤ) : ℝ) ≤ (κ : ℝ) := by exact_mod_cast this
        push_cast at hR; linarith
      have h2R : (κ : ℝ) ≤ (a : ℝ) - 1 := by
        have hR : (κ : ℝ) ≤ (((a : ℤ) - 1 : ℤ) : ℝ) := by exact_mod_cast h2
        push_cast at hR; linarith
      constructor <;> linarith
  · rw [Finset.mem_Icc, ha1]
    constructor
    · rintro ⟨h1, h2⟩
      have h1Z : -(a : ℤ) < κ := by
        have : (-(a : ℤ) : ℝ) < (κ : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have h2Z : κ < (a : ℤ) + 1 := by
        have : (κ : ℝ) < (((a : ℤ) + 1 : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      omega
    · rintro ⟨h1, h2⟩
      have h1R : -((a : ℝ) - 1) ≤ (κ : ℝ) := by
        have : (-(a : ℤ) + 1 : ℤ) ≤ κ := by omega
        have hR : ((-(a : ℤ) + 1 : ℤ) : ℝ) ≤ (κ : ℝ) := by exact_mod_cast this
        push_cast at hR; linarith
      have h2R : (κ : ℝ) ≤ (a : ℝ) := by exact_mod_cast h2
      constructor <;> linarith
  · rw [Finset.mem_Icc, ha1]
    have hpos : 0 < Δ := lt_of_le_of_ne (not_lt.mp hneg) (Ne.symm h0)
    constructor
    · rintro ⟨h1, h2⟩
      have h1Z : -(a : ℤ) - 1 < κ := by
        have : ((-(a : ℤ) - 1 : ℤ) : ℝ) < (κ : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have h2Z : κ < (a : ℤ) := by
        have : (κ : ℝ) < (a : ℝ) := by linarith
        exact_mod_cast this
      omega
    · rintro ⟨h1, h2⟩
      have h1R : -(a : ℝ) ≤ (κ : ℝ) := by exact_mod_cast h1
      have h2R : (κ : ℝ) ≤ (a : ℝ) - 1 := by
        have hR : (κ : ℝ) ≤ (((a : ℤ) - 1 : ℤ) : ℝ) := by exact_mod_cast h2
        push_cast at hR; linarith
      constructor <;> linarith

/-- Exact solution count of `eq:usefulx` for `q ≥ 1` (`main.tex:264-266, 331-350`):
there are `2 ^ q - 1` solutions when `oddPart r ∣ j`, and `2 ^ q` solutions otherwise. -/
theorem card_usefulOutcomesFor_of_pos {m r : ℕ} (hr : 0 < r) (hm : r < 2 ^ m)
    {q : ℤ} (hq : 1 ≤ q) (j : ℕ) :
    (usefulOutcomesFor m r q j).card =
      if oddPart r ∣ j then 2 ^ q.toNat - 1 else 2 ^ q.toNat := by
  set a : ℕ := 2 ^ (q - 1).toNat with ha_def
  have ha_ge1 : 1 ≤ a := Nat.one_le_two_pow
  have h2a : 2 * a = 2 ^ q.toNat := by
    rw [ha_def, ← pow_succ']
    congr 1; omega
  have ha_real : (a : ℝ) = (2 : ℝ) ^ (q - 1) := by
    have h2 : (2 : ℝ) ^ (q - 1) = (2 : ℝ) ^ (q - 1).toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    rw [ha_def, h2]
    norm_cast
  have hΔ := abs_freqOffset_lt_half hr hm j
  let S : Finset ℤ :=
    if freqOffset m r j = 0 then Finset.Icc (-((a - 1 : ℕ) : ℤ)) ((a - 1 : ℕ) : ℤ)
    else if freqOffset m r j < 0 then Finset.Icc (-((a - 1 : ℕ) : ℤ)) (a : ℤ)
    else Finset.Icc (-(a : ℤ)) ((a - 1 : ℕ) : ℤ)
  have hset : usefulOutcomesFor m r q j = S.image (fun κ ↦ nearestFreq m r j + κ) := by
    ext x
    rw [mem_usefulOutcomesFor hr hm, Finset.mem_image]
    have heq : (x : ℝ) - (j : ℝ) * ((2 : ℝ) ^ m / (r : ℝ)) =
        ((x - nearestFreq m r j : ℤ) : ℝ) + freqOffset m r j := by
      rw [freqOffset_eq]; push_cast; ring
    rw [heq, ← ha_real, abs_add_lt_nat_iff_mem_Icc ha_ge1 hΔ]
    constructor
    · intro hx; exact ⟨x - nearestFreq m r j, hx, by omega⟩
    · rintro ⟨κ, hκ, rfl⟩; simpa using hκ
  have hdvd_iff : oddPart r ∣ j ↔ freqOffset m r j = 0 := by
    rw [freqOffset_eq_mod hr hm]
    set nr := padicValNat 2 r
    set rOdd := oddPart r with hrOdd_def
    have hrOdd_pos : 0 < rOdd := oddPart_pos hr
    have hcop : Nat.Coprime (2 ^ (m - nr)) rOdd := by
      rw [hrOdd_def, oddPart_eq]
      exact (Nat.coprime_ordCompl Nat.prime_two hr.ne').pow_left _
    have hmod0 : (2 ^ (m - nr) * j) % rOdd = 0 ↔ rOdd ∣ j := by
      rw [← Nat.dvd_iff_mod_eq_zero, hcop.symm.dvd_mul_left]
    constructor
    · intro hd
      rw [hmod0.mpr hd]
      norm_num
    · intro h0
      rw [← hmod0]
      by_contra hne
      set t := (2 ^ (m - nr) * j) % rOdd
      have ht_pos : 0 < t := Nat.pos_of_ne_zero hne
      have ht_lt : t < rOdd := Nat.mod_lt _ hrOdd_pos
      have hrOdd_R : (0 : ℝ) < (rOdd : ℝ) := by exact_mod_cast hrOdd_pos
      have hdiv_pos : 0 < (t : ℝ) / (rOdd : ℝ) := by positivity
      have hdiv_lt : (t : ℝ) / (rOdd : ℝ) < 1 := (div_lt_one hrOdd_R).mpr (by exact_mod_cast ht_lt)
      have hfl_eq : (⌊(t : ℝ) / (rOdd : ℝ) + 1 / 2⌋ : ℝ) = (t : ℝ) / (rOdd : ℝ) := by linarith
      have hfl_ge0 : (0 : ℤ) ≤ ⌊(t : ℝ) / (rOdd : ℝ) + 1 / 2⌋ :=
        Int.floor_nonneg.mpr (by positivity)
      have hfl_le1 : ⌊(t : ℝ) / (rOdd : ℝ) + 1 / 2⌋ ≤ 1 := by
        have : (t : ℝ) / (rOdd : ℝ) + 1 / 2 < ((2 : ℤ) : ℝ) := by push_cast; linarith
        have := Int.floor_lt.mpr this
        omega
      rcases (show ⌊(t : ℝ) / (rOdd : ℝ) + 1 / 2⌋ = 0 ∨ ⌊(t : ℝ) / (rOdd : ℝ) + 1 / 2⌋ = 1 by
        omega) with hfl0 | hfl1
      · rw [hfl0] at hfl_eq; push_cast at hfl_eq; linarith
      · rw [hfl1] at hfl_eq; push_cast at hfl_eq; linarith
  rw [hset, Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)]
  dsimp only [S]
  by_cases hdvd : oddPart r ∣ j
  · have h0 : freqOffset m r j = 0 := hdvd_iff.mp hdvd
    simp only [hdvd, h0, ↓reduceIte]
    rw [Int.card_Icc]; omega
  · have hne : freqOffset m r j ≠ 0 := mt hdvd_iff.mpr hdvd
    simp only [hdvd, hne, ↓reduceIte]
    split_ifs
    · rw [Int.card_Icc]; omega
    · rw [Int.card_Icc]; omega

/-- Helper bijection collapsing the double sum of Section 2.3 (`eq:singlesum`, `main.tex:352-368`)
for any odd `rOdd`, `a ≥ 1`, and function `F : ℝ → ℝ`. -/
private theorem double_sum_eq_single_sum_sub_endpoints {rOdd a : ℕ} (hodd : Odd rOdd) (ha : 1 ≤ a)
    (F : ℝ → ℝ) :
    ∑ j ∈ absLeastResidues (rOdd : ℝ),
        (∑ κ ∈ (if j = 0 then Finset.Icc (-((a - 1 : ℕ) : ℤ)) ((a - 1 : ℕ) : ℤ)
                else if j < 0 then Finset.Icc (-((a - 1 : ℕ) : ℤ)) (a : ℤ)
                else Finset.Icc (-(a : ℤ)) ((a - 1 : ℕ) : ℤ)),
          F ((κ : ℝ) + (j : ℝ) / (rOdd : ℝ))) =
      (∑ u ∈ Finset.Icc (-((a * rOdd : ℕ) : ℤ)) ((a * rOdd : ℕ) : ℤ),
          F ((u : ℝ) / (rOdd : ℝ))) -
        (F (a : ℝ) + F (-(a : ℝ))) := by
  rcases hodd with ⟨h, rfl⟩
  set rO : ℕ := 2 * h + 1
  have hrO_eq : (rO : ℤ) = 2 * (h : ℤ) + 1 := by simp [rO]
  have hrO_pos : (0 : ℝ) < (rO : ℝ) := by positivity
  have hfl : ⌊(rO : ℝ) / 2⌋₊ = h := by
    rw [Nat.floor_eq_iff (by positivity)]
    constructor <;> (simp only [rO]; push_cast; linarith)
  rw [absLeastResidues_eq, hfl]
  have hstrip :
      (∑ u ∈ Finset.Icc (-((a * rO : ℕ) : ℤ)) ((a * rO : ℕ) : ℤ),
          F ((u : ℝ) / (rO : ℝ))) - (F (a : ℝ) + F (-(a : ℝ))) =
      ∑ u ∈ Finset.Icc (-((a * rO : ℕ) : ℤ) + 1) (((a * rO : ℕ) : ℤ) - 1),
          F ((u : ℝ) / (rO : ℝ)) := by
    have harO : (1 : ℤ) ≤ ((a * rO : ℕ) : ℤ) := by
      have : 1 ≤ a * rO := Nat.mul_pos ha (by omega)
      exact_mod_cast this
    have hsplit :
        Finset.Icc (-((a * rO : ℕ) : ℤ)) ((a * rO : ℕ) : ℤ) =
          insert ((a * rO : ℕ) : ℤ)
            (insert (-((a * rO : ℕ) : ℤ))
              (Finset.Icc (-((a * rO : ℕ) : ℤ) + 1) (((a * rO : ℕ) : ℤ) - 1))) := by
      ext u
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have h1 : (((a * rO : ℕ) : ℤ) : ℝ) / (rO : ℝ) = (a : ℝ) := by
      push_cast; field_simp [hrO_pos.ne']
    have h2 : ((-((a * rO : ℕ) : ℤ) : ℤ) : ℝ) / (rO : ℝ) = -(a : ℝ) := by
      push_cast; field_simp [hrO_pos.ne']
    rw [h1, h2]
    ring
  rw [hstrip]
  rw [← Finset.sum_sigma (Finset.Icc (-(h : ℤ)) (h : ℤ))
    (fun j ↦ if j = 0 then Finset.Icc (-((a - 1 : ℕ) : ℤ)) ((a - 1 : ℕ) : ℤ)
             else if j < 0 then Finset.Icc (-((a - 1 : ℕ) : ℤ)) (a : ℤ)
             else Finset.Icc (-(a : ℤ)) ((a - 1 : ℕ) : ℤ))
    (fun p ↦ F ((p.2 : ℝ) + (p.1 : ℝ) / (rO : ℝ)))]
  refine Finset.sum_bij (fun p _ ↦ p.2 * (rO : ℤ) + p.1) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_sigma, Finset.mem_Icc] at hp
    rw [Finset.mem_Icc]
    rcases hp with ⟨⟨hjlo, hjhi⟩, hκ⟩
    have ha1 : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by omega
    have hprod : ((a * rO : ℕ) : ℤ) = (a : ℤ) * (rO : ℤ) := by push_cast; ring
    rw [hprod]
    split_ifs at hκ with h0 hneg
    · rw [Finset.mem_Icc, ha1] at hκ
      rw [h0]
      constructor <;> nlinarith [hrO_eq]
    · rw [Finset.mem_Icc, ha1] at hκ
      have hp1 : p.1 ≤ -1 := by omega
      constructor <;> nlinarith [hrO_eq]
    · rw [Finset.mem_Icc, ha1] at hκ
      have hp1 : 1 ≤ p.1 := by omega
      constructor <;> nlinarith [hrO_eq]
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_sigma, Finset.mem_Icc] at hp₁ hp₂
    have hk : p₁.2 = p₂.2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hstep : p₁.2 + 1 ≤ p₂.2 := by omega
        nlinarith [hp₁.1.1, hp₁.1.2, hp₂.1.1, hp₂.1.2, hrO_eq]
      · have hstep : p₂.2 + 1 ≤ p₁.2 := by omega
        nlinarith [hp₁.1.1, hp₁.1.2, hp₂.1.1, hp₂.1.2, hrO_eq]
    have hj : p₁.1 = p₂.1 := by nlinarith
    exact Sigma.ext hj (heq_of_eq hk)
  · intro u hu
    rw [Finset.mem_Icc] at hu
    set κ : ℤ := (u + (h : ℤ)) / (rO : ℤ)
    set j : ℤ := u - κ * (rO : ℤ)
    have hrO_Z : (0 : ℤ) < (rO : ℤ) := by omega
    have hmod := Int.emod_nonneg (u + (h : ℤ)) hrO_Z.ne'
    have hmod_lt := Int.emod_lt_of_pos (u + (h : ℤ)) hrO_Z
    have hdiv := Int.mul_ediv_add_emod (u + (h : ℤ)) (rO : ℤ)
    have hj_eq : j = (u + (h : ℤ)) % (rO : ℤ) - (h : ℤ) := by linarith
    have hj_bounds : -(h : ℤ) ≤ j ∧ j ≤ (h : ℤ) := by omega
    have hκ_mem : κ ∈ (if j = 0 then Finset.Icc (-((a - 1 : ℕ) : ℤ)) ((a - 1 : ℕ) : ℤ)
        else if j < 0 then Finset.Icc (-((a - 1 : ℕ) : ℤ)) (a : ℤ)
        else Finset.Icc (-(a : ℤ)) ((a - 1 : ℕ) : ℤ)) := by
      have ha1 : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by omega
      have hprod : ((a * rO : ℕ) : ℤ) = (a : ℤ) * (rO : ℤ) := by push_cast; ring
      rw [hprod] at hu
      split_ifs with hj0 hjneg
      · rw [Finset.mem_Icc, ha1]
        have hu' : u = κ * (rO : ℤ) := by omega
        constructor
        · by_contra hlt; have : κ ≤ -(a : ℤ) := by omega
          nlinarith [hrO_eq]
        · by_contra hlt; have : (a : ℤ) ≤ κ := by omega
          nlinarith [hrO_eq]
      · rw [Finset.mem_Icc, ha1]
        constructor
        · by_contra hlt; have : κ ≤ -(a : ℤ) := by omega
          nlinarith [hrO_eq]
        · by_contra hlt; have : (a : ℤ) + 1 ≤ κ := by omega
          nlinarith [hrO_eq]
      · rw [Finset.mem_Icc, ha1]
        constructor
        · by_contra hlt; have : κ ≤ -(a : ℤ) - 1 := by omega
          nlinarith [hrO_eq]
        · by_contra hlt; have : (a : ℤ) ≤ κ := by omega
          nlinarith [hrO_eq]
    refine ⟨⟨j, κ⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr hj_bounds, hκ_mem⟩, by linarith⟩
  · intro p _
    congr 1
    push_cast
    field_simp [hrO_pos.ne']

/-- Unified exact formula for `P_tot^(𝔮)` (`eq:genresult`, `main.tex:377-395`) valid for all
`r ≥ 2` and all `𝔮 ≥ 𝔮_min` (covering `𝔮 < 0`, `𝔮 = 0`, and `𝔮 > 0` simultaneously). -/
theorem totalSuccessProb_eq_genresult {r k : ℕ} (hr : 2 ≤ r) {q : ℤ}
    (hq : minIncrement r ≤ q) :
    let m := minRegisterSize r q
    totalSuccessProb m r k q =
      ((r : ℝ) / (2 : ℝ) ^ m) *
        (((oddPart r : ℝ)⁻¹ *
            ∑ j ∈ absLeastResidues ((2 : ℝ) ^ q * (oddPart r : ℝ)),
              structureFactor m r k ((j : ℝ) / (oddPart r : ℝ))) -
          ((r : ℝ)⁻¹ *
            ∑ j ∈ absLeastResidues ((2 : ℝ) ^ q),
              structureFactor m r k (j : ℝ)) -
          ((oddPart r : ℝ)⁻¹ - (r : ℝ)⁻¹) * endpointCorrection m r k q) := by
  intro m
  have h2r : 2 * r ≤ 2 ^ m := (two_mul_le_pow_minRegisterSize_iff hr q).mpr hq
  have hr_pos : 0 < r := by omega
  have hr_lt : r < 2 ^ m := by omega
  set rOdd := oddPart r
  have hrOdd_pos : 0 < rOdd := oddPart_pos hr_pos
  have hodd : Odd rOdd := odd_oddPart hr_pos
  have hr_R : (0 : ℝ) < r := by positivity
  have hrOdd_R : (0 : ℝ) < rOdd := by positivity
  have hdiv_cast : ((r / rOdd : ℕ) : ℝ) = (r : ℝ) / (rOdd : ℝ) :=
    Nat.cast_div (oddPart_dvd r) hrOdd_R.ne'
  by_cases hq_pos : 1 ≤ q
  · -- Case `q ≥ 1` (`Section 2.3`).
    set a : ℕ := 2 ^ (q - 1).toNat with ha_def
    have ha_ge1 : 1 ≤ a := Nat.one_le_two_pow
    have ha_real : (a : ℝ) = (2 : ℝ) ^ (q - 1) := by
      have h2 : (2 : ℝ) ^ (q - 1) = (2 : ℝ) ^ (q - 1).toNat := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
      rw [ha_def, h2]
      norm_cast
    let S_set : ℝ → Finset ℤ := fun t ↦
      if t = 0 then Finset.Icc (-((a - 1 : ℕ) : ℤ)) ((a - 1 : ℕ) : ℤ)
      else if t < 0 then Finset.Icc (-((a - 1 : ℕ) : ℤ)) (a : ℤ)
      else Finset.Icc (-(a : ℤ)) ((a - 1 : ℕ) : ℤ)
    let G : ℝ → ℝ := fun t ↦ ∑ κ ∈ S_set t, structureFactor m r k ((κ : ℝ) + t)
    have hinner : ∀ j ∈ Finset.Ico 1 r,
        ∑ x ∈ usefulOutcomesFor m r q j, condMeasureProb m r k (x : ℝ) =
          ((2 : ℝ) ^ m)⁻¹ * G (freqOffset m r j) := by
      intro j _
      have hΔ := abs_freqOffset_lt_half hr_pos hr_lt j
      have hset : usefulOutcomesFor m r q j =
          (S_set (freqOffset m r j)).image (fun κ ↦ nearestFreq m r j + κ) := by
        ext x
        rw [mem_usefulOutcomesFor hr_pos hr_lt, Finset.mem_image]
        have heq : (x : ℝ) - (j : ℝ) * ((2 : ℝ) ^ m / (r : ℝ)) =
            ((x - nearestFreq m r j : ℤ) : ℝ) + freqOffset m r j := by
          rw [freqOffset_eq]; push_cast; ring
        rw [heq, ← ha_real, abs_add_lt_nat_iff_mem_Icc ha_ge1 hΔ]
        constructor
        · intro hx; exact ⟨x - nearestFreq m r j, hx, by omega⟩
        · rintro ⟨κ, hκ, rfl⟩; simpa using hκ
      rw [hset, Finset.sum_image (by intro κ₁ _ κ₂ _ h; dsimp only at h; omega)]
      simp only [condMeasureProb_eq, div_eq_inv_mul, ← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun κ _ ↦ ?_
      have hx : ((nearestFreq m r j + κ : ℤ) : ℝ) =
          ((κ : ℝ) + freqOffset m r j) + ((j : ℤ) : ℝ) * ((2 : ℝ) ^ m / (r : ℝ)) := by
        rw [freqOffset_eq]; push_cast; ring
      rw [hx, structureFactor_add_int_mul_period hr_pos.ne']
    unfold totalSuccessProb
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, sum_Ico_freqOffset_eq hr_pos hr_lt G]
    have hq_gt : 0 < q := by omega
    have hdouble :
        ∑ j ∈ absLeastResidues (rOdd : ℝ), G ((j : ℝ) / (rOdd : ℝ)) =
          (∑ u ∈ absLeastResidues ((2 : ℝ) ^ q * (rOdd : ℝ)),
              structureFactor m r k ((u : ℝ) / (rOdd : ℝ))) -
            endpointCorrection m r k q := by
      have hG : ∀ j ∈ absLeastResidues (rOdd : ℝ),
          G ((j : ℝ) / (rOdd : ℝ)) =
            ∑ κ ∈ (if j = 0 then Finset.Icc (-((a - 1 : ℕ) : ℤ)) ((a - 1 : ℕ) : ℤ)
                    else if j < 0 then Finset.Icc (-((a - 1 : ℕ) : ℤ)) (a : ℤ)
                    else Finset.Icc (-(a : ℤ)) ((a - 1 : ℕ) : ℤ)),
              structureFactor m r k ((κ : ℝ) + (j : ℝ) / (rOdd : ℝ)) := by
        intro j _
        simp only [G, S_set]
        have h0 : ((j : ℝ) / (rOdd : ℝ) = 0) ↔ j = 0 := by
          rw [div_eq_zero_iff, or_iff_left hrOdd_R.ne', Int.cast_eq_zero]
        have hneg : ((j : ℝ) / (rOdd : ℝ) < 0) ↔ j < 0 := by
          rw [div_neg_iff]
          constructor
          · rintro (⟨_, h⟩ | ⟨h, _⟩)
            · linarith
            · exact_mod_cast h
          · intro hj
            exact Or.inr ⟨by exact_mod_cast hj, hrOdd_R⟩
        simp only [h0, hneg]
      rw [Finset.sum_congr rfl hG,
        double_sum_eq_single_sum_sub_endpoints hodd ha_ge1 (structureFactor m r k),
        absLeastResidues_eq, natFloor_two_zpow_mul_div_two_of_pos hq_pos rOdd,
        endpointCorrection_eq]
      simp only [hq_gt, ↓reduceIte, ha_real]
      rfl
    have hG0 :
        G 0 =
          (∑ u ∈ absLeastResidues ((2 : ℝ) ^ q), structureFactor m r k (u : ℝ)) -
            endpointCorrection m r k q := by
      have h0 : G 0 = ∑ κ ∈ Finset.Icc (-((a - 1 : ℕ) : ℤ)) ((a - 1 : ℕ) : ℤ),
          structureFactor m r k (κ : ℝ) := by
        simp [G, S_set]
      rw [h0, absLeastResidues_two_zpow_of_pos hq_pos, endpointCorrection_eq]
      simp only [hq_gt, ↓reduceIte, ← ha_real]
      have ha_cast : ((2 ^ (q - 1).toNat : ℕ) : ℤ) = (a : ℤ) := by rw [ha_def]
      have hpow_eq : (2 : ℤ) ^ (q - 1).toNat = (a : ℤ) := by rw [ha_def]; push_cast; rfl
      rw [hpow_eq]
      have hsplit :
          Finset.Icc (-(a : ℤ)) (a : ℤ) =
            insert (a : ℤ)
              (insert (-(a : ℤ)) (Finset.Icc (-((a - 1 : ℕ) : ℤ)) ((a - 1 : ℕ) : ℤ))) := by
        ext u
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hsplit,
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      push_cast
      ring
    rw [hdouble, hG0, hdiv_cast]
    field_simp [hr_R.ne', hrOdd_R.ne']
    ring
  · -- Case `q ≤ 0` (`Sections 2.1 & 2.2`).
    have hq_le : q ≤ 0 := by omega
    have hq_not_pos : ¬ (0 < q) := by omega
    have hpow_le : (2 : ℝ) ^ (q - 1) ≤ 1 / 2 := by
      have h1 : (2 : ℝ) ^ (q - 1) ≤ (2 : ℝ) ^ (-1 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      norm_num at h1
      exact h1
    let G : ℝ → ℝ := fun t ↦ if |t| < (2 : ℝ) ^ (q - 1) then structureFactor m r k t else 0
    have hinner : ∀ j ∈ Finset.Ico 1 r,
        ∑ x ∈ usefulOutcomesFor m r q j, condMeasureProb m r k (x : ℝ) =
          ((2 : ℝ) ^ m)⁻¹ * G (freqOffset m r j) := by
      intro j _
      by_cases hlt : |freqOffset m r j| < (2 : ℝ) ^ (q - 1)
      · have hset : usefulOutcomesFor m r q j = {nearestFreq m r j} := by
          ext x
          rw [mem_usefulOutcomesFor hr_pos hr_lt, Finset.mem_singleton]
          constructor
          · intro hx
            exact eq_nearestFreq_of_abs_sub_lt_half hr_pos hr_lt (hx.trans_le hpow_le)
          · rintro rfl
            simpa [freqOffset_eq, mul_div_assoc, mul_comm ((2 : ℝ) ^ m)] using hlt
        rw [hset, Finset.sum_singleton, condMeasureProb_eq, div_eq_inv_mul]
        simp only [G, hlt, ↓reduceIte]
        congr 1
        have hx : (nearestFreq m r j : ℝ) =
            freqOffset m r j + ((j : ℤ) : ℝ) * ((2 : ℝ) ^ m / (r : ℝ)) := by
          rw [freqOffset_eq]; push_cast; ring
        rw [hx, structureFactor_add_int_mul_period hr_pos.ne']
      · have hset : usefulOutcomesFor m r q j = ∅ := by
          ext x
          rw [mem_usefulOutcomesFor hr_pos hr_lt]
          simp only [Finset.notMem_empty, iff_false]
          intro hx
          have hx_eq := eq_nearestFreq_of_abs_sub_lt_half hr_pos hr_lt (hx.trans_le hpow_le)
          subst hx_eq
          exact hlt (by simpa [freqOffset_eq, mul_div_assoc, mul_comm ((2 : ℝ) ^ m)] using hx)
        rw [hset, Finset.sum_empty]
        simp only [G, hlt, ↓reduceIte, mul_zero]
    unfold totalSuccessProb
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, sum_Ico_freqOffset_eq hr_pos hr_lt G]
    have hG0 : G 0 = structureFactor m r k 0 := by
      simp [G, show (0 : ℝ) < (2 : ℝ) ^ (q - 1) by positivity]
    have hfilter :
        ∑ j ∈ absLeastResidues (rOdd : ℝ), G ((j : ℝ) / (rOdd : ℝ)) =
          ∑ j ∈ absLeastResidues ((2 : ℝ) ^ q * (rOdd : ℝ)),
            structureFactor m r k ((j : ℝ) / (rOdd : ℝ)) := by
      have hsub : absLeastResidues ((2 : ℝ) ^ q * (rOdd : ℝ)) ⊆ absLeastResidues (rOdd : ℝ) := by
        intro j hj
        rw [mem_absLeastResidues] at hj ⊢
        have hle : (2 : ℝ) ^ q * (rOdd : ℝ) / 2 ≤ (rOdd : ℝ) / 2 := by
          have hq1 : (2 : ℝ) ^ q ≤ 1 := by
            have := zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num) hq_le
            simpa using this
          nlinarith
        have hfl : ⌊(2 : ℝ) ^ q * (rOdd : ℝ) / 2⌋₊ ≤ ⌊(rOdd : ℝ) / 2⌋₊ :=
          Nat.floor_mono hle
        omega
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hcond : |(j : ℝ) / (rOdd : ℝ)| < (2 : ℝ) ^ (q - 1) := by
          rw [mem_absLeastResidues] at hj
          have hnot_int : ∀ n : ℕ, (n : ℝ) ≠ (2 : ℝ) ^ q * (rOdd : ℝ) / 2 := by
            intro n heq
            have h2n : (n : ℝ) * (2 : ℝ) ^ (1 - q).toNat = (rOdd : ℝ) := by
              have hpow : (2 : ℝ) ^ q / 2 = ((2 : ℝ) ^ (1 - q).toNat)⁻¹ := by
                have h1 : (2 : ℝ) ^ q / 2 = (2 : ℝ) ^ (q - 1) := by
                  rw [zpow_sub_one₀ (by norm_num)]; ring
                have h2 : (2 : ℝ) ^ (q - 1) = ((2 : ℝ) ^ (1 - q).toNat)⁻¹ := by
                  rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_neg]
                  congr 1; omega
                rw [h1, h2]
              have hpos : (0 : ℝ) < (2 : ℝ) ^ (1 - q).toNat := by positivity
              have : (n : ℝ) = (rOdd : ℝ) * ((2 : ℝ) ^ (1 - q).toNat)⁻¹ := by
                calc
                  (n : ℝ) = ((2 : ℝ) ^ q / 2) * (rOdd : ℝ) := by linarith
                  _ = (rOdd : ℝ) * ((2 : ℝ) ^ (1 - q).toNat)⁻¹ := by rw [hpow]; ring
              field_simp [hpos.ne'] at this ⊢
              linarith
            have hnat : n * 2 ^ (1 - q).toNat = rOdd := by exact_mod_cast h2n
            have hge1 : 1 ≤ (1 - q).toNat := by omega
            have heven : 2 ∣ rOdd := by
              rw [← hnat]
              exact dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) n
            rcases hodd with ⟨t, ht⟩
            omega
          have hlt_fl : (⌊(2 : ℝ) ^ q * (rOdd : ℝ) / 2⌋₊ : ℝ) < (2 : ℝ) ^ q * (rOdd : ℝ) / 2 :=
            (Nat.floor_le (by positivity)).lt_of_ne (hnot_int _)
          have habs_le : |(j : ℝ)| ≤ (⌊(2 : ℝ) ^ q * (rOdd : ℝ) / 2⌋₊ : ℝ) := by
            rw [abs_le]
            constructor <;> exact_mod_cast (by omega : _)
          have habs_lt : |(j : ℝ)| < (2 : ℝ) ^ (q - 1) * (rOdd : ℝ) := by
            have hpow : (2 : ℝ) ^ q * (rOdd : ℝ) / 2 = (2 : ℝ) ^ (q - 1) * (rOdd : ℝ) := by
              rw [zpow_sub_one₀ (by norm_num)]; ring
            linarith
          rw [abs_div, abs_of_pos hrOdd_R, div_lt_iff₀ hrOdd_R]
          exact habs_lt
        simp only [G, hcond, ↓reduceIte]
      · intro j _ hnot
        have hnot_cond : ¬ (|(j : ℝ) / (rOdd : ℝ)| < (2 : ℝ) ^ (q - 1)) := by
          intro hlt
          apply hnot
          rw [mem_absLeastResidues]
          rw [abs_div, abs_of_pos hrOdd_R, div_lt_iff₀ hrOdd_R] at hlt
          have hpow : (2 : ℝ) ^ (q - 1) * (rOdd : ℝ) = (2 : ℝ) ^ q * (rOdd : ℝ) / 2 := by
            rw [zpow_sub_one₀ (by norm_num)]; ring
          rw [hpow] at hlt
          have hnat_lt : j.natAbs < ⌊(2 : ℝ) ^ q * (rOdd : ℝ) / 2⌋₊ + 1 := by
            have habs_cast : ((j.natAbs : ℕ) : ℝ) = |(j : ℝ)| := by
              rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
            have hR : ((j.natAbs : ℕ) : ℝ) < (2 : ℝ) ^ q * (rOdd : ℝ) / 2 := by
              rw [habs_cast]; exact hlt
            have hle : j.natAbs ≤ ⌊(2 : ℝ) ^ q * (rOdd : ℝ) / 2⌋₊ :=
              Nat.le_floor hR.le
            omega
          omega
        simp only [G, hnot_cond, ↓reduceIte]
    rw [hfilter, hG0, absLeastResidues_two_zpow_of_nonpos hq_le, Finset.sum_singleton,
      Int.cast_zero, endpointCorrection_eq]
    simp only [hq_not_pos, ↓reduceIte, mul_zero, sub_zero]
    rw [hdiv_cast]
    field_simp [hr_R.ne', hrOdd_R.ne']

/-- Exact evaluation when `r` is a power of two (`r_o = 1`) (`eq:ro1`, `main.tex:417-422`):
`P_tot^(𝔮) = 1 - 1 / r`, independent of `𝔮` and `k`. -/
theorem totalSuccessProb_eq_one_sub_inv_of_oddPart_eq_one {r k : ℕ} (hr : 2 ≤ r) (hk : k < r)
    (hro : oddPart r = 1) {q : ℤ} (hq : minIncrement r ≤ q) :
    totalSuccessProb (minRegisterSize r q) r k q = 1 - (r : ℝ)⁻¹ := by
  set m := minRegisterSize r q
  have h2r : 2 * r ≤ 2 ^ m := (two_mul_le_pow_minRegisterSize_iff hr q).mpr hq
  have hr_pos : 0 < r := by omega
  have hfac : oddPart r * 2 ^ padicValNat 2 r = r := oddPart_mul_pow_padicValNat r
  rw [hro, one_mul] at hfac
  have hnr : padicValNat 2 r < m := padicValNat_two_lt_of_lt_pow hr_pos (by omega)
  have hdvd : r ∣ 2 ^ m := by
    rw [← hfac]
    exact pow_dvd_pow 2 hnr.le
  have hmk : superpositionSize m r k = 2 ^ m / r := by
    rw [superpositionSize_eq]
    rcases hdvd with ⟨Q, hQ⟩
    have hQ_pos : 0 < Q := by
      rcases Nat.eq_zero_or_pos Q with rfl | hpos
      · simp at hQ
      · exact hpos
    have h1 : 2 ^ m - 1 - k = r * (Q - 1) + (r - 1 - k) := by
      have : r * (Q - 1) + r = r * Q := by
        rw [← mul_add_one, Nat.sub_add_cancel (show 1 ≤ Q from hQ_pos)]
      omega
    rw [h1, hQ, Nat.mul_div_cancel_left Q hr_pos, Nat.mul_add_div hr_pos,
      Nat.div_eq_of_lt (by omega : r - 1 - k < r)]
    omega
  have hmk_R : (superpositionSize m r k : ℝ) = (2 : ℝ) ^ m / (r : ℝ) := by
    rw [hmk, Nat.cast_div hdvd (by positivity : (r : ℝ) ≠ 0)]
    push_cast
    rfl
  have hS_int : ∀ u : ℤ, u ≠ 0 → |(u : ℝ)| < (2 : ℝ) ^ m / (r : ℝ) →
      structureFactor m r k (u : ℝ) = 0 := by
    intro u hu hlt
    have hnot : ∀ n : ℤ, n ≠ 0 → (r : ℝ) * (u : ℝ) / (2 : ℝ) ^ m ≠ (n : ℝ) := by
      intro n hn heq
      have h1 : |(r : ℝ) * (u : ℝ) / (2 : ℝ) ^ m| < 1 := by
        rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < r),
          abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ m),
          div_lt_one (by positivity)]
        rw [lt_div_iff₀ (by positivity : (0 : ℝ) < r)] at hlt
        linarith
      rw [heq] at h1
      have h2 : |(n : ℤ)| < 1 := by exact_mod_cast h1
      rw [abs_lt] at h2
      omega
    rw [structureFactor_eq_normSinc_sq hnot, hmk_R]
    have hmul : (2 : ℝ) ^ m / (r : ℝ) * (r : ℝ) * (u : ℝ) / (2 : ℝ) ^ m = (u : ℝ) := by
      have hrR : (r : ℝ) ≠ 0 := by positivity
      have h2mR : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [hrR, h2mR]
    rw [hmul, normSinc_int_of_ne_zero hu, zero_div, zero_pow (by norm_num), mul_zero]
  have hmq : (2 : ℝ) ^ q * (r : ℝ) ^ 2 < (2 : ℝ) ^ m := zpow_mul_sq_lt_pow_minRegisterSize r q
  have h2qm1_lt : (2 : ℝ) ^ (q - 1) < (2 : ℝ) ^ m / (r : ℝ) := by
    have h1 : (2 : ℝ) ^ (q - 1) * (r : ℝ) < (2 : ℝ) ^ q * (r : ℝ) ^ 2 := by
      have h2 : (2 : ℝ) ^ (q - 1) = (2 : ℝ) ^ q / 2 := by rw [zpow_sub_one₀ (by norm_num)]; ring
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have h2q : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
      calc
        (2 : ℝ) ^ (q - 1) * (r : ℝ) = (2 : ℝ) ^ q * ((r : ℝ) / 2) := by rw [h2]; ring
        _ < (2 : ℝ) ^ q * (r : ℝ) ^ 2 := mul_lt_mul_of_pos_left (by nlinarith) h2q
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < r)]
    linarith
  have hsum_eq : ∑ j ∈ absLeastResidues ((2 : ℝ) ^ q), structureFactor m r k (j : ℝ) =
      (2 : ℝ) ^ m / (r : ℝ) := by
    rw [Finset.sum_eq_single (0 : ℤ)]
    · rw [Int.cast_zero, structureFactor_zero, hmk_R]
    · intro j hj hne
      apply hS_int j hne
      rw [mem_absLeastResidues] at hj
      have hfl : (⌊(2 : ℝ) ^ q / 2⌋₊ : ℝ) ≤ (2 : ℝ) ^ (q - 1) := by
        have h1 : (2 : ℝ) ^ q / 2 = (2 : ℝ) ^ (q - 1) := by
          rw [zpow_sub_one₀ (by norm_num)]; ring
        rw [← h1]
        exact Nat.floor_le (by positivity)
      have habs : |(j : ℝ)| ≤ (⌊(2 : ℝ) ^ q / 2⌋₊ : ℝ) := by
        rw [abs_le]; constructor <;> exact_mod_cast (by omega : _)
      linarith
    · intro h0
      exact absurd (mem_absLeastResidues.mpr ⟨by omega, by omega⟩) h0
  have hep : endpointCorrection m r k q = 0 := by
    rw [endpointCorrection_eq]
    split_ifs with hq0
    · set a : ℕ := 2 ^ (q - 1).toNat
      have ha_ne : (a : ℤ) ≠ 0 := by positivity
      have ha_real : ((a : ℤ) : ℝ) = (2 : ℝ) ^ (q - 1) := by
        have h2 : (2 : ℝ) ^ (q - 1) = (2 : ℝ) ^ (q - 1).toNat := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
        rw [h2]
        simp only [a, Int.cast_natCast]
        norm_cast
      rw [structureFactor_neg, ← ha_real,
        hS_int (a : ℤ) ha_ne (by rw [ha_real, abs_of_pos (by positivity)]; exact h2qm1_lt),
        add_zero]
    · rfl
  rw [totalSuccessProb_eq_genresult hr hq, hro, Nat.cast_one, mul_one, inv_one, one_mul, hep,
    mul_zero, sub_zero]
  simp only [div_one]
  rw [hsum_eq]
  have hrR : (r : ℝ) ≠ 0 := by positivity
  have h2mR : (2 : ℝ) ^ m ≠ 0 := by positivity
  field_simp [hrR, h2mR]
  rfl

end Papers.arxiv_2111_13856
