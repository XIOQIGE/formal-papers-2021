module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jugal Garg, Edin Husić, Aniket Murhekar,
   László Végh, "Tractable Fragments of the Maximum Nash Welfare Problem", arXiv:2112.10199,
   https://arxiv.org/abs/2112.10199. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10199.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.1 (Part 1): Ordering, Rounding, and Configurations

Formalizes Lemma 1 (`lem:ordering`, `main.tex:202`), Definition 2 (`def:rounding`, `main.tex:222`),
the `λ = 14` counterexample (`roundVal_even_fourteen_overflow`), power-of-two rounding properties,
and Definition 3 (`def:configs`, `main.tex:226`) for `arXiv:2112.10199`.
-/

public section

namespace Papers.arxiv_2112_10199

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Lemma 1 (`lem:ordering`, `main.tex:202`): Monotone utilities in MNW allocations -/

/-- Number of inversions of a vector `b : Fin n → ℝ`. -/
private noncomputable def invCount {n : ℕ} (b : Fin n → ℝ) : ℕ :=
  let _ := Classical.decPred fun p : Fin n × Fin n => p.1 < p.2 ∧ b p.2 < b p.1
  ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ b p.2 < b p.1).card

/-- Swapping an adjacent inverted pair `(k, k + 1)` strictly reduces `invCount`. -/
private theorem invCount_swap_lt {n : ℕ} (b : Fin n → ℝ) (k : ℕ) (hk : k + 1 < n)
    (hinv : b ⟨k + 1, hk⟩ < b ⟨k, Nat.lt_of_succ_lt hk⟩) :
    invCount (b ∘ Equiv.swap ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩) < invCount b := by
  classical
  let i : Fin n := ⟨k, Nat.lt_of_succ_lt hk⟩
  let j : Fin n := ⟨k + 1, hk⟩
  let τ : Equiv.Perm (Fin n) := Equiv.swap i j
  let S := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 < p.2 ∧ b p.2 < b p.1
  let T := (Finset.univ : Finset (Fin n × Fin n)).filter fun p =>
    p.1 < p.2 ∧ (b ∘ τ) p.2 < (b ∘ τ) p.1
  have hS_eq : invCount b = S.card := by unfold invCount; congr 1; ext; simp [S]
  have hT_eq : invCount (b ∘ τ) = T.card := by unfold invCount; congr 1; ext; simp [T]
  rw [hT_eq, hS_eq]
  let f : Fin n × Fin n → Fin n × Fin n := fun p => (τ p.1, τ p.2)
  have hf_inj : Function.Injective f := fun p q hpq =>
    Prod.ext (τ.injective (congrArg Prod.fst hpq)) (τ.injective (congrArg Prod.snd hpq))
  have hsub : T.image f ⊆ S.erase (i, j) := by
    intro q hq
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨_, hlt, hblt⟩ := Finset.mem_filter.mp hxy
    simp only [Finset.mem_erase, S, Finset.mem_filter, Finset.mem_univ, true_and, f]
    have hnot_ij : ¬ (τ x = i ∧ τ y = j) := by
      rintro ⟨hx, hy⟩
      have hx' : x = j := by rw [← τ.symm_apply_apply x, hx]; simp [τ]
      have hy' : y = i := by rw [← τ.symm_apply_apply y, hy]; simp [τ]
      have : j < i := hx' ▸ hy' ▸ hlt
      exact not_lt_of_ge (by change k ≤ k + 1; omega : i ≤ j) this
    refine ⟨fun heq => hnot_ij ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩, ?_, hblt⟩
    by_cases hxi : x = i
    · subst hxi
      have hyne : y ≠ j := by
        intro hyj; subst hyj
        simp only [Function.comp_apply, τ, Equiv.swap_apply_left, Equiv.swap_apply_right] at hblt
        linarith
      have hygt : j < y := by
        change k + 1 < y.val
        have h1 : k < y.val := hlt
        have h2 : y.val ≠ k + 1 := fun h => hyne (Fin.ext h)
        omega
      have : τ y = y := Equiv.swap_apply_of_ne_of_ne (ne_of_gt hlt) hyne
      rw [Equiv.swap_apply_left, this]
      exact hygt
    · by_cases hxj : x = j
      · subst hxj
        have hyne_i : y ≠ i := ne_of_gt (lt_trans (by change k < k + 1; omega : i < j) hlt)
        have hyne_j : y ≠ j := ne_of_gt hlt
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hyne_i hyne_j]
        exact lt_trans (by change k < k + 1; omega : i < j) hlt
      · rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]
        by_cases hyi : y = i
        · subst hyi
          rw [Equiv.swap_apply_left]
          exact lt_trans hlt (by change k < k + 1; omega : i < j)
        · by_cases hyj : y = j
          · subst hyj
            have hxlt : x < i := by
              change x.val < k
              have h1 : x.val < k + 1 := hlt
              have h2 : x.val ≠ k := fun h => hxi (Fin.ext h)
              omega
            rw [Equiv.swap_apply_right]
            exact hxlt
          · rw [Equiv.swap_apply_of_ne_of_ne hyi hyj]
            exact hlt
  have hij_mem : (i, j) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by change k < k + 1; omega, hinv⟩
  calc T.card = (T.image f).card := (Finset.card_image_of_injective T hf_inj).symm
    _ ≤ (S.erase (i, j)).card := Finset.card_le_card hsub
    _ < S.card := Finset.card_erase_lt_of_mem hij_mem

/-- Rearrangement inequality on `Fin n`: for monotone `a` and any `b`, there exists a permutation
`σ` such that `b ∘ σ` is monotone and `∑ i, a i * b i ≤ ∑ i, a i * b (σ i)`. -/
private theorem exists_perm_monotone_sum_mul_ge {n : ℕ} (a b : Fin n → ℝ) (ha : Monotone a) :
    ∃ σ : Equiv.Perm (Fin n), Monotone (b ∘ σ) ∧ ∑ i, a i * b i ≤ ∑ i, a i * b (σ i) := by
  suffices h : ∀ d : ℕ, ∀ σ : Equiv.Perm (Fin n), invCount (b ∘ σ) ≤ d →
      ∃ σ' : Equiv.Perm (Fin n), Monotone (b ∘ σ') ∧
        ∑ i, a i * b (σ i) ≤ ∑ i, a i * b (σ' i) by
    obtain ⟨σ', hmono, hsum⟩ := h (invCount b) (Equiv.refl _) (by simp)
    exact ⟨σ', hmono, by simpa using hsum⟩
  intro d
  induction d with
  | zero =>
    intro σ hinv0
    refine ⟨σ, fun i j hij => ?_, le_rfl⟩
    by_contra hlt
    push Not at hlt
    have hlt_ij : i < j := lt_of_le_of_ne hij fun heq => by subst heq; exact lt_irrefl _ hlt
    have hmem : (i, j) ∈ ((Finset.univ : Finset (Fin n × Fin n)).filter fun p =>
        p.1 < p.2 ∧ (b ∘ σ) p.2 < (b ∘ σ) p.1) := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_ij, hlt⟩
    have hpos : 0 < invCount (b ∘ σ) := by
      unfold invCount
      refine Finset.card_pos.mpr ⟨(i, j), ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hlt_ij, hlt⟩
    omega
  | succ d ih =>
    intro σ hinv
    by_cases hmono : Monotone (b ∘ σ)
    · exact ⟨σ, hmono, le_rfl⟩
    · have hex : ∃ k : ℕ, ∃ hk : k + 1 < n,
          (b ∘ σ) ⟨k + 1, hk⟩ < (b ∘ σ) ⟨k, Nat.lt_of_succ_lt hk⟩ := by
        by_contra hall
        push Not at hall
        apply hmono
        intro x y hxy
        have hstep : ∀ t : ℕ, ∀ (ht : x.val + t < n),
            (b ∘ σ) x ≤ (b ∘ σ) ⟨x.val + t, ht⟩ := by
          intro t
          induction t with
          | zero => intro ht; simp
          | succ t iht =>
            intro ht
            have ht' : x.val + t < n := by omega
            exact (iht ht').trans (hall (x.val + t) ht)
        have hdiff : x.val + (y.val - x.val) = y.val := Nat.add_sub_of_le hxy
        have hy := hstep (y.val - x.val) (by omega : x.val + (y.val - x.val) < n)
        convert hy using 2
        exact Fin.ext hdiff.symm
      obtain ⟨k, hk, hlt⟩ := hex
      let i : Fin n := ⟨k, Nat.lt_of_succ_lt hk⟩
      let j : Fin n := ⟨k + 1, hk⟩
      let τ : Equiv.Perm (Fin n) := Equiv.swap i j
      have hinv' : invCount (b ∘ (σ * τ)) ≤ d := by
        have hcomp : b ∘ (σ * τ) = (b ∘ σ) ∘ Equiv.swap ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ :=
          rfl
        rw [hcomp]
        have := invCount_swap_lt (b ∘ σ) k hk hlt
        omega
      have hswap_sum : ∑ x, a x * b (σ x) ≤ ∑ x, a x * b ((σ * τ) x) := by
        have hij : i ≠ j := Fin.ne_of_val_ne (by change k ≠ k + 1; omega)
        have hdiff : ∑ x, a x * b ((σ * τ) x) - ∑ x, a x * b (σ x) =
            (a j - a i) * (b (σ i) - b (σ j)) := by
          rw [← Finset.sum_sub_distrib]
          have hsub : ∀ x : Fin n, x ∉ ({i, j} : Finset (Fin n)) →
              a x * b ((σ * τ) x) - a x * b (σ x) = 0 := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            simp [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx.1 hx.2]
          rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin n)))
            (fun x _ hx => hsub x hx)]
          rw [Finset.sum_pair hij]
          simp only [Equiv.Perm.mul_apply, τ, Equiv.swap_apply_left, Equiv.swap_apply_right]
          ring
        have haij : a i ≤ a j := ha (by change k ≤ k + 1; omega : i ≤ j)
        have hbij : b (σ j) < b (σ i) := hlt
        have hnonneg : 0 ≤ (a j - a i) * (b (σ i) - b (σ j)) :=
          mul_nonneg (sub_nonneg.mpr haij) (sub_nonneg.mpr hbij.le)
        linarith
      obtain ⟨σ', hmono', hsum'⟩ := ih (σ * τ) hinv'
      exact ⟨σ', hmono', hswap_sum.trans hsum'⟩

/-- **Lemma 1** (`lem:ordering`, `main.tex:202`): For identical valuations with agents ordered by
non-decreasing weights `η`, there exists an MNW allocation whose agent utilities are
non-decreasing. -/
theorem exists_mnw_nondecreasing_values {n m : ℕ} (I : WeightedInstance n m)
    (hn : 0 < n) (hid : I.IsIdentical) (hη : Monotone I.η) :
    ∃ x : BundleAllocation n m, I.IsMNW x ∧
      Monotone (fun i : Fin n => I.val.val i (x.bundle i)) := by
  obtain ⟨x₀, hx₀⟩ := I.exists_isMNW hn
  by_cases hpos : ∀ i : Fin n, 0 < I.val.val i (x₀.bundle i)
  · let b : Fin n → ℝ := fun i => Real.log (I.val.val i (x₀.bundle i))
    obtain ⟨σ, hmono_log, hsum⟩ := exists_perm_monotone_sum_mul_ge I.η b hη
    let x := x₀.relabel σ
    have hx_comp : x.IsComplete := (BundleAllocation.isComplete_relabel σ).mpr hx₀.1
    have hx_val : ∀ i : Fin n, I.val.val i (x.bundle i) = I.val.val (σ i) (x₀.bundle (σ i)) :=
      fun i => hid i (σ i) (x₀.bundle (σ i))
    have hx_pos : ∀ i : Fin n, 0 < I.val.val i (x.bundle i) := fun i => hx_val i ▸ hpos (σ i)
    have hnw_le : I.nashWelfare x₀ ≤ I.nashWelfare x := by
      rw [I.nashWelfare_le_iff_log_sum_le hn hpos hx_pos]
      simpa only [b, hx_val] using hsum
    have hmono : Monotone (fun i : Fin n => I.val.val i (x.bundle i)) := by
      intro i j hij
      dsimp only
      have hlog := hmono_log hij
      simp only [Function.comp_apply, b] at hlog
      rw [hx_val i, hx_val j]
      exact (Real.log_le_log_iff (hpos (σ i)) (hpos (σ j))).mp hlog
    exact ⟨x, ⟨hx_comp, fun y hy => (hx₀.2 y hy).trans hnw_le⟩, hmono⟩
  · push Not at hpos
    obtain ⟨i₀, hi₀⟩ := hpos
    have h0 : I.val.val i₀ (x₀.bundle i₀) = 0 := le_antisymm hi₀ (I.val_nonneg i₀ _)
    have hnw0 : I.nashWelfare x₀ = 0 := I.nashWelfare_eq_zero_of_exists_zero ⟨i₀, h0⟩
    let b : Fin n → ℝ := fun i => I.val.val i (x₀.bundle i)
    obtain ⟨σ, hmono_b, _⟩ := exists_perm_monotone_sum_mul_ge I.η b hη
    let x := x₀.relabel σ
    have hx_comp : x.IsComplete := (BundleAllocation.isComplete_relabel σ).mpr hx₀.1
    have hx_val : ∀ i : Fin n, I.val.val i (x.bundle i) = b (σ i) :=
      fun i => hid i (σ i) (x₀.bundle (σ i))
    refine ⟨x, ⟨hx_comp, fun y hy => ?_⟩, fun i j hij => ?_⟩
    · exact (hx₀.2 y hy).trans (hnw0.symm ▸ I.nashWelfare_nonneg x)
    · dsimp only; rw [hx_val i, hx_val j]; exact hmono_b hij

/-! ### Definition 2 (`def:rounding`, `main.tex:222`) and `λ = 14` counterexample -/

/-- Scale exponent `k ∈ ℤ` for rounding `u > 0` at inverse precision `lam`: the unique integer
satisfying `2^k < lam * u ≤ 2^(k + 1)`, i.e., `2^k` is the largest integral power of `2` with
`u > (1/lam) * 2^k`. -/
noncomputable def roundScaleExp (lam : ℕ) (u : ℝ) : ℤ :=
  ⌈Real.logb 2 ((lam : ℝ) * u)⌉ - 1

/-- Specification of `roundScaleExp`: `(2 : ℝ)^k < lam * u ≤ (2 : ℝ)^(k + 1)`. -/
theorem roundScaleExp_spec {lam : ℕ} {u : ℝ} (hlam : 0 < lam) (hu : 0 < u) :
    (2 : ℝ) ^ (roundScaleExp lam u) < (lam : ℝ) * u ∧
      (lam : ℝ) * u ≤ (2 : ℝ) ^ (roundScaleExp lam u + 1) := by
  have hprod : 0 < (lam : ℝ) * u := mul_pos (Nat.cast_pos.mpr hlam) hu
  have h2 : (1 : ℝ) < 2 := one_lt_two
  have hceil_lt : ((roundScaleExp lam u : ℤ) : ℝ) < Real.logb 2 ((lam : ℝ) * u) := by
    unfold roundScaleExp
    push_cast
    linarith [Int.ceil_lt_add_one (Real.logb 2 ((lam : ℝ) * u))]
  have hceil_le : Real.logb 2 ((lam : ℝ) * u) ≤ ((roundScaleExp lam u + 1 : ℤ) : ℝ) := by
    unfold roundScaleExp
    push_cast
    linarith [Int.le_ceil (Real.logb 2 ((lam : ℝ) * u))]
  constructor
  · rw [← Real.rpow_intCast, ← Real.rpow_logb two_pos h2.ne' hprod]
    exact Real.rpow_lt_rpow_of_exponent_lt h2 hceil_lt
  · rw [← Real.rpow_intCast, ← Real.rpow_logb two_pos h2.ne' hprod]
    exact Real.rpow_le_rpow_of_exponent_le h2.le hceil_le

/-- Uniqueness of `roundScaleExp`: any `k : ℤ` with `2^k < lam * u ≤ 2^(k + 1)` equals
`roundScaleExp lam u`. -/
theorem roundScaleExp_eq_of_bounds {lam : ℕ} {u : ℝ} {k : ℤ}
    (hlam : 0 < lam) (hu : 0 < u)
    (hlo : (2 : ℝ) ^ k < (lam : ℝ) * u) (hhi : (lam : ℝ) * u ≤ (2 : ℝ) ^ (k + 1)) :
    roundScaleExp lam u = k := by
  obtain ⟨hlo', hhi'⟩ := roundScaleExp_spec hlam hu
  have h1 : (2 : ℝ) ^ (roundScaleExp lam u) < (2 : ℝ) ^ (k + 1) := lt_of_lt_of_le hlo' hhi
  have h2 : (2 : ℝ) ^ k < (2 : ℝ) ^ (roundScaleExp lam u + 1) := lt_of_lt_of_le hlo hhi'
  have h1' : (roundScaleExp lam u : ℤ) < k + 1 := by
    rw [← Real.rpow_intCast, ← Real.rpow_intCast] at h1
    exact Int.cast_lt.mp ((Real.rpow_lt_rpow_left_iff one_lt_two).mp h1)
  have h2' : k < roundScaleExp lam u + 1 := by
    rw [← Real.rpow_intCast, ← Real.rpow_intCast] at h2
    exact Int.cast_lt.mp ((Real.rpow_lt_rpow_left_iff one_lt_two).mp h2)
  omega

/-- **Definition 2** (`def:rounding`, `main.tex:222`): rounding function `r(u)` with parameter
`δ = 1 / lam`. For `u > 0`, lets `w = 2^k` be the largest integral power of `2` with `u > δ w`,
and rounds `u` up to the smallest integral multiple `i * δ^2 * w ≥ u`; `r(0) = 0`. -/
noncomputable def roundVal (lam : ℕ) (u : ℝ) : ℝ :=
  if 0 < u then
    let unit := ((lam : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ (roundScaleExp lam u)
    (⌈u / unit⌉₊ : ℝ) * unit
  else
    0

/-- Rounding preserves zero. -/
theorem roundVal_zero (lam : ℕ) : roundVal lam 0 = 0 := by
  simp [roundVal]

/-- For every `u ≥ 0` and `lam > 0`, `u ≤ r(u)`. -/
theorem le_roundVal {lam : ℕ} {u : ℝ} (hlam : 0 < lam) (_hu : 0 ≤ u) :
    u ≤ roundVal lam u := by
  unfold roundVal
  split_ifs with hpos
  · have hunit : 0 < ((lam : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ (roundScaleExp lam u) := by
      have : (0 : ℝ) < lam := Nat.cast_pos.mpr hlam
      positivity
    exact (div_le_iff₀ hunit).mp (Nat.le_ceil _)
  · linarith

/-- For every `u > 0` and `lam > 0`, `r(u) < (1 + 1/lam) * u` (`main.tex:288`). -/
theorem roundVal_lt_mul {lam : ℕ} {u : ℝ} (hlam : 0 < lam) (hu : 0 < u) :
    roundVal lam u < (1 + (lam : ℝ)⁻¹) * u := by
  unfold roundVal
  rw [ite_eq_left hu]
  have hlamR : (0 : ℝ) < lam := Nat.cast_pos.mpr hlam
  set unit := ((lam : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ (roundScaleExp lam u)
  have hunit : 0 < unit := by positivity
  have hceil : (⌈u / unit⌉₊ : ℝ) < u / unit + 1 := Nat.ceil_lt_add_one (by positivity)
  have h1 : (⌈u / unit⌉₊ : ℝ) * unit < u + unit := by
    have := mul_lt_mul_of_pos_right hceil hunit
    rwa [add_mul, div_mul_cancel₀ _ hunit.ne', one_mul] at this
  have hspec := (roundScaleExp_spec hlam hu).1
  have h2 : unit < (lam : ℝ)⁻¹ * u := by
    have : unit = ((lam : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ (roundScaleExp lam u) := rfl
    rw [this]
    have hmul := mul_lt_mul_of_pos_left hspec (by positivity : (0 : ℝ) < ((lam : ℝ)⁻¹) ^ 2)
    have hrhs : ((lam : ℝ)⁻¹) ^ 2 * ((lam : ℝ) * u) = (lam : ℝ)⁻¹ * u := by
      field_simp [hlamR.ne']
    linarith
  linarith

/-- **Counterexample for non-power-of-two even `λ`** (`## Formalization Notes`):
At `λ = 14` (an even integer `≥ 12`, chosen by the paper's formula `⌈(16 - 8ε)/ε⌉` at `ε = 8/11`),
for `u = 1` and power of two `w' = 1 = 2^0`, we have `u ≤ w'` yet `r(1) = 50/49 > 1 = w'`.
Thus `r(1)` exceeds `λ^2 δ^2 w' = w'`, so `u = 1` is omitted from all coordinates
`λ < i ≤ λ^2` of Definition 3, breaking Definition 3 and Lemma 5. -/
theorem roundVal_even_fourteen_overflow :
    roundVal 14 1 = 50 / 49 ∧ (1 : ℝ) < roundVal 14 1 := by
  have hexp : roundScaleExp 14 1 = 3 := by
    apply roundScaleExp_eq_of_bounds (by omega) zero_lt_one <;> norm_num
  have hval : roundVal 14 1 = 50 / 49 := by
    unfold roundVal
    rw [ite_eq_left zero_lt_one, hexp]
    dsimp only
    have hdiv : (1 : ℝ) / (((14 : ℕ) : ℝ)⁻¹ ^ 2 * (2 : ℝ) ^ (3 : ℤ)) = 49 / 2 := by norm_num
    rw [hdiv]
    have hceil : ⌈(49 / 2 : ℝ)⌉₊ = 25 := by
      rw [Nat.ceil_eq_iff (by omega : 25 ≠ 0)]
      norm_num
    rw [hceil]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-! ### Exact rounding properties when `λ = 2^s` (power-of-two repair) -/

/-- Helper: rewriting `((2^s : ℝ)⁻¹)^2 * 2^k` as `2^(k - 2*s)`. -/
private theorem pow2_unit_eq (s : ℕ) (k : ℤ) :
    (((2 ^ s : ℕ) : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 2 * (s : ℤ)) := by
  have h2ne : (2 : ℝ) ≠ 0 := two_ne_zero
  rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℝ) s, ← zpow_neg,
    ← zpow_natCast ((2 : ℝ) ^ (-(s : ℤ))) 2, ← zpow_mul, ← zpow_add₀ h2ne]
  congr 1
  omega

/-- When `λ = 2^s` (`s ≥ 1`), `u ≤ 2^t` implies `r(u) ≤ 2^t` for every `t : ℤ`. -/
theorem roundVal_le_zpow_two {s : ℕ} (hs : 1 ≤ s) {u : ℝ} (_hu : 0 ≤ u) (t : ℤ)
    (hle : u ≤ (2 : ℝ) ^ t) : roundVal (2 ^ s) u ≤ (2 : ℝ) ^ t := by
  unfold roundVal
  split_ifs with hpos
  · set k := roundScaleExp (2 ^ s) u
    have hlam : 0 < 2 ^ s := Nat.pow_pos (by omega)
    have hlo := (roundScaleExp_spec hlam hpos).1
    have hupper : (2 : ℝ) ^ k < (2 : ℝ) ^ (t + (s : ℤ)) := by
      calc (2 : ℝ) ^ k < ((2 ^ s : ℕ) : ℝ) * u := hlo
        _ ≤ ((2 ^ s : ℕ) : ℝ) * (2 : ℝ) ^ t :=
          mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
        _ = (2 : ℝ) ^ (t + (s : ℤ)) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ two_ne_zero, add_comm]
    have hk_lt : k < t + (s : ℤ) := by
      rw [← Real.rpow_intCast, ← Real.rpow_intCast] at hupper
      exact Int.cast_lt.mp ((Real.rpow_lt_rpow_left_iff one_lt_two).mp hupper)
    have hk_sub : k - 2 * (s : ℤ) ≤ t := by omega
    rw [pow2_unit_eq]
    set d : ℕ := (t - (k - 2 * (s : ℤ))).toNat
    have hd : (k - 2 * (s : ℤ)) + (d : ℤ) = t := by omega
    have h2t : (2 : ℝ) ^ t = ((2 ^ d : ℕ) : ℝ) * (2 : ℝ) ^ (k - 2 * (s : ℤ)) := by
      rw [← hd, zpow_add₀ two_ne_zero, zpow_natCast, mul_comm, Nat.cast_pow, Nat.cast_ofNat]
    have hunit_pos : (0 : ℝ) < (2 : ℝ) ^ (k - 2 * (s : ℤ)) := by positivity
    have hdiv_le : u / (2 : ℝ) ^ (k - 2 * (s : ℤ)) ≤ ((2 ^ d : ℕ) : ℝ) :=
      (div_le_iff₀ hunit_pos).mpr (h2t ▸ hle)
    have hceil_le : (⌈u / (2 : ℝ) ^ (k - 2 * (s : ℤ))⌉₊ : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.ceil_le.mpr hdiv_le)
    calc (⌈u / (2 : ℝ) ^ (k - 2 * (s : ℤ))⌉₊ : ℝ) * (2 : ℝ) ^ (k - 2 * (s : ℤ))
        ≤ ((2 ^ d : ℕ) : ℝ) * (2 : ℝ) ^ (k - 2 * (s : ℤ)) :=
          mul_le_mul_of_nonneg_right hceil_le hunit_pos.le
      _ = (2 : ℝ) ^ t := h2t.symm
  · positivity

/-- When `λ = 2^s` (`s ≥ 1`), rounding is idempotent: `r(r(u)) = r(u)`. -/
theorem roundVal_idempotent {s : ℕ} (hs : 1 ≤ s) {u : ℝ} (hu : 0 ≤ u) :
    roundVal (2 ^ s) (roundVal (2 ^ s) u) = roundVal (2 ^ s) u := by
  by_cases hpos : 0 < u
  · have hlam : 0 < 2 ^ s := Nat.pow_pos (by omega)
    set k := roundScaleExp (2 ^ s) u
    obtain ⟨hlo, hhi⟩ := roundScaleExp_spec hlam hpos
    have hr_pos : 0 < roundVal (2 ^ s) u := lt_of_lt_of_le hpos (le_roundVal hlam hu)
    have hu_le : u ≤ (2 : ℝ) ^ (k + 1 - (s : ℤ)) := by
      have hmul : ((2 ^ s : ℕ) : ℝ) * u ≤ ((2 ^ s : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1 - (s : ℤ)) := by
        calc ((2 ^ s : ℕ) : ℝ) * u ≤ (2 : ℝ) ^ (k + 1) := hhi
          _ = ((2 ^ s : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1 - (s : ℤ)) := by
            rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
            congr 1; omega
      exact le_of_mul_le_mul_left hmul (Nat.cast_pos.mpr hlam)
    have hr_le : roundVal (2 ^ s) u ≤ (2 : ℝ) ^ (k + 1 - (s : ℤ)) :=
      roundVal_le_zpow_two hs hu (k + 1 - s) hu_le
    have hk_eq : roundScaleExp (2 ^ s) (roundVal (2 ^ s) u) = k := by
      apply roundScaleExp_eq_of_bounds hlam hr_pos
      · exact lt_of_lt_of_le hlo
          (mul_le_mul_of_nonneg_left (le_roundVal hlam hu) (Nat.cast_nonneg _))
      · calc ((2 ^ s : ℕ) : ℝ) * roundVal (2 ^ s) u
            ≤ ((2 ^ s : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1 - (s : ℤ)) :=
              mul_le_mul_of_nonneg_left hr_le (Nat.cast_nonneg _)
          _ = (2 : ℝ) ^ (k + 1) := by
            rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
            congr 1; omega
    have hunit_pos : 0 < (((2 ^ s : ℕ) : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ k := by positivity
    have hr_eq : roundVal (2 ^ s) u =
        (⌈u / ((((2 ^ s : ℕ) : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ k)⌉₊ : ℝ) *
          ((((2 ^ s : ℕ) : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ k) := by
      unfold roundVal; rw [ite_eq_left hpos]
    have hlhs : roundVal (2 ^ s) (roundVal (2 ^ s) u) =
        (⌈roundVal (2 ^ s) u / ((((2 ^ s : ℕ) : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ k)⌉₊ : ℝ) *
          ((((2 ^ s : ℕ) : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ k) := by
      generalize roundVal (2 ^ s) u = r at hr_pos hk_eq ⊢
      unfold roundVal
      rw [ite_eq_left hr_pos, hk_eq]
    rw [hlhs, hr_eq, mul_div_cancel_right₀ _ hunit_pos.ne', Nat.ceil_natCast]
  · have hu0 : u = 0 := le_antisymm (not_lt.mp hpos) hu
    simp [hu0, roundVal_zero]

/-- When `λ = 2^s` (`s ≥ 1`), rounding is monotone on `[0, ∞)`. -/
theorem roundVal_mono {s : ℕ} (hs : 1 ≤ s) {u₁ u₂ : ℝ} (h1 : 0 ≤ u₁) (hle : u₁ ≤ u₂) :
    roundVal (2 ^ s) u₁ ≤ roundVal (2 ^ s) u₂ := by
  have hlam : 0 < 2 ^ s := Nat.pow_pos (by omega)
  by_cases hp1 : 0 < u₁
  · have hp2 : 0 < u₂ := lt_of_lt_of_le hp1 hle
    set k₁ := roundScaleExp (2 ^ s) u₁
    set k₂ := roundScaleExp (2 ^ s) u₂
    obtain ⟨hlo1, hhi1⟩ := roundScaleExp_spec hlam hp1
    obtain ⟨hlo2, hhi2⟩ := roundScaleExp_spec hlam hp2
    have hk_le : k₁ ≤ k₂ := by
      have h : (2 : ℝ) ^ k₁ < (2 : ℝ) ^ (k₂ + 1) :=
        lt_of_lt_of_le (lt_of_lt_of_le hlo1
          (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))) hhi2
      rw [← Real.rpow_intCast, ← Real.rpow_intCast] at h
      have := Int.cast_lt.mp ((Real.rpow_lt_rpow_left_iff one_lt_two).mp h)
      omega
    rcases hk_le.eq_or_lt with hkeq | hklt
    · have hr1 : roundVal (2 ^ s) u₁ =
          (⌈u₁ / ((((2 ^ s : ℕ) : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ k₁)⌉₊ : ℝ) *
            ((((2 ^ s : ℕ) : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ k₁) := by
        unfold roundVal; rw [ite_eq_left hp1]
      have hr2 : roundVal (2 ^ s) u₂ =
          (⌈u₂ / ((((2 ^ s : ℕ) : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ k₂)⌉₊ : ℝ) *
            ((((2 ^ s : ℕ) : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ k₂) := by
        unfold roundVal; rw [ite_eq_left hp2]
      rw [hr1, hr2, hkeq]
      have hunit : (0 : ℝ) < (((2 ^ s : ℕ) : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ k₂ := by positivity
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.ceil_mono (div_le_div_of_nonneg_right hle hunit.le))) hunit.le
    · have hu1_le : u₁ ≤ (2 : ℝ) ^ (k₁ + 1 - (s : ℤ)) := by
        have hmul : ((2 ^ s : ℕ) : ℝ) * u₁ ≤ ((2 ^ s : ℕ) : ℝ) * (2 : ℝ) ^ (k₁ + 1 - (s : ℤ)) := by
          calc ((2 ^ s : ℕ) : ℝ) * u₁ ≤ (2 : ℝ) ^ (k₁ + 1) := hhi1
            _ = ((2 ^ s : ℕ) : ℝ) * (2 : ℝ) ^ (k₁ + 1 - (s : ℤ)) := by
              rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
              congr 1; omega
        exact le_of_mul_le_mul_left hmul (Nat.cast_pos.mpr hlam)
      have hpow_le : (2 : ℝ) ^ (k₁ + 1 - (s : ℤ)) ≤ (2 : ℝ) ^ (k₂ - (s : ℤ)) := by
        rw [← Real.rpow_intCast, ← Real.rpow_intCast]
        have hexp : k₁ + 1 - (s : ℤ) ≤ k₂ - s := by omega
        exact Real.rpow_le_rpow_of_exponent_le one_lt_two.le (by exact_mod_cast hexp)
      have h2_lt : (2 : ℝ) ^ (k₂ - (s : ℤ)) < u₂ := by
        have hmul : ((2 ^ s : ℕ) : ℝ) * (2 : ℝ) ^ (k₂ - (s : ℤ)) < ((2 ^ s : ℕ) : ℝ) * u₂ := by
          calc ((2 ^ s : ℕ) : ℝ) * (2 : ℝ) ^ (k₂ - (s : ℤ))
              = (2 : ℝ) ^ k₂ := by
                rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
                congr 1; omega
            _ < ((2 ^ s : ℕ) : ℝ) * u₂ := hlo2
        exact lt_of_mul_lt_mul_left hmul (Nat.cast_nonneg _)
      exact (roundVal_le_zpow_two hs h1 _ hu1_le).trans
        (hpow_le.trans (h2_lt.le.trans (le_roundVal hlam (h1.trans hle))))
  · have hu1 : u₁ = 0 := le_antisymm (not_lt.mp hp1) h1
    rw [hu1, roundVal_zero]
    exact (h1.trans hle).trans (le_roundVal hlam (h1.trans hle))

/-- Key grid property for `λ = 2^s`: whenever `(2^s)⁻¹ * 2^t < u ≤ 2^t`, `r(u)` is an exact
integer multiple `i * ((2^s)⁻¹)^2 * 2^t` with `2^s < i ≤ (2^s)^2`. -/
theorem roundVal_eq_grid_of_bounds {s : ℕ} (hs : 1 ≤ s) {t : ℤ} {u : ℝ}
    (hlo : ((2 ^ s : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ t < u) (hhi : u ≤ (2 : ℝ) ^ t) :
    ∃ i : ℕ, 2 ^ s < i ∧ i ≤ (2 ^ s) ^ 2 ∧
      roundVal (2 ^ s) u = (i : ℝ) * (((2 ^ s : ℕ) : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ t := by
  have hlam : 0 < 2 ^ s := Nat.pow_pos (by omega)
  have hu : 0 < u := lt_trans (by positivity) hlo
  set k := roundScaleExp (2 ^ s) u
  have hspec := roundScaleExp_spec hlam hu
  have ht_le_k : t ≤ k := by
    have hmul : (2 : ℝ) ^ t < (2 : ℝ) ^ (k + 1) := by
      have h1 : (2 : ℝ) ^ t < ((2 ^ s : ℕ) : ℝ) * u := by
        have := mul_lt_mul_of_pos_left hlo (Nat.cast_pos.mpr hlam)
        rwa [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hlam.ne'), one_mul] at this
      exact lt_of_lt_of_le h1 hspec.2
    rw [← Real.rpow_intCast, ← Real.rpow_intCast] at hmul
    have := Int.cast_lt.mp ((Real.rpow_lt_rpow_left_iff one_lt_two).mp hmul)
    omega
  set d : ℕ := (k - t).toNat
  have hd : t + (d : ℤ) = k := by omega
  set unit := (((2 ^ s : ℕ) : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ k
  set grid := (((2 ^ s : ℕ) : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ t
  have hgrid_pos : 0 < grid := by positivity
  have hunit_eq : unit = ((2 ^ d : ℕ) : ℝ) * grid := by
    have h2k : (2 : ℝ) ^ k = ((2 ^ d : ℕ) : ℝ) * (2 : ℝ) ^ t := by
      rw [← hd, zpow_add₀ two_ne_zero, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
    simp only [unit, grid, h2k]; ring
  let i : ℕ := ⌈u / unit⌉₊ * 2 ^ d
  have hreq : roundVal (2 ^ s) u = (i : ℝ) * (((2 ^ s : ℕ) : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ t := by
    unfold roundVal
    rw [ite_eq_left hu]
    change (⌈u / unit⌉₊ : ℝ) * unit = _
    have hmul : (⌈u / unit⌉₊ : ℝ) * unit = (⌈u / unit⌉₊ : ℝ) * (((2 ^ d : ℕ) : ℝ) * grid) :=
      congrArg ((⌈u / unit⌉₊ : ℝ) * ·) hunit_eq
    rw [hmul]
    simp only [i, Nat.cast_mul, grid]
    ring
  have hgt : 2 ^ s < i := by
    have h1 : ((2 ^ s : ℕ) : ℝ) * grid < (i : ℝ) * grid := by
      have hgl : ((2 ^ s : ℕ) : ℝ) * grid = ((2 ^ s : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ t := by
        simp only [grid]; field_simp [Nat.cast_ne_zero.mpr hlam.ne']
      rw [hgl]
      have hgr : (i : ℝ) * grid = roundVal (2 ^ s) u := by rw [hreq]; simp only [grid]; ring
      rw [hgr]
      exact lt_of_lt_of_le hlo (le_roundVal hlam hu.le)
    exact Nat.cast_lt.mp (lt_of_mul_lt_mul_right h1 hgrid_pos.le)
  have hle_sq : i ≤ (2 ^ s) ^ 2 := by
    have h1 : (i : ℝ) * grid ≤ (((2 ^ s) ^ 2 : ℕ) : ℝ) * grid := by
      have hgl : (i : ℝ) * grid = roundVal (2 ^ s) u := by rw [hreq]; simp only [grid]; ring
      have hgr : (((2 ^ s) ^ 2 : ℕ) : ℝ) * grid = (2 : ℝ) ^ t := by
        simp only [grid, Nat.cast_pow]; field_simp [Nat.cast_ne_zero.mpr hlam.ne']
      rw [hgl, hgr]
      exact roundVal_le_zpow_two hs hu.le t hhi
    exact Nat.cast_le.mp (le_of_mul_le_mul_right h1 hgrid_pos)
  exact ⟨i, hgt, hle_sq, hreq⟩

/-- When `λ = 2^s` (`s ≥ 1`), `u ≤ (2^s)⁻¹ * 2^t` implies `r(u) ≤ (2^s)⁻¹ * 2^t`. -/
theorem roundVal_le_delta_zpow {s : ℕ} (hs : 1 ≤ s) {t : ℤ} {u : ℝ} (hu : 0 ≤ u)
    (hle : u ≤ ((2 ^ s : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ t) :
    roundVal (2 ^ s) u ≤ ((2 ^ s : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ t := by
  have hrew : ((2 ^ s : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ t = (2 : ℝ) ^ (t - (s : ℤ)) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ two_ne_zero]
    congr 1; omega
  rw [hrew] at hle ⊢
  exact roundVal_le_zpow_two hs hu (t - s) hle

/-! ### Definition 3 (`def:configs`, `main.tex:226`): Configurations and Principal Configurations -/

/-- Value of a scale `w : Option ℤ`: `none` represents `0`, `some t` represents `2^t`. -/
@[expose] noncomputable def scaleVal : Option ℤ → ℝ
  | none => 0
  | some t => (2 : ℝ) ^ t

/-- Value of `scaleVal none`. -/
@[simp] theorem scaleVal_none : scaleVal none = 0 := rfl

/-- Value of `scaleVal (some t)`. -/
@[simp] theorem scaleVal_some (t : ℤ) : scaleVal (some t) = (2 : ℝ) ^ t := rfl

/-- Nonnegativity of `scaleVal`. -/
theorem scaleVal_nonneg (w : Option ℤ) : 0 ≤ scaleVal w := by
  cases w with
  | none => exact le_rfl
  | some t => simp only [scaleVal]; positivity

/-- Strict monotonicity of `scaleVal` with respect to the order on `Option ℤ`. -/
theorem scaleVal_le_iff {w₁ w₂ : Option ℤ} : scaleVal w₁ ≤ scaleVal w₂ ↔ w₁ ≤ w₂ := by
  cases w₁ with
  | none =>
    cases w₂ with
    | none => simp [scaleVal]
    | some t₂ =>
      simp only [scaleVal]
      exact ⟨fun _ => Option.none_le, fun _ => by positivity⟩
  | some t₁ =>
    cases w₂ with
    | none =>
      simp only [scaleVal]
      constructor
      · intro h; exfalso; exact not_lt_of_ge h (zpow_pos two_pos t₁)
      · intro h; exact absurd h (by simp)
    | some t₂ =>
      simp only [scaleVal]
      rw [Option.some_le_some, ← Real.rpow_intCast, ← Real.rpow_intCast,
        Real.rpow_le_rpow_left_iff one_lt_two, Int.cast_le]

/-- Number of coordinate entries in a configuration vector `(m_λ, m_{λ+1}, ..., m_{λ^2})`. -/
@[expose] def configDim (lam : ℕ) : ℕ := lam * lam - lam + 1

/-- `configDim lam` is always positive. -/
theorem configDim_pos (lam : ℕ) : 0 < configDim lam := Nat.succ_pos _

/-- Index bound characterization for `configDim lam`. -/
theorem lt_configDim_iff {lam i : ℕ} :
    i < configDim lam ↔ lam + i ≤ lam * lam := by
  have hle : lam ≤ lam * lam := Nat.le_mul_self lam
  unfold configDim; omega

/-- Upper bound `configDim lam + 1 ≤ lam * lam` for `2 ≤ lam`. -/
theorem configDim_add_one_le {lam : ℕ} (h : 2 ≤ lam) : configDim lam + 1 ≤ lam * lam := by
  have h2 : 2 * lam ≤ lam * lam := Nat.mul_le_mul_right lam h
  unfold configDim; omega

/-- Upper bound `configDim lam ≤ lam * lam` for `1 ≤ lam`. -/
theorem configDim_le_sq {lam : ℕ} (h : 1 ≤ lam) : configDim lam ≤ lam * lam := by
  have h1 : lam ≤ lam * lam := Nat.le_mul_self lam
  unfold configDim; omega

/-- A configuration `(w, m)` with scale `w ∈ {0} ∪ {2^t : t ∈ ℤ}` and nonnegative integer counts
`m_λ, ..., m_{λ^2}` (`def:configs`, `main.tex:228`). Index `idx : Fin (configDim lam)` corresponds
to value index `lam + idx.val`. -/
@[ext]
structure Config (lam : ℕ) where
  /-- Scale `w` (`none` for `0`, `some t` for `2^t`). -/
  scale : Option ℤ
  /-- Multiplicity vector `(m_λ, m_{λ+1}, ..., m_{λ^2})`. -/
  counts : Fin (configDim lam) → ℕ
  deriving DecidableEq

/-- Coordinate-wise partial order on configuration count vectors. -/
@[expose] def Config.countsLe {lam : ℕ} (c₁ c₂ : Config lam) : Prop :=
  ∀ idx : Fin (configDim lam), c₁.counts idx ≤ c₂.counts idx

instance instDecidableCountsLe {lam : ℕ} (c₁ c₂ : Config lam) :
    Decidable (c₁.countsLe c₂) :=
  inferInstanceAs (Decidable (∀ idx : Fin (configDim lam), c₁.counts idx ≤ c₂.counts idx))

/-- Value `V(w, m) = ∑_{i=λ}^{λ^2} m_i * i * δ^2 * w` of a configuration (`main.tex:229`). -/
@[expose] noncomputable def configValue (lam : ℕ) (c : Config lam) : ℝ :=
  ∑ idx : Fin (configDim lam),
    (c.counts idx : ℝ) * ((lam + idx.val : ℕ) : ℝ) * (((lam : ℝ)⁻¹) ^ 2 * scaleVal c.scale)

/-- Value of a configuration with scale `none` is `0`. -/
@[simp] theorem configValue_scale_none {lam : ℕ} (m : Fin (configDim lam) → ℕ) :
    configValue lam ⟨none, m⟩ = 0 := by
  simp [configValue]

/-- Difference value `V(w, m' - m) = V(w, m') - V(w, m)` (allowing signed small-good
differences without `ℕ` truncation). -/
@[expose] noncomputable def configDiffValue (lam : ℕ) (w : Option ℤ)
    (m₁ m₂ : Fin (configDim lam) → ℕ) : ℝ :=
  configValue lam ⟨w, m₂⟩ - configValue lam ⟨w, m₁⟩

/-- Self-difference of any configuration count vector is `0`. -/
@[simp] theorem configDiffValue_self (lam : ℕ) (w : Option ℤ)
    (m : Fin (configDim lam) → ℕ) : configDiffValue lam w m m = 0 := by
  unfold configDiffValue; ring

/-- Difference value at scale `none` is `0`. -/
@[simp] theorem configDiffValue_none (lam : ℕ) (m₁ m₂ : Fin (configDim lam) → ℕ) :
    configDiffValue lam none m₁ m₂ = 0 := by
  unfold configDiffValue; simp

/-- Decomposition of `configValue lam ⟨some t, m⟩` into the small-good term (`idx = 0`) plus the
sum over positive-index buckets (`0 < idx.val`). -/
theorem configValue_some_split {lam : ℕ} (hlam : 0 < lam) (t : ℤ)
    (m : Fin (configDim lam) → ℕ) :
    configValue lam ⟨some t, m⟩ =
      (m ⟨0, configDim_pos lam⟩ : ℝ) * ((lam : ℝ)⁻¹ * (2 : ℝ) ^ t) +
      ∑ idx ∈ Finset.univ.erase (⟨0, configDim_pos lam⟩ : Fin (configDim lam)),
        (m idx : ℝ) * ((lam + idx.val : ℕ) : ℝ) * (((lam : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ t) := by
  have hlamR : (lam : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hlam.ne'
  unfold configValue
  dsimp only [scaleVal_some]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, configDim_pos lam⟩ : Fin _))]
  simp only [Nat.add_zero]
  congr 1
  field_simp [hlamR]

/-- Decomposition of `configDiffValue lam (some t) m₁ m₂` into the small-good difference plus
positive-index bucket differences. -/
theorem configDiffValue_some_split {lam : ℕ} (hlam : 0 < lam) (t : ℤ)
    (m₁ m₂ : Fin (configDim lam) → ℕ) :
    configDiffValue lam (some t) m₁ m₂ =
      ((m₂ ⟨0, configDim_pos lam⟩ : ℝ) - (m₁ ⟨0, configDim_pos lam⟩ : ℝ)) *
        ((lam : ℝ)⁻¹ * (2 : ℝ) ^ t) +
      ∑ idx ∈ Finset.univ.erase (⟨0, configDim_pos lam⟩ : Fin (configDim lam)),
        ((m₂ idx : ℝ) - (m₁ idx : ℝ)) * ((lam + idx.val : ℕ) : ℝ) *
          (((lam : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ t) := by
  unfold configDiffValue
  rw [configValue_some_split hlam t m₂, configValue_some_split hlam t m₁]
  have hsub :
      (∑ idx ∈ Finset.univ.erase (⟨0, configDim_pos lam⟩ : Fin (configDim lam)),
          (m₂ idx : ℝ) * ((lam + idx.val : ℕ) : ℝ) * (((lam : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ t)) -
      (∑ idx ∈ Finset.univ.erase (⟨0, configDim_pos lam⟩ : Fin (configDim lam)),
          (m₁ idx : ℝ) * ((lam + idx.val : ℕ) : ℝ) * (((lam : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ t)) =
      ∑ idx ∈ Finset.univ.erase (⟨0, configDim_pos lam⟩ : Fin (configDim lam)),
        ((m₂ idx : ℝ) - (m₁ idx : ℝ)) * ((lam + idx.val : ℕ) : ℝ) *
          (((lam : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ t) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun idx _ => by ring
  linarith

/-- Total value `V(A) = ∑_{j ∈ A} u_j` of a set of goods `A` (`main.tex:229`). -/
@[expose] def setVal {m : ℕ} (u : Fin m → ℝ) (A : Finset (Fin m)) : ℝ :=
  ∑ j ∈ A, u j

/-- `setVal` of the empty set is `0`. -/
@[simp] theorem setVal_empty {m : ℕ} (u : Fin m → ℝ) : setVal u ∅ = 0 := by
  simp [setVal]

/-- `setVal u S` agrees with the bundle valuation of `WeightedInstance.ofIdentical`. -/
theorem ofIdentical_val_eq_setVal {n m : ℕ} (u : Fin m → ℝ) (hu : ∀ j, 0 ≤ u j)
    (η : Fin n → ℝ) (hη : ∀ i, 0 < η i) (i : Fin n) (S : Finset (Fin m)) :
    (WeightedInstance.ofIdentical u hu η hη).val.val i S = setVal u S := by
  simp [setVal]

/-- Total rounded value `Vr(A) = ∑_{j ∈ A} r(u_j)` of a set of goods `A` (`main.tex:229`). -/
@[expose] noncomputable def setRoundedVal {m : ℕ} (lam : ℕ) (u : Fin m → ℝ)
    (A : Finset (Fin m)) : ℝ :=
  ∑ j ∈ A, roundVal lam (u j)

/-- `setRoundedVal` of the empty set is `0`. -/
@[simp] theorem setRoundedVal_empty {m : ℕ} (lam : ℕ) (u : Fin m → ℝ) :
    setRoundedVal lam u ∅ = 0 := by
  simp [setRoundedVal]

/-- `setRoundedVal` after inserting a fresh good `a ∉ A`. -/
theorem setRoundedVal_insert {m : ℕ} (lam : ℕ) (u : Fin m → ℝ) {a : Fin m}
    {A : Finset (Fin m)} (ha : a ∉ A) :
    setRoundedVal lam u (insert a A) = roundVal lam (u a) + setRoundedVal lam u A := by
  unfold setRoundedVal; exact Finset.sum_insert ha

/-- `setRoundedVal` over a disjoint union splits additively. -/
theorem setRoundedVal_union {m : ℕ} (lam : ℕ) (u : Fin m → ℝ) {A B : Finset (Fin m)}
    (hdisj : Disjoint A B) :
    setRoundedVal lam u (A ∪ B) = setRoundedVal lam u A + setRoundedVal lam u B := by
  unfold setRoundedVal; exact Finset.sum_union hdisj

/-- `setRoundedVal` on `A ⊆ B` splits as `Vr(A) + Vr(B \ A) = Vr(B)`. -/
theorem setRoundedVal_add_sdiff {m : ℕ} (lam : ℕ) (u : Fin m → ℝ) {A B : Finset (Fin m)}
    (hAB : A ⊆ B) :
    setRoundedVal lam u A + setRoundedVal lam u (B \ A) = setRoundedVal lam u B := by
  unfold setRoundedVal; rw [add_comm, Finset.sum_sdiff hAB]

/-- `setRoundedVal` over a pairwise disjoint indexed family of sets splits as a sum. -/
theorem setRoundedVal_biUnion {ι : Type*} {m : ℕ} (lam : ℕ) (u : Fin m → ℝ)
    {s : Finset ι} {f : ι → Finset (Fin m)}
    (hdisj : Set.PairwiseDisjoint (s : Set ι) f) :
    setRoundedVal lam u (s.biUnion f) = ∑ x ∈ s, setRoundedVal lam u (f x) := by
  unfold setRoundedVal; exact Finset.sum_biUnion hdisj

/-- `setVal u A ≤ setRoundedVal lam u A` for nonnegative `u` and `lam > 0`. -/
theorem setVal_le_setRoundedVal {m : ℕ} {lam : ℕ} (hlam : 0 < lam) {u : Fin m → ℝ}
    (hu : ∀ j, 0 ≤ u j) (A : Finset (Fin m)) :
    setVal u A ≤ setRoundedVal lam u A :=
  Finset.sum_le_sum fun j _ => le_roundVal hlam (hu j)

/-- For nonempty `A` and `u > 0`, `setRoundedVal lam u A < (1 + 1/lam) * setVal u A`. -/
theorem setRoundedVal_lt_mul_setVal {m : ℕ} {lam : ℕ} (hlam : 0 < lam) {u : Fin m → ℝ}
    (hu : ∀ j, 0 < u j) {A : Finset (Fin m)} (hA : A.Nonempty) :
    setRoundedVal lam u A < (1 + (lam : ℝ)⁻¹) * setVal u A := by
  unfold setRoundedVal setVal
  rw [Finset.mul_sum]
  exact Finset.sum_lt_sum_of_nonempty hA fun j _ => roundVal_lt_mul hlam (hu j)

/-- Monotonicity of `setRoundedVal` on subsets for nonnegative `u`. -/
theorem setRoundedVal_mono {m : ℕ} {lam : ℕ} (hlam : 0 < lam) {u : Fin m → ℝ}
    (hu : ∀ j, 0 ≤ u j) {A B : Finset (Fin m)} (hAB : A ⊆ B) :
    setRoundedVal lam u A ≤ setRoundedVal lam u B :=
  Finset.sum_le_sum_of_subset_of_nonneg hAB fun j _ _ => (hu j).trans (le_roundVal hlam (hu j))

/-- Set of small goods `A(w) = {j ∈ A : u_j ≤ δ w}` with respect to `w = 2^t` (`main.tex:230`). -/
@[expose] noncomputable def smallGoods {m : ℕ} (lam : ℕ) (u : Fin m → ℝ) (t : ℤ)
    (A : Finset (Fin m)) : Finset (Fin m) :=
  have := Classical.decPred fun j : Fin m => u j ≤ (lam : ℝ)⁻¹ * (2 : ℝ) ^ t
  A.filter fun j => u j ≤ (lam : ℝ)⁻¹ * (2 : ℝ) ^ t

/-- Membership characterization for `smallGoods`. -/
@[simp] theorem mem_smallGoods_iff {m : ℕ} {lam : ℕ} {u : Fin m → ℝ} {t : ℤ}
    {A : Finset (Fin m)} {j : Fin m} :
    j ∈ smallGoods lam u t A ↔ j ∈ A ∧ u j ≤ (lam : ℝ)⁻¹ * (2 : ℝ) ^ t := by
  unfold smallGoods; exact Finset.mem_filter

/-- `smallGoods` of the empty set is empty. -/
@[simp] theorem smallGoods_empty {m : ℕ} (lam : ℕ) (u : Fin m → ℝ) (t : ℤ) :
    smallGoods lam u t ∅ = ∅ := by
  ext j; simp

/-- `smallGoods` is always a subset of `A`. -/
theorem smallGoods_subset {m : ℕ} (lam : ℕ) (u : Fin m → ℝ) (t : ℤ) (A : Finset (Fin m)) :
    smallGoods lam u t A ⊆ A := fun _ hj => (mem_smallGoods_iff.mp hj).1

/-- Set of goods in `A` whose rounded value equals `(lam + idx) * δ^2 * 2^t`. -/
@[expose] noncomputable def bucketGoods {m : ℕ} (lam : ℕ) (u : Fin m → ℝ) (t : ℤ)
    (idx : Fin (configDim lam)) (A : Finset (Fin m)) : Finset (Fin m) :=
  have := Classical.decPred fun j : Fin m =>
    roundVal lam (u j) = ((lam + idx.val : ℕ) : ℝ) * (((lam : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ t)
  A.filter fun j =>
    roundVal lam (u j) = ((lam + idx.val : ℕ) : ℝ) * (((lam : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ t)

/-- Membership characterization for `bucketGoods`. -/
@[simp] theorem mem_bucketGoods_iff {m : ℕ} {lam : ℕ} {u : Fin m → ℝ} {t : ℤ}
    {idx : Fin (configDim lam)} {A : Finset (Fin m)} {j : Fin m} :
    j ∈ bucketGoods lam u t idx A ↔
      j ∈ A ∧
        roundVal lam (u j) = ((lam + idx.val : ℕ) : ℝ) * (((lam : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ t) := by
  unfold bucketGoods; exact Finset.mem_filter

/-- `bucketGoods` of the empty set is empty. -/
@[simp] theorem bucketGoods_empty {m : ℕ} (lam : ℕ) (u : Fin m → ℝ) (t : ℤ)
    (idx : Fin (configDim lam)) : bucketGoods lam u t idx ∅ = ∅ := by
  ext j; simp

/-- `bucketGoods` is always a subset of `A`. -/
theorem bucketGoods_subset {m : ℕ} (lam : ℕ) (u : Fin m → ℝ) (t : ℤ)
    (idx : Fin (configDim lam)) (A : Finset (Fin m)) : bucketGoods lam u t idx A ⊆ A :=
  fun _ hj => (mem_bucketGoods_iff.mp hj).1

/-- Rounded value of a single bucket equals cardinality times its grid value. -/
theorem setRoundedVal_bucketGoods {m : ℕ} (lam : ℕ) (u : Fin m → ℝ) (t : ℤ)
    (idx : Fin (configDim lam)) (A : Finset (Fin m)) :
    setRoundedVal lam u (bucketGoods lam u t idx A) =
      ((bucketGoods lam u t idx A).card : ℝ) *
        ((lam + idx.val : ℕ) : ℝ) * (((lam : ℝ)⁻¹) ^ 2 * (2 : ℝ) ^ t) := by
  unfold setRoundedVal
  rw [Finset.sum_congr rfl fun j hj => (mem_bucketGoods_iff.mp hj).2, Finset.sum_const,
    nsmul_eq_mul, mul_assoc]

/-- **Definition 3** (`def:configs`, `main.tex:231-236`): Configuration `c = (w, m)` *represents*
a set of goods `A ⊆ M`. -/
@[expose] def Represents {m : ℕ} (lam : ℕ) (u : Fin m → ℝ) (c : Config lam)
    (A : Finset (Fin m)) : Prop :=
  match c.scale with
  | none => A = ∅ ∧ ∀ idx, c.counts idx = 0
  | some t =>
    (∀ j ∈ A, u j ≤ (2 : ℝ) ^ t) ∧
    (∀ idx : Fin (configDim lam), 0 < idx.val →
      c.counts idx = (bucketGoods lam u t idx A).card) ∧
    |setRoundedVal lam u (smallGoods lam u t A) -
      (c.counts ⟨0, Nat.succ_pos _⟩ : ℝ) * ((lam : ℝ)⁻¹ * (2 : ℝ) ^ t)| <
      (lam : ℝ)⁻¹ * (2 : ℝ) ^ t

/-- Characterization of `Represents` when `c.scale = none`. -/
theorem represents_none_iff {m : ℕ} {lam : ℕ} {u : Fin m → ℝ} {c : Config lam}
    {A : Finset (Fin m)} (h : c.scale = none) :
    Represents lam u c A ↔ A = ∅ ∧ ∀ idx, c.counts idx = 0 := by
  unfold Represents; rw [h]

/-- Characterization of `Represents` when `c.scale = some t`. -/
theorem represents_some_iff {m : ℕ} {lam : ℕ} {u : Fin m → ℝ} {c : Config lam}
    {A : Finset (Fin m)} {t : ℤ} (h : c.scale = some t) :
    Represents lam u c A ↔
      (∀ j ∈ A, u j ≤ (2 : ℝ) ^ t) ∧
      (∀ idx : Fin (configDim lam), 0 < idx.val →
        c.counts idx = (bucketGoods lam u t idx A).card) ∧
      |setRoundedVal lam u (smallGoods lam u t A) -
        (c.counts ⟨0, Nat.succ_pos _⟩ : ℝ) * ((lam : ℝ)⁻¹ * (2 : ℝ) ^ t)| <
        (lam : ℝ)⁻¹ * (2 : ℝ) ^ t := by
  unfold Represents; rw [h]

/-- Smallest scale `w ∈ {0} ∪ {2^t}` bounding all goods in `A`: `none` if `A = ∅`, else
`some t` where `t = ⌈log_2 (max_{j ∈ A} u_j)⌉`. -/
@[expose] noncomputable def principalScale {m : ℕ} (u : Fin m → ℝ) (A : Finset (Fin m)) :
    Option ℤ :=
  if hne : A.Nonempty then
    some ⌈Real.logb 2 ((A.image u).max' (hne.image u))⌉
  else
    none

/-- For `u > 0` and nonempty `A`, `principalScale u A = some t` satisfies
`∀ j ∈ A, u j ≤ 2^t` and `∃ j ∈ A, 2^(t - 1) < u j`. -/
theorem principalScale_spec {m : ℕ} {u : Fin m → ℝ} (hu : ∀ j, 0 < u j)
    {A : Finset (Fin m)} (hne : A.Nonempty) :
    ∃ t : ℤ, principalScale u A = some t ∧
      (∀ j ∈ A, u j ≤ (2 : ℝ) ^ t) ∧
      (∃ j ∈ A, (2 : ℝ) ^ (t - 1) < u j) := by
  classical
  let M := (A.image u).max' (hne.image u)
  obtain ⟨j₀, hj₀, hM_eq⟩ := Finset.mem_image.mp (Finset.max'_mem (A.image u) (hne.image u))
  have hM_eq' : u j₀ = M := hM_eq
  have hM_pos : 0 < M := hM_eq' ▸ hu j₀
  let t : ℤ := ⌈Real.logb 2 M⌉
  refine ⟨t, by simp [principalScale, hne, M, t], ?_, ⟨j₀, hj₀, ?_⟩⟩
  · intro j hj
    have hjM : u j ≤ M := Finset.le_max' (A.image u) (u j) (Finset.mem_image_of_mem u hj)
    have hMle : M ≤ (2 : ℝ) ^ t := by
      rw [← Real.rpow_intCast, ← Real.rpow_logb two_pos one_lt_two.ne' hM_pos]
      exact Real.rpow_le_rpow_of_exponent_le one_lt_two.le (Int.le_ceil _)
    exact hjM.trans hMle
  · rw [hM_eq', ← Real.rpow_intCast, ← Real.rpow_logb two_pos one_lt_two.ne' hM_pos]
    apply Real.rpow_lt_rpow_of_exponent_lt one_lt_two
    push_cast
    linarith [Int.ceil_lt_add_one (Real.logb 2 M)]

/-- Upper configuration representing `A` at fixed scale `some t` (choosing the ceiling count for
small goods). -/
@[expose] noncomputable def upperConfigAt {m : ℕ} (lam : ℕ) (u : Fin m → ℝ) (t : ℤ)
    (A : Finset (Fin m)) : Config lam where
  scale := some t
  counts idx :=
    if idx.val = 0 then
      ⌈setRoundedVal lam u (smallGoods lam u t A) / ((lam : ℝ)⁻¹ * (2 : ℝ) ^ t)⌉₊
    else
      (bucketGoods lam u t idx A).card

/-- Scale field of `upperConfigAt`. -/
@[simp] theorem upperConfigAt_scale {m : ℕ} (lam : ℕ) (u : Fin m → ℝ) (t : ℤ)
    (A : Finset (Fin m)) : (upperConfigAt lam u t A).scale = some t := rfl

/-- Small-good count (`idx = 0`) of `upperConfigAt`. -/
@[simp] theorem upperConfigAt_counts_zero {m : ℕ} (lam : ℕ) (u : Fin m → ℝ) (t : ℤ)
    (A : Finset (Fin m)) :
    (upperConfigAt lam u t A).counts ⟨0, Nat.succ_pos _⟩ =
      ⌈setRoundedVal lam u (smallGoods lam u t A) / ((lam : ℝ)⁻¹ * (2 : ℝ) ^ t)⌉₊ := by
  simp [upperConfigAt]

/-- Bucket count (`0 < idx.val`) of `upperConfigAt`. -/
theorem upperConfigAt_counts_pos {m : ℕ} (lam : ℕ) (u : Fin m → ℝ) (t : ℤ)
    (A : Finset (Fin m)) {idx : Fin (configDim lam)} (h : 0 < idx.val) :
    (upperConfigAt lam u t A).counts idx = (bucketGoods lam u t idx A).card := by
  simp [upperConfigAt, h.ne']

/-- `upperConfigAt` represents `A` whenever `∀ j ∈ A, u j ≤ 2^t`. -/
theorem represents_upperConfigAt {m : ℕ} {lam : ℕ} (hlam : 0 < lam) {u : Fin m → ℝ}
    (hu : ∀ j, 0 ≤ u j) {t : ℤ} {A : Finset (Fin m)} (hbdd : ∀ j ∈ A, u j ≤ (2 : ℝ) ^ t) :
    Represents lam u (upperConfigAt lam u t A) A := by
  refine ⟨hbdd, fun idx hidx => by simp [upperConfigAt, hidx.ne'], ?_⟩
  simp only [upperConfigAt, ↓reduceIte]
  set dw := (lam : ℝ)⁻¹ * (2 : ℝ) ^ t
  have hdw : 0 < dw := by have : (0 : ℝ) < lam := Nat.cast_pos.mpr hlam; positivity
  set s := setRoundedVal lam u (smallGoods lam u t A)
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun j _ => (hu j).trans (le_roundVal hlam (hu j))
  have hlo : s ≤ (⌈s / dw⌉₊ : ℝ) * dw := (div_le_iff₀ hdw).mp (Nat.le_ceil _)
  have hhi : (⌈s / dw⌉₊ : ℝ) * dw < s + dw := by
    have hlt := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hs0 hdw.le)) hdw
    rwa [add_mul, div_mul_cancel₀ _ hdw.ne', one_mul] at hlt
  rw [abs_lt]
  constructor <;> linarith

/-- **Principal configuration** `α(A)` of a set of goods `A ⊆ M` (`def:configs`,
`main.tex:237`). -/
@[expose] noncomputable def principalConfig {m : ℕ} (lam : ℕ) (u : Fin m → ℝ)
    (A : Finset (Fin m)) : Config lam :=
  match principalScale u A with
  | none => ⟨none, fun _ => 0⟩
  | some t => upperConfigAt lam u t A

/-- The scale of `principalConfig lam u A` is `principalScale u A`. -/
@[simp] theorem principalConfig_scale {m : ℕ} (lam : ℕ) (u : Fin m → ℝ) (A : Finset (Fin m)) :
    (principalConfig lam u A).scale = principalScale u A := by
  unfold principalConfig; cases principalScale u A <;> rfl

/-- When `principalScale u A = some t`, `principalConfig lam u A = upperConfigAt lam u t A`. -/
theorem principalConfig_eq_upperConfigAt {m : ℕ} (lam : ℕ) {u : Fin m → ℝ} {A : Finset (Fin m)}
    {t : ℤ} (ht : principalScale u A = some t) :
    principalConfig lam u A = upperConfigAt lam u t A := by
  unfold principalConfig; rw [ht]

/-- When `principalScale u A = none`, `principalConfig lam u A = ⟨none, fun _ => 0⟩`. -/
theorem principalConfig_eq_none {m : ℕ} (lam : ℕ) {u : Fin m → ℝ} {A : Finset (Fin m)}
    (ht : principalScale u A = none) :
    principalConfig lam u A = ⟨none, fun _ => 0⟩ := by
  unfold principalConfig; rw [ht]

/-- Predicate asserting that `c` is a *principal configuration*, i.e., `c = α(A)` for some
`A ⊆ M` (`def:configs`, `main.tex:238`). -/
@[expose] def IsPrincipalConfig {m : ℕ} (lam : ℕ) (u : Fin m → ℝ) (c : Config lam) : Prop :=
  ∃ A : Finset (Fin m), c = principalConfig lam u A

/-- Every principal configuration `α(A)` represents `A`. -/
theorem represents_principalConfig {m : ℕ} {lam : ℕ} (hlam : 0 < lam) {u : Fin m → ℝ}
    (hu : ∀ j, 0 < u j) (A : Finset (Fin m)) :
    Represents lam u (principalConfig lam u A) A := by
  by_cases hne : A.Nonempty
  · obtain ⟨t, ht, hbdd, _⟩ := principalScale_spec hu hne
    unfold principalConfig
    rw [ht]
    exact represents_upperConfigAt hlam (fun j => (hu j).le) hbdd
  · have hemp : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hps : principalScale u A = none := by simp [principalScale, hne]
    unfold principalConfig
    rw [hps]
    exact ⟨hemp, fun _ => rfl⟩

/-- `principalConfig lam u ∅` has scale `none` and all zero counts. -/
theorem principalConfig_empty {m : ℕ} (lam : ℕ) (u : Fin m → ℝ) :
    principalConfig lam u ∅ = ⟨none, fun _ => 0⟩ := by
  simp [principalConfig, principalScale]

/-- Monotonicity of `principalScale`: `A ⊆ B → principalScale u A ≤ principalScale u B`. -/
theorem principalScale_mono {m : ℕ} {u : Fin m → ℝ} (hu : ∀ j, 0 < u j)
    {A B : Finset (Fin m)} (hAB : A ⊆ B) :
    principalScale u A ≤ principalScale u B := by
  by_cases hA : A.Nonempty
  · have hB : B.Nonempty := hA.mono hAB
    obtain ⟨tA, htA, _, j, hjA, hgt⟩ := principalScale_spec hu hA
    obtain ⟨tB, htB, hbddB, _⟩ := principalScale_spec hu hB
    rw [htA, htB, Option.some_le_some]
    have hlt : (2 : ℝ) ^ (tA - 1) < (2 : ℝ) ^ tB := lt_of_lt_of_le hgt (hbddB j (hAB hjA))
    rw [← Real.rpow_intCast, ← Real.rpow_intCast, Real.rpow_lt_rpow_left_iff one_lt_two] at hlt
    have := Int.cast_lt.mp hlt
    omega
  · simp [principalScale, hA]


end Papers.arxiv_2112_10199
