module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo Campos, Matthew Coulson, Oriol
   Serra, Maximilian Wötzel, "The Typical Approximate Structure of Sets with Bounded Sumset",
   arXiv:2108.06253, https://arxiv.org/abs/2108.06253, DOI: https://doi.org/10.1137/22m1511801.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06253.ContainerMultiRound
public import Papers.arxiv_2108_06253.ContainerProgress
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2108_06253.ContainerDeterminism

/-!
# Schedule-Parameterized Container Engine and Sharp Threshold Schedule

This module isolates the schedule-parameterized container engine `thm_container_of_hhit_schedule`
and the sharpened threshold schedule `containerAlphaSharp` used to prove Theorem 2.1
(`thm_container` in `ContainerAlgorithm.lean`) without any part-incidence hypothesis (`hhit`)
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2108.06253».stepAlphaExp`, `Papers.«arxiv-2108.06253».sharpTotalExp`,
  `Papers.«arxiv-2108.06253».containerAlphaSharp`:
  sharpened per-step exponent schedule preserving the target `δ` exponent `(r₀ + r - 1)(2r₀ + r)`
  even when the base edge-density parameter `R` doubles to `2 * R`.
* `Papers.«arxiv-2108.06253».thm_container_of_hhit_schedule`:
  schedule-parameterized container construction under `hhit`.

## Source correspondence

* `main.tex:191-203`, `main.tex:1203-1273` — Theorem 2.1 (`\label{thm:container}`) and
  Subsection 5.4 (`\label{sec:constr-container}`).
-/

public section

namespace Papers.arxiv_2108_06253

open Finset

/-! ### Sharpened threshold schedule `containerAlphaSharp` -/

/-- Per-round exponent step used in `containerAlphaSharp` for the full-support subhypergraph. -/
def stepAlphaExp (r r₀ s : ℕ) : ℕ :=
  if s + 1 < r then 2 * r₀ + r - s else 2 * (r₀ - (s + 1 - r)) + 1

lemma stepAlphaExp_lt {r r₀ s : ℕ} (hs : s + 1 < r) :
    stepAlphaExp r r₀ s = 2 * r₀ + r - s := by
  simp [stepAlphaExp, hs]

lemma stepAlphaExp_ge {r r₀ s : ℕ} (hs : ¬ s + 1 < r) :
    stepAlphaExp r r₀ s = 2 * (r₀ - (s + 1 - r)) + 1 := by
  simp [stepAlphaExp, hs]

/-- Cumulative exponent in `containerAlphaSharp`. -/
def sharpTotalExp (r r₀ : ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => sharpTotalExp r r₀ s + stepAlphaExp r r₀ s

lemma sharpTotalExp_zero (r r₀ : ℕ) : sharpTotalExp r r₀ 0 = 0 := by rfl

lemma sharpTotalExp_succ (r r₀ s : ℕ) :
    sharpTotalExp r r₀ (s + 1) = sharpTotalExp r r₀ s + stepAlphaExp r r₀ s := by rfl

/-- Sharpened round threshold schedule `s ↦ 2^{-sharpTotalExp r r₀ s}`. -/
noncomputable def containerAlphaSharp (r r₀ s : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ sharpTotalExp r r₀ s

lemma containerAlphaSharp_def (r r₀ s : ℕ) :
    containerAlphaSharp r r₀ s = (2 : ℝ)⁻¹ ^ sharpTotalExp r r₀ s := by rfl

lemma containerAlphaSharp_zero (r r₀ : ℕ) : containerAlphaSharp r r₀ 0 = 1 := by
  simp [containerAlphaSharp, sharpTotalExp]

lemma containerAlphaSharp_pos (r r₀ s : ℕ) : 0 < containerAlphaSharp r r₀ s := by
  rw [containerAlphaSharp_def]; positivity

/-- Step inequality for `containerAlphaSharp` along any profile invariant `∑ x + s = r - 1 + r₀`.
-/
lemma containerAlphaSharp_step_le {r : ℕ} (r₀ s : ℕ) {x : Fin r → ℕ}
    (hx : x ∈ edgeProfiles r r₀) (hsum : ∑ j : Fin r, x j + s = (r - 1) + r₀) :
    let hr : 0 < r := (minPosIndex x (mem_edgeProfiles_iff.mp hx).2.1).pos
    let last : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
    containerAlphaSharp r r₀ (s + 1) ≤
      (2 : ℝ)⁻¹ ^ ((∑ j : Fin r, x j) + x last + 1) * containerAlphaSharp r r₀ s := by
  dsimp only
  set hr : 0 < r := (minPosIndex x (mem_edgeProfiles_iff.mp hx).2.1).pos
  set last : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
  have htop := (mem_edgeProfiles_iff.mp hx).1
  have hsum_le : (∑ j : Fin r, x j) + x last + 1 ≤ stepAlphaExp r r₀ s := by
    by_cases hs : s + 1 < r
    · rw [stepAlphaExp_lt hs]
      have hlast_le : x last ≤ r₀ := by
        simpa [topProfile_apply_of_eq (i := last) (Nat.sub_add_cancel hr)] using htop last
      omega
    · rw [stepAlphaExp_ge hs]
      have hlast_sum : x last ≤ ∑ j : Fin r, x j :=
        single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ last)
      omega
  rw [containerAlphaSharp_def, containerAlphaSharp_def, sharpTotalExp_succ,
    add_comm (sharpTotalExp r r₀ s), pow_add]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (by positivity) (by norm_num) hsum_le) (by positivity)

lemma step_eq_val_of_lt_last {r r₀ s : ℕ} {x : Fin r → ℕ}
    (hx : x ∈ edgeProfiles r r₀) (hsum : ∑ j : Fin r, x j + s = (r - 1) + r₀)
    {hne : x ≠ 0} (hi' : (minPosIndex x hne).val + 1 < r) :
    s = (minPosIndex x hne).val := by
  obtain ⟨htop, _, hmono, hbound⟩ := mem_edgeProfiles_iff.mp hx
  set i' := minPosIndex x hne
  have hr : 0 < r := i'.pos
  set last : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
  have hlast_eq : last.val + 1 = r := Nat.sub_add_cancel hr
  have hpos_i : 0 < x i' := minPosIndex_pos hne
  have hxi'_one : x i' = 1 :=
    Nat.le_antisymm ((htop i').trans_eq (topProfile_apply_of_lt hi')) hpos_i
  have hlast_val : x last = r₀ := by
    have h1 := hbound i' last hi' hlast_eq
    have h2 := (htop last).trans_eq (topProfile_apply_of_eq hlast_eq)
    rw [hxi'_one, mul_one] at h1
    omega
  have hsum_val : ∑ j : Fin r, x j = (r - 1 - i'.val) + r₀ := by
    rw [← add_sum_erase univ x (mem_univ last), hlast_val, add_comm]
    congr 1
    have hlt_eq : ∀ j ∈ univ.erase last, x j = if i'.val ≤ j.val then 1 else 0 := by
      intro j hj
      have hjne : j ≠ last := (mem_erase.mp hj).1
      have hjlt : j.val + 1 < r := by
        have := j.isLt
        have hne_val : j.val ≠ last.val := fun h ↦ hjne (Fin.ext h)
        omega
      split_ifs with hij
      · have hij' : i' ≤ j := Fin.le_def.mpr hij
        have h1 := hxi'_one.symm.trans_le (hmono i' j hij' hjlt)
        have h2 := (htop j).trans_eq (topProfile_apply_of_lt hjlt)
        omega
      · have hji' : j < i' := Fin.lt_def.mpr (by omega)
        exact eq_zero_of_lt_minPosIndex hne hji'
    rw [sum_congr rfl hlt_eq]
    have hcard_eq : #((univ.erase last).filter (fun j : Fin r ↦ i'.val ≤ j.val)) =
        #(Ico i'.val (r - 1)) := by
      refine card_bij (fun (j : Fin r) _ ↦ j.val) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
      · intro j hj
        simp only [mem_filter, mem_erase, mem_univ, and_true] at hj
        have hjlt : j.val < r - 1 := by
          have := j.isLt
          have hne_val : j.val ≠ last.val := fun h ↦ hj.1 (Fin.ext h)
          omega
        exact mem_Ico.mpr ⟨hj.2, hjlt⟩
      · intro k hk
        rw [mem_Ico] at hk
        refine ⟨⟨k, by omega⟩, mem_filter.mpr ⟨mem_erase.mpr ⟨fun h ↦ ?_, mem_univ _⟩, hk.1⟩, rfl⟩
        have := congrArg Fin.val h
        dsimp [last] at this
        omega
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one, hcard_eq, Nat.card_Ico]
  omega

lemma step_eq_pred_add_of_eq_last {r r₀ s : ℕ} {x : Fin r → ℕ}
    (hx : x ∈ edgeProfiles r r₀) (hsum : ∑ j : Fin r, x j + s = (r - 1) + r₀)
    {hne : x ≠ 0} (hi' : (minPosIndex x hne).val + 1 = r) :
    1 ≤ r₀ ∧ s = (r - 1) + (r₀ - x (minPosIndex x hne)) ∧
      r₀ - x (minPosIndex x hne) ≤ r₀ - 1 := by
  obtain ⟨htop, _⟩ := mem_edgeProfiles_iff.mp hx
  set i' := minPosIndex x hne
  have hpos_i : 0 < x i' := minPosIndex_pos hne
  have hle_r0 : x i' ≤ r₀ := (htop i').trans_eq (topProfile_apply_of_eq hi')
  have hsum_x : ∑ j : Fin r, x j = x i' := by
    rw [← add_sum_erase univ x (mem_univ i')]
    have hzero : ∑ j ∈ univ.erase i', x j = 0 := sum_eq_zero fun j hj ↦ by
      have hjne : j ≠ i' := (mem_erase.mp hj).1
      have hji' : j < i' := Fin.lt_def.mpr (by
        have := j.isLt; have hne_val : j.val ≠ i'.val := fun h ↦ hjne (Fin.ext h); omega)
      exact eq_zero_of_lt_minPosIndex hne hji'
    omega
  refine ⟨by omega, by omega, by omega⟩

lemma sharpTotalExp_le_mul_of_lt {r r₀ s : ℕ} (hs : s < r) :
    sharpTotalExp r r₀ s ≤ s * (2 * r₀ + r) := by
  induction s with
  | zero => simp [sharpTotalExp_zero]
  | succ s ih =>
    calc sharpTotalExp r r₀ (s + 1)
        = sharpTotalExp r r₀ s + (2 * r₀ + r - s) := by
          rw [sharpTotalExp_succ, stepAlphaExp_lt hs]
      _ ≤ s * (2 * r₀ + r) + (2 * r₀ + r) :=
          Nat.add_le_add (ih (Nat.lt_of_succ_lt hs)) (Nat.sub_le _ _)
      _ = (s + 1) * (2 * r₀ + r) := by ring

lemma sharpTotalExp_lt_last_bound {r r₀ s : ℕ} (hs : s + 1 < r) :
    sharpTotalExp r r₀ s + s + 2 ≤ (r₀ + r - 1) * (2 * r₀ + r) := by
  have h1 := sharpTotalExp_le_mul_of_lt (r₀ := r₀) (Nat.lt_of_succ_lt hs)
  have h2 : s + 2 ≤ 2 * r₀ + r := by omega
  have h3 : s + 1 ≤ r₀ + r - 1 := by omega
  calc sharpTotalExp r r₀ s + s + 2
      ≤ s * (2 * r₀ + r) + (2 * r₀ + r) := by omega
    _ = (s + 1) * (2 * r₀ + r) := by ring
    _ ≤ (r₀ + r - 1) * (2 * r₀ + r) := Nat.mul_le_mul_right _ h3

private lemma sharpTotalExp_add_last_eq {r r₀ : ℕ} (hr : 1 ≤ r) :
    ∀ t ≤ r₀,
      sharpTotalExp r r₀ ((r - 1) + t) + (r₀ - t) * (r₀ - t + 2) =
        sharpTotalExp r r₀ (r - 1) + r₀ * (r₀ + 2) := by
  intro t ht
  induction t with
  | zero => simp
  | succ t ih =>
    have hlt : t ≤ r₀ := Nat.le_of_succ_le ht
    have hge : ¬ ((r - 1) + t) + 1 < r := by omega
    have hsub_eq : ((r - 1) + t) + 1 - r = t := by omega
    rw [show (r - 1) + (t + 1) = ((r - 1) + t) + 1 by omega, sharpTotalExp_succ,
      stepAlphaExp_ge hge, hsub_eq]
    set u := r₀ - (t + 1)
    have hu : r₀ - t = u + 1 := by omega
    have ih' := ih hlt
    rw [hu] at ih'
    have hstep : 2 * (u + 1) + 1 + u * (u + 2) = (u + 1) * ((u + 1) + 2) := by ring
    linarith [hstep]

lemma sharpTotalExp_last_bound {r r₀ t : ℕ} (hr : 2 ≤ r) (hr₀ : 1 ≤ r₀) (ht : t ≤ r₀ - 1) :
    sharpTotalExp r r₀ ((r - 1) + t) + r + r₀ ≤ (r₀ + r - 1) * (2 * r₀ + r) := by
  have heq := sharpTotalExp_add_last_eq (r₀ := r₀) (by omega : 1 ≤ r) t (by omega)
  have h1 := sharpTotalExp_le_mul_of_lt (r := r) (r₀ := r₀) (s := r - 1) (by omega)
  have hu1 : 1 ≤ r₀ - t := by omega
  have h3 : 3 ≤ (r₀ - t) * (r₀ - t + 2) := by nlinarith
  have hquad : r₀ * (r₀ + 2) + r + r₀ ≤ r₀ * (2 * r₀ + r) + 3 := by
    rcases (by omega : r₀ = 1 ∨ r₀ = 2 ∨ 3 ≤ r₀) with rfl | rfl | hr03 <;> nlinarith
  have hadd : (r - 1) * (2 * r₀ + r) + r₀ * (2 * r₀ + r) = (r₀ + r - 1) * (2 * r₀ + r) := by
    rw [← add_mul, show (r - 1) + r₀ = r₀ + r - 1 by omega]
  omega

/-! ### Schedule-parameterized container construction under `hhit` -/

/-- Schedule-parameterized container construction assuming `hhit` (`i < r - 1` edge incidence)
and any step-decaying threshold schedule `α`. -/
theorem thm_container_of_hhit_schedule {V E : Type*} [DecidableEq V] {r r₀ : ℕ}
    (α : ℕ → ℝ) (hα0 : α 0 = 1) (hα_pos : ∀ s, 0 < α s)
    {R' δ : ℝ} (hR' : 0 < R')
    (H : MultiHypergraph V E) (parts : Fin r → Finset V) (m b q : ℕ)
    (hb : 1 ≤ b) (hq : 1 ≤ q)
    (hparts_b : ∀ i : Fin r, i.val + 1 < r → b ≤ #(parts i))
    (hbm : b ≤ m)
    (hHne : H.edges.Nonempty)
    (hbdd : IsPartiteBounded H parts (topProfile r r₀))
    (hhit : ∀ e ∈ H.edges, ∀ i : Fin r, i.val + 1 < r → (H.inc e ∩ parts i).Nonempty)
    (hdeg : ∀ y : Fin r → ℕ, (∀ i : Fin r, y i ≤ topProfile r r₀ i) → y ≠ 0 →
      (maxCodegree H parts y : ℝ) ≤
        R' * (∏ i : Fin r, partWeight parts m i ^ y i)⁻¹ *
          (b : ℝ) ^ ((∑ i : Fin r, y i) - 1) * (#H.edges : ℝ) *
          (if ∃ hr : 0 < r, 0 < y ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ then (m : ℝ) / q else 1))
    (hstep : ∀ s : ℕ, ∀ x ∈ edgeProfiles r r₀,
      ∑ j : Fin r, x j + s = (r - 1) + r₀ →
      ∀ hx : x ∈ edgeProfiles r r₀,
        let hr : 0 < r := (minPosIndex x (mem_edgeProfiles_iff.mp hx).2.1).pos
        α (s + 1) ≤ (2 : ℝ)⁻¹ ^ ((∑ j : Fin r, x j) +
          x ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ + 1) * α s)
    (hbd_lt : ∀ s : ℕ, ∀ x ∈ edgeProfiles r r₀,
      ∑ j : Fin r, x j + s = (r - 1) + r₀ →
      ∀ hne : x ≠ 0, (minPosIndex x hne).val + 1 < r →
        δ ≤ (2 : ℝ)⁻¹ ^ ((minPosIndex x hne).val + 1) * R'⁻¹ * α s)
    (hbd_last : ∀ s : ℕ, ∀ x ∈ edgeProfiles r r₀,
      ∑ j : Fin r, x j + s = (r - 1) + r₀ →
      ∀ hne : x ≠ 0, (minPosIndex x hne).val + 1 = r →
        δ ≤ (2 : ℝ)⁻¹ ^ (r + r₀ - 1) * R'⁻¹ * α s) :
    ∃ (𝒮 : Finset (Fin r → Finset V)) (f : (Fin r → Finset V) → (Fin r → Finset V))
      (g : Finset V → (Fin r → Finset V)),
      (∀ S ∈ 𝒮, (∀ i : Fin r, S i ⊆ parts i) ∧
        (∀ i : Fin r, i.val + 1 < r → #(S i) ≤ b) ∧
        (∀ i : Fin r, i.val + 1 = r → #(S i) ≤ r₀ * b)) ∧
      (∀ I ∈ indepSetsLastBounded H parts m, g I ∈ 𝒮) ∧
      (∀ I ∈ indepSetsLastBounded H parts m, ∀ i : Fin r,
        f (g I) i ⊆ parts i ∧ I ∩ parts i ⊆ f (g I) i) ∧
      (∀ S ∈ 𝒮,
        (∃ i : Fin r, i.val + 1 < r ∧ (#(f S i) : ℝ) ≤ (1 - δ) * (#(parts i) : ℝ)) ∨
        (∃ hr : 0 < r,
          (#(f S ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩) : ℝ) ≤
            (#(parts ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩) : ℝ) - δ * (q : ℝ))) ∧
      (∀ I ∈ indepSetsLastBounded H parts m, ∀ i : Fin r,
        g I i ⊆ I ∩ parts i ∧
        ((g I i).Nonempty →
          (∃ j : Fin r, i ≤ j ∧ j.val + 1 < r ∧
            (#(f (g I) j) : ℝ) ≤ (1 - δ) * (#(parts j) : ℝ)) ∨
          (∃ hr : 0 < r,
            (#(f (g I) ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩) : ℝ) ≤
              (#(parts ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩) : ℝ) - δ * (q : ℝ)))) := by
  classical
  by_cases hI_emp : indepSetsLastBounded H parts m = ∅
  · refine ⟨∅, fun _ ↦ parts, fun _ _ ↦ ∅, ?_⟩
    simp [hI_emp]
  have hI_ne : (indepSetsLastBounded H parts m).Nonempty := nonempty_iff_ne_empty.mpr hI_emp
  have hne_top : topProfile r r₀ ≠ 0 := by
    intro h0
    obtain ⟨I, hI⟩ := hI_ne
    obtain ⟨e, he⟩ := hHne
    obtain ⟨hI_indep, _⟩ := mem_indepSetsLastBounded_iff.mp hI
    refine (isIndepSet_iff.mp hI_indep).2 e he fun w hw ↦ ?_
    have hwV : w ∈ univ.biUnion parts := hbdd.isPartite.biUnion_eq.symm ▸ H.inc_subset_verts he hw
    obtain ⟨k, _, hwk⟩ := mem_biUnion.mp hwV
    have hcard0 : #(H.inc e ∩ parts k) = 0 :=
      Nat.eq_zero_of_le_zero ((hbdd.card_inter_le he k).trans (by simp [h0]))
    exact False.elim (notMem_empty w (card_eq_zero.mp hcard0 ▸ mem_inter.mpr ⟨hw, hwk⟩))
  have hhitH : ∀ e ∈ H.edges, ∀ j : Fin r, j.val + 1 < r → 0 < topProfile r r₀ j →
      (H.inc e ∩ parts j).Nonempty := fun e he j hj _ ↦ hhit e he j hj
  have hdegH : ∀ v ∈ codegreeProfiles (topProfile r r₀),
      (maxCodegree H parts v : ℝ) ≤ deltaBound H parts r₀ m b (topProfile r r₀) v := by
    intro v hv
    rw [deltaBound_topProfile]
  set 𝒮 := containerSigFamilyWith α H parts r₀ m b
  set f := containerTupleWith α H parts r₀ m b
  set g := containerSigWith α H parts r₀ m b
  have hI_data : ∀ I ∈ indepSetsLastBounded H parts m,
      (∀ i : Fin r, g I i ⊆ I ∩ parts i) ∧
      (∀ i : Fin r, i.val + 1 < r → #(g I i) ≤ b) ∧
      (∀ i : Fin r, i.val + 1 = r → #(g I i) ≤ r₀ * b) ∧
      (∀ i : Fin r, f (g I) i ⊆ parts i ∧ I ∩ parts i ⊆ f (g I) i) ∧
      (let sI := multiRoundStopStepWith α H parts r₀ m b I
       let stI := multiRoundStateAtWith α H parts r₀ m b I sI
       ∃ hneI : stI.profile ≠ 0,
         let i' := minPosIndex stI.profile hneI
         (∀ k : Fin r, (g I k).Nonempty → k ≤ i') ∧
         ((i'.val + 1 < r ∧ (#(f (g I) i') : ℝ) ≤ (1 - δ) * (#(parts i') : ℝ)) ∨
          (∃ hr : 0 < r,
            (#(f (g I) ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩) : ℝ) ≤
              (#(parts ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩) : ℝ) - δ * (q : ℝ)))) := by
    intro I hI
    have hspec := multiRoundStopStepWith_spec α hα0 hα_pos H parts r₀ m b hb hparts_b hbm hHne
      hbdd hhitH hdegH hI hne_top
    set sI := multiRoundStopStepWith α H parts r₀ m b I
    set stI := multiRoundStateAtWith α H parts r₀ m b I sI
    have hinvI := multiRoundStateAtWith_invariants α hα0 H parts r₀ m b hbdd hhitH hdegH hI
      hne_top sI
    have hneI : stI.profile ≠ 0 := hspec.2.2.2
    obtain ⟨hprofI, hbddI, _, hI_stI, hhitI, hdegI, htop_sigI, hmono_sigI, _⟩ :=
      hinvI.2.2.2.2.1 hneI
    have hstep_beta : stI.step = sI ∧
        containerBetaWith α parts r₀ m b sI stI.profile * (#H.edges : ℝ) ≤
          (#stI.hyp.edges : ℝ) := by
      rcases Nat.eq_zero_or_pos sI with hs0 | hspos
      · have hst0 : stI = initMultiRoundState r r₀ H := by
          simp only [stI, hs0, multiRoundStateAtWith_zero]
        rw [hst0]
        refine ⟨by simp [hs0], ?_⟩
        simp [hs0, containerBetaWith_def, hα0]
      · have hprev_not : ¬ shouldStopMultiRoundWith α H parts r₀ m b I
            (multiRoundStateAtWith α H parts r₀ m b I (sI - 1)) :=
          hspec.2.2.1 (sI - 1) (Nat.sub_lt hspos Nat.one_pos)
        have hinv_prev := multiRoundStateAtWith_invariants α hα0 H parts r₀ m b hbdd hhitH hdegH
          hI hne_top (sI - 1)
        have hne_prev := profile_ne_zero_of_not_stopWith hprev_not
        have hstep_prev : (multiRoundStateAtWith α H parts r₀ m b I (sI - 1)).step = sI - 1 :=
          ((hinv_prev.2.2.2.2.1 hne_prev).2.2.2.2.2.2.2.2 hprev_not).1
        set stp := multiRoundStateAtWith α H parts r₀ m b I (sI - 1)
        set ip := minPosIndex stp.profile hne_prev
        set xp := stp.profile - basisVec ip
        set outp := roundOut H stp.hyp parts r₀ m b xp ip I
        have hnot_lt : ¬ (#outp.edges : ℝ) <
            containerBetaWith α parts r₀ m b (stp.step + 1) xp * (#H.edges : ℝ) := fun hlt ↦
          hprev_not ((shouldStopMultiRoundWith_iff_of_ne_zero α H parts r₀ m b I hne_prev).mpr hlt)
        have hstI_eq : stI =
            { step := stp.step + 1
              profile := xp
              hyp := outp
              sig := fun k ↦ if k = ip then
                stp.sig k ∪ roundSigVerts H stp.hyp parts r₀ m b xp ip I else stp.sig k } := by
          have hsucc : stI = multiRoundStepWith α H parts r₀ m b I stp := by
            change multiRoundStateAtWith α H parts r₀ m b I sI = _
            conv_lhs => rw [← Nat.sub_add_cancel hspos]
            exact multiRoundStateAtWith_succ_of_not_stop hprev_not
          rw [hsucc, multiRoundStepWith_of_ne_zero α H parts r₀ m b I hne_prev]
          exact ite_eq_right_iff.mpr fun hlt ↦ False.elim (hnot_lt hlt)
        rw [hstI_eq]
        dsimp only
        refine ⟨by omega, ?_⟩
        have hge := le_of_not_gt hnot_lt
        rwa [show stp.step + 1 = sI by omega] at hge
    set i' := minPosIndex stI.profile hneI
    set x' := stI.profile - basisVec i'
    have hg_sub : ∀ i : Fin r, g I i ⊆ I ∩ parts i := by
      intro i
      rw [show g I i = (multiRoundStepWith α H parts r₀ m b I stI).sig i from
          congrFun (containerSigWith_def α H parts r₀ m b I) i,
        multiRoundStepWith_sig_eq α H parts r₀ m b I hneI i]
      split_ifs with hieq
      · rw [hieq]
        exact union_subset (hinvI.2.1 i') (roundSigVerts_subset H stI.hyp parts r₀ m b x' i' I)
      · exact hinvI.2.1 i
    have hg_lt : ∀ i : Fin r, i.val + 1 < r → #(g I i) ≤ b := by
      intro i hi
      rw [show g I i = (multiRoundStepWith α H parts r₀ m b I stI).sig i from
          congrFun (containerSigWith_def α H parts r₀ m b I) i,
        multiRoundStepWith_sig_eq α H parts r₀ m b I hneI i]
      split_ifs with hieq
      · rw [hieq]
        have hi'_lt : i'.val + 1 < r := by dsimp only [i']; rw [← hieq]; exact hi
        have hpos : 0 < stI.profile i' := minPosIndex_pos hneI
        have hle := (mem_edgeProfiles_iff.mp hprofI).1 i'
        have htop1 : topProfile r r₀ i' = 1 := topProfile_apply_of_lt hi'_lt
        have htop_eq : stI.profile i' = topProfile r r₀ i' := by
          rw [htop1] at hle ⊢
          exact Nat.le_antisymm hle hpos
        rw [htop_sigI i' htop_eq, empty_union]
        exact card_roundSigVerts_le H stI.hyp parts r₀ m b x' i' I
      · exact hinvI.2.2.1 i hi
    have hg_last : ∀ i : Fin r, i.val + 1 = r → #(g I i) ≤ r₀ * b := by
      intro i hi
      rw [show g I i = (multiRoundStepWith α H parts r₀ m b I stI).sig i from
          congrFun (containerSigWith_def α H parts r₀ m b I) i,
        multiRoundStepWith_sig_eq α H parts r₀ m b I hneI i]
      split_ifs with hieq
      · rw [hieq]
        have hi'_eq : i'.val + 1 = r := by dsimp only [i']; rw [← hieq]; exact hi
        have hpos : 0 < stI.profile i' := minPosIndex_pos hneI
        have hle := (mem_edgeProfiles_iff.mp hprofI).1 i'
        have htop_last : topProfile r r₀ i' = r₀ := topProfile_apply_of_eq hi'_eq
        rw [htop_last] at hle
        have hle' : stI.profile i' ≤ r₀ := hle
        have hr0_pos : 1 ≤ r₀ := by omega
        calc #(stI.sig i' ∪ roundSigVerts H stI.hyp parts r₀ m b x' i' I)
            ≤ #(stI.sig i') + #(roundSigVerts H stI.hyp parts r₀ m b x' i' I) :=
              card_union_le _ _
          _ ≤ (topProfile r r₀ i' - stI.profile i') * b + b :=
              Nat.add_le_add (hinvI.2.2.2.1 i' hi'_eq)
                (card_roundSigVerts_le H stI.hyp parts r₀ m b x' i' I)
          _ ≤ (r₀ - 1) * b + b := by
              refine Nat.add_le_add_right (Nat.mul_le_mul_right b ?_) b
              rw [htop_last]; omega
          _ = r₀ * b := by rw [← add_one_mul, Nat.sub_add_cancel hr0_pos]
      · exact (hinvI.2.2.2.1 i hi).trans
          (Nat.mul_le_mul_right b ((Nat.sub_le _ _).trans_eq (topProfile_apply_of_eq hi)))
    obtain ⟨hneI', hf_eq⟩ := containerTupleWith_apply_sig α hα0 hα_pos H parts r₀ m b hb hparts_b
      hbm hHne hbdd hhitH hdegH hne_top hI
    have hf_eq' : f (g I) = fun k ↦
        if k = i' then parts k \ roundWasteVerts H stI.hyp parts r₀ m b x' i' I else parts k :=
      hf_eq
    set W := roundWasteVerts H stI.hyp parts r₀ m b x' i' I
    have hW_sub_sdiff : W ⊆ parts i' \ I := roundWasteVerts_subset H stI.hyp parts r₀ m b x' i' I
    have hW_sub : W ⊆ parts i' := hW_sub_sdiff.trans sdiff_subset
    have hf_cov : ∀ i : Fin r, f (g I) i ⊆ parts i ∧ I ∩ parts i ⊆ f (g I) i := by
      intro i
      rw [hf_eq']
      dsimp only
      split_ifs with hieq
      · refine ⟨sdiff_subset, fun w hw ↦ mem_sdiff.mpr ⟨(mem_inter.mp hw).2, fun hwW ↦ ?_⟩⟩
        exact (mem_sdiff.mp (hW_sub_sdiff hwW)).2 (mem_inter.mp hw).1
      · exact ⟨Subset.rfl, inter_subset_right⟩
    have hg_mono : ∀ k : Fin r, (g I k).Nonempty → k ≤ i' := by
      intro k hk_ne
      rw [show g I k = (multiRoundStepWith α H parts r₀ m b I stI).sig k from
          congrFun (containerSigWith_def α H parts r₀ m b I) k,
        multiRoundStepWith_sig_eq α H parts r₀ m b I hneI k] at hk_ne
      split_ifs at hk_ne with hkeq
      · exact hkeq ▸ le_rfl
      · exact hmono_sigI hneI k hk_ne
    have hα_sI_pos : 0 < α sI := hα_pos sI
    have hA1 : α sI *
        (∏ j : Fin r, ((b : ℝ) / partWeight parts m j) ^ (topProfile r r₀ j - stI.profile j)) *
        (#H.edges : ℝ) ≤ (#stI.hyp.edges : ℝ) := by
      rw [← containerBetaWith_def]
      exact hstep_beta.2
    have hpart_hit : i'.val + 1 < r → ∀ e ∈ stI.hyp.edges,
        (stI.hyp.inc e ∩ parts i').Nonempty :=
      fun hi' e he ↦ hhitI e he i' hi' (minPosIndex_pos hneI)
    have hprog := lemma_alg_analysis_progress_sharp H stI.hyp parts r₀ m b q hb hq hparts_b hbm
      hR' hα_sI_pos hprofI hbddI hI_stI hpart_hit hdeg hA1 hdegI
    dsimp only at hprog
    have hsum_eq : ∑ j : Fin r, stI.profile j + sI = (r - 1) + r₀ :=
      hstep_beta.1 ▸ hinvI.2.2.2.2.2.2 hneI
    have hnot_P1 : ¬ ((2 : ℝ)⁻¹ ^ ((∑ j : Fin r, stI.profile j) +
          stI.profile ⟨r - 1, Nat.sub_lt i'.pos Nat.one_pos⟩ + 1) * α sI *
          (∏ j : Fin r, ((b : ℝ) / partWeight parts m j) ^ (topProfile r r₀ j - x' j)) *
          (#H.edges : ℝ) ≤ (#(roundOut H stI.hyp parts r₀ m b x' i' I).edges : ℝ)) := by
      intro hP1
      have hstop := (shouldStopMultiRoundWith_iff_of_ne_zero α H parts r₀ m b I hneI).mp hspec.2.1
      rw [hstep_beta.1, containerBetaWith_def] at hstop
      have hα_step := hstep sI stI.profile hprofI hsum_eq hprofI
      dsimp only at hα_step
      have hprod_nn : 0 ≤ (∏ j : Fin r, ((b : ℝ) / partWeight parts m j) ^
          (topProfile r r₀ j - x' j)) * (#H.edges : ℝ) :=
        mul_nonneg (Finset.prod_nonneg fun j _ ↦ pow_nonneg
          (div_nonneg (Nat.cast_nonneg _) (partWeight_nonneg _ _ _)) _) (Nat.cast_nonneg _)
      have hcontra : α (sI + 1) *
          (∏ j : Fin r, ((b : ℝ) / partWeight parts m j) ^ (topProfile r r₀ j - x' j)) *
          (#H.edges : ℝ) ≤ (#(roundOut H stI.hyp parts r₀ m b x' i' I).edges : ℝ) := by
        calc α (sI + 1) *
              (∏ j : Fin r, ((b : ℝ) / partWeight parts m j) ^ (topProfile r r₀ j - x' j)) *
              (#H.edges : ℝ)
            = α (sI + 1) *
                ((∏ j : Fin r, ((b : ℝ) / partWeight parts m j) ^ (topProfile r r₀ j - x' j)) *
                (#H.edges : ℝ)) := by ring
          _ ≤ ((2 : ℝ)⁻¹ ^ ((∑ j : Fin r, stI.profile j) +
                stI.profile ⟨r - 1, Nat.sub_lt i'.pos Nat.one_pos⟩ + 1) * α sI) *
                ((∏ j : Fin r, ((b : ℝ) / partWeight parts m j) ^ (topProfile r r₀ j - x' j)) *
                (#H.edges : ℝ)) := mul_le_mul_of_nonneg_right hα_step hprod_nn
          _ ≤ (#(roundOut H stI.hyp parts r₀ m b x' i' I).edges : ℝ) := by
              simpa [mul_assoc] using hP1
      linarith
    have hshrink : (i'.val + 1 < r ∧ (#(f (g I) i') : ℝ) ≤ (1 - δ) * (#(parts i') : ℝ)) ∨
        (∃ hr : 0 < r,
          (#(f (g I) ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩) : ℝ) ≤
            (#(parts ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩) : ℝ) - δ * (q : ℝ)) := by
      have hr : 0 < r := i'.pos
      have hcard_sdiff : (#(parts i' \ W) : ℝ) = (#(parts i') : ℝ) - (#W : ℝ) := by
        have hnat := card_sdiff_add_card_inter (parts i') W
        rw [inter_comm, inter_eq_left.mpr hW_sub] at hnat
        have hle : #W ≤ #(parts i') := card_le_card hW_sub
        have hsub : #(parts i' \ W) = #(parts i') - #W := by omega
        rw [hsub, Nat.cast_sub hle]
      rcases hprog with h1 | ⟨hi'_lt, hW_lt⟩ | ⟨hi'_eq, hW_eq⟩
      · exact False.elim (hnot_P1 h1)
      · left
        refine ⟨hi'_lt, ?_⟩
        have hdelta_le := hbd_lt sI stI.profile hprofI hsum_eq hneI hi'_lt
        have hW_ge : δ * (#(parts i') : ℝ) ≤ (#W : ℝ) :=
          (mul_le_mul_of_nonneg_right hdelta_le (Nat.cast_nonneg _)).trans hW_lt
        rw [hf_eq']
        dsimp only
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hcard_sdiff]
        linarith
      · right
        refine ⟨hr, ?_⟩
        have hdelta_le := hbd_last sI stI.profile hprofI hsum_eq hneI hi'_eq
        have hW_ge : δ * (q : ℝ) ≤ (#W : ℝ) :=
          (mul_le_mul_of_nonneg_right hdelta_le (Nat.cast_nonneg _)).trans hW_eq
        have hi'_eq' : i'.val + 1 = r := hi'_eq
        have hi'_last : (⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ : Fin r) = i' :=
          Fin.ext (by change r - 1 = i'.val; omega)
        rw [hi'_last, hf_eq']
        dsimp only
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hcard_sdiff]
        linarith
    exact ⟨hg_sub, hg_lt, hg_last, hf_cov, ⟨hneI, hg_mono, hshrink⟩⟩
  refine ⟨𝒮, f, g, ?_, ?_, ?_, ?_, ?_⟩
  · intro S hSmem
    dsimp only [𝒮] at hSmem
    rw [containerSigFamilyWith_def] at hSmem
    obtain ⟨I, hI, rfl⟩ := mem_image.mp hSmem
    obtain ⟨hg_sub, hg_lt, hg_last, _, _⟩ := hI_data I hI
    exact ⟨fun i ↦ (hg_sub i).trans inter_subset_right, hg_lt, hg_last⟩
  · intro I hI
    dsimp only [𝒮, g]
    rw [containerSigFamilyWith_def]
    exact mem_image_of_mem _ hI
  · intro I hI
    exact (hI_data I hI).2.2.2.1
  · intro S hSmem
    dsimp only [𝒮] at hSmem
    rw [containerSigFamilyWith_def] at hSmem
    obtain ⟨I, hI, rfl⟩ := mem_image.mp hSmem
    obtain ⟨_, _, _, _, _, _, hshrink⟩ := hI_data I hI
    rcases hshrink with ⟨hi', hbound⟩ | hlast
    · exact Or.inl ⟨_, hi', hbound⟩
    · exact Or.inr hlast
  · intro I hI i
    obtain ⟨hg_sub, _, _, _, _, hg_mono, hshrink⟩ := hI_data I hI
    refine ⟨hg_sub i, fun hne_gi ↦ ?_⟩
    rcases hshrink with ⟨hi', hbound⟩ | hlast
    · exact Or.inl ⟨_, hg_mono i hne_gi, hi', hbound⟩
    · exact Or.inr hlast

lemma containerAlpha_step_le {r : ℕ} (r₀ s : ℕ) {x : Fin r → ℕ}
    (hx : x ∈ edgeProfiles r r₀) :
    let hr : 0 < r := (minPosIndex x (mem_edgeProfiles_iff.mp hx).2.1).pos
    let last : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
    containerAlpha r r₀ (s + 1) ≤
      (2 : ℝ)⁻¹ ^ ((∑ j : Fin r, x j) + x last + 1) * containerAlpha r r₀ s := by
  dsimp only
  set hr : 0 < r := (minPosIndex x (mem_edgeProfiles_iff.mp hx).2.1).pos
  set last : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
  have htop := (mem_edgeProfiles_iff.mp hx).1
  have hsum_le : (∑ j : Fin r, x j) + x last + 1 ≤ 2 * r₀ + r := by
    have hsum_top : ∑ j : Fin r, x j ≤ (r - 1) + r₀ :=
      (sum_le_sum fun j _ ↦ htop j).trans_eq (sum_topProfile_eq hr)
    have hlast_le : x last ≤ r₀ := by
      simpa [topProfile_apply_of_eq (i := last) (Nat.sub_add_cancel hr)] using htop last
    omega
  rw [containerAlpha_def, containerAlpha_def, Nat.succ_mul, add_comm (s * (2 * r₀ + r)), pow_add]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (by positivity) (by norm_num) hsum_le) (by positivity)

lemma containerAlpha_lt_last_le {r r₀ s : ℕ} {x : Fin r → ℕ}
    (hsum : ∑ j : Fin r, x j + s = (r - 1) + r₀)
    {hne : x ≠ 0} {R : ℝ} (hR : 0 < R) (hi' : (minPosIndex x hne).val + 1 < r) :
    (2 : ℝ)⁻¹ ^ ((r₀ + r - 1) * (2 * r₀ + r)) * R⁻¹ ≤
      (2 : ℝ)⁻¹ ^ ((minPosIndex x hne).val + 1) * R⁻¹ * containerAlpha r r₀ s := by
  have hsum_pos : 1 ≤ ∑ j : Fin r, x j :=
    (minPosIndex_pos hne).trans_le
      (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ (minPosIndex x hne)))
  have hs_le : s + 1 ≤ r₀ + r - 1 := by omega
  have hi_le : (minPosIndex x hne).val + 1 ≤ 2 * r₀ + r := by omega
  have hexp : (minPosIndex x hne).val + 1 + s * (2 * r₀ + r) ≤
      (r₀ + r - 1) * (2 * r₀ + r) := by
    calc (minPosIndex x hne).val + 1 + s * (2 * r₀ + r)
        ≤ (2 * r₀ + r) + s * (2 * r₀ + r) := Nat.add_le_add_right hi_le _
      _ = (s + 1) * (2 * r₀ + r) := by ring
      _ ≤ (r₀ + r - 1) * (2 * r₀ + r) := Nat.mul_le_mul_right _ hs_le
  rw [containerAlpha_def, show (2 : ℝ)⁻¹ ^ ((minPosIndex x hne).val + 1) * R⁻¹ *
      (2 : ℝ)⁻¹ ^ (s * (2 * r₀ + r)) =
      (2 : ℝ)⁻¹ ^ ((minPosIndex x hne).val + 1 + s * (2 * r₀ + r)) * R⁻¹ by rw [pow_add]; ring]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (by positivity) (by norm_num) hexp) (by positivity)

lemma containerAlpha_last_le {r r₀ s : ℕ} {x : Fin r → ℕ}
    (hx : x ∈ edgeProfiles r r₀) (hsum : ∑ j : Fin r, x j + s = (r - 1) + r₀)
    {hne : x ≠ 0} {R : ℝ} (hR : 0 < R) (hi' : (minPosIndex x hne).val + 1 = r) :
    (2 : ℝ)⁻¹ ^ ((r₀ + r - 1) * (2 * r₀ + r)) * R⁻¹ ≤
      (2 : ℝ)⁻¹ ^ (r + r₀ - 1) * R⁻¹ * containerAlpha r r₀ s := by
  have hr0_pos : 1 ≤ r₀ := (step_eq_pred_add_of_eq_last hx hsum hi').1
  have hsum_pos : 1 ≤ ∑ j : Fin r, x j :=
    (minPosIndex_pos hne).trans_le
      (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ (minPosIndex x hne)))
  have hs_le : s + 1 ≤ r₀ + r - 1 := by omega
  have hlast_le : r + r₀ - 1 ≤ 2 * r₀ + r := by omega
  have hexp : r + r₀ - 1 + s * (2 * r₀ + r) ≤ (r₀ + r - 1) * (2 * r₀ + r) := by
    calc r + r₀ - 1 + s * (2 * r₀ + r)
        ≤ (2 * r₀ + r) + s * (2 * r₀ + r) := Nat.add_le_add_right hlast_le _
      _ = (s + 1) * (2 * r₀ + r) := by ring
      _ ≤ (r₀ + r - 1) * (2 * r₀ + r) := Nat.mul_le_mul_right _ hs_le
  rw [containerAlpha_def, show (2 : ℝ)⁻¹ ^ (r + r₀ - 1) * R⁻¹ *
      (2 : ℝ)⁻¹ ^ (s * (2 * r₀ + r)) =
      (2 : ℝ)⁻¹ ^ (r + r₀ - 1 + s * (2 * r₀ + r)) * R⁻¹ by rw [pow_add]; ring]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (by positivity) (by norm_num) hexp) (by positivity)

lemma compressed_exp_le {r r₀ r' : ℕ} (hr : 2 ≤ r) (hr'_ub : r' ≤ r - 1)
    (hr'_lb : (1 ≤ r₀ ∧ 1 ≤ r') ∨ (r₀ = 0 ∧ 2 ≤ r')) :
    (r₀ + r' - 1) * (2 * r₀ + r') + r ≤ (r₀ + r - 1) * (2 * r₀ + r) := by
  rcases hr'_lb with ⟨hr0, hr'1⟩ | ⟨rfl, hr'2⟩
  · have hA : r₀ + r' - 1 ≤ r₀ + r - 2 := by omega
    have hB : 2 * r₀ + r' ≤ 2 * r₀ + r - 1 := by omega
    have hmul : (r₀ + r' - 1) * (2 * r₀ + r') ≤ (r₀ + r - 2) * (2 * r₀ + r - 1) :=
      Nat.mul_le_mul hA hB
    have h1 : (r₀ + r - 2) * (2 * r₀ + r - 1) + r ≤ (r₀ + r - 1) * (2 * r₀ + r) := by
      zify [show 2 ≤ r₀ + r by omega, show 1 ≤ 2 * r₀ + r by omega, show 1 ≤ r₀ + r by omega]
      nlinarith
    exact (Nat.add_le_add_right hmul r).trans h1
  · simp only [zero_add, mul_zero]
    have hmul : (r' - 1) * r' ≤ (r - 2) * (r - 1) := Nat.mul_le_mul (by omega) hr'_ub
    have h1 : (r - 2) * (r - 1) + r ≤ (r - 1) * r := by
      zify [show 2 ≤ r by omega, show 1 ≤ r by omega]
      nlinarith
    exact (Nat.add_le_add_right hmul r).trans h1

end Papers.arxiv_2108_06253
