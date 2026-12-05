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

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.MeasureTheory.Measure.Atomless

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Atomless Uniform Realization and Antitone Pullbacks

Constructs a nested dyadic filtration on any finite-measure measurable subset $E$ of an atomless
measure space $(X, \mathcal{A}, \mu)$, yielding a measurable map $U : X \to [0, 1]$ supported on
$E$ whose conditional law on $E$ is uniform on $[0, 1]$, together with the pullback of any
bounded nonnegative antitone function $g$ on $(a, b] \subseteq (0, 1]$ onto $E$.
-/

namespace Papers.arxiv_2104_03585

open MeasureTheory Set Filter ENNReal
open scoped Topology

@[expose] public section

section DyadicFiltration

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A nested dyadic filtration on a measurable set $E \subseteq X$, assigning to each
$k \in \mathbb{N}$ and $0 \le p \le 2^k$ a measurable subset $B_{k, p} \subseteq E$ of measure
$(p / 2^k)\,\mu(E)$. -/
structure DyadicFiltration (μ : Measure X) (E : Set X) where
  /-- Nested filtration sets $B_{k, p} \subseteq E$ for $k \in \mathbb{N}$ and $p \le 2^k$. -/
  sets : ℕ → ℕ → Set X
  measurable_sets : ∀ k p, MeasurableSet (sets k p)
  subset_base : ∀ k p, sets k p ⊆ E
  zero_eq : ∀ k, sets k 0 = ∅
  full_eq : ∀ k, sets k (2 ^ k) = E
  mono : ∀ k {p q}, p ≤ q → sets k p ⊆ sets k q
  refine_even : ∀ k {p}, p ≤ 2 ^ k → sets (k + 1) (2 * p) = sets k p
  measure_sets : ∀ k {p}, p ≤ 2 ^ k →
    μ (sets k p) = ENNReal.ofReal ((p : ℝ) / (2 : ℝ) ^ k) * μ E

private def dyadicRefineStep (E : Set X) (k : ℕ) (B : ℕ → Set X)
    (C : (p : ℕ) → p < 2 ^ k → Set X) (m : ℕ) : Set X :=
  if hm : m < 2 ^ (k + 1) then
    if Even m then B (m / 2) else B (m / 2) ∪ C (m / 2) (by rw [pow_succ'] at hm; omega)
  else E

/-- Existence of a nested dyadic filtration on any finite-measure measurable set $E$ in an
atomless measure space. -/
theorem exists_dyadicFiltration [IsAtomless μ] {E : Set X} (hE : MeasurableSet E)
    (hE_fin : μ E ≠ ⊤) : Nonempty (DyadicFiltration μ E) := by
  let P : (k : ℕ) → Type _ := fun k ↦
    { B : ℕ → Set X //
      (∀ p, MeasurableSet (B p)) ∧
      (∀ p, B p ⊆ E) ∧
      B 0 = ∅ ∧
      B (2 ^ k) = E ∧
      (∀ {p q}, p ≤ q → B p ⊆ B q) ∧
      (∀ {p}, p ≤ 2 ^ k → μ (B p) = ENNReal.ofReal ((p : ℝ) / (2 : ℝ) ^ k) * μ E) }
  have h0 : P 0 := by
    refine ⟨fun p ↦ if p = 0 then ∅ else E, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p; dsimp only; split_ifs <;> simp [hE]
    · intro p; dsimp only; split_ifs <;> simp
    · simp
    · simp
    · intro p q hpq
      dsimp only
      by_cases hp : p = 0
      · simp [hp]
      · have hq : q ≠ 0 := by omega
        simp [hp, hq]
    · intro p hp
      rw [pow_zero] at hp
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp with rfl | rfl <;> simp
  let refineObj : ∀ k, P k → P (k + 1) := fun k ⟨B, hBm, hBsub, hB0, hBfull, hBmono, hBvol⟩ ↦ by
    have hhalf : ∀ p, p < 2 ^ k →
        ∃ C, MeasurableSet C ∧ C ⊆ B (p + 1) \ B p ∧
          μ C = ENNReal.ofReal (1 / (2 : ℝ) ^ (k + 1)) * μ E := by
      intro p hp
      have hdiff_meas : MeasurableSet (B (p + 1) \ B p) := (hBm (p + 1)).diff (hBm p)
      have hfin_p : μ (B p) ≠ ⊤ :=
        ne_top_of_le_ne_top hE_fin (measure_mono (hBsub p))
      have hdiff_vol : μ (B (p + 1) \ B p) = ENNReal.ofReal (1 / (2 : ℝ) ^ k) * μ E := by
        rw [measure_sdiff (hBmono (Nat.le_succ p)) (hBm p).nullMeasurableSet hfin_p,
          hBvol (by omega), hBvol hp.le]
        have hsplit : ENNReal.ofReal (((p + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k) * μ E =
            ENNReal.ofReal ((p : ℝ) / (2 : ℝ) ^ k) * μ E +
              ENNReal.ofReal (1 / (2 : ℝ) ^ k) * μ E := by
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2
          push_cast
          ring
        rw [hsplit]
        exact ENNReal.add_sub_cancel_left
          (mul_ne_top ENNReal.ofReal_ne_top hE_fin)
      have hle : ENNReal.ofReal (1 / (2 : ℝ) ^ (k + 1)) * μ E ≤ μ (B (p + 1) \ B p) := by
        rw [hdiff_vol]
        refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) (zero_le (a := μ E))
        exact one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))
      exact IsAtomless.exists_subset_measure_eq hdiff_meas hle
    let C : (p : ℕ) → p < 2 ^ k → Set X := fun p hp ↦ (hhalf p hp).choose
    have hCm : ∀ p hp, MeasurableSet (C p hp) := fun p hp ↦ (hhalf p hp).choose_spec.1
    have hCsub : ∀ p hp, C p hp ⊆ B (p + 1) \ B p := fun p hp ↦ (hhalf p hp).choose_spec.2.1
    have hCvol : ∀ p hp, μ (C p hp) = ENNReal.ofReal (1 / (2 : ℝ) ^ (k + 1)) * μ E :=
      fun p hp ↦ (hhalf p hp).choose_spec.2.2
    let B' : ℕ → Set X := dyadicRefineStep E k B C
    have hB'm : ∀ m, MeasurableSet (B' m) := by
      intro m
      dsimp only [B', dyadicRefineStep]
      split_ifs with hm he
      · exact hBm (m / 2)
      · exact (hBm (m / 2)).union (hCm (m / 2) (by rw [pow_succ'] at hm; omega))
      · exact hE
    have hB'sub : ∀ m, B' m ⊆ E := by
      intro m
      dsimp only [B', dyadicRefineStep]
      split_ifs with hm he
      · exact hBsub (m / 2)
      · exact union_subset (hBsub (m / 2))
          ((hCsub (m / 2) (by rw [pow_succ'] at hm; omega)).trans
            (sdiff_subset.trans (hBsub (m / 2 + 1))))
      · exact Subset.rfl
    have hB'0 : B' 0 = ∅ := by
      have hpos : 0 < 2 ^ (k + 1) := pow_pos (by norm_num) _
      simp [B', dyadicRefineStep, hpos, hB0]
    have hB'full : B' (2 ^ (k + 1)) = E := by simp [B', dyadicRefineStep]
    have hB'succ : ∀ m, B' m ⊆ B' (m + 1) := by
      intro m
      by_cases hm1 : m + 1 < 2 ^ (k + 1)
      · have hm : m < 2 ^ (k + 1) := Nat.lt_of_succ_lt hm1
        dsimp only [B', dyadicRefineStep]
        rw [dite_eq_left hm, dite_eq_left hm1]
        rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · have hm_mul : r + r < 2 * 2 ^ k := by rwa [pow_succ'] at hm
          have he : Even (r + r) := ⟨r, rfl⟩
          have hno : ¬ Even (r + r + 1) := fun ⟨q, hq⟩ ↦ by omega
          rw [ite_eq_left he, ite_eq_right hno]
          have hdiv : (r + r + 1) / 2 = (r + r) / 2 := by omega
          simp only [hdiv]
          exact subset_union_left
        · have hm_mul : 2 * r + 1 < 2 * 2 ^ k := by rwa [pow_succ'] at hm
          have ho : Odd (2 * r + 1) := ⟨r, rfl⟩
          have he1 : Even (2 * r + 1 + 1) := ho.add_odd odd_one
          rw [ite_eq_right (Nat.not_even_iff_odd.mpr ho), ite_eq_left he1]
          have hdiv : (2 * r + 1 + 1) / 2 = (2 * r + 1) / 2 + 1 := by omega
          simp only [hdiv]
          refine union_subset (hBmono (Nat.le_succ _)) ?_
          exact (hCsub ((2 * r + 1) / 2) (by omega)).trans sdiff_subset
      · have hfull : B' (m + 1) = E := by simp [B', dyadicRefineStep, hm1]
        rw [hfull]
        exact hB'sub m
    have hB'mono : ∀ {p q}, p ≤ q → B' p ⊆ B' q :=
      fun hpq ↦ monotone_nat_of_le_succ hB'succ hpq
    have hB'vol : ∀ {m}, m ≤ 2 ^ (k + 1) →
        μ (B' m) = ENNReal.ofReal ((m : ℝ) / (2 : ℝ) ^ (k + 1)) * μ E := by
      intro m hm
      rcases eq_or_lt_of_le hm with rfl | hlt
      · rw [hB'full, Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity),
          ENNReal.ofReal_one, one_mul]
      · have hlt_mul : m < 2 * 2 ^ k := by rwa [pow_succ'] at hlt
        dsimp only [B', dyadicRefineStep]
        rw [dite_eq_left hlt]
        rcases Nat.even_or_odd m with he | ho
        · rw [ite_eq_left he, hBvol (by omega)]
          congr 2
          rcases he with ⟨r, rfl⟩
          have hr2 : (r + r) / 2 = r := by omega
          rw [hr2, pow_succ]
          push_cast
          field_simp
          ring
        · rw [ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
          have hdisj : Disjoint (B (m / 2)) (C (m / 2) (by omega)) :=
            disjoint_iff_inter_eq_empty.mpr <| by
              ext x
              simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
              intro hxB hxC
              exact ((hCsub (m / 2) (by omega)) hxC).2 hxB
          rw [measure_union hdisj (hCm (m / 2) (by omega)),
            hBvol (by omega), hCvol (m / 2) (by omega),
            ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2
          rcases ho with ⟨r, rfl⟩
          have hr2 : (2 * r + 1) / 2 = r := by omega
          rw [hr2, pow_succ]
          push_cast
          field_simp
    exact ⟨B', hB'm, hB'sub, hB'0, hB'full, hB'mono, hB'vol⟩
  have hstep_even : ∀ k (s : P k) {p}, p ≤ 2 ^ k → (refineObj k s).1 (2 * p) = s.1 p := by
    intro k ⟨B, hBm, hBsub, hB0, hBfull, hBmono, hBvol⟩ p hp
    rcases eq_or_lt_of_le hp with rfl | hlt
    · rw [← pow_succ', (refineObj k ⟨B, hBm, hBsub, hB0, hBfull, hBmono, hBvol⟩).2.2.2.2.1]
      exact hBfull.symm
    · have hlt' : 2 * p < 2 ^ (k + 1) := by rw [pow_succ']; omega
      dsimp only [refineObj, dyadicRefineStep]
      rw [dite_eq_left hlt', ite_eq_left (even_two_mul p)]
      congr 1
      omega
  let seq : (k : ℕ) → P k := fun k ↦ Nat.rec h0 refineObj k
  refine ⟨⟨fun k ↦ (seq k).1, fun k ↦ (seq k).2.1, fun k ↦ (seq k).2.2.1,
    fun k ↦ (seq k).2.2.2.1, fun k ↦ (seq k).2.2.2.2.1, fun k ↦ (seq k).2.2.2.2.2.1, ?_,
    fun k ↦ (seq k).2.2.2.2.2.2⟩⟩
  intro k p hp
  exact hstep_even k (seq k) hp

/-- Uniform random variable on $E$ induced by a nested dyadic filtration `F : DyadicFiltration μ E`
(and taking value $0$ outside $E$). -/
noncomputable def dyadicUniformRV {E : Set X} (F : DyadicFiltration μ E) (x : X) : ℝ := by
  classical
  exact if x ∈ E then
    sInf {q : ℝ | ∃ k p : ℕ, p ≤ 2 ^ k ∧ q = (p : ℝ) / (2 : ℝ) ^ k ∧ x ∈ F.sets k p}
  else 0

lemma dyadicUniformRV_nonneg {E : Set X} (F : DyadicFiltration μ E) (x : X) :
    0 ≤ dyadicUniformRV F x := by
  dsimp only [dyadicUniformRV]
  split_ifs with hx
  · refine Real.sInf_nonneg ?_
    rintro q ⟨k, p, _, rfl, _⟩
    positivity
  · exact le_rfl

lemma dyadicUniformRV_le_one {E : Set X} (F : DyadicFiltration μ E) (x : X) :
    dyadicUniformRV F x ≤ 1 := by
  dsimp only [dyadicUniformRV]
  split_ifs with hx
  · refine csInf_le ⟨0, by rintro q ⟨k, p, _, rfl, _⟩; positivity⟩ ?_
    refine ⟨0, 1, le_rfl, by simp, ?_⟩
    rw [← F.full_eq 0, pow_zero] at hx
    exact hx
  · exact zero_le_one

lemma dyadicUniformRV_lt_iff {E : Set X} (F : DyadicFiltration μ E) {x : X} (hx : x ∈ E)
    {t : ℝ} (_ht : 0 < t) :
    dyadicUniformRV F x < t ↔
      ∃ k p : ℕ, p ≤ 2 ^ k ∧ (p : ℝ) / (2 : ℝ) ^ k < t ∧ x ∈ F.sets k p := by
  have hne :
      {q : ℝ | ∃ k p : ℕ, p ≤ 2 ^ k ∧ q = (p : ℝ) / (2 : ℝ) ^ k ∧ x ∈ F.sets k p}.Nonempty := by
    refine ⟨1, 0, 1, le_rfl, by simp, ?_⟩
    rw [← F.full_eq 0, pow_zero] at hx
    exact hx
  have hbdd :
      BddBelow {q : ℝ | ∃ k p : ℕ, p ≤ 2 ^ k ∧ q = (p : ℝ) / (2 : ℝ) ^ k ∧ x ∈ F.sets k p} :=
    ⟨0, by rintro q ⟨k, p, _, rfl, _⟩; positivity⟩
  dsimp only [dyadicUniformRV]
  rw [ite_eq_left hx, csInf_lt_iff hbdd hne]
  constructor
  · rintro ⟨q, ⟨k, p, hp, rfl, hxB⟩, hqt⟩
    exact ⟨k, p, hp, hqt, hxB⟩
  · rintro ⟨k, p, hp, hqt, hxB⟩
    exact ⟨(p : ℝ) / (2 : ℝ) ^ k, ⟨k, p, hp, rfl, hxB⟩, hqt⟩

/-- For every $t \in [0, 1]$, $\mu(\{x \in E \mid U(x) < t\}) = t\,\mu(E)$. -/
theorem measure_dyadicUniformRV_lt {E : Set X} (hE_fin : μ E ≠ ⊤)
    (F : DyadicFiltration μ E) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    μ {x ∈ E | dyadicUniformRV F x < t} = ENNReal.ofReal t * μ E := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · have hemp : {x ∈ E | dyadicUniformRV F x < 0} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
      intro _
      exact dyadicUniformRV_nonneg F x
    rw [hemp, measure_empty, ENNReal.ofReal_zero, zero_mul]
  · let idx : ℕ → ℕ := fun k ↦ Nat.ceil (t * (2 : ℝ) ^ k) - 1
    have hidx_lt : ∀ k : ℕ, (idx k : ℝ) / (2 : ℝ) ^ k < t := by
      intro k
      have hpos : 0 < t * (2 : ℝ) ^ k := by positivity
      have hceil_pos : 1 ≤ Nat.ceil (t * (2 : ℝ) ^ k) := Nat.one_le_iff_ne_zero.mpr
        ((Nat.ceil_pos).mpr hpos).ne'
      rw [div_lt_iff₀ (by positivity)]
      have hsub : ((idx k : ℝ)) = (Nat.ceil (t * (2 : ℝ) ^ k) : ℝ) - 1 := by
        dsimp only [idx]
        rw [Nat.cast_sub hceil_pos, Nat.cast_one]
      rw [hsub]
      linarith [Nat.ceil_lt_add_one hpos.le]
    have hidx_ge : ∀ k : ℕ, t - 1 / (2 : ℝ) ^ k ≤ (idx k : ℝ) / (2 : ℝ) ^ k := by
      intro k
      have hpos : 0 < t * (2 : ℝ) ^ k := by positivity
      have hceil_pos : 1 ≤ Nat.ceil (t * (2 : ℝ) ^ k) := Nat.one_le_iff_ne_zero.mpr
        ((Nat.ceil_pos).mpr hpos).ne'
      have hsub : ((idx k : ℝ)) = (Nat.ceil (t * (2 : ℝ) ^ k) : ℝ) - 1 := by
        dsimp only [idx]
        rw [Nat.cast_sub hceil_pos, Nat.cast_one]
      rw [le_div_iff₀ (by positivity), hsub, sub_mul, one_div_mul_cancel (by positivity)]
      linarith [Nat.le_ceil (t * (2 : ℝ) ^ k)]
    have hidx_le_pow : ∀ k : ℕ, idx k ≤ 2 ^ k := by
      intro k
      have h1 : (idx k : ℝ) ≤ (2 : ℝ) ^ k := by
        have h2 := hidx_lt k
        rw [div_lt_iff₀ (by positivity)] at h2
        nlinarith [show 0 < (2 : ℝ) ^ k by positivity]
      exact_mod_cast h1
    have hunion_eq : {x ∈ E | dyadicUniformRV F x < t} = ⋃ k : ℕ, F.sets k (idx k) := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · rintro ⟨hxE, hlt⟩
        obtain ⟨k, p, hp, hqt, hxB⟩ := (dyadicUniformRV_lt_iff F hxE ht_pos).mp hlt
        refine ⟨k, F.mono k ?_ hxB⟩
        rw [div_lt_iff₀ (by positivity)] at hqt
        have hp_lt_ceil : p < Nat.ceil (t * (2 : ℝ) ^ k) := Nat.lt_ceil.mpr hqt
        dsimp only [idx]
        omega
      · rintro ⟨k, hxB⟩
        have hxE : x ∈ E := F.subset_base k (idx k) hxB
        exact ⟨hxE, (dyadicUniformRV_lt_iff F hxE ht_pos).mpr
          ⟨k, idx k, hidx_le_pow k, hidx_lt k, hxB⟩⟩
    have hmono_sets : Monotone (fun k : ℕ ↦ F.sets k (idx k)) := by
      refine monotone_nat_of_le_succ fun k ↦ ?_
      rw [← F.refine_even k (hidx_le_pow k)]
      refine F.mono (k + 1) ?_
      have h2 := hidx_lt k
      rw [div_lt_iff₀ (by positivity)] at h2
      dsimp only [idx]
      have h1 : ((2 * (Nat.ceil (t * (2 : ℝ) ^ k) - 1) : ℕ) : ℝ) < t * (2 : ℝ) ^ (k + 1) := by
        rw [pow_succ']
        push_cast
        linarith
      have hlt_ceil :
          2 * (Nat.ceil (t * (2 : ℝ) ^ k) - 1) < Nat.ceil (t * (2 : ℝ) ^ (k + 1)) :=
        Nat.lt_ceil.mpr h1
      omega
    rw [hunion_eq, hmono_sets.measure_iUnion]
    refine tendsto_nhds_unique (tendsto_atTop_iSup fun m n hmn ↦ measure_mono (hmono_sets hmn)) ?_
    have hvol_eq : ∀ k : ℕ,
        μ (F.sets k (idx k)) = ENNReal.ofReal ((idx k : ℝ) / (2 : ℝ) ^ k) * μ E :=
      fun k ↦ F.measure_sets k (hidx_le_pow k)
    simp_rw [hvol_eq]
    have hlim_ratio : Tendsto (fun k : ℕ ↦ (idx k : ℝ) / (2 : ℝ) ^ k) atTop (𝓝 t) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun k : ℕ ↦ t - 1 / (2 : ℝ) ^ k) (h := fun _ ↦ t) ?_ tendsto_const_nhds
        hidx_ge (fun k ↦ (hidx_lt k).le)
      have hpow : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
      simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hpow)
    exact ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto t).comp hlim_ratio)
      (Or.inr hE_fin)

/-- For every $t \in [0, 1]$, $\mu(\{x \in E \mid U(x) \le t\}) = t\,\mu(E)$. -/
theorem measure_dyadicUniformRV_le {E : Set X} (hE_fin : μ E ≠ ⊤)
    (F : DyadicFiltration μ E) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    μ {x ∈ E | dyadicUniformRV F x ≤ t} = ENNReal.ofReal t * μ E := by
  rcases eq_or_lt_of_le ht1 with rfl | ht_lt
  · have hfull : {x ∈ E | dyadicUniformRV F x ≤ 1} = E := by
      ext x
      simp only [mem_ofPred_eq, and_iff_left_iff_imp]
      intro _
      exact dyadicUniformRV_le_one F x
    rw [hfull, ENNReal.ofReal_one, one_mul]
  · let seq_t : ℕ → ℝ := fun n ↦ min 1 (t + 1 / ((n : ℝ) + 1))
    have hinter_eq : {x ∈ E | dyadicUniformRV F x ≤ t} =
        ⋂ n : ℕ, {x ∈ E | dyadicUniformRV F x < seq_t n} := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter]
      refine ⟨fun ⟨hxE, hle⟩ n ↦ ⟨hxE, ?_⟩, fun h ↦ ⟨(h 0).1, ?_⟩⟩
      · exact lt_min (lt_of_le_of_lt hle ht_lt)
          (by linarith [show 0 < 1 / ((n : ℝ) + 1) by positivity])
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        have hlt_n := (h n).2
        rcases le_total 1 (t + 1 / ((n : ℝ) + 1)) with h1 | h1
        · simp only [seq_t, min_eq_left h1] at hlt_n
          linarith
        · simp only [seq_t, min_eq_right h1] at hlt_n
          linarith
    have hanti_sets : Antitone (fun n : ℕ ↦ {x ∈ E | dyadicUniformRV F x < seq_t n}) := by
      intro m n hmn x ⟨hxE, hlt⟩
      refine ⟨hxE, lt_of_lt_of_le hlt (min_le_min le_rfl ?_)⟩
      have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
      linarith
    have hmeas_sets : ∀ n : ℕ, MeasurableSet {x ∈ E | dyadicUniformRV F x < seq_t n} := by
      intro n
      have hseq_pos : 0 < seq_t n := lt_min zero_lt_one (by positivity)
      have heq : {x ∈ E | dyadicUniformRV F x < seq_t n} = ⋃ k : ℕ,
          ⋃ p ∈ {p : ℕ | p ≤ 2 ^ k ∧ (p : ℝ) / (2 : ℝ) ^ k < seq_t n}, F.sets k p := by
        ext x
        simp only [mem_ofPred_eq, mem_iUnion]
        constructor
        · rintro ⟨hxE, hlt⟩
          obtain ⟨k, p, hp, hqt, hxB⟩ := (dyadicUniformRV_lt_iff F hxE hseq_pos).mp hlt
          exact ⟨k, p, ⟨hp, hqt⟩, hxB⟩
        · rintro ⟨k, p, ⟨hp, hqt⟩, hxB⟩
          have hxE := F.subset_base k p hxB
          exact ⟨hxE, (dyadicUniformRV_lt_iff F hxE hseq_pos).mpr ⟨k, p, hp, hqt, hxB⟩⟩
      rw [heq]
      exact MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun p ↦
        MeasurableSet.iUnion fun _ ↦ F.measurable_sets k p
    have hfin0 : μ {x ∈ E | dyadicUniformRV F x < seq_t 0} ≠ ⊤ :=
      ne_top_of_le_ne_top hE_fin (measure_mono fun _ h ↦ h.1)
    rw [hinter_eq, tendsto_nhds_unique
      (tendsto_measure_iInter_atTop
        (fun n ↦ (hmeas_sets n).nullMeasurableSet) hanti_sets ⟨0, hfin0⟩)]
    have hvol_n : ∀ n : ℕ,
        μ {x ∈ E | dyadicUniformRV F x < seq_t n} = ENNReal.ofReal (seq_t n) * μ E := by
      intro n
      exact measure_dyadicUniformRV_lt hE_fin F
        (le_min zero_le_one (by positivity)) (min_le_left _ _)
    have hlim_seq : Tendsto seq_t atTop (𝓝 t) := by
      have hdiv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hmin_eq : min 1 t = t := min_eq_right ht_lt.le
      rw [← hmin_eq]
      exact tendsto_const_nhds.min (by simpa only [add_zero] using tendsto_const_nhds.add hdiv)
    have hlim_meas : Tendsto (fun n : ℕ ↦ μ {x ∈ E | dyadicUniformRV F x < seq_t n}) atTop
        (𝓝 (ENNReal.ofReal t * μ E)) := by
      simp_rw [hvol_n]
      exact ENNReal.Tendsto.mul_const
        ((ENNReal.continuous_ofReal.tendsto t).comp hlim_seq) (Or.inr hE_fin)
    exact hlim_meas

/-- Measurability of `dyadicUniformRV F` on $X$. -/
theorem measurable_dyadicUniformRV {E : Set X} (hE : MeasurableSet E)
    (F : DyadicFiltration μ E) : Measurable (dyadicUniformRV F) := by
  refine measurable_of_Iio fun t ↦ ?_
  change MeasurableSet {x : X | dyadicUniformRV F x < t}
  by_cases ht : 0 < t
  · have heq : {x : X | dyadicUniformRV F x < t} =
        Eᶜ ∪ ⋃ k : ℕ, ⋃ p ∈ {p : ℕ | p ≤ 2 ^ k ∧ (p : ℝ) / (2 : ℝ) ^ k < t}, F.sets k p := by
      ext x
      simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_iUnion]
      by_cases hxE : x ∈ E
      · simp only [hxE, not_true_eq_false, false_or, dyadicUniformRV_lt_iff F hxE ht]
        constructor
        · rintro ⟨k, p, hp, hqt, hxB⟩; exact ⟨k, p, ⟨hp, hqt⟩, hxB⟩
        · rintro ⟨k, p, ⟨hp, hqt⟩, hxB⟩; exact ⟨k, p, hp, hqt, hxB⟩
      · simp [hxE, dyadicUniformRV, ht]
    rw [heq]
    exact hE.compl.union (MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun p ↦
      MeasurableSet.iUnion fun _ ↦ F.measurable_sets k p)
  · have hemp : {x : X | dyadicUniformRV F x < t} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact (not_lt.mp ht).trans (dyadicUniformRV_nonneg F x)
    rw [hemp]
    exact MeasurableSet.empty

/-- Pullback of a function $g$ on $(a, b]$ onto $E$ via `dyadicUniformRV F` (taking value $0$ on
$E^c \cup \{U = 0\}$). -/
noncomputable def atomPullback (g : ℝ → ℝ) (a b : ℝ) {E : Set X}
    (F : DyadicFiltration μ E) (x : X) : ℝ := by
  classical
  exact if x ∈ E ∧ 0 < dyadicUniformRV F x then
    g (a + (b - a) * dyadicUniformRV F x)
  else 0

theorem atomPullback_def (g : ℝ → ℝ) (a b : ℝ) {E : Set X}
    (F : DyadicFiltration μ E) (x : X) :
    atomPullback g a b F x = by
      classical
      exact if x ∈ E ∧ 0 < dyadicUniformRV F x then
        g (a + (b - a) * dyadicUniformRV F x)
      else 0 := rfl

lemma atomPullback_eq_zero_of_notMem (g : ℝ → ℝ) (a b : ℝ) {E : Set X}
    (F : DyadicFiltration μ E) {x : X} (hx : x ∉ E) :
    atomPullback g a b F x = 0 := by
  dsimp only [atomPullback]
  exact ite_eq_right fun h ↦ (hx h.1).elim

lemma atomPullback_nonneg {g : ℝ → ℝ} (hg_nn : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ g t)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    {E : Set X} (F : DyadicFiltration μ E) (x : X) :
    0 ≤ atomPullback g a b F x := by
  dsimp only [atomPullback]
  split_ifs with hx
  · refine hg_nn _ ⟨?_, ?_⟩
    · have : 0 < (b - a) * dyadicUniformRV F x := mul_pos (sub_pos.mpr hab) hx.2
      linarith
    · have : (b - a) * dyadicUniformRV F x ≤ b - a :=
        mul_le_of_le_one_right (sub_nonneg.mpr hab.le) (dyadicUniformRV_le_one F x)
      linarith
  · exact le_rfl

lemma atomPullback_le {g : ℝ → ℝ} {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hg_le : ∀ t ∈ Ioc (0 : ℝ) 1, g t ≤ M₀)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    {E : Set X} (F : DyadicFiltration μ E) (x : X) :
    atomPullback g a b F x ≤ M₀ := by
  dsimp only [atomPullback]
  split_ifs with hx
  · refine hg_le _ ⟨?_, ?_⟩
    · have : 0 < (b - a) * dyadicUniformRV F x := mul_pos (sub_pos.mpr hab) hx.2
      linarith
    · have : (b - a) * dyadicUniformRV F x ≤ b - a :=
        mul_le_of_le_one_right (sub_nonneg.mpr hab.le) (dyadicUniformRV_le_one F x)
      linarith
  · exact hM₀

/-- Measurability of `atomPullback g a b F` when $g$ is antitone on $(0, 1]$. -/
theorem measurable_atomPullback {g : ℝ → ℝ} (hg_anti : AntitoneOn g (Ioc (0 : ℝ) 1))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    {E : Set X} (hE : MeasurableSet E) (F : DyadicFiltration μ E) :
    Measurable (atomPullback g a b F) := by
  let S : Set X := {x : X | x ∈ E ∧ 0 < dyadicUniformRV F x}
  have hU_meas : Measurable (dyadicUniformRV F) := measurable_dyadicUniformRV hE F
  have hS_meas : MeasurableSet S := hE.inter (measurableSet_lt measurable_const hU_meas)
  let g_ext : ℝ → ℝ := Function.extend (Subtype.val : Ioc (0 : ℝ) 1 → ℝ)
    (fun t : Ioc (0 : ℝ) 1 ↦ g t) (fun _ ↦ (0 : ℝ))
  have hg_sub_anti : Antitone (fun t : Ioc (0 : ℝ) 1 ↦ g t) :=
    fun t s hts ↦ hg_anti t.2 s.2 hts
  have hg_ext_meas : Measurable g_ext :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ioc).measurable_extend
      hg_sub_anti.measurable measurable_const
  have hcomp_meas : Measurable (fun x : X ↦ g_ext (a + (b - a) * dyadicUniformRV F x)) :=
    hg_ext_meas.comp (measurable_const.add (measurable_const.mul hU_meas))
  have heq : atomPullback g a b F =
      S.indicator (fun x ↦ g_ext (a + (b - a) * dyadicUniformRV F x)) := by
    ext x
    by_cases hx : x ∈ S
    · have ht_mem : a + (b - a) * dyadicUniformRV F x ∈ Ioc (0 : ℝ) 1 := by
        refine ⟨?_, ?_⟩
        · have : 0 < (b - a) * dyadicUniformRV F x := mul_pos (sub_pos.mpr hab) hx.2
          linarith
        · have : (b - a) * dyadicUniformRV F x ≤ b - a :=
            mul_le_of_le_one_right (sub_nonneg.mpr hab.le) (dyadicUniformRV_le_one F x)
          linarith
      simp only [atomPullback, S, mem_ofPred_eq] at hx ⊢
      rw [ite_eq_left hx, indicator_of_mem hx]
      exact (Subtype.val_injective.extend_apply (fun t : Ioc (0 : ℝ) 1 ↦ g t)
        (fun _ ↦ (0 : ℝ)) ⟨a + (b - a) * dyadicUniformRV F x, ht_mem⟩).symm
    · simp only [atomPullback, S, mem_ofPred_eq] at hx ⊢
      rw [ite_eq_right hx, indicator_of_notMem hx]
  rw [heq]
  exact hcomp_meas.indicator hS_meas

/-- Superlevel measure identity on $E$ for `atomPullback g a b F`. -/
theorem measure_atomPullback_gt {g : ℝ → ℝ}
    (hg_anti : AntitoneOn g (Ioc (0 : ℝ) 1))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    {E : Set X} (_hE : MeasurableSet E) (hE_fin : μ E ≠ ⊤) (F : DyadicFiltration μ E)
    {y : ℝ} (_hy : 0 ≤ y) :
    μ {x ∈ E | y < atomPullback g a b F x} =
      ENNReal.ofReal ((b - a)⁻¹) * volume {t ∈ Ioc a b | y < g t} * μ E := by
  let J : Set ℝ := {t ∈ Ioc a b | y < g t}
  let ty : ℝ := sSup (insert a J)
  have hne : (insert a J).Nonempty := ⟨a, mem_insert a J⟩
  have hbdd_above : BddAbove (insert a J) := by
    refine ⟨b, ?_⟩
    rintro t (rfl | ht)
    · exact hab.le
    · exact ht.1.2
  have ha_le_ty : a ≤ ty := le_csSup hbdd_above (mem_insert a J)
  have hty_le_b : ty ≤ b := csSup_le hne <| by
    rintro t (rfl | ht)
    · exact hab.le
    · exact ht.1.2
  have hJ_sub : J ⊆ Ioc a ty := by
    intro t ht
    exact ⟨ht.1.1, le_csSup hbdd_above (mem_insert_of_mem a ht)⟩
  have hIoo_sub : Ioo a ty ⊆ J := by
    intro t ht
    obtain ⟨s, hs_mem, hts⟩ := (lt_csSup_iff hbdd_above hne).mp ht.2
    rcases mem_insert_iff.mp hs_mem with rfl | hsJ
    · exact absurd hts (not_lt_of_gt ht.1)
    · refine ⟨⟨ht.1, ht.2.le.trans hty_le_b⟩, lt_of_lt_of_le hsJ.2 ?_⟩
      exact hg_anti ⟨by linarith [ht.1], ht.2.le.trans (hty_le_b.trans hb)⟩
        ⟨by linarith [hsJ.1.1], hsJ.1.2.trans hb⟩ hts.le
  have hvol_J : volume J = ENNReal.ofReal (ty - a) := by
    have hle : volume J ≤ ENNReal.ofReal (ty - a) :=
      (measure_mono hJ_sub).trans (by rw [Real.volume_Ioc])
    have hge : ENNReal.ofReal (ty - a) ≤ volume J := by
      have h1 : ENNReal.ofReal (ty - a) = volume (Ioo a ty) := by rw [Real.volume_Ioo]
      rw [h1]
      exact measure_mono hIoo_sub
    exact le_antisymm hle hge
  let r : ℝ := (ty - a) / (b - a)
  have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr ha_le_ty) (sub_nonneg.mpr hab.le)
  have hr1 : r ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right hty_le_b a)
  have hsub1 : {x ∈ E | dyadicUniformRV F x < r} \ {x ∈ E | dyadicUniformRV F x ≤ 0} ⊆
      {x ∈ E | y < atomPullback g a b F x} := by
    rintro x ⟨⟨hxE, hlt_r⟩, hnot_le0⟩
    have hxU_pos : 0 < dyadicUniformRV F x := not_le.mp fun hle ↦ hnot_le0 ⟨hxE, hle⟩
    refine ⟨hxE, ?_⟩
    dsimp only [atomPullback]
    rw [ite_eq_left ⟨hxE, hxU_pos⟩]
    have ht_lt_ty : a + (b - a) * dyadicUniformRV F x < ty := by
      dsimp only [r] at hlt_r
      rw [lt_div_iff₀ (sub_pos.mpr hab)] at hlt_r
      linarith
    have ht_gt_a : a < a + (b - a) * dyadicUniformRV F x := by
      have : 0 < (b - a) * dyadicUniformRV F x := mul_pos (sub_pos.mpr hab) hxU_pos
      linarith
    exact (hIoo_sub ⟨ht_gt_a, ht_lt_ty⟩).2
  have hsub2 : {x ∈ E | y < atomPullback g a b F x} ⊆ {x ∈ E | dyadicUniformRV F x ≤ r} := by
    rintro x ⟨hxE, hgt_y⟩
    refine ⟨hxE, ?_⟩
    by_cases hxU_pos : 0 < dyadicUniformRV F x
    · dsimp only [atomPullback] at hgt_y
      rw [ite_eq_left ⟨hxE, hxU_pos⟩] at hgt_y
      have ht_mem_J : a + (b - a) * dyadicUniformRV F x ∈ J := by
        refine ⟨⟨?_, ?_⟩, hgt_y⟩
        · have : 0 < (b - a) * dyadicUniformRV F x := mul_pos (sub_pos.mpr hab) hxU_pos
          linarith
        · have : (b - a) * dyadicUniformRV F x ≤ b - a :=
            mul_le_of_le_one_right (sub_nonneg.mpr hab.le) (dyadicUniformRV_le_one F x)
          linarith
      have ht_le_ty := (hJ_sub ht_mem_J).2
      dsimp only [r]
      rw [le_div_iff₀ (sub_pos.mpr hab)]
      linarith
    · exact (not_lt.mp hxU_pos).trans hr0
  have hmeas_zero : μ {x ∈ E | dyadicUniformRV F x ≤ 0} = 0 := by
    rw [measure_dyadicUniformRV_le hE_fin F le_rfl zero_le_one, ENNReal.ofReal_zero, zero_mul]
  have hmeas_lhs : μ {x ∈ E | y < atomPullback g a b F x} = ENNReal.ofReal r * μ E := by
    refine le_antisymm
      ((measure_mono hsub2).trans (measure_dyadicUniformRV_le hE_fin F hr0 hr1).le) ?_
    have hdiff_le : μ {x ∈ E | dyadicUniformRV F x < r} ≤
        μ ({x ∈ E | dyadicUniformRV F x < r} \ {x ∈ E | dyadicUniformRV F x ≤ 0}) +
          μ {x ∈ E | dyadicUniformRV F x ≤ 0} :=
      (measure_mono (subset_sdiff_union _ _)).trans (measure_union_le _ _)
    rw [hmeas_zero, add_zero, measure_dyadicUniformRV_lt hE_fin F hr0 hr1] at hdiff_le
    exact hdiff_le.trans (measure_mono hsub1)
  rw [hmeas_lhs, hvol_J, ← ENNReal.ofReal_mul (inv_nonneg.mpr (sub_nonneg.mpr hab.le)),
    inv_mul_eq_div]

/-- Integral identity on $E$ for `atomPullback g a b F`. -/
theorem setIntegral_atomPullback {g : ℝ → ℝ} {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hg_nn : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ g t)
    (hg_anti : AntitoneOn g (Ioc (0 : ℝ) 1))
    (hg_le : ∀ t ∈ Ioc (0 : ℝ) 1, g t ≤ M₀)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    {E : Set X} (hE : MeasurableSet E) (hE_fin : μ E ≠ ⊤) (F : DyadicFiltration μ E) :
    ∫ x in E, atomPullback g a b F x ∂μ = ((μ E).toReal / (b - a)) * ∫ t in a..b, g t := by
  let ψ := atomPullback g a b F
  have hψ_meas : Measurable ψ := measurable_atomPullback hg_anti ha hab hb hE F
  have hψ_nn : ∀ x, 0 ≤ ψ x := atomPullback_nonneg hg_nn ha hab hb F
  have hψ_le : ∀ x, ψ x ≤ M₀ := atomPullback_le hM₀ hg_le ha hab hb F
  let g_ext : ℝ → ℝ := Function.extend (Subtype.val : Ioc (0 : ℝ) 1 → ℝ)
    (fun t : Ioc (0 : ℝ) 1 ↦ g t) (fun _ ↦ (0 : ℝ))
  have hg_sub_anti : Antitone (fun t : Ioc (0 : ℝ) 1 ↦ g t) :=
    fun t s hts ↦ hg_anti t.2 s.2 hts
  have hg_ext_meas : Measurable g_ext :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ioc).measurable_extend
      hg_sub_anti.measurable measurable_const
  have hg_ext_eq : ∀ t ∈ Ioc a b, g_ext t = g t := fun t ht ↦
    Subtype.val_injective.extend_apply (fun s : Ioc (0 : ℝ) 1 ↦ g s) (fun _ ↦ (0 : ℝ))
      ⟨t, ⟨lt_of_le_of_lt ha ht.1, ht.2.trans hb⟩⟩
  have h1 : ∫⁻ x in E, ENNReal.ofReal (ψ x) ∂μ =
      ∫⁻ y in Ioi (0 : ℝ), μ.restrict E {x | y < ψ x} :=
    lintegral_eq_lintegral_meas_lt (μ.restrict E)
      (Eventually.of_forall hψ_nn) hψ_meas.aemeasurable
  have h2 : ∫⁻ t in Ioc a b, ENNReal.ofReal (g_ext t) =
      ∫⁻ y in Ioi (0 : ℝ), (volume.restrict (Ioc a b)) {t | y < g_ext t} :=
    lintegral_eq_lintegral_meas_lt (volume.restrict (Ioc a b))
      (Eventually.of_forall fun t ↦ by
        by_cases ht : t ∈ Ioc (0 : ℝ) 1
        · have heq : g_ext t = g t := Subtype.val_injective.extend_apply
            (fun s : Ioc (0 : ℝ) 1 ↦ g s) (fun _ ↦ (0 : ℝ)) ⟨t, ht⟩
          rw [heq]; exact hg_nn t ht
        · have hzero : g_ext t = 0 :=
            Function.extend_apply' _ _ _ (fun ⟨s, hs⟩ ↦ ht (hs ▸ s.2))
          rw [hzero]
          exact le_rfl)
      hg_ext_meas.aemeasurable
  have hlint_eq : ∫⁻ x in E, ENNReal.ofReal (ψ x) ∂μ =
      ENNReal.ofReal ((b - a)⁻¹) * μ E * ∫⁻ t in Ioc a b, ENNReal.ofReal (g t) := by
    have hg_congr : ∫⁻ t in Ioc a b, ENNReal.ofReal (g t) =
        ∫⁻ t in Ioc a b, ENNReal.ofReal (g_ext t) :=
      setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by rw [hg_ext_eq t ht]
    rw [h1, hg_congr, h2, ← lintegral_const_mul' _ _
      (mul_ne_top ENNReal.ofReal_ne_top hE_fin)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [Measure.restrict_apply' hE, Measure.restrict_apply' measurableSet_Ioc]
    have hset_psi : {x | y < ψ x} ∩ E = {x ∈ E | y < ψ x} := by ext x; simp [and_comm]
    have hset_g : {t | y < g_ext t} ∩ Ioc a b = {t ∈ Ioc a b | y < g t} := by
      ext t
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioc]
      refine ⟨fun ⟨hgt, ht⟩ ↦ ⟨ht, by rwa [hg_ext_eq t ht] at hgt⟩,
        fun ⟨ht, hgt⟩ ↦ ⟨by rwa [hg_ext_eq t ht], ht⟩⟩
    rw [hset_psi, hset_g, measure_atomPullback_gt hg_anti ha hab hb hE hE_fin F hy.le]
    ring
  have hint_psi : IntegrableOn ψ E μ := by
    refine Integrable.mono' (g := fun _ ↦ M₀)
      (integrableOn_const hE_fin) hψ_meas.aestronglyMeasurable ?_
    refine (ae_restrict_mem hE).mono fun x _ ↦ ?_
    rw [Real.norm_of_nonneg (hψ_nn x)]
    exact hψ_le x
  have hint_g : IntegrableOn g (Ioc a b) := by
    have hsub_meas : AEMeasurable g (volume.restrict (Ioc a b)) :=
      hg_ext_meas.aemeasurable.congr
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ hg_ext_eq t ht)
    refine Integrable.mono' (g := fun _ ↦ M₀)
      (integrableOn_const (by simp)) hsub_meas.aestronglyMeasurable ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
    have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_lt ha ht.1, ht.2.trans hb⟩
    rw [Real.norm_of_nonneg (hg_nn t ht1)]
    exact hg_le t ht1
  have hboch_psi := ofReal_integral_eq_lintegral_ofReal hint_psi (Eventually.of_forall hψ_nn)
  have hboch_g := ofReal_integral_eq_lintegral_ofReal hint_g
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
      hg_nn t ⟨lt_of_le_of_lt ha ht.1, ht.2.trans hb⟩)
  rw [intervalIntegral.integral_of_le hab.le]
  have hprod_eq : ENNReal.ofReal (∫ x in E, ψ x ∂μ) =
      ENNReal.ofReal (((μ E).toReal / (b - a)) * ∫ t in Ioc a b, g t) := by
    rw [hboch_psi, hlint_eq, ← hboch_g, ← ENNReal.ofReal_toReal hE_fin,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (sub_nonneg.mpr hab.le)),
      ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hab.le))
        ENNReal.toReal_nonneg)]
    congr 1
    rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    ring
  exact (ENNReal.ofReal_eq_ofReal_iff
    (setIntegral_nonneg hE fun x _ ↦ hψ_nn x)
    (mul_nonneg (div_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr hab.le))
      (setIntegral_nonneg measurableSet_Ioc fun t ht ↦
        hg_nn t ⟨lt_of_le_of_lt ha ht.1, ht.2.trans hb⟩))).mp hprod_eq

end DyadicFiltration

end

end Papers.arxiv_2104_03585
