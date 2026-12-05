module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonis Antonopoulos, Aris Pagourtzis,
   Stavros Petsalakis, Manolis Vasilakis, "Faster Algorithms for $k$-Subset Sum and Variations",
   arXiv:2112.04244, https://arxiv.org/abs/2112.04244. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Defs
public import CslibFrontier.Probability.PMF.Event
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2112_04244.ColorCoding
public import Papers.arxiv_2112_04244.Defs
public import Papers.arxiv_2112_04244.Deterministic
public import Papers.arxiv_2112_04244.DeterministicCard
public import Papers.arxiv_2112_04244.MultiDimFFT
public import Papers.arxiv_2112_04244.RandomizedCard
public import Papers.arxiv_2112_04244.RandomizedKSS
public import Papers.arxiv_2112_04244.RandomizedLayer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 Variations (`SSR`, `kSSR`, $k$-Way Number Partitioning, `MSS`) & Witnesses

Formalizes Section 5 (`sec:further`, `main.tex` L754–797) of Antonopoulos, Pagourtzis,
Petsalakis, and Vasilakis, *Faster Algorithms for $k$-Subset Sum and Variations*
(`arXiv:2112.04244`, `main.tex`):

* Generic deterministic and one-sided-error randomized optimization transfer (`main.tex` L760–766).
* **Subset Sum Ratio (`SSR`, L768–772)** and **$k$-Subset Sum Ratio (`kSSR`, L773–778)**:
  deterministic `Õ(n^{k/(k+1)} t^k)` and randomized `Õ(n + t^k)` solvers.
* **$k$-way Number Partitioning (L779–787)**: proof of the key `t = max(Z) + ⌊Σ(Z)/k⌋` reduction
  lemma (`exists_bounded_kPartition_dominating`) simultaneously preserving or improving all four
  similarity objectives (min-diff, min-ratio, max-min, min-max), yielding deterministic and
  randomized solvers.
* **Multiple Subset Sum (`MSS`, L788–792)**: deterministic `Õ(n^{k/(k+1)} t^k)` and randomized
  `Õ(n + t^k)` solvers.
* **Cardinality-constrained variations (L793–797)**: deterministic `Õ((n^k c^{k^2})^{1/(k+1)} t^k)`
  and randomized `Õ(n + t^k c^k)` transfer theorems via `cardDisjointSS` and
  `cardColorCodingLayer`.
* **Non-vacuity witnesses**: public unconditional non-degenerate joint-hypothesis witnesses for
  the headline theorems.

## Main definitions

* `bestMin`, `bestMax`: optimization extraction over a candidate tuple set.
* `tupleMax`, `tupleMin`, `IsValidKSSR`, `kssrObj`, `IsKPartition`, `partBound`, `partDiffObj`,
  `partMaxMinObj`, `partMinMaxObj`, `IsValidMSS`, `mssObj`.

## Main results

* `bestMin_exact`, `bestMin_prob_ge`, `bestMax_exact`, `bestMax_prob_ge`: deterministic and
  one-sided-error randomized optimization transfer (`main.tex` L764–766).
* `theorem_deterministic_kssr`, `theorem_randomized_kssr`, `theorem_deterministic_ssr`,
  `theorem_randomized_ssr`.
* `exists_bounded_kPartition_dominating`, `theorem_deterministic_kPartition`,
  `theorem_randomized_kPartition`.
* `theorem_deterministic_mss`, `theorem_randomized_mss`.
* `theorem_deterministic_card_variations`, `theorem_randomized_card_variations`.
* `witness_main_kss_nonvacuous`, `witness_layer_and_partition_nonvacuous`.
-/

public section

namespace Papers.arxiv_2112_04244

open Finset Cslib Cslib.Query Cslib.Query.ArithQuery Cslib.Probability.PMF
open scoped ENNReal

/-! ### Generic optimization extraction (`main.tex` L760–766) -/

/-- Minimum value of `obj` over elements of `S` satisfying `P`, or `none` if none exist. -/
noncomputable def bestMin {α : Type*} (P : α → Prop) [DecidablePred P] (obj : α → ℝ)
    (S : Finset α) : Option ℝ := by
  classical
  exact if h : (S.filter P).Nonempty then
    some (((S.filter P).image obj).min' (h.image obj))
  else
    none

/-- Maximum value of `obj` over elements of `S` satisfying `P`, or `none` if none exist. -/
noncomputable def bestMax {α : Type*} (P : α → Prop) [DecidablePred P] (obj : α → ℝ)
    (S : Finset α) : Option ℝ := by
  classical
  exact if h : (S.filter P).Nonempty then
    some (((S.filter P).image obj).max' (h.image obj))
  else
    none

/-- Deterministic exactness of `bestMin`: if `S` agrees with `Feas` on `P`, then `bestMin`
returns the exact global minimum whenever a feasible valid point exists. -/
theorem bestMin_exact {α : Type*} {Feas P : α → Prop} [DecidablePred P] {obj : α → ℝ}
    {S : Finset α} (hexact : ∀ v, P v → (v ∈ S ↔ Feas v)) {v₀ : α} (hF₀ : Feas v₀)
    (hP₀ : P v₀) :
    ∃ opt : ℝ, bestMin P obj S = some opt ∧
      (∃ v, Feas v ∧ P v ∧ obj v = opt) ∧ ∀ v, Feas v → P v → opt ≤ obj v := by
  classical
  have hne : (S.filter P).Nonempty := ⟨v₀, mem_filter.mpr ⟨(hexact v₀ hP₀).mpr hF₀, hP₀⟩⟩
  set opt := ((S.filter P).image obj).min' (hne.image obj)
  refine ⟨opt, by simp only [bestMin, hne, ↓reduceDIte, opt], ?_, ?_⟩
  · have hmem := Finset.min'_mem ((S.filter P).image obj) (hne.image obj)
    obtain ⟨v, hv, hobj⟩ := mem_image.mp hmem
    rw [mem_filter] at hv
    exact ⟨v, (hexact v hv.2).mp hv.1, hv.2, hobj⟩
  · intro v hF hP
    exact Finset.min'_le _ _ (mem_image_of_mem obj (mem_filter.mpr ⟨(hexact v hP).mpr hF, hP⟩))

/-- Deterministic exactness of `bestMax`. -/
theorem bestMax_exact {α : Type*} {Feas P : α → Prop} [DecidablePred P] {obj : α → ℝ}
    {S : Finset α} (hexact : ∀ v, P v → (v ∈ S ↔ Feas v)) {v₀ : α} (hF₀ : Feas v₀)
    (hP₀ : P v₀) :
    ∃ opt : ℝ, bestMax P obj S = some opt ∧
      (∃ v, Feas v ∧ P v ∧ obj v = opt) ∧ ∀ v, Feas v → P v → obj v ≤ opt := by
  classical
  have hne : (S.filter P).Nonempty := ⟨v₀, mem_filter.mpr ⟨(hexact v₀ hP₀).mpr hF₀, hP₀⟩⟩
  set opt := ((S.filter P).image obj).max' (hne.image obj)
  refine ⟨opt, by simp only [bestMax, hne, ↓reduceDIte, opt], ?_, ?_⟩
  · have hmem := Finset.max'_mem ((S.filter P).image obj) (hne.image obj)
    obtain ⟨v, hv, hobj⟩ := mem_image.mp hmem
    rw [mem_filter] at hv
    exact ⟨v, (hexact v hv.2).mp hv.1, hv.2, hobj⟩
  · intro v hF hP
    exact Finset.le_max' _ _ (mem_image_of_mem obj (mem_filter.mpr ⟨(hexact v hP).mpr hF, hP⟩))

/-- Randomized one-sided-error optimality transfer for `bestMin` (`main.tex` L764–766):
if `p` only outputs feasible elements and captures an optimal valid point `v*` with probability
`≥ 1 - δ`, then `bestMin P obj S` returns the exact optimum `some (obj v*)` with probability
`≥ 1 - δ`, and every returned value is achieved by a feasible valid point. -/
theorem bestMin_prob_ge {α : Type*} {Feas P : α → Prop} [DecidablePred P] {obj : α → ℝ}
    {p : PMF (Finset α)} (hsound : ∀ S ∈ p.support, ∀ v ∈ S, Feas v)
    {v_opt : α} (hP_opt : P v_opt)
    (hopt : ∀ v, Feas v → P v → obj v_opt ≤ obj v) {δ : ℝ}
    (hprob : 1 - δ ≤ (p.toOuterMeasure {S | v_opt ∈ S}).toReal) :
    (∀ S ∈ p.support, ∀ r, bestMin P obj S = some r → ∃ v, Feas v ∧ P v ∧ obj v = r) ∧
    1 - δ ≤ (p.toOuterMeasure {S | bestMin P obj S = some (obj v_opt)}).toReal := by
  classical
  have hret_sound : ∀ S ∈ p.support, ∀ r, bestMin P obj S = some r →
      ∃ v, Feas v ∧ P v ∧ obj v = r := by
    intro S hS r hr
    rw [bestMin] at hr
    split_ifs at hr with hne
    · injection hr with hr'
      have hmem := Finset.min'_mem ((S.filter P).image obj) (hne.image obj)
      obtain ⟨v, hv, hobj⟩ := mem_image.mp hmem
      rw [mem_filter] at hv
      exact ⟨v, hsound S hS v hv.1, hv.2, hobj.trans hr'⟩
  refine ⟨hret_sound, ?_⟩
  have hle : p.toOuterMeasure {S | v_opt ∈ S} ≤
      p.toOuterMeasure {S | bestMin P obj S = some (obj v_opt)} := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_le_tsum (fun S ↦ ?_)
    by_cases hmem : v_opt ∈ S
    · by_cases hsupp : S ∈ p.support
      · have hne : (S.filter P).Nonempty := ⟨v_opt, mem_filter.mpr ⟨hmem, hP_opt⟩⟩
        set r := ((S.filter P).image obj).min' (hne.image obj)
        have hr_eq : bestMin P obj S = some r := by simp only [bestMin, hne, ↓reduceDIte, r]
        have hr_le : r ≤ obj v_opt :=
          Finset.min'_le _ _ (mem_image_of_mem obj (mem_filter.mpr ⟨hmem, hP_opt⟩))
        obtain ⟨v, hFv, hPv, hvobj⟩ := hret_sound S hsupp r hr_eq
        have hopt_le : obj v_opt ≤ r := hvobj ▸ hopt v hFv hPv
        have heq : bestMin P obj S = some (obj v_opt) := by rw [hr_eq, le_antisymm hr_le hopt_le]
        simp only [Set.indicator_of_mem (show S ∈ {S | v_opt ∈ S} from hmem),
          Set.indicator_of_mem (show S ∈ {S | bestMin P obj S = some (obj v_opt)} from heq),
          le_refl]
      · have hp0 : p S = 0 := by simpa only [PMF.mem_support_iff, not_not] using hsupp
        simp only [Set.indicator_apply, hp0, ite_self, zero_le]
    · simp only [Set.indicator_of_notMem (show S ∉ {S | v_opt ∈ S} from hmem), zero_le]
  exact hprob.trans (ENNReal.toReal_mono (toOuterMeasure_ne_top p _) hle)

/-- Randomized one-sided-error optimality transfer for `bestMax` (`main.tex` L764–766). -/
theorem bestMax_prob_ge {α : Type*} {Feas P : α → Prop} [DecidablePred P] {obj : α → ℝ}
    {p : PMF (Finset α)} (hsound : ∀ S ∈ p.support, ∀ v ∈ S, Feas v)
    {v_opt : α} (hP_opt : P v_opt)
    (hopt : ∀ v, Feas v → P v → obj v ≤ obj v_opt) {δ : ℝ}
    (hprob : 1 - δ ≤ (p.toOuterMeasure {S | v_opt ∈ S}).toReal) :
    (∀ S ∈ p.support, ∀ r, bestMax P obj S = some r → ∃ v, Feas v ∧ P v ∧ obj v = r) ∧
    1 - δ ≤ (p.toOuterMeasure {S | bestMax P obj S = some (obj v_opt)}).toReal := by
  classical
  have hret_sound : ∀ S ∈ p.support, ∀ r, bestMax P obj S = some r →
      ∃ v, Feas v ∧ P v ∧ obj v = r := by
    intro S hS r hr
    rw [bestMax] at hr
    split_ifs at hr with hne
    · injection hr with hr'
      have hmem := Finset.max'_mem ((S.filter P).image obj) (hne.image obj)
      obtain ⟨v, hv, hobj⟩ := mem_image.mp hmem
      rw [mem_filter] at hv
      exact ⟨v, hsound S hS v hv.1, hv.2, hobj.trans hr'⟩
  refine ⟨hret_sound, ?_⟩
  have hle : p.toOuterMeasure {S | v_opt ∈ S} ≤
      p.toOuterMeasure {S | bestMax P obj S = some (obj v_opt)} := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_le_tsum (fun S ↦ ?_)
    by_cases hmem : v_opt ∈ S
    · by_cases hsupp : S ∈ p.support
      · have hne : (S.filter P).Nonempty := ⟨v_opt, mem_filter.mpr ⟨hmem, hP_opt⟩⟩
        set r := ((S.filter P).image obj).max' (hne.image obj)
        have hr_eq : bestMax P obj S = some r := by simp only [bestMax, hne, ↓reduceDIte, r]
        have hle_r : obj v_opt ≤ r :=
          Finset.le_max' _ _ (mem_image_of_mem obj (mem_filter.mpr ⟨hmem, hP_opt⟩))
        obtain ⟨v, hFv, hPv, hvobj⟩ := hret_sound S hsupp r hr_eq
        have hr_le : r ≤ obj v_opt := hvobj ▸ hopt v hFv hPv
        have heq : bestMax P obj S = some (obj v_opt) := by rw [hr_eq, le_antisymm hr_le hle_r]
        simp only [Set.indicator_of_mem (show S ∈ {S | v_opt ∈ S} from hmem),
          Set.indicator_of_mem (show S ∈ {S | bestMax P obj S = some (obj v_opt)} from heq),
          le_refl]
      · have hp0 : p S = 0 := by simpa only [PMF.mem_support_iff, not_not] using hsupp
        simp only [Set.indicator_apply, hp0, ite_self, zero_le]
    · simp only [Set.indicator_of_notMem (show S ∉ {S | v_opt ∈ S} from hmem), zero_le]
  exact hprob.trans (ENNReal.toReal_mono (toOuterMeasure_ne_top p _) hle)

/-! ### Tuple extrema helpers (`k ≥ 1`) -/

/-- Maximum coordinate of `v : Fin k → ℕ` (for `1 ≤ k`). -/
def tupleMax {k : ℕ} (hk : 1 ≤ k) (v : Fin k → ℕ) : ℕ :=
  (Finset.univ.image v).max' ⟨v ⟨0, hk⟩, mem_image_of_mem v (mem_univ _)⟩

/-- Minimum coordinate of `v : Fin k → ℕ` (for `1 ≤ k`). -/
def tupleMin {k : ℕ} (hk : 1 ≤ k) (v : Fin k → ℕ) : ℕ :=
  (Finset.univ.image v).min' ⟨v ⟨0, hk⟩, mem_image_of_mem v (mem_univ _)⟩

/-- Every coordinate is bounded above by `tupleMax`. -/
theorem le_tupleMax {k : ℕ} (hk : 1 ≤ k) (v : Fin k → ℕ) (i : Fin k) :
    v i ≤ tupleMax hk v :=
  Finset.le_max' _ _ (mem_image_of_mem v (mem_univ i))

/-- `tupleMax` is attained at some coordinate. -/
theorem exists_eq_tupleMax {k : ℕ} (hk : 1 ≤ k) (v : Fin k → ℕ) :
    ∃ i : Fin k, v i = tupleMax hk v := by
  have h := Finset.max'_mem (Finset.univ.image v) ⟨v ⟨0, hk⟩, mem_image_of_mem v (mem_univ _)⟩
  obtain ⟨i, _, hi⟩ := mem_image.mp h
  exact ⟨i, hi⟩

/-- `tupleMin` bounds every coordinate from below. -/
theorem tupleMin_le {k : ℕ} (hk : 1 ≤ k) (v : Fin k → ℕ) (i : Fin k) :
    tupleMin hk v ≤ v i :=
  Finset.min'_le _ _ (mem_image_of_mem v (mem_univ i))

/-- `tupleMin` is attained at some coordinate. -/
theorem exists_eq_tupleMin {k : ℕ} (hk : 1 ≤ k) (v : Fin k → ℕ) :
    ∃ i : Fin k, v i = tupleMin hk v := by
  have h := Finset.min'_mem (Finset.univ.image v) ⟨v ⟨0, hk⟩, mem_image_of_mem v (mem_univ _)⟩
  obtain ⟨i, _, hi⟩ := mem_image.mp h
  exact ⟨i, hi⟩

/-- `tupleMax ≤ M` iff every coordinate is `≤ M`. -/
theorem tupleMax_le_iff {k : ℕ} (hk : 1 ≤ k) {v : Fin k → ℕ} {M : ℕ} :
    tupleMax hk v ≤ M ↔ ∀ i, v i ≤ M := by
  constructor
  · intro h i; exact (le_tupleMax hk v i).trans h
  · intro h
    obtain ⟨i, hi⟩ := exists_eq_tupleMax hk v
    rw [← hi]; exact h i

/-- `m ≤ tupleMin` iff every coordinate is `≥ m`. -/
theorem le_tupleMin_iff {k : ℕ} (hk : 1 ≤ k) {v : Fin k → ℕ} {m : ℕ} :
    m ≤ tupleMin hk v ↔ ∀ i, m ≤ v i := by
  constructor
  · intro h i; exact h.trans (tupleMin_le hk v i)
  · intro h
    obtain ⟨i, hi⟩ := exists_eq_tupleMin hk v
    rw [← hi]; exact h i

/-- Every nonempty finite set of `k`-tuples bounded by `t` contains an optimal element for `obj`. -/
private theorem exists_min_feasible {k : ℕ} {Z : Finset ℕ} {t : ℕ} {P : (Fin k → ℕ) → Prop}
    (hP_le : ∀ v, P v → ∀ i, v i ≤ t) (obj : (Fin k → ℕ) → ℝ)
    {v₀ : Fin k → ℕ} (hK₀ : HasKSubsetSum k Z v₀) (hP₀ : P v₀) :
    ∃ v_opt : Fin k → ℕ, HasKSubsetSum k Z v_opt ∧ P v_opt ∧
      ∀ v, HasKSubsetSum k Z v → P v → obj v_opt ≤ obj v := by
  classical
  let cand := (cube k t).filter fun v ↦ HasKSubsetSum k Z v ∧ P v
  have hne : cand.Nonempty := ⟨v₀, mem_filter.mpr ⟨mem_cube.mpr (hP_le v₀ hP₀), hK₀, hP₀⟩⟩
  have hmin := Finset.min'_mem (cand.image obj) (hne.image obj)
  obtain ⟨v_opt, hv_opt, hobj⟩ := mem_image.mp hmin
  rw [mem_filter] at hv_opt
  refine ⟨v_opt, hv_opt.2.1, hv_opt.2.2, fun v hK hP ↦ ?_⟩
  rw [hobj]
  exact Finset.min'_le _ _ (mem_image_of_mem obj
    (mem_filter.mpr ⟨mem_cube.mpr (hP_le v hP), hK, hP⟩))

/-- Every nonempty finite set of `k`-tuples bounded by `t` contains a maximizer for `obj`. -/
private theorem exists_max_feasible {k : ℕ} {Z : Finset ℕ} {t : ℕ} {P : (Fin k → ℕ) → Prop}
    (hP_le : ∀ v, P v → ∀ i, v i ≤ t) (obj : (Fin k → ℕ) → ℝ)
    {v₀ : Fin k → ℕ} (hK₀ : HasKSubsetSum k Z v₀) (hP₀ : P v₀) :
    ∃ v_opt : Fin k → ℕ, HasKSubsetSum k Z v_opt ∧ P v_opt ∧
      ∀ v, HasKSubsetSum k Z v → P v → obj v ≤ obj v_opt := by
  classical
  let cand := (cube k t).filter fun v ↦ HasKSubsetSum k Z v ∧ P v
  have hne : cand.Nonempty := ⟨v₀, mem_filter.mpr ⟨mem_cube.mpr (hP_le v₀ hP₀), hK₀, hP₀⟩⟩
  have hmax := Finset.max'_mem (cand.image obj) (hne.image obj)
  obtain ⟨v_opt, hv_opt, hobj⟩ := mem_image.mp hmax
  rw [mem_filter] at hv_opt
  refine ⟨v_opt, hv_opt.2.1, hv_opt.2.2, fun v hK hP ↦ ?_⟩
  rw [hobj]
  exact Finset.le_max' _ _ (mem_image_of_mem obj
    (mem_filter.mpr ⟨mem_cube.mpr (hP_le v hP), hK, hP⟩))

/-! ### Section 5.1: `kSSR` & `SSR` (`main.tex` L768–778) -/

/-- Valid `kSSR` sum tuple: every subset sum is positive (`> 0`) and bounded by `ts i`. -/
def IsValidKSSR {k : ℕ} (ts : Fin k → ℕ) (v : Fin k → ℕ) : Prop :=
  (∀ i, 0 < v i) ∧ ∀ i, v i ≤ ts i

/-- `DecidablePred` instance for `IsValidKSSR`. -/
instance instDecidablePredIsValidKSSR {k : ℕ} (ts : Fin k → ℕ) :
    DecidablePred (IsValidKSSR ts) :=
  fun v ↦ inferInstanceAs (Decidable ((∀ i, 0 < v i) ∧ ∀ i, v i ≤ ts i))

/-- `kSSR` ratio objective `max_i v_i / min_i v_i` (`main.tex` L774). -/
noncomputable def kssrObj {k : ℕ} (hk : 1 ≤ k) (v : Fin k → ℕ) : ℝ :=
  (tupleMax hk v : ℝ) / (tupleMin hk v : ℝ)

/-- **Deterministic `kSSR` (`main.tex` L773–778)**: solves `kSSR` exactly in
`Õ(n^{k/(k+1)} t^k)` arithmetic operations via `disjointSS`. -/
theorem theorem_deterministic_kssr {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Z : Finset ℕ) (ts : Fin k → ℕ) (t : ℕ),
      (∀ z ∈ Z, 0 < z) → 1 ≤ Z.card → 1 ≤ t → (∀ i, ts i ≤ t) →
        (∀ v₀, HasKSubsetSum k Z v₀ → IsValidKSSR ts v₀ →
          ∃ opt : ℝ, bestMin (IsValidKSSR ts) (kssrObj hk) ((disjointSS k Z t).eval honest) =
              some opt ∧
            (∃ v, HasKSubsetSum k Z v ∧ IsValidKSSR ts v ∧ kssrObj hk v = opt) ∧
            ∀ v, HasKSubsetSum k Z v → IsValidKSSR ts v → opt ≤ kssrObj hk v) ∧
        ((disjointSS k Z t).countQueries honest : ℝ) ≤
          C * ((Z.card : ℝ) ^ ((k : ℝ) / (k + 1)) * (t : ℝ) ^ k *
            ((Real.log (Z.card : ℝ) + 1) ^ ((1 : ℝ) / (k + 1)) * (Real.log (t : ℝ) + 1))) := by
  classical
  obtain ⟨C, hCpos, hdet⟩ := theorem_deterministic_kss hk
  refine ⟨C, hCpos, fun Z ts t hpos hZcard ht hts ↦ ⟨fun v₀ hK₀ hP₀ ↦ ?_, ?_⟩⟩
  · exact bestMin_exact
      (fun v hv ↦ by
        rw [mem_eval_disjointSS_iff]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun i ↦ (hv.2 i).trans (hts i)⟩⟩) hK₀ hP₀
  · simpa only [mul_assoc] using
      (hdet Z (fun _ ↦ 0) t hpos hZcard ht (fun _ ↦ Nat.zero_le t)).2

/-- **Randomized `kSSR` (`main.tex` L773–778)**: solves `kSSR` w.p. `≥ 1 - δ` in
`Õ(n + t^k)` arithmetic operations via `kSubsetSumRand`. -/
theorem theorem_randomized_kssr {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Z : Finset ℕ) (ts : Fin k → ℕ) (t : ℕ) (δ : ℝ),
      (∀ z ∈ Z, 0 < z) → 1 ≤ Z.card → 1 ≤ t → (∀ i, ts i ≤ t) → 0 < δ → δ ≤ 1 →
        (∀ v₀, HasKSubsetSum k Z v₀ → IsValidKSSR ts v₀ →
          ∃ opt : ℝ, (∃ v, HasKSubsetSum k Z v ∧ IsValidKSSR ts v ∧ kssrObj hk v = opt) ∧
            (∀ v, HasKSubsetSum k Z v → IsValidKSSR ts v → opt ≤ kssrObj hk v) ∧
            (∀ S ∈ (kSubsetSumRandLaw k Z t δ).support, ∀ r,
              bestMin (IsValidKSSR ts) (kssrObj hk) S = some r →
                ∃ v, HasKSubsetSum k Z v ∧ IsValidKSSR ts v ∧ kssrObj hk v = r) ∧
            1 - δ ≤ ((kSubsetSumRandLaw k Z t δ).toOuterMeasure
              {S | bestMin (IsValidKSSR ts) (kssrObj hk) S = some opt}).toReal) ∧
        (∀ coins, (Z.card : ℝ) + ((kSubsetSumRand k Z t δ coins).countQueries honest : ℝ) ≤
          C * ((Z.card : ℝ) + (t : ℝ) ^ k * (Real.log (t : ℝ) + 1) *
            (Real.log (Z.card : ℝ) + 1) *
            (Real.log (Z.card : ℝ) + Real.log (1 / δ) + 1) ^ (k + 2))) := by
  classical
  obtain ⟨C, hCpos, hrand⟩ := theorem_randomized_kss hk
  refine ⟨C, hCpos, fun Z ts t δ hpos hZcard ht hts hδ hδ1 ↦ ⟨fun v₀ hK₀ hP₀ ↦ ?_, ?_⟩⟩
  · obtain ⟨v_opt, hK_opt, hP_opt, hopt⟩ :=
      exists_min_feasible (fun v hv i ↦ (hv.2 i).trans (hts i)) (kssrObj hk) hK₀ hP₀
    have hr := hrand Z v_opt t δ hpos hZcard ht (fun i ↦ (hP_opt.2 i).trans (hts i)) hδ hδ1
    obtain ⟨hsound_ret, hprob⟩ := bestMin_prob_ge
      (fun S hS v hv ↦ (hr.1 S hS v hv).1) hP_opt hopt (hr.2.1 hK_opt)
    exact ⟨kssrObj hk v_opt, ⟨v_opt, hK_opt, hP_opt, rfl⟩, hopt, hsound_ret, hprob⟩
  · exact (hrand Z (fun _ ↦ 0) t δ hpos hZcard ht (fun _ ↦ Nat.zero_le t) hδ hδ1).2.2

/-- **Deterministic `SSR` (`main.tex` L768–772)**: `k = 2` specialization in `Õ(n^{2/3} t^2)`. -/
theorem theorem_deterministic_ssr :
    ∃ C : ℝ, 0 < C ∧ ∀ (Z : Finset ℕ) (t : ℕ),
      (∀ z ∈ Z, 0 < z) → 1 ≤ Z.card → 1 ≤ t →
        (∀ v₀, HasKSubsetSum 2 Z v₀ → IsValidKSSR (fun _ ↦ t) v₀ →
          ∃ opt : ℝ, bestMin (IsValidKSSR (fun _ ↦ t)) (kssrObj (by omega : 1 ≤ 2))
              ((disjointSS 2 Z t).eval honest) = some opt ∧
            (∃ v, HasKSubsetSum 2 Z v ∧ IsValidKSSR (fun _ ↦ t) v ∧
              kssrObj (by omega : 1 ≤ 2) v = opt) ∧
            ∀ v, HasKSubsetSum 2 Z v → IsValidKSSR (fun _ ↦ t) v →
              opt ≤ kssrObj (by omega : 1 ≤ 2) v) ∧
        ((disjointSS 2 Z t).countQueries honest : ℝ) ≤
          C * ((Z.card : ℝ) ^ ((2 : ℝ) / 3) * (t : ℝ) ^ 2 *
            ((Real.log (Z.card : ℝ) + 1) ^ ((1 : ℝ) / 3) * (Real.log (t : ℝ) + 1))) := by
  obtain ⟨C, hCpos, hkssr⟩ := theorem_deterministic_kssr (k := 2) (by omega)
  refine ⟨C, hCpos, fun Z t hpos hZcard ht ↦ ?_⟩
  have h := hkssr Z (fun _ ↦ t) t hpos hZcard ht (fun _ ↦ le_rfl)
  simpa only [Nat.cast_ofNat, show (2 : ℝ) + 1 = 3 by norm_num] using h

/-- **Randomized `SSR` (`main.tex` L768–772)**: `k = 2` specialization in `Õ(n + t^2)`. -/
theorem theorem_randomized_ssr :
    ∃ C : ℝ, 0 < C ∧ ∀ (Z : Finset ℕ) (t : ℕ) (δ : ℝ),
      (∀ z ∈ Z, 0 < z) → 1 ≤ Z.card → 1 ≤ t → 0 < δ → δ ≤ 1 →
        (∀ v₀, HasKSubsetSum 2 Z v₀ → IsValidKSSR (fun _ ↦ t) v₀ →
          ∃ opt : ℝ,
            (∃ v, HasKSubsetSum 2 Z v ∧ IsValidKSSR (fun _ ↦ t) v ∧
              kssrObj (by omega : 1 ≤ 2) v = opt) ∧
            (∀ v, HasKSubsetSum 2 Z v → IsValidKSSR (fun _ ↦ t) v →
              opt ≤ kssrObj (by omega : 1 ≤ 2) v) ∧
            (∀ S ∈ (kSubsetSumRandLaw 2 Z t δ).support, ∀ r,
              bestMin (IsValidKSSR (fun _ ↦ t)) (kssrObj (by omega : 1 ≤ 2)) S = some r →
                ∃ v, HasKSubsetSum 2 Z v ∧ IsValidKSSR (fun _ ↦ t) v ∧
                  kssrObj (by omega : 1 ≤ 2) v = r) ∧
            1 - δ ≤ ((kSubsetSumRandLaw 2 Z t δ).toOuterMeasure
              {S | bestMin (IsValidKSSR (fun _ ↦ t)) (kssrObj (by omega : 1 ≤ 2)) S =
                some opt}).toReal) ∧
        (∀ coins, (Z.card : ℝ) + ((kSubsetSumRand 2 Z t δ coins).countQueries honest : ℝ) ≤
          C * ((Z.card : ℝ) + (t : ℝ) ^ 2 * (Real.log (t : ℝ) + 1) *
            (Real.log (Z.card : ℝ) + 1) *
            (Real.log (Z.card : ℝ) + Real.log (1 / δ) + 1) ^ 4)) := by
  obtain ⟨C, hCpos, hkssr⟩ := theorem_randomized_kssr (k := 2) (by omega)
  exact ⟨C, hCpos, fun Z t δ hpos hZcard ht hδ hδ1 ↦
    hkssr Z (fun _ ↦ t) t δ hpos hZcard ht (fun _ ↦ le_rfl) hδ hδ1⟩

/-! ### Section 5.2: `$k$-way Number Partitioning` (`main.tex` L779–787) -/

/-- A `$k$-partition` of `Z`: `k` pairwise disjoint subsets whose union equals `Z`. -/
def IsKPartition (k : ℕ) (Z : Finset ℕ) (Y : Fin k → Finset ℕ) : Prop :=
  (∀ i, Y i ⊆ Z) ∧ Pairwise (fun i j ↦ Disjoint (Y i) (Y j)) ∧ Finset.univ.biUnion Y = Z

/-- For positive-integer sets `Z`, `v : Fin k → ℕ` is the sum vector of a `k`-partition of `Z`
iff `HasKSubsetSum k Z v` and `∑ i, v i = Z.sum id` (`main.tex` L785). -/
theorem isKPartition_sum_iff {k : ℕ} {Z : Finset ℕ} (hpos : ∀ z ∈ Z, 0 < z) (v : Fin k → ℕ) :
    (∃ Y : Fin k → Finset ℕ, IsKPartition k Z Y ∧ ∀ i, (Y i).sum id = v i) ↔
      HasKSubsetSum k Z v ∧ ∑ i : Fin k, v i = Z.sum id := by
  constructor
  · rintro ⟨Y, ⟨hsub, hdisj, hpart⟩, hsum⟩
    refine ⟨hasKSubsetSum_iff.mpr ⟨Y, hsub, hdisj, hsum⟩, ?_⟩
    rw [← hpart, Finset.sum_biUnion (fun i _ j _ hij ↦ hdisj hij)]
    exact Finset.sum_congr rfl fun i _ ↦ (hsum i).symm
  · rintro ⟨hK, htot⟩
    obtain ⟨Y, hsub, hdisj, hsum⟩ := hasKSubsetSum_iff.mp hK
    refine ⟨Y, ⟨hsub, hdisj, ?_⟩, hsum⟩
    let U := Finset.univ.biUnion Y
    have hUZ : U ⊆ Z := Finset.biUnion_subset.mpr fun i _ ↦ hsub i
    have hUsum : U.sum id = Z.sum id := by
      rw [Finset.sum_biUnion (fun i _ j _ hij ↦ hdisj hij), ← htot]
      exact Finset.sum_congr rfl fun i _ ↦ hsum i
    by_contra hne
    have hssub : U ⊂ Z := Finset.ssubset_iff_subset_ne.mpr ⟨hUZ, hne⟩
    obtain ⟨z₀, hz₀Z, hz₀U⟩ := Finset.exists_of_ssubset hssub
    have h1 : (insert z₀ U).sum id ≤ Z.sum id :=
      Finset.sum_le_sum_of_subset (Finset.insert_subset hz₀Z hUZ)
    rw [Finset.sum_insert hz₀U] at h1
    change z₀ + U.sum id ≤ Z.sum id at h1
    have hpos0 := hpos z₀ hz₀Z
    omega

/-- Upper bound `t = max(Z) + ⌊Σ(Z) / k⌋` for $k$-way Number Partitioning (`main.tex` L785). -/
def partBound (k : ℕ) (Z : Finset ℕ) (hZ : Z.Nonempty) : ℕ :=
  Z.max' hZ + Z.sum id / k

/-- Min-difference objective `max_i v_i - min_i v_i` (`main.tex` L782). -/
noncomputable def partDiffObj {k : ℕ} (hk : 1 ≤ k) (v : Fin k → ℕ) : ℝ :=
  (tupleMax hk v : ℝ) - (tupleMin hk v : ℝ)

/-- Max-min objective `min_i v_i` (`main.tex` L782). -/
noncomputable def partMaxMinObj {k : ℕ} (hk : 1 ≤ k) (v : Fin k → ℕ) : ℝ :=
  (tupleMin hk v : ℝ)

/-- Min-max objective `max_i v_i` (`main.tex` L782). -/
noncomputable def partMinMaxObj {k : ℕ} (hk : 1 ≤ k) (v : Fin k → ℕ) : ℝ :=
  (tupleMax hk v : ℝ)

/-- **Key $k$-way Number Partitioning Reduction Lemma (`main.tex` L785–786)**:
For any `k`-partition `Y` of a nonempty positive-integer set `Z`, there exists a `k`-partition
`Y'` of `Z` whose part sums are all `≤ max(Z) + ⌊Σ(Z)/k⌋` and which simultaneously has
`max_i Σ(Y'_i) ≤ max_i Σ(Y_i)` and `min_i Σ(Y_i) ≤ min_i Σ(Y'_i)` — thus preserving or improving
all four similarity objectives (`partDiffObj`, `kssrObj`, `partMaxMinObj`, `partMinMaxObj`). -/
theorem exists_bounded_kPartition_dominating {k : ℕ} (hk : 1 ≤ k) {Z : Finset ℕ}
    (hpos : ∀ z ∈ Z, 0 < z) (hZ : Z.Nonempty) (Y : Fin k → Finset ℕ) (hY : IsKPartition k Z Y) :
    ∃ Y' : Fin k → Finset ℕ, IsKPartition k Z Y' ∧
      (∀ i, (Y' i).sum id ≤ partBound k Z hZ) ∧
      tupleMax hk (fun i ↦ (Y' i).sum id) ≤ tupleMax hk (fun i ↦ (Y i).sum id) ∧
      tupleMin hk (fun i ↦ (Y i).sum id) ≤ tupleMin hk (fun i ↦ (Y' i).sum id) := by
  classical
  let energy : (Fin k → Finset ℕ) → ℕ := fun W ↦ ∑ i : Fin k, ((W i).sum id) ^ 2
  suffices hmain : ∀ E : ℕ, ∀ W : Fin k → Finset ℕ, energy W = E → IsKPartition k Z W →
      ∃ Y' : Fin k → Finset ℕ, IsKPartition k Z Y' ∧
        (∀ i, (Y' i).sum id ≤ partBound k Z hZ) ∧
        tupleMax hk (fun i ↦ (Y' i).sum id) ≤ tupleMax hk (fun i ↦ (W i).sum id) ∧
        tupleMin hk (fun i ↦ (W i).sum id) ≤ tupleMin hk (fun i ↦ (Y' i).sum id) by
    exact hmain (energy Y) Y rfl hY
  intro E
  induction E using Nat.strong_induction_on with
  | ind E ih =>
    intro W hE hW
    set s : Fin k → ℕ := fun i ↦ (W i).sum id
    by_cases hbd : ∀ i, s i ≤ partBound k Z hZ
    · exact ⟨W, hW, hbd, le_rfl, le_rfl⟩
    · push Not at hbd
      obtain ⟨i₀, hi₀⟩ := hbd
      obtain ⟨a, ha⟩ := exists_eq_tupleMax hk s
      obtain ⟨b, hb⟩ := exists_eq_tupleMin hk s
      have hsa_gt : partBound k Z hZ < s a := hi₀.trans_le (ha ▸ le_tupleMax hk s i₀)
      have hsum_s : ∑ i : Fin k, s i = Z.sum id := by
        rw [← hW.2.2, Finset.sum_biUnion (fun i _ j _ hij ↦ hW.2.1 hij)]
      have hsb_le_sa : s b ≤ s a := hb ▸ ha ▸ (tupleMin_le hk s a).trans (le_tupleMax hk s a)
      have hsb_lt_sa : s b < s a := by
        by_contra hge
        have heq : s b = s a := by omega
        have hall : ∀ i, s i = s a := fun i ↦ by
          have h1 : s b ≤ s i := hb ▸ tupleMin_le hk s i
          have h2 : s i ≤ s a := ha ▸ le_tupleMax hk s i
          omega
        have hks : k * s a = Z.sum id := by
          rw [← hsum_s]
          simp only [hall, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        have hgt_div : Z.sum id / k + 1 ≤ s a := by
          simp only [partBound] at hsa_gt; omega
        have hmul_gt : Z.sum id < k * (Z.sum id / k + 1) := by
          have hmod := Nat.div_add_mod (Z.sum id) k
          have hlt := Nat.mod_lt (Z.sum id) hk
          rw [mul_add, mul_one]; omega
        have hle_mul : k * (Z.sum id / k + 1) ≤ k * s a := Nat.mul_le_mul_left k hgt_div
        omega
      have hab : a ≠ b := fun h ↦ by rw [h] at hsb_lt_sa; exact Nat.lt_irrefl _ hsb_lt_sa
      have hsb_le_div : s b ≤ Z.sum id / k := by
        have hlt_tot : k * s b < Z.sum id := by
          rw [← hsum_s]
          calc k * s b = ∑ _i : Fin k, s b := by
                simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
            _ < ∑ i : Fin k, s i := Finset.sum_lt_sum (fun i _ ↦ hb ▸ tupleMin_le hk s i)
                ⟨a, mem_univ a, hsb_lt_sa⟩
        have h1 : k * s b < k * (Z.sum id / k + 1) := by
          have hmod := Nat.div_add_mod (Z.sum id) k
          have hlt := Nat.mod_lt (Z.sum id) hk
          rw [mul_add, mul_one]; omega
        have h2 : s b < Z.sum id / k + 1 := Nat.lt_of_mul_lt_mul_left h1
        omega
      have hWa_ne : (W a).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have h0 : s a = 0 := by simp only [s, hempty, sum_empty]
        omega
      obtain ⟨z, hzWa⟩ := hWa_ne
      have hzZ : z ∈ Z := hW.1 a hzWa
      have hz_pos : 0 < z := hpos z hzZ
      have hz_le_max : z ≤ Z.max' hZ := Finset.le_max' Z z hzZ
      have hz_notin_b : z ∉ W b := Finset.disjoint_left.mp (hW.2.1 hab) hzWa
      let W₁ : Fin k → Finset ℕ := fun i ↦
        if i = a then (W a).erase z else if i = b then insert z (W b) else W i
      have hW₁_part : IsKPartition k Z W₁ := by
        refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
        · simp only [W₁]
          split_ifs
          · exact (Finset.erase_subset z (W a)).trans (hW.1 a)
          · exact Finset.insert_subset hzZ (hW.1 b)
          · exact hW.1 i
        · by_cases hia : i = a
          · by_cases hja : j = a
            · exact absurd (hia.trans hja.symm) hij
            · by_cases hjb : j = b
              · simp only [W₁, hia, hjb, hab.symm, ↓reduceIte, Finset.disjoint_insert_right]
                exact ⟨Finset.notMem_erase z (W a),
                  (hW.2.1 hab).mono (Finset.erase_subset _ _) subset_rfl⟩
              · simp only [W₁, hia, hja, hjb, ↓reduceIte]
                exact (hW.2.1 (hia ▸ hij)).mono (Finset.erase_subset _ _) subset_rfl
          · by_cases hib : i = b
            · by_cases hja : j = a
              · simp only [W₁, hib, hja, hab.symm, ↓reduceIte, Finset.disjoint_insert_left]
                exact ⟨Finset.notMem_erase z (W a),
                  (hW.2.1 hab.symm).mono subset_rfl (Finset.erase_subset _ _)⟩
              · by_cases hjb : j = b
                · exact absurd (hib.trans hjb.symm) hij
                · simp only [W₁, hib, hja, hjb, hab.symm, ↓reduceIte, Finset.disjoint_insert_left]
                  exact ⟨Finset.disjoint_left.mp (hW.2.1 (fun h ↦ hja h.symm)) hzWa,
                    hW.2.1 (hib ▸ hij)⟩
            · by_cases hja : j = a
              · simp only [W₁, hia, hib, hja, ↓reduceIte]
                exact (hW.2.1 (hja ▸ hij)).mono subset_rfl (Finset.erase_subset _ _)
              · by_cases hjb : j = b
                · simp only [W₁, hia, hib, hjb, hab.symm, ↓reduceIte, Finset.disjoint_insert_right]
                  exact ⟨Finset.disjoint_left.mp (hW.2.1 (fun h ↦ hia h.symm)) hzWa,
                    hW.2.1 (hjb ▸ hij)⟩
                · simp only [W₁, hia, hib, hja, hjb, ↓reduceIte]
                  exact hW.2.1 hij
        · ext x
          rw [← hW.2.2, mem_biUnion, mem_biUnion]
          constructor
          · rintro ⟨i, _, hxi⟩
            simp only [W₁] at hxi
            split_ifs at hxi with hia hib
            · exact ⟨a, mem_univ a, Finset.mem_of_mem_erase hxi⟩
            · rcases mem_insert.mp hxi with rfl | hxb
              · exact ⟨a, mem_univ a, hzWa⟩
              · exact ⟨b, mem_univ b, hxb⟩
            · exact ⟨i, mem_univ i, hxi⟩
          · rintro ⟨i, _, hxi⟩
            by_cases hxz : x = z
            · subst hxz
              refine ⟨b, mem_univ b, ?_⟩
              simp only [W₁, hab.symm, ↓reduceIte, mem_insert_self]
            · refine ⟨i, mem_univ i, ?_⟩
              simp only [W₁]
              split_ifs with hia hib
              · exact mem_erase.mpr ⟨hxz, hia ▸ hxi⟩
              · exact mem_insert_of_mem (hib ▸ hxi)
              · exact hxi
      have hz_le_sa : z ≤ s a := Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hzWa
      have hs₁_a : (W₁ a).sum id = s a - z := by
        simp only [W₁, ↓reduceIte]
        exact Nat.eq_sub_of_add_eq' (Finset.add_sum_erase (W a) id hzWa)
      have hs₁_b : (W₁ b).sum id = s b + z := by
        simp only [W₁, hab.symm, ↓reduceIte, Finset.sum_insert hz_notin_b, id_eq, s]
        omega
      have hs₁_other : ∀ i, i ≠ a → i ≠ b → (W₁ i).sum id = s i := fun i hia hib ↦ by
        simp only [W₁, hia, hib, ↓reduceIte, s]
      have hs₁_bounds : ∀ i, s b ≤ (W₁ i).sum id ∧ (W₁ i).sum id ≤ s a := by
        intro i
        by_cases hia : i = a
        · subst hia; rw [hs₁_a]; simp only [partBound] at hsa_gt; omega
        · by_cases hib : i = b
          · subst hib; rw [hs₁_b]; simp only [partBound] at hsa_gt; omega
          · rw [hs₁_other i hia hib]
            exact ⟨hb ▸ tupleMin_le hk s i, ha ▸ le_tupleMax hk s i⟩
      have hmax₁ : tupleMax hk (fun i ↦ (W₁ i).sum id) ≤ tupleMax hk s := by
        rw [← ha, tupleMax_le_iff]; exact fun i ↦ (hs₁_bounds i).2
      have hmin₁ : tupleMin hk s ≤ tupleMin hk (fun i ↦ (W₁ i).sum id) := by
        rw [← hb, le_tupleMin_iff]; exact fun i ↦ (hs₁_bounds i).1
      have hE_lt : energy W₁ < E := by
        rw [← hE]
        have hsplit : ∀ f : Fin k → ℕ,
            ∑ i : Fin k, f i = f a + f b + ∑ i ∈ (Finset.univ.erase a).erase b, f i := by
          intro f
          have ha_mem : a ∈ (Finset.univ : Finset (Fin k)) := mem_univ a
          have hb_mem : b ∈ (Finset.univ : Finset (Fin k)).erase a :=
            mem_erase.mpr ⟨hab.symm, mem_univ b⟩
          rw [← Finset.add_sum_erase _ f ha_mem, ← Finset.add_sum_erase _ f hb_mem, add_assoc]
        simp only [energy]
        rw [hsplit (fun i ↦ ((W₁ i).sum id) ^ 2), hsplit (fun i ↦ ((W i).sum id) ^ 2)]
        have hrest : ∑ i ∈ (Finset.univ.erase a).erase b, ((W₁ i).sum id) ^ 2 =
            ∑ i ∈ (Finset.univ.erase a).erase b, ((W i).sum id) ^ 2 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [mem_erase, mem_erase] at hi
          rw [hs₁_other i hi.2.1 hi.1]
        rw [hrest, hs₁_a, hs₁_b]
        have hsq_lt : (s a - z) ^ 2 + (s b + z) ^ 2 < s a ^ 2 + s b ^ 2 := by
          simp only [partBound] at hsa_gt
          have h1 : s b + z < s a := by omega
          zify [hz_le_sa]
          nlinarith
        exact Nat.add_lt_add_right hsq_lt _
      obtain ⟨Y', hY'part, hY'bd, hY'max, hY'min⟩ := ih (energy W₁) hE_lt W₁ rfl hW₁_part
      exact ⟨Y', hY'part, hY'bd, hY'max.trans hmax₁, hmin₁.trans hY'min⟩

/-- **Deterministic $k$-way Number Partitioning (`main.tex` L779–787)**:
with `t = max(Z) + ⌊Σ(Z)/k⌋`, `disjointSS k Z t` filtered to `∑ i, v i = Z.sum id` solves
all four similarity objectives (min-diff, min-max, max-min, and min-ratio over nonempty-part
partitions) exactly in `Õ(n^{k/(k+1)} t^k)` arithmetic operations. -/
theorem theorem_deterministic_kPartition {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Z : Finset ℕ) (hZ : Z.Nonempty),
      (∀ z ∈ Z, 0 < z) →
        let t := partBound k Z hZ
        let S := (disjointSS k Z t).eval honest
        let P : (Fin k → ℕ) → Prop := fun v ↦ ∑ i, v i = Z.sum id
        (∃ opt : ℝ, bestMin P (partDiffObj hk) S = some opt ∧
          (∃ Y, IsKPartition k Z Y ∧ partDiffObj hk (fun i ↦ (Y i).sum id) = opt) ∧
          ∀ Y, IsKPartition k Z Y → opt ≤ partDiffObj hk (fun i ↦ (Y i).sum id)) ∧
        (∃ opt : ℝ, bestMin P (partMinMaxObj hk) S = some opt ∧
          (∃ Y, IsKPartition k Z Y ∧ partMinMaxObj hk (fun i ↦ (Y i).sum id) = opt) ∧
          ∀ Y, IsKPartition k Z Y → opt ≤ partMinMaxObj hk (fun i ↦ (Y i).sum id)) ∧
        (∃ opt : ℝ, bestMax P (partMaxMinObj hk) S = some opt ∧
          (∃ Y, IsKPartition k Z Y ∧ partMaxMinObj hk (fun i ↦ (Y i).sum id) = opt) ∧
          ∀ Y, IsKPartition k Z Y → partMaxMinObj hk (fun i ↦ (Y i).sum id) ≤ opt) ∧
        (∀ Y₀, IsKPartition k Z Y₀ → (∀ i, 0 < (Y₀ i).sum id) →
          ∃ opt : ℝ, bestMin (fun v ↦ P v ∧ ∀ i, 0 < v i) (kssrObj hk) S = some opt ∧
            (∃ Y, IsKPartition k Z Y ∧ (∀ i, 0 < (Y i).sum id) ∧
              kssrObj hk (fun i ↦ (Y i).sum id) = opt) ∧
            ∀ Y, IsKPartition k Z Y → (∀ i, 0 < (Y i).sum id) →
              opt ≤ kssrObj hk (fun i ↦ (Y i).sum id)) ∧
        ((disjointSS k Z t).countQueries honest : ℝ) ≤
          C * ((Z.card : ℝ) ^ ((k : ℝ) / (k + 1)) * (t : ℝ) ^ k *
            ((Real.log (Z.card : ℝ) + 1) ^ ((1 : ℝ) / (k + 1)) * (Real.log (t : ℝ) + 1))) := by
  classical
  obtain ⟨C, hCpos, hdet⟩ := theorem_deterministic_kss hk
  refine ⟨C, hCpos, fun Z hZ hpos ↦ ?_⟩
  let t := partBound k Z hZ
  let S := (disjointSS k Z t).eval honest
  let P : (Fin k → ℕ) → Prop := fun v ↦ ∑ i, v i = Z.sum id
  have hZcard : 1 ≤ Z.card := Finset.one_le_card.mpr hZ
  have ht1 : 1 ≤ t := by
    have hmax_pos : 0 < Z.max' hZ := hpos _ (Finset.max'_mem Z hZ)
    exact hmax_pos.trans_le (Nat.le_add_right _ _)
  -- Construct an initial bounded partition (put everything in part 0, then balance)
  let Y_init : Fin k → Finset ℕ := fun i ↦ if i.val = 0 then Z else ∅
  have hY_init : IsKPartition k Z Y_init := by
    refine ⟨fun i ↦ by dsimp only [Y_init]; split_ifs <;> simp, fun i j hij ↦ ?_, ?_⟩
    · dsimp only [Y_init]
      split_ifs with h1 h2
      · exact absurd (Fin.ext (h1.trans h2.symm)) hij
      · exact disjoint_empty_right _
      · exact disjoint_empty_left _
      · exact disjoint_empty_left _
    · ext x; simp only [mem_biUnion, mem_univ, true_and, Y_init]
      exact ⟨fun ⟨i, hi⟩ ↦ by split_ifs at hi with h0; exacts [hi, (notMem_empty x hi).elim],
        fun hx ↦ ⟨⟨0, hk⟩, by simp [hx]⟩⟩
  obtain ⟨Y_bd, hY_bd, hY_bd_le, _, _⟩ :=
    exists_bounded_kPartition_dominating hk hpos hZ Y_init hY_init
  have hpart_exact : ∀ v, P v → (v ∈ S ↔ HasKSubsetSum k Z v ∧ ∀ i, v i ≤ t) :=
    fun v _ ↦ mem_eval_disjointSS_iff k Z t v
  have hbd_v0 : HasKSubsetSum k Z (fun i ↦ (Y_bd i).sum id) ∧ ∀ i, (Y_bd i).sum id ≤ t :=
    ⟨(isKPartition_sum_iff hpos _).mp ⟨Y_bd, hY_bd, fun _ ↦ rfl⟩ |>.1, hY_bd_le⟩
  have hbd_P0 : P (fun i ↦ (Y_bd i).sum id) :=
    ((isKPartition_sum_iff hpos _).mp ⟨Y_bd, hY_bd, fun _ ↦ rfl⟩).2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨opt, hopt_eq, ⟨v, ⟨hKv, _⟩, hPv, hv_obj⟩, hopt_le⟩ :=
      bestMin_exact hpart_exact hbd_v0 hbd_P0
    obtain ⟨Yv, hYv_part, hYv_sum⟩ := (isKPartition_sum_iff hpos v).mpr ⟨hKv, hPv⟩
    refine ⟨opt, hopt_eq,
      ⟨Yv, hYv_part, by simpa only [funext hYv_sum] using hv_obj⟩, fun Y hY ↦ ?_⟩
    obtain ⟨Y', hY'p, hY'le, hmax_le, hmin_ge⟩ :=
      exists_bounded_kPartition_dominating hk hpos hZ Y hY
    have hK' := (isKPartition_sum_iff hpos (fun i ↦ (Y' i).sum id)).mp ⟨Y', hY'p, fun _ ↦ rfl⟩
    have h1 := hopt_le (fun i ↦ (Y' i).sum id) ⟨hK'.1, hY'le⟩ hK'.2
    have h2 : partDiffObj hk (fun i ↦ (Y' i).sum id) ≤ partDiffObj hk (fun i ↦ (Y i).sum id) := by
      simp only [partDiffObj]
      have hm1 : (tupleMax hk (fun i ↦ (Y' i).sum id) : ℝ) ≤
          (tupleMax hk (fun i ↦ (Y i).sum id) : ℝ) := by exact_mod_cast hmax_le
      have hm2 : (tupleMin hk (fun i ↦ (Y i).sum id) : ℝ) ≤
          (tupleMin hk (fun i ↦ (Y' i).sum id) : ℝ) := by exact_mod_cast hmin_ge
      linarith
    exact h1.trans h2
  · obtain ⟨opt, hopt_eq, ⟨v, ⟨hKv, _⟩, hPv, hv_obj⟩, hopt_le⟩ :=
      bestMin_exact hpart_exact hbd_v0 hbd_P0
    obtain ⟨Yv, hYv_part, hYv_sum⟩ := (isKPartition_sum_iff hpos v).mpr ⟨hKv, hPv⟩
    refine ⟨opt, hopt_eq,
      ⟨Yv, hYv_part, by simpa only [funext hYv_sum] using hv_obj⟩, fun Y hY ↦ ?_⟩
    obtain ⟨Y', hY'p, hY'le, hmax_le, _⟩ := exists_bounded_kPartition_dominating hk hpos hZ Y hY
    have hK' := (isKPartition_sum_iff hpos (fun i ↦ (Y' i).sum id)).mp ⟨Y', hY'p, fun _ ↦ rfl⟩
    have h1 := hopt_le (fun i ↦ (Y' i).sum id) ⟨hK'.1, hY'le⟩ hK'.2
    have h2 : partMinMaxObj hk (fun i ↦ (Y' i).sum id) ≤
        partMinMaxObj hk (fun i ↦ (Y i).sum id) := by
      simp only [partMinMaxObj]; exact_mod_cast hmax_le
    exact h1.trans h2
  · obtain ⟨opt, hopt_eq, ⟨v, ⟨hKv, _⟩, hPv, hv_obj⟩, hopt_ge⟩ :=
      bestMax_exact hpart_exact hbd_v0 hbd_P0
    obtain ⟨Yv, hYv_part, hYv_sum⟩ := (isKPartition_sum_iff hpos v).mpr ⟨hKv, hPv⟩
    refine ⟨opt, hopt_eq,
      ⟨Yv, hYv_part, by simpa only [funext hYv_sum] using hv_obj⟩, fun Y hY ↦ ?_⟩
    obtain ⟨Y', hY'p, hY'le, _, hmin_ge⟩ := exists_bounded_kPartition_dominating hk hpos hZ Y hY
    have hK' := (isKPartition_sum_iff hpos (fun i ↦ (Y' i).sum id)).mp ⟨Y', hY'p, fun _ ↦ rfl⟩
    have h1 := hopt_ge (fun i ↦ (Y' i).sum id) ⟨hK'.1, hY'le⟩ hK'.2
    have h2 : partMaxMinObj hk (fun i ↦ (Y i).sum id) ≤
        partMaxMinObj hk (fun i ↦ (Y' i).sum id) := by
      simp only [partMaxMinObj]; exact_mod_cast hmin_ge
    exact h2.trans h1
  · intro Y₀ hY₀ hY₀pos
    obtain ⟨Y₀', hY₀'p, hY₀'le, _, hmin0⟩ := exists_bounded_kPartition_dominating hk hpos hZ Y₀ hY₀
    have hY₀'pos : ∀ i, 0 < (Y₀' i).sum id := fun i ↦ by
      have h1 : 1 ≤ tupleMin hk (fun j ↦ (Y₀ j).sum id) :=
        (le_tupleMin_iff hk).mpr fun j ↦ hY₀pos j
      have h2 := h1.trans (hmin0.trans (tupleMin_le hk _ i))
      omega
    have hK₀' := (isKPartition_sum_iff hpos (fun i ↦ (Y₀' i).sum id)).mp ⟨Y₀', hY₀'p, fun _ ↦ rfl⟩
    obtain ⟨opt, hopt_eq, ⟨v, ⟨hKv, _⟩, ⟨hPv, hvpos⟩, hv_obj⟩, hopt_le⟩ :=
      bestMin_exact (P := fun v ↦ P v ∧ ∀ i, 0 < v i) (obj := kssrObj hk)
        (fun v _ ↦ mem_eval_disjointSS_iff k Z t v)
        ⟨hK₀'.1, hY₀'le⟩ ⟨hK₀'.2, hY₀'pos⟩
    obtain ⟨Yv, hYv_part, hYv_sum⟩ := (isKPartition_sum_iff hpos v).mpr ⟨hKv, hPv⟩
    refine ⟨opt, hopt_eq, ⟨Yv, hYv_part, fun i ↦ hYv_sum i ▸ hvpos i,
      by simpa only [funext hYv_sum] using hv_obj⟩, fun Y hY hYpos ↦ ?_⟩
    obtain ⟨Y', hY'p, hY'le, hmax_le, hmin_ge⟩ :=
      exists_bounded_kPartition_dominating hk hpos hZ Y hY
    have hY'pos : ∀ i, 0 < (Y' i).sum id := fun i ↦ by
      have h1 : 1 ≤ tupleMin hk (fun j ↦ (Y j).sum id) :=
        (le_tupleMin_iff hk).mpr fun j ↦ hYpos j
      have h2 := h1.trans (hmin_ge.trans (tupleMin_le hk _ i))
      omega
    have hK' := (isKPartition_sum_iff hpos (fun i ↦ (Y' i).sum id)).mp ⟨Y', hY'p, fun _ ↦ rfl⟩
    have h1 := hopt_le (fun i ↦ (Y' i).sum id) ⟨hK'.1, hY'le⟩ ⟨hK'.2, hY'pos⟩
    have h2 : kssrObj hk (fun i ↦ (Y' i).sum id) ≤ kssrObj hk (fun i ↦ (Y i).sum id) := by
      simp only [kssrObj]
      have hmin_pos : (0 : ℝ) < (tupleMin hk (fun i ↦ (Y i).sum id) : ℝ) := by
        have : 1 ≤ tupleMin hk (fun j ↦ (Y j).sum id) :=
          (le_tupleMin_iff hk).mpr fun j ↦ hYpos j
        exact_mod_cast this
      exact div_le_div₀ (Nat.cast_nonneg _) (by exact_mod_cast hmax_le) hmin_pos
        (by exact_mod_cast hmin_ge)
    exact h1.trans h2
  · simpa only [mul_assoc] using
      (hdet Z (fun _ ↦ 0) t hpos hZcard ht1 (fun _ ↦ Nat.zero_le t)).2

/-- **Randomized $k$-way Number Partitioning (`main.tex` L779–787)**:
with `t = max(Z) + ⌊Σ(Z)/k⌋`, `kSubsetSumRand k Z t δ` solves any of the four similarity
objectives (min-diff shown explicitly; min-max, max-min, min-ratio follow identically) with
probability `≥ 1 - δ` in `Õ(n + t^k)` arithmetic operations. -/
theorem theorem_randomized_kPartition {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Z : Finset ℕ) (hZ : Z.Nonempty) (δ : ℝ),
      (∀ z ∈ Z, 0 < z) → 0 < δ → δ ≤ 1 →
        let t := partBound k Z hZ
        let P : (Fin k → ℕ) → Prop := fun v ↦ ∑ i, v i = Z.sum id
        (∃ opt : ℝ,
          (∃ Y, IsKPartition k Z Y ∧ partDiffObj hk (fun i ↦ (Y i).sum id) = opt) ∧
          (∀ Y, IsKPartition k Z Y → opt ≤ partDiffObj hk (fun i ↦ (Y i).sum id)) ∧
          (∀ S ∈ (kSubsetSumRandLaw k Z t δ).support, ∀ r,
            bestMin P (partDiffObj hk) S = some r →
              ∃ Y, IsKPartition k Z Y ∧ partDiffObj hk (fun i ↦ (Y i).sum id) = r) ∧
          1 - δ ≤ ((kSubsetSumRandLaw k Z t δ).toOuterMeasure
            {S | bestMin P (partDiffObj hk) S = some opt}).toReal) ∧
        (∀ coins, (Z.card : ℝ) + ((kSubsetSumRand k Z t δ coins).countQueries honest : ℝ) ≤
          C * ((Z.card : ℝ) + (t : ℝ) ^ k * (Real.log (t : ℝ) + 1) *
            (Real.log (Z.card : ℝ) + 1) *
            (Real.log (Z.card : ℝ) + Real.log (1 / δ) + 1) ^ (k + 2))) := by
  classical
  obtain ⟨C, hCpos, hrand⟩ := theorem_randomized_kss hk
  refine ⟨C, hCpos, fun Z hZ δ hpos hδ hδ1 ↦ ?_⟩
  let t := partBound k Z hZ
  let P : (Fin k → ℕ) → Prop := fun v ↦ ∑ i, v i = Z.sum id
  have hZcard : 1 ≤ Z.card := Finset.one_le_card.mpr hZ
  have ht1 : 1 ≤ t := by
    have hmax_pos : 0 < Z.max' hZ := hpos _ (Finset.max'_mem Z hZ)
    exact hmax_pos.trans_le (Nat.le_add_right _ _)
  let Y_init : Fin k → Finset ℕ := fun i ↦ if i.val = 0 then Z else ∅
  have hY_init : IsKPartition k Z Y_init := by
    refine ⟨fun i ↦ by dsimp only [Y_init]; split_ifs <;> simp, fun i j hij ↦ ?_, ?_⟩
    · dsimp only [Y_init]
      split_ifs with h1 h2
      · exact absurd (Fin.ext (h1.trans h2.symm)) hij
      · exact disjoint_empty_right _
      · exact disjoint_empty_left _
      · exact disjoint_empty_left _
    · ext x; simp only [mem_biUnion, mem_univ, true_and, Y_init]
      exact ⟨fun ⟨i, hi⟩ ↦ by split_ifs at hi with h0; exacts [hi, (notMem_empty x hi).elim],
        fun hx ↦ ⟨⟨0, hk⟩, by simp [hx]⟩⟩
  obtain ⟨Y_bd, hY_bd, hY_bd_le, _, _⟩ :=
    exists_bounded_kPartition_dominating hk hpos hZ Y_init hY_init
  have hK₀ := (isKPartition_sum_iff hpos (fun i ↦ (Y_bd i).sum id)).mp ⟨Y_bd, hY_bd, fun _ ↦ rfl⟩
  obtain ⟨v_opt, hK_opt, ⟨hP_opt, hv_le⟩, hopt_bd⟩ :=
    exists_min_feasible (P := fun v ↦ P v ∧ ∀ i, v i ≤ t) (fun _ hv ↦ hv.2) (partDiffObj hk)
      hK₀.1 ⟨hK₀.2, hY_bd_le⟩
  have hopt_all : ∀ Y, IsKPartition k Z Y →
      partDiffObj hk v_opt ≤ partDiffObj hk (fun i ↦ (Y i).sum id) := by
    intro Y hY
    obtain ⟨Y', hY'p, hY'le, hmax_le, hmin_ge⟩ :=
      exists_bounded_kPartition_dominating hk hpos hZ Y hY
    have hK' := (isKPartition_sum_iff hpos (fun i ↦ (Y' i).sum id)).mp ⟨Y', hY'p, fun _ ↦ rfl⟩
    have h1 := hopt_bd (fun i ↦ (Y' i).sum id) hK'.1 ⟨hK'.2, hY'le⟩
    have h2 : partDiffObj hk (fun i ↦ (Y' i).sum id) ≤ partDiffObj hk (fun i ↦ (Y i).sum id) := by
      simp only [partDiffObj]
      have hm1 : (tupleMax hk (fun i ↦ (Y' i).sum id) : ℝ) ≤
          (tupleMax hk (fun i ↦ (Y i).sum id) : ℝ) := by exact_mod_cast hmax_le
      have hm2 : (tupleMin hk (fun i ↦ (Y i).sum id) : ℝ) ≤
          (tupleMin hk (fun i ↦ (Y' i).sum id) : ℝ) := by exact_mod_cast hmin_ge
      linarith
    exact h1.trans h2
  have hr := hrand Z v_opt t δ hpos hZcard ht1 hv_le hδ hδ1
  obtain ⟨hsound_ret, hprob⟩ := bestMin_prob_ge
    (Feas := fun v ↦ HasKSubsetSum k Z v) (P := P) (obj := partDiffObj hk)
    (fun S hS v hv ↦ (hr.1 S hS v hv).1) hP_opt
    (fun v hKv hPv ↦ by
      obtain ⟨Yv, hYvp, hYvs⟩ := (isKPartition_sum_iff hpos v).mpr ⟨hKv, hPv⟩
      simpa only [funext hYvs] using hopt_all Yv hYvp)
    (hr.2.1 hK_opt)
  obtain ⟨Y_opt, hY_opt_p, hY_opt_s⟩ := (isKPartition_sum_iff hpos v_opt).mpr ⟨hK_opt, hP_opt⟩
  refine ⟨⟨partDiffObj hk v_opt, ⟨Y_opt, hY_opt_p, by simp only [funext hY_opt_s]⟩, hopt_all,
    fun S hS r hr_eq ↦ ?_, hprob⟩, hr.2.2⟩
  obtain ⟨v, hKv, hPv, hvobj⟩ := hsound_ret S hS r hr_eq
  obtain ⟨Yv, hYvp, hYvs⟩ := (isKPartition_sum_iff hpos v).mpr ⟨hKv, hPv⟩
  exact ⟨Yv, hYvp, by simpa only [funext hYvs] using hvobj⟩

/-! ### Section 5.3: `MSS` (Multiple Subset Sum, `main.tex` L788–792) -/

/-- Valid `MSS` sum tuple: every bin sum is `≤ ts i`. -/
def IsValidMSS {k : ℕ} (ts : Fin k → ℕ) (v : Fin k → ℕ) : Prop :=
  ∀ i, v i ≤ ts i

/-- `DecidablePred` instance for `IsValidMSS`. -/
instance instDecidablePredIsValidMSS {k : ℕ} (ts : Fin k → ℕ) :
    DecidablePred (IsValidMSS ts) :=
  fun v ↦ inferInstanceAs (Decidable (∀ i, v i ≤ ts i))

/-- `MSS` total packed weight objective `∑ i, v i` (`main.tex` L789). -/
def mssObj {k : ℕ} (v : Fin k → ℕ) : ℝ :=
  ((∑ i : Fin k, v i : ℕ) : ℝ)

/-- **Deterministic `MSS` (`main.tex` L788–792)**: solves `MSS` exactly in
`Õ(n^{k/(k+1)} t^k)` arithmetic operations via `disjointSS`. -/
theorem theorem_deterministic_mss {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Z : Finset ℕ) (ts : Fin k → ℕ) (t : ℕ),
      (∀ z ∈ Z, 0 < z) → 1 ≤ Z.card → 1 ≤ t → (∀ i, ts i ≤ t) →
        (∃ opt : ℝ, bestMax (IsValidMSS ts) mssObj ((disjointSS k Z t).eval honest) = some opt ∧
          (∃ v, HasKSubsetSum k Z v ∧ IsValidMSS ts v ∧ mssObj v = opt) ∧
          ∀ v, HasKSubsetSum k Z v → IsValidMSS ts v → mssObj v ≤ opt) ∧
        ((disjointSS k Z t).countQueries honest : ℝ) ≤
          C * ((Z.card : ℝ) ^ ((k : ℝ) / (k + 1)) * (t : ℝ) ^ k *
            ((Real.log (Z.card : ℝ) + 1) ^ ((1 : ℝ) / (k + 1)) * (Real.log (t : ℝ) + 1))) := by
  classical
  obtain ⟨C, hCpos, hdet⟩ := theorem_deterministic_kss hk
  refine ⟨C, hCpos, fun Z ts t hpos hZcard ht hts ↦ ⟨?_, ?_⟩⟩
  · exact bestMax_exact
      (fun v hv ↦ by
        rw [mem_eval_disjointSS_iff]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun i ↦ (hv i).trans (hts i)⟩⟩)
      (hasKSubsetSum_zero k Z) (fun i ↦ Nat.zero_le (ts i))
  · simpa only [mul_assoc] using
      (hdet Z (fun _ ↦ 0) t hpos hZcard ht (fun _ ↦ Nat.zero_le t)).2

/-- **Randomized `MSS` (`main.tex` L788–792)**: solves `MSS` w.p. `≥ 1 - δ` in `Õ(n + t^k)`
arithmetic operations via `kSubsetSumRand`. -/
theorem theorem_randomized_mss {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Z : Finset ℕ) (ts : Fin k → ℕ) (t : ℕ) (δ : ℝ),
      (∀ z ∈ Z, 0 < z) → 1 ≤ Z.card → 1 ≤ t → (∀ i, ts i ≤ t) → 0 < δ → δ ≤ 1 →
        (∃ opt : ℝ, (∃ v, HasKSubsetSum k Z v ∧ IsValidMSS ts v ∧ mssObj v = opt) ∧
          (∀ v, HasKSubsetSum k Z v → IsValidMSS ts v → mssObj v ≤ opt) ∧
          (∀ S ∈ (kSubsetSumRandLaw k Z t δ).support, ∀ r,
            bestMax (IsValidMSS ts) mssObj S = some r →
              ∃ v, HasKSubsetSum k Z v ∧ IsValidMSS ts v ∧ mssObj v = r) ∧
          1 - δ ≤ ((kSubsetSumRandLaw k Z t δ).toOuterMeasure
            {S | bestMax (IsValidMSS ts) mssObj S = some opt}).toReal) ∧
        (∀ coins, (Z.card : ℝ) + ((kSubsetSumRand k Z t δ coins).countQueries honest : ℝ) ≤
          C * ((Z.card : ℝ) + (t : ℝ) ^ k * (Real.log (t : ℝ) + 1) *
            (Real.log (Z.card : ℝ) + 1) *
            (Real.log (Z.card : ℝ) + Real.log (1 / δ) + 1) ^ (k + 2))) := by
  classical
  obtain ⟨C, hCpos, hrand⟩ := theorem_randomized_kss hk
  refine ⟨C, hCpos, fun Z ts t δ hpos hZcard ht hts hδ hδ1 ↦ ?_⟩
  obtain ⟨v_opt, hK_opt, hP_opt, hopt⟩ :=
    exists_max_feasible (P := IsValidMSS ts) (fun v hv i ↦ (hv i).trans (hts i)) mssObj
      (hasKSubsetSum_zero k Z) (fun i ↦ Nat.zero_le (ts i))
  have hr := hrand Z v_opt t δ hpos hZcard ht (fun i ↦ (hP_opt i).trans (hts i)) hδ hδ1
  obtain ⟨hsound_ret, hprob⟩ := bestMax_prob_ge
    (fun S hS v hv ↦ (hr.1 S hS v hv).1) hP_opt hopt (hr.2.1 hK_opt)
  exact ⟨⟨mssObj v_opt, ⟨v_opt, hK_opt, hP_opt, rfl⟩, hopt, hsound_ret, hprob⟩, hr.2.2⟩

/-! ### Section 5.4: Cardinality-constrained variations (`main.tex` L793–797) -/

/-- **Deterministic Cardinality-Constrained Variations (`main.tex` L793–797)**:
any minimization or maximization problem (such as cardinality-constrained `SSR`, `kSSR`,
`$k$-way Number Partitioning`, or `MSS`) over tuples `v : Fin (2 * k) → ℕ` with sums `≤ t` and
cardinalities `≤ c` is solved exactly in `Õ((n^k c^{k^2})^{1/(k+1)} t^k)` arithmetic
operations via `cardDisjointSS`. -/
theorem theorem_deterministic_card_variations {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Z : Finset ℕ) (t c : ℕ) (P : (Fin (2 * k) → ℕ) → Prop)
      [DecidablePred P] (obj : (Fin (2 * k) → ℕ) → ℝ),
      (∀ z ∈ Z, 0 < z) → 1 ≤ Z.card → 1 ≤ t → 1 ≤ c →
      (∀ v, P v → (∀ i, unpackFst v i ≤ t) ∧ ∀ i, unpackSnd v i ≤ c) →
        (∀ v₀, HasKSubsetSumCard k Z (unpackFst v₀) (unpackSnd v₀) → P v₀ →
          ∃ opt : ℝ, bestMin P obj ((cardDisjointSS k Z t c).eval honest) = some opt ∧
            (∃ v, HasKSubsetSumCard k Z (unpackFst v) (unpackSnd v) ∧ P v ∧ obj v = opt) ∧
            ∀ v, HasKSubsetSumCard k Z (unpackFst v) (unpackSnd v) → P v → opt ≤ obj v) ∧
        (∀ v₀, HasKSubsetSumCard k Z (unpackFst v₀) (unpackSnd v₀) → P v₀ →
          ∃ opt : ℝ, bestMax P obj ((cardDisjointSS k Z t c).eval honest) = some opt ∧
            (∃ v, HasKSubsetSumCard k Z (unpackFst v) (unpackSnd v) ∧ P v ∧ obj v = opt) ∧
            ∀ v, HasKSubsetSumCard k Z (unpackFst v) (unpackSnd v) → P v → obj v ≤ opt) ∧
        ((cardDisjointSS k Z t c).countQueries honest : ℝ) ≤
          C * ((Z.card : ℝ) ^ k * (c : ℝ) ^ (k ^ 2)) ^ ((1 : ℝ) / (k + 1)) * (t : ℝ) ^ k *
            ((Real.log (Z.card : ℝ) + 1) ^ ((1 : ℝ) / (k + 1)) *
              (Real.log ((t * c : ℕ) : ℝ) + 1)) := by
  obtain ⟨C, hCpos, hdet⟩ := theorem_deterministic_kss_card hk
  refine ⟨C, hCpos, fun Z t c P _ obj hpos hZcard ht hc hPbd ↦ ?_⟩
  have hexact : ∀ v, P v →
      (v ∈ (cardDisjointSS k Z t c).eval honest ↔
        HasKSubsetSumCard k Z (unpackFst v) (unpackSnd v)) := by
    intro v hv
    have := mem_eval_cardDisjointSS_iff k Z t c (unpackFst v) (unpackSnd v) (hPbd v hv).1
      (hPbd v hv).2
    rwa [packPair_unpack] at this
  exact ⟨fun v₀ hK₀ hP₀ ↦ bestMin_exact hexact hK₀ hP₀,
    fun v₀ hK₀ hP₀ ↦ bestMax_exact hexact hK₀ hP₀,
    (hdet Z (fun _ ↦ 0) (fun _ ↦ 0) t c hpos hZcard ht hc
      (fun _ ↦ Nat.zero_le t) (fun _ ↦ Nat.zero_le c)).2⟩

/-- **Randomized Cardinality-Constrained Variations (`main.tex` L793–797)**:
any minimization or maximization problem over cardinality-constrained `k`-tuples with sums `≤ t`
and cardinalities `≤ c` is solved with probability `≥ 1 - δ` in `Õ(n + t^k c^k)` arithmetic
operations via repaired `cardColorCodingLayer`. -/
theorem theorem_randomized_card_variations {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Z : Finset ℕ) (t c : ℕ) (δ : ℝ) (P : (Fin (2 * k) → ℕ) → Prop)
      [DecidablePred P] (obj : (Fin (2 * k) → ℕ) → ℝ),
      1 ≤ t → 1 ≤ c → 0 < δ → δ ≤ 1 / (2 : ℝ) ^ (k + 1) →
      (∀ v, P v → (∀ i, unpackFst v i ≤ t) ∧ ∀ i, unpackSnd v i ≤ c) →
        (∀ v_opt, HasKSubsetSumCard k Z (unpackFst v_opt) (unpackSnd v_opt) → P v_opt →
          (∀ v, HasKSubsetSumCard k Z (unpackFst v) (unpackSnd v) → P v → obj v_opt ≤ obj v) →
          (∀ S ∈ (cardColorCodingLayerLaw k Z t c δ).support, ∀ r,
            bestMin P obj S = some r →
              ∃ v, HasKSubsetSumCard k Z (unpackFst v) (unpackSnd v) ∧ P v ∧ obj v = r) ∧
          1 - δ ≤ ((cardColorCodingLayerLaw k Z t c δ).toOuterMeasure
            {S | bestMin P obj S = some (obj v_opt)}).toReal) ∧
        (∀ v_opt, HasKSubsetSumCard k Z (unpackFst v_opt) (unpackSnd v_opt) → P v_opt →
          (∀ v, HasKSubsetSumCard k Z (unpackFst v) (unpackSnd v) → P v → obj v ≤ obj v_opt) →
          (∀ S ∈ (cardColorCodingLayerLaw k Z t c δ).support, ∀ r,
            bestMax P obj S = some r →
              ∃ v, HasKSubsetSumCard k Z (unpackFst v) (unpackSnd v) ∧ P v ∧ obj v = r) ∧
          1 - δ ≤ ((cardColorCodingLayerLaw k Z t c δ).toOuterMeasure
            {S | bestMax P obj S = some (obj v_opt)}).toReal) ∧
        (∀ coins, (Z.card : ℝ) + ((cardColorCodingLayer k Z t c δ coins).countQueries honest : ℝ) ≤
          C * ((Z.card : ℝ) + (t : ℝ) ^ k * (Real.log ((t * c : ℕ) : ℝ) + 1) *
            ((c : ℝ) ^ k + (c : ℝ) * (Real.log ((c : ℝ) / δ) + 1) ^ (k + 2)))) := by
  obtain ⟨C, hCpos, hrand⟩ := theorem_randomized_kss_card hk
  refine ⟨C, hCpos, fun Z t c δ P _ obj ht hc hδ hδle hPbd ↦ ⟨fun v_opt hK hP hopt ↦ ?_,
    fun v_opt hK hP hopt ↦ ?_, ?_⟩⟩
  · have hr := hrand Z (unpackFst v_opt) (unpackSnd v_opt) t c δ ht hc
      (hPbd v_opt hP).1 (hPbd v_opt hP).2 hδ hδle
    have hprob := hr.2.1 hK
    rw [packPair_unpack] at hprob
    exact bestMin_prob_ge (fun S hS v hv ↦ (hr.1 S hS v hv).1) hP hopt hprob
  · have hr := hrand Z (unpackFst v_opt) (unpackSnd v_opt) t c δ ht hc
      (hPbd v_opt hP).1 (hPbd v_opt hP).2 hδ hδle
    have hprob := hr.2.1 hK
    rw [packPair_unpack] at hprob
    exact bestMax_prob_ge (fun S hS v hv ↦ (hr.1 S hS v hv).1) hP hopt hprob
  · exact (hrand Z (fun _ ↦ 0) (fun _ ↦ 0) t c δ ht hc
      (fun _ ↦ Nat.zero_le t) (fun _ ↦ Nat.zero_le c) hδ hδle).2.2

/-! ### Unconditional non-degenerate joint-hypothesis non-vacuity witnesses -/

/-- **Non-vacuity witness for main $k$-Subset Sum and cardinality-constrained theorems**:
for `k = 2`, `Z = {3, 5, 7, 11, 13}`, `targets = ![10, 18]` (realized by disjoint subsets
`{3, 7}` and `{5, 13}` of size `2`), `cards = ![2, 2]`, `t = 18`, `c = 2`, `δ = 1 / 16`,
all hypotheses of `theorem_deterministic_kss`, `theorem_deterministic_kss_card`,
`lemma_colorCoding`, `lemma_cardColorCoding`, `theorem_randomized_kss`, and
`theorem_randomized_kss_card` hold jointly, and `HasKSubsetSumCard 2 Z targets cards` holds. -/
theorem witness_main_kss_nonvacuous :
    let Z : Finset ℕ := {3, 5, 7, 11, 13}
    let targets : Fin 2 → ℕ := ![10, 18]
    let cards : Fin 2 → ℕ := ![2, 2]
    let δ : ℝ := 1 / 16
    (1 ≤ (2 : ℕ)) ∧ (∀ z ∈ Z, 0 < z) ∧ (1 ≤ Z.card) ∧ (1 ≤ (18 : ℕ)) ∧ (1 ≤ (2 : ℕ)) ∧
    (∀ i, targets i ≤ 18) ∧ (∀ i, cards i ≤ 2) ∧
    (0 < δ) ∧ (δ ≤ 1 / (2 : ℝ) ^ (2 + 1)) ∧
    HasKSubsetSumCard 2 Z targets cards ∧ HasKSubsetSum 2 Z targets := by
  have hcard : HasKSubsetSumCard 2 ({3, 5, 7, 11, 13} : Finset ℕ) ![10, 18] ![2, 2] := by
    rw [hasKSubsetSumCard_iff]
    refine ⟨![{3, 7}, {5, 13}], fun i ↦ by fin_cases i <;> decide, ?_,
      fun i ↦ by fin_cases i <;> decide, fun i ↦ by fin_cases i <;> decide⟩
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  exact ⟨by omega, by decide, by decide, by omega, by omega,
    fun i ↦ by fin_cases i <;> decide, fun i ↦ by fin_cases i <;> decide,
    by norm_num, by norm_num, hcard, hcard.toHasKSubsetSum⟩

/-- **Non-vacuity witness for `$l$-layer` instances (`lemma_colorCodingLayer`) and `$k$-way`
Number Partitioning (`theorem_deterministic_kPartition`, `theorem_randomized_kPartition`)**:
exhibits both a genuine nontrivial `2`-layer instance `Z_L = {6, 7, 8, 9, 10}` (`t = 10, l = 2`)
with disjoint valid solution `Y_0 = {7}, Y_1 = {9}`, and a nontrivial balanced `2`-partition
of `{3, 5, 7, 11, 13}` (`{7, 13}` sum `20` and `{3, 5, 11}` sum `19`, diff `1`). -/
theorem witness_layer_and_partition_nonvacuous :
    let Z_L : Finset ℕ := {6, 7, 8, 9, 10}
    let Z_P : Finset ℕ := {3, 5, 7, 11, 13}
    let Y_P : Fin 2 → Finset ℕ := ![{7, 13}, {3, 5, 11}]
    (∀ z ∈ Z_L, 0 < z) ∧ IsLayerInstance Z_L 10 2 ∧
    HasKSubsetSum 2 Z_L ![7, 9] ∧
    (∀ z ∈ Z_P, 0 < z) ∧ IsKPartition 2 Z_P Y_P ∧
    partDiffObj (by omega : 1 ≤ 2) (fun i ↦ (Y_P i).sum id) = 1 := by
  have hlayer : IsLayerInstance ({6, 7, 8, 9, 10} : Finset ℕ) 10 2 := by
    rw [isLayerInstance_iff]
    refine ⟨by omega, Or.inl fun z hz ↦ ?_⟩
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hKL : HasKSubsetSum 2 ({6, 7, 8, 9, 10} : Finset ℕ) ![7, 9] := by
    rw [hasKSubsetSum_iff]
    refine ⟨![{7}, {9}], fun i ↦ by fin_cases i <;> decide, ?_, fun i ↦ by fin_cases i <;> decide⟩
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hpart : IsKPartition 2 ({3, 5, 7, 11, 13} : Finset ℕ) ![{7, 13}, {3, 5, 11}] := by
    refine ⟨fun i ↦ by fin_cases i <;> decide, ?_, by decide⟩
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hdiff : partDiffObj (by omega : 1 ≤ 2)
      (fun i ↦ ((![{7, 13}, {3, 5, 11}] : Fin 2 → Finset ℕ) i).sum id) = 1 := by
    have hmax : tupleMax (by omega : 1 ≤ 2)
        (fun i ↦ ((![{7, 13}, {3, 5, 11}] : Fin 2 → Finset ℕ) i).sum id) = 20 := by decide
    have hmin : tupleMin (by omega : 1 ≤ 2)
        (fun i ↦ ((![{7, 13}, {3, 5, 11}] : Fin 2 → Finset ℕ) i).sum id) = 19 := by decide
    simp only [partDiffObj, hmax, hmin]
    norm_num
  exact ⟨by decide, hlayer, hKL, by decide, hpart, hdiff⟩

end Papers.arxiv_2112_04244
