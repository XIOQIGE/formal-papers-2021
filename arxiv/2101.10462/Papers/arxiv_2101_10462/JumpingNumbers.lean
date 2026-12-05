module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratik Dongre, Benjamin Drabkin, Josiah
   Lim, Ethan Partida, Ethan Roy, Dylan Ruff, Alexandra Seceleanu, Tingting Tang, "Computing
   real powers of monomial ideals", arXiv:2101.10462, https://arxiv.org/abs/2101.10462. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_10462.PolyhedralFacets

import PaperLib.Optimization.IntegerProgramming.IntegerHull.MinkowskiWeyl
import Mathlib.Analysis.Convex.Extreme

/-!
# Continuity and Jumping Numbers for Real Exponentiation

This module formalizes Sections 5.1–5.8 of Dongre–Drabkin–Lim–Partida–Roy–Ruff–Seceleanu–Tang
(`arXiv:2101.10462`), developing the graded-family properties of real powers, the right-limit
ideal `realPowerGt`, jumping numbers, left continuity of the exponentiation map `expFun` into the
discrete space `RealPowerValue I`, the step-function theorem between consecutive jumping numbers,
and the half-space facet criterion (Proposition 5.8).

## Main declarations

- `realPower_antitone`, `realPower_le_of_le`, `realPower_mul_le_realPower_add`: Lemma 5.1.
- `realPowerGt`, `realPowerGt_eq_realPower_of_eventually`,
  `exists_pos_forall_Ioc_realPower_eq_realPowerGt`: `realPowerGt` and Proposition 5.2 (repaired).
- `IsJumpingNumber`, `jumpingNumbers`, `zero_mem_jumpingNumbers`: Definition 5.3 and Example 5.4.
- `RealPowerValue`, `expFun`, `realPower_left_locally_constant`, `continuousWithinAt_expFun_Iic`:
  Proposition 5.6 (left continuity of `exp`).
- `realPower_eqOn_Ioc_of_consecutive_jumpingNumbers`, `realPower_ne_of_isJumpingNumber_lt`:
  Corollary 5.7 (step-function behavior and injectivity on jumping numbers).
- `isJumpingNumber_tfae_of_pos`, `isJumpingNumber_tfae`,
  `isJumpingNumber_iff_exists_facet_eq`: Proposition 5.8 (half-space facet criterion).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2101.10462`):
- Section 5 (`\label{s:jumping}`), Lemma 5.1 (`\label{lem:gradedfam}`), Proposition 5.2
  (`\label{lem:I>r=I^t_n}`), Definition 5.3 (`\label{defn:jumping}`), Example 5.4,
  Proposition 5.6 (`\label{lem:leftcont}`), Corollary 5.7 (`\label{cor:step}`), and
  Proposition 5.8 (`\label{lem:jumpHalfSpaces}`, `\label{eq:jumpsystem}`).

## Formalization notes

In Proposition 5.2 (`\label{lem:I>r=I^t_n}`), the hypothesis that `{t_n}` is non-increasing with
`lim t_n = r` permits an eventually constant sequence `t_n = r`, for which `realPower I (t n) =
realPower I r ≠ realPowerGt I r` whenever `r` is a jumping number; the faithful repair adds
`∀ n, r < t n` (matching `s > t_n` in the source proof). In Proposition 5.8
(`\label{lem:jumpHalfSpaces}`), equivalence with `∃ α, expToReal α ∈ r • newtonFacet A c i` at
`r = 0` assumes each facet with `c i ≠ 0` is nonempty and `I ≠ ⊥` (whereas for `0 < r` no
additional hypothesis is needed, and for the system `(5.3)` at `0 ≤ r` `I ≠ ⊥` suffices).
-/

public section

namespace Papers.arxiv_2101_10462

open MvPolynomial
open scoped Pointwise Matrix BigOperators

/-! ### 1. Graded-family properties of real powers (Lemma 5.1) -/

section GradedFamily

variable {d : ℕ} {K : Type*} [CommRing K]

/-- Lemma 5.1 (1) (`\label{lem:gradedfam}`): if `0 ≤ r ≤ s`, then
`realPower I s ≤ realPower I r`. -/
theorem realPower_le_of_le (I : Ideal (MvPolynomial (Fin d) K)) {r s : ℝ} (hr : 0 ≤ r)
    (hrs : r ≤ s) : realPower I s ≤ realPower I r := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · by_cases hne : (newtonPolyhedron I).Nonempty
    · have h0 : (0 : Fin d → ℝ) ∈ (0 : ℝ) • newtonPolyhedron I := by
        obtain ⟨x, hx⟩ := hne
        exact ⟨x, hx, zero_smul ℝ x⟩
      have h1 : (1 : MvPolynomial (Fin d) K) ∈ realPower I 0 := by
        rw [realPower_def, show (1 : MvPolynomial (Fin d) K) = monomial 0 1 by simp]
        exact Ideal.subset_span ⟨0, by simpa using h0, rfl⟩
      rw [(Ideal.eq_top_iff_one (realPower I 0)).mpr h1]
      exact le_top
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [realPower_def, hne, Set.smul_set_empty]
      simp
  · rw [realPower_def, realPower_def]
    refine Ideal.span_mono ?_
    rintro _ ⟨α, hα, rfl⟩
    refine ⟨α, ?_, rfl⟩
    obtain ⟨x, hx, hax⟩ := hα
    dsimp only at hax
    have hsr : 1 ≤ s / r := (one_le_div hr_pos).mpr hrs
    have hx_orth : ∀ i, 0 ≤ x i :=
      mem_nonnegOrthant_iff.mp (newtonPolyhedron_subset_nonnegOrthant I hx)
    have hx_le : x ≤ (s / r) • x := fun i ↦ by
      simpa [Pi.smul_apply, smul_eq_mul] using le_mul_of_one_le_left (hx_orth i) hsr
    refine ⟨(s / r) • x, newtonPolyhedron_upward_closed hx hx_le, ?_⟩
    dsimp only
    rw [← hax, smul_smul, mul_div_cancel₀ _ hr_pos.ne']

/-- Lemma 5.1 (1) (`\label{lem:gradedfam}`): `realPower I` is antitone on `Set.Ici (0 : ℝ)`. -/
theorem realPower_antitone (I : Ideal (MvPolynomial (Fin d) K)) :
    AntitoneOn (realPower I) (Set.Ici (0 : ℝ)) :=
  fun _ hr _ _ hrs ↦ realPower_le_of_le I hr hrs

/-- Lemma 5.1 (2) (`\label{lem:gradedfam}`): for `0 ≤ s` and `0 ≤ r`,
`realPower I s * realPower I r ≤ realPower I (s + r)`. -/
theorem realPower_mul_le_realPower_add (I : Ideal (MvPolynomial (Fin d) K)) {s r : ℝ}
    (hs : 0 ≤ s) (hr : 0 ≤ r) : realPower I s * realPower I r ≤ realPower I (s + r) := by
  rw [realPower_def, realPower_def, span_monomial_image_mul_span_monomial_image, realPower_def]
  refine Ideal.span_mono ?_
  rintro _ ⟨γ, ⟨α, hα, β, hβ, rfl⟩, rfl⟩
  refine ⟨α + β, ?_, rfl⟩
  obtain ⟨u, hu, hau⟩ := hα
  obtain ⟨v, hv, hbv⟩ := hβ
  dsimp only at hau hbv
  change expToReal (α + β) ∈ (s + r) • newtonPolyhedron I
  rw [map_add, ← hau, ← hbv]
  rcases (add_nonneg hs hr).eq_or_lt with hsr0 | hsr_pos
  · have hs0 : s = 0 := by linarith
    have hr0 : r = 0 := by linarith
    refine ⟨u, hu, ?_⟩
    simp [hs0, hr0]
  · refine ⟨(s / (s + r)) • u + (r / (s + r)) • v, ?_, ?_⟩
    · exact (convex_newtonPolyhedron I) hu hv (div_nonneg hs hsr_pos.le)
        (div_nonneg hr hsr_pos.le) (by field_simp [hsr_pos.ne'])
    · dsimp only
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hsr_pos.ne',
        mul_div_cancel₀ _ hsr_pos.ne']

end GradedFamily

/-! ### 2. The right-limit ideal `realPowerGt` and Proposition 5.2 -/

section RightLimit

variable {d : ℕ} {K : Type*} [CommRing K]

/-- The right-limit ideal `realPowerGt I r = ⨆ s > r, realPower I s`, corresponding to
`\overline{I^{>r}} = \bigcup_{s > r} \overline{I^s}` in Section 5. -/
noncomputable def realPowerGt (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) :
    Ideal (MvPolynomial (Fin d) K) :=
  ⨆ s ∈ Set.Ioi r, realPower I s

lemma realPowerGt_def (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) :
    realPowerGt I r = ⨆ s ∈ Set.Ioi r, realPower I s := by
  rfl

lemma realPower_le_realPowerGt {I : Ideal (MvPolynomial (Fin d) K)} {r s : ℝ} (hrs : r < s) :
    realPower I s ≤ realPowerGt I r :=
  le_iSup₂ (f := fun s _ ↦ realPower I s) s hrs

lemma realPowerGt_le_realPower {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ} (hr : 0 ≤ r) :
    realPowerGt I r ≤ realPower I r :=
  iSup₂_le fun _ hs ↦ realPower_le_of_le I hr (le_of_lt hs)

private lemma realPowerGt_eq_iSup_subtype (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) :
    realPowerGt I r = ⨆ s : Set.Ioi r, realPower I s.1 := by
  rw [realPowerGt_def, iSup_subtype']

lemma coe_realPowerGt_eq_iUnion {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ} (hr : 0 ≤ r) :
    (realPowerGt I r : Set (MvPolynomial (Fin d) K)) =
      ⋃ s ∈ Set.Ioi r, (realPower I s : Set (MvPolynomial (Fin d) K)) := by
  rw [realPowerGt_eq_iSup_subtype]
  have hdir : Directed (· ≤ ·) (fun s : Set.Ioi r ↦ realPower I s.1) := by
    intro a b
    refine ⟨⟨min a.1 b.1, lt_min a.2 b.2⟩, ?_, ?_⟩
    · exact realPower_le_of_le I (hr.trans (lt_min a.2 b.2).le) (min_le_left _ _)
    · exact realPower_le_of_le I (hr.trans (lt_min a.2 b.2).le) (min_le_right _ _)
  let _ : Nonempty (Set.Ioi r) := ⟨⟨r + 1, lt_add_one r⟩⟩
  rw [Submodule.coe_iSup_of_directed _ hdir]
  ext f
  simp

lemma mem_realPowerGt_iff {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ} (hr : 0 ≤ r)
    {f : MvPolynomial (Fin d) K} :
    f ∈ realPowerGt I r ↔ ∃ s > r, f ∈ realPower I s := by
  change f ∈ (realPowerGt I r : Set (MvPolynomial (Fin d) K)) ↔ _
  rw [coe_realPowerGt_eq_iUnion hr]
  simp [Set.mem_Ioi]

lemma isMonomialIdeal_realPowerGt {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ} (hr : 0 ≤ r) :
    IsMonomialIdeal (realPowerGt I r) := by
  rw [isMonomialIdeal_iff]
  intro f hf α hα
  obtain ⟨s, hs, hfs⟩ := (mem_realPowerGt_iff hr).mp hf
  exact (mem_realPowerGt_iff hr).mpr
    ⟨s, hs, (isMonomialIdeal_iff.mp (isMonomialIdeal_realPower I s)) hfs α hα⟩

lemma monomial_one_mem_realPowerGt_iff [Nontrivial K] {I : Ideal (MvPolynomial (Fin d) K)}
    {r : ℝ} (hr : 0 ≤ r) {α : Fin d →₀ ℕ} :
    monomial α (1 : K) ∈ realPowerGt I r ↔
      ∃ s > r, expToReal α ∈ s • newtonPolyhedron I := by
  rw [mem_realPowerGt_iff hr]
  refine exists_congr fun s ↦ and_congr_right fun hs ↦ ?_
  rw [monomial_one_mem_realPower_iff_of_pos (hr.trans_lt hs)]

@[simp]
lemma realPowerGt_bot [Nontrivial K] (r : ℝ) :
    realPowerGt (⊥ : Ideal (MvPolynomial (Fin d) K)) r = ⊥ := by
  rw [realPowerGt_def]
  exact le_antisymm (iSup₂_le fun s _ ↦ by rw [realPower_bot]) bot_le

@[simp]
lemma realPowerGt_top (r : ℝ) :
    realPowerGt (⊤ : Ideal (MvPolynomial (Fin d) K)) r = ⊤ := by
  refine le_antisymm le_top ?_
  have h1 : (⊤ : Ideal (MvPolynomial (Fin d) K)) ≤
      realPower (⊤ : Ideal (MvPolynomial (Fin d) K)) (r + 1) :=
    (realPower_top (d := d) (K := K) (r + 1)).ge
  exact h1.trans (realPower_le_realPowerGt (lt_add_one r))

/-- Any monotone sequence of monomial ideals in `K[x₁, ..., x_d]` stabilizes (without requiring `K`
to be Noetherian, by Dickson's finite-generation theorem for monomial ideals). -/
private lemma exists_stable_of_monotone_isMonomialIdeal (J : ℕ → Ideal (MvPolynomial (Fin d) K))
    (hmon : Monotone J) (hJ : ∀ n, IsMonomialIdeal (J n)) :
    ∃ N : ℕ, ∀ n ≥ N, J n = ⨆ m : ℕ, J m := by
  classical
  let L : Ideal (MvPolynomial (Fin d) K) := ⨆ m : ℕ, J m
  have hdir : Directed (· ≤ ·) J := hmon.directed_le
  have hL_coe : (L : Set (MvPolynomial (Fin d) K)) = ⋃ m : ℕ, (J m : Set _) :=
    Submodule.coe_iSup_of_directed J hdir
  have hL_mon : IsMonomialIdeal L := by
    rw [isMonomialIdeal_iff]
    intro f hf α hα
    have hf' : f ∈ ⋃ m : ℕ, (J m : Set _) := hL_coe ▸ hf
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hf'
    have hmem : monomial α (1 : K) ∈ J m := (isMonomialIdeal_iff.mp (hJ m)) hm α hα
    exact le_iSup J m hmem
  obtain ⟨S, hS⟩ := hL_mon.fg
  have hchoose : ∀ g : S, ∃ n : ℕ, g.1 ∈ J n := fun g ↦ by
    have hg : g.1 ∈ L := hS ▸ Ideal.subset_span g.2
    have hg' : g.1 ∈ ⋃ m : ℕ, (J m : Set _) := hL_coe ▸ hg
    exact Set.mem_iUnion.mp hg'
  choose idx hidx using hchoose
  let N : ℕ := Finset.univ.sup idx
  refine ⟨N, fun n hn ↦ le_antisymm (le_iSup J n) ?_⟩
  change L ≤ J n
  rw [← hS, Ideal.span_le]
  intro g hg
  exact hmon ((Finset.le_sup (Finset.mem_univ (⟨g, hg⟩ : S))).trans hn) (hidx ⟨g, hg⟩)

/-- Proposition 5.2 (`\label{lem:I>r=I^t_n}`, repaired): if `{t_n}` is a non-increasing
sequence of nonnegative reals strictly greater than `r` with `t_n → r`, then `realPower I (t n)`
eventually stabilizes to `realPowerGt I r`. -/
theorem realPowerGt_eq_realPower_of_eventually (I : Ideal (MvPolynomial (Fin d) K)) {r : ℝ}
    {t : ℕ → ℝ} (ht_anti : Antitone t) (ht_nonneg : ∀ n, 0 ≤ t n) (ht_gt : ∀ n, r < t n)
    (ht_tendsto : Filter.Tendsto t Filter.atTop (nhds r)) :
    ∃ N : ℕ, ∀ n ≥ N, realPower I (t n) = realPowerGt I r := by
  let J : ℕ → Ideal (MvPolynomial (Fin d) K) := fun n ↦ realPower I (t n)
  have hmon : Monotone J := fun m n hmn ↦
    realPower_le_of_le I (ht_nonneg n) (ht_anti hmn)
  have hJ_mon : ∀ n, IsMonomialIdeal (J n) := fun n ↦ isMonomialIdeal_realPower I (t n)
  obtain ⟨N, hN⟩ := exists_stable_of_monotone_isMonomialIdeal J hmon hJ_mon
  refine ⟨N, fun n hn ↦ ?_⟩
  change J n = realPowerGt I r
  rw [hN n hn]
  refine le_antisymm (iSup_le fun m ↦ realPower_le_realPowerGt (ht_gt m)) ?_
  refine iSup₂_le fun s hs ↦ ?_
  obtain ⟨m, hm⟩ := (ht_tendsto.eventually (gt_mem_nhds hs)).exists
  exact (realPower_le_of_le I (ht_nonneg m) hm.le).trans (le_iSup J m)

/-- Right-stabilization corollary of Proposition 5.2: for every `r ≥ 0`, there exists `δ > 0` such
that `realPower I s = realPowerGt I r` for all `s ∈ (r, r + δ]`. -/
theorem exists_pos_forall_Ioc_realPower_eq_realPowerGt (I : Ideal (MvPolynomial (Fin d) K))
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ δ > 0, ∀ s ∈ Set.Ioc r (r + δ), realPower I s = realPowerGt I r := by
  let t : ℕ → ℝ := fun n ↦ r + 1 / ((n : ℝ) + 1)
  have ht_anti : Antitone t := fun m n hmn ↦ by
    dsimp [t]
    gcongr
  have ht_nonneg : ∀ n, 0 ≤ t n := fun n ↦ by
    dsimp [t]; positivity
  have ht_gt : ∀ n, r < t n := fun n ↦ by
    dsimp [t]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  have ht_tendsto : Filter.Tendsto t Filter.atTop (nhds r) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [t] using tendsto_const_nhds.add h0
  obtain ⟨N, hN⟩ := realPowerGt_eq_realPower_of_eventually I ht_anti ht_nonneg ht_gt ht_tendsto
  refine ⟨1 / ((N : ℝ) + 1), by positivity, fun s ⟨hs_gt, hs_le⟩ ↦ ?_⟩
  refine le_antisymm (realPower_le_realPowerGt hs_gt) ?_
  rw [← hN N le_rfl]
  exact realPower_le_of_le I (hr.trans hs_gt.le) hs_le

end RightLimit

/-! ### 3. Jumping numbers and Example 5.4 -/

section JumpingDef

variable {d : ℕ} {K : Type*} [CommRing K]

/-- Definition 5.3 (`\label{defn:jumping}`): `r ≥ 0` is a jumping number for `I` when
`realPower I r ≠ realPowerGt I r`. -/
def IsJumpingNumber (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) : Prop :=
  0 ≤ r ∧ realPower I r ≠ realPowerGt I r

lemma isJumpingNumber_def (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) :
    IsJumpingNumber I r = (0 ≤ r ∧ realPower I r ≠ realPowerGt I r) := by
  rfl

@[simp]
lemma isJumpingNumber_iff {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ} :
    IsJumpingNumber I r ↔ 0 ≤ r ∧ realPower I r ≠ realPowerGt I r := by
  rfl

/-- The set `jumpingNumbers I` of all jumping numbers of `I`. -/
def jumpingNumbers (I : Ideal (MvPolynomial (Fin d) K)) : Set ℝ :=
  {r : ℝ | IsJumpingNumber I r}

lemma jumpingNumbers_def (I : Ideal (MvPolynomial (Fin d) K)) :
    jumpingNumbers I = {r : ℝ | IsJumpingNumber I r} := by
  rfl

@[simp]
lemma mem_jumpingNumbers_iff {I : Ideal (MvPolynomial (Fin d) K)} {r : ℝ} :
    r ∈ jumpingNumbers I ↔ IsJumpingNumber I r := by
  rfl

@[simp]
lemma jumpingNumbers_bot [Nontrivial K] :
    jumpingNumbers (⊥ : Ideal (MvPolynomial (Fin d) K)) = ∅ := by
  ext r
  simp [IsJumpingNumber]

@[simp]
lemma jumpingNumbers_top :
    jumpingNumbers (⊤ : Ideal (MvPolynomial (Fin d) K)) = ∅ := by
  ext r
  rw [mem_jumpingNumbers_iff, isJumpingNumber_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, hne⟩
  exact hne (by rw [realPower_top r, realPowerGt_top r])

private lemma one_notMem_realPowerGt_zero_of_ne_top [Nontrivial K]
    {I : Ideal (MvPolynomial (Fin d) K)} (hne_top : I ≠ ⊤) :
    (1 : MvPolynomial (Fin d) K) ∉ realPowerGt I 0 := by
  intro h1
  have h1' : monomial (0 : Fin d →₀ ℕ) (1 : K) ∈ realPowerGt I 0 := by simpa using h1
  obtain ⟨s, hs, h0mem⟩ := (monomial_one_mem_realPowerGt_iff le_rfl).mp h1'
  rw [map_zero] at h0mem
  obtain ⟨v, hv, hv0⟩ := h0mem
  have hv_eq : v = 0 := by
    have : v = s⁻¹ • (s • v) := by rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    dsimp only at hv0
    rw [this, hv0, smul_zero]
  exact zero_notMem_newtonPolyhedron_of_ne_top hne_top (hv_eq ▸ hv)

/-- Example 5.4: `0` is a jumping number for every proper nonzero monomial ideal `I`. -/
theorem zero_mem_jumpingNumbers [Nontrivial K] {I : Ideal (MvPolynomial (Fin d) K)}
    (hI : IsMonomialIdeal I) (hne_bot : I ≠ ⊥) (hne_top : I ≠ ⊤) :
    IsJumpingNumber I 0 := by
  refine ⟨le_rfl, fun heq ↦ ?_⟩
  have h1 : (1 : MvPolynomial (Fin d) K) ∈ realPower I 0 := by
    rw [realPower_zero_of_ne_bot hI hne_bot]
    exact Submodule.mem_top
  rw [heq] at h1
  exact one_notMem_realPowerGt_zero_of_ne_top hne_top h1

lemma isMonomialIdeal_idealOfUpperSet_monomialUpperSet (I : Ideal (MvPolynomial (Fin d) K)) :
    IsMonomialIdeal (idealOfUpperSet K (monomialUpperSet I)) :=
  isMonomialIdeal_idealOfUpperSet K _

private lemma newtonPolyhedron_idealOfUpperSet_monomialUpperSet [Nontrivial K]
    (I : Ideal (MvPolynomial (Fin d) K)) :
    newtonPolyhedron (idealOfUpperSet K (monomialUpperSet I)) = newtonPolyhedron I := by
  rw [newtonPolyhedron_def, newtonPolyhedron_def, monomialUpperSet_idealOfUpperSet]

private lemma realPower_idealOfUpperSet_monomialUpperSet [Nontrivial K]
    (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) :
    realPower (idealOfUpperSet K (monomialUpperSet I)) r = realPower I r := by
  rw [realPower_def, realPower_def, newtonPolyhedron_idealOfUpperSet_monomialUpperSet]

private lemma realPowerGt_idealOfUpperSet_monomialUpperSet [Nontrivial K]
    (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) :
    realPowerGt (idealOfUpperSet K (monomialUpperSet I)) r = realPowerGt I r := by
  simp only [realPowerGt_def, realPower_idealOfUpperSet_monomialUpperSet]

private lemma isJumpingNumber_idealOfUpperSet_monomialUpperSet [Nontrivial K]
    (I : Ideal (MvPolynomial (Fin d) K)) (r : ℝ) :
    IsJumpingNumber (idealOfUpperSet K (monomialUpperSet I)) r ↔ IsJumpingNumber I r := by
  simp [IsJumpingNumber, realPower_idealOfUpperSet_monomialUpperSet,
    realPowerGt_idealOfUpperSet_monomialUpperSet]

end JumpingDef

/-! ### 4. Discrete codomain `RealPowerValue`, `expFun`, and Proposition 5.6 -/

section LeftContinuity

variable {d : ℕ} {K : Type*} [CommRing K]

/-- The discrete value space `𝒯 = {realPower I r | r ≥ 0}` of real powers of `I`. -/
@[ext]
structure RealPowerValue (I : Ideal (MvPolynomial (Fin d) K)) where
  /-- The underlying ideal representing a real power `realPower I r`. -/
  ideal : Ideal (MvPolynomial (Fin d) K)
  /-- Witness that `ideal` equals `realPower I r` for some nonnegative `r`. -/
  exists_realPower : ∃ r : ℝ, 0 ≤ r ∧ realPower I r = ideal

instance instTopologicalSpaceRealPowerValue (I : Ideal (MvPolynomial (Fin d) K)) :
    TopologicalSpace (RealPowerValue I) := ⊥

instance instDiscreteTopologyRealPowerValue (I : Ideal (MvPolynomial (Fin d) K)) :
    DiscreteTopology (RealPowerValue I) := ⟨rfl⟩

/-- The exponentiation map `expFun I : ℝ₊ → 𝒯`, sending `r ≥ 0` to `realPower I r`. -/
noncomputable def expFun (I : Ideal (MvPolynomial (Fin d) K)) :
    Set.Ici (0 : ℝ) → RealPowerValue I :=
  fun r ↦ ⟨realPower I r.1, ⟨r.1, r.2, rfl⟩⟩

lemma expFun_def (I : Ideal (MvPolynomial (Fin d) K)) :
    expFun I = fun r : Set.Ici (0 : ℝ) ↦ ⟨realPower I r.1, ⟨r.1, r.2, rfl⟩⟩ := by
  rfl

@[simp]
lemma expFun_ideal (I : Ideal (MvPolynomial (Fin d) K)) (r : Set.Ici (0 : ℝ)) :
    (expFun I r).ideal = realPower I r.1 := by
  rfl

/-- Proposition 5.6 (`\label{lem:leftcont}`): for every `r > 0`, `realPower I` is constant on an
open left neighborhood `(r - ε₀, r]`. -/
theorem realPower_left_locally_constant (I : Ideal (MvPolynomial (Fin d) K))
    (hI : IsMonomialIdeal I) {r : ℝ} (hr : 0 < r) :
    ∃ ε₀ > 0, ∀ s, r - ε₀ < s → s ≤ r → realPower I s = realPower I r := by
  rcases subsingleton_or_nontrivial K with _ | _
  · refine ⟨r / 2, by positivity, fun s _ _ ↦ Subsingleton.elim _ _⟩
  · by_cases hbot : I = ⊥
    · refine ⟨r / 2, by positivity, fun s _ _ ↦ by simp [hbot]⟩
    · obtain ⟨s, A, c, hpres, hc_pos, _, _⟩ :=
        exists_irredundant_nonnegMatrixPresentation hI hbot
      let gap : Fin s → ℝ := fun i ↦
        (r * (c i : ℝ) - ((⌈r * (c i : ℝ)⌉ - 1 : ℤ) : ℝ)) / (c i : ℝ)
      have hgap_pos : ∀ i : Fin s, 0 < gap i := fun i ↦ by
        have hcR : (0 : ℝ) < (c i : ℝ) := Nat.cast_pos.mpr (hc_pos i)
        have hlt : ((⌈r * (c i : ℝ)⌉ - 1 : ℤ) : ℝ) < r * (c i : ℝ) :=
          Int.lt_ceil.mp (sub_one_lt _)
        exact div_pos (sub_pos.mpr hlt) hcR
      have hε : ∃ ε₀ > 0, ε₀ ≤ r / 2 ∧ ∀ i : Fin s, ε₀ ≤ gap i := by
        by_cases hs : 0 < s
        · have hne : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, Finset.mem_univ _⟩
          obtain ⟨i_min, _, hi_min⟩ := Finset.exists_mem_eq_inf' hne gap
          refine ⟨min (r / 2) (Finset.univ.inf' hne gap),
            lt_min (by positivity) (hi_min ▸ hgap_pos i_min),
            min_le_left _ _,
            fun i ↦ (min_le_right _ _).trans (Finset.inf'_le gap (Finset.mem_univ i))⟩
        · have hs0 : s = 0 := Nat.eq_zero_of_not_pos hs
          exact ⟨r / 2, by positivity, le_rfl, fun i ↦ (Nat.not_lt_zero i.1 (hs0 ▸ i.2)).elim⟩
      obtain ⟨ε₀, hε₀_pos, hε₀_half, hε₀_le⟩ := hε
      refine ⟨ε₀, hε₀_pos, fun t ht_gt ht_le ↦ ?_⟩
      have ht_pos : 0 < t := by linarith
      refine le_antisymm ?_ (realPower_le_of_le I ht_pos.le ht_le)
      rw [← (isMonomialIdeal_realPower I t).monomialUpperSet_subset_iff]
      intro α hα
      change monomial α (1 : K) ∈ realPower I t at hα
      change α ∈ monomialUpperSet (realPower I r)
      rw [mem_monomialUpperSet_iff, mem_realPower_iff_of_isNonnegMatrixPresentation hpres hr]
      rw [mem_realPower_iff_of_isNonnegMatrixPresentation hpres ht_pos] at hα
      intro i
      by_contra hlt; push Not at hlt
      let m : ℤ := ∑ j : Fin d, (A i j : ℤ) * (α j : ℤ)
      have hm_cast : (m : ℝ) = (fun j ↦ (A i j : ℝ)) ⬝ᵥ expToReal α := by
        simp [m, dotProduct]
      have hm_lt : (m : ℝ) < r * (c i : ℝ) := hm_cast ▸ hlt
      have hm_le : m ≤ ⌈r * (c i : ℝ)⌉ - 1 := Int.le_sub_one_of_lt (Int.lt_ceil.mpr hm_lt)
      have hm_leR : (m : ℝ) ≤ ((⌈r * (c i : ℝ)⌉ - 1 : ℤ) : ℝ) := Int.cast_le.mpr hm_le
      have hcR : (0 : ℝ) < (c i : ℝ) := Nat.cast_pos.mpr (hc_pos i)
      have hgap_mul : ε₀ * (c i : ℝ) ≤ r * (c i : ℝ) - ((⌈r * (c i : ℝ)⌉ - 1 : ℤ) : ℝ) :=
        (le_div_iff₀ hcR).mp (hε₀_le i)
      have ht_mul : (r - ε₀) * (c i : ℝ) < t * (c i : ℝ) :=
        mul_lt_mul_of_pos_right ht_gt hcR
      linarith [hα i]

/-- Proposition 5.6 (`\label{lem:leftcont}`): the exponentiation function `expFun I : ℝ₊ → 𝒯` is
left continuous at every `r ≥ 0`. -/
theorem continuousWithinAt_expFun_Iic (I : Ideal (MvPolynomial (Fin d) K))
    (r : Set.Ici (0 : ℝ)) : ContinuousWithinAt (expFun I) (Set.Iic r) r := by
  rw [ContinuousWithinAt, nhds_discrete]
  intro U hU
  rw [Filter.mem_pure] at hU
  rw [Filter.mem_map]
  rcases subsingleton_or_nontrivial K with _ | _
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    have hEq : expFun I x = expFun I r := by
      ext1; exact Subsingleton.elim _ _
    exact Set.mem_preimage.mpr (hEq ▸ hU)
  · rcases r.2.eq_or_lt with hr0 | hr_pos
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : x = r := le_antisymm hx (Subtype.coe_le_coe.mp (by rw [← hr0]; exact x.2))
      exact Set.mem_preimage.mpr (hx0 ▸ hU)
    · obtain ⟨ε₀, hε₀_pos, hconst⟩ := realPower_left_locally_constant
        (idealOfUpperSet K (monomialUpperSet I)) (isMonomialIdeal_idealOfUpperSet K _) hr_pos
      have hmem : {x : Set.Ici (0 : ℝ) | r.1 - ε₀ < x.1} ∈ nhds r :=
        (isOpen_lt continuous_const continuous_subtype_val).mem_nhds (sub_lt_self r.1 hε₀_pos)
      filter_upwards [inter_mem_nhdsWithin (Set.Iic r) hmem] with x ⟨hx_le, hx_gt⟩
      have hEq : expFun I x = expFun I r := by
        ext1
        simp only [expFun_ideal]
        rw [← realPower_idealOfUpperSet_monomialUpperSet I x.1,
          ← realPower_idealOfUpperSet_monomialUpperSet I r.1]
        exact hconst x.1 hx_gt (Subtype.coe_le_coe.mpr hx_le)
      exact Set.mem_preimage.mpr (hEq ▸ hU)

end LeftContinuity

/-! ### 5. Step-function behavior (Corollary 5.7) -/

section StepFunction

variable {d : ℕ} {K : Type*} [CommRing K]

/-- If `(a, b)` contains no jumping number of `I` (with `0 ≤ a < b`), then `realPower I` is
constant on `(a, b]`. -/
theorem realPower_eqOn_Ioc_of_no_jumpingNumbers (I : Ideal (MvPolynomial (Fin d) K))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hno : ∀ u : ℝ, a < u → u < b → ¬ IsJumpingNumber I u) :
    ∀ r ∈ Set.Ioc a b, realPower I r = realPower I b := by
  rcases subsingleton_or_nontrivial K with _ | _
  · intro r _; exact Subsingleton.elim _ _
  · let S : Set (Set.Ici (0 : ℝ)) := Set.Ioc ⟨a, ha⟩ ⟨b, ha.trans hab.le⟩
    have hcont : ContinuousOn (expFun I) S := by
      intro x hx
      have hleft := continuousWithinAt_expFun_Iic I x
      by_cases hxb : x.1 = b
      · have hsub : S ⊆ Set.Iic x := fun y hy ↦ by
          change y.1 ≤ x.1; rw [hxb]; exact hy.2
        exact hleft.mono hsub
      · have hx_lt : x.1 < b := lt_of_le_of_ne hx.2 hxb
        have hx_notJump : ¬ IsJumpingNumber I x.1 := hno x.1 hx.1 hx_lt
        have hright_eq : realPower I x.1 = realPowerGt I x.1 := by
          by_contra hne
          exact hx_notJump ⟨x.2, hne⟩
        obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_forall_Ioc_realPower_eq_realPowerGt I x.2
        obtain ⟨ε₀, hε₀_pos, hε₀⟩ := realPower_left_locally_constant
          (idealOfUpperSet K (monomialUpperSet I)) (isMonomialIdeal_idealOfUpperSet K _)
          (ha.trans_lt hx.1)
        have hnbd : Set.Ioo (x.1 - ε₀) (x.1 + δ) ∈ nhds x.1 :=
          isOpen_Ioo.mem_nhds ⟨sub_lt_self x.1 hε₀_pos, lt_add_of_pos_right x.1 hδ_pos⟩
        have hnbd_sub : Subtype.val ⁻¹' Set.Ioo (x.1 - ε₀) (x.1 + δ) ∈ nhds x :=
          continuous_subtype_val.continuousAt.preimage_mem_nhds hnbd
        rw [ContinuousWithinAt, nhds_discrete]
        intro U hU
        rw [Filter.mem_pure] at hU
        rw [Filter.mem_map]
        filter_upwards [nhdsWithin_le_nhds hnbd_sub] with y ⟨hy_gt, hy_lt⟩
        have hEq : expFun I y = expFun I x := by
          ext1
          simp only [expFun_ideal]
          rcases le_or_gt y.1 x.1 with hyx | hxy
          · rw [← realPower_idealOfUpperSet_monomialUpperSet I y.1,
              ← realPower_idealOfUpperSet_monomialUpperSet I x.1]
            exact hε₀ y.1 hy_gt hyx
          · rw [hδ y.1 ⟨hxy, hy_lt.le⟩, hright_eq]
        exact Set.mem_preimage.mpr (hEq ▸ hU)
    have himg : Subtype.val '' S = Set.Ioc a b := by
      ext y
      constructor
      · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩; exact ⟨hx1, hx2⟩
      · rintro ⟨hy1, hy2⟩
        exact ⟨⟨y, ha.trans hy1.le⟩, ⟨hy1, hy2⟩, rfl⟩
    have hpre : IsPreconnected S := by
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, himg]
      exact isPreconnected_Ioc
    have hcont_res : Continuous (S.domRestrict (expFun I)) :=
      continuousOn_iff_continuous_domRestrict.mp hcont
    let bS : S := ⟨⟨b, ha.trans hab.le⟩, ⟨hab, le_rfl⟩⟩
    let A : Set S := S.domRestrict (expFun I) ⁻¹' {S.domRestrict (expFun I) bS}
    have hA_open : IsOpen A := (isOpen_discrete _).preimage hcont_res
    have hAc_open : IsOpen Aᶜ :=
      Set.preimage_compl.symm ▸ (isOpen_discrete _).preimage hcont_res
    intro r hr
    let rS : S := ⟨⟨r, ha.trans hr.1.le⟩, hr⟩
    have hr_mem : rS ∈ A := by
      by_contra hr_nmem
      obtain ⟨z, _, hzA, hzAc⟩ := (Subtype.preconnectedSpace hpre).isPreconnected_univ
        A Aᶜ hA_open hAc_open (fun x _ ↦ em (x ∈ A)) ⟨bS, Set.mem_univ _, rfl⟩
        ⟨rS, Set.mem_univ _, hr_nmem⟩
      exact hzAc hzA
    have hEq : expFun I rS.1 = expFun I bS.1 := hr_mem
    simpa [rS, bS] using congrArg RealPowerValue.ideal hEq

/-- Corollary 5.7 (`\label{cor:step}`): if `IsJumpingNumber I j`, `j < j'`, and no jumping
number lies strictly between `j` and `j'`, then `realPower I` is constant on `(j, j']` and
`realPower I j ≠ realPower I j'`. -/
theorem realPower_eqOn_Ioc_of_consecutive_jumpingNumbers (I : Ideal (MvPolynomial (Fin d) K))
    {j j' : ℝ} (hj : IsJumpingNumber I j) (hjj' : j < j')
    (hconsec : ∀ u : ℝ, j < u → u < j' → ¬ IsJumpingNumber I u) :
    (∀ r ∈ Set.Ioc j j', realPower I r = realPower I j') ∧ realPower I j ≠ realPower I j' := by
  have hconst := realPower_eqOn_Ioc_of_no_jumpingNumbers I hj.1 hjj' hconsec
  refine ⟨hconst, fun heq ↦ ?_⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_forall_Ioc_realPower_eq_realPowerGt I hj.1
  let s : ℝ := min j' (j + δ / 2)
  have hs_gt : j < s := lt_min hjj' (by linarith)
  have hs_Ioc : s ∈ Set.Ioc j j' := ⟨hs_gt, min_le_left _ _⟩
  have hs_δ : s ∈ Set.Ioc j (j + δ) := ⟨hs_gt, (min_le_right _ _).trans (by linarith)⟩
  have heq' : realPower I j = realPowerGt I j := by
    rw [heq, ← hconst s hs_Ioc, hδ s hs_δ]
  exact hj.2 heq'

/-- Any two distinct jumping numbers of `I` yield distinct real powers. -/
theorem realPower_ne_of_isJumpingNumber_lt (I : Ideal (MvPolynomial (Fin d) K)) {j₁ j₂ : ℝ}
    (hj₁ : IsJumpingNumber I j₁) (hlt : j₁ < j₂) :
    realPower I j₁ ≠ realPower I j₂ := by
  intro heq
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_forall_Ioc_realPower_eq_realPowerGt I hj₁.1
  let s : ℝ := min j₂ (j₁ + δ / 2)
  have hs_gt : j₁ < s := lt_min hlt (by linarith)
  have hs_le : s ≤ j₂ := min_le_left _ _
  have hs_δ : s ∈ Set.Ioc j₁ (j₁ + δ) := ⟨hs_gt, (min_le_right _ _).trans (by linarith)⟩
  have hle1 : realPower I j₂ ≤ realPowerGt I j₁ := by
    rw [← hδ s hs_δ]
    exact realPower_le_of_le I (hj₁.1.trans hs_gt.le) hs_le
  have hle2 : realPowerGt I j₁ ≤ realPower I j₁ := realPowerGt_le_realPower hj₁.1
  exact hj₁.2 (le_antisymm hle2 (heq ▸ hle1)).symm

end StepFunction

/-! ### 6. Half-space facet characterization of jumping numbers (Proposition 5.8) -/

section HalfSpaceCriterion

variable {d s : ℕ} {K : Type*} [CommRing K]

private lemma not_isJumpingNumber_of_no_facet_eq [Nontrivial K]
    {I : Ideal (MvPolynomial (Fin d) K)} {A : Matrix (Fin s) (Fin d) ℕ} {c : Fin s → ℕ}
    (hpres : IsNonnegMatrixPresentation I A c) {r : ℝ} (hr : 0 < r)
    (hno : ¬ ∃ i : Fin s, c i ≠ 0 ∧ ∃ α : Fin d →₀ ℕ,
      (fun j ↦ (A i j : ℝ)) ⬝ᵥ expToReal α = r * (c i : ℝ) ∧
        ∀ j : Fin s, j ≠ i → r * (c j : ℝ) ≤ (fun k ↦ (A j k : ℝ)) ⬝ᵥ expToReal α) :
    ¬ IsJumpingNumber I r := by
  intro hjump
  let gap : Fin s → ℝ := fun i ↦
    if c i = 0 then 1
    else (((⌊r * (c i : ℝ)⌋ + 1 : ℤ) : ℝ) - r * (c i : ℝ)) / (c i : ℝ)
  have hgap_pos : ∀ i : Fin s, 0 < gap i := fun i ↦ by
    dsimp [gap]; split_ifs with hci
    · exact zero_lt_one
    · have hcR : (0 : ℝ) < (c i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hci)
      have hlt : r * (c i : ℝ) < ((⌊r * (c i : ℝ)⌋ + 1 : ℤ) : ℝ) := by
        push_cast
        exact Int.lt_floor_add_one _
      exact div_pos (sub_pos.mpr hlt) hcR
  have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ i : Fin s, δ ≤ gap i := by
    by_cases hs : 0 < s
    · have hne : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, Finset.mem_univ _⟩
      obtain ⟨i_min, _, hi_min⟩ := Finset.exists_mem_eq_inf' hne gap
      exact ⟨Finset.univ.inf' hne gap, hi_min ▸ hgap_pos i_min,
        fun i ↦ Finset.inf'_le gap (Finset.mem_univ i)⟩
    · have hs0 : s = 0 := Nat.eq_zero_of_not_pos hs
      exact ⟨1, zero_lt_one, fun i ↦ (Nat.not_lt_zero i.1 (hs0 ▸ i.2)).elim⟩
  obtain ⟨δ, hδ_pos, hδ_le⟩ := hδ
  have hsub : realPower I r ≤ realPower I (r + δ) := by
    rw [← (isMonomialIdeal_realPower I r).monomialUpperSet_subset_iff]
    intro α hα
    change monomial α (1 : K) ∈ realPower I r at hα
    change α ∈ monomialUpperSet (realPower I (r + δ))
    rw [mem_monomialUpperSet_iff,
      mem_realPower_iff_of_isNonnegMatrixPresentation hpres (by linarith)]
    rw [mem_realPower_iff_of_isNonnegMatrixPresentation hpres hr] at hα
    intro i
    by_cases hci : c i = 0
    · simp only [hci, Nat.cast_zero, mul_zero]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (expToReal_nonneg α j)
    · have hne_eq : (fun j ↦ (A i j : ℝ)) ⬝ᵥ expToReal α ≠ r * (c i : ℝ) := fun heq ↦
        hno ⟨i, hci, α, heq, fun j _ ↦ hα j⟩
      have hlt : r * (c i : ℝ) < (fun j ↦ (A i j : ℝ)) ⬝ᵥ expToReal α :=
        lt_of_le_of_ne (hα i) hne_eq.symm
      let m : ℤ := ∑ j : Fin d, (A i j : ℤ) * (α j : ℤ)
      have hm_cast : (m : ℝ) = (fun j ↦ (A i j : ℝ)) ⬝ᵥ expToReal α := by
        simp [m, dotProduct]
      have hm_gt : r * (c i : ℝ) < (m : ℝ) := hm_cast ▸ hlt
      have hm_ge : ⌊r * (c i : ℝ)⌋ + 1 ≤ m := by
        have := Int.floor_lt.mpr hm_gt
        omega
      have hm_geR : ((⌊r * (c i : ℝ)⌋ + 1 : ℤ) : ℝ) ≤ (m : ℝ) := Int.cast_le.mpr hm_ge
      have hcR : (0 : ℝ) < (c i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hci)
      have hgap_mul : δ * (c i : ℝ) ≤ ((⌊r * (c i : ℝ)⌋ + 1 : ℤ) : ℝ) - r * (c i : ℝ) := by
        have hle : δ ≤ (((⌊r * (c i : ℝ)⌋ + 1 : ℤ) : ℝ) - r * (c i : ℝ)) / (c i : ℝ) := by
          simpa [gap, hci] using hδ_le i
        exact (le_div_iff₀ hcR).mp hle
      linarith
  exact hjump.2 (le_antisymm (hsub.trans (realPower_le_realPowerGt (lt_add_of_pos_right r hδ_pos)))
    (realPowerGt_le_realPower hr.le))

private lemma isJumpingNumber_of_facet_eq [Nontrivial K]
    {I : Ideal (MvPolynomial (Fin d) K)} {A : Matrix (Fin s) (Fin d) ℕ} {c : Fin s → ℕ}
    (hpres : IsNonnegMatrixPresentation I A c) {r : ℝ} (hr : 0 < r)
    (hex : ∃ i : Fin s, c i ≠ 0 ∧ ∃ α : Fin d →₀ ℕ,
      (fun j ↦ (A i j : ℝ)) ⬝ᵥ expToReal α = r * (c i : ℝ) ∧
        ∀ j : Fin s, j ≠ i → r * (c j : ℝ) ≤ (fun k ↦ (A j k : ℝ)) ⬝ᵥ expToReal α) :
    IsJumpingNumber I r := by
  obtain ⟨i, hci, α, heq, hle⟩ := hex
  have hmem : monomial α (1 : K) ∈ realPower I r := by
    rw [mem_realPower_iff_of_isNonnegMatrixPresentation hpres hr]
    intro j
    by_cases hji : j = i
    · subst hji; exact heq.ge
    · exact hle j hji
  refine ⟨hr.le, fun heq_rp ↦ ?_⟩
  have hmem_gt : monomial α (1 : K) ∈ realPowerGt I r := heq_rp ▸ hmem
  obtain ⟨t, ht_gt, ht_mem⟩ := (monomial_one_mem_realPowerGt_iff hr.le).mp hmem_gt
  have ht_pos : 0 < t := hr.trans ht_gt
  have hmem_t : monomial α (1 : K) ∈ realPower I t :=
    (monomial_one_mem_realPower_iff_of_pos ht_pos).mpr ht_mem
  have ht_le := (mem_realPower_iff_of_isNonnegMatrixPresentation hpres ht_pos).mp hmem_t i
  have hcR : (0 : ℝ) < (c i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hci)
  nlinarith

/-- Proposition 5.8 (`\label{lem:jumpHalfSpaces}`, `\label{eq:jumpsystem}`) for `0 < r`:
given any nonnegative matrix presentation `(A, c)` of `NP(I)`, `r` is a jumping number iff some
facet `r • F_i` with `c i ≠ 0` contains a lattice point, equivalently the system `(5.3)` has a
nonnegative integer solution `α : Fin d →₀ ℕ`. -/
theorem isJumpingNumber_tfae_of_pos [Nontrivial K]
    {I : Ideal (MvPolynomial (Fin d) K)} {A : Matrix (Fin s) (Fin d) ℕ} {c : Fin s → ℕ}
    (hpres : IsNonnegMatrixPresentation I A c) {r : ℝ} (hr : 0 < r) :
    List.TFAE
      [ IsJumpingNumber I r,
        ∃ i : Fin s, c i ≠ 0 ∧ ∃ α : Fin d →₀ ℕ, expToReal α ∈ r • newtonFacet A c i,
        ∃ i : Fin s, c i ≠ 0 ∧ ∃ α : Fin d →₀ ℕ,
          (fun j ↦ (A i j : ℝ)) ⬝ᵥ expToReal α = r * (c i : ℝ) ∧
            ∀ j : Fin s, j ≠ i → r * (c j : ℝ) ≤ (fun k ↦ (A j k : ℝ)) ⬝ᵥ expToReal α ] := by
  tfae_have 1 → 3 := fun hjump ↦ by
    by_contra hno
    exact not_isJumpingNumber_of_no_facet_eq hpres hr hno hjump
  tfae_have 3 → 1 := isJumpingNumber_of_facet_eq hpres hr
  tfae_have 2 ↔ 3 := by
    refine exists_congr fun i ↦ and_congr_right fun _ ↦ exists_congr fun α ↦ ?_
    rw [mem_smul_newtonFacet_iff hr, and_iff_right (mem_nonnegOrthant_iff.mpr (expToReal_nonneg α))]
    refine and_congr_right fun heq ↦ ⟨fun h j _ ↦ h j, fun h j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji; exact heq.ge
    · exact h j hji
  tfae_finish

lemma isJumpingNumber_iff_exists_mem_smul_newtonFacet_of_pos [Nontrivial K]
    {I : Ideal (MvPolynomial (Fin d) K)} {A : Matrix (Fin s) (Fin d) ℕ} {c : Fin s → ℕ}
    (hpres : IsNonnegMatrixPresentation I A c) {r : ℝ} (hr : 0 < r) :
    IsJumpingNumber I r ↔
      ∃ i : Fin s, c i ≠ 0 ∧ ∃ α : Fin d →₀ ℕ, expToReal α ∈ r • newtonFacet A c i :=
  (isJumpingNumber_tfae_of_pos hpres hr).out 1 2

lemma isJumpingNumber_iff_exists_facet_eq_of_pos [Nontrivial K]
    {I : Ideal (MvPolynomial (Fin d) K)} {A : Matrix (Fin s) (Fin d) ℕ} {c : Fin s → ℕ}
    (hpres : IsNonnegMatrixPresentation I A c) {r : ℝ} (hr : 0 < r) :
    IsJumpingNumber I r ↔
      ∃ i : Fin s, c i ≠ 0 ∧ ∃ α : Fin d →₀ ℕ,
        (fun j ↦ (A i j : ℝ)) ⬝ᵥ expToReal α = r * (c i : ℝ) ∧
          ∀ j : Fin s, j ≠ i → r * (c j : ℝ) ≤ (fun k ↦ (A j k : ℝ)) ⬝ᵥ expToReal α :=
  (isJumpingNumber_tfae_of_pos hpres hr).out 1 3

private lemma c_eq_zero_of_isNonnegMatrixPresentation_top
    {I : Ideal (MvPolynomial (Fin d) K)} (htop : I = ⊤) {A : Matrix (Fin s) (Fin d) ℕ}
    {c : Fin s → ℕ} (hpres : IsNonnegMatrixPresentation I A c) (i : Fin s) : c i = 0 := by
  have h0 : (0 : Fin d → ℝ) ∈ newtonPolyhedron I := by
    rw [htop, newtonPolyhedron_top]
    exact zero_mem_nonnegOrthant d
  have hle := ((mem_newtonPolyhedron_iff_of_isNonnegMatrixPresentation hpres).mp h0).2 i
  simpa using hle

/-- Facet system equivalence of Proposition 5.8 (`\label{lem:jumpHalfSpaces}`) for all `0 ≤ r`
when `I ≠ ⊥`: `r` is a jumping number iff system `(5.3)` has a nonnegative integer solution for
some `i` with `c i ≠ 0`. -/
lemma isJumpingNumber_iff_exists_facet_eq [Nontrivial K]
    {I : Ideal (MvPolynomial (Fin d) K)} (hI : IsMonomialIdeal I) (hne_bot : I ≠ ⊥)
    {A : Matrix (Fin s) (Fin d) ℕ} {c : Fin s → ℕ} (hpres : IsNonnegMatrixPresentation I A c)
    {r : ℝ} (hr : 0 ≤ r) :
    IsJumpingNumber I r ↔
      ∃ i : Fin s, c i ≠ 0 ∧ ∃ α : Fin d →₀ ℕ,
        (fun j ↦ (A i j : ℝ)) ⬝ᵥ expToReal α = r * (c i : ℝ) ∧
          ∀ j : Fin s, j ≠ i → r * (c j : ℝ) ≤ (fun k ↦ (A j k : ℝ)) ⬝ᵥ expToReal α := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · by_cases htop : I = ⊤
    · subst htop
      simp [c_eq_zero_of_isNonnegMatrixPresentation_top rfl hpres]
    · obtain ⟨i, hci⟩ := exists_pos_entry_of_isNonnegMatrixPresentation_of_ne_top htop hpres
      have hjump0 : IsJumpingNumber I 0 := zero_mem_jumpingNumbers hI hne_bot htop
      have hsol0 : ∃ i : Fin s, c i ≠ 0 ∧ ∃ α : Fin d →₀ ℕ,
          (fun j ↦ (A i j : ℝ)) ⬝ᵥ expToReal α = 0 * (c i : ℝ) ∧
            ∀ j : Fin s, j ≠ i → 0 * (c j : ℝ) ≤ (fun k ↦ (A j k : ℝ)) ⬝ᵥ expToReal α :=
        ⟨i, hci, 0, by simp, fun _ _ ↦ by simp⟩
      exact ⟨fun _ ↦ hsol0, fun _ ↦ hjump0⟩
  · exact isJumpingNumber_iff_exists_facet_eq_of_pos hpres hr_pos

/-- Proposition 5.8 (`\label{lem:jumpHalfSpaces}`, `\label{eq:jumpsystem}`) for all `0 ≤ r`:
for a nonzero monomial ideal `I` with presentation `(A, c)` whose nonzero-RHS facets are nonempty,
being a jumping number, intersecting `r • F_i ∩ ℕ^d`, and solving `(5.3)` are equivalent. -/
theorem isJumpingNumber_tfae [Nontrivial K]
    {I : Ideal (MvPolynomial (Fin d) K)} (hI : IsMonomialIdeal I) (hne_bot : I ≠ ⊥)
    {A : Matrix (Fin s) (Fin d) ℕ} {c : Fin s → ℕ} (hpres : IsNonnegMatrixPresentation I A c)
    (hfacet : ∀ i : Fin s, c i ≠ 0 → (newtonFacet A c i).Nonempty) {r : ℝ} (hr : 0 ≤ r) :
    List.TFAE
      [ IsJumpingNumber I r,
        ∃ i : Fin s, c i ≠ 0 ∧ ∃ α : Fin d →₀ ℕ, expToReal α ∈ r • newtonFacet A c i,
        ∃ i : Fin s, c i ≠ 0 ∧ ∃ α : Fin d →₀ ℕ,
          (fun j ↦ (A i j : ℝ)) ⬝ᵥ expToReal α = r * (c i : ℝ) ∧
            ∀ j : Fin s, j ≠ i → r * (c j : ℝ) ≤ (fun k ↦ (A j k : ℝ)) ⬝ᵥ expToReal α ] := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · by_cases htop : I = ⊤
    · subst htop
      have hc0 : ∀ i : Fin s, c i = 0 := c_eq_zero_of_isNonnegMatrixPresentation_top rfl hpres
      tfae_have 1 → 2 := fun h ↦ by simp at h
      tfae_have 2 → 3 := fun ⟨i, hci, _⟩ ↦ absurd (hc0 i) hci
      tfae_have 3 → 1 := fun ⟨i, hci, _⟩ ↦ absurd (hc0 i) hci
      tfae_finish
    · have hjump0 : IsJumpingNumber I 0 := zero_mem_jumpingNumbers hI hne_bot htop
      obtain ⟨i, hci⟩ := exists_pos_entry_of_isNonnegMatrixPresentation_of_ne_top htop hpres
      have h0_mem : expToReal (0 : Fin d →₀ ℕ) ∈ (0 : ℝ) • newtonFacet A c i := by
        rw [zero_smul_newtonFacet (hfacet i hci), map_zero]
        exact Set.mem_singleton 0
      tfae_have 1 → 2 := fun _ ↦ ⟨i, hci, 0, h0_mem⟩
      tfae_have 2 → 3 := fun _ ↦ ⟨i, hci, 0, by simp, fun _ _ ↦ by simp⟩
      tfae_have 3 → 1 := fun _ ↦ hjump0
      tfae_finish
  · exact isJumpingNumber_tfae_of_pos hpres hr_pos

end HalfSpaceCriterion

end Papers.arxiv_2101_10462

