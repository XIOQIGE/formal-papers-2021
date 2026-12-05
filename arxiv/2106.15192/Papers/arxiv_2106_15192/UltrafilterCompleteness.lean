module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Kadets, Dmytro Seliutin,
   "Completeness in topological vector spaces and filters on N", arXiv:2106.15192,
   https://arxiv.org/abs/2106.15192. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Filter.BoundedUltralimit
public import PaperLib.Order.Filter.RapidUltrafilter
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import Papers.arxiv_2106_15192.BoundedCompleteness
public import Papers.arxiv_2106_15192.CountableCompleteness
public import TauCeti.Analysis.Normed.Lp.Dual

import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Schur
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Ultrafilter Completeness, Martin's Axiom Separation, Weak `ℓ₁`, and `σ(ℓ₁, c(F))`

This module formalizes Section 4.3 (*Completeness and ultrafilters*) and Section 5 (*Concluding
remarks and open questions*) of Vladimir Kadets and Dmytro Seliutin, *"Completeness in topological
vector spaces and filters on $\mathbb{N}$"* (`arXiv:2106.15192v1`), under standard Lean axioms.

It characterizes countable completeness via completeness over all (or all free) ultrafilters on `ℕ`,
proves that every selective ultrafilter (more generally, every ultrafilter that is both a $p$-point
and a $q$-point) is a B-UBP filter over any nontrivially normed field in every Banach space
universe, proves Booth's pseudointersection lemma and the existence of a selective ultrafilter under
Martin's Axiom (`Cardinal.MartinsAxiomFull.{0}`), and deduces that under Martin's Axiom there exist
free ultrafilters `U₁, U₂` on `ℕ` and a Hausdorff locally convex topological vector space `X` (such
as `(Y^*, σ(Y^*, Y))` for any separable infinite-dimensional Banach space `Y`) complete over `U₁`
yet incomplete over `U₂`. It then proves that `(ℓ₁, σ(ℓ₁, ℓ_∞))` is sequentially complete (deduced
from Schur's theorem on `ℓ₁`) yet not boundedly complete over any free ultrafilter on `ℕ`, together
with its weak-star ultralimit interpretation in `(ℓ_∞^*, σ(ℓ_∞^*, ℓ_∞))`. Finally, it constructs
the subspace `c(F) ⊆ ℓ_∞` of bounded `F`-convergent scalar sequences and the weak pairing topology
`(ℓ₁, σ(ℓ₁, E))`, proves that `(ℓ₁, σ(ℓ₁, c(F)))` is never `F`-complete for a free filter `F`, and
proves that for every unbounded modulus function `f`, `(ℓ₁, σ(ℓ₁, c(F_{f\text{-st}})))` is not
sequentially complete.

## Main declarations

* `Papers.arxiv_2106_15192.isCountablyComplete_iff_forall_ultrafilter`,
  `Papers.arxiv_2106_15192.isCountablyComplete_iff_forall_isFree_ultrafilter`,
  `Papers.arxiv_2106_15192.isBoundedlyCountablyComplete_iff_forall_isFree_ultrafilter`:
  ultrafilter characterizations of countable and bounded countable completeness.
* `Papers.arxiv_2106_15192.isBUBPFilter_of_isPPoint_of_isQPoint`,
  `Papers.arxiv_2106_15192.isBUBPFilter_of_isSelective`,
  `Papers.arxiv_2106_15192.exists_infinite_pseudointersection_of_card_lt_continuum`,
  `Papers.arxiv_2106_15192.exists_isSelective_of_martinsAxiomFull`,
  `Papers.arxiv_2106_15192.exists_ultrafilters_weakDual_isCompleteOver_and_not`,
  `Papers.arxiv_2106_15192.exists_tvs_ultrafilters_isCompleteOver_and_not`: the B-UBP property of
  selective ultrafilters, Booth's lemma, selective ultrafilter construction under Martin's Axiom,
  and separation of completeness across free ultrafilters on `ℕ`.
* `Papers.arxiv_2106_15192.isWeaklySeqComplete_lp_one`,
  `Papers.arxiv_2106_15192.isSeqCompleteTVS_weakSpace_lp_one`,
  `Papers.arxiv_2106_15192.not_isBoundedlyCompleteOver_weakSpace_lp_one`,
  `Papers.arxiv_2106_15192.weakSpace_lp_one_isSeqCompleteTVS_and_not_isBoundedlyCompleteOver`,
  `Papers.arxiv_2106_15192.lpOneToStrongDualInfty`,
  `Papers.arxiv_2106_15192.tendsto_weakDual_lp_infty_ultralimit_and_notMem_range`: weak sequential
  completeness of `ℓ₁`, failure of bounded completeness over every free ultrafilter on `ℕ`, and the
  `ℓ_∞^* \setminus ℓ₁` ultralimit functional characterization.
* `Papers.arxiv_2106_15192.zeroAtInftySubmodule`,
  `Papers.arxiv_2106_15192.boundedFilterConvSubmodule`,
  `Papers.arxiv_2106_15192.lpOneInftyPairing`, `Papers.arxiv_2106_15192.lpOneSubspacePairing`,
  `Papers.arxiv_2106_15192.weakSpaceLpOneEquivWeakBilinTop`,
  `Papers.arxiv_2106_15192.not_isBoundedlyCompleteOver_lpOne_boundedFilterConvSubmodule`,
  `Papers.arxiv_2106_15192.not_isCompleteOver_lpOne_boundedFilterConvSubmodule`,
  `Papers.arxiv_2106_15192.not_isBoundedlySeqComplete_lpOne_modulusFilter`,
  `Papers.arxiv_2106_15192.not_isSeqCompleteTVS_lpOne_modulusFilter`: `c₀` and `c(F)` inside
  `ℓ_∞`, the weak topology `(ℓ₁, σ(ℓ₁, E))`, failure of `F`-completeness of `(ℓ₁, σ(ℓ₁, c(F)))` for
  every free filter `F`, and failure of sequential completeness of `(ℓ₁, σ(ℓ₁, c(F_{f\text{-st}})))`
  for every unbounded modulus function `f`.

## Source correspondence

Corresponds to Section 4.3 (`\subsection{Completeness and ultrafilters}`, lines 436–475) and
Section 5 (`\section{Concluding remarks and open questions}`, lines 477–521) of
`main.tex` (`arXiv:2106.15192v1`):
* `\label{rem-all-ultraf}` (lines 439–441): `isCountablyComplete_iff_forall_ultrafilter`,
  `isCountablyComplete_iff_forall_isFree_ultrafilter`,
  `isBoundedlyCountablyComplete_iff_forall_isFree_ultrafilter`.
* `\label{thm-bcompl-Fcoml}` (lines 445–453): `isBUBPFilter_of_isPPoint_of_isQPoint`,
  `isBUBPFilter_of_isSelective`, `exists_infinite_pseudointersection_of_card_lt_continuum`,
  `exists_isSelective_of_martinsAxiomFull`, `exists_ultrafilters_weakDual_isCompleteOver_and_not`,
  `exists_tvs_ultrafilters_isCompleteOver_and_not`.
* `\label{thm-seq-comp-notultrcomp}` and following remark (lines 455–474):
  `isWeaklySeqComplete_lp_one`, `isSeqCompleteTVS_weakSpace_lp_one`,
  `not_isBoundedlyCompleteOver_weakSpace_lp_one`,
  `weakSpace_lp_one_isSeqCompleteTVS_and_not_isBoundedlyCompleteOver`,
  `weakSpaceLpOneEquivWeakBilinTop`, `lpOneToStrongDualInfty`,
  `tendsto_weakDual_lp_infty_ultralimit_and_notMem_range`.
* Section 5 construction and `\label{thm-statist-to-prob2}` (lines 488–510):
  `zeroAtInftySubmodule`, `boundedFilterConvSubmodule`, `lpOneSubspacePairing`,
  `not_isCompleteOver_lpOne_boundedFilterConvSubmodule`,
  `not_isSeqCompleteTVS_lpOne_modulusFilter`.

## Formalization Notes

None.
-/

public section

open scoped Cardinal ENNReal NNReal Pointwise Topology Uniformity

namespace Papers.arxiv_2106_15192

/-! ### Section 4.3: Countable completeness via ultrafilters on `ℕ` -/

/-- A topological additive group `X` is countably complete if and only if `X` is complete over
every ultrafilter on `ℕ`. -/
theorem isCountablyComplete_iff_forall_ultrafilter {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] :
    IsCountablyComplete X ↔ ∀ U : Ultrafilter ℕ, IsCompleteOver (U : Filter ℕ) X :=
  ⟨fun h U ↦ h U, isCountablyComplete_of_forall_ultrafilter⟩

/-- A topological additive group `X` is countably complete if and only if `X` is complete over
every free ultrafilter on `ℕ`. -/
theorem isCountablyComplete_iff_forall_isFree_ultrafilter {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] :
    IsCountablyComplete X ↔
      ∀ U : Ultrafilter ℕ, U.IsFree → IsCompleteOver (U : Filter ℕ) X := by
  refine ⟨fun h U _ ↦ h U, fun h ↦ isCountablyComplete_iff_forall_isFree.mpr fun F hF ↦ ?_⟩
  have : F.NeBot := hF.neBot
  obtain ⟨U, hUF⟩ := Ultrafilter.exists_le F
  exact (h U (hUF.trans hF.2)).of_le hUF

/-- A topological additive group `X` with `𝕜`-scalar action is boundedly countably complete if and
only if `X` is boundedly complete over every free ultrafilter on `ℕ`. -/
theorem isBoundedlyCountablyComplete_iff_forall_isFree_ultrafilter {𝕜 X : Type*} [SeminormedRing 𝕜]
    [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [SMul 𝕜 X] :
    IsBoundedlyCountablyComplete 𝕜 X ↔
      ∀ U : Ultrafilter ℕ, U.IsFree → IsBoundedlyCompleteOver 𝕜 (U : Filter ℕ) X := by
  refine ⟨fun h U _ ↦ h U,
    fun h ↦ isBoundedlyCountablyComplete_iff_forall_isFree.mpr fun F hF ↦ ?_⟩
  have : F.NeBot := hF.neBot
  obtain ⟨U, hUF⟩ := Ultrafilter.exists_le F
  exact (h U (hUF.trans hF.2)).of_le hUF

/-! ### Selective ultrafilters are B-UBP filters -/

/-- Any strictly increasing sequence `p : ℕ → ℕ` with `p 0 = 0` determines a partition
`m ↦ Set.Ico (p m) (p (m + 1))` of `ℕ` into finite intervals. -/
private lemma isFiniteNatPartition_Ico_of_strictMono {p : ℕ → ℕ} (hp0 : p 0 = 0)
    (hp : StrictMono p) :
    Filter.IsFiniteNatPartition (fun m : ℕ ↦ Set.Ico (p m) (p (m + 1))) := by
  classical
  refine ⟨fun m ↦ Set.finite_Ico _ _, fun m₁ m₂ hne ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_,
    Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ?_⟩
  · rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · exact not_lt_of_ge ((hp.monotone (Nat.succ_le_of_lt hlt)).trans hx₂.1) hx₁.2
    · exact hne rfl
    · exact not_lt_of_ge ((hp.monotone (Nat.succ_le_of_lt hgt)).trans hx₁.1) hx₂.2
  · have hex : ∃ k : ℕ, x < p k := ⟨x + 1, (Nat.lt_succ_self x).trans_le (hp.id_le (x + 1))⟩
    let k := Nat.find hex
    have hk_spec : x < p k := Nat.find_spec hex
    have hk_ne : k ≠ 0 := fun hk0 ↦ by simp [hk0, hp0] at hk_spec
    refine ⟨k - 1, ?_, by simpa only [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk_ne)]
      using hk_spec⟩
    exact not_lt.mp (Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hk_ne) zero_lt_one))

/-- Triangle-inequality dichotomy at a gliding-hump step: for any vectors `P, z` in a normed
additive group, either `‖z‖ ≤ 2 * ‖P‖` or `‖z‖ ≤ 2 * ‖P + z‖`. -/
private lemma norm_le_two_mul_or_add {E : Type*} [SeminormedAddCommGroup E] (P z : E) :
    (‖P + z‖ ≤ ‖P‖ → (1 / 2 : ℝ) * ‖z‖ ≤ ‖P‖) ∧
      (¬ ‖P + z‖ ≤ ‖P‖ → (1 / 2 : ℝ) * ‖z‖ ≤ ‖P + z‖) := by
  have htri : ‖z‖ ≤ ‖P + z‖ + ‖P‖ := by
    simpa only [add_sub_cancel_left] using norm_sub_le (P + z) P
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

section SelectiveBUBP

universe u v

/-- Every ultrafilter `U` on `ℕ` that is both a $p$-point and a $q$-point is a B-UBP filter over
any nontrivially normed field `𝕜` in every Banach space universe `v`. -/
theorem isBUBPFilter_of_isPPoint_of_isQPoint (𝕜 : Type u) [NontriviallyNormedField 𝕜]
    {U : Ultrafilter ℕ} (hP : U.IsPPoint) (hQ : U.IsQPoint) :
    IsBUBPFilter.{u, v} 𝕜 (U : Filter ℕ) := by
  have hUfree : (U : Filter ℕ).IsFree := ⟨U.neBot, hP.le_cofinite⟩
  refine ⟨hUfree, fun X _ _ _ xStar hpt ↦ ?_⟩
  by_contra hnot_bdd
  have hB_mem : ∀ m : ℕ, {n : ℕ | ((m + 1 : ℕ) : ℝ) ≤ ‖xStar n‖} ∈ U := fun m ↦ by
    have hnot : {n : ℕ | ‖xStar n‖ < ((m + 1 : ℕ) : ℝ)} ∉ (U : Filter ℕ) := fun hm ↦
      hnot_bdd ⟨((m + 1 : ℕ) : ℝ), Nat.cast_pos.mpr (Nat.succ_pos m), hm⟩
    have hcompl : {n : ℕ | ((m + 1 : ℕ) : ℝ) ≤ ‖xStar n‖} =
        {n : ℕ | ‖xStar n‖ < ((m + 1 : ℕ) : ℝ)}ᶜ := by ext n; simp [not_lt]
    exact hcompl ▸ U.compl_mem_iff_notMem.mpr hnot
  obtain ⟨A₀, hA₀U, hA₀_fin⟩ :=
    (Ultrafilter.isPPoint_iff_pseudointersection.mp hP).2 _ hB_mem
  let A₁ : Set ℕ := A₀ ∩ {n : ℕ | (1 : ℝ) ≤ ‖xStar n‖}
  have hA₁U : A₁ ∈ U := Filter.inter_mem hA₀U (by simpa using hB_mem 0)
  have hA₁_one : ∀ {n : ℕ}, n ∈ A₁ → (1 : ℝ) ≤ ‖xStar n‖ := fun hn ↦ hn.2
  have hA₁_fin : ∀ M : ℝ, {n : ℕ | n ∈ A₁ ∧ ‖xStar n‖ < M}.Finite := fun M ↦ by
    obtain ⟨m, hm⟩ := exists_nat_ge M
    refine (hA₀_fin m).subset fun n ⟨⟨hnA₀, _⟩, hlt⟩ ↦ ⟨hnA₀, ?_⟩
    rw [Set.mem_ofPred_eq, not_le]
    exact lt_of_lt_of_le hlt (hm.trans (by exact_mod_cast Nat.le_succ m))
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
  let R : ℝ := ‖c‖
  have hR_gt_one : 1 < R := hc
  have hR_pos : 0 < R := zero_lt_one.trans hR_gt_one
  classical
  let μ (N : ℕ) : ℝ := 1 + ∑ j ∈ Finset.range (N + 1), ‖xStar j‖
  have hμ_ge_one : ∀ N : ℕ, 1 ≤ μ N := fun N ↦
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hμ_bound : ∀ {N j : ℕ}, j ≤ N → ‖xStar j‖ ≤ μ N := fun {N j} hj ↦ by
    have hmem : j ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    have hsum := Finset.single_le_sum (fun i _ ↦ norm_nonneg (xStar i)) hmem
    linarith [hsum]
  let T (m N : ℕ) : ℝ := (R * (2 : ℝ) ^ (m + 3) * μ N) ^ 2
  let nextP (m prev : ℕ) : ℕ :=
    max (prev + 1) (((hA₁_fin (T m prev)).toFinset.sup id) + 1)
  let p : ℕ → ℕ := fun m ↦ Nat.rec 0 nextP m
  have hp0 : p 0 = 0 := rfl
  have hp_succ : ∀ m : ℕ, p (m + 1) = nextP m (p m) := fun _ ↦ rfl
  have hp_strict : StrictMono p := strictMono_nat_of_lt_succ fun m ↦ by
    rw [hp_succ]; exact Nat.lt_of_succ_le (le_max_left _ _)
  have hp_large : ∀ {m n : ℕ}, n ∈ A₁ → p (m + 1) ≤ n →
      R * (2 : ℝ) ^ (m + 3) * μ (p m) ≤ Real.sqrt ‖xStar n‖ := by
    intro m n hnA₁ hpn
    have hnot_lt : ¬ ‖xStar n‖ < T m (p m) := by
      intro hlt
      have hmem : n ∈ (hA₁_fin (T m (p m))).toFinset :=
        (hA₁_fin (T m (p m))).mem_toFinset.mpr ⟨hnA₁, hlt⟩
      have hle_sup : n ≤ (hA₁_fin (T m (p m))).toFinset.sup id := Finset.le_sup (f := id) hmem
      have hp_le : (hA₁_fin (T m (p m))).toFinset.sup id + 1 ≤ p (m + 1) := by
        rw [hp_succ]; exact le_max_right _ _
      omega
    have hpos_lhs : 0 ≤ R * (2 : ℝ) ^ (m + 3) * μ (p m) :=
      mul_nonneg (mul_nonneg hR_pos.le (by positivity)) (zero_le_one.trans (hμ_ge_one (p m)))
    exact Real.le_sqrt_of_sq_le (not_lt.mp hnot_lt)
  let I : ℕ → Set ℕ := fun m ↦ Set.Ico (p m) (p (m + 1))
  have hI_part : Filter.IsFiniteNatPartition I :=
    isFiniteNatPartition_Ico_of_strictMono hp0 hp_strict
  obtain ⟨S, hSU, hS_sel⟩ :=
    (Ultrafilter.isQPoint_iff_forall_finite_partition_selector.mp hQ).2 I hI_part
  have hpar_union : (⋃ m : ℕ, I (2 * m)) ∪ (⋃ m : ℕ, I (2 * m + 1)) = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hI_part.2.2 ▸ Set.mem_univ x)
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · exact Or.inl ⟨m, hk⟩
    · exact Or.inr ⟨m, hk⟩
  have hpar_exists : ∃ b : ℕ, b < 2 ∧ (⋃ m : ℕ, I (2 * m + b)) ∈ U := by
    rcases U.mem_or_compl_mem (⋃ m : ℕ, I (2 * m)) with h0 | h1
    · exact ⟨0, by omega, by simpa using h0⟩
    · refine ⟨1, by omega, Filter.mem_of_superset h1 fun x hx ↦ ?_⟩
      have huniv : x ∈ (⋃ m : ℕ, I (2 * m)) ∪ (⋃ m : ℕ, I (2 * m + 1)) :=
        hpar_union.symm ▸ Set.mem_univ x
      exact huniv.resolve_left hx
  obtain ⟨b, hb_lt, hEbU⟩ := hpar_exists
  let Z : Set ℕ := S ∩ A₁ ∩ (⋃ m : ℕ, I (2 * m + b))
  have hZU : Z ∈ U := Filter.inter_mem (Filter.inter_mem hSU hA₁U) hEbU
  have hZ_inf : Z.Infinite := by
    intro hZ_fin
    have hZcU : Zᶜ ∈ U := hUfree.2 (Filter.mem_cofinite.mpr (by simpa using hZ_fin))
    have hemp : (∅ : Set ℕ) ∈ U := by
      simpa [Set.inter_compl_self] using Filter.inter_mem hZU hZcU
    exact U.empty_notMem hemp
  let r : ℕ → ℕ := Nat.nth (· ∈ Z)
  have hr_strict : StrictMono r := Nat.nth_strictMono hZ_inf
  have hr_mem : ∀ k : ℕ, r k ∈ Z := Nat.nth_mem_of_infinite hZ_inf
  have hr_range : Set.range r = Z := Nat.range_nth_of_infinite hZ_inf
  choose m hm using fun k : ℕ ↦ Set.mem_iUnion.mp (hr_mem k).2
  have hm_strict : StrictMono m := strictMono_nat_of_lt_succ fun k ↦ by
    by_contra! hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hidx : 2 * m (k + 1) + b + 1 ≤ 2 * m k + b := by omega
      have hlt_p : r (k + 1) < p (2 * m (k + 1) + b + 1) := (hm (k + 1)).2
      have hp_le : p (2 * m (k + 1) + b + 1) ≤ p (2 * m k + b) := hp_strict.monotone hidx
      have hle_rk : p (2 * m k + b) ≤ r k := (hm k).1
      exact not_lt_of_ge (hp_le.trans hle_rk) ((hr_strict (Nat.lt_succ_self k)).trans hlt_p)
    · have hcard := hS_sel (2 * m k + b)
      have hfin_I : (S ∩ I (2 * m k + b)).Finite :=
        (hI_part.1 _).subset Set.inter_subset_right
      have heq_r : r k = r (k + 1) := (Set.ncard_le_one_iff hfin_I).mp hcard
        ⟨(hr_mem k).1.1, hm k⟩ ⟨(hr_mem (k + 1)).1.1, heq ▸ hm (k + 1)⟩
      exact (hr_strict (Nat.lt_succ_self k)).ne heq_r
  have hsqrt_ge : ∀ k : ℕ, 1 ≤ k →
      R * (2 : ℝ) ^ (k + 3) ≤ Real.sqrt ‖xStar (r k)‖ := by
    intro k hk1
    have hmk : k ≤ m k := hm_strict.id_le k
    let L : ℕ := 2 * m k + b - 1
    have hL_succ : L + 1 = 2 * m k + b := by omega
    have hkl : k + 3 ≤ L + 3 := by omega
    have hrk_p : p (L + 1) ≤ r k := hL_succ.symm ▸ (hm k).1
    have hbig := hp_large (hr_mem k).1.2 hrk_p
    have hpow : (2 : ℝ) ^ (k + 3) ≤ (2 : ℝ) ^ (L + 3) :=
      pow_le_pow_right₀ (by norm_num) hkl
    calc R * (2 : ℝ) ^ (k + 3)
        ≤ R * (2 : ℝ) ^ (L + 3) := mul_le_mul_of_nonneg_left hpow hR_pos.le
      _ ≤ R * (2 : ℝ) ^ (L + 3) * μ (p L) :=
          le_mul_of_one_le_right (by positivity) (hμ_ge_one (p L))
      _ ≤ Real.sqrt ‖xStar (r k)‖ := hbig
  have hsqrt_gap : ∀ {k j : ℕ}, k < j →
      R * (2 : ℝ) ^ (j + 3) * ‖xStar (r k)‖ ≤ Real.sqrt ‖xStar (r j)‖ := by
    intro k j hkj
    have hmkj : m k < m j := hm_strict hkj
    have hmj1 : 1 ≤ m j := Nat.one_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hmkj)
    let L : ℕ := 2 * m j + b - 1
    have hL_succ : L + 1 = 2 * m j + b := by omega
    have hidx_le : 2 * m k + b + 1 ≤ L := by omega
    have hrk_le : r k ≤ p L :=
      (Nat.le_of_lt (hm k).2).trans (hp_strict.monotone hidx_le)
    have hnorm_le : ‖xStar (r k)‖ ≤ μ (p L) := hμ_bound hrk_le
    have hrj_p : p (L + 1) ≤ r j := hL_succ.symm ▸ (hm j).1
    have hbig := hp_large (hr_mem j).1.2 hrj_p
    have hmj : j ≤ m j := hm_strict.id_le j
    have hjl : j + 3 ≤ L + 3 := by omega
    have hpow : (2 : ℝ) ^ (j + 3) ≤ (2 : ℝ) ^ (L + 3) :=
      pow_le_pow_right₀ (by norm_num) hjl
    calc R * (2 : ℝ) ^ (j + 3) * ‖xStar (r k)‖
        ≤ R * (2 : ℝ) ^ (L + 3) * μ (p L) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow hR_pos.le) hnorm_le
            (norm_nonneg _) (by positivity)
      _ ≤ Real.sqrt ‖xStar (r j)‖ := hbig
  have hv_exists : ∀ k : ℕ, ∃ v : X,
      ‖v‖ ≤ R / Real.sqrt ‖xStar (r k)‖ ∧
        (1 / 2 : ℝ) * Real.sqrt ‖xStar (r k)‖ ≤ ‖xStar (r k) v‖ := by
    intro k
    have hnorm1 : (1 : ℝ) ≤ ‖xStar (r k)‖ := hA₁_one (hr_mem k).1.2
    have hnorm_pos : 0 < ‖xStar (r k)‖ := zero_lt_one.trans_le hnorm1
    have hsqrt_pos : 0 < Real.sqrt ‖xStar (r k)‖ := Real.sqrt_pos.mpr hnorm_pos
    obtain ⟨w, hw⟩ := (xStar (r k)).exists_mul_lt_of_lt_opNorm (r := (1 / 2 : ℝ) * ‖xStar (r k)‖)
      (by positivity) (by linarith)
    have hw_ne : w ≠ 0 := fun hw0 ↦ by simp [hw0] at hw
    have hε_pos : 0 < R / Real.sqrt ‖xStar (r k)‖ := div_pos hR_pos hsqrt_pos
    obtain ⟨d, hd_ne, hd_lt, hd_ge, -⟩ := rescale_to_shell hc hε_pos hw_ne
    refine ⟨d • w, hd_lt.le, ?_⟩
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
    have hge' : 1 / Real.sqrt ‖xStar (r k)‖ ≤ ‖d • w‖ := by
      have h1 : R / Real.sqrt ‖xStar (r k)‖ / ‖c‖ = 1 / Real.sqrt ‖xStar (r k)‖ := by
        dsimp only [R]
        field_simp [hR_pos.ne', hsqrt_pos.ne']
      exact h1 ▸ hd_ge
    have hmul : (1 / 2 : ℝ) * ‖xStar (r k)‖ * ‖d • w‖ < ‖xStar (r k) (d • w)‖ := by
      rw [map_smul, norm_smul, norm_smul]
      calc (1 / 2 : ℝ) * ‖xStar (r k)‖ * (‖d‖ * ‖w‖)
          = ‖d‖ * ((1 / 2 : ℝ) * ‖xStar (r k)‖ * ‖w‖) := by ring
        _ < ‖d‖ * ‖xStar (r k) w‖ := mul_lt_mul_of_pos_left hw hd_pos
    have hsq : ‖xStar (r k)‖ * (1 / Real.sqrt ‖xStar (r k)‖) = Real.sqrt ‖xStar (r k)‖ := by
      rw [mul_one_div, Real.div_sqrt]
    calc (1 / 2 : ℝ) * Real.sqrt ‖xStar (r k)‖
        = (1 / 2 : ℝ) * (‖xStar (r k)‖ * (1 / Real.sqrt ‖xStar (r k)‖)) := by rw [hsq]
      _ ≤ (1 / 2 : ℝ) * ‖xStar (r k)‖ * ‖d • w‖ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hge' hnorm_pos.le) (by norm_num)
      _ ≤ ‖xStar (r k) (d • w)‖ := hmul.le
  choose v hv_norm hv_eval using hv_exists
  let S_seq : ℕ → X := fun k ↦ Nat.rec 0
    (fun j Sj ↦ if ‖xStar (r j) (Sj + v j)‖ ≤ ‖xStar (r j) Sj‖ then Sj else Sj + v j) k
  let y : ℕ → X := fun k ↦ S_seq (k + 1) - S_seq k
  have hy_norm : ∀ k : ℕ, ‖y k‖ ≤ R / Real.sqrt ‖xStar (r k)‖ := by
    intro k
    dsimp only [y, S_seq]
    split_ifs
    · simp [sub_self, div_nonneg hR_pos.le (Real.sqrt_nonneg _)]
    · simpa only [add_sub_cancel_left] using hv_norm k
  have hy_geom : ∀ k : ℕ, 1 ≤ k → ‖y k‖ ≤ (1 / 2 : ℝ) ^ (k + 3) := by
    intro k hk1
    have hge := hsqrt_ge k hk1
    have hpos : 0 < R * (2 : ℝ) ^ (k + 3) := by positivity
    calc ‖y k‖ ≤ R / Real.sqrt ‖xStar (r k)‖ := hy_norm k
      _ ≤ R / (R * (2 : ℝ) ^ (k + 3)) := div_le_div_of_nonneg_left hR_pos.le hpos hge
      _ = ((2 : ℝ) ^ (k + 3))⁻¹ := by rw [div_mul_eq_div_div, div_self hR_pos.ne', one_div]
      _ = (1 / 2 : ℝ) ^ (k + 3) := by rw [one_div, inv_pow]
  have hy_summable_norm : Summable (fun k : ℕ ↦ ‖y k‖) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun m ↦ norm_nonneg _)
      (fun m ↦ hy_geom (m + 1) (Nat.le_add_left 1 m)) ?_
    simpa only [show ∀ m : ℕ, m + 1 + 3 = m + 4 by omega, pow_add] using
      (summable_geometric_two.mul_right ((1 / 2 : ℝ) ^ 4))
  have hy_summable : Summable y := hy_summable_norm.of_norm
  have hS_sum : ∀ n : ℕ, ∑ j ∈ Finset.range n, y j = S_seq n := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih => rw [Finset.sum_range_succ, ih, add_sub_cancel]
  have hS_large : ∀ k : ℕ, (1 / 4 : ℝ) * Real.sqrt ‖xStar (r k)‖ ≤
      ‖xStar (r k) (S_seq (k + 1))‖ := by
    intro k
    have hstep := norm_le_two_mul_or_add (xStar (r k) (S_seq k)) (xStar (r k) (v k))
    have hmap : xStar (r k) (S_seq k + v k) = xStar (r k) (S_seq k) + xStar (r k) (v k) :=
      map_add (xStar (r k)) (S_seq k) (v k)
    have hhalf : (1 / 2 : ℝ) * ‖xStar (r k) (v k)‖ ≤ ‖xStar (r k) (S_seq (k + 1))‖ := by
      dsimp only [S_seq]
      split_ifs with hcond
      · exact hstep.1 (hmap ▸ hcond)
      · rw [hmap]; exact hstep.2 (hmap ▸ hcond)
    calc (1 / 4 : ℝ) * Real.sqrt ‖xStar (r k)‖
        = (1 / 2 : ℝ) * ((1 / 2 : ℝ) * Real.sqrt ‖xStar (r k)‖) := by ring
      _ ≤ (1 / 2 : ℝ) * ‖xStar (r k) (v k)‖ :=
          mul_le_mul_of_nonneg_left (hv_eval k) (by norm_num)
      _ ≤ ‖xStar (r k) (S_seq (k + 1))‖ := hhalf
  let x : X := ∑' j : ℕ, y j
  have hx_tail : ∀ k : ℕ, ‖∑' d : ℕ, xStar (r k) (y (d + (k + 1)))‖ ≤ 1 := by
    intro k
    have hshift : Summable (fun d : ℕ ↦ y (d + (k + 1))) :=
      (summable_nat_add_iff (k + 1)).mpr hy_summable
    have hterm : ∀ d : ℕ, ‖xStar (r k) (y (d + (k + 1)))‖ ≤ (1 / 2 : ℝ) ^ (d + 3) := by
      intro d
      let j := d + (k + 1)
      have hkj : k < j := by omega
      have hgap := hsqrt_gap hkj
      have hsqrt_j_pos : 0 < Real.sqrt ‖xStar (r j)‖ :=
        Real.sqrt_pos.mpr (zero_lt_one.trans_le (hA₁_one (hr_mem j).1.2))
      have hd_le_j : (2 : ℝ) ^ (d + 3) ≤ (2 : ℝ) ^ (j + 3) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hprod_le : R * ‖xStar (r k)‖ * (2 : ℝ) ^ (d + 3) ≤ Real.sqrt ‖xStar (r j)‖ := by
        calc R * ‖xStar (r k)‖ * (2 : ℝ) ^ (d + 3)
            ≤ R * ‖xStar (r k)‖ * (2 : ℝ) ^ (j + 3) :=
              mul_le_mul_of_nonneg_left hd_le_j (mul_nonneg hR_pos.le (norm_nonneg _))
          _ = R * (2 : ℝ) ^ (j + 3) * ‖xStar (r k)‖ := by ring
          _ ≤ Real.sqrt ‖xStar (r j)‖ := hgap
      have hdiv_le : R * ‖xStar (r k)‖ / Real.sqrt ‖xStar (r j)‖ ≤ (1 / 2 : ℝ) ^ (d + 3) := by
        rw [div_le_iff₀ hsqrt_j_pos, one_div, inv_pow]
        calc R * ‖xStar (r k)‖ =
              (R * ‖xStar (r k)‖ * (2 : ℝ) ^ (d + 3)) * ((2 : ℝ) ^ (d + 3))⁻¹ := by
                rw [mul_inv_cancel_right₀ (by positivity)]
          _ ≤ Real.sqrt ‖xStar (r j)‖ * ((2 : ℝ) ^ (d + 3))⁻¹ :=
              mul_le_mul_of_nonneg_right hprod_le (by positivity)
          _ = ((2 : ℝ) ^ (d + 3))⁻¹ * Real.sqrt ‖xStar (r j)‖ := mul_comm _ _
      calc ‖xStar (r k) (y j)‖
          ≤ ‖xStar (r k)‖ * ‖y j‖ := (xStar (r k)).le_opNorm (y j)
        _ ≤ ‖xStar (r k)‖ * (R / Real.sqrt ‖xStar (r j)‖) :=
            mul_le_mul_of_nonneg_left (hy_norm j) (norm_nonneg _)
        _ = R * ‖xStar (r k)‖ / Real.sqrt ‖xStar (r j)‖ := by ring
        _ ≤ (1 / 2 : ℝ) ^ (d + 3) := hdiv_le
    have hgeom_sum : Summable (fun d : ℕ ↦ (1 / 2 : ℝ) ^ (d + 3)) := by
      simpa only [pow_add] using summable_geometric_two.mul_right ((1 / 2 : ℝ) ^ 3)
    have hnorm_sum : Summable (fun d : ℕ ↦ ‖xStar (r k) (y (d + (k + 1)))‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hgeom_sum
    calc ‖∑' d : ℕ, xStar (r k) (y (d + (k + 1)))‖
        ≤ ∑' d : ℕ, ‖xStar (r k) (y (d + (k + 1)))‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' d : ℕ, (1 / 2 : ℝ) ^ (d + 3) := hnorm_sum.tsum_le_tsum hterm hgeom_sum
      _ = ∑' d : ℕ, (1 / 2 : ℝ) ^ d * (1 / 8 : ℝ) := by
          refine tsum_congr fun d ↦ ?_; rw [pow_add]; norm_num
      _ = (∑' d : ℕ, (1 / 2 : ℝ) ^ d) * (1 / 8 : ℝ) := tsum_mul_right
      _ = 2 * (1 / 8 : ℝ) := by rw [tsum_geometric_two]
      _ ≤ 1 := by norm_num
  have hx_growth : ∀ k : ℕ, (k : ℝ) ≤ ‖xStar (r k) x‖ := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hsplit_x : x = S_seq (k + 1) + ∑' d : ℕ, y (d + (k + 1)) := by
        rw [← hS_sum (k + 1)]
        exact (hy_summable.sum_add_tsum_nat_add (k + 1)).symm
      have hshift : Summable (fun d : ℕ ↦ y (d + (k + 1))) :=
        (summable_nat_add_iff (k + 1)).mpr hy_summable
      have hmap_tail : xStar (r k) (∑' d : ℕ, y (d + (k + 1))) =
          ∑' d : ℕ, xStar (r k) (y (d + (k + 1))) :=
        hshift.map_tsum (xStar (r k)) (xStar (r k)).continuous
      have hfx : xStar (r k) x =
          xStar (r k) (S_seq (k + 1)) + ∑' d : ℕ, xStar (r k) (y (d + (k + 1))) := by
        rw [hsplit_x, map_add, hmap_tail]
      have hrev : ‖xStar (r k) (S_seq (k + 1))‖ -
          ‖∑' d : ℕ, xStar (r k) (y (d + (k + 1)))‖ ≤ ‖xStar (r k) x‖ := by
        have heq_sub : xStar (r k) (S_seq (k + 1)) =
            xStar (r k) x - ∑' d : ℕ, xStar (r k) (y (d + (k + 1))) :=
          eq_sub_of_add_eq hfx.symm
        have htri := norm_sub_le (xStar (r k) x) (∑' d : ℕ, xStar (r k) (y (d + (k + 1))))
        rw [← heq_sub] at htri
        exact sub_le_iff_le_add.mpr htri
      have hsqrt_pow : (2 : ℝ) ^ (k + 3) ≤ Real.sqrt ‖xStar (r k)‖ := by
        calc (2 : ℝ) ^ (k + 3) = 1 * (2 : ℝ) ^ (k + 3) := (one_mul _).symm
          _ ≤ R * (2 : ℝ) ^ (k + 3) := mul_le_mul_of_nonneg_right hR_gt_one.le (by positivity)
          _ ≤ Real.sqrt ‖xStar (r k)‖ := hsqrt_ge k hk1
      have hk_pow : (k : ℝ) + 1 ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (k + 3) := by
        have hnat : k + 1 ≤ 2 ^ (k + 1) := (Nat.lt_two_pow_self (n := k + 1)).le
        have hcast : (k : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast hnat
        have hquarter : (1 / 4 : ℝ) * (2 : ℝ) ^ (k + 3) = (2 : ℝ) ^ (k + 1) := by
          rw [show k + 3 = (k + 1) + 2 by omega, pow_add]; ring
        linarith
      linarith [hS_large k, hx_tail k,
        mul_le_mul_of_nonneg_left hsqrt_pow (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  obtain ⟨C, _, hCU⟩ := hpt x
  obtain ⟨N, hCN⟩ := exists_nat_gt C
  have hZW_mem : Z ∩ {n : ℕ | ‖xStar n x‖ < C} ∈ U := Filter.inter_mem hZU hCU
  have hZW_fin : (Z ∩ {n : ℕ | ‖xStar n x‖ < C}).Finite := by
    refine ((Finset.range N).finite_toSet.image r).subset ?_
    rintro n ⟨hnZ, hnC⟩
    obtain ⟨k, rfl⟩ := hr_range ▸ hnZ
    rw [Set.mem_ofPred_eq] at hnC
    have hkC : (k : ℝ) < (N : ℝ) := (hx_growth k).trans_lt (hnC.trans hCN)
    exact ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.cast_lt.mp hkC)), rfl⟩
  exact (Ultrafilter.isFree_iff_notMem_of_finite U).mp hP.isFree _ hZW_fin hZW_mem

/-- Every selective ultrafilter `U` on `ℕ` is a B-UBP filter over any nontrivially normed field `𝕜`
in every Banach space universe `v`. -/
theorem isBUBPFilter_of_isSelective (𝕜 : Type u) [NontriviallyNormedField 𝕜] {U : Ultrafilter ℕ}
    (hU : U.IsSelective) :
    IsBUBPFilter.{u, v} 𝕜 (U : Filter ℕ) :=
  isBUBPFilter_of_isPPoint_of_isQPoint 𝕜 hU.isPPoint hU.isQPoint

/-- Every selective ultrafilter `U` on `ℕ` renders every Banach weak-star dual `WeakDual 𝕜 Y`
(`𝕜 = ℝ` or `ℂ`) complete over `U`. -/
theorem isCompleteOver_weakDual_of_isSelective {𝕜 : Type u} {Y : Type v} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y] {U : Ultrafilter ℕ}
    (hU : U.IsSelective) :
    IsCompleteOver (U : Filter ℕ) (WeakDual 𝕜 Y) :=
  isCompleteOver_weakDual_of_isBUBPFilter (isBUBPFilter_of_isSelective 𝕜 hU)

end SelectiveBUBP

/-! ### Booth's lemma, selective ultrafilters under Martin's Axiom, and ultrafilter separation -/

/-- Mathias–Booth forcing poset for constructing an infinite pseudointersection of an indexed family
`A : ι → Set ℕ` with the strong finite intersection property: each condition commits a finite stem
`stem : Finset ℕ` and a finite constraint set `constraints : Finset ι`. -/
private structure BoothPoset {ι : Type} (A : ι → Set ℕ) : Type where
  stem : Finset ℕ
  constraints : Finset ι

private instance instPreorderBoothPoset {ι : Type} (A : ι → Set ℕ) : Preorder (BoothPoset A) where
  le q p := p.stem ⊆ q.stem ∧ p.constraints ⊆ q.constraints ∧
    ∀ x ∈ q.stem, x ∉ p.stem → ∀ i ∈ p.constraints, x ∈ A i
  le_refl p := ⟨Finset.Subset.refl _, Finset.Subset.refl _, fun _ hx hnx _ _ ↦ (hnx hx).elim⟩
  le_trans r q p hrq hqp :=
    ⟨hqp.1.trans hrq.1, hqp.2.1.trans hrq.2.1, fun x hxr hxp i hip ↦ by
      by_cases hxq : x ∈ q.stem
      · exact hqp.2.2 x hxq hxp i hip
      · exact hrq.2.2 x hxr hxq i (hqp.2.1 hip)⟩

private instance instNonemptyBoothPoset {ι : Type} (A : ι → Set ℕ) : Nonempty (BoothPoset A) :=
  ⟨⟨∅, ∅⟩⟩

/-- Every `BoothPoset A` is σ-centered (hence satisfies `Order.HasCountableChainCondition`), since
any two conditions sharing the same finite stem in `Finset ℕ` have a common lower bound. -/
private lemma hasCountableChainCondition_boothPoset {ι : Type} (A : ι → Set ℕ) :
    Order.HasCountableChainCondition (BoothPoset A) where
  countable_of_isForcingAntichain U hU := by
    classical
    rw [Order.isForcingAntichain_iff] at hU
    let stemMap : U → Finset ℕ := fun p ↦ p.1.stem
    have hinj : Function.Injective stemMap := by
      intro p q heq
      change p.1.stem = q.1.stem at heq
      by_contra hne
      have hpq : p.1 ≠ q.1 := fun hval ↦ hne (Subtype.ext hval)
      have hinc := hU p.2 q.2 hpq
      rw [Order.incompatible_iff, Order.compatible_iff] at hinc
      refine hinc ⟨⟨p.1.stem, p.1.constraints ∪ q.1.constraints⟩, ?_, ?_⟩
      · exact ⟨Finset.Subset.refl _, Finset.subset_union_left,
          fun _ hx hnx _ _ ↦ (hnx hx).elim⟩
      · exact ⟨heq.symm.subset, Finset.subset_union_right,
          fun _ hx hnx _ _ ↦ (hnx (heq ▸ hx)).elim⟩
    exact Set.countable_coe_iff.mp hinj.countable

/-- **Booth's Lemma**: under Martin's Axiom (`Cardinal.MartinsAxiomFull.{0}`), every family
`A : ι → Set ℕ` indexed by `#ι < 𝔠` whose finite intersections are infinite admits an infinite
pseudointersection `X ⊆ ℕ` (`∀ i : ι, (X \ A i).Finite`). -/
theorem exists_infinite_pseudointersection_of_card_lt_continuum
    (hma : Cardinal.MartinsAxiomFull.{0}) {ι : Type} (hι : #ι < Cardinal.continuum)
    (A : ι → Set ℕ) (hfin_inter : ∀ s : Finset ι, (⋂ i ∈ s, A i).Infinite) :
    ∃ X : Set ℕ, X.Infinite ∧ ∀ i : ι, (X \ A i).Finite := by
  classical
  let D : ι ⊕ ℕ → Set (BoothPoset A) :=
    Sum.elim (fun i ↦ {q : BoothPoset A | i ∈ q.constraints})
      (fun n ↦ {q : BoothPoset A | ∃ x ∈ q.stem, n ≤ x})
  let 𝒟 : Set (Set (BoothPoset A)) := Set.range D
  have hdense : ∀ S ∈ 𝒟, Order.IsDenseSet S := by
    rintro S ⟨idx, rfl⟩
    rw [Order.isDenseSet_iff]
    intro p
    rcases idx with i | n
    · refine ⟨⟨p.stem, insert i p.constraints⟩, Finset.mem_insert_self i _, ?_⟩
      exact ⟨Finset.Subset.refl _, Finset.subset_insert i _,
        fun _ hx hnx _ _ ↦ (hnx hx).elim⟩
    · have hinf : ((⋂ i ∈ p.constraints, A i) \ Set.Iio n).Infinite :=
        (hfin_inter p.constraints).sdiff (Set.finite_lt_nat n)
      obtain ⟨x, hxA, hxn⟩ := hinf.nonempty
      rw [Set.mem_Iio, not_lt] at hxn
      refine ⟨⟨insert x p.stem, p.constraints⟩,
        ⟨x, Finset.mem_insert_self x _, hxn⟩, Finset.subset_insert x _, Finset.Subset.refl _, ?_⟩
      intro y hy hnot i hi
      rcases Finset.mem_insert.mp hy with rfl | hyp
      · exact Set.mem_iInter₂.mp hxA i hi
      · exact (hnot hyp).elim
  have hcard_lt : #𝒟 < Cardinal.continuum := by
    let κ : Cardinal.{0} := max (#ι) ℵ₀
    have hκ_lt : κ < Cardinal.continuum := max_lt hι Cardinal.aleph0_lt_continuum
    have hκ_inf : ℵ₀ ≤ κ := le_max_right (#ι) ℵ₀
    have hsum_le : #(ι ⊕ ℕ) ≤ κ := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_nat]
      calc #ι + ℵ₀ ≤ κ + κ := add_le_add (le_max_left _ _) (le_max_right _ _)
        _ = κ := Cardinal.add_eq_self hκ_inf
    exact (Cardinal.mk_range_le.trans hsum_le).trans_lt hκ_lt
  obtain ⟨G, hG⟩ :=
    (Cardinal.martinsAxiom_iff.mp (Cardinal.martinsAxiomFull_iff.mp hma (#𝒟) hcard_lt))
      (BoothPoset A) (hasCountableChainCondition_boothPoset A) 𝒟 hdense le_rfl
  let X : Set ℕ := {x : ℕ | ∃ p ∈ G, x ∈ p.stem}
  have hX_inf : X.Infinite := by
    rw [Set.infinite_iff_exists_gt]
    intro n
    obtain ⟨p, ⟨x, hxp, hnx⟩, hpG⟩ :=
      Order.PFilter.isGeneric_iff.mp hG (D (Sum.inr (n + 1))) ⟨Sum.inr (n + 1), rfl⟩
    exact ⟨x, ⟨p, hpG, hxp⟩, hnx⟩
  refine ⟨X, hX_inf, fun i ↦ ?_⟩
  obtain ⟨p₀, hp₀i, hp₀G⟩ :=
    Order.PFilter.isGeneric_iff.mp hG (D (Sum.inl i)) ⟨Sum.inl i, rfl⟩
  refine p₀.stem.finite_toSet.subset ?_
  rintro x ⟨⟨p, hpG, hxp⟩, hxnotA⟩
  obtain ⟨r, -, hrp₀, hrp⟩ := G.directed p₀ hp₀G p hpG
  have hxr : x ∈ r.stem := hrp.1 hxp
  by_contra hnot_p₀
  exact hxnotA (hrp₀.2.2 x hxr hnot_p₀ i hp₀i)

/-- Elementary dichotomy refining an infinite set `X ⊆ ℕ` to an infinite subset `Y ⊆ X` on which
`g : ℕ → ℕ` is either constant or injective. -/
private lemma exists_infinite_subset_const_or_injOn_nat {X : Set ℕ} (hX : X.Infinite)
    (g : ℕ → ℕ) :
    ∃ Y ⊆ X, Y.Infinite ∧ ((∃ c : ℕ, ∀ y ∈ Y, g y = c) ∨ Set.InjOn g Y) := by
  classical
  by_cases hc : ∃ c : ℕ, (X ∩ g ⁻¹' {c}).Infinite
  · obtain ⟨c, hinf⟩ := hc
    exact ⟨X ∩ g ⁻¹' {c}, Set.inter_subset_left, hinf, Or.inl ⟨c, fun _ hy ↦ hy.2⟩⟩
  · have hfin_fib : ∀ c : ℕ, (X ∩ g ⁻¹' {c}).Finite := fun c ↦
      Set.not_infinite.mp fun hinf ↦ hc ⟨c, hinf⟩
    have hinf_img : (g '' X).Infinite := fun hfin ↦ hX ((hfin.biUnion fun c _ ↦ hfin_fib c).subset
      fun x hx ↦ Set.mem_biUnion ⟨x, hx, rfl⟩ ⟨hx, rfl⟩)
    choose pick hpickX hpick_eq using fun k : ℕ ↦
      (Set.mem_image g X _).mp (Nat.nth_mem_of_infinite hinf_img k)
    have hpick_inj : Function.Injective pick := fun i j hij ↦
      Nat.nth_injective hinf_img ((hpick_eq i).symm.trans ((congrArg g hij).trans (hpick_eq j)))
    refine ⟨Set.range pick, ?_, Set.infinite_range_of_injective hpick_inj, Or.inr ?_⟩
    · rintro _ ⟨k, rfl⟩; exact hpickX k
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hEq
      exact congrArg pick (Nat.nth_injective hinf_img
        ((hpick_eq i).symm.trans (hEq.trans (hpick_eq j))))

/-- Under Martin's Axiom (`Cardinal.MartinsAxiomFull.{0}`), there exists a selective ultrafilter
on `ℕ`, proved under standard Lean axioms via Booth's lemma and transfinite recursion of length
`𝔠`. -/
theorem exists_isSelective_of_martinsAxiomFull (hma : Cardinal.MartinsAxiomFull.{0}) :
    ∃ U : Ultrafilter ℕ, U.IsSelective := by
  classical
  let T : Type := (Cardinal.continuum : Cardinal.{0}).ord.ToType
  have hcard_nat : #(ℕ → ℕ) = (Cardinal.continuum : Cardinal.{0}) := by simp
  have hcard_T : #T = (Cardinal.continuum : Cardinal.{0}) := by simp [T]
  obtain ⟨e⟩ := Cardinal.eq.mp (hcard_nat.trans hcard_T.symm)
  have hlt_c : ∀ b : T, #(Set.Iio b) < (Cardinal.continuum : Cardinal.{0}) := fun b ↦ by
    simpa [T] using Cardinal.mk_Iio_lt b (by simp [T])
  let GoodChainBelow (b : T) (fam : ∀ _ : Set.Iio b, Set ℕ) : Prop :=
    (∀ a : Set.Iio b, (fam a).Infinite) ∧
      ∀ a₁ a₂ : Set.Iio b, a₁ ≤ a₂ → ((fam a₂) \ (fam a₁)).Finite
  have hfin_inter : ∀ {b : T} {fam : ∀ _ : Set.Iio b, Set ℕ},
      GoodChainBelow b fam → ∀ s : Finset (Set.Iio b), (⋂ a ∈ s, fam a).Infinite := by
    intro b fam ⟨hinf, hdiff⟩ s
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · simpa using Set.infinite_univ
    · let m : Set.Iio b := s.max' hsne
      have hdiff_fin : (fam m \ ⋂ a ∈ s, fam a).Finite := by
        have hEq : fam m \ ⋂ a ∈ s, fam a = ⋃ a ∈ s, (fam m \ fam a) := by ext; simp
        exact hEq ▸ s.finite_toSet.biUnion fun a ha ↦ hdiff a m (s.le_max' a ha)
      exact fun hfin ↦ hinf m ((hdiff_fin.union hfin).subset fun x hx ↦
        (em (x ∈ ⋂ a ∈ s, fam a)).symm.imp (fun hnot ↦ ⟨hx, hnot⟩) id)
  let step : ∀ (b : T), (∀ a < b, Set ℕ) → Set ℕ := fun b rec ↦
    let fam : ∀ a : Set.Iio b, Set ℕ := fun a ↦ rec a.1 a.2
    if hgood : GoodChainBelow b fam then
      let hpseudo := exists_infinite_pseudointersection_of_card_lt_continuum hma (hlt_c b) fam
        (hfin_inter hgood)
      (exists_infinite_subset_const_or_injOn_nat hpseudo.choose_spec.1 (e.symm b)).choose
    else Set.univ
  let wfT : WellFounded (· < · : T → T → Prop) := IsWellOrder.wf
  let X : T → Set ℕ := WellFounded.fix wfT step
  have hchain : ∀ b : T, (X b).Infinite ∧ (∀ a < b, (X b \ X a).Finite) ∧
      ((∃ c : ℕ, ∀ y ∈ X b, e.symm b y = c) ∨ Set.InjOn (e.symm b) (X b)) := fun b ↦
    wfT.induction (C := fun b ↦ (X b).Infinite ∧ (∀ a < b, (X b \ X a).Finite) ∧
      ((∃ c : ℕ, ∀ y ∈ X b, e.symm b y = c) ∨ Set.InjOn (e.symm b) (X b))) b fun b ih ↦ by
      let fam : ∀ a : Set.Iio b, Set ℕ := fun a ↦ X a.1
      have hgood : GoodChainBelow b fam := ⟨fun a ↦ (ih a.1 a.2).1, fun a₁ a₂ hle ↦ by
        rcases lt_or_eq_of_le (Subtype.coe_le_coe.mpr hle) with hlt | hEq
        · exact (ih a₂.1 a₂.2).2.1 a₁.1 hlt
        · simp [fam, hEq]⟩
      have hstep_b : X b = step b (fun a _ ↦ X a) := WellFounded.fix_eq wfT step b
      dsimp only [step] at hstep_b
      rw [dite_eq_left hgood] at hstep_b
      let hpseudo := exists_infinite_pseudointersection_of_card_lt_continuum hma (hlt_c b) fam
        (hfin_inter hgood)
      let hsel := exists_infinite_subset_const_or_injOn_nat hpseudo.choose_spec.1 (e.symm b)
      have hXb : X b = hsel.choose := hstep_b
      rw [hXb]
      exact ⟨hsel.choose_spec.2.1, fun a hab ↦
        (hpseudo.choose_spec.2 ⟨a, hab⟩).subset (Set.sdiff_subset_sdiff_left hsel.choose_spec.1),
        hsel.choose_spec.2.2⟩
  have hle_diff : ∀ {a b : T}, a ≤ b → (X b \ X a).Finite := fun hab ↦
    (lt_or_eq_of_le hab).elim (fun hlt ↦ (hchain _).2.1 _ hlt) fun hEq ↦ by simp [hEq]
  let F : Filter ℕ := Filter.cofinite ⊓ ⨅ b : T, Filter.principal (X b)
  have : F.NeBot := by
    have : Nonempty T := ⟨e (fun _ ↦ 0)⟩
    have hd : Directed (· ≥ ·) (fun b : T ↦ Filter.cofinite ⊓ Filter.principal (X b)) :=
      fun a b ↦ by
        have hsub : ∀ {c : T}, c ≤ max a b → Filter.cofinite ⊓ Filter.principal (X (max a b)) ≤
            Filter.cofinite ⊓ Filter.principal (X c) := fun hc S hS ↦ by
          rw [Filter.mem_inf_principal] at hS ⊢
          have hcof : (X (max a b) \ X _)ᶜ ∈ Filter.cofinite :=
            Filter.mem_cofinite.mpr (by simpa only [compl_compl] using hle_diff hc)
          filter_upwards [hS, hcof] with x hxS hnot hxmax
          exact hxS (Classical.byContradiction fun hnotX ↦ hnot ⟨hxmax, hnotX⟩)
        exact ⟨max a b, hsub (le_max_left a b), hsub (le_max_right a b)⟩
    rw [show F = ⨅ b : T, (Filter.cofinite ⊓ Filter.principal (X b)) from inf_iInf]
    refine Filter.iInf_neBot_of_directed hd fun b ↦
      Filter.inf_principal_neBot_iff.mpr fun S hS ↦ ?_
    by_contra hnot
    exact (hchain b).1 ((Filter.mem_cofinite.mp hS).subset fun x hx hxS ↦ hnot ⟨x, hxS, hx⟩)
  obtain ⟨U, hUF⟩ := Ultrafilter.exists_le F
  refine ⟨U, hUF.trans inf_le_left, fun g ↦ ?_⟩
  let b : T := e g
  have hXbU : X b ∈ U := hUF (inf_le_right.trans
    (iInf_le (fun a : T ↦ Filter.principal (X a)) b) (Filter.mem_principal_self (X b)))
  have heg : e.symm b = g := e.symm_apply_apply g
  rcases (hchain b).2.2 with ⟨c, hc⟩ | hinj
  · exact Or.inl (Filter.isBoundedMod_iff.mpr ⟨c, Filter.mem_of_superset hXbU fun y hy ↦
      le_of_eq (heg ▸ hc y hy)⟩)
  · exact Or.inr (Filter.isInjMod_iff.mpr ⟨X b, hXbU, heg ▸ hinj⟩)

section UltrafilterSeparation

universe u v

/-- Under Martin's Axiom (`Cardinal.MartinsAxiomFull.{0}`), there exists a free ultrafilter `U` on
`ℕ` that is a B-UBP filter over `𝕜` in every Banach space universe `v`. -/
theorem exists_ultrafilter_isBUBPFilter_of_martinsAxiomFull (𝕜 : Type u)
    [NontriviallyNormedField 𝕜] (hma : Cardinal.MartinsAxiomFull.{0}) :
    ∃ U : Ultrafilter ℕ, U.IsFree ∧ IsBUBPFilter.{u, v} 𝕜 (U : Filter ℕ) := by
  obtain ⟨U, hU⟩ := exists_isSelective_of_martinsAxiomFull hma
  exact ⟨U, hU.isFree, isBUBPFilter_of_isSelective 𝕜 hU⟩

/-- Under Martin's Axiom (`Cardinal.MartinsAxiomFull.{0}`), for every separable
infinite-dimensional Banach space `Y` over `𝕜` (`[RCLike 𝕜]`), there exist free ultrafilters
`U₁, U₂` on `ℕ` such that the weak-star dual `WeakDual 𝕜 Y` is complete over `U₁` yet not complete
over `U₂`. -/
theorem exists_ultrafilters_weakDual_isCompleteOver_and_not {𝕜 : Type u} {Y : Type v} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    [TopologicalSpace.SeparableSpace Y] (hinf : ¬ Module.Finite 𝕜 Y)
    (hma : Cardinal.MartinsAxiomFull.{0}) :
    ∃ U₁ U₂ : Ultrafilter ℕ, U₁.IsFree ∧ U₂.IsFree ∧
      IsCompleteOver (U₁ : Filter ℕ) (WeakDual 𝕜 Y) ∧
      ¬ IsCompleteOver (U₂ : Filter ℕ) (WeakDual 𝕜 Y) := by
  obtain ⟨U₁, hU₁⟩ := exists_isSelective_of_martinsAxiomFull hma
  have hcompl₁ : IsCompleteOver (U₁ : Filter ℕ) (WeakDual 𝕜 Y) :=
    isCompleteOver_weakDual_of_isSelective hU₁
  have hnot_count : ¬ IsCountablyComplete (WeakDual 𝕜 Y) :=
    (not_isCountablyComplete_weakDual_of_infiniteDimensional hinf).2.2.2
  rw [isCountablyComplete_iff_forall_isFree_ultrafilter] at hnot_count
  push Not at hnot_count
  obtain ⟨U₂, hU₂_free, hnot_compl₂⟩ := hnot_count
  exact ⟨U₁, U₂, hU₁.isFree, hU₂_free, hcompl₁, hnot_compl₂⟩

end UltrafilterSeparation

/-- Under Martin's Axiom (`Cardinal.MartinsAxiomFull.{0}`), there exist free ultrafilters
`U₁, U₂` on `ℕ` and a nontrivial Hausdorff locally convex real topological vector space `X` such
that `X` is complete over `U₁` (`IsCompleteOver (U₁ : Filter ℕ) X`) yet not complete over `U₂`
(`¬ IsCompleteOver (U₂ : Filter ℕ) X`). -/
theorem exists_tvs_ultrafilters_isCompleteOver_and_not (hma : Cardinal.MartinsAxiomFull.{0}) :
    ∃ (U₁ U₂ : Ultrafilter ℕ) (X : Type) (_ : AddCommGroup X) (_ : Module ℝ X)
      (_ : TopologicalSpace X),
      U₁.IsFree ∧ U₂.IsFree ∧ Nontrivial X ∧ T2Space X ∧ IsTopologicalAddGroup X ∧
      ContinuousSMul ℝ X ∧ LocallyConvexSpace ℝ X ∧
      IsCompleteOver (U₁ : Filter ℕ) X ∧ ¬ IsCompleteOver (U₂ : Filter ℕ) X := by
  let Y := lp (fun _ : ℕ ↦ ℝ) 2
  have _ : TopologicalSpace.SeparableSpace Y := lp.separableSpace (by norm_num)
  have hinf : ¬ Module.Finite ℝ Y := fun hfin ↦
    Infinite.not_finite (lp.linearIndependent_single_one (ι := ℕ) (p := 2) (𝕜 := ℝ)).finite
  obtain ⟨U₁, U₂, hU₁, hU₂, hc₁, hnc₂⟩ :=
    exists_ultrafilters_weakDual_isCompleteOver_and_not (𝕜 := ℝ) (Y := Y) hinf hma
  have hnontriv : Nontrivial (WeakDual ℝ Y) := by
    let f : StrongDual ℝ Y := lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0
    refine ⟨0, f.toWeakDual, fun h ↦ ?_⟩
    have hval := congrArg (fun ψ : WeakDual ℝ Y ↦ ψ (lp.single 2 0 (1 : ℝ))) h
    change (0 : ℝ) = lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0 (lp.single 2 0 (1 : ℝ)) at hval
    rw [lp.evalCLM_apply, lp.single_apply, Pi.single_eq_same] at hval
    exact zero_ne_one hval
  have hlc : LocallyConvexSpace ℝ (WeakDual ℝ Y) :=
    (LinearMap.weakBilin_withSeminorms (topDualPairing ℝ Y)).toLocallyConvexSpace
  exact ⟨U₁, U₂, WeakDual ℝ Y, inferInstance, inferInstance, inferInstance, hU₁, hU₂, hnontriv,
    inferInstance, inferInstance, inferInstance, hlc, hc₁, hnc₂⟩

/-! ### Section 4.3: Weak sequential completeness vs. bounded ultrafilter completeness on `ℓ₁` -/

/-- For every index type `ι` and `[RCLike 𝕜]`, the space `lp (fun _ : ι ↦ 𝕜) 1` is weakly
sequentially complete (`NormedSpace.IsWeaklySeqComplete 𝕜 (lp (fun _ : ι ↦ 𝕜) 1)`), deduced from
Schur's theorem (`lp.tendsto_of_tendsto_toWeakSpace_one`). -/
theorem isWeaklySeqComplete_lp_one (𝕜 ι : Type*) [RCLike 𝕜] :
    NormedSpace.IsWeaklySeqComplete 𝕜 (lp (fun _ : ι ↦ 𝕜) 1) := by
  rw [NormedSpace.isWeaklySeqComplete_def]
  intro u hu
  have hlim_eval : ∀ f : StrongDual 𝕜 (lp (fun _ : ι ↦ 𝕜) 1),
      ∃ l : 𝕜, Filter.Tendsto (fun n : ℕ ↦ f (u n)) Filter.atTop (𝓝 l) := fun f ↦
    cauchySeq_tendsto_of_complete (NormedSpace.isWeaklyCauchySeq_iff_cauchySeq.mp hu f)
  have hcauchy_norm : CauchySeq u := by
    by_contra hnot
    rw [Metric.cauchySeq_iff] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hbad⟩ := hnot
    choose p hp q hq hdist using hbad
    let d : ℕ → lp (fun _ : ι ↦ 𝕜) 1 := fun k ↦ u (p k) - u (q k)
    have hp_top : Filter.Tendsto p Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono hp Filter.tendsto_id
    have hq_top : Filter.Tendsto q Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono hq Filter.tendsto_id
    have hd_weak : Filter.Tendsto (fun k : ℕ ↦ toWeakSpace 𝕜 _ (d k)) Filter.atTop
        (𝓝 (toWeakSpace 𝕜 _ 0)) := by
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
      intro f
      obtain ⟨l, hl⟩ := hlim_eval f
      simpa only [d, Function.comp_apply, map_sub, map_zero, sub_self] using
        (hl.comp hp_top).sub (hl.comp hq_top)
    have hd_norm : Filter.Tendsto (fun k : ℕ ↦ ‖d k‖) Filter.atTop (𝓝 0) := by
      simpa only [norm_zero] using (lp.tendsto_of_tendsto_toWeakSpace_one hd_weak).norm
    obtain ⟨k, hk⟩ := (hd_norm.eventually (gt_mem_nhds hε)).exists
    have hge : ε ≤ ‖d k‖ := by simpa only [d, dist_eq_norm] using hdist k
    exact not_lt_of_ge hge hk
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy_norm
  exact ⟨z, ((toWeakSpaceCLM 𝕜 _).continuous.tendsto z).comp hz⟩

/-- For `[RCLike 𝕜]`, the space `ℓ₁(ℕ, 𝕜)` equipped with its weak topology
`WeakSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)` is sequentially complete as a topological vector space. -/
theorem isSeqCompleteTVS_weakSpace_lp_one (𝕜 : Type*) [RCLike 𝕜] :
    IsSeqCompleteTVS (WeakSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)) :=
  isSeqCompleteTVS_weakSpace_iff_isWeaklySeqComplete.mpr (isWeaklySeqComplete_lp_one 𝕜 ℕ)

/-- Canonical linear equivalence identifying the underlying vector space `E` with `WeakBilin B`. -/
private abbrev toWeakBilin {𝕜 E F_dual : Type*} [CommSemiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [AddCommMonoid F_dual] [Module 𝕜 F_dual] (B : E →ₗ[𝕜] F_dual →ₗ[𝕜] 𝕜) :
    E ≃ₗ[𝕜] WeakBilin B :=
  LinearEquiv.refl 𝕜 E

/-- Pointwise `F`-convergence criterion for `IsFilterCauchySeq` in `WeakBilin B`: if `F` is proper
and `n ↦ B (x n) y` converges along `F` in `𝕜` for every `y : F_dual`, then
`n ↦ toWeakBilin B (x n)` is `F`-Cauchy in `WeakBilin B`. -/
private lemma isFilterCauchySeq_weakBilin_of_forall_tendsto {𝕜 E F_dual : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F_dual] [Module 𝕜 F_dual]
    (B : E →ₗ[𝕜] F_dual →ₗ[𝕜] 𝕜) {F : Filter ℕ} [F.NeBot] {x : ℕ → E}
    (hconv : ∀ y : F_dual, ∃ l : 𝕜, Filter.Tendsto (fun n : ℕ ↦ B (x n) y) F (𝓝 l)) :
    IsFilterCauchySeq F (fun n : ℕ ↦ toWeakBilin B (x n)) := by
  rw [isFilterCauchySeq_iff_image_sub]
  intro U hU
  let q : F_dual → Seminorm 𝕜 (WeakBilin B) := LinearMap.toSeminormFamily B
  have hw : WithSeminorms q := LinearMap.weakBilin_withSeminorms B
  obtain ⟨s, r, hr, hsub⟩ := ((hw.mem_nhds_iff 0) U).mp hU
  have hmem_each : ∀ y : F_dual,
      ∃ A ∈ F, ∀ n ∈ A, ∀ m ∈ A, ‖B (x n) y - B (x m) y‖ < r := by
    intro y
    obtain ⟨l, hl⟩ := hconv y
    refine ⟨{n : ℕ | dist (B (x n) y) l < r / 2},
      hl (Metric.ball_mem_nhds l (half_pos hr)), fun n hn m hm ↦ ?_⟩
    rw [Set.mem_ofPred_eq, dist_eq_norm] at hn hm
    have htri : ‖B (x n) y - B (x m) y‖ ≤ ‖B (x n) y - l‖ + ‖B (x m) y - l‖ := by
      simpa only [sub_sub_sub_cancel_right] using norm_sub_le (B (x n) y - l) (B (x m) y - l)
    linarith
  choose A hAF hAr using hmem_each
  refine ⟨⋂ y ∈ s, A y, (Filter.biInter_finset_mem s).mpr fun y _ ↦ hAF y, ?_⟩
  rintro _ ⟨_, ⟨n, hn, rfl⟩, _, ⟨m, hm, rfl⟩, rfl⟩
  apply hsub
  rw [Seminorm.mem_ball_zero]
  refine Seminorm.finset_sup_apply_lt hr fun y hy ↦ ?_
  have hval : q y (toWeakBilin B (x n) - toWeakBilin B (x m)) = ‖B (x n) y - B (x m) y‖ := by
    change ‖B (x n - x m) y‖ = ‖B (x n) y - B (x m) y‖
    rw [map_sub, LinearMap.sub_apply]
  rw [hval]
  exact hAr y n (Set.mem_iInter₂.mp hn y hy) m (Set.mem_iInter₂.mp hm y hy)

/-- For `[RCLike 𝕜]` and every free ultrafilter `U` on `ℕ`, the space `ℓ₁(ℕ, 𝕜)` equipped with its
weak topology `WeakSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)` is not boundedly complete over `U`. -/
theorem not_isBoundedlyCompleteOver_weakSpace_lp_one (𝕜 : Type*) [RCLike 𝕜] {U : Ultrafilter ℕ}
    (hU : U.IsFree) :
    ¬ IsBoundedlyCompleteOver 𝕜 (U : Filter ℕ) (WeakSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)) := by
  intro hcompl
  let L1 := lp (fun _ : ℕ ↦ 𝕜) 1
  let e : ℕ → L1 := fun n ↦ lp.single 1 n (1 : 𝕜)
  have he_norm : Bornology.IsBounded (Set.range e) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    simp [e, lp.norm_single zero_lt_one]
  have he_vbdd : Bornology.IsVonNBounded 𝕜 (Set.range (fun n : ℕ ↦ toWeakSpace 𝕜 L1 (e n))) := by
    have hrng : Set.range (fun n : ℕ ↦ toWeakSpace 𝕜 L1 (e n)) =
        toWeakSpaceCLM 𝕜 L1 '' Set.range e := by ext; simp [toWeakSpaceCLM]
    rw [hrng]
    exact ((NormedSpace.isVonNBounded_iff 𝕜).mpr he_norm).image (toWeakSpaceCLM 𝕜 L1)
  have he_cauchy : IsFilterCauchySeq (U : Filter ℕ) (fun n : ℕ ↦ toWeakSpace 𝕜 L1 (e n)) := by
    exact isFilterCauchySeq_weakBilin_of_forall_tendsto (topDualPairing 𝕜 L1).flip (x := e)
      fun f ↦ by
        have hbdd_f : Bornology.IsBounded (Set.range (fun n : ℕ ↦ f (e n))) := by
          rw [isBounded_iff_forall_norm_le]
          refine ⟨‖f‖, ?_⟩
          rintro _ ⟨n, rfl⟩
          exact f.norm_apply_lp_single_le n
        obtain ⟨l, hl, -⟩ := hbdd_f.existsUnique_tendsto_ultrafilter U
        exact ⟨l, hl⟩
  obtain ⟨w, hw⟩ := hcompl (fun n : ℕ ↦ toWeakSpace 𝕜 L1 (e n)) he_vbdd he_cauchy
  let z : L1 := (toWeakSpace 𝕜 L1).symm w
  have hw_z : Filter.Tendsto (fun n : ℕ ↦ toWeakSpace 𝕜 L1 (e n)) (U : Filter ℕ)
      (𝓝 (toWeakSpace 𝕜 L1 z)) := by simpa [z] using hw
  have heval := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw_z
  have hz_coord : ∀ k : ℕ, z k = 0 := by
    intro k
    have hk_lim := heval (lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 1 k)
    have hzero_ev : ∀ᶠ n : ℕ in (U : Filter ℕ), (lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 1 k) (e n) = 0 := by
      have hcof : ({k} : Set ℕ)ᶜ ∈ U :=
        (Ultrafilter.isFree_iff_compl_mem_of_finite U).mp hU {k} (Set.finite_singleton k)
      filter_upwards [hcof] with n hn
      have hne : n ≠ k := hn
      simp [e, Pi.single_eq_of_ne hne.symm]
    have h0 : Filter.Tendsto (fun n : ℕ ↦ (lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 1 k) (e n))
        (U : Filter ℕ) (𝓝 0) := tendsto_const_nhds.congr' (hzero_ev.mono fun _ h ↦ h.symm)
    have heq := tendsto_nhds_unique hk_lim h0
    rw [lp.evalCLM_apply] at heq
    exact heq
  have hz_eq_zero : z = 0 := lp.ext (funext hz_coord)
  let ones : lp (fun _ : ℕ ↦ 𝕜) ∞ :=
    ⟨fun _ ↦ (1 : 𝕜), memℓp_infty ⟨1, by rintro _ ⟨_, rfl⟩; simp⟩⟩
  let onesDual : StrongDual 𝕜 L1 := lp.dualEquiv 𝕜 ℕ ∞ 1 ENNReal.one_ne_top ones
  have hones_e : ∀ n : ℕ, onesDual (e n) = 1 := fun n ↦ by
    simp only [onesDual, e]
    rw [lp.dualEquiv_apply_single ENNReal.one_ne_top]
    simp [ones]
  have hones_lim : Filter.Tendsto (fun n : ℕ ↦ onesDual (e n)) (U : Filter ℕ) (𝓝 (1 : 𝕜)) := by
    simpa only [hones_e] using (tendsto_const_nhds (x := (1 : 𝕜)))
  have hones_z : Filter.Tendsto (fun n : ℕ ↦ onesDual (e n)) (U : Filter ℕ) (𝓝 (0 : 𝕜)) := by
    simpa only [hz_eq_zero, map_zero] using heval onesDual
  exact one_ne_zero (tendsto_nhds_unique hones_lim hones_z)

/-- For `[RCLike 𝕜]` and every free ultrafilter `U` on `ℕ`, `WeakSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)`
is not complete over `U`. -/
theorem not_isCompleteOver_weakSpace_lp_one (𝕜 : Type*) [RCLike 𝕜] {U : Ultrafilter ℕ}
    (hU : U.IsFree) :
    ¬ IsCompleteOver (U : Filter ℕ) (WeakSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)) :=
  fun hc ↦ not_isBoundedlyCompleteOver_weakSpace_lp_one 𝕜 hU (hc.isBoundedlyCompleteOver 𝕜)

/-- For `[RCLike 𝕜]`, the weak space `WeakSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)` is sequentially complete,
yet fails bounded completeness (and hence completeness) over every free ultrafilter `U` on `ℕ`. -/
theorem weakSpace_lp_one_isSeqCompleteTVS_and_not_isBoundedlyCompleteOver (𝕜 : Type*) [RCLike 𝕜] :
    IsSeqCompleteTVS (WeakSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)) ∧
      ∀ U : Ultrafilter ℕ, U.IsFree →
        ¬ IsBoundedlyCompleteOver 𝕜 (U : Filter ℕ) (WeakSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)) :=
  ⟨isSeqCompleteTVS_weakSpace_lp_one 𝕜,
    fun _ hU ↦ not_isBoundedlyCompleteOver_weakSpace_lp_one 𝕜 hU⟩

/-- Canonical isometric linear embedding of `ℓ₁(ℕ, 𝕜)` into `ℓ_∞(ℕ, 𝕜)^*`
(`StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)`), sending `z ∈ ℓ₁` to `y ↦ ∑' n, y n * z n`. -/
noncomputable def lpOneToStrongDualInfty (𝕜 : Type*) [RCLike 𝕜] :
    lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] StrongDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) :=
  LinearMap.mkContinuous
    { toFun := fun z ↦
        ((NormedSpace.inclusionInDoubleDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) z).comp
          (lp.dualEquiv 𝕜 ℕ ∞ 1 ENNReal.one_ne_top).toContinuousLinearEquiv.toContinuousLinearMap)
      map_add' := fun z₁ z₂ ↦ by ext y; simp
      map_smul' := fun c z ↦ by ext y; simp }
    1
    (fun z ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg z) fun y ↦ ?_
      calc ‖(lp.dualEquiv 𝕜 ℕ ∞ 1 ENNReal.one_ne_top y) z‖
          ≤ ‖lp.dualEquiv 𝕜 ℕ ∞ 1 ENNReal.one_ne_top y‖ * ‖z‖ :=
            (lp.dualEquiv 𝕜 ℕ ∞ 1 ENNReal.one_ne_top y).le_opNorm z
        _ = ‖y‖ * ‖z‖ := by rw [(lp.dualEquiv 𝕜 ℕ ∞ 1 ENNReal.one_ne_top).norm_map]
        _ = ‖z‖ * ‖y‖ := mul_comm _ _)

/-- Definitional evaluation formula for `lpOneToStrongDualInfty`:
`lpOneToStrongDualInfty 𝕜 z y = ∑' n : ℕ, y n * z n`. -/
@[simp, grind =]
theorem lpOneToStrongDualInfty_apply (𝕜 : Type*) [RCLike 𝕜] (z : lp (fun _ : ℕ ↦ 𝕜) 1)
    (y : lp (fun _ : ℕ ↦ 𝕜) ∞) :
    lpOneToStrongDualInfty 𝕜 z y = ∑' n : ℕ, y n * z n :=
  lp.dualEquiv_apply ENNReal.one_ne_top y z

/-- Along any free ultrafilter `U` on `ℕ`, the canonical unit vectors `e_n ∈ ℓ₁` mapped into
`(ℓ_∞^*, σ(ℓ_∞^*, ℓ_∞))` (`WeakDual 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)`) converge over `U` to the ultralimit
functional `lp.ultralimitCLM 𝕜 U`, and this functional lies in `ℓ_∞^* \setminus ℓ₁`. -/
theorem tendsto_weakDual_lp_infty_ultralimit_and_notMem_range (𝕜 : Type*) [RCLike 𝕜]
    {U : Ultrafilter ℕ} (hU : U.IsFree) :
    Filter.Tendsto
      (fun n : ℕ ↦ StrongDual.toWeakDual (lpOneToStrongDualInfty 𝕜 (lp.single 1 n (1 : 𝕜))))
      (U : Filter ℕ) (𝓝 (StrongDual.toWeakDual (lp.ultralimitCLM 𝕜 U))) ∧
      lp.ultralimitCLM 𝕜 U ∉ Set.range (lpOneToStrongDualInfty 𝕜) := by
  refine ⟨tendsto_iff_forall_eval_tendsto_topDualPairing.mpr fun y ↦ ?_, ?_⟩
  · have heval : ∀ n : ℕ,
        topDualPairing 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)
          (StrongDual.toWeakDual (lpOneToStrongDualInfty 𝕜 (lp.single 1 n (1 : 𝕜)))) y = y n := by
      intro n
      change lpOneToStrongDualInfty 𝕜 (lp.single 1 n (1 : 𝕜)) y = y n
      rw [lpOneToStrongDualInfty_apply, ← lp.dualEquiv_apply ENNReal.one_ne_top,
        lp.dualEquiv_apply_single ENNReal.one_ne_top, mul_one]
    change Filter.Tendsto
      (fun i ↦ topDualPairing 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)
        (StrongDual.toWeakDual (lpOneToStrongDualInfty 𝕜 (lp.single 1 i (1 : 𝕜)))) y)
      (U : Filter ℕ) (𝓝 (lp.ultralimitCLM 𝕜 U y))
    simpa only [heval] using lp.tendsto_ultralimitCLM 𝕜 U y
  · rintro ⟨z, hz⟩
    have hz_coord : ∀ k : ℕ, z k = 0 := by
      intro k
      let ek : lp (fun _ : ℕ ↦ 𝕜) ∞ := lp.single ∞ k (1 : 𝕜)
      have hlhs : lpOneToStrongDualInfty 𝕜 z ek = z k := by
        simp [lpOneToStrongDualInfty_apply, ek, lp.single_apply, Pi.single_apply]
      have hfin : {n : ℕ | (ek : ℕ → 𝕜) n ≠ 0}.Finite :=
        (Set.finite_singleton k).subset fun n hn ↦ by
          by_contra hnk
          exact hn (by simp [ek, lp.single_apply, Pi.single_eq_of_ne hnk])
      have hcof_mem : {n : ℕ | (ek : ℕ → 𝕜) n = 0} ∈ Filter.cofinite :=
        Filter.mem_cofinite.mpr hfin
      have hcof : Filter.Tendsto (ek : ℕ → 𝕜) Filter.cofinite (𝓝 (0 : 𝕜)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hcof_mem] with n hn
        exact hn.symm
      have hrhs : lp.ultralimitCLM 𝕜 U ek = 0 := by
        rw [lp.ultralimitCLM_apply]
        exact hU.limUnder_eq_of_tendsto_cofinite hcof
      rw [← hlhs, hz, hrhs]
    have hz0 : z = 0 := lp.ext (funext hz_coord)
    let ones : lp (fun _ : ℕ ↦ 𝕜) ∞ :=
      ⟨fun _ ↦ (1 : 𝕜), memℓp_infty ⟨1, by rintro _ ⟨_, rfl⟩; simp⟩⟩
    have h1 : lp.ultralimitCLM 𝕜 U ones = 1 :=
      lp.ultralimitCLM_of_forall_eq 𝕜 U fun _ ↦ rfl
    have h0 : lp.ultralimitCLM 𝕜 U ones = 0 := by
      rw [← hz, hz0, map_zero, zero_apply]
    exact one_ne_zero (h1.symm.trans h0)


end Papers.arxiv_2106_15192
