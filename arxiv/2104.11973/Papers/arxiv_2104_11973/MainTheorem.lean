module

public import PaperLib.GroupTheory.GeometricGroupTheory.Distortion
public import Papers.arxiv_2104_11973.Defs

import PaperLib.Topology.Instances.AddCircle
import Papers.arxiv_2104_11973.Lemma1
import Papers.arxiv_2104_11973.Lemma2

/-!
# Distortion of Irrational Circle Rotations (Main Theorem)

This module formalizes the main theorem of Banecki and Szarek,
*Distortion in the group of circle homeomorphisms* (`arXiv:2104.11973v1`), proving that every
irrational rotation of the circle $\mathbb{R}/\mathbb{Z}$ is infinite-order distorted both in the
orientation-preserving piecewise-affine group $\mathrm{PAff}_+(\mathbf{S}^1)$
(`Dynamics.paffPosCircleSubgroup`) and in the smooth diffeomorphism groups
$\mathrm{Diff}_+^\infty(\mathbb{R}/\mathbb{Z})$ (`Dynamics.orientationPreservingDiffSubgroup`)
and $\mathrm{Diff}^\infty(\mathbb{R}/\mathbb{Z})$ (`TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞`).

The proof proceeds in four steps:

1. **Conjugate-product rewriting identity**:
   `Papers.arxiv_2104_11973.prod_conj_partialSum_eq_prod_mul_zpow_neg_sum` and
   `Papers.arxiv_2104_11973.alternatingWord_conj_eq_zpow_sub` rewrite any alternating-word
   identity $x^{k_1} g_1 \cdots x^{k_l} g_l = x^k$ into a product of conjugates by partial-sum
   powers of $x$ equaling $x^{k - \sum_j k_j}$.
2. **Unified theorem for interpolating circle subgroups**: for any
   `Papers.arxiv_2104_11973.IsInterpolatingCircleSubgroup G` and any angle
   $\alpha \in \mathbb{R}/\mathbb{Z}$ of infinite additive order (`addOrderOf α = 0`), combining
   `Papers.arxiv_2104_11973.lemma2_of_isInterpolatingCircleSubgroup`,
   `Papers.arxiv_2104_11973.lemma1_zpow_of_isInterpolatingCircleSubgroup`, and forward-orbit
   density (`AddCircle.denseRange_add_nsmul_iff_addOrderOf_eq_zero`) yields a strictly increasing
   sequence $(u_i)$ with $|T_\alpha^{m u_i}|_S \le C \log u_i$, establishing
   `Papers.arxiv_2104_11973.isInfiniteOrderDistorted_circleSubgroupRot_of_addOrderOf_eq_zero` via
   `Group.isDistortedElement_of_zpow_mul_le_log`.
3. **Concrete group specializations and Gromov `wordDist` limit forms**: specializing to
   `Dynamics.paffPosCircleSubgroup`, `Dynamics.orientationPreservingDiffSubgroup`, and
   `TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞`, and extracting the explicit finitely generated subgroup and
   $\lim_{n \to \infty} d_S(T_\alpha^n, 1) / n = 0$ formulation.
4. **Domain-authentic positive and negative witnesses**: $\sqrt{2}$ is infinite-order distorted in
   both $\mathrm{PAff}_+(\mathbf{S}^1)$ and $\mathrm{Diff}^\infty(\mathbb{R}/\mathbb{Z})$, yet
   undistorted in its own cyclic subgroup `Subgroup.zpowers`.

## Main declarations

- `Papers.arxiv_2104_11973.prod_conj_partialSum_eq_prod_mul_zpow_neg_sum`,
  `Papers.arxiv_2104_11973.alternatingWord_conj_eq_zpow_sub`.
- `Papers.arxiv_2104_11973.not_isOfFinOrder_circleSubgroupRot_of_addOrderOf_eq_zero`,
  `Papers.arxiv_2104_11973.isInfiniteOrderDistorted_circleSubgroupRot_of_addOrderOf_eq_zero`,
  `Papers.arxiv_2104_11973.isDistortedElement_circleSubgroupRot_of_addOrderOf_eq_zero`,
  `Papers.arxiv_2104_11973.isInfiniteOrderDistorted_circleSubgroupRot_of_irrational`,
  `Papers.arxiv_2104_11973.isDistortedElement_circleSubgroupRot_of_irrational`.
- `Papers.arxiv_2104_11973.isInfiniteOrderDistorted_paffPosRotHomeo_of_irrational`,
  `Papers.arxiv_2104_11973.isDistortedElement_paffPosRotHomeo_of_irrational`,
  `Papers.arxiv_2104_11973.isDistortedIn_paffPosCircleSubgroup_of_irrational`,
`Papers.arxiv_2104_11973.isInfiniteOrderDistorted_orientationPreservingDiffSubgroup_of_irrational`
  and `Papers.arxiv_2104_11973.isDistortedIn_orientationPreservingDiffSubgroup_of_irrational`,
  `Papers.arxiv_2104_11973.isInfiniteOrderDistorted_circleRotDiffeo_of_irrational`,
  `Papers.arxiv_2104_11973.isDistortedElement_circleRotDiffeo_of_irrational`,
  `Papers.arxiv_2104_11973.irrational_rotations_distorted`,
  `Papers.arxiv_2104_11973.exists_fg_subgroup_tendsto_wordDist_div_zero_paffPos`,
  `Papers.arxiv_2104_11973.exists_fg_subgroup_tendsto_wordDist_div_zero_diff`.
- `Papers.arxiv_2104_11973.isInfiniteOrderDistorted_paffPosRotHomeo_sqrt_two`,
  `Papers.arxiv_2104_11973.isInfiniteOrderDistorted_circleRotDiffeo_sqrt_two`,
  `Papers.arxiv_2104_11973.not_isDistortedIn_zpowers_paffPosRotHomeo_sqrt_two`,
  `Papers.arxiv_2104_11973.not_isDistortedIn_zpowers_circleRotDiffeo_sqrt_two`.

## Source correspondence

- Specification file: `main.tex` (`arXiv:2104.11973v1`)
- Lines 168–177 (Gromov distortion via finitely generated subgroups and word metric limits):
  `Papers.arxiv_2104_11973.exists_fg_subgroup_tendsto_wordDist_div_zero_paffPos`,
  `Papers.arxiv_2104_11973.exists_fg_subgroup_tendsto_wordDist_div_zero_diff`.
- Lines 194–196 (Main Theorem: all irrational rotations are distorted in
  $\mathrm{PAff}_+(\mathbf{S}^1)$ and $\mathrm{Diff}^\infty(\mathbb{R}/\mathbb{Z})$):
  `Papers.arxiv_2104_11973.isInfiniteOrderDistorted_circleSubgroupRot_of_irrational`,
  `Papers.arxiv_2104_11973.isInfiniteOrderDistorted_paffPosRotHomeo_of_irrational`,
  `Papers.arxiv_2104_11973.isDistortedElement_paffPosRotHomeo_of_irrational`,
  `Papers.arxiv_2104_11973.isDistortedIn_paffPosCircleSubgroup_of_irrational`,
`Papers.arxiv_2104_11973.isInfiniteOrderDistorted_orientationPreservingDiffSubgroup_of_irrational`
  and `Papers.arxiv_2104_11973.isDistortedIn_orientationPreservingDiffSubgroup_of_irrational`,
  `Papers.arxiv_2104_11973.isInfiniteOrderDistorted_circleRotDiffeo_of_irrational`,
  `Papers.arxiv_2104_11973.isDistortedElement_circleRotDiffeo_of_irrational`,
  `Papers.arxiv_2104_11973.irrational_rotations_distorted`.
- Lines 225–243 (proof of the Main Theorem, including ``):
  `Papers.arxiv_2104_11973.prod_conj_partialSum_eq_prod_mul_zpow_neg_sum`,
  `Papers.arxiv_2104_11973.alternatingWord_conj_eq_zpow_sub`,
  `Papers.arxiv_2104_11973.isInfiniteOrderDistorted_circleSubgroupRot_of_addOrderOf_eq_zero`.

## Formalization notes

The statement of the Main Theorem (`main.tex`, `arXiv:2104.11973v1`,
lines 194–196) requires no repair. Two proof-internal adjustments in lines 230–242 are handled
cleanly here:

1. In the constructed Lemma 2 word, $m = k - \sum_j k_j = 2 - 8 = -6 < 0$; dividing by $m n_i$ in
   line 241 would change the sign if $m < 0$, so our proof invokes
   `Group.isDistortedElement_of_zpow_mul_le_log` (which uses $|m| > 0$ via
   `Group.wordTranslationLength_zpow`).
2. The partial sums $s_j = k_1 + \cdots + k_j$ appearing in line 232 may vanish or be negative; we
   handle $s_j = 0$ directly by bounding $|g_j|_S$ against $\log n$, and handle $s_j \neq 0$ via
   the full integer-exponent bound
   `Papers.arxiv_2104_11973.lemma1_zpow_of_isInterpolatingCircleSubgroup` for all $n \ge 2$.
-/

public section

namespace Papers.arxiv_2104_11973

open Function Set Filter Dynamics
open scoped ContDiff Manifold Topology

section ConjugateProductRewriting

/-- Rewriting an alternating word $x^{k_1} g_1 \cdots x^{k_l} g_l$ as a product of conjugates by
partial-sum powers of $x$ times $x^{-\sum_j k_j}$:
$\prod_{j=1}^l x^{s_j} g_j x^{-s_j} = \left(\prod_{j=1}^l x^{k_j} g_j\right) x^{-\sum_j k_j}$
where $s_j = \sum_{i \le j} k_i$. -/
theorem prod_conj_partialSum_eq_prod_mul_zpow_neg_sum {H : Type*} [Group H] (x : H)
    {l : ℕ} (ks : Fin l → ℤ) (gs : Fin l → H) :
    (List.ofFn fun j : Fin l ↦
        x ^ (∑ i : Fin l with i ≤ j, ks i) * gs j *
          x ^ (-(∑ i : Fin l with i ≤ j, ks i))).prod =
      (List.ofFn fun j : Fin l ↦ x ^ ks j * gs j).prod * x ^ (-(Finset.univ.sum ks)) := by
  induction l with
  | zero =>
    simp
  | succ l ih =>
    rw [List.ofFn_succ', List.prod_concat]
    have hpref : ∀ j : Fin l,
        (∑ i : Fin (l + 1) with i ≤ j.castSucc, ks i) =
          ∑ i : Fin l with i ≤ j, ks i.castSucc := fun j ↦ by
      simp_rw [Finset.sum_filter, Fin.sum_univ_castSucc, Fin.castSucc_le_castSucc_iff]
      have hnot : ¬ Fin.last l ≤ j.castSucc := not_le.mpr (Fin.castSucc_lt_last j)
      simp [hnot]
    have hlast : (∑ i : Fin (l + 1) with i ≤ Fin.last l, ks i) = Finset.univ.sum ks := by
      congr 1
      ext i
      simp [Fin.le_last]
    have hfun : (fun j : Fin l ↦
        x ^ (∑ i : Fin (l + 1) with i ≤ j.castSucc, ks i) * gs j.castSucc *
          x ^ (-(∑ i : Fin (l + 1) with i ≤ j.castSucc, ks i))) =
      fun j : Fin l ↦
        x ^ (∑ i : Fin l with i ≤ j, ks i.castSucc) * gs j.castSucc *
          x ^ (-(∑ i : Fin l with i ≤ j, ks i.castSucc)) := by
      funext j
      rw [hpref j]
    change (List.ofFn fun j : Fin l ↦
        x ^ (∑ i : Fin (l + 1) with i ≤ j.castSucc, ks i) * gs j.castSucc *
          x ^ (-(∑ i : Fin (l + 1) with i ≤ j.castSucc, ks i))).prod *
        (x ^ (∑ i : Fin (l + 1) with i ≤ Fin.last l, ks i) * gs (Fin.last l) *
          x ^ (-(∑ i : Fin (l + 1) with i ≤ Fin.last l, ks i))) = _
    rw [hfun, hlast, ih (fun j ↦ ks j.castSucc) (fun j ↦ gs j.castSucc)]
    rw [List.ofFn_succ', List.prod_concat]
    set S₀ : ℤ := Finset.univ.sum (fun j : Fin l ↦ ks j.castSucc)
    have hsum : Finset.univ.sum ks = S₀ + ks (Fin.last l) := Fin.sum_univ_castSucc ks
    have hexp : x ^ (-S₀) * x ^ Finset.univ.sum ks = x ^ ks (Fin.last l) := by
      rw [← zpow_add, hsum, neg_add_cancel_left]
    calc ((List.ofFn fun j : Fin l ↦ x ^ ks j.castSucc * gs j.castSucc).prod * x ^ (-S₀)) *
          (x ^ Finset.univ.sum ks * gs (Fin.last l) * x ^ (-Finset.univ.sum ks))
        = (List.ofFn fun j : Fin l ↦ x ^ ks j.castSucc * gs j.castSucc).prod *
            ((x ^ (-S₀) * x ^ Finset.univ.sum ks) * gs (Fin.last l)) *
            x ^ (-Finset.univ.sum ks) := by simp only [mul_assoc]
      _ = ((List.ofFn fun j : Fin l ↦ x ^ ks j.castSucc * gs j.castSucc).prod *
            (x ^ ks (Fin.last l) * gs (Fin.last l))) * x ^ (-Finset.univ.sum ks) := by
          rw [hexp, mul_assoc]

/-- Consequence of `Papers.arxiv_2104_11973.prod_conj_partialSum_eq_prod_mul_zpow_neg_sum`: if
$x^{k_1} g_1 \cdots x^{k_l} g_l = x^k$, then the product of partial-sum conjugates
$\prod_{j=1}^l x^{s_j} g_j x^{-s_j}$ equals $x^{k - \sum_j k_j}$. -/
theorem alternatingWord_conj_eq_zpow_sub {H : Type*} [Group H] {x : H} {l : ℕ}
    {ks : Fin l → ℤ} {gs : Fin l → H} {k : ℤ}
    (h : (List.ofFn fun j : Fin l ↦ x ^ ks j * gs j).prod = x ^ k) :
    (List.ofFn fun j : Fin l ↦
        x ^ (∑ i : Fin l with i ≤ j, ks i) * gs j *
          x ^ (-(∑ i : Fin l with i ≤ j, ks i))).prod =
      x ^ (k - Finset.univ.sum ks) := by
  rw [prod_conj_partialSum_eq_prod_mul_zpow_neg_sum, h, ← zpow_add, ← sub_eq_add_neg]

end ConjugateProductRewriting

section InterpolatingCircleSubgroupDistortion

private lemma wordDist_one_eq_wordLength {H : Type*} [Group H] (S : Set H) (x : H) :
    Group.wordDist S x 1 = (Group.wordLength S x : ℝ) := by
  rw [Group.wordDist_def, mul_one, Group.wordLength_inv]

private lemma wordLength_le_of_subset {H : Type*} [Group H] {S₁ S₂ : Set H}
    (hsub : S₁ ⊆ S₂) {x : H} (hx : x ∈ Subgroup.closure S₁) :
    Group.wordLength S₂ x ≤ Group.wordLength S₁ x := by
  have hx' : x ∈ Submonoid.closure (Group.symmUnit S₁) := by
    rwa [← SetLike.mem_coe, Group.submonoid_closure_symmUnit_eq_subgroup_closure]
  obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hx'
  have hsymm : Group.symmUnit S₁ ⊆ Group.symmUnit S₂ := fun a ha ↦ by
    rcases Group.mem_symmUnit_iff.mp ha with h1 | h2 | rfl
    · exact Group.subset_symmUnit S₂ (hsub h1)
    · exact Group.mem_symmUnit_iff.mpr (Or.inr (Or.inl (hsub h2)))
    · exact Group.one_mem_symmUnit S₂
  exact (Monoid.setWordLength_le_length (hw.mono hsymm)).trans_eq hlen

private lemma wordLength_list_prod_le {H : Type*} [Group H] {S : Set H}
    (L : List H) (hL : ∀ a ∈ L, a ∈ Subgroup.closure S) :
    Group.wordLength S L.prod ≤ (L.map (Group.wordLength S)).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have ha : a ∈ Subgroup.closure S := hL a List.mem_cons_self
    have ht : t.prod ∈ Subgroup.closure S :=
      Subgroup.list_prod_mem _ fun b hb ↦ hL b (List.mem_cons_of_mem a hb)
    have hmul := Group.wordLength_mul_le_of_mem_closure ha ht
    have iht := ih fun b hb ↦ hL b (List.mem_cons_of_mem a hb)
    simp only [List.prod_cons, List.map_cons, List.sum_cons]
    omega

private lemma exists_gt_nsmul_mem_Ioo {α : UnitAddCircle} (hα : addOrderOf α = 0) (N : ℕ) :
    ∃ n : ℕ, N < n ∧ ∃ β : ℝ, β ∈ Set.Ioo (0 : ℝ) (1 / 1000) ∧ n • α = (β : UnitAddCircle) := by
  have hdense : Dense (Set.range fun r : ℕ ↦ (N + 1) • α + r • α) :=
    (AddCircle.denseRange_add_nsmul_iff_addOrderOf_eq_zero.mpr hα) ((N + 1) • α)
  let U : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Set.Ioo (0 : ℝ) (1 / 1000)
  have hUo : IsOpen U := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hUn : U.Nonempty := ⟨((1 / 2000 : ℝ) : UnitAddCircle), 1 / 2000, ⟨by norm_num, by norm_num⟩,
    rfl⟩
  obtain ⟨z, ⟨β, hβ, rfl⟩, r, hr⟩ := hdense.inter_open_nonempty U hUo hUn
  refine ⟨N + 1 + r, by omega, β, hβ, ?_⟩
  rw [add_nsmul]
  exact hr

private lemma exists_strictMono_nsmul_mem_Ioo {α : UnitAddCircle} (hα : addOrderOf α = 0) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ (∀ i : ℕ, 2 ≤ u i) ∧
      ∀ i : ℕ, ∃ β : ℝ, β ∈ Set.Ioo (0 : ℝ) (1 / 1000) ∧ u i • α = (β : UnitAddCircle) := by
  let next : ℕ → ℕ := fun N ↦ Classical.choose (exists_gt_nsmul_mem_Ioo hα N)
  have hnext_spec : ∀ N : ℕ,
      N < next N ∧ ∃ β : ℝ, β ∈ Set.Ioo (0 : ℝ) (1 / 1000) ∧ next N • α = (β : UnitAddCircle) :=
    fun N ↦ Classical.choose_spec (exists_gt_nsmul_mem_Ioo hα N)
  let u : ℕ → ℕ := Nat.rec (next 1) (fun _ prev ↦ next prev)
  have hu_strict : StrictMono u := strictMono_nat_of_lt_succ fun i ↦ (hnext_spec (u i)).1
  have hu0 : 2 ≤ u 0 := by change 2 ≤ next 1; have := (hnext_spec 1).1; omega
  refine ⟨u, hu_strict, fun i ↦ hu0.trans (hu_strict.monotone (Nat.zero_le i)), fun i ↦ ?_⟩
  cases i with
  | zero => exact (hnext_spec 1).2
  | succ i => exact (hnext_spec (u i)).2

private lemma exists_conj_zpow_mul_le_log {H : Type*} [Group H] {S_j S : Set H} {t g : H}
    {C : ℝ} (hC_pos : 0 < C) (hsub : S_j ⊆ S) (ht : t ∈ Subgroup.closure S_j)
    (hg : g ∈ Subgroup.closure S_j)
    (hbound1 : ∀ m : ℤ, 1 ≤ |m| →
      Group.wordDist S_j (t ^ m * g * t ^ (-m)) 1 ≤ C * (Real.log (|m| : ℝ) + 1))
    (s : ℤ) :
    ∃ K : ℝ, ∀ n : ℕ, 2 ≤ n →
      (Group.wordLength S (t ^ ((n : ℤ) * s) * g * t ^ (-((n : ℤ) * s))) : ℝ) ≤
        K * Real.log (n : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  by_cases hs : s = 0
  · refine ⟨(Group.wordLength S g : ℝ) / Real.log 2, fun n hn ↦ ?_⟩
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn2
    have hlen_nonneg : (0 : ℝ) ≤ (Group.wordLength S g : ℝ) := Nat.cast_nonneg _
    rw [hs, mul_zero, neg_zero, zpow_zero, one_mul, mul_one]
    calc (Group.wordLength S g : ℝ)
        = ((Group.wordLength S g : ℝ) / Real.log 2) * Real.log 2 := by
          field_simp [hlog2.ne']
      _ ≤ ((Group.wordLength S g : ℝ) / Real.log 2) * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_ge (div_nonneg hlen_nonneg hlog2.le)
  · refine ⟨C * (1 + (Real.log (|s| : ℝ) + 1) / Real.log 2), fun n hn ↦ ?_⟩
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hs1 : (1 : ℤ) ≤ |s| := Int.one_le_abs hs
    have hs1R : (1 : ℝ) ≤ (|s| : ℝ) := by exact_mod_cast hs1
    have hs_pos : (0 : ℝ) < (|s| : ℝ) := by linarith
    have hms1 : (1 : ℤ) ≤ |(n : ℤ) * s| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
      have hn1 : (1 : ℤ) ≤ (n : ℤ) := by omega
      nlinarith
    have hconj_cl : t ^ ((n : ℤ) * s) * g * t ^ (-((n : ℤ) * s)) ∈ Subgroup.closure S_j :=
      Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.zpow_mem _ ht _) hg)
        (Subgroup.zpow_mem _ ht _)
    have hle_sub : (Group.wordLength S (t ^ ((n : ℤ) * s) * g * t ^ (-((n : ℤ) * s))) : ℝ) ≤
        Group.wordDist S_j (t ^ ((n : ℤ) * s) * g * t ^ (-((n : ℤ) * s))) 1 := by
      rw [wordDist_one_eq_wordLength]
      exact_mod_cast wordLength_le_of_subset hsub hconj_cl
    have hbound := hbound1 ((n : ℤ) * s) hms1
    have habs_cast : (|((n : ℤ) * s : ℤ)| : ℝ) = (n : ℝ) * (|s| : ℝ) := by
      push_cast
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    have hlog_mul : Real.log (|((n : ℤ) * s : ℤ)| : ℝ) =
        Real.log (n : ℝ) + Real.log (|s| : ℝ) := by
      rw [habs_cast, Real.log_mul hn_pos.ne' hs_pos.ne']
    have hlog_s_nonneg : 0 ≤ Real.log (|s| : ℝ) + 1 := by
      linarith [Real.log_nonneg hs1R]
    have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn2
    have hdiv_ge : 1 ≤ Real.log (n : ℝ) / Real.log 2 := (one_le_div hlog2).mpr hlog_ge
    have hconst_le : Real.log (|s| : ℝ) + 1 ≤
        ((Real.log (|s| : ℝ) + 1) / Real.log 2) * Real.log (n : ℝ) := by
      calc Real.log (|s| : ℝ) + 1
          = (Real.log (|s| : ℝ) + 1) * 1 := (mul_one _).symm
        _ ≤ (Real.log (|s| : ℝ) + 1) * (Real.log (n : ℝ) / Real.log 2) :=
            mul_le_mul_of_nonneg_left hdiv_ge hlog_s_nonneg
        _ = ((Real.log (|s| : ℝ) + 1) / Real.log 2) * Real.log (n : ℝ) := by ring
    calc (Group.wordLength S (t ^ ((n : ℤ) * s) * g * t ^ (-((n : ℤ) * s))) : ℝ)
        ≤ C * (Real.log (|((n : ℤ) * s : ℤ)| : ℝ) + 1) := hle_sub.trans hbound
      _ = C * (Real.log (n : ℝ) + (Real.log (|s| : ℝ) + 1)) := by rw [hlog_mul]; ring
      _ ≤ C * (Real.log (n : ℝ) +
            ((Real.log (|s| : ℝ) + 1) / Real.log 2) * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hC_pos.le
      _ = C * (1 + (Real.log (|s| : ℝ) + 1) / Real.log 2) * Real.log (n : ℝ) := by ring

/-- If `α : UnitAddCircle` has infinite additive order (`addOrderOf α = 0`), then the rigid
circle rotation `Papers.arxiv_2104_11973.circleSubgroupRot G α` has infinite multiplicative
order in any interpolating circle subgroup `G`. -/
theorem not_isOfFinOrder_circleSubgroupRot_of_addOrderOf_eq_zero
    (G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle)) [IsInterpolatingCircleSubgroup G]
    {α : UnitAddCircle} (hα : addOrderOf α = 0) :
    ¬ IsOfFinOrder (circleSubgroupRot G α) := by
  intro hfin
  obtain ⟨n, hn_pos, hpow⟩ := hfin.exists_pow_eq_one
  have hrot : circleSubgroupRot G (n • α) = circleSubgroupRot G 0 := by
    rw [circleSubgroupRot_nsmul, hpow, circleSubgroupRot_zero]
  have hval : circleRotHomeo (n • α) = circleRotHomeo 0 := by
    simpa only [val_circleSubgroupRot] using congrArg Subtype.val hrot
  exact (addOrderOf_eq_zero_iff'.mp hα n hn_pos) (circleRotHomeo_injective hval)

/-- Every rigid circle rotation `Papers.arxiv_2104_11973.circleSubgroupRot G α` of infinite
additive order (`addOrderOf α = 0`) is infinite-order distorted in any interpolating circle
subgroup `G`. -/
theorem isInfiniteOrderDistorted_circleSubgroupRot_of_addOrderOf_eq_zero
    (G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle)) [IsInterpolatingCircleSubgroup G]
    {α : UnitAddCircle} (hα : addOrderOf α = 0) :
    Group.IsInfiniteOrderDistorted (circleSubgroupRot G α) := by
  refine ⟨not_isOfFinOrder_circleSubgroupRot_of_addOrderOf_eq_zero G hα, ?_⟩
  let t : G := circleSubgroupRot G α
  obtain ⟨l, k, ks, gs, hkne, hgs_mem, hprod⟩ := lemma2_of_isInterpolatingCircleSubgroup G
  let m : ℤ := k - Finset.univ.sum ks
  have hm : m ≠ 0 := sub_ne_zero.mpr hkne
  choose S_j C_j hS_fin hC_pos ht_cl hg_cl _ hbound1 using
    fun j : Fin l ↦ lemma1_zpow_of_isInterpolatingCircleSubgroup G α (hgs_mem j)
  let S : Set G := insert t (⋃ j : Fin l, S_j j)
  have hS_fin_all : S.Finite := (Set.finite_iUnion hS_fin).insert t
  have ht_S : t ∈ Subgroup.closure S := Subgroup.subset_closure (Set.mem_insert t _)
  have hS_sub : ∀ j : Fin l, S_j j ⊆ S :=
    fun j ↦ (Set.subset_iUnion S_j j).trans (Set.subset_insert t _)
  have hg_S : ∀ j : Fin l, gs j ∈ Subgroup.closure S :=
    fun j ↦ Subgroup.closure_mono (hS_sub j) (hg_cl j)
  let s : Fin l → ℤ := fun j ↦ ∑ i : Fin l with i ≤ j, ks i
  choose K_j hK_j using fun j : Fin l ↦
    exists_conj_zpow_mul_le_log (hC_pos j) (hS_sub j) (ht_cl j) (hg_cl j) (hbound1 j) (s j)
  obtain ⟨u, hu_strict, hu_ge2, hu_Ioo⟩ := exists_strictMono_nsmul_mem_Ioo hα
  refine Group.isDistortedElement_of_zpow_mul_le_log hS_fin_all ht_S hm hu_strict
    (C := ∑ j : Fin l, K_j j) (Filter.Eventually.of_forall fun i ↦ ?_)
  obtain ⟨β, hβ, hβ_eq⟩ := hu_Ioo i
  have hx_eq : circleSubgroupRot G (β : UnitAddCircle) = t ^ (u i : ℤ) := by
    rw [← hβ_eq, circleSubgroupRot_nsmul, zpow_natCast]
  have hword_i : (List.ofFn fun j : Fin l ↦ (t ^ (u i : ℤ)) ^ ks j * gs j).prod =
      (t ^ (u i : ℤ)) ^ k := by
    simpa only [hx_eq] using hprod β hβ
  have hconj_i := alternatingWord_conj_eq_zpow_sub hword_i
  have hpow_m : (t ^ (u i : ℤ)) ^ m = t ^ (m * (u i : ℤ)) := by
    rw [← zpow_mul, mul_comm]
  have hterm : (fun j : Fin l ↦
        (t ^ (u i : ℤ)) ^ (∑ r : Fin l with r ≤ j, ks r) * gs j *
          (t ^ (u i : ℤ)) ^ (-(∑ r : Fin l with r ≤ j, ks r))) =
      fun j : Fin l ↦
        t ^ ((u i : ℤ) * s j) * gs j * t ^ (-((u i : ℤ) * s j)) := by
    funext j
    simp only [s, ← zpow_mul, mul_neg]
  have hprod_eq : t ^ (m * (u i : ℤ)) =
      (List.ofFn fun j : Fin l ↦
        t ^ ((u i : ℤ) * s j) * gs j * t ^ (-((u i : ℤ) * s j))).prod := by
    rw [← hpow_m, ← hterm, hconj_i]
  have hL_mem : ∀ a ∈ List.ofFn (fun j : Fin l ↦
      t ^ ((u i : ℤ) * s j) * gs j * t ^ (-((u i : ℤ) * s j))), a ∈ Subgroup.closure S := by
    intro a ha
    rw [List.mem_ofFn] at ha
    obtain ⟨j, rfl⟩ := ha
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.zpow_mem _ ht_S _) (hg_S j))
      (Subgroup.zpow_mem _ ht_S _)
  have hlen_nat : Group.wordLength S (t ^ (m * (u i : ℤ))) ≤
      ∑ j : Fin l,
        Group.wordLength S (t ^ ((u i : ℤ) * s j) * gs j * t ^ (-((u i : ℤ) * s j))) := by
    rw [hprod_eq]
    calc Group.wordLength S
          (List.ofFn fun j : Fin l ↦
            t ^ ((u i : ℤ) * s j) * gs j * t ^ (-((u i : ℤ) * s j))).prod
        ≤ ((List.ofFn fun j : Fin l ↦
            t ^ ((u i : ℤ) * s j) * gs j * t ^ (-((u i : ℤ) * s j))).map
              (Group.wordLength S)).sum := wordLength_list_prod_le _ hL_mem
      _ = ∑ j : Fin l,
            Group.wordLength S (t ^ ((u i : ℤ) * s j) * gs j * t ^ (-((u i : ℤ) * s j))) := by
          rw [List.map_ofFn, List.sum_ofFn]
          rfl
  calc (Group.wordLength S (t ^ (m * (u i : ℤ))) : ℝ)
      ≤ ∑ j : Fin l,
          (Group.wordLength S (t ^ ((u i : ℤ) * s j) * gs j * t ^ (-((u i : ℤ) * s j))) : ℝ) := by
        exact_mod_cast hlen_nat
    _ ≤ ∑ j : Fin l, K_j j * Real.log (u i : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ hK_j j (u i) (hu_ge2 i)
    _ = (∑ j : Fin l, K_j j) * Real.log (u i : ℝ) := (Finset.sum_mul ..).symm

/-- Every rigid circle rotation `Papers.arxiv_2104_11973.circleSubgroupRot G α` of infinite
additive order (`addOrderOf α = 0`) is distorted in any interpolating circle subgroup `G`. -/
theorem isDistortedElement_circleSubgroupRot_of_addOrderOf_eq_zero
    (G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle)) [IsInterpolatingCircleSubgroup G]
    {α : UnitAddCircle} (hα : addOrderOf α = 0) :
    Group.IsDistortedElement (circleSubgroupRot G α) :=
  (isInfiniteOrderDistorted_circleSubgroupRot_of_addOrderOf_eq_zero G hα).2

private lemma addOrderOf_coe_eq_zero_of_irrational {α : ℝ} (hα : Irrational α) :
    addOrderOf (α : UnitAddCircle) = 0 := by
  rw [← AddCircle.denseRange_zsmul_iff, AddCircle.denseRange_zsmul_coe_iff, div_one]
  exact hα

/-- Every irrational circle rotation
`Papers.arxiv_2104_11973.circleSubgroupRot G (α : UnitAddCircle)` is infinite-order distorted
in any interpolating circle subgroup `G`. -/
theorem isInfiniteOrderDistorted_circleSubgroupRot_of_irrational
    (G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle)) [IsInterpolatingCircleSubgroup G]
    {α : ℝ} (hα : Irrational α) :
    Group.IsInfiniteOrderDistorted (circleSubgroupRot G (α : UnitAddCircle)) :=
  isInfiniteOrderDistorted_circleSubgroupRot_of_addOrderOf_eq_zero G
    (addOrderOf_coe_eq_zero_of_irrational hα)

/-- Every irrational circle rotation
`Papers.arxiv_2104_11973.circleSubgroupRot G (α : UnitAddCircle)` is distorted in any
interpolating circle subgroup `G`. -/
theorem isDistortedElement_circleSubgroupRot_of_irrational
    (G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle)) [IsInterpolatingCircleSubgroup G]
    {α : ℝ} (hα : Irrational α) :
    Group.IsDistortedElement (circleSubgroupRot G (α : UnitAddCircle)) :=
  (isInfiniteOrderDistorted_circleSubgroupRot_of_irrational G hα).2

end InterpolatingCircleSubgroupDistortion

section MainTheoremSpecializations

/-- Main Theorem for $\mathrm{PAff}_+(\mathbf{S}^1)$: every irrational rotation is infinite-order
distorted in `Dynamics.paffPosCircleSubgroup`. -/
theorem isInfiniteOrderDistorted_paffPosRotHomeo_of_irrational {α : ℝ} (hα : Irrational α) :
    Group.IsInfiniteOrderDistorted (paffPosRotHomeo (α : UnitAddCircle)) :=
  isInfiniteOrderDistorted_circleSubgroupRot_of_irrational paffPosCircleSubgroup hα

/-- Main Theorem for $\mathrm{PAff}_+(\mathbf{S}^1)$: every irrational rotation is distorted in
`Dynamics.paffPosCircleSubgroup`. -/
theorem isDistortedElement_paffPosRotHomeo_of_irrational {α : ℝ} (hα : Irrational α) :
    Group.IsDistortedElement (paffPosRotHomeo (α : UnitAddCircle)) :=
  (isInfiniteOrderDistorted_paffPosRotHomeo_of_irrational hα).2

/-- Relative subgroup form of the Main Theorem for $\mathrm{PAff}_+(\mathbf{S}^1)$: every
irrational rotation `Dynamics.circleRotHomeo (α : UnitAddCircle)` is distorted in
`Dynamics.paffPosCircleSubgroup`. -/
theorem isDistortedIn_paffPosCircleSubgroup_of_irrational {α : ℝ} (hα : Irrational α) :
    Group.IsDistortedIn paffPosCircleSubgroup (circleRotHomeo (α : UnitAddCircle)) :=
  Group.isDistortedIn_iff.mpr
    ⟨circleRotHomeo_mem_paffPosCircleSubgroup (α : UnitAddCircle),
      isDistortedElement_paffPosRotHomeo_of_irrational hα⟩

/-- Main Theorem for $\mathrm{Diff}_+^\infty(\mathbb{R}/\mathbb{Z})$: every irrational smooth
rotation is infinite-order distorted in `Dynamics.orientationPreservingDiffSubgroup`. -/
theorem isInfiniteOrderDistorted_orientationPreservingDiffSubgroup_of_irrational
    {α : ℝ} (hα : Irrational α) :
    Group.IsInfiniteOrderDistorted
      (⟨circleRotDiffeo (α : UnitAddCircle),
        circleRotDiffeo_mem_orientationPreservingDiffSubgroup (α : UnitAddCircle)⟩ :
        orientationPreservingDiffSubgroup) := by
  have hsm := isInfiniteOrderDistorted_circleSubgroupRot_of_irrational smoothPosHomeoSubgroup hα
  have hmap := hsm.map_injective orientationPreservingDiffMulEquiv.symm.toMonoidHom
    orientationPreservingDiffMulEquiv.symm.injective
  have heq : orientationPreservingDiffMulEquiv.symm.toMonoidHom
      (circleSubgroupRot smoothPosHomeoSubgroup (α : UnitAddCircle)) =
      ⟨circleRotDiffeo (α : UnitAddCircle),
        circleRotDiffeo_mem_orientationPreservingDiffSubgroup (α : UnitAddCircle)⟩ := by
    change orientationPreservingDiffMulEquiv.symm
      (circleSubgroupRot smoothPosHomeoSubgroup (α : UnitAddCircle)) = _
    rw [← orientationPreservingDiffMulEquiv_rot (α : UnitAddCircle), MulEquiv.symm_apply_apply]
  rwa [heq] at hmap

/-- Relative subgroup form of the Main Theorem for $\mathrm{Diff}_+^\infty(\mathbb{R}/\mathbb{Z})$:
every irrational smooth rotation `Dynamics.circleRotDiffeo (α : UnitAddCircle)` is distorted in
`Dynamics.orientationPreservingDiffSubgroup`. -/
theorem isDistortedIn_orientationPreservingDiffSubgroup_of_irrational {α : ℝ} (hα : Irrational α) :
    Group.IsDistortedIn orientationPreservingDiffSubgroup (circleRotDiffeo (α : UnitAddCircle)) :=
  Group.isDistortedIn_iff.mpr
    ⟨circleRotDiffeo_mem_orientationPreservingDiffSubgroup (α : UnitAddCircle),
      (isInfiniteOrderDistorted_orientationPreservingDiffSubgroup_of_irrational hα).2⟩

/-- Main Theorem for $\mathrm{Diff}^\infty(\mathbb{R}/\mathbb{Z})$: every irrational smooth circle
rotation is infinite-order distorted in `TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞`. -/
theorem isInfiniteOrderDistorted_circleRotDiffeo_of_irrational {α : ℝ} (hα : Irrational α) :
    Group.IsInfiniteOrderDistorted (circleRotDiffeo (α : UnitAddCircle)) :=
  (isInfiniteOrderDistorted_orientationPreservingDiffSubgroup_of_irrational hα).map_injective
    orientationPreservingDiffSubgroup.subtype orientationPreservingDiffSubgroup.subtype_injective

/-- Main Theorem for $\mathrm{Diff}^\infty(\mathbb{R}/\mathbb{Z})$: every irrational smooth circle
rotation is distorted in `TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞`. -/
theorem isDistortedElement_circleRotDiffeo_of_irrational {α : ℝ} (hα : Irrational α) :
    Group.IsDistortedElement (circleRotDiffeo (α : UnitAddCircle)) :=
  (isInfiniteOrderDistorted_circleRotDiffeo_of_irrational hα).2

/-- Main Theorem (`main.tex`, `arXiv:2104.11973v1`,
lines 194–196): every irrational rotation of $\mathbb{R}/\mathbb{Z}$ is infinite-order
distorted simultaneously in $\mathrm{PAff}_+(\mathbf{S}^1)$ (`Dynamics.paffPosCircleSubgroup`)
and in $\mathrm{Diff}^\infty(\mathbb{R}/\mathbb{Z})$ (`TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞`). -/
theorem irrational_rotations_distorted :
    (∀ α : ℝ, Irrational α →
      Group.IsInfiniteOrderDistorted (paffPosRotHomeo (α : UnitAddCircle))) ∧
    (∀ α : ℝ, Irrational α →
      Group.IsInfiniteOrderDistorted (circleRotDiffeo (α : UnitAddCircle))) :=
  ⟨fun _ hα ↦ isInfiniteOrderDistorted_paffPosRotHomeo_of_irrational hα,
    fun _ hα ↦ isInfiniteOrderDistorted_circleRotDiffeo_of_irrational hα⟩

private lemma exists_fg_subgroup_tendsto_wordDist_div_zero_of_isDistortedElement
    {H₀ : Type*} [Group H₀] {g : H₀} (hg : Group.IsDistortedElement g) :
    ∃ (H : Subgroup H₀), H.FG ∧ ∃ hmem : g ∈ H,
      ∀ S : Set H, S.Finite → Subgroup.closure S = ⊤ →
        Filter.Tendsto
          (fun n : ℕ ↦ Group.wordDist S (⟨g, hmem⟩ ^ n) 1 / (n : ℝ))
          Filter.atTop (𝓝 0) := by
  obtain ⟨H, hFG, hmem, hτ⟩ := (Group.isDistortedElement_iff_exists_fg_subgroup g).mp hg
  refine ⟨H, hFG, hmem, fun S hS hgen ↦ ?_⟩
  have hcl : (⟨g, hmem⟩ : H) ∈ Subgroup.closure S := hgen ▸ Subgroup.mem_top _
  have htend := Group.tendsto_wordTranslationLength hcl
  rw [hτ S hS hgen] at htend
  simpa only [wordDist_one_eq_wordLength] using htend

/-- Direct Gromov word-metric formulation of the Main Theorem in $\mathrm{PAff}_+(\mathbf{S}^1)$:
for every irrational $\alpha$, there exists a finitely generated subgroup $H \le
\mathrm{PAff}_+(\mathbf{S}^1)$ containing $T_\alpha$ such that
$\lim_{n \to \infty} d_S(T_\alpha^n, 1) / n = 0$ for every finite generating set $S$ of $H$. -/
theorem exists_fg_subgroup_tendsto_wordDist_div_zero_paffPos {α : ℝ} (hα : Irrational α) :
    ∃ (H : Subgroup paffPosCircleSubgroup), H.FG ∧
      ∃ hmem : paffPosRotHomeo (α : UnitAddCircle) ∈ H,
        ∀ S : Set H, S.Finite → Subgroup.closure S = ⊤ →
          Filter.Tendsto
            (fun n : ℕ ↦
              Group.wordDist S (⟨paffPosRotHomeo (α : UnitAddCircle), hmem⟩ ^ n) 1 / (n : ℝ))
            Filter.atTop (𝓝 0) :=
  exists_fg_subgroup_tendsto_wordDist_div_zero_of_isDistortedElement
    (isDistortedElement_paffPosRotHomeo_of_irrational hα)

/-- Direct Gromov word-metric formulation of the Main Theorem in
$\mathrm{Diff}^\infty(\mathbb{R}/\mathbb{Z})$: for every irrational $\alpha$, there exists a
finitely generated subgroup $H \le \mathrm{Diff}^\infty(\mathbb{R}/\mathbb{Z})$ containing
$T_\alpha$ such that $\lim_{n \to \infty} d_S(T_\alpha^n, 1) / n = 0$ for every finite generating
set $S$ of $H$. -/
theorem exists_fg_subgroup_tendsto_wordDist_div_zero_diff {α : ℝ} (hα : Irrational α) :
    ∃ (H : Subgroup (TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞)), H.FG ∧
      ∃ hmem : circleRotDiffeo (α : UnitAddCircle) ∈ H,
        ∀ S : Set H, S.Finite → Subgroup.closure S = ⊤ →
          Filter.Tendsto
            (fun n : ℕ ↦
              Group.wordDist S (⟨circleRotDiffeo (α : UnitAddCircle), hmem⟩ ^ n) 1 / (n : ℝ))
            Filter.atTop (𝓝 0) :=
  exists_fg_subgroup_tendsto_wordDist_div_zero_of_isDistortedElement
    (isDistortedElement_circleRotDiffeo_of_irrational hα)

end MainTheoremSpecializations

section Witnesses

private lemma zpow_injective_of_addOrderOf_eq_zero {H : Type*} [Group H]
    (rot : UnitAddCircle → H) (hinj : Function.Injective rot)
    (hzsmul : ∀ (k : ℤ) (α : UnitAddCircle), rot (k • α) = rot α ^ k)
    (hzero : rot 0 = 1) {α : UnitAddCircle} (hord : addOrderOf α = 0) :
    Function.Injective (fun k : ℤ ↦ rot α ^ k) := by
  intro k₁ k₂ hk
  dsimp only at hk
  have hdiff : rot α ^ (k₁ - k₂) = 1 := by
    rw [zpow_sub, hk, mul_inv_cancel]
  have hrot : rot ((k₁ - k₂) • α) = rot 0 := by
    rw [hzsmul, hzero]
    exact hdiff
  have hsmul : (k₁ - k₂) • α = 0 := hinj hrot
  have hnat : (k₁ - k₂).natAbs • α = 0 := by
    rcases Int.natAbs_eq (k₁ - k₂) with h | h
    · rw [← natCast_zsmul, ← h, hsmul]
    · have hneg : (-(k₁ - k₂)) • α = 0 := by rw [neg_zsmul, hsmul, neg_zero]
      have hmn : (-(k₁ - k₂) : ℤ) = ((k₁ - k₂).natAbs : ℤ) := by omega
      rw [← natCast_zsmul, ← hmn, hneg]
  have hnat0 : (k₁ - k₂).natAbs = 0 := by
    by_contra hne
    exact (addOrderOf_eq_zero_iff'.mp hord _ (Nat.pos_of_ne_zero hne)) hnat
  omega

private lemma not_isDistortedIn_zpowers_of_zpow_injective {H : Type*} [Group H] {g : H}
    (hinj : Function.Injective (fun k : ℤ ↦ g ^ k)) :
    ¬ Group.IsDistortedIn (Subgroup.zpowers g) g := by
  intro hdist
  obtain ⟨hmem, hdist_el⟩ := Group.isDistortedIn_iff.mp hdist
  let expOf : Subgroup.zpowers g → ℤ :=
    fun x ↦ Classical.choose (Subgroup.mem_zpowers_iff.mp x.2)
  have hexp_spec : ∀ x : Subgroup.zpowers g, g ^ expOf x = x.1 :=
    fun x ↦ Classical.choose_spec (Subgroup.mem_zpowers_iff.mp x.2)
  have hexp_one : expOf 1 = 0 := hinj (by dsimp only; rw [hexp_spec 1, zpow_zero]; rfl)
  have hexp_mul : ∀ x y : Subgroup.zpowers g, expOf (x * y) = expOf x + expOf y := fun x y ↦
    hinj (by dsimp only; rw [hexp_spec (x * y), zpow_add, hexp_spec x, hexp_spec y]; rfl)
  have hexp_g : expOf ⟨g, hmem⟩ = 1 :=
    hinj (by dsimp only; rw [hexp_spec ⟨g, hmem⟩, zpow_one])
  let φ : Subgroup.zpowers g →* Multiplicative ℝ :=
    { toFun := fun x ↦ Multiplicative.ofAdd (expOf x : ℝ)
      map_one' := by simp [hexp_one]
      map_mul' := fun x y ↦ by rw [hexp_mul, Int.cast_add, ofAdd_add] }
  have hφg : Multiplicative.toAdd (φ ⟨g, hmem⟩) ≠ 0 := by
    simp [φ, hexp_g]
  exact Group.not_isDistortedElement_of_hom_multiplicative_real φ hφg hdist_el

/-- Positive witness in $\mathrm{PAff}_+(\mathbf{S}^1)$: rotation by $\sqrt{2}$ is infinite-order
distorted in `Dynamics.paffPosCircleSubgroup`. -/
theorem isInfiniteOrderDistorted_paffPosRotHomeo_sqrt_two :
    Group.IsInfiniteOrderDistorted (paffPosRotHomeo ((Real.sqrt 2 : ℝ) : UnitAddCircle)) :=
  isInfiniteOrderDistorted_circleSubgroupRot_of_addOrderOf_eq_zero paffPosCircleSubgroup
    AddCircle.addOrderOf_sqrt_two_unitAddCircle

/-- Positive witness in $\mathrm{Diff}^\infty(\mathbb{R}/\mathbb{Z})$: smooth rotation by
$\sqrt{2}$ is infinite-order distorted in `TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞`. -/
theorem isInfiniteOrderDistorted_circleRotDiffeo_sqrt_two :
    Group.IsInfiniteOrderDistorted (circleRotDiffeo ((Real.sqrt 2 : ℝ) : UnitAddCircle)) :=
  isInfiniteOrderDistorted_circleRotDiffeo_of_irrational irrational_sqrt_two

/-- Negative separation witness in $\mathrm{PAff}_+(\mathbf{S}^1)$: although rotation by
$\sqrt{2}$ is infinite-order distorted in `Dynamics.paffPosCircleSubgroup`, it is not
distorted inside its own cyclic subgroup `Subgroup.zpowers` of
`Papers.arxiv_2104_11973.paffPosRotHomeo ((Real.sqrt 2 : ℝ) : UnitAddCircle)`. -/
theorem not_isDistortedIn_zpowers_paffPosRotHomeo_sqrt_two :
    ¬ Group.IsDistortedIn
      (Subgroup.zpowers (paffPosRotHomeo ((Real.sqrt 2 : ℝ) : UnitAddCircle)))
      (paffPosRotHomeo ((Real.sqrt 2 : ℝ) : UnitAddCircle)) :=
  not_isDistortedIn_zpowers_of_zpow_injective
    (zpow_injective_of_addOrderOf_eq_zero paffPosRotHomeo paffPosRotHomeo_injective
      paffPosRotHomeo_zsmul paffPosRotHomeo_zero AddCircle.addOrderOf_sqrt_two_unitAddCircle)

/-- Negative separation witness in $\mathrm{Diff}^\infty(\mathbb{R}/\mathbb{Z})$: although smooth
rotation by $\sqrt{2}$ is infinite-order distorted in `TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞`, it is
not distorted inside its own cyclic subgroup `Subgroup.zpowers` of
`Dynamics.circleRotDiffeo ((Real.sqrt 2 : ℝ) : UnitAddCircle)`. -/
theorem not_isDistortedIn_zpowers_circleRotDiffeo_sqrt_two :
    ¬ Group.IsDistortedIn
      (Subgroup.zpowers (circleRotDiffeo ((Real.sqrt 2 : ℝ) : UnitAddCircle)))
      (circleRotDiffeo ((Real.sqrt 2 : ℝ) : UnitAddCircle)) :=
  not_isDistortedIn_zpowers_of_zpow_injective
    (zpow_injective_of_addOrderOf_eq_zero circleRotDiffeo circleRotDiffeo_injective
      circleRotDiffeo_zsmul circleRotDiffeo_zero AddCircle.addOrderOf_sqrt_two_unitAddCircle)

end Witnesses

end Papers.arxiv_2104_11973
