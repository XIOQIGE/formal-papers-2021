module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. V. Dedania, J. G. Patel, "The Operator
   Norm on Weighted Discrete Semigroup Algebras $\ell^1(S, \omega)$", arXiv:2103.14478,
   https://arxiv.org/abs/2103.14478. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_14478.OperatorNormFProperty

import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Ordered Semigroups and Dense Subsemigroups of $\mathbb{R}_+^\bullet$ (Corollary 2.7)

This module formalizes Corollary 2.7(i)–(ii) together with a repaired form and
counterexample for the regularity conclusion of Corollary 2.7(ii) from Section 2
(lines 234–254) of Dedania and Patel (`arXiv:2103.14478`).

## Main declarations

* `Papers.arxiv_2103_14478.hasFProperty_of_monotone_ratio`,
  `Papers.arxiv_2103_14478.hasFProperty_of_antitone_ratio`: Corollary 2.7(i) for
  totally ordered semigroups when $s \mapsto \omega(ts)/\omega(s)$ is monotone or antitone.
* `Papers.arxiv_2103_14478.nextWeight_eq_of_le_limsup`,
  `Papers.arxiv_2103_14478.regularNormedAlgebra_of_le_limsup_of_hasFProperty`,
  `Papers.arxiv_2103_14478.hasFProperty_of_le_liminf`,
  `Papers.arxiv_2103_14478.regularNormedAlgebra_of_le_liminf`: the identity
  $\widetilde{\omega}_1 = \omega$ from Corollary 2.7(ii), its repaired regularity
  with `HasFProperty`, and the repaired $\liminf$ version.
* `Papers.arxiv_2103_14478.cor20_ii_counterexample`: an explicit $\{1, 2, 4\}$-valued
  semigroup weight on $(0, \infty)$ satisfying $\omega(s) \le \limsup_{t \to 0^+}
  \omega(s + t)/\omega(t)$ and $\widetilde{\omega}_1 = \omega$, yet failing `HasFProperty` and
  `RegularNormedAlgebra`.

## Source correspondence

* `Latest_Draft_HVD+JGP.tex` (lines 234–254):
  * Corollary 2.7(i) (`\label{20}`, line 238): `hasFProperty_of_monotone_ratio`,
    `hasFProperty_of_antitone_ratio`.
  * Corollary 2.7(ii) (`\label{20}`, line 239): `nextWeight_eq_of_le_limsup` (for
    $\widetilde{\omega}_1 = \omega$), `regularNormedAlgebra_of_le_limsup_of_hasFProperty`,
    `regularNormedAlgebra_of_le_liminf`, `cor20_ii_counterexample`.

## Formalization Notes

* Lines 239, 252–254 (Corollary 2.7(ii)): Showing
  $\widetilde{\omega}_1 = \omega$ is insufficient to conclude that $\|\cdot\|_\omega$ is regular on
  $\ell^1(S, \omega)$; Theorem 2.5(iv) (`\label{17}`) also requires the F-property.
  `cor20_ii_counterexample` exhibits a $\{1, 2, 4\}$-valued weight on $(0, \infty)$ obeying
  $\omega(s) \le \limsup_{t \to 0^+} \omega(s + t)/\omega(t)$ and $\widetilde{\omega}_1 = \omega$
  for which `HasFProperty` fails and $\|\delta_{s_1} + \delta_{s_2}\|_{\omega\mathrm{op}} \le 6 <
  8 = \|\delta_{s_1} + \delta_{s_2}\|_\omega$. Regularity holds when `HasFProperty` is added or
  $\limsup$ is strengthened to $\liminf$.
-/

public section

noncomputable section

open Filter Set Topology
open DiscreteConvolution

namespace Papers.arxiv_2103_14478

/-! ### Corollary 2.7(i): Ordered semigroups -/

section OrderedSemigroup

/-- Increasing-ratio criterion for the F-property: if `S` is a nonempty totally ordered
semigroup and `s ↦ ω (t * s) / ω s` is monotone for every `t : S`, then `ω` has the F-property. -/
theorem hasFProperty_of_monotone_ratio {S : Type*} [Semigroup S] [LinearOrder S] [Nonempty S]
    {ω : S → ℝ} (hω : IsSemigroupWeight ω)
    (hmono : ∀ t : S, Monotone (fun s : S ↦ ω (t * s) / ω s)) : HasFProperty ω := by
  classical
  rw [hasFProperty_iff]
  intro u r hr
  induction u using Finset.induction_on with
  | empty =>
    obtain ⟨s₀⟩ := ‹Nonempty S›
    exact ⟨s₀, fun t ht ↦ False.elim (Finset.notMem_empty t ht)⟩
  | @insert t u _ ih =>
    obtain ⟨s₁, hs₁⟩ := ih
    have hlt_sup : r * nextWeight ω t < nextWeight ω t :=
      mul_lt_of_lt_one_left (nextWeight_pos hω t) hr
    have hb : (Set.range fun s : S ↦ ω (t * s) / ω s).Nonempty :=
      ⟨ω (t * s₁) / ω s₁, s₁, rfl⟩
    obtain ⟨_, ⟨s₂, rfl⟩, hs₂⟩ := exists_lt_of_lt_csSup hb hlt_sup
    refine ⟨max s₁ s₂, fun a ha ↦ ?_⟩
    simp only [Finset.mem_insert] at ha
    rcases ha with rfl | hau
    · exact hs₂.le.trans (hmono a (le_max_right s₁ s₂))
    · exact (hs₁ a hau).trans (hmono a (le_max_left s₁ s₂))

/-- Decreasing-ratio criterion for the F-property: if `S` is a nonempty totally ordered
semigroup and `s ↦ ω (t * s) / ω s` is antitone for every `t : S`, then `ω` has the F-property. -/
theorem hasFProperty_of_antitone_ratio {S : Type*} [Semigroup S] [LinearOrder S] [Nonempty S]
    {ω : S → ℝ} (hω : IsSemigroupWeight ω)
    (hanti : ∀ t : S, Antitone (fun s : S ↦ ω (t * s) / ω s)) : HasFProperty ω := by
  classical
  rw [hasFProperty_iff]
  intro u r hr
  induction u using Finset.induction_on with
  | empty =>
    obtain ⟨s₀⟩ := ‹Nonempty S›
    exact ⟨s₀, fun t ht ↦ False.elim (Finset.notMem_empty t ht)⟩
  | @insert t u _ ih =>
    obtain ⟨s₁, hs₁⟩ := ih
    have hlt_sup : r * nextWeight ω t < nextWeight ω t :=
      mul_lt_of_lt_one_left (nextWeight_pos hω t) hr
    have hb : (Set.range fun s : S ↦ ω (t * s) / ω s).Nonempty :=
      ⟨ω (t * s₁) / ω s₁, s₁, rfl⟩
    obtain ⟨_, ⟨s₂, rfl⟩, hs₂⟩ := exists_lt_of_lt_csSup hb hlt_sup
    refine ⟨min s₁ s₂, fun a ha ↦ ?_⟩
    simp only [Finset.mem_insert] at ha
    rcases ha with rfl | hau
    · exact hs₂.le.trans (hanti a (min_le_right s₁ s₂))
    · exact (hs₁ a hau).trans (hanti a (min_le_left s₁ s₂))

end OrderedSemigroup

/-! ### Corollary 2.7(ii): Dense subsemigroups of `(0, ∞)` and counterexample -/

section DensePositiveSubsemigroup

private theorem neBot_comap_nhdsWithin_Ioi {S : AddSubsemigroup ℝ}
    (hS_dense : Set.Ioi (0 : ℝ) ⊆ closure (S : Set ℝ)) :
    (Filter.comap ((↑) : S → ℝ) (𝓝[>] (0 : ℝ))).NeBot := by
  rw [Filter.comap_neBot_iff]
  intro t ht
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at ht
  obtain ⟨u, hu, hu_sub⟩ := ht
  rw [Metric.mem_nhds_iff] at hu
  obtain ⟨ε, hε, hball⟩ := hu
  have hmem_clos : (ε / 2 : ℝ) ∈ closure (S : Set ℝ) := hS_dense (half_pos hε)
  rw [Metric.mem_closure_iff] at hmem_clos
  obtain ⟨y, hyS, hy_dist⟩ := hmem_clos (ε / 2) (half_pos hε)
  rw [Real.dist_eq, abs_lt] at hy_dist
  have hy_pos : (0 : ℝ) < y := by linarith
  have hy_lt : y < ε := by linarith
  refine ⟨⟨y, hyS⟩, hu_sub ⟨?_, hy_pos⟩⟩
  refine hball ?_
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy_pos]
  exact hy_lt

/-- Fixed-point weight identity for dense subsemigroups of `(0, ∞)`: if `S` is a dense
subsemigroup of `(0, ∞)` with semigroup weight `ω` satisfying
$\omega(s) \le \limsup_{t \to 0^+} \omega(s + t)/\omega(t)$ for all `s ∈ S`, then
$\widetilde{\omega}_1 = \omega$. -/
theorem nextWeight_eq_of_le_limsup {S : AddSubsemigroup ℝ}
    (hS_dense : Set.Ioi (0 : ℝ) ⊆ closure (S : Set ℝ))
    {ω : S → ℝ} (hω : IsSemigroupWeight (fun x : Multiplicative S ↦ ω x.toAdd))
    (hlim : ∀ s : S,
      ω s ≤ Filter.limsup (fun t : S ↦ ω (s + t) / ω t)
        (Filter.comap ((↑) : S → ℝ) (𝓝[>] (0 : ℝ))))
    (x : Multiplicative S) :
    nextWeight (fun y : Multiplicative S ↦ ω y.toAdd) x = ω x.toAdd := by
  have _ : (Filter.comap ((↑) : S → ℝ) (𝓝[>] (0 : ℝ))).NeBot :=
    neBot_comap_nhdsWithin_Ioi hS_dense
  let s : S := x.toAdd
  let ω' : Multiplicative S → ℝ := fun y ↦ ω y.toAdd
  refine le_antisymm (nextWeight_le hω x) ?_
  refine (hlim s).trans ?_
  refine Filter.limsup_le_of_le ?_ (Eventually.of_forall fun t ↦ ?_)
  · refine IsBoundedUnder.isCoboundedUnder_le ⟨0, ?_⟩
    rw [Filter.eventually_map]
    refine Eventually.of_forall fun t ↦ ?_
    have ht_pos : 0 < ω' (Multiplicative.ofAdd t) := hω.pos _
    have hst_pos : 0 < ω' (Multiplicative.ofAdd (s + t)) := hω.pos _
    exact div_nonneg hst_pos.le ht_pos.le
  · exact div_le_nextWeight hω x (Multiplicative.ofAdd t)

/-- Regularity on a dense subsemigroup of `(0, ∞)` under the $\limsup$ lower bound together with
the F-property. -/
theorem regularNormedAlgebra_of_le_limsup_of_hasFProperty {S : AddSubsemigroup ℝ}
    (hS_dense : Set.Ioi (0 : ℝ) ⊆ closure (S : Set ℝ))
    {ω : S → ℝ} (hω : IsSemigroupWeight (fun x : Multiplicative S ↦ ω x.toAdd))
    (hlim : ∀ s : S,
      ω s ≤ Filter.limsup (fun t : S ↦ ω (s + t) / ω t)
        (Filter.comap ((↑) : S → ℝ) (𝓝[>] (0 : ℝ))))
    (hF : HasFProperty (fun x : Multiplicative S ↦ ω x.toAdd)) :
    RegularNormedAlgebra ℂ
      (WeightedSemigroupAlgebra ℂ (fun x : Multiplicative S ↦ ω x.toAdd) hω) :=
  regularNormedAlgebra_of_hasFProperty hω hF
    (nextWeight_eq_of_le_limsup hS_dense hω hlim)

/-- On a dense subsemigroup of `(0, ∞)`, the strengthened bound
$\omega(s) \le \liminf_{t \to 0^+} \omega(s + t)/\omega(t)$ implies the F-property directly. -/
theorem hasFProperty_of_le_liminf {S : AddSubsemigroup ℝ}
    (hS_dense : Set.Ioi (0 : ℝ) ⊆ closure (S : Set ℝ))
    {ω : S → ℝ} (hω : IsSemigroupWeight (fun x : Multiplicative S ↦ ω x.toAdd))
    (hlim : ∀ s : S,
      ω s ≤ Filter.liminf (fun t : S ↦ ω (s + t) / ω t)
        (Filter.comap ((↑) : S → ℝ) (𝓝[>] (0 : ℝ)))) :
    HasFProperty (fun x : Multiplicative S ↦ ω x.toAdd) := by
  let ω' : Multiplicative S → ℝ := fun y ↦ ω y.toAdd
  let F := Filter.comap ((↑) : S → ℝ) (𝓝[>] (0 : ℝ))
  have _ : F.NeBot := neBot_comap_nhdsWithin_Ioi hS_dense
  have hnext : ∀ x : Multiplicative S, nextWeight ω' x = ω' x := by
    intro x
    refine le_antisymm (nextWeight_le hω x) ?_
    refine (hlim x.toAdd).trans ?_
    refine Filter.liminf_le_of_frequently_le ?_ ?_
    · exact Eventually.frequently (Eventually.of_forall fun t ↦
        div_le_nextWeight hω x (Multiplicative.ofAdd t))
    · refine ⟨0, ?_⟩
      rw [Filter.eventually_map]
      exact Eventually.of_forall fun t ↦ div_nonneg (hω.pos _).le (hω.pos _).le
  rw [hasFProperty_iff]
  intro u r hr
  have hev : ∀ᶠ t : S in F, ∀ a ∈ u, r * nextWeight ω' a ≤ ω' (a * Multiplicative.ofAdd t) /
      ω' (Multiplicative.ofAdd t) := by
    refine Filter.eventually_all_finset u |>.mpr fun a _ ↦ ?_
    have hlt : r * ω a.toAdd <
        Filter.liminf (fun t : S ↦ ω (a.toAdd + t) / ω t) F := by
      calc r * ω a.toAdd < 1 * ω a.toAdd :=
            mul_lt_mul_of_pos_right hr (hω.pos a)
        _ = ω a.toAdd := one_mul _
        _ ≤ Filter.liminf (fun t : S ↦ ω (a.toAdd + t) / ω t) F := hlim a.toAdd
    have hbdd : F.IsBoundedUnder (· ≥ ·) (fun t : S ↦ ω (a.toAdd + t) / ω t) := by
      refine ⟨0, ?_⟩
      rw [Filter.eventually_map]
      exact Eventually.of_forall fun t ↦ div_nonneg (hω.pos _).le (hω.pos _).le
    filter_upwards [Filter.eventually_lt_of_lt_liminf hlt hbdd] with t ht
    rw [hnext a]
    exact ht.le
  obtain ⟨t, ht⟩ := hev.exists
  exact ⟨Multiplicative.ofAdd t, ht⟩

/-- On a dense subsemigroup of `(0, ∞)`, if $\omega(s) \le \liminf_{t \to 0^+}
\omega(s+t)/\omega(t)$ for all `s ∈ S`, then $\ell^1(S, \omega)$ is a regular normed algebra. -/
theorem regularNormedAlgebra_of_le_liminf {S : AddSubsemigroup ℝ}
    (hS_dense : Set.Ioi (0 : ℝ) ⊆ closure (S : Set ℝ))
    {ω : S → ℝ} (hω : IsSemigroupWeight (fun x : Multiplicative S ↦ ω x.toAdd))
    (hlim : ∀ s : S,
      ω s ≤ Filter.liminf (fun t : S ↦ ω (s + t) / ω t)
        (Filter.comap ((↑) : S → ℝ) (𝓝[>] (0 : ℝ)))) :
    RegularNormedAlgebra ℂ
      (WeightedSemigroupAlgebra ℂ (fun x : Multiplicative S ↦ ω x.toAdd) hω) := by
  refine regularNormedAlgebra_of_hasFProperty hω
    (hasFProperty_of_le_liminf hS_dense hω hlim) fun x ↦ ?_
  refine le_antisymm (nextWeight_le hω x) ?_
  have _ : (Filter.comap ((↑) : S → ℝ) (𝓝[>] (0 : ℝ))).NeBot :=
    neBot_comap_nhdsWithin_Ioi hS_dense
  refine (hlim x.toAdd).trans (Filter.liminf_le_of_frequently_le ?_ ?_)
  · exact Eventually.frequently (Eventually.of_forall fun t ↦
      div_le_nextWeight hω x (Multiplicative.ofAdd t))
  · refine ⟨0, ?_⟩
    rw [Filter.eventually_map]
    exact Eventually.of_forall fun t ↦ div_nonneg (hω.pos _).le (hω.pos _).le

private theorem exists_four_pos_basis_elts :
    ∃ (i₁ i₂ i₃ i₄ : Module.Basis.ofVectorSpaceIndex ℚ ℝ),
      i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₁ ≠ i₄ ∧ i₂ ≠ i₃ ∧ i₂ ≠ i₄ ∧ i₃ ≠ i₄ := by
  let I := Module.Basis.ofVectorSpaceIndex ℚ ℝ
  have hinf : Infinite I := by
    refine not_finite_iff_infinite.mp fun hfin ↦ ?_
    let b := Module.Basis.ofVectorSpace ℚ ℝ
    let e : ℝ ≃ (I → ℚ) := b.repr.toEquiv.trans (@Finsupp.equivFunOnFinite I ℚ _ hfin)
    have hcnt : Countable ℝ := e.countable_iff.mpr inferInstance
    exact Cardinal.not_countable_real (Set.countable_univ_iff.mpr hcnt)
  obtain ⟨i₁⟩ := (inferInstance : Nonempty I)
  obtain ⟨i₂, hi₂⟩ := exists_ne i₁
  have ⟨i₃, hi₃⟩ := Infinite.exists_notMem_finset ({i₁, i₂} : Finset I)
  have ⟨i₄, hi₄⟩ := Infinite.exists_notMem_finset ({i₁, i₂, i₃} : Finset I)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi₃ hi₄
  exact ⟨i₁, i₂, i₃, i₄, hi₂.symm, fun h ↦ hi₃.1 h.symm, fun h ↦ hi₄.1 h.symm,
    fun h ↦ hi₃.2 h.symm, fun h ↦ hi₄.2.1 h.symm, fun h ↦ hi₄.2.2 h.symm⟩

private theorem addSubsemigroup_Ioi_dense :
    let S : AddSubsemigroup ℝ :=
      { carrier := Set.Ioi 0
        add_mem' ha hb := add_pos ha hb }
    Set.Ioi (0 : ℝ) ⊆ closure (S : Set ℝ) :=
  fun _ hx ↦ subset_closure hx

/-- Counterexample showing that $\omega(s) \le \limsup_{t \to 0^+} \omega(s + t)/\omega(t)$ on a
dense subsemigroup of `(0, ∞)` does not imply regularity: on `S = (0, ∞)`, there exists a
$\{1, 2, 4\}$-valued semigroup weight $\omega$ satisfying
$\omega(s) \le \limsup_{t \to 0^+} \omega(s + t)/\omega(t)$ and $\widetilde{\omega}_1 = \omega$
everywhere, yet $\omega$ fails the F-property,
$\|\delta_{s_1} + \delta_{s_2}\|_{\omega\mathrm{op}} \le 6 < 8 =
\|\delta_{s_1} + \delta_{s_2}\|_\omega$, and $\ell^1((0, \infty), \omega)$ is not a
`RegularNormedAlgebra`. -/
theorem cor20_ii_counterexample :
    let S : AddSubsemigroup ℝ :=
      { carrier := Set.Ioi 0
        add_mem' ha hb := add_pos ha hb }
    ∃ (ω : S → ℝ) (hω : IsSemigroupWeight (fun x : Multiplicative S ↦ ω x.toAdd)),
      (∀ s : S, ω s ≤ Filter.limsup (fun t : S ↦ ω (s + t) / ω t)
        (Filter.comap ((↑) : S → ℝ) (𝓝[>] (0 : ℝ)))) ∧
      (∀ x : Multiplicative S,
        nextWeight (fun y : Multiplicative S ↦ ω y.toAdd) x = ω x.toAdd) ∧
      ¬ HasFProperty (fun x : Multiplicative S ↦ ω x.toAdd) ∧
      (∃ g : WeightedSemigroupAlgebra ℂ (fun x : Multiplicative S ↦ ω x.toAdd) hω,
        ‖ContinuousLinearMap.mul ℂ
          (WeightedSemigroupAlgebra ℂ (fun x : Multiplicative S ↦ ω x.toAdd) hω) g‖ <
          ‖g‖) ∧
      ¬ RegularNormedAlgebra ℂ
        (WeightedSemigroupAlgebra ℂ (fun x : Multiplicative S ↦ ω x.toAdd) hω) := by
  classical
  let S : AddSubsemigroup ℝ :=
    { carrier := Set.Ioi 0
      add_mem' ha hb := add_pos ha hb }
  have hS_dense : Set.Ioi (0 : ℝ) ⊆ closure (S : Set ℝ) := addSubsemigroup_Ioi_dense
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  obtain ⟨i₁, i₂, i₃, i₄, h12, h13, h14, h23, h24, h34⟩ := exists_four_pos_basis_elts
  let sgn : Module.Basis.ofVectorSpaceIndex ℚ ℝ → ℚ := fun i ↦ if 0 < (i : ℝ) then 1 else -1
  let e : Module.Basis.ofVectorSpaceIndex ℚ ℝ → ℝ := fun i ↦ (sgn i : ℝ) * (i : ℝ)
  have he_pos : ∀ i, 0 < e i := fun i ↦ by
    have hne : (i : ℝ) ≠ 0 := by
      rw [← Module.Basis.ofVectorSpace_apply_self ℚ ℝ i]
      exact b.ne_zero i
    dsimp only [e, sgn]
    split_ifs with h
    · simpa using h
    · push Not at h
      have hlt : (i : ℝ) < 0 := lt_of_le_of_ne h hne
      simpa using neg_pos.mpr hlt
  let c : Module.Basis.ofVectorSpaceIndex ℚ ℝ → (ℝ →ₗ[ℚ] ℚ) :=
    fun i ↦ (sgn i) • b.coord i
  have hc_apply : ∀ i x, c i x = sgn i * b.coord i x := fun _ _ ↦ rfl
  have hc_e_self : ∀ i, c i (e i) = 1 := fun i ↦ by
    dsimp only [e]
    rw [hc_apply, show (sgn i : ℝ) * (i : ℝ) = (sgn i : ℚ) • b i by
      rw [Rat.smul_def, Module.Basis.ofVectorSpace_apply_self]]
    rw [map_smul, smul_eq_mul, Module.Basis.coord_apply, b.repr_self, Finsupp.single_eq_same]
    dsimp only [sgn]
    split_ifs <;> norm_num
  have hc_e_ne : ∀ {i j}, i ≠ j → c i (e j) = 0 := fun {i j} hij ↦ by
    dsimp only [e]
    rw [hc_apply, show (sgn j : ℝ) * (j : ℝ) = (sgn j : ℚ) • b j by
      rw [Rat.smul_def, Module.Basis.ofVectorSpace_apply_self]]
    rw [map_smul, smul_eq_mul, Module.Basis.coord_apply, b.repr_self,
      Finsupp.single_eq_of_ne hij]
    ring
  let Z : ℝ → Prop := fun x ↦
    (∀ i, i ≠ i₃ → i ≠ i₄ → b.coord i x = 0) ∧ 0 ≤ c i₃ x ∧ 0 ≤ c i₄ x
  let Wmid : ℝ → Prop := fun x ↦
    ¬ Z x ∧ ((c i₁ x ≤ 0 ∨ 0 < c i₄ x) ∧ (c i₂ x ≤ 0 ∨ 0 < c i₃ x))
  let ω₀ : ℝ → ℝ := fun x ↦ if Z x then 1 else if Wmid x then 2 else 4
  let ω : S → ℝ := fun x ↦ ω₀ x.1
  have hZ_add : ∀ x y, Z x → Z y → Z (x + y) := fun x y hx hy ↦ by
    refine ⟨fun i hi3 hi4 ↦ ?_, ?_, ?_⟩
    · rw [map_add, hx.1 i hi3 hi4, hy.1 i hi3 hi4, add_zero]
    · rw [map_add]; exact add_nonneg hx.2.1 hy.2.1
    · rw [map_add]; exact add_nonneg hx.2.2 hy.2.2
  have hZ_pos_coord : ∀ {x : ℝ}, 0 < x → Z x → 0 < c i₃ x ∨ 0 < c i₄ x :=
    fun {x} hx_pos hZx ↦ by
      by_contra hnone
      push Not at hnone
      have hc3 : c i₃ x = 0 := le_antisymm hnone.1 hZx.2.1
      have hc4 : c i₄ x = 0 := le_antisymm hnone.2 hZx.2.2
      have hcoord0 : ∀ i, b.coord i x = 0 := fun i ↦ by
        by_cases hi3 : i = i₃
        · subst hi3
          have hs : sgn i ≠ 0 := by dsimp only [sgn]; split_ifs <;> norm_num
          rw [hc_apply] at hc3
          exact (mul_eq_zero.mp hc3).resolve_left hs
        · by_cases hi4 : i = i₄
          · subst hi4
            have hs : sgn i ≠ 0 := by dsimp only [sgn]; split_ifs <;> norm_num
            rw [hc_apply] at hc4
            exact (mul_eq_zero.mp hc4).resolve_left hs
          · exact hZx.1 i hi3 hi4
      have hrepr0 : b.repr x = 0 := Finsupp.ext fun i ↦ hcoord0 i
      have hx0 : x = 0 := b.repr.injective (by simpa using hrepr0)
      exact hx_pos.ne' hx0
  have hω₀_ge_one : ∀ x, 1 ≤ ω₀ x := fun x ↦ by
    dsimp only [ω₀]; split_ifs <;> norm_num
  have hω₀_le_four : ∀ x, ω₀ x ≤ 4 := fun x ↦ by
    dsimp only [ω₀]; split_ifs <;> norm_num
  have hω₀_pos : ∀ x, 0 < ω₀ x := fun x ↦ lt_of_lt_of_le zero_lt_one (hω₀_ge_one x)
  have hW_add : ∀ x y, Z x → (Z y ∨ Wmid y) → Z (x + y) ∨ Wmid (x + y) := fun x y hx hy ↦ by
    rcases hy with hyZ | hyW
    · exact Or.inl (hZ_add x y hx hyZ)
    · by_cases hZxy : Z (x + y)
      · exact Or.inl hZxy
      · refine Or.inr ⟨hZxy, ?_, ?_⟩
        · have hc1x : c i₁ x = 0 := by rw [hc_apply, hx.1 i₁ h13 h14, mul_zero]
          rw [map_add, hc1x, zero_add, map_add]
          rcases hyW.2.1 with h1 | h4
          · exact Or.inl h1
          · exact Or.inr (add_pos_of_nonneg_of_pos hx.2.2 h4)
        · have hc2x : c i₂ x = 0 := by rw [hc_apply, hx.1 i₂ h23 h24, mul_zero]
          rw [map_add, hc2x, zero_add, map_add]
          rcases hyW.2.2 with h2 | h3
          · exact Or.inl h2
          · exact Or.inr (add_pos_of_nonneg_of_pos hx.2.1 h3)
  have hsubmul : ∀ x y : ℝ, ω₀ (x + y) ≤ ω₀ x * ω₀ y := fun x y ↦ by
    by_cases hZx : Z x <;> by_cases hZy : Z y
    · have hZxy : Z (x + y) := hZ_add x y hZx hZy
      dsimp only [ω₀]; simp [hZx, hZy, hZxy]
    · by_cases hWy : Wmid y
      · rcases hW_add x y hZx (Or.inr hWy) with hxy | hxy
        · dsimp only [ω₀]; simp [hZx, hZy, hWy, hxy]
        · have hnotZ : ¬ Z (x + y) := hxy.1
          dsimp only [ω₀]; simp [hZx, hZy, hWy, hnotZ, hxy]
      · calc ω₀ (x + y) ≤ 4 := hω₀_le_four _
          _ = 1 * 4 := by norm_num
          _ ≤ ω₀ x * ω₀ y := by
              have hx1 : ω₀ x = 1 := by dsimp only [ω₀]; simp [hZx]
              have hy4 : ω₀ y = 4 := by dsimp only [ω₀]; simp [hZy, hWy]
              rw [hx1, hy4]
    · by_cases hWx : Wmid x
      · have hxy := hW_add y x hZy (Or.inr hWx)
        rw [add_comm y x] at hxy
        rcases hxy with hZxy | hWxy
        · dsimp only [ω₀]; simp [hZx, hZy, hWx, hZxy]
        · have hnotZ : ¬ Z (x + y) := hWxy.1
          dsimp only [ω₀]; simp [hZx, hZy, hWx, hnotZ, hWxy]
      · calc ω₀ (x + y) ≤ 4 := hω₀_le_four _
          _ = 4 * 1 := by norm_num
          _ ≤ ω₀ x * ω₀ y := by
              have hx4 : ω₀ x = 4 := by dsimp only [ω₀]; simp [hZx, hWx]
              have hy1 : ω₀ y = 1 := by dsimp only [ω₀]; simp [hZy]
              rw [hx4, hy1]
    · have hx2 : 2 ≤ ω₀ x := by
        dsimp only [ω₀]; split_ifs <;> norm_num
      have hy2 : 2 ≤ ω₀ y := by
        dsimp only [ω₀]; split_ifs <;> norm_num
      calc ω₀ (x + y) ≤ 4 := hω₀_le_four _
        _ = 2 * 2 := by norm_num
        _ ≤ ω₀ x * ω₀ y := mul_le_mul hx2 hy2 (by norm_num) (hω₀_pos x).le
  have hω : IsSemigroupWeight (fun x : Multiplicative S ↦ ω x.toAdd) := by
    refine ⟨fun x ↦ hω₀_pos x.toAdd.1, fun x y ↦ ?_⟩
    exact hsubmul x.toAdd.1 y.toAdd.1
  let ω' : Multiplicative S → ℝ := fun x ↦ ω x.toAdd
  have hZ_e3 : Z (e i₃) := by
    refine ⟨fun i hi3 _ ↦ ?_, ?_, ?_⟩
    · dsimp only [e]
      rw [show (sgn i₃ : ℝ) * (i₃ : ℝ) = (sgn i₃ : ℚ) • b i₃ by
        rw [Rat.smul_def, Module.Basis.ofVectorSpace_apply_self]]
      rw [map_smul, smul_eq_mul, Module.Basis.coord_apply, b.repr_self,
        Finsupp.single_eq_of_ne hi3, mul_zero]
    · rw [hc_e_self]; norm_num
    · rw [hc_e_ne h34.symm]
  have hZ_e4 : Z (e i₄) := by
    refine ⟨fun i _ hi4 ↦ ?_, ?_, ?_⟩
    · dsimp only [e]
      rw [show (sgn i₄ : ℝ) * (i₄ : ℝ) = (sgn i₄ : ℚ) • b i₄ by
        rw [Rat.smul_def, Module.Basis.ofVectorSpace_apply_self]]
      rw [map_smul, smul_eq_mul, Module.Basis.coord_apply, b.repr_self,
        Finsupp.single_eq_of_ne hi4, mul_zero]
    · rw [hc_e_ne h34]
    · rw [hc_e_self]; norm_num
  have hZ_smul : ∀ {x : ℝ} {q : ℚ}, 0 < q → Z x → Z ((q : ℝ) * x) := fun {x q} hq hZx ↦ by
    have hq_eq : (q : ℝ) * x = q • x := (Rat.smul_def q x).symm
    rw [hq_eq]
    refine ⟨fun i hi3 hi4 ↦ by rw [map_smul, hZx.1 i hi3 hi4, smul_zero],
      by rw [map_smul]; exact mul_nonneg hq.le hZx.2.1,
      by rw [map_smul]; exact mul_nonneg hq.le hZx.2.2⟩
  let seq : ℝ → ℕ → ℝ := fun v n ↦ (((n + 1 : ℕ) : ℝ)⁻¹) * v
  have hseq_pos : ∀ {v : ℝ}, 0 < v → ∀ n, 0 < seq v n := fun hv n ↦
    mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))) hv
  have htend : ∀ {v : ℝ} (hv : 0 < v),
      Tendsto (fun n : ℕ ↦ (⟨seq v n, hseq_pos hv n⟩ : S))
        atTop (Filter.comap ((↑) : S → ℝ) (𝓝[>] (0 : ℝ))) := fun {v} hv ↦ by
    rw [Filter.tendsto_comap_iff]
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ hseq_pos hv n⟩
    have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa only [Function.comp_def, seq, zero_mul] using hinv.mul_const v
  let t3 : ℕ → S := fun n ↦ ⟨seq (e i₃) n, hseq_pos (he_pos i₃) n⟩
  let t4 : ℕ → S := fun n ↦ ⟨seq (e i₄) n, hseq_pos (he_pos i₄) n⟩
  have ht3_Z : ∀ n, Z (t3 n).1 := fun n ↦ by
    have hq : (((n + 1 : ℕ) : ℝ)⁻¹) = ((((n + 1 : ℕ) : ℚ)⁻¹ : ℚ) : ℝ) := by push_cast; rfl
    change Z (seq (e i₃) n)
    dsimp only [seq]
    rw [hq]
    exact hZ_smul (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))) hZ_e3
  have ht4_Z : ∀ n, Z (t4 n).1 := fun n ↦ by
    have hq : (((n + 1 : ℕ) : ℝ)⁻¹) = ((((n + 1 : ℕ) : ℚ)⁻¹ : ℚ) : ℝ) := by push_cast; rfl
    change Z (seq (e i₄) n)
    dsimp only [seq]
    rw [hq]
    exact hZ_smul (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))) hZ_e4
  have hc3_t4 : ∀ n, c i₃ (t4 n).1 = 0 := fun n ↦ by
    have hq : (((n + 1 : ℕ) : ℝ)⁻¹) = ((((n + 1 : ℕ) : ℚ)⁻¹ : ℚ) : ℝ) := by push_cast; rfl
    change c i₃ (seq (e i₄) n) = 0
    dsimp only [seq]
    rw [hq, ← Rat.smul_def, map_smul, hc_e_ne h34, smul_zero]
  have hc4_t3 : ∀ n, c i₄ (t3 n).1 = 0 := fun n ↦ by
    have hq : (((n + 1 : ℕ) : ℝ)⁻¹) = ((((n + 1 : ℕ) : ℚ)⁻¹ : ℚ) : ℝ) := by push_cast; rfl
    change c i₄ (seq (e i₃) n) = 0
    dsimp only [seq]
    rw [hq, ← Rat.smul_def, map_smul, hc_e_ne h34.symm, smul_zero]
  have hlim : ∀ s : S, ω s ≤ Filter.limsup (fun t : S ↦ ω (s + t) / ω t)
      (Filter.comap ((↑) : S → ℝ) (𝓝[>] (0 : ℝ))) := fun s ↦ by
    let F := Filter.comap ((↑) : S → ℝ) (𝓝[>] (0 : ℝ))
    have hbdd : F.IsBoundedUnder (· ≤ ·) (fun t : S ↦ ω (s + t) / ω t) := by
      refine ⟨4, ?_⟩
      rw [Filter.eventually_map]
      exact Eventually.of_forall fun t ↦ div_le_of_le_mul₀ (hω₀_pos _).le (by norm_num)
        ((hω₀_le_four _).trans (le_mul_of_one_le_right (by norm_num) (hω₀_ge_one _)))
    have hfrom : ∀ {v : ℝ} (hv : 0 < v)
        (hval : ∀ n, ω s ≤ ω (s + ⟨seq v n, hseq_pos hv n⟩) / ω ⟨seq v n, hseq_pos hv n⟩),
        ω s ≤ Filter.limsup (fun t : S ↦ ω (s + t) / ω t) F := fun hv hval ↦
      Filter.le_limsup_of_frequently_le ((htend hv).frequently (Frequently.of_forall hval)) hbdd
    by_cases hZs : Z s.1
    · refine hfrom (he_pos i₃) fun n ↦ ?_
      have htZ : Z (t3 n).1 := ht3_Z n
      have hstZ : Z (s.1 + (t3 n).1) := hZ_add s.1 (t3 n).1 hZs htZ
      change ω₀ s.1 ≤ ω₀ (s.1 + (t3 n).1) / ω₀ (t3 n).1
      dsimp only [ω₀]; simp [hZs, htZ, hstZ]
    · by_cases hWs : Wmid s.1
      · by_cases hex : ∃ i, i ≠ i₃ ∧ i ≠ i₄ ∧ b.coord i s.1 ≠ 0
        · obtain ⟨i, hi3, hi4, hne⟩ := hex
          refine hfrom (he_pos i₃) fun n ↦ ?_
          have htZ : Z (t3 n).1 := ht3_Z n
          have hnotZ : ¬ Z (s.1 + (t3 n).1) := fun h ↦ hne <| by
            have := h.1 i hi3 hi4
            rwa [map_add, htZ.1 i hi3 hi4, add_zero] at this
          have hWst : Wmid (s.1 + (t3 n).1) := by
            have h := hW_add (t3 n).1 s.1 htZ (Or.inr hWs)
            rw [add_comm] at h
            exact h.resolve_left hnotZ
          change ω₀ s.1 ≤ ω₀ (s.1 + (t3 n).1) / ω₀ (t3 n).1
          dsimp only [ω₀]; simp [hZs, hWs, htZ, hnotZ, hWst]
        · push Not at hex
          have hneg : c i₃ s.1 < 0 ∨ c i₄ s.1 < 0 := by
            by_contra hnn; push Not at hnn
            exact hZs ⟨hex, hnn.1, hnn.2⟩
          rcases hneg with hc3 | hc4
          · refine hfrom (he_pos i₄) fun n ↦ ?_
            have htZ : Z (t4 n).1 := ht4_Z n
            have hnotZ : ¬ Z (s.1 + (t4 n).1) := fun h ↦ by
              have hle := h.2.1
              rw [map_add, hc3_t4 n, add_zero] at hle
              exact not_lt_of_ge hle hc3
            have hWst : Wmid (s.1 + (t4 n).1) := by
              have h := hW_add (t4 n).1 s.1 htZ (Or.inr hWs)
              rw [add_comm] at h
              exact h.resolve_left hnotZ
            change ω₀ s.1 ≤ ω₀ (s.1 + (t4 n).1) / ω₀ (t4 n).1
            dsimp only [ω₀]; simp [hZs, hWs, htZ, hnotZ, hWst]
          · refine hfrom (he_pos i₃) fun n ↦ ?_
            have htZ : Z (t3 n).1 := ht3_Z n
            have hnotZ : ¬ Z (s.1 + (t3 n).1) := fun h ↦ by
              have hle := h.2.2
              rw [map_add, hc4_t3 n, add_zero] at hle
              exact not_lt_of_ge hle hc4
            have hWst : Wmid (s.1 + (t3 n).1) := by
              have h := hW_add (t3 n).1 s.1 htZ (Or.inr hWs)
              rw [add_comm] at h
              exact h.resolve_left hnotZ
            change ω₀ s.1 ≤ ω₀ (s.1 + (t3 n).1) / ω₀ (t3 n).1
            dsimp only [ω₀]; simp [hZs, hWs, htZ, hnotZ, hWst]
      · have hfail : (0 < c i₁ s.1 ∧ c i₄ s.1 ≤ 0) ∨ (0 < c i₂ s.1 ∧ c i₃ s.1 ≤ 0) := by
          dsimp only [Wmid] at hWs
          push Not at hWs
          have hpair := hWs hZs
          by_cases h1 : c i₁ s.1 ≤ 0 ∨ 0 < c i₄ s.1
          · obtain ⟨hc2, hc3⟩ := hpair h1
            exact Or.inr ⟨hc2, hc3⟩
          · push Not at h1
            exact Or.inl h1
        rcases hfail with ⟨hc1, hc4⟩ | ⟨hc2, hc3⟩
        · refine hfrom (he_pos i₃) fun n ↦ ?_
          have htZ : Z (t3 n).1 := ht3_Z n
          have hc1_st : 0 < c i₁ (s.1 + (t3 n).1) := by
            have h1t : c i₁ (t3 n).1 = 0 := by rw [hc_apply, htZ.1 i₁ h13 h14, mul_zero]
            rw [map_add, h1t, add_zero]; exact hc1
          have hc4_st : c i₄ (s.1 + (t3 n).1) ≤ 0 := by
            rw [map_add, hc4_t3 n, add_zero]; exact hc4
          have hnotZ : ¬ Z (s.1 + (t3 n).1) := fun h ↦ by
            have h0 : c i₁ (s.1 + (t3 n).1) = 0 := by
              rw [hc_apply, h.1 i₁ h13 h14, mul_zero]
            exact hc1_st.ne' h0
          have hnotW : ¬ Wmid (s.1 + (t3 n).1) := fun h ↦ by
            rcases h.2.1 with h1 | h4
            · exact not_le_of_gt hc1_st h1
            · exact not_lt_of_ge hc4_st h4
          change ω₀ s.1 ≤ ω₀ (s.1 + (t3 n).1) / ω₀ (t3 n).1
          dsimp only [ω₀]; simp [hZs, hWs, htZ, hnotZ, hnotW]
        · refine hfrom (he_pos i₄) fun n ↦ ?_
          have htZ : Z (t4 n).1 := ht4_Z n
          have hc2_st : 0 < c i₂ (s.1 + (t4 n).1) := by
            have h2t : c i₂ (t4 n).1 = 0 := by rw [hc_apply, htZ.1 i₂ h23 h24, mul_zero]
            rw [map_add, h2t, add_zero]; exact hc2
          have hc3_st : c i₃ (s.1 + (t4 n).1) ≤ 0 := by
            rw [map_add, hc3_t4 n, add_zero]; exact hc3
          have hnotZ : ¬ Z (s.1 + (t4 n).1) := fun h ↦ by
            have h0 : c i₂ (s.1 + (t4 n).1) = 0 := by
              rw [hc_apply, h.1 i₂ h23 h24, mul_zero]
            exact hc2_st.ne' h0
          have hnotW : ¬ Wmid (s.1 + (t4 n).1) := fun h ↦ by
            rcases h.2.2 with h2 | h3
            · exact not_le_of_gt hc2_st h2
            · exact not_lt_of_ge hc3_st h3
          change ω₀ s.1 ≤ ω₀ (s.1 + (t4 n).1) / ω₀ (t4 n).1
          dsimp only [ω₀]; simp [hZs, hWs, htZ, hnotZ, hnotW]
  have hfix : ∀ x : Multiplicative S, nextWeight ω' x = ω' x :=
    nextWeight_eq_of_le_limsup hS_dense hω hlim
  let s₁ : Multiplicative S := Multiplicative.ofAdd ⟨e i₁, he_pos i₁⟩
  let s₂ : Multiplicative S := Multiplicative.ofAdd ⟨e i₂, he_pos i₂⟩
  have hs_ne : s₁ ≠ s₂ := fun h ↦ by
    have heq : e i₁ = e i₂ := congrArg (fun x : Multiplicative S ↦ x.toAdd.1) h
    have hc := congrArg (c i₁) heq
    rw [hc_e_self i₁, hc_e_ne h12] at hc
    norm_num at hc
  have hω_s1 : ω' s₁ = 4 := by
    have hnotZ : ¬ Z (e i₁) := fun h ↦ by
      have := hc_e_self i₁
      rw [hc_apply, h.1 i₁ h13 h14, mul_zero] at this
      norm_num at this
    have hnotW : ¬ Wmid (e i₁) := fun h ↦ by
      rcases h.2.1 with h1 | h4
      · rw [hc_e_self] at h1; norm_num at h1
      · rw [hc_e_ne h14.symm] at h4; norm_num at h4
    change ω₀ (e i₁) = 4
    dsimp only [ω₀]; simp [hnotZ, hnotW]
  have hω_s2 : ω' s₂ = 4 := by
    have hnotZ : ¬ Z (e i₂) := fun h ↦ by
      have := hc_e_self i₂
      rw [hc_apply, h.1 i₂ h23 h24, mul_zero] at this
      norm_num at this
    have hnotW : ¬ Wmid (e i₂) := fun h ↦ by
      rcases h.2.2 with h2 | h3
      · rw [hc_e_self] at h2; norm_num at h2
      · rw [hc_e_ne h23.symm] at h3; norm_num at h3
    change ω₀ (e i₂) = 4
    dsimp only [ω₀]; simp [hnotZ, hnotW]
  have hsum_le_six : ∀ t : Multiplicative S,
      ω' (s₁ * t) + ω' (s₂ * t) ≤ 6 * ω' t := fun t ↦ by
    by_cases hZt : Z t.toAdd.1
    · have hωt : ω' t = 1 := by change ω₀ t.toAdd.1 = 1; dsimp only [ω₀]; simp [hZt]
      rcases hZ_pos_coord t.toAdd.2 hZt with hc3 | hc4
      · have hs2t_notZ : ¬ Z (e i₂ + t.toAdd.1) := fun h ↦ by
          have hc := h.1 i₂ h23 h24
          have h0 : c i₂ (e i₂ + t.toAdd.1) = 0 := by rw [hc_apply, hc, mul_zero]
          rw [map_add, hc_e_self, hc_apply, hZt.1 i₂ h23 h24, mul_zero, add_zero] at h0
          norm_num at h0
        have hs2t_W : Wmid (e i₂ + t.toAdd.1) := by
          refine ⟨hs2t_notZ, ?_, ?_⟩
          · refine Or.inl ?_
            have h1t : c i₁ t.toAdd.1 = 0 := by rw [hc_apply, hZt.1 i₁ h13 h14, mul_zero]
            rw [map_add, hc_e_ne h12, h1t, add_zero]
          · refine Or.inr ?_
            rw [map_add, hc_e_ne h23.symm, zero_add]
            exact hc3
        have hω2t : ω' (s₂ * t) = 2 := by
          change ω₀ (e i₂ + t.toAdd.1) = 2
          dsimp only [ω₀]; simp [hs2t_notZ, hs2t_W]
        have hω1t : ω' (s₁ * t) ≤ 4 := hω₀_le_four _
        linarith
      · have hs1t_notZ : ¬ Z (e i₁ + t.toAdd.1) := fun h ↦ by
          have hc := h.1 i₁ h13 h14
          have h0 : c i₁ (e i₁ + t.toAdd.1) = 0 := by rw [hc_apply, hc, mul_zero]
          rw [map_add, hc_e_self, hc_apply, hZt.1 i₁ h13 h14, mul_zero, add_zero] at h0
          norm_num at h0
        have hs1t_W : Wmid (e i₁ + t.toAdd.1) := by
          refine ⟨hs1t_notZ, ?_, ?_⟩
          · refine Or.inr ?_
            rw [map_add, hc_e_ne h14.symm, zero_add]
            exact hc4
          · refine Or.inl ?_
            have h2t : c i₂ t.toAdd.1 = 0 := by rw [hc_apply, hZt.1 i₂ h23 h24, mul_zero]
            rw [map_add, hc_e_ne h12.symm, h2t, add_zero]
        have hω1t : ω' (s₁ * t) = 2 := by
          change ω₀ (e i₁ + t.toAdd.1) = 2
          dsimp only [ω₀]; simp [hs1t_notZ, hs1t_W]
        have hω2t : ω' (s₂ * t) ≤ 4 := hω₀_le_four _
        linarith
    · have h2t : 2 ≤ ω' t := by
        change 2 ≤ ω₀ t.toAdd.1
        dsimp only [ω₀]; split_ifs <;> norm_num
      have h1 : ω' (s₁ * t) ≤ 4 := hω₀_le_four _
      have h2 : ω' (s₂ * t) ≤ 4 := hω₀_le_four _
      linarith
  have hnotF : ¬ HasFProperty ω' := fun hF ↦ by
    obtain ⟨t, ht⟩ := (hasFProperty_iff.1 hF) ({s₁, s₂} : Finset (Multiplicative S)) (7 / 8)
      (by norm_num)
    have ht1 : (7 / 2 : ℝ) ≤ ω' (s₁ * t) / ω' t := by
      have h := ht s₁ (by simp)
      rwa [hfix s₁, hω_s1, show (7 / 8 : ℝ) * 4 = 7 / 2 by norm_num] at h
    have ht2 : (7 / 2 : ℝ) ≤ ω' (s₂ * t) / ω' t := by
      have h := ht s₂ (by simp)
      rwa [hfix s₂, hω_s2, show (7 / 8 : ℝ) * 4 = 7 / 2 by norm_num] at h
    have h1' : (7 / 2 : ℝ) * ω' t ≤ ω' (s₁ * t) := (le_div_iff₀ (hω.pos t)).mp ht1
    have h2' : (7 / 2 : ℝ) * ω' t ≤ ω' (s₂ * t) := (le_div_iff₀ (hω.pos t)).mp ht2
    have hsum := hsum_le_six t
    have hpos : 0 < ω' t := hω.pos t
    linarith
  let g : WeightedSemigroupAlgebra ℂ ω' hω :=
    WeightedSemigroupAlgebra.single s₁ 1 + WeightedSemigroupAlgebra.single s₂ 1
  have hg_norm : ‖g‖ = 8 := by
    have hpair : g = ∑ s ∈ ({s₁, s₂} : Finset (Multiplicative S)),
        (WeightedSemigroupAlgebra.single s 1 : WeightedSemigroupAlgebra ℂ ω' hω) := by
      rw [Finset.sum_pair hs_ne]
    rw [hpair, WeightedSemigroupAlgebra.norm_sum_single, Finset.sum_pair hs_ne]
    simp only [norm_one, mul_one, hω_s1, hω_s2]
    norm_num
  have hg_op : ‖ContinuousLinearMap.mul ℂ (WeightedSemigroupAlgebra ℂ ω' hω) g‖ ≤ 6 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun f ↦ ?_
    have hsum : HasSum (fun t : Multiplicative S ↦
        (WeightedSemigroupAlgebra.single t (f.ofConv t) : WeightedSemigroupAlgebra ℂ ω' hω)) f :=
      WeightedSemigroupAlgebra.hasSum_single f
    have hmul : HasSum (fun t : Multiplicative S ↦
        g * WeightedSemigroupAlgebra.single t (f.ofConv t)) (g * f) :=
      hsum.map (ContinuousLinearMap.mul ℂ (WeightedSemigroupAlgebra ℂ ω' hω) g)
        (ContinuousLinearMap.mul ℂ (WeightedSemigroupAlgebra ℂ ω' hω) g).continuous
    have hterm : ∀ t : Multiplicative S,
        ‖g * WeightedSemigroupAlgebra.single t (f.ofConv t)‖ ≤ 6 * (ω' t * ‖f.ofConv t‖) :=
      fun t ↦ by
        have hgt : g * WeightedSemigroupAlgebra.single t (f.ofConv t) =
            WeightedSemigroupAlgebra.single (s₁ * t) (f.ofConv t) +
              WeightedSemigroupAlgebra.single (s₂ * t) (f.ofConv t) := by
          dsimp only [g]
          simp only [add_mul, WeightedSemigroupAlgebra.single_mul_single, one_mul]
        calc ‖g * WeightedSemigroupAlgebra.single t (f.ofConv t)‖
            ≤ ‖(WeightedSemigroupAlgebra.single (s₁ * t) (f.ofConv t) :
                  WeightedSemigroupAlgebra ℂ ω' hω)‖ +
                ‖(WeightedSemigroupAlgebra.single (s₂ * t) (f.ofConv t) :
                  WeightedSemigroupAlgebra ℂ ω' hω)‖ := by
              rw [hgt]; exact norm_add_le _ _
          _ = (ω' (s₁ * t) + ω' (s₂ * t)) * ‖f.ofConv t‖ := by
              rw [WeightedSemigroupAlgebra.norm_single, WeightedSemigroupAlgebra.norm_single,
                ← add_mul]
          _ ≤ (6 * ω' t) * ‖f.ofConv t‖ :=
              mul_le_mul_of_nonneg_right (hsum_le_six t) (norm_nonneg _)
          _ = 6 * (ω' t * ‖f.ofConv t‖) := by ring
    have hsum_maj : HasSum (fun t : Multiplicative S ↦ 6 * (ω' t * ‖f.ofConv t‖)) (6 * ‖f‖) :=
      (WeightedSemigroupAlgebra.hasSum_norm f).mul_left 6
    have hsumm : Summable fun t : Multiplicative S ↦
        ‖g * WeightedSemigroupAlgebra.single t (f.ofConv t)‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hsum_maj.summable
    calc ‖g * f‖
        = ‖∑' t : Multiplicative S, g * WeightedSemigroupAlgebra.single t (f.ofConv t)‖ := by
          rw [hmul.tsum_eq]
      _ ≤ ∑' t : Multiplicative S, ‖g * WeightedSemigroupAlgebra.single t (f.ofConv t)‖ :=
          norm_tsum_le_tsum_norm hsumm
      _ ≤ ∑' t : Multiplicative S, 6 * (ω' t * ‖f.ofConv t‖) :=
          hsumm.tsum_le_tsum hterm hsum_maj.summable
      _ = 6 * ‖f‖ := hsum_maj.tsum_eq
  have hg_lt : ‖ContinuousLinearMap.mul ℂ (WeightedSemigroupAlgebra ℂ ω' hω) g‖ < ‖g‖ := by
    rw [hg_norm]
    exact lt_of_le_of_lt hg_op (by norm_num)
  have hnotreg : ¬ RegularNormedAlgebra ℂ (WeightedSemigroupAlgebra ℂ ω' hω) := fun hreg ↦ by
    have heq := (regularNormedAlgebra_iff_opNorm_mul_eq_norm.1 hreg) g
    linarith
  exact ⟨ω, hω, hlim, hfix, hnotF, ⟨g, hg_lt⟩, hnotreg⟩

end DensePositiveSubsemigroup

end Papers.arxiv_2103_14478
