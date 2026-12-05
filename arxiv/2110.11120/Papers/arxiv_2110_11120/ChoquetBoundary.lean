module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María Cueto-Avellaneda, Daisuke Hirota,
   Takeshi Miura, Antonio M. Peralta, "Exploring new solutions to Tingley's problem for function
   algebras", arXiv:2110.11120, https://arxiv.org/abs/2110.11120. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11120.Defs

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Zorn
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Choquet Boundary Properties and Circle Isometries for `arXiv:2110.11120`

Formalization of the Section 2 Choquet boundary results for uniformly closed function algebras
on locally compact Hausdorff spaces (Propositions 2.1, 2.2, and 2.3 of Miura, following Bishop's
peak-set argument, together with basic properties of `P_x`, `λ P_x`, `λ V_x`, and `M_f`), as well
as the 2D unit-circle Tingley dichotomy used in Section 2.
-/

public section

namespace Papers.arxiv_2110_11120

open scoped ZeroAtInfty

section ChoquetBoundaryTheory

variable {X : Type*} [TopologicalSpace X]

/-- Positive powers `f ^ (n + 1)` in `C₀(X, ℂ)` without requiring a unit element. -/
private noncomputable def npowSucc (f : C₀(X, ℂ)) : ℕ → C₀(X, ℂ)
  | 0 => f
  | n + 1 => npowSucc f n * f

private lemma npowSucc_mem {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {f : C₀(X, ℂ)} (hf : f ∈ A) :
    ∀ n : ℕ, npowSucc f n ∈ A
  | 0 => hf
  | n + 1 => A.mul_mem (npowSucc_mem hf n) hf

private lemma npowSucc_apply (f : C₀(X, ℂ)) (x : X) :
    ∀ n : ℕ, npowSucc f n x = f x ^ (n + 1)
  | 0 => by simp [npowSucc]
  | n + 1 => by simp only [npowSucc, mul_apply, npowSucc_apply f x n, pow_succ]

/-- For `f ∈ C₀(X, ℂ)` and `ε > 0`, the superlevel locus `{x : X | ε ≤ ‖f x‖}` is compact. -/
private lemma isCompact_setOf_le_norm (f : C₀(X, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    IsCompact {x : X | ε ≤ ‖f x‖} := by
  rcases Filter.mem_cocompact.mp
    (ZeroAtInftyContinuousMapClass.zero_at_infty f (Metric.ball_mem_nhds (0 : ℂ) hε)) with
    ⟨K, hKcomp, hKsub⟩
  refine hKcomp.of_isClosed_subset
    (isClosed_le continuous_const (continuous_norm.comp f.continuous)) fun x hx => ?_
  by_contra hxnK
  have hball : f x ∈ Metric.ball (0 : ℂ) ε := hKsub hxnK
  rw [Metric.mem_ball, dist_zero_right] at hball
  exact not_lt.mpr hx hball

/-- A nonzero function `f ∈ C₀(X, ℂ)` attains its supremum norm on `X`. -/
private lemma exists_norm_eq_of_ne_zero {f : C₀(X, ℂ)} (hf : f ≠ 0) :
    ∃ x : X, ‖f x‖ = ‖f‖ := by
  have hpos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  let K : Set X := {x : X | ‖f‖ / 2 ≤ ‖f x‖}
  have hKcomp : IsCompact K := isCompact_setOf_le_norm f (half_pos hpos)
  have hKne : K.Nonempty := by
    by_contra hKempty
    rw [Set.not_nonempty_iff_eq_empty] at hKempty
    have hle : ‖f‖ ≤ ‖f‖ / 2 :=
      (ZeroAtInftyContinuousMap.norm_le (half_pos hpos).le).mpr fun x =>
        le_of_lt (not_le.mp (by simp [hKempty] : x ∉ K))
    linarith
  rcases hKcomp.exists_isMaxOn hKne (continuous_norm.comp f.continuous).continuousOn with
    ⟨x₀, hx₀K, hx₀max⟩
  refine ⟨x₀, le_antisymm (ZeroAtInftyContinuousMap.norm_coe_le_norm f x₀) ?_⟩
  refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg (f x₀))).mpr fun x => ?_
  exact if hxK : x ∈ K then hx₀max hxK else (not_le.mp hxK).le.trans hx₀K

private lemma re_sq_add_im_sq_eq_norm_sq (z : ℂ) :
    z.re * z.re + z.im * z.im = ‖z‖ ^ 2 := by
  rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]

/-- Strict convexity of the closed unit disk in `ℂ`: if `‖z‖ ≤ 1`, `‖w‖ ≤ 1`, and
`‖(2 : ℂ)⁻¹ * (z + w)‖ = 1`, then `z = w` and `‖z‖ = 1`. -/
private lemma eq_of_norm_half_add_eq_one {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (havg : ‖(2 : ℂ)⁻¹ * (z + w)‖ = 1) :
    z = w ∧ ‖z‖ = 1 := by
  have hsum : ‖z + w‖ = 2 := by
    rw [norm_mul, norm_inv, Complex.norm_ofNat] at havg; linarith
  have hz2 : z.re * z.re + z.im * z.im ≤ 1 := by
    rw [re_sq_add_im_sq_eq_norm_sq]; nlinarith [norm_nonneg z]
  have hw2 : w.re * w.re + w.im * w.im ≤ 1 := by
    rw [re_sq_add_im_sq_eq_norm_sq]; nlinarith [norm_nonneg w]
  have hsum2 : (z + w).re * (z + w).re + (z + w).im * (z + w).im = 4 := by
    rw [re_sq_add_im_sq_eq_norm_sq, hsum]; norm_num
  simp only [Complex.add_re, Complex.add_im] at hsum2
  have hzw : z = w := Complex.ext
    (by nlinarith [sq_nonneg (z.re - w.re), sq_nonneg (z.im - w.im)])
    (by nlinarith [sq_nonneg (z.re - w.re), sq_nonneg (z.im - w.im)])
  refine ⟨hzw, ?_⟩
  subst hzw
  rw [← two_mul, norm_mul, Complex.norm_ofNat] at hsum; linarith

/-- If `f, g ∈ A` satisfy `‖f x‖ ≤ 1`, `‖g x‖ ≤ 1`, `f y₀ = 1`, and `g y₀ = 1`, then
`(2 : ℂ)⁻¹ • (f + g)` is a peaking function for `A` with `1`-locus `{x | f x = 1 ∧ g x = 1}`. -/
private lemma isPeakingFunction_half_add {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {f g : C₀(X, ℂ)}
    (hfA : f ∈ A) (hgA : g ∈ A) (hfle : ∀ x : X, ‖f x‖ ≤ 1) (hgle : ∀ x : X, ‖g x‖ ≤ 1)
    {y₀ : X} (hfy₀ : f y₀ = 1) (hgy₀ : g y₀ = 1)
    (hpeak_imp : ∀ x : X, f x = g x → ‖f x‖ = 1 → f x = 1) :
    let h : C₀(X, ℂ) := (2 : ℂ)⁻¹ • (f + g)
    IsPeakingFunction A h ∧ IsPeakSet A {x : X | h x = 1} ∧
      ∀ x : X, h x = 1 ↔ f x = 1 ∧ g x = 1 := by
  intro h
  have hh_eval : ∀ x : X, h x = (2 : ℂ)⁻¹ * (f x + g x) := fun x => by
    simp only [h, smul_apply, add_apply, smul_eq_mul]
  have hhy₀ : h y₀ = 1 := by rw [hh_eval, hfy₀, hgy₀]; norm_num
  have hhle : ∀ x : X, ‖h x‖ ≤ 1 := fun x => by
    rw [hh_eval, norm_mul, norm_inv, Complex.norm_ofNat]
    linarith [norm_add_le (f x) (g x), hfle x, hgle x]
  have hhnorm : ‖h‖ = 1 := le_antisymm ((ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr hhle)
    (by simpa [hhy₀] using ZeroAtInftyContinuousMap.norm_coe_le_norm h y₀)
  have hhiff : ∀ x : X, h x = 1 ↔ f x = 1 ∧ g x = 1 := fun x => by
    constructor
    · intro hhx
      rcases eq_of_norm_half_add_eq_one (hfle x) (hgle x)
        (by rw [← hh_eval, hhx, norm_one]) with ⟨hfg, hfn1⟩
      have hfx1 : f x = 1 := hpeak_imp x hfg hfn1
      exact ⟨hfx1, hfg.symm.trans hfx1⟩
    · rintro ⟨hfx, hgx⟩; rw [hh_eval, hfx, hgx]; norm_num
  have hhpeak : IsPeakingFunction A h := by
    refine isPeakingFunction_iff.mpr
      ⟨A.smul_mem (2 : ℂ)⁻¹ (A.add_mem hfA hgA), hhnorm, ⟨y₀, hhy₀⟩, fun x hx => ?_⟩
    rcases eq_of_norm_half_add_eq_one (hfle x) (hgle x) (by rwa [← hh_eval]) with ⟨hfg, hfn1⟩
    have hfx1 : f x = 1 := hpeak_imp x hfg hfn1
    exact (hhiff x).mpr ⟨hfx1, hfg.symm.trans hfx1⟩
  have hPh : IsPeakSet A {x : X | h x = 1} :=
    (isPeakSet_def A _).mpr ⟨(isCompact_setOf_le_norm h zero_lt_one).of_isClosed_subset
      (isClosed_eq h.continuous continuous_const) (fun x (hx : h x = 1) => by simp [hx]),
      h, hhpeak, rfl⟩
  exact ⟨hhpeak, hPh, hhiff⟩

/-- Every peak set is compact. -/
theorem IsPeakSet.isCompact {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {P : Set X}
    (hP : IsPeakSet A P) : IsCompact P :=
  ((isPeakSet_def A P).mp hP).1

/-- Every peak set in a Hausdorff space is closed. -/
theorem IsPeakSet.isClosed [T2Space X] {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {P : Set X}
    (hP : IsPeakSet A P) : IsClosed P :=
  hP.isCompact.isClosed

/-- Every peak set is a weak peak set. -/
theorem IsPeakSet.isWeakPeakSet {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {P : Set X}
    (hP : IsPeakSet A P) : IsWeakPeakSet A P :=
  (isWeakPeakSet_def A P).mpr ⟨{P}, Set.singleton_nonempty P, by simp [hP], by simp⟩

/-- Every weak peak set in a Hausdorff space is closed. -/
theorem IsWeakPeakSet.isClosed [T2Space X] {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {W : Set X}
    (hW : IsWeakPeakSet A W) : IsClosed W := by
  rcases (isWeakPeakSet_def A W).mp hW with ⟨ℱ, -, hℱ, rfl⟩
  exact isClosed_biInter fun P hP => (hℱ P hP).isClosed

/-- Every weak peak set in a Hausdorff space is compact. -/
theorem IsWeakPeakSet.isCompact [T2Space X] {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {W : Set X}
    (hW : IsWeakPeakSet A W) : IsCompact W := by
  rcases (isWeakPeakSet_def A W).mp hW with ⟨ℱ, ⟨P₀, hP₀⟩, hℱ, rfl⟩
  exact (hℱ P₀ hP₀).isCompact.of_isClosed_subset
    (isClosed_biInter fun P hP => (hℱ P hP).isClosed) (Set.biInter_subset_of_mem hP₀)

/-- A nonempty intersection of two peak sets of `A` is a peak set of `A`. -/
theorem IsPeakSet.inter {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {P Q : Set X}
    (hP : IsPeakSet A P) (hQ : IsPeakSet A Q) (hne : (P ∩ Q).Nonempty) :
    IsPeakSet A (P ∩ Q) := by
  rcases (isPeakSet_def A P).mp hP with ⟨-, f, hfpeak, rfl⟩
  rcases (isPeakSet_def A Q).mp hQ with ⟨-, g, hgpeak, rfl⟩
  rcases isPeakingFunction_iff.mp hfpeak with ⟨hfA, hfnorm, -, hfuniq⟩
  rcases isPeakingFunction_iff.mp hgpeak with ⟨hgA, hgnorm, -, -⟩
  rcases hne with ⟨x₀, hx₀f, hx₀g⟩
  rcases isPeakingFunction_half_add hfA hgA
    (fun x => (ZeroAtInftyContinuousMap.norm_coe_le_norm f x).trans hfnorm.le)
    (fun x => (ZeroAtInftyContinuousMap.norm_coe_le_norm g x).trans hgnorm.le)
    hx₀f hx₀g (fun x _ hfn1 => hfuniq x hfn1) with ⟨-, hPh, hhiff⟩
  convert hPh using 1
  ext x; exact (hhiff x).symm

/-- A nonempty finite intersection of peak sets of `A` is a peak set of `A`. -/
theorem IsPeakSet.biInter_finset {ι : Type*}
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {s : Finset ι} (hs : s.Nonempty) {P : ι → Set X}
    (hP : ∀ i ∈ s, IsPeakSet A (P i)) (hne : (⋂ i ∈ s, P i).Nonempty) :
    IsPeakSet A (⋂ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert a t _ ih =>
      rcases t.eq_empty_or_nonempty with rfl | ht
      · simpa using hP a (Finset.mem_singleton_self a)
      · have hsplit : (⋂ i ∈ insert a t, P i) = P a ∩ ⋂ i ∈ t, P i := by ext x; simp
        rw [hsplit] at hne ⊢
        exact IsPeakSet.inter (hP a (Finset.mem_insert_self a t))
          (ih ht (fun i hi => hP i (Finset.mem_insert_of_mem hi)) (hne.imp fun _ hx => hx.2)) hne

/-- Zorn step for Proposition 2.1: any nonempty weak peak set `W` contains a minimal nonempty
weak peak subset `K₀`. -/
private lemma exists_minimal_weakPeakSet [T2Space X]
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {W : Set X} (hW : IsWeakPeakSet A W) (hWne : W.Nonempty) :
    ∃ K₀ : Set X, K₀ ⊆ W ∧
      Minimal (fun K : Set X => K ⊆ W ∧ IsWeakPeakSet A K ∧ K.Nonempty) K₀ := by
  let 𝒮 : Set (Set X) := {K : Set X | K ⊆ W ∧ IsWeakPeakSet A K ∧ K.Nonempty}
  refine zorn_superset_nonempty 𝒮 (fun c hcS hchain hcne => ?_) W ⟨Set.Subset.rfl, hW, hWne⟩
  rcases hcne with ⟨K₁, hK₁c⟩
  have hK₁S : K₁ ∈ 𝒮 := hcS hK₁c
  refine ⟨⋂ K ∈ c, K, ⟨(Set.biInter_subset_of_mem hK₁c).trans hK₁S.1, ?_, ?_⟩,
    fun K hKc => Set.biInter_subset_of_mem hKc⟩
  · choose ℱ hℱne hℱpeak hℱeq using fun K : c => (isWeakPeakSet_def A K.1).mp (hcS K.2).2.1
    refine (isWeakPeakSet_def A _).mpr ⟨⋃ K : c, ℱ K, ?_, ?_, ?_⟩
    · rcases hℱne ⟨K₁, hK₁c⟩ with ⟨P₁, hP₁⟩
      exact ⟨P₁, Set.mem_iUnion.mpr ⟨⟨K₁, hK₁c⟩, hP₁⟩⟩
    · rintro P hp; rcases Set.mem_iUnion.mp hp with ⟨K, hPK⟩; exact hℱpeak K P hPK
    · ext x; simp only [Set.mem_iInter, Set.mem_iUnion]
      refine ⟨fun hx P ⟨K, hPK⟩ => Set.mem_iInter₂.mp (hℱeq K ▸ hx K.1 K.2) P hPK,
        fun hx K hKc => ?_⟩
      change x ∈ (⟨K, hKc⟩ : c).1; rw [hℱeq ⟨K, hKc⟩]
      exact Set.mem_iInter₂.mpr fun P hPK => hx P ⟨⟨K, hKc⟩, hPK⟩
  · have heq : (⋂ K ∈ c, K) = K₁ ∩ ⋂ K : c, (K : Set X) := by
      ext x; simp only [Set.mem_iInter, Set.mem_inter_iff, Subtype.forall]
      exact ⟨fun h => ⟨h K₁ hK₁c, h⟩, fun h => h.2⟩
    rw [heq]
    refine hK₁S.2.1.isCompact.inter_iInter_nonempty (fun K : c => (K : Set X))
      (fun K : c => (hcS K.2).2.1.isClosed) (fun F => ?_)
    classical
    rcases F.eq_empty_or_nonempty with rfl | hFne
    · simpa using hK₁S.2.2
    · have hmin : ∃ m ∈ F, ∀ y ∈ F, (m : Set X) ⊆ (y : Set X) := by
        induction hFne using Finset.Nonempty.cons_induction with
        | singleton a => exact ⟨a, Finset.mem_singleton_self a, by simp⟩
        | cons a s _ _ ih =>
            rcases ih with ⟨m, hmF, hmmin⟩
            rcases hchain.total a.2 m.2 with hsub | hsub
            · exact ⟨a, Finset.mem_cons_self a s, fun y hy =>
                (Finset.mem_cons.mp hy).elim (fun h => h ▸ Set.Subset.rfl)
                  (fun hys => hsub.trans (hmmin y hys))⟩
            · exact ⟨m, Finset.mem_cons_of_mem hmF, fun y hy =>
                (Finset.mem_cons.mp hy).elim (fun h => h ▸ hsub) (hmmin y)⟩
      rcases hmin with ⟨m, -, hmmin⟩
      rcases hchain.total m.2 hK₁c with hsub | hsub
      · rcases (hcS m.2).2.2 with ⟨x₀, hx₀m⟩
        exact ⟨x₀, hsub hx₀m, Set.mem_iInter₂.mpr fun y hy => hmmin y hy hx₀m⟩
      · rcases hK₁S.2.2 with ⟨x₀, hx₀K₁⟩
        exact ⟨x₀, hx₀K₁, Set.mem_iInter₂.mpr fun y hy => hmmin y hy (hsub hx₀K₁)⟩

/-- Auxiliary approximation step for Bishop's series in Proposition 2.1. -/
private lemma bishop_approx_seq [T2Space X]
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {K₀ : Set X} (hK₀ne : K₀.Nonempty)
    {ℱ : Set (Set X)} (hℱne : ℱ.Nonempty) (hℱpeak : ∀ P ∈ ℱ, IsPeakSet A P)
    (hK₀eq : K₀ = ⋂ P ∈ ℱ, P) (g : C₀(X, ℂ)) (hgK₀ : ∀ x ∈ K₀, ‖g x‖ ≤ 1) :
    ∃ (f : ℕ → C₀(X, ℂ)) (m : ℕ → ℕ),
      (∀ n : ℕ, IsPeakingFunction A (f n)) ∧ (∀ n : ℕ, ∀ x ∈ K₀, f n x = 1) ∧
      (∀ n : ℕ, ∀ x : X, ‖g x‖ < 1 + (2 : ℝ)⁻¹ ^ (n + 2) →
        ‖g x * npowSucc (f n) (m n) x‖ ≤ ‖g x‖) ∧
      (∀ n : ℕ, ∀ x : X, 1 + (2 : ℝ)⁻¹ ^ (n + 2) ≤ ‖g x‖ →
        ‖g x * npowSucc (f n) (m n) x‖ ≤ (2 : ℝ)⁻¹) := by
  classical
  have hex : ∀ n : ℕ, ∃ (fn : C₀(X, ℂ)) (mn : ℕ),
      IsPeakingFunction A fn ∧ (∀ x ∈ K₀, fn x = 1) ∧
      (∀ x : X, ‖g x‖ < 1 + (2 : ℝ)⁻¹ ^ (n + 2) → ‖g x * npowSucc fn mn x‖ ≤ ‖g x‖) ∧
      (∀ x : X, 1 + (2 : ℝ)⁻¹ ^ (n + 2) ≤ ‖g x‖ → ‖g x * npowSucc fn mn x‖ ≤ (2 : ℝ)⁻¹) := by
    intro n
    let ε : ℝ := (2 : ℝ)⁻¹ ^ (n + 2)
    have hε : 0 < ε := pow_pos (by norm_num) _
    let L : Set X := {x : X | 1 + ε ≤ ‖g x‖}
    have hLcomp : IsCompact L := isCompact_setOf_le_norm g (by linarith)
    have hLdisj : Disjoint L (⋂ P : ℱ, (P : Set X)) := by
      refine Set.disjoint_left.mpr fun x hxL hxℱ => ?_
      have hxK₀ : x ∈ K₀ := hK₀eq ▸ Set.mem_iInter₂.mpr fun P hP => Set.mem_iInter.mp hxℱ ⟨P, hP⟩
      have hxL' : 1 + ε ≤ ‖g x‖ := hxL
      linarith [hgK₀ x hxK₀]
    rcases hLcomp.elim_finite_subfamily_closed (fun P : ℱ => (P : Set X))
      (fun P => (hℱpeak P P.2).isClosed) hLdisj with ⟨F, hF⟩
    rcases hℱne with ⟨P₀, hP₀ℱ⟩
    let Pn : Set X := ⋂ P ∈ insert (⟨P₀, hP₀ℱ⟩ : ℱ) F, (P : Set X)
    have hK₀Pn : K₀ ⊆ Pn := hK₀eq ▸ Set.iInter₂_mono' fun P _ => ⟨P, P.2, Set.Subset.rfl⟩
    have hPnpeak : IsPeakSet A Pn := IsPeakSet.biInter_finset (Finset.insert_nonempty _ _)
      (fun P _ => hℱpeak P P.2) (hK₀ne.mono hK₀Pn)
    have hLPn : Disjoint L Pn := hF.mono_right fun x hxPn => Set.mem_iInter₂.mpr fun P hPF =>
      Set.mem_iInter₂.mp hxPn P (Finset.mem_insert_of_mem hPF)
    rcases (isPeakSet_def A Pn).mp hPnpeak with ⟨-, fn, hfnpeak, hPneq⟩
    rcases isPeakingFunction_iff.mp hfnpeak with ⟨-, hfnnorm, -, hfnuniq⟩
    have hfnK₀ : ∀ x ∈ K₀, fn x = 1 := fun x hxK₀ => by
      have hxPn : x ∈ Pn := hK₀Pn hxK₀; rwa [hPneq] at hxPn
    have hfnle : ∀ x : X, ‖fn x‖ ≤ 1 := fun x =>
      (ZeroAtInftyContinuousMap.norm_coe_le_norm fn x).trans hfnnorm.le
    rcases L.eq_empty_or_nonempty with hLempty | hLne
    · refine ⟨fn, 0, hfnpeak, hfnK₀, fun x _ => ?_, fun x (hxL : x ∈ L) => by simp [hLempty] at hxL⟩
      simp only [npowSucc_apply, zero_add, pow_one, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hfnle x)
    · rcases hLcomp.exists_isMaxOn hLne (continuous_norm.comp fn.continuous).continuousOn with
        ⟨yL, hyLL, hyLmax⟩
      set r : ℝ := ‖fn yL‖
      have hr1 : r < 1 := lt_of_le_of_ne (hfnle yL) fun hr_eq =>
        Set.disjoint_left.mp hLPn hyLL (by rw [hPneq]; exact hfnuniq yL hr_eq)
      have hlim : Filter.Tendsto (fun k : ℕ => r ^ (k + 1)) Filter.atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hr1).comp
          (Filter.tendsto_add_atTop_nat 1)
      rcases (hlim.eventually (gt_mem_nhds (by positivity : 0 < ((2 : ℝ) * (‖g‖ + 1))⁻¹))).exists
        with ⟨mn, hmn⟩
      refine ⟨fn, mn, hfnpeak, hfnK₀, fun x _ => ?_, fun x hxL => ?_⟩
      · simp only [npowSucc_apply, norm_mul, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hfnle x))
      · simp only [npowSucc_apply, norm_mul, norm_pow]
        have hpow : ‖fn x‖ ^ (mn + 1) ≤ r ^ (mn + 1) :=
          pow_le_pow_left₀ (norm_nonneg _) (hyLmax hxL) _
        have hg_le : ‖g x‖ ≤ ‖g‖ + 1 :=
          (ZeroAtInftyContinuousMap.norm_coe_le_norm g x).trans (by linarith)
        have hprod : ‖g x‖ * ‖fn x‖ ^ (mn + 1) ≤ (‖g‖ + 1) * (((2 : ℝ) * (‖g‖ + 1))⁻¹) :=
          mul_le_mul hg_le (hpow.trans hmn.le) (pow_nonneg (norm_nonneg _) _) (by positivity)
        have hcancel : (‖g‖ + 1) * (((2 : ℝ) * (‖g‖ + 1))⁻¹) = (2 : ℝ)⁻¹ := by
          have hne0 : ‖g‖ + 1 ≠ 0 := by positivity
          field_simp [hne0]
        linarith
  choose f m hfp hfK₀ hsmall hlarge using hex
  exact ⟨f, m, hfp, hfK₀, hsmall, hlarge⟩

/-- Pointwise geometric bound for Bishop's series when `x` exits some sublevel neighborhood
`{z | ‖g z‖ < 1 + 2⁻¹ ^ (n + 2)}`. -/
private lemma bishop_series_lt_one_of_not_forall_lt {g : C₀(X, ℂ)} {f : ℕ → C₀(X, ℂ)}
    {m : ℕ → ℕ}
    (hsmall : ∀ n : ℕ, ∀ x : X, ‖g x‖ < 1 + (2 : ℝ)⁻¹ ^ (n + 2) →
      ‖g x * npowSucc (f n) (m n) x‖ ≤ ‖g x‖)
    (hlarge : ∀ n : ℕ, ∀ x : X, 1 + (2 : ℝ)⁻¹ ^ (n + 2) ≤ ‖g x‖ →
      ‖g x * npowSucc (f n) (m n) x‖ ≤ (2 : ℝ)⁻¹)
    {x : X} (hex : ∃ n : ℕ, ¬ ‖g x‖ < 1 + (2 : ℝ)⁻¹ ^ (n + 2)) :
    (∑' n : ℕ, ‖(2 : ℂ)⁻¹ ^ (n + 1) * (g x * npowSucc (f n) (m n) x)‖) < 1 := by
  classical
  let N : ℕ := Nat.find hex
  have hN : 1 + (2 : ℝ)⁻¹ ^ (N + 2) ≤ ‖g x‖ := not_lt.mp (Nat.find_spec hex)
  have hbelow : ∀ n < N, ‖g x‖ < 1 + (2 : ℝ)⁻¹ ^ (n + 2) := fun n hn =>
    Classical.not_not.mp (Nat.find_min hex hn)
  have htail_ge : ∀ k : ℕ, 1 + (2 : ℝ)⁻¹ ^ (N + k + 2) ≤ ‖g x‖ := fun k => by
    linarith [pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
      (by omega : N + 2 ≤ N + k + 2)]
  have hterm_norm : ∀ n : ℕ,
      ‖(2 : ℂ)⁻¹ ^ (n + 1) * (g x * npowSucc (f n) (m n) x)‖ =
        (2 : ℝ)⁻¹ ^ (n + 1) * ‖g x * npowSucc (f n) (m n) x‖ := fun n => by
    simp [norm_pow, norm_inv]
  have hsum_term : Summable fun n : ℕ =>
      ‖(2 : ℂ)⁻¹ ^ (n + 1) * (g x * npowSucc (f n) (m n) x)‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) summable_geometric_two
    rw [hterm_norm]
    have hbound2 : ‖g x * npowSucc (f n) (m n) x‖ ≤ 2 := by
      by_cases hlt : ‖g x‖ < 1 + (2 : ℝ)⁻¹ ^ (n + 2)
      · have h1 : (2 : ℝ)⁻¹ ^ (n + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith [hsmall n x hlt]
      · linarith [hlarge n x (not_lt.mp hlt)]
    calc (2 : ℝ)⁻¹ ^ (n + 1) * ‖g x * npowSucc (f n) (m n) x‖
      _ ≤ (2 : ℝ)⁻¹ ^ (n + 1) * 2 := by gcongr
      _ = ((1 : ℝ) / 2) ^ n := by rw [pow_succ, one_div]; ring
  rw [← hsum_term.sum_add_tsum_nat_add N]
  have htail_bound :
      (∑' k : ℕ, ‖(2 : ℂ)⁻¹ ^ (k + N + 1) * (g x * npowSucc (f (k + N)) (m (k + N)) x)‖) ≤
        (2 : ℝ)⁻¹ ^ (N + 1) := by
    calc (∑' k : ℕ, ‖(2 : ℂ)⁻¹ ^ (k + N + 1) * (g x * npowSucc (f (k + N)) (m (k + N)) x)‖)
      _ ≤ ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (N + 2) * ((1 : ℝ) / 2) ^ k := by
          refine (hsum_term.comp_injective (add_left_injective N)).tsum_le_tsum (fun k => ?_)
            (summable_geometric_two.mul_left _)
          rw [hterm_norm]
          have hlg := hlarge (k + N) x (by simpa [Nat.add_comm k N] using htail_ge k)
          calc (2 : ℝ)⁻¹ ^ (k + N + 1) * ‖g x * npowSucc (f (k + N)) (m (k + N)) x‖
            _ ≤ (2 : ℝ)⁻¹ ^ (k + N + 1) * (2 : ℝ)⁻¹ := by gcongr
            _ = (2 : ℝ)⁻¹ ^ (N + 2) * ((1 : ℝ) / 2) ^ k := by
                rw [show k + N + 1 = (N + 1) + k by omega, pow_add, pow_succ, one_div]; ring
      _ = (2 : ℝ)⁻¹ ^ (N + 1) := by
          rw [tsum_mul_left, tsum_geometric_two, show N + 2 = (N + 1) + 1 by omega, pow_succ]; ring
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · simp only [hN0, Finset.range_zero, Finset.sum_empty, zero_add] at htail_bound ⊢
    linarith [show (2 : ℝ)⁻¹ ^ (0 + 1) = (2 : ℝ)⁻¹ by norm_num]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hNpos.ne'
    simp only [hk, Nat.succ_eq_add_one] at htail_bound ⊢
    have hbelow_k : ∀ n < k + 1, ‖g x‖ < 1 + (2 : ℝ)⁻¹ ^ (n + 2) := fun n hn => hbelow n (hk ▸ hn)
    have hgx_lt : ‖g x‖ < 1 + (2 : ℝ)⁻¹ ^ (k + 2) := hbelow_k k (Nat.lt_succ_self k)
    have hinit_bound :
        (∑ n ∈ Finset.range (k + 1), ‖(2 : ℂ)⁻¹ ^ (n + 1) * (g x * npowSucc (f n) (m n) x)‖) ≤
          (1 + (2 : ℝ)⁻¹ ^ (k + 2)) * (1 - (2 : ℝ)⁻¹ ^ (k + 1)) := by
      calc (∑ n ∈ Finset.range (k + 1), ‖(2 : ℂ)⁻¹ ^ (n + 1) * (g x * npowSucc (f n) (m n) x)‖)
        _ ≤ ∑ n ∈ Finset.range (k + 1), (1 + (2 : ℝ)⁻¹ ^ (k + 2)) * (2 : ℝ)⁻¹ ^ (n + 1) := by
            refine Finset.sum_le_sum fun n hn => ?_
            rw [hterm_norm]
            have h1 := hsmall n x (hbelow_k n (Finset.mem_range.mp hn))
            nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) (n + 1)]
        _ = (1 + (2 : ℝ)⁻¹ ^ (k + 2)) * (1 - (2 : ℝ)⁻¹ ^ (k + 1)) := by
            rw [← Finset.mul_sum]; congr 1
            have hgeom : (∑ n ∈ Finset.range (k + 1), (2 : ℝ)⁻¹ ^ (n + 1)) =
                (2 : ℝ)⁻¹ * ∑ n ∈ Finset.range (k + 1), ((1 : ℝ) / 2) ^ n := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun n _ => by rw [pow_succ, one_div]; ring
            rw [hgeom, geom_sum_eq (by norm_num : (1 : ℝ) / 2 ≠ 1)]; ring
    have hpos_pow : 0 < (2 : ℝ)⁻¹ ^ (2 * k + 3) := pow_pos (by norm_num) _
    have halg :
        (1 + (2 : ℝ)⁻¹ ^ (k + 2)) * (1 - (2 : ℝ)⁻¹ ^ (k + 1)) + (2 : ℝ)⁻¹ ^ (k + 1 + 1) =
          1 - (2 : ℝ)⁻¹ ^ (2 * k + 3) := by
      have h1 : (2 : ℝ)⁻¹ ^ (k + 2) = (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ (k + 1) := by
        rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]; ring
      have h2 : (2 : ℝ)⁻¹ ^ (2 * k + 3) = (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ (k + 1)) ^ 2 := by
        rw [← pow_mul, show 2 * k + 3 = (k + 1) * 2 + 1 by omega, pow_succ]; ring
      rw [h1, h2]; ring
    linarith

/-- Bishop's peak-set slice lemma: if `K₀` is a nonempty weak peak set of a uniformly closed
function algebra `A`, `g ∈ A` satisfies `‖g x‖ ≤ 1` for all `x ∈ K₀`, and `g y₀ = 1` for some
`y₀ ∈ K₀`, then `{x ∈ K₀ | g x = 1}` is a weak peak set of `A`. -/
private lemma isWeakPeakSet_inter_eq_one [T2Space X]
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} (hA : IsUniformlyClosedFunctionAlgebra A)
    {K₀ : Set X} (hK₀ : IsWeakPeakSet A K₀) (hK₀ne : K₀.Nonempty)
    {g : C₀(X, ℂ)} (hgA : g ∈ A) (hgK₀ : ∀ x ∈ K₀, ‖g x‖ ≤ 1)
    {y₀ : X} (hy₀K₀ : y₀ ∈ K₀) (hy₀g : g y₀ = 1) :
    IsWeakPeakSet A (K₀ ∩ {x : X | g x = 1}) := by
  rcases (isWeakPeakSet_def A K₀).mp hK₀ with ⟨ℱ, ⟨P₀, hP₀ℱ⟩, hℱpeak, hK₀eq⟩
  rcases (isPeakSet_def A P₀).mp (hℱpeak P₀ hP₀ℱ) with ⟨-, f₀, hf₀peak, hP₀eq⟩
  rcases isPeakingFunction_iff.mp hf₀peak with ⟨hf₀A, hf₀norm, -, hf₀uniq⟩
  have hf₀K₀ : ∀ x ∈ K₀, f₀ x = 1 := fun x hx => by
    have hxP₀ : x ∈ P₀ := Set.mem_iInter₂.mp (hK₀eq ▸ hx) P₀ hP₀ℱ; rwa [hP₀eq] at hxP₀
  have hf₀le : ∀ x : X, ‖f₀ x‖ ≤ 1 := fun x =>
    (ZeroAtInftyContinuousMap.norm_coe_le_norm f₀ x).trans hf₀norm.le
  rcases bishop_approx_seq hK₀ne ⟨P₀, hP₀ℱ⟩ hℱpeak hK₀eq g hgK₀ with
    ⟨f, m, hfp, hfK₀, hsmall, hlarge⟩
  have : CompleteSpace A := ((isUniformlyClosedFunctionAlgebra_def A).mp hA).1.completeSpace_coe
  let a : ℕ → A := fun n =>
    (2 : ℂ)⁻¹ ^ (n + 1) •
      (⟨g, hgA⟩ * ⟨npowSucc (f n) (m n), npowSucc_mem ((isPeakingFunction_iff.mp (hfp n)).1) (m n)⟩)
  have ha_eval : ∀ (n : ℕ) (x : X),
      ((a n : A) : C₀(X, ℂ)) x = (2 : ℂ)⁻¹ ^ (n + 1) * (g x * npowSucc (f n) (m n) x) := by
    intro n x
    change (((2 : ℂ)⁻¹ ^ (n + 1)) • (g * npowSucc (f n) (m n))) x = _
    simp only [smul_apply, mul_apply, smul_eq_mul]
  have hterm_dom : ∀ (n : ℕ) (x : X),
      ‖(2 : ℂ)⁻¹ ^ (n + 1) * (g x * npowSucc (f n) (m n) x)‖ ≤ ((1 : ℝ) / 2) ^ n := by
    intro n x
    rw [norm_mul, norm_pow, norm_inv, Complex.norm_ofNat]
    have hbound : ‖g x * npowSucc (f n) (m n) x‖ ≤ 2 := by
      by_cases hlt : ‖g x‖ < 1 + (2 : ℝ)⁻¹ ^ (n + 2)
      · have h1 : (2 : ℝ)⁻¹ ^ (n + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith [hsmall n x hlt]
      · linarith [hlarge n x (not_lt.mp hlt)]
    calc (2 : ℝ)⁻¹ ^ (n + 1) * ‖g x * npowSucc (f n) (m n) x‖
      _ ≤ (2 : ℝ)⁻¹ ^ (n + 1) * 2 := by gcongr
      _ = ((1 : ℝ) / 2) ^ n := by rw [pow_succ, one_div]; ring
  have hsumA : Summable a := by
    refine Summable.of_norm_bounded summable_geometric_two fun n => ?_
    change ‖((a n : A) : C₀(X, ℂ))‖ ≤ ((1 : ℝ) / 2) ^ n
    exact (ZeroAtInftyContinuousMap.norm_le (by positivity)).mpr fun x => by
      rw [ha_eval]; exact hterm_dom n x
  let h : C₀(X, ℂ) := ((∑' n : ℕ, a n : A) : C₀(X, ℂ))
  have hhA : h ∈ A := (∑' n : ℕ, a n).2
  have hh_eval : ∀ x : X,
      h x = ∑' n : ℕ, (2 : ℂ)⁻¹ ^ (n + 1) * (g x * npowSucc (f n) (m n) x) := by
    intro x
    let incl : A →L[ℂ] C₀(X, ℂ) := ⟨A.toSubmodule.subtype, continuous_subtype_val⟩
    let ev : A →L[ℂ] ℂ := (ZeroAtInftyContinuousMap.evalCLM ℂ x).comp incl
    have hev : ev (∑' n : ℕ, a n) = ∑' n : ℕ, ev (a n) := ev.map_tsum hsumA
    have hev_apply : ∀ b : A, ev b = ((b : A) : C₀(X, ℂ)) x := fun b =>
      ZeroAtInftyContinuousMap.evalCLM_apply (𝕜 := ℂ) x (b : C₀(X, ℂ))
    rw [hev_apply] at hev; simp_rw [hev_apply, ha_eval] at hev; exact hev
  have hhK₀ : ∀ x ∈ K₀, h x = g x := by
    intro x hxK₀; rw [hh_eval x]
    have hterm : ∀ n : ℕ, (2 : ℂ)⁻¹ ^ (n + 1) * (g x * npowSucc (f n) (m n) x) =
        g x * ((1 / 2 : ℂ) * ((1 / 2 : ℂ) ^ n)) := fun n => by
      rw [npowSucc_apply, hfK₀ n x hxK₀, one_pow, mul_one, pow_succ']; ring
    simp_rw [hterm]; rw [tsum_mul_left, tsum_mul_left,
      tsum_geometric_of_norm_lt_one (by norm_num)]; norm_num
  have hhle : ∀ x : X, ‖h x‖ ≤ 1 := by
    intro x; rw [hh_eval x]
    have hsum_norm : Summable fun n : ℕ =>
        ‖(2 : ℂ)⁻¹ ^ (n + 1) * (g x * npowSucc (f n) (m n) x)‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hterm_dom n x)
        summable_geometric_two
    by_cases hex : ∃ n : ℕ, ¬ ‖g x‖ < 1 + (2 : ℝ)⁻¹ ^ (n + 2)
    · exact (norm_tsum_le_tsum_norm hsum_norm).trans
        (bishop_series_lt_one_of_not_forall_lt hsmall hlarge hex).le
    · push Not at hex
      have hgx1 : ‖g x‖ ≤ 1 := by
        by_contra hgt
        have hlim : Filter.Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ (n + 2)) Filter.atTop (nhds 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
            (by norm_num : (2 : ℝ)⁻¹ < 1)).comp (Filter.tendsto_add_atTop_nat 2)
        rcases (hlim.eventually (gt_mem_nhds (sub_pos.mpr (not_le.mp hgt)))).exists with ⟨n, hn⟩
        have hlt_n : (2 : ℝ)⁻¹ ^ (n + 2) < ‖g x‖ - 1 := hn
        linarith [hex n]
      have hsum_rhs : Summable fun n : ℕ => (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n) :=
        summable_geometric_two.mul_left _
      calc ‖∑' n : ℕ, (2 : ℂ)⁻¹ ^ (n + 1) * (g x * npowSucc (f n) (m n) x)‖
        _ ≤ ∑' n : ℕ, ‖(2 : ℂ)⁻¹ ^ (n + 1) * (g x * npowSucc (f n) (m n) x)‖ :=
            norm_tsum_le_tsum_norm hsum_norm
        _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n) := by
            refine hsum_norm.tsum_le_tsum (fun n => ?_) hsum_rhs
            rw [norm_mul, norm_pow, norm_inv, Complex.norm_ofNat]
            calc (2 : ℝ)⁻¹ ^ (n + 1) * ‖g x * npowSucc (f n) (m n) x‖
              _ ≤ (2 : ℝ)⁻¹ ^ (n + 1) * 1 := by gcongr; exact (hsmall n x (hex n)).trans hgx1
              _ = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n) := by rw [pow_succ']; ring
        _ = 1 := by rw [tsum_mul_left, tsum_geometric_two]; norm_num
  rcases isPeakingFunction_half_add hhA hf₀A hhle hf₀le
    (by rw [hhK₀ y₀ hy₀K₀, hy₀g]) (hf₀K₀ y₀ hy₀K₀)
    (fun x hhf₀ hhn1 => hhf₀.trans (hf₀uniq x (hhf₀ ▸ hhn1))) with ⟨-, hPh', hh'iff⟩
  set h' : C₀(X, ℂ) := (2 : ℂ)⁻¹ • (h + f₀)
  refine (isWeakPeakSet_def A _).mpr
    ⟨insert {x : X | h' x = 1} ℱ, Set.insert_nonempty _ _, ?_, ?_⟩
  · rintro P (rfl | hPℱ)
    · exact hPh'
    · exact hℱpeak P hPℱ
  · ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_insert_iff]
    rw [hK₀eq]; simp only [Set.mem_iInter]
    refine ⟨fun ⟨hxℱ, hxg⟩ P hp => ?_, fun hall => ?_⟩
    · rcases hp with rfl | hPℱ
      · have hxK₀ : x ∈ K₀ := hK₀eq ▸ Set.mem_iInter₂.mpr hxℱ
        exact (hh'iff x).mpr ⟨by rw [hhK₀ x hxK₀, hxg], hf₀K₀ x hxK₀⟩
      · exact hxℱ P hPℱ
    · have hxℱ : ∀ P ∈ ℱ, x ∈ P := fun P hPℱ => hall P (Or.inr hPℱ)
      have hxK₀ : x ∈ K₀ := hK₀eq ▸ Set.mem_iInter₂.mpr hxℱ
      have hxh : h x = 1 := ((hh'iff x).mp (hall _ (Or.inl rfl))).1
      exact ⟨hxℱ, (hhK₀ x hxK₀).symm.trans hxh⟩

/-- Every nonempty weak peak set `W` of a uniformly closed function algebra `A` on a Hausdorff
space `X` contains a weak peak point `x ∈ W ∩ choquetBoundary A`. -/
theorem exists_isWeakPeakPoint_of_isWeakPeakSet [T2Space X]
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} (hA : IsUniformlyClosedFunctionAlgebra A)
    {W : Set X} (hW : IsWeakPeakSet A W) (hWne : W.Nonempty) :
    ∃ x ∈ W, x ∈ choquetBoundary A := by
  rcases exists_minimal_weakPeakSet hW hWne with ⟨K₀, hK₀W, hK₀min⟩
  rcases hK₀min.prop with ⟨-, hK₀wpeak, hK₀ne⟩
  rcases (isStronglySeparating_def (A : Set C₀(X, ℂ))).mp
    ((isUniformlyClosedFunctionAlgebra_def A).mp hA).2 with ⟨-, hsep2⟩
  have hsub : K₀.Subsingleton := by
    intro x₁ hx₁ x₂ hx₂
    by_contra hx₁₂
    rcases hsep2 x₁ x₂ hx₁₂ with ⟨g₀, hg₀A, hg₀sep⟩
    rcases hK₀wpeak.isCompact.exists_isMaxOn hK₀ne
      (continuous_norm.comp g₀.continuous).continuousOn with ⟨y₀, hy₀K₀, hy₀max⟩
    have hgy₀_ne : g₀ y₀ ≠ 0 := fun h0 => hg₀sep
      ((norm_le_zero_iff.mp (by simpa [h0] using hy₀max hx₁)).trans
        (norm_le_zero_iff.mp (by simpa [h0] using hy₀max hx₂)).symm)
    let g : C₀(X, ℂ) := (g₀ y₀)⁻¹ • g₀
    have hg_eval : ∀ x : X, g x = (g₀ y₀)⁻¹ * g₀ x := fun x => by simp [g, smul_apply, smul_eq_mul]
    have hgA : g ∈ A := A.smul_mem (g₀ y₀)⁻¹ hg₀A
    have hgy₀ : g y₀ = 1 := by rw [hg_eval, inv_mul_cancel₀ hgy₀_ne]
    have hgK₀ : ∀ x ∈ K₀, ‖g x‖ ≤ 1 := fun x hxK₀ => by
      rw [hg_eval, norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hgy₀_ne), mul_one]
      exact hy₀max hxK₀
    let E : Set X := K₀ ∩ {x : X | g x = 1}
    have hK₀subE : K₀ ⊆ E := hK₀min.le_of_le
      ⟨Set.inter_subset_left.trans hK₀W,
        isWeakPeakSet_inter_eq_one hA hK₀wpeak hK₀ne hgA hgK₀ hy₀K₀ hgy₀, ⟨y₀, hy₀K₀, hgy₀⟩⟩
      Set.inter_subset_left
    have hg_eq : g x₁ = g x₂ := ((hK₀subE hx₁).2).trans ((hK₀subE hx₂).2).symm
    rw [hg_eval, hg_eval] at hg_eq
    exact hg₀sep (mul_left_cancel₀ (inv_ne_zero hgy₀_ne) hg_eq)
  rcases hK₀ne with ⟨x₀, hx₀K₀⟩
  refine ⟨x₀, hK₀W hx₀K₀, ?_⟩
  rw [mem_choquetBoundary_iff, isWeakPeakPoint_def, ← hsub.eq_singleton_of_mem hx₀K₀]
  exact hK₀wpeak

/-- Helper producing a Choquet boundary point where a nonzero `f ∈ A` attains its norm. -/
private lemma exists_mem_choquetBoundary_norm_eq_of_ne_zero [T2Space X]
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} (hA : IsUniformlyClosedFunctionAlgebra A)
    {f : C₀(X, ℂ)} (hfA : f ∈ A) (hf : f ≠ 0) :
    ∃ x ∈ choquetBoundary A, ‖f x‖ = ‖f‖ := by
  rcases exists_norm_eq_of_ne_zero hf with ⟨y₀, hy₀norm⟩
  have hfy₀_ne : f y₀ ≠ 0 := fun h0 => hf (norm_eq_zero.mp (by simpa [h0] using hy₀norm.symm))
  let u : C₀(X, ℂ) := (f y₀)⁻¹ • f
  have hu_eval : ∀ x : X, u x = (f y₀)⁻¹ * f x := fun x => by simp [u, smul_apply, smul_eq_mul]
  have huA : u ∈ A := A.smul_mem (f y₀)⁻¹ hfA
  have huy₀ : u y₀ = 1 := by rw [hu_eval, inv_mul_cancel₀ hfy₀_ne]
  have hule : ∀ x : X, ‖u x‖ ≤ 1 := fun x => by
    rw [hu_eval, norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hfy₀_ne), mul_one, hy₀norm]
    exact ZeroAtInftyContinuousMap.norm_coe_le_norm f x
  have hu2le : ∀ x : X, ‖(u * u) x‖ ≤ 1 := fun x => by
    rw [mul_apply, norm_mul]; nlinarith [norm_nonneg (u x), hule x]
  rcases isPeakingFunction_half_add huA (A.mul_mem huA huA) hule hu2le huy₀
    (by simp [mul_apply, huy₀]) (fun x heq hn1 => by
      have hne0 : u x ≠ 0 := fun h0 => by simp [h0] at hn1
      exact mul_left_cancel₀ hne0 (by simpa [mul_apply] using heq.symm)) with ⟨-, hPv, hviff⟩
  set v : C₀(X, ℂ) := (2 : ℂ)⁻¹ • (u + u * u)
  rcases exists_isWeakPeakPoint_of_isWeakPeakSet hA hPv.isWeakPeakSet
    ⟨y₀, (hviff y₀).mpr ⟨huy₀, by simp [mul_apply, huy₀]⟩⟩ with ⟨x, hxP, hxCh⟩
  have hux1 : u x = 1 := ((hviff x).mp hxP).1
  rw [hu_eval] at hux1
  have hfx_eq : f x = f y₀ := by
    calc f x = f y₀ * ((f y₀)⁻¹ * f x) := by rw [← mul_assoc, mul_inv_cancel₀ hfy₀_ne, one_mul]
      _ = f y₀ := by rw [hux1, mul_one]
  exact ⟨x, hxCh, by rw [hfx_eq, hy₀norm]⟩

/-- The Choquet boundary of a uniformly closed function algebra on a nonempty Hausdorff space is
nonempty. -/
theorem choquetBoundary_nonempty [Nonempty X] [T2Space X]
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} (hA : IsUniformlyClosedFunctionAlgebra A) :
    (choquetBoundary A).Nonempty := by
  inhabit X
  rcases (isStronglySeparating_def (A : Set C₀(X, ℂ))).mp
    ((isUniformlyClosedFunctionAlgebra_def A).mp hA).2 with ⟨hsep1, -⟩
  rcases hsep1 default with ⟨f, hfA, hfx₀⟩
  rcases exists_mem_choquetBoundary_norm_eq_of_ne_zero hA hfA (fun h0 => hfx₀ (by simp [h0]))
    with ⟨x, hxCh, -⟩
  exact ⟨x, hxCh⟩

/-- Every element `f ∈ A` attains its supremum norm at some point of the Choquet boundary
`choquetBoundary A`. -/
theorem exists_mem_choquetBoundary_norm_eq [Nonempty X] [T2Space X]
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} (hA : IsUniformlyClosedFunctionAlgebra A)
    {f : C₀(X, ℂ)} (hfA : f ∈ A) :
    ∃ x ∈ choquetBoundary A, ‖f x‖ = ‖f‖ := by
  by_cases hf : f = 0
  · rcases choquetBoundary_nonempty hA with ⟨x, hxCh⟩
    exact ⟨x, hxCh, by simp [hf]⟩
  · exact exists_mem_choquetBoundary_norm_eq_of_ne_zero hA hfA hf

/-- For every `ε > 0`, `x ∈ choquetBoundary A`, and open neighborhood `O` of `x`, there exists a
peaking function `u` for `A` with `u x = 1` and `‖u z‖ < ε` for all `z ∉ O`. -/
theorem exists_peakingFunction_lt_of_isOpen [T2Space X]
    {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)} {ε : ℝ} (hε : 0 < ε)
    {x : X} (hx : x ∈ choquetBoundary A) {O : Set X} (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ u : C₀(X, ℂ), IsPeakingFunction A u ∧ u x = 1 ∧ ∀ z ∉ O, ‖u z‖ < ε := by
  classical
  have hxw : IsWeakPeakSet A {x} := (isWeakPeakPoint_def A x).mp (mem_choquetBoundary_iff.mp hx)
  rcases (isWeakPeakSet_def A {x}).mp hxw with ⟨ℱ, ⟨P₀, hP₀ℱ⟩, hℱpeak, hxℱ⟩
  have hdisj : Disjoint (P₀ \ O) (⋂ P : ℱ, (P : Set X)) := by
    refine Set.disjoint_left.mpr fun z hzPO hzℱ => ?_
    have hzx : z = x := Set.mem_singleton_iff.mp
      (hxℱ ▸ Set.mem_iInter₂.mpr fun P hP => Set.mem_iInter.mp hzℱ ⟨P, hP⟩)
    exact hzPO.2 (hzx ▸ hxO)
  rcases ((hℱpeak P₀ hP₀ℱ).isCompact.diff hO).elim_finite_subfamily_closed
    (fun P : ℱ => (P : Set X)) (fun P => (hℱpeak P P.2).isClosed) hdisj with ⟨F, hF⟩
  let P₁ : Set X := ⋂ P ∈ insert (⟨P₀, hP₀ℱ⟩ : ℱ) F, (P : Set X)
  have hxP₁ : x ∈ P₁ := by
    refine Set.mem_iInter₂.mpr fun P _ => ?_
    have hx' : x ∈ ⋂ Q ∈ ℱ, Q := hxℱ ▸ Set.mem_singleton x
    exact Set.mem_iInter₂.mp hx' P P.2
  have hP₁peak : IsPeakSet A P₁ := IsPeakSet.biInter_finset (Finset.insert_nonempty _ _)
    (fun P _ => hℱpeak P P.2) ⟨x, hxP₁⟩
  have hP₁O : P₁ ⊆ O := fun z hzP₁ => Classical.byContradiction fun hzO =>
    Set.disjoint_left.mp hF
      ⟨Set.mem_iInter₂.mp hzP₁ ⟨P₀, hP₀ℱ⟩ (Finset.mem_insert_self _ _), hzO⟩
      (Set.mem_iInter₂.mpr fun P hPF => Set.mem_iInter₂.mp hzP₁ P (Finset.mem_insert_of_mem hPF))
  rcases (isPeakSet_def A P₁).mp hP₁peak with ⟨-, f, hfpeak, hP₁eq⟩
  rcases isPeakingFunction_iff.mp hfpeak with ⟨hfA, hfnorm, -, hfuniq⟩
  have hfx1 : f x = 1 := by rwa [hP₁eq] at hxP₁
  have hfle : ∀ z : X, ‖f z‖ ≤ 1 := fun z =>
    (ZeroAtInftyContinuousMap.norm_coe_le_norm f z).trans hfnorm.le
  let K : Set X := {z : X | ε ≤ ‖f z‖} \ O
  have hKcomp : IsCompact K := (isCompact_setOf_le_norm f hε).diff hO
  rcases K.eq_empty_or_nonempty with hKempty | hKne
  · refine ⟨f, hfpeak, hfx1, fun z hzO => lt_of_not_ge fun hge => ?_⟩
    have hzK : z ∈ K := ⟨hge, hzO⟩; simp [hKempty] at hzK
  · rcases hKcomp.exists_isMaxOn hKne (continuous_norm.comp f.continuous).continuousOn with
      ⟨yK, hyKK, hyKmax⟩
    set r : ℝ := ‖f yK‖
    have hr1 : r < 1 := lt_of_le_of_ne (hfle yK) fun hr_eq =>
      hyKK.2 (hP₁O (by rw [hP₁eq]; exact hfuniq yK hr_eq))
    have hlim : Filter.Tendsto (fun n : ℕ => r ^ (n + 1)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hr1).comp
        (Filter.tendsto_add_atTop_nat 1)
    rcases (hlim.eventually (gt_mem_nhds hε)).exists with ⟨n, hn⟩
    let u : C₀(X, ℂ) := npowSucc f n
    have hux1 : u x = 1 := by simp [u, npowSucc_apply, hfx1]
    have hule : ∀ z : X, ‖u z‖ ≤ 1 := fun z => by
      simp only [u, npowSucc_apply, norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hfle z)
    have hunorm : ‖u‖ = 1 := le_antisymm ((ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr hule)
      (by simpa [hux1] using ZeroAtInftyContinuousMap.norm_coe_le_norm u x)
    have hupeak : IsPeakingFunction A u := by
      refine isPeakingFunction_iff.mpr ⟨npowSucc_mem hfA n, hunorm, ⟨x, hux1⟩, fun z hz => ?_⟩
      simp only [u, npowSucc_apply, norm_pow] at hz
      have hfz1 : ‖f z‖ = 1 := le_antisymm (hfle z) (by
        by_contra hlt
        have hpowlt : ‖f z‖ ^ (n + 1) < 1 ^ (n + 1) :=
          pow_lt_pow_left₀ (not_le.mp hlt) (norm_nonneg _) (Nat.succ_ne_zero n)
        rw [one_pow] at hpowlt; linarith)
      simp [u, npowSucc_apply, hfuniq z hfz1]
    refine ⟨u, hupeak, hux1, fun z hzO => ?_⟩
    simp only [u, npowSucc_apply, norm_pow]
    by_cases hzε : ε ≤ ‖f z‖
    · exact (pow_le_pow_left₀ (norm_nonneg _) (hyKmax ⟨hzε, hzO⟩) _).trans_lt hn
    · exact (pow_le_of_le_one (norm_nonneg _) (hfle z) (Nat.succ_ne_zero n)).trans_lt
        (not_le.mp hzε)

/-- For every `x ∈ choquetBoundary A`, the set `peakingAt A x` of peaking functions at `x` in
`S(A)` is nonempty. -/
theorem peakingAt_nonempty [T2Space X] {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)}
    {x : X} (hx : x ∈ choquetBoundary A) :
    (peakingAt A x).Nonempty := by
  rcases exists_peakingFunction_lt_of_isOpen zero_lt_one hx isOpen_univ (Set.mem_univ x) with
    ⟨u, hupeak, hux1, -⟩
  rcases isPeakingFunction_iff.mp hupeak with ⟨huA, hunorm, -, -⟩
  let uA : A := ⟨u, huA⟩
  have huAnorm : ‖uA‖ = 1 := hunorm
  exact ⟨⟨uA, by simp [huAnorm]⟩, by simp [mem_peakingAt_iff, uA, hupeak, hux1]⟩

/-- For every `lam ∈ 𝕋` and `x ∈ choquetBoundary A`, `rotPeakingAt A lam x ⊆ valAtSet A lam x`. -/
theorem rotPeakingAt_subset_valAtSet {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)}
    (lam : Circle) (x : X) :
    rotPeakingAt A lam x ⊆ valAtSet A lam x := by
  intro g hg
  rcases mem_rotPeakingAt_iff.mp hg with ⟨f, hf, hgf⟩
  rw [mem_valAtSet_iff, hgf]
  change ((lam : ℂ) • ((f : A) : C₀(X, ℂ))) x = (lam : ℂ)
  rw [smul_apply, smul_eq_mul, (mem_peakingAt_iff.mp hf).2, mul_one]

/-- For `f ∈ rotPeakingAt A lam x`, the peak locus `peakAtSet A f` equals
`{z ∈ choquetBoundary A | (f : A) z = (lam : ℂ)}`. -/
theorem peakAtSet_eq_preimage_eq {A : NonUnitalSubalgebra ℂ C₀(X, ℂ)}
    {lam : Circle} {x : X} {f : Metric.sphere (0 : A) 1} (hf : f ∈ rotPeakingAt A lam x) :
    peakAtSet A f = {z : X | z ∈ choquetBoundary A ∧ ((f : A) : C₀(X, ℂ)) z = (lam : ℂ)} := by
  rcases mem_rotPeakingAt_iff.mp hf with ⟨u, hu, hfu⟩
  rcases isPeakingFunction_iff.mp (mem_peakingAt_iff.mp hu).1 with ⟨-, -, -, huuniq⟩
  have hfeval : ∀ z : X, ((f : A) : C₀(X, ℂ)) z = (lam : ℂ) * ((u : A) : C₀(X, ℂ)) z := fun z => by
    rw [hfu]; change ((lam : ℂ) • ((u : A) : C₀(X, ℂ))) z = _; rw [smul_apply, smul_eq_mul]
  ext z
  simp only [mem_peakAtSet_iff, Set.mem_ofPred_eq, hfeval, norm_mul, Circle.norm_coe, one_mul]
  refine and_congr_right fun _ => ⟨fun hnorm1 => by rw [huuniq z hnorm1, mul_one], fun heq => ?_⟩
  have huz1 : ((u : A) : C₀(X, ℂ)) z = 1 :=
    mul_left_cancel₀ (Circle.coe_ne_zero lam) (heq.trans (mul_one (lam : ℂ)).symm)
  simp [huz1]

end ChoquetBoundaryTheory

section CircleIsometries

/-- Inner-product preservation on `Metric.sphere (0 : ℂ) 1` for any distance-preserving map
`β : Metric.sphere (0 : ℂ) 1 → ℂ` mapping into the unit circle. -/
private lemma circle_re_im_inner_eq {β : Metric.sphere (0 : ℂ) 1 → ℂ}
    (hnorm : ∀ z : Metric.sphere (0 : ℂ) 1, ‖β z‖ = 1)
    (hdist : ∀ u v : Metric.sphere (0 : ℂ) 1, ‖β u - β v‖ = ‖u.1 - v.1‖)
    (u v : Metric.sphere (0 : ℂ) 1) :
    (β u).re * (β v).re + (β u).im * (β v).im = u.1.re * v.1.re + u.1.im * v.1.im := by
  have hu1 : u.1.re * u.1.re + u.1.im * u.1.im = 1 := by
    rw [re_sq_add_im_sq_eq_norm_sq, show ‖u.1‖ = 1 by simp, one_pow]
  have hv1 : v.1.re * v.1.re + v.1.im * v.1.im = 1 := by
    rw [re_sq_add_im_sq_eq_norm_sq, show ‖v.1‖ = 1 by simp, one_pow]
  have hbu1 : (β u).re * (β u).re + (β u).im * (β u).im = 1 := by
    rw [re_sq_add_im_sq_eq_norm_sq, hnorm u, one_pow]
  have hbv1 : (β v).re * (β v).re + (β v).im * (β v).im = 1 := by
    rw [re_sq_add_im_sq_eq_norm_sq, hnorm v, one_pow]
  have hdsq : (β u - β v).re * (β u - β v).re + (β u - β v).im * (β u - β v).im =
      (u.1 - v.1).re * (u.1 - v.1).re + (u.1 - v.1).im * (u.1 - v.1).im := by
    rw [re_sq_add_im_sq_eq_norm_sq, re_sq_add_im_sq_eq_norm_sq, hdist u v]
  simp only [Complex.sub_re, Complex.sub_im] at hdsq
  linarith [show ((β u).re - (β v).re) * ((β u).re - (β v).re) +
      ((β u).im - (β v).im) * ((β u).im - (β v).im) =
      ((β u).re * (β u).re + (β u).im * (β u).im) +
        ((β v).re * (β v).re + (β v).im * (β v).im) -
        2 * ((β u).re * (β v).re + (β u).im * (β v).im) by ring,
    show (u.1.re - v.1.re) * (u.1.re - v.1.re) + (u.1.im - v.1.im) * (u.1.im - v.1.im) =
      (u.1.re * u.1.re + u.1.im * u.1.im) + (v.1.re * v.1.re + v.1.im * v.1.im) -
        2 * (u.1.re * v.1.re + u.1.im * v.1.im) by ring]

/-- Every surjective isometry `α : Metric.sphere (0 : ℂ) 1 ≃ᵢ Metric.sphere (0 : ℂ) 1` of the
complex unit circle has the form `α(λ) = α(1) * λ` for all `λ` or `α(λ) = α(1) * star λ` for all
`λ`. -/
theorem circle_isometryEquiv_dichotomy
    (α : Metric.sphere (0 : ℂ) 1 ≃ᵢ Metric.sphere (0 : ℂ) 1) :
    (∀ lam : Metric.sphere (0 : ℂ) 1,
        (α lam : ℂ) = (α ⟨1, by simp⟩ : ℂ) * lam.1) ∨
      (∀ lam : Metric.sphere (0 : ℂ) 1,
        (α lam : ℂ) = (α ⟨1, by simp⟩ : ℂ) * star lam.1) := by
  let e1 : Metric.sphere (0 : ℂ) 1 := ⟨1, by simp⟩
  let ei : Metric.sphere (0 : ℂ) 1 := ⟨Complex.I, by simp⟩
  let c : ℂ := (α e1 : ℂ)
  have hc_norm : ‖c‖ = 1 := by simp [c]
  have hc_mul : c * star c = 1 := by
    change c * starRingEnd ℂ c = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc_norm]; norm_num
  let β : Metric.sphere (0 : ℂ) 1 → ℂ := fun z => star c * (α z : ℂ)
  have hβ_norm : ∀ z : Metric.sphere (0 : ℂ) 1, ‖β z‖ = 1 := fun z => by
    have hz : ‖(α z : ℂ)‖ = 1 := by simp
    simp [β, hc_norm, hz]
  have hβ_e1 : β e1 = 1 := by simpa [β, c, mul_comm] using hc_mul
  have hβ_dist : ∀ u v : Metric.sphere (0 : ℂ) 1, ‖β u - β v‖ = ‖u.1 - v.1‖ := fun u v => by
    have hα : ‖(α u : ℂ) - (α v : ℂ)‖ = ‖u.1 - v.1‖ := by
      simpa [Subtype.dist_eq, dist_eq_norm] using α.dist_eq u v
    rw [show β u - β v = star c * ((α u : ℂ) - (α v : ℂ)) by simp [β, mul_sub], norm_mul,
      norm_star, hc_norm, one_mul, hα]
  have hre : ∀ u : Metric.sphere (0 : ℂ) 1, (β u).re = u.1.re := fun u => by
    simpa [hβ_e1, e1] using circle_re_im_inner_eq hβ_norm hβ_dist u e1
  have hβei_re : (β ei).re = 0 := by simpa [ei] using hre ei
  have hβei_im_sq : (β ei).im ^ 2 = 1 := by
    have h := re_sq_add_im_sq_eq_norm_sq (β ei)
    rw [hβ_norm ei, hβei_re] at h; nlinarith
  rcases sq_eq_one_iff.mp hβei_im_sq with him1 | him_neg1
  · left; intro lam
    have h := circle_re_im_inner_eq hβ_norm hβ_dist lam ei
    simp only [hβei_re, him1, ei, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add] at h
    have hβ_eq : β lam = lam.1 := Complex.ext (hre lam) h
    calc (α lam : ℂ) = (c * star c) * (α lam : ℂ) := by rw [hc_mul, one_mul]
      _ = c * β lam := by simp only [β, mul_assoc]
      _ = c * lam.1 := by rw [hβ_eq]
  · right; intro lam
    have h := circle_re_im_inner_eq hβ_norm hβ_dist lam ei
    simp only [hβei_re, him_neg1, ei, Complex.I_re, Complex.I_im, mul_zero, mul_neg, mul_one,
      zero_add] at h
    have hβ_eq : β lam = star lam.1 := Complex.ext (hre lam) (by simp; linarith)
    calc (α lam : ℂ) = (c * star c) * (α lam : ℂ) := by rw [hc_mul, one_mul]
      _ = c * β lam := by simp only [β, mul_assoc]
      _ = c * star lam.1 := by rw [hβ_eq]

end CircleIsometries

end Papers.arxiv_2110_11120
