module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoshi Chen, Ruyong Feng, Ziming Li,
   Michael F. Singer, Stephen Watt, "Telescopers for differential forms with one parameter",
   arXiv:2101.06576, https://arxiv.org/abs/2101.06576. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06576.WeylSubalg

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Finsupp.Lex
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-!
# D-Finite Elements, Lipshitz Lemmas, and Compatible Systems

This module formalizes Definition 1 (`IsDFinite`, the ring `R = dfiniteSubalgebra` of `D`-finite
elements over `K = k(t, x₁, …, xₙ)`), Lipshitz's Lemma (Lemma 4), the Modified Lipshitz Lemma
(`LM:modifiedlipshitz`), the Base-Case Lemma (`LM:basecase`), and the Compatible-Systems Corollary
(`COR:compatible`).

Corresponds to Section 2 (`main.tex:231-235`) and Section 3 (`main.tex:273-324`) of
`main.tex` (`arXiv:2101.06576`).
-/

public section

noncomputable section

namespace Papers.arxiv_2101_06576

open MvPolynomial

section DFiniteDef

variable (k : Type*) [Field k] [CharZero k] (n : ℕ)
variable (U : Type*) [Field U] [Algebra k U] [Algebra (ParamRatFunc k n) U]
  [IsScalarTower k (ParamRatFunc k n) U] [DiffExtension k n U]

/-- **Definition 1** (`main.tex:231-233`): An element `f ∈ U` is `D`-finite over
`K = k(t, x₁, …, xₙ)` if for every derivation `∂_v` (`v ∈ {t, x₁, …, xₙ}`), there is a nonzero
operator `L_v ∈ K⟨∂_v⟩` such that `L_v(f) = 0`. -/
def IsDFinite (f : U) : Prop :=
  ∀ v : Option (Fin n), ∃ c : ℕ →₀ ParamRatFunc k n, c ≠ 0 ∧
    opApply k n U (c.sum fun m a ↦ opC k n a * opD k n v ^ m) f = 0

omit [CharZero k] in
theorem isDFinite_iff (f : U) :
    IsDFinite k n U f ↔
      ∀ v : Option (Fin n), ∃ c : ℕ →₀ ParamRatFunc k n, c ≠ 0 ∧
        opApply k n U (c.sum fun m a ↦ opC k n a * opD k n v ^ m) f = 0 :=
  Iff.rfl

/-- The `K`-subspace of `U` spanned by all iterated partial derivatives `{ ∂^β(f) }` of `f`. -/
def dfiniteSpan (f : U) : Submodule (ParamRatFunc k n) U :=
  Submodule.span (ParamRatFunc k n) (Set.range fun β : Option (Fin n) →₀ ℕ ↦ iterDeriv k n U β f)

theorem opApply_univariate_sum (v : Option (Fin n)) (c : ℕ →₀ ParamRatFunc k n) (f : U) :
    opApply k n U (c.sum fun m a ↦ opC k n a * opD k n v ^ m) f =
      c.sum fun m a ↦ algebraMap (ParamRatFunc k n) U a *
        (DiffExtension.deriv (k := k) (n := n) (U := U) v)^[m] f := by
  classical
  rw [Finsupp.sum, Finsupp.sum, opApply_sum_left]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [opApply_mul, opApply_opC, opApply_pow_opD]

omit [CharZero k] in
/-- Generalized Leibniz span lemma: `∂^δ(a * h)` lies in the `K`-span of `{ ∂^η(h) | η ≤ δ }`. -/
theorem iterDeriv_mul_algebraMap_mem_span (δ : Option (Fin n) →₀ ℕ) (a : ParamRatFunc k n)
    (h : U) :
    iterDeriv k n U δ (algebraMap (ParamRatFunc k n) U a * h) ∈
      Submodule.span (ParamRatFunc k n)
        { u | ∃ η : Option (Fin n) →₀ ℕ, η ≤ δ ∧ u = iterDeriv k n U η h } := by
  classical
  induction δ using Finsupp.induction generalizing a with
  | zero =>
    rw [iterDeriv_zero]
    have hsmul : algebraMap (ParamRatFunc k n) U a * h = a • iterDeriv k n U 0 h := by
      rw [iterDeriv_zero, Algebra.smul_def]
    rw [hsmul]
    exact Submodule.smul_mem _ a (Submodule.subset_span ⟨0, le_rfl, rfl⟩)
  | single_add v m γ hv hm ih =>
    have hpow : ∀ (t : ℕ) (b : ParamRatFunc k n),
        iterDeriv k n U (Finsupp.single v t + γ) (algebraMap (ParamRatFunc k n) U b * h) ∈
          Submodule.span (ParamRatFunc k n)
            { u | ∃ η : Option (Fin n) →₀ ℕ,
              η ≤ Finsupp.single v t + γ ∧ u = iterDeriv k n U η h } := by
      intro t
      induction t with
      | zero =>
        intro b
        simpa using ih b
      | succ t iht =>
        intro b
        have hstep : Finsupp.single v (t + 1) + γ =
            Finsupp.single v 1 + (Finsupp.single v t + γ) := by
          rw [← add_assoc, ← Finsupp.single_add, Nat.add_comm 1 t]
        rw [hstep, ← deriv_iterDeriv]
        have hmem := iht b
        have hclosed : ∀ u ∈ Submodule.span (ParamRatFunc k n)
            { u | ∃ η : Option (Fin n) →₀ ℕ,
              η ≤ Finsupp.single v t + γ ∧ u = iterDeriv k n U η h },
            DiffExtension.deriv (k := k) (n := n) (U := U) v u ∈
              Submodule.span (ParamRatFunc k n)
                { u | ∃ η : Option (Fin n) →₀ ℕ,
                  η ≤ Finsupp.single v 1 + (Finsupp.single v t + γ) ∧
                    u = iterDeriv k n U η h } := by
          intro u hu
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
          · rintro _ ⟨η, hη, rfl⟩
            rw [deriv_iterDeriv]
            exact Submodule.subset_span ⟨Finsupp.single v 1 + η, add_le_add le_rfl hη, rfl⟩
          · rw [map_zero]; exact Submodule.zero_mem _
          · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
          · intro c x hx hdx
            rw [Algebra.smul_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
              DiffExtension.deriv_algebraMap]
            have h1 : algebraMap (ParamRatFunc k n) U c *
                DiffExtension.deriv (k := k) (n := n) (U := U) v x =
                c • DiffExtension.deriv (k := k) (n := n) (U := U) v x :=
              (Algebra.smul_def c _).symm
            have h2 : x * algebraMap (ParamRatFunc k n) U (paramDeriv k n v c) =
                (paramDeriv k n v c) • x := by
              rw [mul_comm, Algebra.smul_def]
            rw [h1, h2]
            refine Submodule.add_mem _ (Submodule.smul_mem _ c hdx) (Submodule.smul_mem _ _ ?_)
            refine Submodule.span_mono ?_ hx
            rintro _ ⟨η, hη, rfl⟩
            exact ⟨η, hη.trans le_add_self, rfl⟩
        exact hclosed _ hmem
    exact hpow m a

theorem iterDeriv_add_index (β γ : Option (Fin n) →₀ ℕ) (f : U) :
    iterDeriv k n U (β + γ) f = iterDeriv k n U β (iterDeriv k n U γ f) := by
  have h := opApply_mul k n U (opDPow k n β) (opDPow k n γ) f
  rw [← opDPow_add, opApply_opDPow, opApply_opDPow, opApply_opDPow] at h
  exact h

/-- Any element lying in a finite-dimensional `K`-subspace of `U` that is closed under all
derivations `∂_v` is `D`-finite over `K`. -/
theorem isDFinite_of_mem_finiteDimensional {W : Submodule (ParamRatFunc k n) U}
    [FiniteDimensional (ParamRatFunc k n) W]
    (hclosed : ∀ (v : Option (Fin n)) (u : U), u ∈ W →
      DiffExtension.deriv (k := k) (n := n) (U := U) v u ∈ W)
    {f : U} (hf : f ∈ W) : IsDFinite k n U f := by
  classical
  intro v
  have hiter_mem : ∀ m : ℕ, (DiffExtension.deriv (k := k) (n := n) (U := U) v)^[m] f ∈ W := by
    intro m
    induction m with
    | zero => simpa using hf
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact hclosed v _ ih
  let d := Module.finrank (ParamRatFunc k n) W
  let seq : Fin (d + 1) → W :=
    fun i ↦ ⟨(DiffExtension.deriv (k := k) (n := n) (U := U) v)^[i.val] f, hiter_mem i.val⟩
  have hnotlin : ¬ LinearIndependent (ParamRatFunc k n) seq := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hcard
    omega
  rw [Fintype.linearIndependent_iff] at hnotlin
  push Not at hnotlin
  obtain ⟨g, hsum, i₀, hi₀⟩ := hnotlin
  let c : ℕ →₀ ParamRatFunc k n :=
    ∑ i : Fin (d + 1), Finsupp.single i.val (g i)
  have hc_apply : ∀ j : Fin (d + 1), c j.val = g j := by
    intro j
    have hsum_app : ∀ (s : Finset (Fin (d + 1))) (fn : Fin (d + 1) → (ℕ →₀ ParamRatFunc k n))
        (m : ℕ), (∑ i ∈ s, fn i) m = ∑ i ∈ s, fn i m := by
      intro s fn m
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ihs => rw [Finset.sum_insert ha, Finsupp.add_apply, ihs, Finset.sum_insert ha]
    unfold c
    rw [hsum_app]
    have hterm : ∀ i ∈ Finset.univ,
        Finsupp.single i.val (g i) j.val = if i = j then g j else 0 := by
      intro i _
      rw [Finsupp.single_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hval : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
        simp [hij, hval]
    rw [Finset.sum_congr rfl hterm]
    simp
  refine ⟨c, ?_, ?_⟩
  · intro hc0
    apply hi₀
    rw [← hc_apply i₀, hc0, Finsupp.zero_apply]
  · rw [opApply_univariate_sum]
    have hsupp : c.support ⊆ (Finset.univ : Finset (Fin (d + 1))).image Fin.val := by
      intro m hm
      rw [Finsupp.mem_support_iff] at hm
      unfold c at hm
      have hsum_app : ∀ (s : Finset (Fin (d + 1))) (fn : Fin (d + 1) → (ℕ →₀ ParamRatFunc k n)),
          (∑ i ∈ s, fn i) m = ∑ i ∈ s, fn i m := by
        intro s fn
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ihs =>
          rw [Finset.sum_insert ha, Finsupp.add_apply, ihs, Finset.sum_insert ha]
      rw [hsum_app] at hm
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
      rw [Finsupp.single_apply] at hi
      by_cases hmi : i.val = m
      · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hmi⟩
      · simp [hmi] at hi
    rw [Finsupp.sum_of_support_subset c hsupp _ (fun _ _ ↦ by simp),
      Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext h)]
    have hval := congrArg Subtype.val hsum
    simp only [Submodule.coe_sum, ZeroMemClass.coe_zero] at hval
    refine Eq.trans ?_ hval
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hc_apply i]
    exact (Algebra.smul_def (g i) _).symm

/-- Equivalent characterization: `f ∈ U` is `D`-finite over `K` iff the `K`-span of all its
iterated partial derivatives is finite-dimensional over `K`. -/
theorem isDFinite_iff_finiteDimensional (f : U) :
    IsDFinite k n U f ↔ FiniteDimensional (ParamRatFunc k n) (dfiniteSpan k n U f) := by
  classical
  constructor
  · intro hf
    by_cases hf0 : f = 0
    · subst hf0
      have hbot : dfiniteSpan k n U 0 = ⊥ := by
        rw [dfiniteSpan, Submodule.span_eq_bot]
        rintro _ ⟨β, rfl⟩
        exact iterDeriv_zero_arg k n U β
      rw [hbot]
      infer_instance
    · choose c hc_ne hc_ann using hf
      let d : Option (Fin n) → ℕ := fun v ↦ (c v).support.sup id
      have hd_pos : ∀ v, 0 < d v := by
        intro v
        by_contra h0
        have hd0 : d v = 0 := by omega
        have hsupp : (c v).support ⊆ {0} := by
          intro m hm
          have hle : m ≤ d v := Finset.le_sup (f := id) hm
          rw [hd0] at hle
          exact Finset.mem_singleton.mpr (Nat.eq_zero_of_le_zero hle)
        have hc0_ne : c v 0 ≠ 0 := by
          intro hz
          apply hc_ne v
          ext m
          by_cases hm : m = 0
          · subst hm; exact hz
          · exact Finsupp.notMem_support_iff.mp fun hmem ↦ hm (Finset.mem_singleton.mp (hsupp hmem))
        have hann := hc_ann v
        rw [opApply_univariate_sum,
          Finsupp.sum_of_support_subset (c v) hsupp _ (fun _ _ ↦ by simp),
          Finset.sum_singleton, Function.iterate_zero_apply] at hann
        rcases mul_eq_zero.mp hann with hca | hf0'
        · exact hc0_ne ((algebraMap (ParamRatFunc k n) U).injective (by simpa using hca))
        · exact hf0 hf0'
      have htop_ne : ∀ v, c v (d v) ≠ 0 := by
        intro v
        have hne : (c v).support.Nonempty := Finsupp.support_nonempty_iff.mpr (hc_ne v)
        have hmem : d v ∈ (c v).support := by
          simpa [d] using Finset.sup_mem_of_nonempty (f := id) hne
        exact Finsupp.mem_support_iff.mp hmem
      have hreduce : ∀ v, (DiffExtension.deriv (k := k) (n := n) (U := U) v)^[d v] f =
          ∑ j ∈ Finset.range (d v),
            algebraMap (ParamRatFunc k n) U (-(c v (d v))⁻¹ * c v j) *
              (DiffExtension.deriv (k := k) (n := n) (U := U) v)^[j] f := by
        intro v
        have hann := hc_ann v
        rw [opApply_univariate_sum] at hann
        have hsupp : (c v).support ⊆ Finset.range (d v + 1) := by
          intro m hm
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm))
        rw [Finsupp.sum_of_support_subset (c v) hsupp _ (fun _ _ ↦ by simp),
          Finset.sum_range_succ] at hann
        have hlead : algebraMap (ParamRatFunc k n) U (c v (d v)) ≠ 0 := fun h ↦
          htop_ne v ((algebraMap (ParamRatFunc k n) U).injective (by simpa using h))
        have heq : algebraMap (ParamRatFunc k n) U (c v (d v)) *
            (DiffExtension.deriv (k := k) (n := n) (U := U) v)^[d v] f =
            -(∑ j ∈ Finset.range (d v),
              algebraMap (ParamRatFunc k n) U (c v j) *
                (DiffExtension.deriv (k := k) (n := n) (U := U) v)^[j] f) :=
          eq_neg_of_add_eq_zero_right hann
        have hmul := congrArg (fun x ↦ algebraMap (ParamRatFunc k n) U (c v (d v))⁻¹ * x) heq
        simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ (htop_ne v), map_one, one_mul] at hmul
        rw [hmul, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul, map_neg]
        ring
      let Box := ∀ v : Option (Fin n), Fin (d v)
      let toIdx : Box → (Option (Fin n) →₀ ℕ) := fun b ↦
        ∑ v : Option (Fin n), Finsupp.single v (b v).val
      have htoIdx_apply : ∀ (b : Box) (v : Option (Fin n)), toIdx b v = (b v).val := by
        intro b v
        have hsum_app : ∀ (s : Finset (Option (Fin n)))
            (fn : Option (Fin n) → Option (Fin n) →₀ ℕ),
            (∑ u ∈ s, fn u) v = ∑ u ∈ s, fn u v := by
          intro s fn
          induction s using Finset.induction with
          | empty => simp
          | insert a s ha ihs =>
          rw [Finset.sum_insert ha, Finsupp.add_apply, ihs, Finset.sum_insert ha]
        unfold toIdx
        rw [hsum_app]
        simp [Finsupp.single_apply]
      let V : Submodule (ParamRatFunc k n) U :=
        Submodule.span (ParamRatFunc k n) (Set.range fun b : Box ↦ iterDeriv k n U (toIdx b) f)
      have hmem_V : ∀ γ : Option (Fin n) →₀ ℕ, (∀ v, γ v < d v) → iterDeriv k n U γ f ∈ V := by
        intro γ hγ
        let b : Box := fun v ↦ ⟨γ v, hγ v⟩
        have hγ_eq : toIdx b = γ := by ext v; exact htoIdx_apply b v
        rw [← hγ_eq]
        exact Submodule.subset_span ⟨b, rfl⟩
      have hV_closed : ∀ (v : Option (Fin n)) (u : U), u ∈ V →
          DiffExtension.deriv (k := k) (n := n) (U := U) v u ∈ V := by
        intro v u hu
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
        · rintro _ ⟨b, rfl⟩
          rw [deriv_iterDeriv]
          let γ := toIdx b
          have hγlt : ∀ u, γ u < d u := fun u ↦ by rw [htoIdx_apply]; exact (b u).isLt
          by_cases hlt : γ v + 1 < d v
          · refine hmem_V _ fun u ↦ ?_
            by_cases huv : u = v
            · subst huv
              simp only [Finsupp.add_apply, Finsupp.single_eq_same]
              dsimp only [γ] at hlt
              omega
            · simp only [Finsupp.add_apply, Finsupp.single_apply, Ne.symm huv, ↓reduceIte, zero_add]
              exact hγlt u
          · have hdv : γ v + 1 = d v := by have := hγlt v; omega
            let γ' : Option (Fin n) →₀ ℕ := γ - Finsupp.single v (γ v)
            have hγ'_eq : Finsupp.single v 1 + γ = γ' + Finsupp.single v (d v) := by
              ext u
              by_cases huv : u = v
              · subst huv
                simp only [γ', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
                omega
              · simp only [γ', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
                  Ne.symm huv, ↓reduceIte, zero_add, add_zero, tsub_zero]
            have hγ'_v : γ' v = 0 := by simp [γ']
            have hγ'_lt : ∀ u, γ' u < d u := by
              intro u
              have hle : γ' u ≤ γ u := by simp [γ']
              exact lt_of_le_of_lt hle (hγlt u)
            rw [hγ'_eq, iterDeriv_add_index, ← opApply_opDPow k n U (Finsupp.single v (d v)),
              opDPow_single, opApply_pow_opD, hreduce v]
            have hiter_sum : ∀ (s : Finset ℕ) (fn : ℕ → U),
                iterDeriv k n U γ' (∑ j ∈ s, fn j) = ∑ j ∈ s, iterDeriv k n U γ' (fn j) := by
              intro s fn
              induction s using Finset.induction with
              | empty => exact iterDeriv_zero_arg k n U γ'
              | insert a s ha ihs =>
                rw [Finset.sum_insert ha, iterDeriv_add_arg, ihs, Finset.sum_insert ha]
            rw [hiter_sum]
            refine V.sum_mem fun j hj ↦ ?_
            have hjlt : j < d v := Finset.mem_range.mp hj
            have hspan := iterDeriv_mul_algebraMap_mem_span k n U γ'
              (-(c v (d v))⁻¹ * c v j)
              ((DiffExtension.deriv (k := k) (n := n) (U := U) v)^[j] f)
            refine (Submodule.span_le.mpr ?_) hspan
            rintro _ ⟨η, hη, rfl⟩
            rw [← opApply_pow_opD k n U v j f, ← opDPow_single, opApply_opDPow,
              ← iterDeriv_add_index]
            refine hmem_V _ fun u ↦ ?_
            by_cases huv : u = v
            · rcases huv with rfl
              have hηv : η u = 0 := Nat.eq_zero_of_le_zero (by rw [← hγ'_v]; exact hη u)
              rw [Finsupp.add_apply, Finsupp.single_eq_same, hηv, zero_add]
              exact hjlt
            · simp only [Finsupp.add_apply, Finsupp.single_apply, Ne.symm huv, ↓reduceIte, add_zero]
              exact lt_of_le_of_lt (hη u) (hγ'_lt u)
        · rw [map_zero]; exact V.zero_mem
        · intro x y _ _ hx hy; rw [map_add]; exact V.add_mem hx hy
        · intro a x hx hdx
          rw [Algebra.smul_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
            DiffExtension.deriv_algebraMap]
          have h1 : algebraMap (ParamRatFunc k n) U a *
              DiffExtension.deriv (k := k) (n := n) (U := U) v x =
              a • DiffExtension.deriv (k := k) (n := n) (U := U) v x :=
            (Algebra.smul_def a _).symm
          have h2 : x * algebraMap (ParamRatFunc k n) U (paramDeriv k n v a) =
              (paramDeriv k n v a) • x := by
            rw [mul_comm, Algebra.smul_def]
          rw [h1, h2]
          exact V.add_mem (V.smul_mem a hdx) (V.smul_mem _ hx)
      have hspan_le : dfiniteSpan k n U f ≤ V := by
        rw [dfiniteSpan, Submodule.span_le]
        rintro _ ⟨β, rfl⟩
        induction β using Finsupp.induction with
        | zero => exact hmem_V 0 hd_pos
        | single_add v m γ hv hm ih =>
          have hpow : ∀ t : ℕ, iterDeriv k n U (Finsupp.single v t + γ) f ∈ V := by
            intro t
            induction t with
            | zero => simpa using ih
            | succ t iht =>
              have hstep : Finsupp.single v (t + 1) + γ =
                  Finsupp.single v 1 + (Finsupp.single v t + γ) := by
                rw [← add_assoc, ← Finsupp.single_add, Nat.add_comm 1 t]
              rw [hstep, ← deriv_iterDeriv]
              exact hV_closed v _ iht
          exact hpow m
      have hV_fd : FiniteDimensional (ParamRatFunc k n) V :=
        FiniteDimensional.span_of_finite (ParamRatFunc k n) (Set.finite_range _)
      exact Submodule.finiteDimensional_of_le hspan_le
  · intro hfd
    refine isDFinite_of_mem_finiteDimensional k n U (W := dfiniteSpan k n U f) ?_ ?_
    · intro v u hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨β, rfl⟩
        rw [deriv_iterDeriv]
        exact Submodule.subset_span ⟨Finsupp.single v 1 + β, rfl⟩
      · rw [map_zero]; exact Submodule.zero_mem _
      · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
      · intro a x hx hdx
        rw [Algebra.smul_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
          DiffExtension.deriv_algebraMap]
        have h1 : algebraMap (ParamRatFunc k n) U a *
            DiffExtension.deriv (k := k) (n := n) (U := U) v x =
            a • DiffExtension.deriv (k := k) (n := n) (U := U) v x :=
          (Algebra.smul_def a _).symm
        have h2 : x * algebraMap (ParamRatFunc k n) U (paramDeriv k n v a) =
            (paramDeriv k n v a) • x := by
          rw [mul_comm, Algebra.smul_def]
        rw [h1, h2]
        exact Submodule.add_mem _ (Submodule.smul_mem _ a hdx) (Submodule.smul_mem _ _ hx)
    · exact Submodule.subset_span ⟨0, iterDeriv_zero k n U f⟩

omit [CharZero k] in
private lemma dfiniteSpan_closed (f : U) (v : Option (Fin n)) {u : U}
    (hu : u ∈ dfiniteSpan k n U f) :
    DiffExtension.deriv (k := k) (n := n) (U := U) v u ∈ dfiniteSpan k n U f := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨β, rfl⟩
    rw [deriv_iterDeriv]
    exact Submodule.subset_span ⟨Finsupp.single v 1 + β, rfl⟩
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro a x hx hdx
    rw [Algebra.smul_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      DiffExtension.deriv_algebraMap]
    have h1 : algebraMap (ParamRatFunc k n) U a *
        DiffExtension.deriv (k := k) (n := n) (U := U) v x =
        a • DiffExtension.deriv (k := k) (n := n) (U := U) v x := (Algebra.smul_def a _).symm
    have h2 : x * algebraMap (ParamRatFunc k n) U (paramDeriv k n v a) =
        (paramDeriv k n v a) • x := by rw [mul_comm, Algebra.smul_def]
    rw [h1, h2]
    exact Submodule.add_mem _ (Submodule.smul_mem _ a hdx) (Submodule.smul_mem _ _ hx)

theorem isDFinite_algebraMap (a : ParamRatFunc k n) :
    IsDFinite k n U (algebraMap (ParamRatFunc k n) U a) := by
  let W : Submodule (ParamRatFunc k n) U := Submodule.span (ParamRatFunc k n) {(1 : U)}
  have : FiniteDimensional (ParamRatFunc k n) W :=
    FiniteDimensional.span_of_finite _ (Set.finite_singleton _)
  refine isDFinite_of_mem_finiteDimensional k n U (W := W) ?_ ?_
  · intro v u hu
    rw [Submodule.mem_span_singleton] at hu
    obtain ⟨c, rfl⟩ := hu
    rw [Algebra.smul_def, mul_one, DiffExtension.deriv_algebraMap]
    exact Submodule.mem_span_singleton.mpr ⟨paramDeriv k n v c, by rw [Algebra.smul_def, mul_one]⟩
  · exact Submodule.mem_span_singleton.mpr ⟨a, by rw [Algebra.smul_def, mul_one]⟩

theorem isDFinite_zero : IsDFinite k n U 0 := by
  simpa using isDFinite_algebraMap k n U 0

theorem isDFinite_one : IsDFinite k n U 1 := by
  simpa using isDFinite_algebraMap k n U 1

theorem isDFinite_add {f g : U} (hf : IsDFinite k n U f) (hg : IsDFinite k n U g) :
    IsDFinite k n U (f + g) := by
  have := (isDFinite_iff_finiteDimensional k n U f).mp hf
  have := (isDFinite_iff_finiteDimensional k n U g).mp hg
  let W : Submodule (ParamRatFunc k n) U := dfiniteSpan k n U f ⊔ dfiniteSpan k n U g
  refine isDFinite_of_mem_finiteDimensional k n U (W := W) ?_ ?_
  · intro v u hu
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hu
    rw [map_add]
    exact Submodule.add_mem_sup (dfiniteSpan_closed k n U f v hx)
      (dfiniteSpan_closed k n U g v hy)
  · exact Submodule.add_mem_sup
      (Submodule.subset_span ⟨0, iterDeriv_zero k n U f⟩)
      (Submodule.subset_span ⟨0, iterDeriv_zero k n U g⟩)

theorem isDFinite_mul {f g : U} (hf : IsDFinite k n U f) (hg : IsDFinite k n U g) :
    IsDFinite k n U (f * g) := by
  classical
  have := (isDFinite_iff_finiteDimensional k n U f).mp hf
  have := (isDFinite_iff_finiteDimensional k n U g).mp hg
  let bf := Module.finBasis (ParamRatFunc k n) (dfiniteSpan k n U f)
  let bg := Module.finBasis (ParamRatFunc k n) (dfiniteSpan k n U g)
  let W : Submodule (ParamRatFunc k n) U :=
    Submodule.span (ParamRatFunc k n) (Set.range fun p : Fin (Module.finrank (ParamRatFunc k n)
      (dfiniteSpan k n U f)) × Fin (Module.finrank (ParamRatFunc k n) (dfiniteSpan k n U g)) ↦
      (bf p.1 : U) * (bg p.2 : U))
  have : FiniteDimensional (ParamRatFunc k n) W :=
    FiniteDimensional.span_of_finite _ (Set.finite_range _)
  have hprod_mem : ∀ x ∈ dfiniteSpan k n U f, ∀ y ∈ dfiniteSpan k n U g, x * y ∈ W := by
    intro x hx y hy
    have hbx : (⟨x, hx⟩ : dfiniteSpan k n U f) = ∑ i, bf.repr ⟨x, hx⟩ i • bf i :=
      (bf.sum_repr ⟨x, hx⟩).symm
    have hby : (⟨y, hy⟩ : dfiniteSpan k n U g) = ∑ j, bg.repr ⟨y, hy⟩ j • bg j :=
      (bg.sum_repr ⟨y, hy⟩).symm
    have hx_eq : x = ∑ i, bf.repr ⟨x, hx⟩ i • (bf i : U) := by
      have h := congrArg Subtype.val hbx
      simpa only [Submodule.coe_sum, SetLike.val_smul] using h
    have hy_eq : y = ∑ j, bg.repr ⟨y, hy⟩ j • (bg j : U) := by
      have h := congrArg Subtype.val hby
      simpa only [Submodule.coe_sum, SetLike.val_smul] using h
    rw [hx_eq, hy_eq, Finset.sum_mul]
    refine W.sum_mem fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine W.sum_mem fun j _ ↦ ?_
    have hsmul : (bf.repr ⟨x, hx⟩ i • (bf i : U)) * (bg.repr ⟨y, hy⟩ j • (bg j : U)) =
        (bf.repr ⟨x, hx⟩ i * bg.repr ⟨y, hy⟩ j) • ((bf i : U) * (bg j : U)) := by
      simp only [Algebra.smul_def, map_mul]; ring
    rw [hsmul]
    exact W.smul_mem _ (Submodule.subset_span ⟨(i, j), rfl⟩)
  refine isDFinite_of_mem_finiteDimensional k n U (W := W) ?_ ?_
  · intro v u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨⟨i, j⟩, rfl⟩
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine W.add_mem ?_ ?_
      · exact hprod_mem _ (bf i).prop _ (dfiniteSpan_closed k n U g v (bg j).prop)
      · rw [mul_comm]
        exact hprod_mem _ (dfiniteSpan_closed k n U f v (bf i).prop) _ (bg j).prop
    · rw [map_zero]; exact W.zero_mem
    · intro x y _ _ hx hy; rw [map_add]; exact W.add_mem hx hy
    · intro a x hx hdx
      rw [Algebra.smul_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        DiffExtension.deriv_algebraMap]
      have h1 : algebraMap (ParamRatFunc k n) U a *
          DiffExtension.deriv (k := k) (n := n) (U := U) v x =
          a • DiffExtension.deriv (k := k) (n := n) (U := U) v x := (Algebra.smul_def a _).symm
      have h2 : x * algebraMap (ParamRatFunc k n) U (paramDeriv k n v a) =
          (paramDeriv k n v a) • x := by rw [mul_comm, Algebra.smul_def]
      rw [h1, h2]
      exact W.add_mem (W.smul_mem a hdx) (W.smul_mem _ hx)
  · exact hprod_mem f (Submodule.subset_span ⟨0, iterDeriv_zero k n U f⟩)
      g (Submodule.subset_span ⟨0, iterDeriv_zero k n U g⟩)

theorem isDFinite_opApply {f : U} (hf : IsDFinite k n U f) (P : DiffOpRing k n) :
    IsDFinite k n U (opApply k n U P f) := by
  have := (isDFinite_iff_finiteDimensional k n U f).mp hf
  refine isDFinite_of_mem_finiteDimensional k n U (W := dfiniteSpan k n U f)
    (fun v _ hu ↦ dfiniteSpan_closed k n U f v hu) ?_
  rw [op_eq_sum_opCoeff k n P, Finsupp.sum, opApply_sum_left]
  refine (dfiniteSpan k n U f).sum_mem fun β _ ↦ ?_
  rw [opApply_mul, opApply_opC, opApply_opDPow, ← Algebra.smul_def]
  exact (dfiniteSpan k n U f).smul_mem _ (Submodule.subset_span ⟨β, rfl⟩)

theorem isDFinite_deriv {f : U} (hf : IsDFinite k n U f) (v : Option (Fin n)) :
    IsDFinite k n U (DiffExtension.deriv (k := k) (n := n) (U := U) v f) := by
  simpa [opApply_opD] using isDFinite_opApply k n U hf (opD k n v)

/-- The ring `R` of `D`-finite elements over `K = k(t, x₁, …, xₙ)` in `U` (`main.tex:235`). -/
def dfiniteSubalgebra : Subalgebra (ParamRatFunc k n) U where
  carrier := { f | IsDFinite k n U f }
  mul_mem' hf hg := isDFinite_mul k n U hf hg
  one_mem' := isDFinite_one k n U
  add_mem' hf hg := isDFinite_add k n U hf hg
  zero_mem' := isDFinite_zero k n U
  algebraMap_mem' a := isDFinite_algebraMap k n U a

theorem mem_dfiniteSubalgebra_iff (f : U) :
    f ∈ dfiniteSubalgebra k n U ↔ IsDFinite k n U f := Iff.rfl

/-- Restricted action of `P ∈ 𝔇` on the ring `R = dfiniteSubalgebra k n U`. -/
def dfiniteOpApply (P : DiffOpRing k n) (f : dfiniteSubalgebra k n U) : dfiniteSubalgebra k n U :=
  ⟨opApply k n U P f.val, isDFinite_opApply k n U f.prop P⟩

@[simp]
theorem dfiniteOpApply_val (P : DiffOpRing k n) (f : dfiniteSubalgebra k n U) :
    (dfiniteOpApply k n U P f).val = opApply k n U P f.val := by rfl

end DFiniteDef

section LipshitzLemmas

variable (k : Type*) [Field k] [CharZero k] (n : ℕ)
variable (U : Type*) [Field U] [Algebra k U] [Algebra (ParamRatFunc k n) U]
  [IsScalarTower k (ParamRatFunc k n) U] [DiffExtension k n U]

private def polyToU : ParamPoly k n →ₐ[k] U :=
  (IsScalarTower.toAlgHom k (ParamRatFunc k n) U).comp
    (IsScalarTower.toAlgHom k (ParamPoly k n) (ParamRatFunc k n))

omit [CharZero k] [DiffExtension k n U] in
private lemma polyToU_apply (p : ParamPoly k n) :
    polyToU k n U p =
      algebraMap (ParamRatFunc k n) U (algebraMap (ParamPoly k n) (ParamRatFunc k n) p) := rfl

omit [CharZero k] [DiffExtension k n U] in
private lemma polyToU_ne_zero {q : ParamPoly k n} (hq : q ≠ 0) :
    polyToU k n U q ≠ 0 := by
  have h1 : algebraMap (ParamPoly k n) (ParamRatFunc k n) q ≠ 0 := fun h ↦
    hq (FaithfulSMul.algebraMap_injective (ParamPoly k n) (ParamRatFunc k n) (by simpa using h))
  rw [polyToU_apply]
  intro h0
  exact h1 ((algebraMap (ParamRatFunc k n) U).injective (by simpa using h0))

/-- Finite-dimensional `k`-subspace of `U` spanned by `(y^γ / q^{s+1}) * e_j` with coordinate
degrees `γ v ≤ (B + 1) * s + B`. -/
private def lipshitzSpace {D : ℕ} (q : ParamPoly k n) (B : ℕ) (e : Fin D → U) (s : ℕ) :
    Submodule k U :=
  Submodule.span k
    { u | ∃ (γ : Option (Fin n) →₀ ℕ) (j : Fin D),
      (∀ v, γ v ≤ (B + 1) * s + B) ∧
      u = (polyToU k n U (MvPolynomial.monomial γ 1) /
        polyToU k n U q ^ (s + 1)) * e j }

omit [CharZero k] [DiffExtension k n U] in
private lemma lipshitzSpace_poly_mem {D : ℕ} {q : ParamPoly k n} {B s : ℕ} {e : Fin D → U}
    (p : ParamPoly k n) (hp : ∀ v, p.degreeOf v ≤ (B + 1) * s + B) (j : Fin D) :
    (polyToU k n U p / polyToU k n U q ^ (s + 1)) * e j ∈
      lipshitzSpace k n U q B e s := by
  classical
  have hexp : p = ∑ γ ∈ p.support, MvPolynomial.monomial γ (p.coeff γ) := p.as_sum
  rw [hexp, map_sum, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
  refine (lipshitzSpace k n U q B e s).sum_mem fun γ hγ ↦ ?_
  have hγle : ∀ v, γ v ≤ (B + 1) * s + B := fun v ↦
    (MvPolynomial.monomial_le_degreeOf v hγ).trans (hp v)
  have hmon : MvPolynomial.monomial γ (p.coeff γ) =
      p.coeff γ • MvPolynomial.monomial γ (1 : k) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [← div_eq_mul_inv, hmon, map_smul, smul_div_assoc, smul_mul_assoc]
  exact (lipshitzSpace k n U q B e s).smul_mem (p.coeff γ)
    (Submodule.subset_span ⟨γ, j, hγle, rfl⟩)

omit [CharZero k] [DiffExtension k n U] in
private lemma lipshitzSpace_mono {D : ℕ} {q : ParamPoly k n} (hq : q ≠ 0) {B : ℕ} {e : Fin D → U}
    (hqB : ∀ v, q.degreeOf v ≤ B) {s₁ s₂ : ℕ} (hle : s₁ ≤ s₂) :
    lipshitzSpace k n U q B e s₁ ≤ lipshitzSpace k n U q B e s₂ := by
  have hqU : polyToU k n U q ≠ 0 := polyToU_ne_zero k n U hq
  rw [lipshitzSpace, Submodule.span_le]
  rintro _ ⟨γ, j, hγ, rfl⟩
  have hpow : s₂ + 1 = (s₁ + 1) + (s₂ - s₁) := by omega
  have hrew : (polyToU k n U (MvPolynomial.monomial γ 1) /
      polyToU k n U q ^ (s₁ + 1)) * e j =
      (polyToU k n U (MvPolynomial.monomial γ 1 * q ^ (s₂ - s₁)) /
        polyToU k n U q ^ (s₂ + 1)) * e j := by
    rw [map_mul, map_pow, hpow, pow_add]
    field_simp [hqU]
    ring
  rw [hrew]
  refine lipshitzSpace_poly_mem k n U _ (fun v ↦ ?_) j
  calc
    (MvPolynomial.monomial γ (1 : k) * q ^ (s₂ - s₁)).degreeOf v
      ≤ (MvPolynomial.monomial γ (1 : k)).degreeOf v + (q ^ (s₂ - s₁)).degreeOf v :=
        MvPolynomial.degreeOf_mul_le v _ _
    _ ≤ γ v + (s₂ - s₁) * q.degreeOf v := by
        gcongr
        · rw [MvPolynomial.degreeOf_monomial_eq _ _ one_ne_zero]
        · exact MvPolynomial.degreeOf_pow_le v q (s₂ - s₁)
    _ ≤ ((B + 1) * s₁ + B) + (s₂ - s₁) * B := by
        have h1 := hγ v
        have h2 := Nat.mul_le_mul_left (s₂ - s₁) (hqB v)
        omega
    _ ≤ (B + 1) * s₂ + B := by
        have hsub : (B + 1) * s₂ = (B + 1) * s₁ + (B + 1) * (s₂ - s₁) := by
          rw [← Nat.mul_add, Nat.add_sub_of_le hle]
        have hmul : (s₂ - s₁) * B ≤ (B + 1) * (s₂ - s₁) := by nlinarith
        omega

omit [CharZero k] [DiffExtension k n U] in
private lemma lipshitzSpace_mul_X {D : ℕ} {q : ParamPoly k n} (hq : q ≠ 0) {B : ℕ} {e : Fin D → U}
    (hqB : ∀ v, q.degreeOf v ≤ B) (s : ℕ) (v : Option (Fin n)) {u : U}
    (hu : u ∈ lipshitzSpace k n U q B e s) :
    polyToU k n U (MvPolynomial.X v) * u ∈ lipshitzSpace k n U q B e (s + 1) := by
  have hqU : polyToU k n U q ≠ 0 := polyToU_ne_zero k n U hq
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨γ, j, hγ, rfl⟩
    have hrew : polyToU k n U (MvPolynomial.X v) *
        ((polyToU k n U (MvPolynomial.monomial γ 1) /
          polyToU k n U q ^ (s + 1)) * e j) =
        (polyToU k n U (MvPolynomial.X v * q * MvPolynomial.monomial γ 1) /
          polyToU k n U q ^ (s + 1 + 1)) * e j := by
      rw [map_mul, map_mul, pow_succ]
      field_simp [hqU]
      ring
    rw [hrew]
    refine lipshitzSpace_poly_mem k n U _ (fun w ↦ ?_) j
    calc
      (MvPolynomial.X v * q * MvPolynomial.monomial γ (1 : k)).degreeOf w
        ≤ (MvPolynomial.X v * q).degreeOf w + (MvPolynomial.monomial γ (1 : k)).degreeOf w :=
          MvPolynomial.degreeOf_mul_le w _ _
      _ ≤ (MvPolynomial.X v : ParamPoly k n).degreeOf w + q.degreeOf w + γ w := by
          have h1 := MvPolynomial.degreeOf_mul_le w (MvPolynomial.X v : ParamPoly k n) q
          have h2 : (MvPolynomial.monomial γ (1 : k)).degreeOf w = γ w :=
            MvPolynomial.degreeOf_monomial_eq _ _ one_ne_zero
          omega
      _ ≤ 1 + B + ((B + 1) * s + B) := by
          have hX : (MvPolynomial.X v : ParamPoly k n).degreeOf w ≤ 1 := by
            rw [MvPolynomial.degreeOf_X]
            split_ifs <;> omega
          have hq' := hqB w
          have hγ' := hγ w
          omega
      _ = (B + 1) * (s + 1) + B := by ring
  · rw [mul_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [mul_add]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

omit [CharZero k] in
private lemma degreeOf_pderiv_le (p : ParamPoly k n) (v w : Option (Fin n)) :
    (MvPolynomial.pderiv v p).degreeOf w ≤ p.degreeOf w := by
  classical
  rw [MvPolynomial.degreeOf_le_iff]
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have hne : p.coeff (m + Finsupp.single v 1) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hm; exact hm rfl
  have hle := MvPolynomial.monomial_le_degreeOf w (MvPolynomial.mem_support_iff.mpr hne)
  have hmw : m w ≤ (m + Finsupp.single v 1 : Option (Fin n) →₀ ℕ) w := by simp
  exact hmw.trans hle

omit [CharZero k] in
private lemma degreeOf_sub_le (w : Option (Fin n)) (p₁ p₂ : ParamPoly k n) :
    (p₁ - p₂).degreeOf w ≤ max (p₁.degreeOf w) (p₂.degreeOf w) := by
  classical
  rw [MvPolynomial.degreeOf_le_iff]
  intro m hm
  rw [MvPolynomial.mem_support_iff, ← MvPolynomial.lcoeff_apply, map_sub,
    MvPolynomial.lcoeff_apply, MvPolynomial.lcoeff_apply] at hm
  by_cases h1 : p₁.coeff m ≠ 0
  · exact (MvPolynomial.monomial_le_degreeOf w (MvPolynomial.mem_support_iff.mpr h1)).trans
      (le_max_left _ _)
  · have h2 : p₂.coeff m ≠ 0 := by
      intro h0
      push Not at h1
      rw [h1, h0, sub_zero] at hm
      exact hm rfl
    exact (MvPolynomial.monomial_le_degreeOf w (MvPolynomial.mem_support_iff.mpr h2)).trans
      (le_max_right _ _)

private lemma lipshitzSpace_deriv {D : ℕ} {q : ParamPoly k n} (hq : q ≠ 0) {B : ℕ} {e : Fin D → U}
    (hqB : ∀ v, q.degreeOf v ≤ B)
    (r : Option (Fin n) → Fin D → Fin D → ParamPoly k n)
    (hrB : ∀ v j j' w, (r v j j').degreeOf w ≤ B)
    (hderiv_e : ∀ v j, DiffExtension.deriv (k := k) (n := n) (U := U) v (e j) =
      ∑ j' : Fin D, (polyToU k n U (r v j j') /
        polyToU k n U q) * e j')
    (s : ℕ) (v : Option (Fin n)) {u : U} (hu : u ∈ lipshitzSpace k n U q B e s) :
    DiffExtension.deriv (k := k) (n := n) (U := U) v u ∈ lipshitzSpace k n U q B e (s + 1) := by
  have hqU : polyToU k n U q ≠ 0 := polyToU_ne_zero k n U hq
  have hderiv_poly : ∀ p : ParamPoly k n,
      DiffExtension.deriv (k := k) (n := n) (U := U) v (polyToU k n U p) =
        polyToU k n U (MvPolynomial.pderiv v p) := by
    intro p
    rw [polyToU_apply, polyToU_apply, DiffExtension.deriv_algebraMap, paramDeriv_algebraMap]
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨γ, j, hγ, rfl⟩
    let D_v := DiffExtension.deriv (k := k) (n := n) (U := U) v
    have hpow_deriv : D_v (polyToU k n U q ^ (s + 1)) =
        ((s + 1 : ℕ) : U) * polyToU k n U q ^ s *
          polyToU k n U (MvPolynomial.pderiv v q) := by
      rw [Derivation.leibniz_pow, hderiv_poly, nsmul_eq_mul, Nat.add_sub_cancel]
      ring
    have hquot : D_v (polyToU k n U (MvPolynomial.monomial γ 1) /
          polyToU k n U q ^ (s + 1)) =
        polyToU k n U
          (q * MvPolynomial.pderiv v (MvPolynomial.monomial γ 1) -
            ((s + 1 : ℕ) : k) • (MvPolynomial.monomial γ 1 * MvPolynomial.pderiv v q)) /
          polyToU k n U q ^ (s + 1 + 1) := by
      rw [derivation_div D_v, hderiv_poly, hpow_deriv, map_sub, map_mul,
        map_smul, map_mul, Algebra.smul_def, map_natCast]
      have hpow2 : (polyToU k n U q ^ (s + 1)) ^ 2 =
          polyToU k n U q ^ s * polyToU k n U q ^ (s + 1 + 1) := by
        rw [← pow_mul, ← pow_add]
        congr 1; omega
      rw [hpow2]
      field_simp [hqU]
      ring
    change D_v _ ∈ _
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (e j), hquot, hderiv_e v j]
    refine (lipshitzSpace k n U q B e (s + 1)).add_mem ?_ ?_
    · rw [Finset.mul_sum]
      refine (lipshitzSpace k n U q B e (s + 1)).sum_mem fun j' _ ↦ ?_
      have hrew : (polyToU k n U (MvPolynomial.monomial γ 1) /
          polyToU k n U q ^ (s + 1)) *
          ((polyToU k n U (r v j j') / polyToU k n U q) * e j') =
          (polyToU k n U (MvPolynomial.monomial γ 1 * r v j j') /
            polyToU k n U q ^ (s + 1 + 1)) * e j' := by
        rw [map_mul, pow_succ]; ring
      rw [hrew]
      refine lipshitzSpace_poly_mem k n U _ (fun w ↦ ?_) j'
      calc
        (MvPolynomial.monomial γ (1 : k) * r v j j').degreeOf w
          ≤ (MvPolynomial.monomial γ (1 : k)).degreeOf w + (r v j j').degreeOf w :=
            MvPolynomial.degreeOf_mul_le w _ _
        _ ≤ γ w + B := by
            rw [MvPolynomial.degreeOf_monomial_eq _ _ one_ne_zero]
            exact Nat.add_le_add_left (hrB v j j' w) _
        _ ≤ ((B + 1) * s + B) + B := Nat.add_le_add_right (hγ w) B
        _ ≤ (B + 1) * (s + 1) + B := by nlinarith
    · refine lipshitzSpace_poly_mem k n U _ (fun w ↦ ?_) j
      have hsub := degreeOf_sub_le k n w
        (q * MvPolynomial.pderiv v (MvPolynomial.monomial γ (1 : k)))
        (((s + 1 : ℕ) : k) • (MvPolynomial.monomial γ (1 : k) * MvPolynomial.pderiv v q))
      have h1 : (q * MvPolynomial.pderiv v (MvPolynomial.monomial γ (1 : k))).degreeOf w ≤
          (B + 1) * (s + 1) + B := by
        calc
          _ ≤ q.degreeOf w + (MvPolynomial.pderiv v (MvPolynomial.monomial γ (1 : k))).degreeOf w :=
            MvPolynomial.degreeOf_mul_le w _ _
          _ ≤ B + (MvPolynomial.monomial γ (1 : k)).degreeOf w :=
            Nat.add_le_add (hqB w) (degreeOf_pderiv_le k n _ v w)
          _ = B + γ w := by rw [MvPolynomial.degreeOf_monomial_eq _ _ one_ne_zero]
          _ ≤ B + ((B + 1) * s + B) := Nat.add_le_add_left (hγ w) B
          _ ≤ (B + 1) * (s + 1) + B := by nlinarith
      have h2 : (((s + 1 : ℕ) : k) • (MvPolynomial.monomial γ (1 : k) *
          MvPolynomial.pderiv v q)).degreeOf w ≤ (B + 1) * (s + 1) + B := by
        calc
          _ ≤ (MvPolynomial.monomial γ (1 : k) * MvPolynomial.pderiv v q).degreeOf w := by
            rw [MvPolynomial.smul_eq_C_mul]
            exact (MvPolynomial.degreeOf_mul_le w _ _).trans
              (by rw [MvPolynomial.degreeOf_C, zero_add])
          _ ≤ (MvPolynomial.monomial γ (1 : k)).degreeOf w +
              (MvPolynomial.pderiv v q).degreeOf w :=
            MvPolynomial.degreeOf_mul_le w _ _
          _ ≤ γ w + B := by
            rw [MvPolynomial.degreeOf_monomial_eq _ _ one_ne_zero]
            exact Nat.add_le_add_left ((degreeOf_pderiv_le k n q v w).trans (hqB w)) _
          _ ≤ ((B + 1) * s + B) + B := Nat.add_le_add_right (hγ w) B
          _ ≤ (B + 1) * (s + 1) + B := by nlinarith
      exact hsub.trans (max_le h1 h2)
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [(DiffExtension.deriv (k := k) (n := n) (U := U) v).map_smul]
    exact Submodule.smul_mem _ c hx

omit [CharZero k] [DiffExtension k n U] in
private lemma finrank_lipshitzSpace_le {D : ℕ} (q : ParamPoly k n) (B : ℕ) (e : Fin D → U)
    (s : ℕ) :
    FiniteDimensional k (lipshitzSpace k n U q B e s) ∧
      Module.finrank k (lipshitzSpace k n U q B e s) ≤ D * ((B + 1) * s + B + 1) ^ (n + 1) := by
  classical
  let M := (B + 1) * s + B + 1
  let Idx := (Option (Fin n) → Fin M) × Fin D
  let gen : Idx → U := fun p ↦
    (polyToU k n U (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm
      (fun v ↦ (p.1 v).val)) 1) / polyToU k n U q ^ (s + 1)) * e p.2
  have hle : lipshitzSpace k n U q B e s ≤ Submodule.span k (Set.range gen) := by
    rw [lipshitzSpace, Submodule.span_le]
    rintro _ ⟨γ, j, hγ, rfl⟩
    let p : Idx := (fun v ↦ ⟨γ v, by have := hγ v; omega⟩, j)
    refine Submodule.subset_span ⟨p, ?_⟩
    have hγ_eq : Finsupp.equivFunOnFinite.symm (fun v ↦ (p.1 v).val) = γ := by
      ext v; rfl
    simp [gen, hγ_eq, p]
  have hfd_big : FiniteDimensional k (Submodule.span k (Set.range gen)) :=
    FiniteDimensional.span_of_finite k (Set.finite_range gen)
  have hfd : FiniteDimensional k (lipshitzSpace k n U q B e s) :=
    Submodule.finiteDimensional_of_le hle
  refine ⟨hfd, ?_⟩
  calc
    Module.finrank k (lipshitzSpace k n U q B e s)
      ≤ Module.finrank k (Submodule.span k (Set.range gen)) := Submodule.finrank_mono hle
    _ ≤ Fintype.card Idx := finrank_span_le_card (Set.range gen) |>.trans
        (by
          have := Set.toFinset_range gen
          simpa [this] using Finset.card_image_le (s := (Finset.univ : Finset Idx)) (f := gen))
    _ = D * M ^ (n + 1) := by
        simp only [Idx, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_option, mul_comm]

/-- **Modified Lipshitz's Lemma** (`LM:modifiedlipshitz`, `main.tex:277-285`):
Given `D`-finite elements `f_1, …, f_m ∈ U` over `K = k(t, x₁, …, xₙ)` and any subset
`S ⊆ {t, x₁, …, xₙ, ∂_t, ∂_{x_1}, …, ∂_{x_n}}` with `|S| > n + 1`, there exists a nonzero
operator `T ∈ k⟨S⟩` annihilating all `f_l`. -/
theorem modified_lipshitz_lemma {m : ℕ} (f : Fin m → U) (hf : ∀ l, IsDFinite k n U (f l))
    (S : Finset (WeylGen n)) (hS : n + 1 < S.card) :
    ∃ T ∈ weylSubalg k n (S : Set (WeylGen n)),
      T ≠ 0 ∧ ∀ l : Fin m, opApply k n U T (f l) = 0 := by
  classical
  have hfd_i : ∀ l : Fin m, FiniteDimensional (ParamRatFunc k n) (dfiniteSpan k n U (f l)) :=
    fun l ↦ (isDFinite_iff_finiteDimensional k n U (f l)).mp (hf l)
  let W : Submodule (ParamRatFunc k n) U := ⨆ l : Fin m, dfiniteSpan k n U (f l)
  have hW_fd : FiniteDimensional (ParamRatFunc k n) W := by
    have hsup : W =
        (Finset.univ : Finset (Fin m)).sup (fun l ↦ dfiniteSpan k n U (f l)) := by
      simp [W, Finset.sup_eq_iSup]
    rw [hsup]
    refine Finset.induction_on (Finset.univ : Finset (Fin m)) ?_ ?_
    · rw [Finset.sup_empty]; infer_instance
    · intro a s _ ih
      rw [Finset.sup_insert]
      have := hfd_i a
      have := ih
      infer_instance
  let D := Module.finrank (ParamRatFunc k n) W
  by_cases hD0 : D = 0
  · refine ⟨1, (weylSubalg k n _).one_mem, one_ne_zero, fun l ↦ ?_⟩
    rw [opApply_one]
    have hfl : f l ∈ W :=
      le_iSup (fun l : Fin m ↦ dfiniteSpan k n U (f l)) l
        (Submodule.subset_span ⟨0, iterDeriv_zero k n U (f l)⟩)
    have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp hD0
    rw [hbot] at hfl
    exact hfl
  · by_cases hm0 : m = 0
    · subst hm0
      exact ⟨1, (weylSubalg k n _).one_mem, one_ne_zero, fun l ↦ Fin.elim0 l⟩
    · have hW_closed : ∀ (v : Option (Fin n)) (u : U), u ∈ W →
          DiffExtension.deriv (k := k) (n := n) (U := U) v u ∈ W := by
        intro v u hu
        have hsup : W = (Finset.univ : Finset (Fin m)).sup (fun l ↦ dfiniteSpan k n U (f l)) := by
          simp [W, Finset.sup_eq_iSup]
        have hfin : ∀ (s : Finset (Fin m)) (x : U),
            x ∈ s.sup (fun l ↦ dfiniteSpan k n U (f l)) →
            DiffExtension.deriv (k := k) (n := n) (U := U) v x ∈
              s.sup (fun l ↦ dfiniteSpan k n U (f l)) := by
          intro s
          induction s using Finset.induction with
          | empty =>
            intro x hx
            simp only [Finset.sup_empty, Submodule.mem_bot] at hx ⊢
            rw [hx, map_zero]
          | insert a s ha ih =>
            intro x hx
            rw [Finset.sup_insert] at hx ⊢
            obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
            rw [map_add]
            exact Submodule.add_mem_sup (dfiniteSpan_closed k n U (f a) v hy) (ih z hz)
        rw [hsup] at hu ⊢
        exact hfin Finset.univ u hu
      let bW := Module.finBasis (ParamRatFunc k n) W
      let e : Fin D → U := fun j ↦ (bW j).val
      have hfl_mem : ∀ l : Fin m, f l ∈ W := fun l ↦
        le_iSup (fun l : Fin m ↦ dfiniteSpan k n U (f l)) l
          (Submodule.subset_span ⟨0, iterDeriv_zero k n U (f l)⟩)
      let aCoeff : Fin m → Fin D → ParamRatFunc k n := fun l j ↦ bW.repr ⟨f l, hfl_mem l⟩ j
      let cCoeff : Option (Fin n) → Fin D → Fin D → ParamRatFunc k n :=
        fun v j j' ↦ bW.repr ⟨DiffExtension.deriv (k := k) (n := n) (U := U) v (e j),
          hW_closed v (e j) (bW j).prop⟩ j'
      have hf_repr : ∀ l : Fin m, f l =
          ∑ j : Fin D, algebraMap (ParamRatFunc k n) U (aCoeff l j) * e j := by
        intro l
        have h := congrArg Subtype.val (bW.sum_repr ⟨f l, hfl_mem l⟩)
        simp only [Submodule.coe_sum, SetLike.val_smul] at h
        refine h.symm.trans ?_
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact Algebra.smul_def (aCoeff l j) (e j)
      have he_repr : ∀ (v : Option (Fin n)) (j : Fin D),
          DiffExtension.deriv (k := k) (n := n) (U := U) v (e j) =
            ∑ j' : Fin D, algebraMap (ParamRatFunc k n) U (cCoeff v j j') * e j' := by
        intro v j
        have h := congrArg Subtype.val
          (bW.sum_repr ⟨DiffExtension.deriv (k := k) (n := n) (U := U) v (e j),
            hW_closed v (e j) (bW j).prop⟩)
        simp only [Submodule.coe_sum, SetLike.val_smul] at h
        refine h.symm.trans ?_
        refine Finset.sum_congr rfl fun j' _ ↦ ?_
        exact Algebra.smul_def (cCoeff v j j') (e j')
      have hfrac_a : ∀ l j, ∃ (num den : ParamPoly k n), den ≠ 0 ∧
          algebraMap (ParamPoly k n) (ParamRatFunc k n) num /
            algebraMap (ParamPoly k n) (ParamRatFunc k n) den = aCoeff l j := by
        intro l j
        obtain ⟨num, den, hden, heq⟩ :=
          IsFractionRing.div_surjective (A := ParamPoly k n) (aCoeff l j)
        exact ⟨num, den, nonZeroDivisors.ne_zero hden, heq⟩
      have hfrac_c : ∀ v j j', ∃ (num den : ParamPoly k n), den ≠ 0 ∧
          algebraMap (ParamPoly k n) (ParamRatFunc k n) num /
            algebraMap (ParamPoly k n) (ParamRatFunc k n) den = cCoeff v j j' := by
        intro v j j'
        obtain ⟨num, den, hden, heq⟩ :=
          IsFractionRing.div_surjective (A := ParamPoly k n) (cCoeff v j j')
        exact ⟨num, den, nonZeroDivisors.ne_zero hden, heq⟩
      choose numA denA hdenA_ne hfracA using hfrac_a
      choose numC denC hdenC_ne hfracC using hfrac_c
      let q : ParamPoly k n :=
        (∏ l : Fin m, ∏ j : Fin D, denA l j) *
          (∏ v : Option (Fin n), ∏ j : Fin D, ∏ j' : Fin D, denC v j j')
      have hq_ne : q ≠ 0 := by
        refine mul_ne_zero ?_ ?_
        · exact Finset.prod_ne_zero_iff.mpr fun l _ ↦
            Finset.prod_ne_zero_iff.mpr fun j _ ↦ hdenA_ne l j
        · exact Finset.prod_ne_zero_iff.mpr fun v _ ↦
            Finset.prod_ne_zero_iff.mpr fun j _ ↦
              Finset.prod_ne_zero_iff.mpr fun j' _ ↦ hdenC_ne v j j'
      have hdvdA : ∀ l j, denA l j ∣ q := fun l j ↦
        dvd_mul_of_dvd_left
          ((Finset.dvd_prod_of_mem (f := fun j ↦ denA l j) (Finset.mem_univ j)).trans
            (Finset.dvd_prod_of_mem (f := fun l ↦ ∏ j : Fin D, denA l j) (Finset.mem_univ l))) _
      have hdvdC : ∀ v j j', denC v j j' ∣ q := fun v j j' ↦
        dvd_mul_of_dvd_right
          ((Finset.dvd_prod_of_mem (f := fun j' ↦ denC v j j') (Finset.mem_univ j')).trans
            ((Finset.dvd_prod_of_mem (f := fun j ↦ ∏ j' : Fin D, denC v j j')
              (Finset.mem_univ j)).trans
              (Finset.dvd_prod_of_mem (f := fun v ↦ ∏ j : Fin D, ∏ j' : Fin D, denC v j j')
                (Finset.mem_univ v)))) _
      choose qA hqA using hdvdA
      choose qC hqC using hdvdC
      let pA : Fin m → Fin D → ParamPoly k n := fun l j ↦ numA l j * qA l j
      let rC : Option (Fin n) → Fin D → Fin D → ParamPoly k n :=
        fun v j j' ↦ numC v j j' * qC v j j'
      have hqU_ne : polyToU k n U q ≠ 0 := polyToU_ne_zero k n U hq_ne
      have ha_eq : ∀ l j, algebraMap (ParamRatFunc k n) U (aCoeff l j) =
          polyToU k n U (pA l j) / polyToU k n U q := by
        intro l j
        have hdne : polyToU k n U (denA l j) ≠ 0 :=
          polyToU_ne_zero k n U (hdenA_ne l j)
        rw [← hfracA l j, map_div₀, ← polyToU_apply, ← polyToU_apply]
        have hqeq : polyToU k n U q =
            polyToU k n U (denA l j) * polyToU k n U (qA l j) := by
          rw [← map_mul, ← hqA l j]
        have hpeq : polyToU k n U (pA l j) =
            polyToU k n U (numA l j) * polyToU k n U (qA l j) := by
          simp [pA]
        rw [hqeq, hpeq]
        have hqAne : polyToU k n U (qA l j) ≠ 0 := by
          intro hz; rw [hz, mul_zero] at hqeq; exact hqU_ne hqeq
        field_simp [hdne, hqAne]
      have hc_eq : ∀ v j j', algebraMap (ParamRatFunc k n) U (cCoeff v j j') =
          polyToU k n U (rC v j j') / polyToU k n U q := by
        intro v j j'
        have hdne : polyToU k n U (denC v j j') ≠ 0 :=
          polyToU_ne_zero k n U (hdenC_ne v j j')
        rw [← hfracC v j j', map_div₀, ← polyToU_apply, ← polyToU_apply]
        have hqeq : polyToU k n U q =
            polyToU k n U (denC v j j') * polyToU k n U (qC v j j') := by
          rw [← map_mul, ← hqC v j j']
        have hreq : polyToU k n U (rC v j j') =
            polyToU k n U (numC v j j') * polyToU k n U (qC v j j') := by
          simp [rC]
        rw [hqeq, hreq]
        have hqCne : polyToU k n U (qC v j j') ≠ 0 := by
          intro hz; rw [hz, mul_zero] at hqeq; exact hqU_ne hqeq
        field_simp [hdne, hqCne]
      let B : ℕ :=
        max ((Finset.univ : Finset (Option (Fin n))).sup fun w ↦ q.degreeOf w)
          (max ((Finset.univ : Finset (Fin m × Fin D × Option (Fin n))).sup fun x ↦
              (pA x.1 x.2.1).degreeOf x.2.2)
            ((Finset.univ : Finset (Option (Fin n) × Fin D × Fin D × Option (Fin n))).sup fun x ↦
              (rC x.1 x.2.1 x.2.2.1).degreeOf x.2.2.2))
      have hqB : ∀ w, q.degreeOf w ≤ B := fun w ↦
        (Finset.le_sup (f := fun w ↦ q.degreeOf w) (Finset.mem_univ w)).trans (le_max_left _ _)
      have hpB : ∀ l j w, (pA l j).degreeOf w ≤ B := fun l j w ↦
        (Finset.le_sup (f := fun x : Fin m × Fin D × Option (Fin n) ↦
          (pA x.1 x.2.1).degreeOf x.2.2) (Finset.mem_univ (l, j, w))).trans
            ((le_max_left _ _).trans (le_max_right _ _))
      have hrB : ∀ v j j' w, (rC v j j').degreeOf w ≤ B := fun v j j' w ↦
        (Finset.le_sup (f := fun x : Option (Fin n) × Fin D × Fin D × Option (Fin n) ↦
          (rC x.1 x.2.1 x.2.2.1).degreeOf x.2.2.2) (Finset.mem_univ (v, j, j', w))).trans
            ((le_max_right _ _).trans (le_max_right _ _))
      have hf_in_0 : ∀ l : Fin m, f l ∈ lipshitzSpace k n U q B e 0 := by
        intro l
        rw [hf_repr l]
        refine (lipshitzSpace k n U q B e 0).sum_mem fun j _ ↦ ?_
        rw [ha_eq l j]
        have hmem := lipshitzSpace_poly_mem k n U (q := q) (B := B) (s := 0) (e := e)
          (pA l j) (fun w ↦ by simpa using hpB l j w) j
        simpa using hmem
      have hderiv_e : ∀ v j, DiffExtension.deriv (k := k) (n := n) (U := U) v (e j) =
          ∑ j' : Fin D, (polyToU k n U (rC v j j') /
            polyToU k n U q) * e j' := by
        intro v j
        rw [he_repr v j]
        refine Finset.sum_congr rfl fun j' _ ↦ by rw [hc_eq v j j']
      have hmon_mem : ∀ (α β : Option (Fin n) →₀ ℕ) (l : Fin m),
          opApply k n U (weylMonomial k n α β) (f l) ∈
            lipshitzSpace k n U q B e
              ((∑ v : Option (Fin n), α v) + ∑ v : Option (Fin n), β v) := by
        intro α β l
        have hβ_mem : ∀ γ : Option (Fin n) →₀ ℕ,
            iterDeriv k n U γ (f l) ∈ lipshitzSpace k n U q B e (∑ v : Option (Fin n), γ v) := by
          intro γ
          induction γ using Finsupp.induction with
          | zero => simpa [iterDeriv_zero] using hf_in_0 l
          | single_add v t γ hv ht ih =>
            have hpow : ∀ r : ℕ, iterDeriv k n U (Finsupp.single v r + γ) (f l) ∈
                lipshitzSpace k n U q B e (r + ∑ w : Option (Fin n), γ w) := by
              intro r
              induction r with
              | zero => simpa using ih
              | succ r ihr =>
                have hstep : Finsupp.single v (r + 1) + γ =
                    Finsupp.single v 1 + (Finsupp.single v r + γ) := by
                  rw [← add_assoc, ← Finsupp.single_add, Nat.add_comm 1 r]
                rw [hstep, ← deriv_iterDeriv]
                have hadd : r + 1 + ∑ w : Option (Fin n), γ w =
                    (r + ∑ w : Option (Fin n), γ w) + 1 := by omega
                rw [hadd]
                exact lipshitzSpace_deriv k n U hq_ne hqB rC hrB hderiv_e _ v ihr
            have hsum_eq : ∑ w : Option (Fin n), (Finsupp.single v t + γ) w =
                t + ∑ w : Option (Fin n), γ w := by
              simp [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply]
            rw [hsum_eq]
            exact hpow t
        have hα_mem : ∀ (δ : Option (Fin n) →₀ ℕ) (s : ℕ) (u : U),
            u ∈ lipshitzSpace k n U q B e s →
            polyToU k n U (MvPolynomial.monomial δ 1) * u ∈
              lipshitzSpace k n U q B e ((∑ v : Option (Fin n), δ v) + s) := by
          intro δ
          induction δ using Finsupp.induction with
          | zero =>
            intro s u hu
            have h0 : MvPolynomial.monomial (0 : Option (Fin n) →₀ ℕ) (1 : k) = 1 := by
              simp [MvPolynomial.monomial_zero']
            simpa [h0] using hu
          | single_add v t δ hv ht ih =>
            intro s u hu
            have hpow : ∀ r : ℕ,
                polyToU k n U (MvPolynomial.X v ^ r) *
                  (polyToU k n U (MvPolynomial.monomial δ 1) * u) ∈
                  lipshitzSpace k n U q B e (r + ((∑ w : Option (Fin n), δ w) + s)) := by
              intro r
              induction r with
              | zero => simpa using ih s u hu
              | succ r ihr =>
                rw [pow_succ', map_mul, mul_assoc]
                have hadd : r + 1 + ((∑ w : Option (Fin n), δ w) + s) =
                    (r + ((∑ w : Option (Fin n), δ w) + s)) + 1 := by omega
                rw [hadd]
                exact lipshitzSpace_mul_X k n U hq_ne hqB _ v ihr
            have hmon_split : MvPolynomial.monomial (Finsupp.single v t + δ) (1 : k) =
                MvPolynomial.X v ^ t * MvPolynomial.monomial δ 1 := by
              rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
            have hsum_eq : ∑ w : Option (Fin n), (Finsupp.single v t + δ) w =
                t + ∑ w : Option (Fin n), δ w := by
              simp [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply]
            rw [hmon_split, map_mul, mul_assoc, hsum_eq, add_assoc]
            exact hpow t
        rw [weylMonomial_eq, opApply_mul, opApply_opC, opApply_opDPow, ← polyToU_apply]
        exact hα_mem α _ _ (hβ_mem β)
      let L : ℕ := m * D * ((B + 1) * S.card + B + 1) ^ (n + 1) + 1
      have hL_pos : 0 < L := Nat.succ_pos _
      let Box := { g // g ∈ S } → Fin L
      let αOf : Box → (Option (Fin n) →₀ ℕ) := fun x ↦
        Finsupp.equivFunOnFinite.symm fun v ↦
          if h : Sum.inl v ∈ S then (x ⟨Sum.inl v, h⟩).val else 0
      let βOf : Box → (Option (Fin n) →₀ ℕ) := fun x ↦
        Finsupp.equivFunOnFinite.symm fun v ↦
          if h : Sum.inr v ∈ S then (x ⟨Sum.inr v, h⟩).val else 0
      have hαβ_inj : Function.Injective (fun x : Box ↦ (αOf x, βOf x)) := by
        intro x y hxy
        rcases Prod.mk.inj hxy with ⟨hα, hβ⟩
        funext ⟨g, hg⟩
        apply Fin.ext
        cases g with
        | inl v =>
          have hv := congrArg (fun f : Option (Fin n) →₀ ℕ ↦ f v) hα
          simpa [αOf, hg] using hv
        | inr v =>
          have hv := congrArg (fun f : Option (Fin n) →₀ ℕ ↦ f v) hβ
          simpa [βOf, hg] using hv
      have hα_supp : ∀ x v, αOf x v ≠ 0 → Sum.inl v ∈ (S : Set (WeylGen n)) := by
        intro x v hv
        by_contra hni
        apply hv
        have hni' : Sum.inl v ∉ S := hni
        simp [αOf, hni']
      have hβ_supp : ∀ x v, βOf x v ≠ 0 → Sum.inr v ∈ (S : Set (WeylGen n)) := by
        intro x v hv
        by_contra hni
        apply hv
        have hni' : Sum.inr v ∉ S := hni
        simp [βOf, hni']
      have hdeg_le : ∀ x : Box,
          (∑ v : Option (Fin n), αOf x v) + ∑ v : Option (Fin n), βOf x v ≤ S.card * L := by
        intro x
        have hsum_eq : (∑ v : Option (Fin n), αOf x v) + ∑ v : Option (Fin n), βOf x v =
            ∑ g ∈ S, (if h : g ∈ S then (x ⟨g, h⟩).val else 0) := by
          have hS_split : ∑ g ∈ S, (if h : g ∈ S then (x ⟨g, h⟩).val else 0) =
              ∑ g : WeylGen n, if h : g ∈ S then (x ⟨g, h⟩).val else 0 := by
            refine Finset.sum_subset (Finset.subset_univ S) ?_
            intro g _ hg
            simp [hg]
          rw [hS_split, Fintype.sum_sum_type]
          rfl
        rw [hsum_eq]
        calc
          ∑ g ∈ S, (if h : g ∈ S then (x ⟨g, h⟩).val else 0)
            ≤ ∑ _g ∈ S, L := Finset.sum_le_sum fun g hg ↦ by
                simp only [hg, ↓reduceDIte]
                exact le_of_lt (x ⟨g, hg⟩).isLt
          _ = S.card * L := by simp
      let sMax := S.card * L
      let Target : Submodule k (Fin m → U) :=
        Submodule.pi Set.univ fun _ : Fin m ↦ lipshitzSpace k n U q B e sMax
      let Φ : (Box → k) →ₗ[k] (Fin m → U) :=
        { toFun := fun coeff l ↦
            opApply k n U (∑ x : Box, coeff x • weylMonomial k n (αOf x) (βOf x)) (f l)
          map_add' := fun c₁ c₂ ↦ by
            funext l
            simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, opApply_add_left]
          map_smul' := fun r c ↦ by
            funext l
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            have hsum : (∑ x : Box, (r * c x) • weylMonomial k n (αOf x) (βOf x)) =
                r • ∑ x : Box, c x • weylMonomial k n (αOf x) (βOf x) := by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [mul_smul]
            rw [hsum, opApply_smul_left, Algebra.smul_def] }
      have hrange_le : LinearMap.range Φ ≤ Target := by
        rintro _ ⟨coeff, rfl⟩ l _
        change opApply k n U (∑ x : Box, coeff x • weylMonomial k n (αOf x) (βOf x)) (f l) ∈ _
        rw [opApply_sum_left]
        refine (lipshitzSpace k n U q B e sMax).sum_mem fun x _ ↦ ?_
        rw [opApply_smul_left, ← Algebra.smul_def]
        exact (lipshitzSpace k n U q B e sMax).smul_mem (coeff x)
          (lipshitzSpace_mono k n U hq_ne hqB (hdeg_le x) (hmon_mem (αOf x) (βOf x) l))
      have hTarget_le : FiniteDimensional k Target ∧
          Module.finrank k Target ≤ m * (D * ((B + 1) * sMax + B + 1) ^ (n + 1)) := by
        have hspace := finrank_lipshitzSpace_le k n U q B e sMax
        have := hspace.1
        let equiv : Target ≃ₗ[k] (Fin m → lipshitzSpace k n U q B e sMax) :=
          { toFun := fun v l ↦ ⟨v.val l, v.prop l (Set.mem_univ l)⟩
            invFun := fun v ↦ ⟨fun l ↦ (v l).val, fun l _ ↦ (v l).prop⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        have hfdT : FiniteDimensional k Target := equiv.symm.finiteDimensional
        refine ⟨hfdT, ?_⟩
        rw [equiv.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
        exact Nat.mul_le_mul_left m hspace.2
      have := hTarget_le.1
      have hfinrank_lt : Module.finrank k Target < Module.finrank k (Box → k) := by
        have hbox : Module.finrank k (Box → k) = L ^ S.card := by
          rw [Module.finrank_pi, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
        rw [hbox]
        have hstep1 : (B + 1) * sMax + B + 1 ≤ ((B + 1) * S.card + B + 1) * L := by
          dsimp only [sMax]
          nlinarith
        have hstep2 : m * (D * ((B + 1) * sMax + B + 1) ^ (n + 1)) ≤
            m * D * ((B + 1) * S.card + B + 1) ^ (n + 1) * L ^ (n + 1) := by
          rw [← Nat.mul_assoc, mul_assoc (m * D), ← mul_pow]
          exact Nat.mul_le_mul_left (m * D) (Nat.pow_le_pow_left hstep1 (n + 1))
        have hstep3 : m * D * ((B + 1) * S.card + B + 1) ^ (n + 1) * L ^ (n + 1) <
            L * L ^ (n + 1) := by
          have hLgt : m * D * ((B + 1) * S.card + B + 1) ^ (n + 1) < L := Nat.lt_succ_self _
          exact Nat.mul_lt_mul_of_pos_right hLgt (Nat.pow_pos hL_pos)
        have hstep4 : L * L ^ (n + 1) ≤ L ^ S.card := by
          rw [← pow_succ']
          exact Nat.pow_le_pow_right hL_pos hS
        exact lt_of_le_of_lt hTarget_le.2 (lt_of_le_of_lt hstep2 (lt_of_lt_of_le hstep3 hstep4))
      have hker_ne : LinearMap.ker Φ ≠ ⊥ := by
        intro hbot
        have hinj : Function.Injective Φ := LinearMap.ker_eq_bot.mp hbot
        have hle1 : Module.finrank k (Box → k) ≤ Module.finrank k (LinearMap.range Φ) := by
          rw [LinearMap.finrank_range_of_inj hinj]
        have hle2 : Module.finrank k (LinearMap.range Φ) ≤ Module.finrank k Target :=
          Submodule.finrank_mono hrange_le
        omega
      obtain ⟨coeff, hker, hcoeff_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      let T : DiffOpRing k n := ∑ x : Box, coeff x • weylMonomial k n (αOf x) (βOf x)
      refine ⟨T, ?_, ?_, ?_⟩
      · refine (weylSubalg k n (S : Set (WeylGen n))).sum_mem fun x _ ↦
          (weylSubalg k n (S : Set (WeylGen n))).smul_mem
            (weylMonomial_mem_weylSubalg k n _ _ _ (hα_supp x) (hβ_supp x)) (coeff x)
      · intro hT0
        apply hcoeff_ne
        have hli : LinearIndependent k (fun x : Box ↦ weylMonomial k n (αOf x) (βOf x)) :=
          (linearIndependent_weylMonomial k n).comp (fun x : Box ↦ (αOf x, βOf x)) hαβ_inj
        have h0 := (Fintype.linearIndependent_iff.mp hli) coeff hT0
        funext x
        exact h0 x
      · intro l
        exact congrFun hker l

/-- **Lipshitz's Lemma** (Lemma 4 of `main.tex:273-275`, generalized to any omitted coordinate `l`,
with `l = ⟨1, _⟩` recovering `k(x_1, x_3, …, x_n)⟨∂_{x_i}, ∂_{x_j}⟩` literally):
If `f ∈ U` is `D`-finite over `K` with `∂_t(f) = 0` (i.e., `D`-finite over `k(x_1, …, x_n)`),
then for any `i ≠ j` and any omitted variable `l`, there is a nonzero operator
`L ∈ k⟨{x_r | r ≠ l}, ∂_{x_i}, ∂_{x_j}⟩` annihilating `f`. -/
theorem lipshitz_lemma {f : U} (hf : IsDFinite k n U f)
    (hft : extDerivT k n U f = 0) (l i j : Fin n) (hij : i ≠ j) :
    let S₀ : Set (WeylGen n) :=
      ((fun r : Fin n ↦ Sum.inl (some r)) '' { r | r ≠ l }) ∪
        {Sum.inr (some i), Sum.inr (some j)}
    ∃ L ∈ weylSubalg k n S₀, L ≠ 0 ∧ opApply k n U L f = 0 := by
  classical
  intro S₀
  let S_x : Finset (WeylGen n) :=
    (Finset.univ.erase l).image (fun r : Fin n ↦ Sum.inl (some r))
  let S_d : Finset (WeylGen n) := {Sum.inr (some i), Sum.inr (some j)}
  let S : Finset (WeylGen n) := insert (Sum.inl none) (S_x ∪ S_d)
  have hcard_x : S_x.card = n - 1 := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ Option.some_injective _ (Sum.inl.inj h)),
      Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin]
  have hcard_d : S_d.card = 2 :=
    Finset.card_pair (fun h ↦ hij (Option.some_injective _ (Sum.inr.inj h)))
  have hdisj_xd : Disjoint S_x S_d := by
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    rw [Finset.mem_image] at hg1
    obtain ⟨r, _, rfl⟩ := hg1
    simp [S_d] at hg2
  have hni_t : Sum.inl none ∉ S_x ∪ S_d := by
    simp only [Finset.mem_union, S_x, S_d, Finset.mem_image, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨r, _, h⟩; cases h
    · intro h; cases h
    · intro h; cases h
  have hcard_S : n + 1 < S.card := by
    have hn1 : 1 ≤ n := by
      have := l.isLt; omega
    rw [Finset.card_insert_of_notMem hni_t, Finset.card_union_of_disjoint hdisj_xd,
      hcard_x, hcard_d]
    omega
  obtain ⟨T, hTS, hT_ne, hT_ann⟩ :=
    modified_lipshitz_lemma k n U (fun _ : Fin 1 ↦ f) (fun _ ↦ hf) S hcard_S
  have hS_eq : (S : Set (WeylGen n)) = insert (Sum.inl none) S₀ := by
    ext g
    simp only [S, S₀, S_x, S_d, Finset.coe_insert, Finset.coe_union, Finset.coe_image,
      Finset.coe_erase, Finset.coe_univ, Set.mem_insert_iff, Set.mem_union, Set.mem_image,
      Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and, Set.mem_ofPred_eq,
      Finset.coe_singleton]
  rw [hS_eq] at hTS
  have hcomm_t : ∀ P ∈ weylSubalg k n S₀,
      weylGenOp k n (Sum.inl none) * P = P * weylGenOp k n (Sum.inl none) := by
    intro P hP
    rw [weylGenOp_inl]
    refine commute_opVar_of_mem_weylSubalg k n ?_ hP
    rintro (⟨r, _, h⟩ | h | h) <;> cases h
  obtain ⟨c, hcS, hc_eq⟩ := exists_poly_in_comm_gen k n hcomm_t hTS
  have hc_ne : c ≠ 0 := by
    intro h0; rw [h0, Finsupp.sum_zero_index] at hc_eq; exact hT_ne hc_eq
  let e := c.support.sup id
  have he_ne : c e ≠ 0 := by
    have hmem : e ∈ c.support := by
      simpa [e] using Finset.sup_mem_of_nonempty (f := id) (Finsupp.support_nonempty_iff.mpr hc_ne)
    exact Finsupp.mem_support_iff.mp hmem
  refine ⟨c e, hcS e, he_ne, ?_⟩
  have hkill : opApply k n U (opD k n none ^ e * T) f = 0 := by
    rw [opApply_mul, hT_ann ⟨0, Nat.zero_lt_one⟩, opApply_zero_right]
  have hcomm_dt : ∀ d, opD k n none ^ e * (weylGenOp k n (Sum.inl none) ^ d * c d) =
      (opD k n none ^ e * opVar k n none ^ d) * c d := by
    intro d; rw [weylGenOp_inl, mul_assoc]
  have hdt_c : ∀ d, opD k n none * c d = c d * opD k n none := by
    intro d
    refine commute_opD_of_mem_weylSubalg k n ?_ (hcS d)
    rintro (⟨r, _, h⟩ | h | h) <;> cases h
  have hdt_apply : ∀ (R : DiffOpRing k n), opApply k n U (R * opD k n none) f = 0 := by
    intro R
    rw [opApply_mul, opApply_opD]
    have h0 : DiffExtension.deriv (k := k) (n := n) (U := U) none f = 0 := by
      simpa [extDerivT_eq] using hft
    rw [h0, opApply_zero_right]
  have hexp : opApply k n U (opD k n none ^ e * T) f =
      algebraMap k U (e.factorial : k) * opApply k n U (c e) f := by
    rw [hc_eq, Finsupp.sum, Finset.mul_sum, opApply_sum_left]
    have hterm : ∀ d ∈ c.support,
        opApply k n U (opD k n none ^ e * (weylGenOp k n (Sum.inl none) ^ d * c d)) f =
          if d = e then algebraMap k U (e.factorial : k) * opApply k n U (c e) f else 0 := by
      intro d hd
      rw [hcomm_dt]
      obtain ⟨R, _, hform⟩ := weyl_formula1 k n none e d
      rw [hform, add_mul, opApply_add_left, mul_assoc, hdt_c d, ← mul_assoc, hdt_apply, add_zero]
      have hdle : d ≤ e := Finset.le_sup (f := id) hd
      by_cases hde : d = e
      · subst hde
        simp only [le_rfl, ↓reduceIte, tsub_self, pow_zero, Nat.descFactorial_self, smul_mul_assoc,
          one_mul, opApply_smul_left]
      · have hnot : ¬ e ≤ d := by omega
        simp only [hnot, hde, ↓reduceIte, zero_mul, opApply_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' c.support e]
    have he_mem : e ∈ c.support := Finsupp.mem_support_iff.mpr he_ne
    simp only [he_mem, ↓reduceIte]
  rw [hexp] at hkill
  have hfac_ne : algebraMap k U (e.factorial : k) ≠ 0 := by
    intro h0
    have hk : (e.factorial : k) = 0 := (algebraMap k U).injective (by simpa using h0)
    exact Nat.factorial_ne_zero e (Nat.cast_eq_zero.mp hk)
  exact (mul_eq_zero.mp hkill).resolve_left hfac_ne

end LipshitzLemmas

end Papers.arxiv_2101_06576
