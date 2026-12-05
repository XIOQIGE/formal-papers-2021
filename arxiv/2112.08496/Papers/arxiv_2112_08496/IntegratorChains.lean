module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir Shakouri and Nima Assadian, "A Framework for Prescribed-Time Control Design via Time-Scale
Transformation", arXiv:2112.08496 (v1), https://arxiv.org/abs/2112.08496, published in IEEE
Control Systems Letters (2021), https://doi.org/10.1109/LCSYS.2021.3136757. Original paper
copyright (c) 2021 IEEE / Amir Shakouri and Nima Assadian, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2112_08496.TimeScaleCalculus

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Generalized Faà di Bruno Formula and Integrator-Chain Trajectories

This module proves the pointwise-top-derivative $n$-th order Faà di Bruno formula and develops the
basic calculus of $n$-dimensional integrator chains and Taylor jet trajectories.

## Main declarations

- `Papers.arxiv_2112_08496.iteratedDerivWithin_comp_bellPoly_of_hasDerivWithinAt`: $n$-th order
  Faà di Bruno chain rule requiring only $C^{n-1}$ regularity and pointwise differentiability of
  the $(n - 1)$-th outer derivative.
- `Papers.arxiv_2112_08496.IsIntegratorChain`: integrator-chain trajectory predicate unifying
  `IsNormalFormSolution` and `IsTransformedSolution`.
- `Papers.arxiv_2112_08496.isNormalFormSolution_iff_isIntegratorChain` and
  `Papers.arxiv_2112_08496.isTransformedSolution_iff_isIntegratorChain`: characterizations of
  normal-form and transformed trajectories as integrator chains.
- `Papers.arxiv_2112_08496.iteratedDerivWithin_eq_of_integratorChain`,
  `Papers.arxiv_2112_08496.contDiffOn_pred_of_integratorChain`,
  `Papers.arxiv_2112_08496.hasDerivWithinAt_top_of_integratorChain`, and
  `Papers.arxiv_2112_08496.iteratedDerivWithin_top_of_integratorChain`: iterated-derivative and
  $C^{n-1}$ regularity properties of integrator-chain coordinates.
- `Papers.arxiv_2112_08496.taylorJetTrajectory`,
  `Papers.arxiv_2112_08496.taylorJetTrajectory_self`,
  `Papers.arxiv_2112_08496.isIntegratorChain_taylorJetTrajectory`, and
  `Papers.arxiv_2112_08496.isIntegratorChain_taylorJetTrajectory_on`: canonical polynomial
  integrator-chain trajectories with prescribed jet at $t_0$.

## Source correspondence

Formalizes the integrator-chain calculus underlying Section IV
(`\eqref{eq:IV-3}`–`\eqref{eq:IV-5}`) of `root.tex` (`arXiv:2112.08496v1`).

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2112_08496

open Filter Finset Matrix Set
open scoped ContDiff Topology

/-! ### Generalized $n$-th order Faà di Bruno formula -/

section GeneralizedFaaDiBruno

private lemma iteratedDeriv_sub_const_pow (k r : ℕ) (a : ℝ) :
    iteratedDeriv k (fun u : ℝ ↦ (u - a) ^ r) a =
      if k = r then (k.factorial : ℝ) else 0 := by
  induction k generalizing r with
  | zero =>
    cases r with
    | zero => simp
    | succ r => simp
  | succ k ih =>
    cases r with
    | zero =>
      simp [iteratedDeriv_const]
    | succ r =>
      have hderiv : deriv (fun u : ℝ ↦ (u - a) ^ (r + 1)) =
          fun u : ℝ ↦ ((r + 1 : ℕ) : ℝ) * (u - a) ^ r := by
        ext u
        have hd : HasDerivAt (fun v : ℝ ↦ (v - a) ^ (r + 1))
            (((r + 1 : ℕ) : ℝ) * (u - a) ^ r) u := by
          convert ((hasDerivAt_id' u).sub_const a).pow (r + 1) using 1
          simp
        exact hd.deriv
      have hcd : ContDiffAt ℝ k (fun u : ℝ ↦ (u - a) ^ r) a := by fun_prop
      rw [iteratedDeriv_succ', hderiv, iteratedDeriv_const_mul ((r + 1 : ℕ) : ℝ) hcd, ih r]
      by_cases hkr : k = r
      · subst hkr
        simp [Nat.factorial_succ, Nat.cast_mul]
      · simp [hkr]

private lemma iteratedDeriv_taylorPoly (m : ℕ) (a : ℝ) (D : ℕ → ℝ) :
    ∀ k ≤ m,
      iteratedDeriv k
        (fun u : ℝ ↦ ∑ r ∈ Finset.range (m + 1), (D r / (r.factorial : ℝ)) * (u - a) ^ r) a =
      D k := by
  intro k hk
  have hsum_cd : ∀ r ∈ Finset.range (m + 1),
      ContDiffAt ℝ k (fun u : ℝ ↦ (D r / (r.factorial : ℝ)) * (u - a) ^ r) a :=
    fun r _ ↦ by fun_prop
  rw [iteratedDeriv_fun_sum hsum_cd]
  have hterm :
      (∑ r ∈ Finset.range (m + 1),
          iteratedDeriv k (fun u : ℝ ↦ (D r / (r.factorial : ℝ)) * (u - a) ^ r) a) =
        ∑ r ∈ Finset.range (m + 1),
          if k = r then D k else 0 := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hpow_cd : ContDiffAt ℝ k (fun u : ℝ ↦ (u - a) ^ r) a := by fun_prop
    rw [iteratedDeriv_const_mul (D r / (r.factorial : ℝ)) hpow_cd,
      iteratedDeriv_sub_const_pow k r a]
    split_ifs with hkr
    · subst hkr
      exact div_mul_cancel₀ (D k) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    · rw [mul_zero]
  rw [hterm, Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))]

private lemma contDiffOn_iteratedDerivWithin_of_le {m k : ℕ} {f : ℝ → ℝ} {I : Set ℝ}
    (hI : UniqueDiffOn ℝ I) (hf : ContDiffOn ℝ m f I) (hk : k ≤ m) :
    ContDiffOn ℝ (m - k : ℕ) (iteratedDerivWithin k f I) I := by
  induction k with
  | zero =>
    simpa using hf
  | succ k ih =>
    have hk_le : k ≤ m := Nat.le_of_succ_le hk
    have hprev : ContDiffOn ℝ (m - k : ℕ) (iteratedDerivWithin k f I) I := ih hk_le
    have hsplit : ((m - k : ℕ) : WithTop ℕ∞) = ((m - (k + 1) : ℕ) : WithTop ℕ∞) + 1 := by
      have hm : m - k = (m - (k + 1)) + 1 := by omega
      rw [hm, Nat.cast_add, Nat.cast_one]
    rw [hsplit, contDiffOn_succ_iff_derivWithin hI] at hprev
    rw [iteratedDerivWithin_succ]
    exact hprev.2.2

/-- Within-interval derivative of the $k$-th iterated derivative of a $C^m$ function for
$k < m$. -/
theorem hasDerivWithinAt_iteratedDerivWithin_of_lt {m k : ℕ} {f : ℝ → ℝ} {I : Set ℝ}
    (hI : UniqueDiffOn ℝ I) (hf : ContDiffOn ℝ m f I) (hk : k < m) {x : ℝ} (hx : x ∈ I) :
    HasDerivWithinAt (iteratedDerivWithin k f I) (iteratedDerivWithin (k + 1) f I x) I x := by
  have hcd : ContDiffOn ℝ (m - k : ℕ) (iteratedDerivWithin k f I) I :=
    contDiffOn_iteratedDerivWithin_of_le hI hf hk.le
  have hcd1 : ContDiffOn ℝ 1 (iteratedDerivWithin k f I) I :=
    hcd.of_le (by exact_mod_cast (by omega : 1 ≤ m - k))
  have hdiff : DifferentiableOn ℝ (iteratedDerivWithin k f I) I :=
    hcd1.differentiableOn one_ne_zero
  rw [iteratedDerivWithin_succ]
  exact (hdiff x hx).hasDerivWithinAt

/-- Differentiability of partial Bell polynomials evaluated on the within-interval derivative
sequence of a $C^{m+2}$ function. -/
theorem differentiableWithinAt_incompleteBellPoly_derivWithinSeq
    {s₂ : ℝ → ℝ} {I₁ : Set ℝ} {m j : ℕ} {x : ℝ} (hx : x ∈ I₁)
    (hI₁ : UniqueDiffOn ℝ I₁) (hs₂ : ContDiffOn ℝ (m + 2 : ℕ) s₂ I₁) :
    DifferentiableWithinAt ℝ
      (fun y ↦ Combinatorics.incompleteBellPoly (m + 1) j (derivWithinSeq s₂ I₁ y)) I₁ x := by
  have heq :
      (fun y ↦ Combinatorics.incompleteBellPoly (m + 1) j (derivWithinSeq s₂ I₁ y)) =
        fun y ↦ ∑ c : OrderedFinpartition (m + 1) with c.length = j,
          ∏ l : Fin c.length, iteratedDerivWithin (c.partSize l) s₂ I₁ y := by
    ext y
    exact (sum_orderedFinpartition_filter_eq_incompleteBellPoly (m + 1) j
      (derivWithinSeq s₂ I₁ y)).symm
  rw [heq]
  refine (HasDerivWithinAt.fun_sum
    (A := fun (c : OrderedFinpartition (m + 1)) y ↦
      ∏ l : Fin c.length, iteratedDerivWithin (c.partSize l) s₂ I₁ y)
    (A' := fun (c : OrderedFinpartition (m + 1)) ↦
      derivWithin (fun y ↦ ∏ l : Fin c.length, iteratedDerivWithin (c.partSize l) s₂ I₁ y) I₁ x)
    fun c _ ↦ ?_).differentiableWithinAt
  have hprod :
      DifferentiableWithinAt ℝ
        (fun y ↦ ∏ l : Fin c.length, iteratedDerivWithin (c.partSize l) s₂ I₁ y) I₁ x := by
    refine (HasFDerivWithinAt.finsetProd
      (g := fun (l : Fin c.length) y ↦ iteratedDerivWithin (c.partSize l) s₂ I₁ y)
      (g' := fun (l : Fin c.length) ↦
        fderivWithin ℝ (fun y ↦ iteratedDerivWithin (c.partSize l) s₂ I₁ y) I₁ x)
      fun l _ ↦ ?_).differentiableWithinAt
    have hlt : c.partSize l < m + 2 := Nat.lt_succ_of_le (c.partSize_le l)
    exact (hasDerivWithinAt_iteratedDerivWithin_of_lt hI₁ hs₂ hlt
      hx).differentiableWithinAt.hasFDerivWithinAt
  exact hprod.hasDerivWithinAt

/-- Generalized $n$-th order Faà di Bruno formula (`1 ≤ n`): if $s_1 \in C^{n-1}(I_2)$,
$s_2 \in C^n(I_1)$ maps $I_1$ into $I_2$, and $s_1^{(n-1)}$ has derivative $d_n$ within $I_2$ at
$s_2(x)$, then
$$(s_1 \circ s_2)^{(n)}(x) =
  \sum_{j=1}^{n-1} s_1^{(j)}(s_2(x)) B_{n, j}\big(s_2^{(1)}(x), \dots, s_2^{(n-j+1)}(x)\big)
  + d_n \, \big(s_2^{(1)}(x)\big)^n.$$ -/
theorem iteratedDerivWithin_comp_bellPoly_of_hasDerivWithinAt
    {s₁ s₂ : ℝ → ℝ} {I₁ I₂ : Set ℝ} {x : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hI₁ : UniqueDiffOn ℝ I₁) (hI₂ : UniqueDiffOn ℝ I₂)
    (hs₁ : ContDiffOn ℝ (n - 1 : ℕ) s₁ I₂) (hs₂ : ContDiffOn ℝ n s₂ I₁)
    (hx : x ∈ I₁) (hst : MapsTo s₂ I₁ I₂)
    {dₙ : ℝ} (hdₙ : HasDerivWithinAt (iteratedDerivWithin (n - 1) s₁ I₂) dₙ I₂ (s₂ x)) :
    iteratedDerivWithin n (s₁ ∘ s₂) I₁ x =
      (∑ j ∈ Finset.Icc 1 (n - 1),
        iteratedDerivWithin j s₁ I₂ (s₂ x) *
          Combinatorics.incompleteBellPoly n j (derivWithinSeq s₂ I₁ x)) +
      dₙ * (derivWithin s₂ I₁ x) ^ n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp only [Nat.sub_self, zero_lt_one, Finset.Icc_eq_empty_of_lt, Finset.sum_empty, zero_add,
      pow_one, iteratedDerivWithin_zero] at hdₙ ⊢
    have hs₂_cd1 : ContDiffOn ℝ 1 s₂ I₁ := by simpa using hs₂
    have hs₂_d : HasDerivWithinAt s₂ (derivWithin s₂ I₁ x) I₁ x :=
      ((hs₂_cd1.differentiableOn one_ne_zero) x hx).hasDerivWithinAt
    have hcomp := hdₙ.comp x hs₂_d hst
    rw [iteratedDerivWithin_one]
    exact hcomp.derivWithin (hI₁ x hx)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn2
    have hm_sub : m + 2 - 1 = m + 1 := by omega
    rw [hm_sub] at hs₁ hdₙ ⊢
    set a : ℝ := s₂ x
    let D : ℕ → ℝ := fun j ↦
      if j ≤ m + 1 then iteratedDerivWithin j s₁ I₂ a else dₙ
    let P : ℝ → ℝ := fun u ↦
      ∑ r ∈ Finset.range (m + 3), (D r / (r.factorial : ℝ)) * (u - a) ^ r
    have hP_cd : ContDiff ℝ ⊤ P := by
      refine ContDiff.sum fun r _ ↦ ContDiff.mul contDiff_const ?_
      exact (contDiff_id.sub contDiff_const).pow r
    have hP_deriv : ∀ k ≤ m + 2, iteratedDerivWithin k P I₂ a = D k := by
      intro k hk
      rw [iteratedDerivWithin_eq_iteratedDeriv hI₂ (hP_cd.contDiffAt.of_le le_top) (hst hx)]
      exact iteratedDeriv_taylorPoly (m + 2) a D k hk
    have hs₂_cd1 : ContDiffOn ℝ 1 s₂ I₁ :=
      hs₂.of_le (by exact_mod_cast (by omega : 1 ≤ m + 2))
    have hs₂_d : HasDerivWithinAt s₂ (derivWithin s₂ I₁ x) I₁ x :=
      ((hs₂_cd1.differentiableOn one_ne_zero) x hx).hasDerivWithinAt
    have hs₂_sub : ContDiffOn ℝ (m + 1 : ℕ) s₂ I₁ :=
      hs₂.of_le (by exact_mod_cast (by omega : m + 1 ≤ m + 2))
    have hF_eq : ∀ y ∈ I₁,
        iteratedDerivWithin (m + 1) (s₁ ∘ s₂) I₁ y =
          ∑ j ∈ Finset.Icc 1 (m + 1),
            iteratedDerivWithin j s₁ I₂ (s₂ y) *
              Combinatorics.incompleteBellPoly (m + 1) j (derivWithinSeq s₂ I₁ y) := fun y hy ↦
      iteratedDerivWithin_comp_bellPoly (by omega)
        (hs₁ (s₂ y) (hst hy)) (hs₂_sub y hy) hI₂ hI₁ hy hst le_rfl
    have hG_eq : ∀ y ∈ I₁,
        iteratedDerivWithin (m + 1) (P ∘ s₂) I₁ y =
          ∑ j ∈ Finset.Icc 1 (m + 1),
            iteratedDerivWithin j P I₂ (s₂ y) *
              Combinatorics.incompleteBellPoly (m + 1) j (derivWithinSeq s₂ I₁ y) := fun y hy ↦
      iteratedDerivWithin_comp_bellPoly (by omega)
        ((hP_cd.contDiffOn (s := I₂)).of_le le_top (s₂ y) (hst hy))
        (hs₂_sub y hy) hI₂ hI₁ hy hst le_rfl
    let B : ℕ → ℝ → ℝ := fun j y ↦
      Combinatorics.incompleteBellPoly (m + 1) j (derivWithinSeq s₂ I₁ y)
    let L : ℕ → ℝ := fun j ↦
      (D (j + 1) * derivWithin s₂ I₁ x) * B j x + D j * derivWithin (B j) I₁ x
    have hterm₁ : ∀ j ∈ Finset.Icc 1 (m + 1),
        HasDerivWithinAt (fun y ↦ iteratedDerivWithin j s₁ I₂ (s₂ y) * B j y) (L j) I₁ x := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hB_has : HasDerivWithinAt (B j) (derivWithin (B j) I₁ x) I₁ x :=
        (differentiableWithinAt_incompleteBellPoly_derivWithinSeq hx hI₁ hs₂).hasDerivWithinAt
      have houter : HasDerivWithinAt (iteratedDerivWithin j s₁ I₂) (D (j + 1)) I₂ a := by
        dsimp only [D]
        rcases lt_or_eq_of_le hj.2 with hj_lt | rfl
        · have hlt : j + 1 ≤ m + 1 := by omega
          rw [ite_eq_left hlt]
          exact hasDerivWithinAt_iteratedDerivWithin_of_lt hI₂ hs₁ hj_lt (hst hx)
        · have hnot : ¬ (m + 1 + 1 ≤ m + 1) := by omega
          rw [ite_eq_right hnot]
          exact hdₙ
      have hf₁_val : iteratedDerivWithin j s₁ I₂ (s₂ x) = D j := by
        dsimp only [D]
        exact (ite_eq_left hj.2).symm
      dsimp only [L]
      rw [← hf₁_val]
      exact (houter.comp x hs₂_d hst).mul hB_has
    have hterm₂ : ∀ j ∈ Finset.Icc 1 (m + 1),
        HasDerivWithinAt (fun y ↦ iteratedDerivWithin j P I₂ (s₂ y) * B j y) (L j) I₁ x := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hB_has : HasDerivWithinAt (B j) (derivWithin (B j) I₁ x) I₁ x :=
        (differentiableWithinAt_incompleteBellPoly_derivWithinSeq hx hI₁ hs₂).hasDerivWithinAt
      have hP_cd_all : ContDiffOn ℝ (m + 2 : ℕ) P I₂ :=
        (hP_cd.contDiffOn (s := I₂)).of_le le_top
      have houter : HasDerivWithinAt (iteratedDerivWithin j P I₂) (D (j + 1)) I₂ a := by
        have hhd := hasDerivWithinAt_iteratedDerivWithin_of_lt (m := m + 2) (k := j)
          hI₂ hP_cd_all (by omega) (hst hx)
        rw [hP_deriv (j + 1) (by omega)] at hhd
        exact hhd
      have hf₂_val : iteratedDerivWithin j P I₂ a = D j := hP_deriv j (by omega)
      dsimp only [L]
      rw [← hf₂_val]
      exact (houter.comp x hs₂_d hst).mul hB_has
    have hF_deriv : HasDerivWithinAt (iteratedDerivWithin (m + 1) (s₁ ∘ s₂) I₁)
        (∑ j ∈ Finset.Icc 1 (m + 1), L j) I₁ x := by
      refine (HasDerivWithinAt.sum hterm₁).congr (fun y hy ↦ ?_) ?_
      · rw [Finset.sum_apply, hF_eq y hy]
      · rw [Finset.sum_apply, hF_eq x hx]
    have hG_deriv : HasDerivWithinAt (iteratedDerivWithin (m + 1) (P ∘ s₂) I₁)
        (∑ j ∈ Finset.Icc 1 (m + 1), L j) I₁ x := by
      refine (HasDerivWithinAt.sum hterm₂).congr (fun y hy ↦ ?_) ?_
      · rw [Finset.sum_apply, hG_eq y hy]
      · rw [Finset.sum_apply, hG_eq x hx]
    have htop_eq :
        iteratedDerivWithin (m + 2) (s₁ ∘ s₂) I₁ x =
          iteratedDerivWithin (m + 2) (P ∘ s₂) I₁ x := by
      rw [iteratedDerivWithin_succ (n := m + 1), iteratedDerivWithin_succ (n := m + 1),
        hF_deriv.derivWithin (hI₁ x hx), hG_deriv.derivWithin (hI₁ x hx)]
    have hP_comp := iteratedDerivWithin_comp_bellPoly (i := m + 2) (by omega)
      ((hP_cd.contDiffOn (s := I₂)).of_le le_top a (hst hx)) (hs₂ x hx) hI₂ hI₁ hx hst le_rfl
    rw [htop_eq, hP_comp, Finset.sum_Icc_succ_top (by omega)]
    have hbot :
        (∑ j ∈ Finset.Icc 1 (m + 1),
            iteratedDerivWithin j P I₂ (s₂ x) *
              Combinatorics.incompleteBellPoly (m + 2) j (derivWithinSeq s₂ I₁ x)) =
          ∑ j ∈ Finset.Icc 1 (m + 1),
            iteratedDerivWithin j s₁ I₂ (s₂ x) *
              Combinatorics.incompleteBellPoly (m + 2) j (derivWithinSeq s₂ I₁ x) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      rw [hP_deriv j (by omega)]
      dsimp only [D]
      rw [ite_eq_left hj.2]
    have htop_P : iteratedDerivWithin (m + 2) P I₂ (s₂ x) = dₙ := by
      rw [hP_deriv (m + 2) le_rfl]
      dsimp only [D]
      exact ite_eq_right (by omega)
    have hbell_self :
        Combinatorics.incompleteBellPoly (m + 2) (m + 2) (derivWithinSeq s₂ I₁ x) =
          (derivWithin s₂ I₁ x) ^ (m + 2) := by
      rw [Combinatorics.incompleteBellPoly_self, derivWithinSeq_def, iteratedDerivWithin_one]
    rw [hbot, htop_P, hbell_self]

end GeneralizedFaaDiBruno

/-! ### Integrator chains and canonical Taylor jet trajectories -/

section IntegratorChains

/-- An $n$-dimensional integrator-chain trajectory on interval $I$ driven by scalar top-row
derivative $d_n : \mathbb{R} \to \mathbb{R}$:
$$\dot{x}_i(t) = x_{i+1}(t) \quad (1 \le i \le n - 1), \qquad \dot{x}_n(t) = d_n(t).$$ -/
def IsIntegratorChain {n : ℕ} (hn : 0 < n) (x : ℝ → EuclideanSpace ℝ (Fin n))
    (dₙ : ℝ → ℝ) (I : Set ℝ) : Prop :=
  (∀ t ∈ I, ∀ i : Fin (n - 1),
    HasDerivWithinAt (fun s ↦ x s ⟨i.1, by omega⟩) (x t ⟨i.1 + 1, by omega⟩) I t) ∧
  (∀ t ∈ I,
    HasDerivWithinAt (fun s ↦ x s ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) (dₙ t) I t)

theorem isIntegratorChain_def {n : ℕ} (hn : 0 < n) (x : ℝ → EuclideanSpace ℝ (Fin n))
    (dₙ : ℝ → ℝ) (I : Set ℝ) :
    IsIntegratorChain hn x dₙ I ↔
      (∀ t ∈ I, ∀ i : Fin (n - 1),
        HasDerivWithinAt (fun s ↦ x s ⟨i.1, by omega⟩) (x t ⟨i.1 + 1, by omega⟩) I t) ∧
      (∀ t ∈ I,
        HasDerivWithinAt (fun s ↦ x s ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) (dₙ t) I t) :=
  Iff.rfl

/-- Equivalence between `IsNormalFormSolution` and `IsIntegratorChain`. -/
theorem isNormalFormSolution_iff_isIntegratorChain {n : ℕ} (hn : 0 < n)
    (sys : NormalFormSystem n) (u : ℝ → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)) (I : Set ℝ) :
    IsNormalFormSolution hn sys u x I ↔
      IsIntegratorChain hn x (fun t ↦ sys.f (x t) (u t) t + sys.g (x t) t * u t) I := by
  rw [isNormalFormSolution_def, isIntegratorChain_def]

/-- Equivalence between `IsTransformedSolution` and `IsIntegratorChain`. -/
theorem isTransformedSolution_iff_isIntegratorChain {n : ℕ} (hn : 0 < n) (μ : ℝ → ℝ)
    (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (fμ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (t₀ : ℝ) (ξ : ℝ → EuclideanSpace ℝ (Fin n)) (I : Set ℝ) :
    IsTransformedSolution hn μ π₀ fμ t₀ ξ I ↔
      IsIntegratorChain hn ξ
        (fun t ↦ (derivWithinSeq μ (Set.Ici 0) (t - t₀) 1) ^ n * fμ (ξ t) t + π₀ (ξ t) t)
        I := by
  rw [isTransformedSolution_def, isIntegratorChain_def]

/-- Every coordinate $x_k$ ($0 \le k < n$) of an integrator chain equals the $k$-th iterated
within-interval derivative of its first coordinate $x_0$. -/
theorem iteratedDerivWithin_eq_of_integratorChain {n : ℕ} (hn : 0 < n) {I : Set ℝ}
    (hI : UniqueDiffOn ℝ I) {x : ℝ → EuclideanSpace ℝ (Fin n)} {dₙ : ℝ → ℝ}
    (hx : IsIntegratorChain hn x dₙ I) :
    ∀ k : ℕ, ∀ hk : k < n, ∀ t ∈ I,
      iteratedDerivWithin k (fun s ↦ x s ⟨0, hn⟩) I t = x t ⟨k, hk⟩ := by
  intro k
  induction k with
  | zero =>
    intro hk t _
    simp
  | succ k ih =>
    intro hk t ht
    have hk_lt : k < n := by omega
    have hk_sub : k < n - 1 := by omega
    have hcongr :
        EqOn (iteratedDerivWithin k (fun s ↦ x s ⟨0, hn⟩) I)
          (fun s ↦ x s ⟨k, hk_lt⟩) I :=
      fun s hs ↦ ih hk_lt s hs
    have hd : HasDerivWithinAt (fun s ↦ x s ⟨k, hk_lt⟩) (x t ⟨k + 1, hk⟩) I t :=
      (isIntegratorChain_def hn x dₙ I).mp hx |>.1 t ht ⟨k, hk_sub⟩
    have hd' :
        HasDerivWithinAt (iteratedDerivWithin k (fun s ↦ x s ⟨0, hn⟩) I)
          (x t ⟨k + 1, hk⟩) I t :=
      hd.congr hcongr (hcongr ht)
    rw [iteratedDerivWithin_succ]
    exact hd'.derivWithin (hI t ht)

private lemma contDiffOn_coord_of_integratorChain {n : ℕ} (hn : 0 < n) {I : Set ℝ}
    (hI : UniqueDiffOn ℝ I) {x : ℝ → EuclideanSpace ℝ (Fin n)} {dₙ : ℝ → ℝ}
    (hx : IsIntegratorChain hn x dₙ I) :
    ∀ m k : ℕ, ∀ hk : k < n, n - 1 - k = m →
      ContDiffOn ℝ m (fun t ↦ x t ⟨k, hk⟩) I := by
  intro m
  induction m with
  | zero =>
    intro k hk hkm
    have hk_eq : k = n - 1 := by omega
    subst hk_eq
    have hdiff : DifferentiableOn ℝ (fun t ↦ x t ⟨n - 1, hk⟩) I :=
      fun t ht ↦ ((isIntegratorChain_def hn x dₙ I).mp hx |>.2 t ht).differentiableWithinAt
    exact contDiffOn_zero.mpr hdiff.continuousOn
  | succ m ih =>
    intro k hk hkm
    have hk1 : k + 1 < n := by omega
    have hnext : ContDiffOn ℝ m (fun t ↦ x t ⟨k + 1, hk1⟩) I :=
      ih (k + 1) hk1 (by omega)
    have hdiff : DifferentiableOn ℝ (fun t ↦ x t ⟨k, hk⟩) I :=
      fun t ht ↦
        ((isIntegratorChain_def hn x dₙ I).mp hx |>.1 t ht ⟨k, by omega⟩).differentiableWithinAt
    have hderiv_eq :
        EqOn (derivWithin (fun t ↦ x t ⟨k, hk⟩) I) (fun t ↦ x t ⟨k + 1, hk1⟩) I := by
      intro t ht
      exact ((isIntegratorChain_def hn x dₙ I).mp hx |>.1 t ht ⟨k, by omega⟩).derivWithin
        (hI t ht)
    have hderiv_cd : ContDiffOn ℝ m (derivWithin (fun t ↦ x t ⟨k, hk⟩) I) I :=
      hnext.congr hderiv_eq
    exact (contDiffOn_succ_iff_derivWithin hI).mpr ⟨hdiff, by simp, hderiv_cd⟩

/-- The first coordinate $x_0$ of an $n$-dimensional integrator chain is $C^{n-1}$ on $I$. -/
theorem contDiffOn_pred_of_integratorChain {n : ℕ} (hn : 0 < n) {I : Set ℝ}
    (hI : UniqueDiffOn ℝ I) {x : ℝ → EuclideanSpace ℝ (Fin n)} {dₙ : ℝ → ℝ}
    (hx : IsIntegratorChain hn x dₙ I) :
    ContDiffOn ℝ (n - 1 : ℕ) (fun t ↦ x t ⟨0, hn⟩) I :=
  contDiffOn_coord_of_integratorChain hn hI hx (n - 1) 0 hn (by omega)

/-- The $(n - 1)$-th derivative of $x_0$ has derivative $d_n(t)$ within $I$ at every $t \in I$. -/
theorem hasDerivWithinAt_top_of_integratorChain {n : ℕ} (hn : 0 < n) {I : Set ℝ}
    (hI : UniqueDiffOn ℝ I) {x : ℝ → EuclideanSpace ℝ (Fin n)} {dₙ : ℝ → ℝ}
    (hx : IsIntegratorChain hn x dₙ I) :
    ∀ t ∈ I,
      HasDerivWithinAt (iteratedDerivWithin (n - 1) (fun s ↦ x s ⟨0, hn⟩) I) (dₙ t) I t := by
  intro t ht
  have hn_lt : n - 1 < n := Nat.sub_lt hn Nat.one_pos
  have hcongr :
      EqOn (iteratedDerivWithin (n - 1) (fun s ↦ x s ⟨0, hn⟩) I)
        (fun s ↦ x s ⟨n - 1, hn_lt⟩) I :=
    fun s hs ↦ iteratedDerivWithin_eq_of_integratorChain hn hI hx (n - 1) hn_lt s hs
  exact ((isIntegratorChain_def hn x dₙ I).mp hx |>.2 t ht).congr hcongr (hcongr ht)

/-- The $n$-th derivative of $x_0$ within $I$ equals $d_n(t)$ at every $t \in I$. -/
theorem iteratedDerivWithin_top_of_integratorChain {n : ℕ} (hn : 0 < n) {I : Set ℝ}
    (hI : UniqueDiffOn ℝ I) {x : ℝ → EuclideanSpace ℝ (Fin n)} {dₙ : ℝ → ℝ}
    (hx : IsIntegratorChain hn x dₙ I) :
    ∀ t ∈ I, iteratedDerivWithin n (fun s ↦ x s ⟨0, hn⟩) I t = dₙ t := by
  intro t ht
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [iteratedDerivWithin_succ]
  exact (hasDerivWithinAt_top_of_integratorChain hn hI hx t ht).derivWithin (hI t ht)

/-- Canonical polynomial integrator-chain trajectory passing through $v \in \mathbb{R}^n$ at
time $t_0$ with zero top-row input ($d_n \equiv 0$). -/
noncomputable def taylorJetTrajectory (n : ℕ) (t₀ : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm fun i : Fin n ↦
    ∑ k ∈ Finset.range (n - i.1),
      (if h : i.1 + k < n then v ⟨i.1 + k, h⟩ / (k.factorial : ℝ) else 0) * (t - t₀) ^ k

theorem taylorJetTrajectory_self (n : ℕ) (t₀ : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    taylorJetTrajectory n t₀ v t₀ = v := by
  ext i
  have hilt : i.1 < n := i.isLt
  have hi : n - i.1 = (n - i.1 - 1) + 1 := by omega
  change (∑ k ∈ Finset.range (n - i.1),
    (if h : i.1 + k < n then v ⟨i.1 + k, h⟩ / (k.factorial : ℝ) else 0) * (t₀ - t₀) ^ k) = v i
  rw [hi, Finset.sum_range_succ']
  have hzero :
      (∑ k ∈ Finset.range (n - i.1 - 1),
          (if h : i.1 + (k + 1) < n then
            v ⟨i.1 + (k + 1), h⟩ / ((k + 1).factorial : ℝ) else 0) *
            (t₀ - t₀) ^ (k + 1)) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [sub_self]
  rw [hzero, zero_add]
  simp [hilt]

theorem isIntegratorChain_taylorJetTrajectory {n : ℕ} (hn : 0 < n) (t₀ : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    IsIntegratorChain hn (taylorJetTrajectory n t₀ v) (fun _ ↦ 0) Set.univ := by
  rw [isIntegratorChain_def]
  refine ⟨fun t _ i ↦ ?_, fun t _ ↦ ?_⟩
  · have hilt : i.1 < n - 1 := i.isLt
    have hi : n - i.1 = (n - (i.1 + 1)) + 1 := by omega
    let term : ℕ → ℝ → ℝ := fun k s ↦
      (if h : (i.1 + 1) + k < n then
        v ⟨(i.1 + 1) + k, h⟩ / ((k + 1).factorial : ℝ) else 0) * (s - t₀) ^ (k + 1)
    let dterm : ℕ → ℝ → ℝ := fun k t ↦
      (if h : (i.1 + 1) + k < n then
        v ⟨(i.1 + 1) + k, h⟩ / (k.factorial : ℝ) else 0) * (t - t₀) ^ k
    have hfun :
        (fun s ↦ taylorJetTrajectory n t₀ v s ⟨i.1, by omega⟩) =
          fun s ↦ v ⟨i.1, by omega⟩ + ∑ k ∈ Finset.range (n - (i.1 + 1)), term k s := by
      ext s
      change (∑ k ∈ Finset.range (n - i.1),
        (if h : i.1 + k < n then v ⟨i.1 + k, h⟩ / (k.factorial : ℝ) else 0) * (s - t₀) ^ k) = _
      rw [hi, Finset.sum_range_succ', add_comm]
      congr 1
      · have hi0 : i.1 + 0 < n := by omega
        rw [dite_eq_left hi0]
        simp
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [term]
        have hidx : i.1 + (k + 1) = (i.1 + 1) + k := by omega
        simp only [hidx]
    rw [hfun]
    have hsum_d :
        HasDerivAt
          (fun s ↦ ∑ k ∈ Finset.range (n - (i.1 + 1)), term k s)
          (∑ k ∈ Finset.range (n - (i.1 + 1)), dterm k t) t := by
      refine HasDerivAt.fun_sum (A := term) fun k hk ↦ ?_
      have hk_lt : k < n - (i.1 + 1) := Finset.mem_range.mp hk
      have hik : (i.1 + 1) + k < n := by omega
      dsimp only [term, dterm]
      rw [dite_eq_left hik, dite_eq_left hik]
      have hpow : HasDerivAt (fun s : ℝ ↦ (s - t₀) ^ (k + 1))
          (((k + 1 : ℕ) : ℝ) * (t - t₀) ^ k) t := by
        convert ((hasDerivAt_id' t).sub_const t₀).pow (k + 1) using 1
        simp
      have hmul := hpow.const_mul (v ⟨(i.1 + 1) + k, hik⟩ / ((k + 1).factorial : ℝ))
      convert hmul using 1
      have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      rw [hfac]
      field_simp
    have hfull := (hasDerivAt_const t (v ⟨i.1, by omega⟩)).add hsum_d
    rw [zero_add] at hfull
    have hrhs :
        (∑ k ∈ Finset.range (n - (i.1 + 1)), dterm k t) =
          taylorJetTrajectory n t₀ v t ⟨i.1 + 1, by omega⟩ :=
      rfl
    rw [hrhs] at hfull
    exact hfull.hasDerivWithinAt
  · have hsub : n - (n - 1) = 1 := by omega
    have hfun :
        (fun s ↦ taylorJetTrajectory n t₀ v s ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) =
          fun _ ↦ v ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
      ext s
      change (∑ k ∈ Finset.range (n - (n - 1)),
        (if h : (n - 1) + k < n then v ⟨(n - 1) + k, h⟩ / (k.factorial : ℝ) else 0) *
          (s - t₀) ^ k) = _
      rw [hsub, Finset.sum_range_one, dite_eq_left (by omega : (n - 1) + 0 < n)]
      simp
    rw [hfun]
    exact hasDerivWithinAt_const t Set.univ (v ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)

/-- Restriction of `taylorJetTrajectory` to any interval $I$ forms an integrator chain with
zero top-row derivative. -/
theorem isIntegratorChain_taylorJetTrajectory_on {n : ℕ} (hn : 0 < n) (t₀ : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (I : Set ℝ) :
    IsIntegratorChain hn (taylorJetTrajectory n t₀ v) (fun _ ↦ 0) I := by
  have hu := (isIntegratorChain_def hn (taylorJetTrajectory n t₀ v) (fun _ ↦ 0) Set.univ).mp
    (isIntegratorChain_taylorJetTrajectory hn t₀ v)
  exact (isIntegratorChain_def hn (taylorJetTrajectory n t₀ v) (fun _ ↦ 0) I).mpr
    ⟨fun u _ i ↦ (hu.1 u (Set.mem_univ u) i).mono (Set.subset_univ _),
     fun u _ ↦ (hu.2 u (Set.mem_univ u)).mono (Set.subset_univ _)⟩

end IntegratorChains

end Papers.arxiv_2112_08496

end
