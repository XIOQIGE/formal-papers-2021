module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David McCarthy, Kalle Mikkola, Teruji
   Thomas, "Expected utility theory on mixture spaces without the completeness axiom",
   arXiv:2102.06898 (v1), https://arxiv.org/abs/2102.06898. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Papers.arxiv_2102_06898.MixturePreorder
public import Papers.arxiv_2102_06898.MixtureSpace

/-!
# Canonical Barycenter on Finitely Supported Probability Measures

This module constructs the canonical barycenter map
`MixtureSpace.barycenter : Convexity.StdSimplex ℝ M → M` on any mixture space `M` and establishes
its fundamental properties: preservation of Dirac point masses (`barycenter_single`),
preservation of mixtures (`barycenter_mix`), compatibility with affine-mixing maps into real vector
spaces (`map_barycenter_linear`, `map_barycenter`), and exact characterization of generated mixture
subspaces (`barycenter_mem_mixtureSpan`, `exists_stdSimplex_of_mem_mixtureSpan`).

## Main declarations

* `MixtureSpace.barycenter`: canonical barycenter map `Convexity.StdSimplex ℝ M → M`.
* `MixtureSpace.barycenter_single`: `barycenter (Convexity.StdSimplex.single x) = x`.
* `MixtureSpace.barycenter_mix`:
  `barycenter (mix p q α) = mix (barycenter p) (barycenter q) α`.
* `MixtureSpace.map_barycenter_linear`, `MixtureSpace.map_barycenter`:
  `f (barycenter p) = p.weights.sum (fun x r ↦ r • f x)`.
* `MixtureSpace.barycenter_mem_mixtureSpan`, `MixtureSpace.exists_stdSimplex_of_mem_mixtureSpan`:
  correspondence between `MixtureSubspace.mixtureSpan B hB` and barycenters supported in `B`.

## Source correspondence

* `main.tex`:
  * Section 4.1 & Appendix C.1 (lines 1553–1606, 2867–2893): iterated mixture / barycenter
    calculus supporting efficient embeddings and mixture-independence vs. linear-independence.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_06898

open Set unitInterval

namespace MixtureSpace

section Barycenter

variable {M : Type*} [MixtureSpace M]

private theorem mix_left_common {X : Type*} [MixtureSpace X] (a b₁ b₂ : X)
    (α₁ α₂ γ : unitInterval) (hα : α₁ < 1 ∨ α₂ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ θ η : unitInterval,
      (η : ℝ) = (γ : ℝ) * (α₁ : ℝ) + (1 - (γ : ℝ)) * (α₂ : ℝ) ∧
      (1 - (η : ℝ)) * (θ : ℝ) = (γ : ℝ) * (1 - (α₁ : ℝ)) ∧
      mix (mix a b₁ α₁) (mix a b₂ α₂) γ = mix a (mix b₁ b₂ θ) η := by
  have hγ0' : (0 : ℝ) < γ := hγ0
  have hγ1' : (γ : ℝ) < 1 := hγ1
  have hη_mem : (γ : ℝ) * (α₁ : ℝ) + (1 - (γ : ℝ)) * (α₂ : ℝ) ∈ I :=
    ⟨by linarith [mul_nonneg γ.2.1 α₁.2.1, mul_nonneg (sub_nonneg.mpr γ.2.2) α₂.2.1],
     by linarith [mul_le_of_le_one_right γ.2.1 α₁.2.2,
       mul_le_of_le_one_right (sub_nonneg.mpr γ.2.2) α₂.2.2]⟩
  let η : unitInterval := ⟨(γ : ℝ) * (α₁ : ℝ) + (1 - (γ : ℝ)) * (α₂ : ℝ), hη_mem⟩
  have h1η_pos : (0 : ℝ) < 1 - (η : ℝ) := by
    have h1γ : (0 : ℝ) < 1 - (γ : ℝ) := sub_pos.mpr hγ1'
    rcases hα with h1 | h2
    · have hterm1 : (0 : ℝ) < (γ : ℝ) * (1 - (α₁ : ℝ)) := mul_pos hγ0' (sub_pos.mpr h1)
      have hterm2 : (0 : ℝ) ≤ (1 - (γ : ℝ)) * (1 - (α₂ : ℝ)) :=
        mul_nonneg h1γ.le (sub_nonneg.mpr α₂.2.2)
      change (0 : ℝ) < 1 - ((γ : ℝ) * (α₁ : ℝ) + (1 - (γ : ℝ)) * (α₂ : ℝ))
      linarith
    · have hterm1 : (0 : ℝ) ≤ (γ : ℝ) * (1 - (α₁ : ℝ)) :=
        mul_nonneg γ.2.1 (sub_nonneg.mpr α₁.2.2)
      have hterm2 : (0 : ℝ) < (1 - (γ : ℝ)) * (1 - (α₂ : ℝ)) := mul_pos h1γ (sub_pos.mpr h2)
      change (0 : ℝ) < 1 - ((γ : ℝ) * (α₁ : ℝ) + (1 - (γ : ℝ)) * (α₂ : ℝ))
      linarith
  have hθ_num_nonneg : (0 : ℝ) ≤ (γ : ℝ) * (1 - (α₁ : ℝ)) :=
    mul_nonneg γ.2.1 (sub_nonneg.mpr α₁.2.2)
  have hθ_num_le : (γ : ℝ) * (1 - (α₁ : ℝ)) ≤ 1 - (η : ℝ) := by
    have hterm2 : (0 : ℝ) ≤ (1 - (γ : ℝ)) * (1 - (α₂ : ℝ)) :=
      mul_nonneg (sub_nonneg.mpr γ.2.2) (sub_nonneg.mpr α₂.2.2)
    change (γ : ℝ) * (1 - (α₁ : ℝ)) ≤ 1 - ((γ : ℝ) * (α₁ : ℝ) + (1 - (γ : ℝ)) * (α₂ : ℝ))
    linarith
  let θ : unitInterval := ⟨((γ : ℝ) * (1 - (α₁ : ℝ))) / (1 - (η : ℝ)),
    ⟨div_nonneg hθ_num_nonneg h1η_pos.le, (div_le_one h1η_pos).mpr hθ_num_le⟩⟩
  refine ⟨θ, η, rfl, ?_, ?_⟩
  · change (1 - (η : ℝ)) * (((γ : ℝ) * (1 - (α₁ : ℝ))) / (1 - (η : ℝ))) =
      (γ : ℝ) * (1 - (α₁ : ℝ))
    field_simp [h1η_pos.ne']
  · by_cases h1 : α₁ = 1
    · subst h1
      have hθ0 : θ = 0 := by
        apply Subtype.ext
        change ((γ : ℝ) * (1 - ((1 : unitInterval) : ℝ))) / (1 - (η : ℝ)) = 0
        simp
      rw [mix_one, hθ0, mix_zero, mix_mix_right]
      congr 1
      apply Subtype.ext
      change (γ : ℝ) + (1 - (γ : ℝ)) * (α₂ : ℝ) =
        (γ : ℝ) * ((1 : unitInterval) : ℝ) + (1 - (γ : ℝ)) * (α₂ : ℝ)
      simp
    · by_cases h2 : α₂ = 1
      · subst h2
        have hθ1 : θ = 1 := by
          apply Subtype.ext
          change ((γ : ℝ) * (1 - (α₁ : ℝ))) / (1 - (η : ℝ)) = 1
          rw [div_eq_one_iff_eq h1η_pos.ne']
          change (γ : ℝ) * (1 - (α₁ : ℝ)) =
            1 - ((γ : ℝ) * (α₁ : ℝ) + (1 - (γ : ℝ)) * ((1 : unitInterval) : ℝ))
          simp
          ring
        rw [mix_one, hθ1, mix_one, mix_symm a b₁ α₁, mix_mix_left, mix_symm b₁ a _]
        congr 1
        apply Subtype.ext
        rw [coe_symm_eq]
        change 1 - ((unitInterval.symm α₁ : unitInterval) : ℝ) * (γ : ℝ) =
          (γ : ℝ) * (α₁ : ℝ) + (1 - (γ : ℝ)) * ((1 : unitInterval) : ℝ)
        rw [coe_symm_eq]
        simp
        ring
      · have hγ1_mem : (γ : ℝ) + (1 - (γ : ℝ)) * (α₂ : ℝ) ∈ I :=
          ⟨by linarith [γ.2.1, mul_nonneg (sub_nonneg.mpr γ.2.2) α₂.2.1],
           by linarith [γ.2.2, mul_le_of_le_one_right (sub_nonneg.mpr γ.2.2) α₂.2.2]⟩
        let γ₁ : unitInterval := ⟨(γ : ℝ) + (1 - (γ : ℝ)) * (α₂ : ℝ), hγ1_mem⟩
        have hγ1_pos : (0 : ℝ) < γ₁ := by
          change (0 : ℝ) < (γ : ℝ) + (1 - (γ : ℝ)) * (α₂ : ℝ)
          linarith [mul_nonneg (sub_nonneg.mpr γ.2.2) α₂.2.1]
        let δ₁ : unitInterval := ⟨(γ : ℝ) / (γ₁ : ℝ),
          ⟨div_nonneg γ.2.1 hγ1_pos.le,
           (div_le_one hγ1_pos).mpr (by
             change (γ : ℝ) ≤ (γ : ℝ) + (1 - (γ : ℝ)) * (α₂ : ℝ)
             linarith [mul_nonneg (sub_nonneg.mpr γ.2.2) α₂.2.1])⟩⟩
        have hstep1 : mix (mix a b₁ α₁) (mix a b₂ α₂) γ =
            mix (mix (mix a b₁ α₁) a δ₁) b₂ γ₁ := by
          apply mix_assoc'
          · ring
          · change ((γ : ℝ) / (γ₁ : ℝ)) * (γ₁ : ℝ) = (γ : ℝ)
            field_simp [hγ1_pos.ne']
        let α' : unitInterval := unitInterval.symm
          ⟨((unitInterval.symm α₁ : unitInterval) : ℝ) * (δ₁ : ℝ),
            unitInterval.mul_mem (unitInterval.symm α₁).2 δ₁.2⟩
        have hstep2 : mix (mix a b₁ α₁) a δ₁ = mix a b₁ α' := by
          rw [mix_symm a b₁ α₁, mix_mix_left, mix_symm b₁ a _]
        rw [hstep1, hstep2]
        symm
        apply mix_assoc'
        · have hsub : (η : ℝ) + (θ : ℝ) - (η : ℝ) * (θ : ℝ) =
              (η : ℝ) + (1 - (η : ℝ)) * (θ : ℝ) := by ring
          rw [hsub]
          have hmul : (1 - (η : ℝ)) * (θ : ℝ) = (γ : ℝ) * (1 - (α₁ : ℝ)) := by
            change (1 - (η : ℝ)) * (((γ : ℝ) * (1 - (α₁ : ℝ))) / (1 - (η : ℝ))) =
              (γ : ℝ) * (1 - (α₁ : ℝ))
            field_simp [h1η_pos.ne']
          rw [hmul]
          change (γ : ℝ) + (1 - (γ : ℝ)) * (α₂ : ℝ) =
            (γ : ℝ) * (α₁ : ℝ) + (1 - (γ : ℝ)) * (α₂ : ℝ) + (γ : ℝ) * (1 - (α₁ : ℝ))
          ring
        · change (1 - ((unitInterval.symm α₁ : unitInterval) : ℝ) * (δ₁ : ℝ)) * (γ₁ : ℝ) =
            (η : ℝ)
          rw [coe_symm_eq]
          have hmul2 : (δ₁ : ℝ) * (γ₁ : ℝ) = (γ : ℝ) := by
            change ((γ : ℝ) / (γ₁ : ℝ)) * (γ₁ : ℝ) = (γ : ℝ)
            field_simp [hγ1_pos.ne']
          calc (1 - (1 - (α₁ : ℝ)) * (δ₁ : ℝ)) * (γ₁ : ℝ)
              = (γ₁ : ℝ) - (1 - (α₁ : ℝ)) * ((δ₁ : ℝ) * (γ₁ : ℝ)) := by ring
            _ = ((γ : ℝ) + (1 - (γ : ℝ)) * (α₂ : ℝ)) - (1 - (α₁ : ℝ)) * (γ : ℝ) := by
                rw [hmul2]
            _ = (γ : ℝ) * (α₁ : ℝ) + (1 - (γ : ℝ)) * (α₂ : ℝ) := by ring

omit [MixtureSpace M] in
private theorem eq_single_of_support_subset_singleton {p : Convexity.StdSimplex ℝ M} {a : M}
    (hsub : p.weights.support ⊆ {a}) : p = Convexity.StdSimplex.single a := by
  classical
  ext x
  by_cases hx : x = a
  · subst hx
    have hsum := p.total
    rw [Finsupp.sum, Finset.sum_subset hsub] at hsum
    · simp only [Finset.sum_singleton] at hsum
      rw [hsum, Convexity.StdSimplex.weights_single, Finsupp.single_eq_same]
    · intro y _ hy
      exact Finsupp.notMem_support_iff.mp hy
  · have hx_not : x ∉ p.weights.support := fun hm ↦ hx (Finset.mem_singleton.mp (hsub hm))
    rw [Finsupp.notMem_support_iff.mp hx_not, Convexity.StdSimplex.weights_single,
      Finsupp.single_eq_of_ne hx]

/-- Residual simplex measure obtained by removing point mass `a` from `p` and renormalizing. -/
noncomputable def peelPoint (p : Convexity.StdSimplex ℝ M) (a : M)
    (ha_lt : p.weights a < 1) : Convexity.StdSimplex ℝ M where
  weights := (1 / (1 - p.weights a)) • (p.weights - Finsupp.single a (p.weights a))
  nonneg x := by
    classical
    have h1 : 0 < 1 - p.weights a := sub_pos.mpr ha_lt
    by_cases hx : x = a
    · subst hx
      simp
    · change 0 ≤ (1 / (1 - p.weights a)) * (p.weights x - (Finsupp.single a (p.weights a)) x)
      rw [Finsupp.single_eq_of_ne hx, sub_zero]
      exact mul_nonneg (one_div_nonneg.mpr h1.le) (p.weights_nonneg x)
  total := by
    have h1 : 1 - p.weights a ≠ 0 := (sub_pos.mpr ha_lt).ne'
    rw [Finsupp.sum_smul_index' (fun _ ↦ rfl)]
    simp only [smul_eq_mul, ← Finsupp.mul_sum]
    have hadd : (p.weights - Finsupp.single a (p.weights a)) +
        Finsupp.single a (p.weights a) = p.weights :=
      sub_add_cancel _ _
    have hsum_add : (p.weights - Finsupp.single a (p.weights a)).sum (fun _ r ↦ r) +
        (Finsupp.single a (p.weights a)).sum (fun _ r ↦ r) =
        p.weights.sum (fun _ r ↦ r) := by
      have h := Finsupp.sum_add_index' (f := p.weights - Finsupp.single a (p.weights a))
        (g := Finsupp.single a (p.weights a)) (h := fun _ r ↦ r) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
      exact h.symm.trans (by rw [hadd])
    rw [Finsupp.sum_single_index rfl, p.total] at hsum_add
    have hsub_sum : (p.weights - Finsupp.single a (p.weights a)).sum (fun _ r ↦ r) =
        1 - p.weights a := by linarith
    rw [hsub_sum, one_div_mul_cancel h1]

omit [MixtureSpace M] in
private theorem peelPoint_support [DecidableEq M] (p : Convexity.StdSimplex ℝ M) (a : M)
    (ha_lt : p.weights a < 1) :
    (peelPoint p a ha_lt).weights.support = p.weights.support.erase a := by
  have hpos : 0 < 1 / (1 - p.weights a) := one_div_pos.mpr (sub_pos.mpr ha_lt)
  ext x
  rw [Finsupp.mem_support_iff, Finset.mem_erase, Finsupp.mem_support_iff]
  change (1 / (1 - p.weights a)) * (p.weights x - (Finsupp.single a (p.weights a)) x) ≠ 0 ↔
    x ≠ a ∧ p.weights x ≠ 0
  by_cases hx : x = a
  · subst hx
    simp
  · rw [Finsupp.single_eq_of_ne hx, sub_zero, mul_ne_zero_iff]
    exact ⟨fun ⟨_, h⟩ ↦ ⟨hx, h⟩, fun ⟨_, h⟩ ↦ ⟨hpos.ne', h⟩⟩

private theorem eq_mix_single_peelPoint (p : Convexity.StdSimplex ℝ M) (a : M)
    (ha_lt : p.weights a < 1) :
    p = mix (Convexity.StdSimplex.single a) (peelPoint p a ha_lt)
      ⟨p.weights a, ⟨p.weights_nonneg a, ha_lt.le⟩⟩ := by
  classical
  have h1 : 1 - p.weights a ≠ 0 := (sub_pos.mpr ha_lt).ne'
  ext x
  rw [stdSimplex_mix_apply, Convexity.StdSimplex.weights_single]
  change p.weights x = p.weights a * (Finsupp.single a (1 : ℝ) x) +
    (1 - p.weights a) *
      ((1 / (1 - p.weights a)) * (p.weights x - (Finsupp.single a (p.weights a)) x))
  by_cases hx : x = a
  · subst hx
    simp
  · rw [Finsupp.single_eq_of_ne hx, Finsupp.single_eq_of_ne hx]
    field_simp [h1]
    ring

omit [MixtureSpace M] in
/-- Any simplex with support of cardinality at least 2 assigns strictly less than `1` to every
point. -/
theorem apply_lt_one_of_two_le_card {p : Convexity.StdSimplex ℝ M}
    (hcard : 2 ≤ p.weights.support.card) (a : M) : p.weights a < 1 := by
  classical
  by_contra! hge
  have ha1 : p.weights a = 1 := le_antisymm (p.weights_apply_le_one a) hge
  have hsub : p.weights.support ⊆ {a} := by
    intro x hx
    rw [Finset.mem_singleton]
    by_contra hxa
    have hpair : ({x, a} : Finset M) ⊆ p.weights.support := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hzx | hza
      · rw [hzx]; exact hx
      · rw [hza, Finsupp.mem_support_iff, ha1]
        exact one_ne_zero
    have hsum_pair : ∑ z ∈ ({x, a} : Finset M), p.weights z ≤ p.weights.sum (fun _ r ↦ r) :=
      Finset.sum_le_sum_of_subset_of_nonneg hpair (fun z _ _ ↦ p.weights_nonneg z)
    rw [Finset.sum_pair hxa, p.total] at hsum_pair
    have hxpos : 0 < p.weights x :=
      lt_of_le_of_ne (p.weights_nonneg x) (Ne.symm (Finsupp.mem_support_iff.mp hx))
    linarith
  have hcard1 : p.weights.support.card ≤ 1 :=
    (Finset.card_le_card hsub).trans (Finset.card_singleton a).le
  omega

private theorem support_mix_subset [DecidableEq M] {p₁ p₂ : Convexity.StdSimplex ℝ M}
    (γ : unitInterval) :
    (mix p₁ p₂ γ).weights.support ⊆ p₁.weights.support ∪ p₂.weights.support := by
  intro x hx
  rw [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
  rw [Finsupp.mem_support_iff, stdSimplex_mix_apply] at hx
  by_contra! hzero
  rw [hzero.1, hzero.2, mul_zero, mul_zero, add_zero] at hx
  exact hx rfl

end Barycenter

section OrderedBarycenter

/-- Auxiliary recursion computing the iterated mixture of a simplex measure along a linear order.
-/
noncomputable def barycenterAux (M : Type*) [MixtureSpace M] [LinearOrder M] :
    (n : ℕ) → (p : Convexity.StdSimplex ℝ M) → p.weights.support.card ≤ n → M
  | 0, p, hn => False.elim (by have := p.support_weights_nonempty.card_pos; omega)
  | n + 1, p, hn =>
    if h1 : p.weights.support.card ≤ 1 then
      p.weights.support.min' p.support_weights_nonempty
    else
      let a := p.weights.support.min' p.support_weights_nonempty
      have h2 : 2 ≤ p.weights.support.card := by omega
      have ha_lt : p.weights a < 1 := apply_lt_one_of_two_le_card h2 a
      let q := peelPoint p a ha_lt
      have hq_card : q.weights.support.card ≤ n := by
        rw [peelPoint_support p a ha_lt,
          Finset.card_erase_of_mem (Finset.min'_mem _ p.support_weights_nonempty)]
        omega
      mix a (barycenterAux M n q hq_card) ⟨p.weights a, ⟨p.weights_nonneg a, ha_lt.le⟩⟩

private theorem barycenterAux_irrel (M : Type*) [MixtureSpace M] [LinearOrder M] :
    ∀ (n₁ n₂ : ℕ) (p : Convexity.StdSimplex ℝ M) (h₁ : p.weights.support.card ≤ n₁)
      (h₂ : p.weights.support.card ≤ n₂),
      barycenterAux M n₁ p h₁ = barycenterAux M n₂ p h₂
  | 0, _, p, h₁, _ => False.elim (by have := p.support_weights_nonempty.card_pos; omega)
  | _, 0, p, _, h₂ => False.elim (by have := p.support_weights_nonempty.card_pos; omega)
  | n₁ + 1, n₂ + 1, p, h₁, h₂ => by
    simp only [barycenterAux]
    split_ifs with hc
    · rfl
    · congr 1
      exact barycenterAux_irrel M n₁ n₂ _ _ _

/-- Auxiliary order-dependent barycenter helper (shown order-independent via `barycenter_mix`). -/
noncomputable def barycenterWithOrder (M : Type*) [MixtureSpace M] [LinearOrder M]
    (p : Convexity.StdSimplex ℝ M) : M :=
  barycenterAux M p.weights.support.card p le_rfl

private theorem barycenterWithOrder_single (M : Type*) [MixtureSpace M] [LinearOrder M] (x : M) :
    barycenterWithOrder M (Convexity.StdSimplex.single x) = x := by
  have hsupp : (Convexity.StdSimplex.single (R := ℝ) x).weights.support = {x} := by
    rw [Convexity.StdSimplex.weights_single]
    exact Finsupp.support_single x one_ne_zero
  have hcard : (Convexity.StdSimplex.single (R := ℝ) x).weights.support.card ≤ 1 := by
    rw [hsupp, Finset.card_singleton]
  have hle : (Convexity.StdSimplex.single (R := ℝ) x).weights.support.card ≤
      (Convexity.StdSimplex.single (R := ℝ) x).weights.support.card := le_rfl
  rw [barycenterWithOrder, barycenterAux_irrel M _ 1 _ hle hcard, barycenterAux]
  split_ifs with hc
  · have hmem : (Convexity.StdSimplex.single (R := ℝ) x).weights.support.min'
        (Convexity.StdSimplex.single (R := ℝ) x).support_weights_nonempty ∈ ({x} : Finset M) := by
      rw [← hsupp]
      exact Finset.min'_mem _ _
    exact Finset.mem_singleton.mp hmem
  · exact absurd hcard hc

private theorem barycenterWithOrder_mix_single_lt (M : Type*) [MixtureSpace M] [LinearOrder M]
    (a : M) (q : Convexity.StdSimplex ℝ M) (hlt : ∀ b ∈ q.weights.support, a < b)
    (α : unitInterval) :
    barycenterWithOrder M (mix (Convexity.StdSimplex.single a) q α) =
      mix a (barycenterWithOrder M q) α := by
  classical
  by_cases h0 : α = 0
  · subst h0
    rw [mix_zero, mix_zero]
  · by_cases h1 : α = 1
    · subst h1
      rw [mix_one, mix_one, barycenterWithOrder_single]
    · have hα0 : (0 : ℝ) < α := lt_of_le_of_ne α.2.1 (fun h ↦ h0 (Subtype.ext h.symm))
      have hα1 : (α : ℝ) < 1 := lt_of_le_of_ne α.2.2 (fun h ↦ h1 (Subtype.ext h))
      let p := mix (Convexity.StdSimplex.single a) q α
      have ha_not : a ∉ q.weights.support := fun hm ↦ (hlt a hm).false
      have hsupp : p.weights.support = insert a q.weights.support := by
        ext x
        rw [Finsupp.mem_support_iff, Finset.mem_insert, Finsupp.mem_support_iff]
        change p.weights x ≠ 0 ↔ x = a ∨ q.weights x ≠ 0
        rw [stdSimplex_mix_apply, Convexity.StdSimplex.weights_single]
        by_cases hx : x = a
        · subst hx
          have hqa0 : q.weights x = 0 := Finsupp.notMem_support_iff.mp ha_not
          simp [hqa0, hα0.ne']
        · have h1α_ne : 1 - (α : ℝ) ≠ 0 := (sub_pos.mpr hα1).ne'
          simp [hx, h1α_ne]
      have hcard2 : 2 ≤ p.weights.support.card := by
        rw [hsupp, Finset.card_insert_of_notMem ha_not]
        have := q.support_weights_nonempty.card_pos
        omega
      have hnot1 : ¬(p.weights.support.card ≤ 1) := by omega
      have hmin : p.weights.support.min' p.support_weights_nonempty = a := by
        apply le_antisymm
        · exact Finset.min'_le _ a (by rw [hsupp]; exact Finset.mem_insert_self a _)
        · refine Finset.le_min' _ _ _ fun b hb ↦ ?_
          rw [hsupp, Finset.mem_insert] at hb
          rcases hb with rfl | hb
          · exact le_rfl
          · exact (hlt b hb).le
      have hpa : p.weights a = α := by
        change (mix (Convexity.StdSimplex.single a) q α).weights a = α
        rw [stdSimplex_mix_apply, Convexity.StdSimplex.weights_single, Finsupp.single_eq_same]
        have hqa0 : q.weights a = 0 := Finsupp.notMem_support_iff.mp ha_not
        simp [hqa0]
      have hpeel : peelPoint p a (by rw [hpa]; exact hα1) = q := by
        ext x
        change ((1 / (1 - p.weights a)) •
          (p.weights - Finsupp.single a (p.weights a))) x = q.weights x
        rw [hpa]
        by_cases hx : x = a
        · subst hx
          have hqa0 : q.weights x = 0 := Finsupp.notMem_support_iff.mp ha_not
          change (1 / (1 - (α : ℝ))) *
            (p.weights x - (Finsupp.single x (α : ℝ)) x) = q.weights x
          have hpx' : p.weights x = α := hpa
          rw [hpx', Finsupp.single_eq_same, sub_self, mul_zero, hqa0]
        · have hpx : p.weights x = (1 - (α : ℝ)) * q.weights x := by
            change (mix (Convexity.StdSimplex.single a) q α).weights x = (1 - (α : ℝ)) * q.weights x
            rw [stdSimplex_mix_apply, Convexity.StdSimplex.weights_single,
              Finsupp.single_eq_of_ne hx]
            ring
          have h1α : 1 - (α : ℝ) ≠ 0 := (sub_pos.mpr hα1).ne'
          change (1 / (1 - (α : ℝ))) *
            (p.weights x - (Finsupp.single a (α : ℝ)) x) = q.weights x
          rw [Finsupp.single_eq_of_ne hx, sub_zero, hpx]
          field_simp [h1α]
      obtain ⟨k, hk⟩ : ∃ k, p.weights.support.card = k + 1 :=
        ⟨p.weights.support.card - 1, by omega⟩
      rw [barycenterWithOrder, barycenterAux_irrel M _ (k + 1) p le_rfl hk.le, barycenterAux]
      split_ifs with hc
      · exact absurd hc hnot1
      · have hwt : (⟨p.weights (p.weights.support.min' p.support_weights_nonempty),
            ⟨p.weights_nonneg _, (apply_lt_one_of_two_le_card hcard2 _).le⟩⟩ : unitInterval) =
            α := by
          apply Subtype.ext
          change p.weights (p.weights.support.min' p.support_weights_nonempty) = (α : ℝ)
          rw [hmin, hpa]
        have hpeel' : peelPoint p (p.weights.support.min' p.support_weights_nonempty)
            (apply_lt_one_of_two_le_card hcard2 _) = q := by
          ext x
          change ((1 / (1 - p.weights (p.weights.support.min' p.support_weights_nonempty))) •
            (p.weights - Finsupp.single (p.weights.support.min' p.support_weights_nonempty)
              (p.weights (p.weights.support.min' p.support_weights_nonempty)))) x = q.weights x
          rw [hmin]
          exact congrArg (fun s : Convexity.StdSimplex ℝ M ↦ s.weights x) hpeel
        have hcard_q : (peelPoint p (p.weights.support.min' p.support_weights_nonempty)
            (apply_lt_one_of_two_le_card hcard2 _)).weights.support.card ≤ k := by
          rw [peelPoint_support,
            Finset.card_erase_of_mem (Finset.min'_mem _ p.support_weights_nonempty), hk]
          simp
        have hq_eq : barycenterAux M k
            (peelPoint p (p.weights.support.min' p.support_weights_nonempty)
              (apply_lt_one_of_two_le_card hcard2 _)) hcard_q = barycenterWithOrder M q := by
          rw [barycenterWithOrder, barycenterAux_irrel M k _ _ hcard_q le_rfl, hpeel']
        exact congr (congr (congrArg mix hmin) hq_eq) hwt

private theorem decomp_at_min (M : Type*) [MixtureSpace M] [LinearOrder M]
    (p : Convexity.StdSimplex ℝ M) (a₀ : M) (hle : ∀ b ∈ p.weights.support, a₀ ≤ b) :
    p = Convexity.StdSimplex.single a₀ ∨
      ∃ (q : Convexity.StdSimplex ℝ M) (α : unitInterval),
        α < 1 ∧ q.weights.support ⊆ p.weights.support.erase a₀ ∧
        (∀ b ∈ q.weights.support, a₀ < b) ∧
        p = mix (Convexity.StdSimplex.single a₀) q α ∧
        barycenterWithOrder M p = mix a₀ (barycenterWithOrder M q) α := by
  by_cases ha₀ : a₀ ∈ p.weights.support
  · by_cases hcard1 : p.weights.support.card ≤ 1
    · left
      apply eq_single_of_support_subset_singleton
      intro b hb
      rw [Finset.mem_singleton]
      by_contra hba
      have h2 : 2 ≤ p.weights.support.card := by
        have hsub : ({a₀, b} : Finset M) ⊆ p.weights.support := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        calc 2 = ({a₀, b} : Finset M).card := (Finset.card_pair (Ne.symm hba)).symm
          _ ≤ p.weights.support.card := Finset.card_le_card hsub
      omega
    · right
      have h2 : 2 ≤ p.weights.support.card := by omega
      have ha_lt : p.weights a₀ < 1 := apply_lt_one_of_two_le_card h2 a₀
      let q := peelPoint p a₀ ha_lt
      let α : unitInterval := ⟨p.weights a₀, ⟨p.weights_nonneg a₀, ha_lt.le⟩⟩
      have hsupp_q : q.weights.support = p.weights.support.erase a₀ := peelPoint_support p a₀ ha_lt
      have hlt_q : ∀ b ∈ q.weights.support, a₀ < b := by
        intro b hb
        rw [hsupp_q, Finset.mem_erase] at hb
        exact lt_of_le_of_ne (hle b hb.2) (Ne.symm hb.1)
      have hp_eq : p = mix (Convexity.StdSimplex.single a₀) q α :=
        eq_mix_single_peelPoint p a₀ ha_lt
      refine ⟨q, α, ha_lt, hsupp_q.le, hlt_q, hp_eq, ?_⟩
      rw [hp_eq, barycenterWithOrder_mix_single_lt M a₀ q hlt_q α]
  · right
    have hsub : p.weights.support ⊆ p.weights.support.erase a₀ :=
      fun b hb ↦ Finset.mem_erase.mpr ⟨fun hba ↦ ha₀ (hba ▸ hb), hb⟩
    have hlt_p : ∀ b ∈ p.weights.support, a₀ < b :=
      fun b hb ↦ lt_of_le_of_ne (hle b hb) (fun hab ↦ ha₀ (hab ▸ hb))
    refine ⟨p, 0, zero_lt_one, hsub, hlt_p, (mix_zero (Convexity.StdSimplex.single a₀) p).symm,
      (mix_zero a₀ (barycenterWithOrder M p)).symm⟩

private theorem barycenterWithOrder_mix_aux (M : Type*) [MixtureSpace M] [LinearOrder M] :
    ∀ (N : ℕ) (p₁ p₂ : Convexity.StdSimplex ℝ M) (γ : unitInterval),
      (p₁.weights.support ∪ p₂.weights.support).card ≤ N →
      barycenterWithOrder M (mix p₁ p₂ γ) =
        mix (barycenterWithOrder M p₁) (barycenterWithOrder M p₂) γ := by
  intro N
  induction N with
  | zero =>
    intro p₁ p₂ γ hN
    have hne : (p₁.weights.support ∪ p₂.weights.support).Nonempty :=
      p₁.support_weights_nonempty.mono Finset.subset_union_left
    have := hne.card_pos
    omega
  | succ n ih =>
    intro p₁ p₂ γ hN
    by_cases h0 : γ = 0
    · subst h0
      rw [mix_zero, mix_zero]
    · by_cases h1 : γ = 1
      · subst h1
        rw [mix_one, mix_one]
      · have hγ0 : (0 : ℝ) < γ := lt_of_le_of_ne γ.2.1 (fun h ↦ h0 (Subtype.ext h.symm))
        have hγ1 : (γ : ℝ) < 1 := lt_of_le_of_ne γ.2.2 (fun h ↦ h1 (Subtype.ext h))
        let U := p₁.weights.support ∪ p₂.weights.support
        have hUne : U.Nonempty := p₁.support_weights_nonempty.mono Finset.subset_union_left
        let a₀ := U.min' hUne
        have ha₀_mem : a₀ ∈ U := Finset.min'_mem U hUne
        have hle1 : ∀ b ∈ p₁.weights.support, a₀ ≤ b :=
          fun b hb ↦ Finset.min'_le U b (Finset.mem_union_left _ hb)
        have hle2 : ∀ b ∈ p₂.weights.support, a₀ ≤ b :=
          fun b hb ↦ Finset.min'_le U b (Finset.mem_union_right _ hb)
        rcases decomp_at_min M p₁ a₀ hle1 with
          hp₁_eq | ⟨q₁, α₁, hα₁, hsub₁, hlt₁, hp₁_eq, hb₁_eq⟩ <;>
        rcases decomp_at_min M p₂ a₀ hle2 with
          hp₂_eq | ⟨q₂, α₂, hα₂, hsub₂, hlt₂, hp₂_eq, hb₂_eq⟩
        · rw [hp₁_eq, hp₂_eq, mix_self, barycenterWithOrder_single, mix_self]
        · rw [hb₂_eq, hp₁_eq, hp₂_eq, barycenterWithOrder_single, mix_mix_right,
            barycenterWithOrder_mix_single_lt M a₀ q₂ hlt₂ _, mix_mix_right]
        · rw [hb₁_eq, hp₁_eq, hp₂_eq, barycenterWithOrder_single,
            mix_symm (mix (Convexity.StdSimplex.single a₀) q₁ α₁) _ γ,
            mix_mix_right, barycenterWithOrder_mix_single_lt M a₀ q₁ hlt₁ _,
            mix_symm (mix a₀ (barycenterWithOrder M q₁) α₁) a₀ γ, mix_mix_right]
        · obtain ⟨θ, η, hη_eq1, hθ_eq1, hmixP⟩ :=
            mix_left_common (Convexity.StdSimplex.single a₀) q₁ q₂ α₁ α₂ γ (Or.inl hα₁) hγ0 hγ1
          obtain ⟨θ', η', hη_eq', hθ_eq', hmixM'⟩ :=
            mix_left_common a₀ (barycenterWithOrder M q₁) (barycenterWithOrder M q₂)
              α₁ α₂ γ (Or.inl hα₁) hγ0 hγ1
          have hlt_mix : ∀ b ∈ (mix q₁ q₂ θ).weights.support, a₀ < b := by
            intro b hb
            have hbu := support_mix_subset θ hb
            rw [Finset.mem_union] at hbu
            rcases hbu with hb1 | hb2
            · exact hlt₁ b hb1
            · exact hlt₂ b hb2
          have hcard_q : (q₁.weights.support ∪ q₂.weights.support).card ≤ n := by
            have hsubU : q₁.weights.support ∪ q₂.weights.support ⊆ U.erase a₀ :=
              Finset.union_subset
                (hsub₁.trans (Finset.erase_subset_erase a₀ Finset.subset_union_left))
                (hsub₂.trans (Finset.erase_subset_erase a₀ Finset.subset_union_right))
            have hlt_card : (U.erase a₀).card < U.card := Finset.card_erase_lt_of_mem ha₀_mem
            have hle_card : (q₁.weights.support ∪ q₂.weights.support).card ≤ (U.erase a₀).card :=
              Finset.card_le_card hsubU
            have hU_card : U.card ≤ n + 1 := hN
            omega
          rw [hb₁_eq, hb₂_eq, hp₁_eq, hp₂_eq, hmixP,
            barycenterWithOrder_mix_single_lt M a₀ _ hlt_mix η, ih q₁ q₂ θ hcard_q, hmixM']
          have hη_eq : η = η' := Subtype.ext (hη_eq1.trans hη_eq'.symm)
          have hη_val : (η' : ℝ) = (η : ℝ) := congrArg Subtype.val hη_eq.symm
          have hθ_eq : θ = θ' := by
            apply Subtype.ext
            have h1η_pos : (0 : ℝ) < 1 - (η : ℝ) := by
              rw [hη_eq1]
              have hterm1 : (0 : ℝ) < (γ : ℝ) * (1 - (α₁ : ℝ)) := mul_pos hγ0 (sub_pos.mpr hα₁)
              have hterm2 : (0 : ℝ) ≤ (1 - (γ : ℝ)) * (1 - (α₂ : ℝ)) :=
                mul_nonneg (sub_nonneg.mpr hγ1.le) (sub_nonneg.mpr α₂.2.2)
              linarith
            rw [hη_val] at hθ_eq'
            exact mul_left_cancel₀ h1η_pos.ne' (hθ_eq1.trans hθ_eq'.symm)
          rw [hη_eq, hθ_eq]

private theorem barycenterWithOrder_map_linear (M W : Type*) [MixtureSpace M] [LinearOrder M]
    [AddCommGroup W] [Module ℝ W] (f : M → W)
    (hf : ∀ (x y : M) (α : unitInterval),
      f (mix x y α) = (α : ℝ) • f x + (1 - (α : ℝ)) • f y) :
    ∀ (n : ℕ) (p : Convexity.StdSimplex ℝ M), p.weights.support.card ≤ n →
      f (barycenterWithOrder M p) = p.weights.sum (fun x r ↦ r • f x) := by
  intro n
  induction n with
  | zero =>
    intro p hn
    have := p.support_weights_nonempty.card_pos
    omega
  | succ k ih =>
    intro p hn
    by_cases h1 : p.weights.support.card ≤ 1
    · have ha :
          p = Convexity.StdSimplex.single (p.weights.support.min' p.support_weights_nonempty) := by
        apply eq_single_of_support_subset_singleton
        intro b hb
        rw [Finset.mem_singleton]
        by_contra hba
        have h2 : 2 ≤ p.weights.support.card := by
          have hsub : ({p.weights.support.min' p.support_weights_nonempty, b} : Finset M) ⊆
              p.weights.support := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.min'_mem _ p.support_weights_nonempty
            · exact hb
          calc 2 = ({p.weights.support.min' p.support_weights_nonempty, b} : Finset M).card :=
                (Finset.card_pair (Ne.symm hba)).symm
            _ ≤ p.weights.support.card := Finset.card_le_card hsub
        omega
      have hbar_single :
          barycenterWithOrder M p = p.weights.support.min' p.support_weights_nonempty := by
        nth_rw 1 [ha]
        exact barycenterWithOrder_single M _
      have hsum_single : p.weights.sum (fun x r ↦ r • f x) =
          (Convexity.StdSimplex.single (R := ℝ)
            (p.weights.support.min' p.support_weights_nonempty)).weights.sum
              (fun x r ↦ r • f x) := by
        rw [← ha]
      rw [hbar_single, hsum_single, Convexity.StdSimplex.weights_single,
        Finsupp.sum_single_index (zero_smul ℝ (f _)), one_smul]
    · have h2 : 2 ≤ p.weights.support.card := by omega
      let a := p.weights.support.min' p.support_weights_nonempty
      have ha_lt : p.weights a < 1 := apply_lt_one_of_two_le_card h2 a
      let q := peelPoint p a ha_lt
      let α : unitInterval := ⟨p.weights a, ⟨p.weights_nonneg a, ha_lt.le⟩⟩
      have hq_card : q.weights.support.card ≤ k := by
        rw [peelPoint_support p a ha_lt,
          Finset.card_erase_of_mem (Finset.min'_mem _ p.support_weights_nonempty)]
        omega
      have hlt : ∀ b ∈ q.weights.support, a < b := by
        intro b hb
        rw [peelPoint_support p a ha_lt, Finset.mem_erase] at hb
        exact lt_of_le_of_ne (Finset.min'_le _ b hb.2) (Ne.symm hb.1)
      have hp_eq : p = mix (Convexity.StdSimplex.single a) q α := eq_mix_single_peelPoint p a ha_lt
      have hsum_mix : p.weights.sum (fun x r ↦ r • f x) =
          (mix (Convexity.StdSimplex.single a) q α).weights.sum (fun x r ↦ r • f x) := by
        rw [← hp_eq]
      nth_rw 1 [hp_eq]
      rw [barycenterWithOrder_mix_single_lt M a q hlt α, hf, ih q hq_card, hsum_mix,
        stdSimplex_mix_weights]
      rw [Finsupp.sum_add_index' (fun x ↦ zero_smul ℝ (f x)) (fun x r₁ r₂ ↦ add_smul r₁ r₂ (f x)),
        Finsupp.sum_smul_index' (fun x ↦ zero_smul ℝ (f x)),
        Finsupp.sum_smul_index' (fun x ↦ zero_smul ℝ (f x))]
      congr 1
      · rw [Convexity.StdSimplex.weights_single,
          Finsupp.sum_single_index (by simp only [smul_zero, zero_smul]), smul_eq_mul, mul_one]
      · simp only [smul_eq_mul, ← smul_smul]
        rw [Finsupp.smul_sum]

private theorem barycenterWithOrder_mem_mixtureSpan (M : Type*) [MixtureSpace M] [LinearOrder M] :
    ∀ (n : ℕ) (p : Convexity.StdSimplex ℝ M) {B : Set M} (hB : B.Nonempty),
      p.weights.support.card ≤ n → (p.weights.support : Set M) ⊆ B →
      barycenterWithOrder M p ∈ MixtureSubspace.mixtureSpan B hB := by
  intro n
  induction n with
  | zero =>
    intro p _ _ hn _
    have := p.support_weights_nonempty.card_pos
    omega
  | succ k ih =>
    intro p B hB hn hsub
    by_cases h1 : p.weights.support.card ≤ 1
    · have ha :
          p = Convexity.StdSimplex.single (p.weights.support.min' p.support_weights_nonempty) := by
        apply eq_single_of_support_subset_singleton
        intro b hb
        rw [Finset.mem_singleton]
        by_contra hba
        have h2 : 2 ≤ p.weights.support.card := by
          have hsub' : ({p.weights.support.min' p.support_weights_nonempty, b} : Finset M) ⊆
              p.weights.support := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.min'_mem _ p.support_weights_nonempty
            · exact hb
          calc 2 = ({p.weights.support.min' p.support_weights_nonempty, b} : Finset M).card :=
                (Finset.card_pair (Ne.symm hba)).symm
            _ ≤ p.weights.support.card := Finset.card_le_card hsub'
        omega
      rw [ha, barycenterWithOrder_single]
      exact MixtureSubspace.subset_mixtureSpan hB
        (hsub (Finset.min'_mem _ p.support_weights_nonempty))
    · have h2 : 2 ≤ p.weights.support.card := by omega
      let a := p.weights.support.min' p.support_weights_nonempty
      have ha_lt : p.weights a < 1 := apply_lt_one_of_two_le_card h2 a
      let q := peelPoint p a ha_lt
      let α : unitInterval := ⟨p.weights a, ⟨p.weights_nonneg a, ha_lt.le⟩⟩
      have hq_card : q.weights.support.card ≤ k := by
        rw [peelPoint_support p a ha_lt,
          Finset.card_erase_of_mem (Finset.min'_mem _ p.support_weights_nonempty)]
        omega
      have hlt : ∀ b ∈ q.weights.support, a < b := by
        intro b hb
        rw [peelPoint_support p a ha_lt, Finset.mem_erase] at hb
        exact lt_of_le_of_ne (Finset.min'_le _ b hb.2) (Ne.symm hb.1)
      have hp_eq : p = mix (Convexity.StdSimplex.single a) q α := eq_mix_single_peelPoint p a ha_lt
      rw [hp_eq, barycenterWithOrder_mix_single_lt M a q hlt α]
      have haB : a ∈ MixtureSubspace.mixtureSpan B hB :=
        MixtureSubspace.subset_mixtureSpan hB (hsub (Finset.min'_mem _ p.support_weights_nonempty))
      have hqB : (q.weights.support : Set M) ⊆ B := by
        intro b hb
        rw [Finset.mem_coe, peelPoint_support p a ha_lt] at hb
        exact hsub (Finset.erase_subset a p.weights.support hb)
      exact (MixtureSubspace.mixtureSpan B hB).mix_mem haB (ih q hB hq_card hqB) α

end OrderedBarycenter

section Barycenter

variable {M : Type*} [MixtureSpace M]

/-- Canonical barycenter map sending a finitely supported probability measure on `M` to its
iterated mixture in `M`. -/
noncomputable def barycenter (p : Convexity.StdSimplex ℝ M) : M :=
  let _ : LinearOrder M := WellOrderingRel.isWellOrder.linearOrder
  barycenterWithOrder M p

@[simp]
theorem barycenter_single (x : M) : barycenter (Convexity.StdSimplex.single x) = x := by
  let _ : LinearOrder M := WellOrderingRel.isWellOrder.linearOrder
  exact barycenterWithOrder_single M x

@[simp]
theorem barycenter_mix (p q : Convexity.StdSimplex ℝ M) (α : unitInterval) :
    barycenter (mix p q α) = mix (barycenter p) (barycenter q) α := by
  let _ : LinearOrder M := WellOrderingRel.isWellOrder.linearOrder
  exact barycenterWithOrder_mix_aux M _ p q α le_rfl

/-- Evaluation of an affine-mixing map `f : M → W` at `barycenter p`. -/
theorem map_barycenter_linear {W : Type*} [AddCommGroup W] [Module ℝ W]
    (f : M → W)
    (hf : ∀ (x y : M) (α : unitInterval),
      f (mix x y α) = (α : ℝ) • f x + (1 - (α : ℝ)) • f y)
    (p : Convexity.StdSimplex ℝ M) :
    f (barycenter p) = p.weights.sum (fun x r ↦ r • f x) := by
  let _ : LinearOrder M := WellOrderingRel.isWellOrder.linearOrder
  exact barycenterWithOrder_map_linear M W f hf _ p le_rfl

/-- Evaluation of a mixture homomorphism `f : MixtureHom M W` at `barycenter p`. -/
theorem map_barycenter {W : Type*} [AddCommGroup W] [Module ℝ W]
    [MixtureSpace W] [IsModuleMixtureSpace W]
    (f : MixtureHom M W) (p : Convexity.StdSimplex ℝ M) :
    f (barycenter p) = p.weights.sum (fun x r ↦ r • f x) :=
  map_barycenter_linear (⇑f) (fun x y α ↦ by rw [f.map_mix, module_mix_eq]) p

/-- In a module-compatible mixture space, `barycenter p` equals `p.weights.sum (fun x r ↦ r • x)`.
-/
theorem barycenter_eq_sum {V : Type*} [AddCommGroup V] [Module ℝ V]
    [MixtureSpace V] [IsModuleMixtureSpace V] (p : Convexity.StdSimplex ℝ V) :
    barycenter p = p.weights.sum (fun x r ↦ r • x) :=
  map_barycenter (MixtureHom.id V) p

/-- The barycenter of a simplex measure supported in `B` lies in `mixtureSpan B hB`. -/
theorem barycenter_mem_mixtureSpan {p : Convexity.StdSimplex ℝ M} {B : Set M} (hB : B.Nonempty)
    (hsub : (p.weights.support : Set M) ⊆ B) :
    barycenter p ∈ MixtureSubspace.mixtureSpan B hB := by
  let _ : LinearOrder M := WellOrderingRel.isWellOrder.linearOrder
  exact barycenterWithOrder_mem_mixtureSpan M _ p hB le_rfl hsub

/-- Every element of `mixtureSpan B hB` is the barycenter of a finitely supported probability
measure supported in `B`. -/
theorem exists_stdSimplex_of_mem_mixtureSpan {B : Set M} (hB : B.Nonempty) {z : M}
    (hz : z ∈ MixtureSubspace.mixtureSpan B hB) :
    ∃ p : Convexity.StdSimplex ℝ M, (p.weights.support : Set M) ⊆ B ∧ barycenter p = z := by
  classical
  let S : MixtureSubspace M :=
    { carrier := {w : M |
        ∃ p : Convexity.StdSimplex ℝ M, (p.weights.support : Set M) ⊆ B ∧ barycenter p = w}
      nonempty' :=
        let ⟨b, hb⟩ := hB
        ⟨b, Convexity.StdSimplex.single b, by
          intro x hx
          rw [Convexity.StdSimplex.weights_single] at hx
          rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hx)]
          exact hb, barycenter_single b⟩
      mix_mem' := by
        rintro u v ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, rfl⟩ α
        refine ⟨mix p₁ p₂ α, ?_, barycenter_mix p₁ p₂ α⟩
        intro x hx
        have hxu := support_mix_subset α hx
        rw [Finset.mem_union] at hxu
        rcases hxu with hx1 | hx2
        · exact hp₁ hx1
        · exact hp₂ hx2 }
  have hBS : B ⊆ S := by
    intro b hb
    refine ⟨Convexity.StdSimplex.single b, ?_, barycenter_single b⟩
    intro x hx
    rw [Convexity.StdSimplex.weights_single] at hx
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hx)]
    exact hb
  exact MixtureSubspace.mixtureSpan_le hB hBS hz

end Barycenter

end MixtureSpace

end Papers.arxiv_2102_06898
