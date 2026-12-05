module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sung Chan Choi, "Spatial Parrondo games and
   an interacting particle system", arXiv:2101.01778, https://arxiv.org/abs/2101.01778. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2101_01778.Defs
public import «Papers».arxiv_2101_01778.GeneratorIntertwining
public import PaperLib.Analysis.Semigroups.Feller

import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Cylinder-Function Core and Pre-Generator $\Omega_{C'}$ for Spatial Parrondo Game $C'$

This module defines the cylinder-function core $D_0 \subset C(\Sigma, \mathbb{R})$, establishes
its density by Stone--Weierstrass, defines the infinite-volume pre-generator $\Omega_{C'}$ on
$D_0$, and proves the positive maximum principle and dissipativity.

## Main declarations

- `Papers.arxiv_2101_01778.cylinderSet`, `Papers.arxiv_2101_01778.cylinderSubalgebra`,
  `Papers.arxiv_2101_01778.cylinderSubmodule`,
  `Papers.arxiv_2101_01778.dense_cylinderSubmodule`: dense cylinder-function core $D_0$.
- `Papers.arxiv_2101_01778.infGenCPrime_continuous`,
  `Papers.arxiv_2101_01778.hasCylinderSupport_infGenCPrime`,
  `Papers.arxiv_2101_01778.infGenCPrime_eq_of_ge`: continuity, support propagation, and
  truncation-radius stabilization for `infGenCPrime`.
- `Papers.arxiv_2101_01778.preGenerator`, `Papers.arxiv_2101_01778.preGenerator_domain`,
  `Papers.arxiv_2101_01778.preGenerator_apply_eq_of_le`,
  `Papers.arxiv_2101_01778.preGenerator_apply_of_hasCylinderSupport`: pre-generator
  $\Omega_{C'}$ on $D_0$.
- `Papers.arxiv_2101_01778.rateAPrimeInf_mem_Icc`,
  `Papers.arxiv_2101_01778.rateBInf_mem_Icc`,
  `Papers.arxiv_2101_01778.satisfiesPositiveMaxPrinciple_preGenerator`,
  `Papers.arxiv_2101_01778.isDissipative_preGenerator`: rate bounds, positive maximum
  principle, and dissipativity.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2101.01778`), Section 3
(``, lines 298--313 and 355--399).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_01778

open ProbabilityTheory
open scoped Topology

noncomputable section

/-! ### Cylinder-function core $D_0 \subset C(\mathbb{Z} \to \mathrm{Bool}, \mathbb{R})$ -/

section CylinderCore

/-- The set of continuous observables on $\mathbb{Z} \to \mathrm{Bool}$ depending only on
finitely many coordinates $[-K, K]$. -/
def cylinderSet : Set C(ℤ → Bool, ℝ) :=
  {f | ∃ K : ℕ, HasCylinderSupport (Finset.Icc (-(K : ℤ)) (K : ℤ)) f}

/-- Definitional characterization of `cylinderSet`. -/
@[simp]
theorem mem_cylinderSet_iff {f : C(ℤ → Bool, ℝ)} :
    f ∈ cylinderSet ↔ ∃ K : ℕ, HasCylinderSupport (Finset.Icc (-(K : ℤ)) (K : ℤ)) f :=
  Iff.rfl

private theorem icc_symm_subset {K L : ℕ} (hKL : K ≤ L) :
    Finset.Icc (-(K : ℤ)) (K : ℤ) ⊆ Finset.Icc (-(L : ℤ)) (L : ℤ) :=
  Finset.Icc_subset_Icc (by omega) (by omega)

/-- The subalgebra $D_0$ of cylinder functions in
$C(\mathbb{Z} \to \mathrm{Bool}, \mathbb{R})$. -/
def cylinderSubalgebra : Subalgebra ℝ C(ℤ → Bool, ℝ) where
  carrier := cylinderSet
  one_mem' := ⟨0, hasCylinderSupport_const _ 1⟩
  mul_mem' := by
    rintro f g ⟨K₁, h₁⟩ ⟨K₂, h₂⟩
    exact ⟨max K₁ K₂, (h₁.mono (icc_symm_subset (le_max_left K₁ K₂))).mul
      (h₂.mono (icc_symm_subset (le_max_right K₁ K₂)))⟩
  zero_mem' := ⟨0, hasCylinderSupport_const _ 0⟩
  add_mem' := by
    rintro f g ⟨K₁, h₁⟩ ⟨K₂, h₂⟩
    exact ⟨max K₁ K₂, (h₁.mono (icc_symm_subset (le_max_left K₁ K₂))).add
      (h₂.mono (icc_symm_subset (le_max_right K₁ K₂)))⟩
  algebraMap_mem' _ := ⟨0, fun _ _ _ ↦ rfl⟩

/-- Membership in `cylinderSubalgebra`. -/
@[simp]
theorem mem_cylinderSubalgebra_iff {f : C(ℤ → Bool, ℝ)} :
    f ∈ cylinderSubalgebra ↔ f ∈ cylinderSet :=
  Iff.rfl

/-- The submodule $D_0 \subseteq C(\mathbb{Z} \to \mathrm{Bool}, \mathbb{R})$ of cylinder
functions. -/
def cylinderSubmodule : Submodule ℝ C(ℤ → Bool, ℝ) :=
  cylinderSubalgebra.toSubmodule

/-- Membership in `cylinderSubmodule`. -/
@[simp]
theorem mem_cylinderSubmodule_iff {f : C(ℤ → Bool, ℝ)} :
    f ∈ cylinderSubmodule ↔ f ∈ cylinderSet :=
  Iff.rfl

/-- The cylinder-function core $D_0$ is dense in $C(\mathbb{Z} \to \mathrm{Bool}, \mathbb{R})$
by the Stone--Weierstrass theorem. -/
theorem dense_cylinderSubmodule : Dense (cylinderSubmodule : Set C(ℤ → Bool, ℝ)) := by
  have hsep : cylinderSubalgebra.SeparatesPoints := by
    intro η₁ η₂ hη
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hη
    let ind : Bool → ℝ := fun b ↦ if b then 1 else 0
    let eₖ : C(ℤ → Bool, ℝ) :=
      ⟨fun η ↦ ind (η k),
        (continuous_of_discreteTopology (f := ind)).comp (continuous_apply k)⟩
    refine ⟨eₖ, ⟨eₖ, ⟨k.natAbs, fun ζ₁ ζ₂ hζ ↦ ?_⟩, rfl⟩, ?_⟩
    · have hkmem : k ∈ Finset.Icc (-(k.natAbs : ℤ)) (k.natAbs : ℤ) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      simp only [eₖ, ContinuousMap.coe_mk, hζ k hkmem]
    · dsimp only [eₖ, ContinuousMap.coe_mk, ind]
      cases h1 : η₁ k <;> cases h2 : η₂ k <;> simp_all
  have htop := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    cylinderSubalgebra hsep
  rw [dense_iff_closure_eq]
  change closure (cylinderSubalgebra : Set C(ℤ → Bool, ℝ)) = Set.univ
  rw [← Subalgebra.topologicalClosure_coe]
  exact congrArg SetLike.coe htop

private lemma continuous_sum {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {g : ι → α → ℝ} (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous fun a ↦ ∑ i ∈ s, g i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s his ih =>
    have hfun : (fun a ↦ ∑ j ∈ insert i s, g j a) = fun a ↦ g i a + ∑ j ∈ s, g j a := by
      ext a; exact Finset.sum_insert his
    rw [hfun]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private theorem continuous_flipAt_inf (x : ℤ) :
    Continuous (flipAt x : (ℤ → Bool) → (ℤ → Bool)) := by
  refine continuous_pi fun y ↦ ?_
  by_cases hyx : y = x
  · subst hyx
    have hfun : (fun η : ℤ → Bool ↦ flipAt y η y) = (fun b : Bool ↦ !b) ∘ (fun η ↦ η y) :=
      funext fun η ↦ flipAt_self y η
    rw [hfun]
    exact continuous_of_discreteTopology.comp (continuous_apply y)
  · have hfun : (fun η : ℤ → Bool ↦ flipAt x η y) = fun η ↦ η y :=
      funext fun η ↦ flipAt_of_ne η hyx
    rw [hfun]
    exact continuous_apply y

private theorem continuous_swapCoord_succ_inf (x : ℤ) :
    Continuous (swapCoord x (x + 1) : (ℤ → Bool) → (ℤ → Bool)) := by
  refine continuous_pi fun y ↦ ?_
  by_cases hy1 : y = x
  · subst hy1
    have hfun : (fun η : ℤ → Bool ↦ swapCoord y (y + 1) η y) = fun η ↦ η (y + 1) :=
      funext fun η ↦ swapCoord_left y (y + 1) η
    rw [hfun]
    exact continuous_apply (y + 1)
  · by_cases hy2 : y = x + 1
    · subst hy2
      have hfun : (fun η : ℤ → Bool ↦ swapCoord x (x + 1) η (x + 1)) = fun η ↦ η x :=
        funext fun η ↦ swapCoord_right x (x + 1) η
      rw [hfun]
      exact continuous_apply x
    · have hfun : (fun η : ℤ → Bool ↦ swapCoord x (x + 1) η y) = fun η ↦ η y :=
        funext fun η ↦ swapCoord_of_ne η hy1 hy2
      rw [hfun]
      exact continuous_apply y

private theorem continuous_rateAPrimeInf (x : ℤ) : Continuous (rateAPrimeInf x) := by
  let g : Bool × Bool × Bool → ℝ := fun t ↦
    ((if t.2.1 = t.2.2 then (1 : ℝ) else 0) + (if t.2.1 = t.1 then 1 else 0)) / 2
  have hcomp : rateAPrimeInf x = g ∘ fun η : ℤ → Bool ↦ (η (x - 1), η x, η (x + 1)) := by
    ext η; simp [g, rateAPrimeInf_apply]
  rw [hcomp]
  exact continuous_of_discreteTopology.comp
    ((continuous_apply (x - 1)).prodMk
      ((continuous_apply x).prodMk (continuous_apply (x + 1))))

private theorem continuous_rateBInf (p : Fin 4 → ℝ) (x : ℤ) : Continuous (rateBInf p x) := by
  let g : Bool × Bool × Bool → ℝ := fun t ↦
    let m : Fin 4 := ⟨2 * (if t.1 then 1 else 0) + (if t.2.2 then 1 else 0),
      by split_ifs <;> omega⟩
    if t.2.1 then 1 - p m else p m
  have hcomp : rateBInf p x = g ∘ fun η : ℤ → Bool ↦ (η (x - 1), η x, η (x + 1)) := by
    ext η; simp [g, rateBInf_apply, neighborCodeInf_apply]
  rw [hcomp]
  exact continuous_of_discreteTopology.comp
    ((continuous_apply (x - 1)).prodMk
      ((continuous_apply x).prodMk (continuous_apply (x + 1))))

/-- Continuity of the finite-box generator `infGenCPrime p γ M f` whenever `f` is continuous. -/
theorem infGenCPrime_continuous (p : Fin 4 → ℝ) (γ : ℝ) (M : ℕ) (f : C(ℤ → Bool, ℝ)) :
    Continuous (infGenCPrime p γ M f) := by
  have hcont : infGenCPrime p γ M f = fun η ↦
      γ * (∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          rateAPrimeInf x η * (f (flipAt x η) - f η) +
        (1 / 2 : ℝ) * ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          (f (swapCoord x (x + 1) η) - f η)) +
      (1 - γ) * ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        rateBInf p x η * (f (flipAt x η) - f η) := by
    ext η; simp only [infGenCPrime_apply, infGenAPrime_apply, infGenB_apply]
  rw [hcont]
  refine Continuous.add (continuous_const.mul (Continuous.add (continuous_sum _ fun x _ ↦
    (continuous_rateAPrimeInf x).mul ((f.continuous.comp (continuous_flipAt_inf x)).sub
      f.continuous)) (continuous_const.mul (continuous_sum _ fun x _ ↦
    (f.continuous.comp (continuous_swapCoord_succ_inf x)).sub f.continuous))))
    (continuous_const.mul (continuous_sum _ fun x _ ↦
      (continuous_rateBInf p x).mul ((f.continuous.comp (continuous_flipAt_inf x)).sub
        f.continuous)))

/-- If $f$ has cylinder support in $[-K, K]$, then `infGenCPrime p γ M f` has cylinder support in
$[-(K + 2), K + 2]$ for every truncation radius $M$. -/
theorem hasCylinderSupport_infGenCPrime (p : Fin 4 → ℝ) (γ : ℝ) {K : ℕ} (M : ℕ)
    {f : (ℤ → Bool) → ℝ} (hf : HasCylinderSupport (Finset.Icc (-(K : ℤ)) (K : ℤ)) f) :
    HasCylinderSupport (Finset.Icc (-((K + 2 : ℕ) : ℤ)) ((K + 2 : ℕ) : ℤ))
      (infGenCPrime p γ M f) := by
  intro η₁ η₂ hη
  have hηK : ∀ y ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), η₁ y = η₂ y := fun y hy ↦
    hη y (icc_symm_subset (by omega) hy)
  have hf_eq : f η₁ = f η₂ := hf hηK
  have hflip : ∀ x ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f (flipAt x η₁) = f (flipAt x η₂) := by
    intro x _
    refine hf fun y hy ↦ ?_
    by_cases hyx : y = x
    · subst hyx; simp [flipAt_self, hηK y hy]
    · simp [flipAt_of_ne _ hyx, hηK y hy]
  have hmem3 : ∀ {x : ℤ}, -(K : ℤ) - 1 ≤ x → x ≤ (K : ℤ) →
      x ∈ Finset.Icc (-((K + 2 : ℕ) : ℤ)) ((K + 2 : ℕ) : ℤ) ∧
      x + 1 ∈ Finset.Icc (-((K + 2 : ℕ) : ℤ)) ((K + 2 : ℕ) : ℤ) := fun hx1 hx2 ↦
    ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hA : infGenAPrime M f η₁ = infGenAPrime M f η₂ := by
    simp only [infGenAPrime_apply]
    congr 1
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : -(K : ℤ) ≤ x ∧ x ≤ (K : ℤ)
      · have hxm1 : x - 1 ∈ Finset.Icc (-((K + 2 : ℕ) : ℤ)) ((K + 2 : ℕ) : ℤ) :=
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        obtain ⟨hx0, hxp1⟩ := hmem3 (by omega) hx.2
        have hr : rateAPrimeInf x η₁ = rateAPrimeInf x η₂ := by
          simp only [rateAPrimeInf_apply, hη _ hx0, hη _ hxp1, hη _ hxm1]
        rw [hr, hflip x (Finset.mem_Icc.mpr hx), hf_eq]
      · have hxout : x < -(K : ℤ) ∨ (K : ℤ) < x := by omega
        rw [flipAt_eq_of_notMem hf hxout η₁, flipAt_eq_of_notMem hf hxout η₂,
          sub_self, sub_self, mul_zero, mul_zero]
    · congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : -((K : ℤ) + 1) ≤ x ∧ x ≤ (K : ℤ)
      · obtain ⟨hx0, hxp1⟩ := hmem3 (by omega) hx.2
        have hsw : f (swapCoord x (x + 1) η₁) = f (swapCoord x (x + 1) η₂) := by
          refine hf fun y hy ↦ ?_
          by_cases hy1 : y = x
          · subst hy1; simp [swapCoord_left, hη _ hxp1]
          · by_cases hy2 : y = x + 1
            · subst hy2; simp [swapCoord_right, hη _ hx0]
            · simp [swapCoord_of_ne _ hy1 hy2, hηK y hy]
        rw [hsw, hf_eq]
      · have hxout : x < -((K : ℤ) + 1) ∨ (K : ℤ) < x := by omega
        rw [swapCoord_succ_eq_of_notMem hf hxout η₁,
          swapCoord_succ_eq_of_notMem hf hxout η₂, sub_self, sub_self]
  have hB : infGenB p M f η₁ = infGenB p M f η₂ := by
    simp only [infGenB_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : -(K : ℤ) ≤ x ∧ x ≤ (K : ℤ)
    · have hxm1 : x - 1 ∈ Finset.Icc (-((K + 2 : ℕ) : ℤ)) ((K + 2 : ℕ) : ℤ) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      obtain ⟨hx0, hxp1⟩ := hmem3 (by omega) hx.2
      have hr : rateBInf p x η₁ = rateBInf p x η₂ := by
        simp only [rateBInf_apply, neighborCodeInf_apply, hη _ hx0, hη _ hxm1, hη _ hxp1]
      rw [hr, hflip x (Finset.mem_Icc.mpr hx), hf_eq]
    · have hxout : x < -(K : ℤ) ∨ (K : ℤ) < x := by omega
      rw [flipAt_eq_of_notMem hf hxout η₁, flipAt_eq_of_notMem hf hxout η₂,
        sub_self, sub_self, mul_zero, mul_zero]
  simp only [infGenCPrime_apply, hA, hB]

/-- Stabilization of `infGenCPrime p γ M f` for $M \ge K + 1$ when $f$ has cylinder support in
$[-K, K]$. -/
theorem infGenCPrime_eq_of_ge (p : Fin 4 → ℝ) (γ : ℝ) {K M : ℕ} (hKM : K + 1 ≤ M)
    {f : (ℤ → Bool) → ℝ} (hf : HasCylinderSupport (Finset.Icc (-(K : ℤ)) (K : ℤ)) f) :
    infGenCPrime p γ M f = infGenCPrime p γ (K + 1) f := by
  have hsub : Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ) ⊆
      Finset.Icc (-(M : ℤ)) (M : ℤ) := icc_symm_subset hKM
  have hflip0 : ∀ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      x ∉ Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ) →
        ∀ η, f (flipAt x η) - f η = 0 := fun x _ hx η ↦ by
    rw [Finset.mem_Icc] at hx
    rw [flipAt_eq_of_notMem hf (by omega) η, sub_self]
  have hswap0 : ∀ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      x ∉ Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ) →
        ∀ η, f (swapCoord x (x + 1) η) - f η = 0 := fun x _ hx η ↦ by
    rw [Finset.mem_Icc] at hx
    rw [swapCoord_succ_eq_of_notMem hf (by omega) η, sub_self]
  ext η
  simp only [infGenCPrime_apply, infGenAPrime_apply, infGenB_apply]
  rw [(Finset.sum_subset hsub fun x hx hn ↦ by rw [hflip0 x hx hn η, mul_zero]).symm,
    (Finset.sum_subset hsub fun x hx hn ↦ hswap0 x hx hn η).symm,
    (Finset.sum_subset hsub fun x hx hn ↦ by rw [hflip0 x hx hn η, mul_zero]).symm]

private theorem infGenCPrime_add (p : Fin 4 → ℝ) (γ : ℝ) (M : ℕ) (f g : (ℤ → Bool) → ℝ)
    (η : ℤ → Bool) :
    infGenCPrime p γ M (fun ω ↦ f ω + g ω) η =
      infGenCPrime p γ M f η + infGenCPrime p γ M g η := by
  simp only [infGenCPrime_apply, infGenAPrime_apply, infGenB_apply]
  have h1 : ∀ (c : ℤ → ℝ),
      ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        c x * ((f (flipAt x η) + g (flipAt x η)) - (f η + g η)) =
      ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), c x * (f (flipAt x η) - f η) +
      ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), c x * (g (flipAt x η) - g η) := fun _ ↦ by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 :
      ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ((f (swapCoord x (x + 1) η) + g (swapCoord x (x + 1) η)) - (f η + g η)) =
      ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (f (swapCoord x (x + 1) η) - f η) +
      ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (g (swapCoord x (x + 1) η) - g η) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2, h1]; ring

private theorem infGenCPrime_smul (p : Fin 4 → ℝ) (γ : ℝ) (M : ℕ) (r : ℝ) (f : (ℤ → Bool) → ℝ)
    (η : ℤ → Bool) :
    infGenCPrime p γ M (fun ω ↦ r * f ω) η = r * infGenCPrime p γ M f η := by
  simp only [infGenCPrime_apply, infGenAPrime_apply, infGenB_apply]
  have h1 : ∀ (c : ℤ → ℝ),
      ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), c x * (r * f (flipAt x η) - r * f η) =
      r * ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), c x * (f (flipAt x η) - f η) := fun _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 :
      ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (r * f (swapCoord x (x + 1) η) - r * f η) =
      r * ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (f (swapCoord x (x + 1) η) - f η) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2, h1]; ring

/-- The infinite-volume pre-generator $\Omega_{C'}$ on the cylinder-function core
`cylinderSubmodule`. -/
def preGenerator (p : Fin 4 → ℝ) (γ : ℝ) : C(ℤ → Bool, ℝ) →ₗ.[ℝ] C(ℤ → Bool, ℝ) where
  domain := cylinderSubmodule
  toFun :=
    { toFun := fun f ↦
        let K := Classical.choose (mem_cylinderSubmodule_iff.mp f.2)
        ⟨infGenCPrime p γ (K + 1) (f : C(ℤ → Bool, ℝ)),
          infGenCPrime_continuous p γ (K + 1) (f : C(ℤ → Bool, ℝ))⟩
      map_add' := fun f g ↦ by
        ext η
        dsimp only [ContinuousMap.coe_add, Pi.add_apply, ContinuousMap.coe_mk]
        let Kf := Classical.choose (mem_cylinderSubmodule_iff.mp f.2)
        let Kg := Classical.choose (mem_cylinderSubmodule_iff.mp g.2)
        let Kfg := Classical.choose (mem_cylinderSubmodule_iff.mp (f + g).2)
        let M := max Kf (max Kg Kfg) + 1
        have h1 := congrFun (infGenCPrime_eq_of_ge p γ (K := Kfg) (M := M) (by omega)
          (Classical.choose_spec (mem_cylinderSubmodule_iff.mp (f + g).2))).symm η
        have h2 := congrFun (infGenCPrime_eq_of_ge p γ (K := Kf) (M := M) (by omega)
          (Classical.choose_spec (mem_cylinderSubmodule_iff.mp f.2))).symm η
        have h3 := congrFun (infGenCPrime_eq_of_ge p γ (K := Kg) (M := M) (by omega)
          (Classical.choose_spec (mem_cylinderSubmodule_iff.mp g.2))).symm η
        have hsum : infGenCPrime p γ M ((f + g : cylinderSubmodule) : C(ℤ → Bool, ℝ)) η =
            infGenCPrime p γ M (f : C(ℤ → Bool, ℝ)) η +
            infGenCPrime p γ M (g : C(ℤ → Bool, ℝ)) η :=
          infGenCPrime_add p γ M (f : C(ℤ → Bool, ℝ)) (g : C(ℤ → Bool, ℝ)) η
        linarith
      map_smul' := fun r f ↦ by
        ext η
        dsimp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, ContinuousMap.coe_mk,
          RingHom.id_apply]
        let Kf := Classical.choose (mem_cylinderSubmodule_iff.mp f.2)
        let Krf := Classical.choose (mem_cylinderSubmodule_iff.mp (r • f).2)
        let M := max Kf Krf + 1
        have h1 := congrFun (infGenCPrime_eq_of_ge p γ (K := Krf) (M := M) (by omega)
          (Classical.choose_spec (mem_cylinderSubmodule_iff.mp (r • f).2))).symm η
        have h2 := congrFun (infGenCPrime_eq_of_ge p γ (K := Kf) (M := M) (by omega)
          (Classical.choose_spec (mem_cylinderSubmodule_iff.mp f.2))).symm η
        have hsm : infGenCPrime p γ M ((r • f : cylinderSubmodule) : C(ℤ → Bool, ℝ)) η =
            r * infGenCPrime p γ M (f : C(ℤ → Bool, ℝ)) η :=
          infGenCPrime_smul p γ M r (f : C(ℤ → Bool, ℝ)) η
        rw [h1, hsm, h2] }

/-- Domain of `preGenerator p γ` equals `cylinderSubmodule`. -/
@[simp]
theorem preGenerator_domain (p : Fin 4 → ℝ) (γ : ℝ) :
    (preGenerator p γ).domain = cylinderSubmodule := by
  rfl

/-- Evaluation of `preGenerator p γ` on any cylinder function supported in $[-K, K]$ using any
truncation radius $M \ge K + 1$. -/
theorem preGenerator_apply_eq_of_le (p : Fin 4 → ℝ) (γ : ℝ)
    (f : (preGenerator p γ).domain) {K M : ℕ} (hKM : K + 1 ≤ M)
    (hf : HasCylinderSupport (Finset.Icc (-(K : ℤ)) (K : ℤ)) (f : C(ℤ → Bool, ℝ)))
    (η : ℤ → Bool) :
    preGenerator p γ f η = infGenCPrime p γ M (f : C(ℤ → Bool, ℝ)) η := by
  let K₀ := Classical.choose (mem_cylinderSubmodule_iff.mp f.2)
  have hf₀ := Classical.choose_spec (mem_cylinderSubmodule_iff.mp f.2)
  let N := max K₀ M + 1
  have h1 := congrFun (infGenCPrime_eq_of_ge p γ (K := K₀) (M := N) (by omega) hf₀).symm η
  have h2 := congrFun (infGenCPrime_eq_of_ge p γ (K := K) (M := N) (by omega) hf) η
  have h3 := congrFun (infGenCPrime_eq_of_ge p γ (K := K) (M := M) hKM hf) η
  change infGenCPrime p γ (K₀ + 1) (f : C(ℤ → Bool, ℝ)) η = _
  linarith

/-- Evaluation of `preGenerator p γ` on a cylinder function supported in $[-K, K]$. -/
theorem preGenerator_apply_of_hasCylinderSupport (p : Fin 4 → ℝ) (γ : ℝ)
    (f : (preGenerator p γ).domain) {K : ℕ}
    (hf : HasCylinderSupport (Finset.Icc (-(K : ℤ)) (K : ℤ)) (f : C(ℤ → Bool, ℝ)))
    (η : ℤ → Bool) :
    preGenerator p γ f η = infGenCPrime p γ (K + 1) (f : C(ℤ → Bool, ℝ)) η :=
  preGenerator_apply_eq_of_le p γ f le_rfl hf η

end CylinderCore

/-! ### Positive maximum principle and dissipativity -/

section PositiveMaxPrincipleAndDissipativity

/-- The infinite-volume game-$A'$ spin-flip rate lies in $[0, 1]$. -/
theorem rateAPrimeInf_mem_Icc (x : ℤ) (η : ℤ → Bool) :
    rateAPrimeInf x η ∈ Set.Icc (0 : ℝ) 1 := by
  rw [rateAPrimeInf_apply, Set.mem_Icc]; constructor <;> split_ifs <;> norm_num

/-- The infinite-volume game-$B$ spin-flip rate lies in $[0, 1]$ whenever $p_m \in [0, 1]$
for all $m$. -/
theorem rateBInf_mem_Icc {p : Fin 4 → ℝ} (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1)
    (x : ℤ) (η : ℤ → Bool) : rateBInf p x η ∈ Set.Icc (0 : ℝ) 1 := by
  rw [rateBInf_apply, Set.mem_Icc]
  have hm := hp (neighborCodeInf x η)
  split_ifs <;> constructor <;> linarith [hm.1, hm.2]

/-- `preGenerator p γ` satisfies the positive maximum principle whenever $p_m \in [0, 1]$ and
$\gamma \in [0, 1]$. -/
theorem satisfiesPositiveMaxPrinciple_preGenerator {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    Semigroups.SatisfiesPositiveMaxPrinciple (preGenerator p γ) := by
  intro f η₀ _ hmax
  obtain ⟨K, hf⟩ := mem_cylinderSubmodule_iff.mp f.2
  rw [preGenerator_apply_of_hasCylinderSupport p γ f hf η₀,
    infGenCPrime_apply, infGenAPrime_apply, infGenB_apply]
  have hA1 : ∑ x ∈ Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ),
      rateAPrimeInf x η₀ *
        ((f : C(ℤ → Bool, ℝ)) (flipAt x η₀) - (f : C(ℤ → Bool, ℝ)) η₀) ≤ 0 :=
    Finset.sum_nonpos fun x _ ↦ mul_nonpos_of_nonneg_of_nonpos
      (rateAPrimeInf_mem_Icc x η₀).1 (sub_nonpos.mpr (hmax _))
  have hA2 : ∑ x ∈ Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ),
      ((f : C(ℤ → Bool, ℝ)) (swapCoord x (x + 1) η₀) - (f : C(ℤ → Bool, ℝ)) η₀) ≤ 0 :=
    Finset.sum_nonpos fun x _ ↦ sub_nonpos.mpr (hmax _)
  have hB : ∑ x ∈ Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ),
      rateBInf p x η₀ *
        ((f : C(ℤ → Bool, ℝ)) (flipAt x η₀) - (f : C(ℤ → Bool, ℝ)) η₀) ≤ 0 :=
    Finset.sum_nonpos fun x _ ↦ mul_nonpos_of_nonneg_of_nonpos
      (rateBInf_mem_Icc hp x η₀).1 (sub_nonpos.mpr (hmax _))
  exact add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos hγ0
      (add_nonpos hA1 (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hA2)))
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hγ1) hB)

/-- `preGenerator p γ` is dissipative whenever $p_m \in [0, 1]$ and $\gamma \in [0, 1]$. -/
theorem isDissipative_preGenerator {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    TauCeti.Semigroups.IsDissipative (preGenerator p γ) :=
  (satisfiesPositiveMaxPrinciple_preGenerator hp hγ0 hγ1).isDissipative

end PositiveMaxPrincipleAndDissipativity

end

end Papers.arxiv_2101_01778
