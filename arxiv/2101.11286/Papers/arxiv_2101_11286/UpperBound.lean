module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Lu, "A Note on the Representation
   Power of GHHs", arXiv:2101.11286 (v1), https://arxiv.org/abs/2101.11286. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_11286.Defs

import PaperLib.Optimization.Convex.PolyhedralErrorBound
import PaperLib.Topology.PL.Lipschitz
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Universal Representation Power of $n$-Order Hinging Hyperplanes ($n$-HH)

This module proves that for any positive integer $n$ and any continuous piecewise linear (CPWL)
function $f : \mathbb{R}^n \to \mathbb{R}$, there exists an $n$-order hinging hyperplane ($n$-HH)
model that exactly represents $f$ (cited from Wang and Sun (2005), Theorem 1, stated as
Theorem 1.3 in Section 1.2 of `arXiv:2101.11286v1`).

The proof combines three self-contained ingredients:
1. **Distributive lattice inclusion-exclusion on $(\mathbb{R}, \max, \min)$**: every finite infimum
   is an alternating sum of finite suprema over nonempty subsets, and dually every finite supremum
   is an alternating sum of finite infima.
2. **Radon linear-dependence reduction in $\mathbb{R}^n \times \mathbb{R}$**: any finite maximum of
   $m \ge n + 2$ affine functionals on $\mathbb{R}^n$ admits a nontrivial affine dependence
   $\sum_i \alpha_i w_i = 0$, $\sum_i \alpha_i = 0$ with $\sum_i \alpha_i b_i \ge 0$, which forces
   $\max_{i \in I_+} \ell_i(x) \ge \min_{j \in I_-} \ell_j(x)$ for all $x \in \mathbb{R}^n$ and
   reduces the $m$-term maximum via inclusion-exclusion to an integer linear combination of maxima
   of strictly fewer than $m$ affine functionals (hence, by induction, to a linear combination of
   $n$-order hinges of size $n + 1$).
3. **Hoffman–Lipschitz max-min representation of CPWL functions**: by global Lipschitz continuity of
   piecewise-affine functions (`TauCeti.lipschitzOnWith_sup_of_isConvexPolyhedron_cover`) and
   Hoffman's linear inequality error bound (`TauCeti.exists_hoffman_bound`), every CPWL function on
   $\mathbb{R}^n$ coincides with a finite maximum of finite minima of affine functionals.

## Main declarations

* `Papers.«arxiv-2101.11286».isOrderHH_finset_sup'_affine`: every finite pointwise supremum of
  affine functions on `EuclideanSpace ℝ (Fin n)` is representable by an $n$-HH model.
* `Papers.«arxiv-2101.11286».isOrderHH_finset_inf'_affine`: every finite pointwise infimum of
  affine functions on `EuclideanSpace ℝ (Fin n)` is representable by an $n$-HH model.
* `Papers.«arxiv-2101.11286».isOrderHH_finset_sup'_inf'_affine`: every finite maximum of finite
  minima of affine functions on `EuclideanSpace ℝ (Fin n)` is representable by an $n$-HH model.
* `Papers.«arxiv-2101.11286».IsCPWL.exists_max_min_affine`: every CPWL function on
  `EuclideanSpace ℝ (Fin n)` equals a finite maximum of finite minima of affine functions.
* `Papers.«arxiv-2101.11286».IsCPWL.isOrderHH`,
  `Papers.«arxiv-2101.11286».exists_orderHH_eq_of_isCPWL`,
  `Papers.«arxiv-2101.11286».isOrderHH_self_iff_isCPWL`: universal representation of CPWL functions
  on $\mathbb{R}^n$ by $n$-order hinging hyperplane ($n$-HH) models (Theorem 1.3).

## Source correspondence

* `main.tex` (`arXiv:2101.11286v1`):
  * Theorem 1.3 (`main.tex:108-110`, Theorem 1 in Wang and Sun (2005)) —
    `IsCPWL.isOrderHH`, `exists_orderHH_eq_of_isCPWL`, `isOrderHH_self_iff_isCPWL`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_11286

open Filter Function Metric Set Topology TauCeti
open scoped BigOperators RealInnerProductSpace

/-! ### Part 1: Min-Max Inclusion-Exclusion on Finite Sets -/

section MinMaxInclusionExclusion

/-- Totalized finite supremum of `a : ι → ℝ` over `J : Finset ι`, returning `J.sup' hJ a` when `J`
is nonempty and `0` when `J = ∅`. -/
private noncomputable def finsetSupOrZero {ι : Type*} (J : Finset ι) (a : ι → ℝ) : ℝ :=
  if hJ : J.Nonempty then J.sup' hJ a else 0

private theorem finsetSupOrZero_of_nonempty {ι : Type*} {J : Finset ι} (hJ : J.Nonempty)
    (a : ι → ℝ) :
    finsetSupOrZero J a = J.sup' hJ a :=
  dite_eq_left hJ

@[simp]
private theorem finsetSupOrZero_empty {ι : Type*} (a : ι → ℝ) :
    finsetSupOrZero (∅ : Finset ι) a = 0 :=
  dite_eq_right Finset.not_nonempty_empty

@[simp]
private theorem finsetSupOrZero_singleton {ι : Type*} (i : ι) (a : ι → ℝ) :
    finsetSupOrZero ({i} : Finset ι) a = a i := by
  rw [finsetSupOrZero_of_nonempty (Finset.singleton_nonempty i), Finset.sup'_singleton]

/-- Totalized finite infimum of `a : ι → ℝ` over `J : Finset ι`, returning `J.inf' hJ a` when `J`
is nonempty and `0` when `J = ∅`. -/
private noncomputable def finsetInfOrZero {ι : Type*} (J : Finset ι) (a : ι → ℝ) : ℝ :=
  if hJ : J.Nonempty then J.inf' hJ a else 0

private theorem finsetInfOrZero_of_nonempty {ι : Type*} {J : Finset ι} (hJ : J.Nonempty)
    (a : ι → ℝ) :
    finsetInfOrZero J a = J.inf' hJ a :=
  dite_eq_left hJ

@[simp]
private theorem finsetInfOrZero_empty {ι : Type*} (a : ι → ℝ) :
    finsetInfOrZero (∅ : Finset ι) a = 0 :=
  dite_eq_right Finset.not_nonempty_empty

private theorem finsetSupOrZero_neg {ι : Type*} (J : Finset ι) (a : ι → ℝ) :
    finsetSupOrZero J (fun i ↦ -a i) = -finsetInfOrZero J a := by
  by_cases hJ : J.Nonempty
  · rw [finsetSupOrZero_of_nonempty hJ, finsetInfOrZero_of_nonempty hJ]
    refine le_antisymm (Finset.sup'_le hJ _ fun i hi ↦ neg_le_neg (Finset.inf'_le a hi)) ?_
    rw [neg_le]
    exact Finset.le_inf' hJ _ fun i hi ↦
      neg_le.mp (Finset.le_sup' (fun j ↦ -a j) hi)
  · simp [finsetSupOrZero, finsetInfOrZero, hJ]

/-- Min-max inclusion-exclusion identity: for any nonempty finite set `S : Finset ι` and
`a : ι → ℝ`, the minimum `S.inf' hS a` equals the alternating sum of `finsetSupOrZero J a` over all
nonempty subsets `J ⊆ S`. -/
private theorem finset_inf'_eq_sum_powerset_sup' {ι : Type*}
    (S : Finset ι) (hS : S.Nonempty) (a : ι → ℝ) :
    S.inf' hS a =
      ∑ J ∈ S.powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (J.card - 1) * finsetSupOrZero J a := by
  classical
  obtain ⟨j₀, hj₀S, hj₀_eq⟩ := Finset.exists_mem_eq_inf' hS a
  have hj₀_le : ∀ i ∈ S, a j₀ ≤ a i := fun i hi ↦ by
    rw [← hj₀_eq]
    exact Finset.inf'_le a hi
  have hsum_all :
      (∑ J ∈ S.powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (J.card - 1) * finsetSupOrZero J a) =
      ∑ J ∈ S.powerset,
        (if J.Nonempty then (-1 : ℝ) ^ (J.card - 1) * finsetSupOrZero J a else 0) := by
    rw [Finset.sum_filter]
  rw [hj₀_eq, hsum_all, ← Finset.insert_erase hj₀S,
    Finset.sum_powerset_insert (Finset.notMem_erase j₀ S)]
  have hpair : ∀ J ∈ (S.erase j₀).powerset,
      (if J.Nonempty then (-1 : ℝ) ^ (J.card - 1) * finsetSupOrZero J a else 0) +
      (if (insert j₀ J).Nonempty then
        (-1 : ℝ) ^ ((insert j₀ J).card - 1) * finsetSupOrZero (insert j₀ J) a else 0) =
      if J = ∅ then a j₀ else 0 := by
    intro J hJpow
    have hj₀J : j₀ ∉ J := fun hmem ↦
      (Finset.notMem_erase j₀ S) (Finset.mem_powerset.mp hJpow hmem)
    have hJS : J ⊆ S := (Finset.mem_powerset.mp hJpow).trans (Finset.erase_subset j₀ S)
    by_cases hJ : J.Nonempty
    · have hne_empty : J ≠ ∅ := Finset.Nonempty.ne_empty hJ
      have hins : (insert j₀ J).Nonempty := Finset.insert_nonempty j₀ J
      have hcard : (insert j₀ J).card - 1 = (J.card - 1) + 1 := by
        have hpos : 1 ≤ J.card := Finset.Nonempty.card_pos hJ
        rw [Finset.card_insert_of_notMem hj₀J]
        omega
      have hsup_eq : finsetSupOrZero (insert j₀ J) a = finsetSupOrZero J a := by
        rw [finsetSupOrZero_of_nonempty hins, finsetSupOrZero_of_nonempty hJ,
          Finset.sup'_insert hJ]
        have ⟨i₁, hi₁⟩ := hJ
        exact max_eq_right ((hj₀_le i₁ (hJS hi₁)).trans (Finset.le_sup' a hi₁))
      rw [ite_eq_left hJ, ite_eq_left hins, ite_eq_right hne_empty, hcard, pow_succ', hsup_eq]
      ring
    · have hJ0 : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJ
      subst hJ0
      simp
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hpair]
  rw [Finset.sum_ite_eq' (S.erase j₀).powerset ∅ (fun _ ↦ a j₀),
    ite_eq_left (Finset.empty_mem_powerset _)]

/-- Dual max-min inclusion-exclusion identity: for any nonempty finite set `S : Finset ι` and
`a : ι → ℝ`, the maximum `S.sup' hS a` equals the alternating sum of `finsetInfOrZero J a` over all
nonempty subsets `J ⊆ S`. -/
private theorem finset_sup'_eq_sum_powerset_inf' {ι : Type*}
    (S : Finset ι) (hS : S.Nonempty) (a : ι → ℝ) :
    S.sup' hS a =
      ∑ J ∈ S.powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (J.card - 1) * finsetInfOrZero J a := by
  have hneg := finset_inf'_eq_sum_powerset_sup' S hS (fun i ↦ -a i)
  have hinf : S.inf' hS (fun i ↦ -a i) = -S.sup' hS a := by
    have h1 := finsetSupOrZero_neg S (fun i ↦ -a i)
    simp only [neg_neg, finsetSupOrZero_of_nonempty hS, finsetInfOrZero_of_nonempty hS] at h1
    linarith
  rw [hinf] at hneg
  have hneg' := congrArg Neg.neg hneg
  rw [neg_neg, ← Finset.sum_neg_distrib] at hneg'
  rw [hneg']
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [finsetSupOrZero_neg]
  ring

end MinMaxInclusionExclusion

/-! ### Part 2: Radon Linear-Dependence Reduction on $\mathbb{R}^n$ -/

section RadonReduction

variable {n : ℕ}

/-- Every `finsetSupOrZero J (fun i ↦ ⟪w i, x⟫ + b i)` over a finite subset `J : Finset ι` of
cardinality `J.card ≤ n + 1` is representable by an $n$-HH model. -/
private theorem isOrderHH_finsetSupOrZero_of_card_le {ι : Type*} (J : Finset ι)
    (hcard : J.card ≤ n + 1) (w : ι → EuclideanSpace ℝ (Fin n)) (b : ι → ℝ) :
    IsOrderHH n (fun x ↦ finsetSupOrZero J (fun i ↦ ⟪w i, x⟫ + b i)) := by
  by_cases hJ : J.Nonempty
  · have ⟨i₀, hi₀⟩ := hJ
    let e : Fin J.card ≃ J := J.equivFin.symm
    let π : Fin (n + 1) → ι := fun r ↦
      if hr : r.1 < J.card then (e ⟨r.1, hr⟩).1 else i₀
    have hπ_mem (r : Fin (n + 1)) : π r ∈ J := by
      dsimp [π]
      split_ifs with hr
      · exact (e ⟨r.1, hr⟩).2
      · exact hi₀
    have hπ_surj : ∀ i ∈ J, ∃ r : Fin (n + 1), π r = i := fun i hi ↦ by
      let k : Fin J.card := e.symm ⟨i, hi⟩
      refine ⟨⟨k.1, Nat.lt_of_lt_of_le k.2 hcard⟩, ?_⟩
      have h1 : π ⟨k.1, Nat.lt_of_lt_of_le k.2 hcard⟩ = (e k).1 := dite_eq_left k.2
      exact h1.trans (congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩))
    have heq : (fun x ↦ finsetSupOrZero J (fun i ↦ ⟪w i, x⟫ + b i)) =
        hingeMax n (w ∘ π) (b ∘ π) := by
      funext x
      rw [finsetSupOrZero_of_nonempty hJ, hingeMax_def]
      refine le_antisymm
        (Finset.sup'_le hJ _ fun i hi ↦ ?_)
        (Finset.sup'_le Finset.univ_nonempty _ fun r _ ↦
          Finset.le_sup' (fun i ↦ ⟪w i, x⟫ + b i) (hπ_mem r))
      obtain ⟨r, rfl⟩ := hπ_surj i hi
      exact Finset.le_sup' (fun r' : Fin (n + 1) ↦ ⟪(w ∘ π) r', x⟫ + (b ∘ π) r')
        (Finset.mem_univ r)
    rw [heq]
    exact (isOrderHinge_hingeMax n (w ∘ π) (b ∘ π)).isOrderHH
  · have hJ0 : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJ
    subst hJ0
    convert isOrderHH_zero (n := n) n using 1
    ext x
    simp

/-- Radon affine dependence lemma on `EuclideanSpace ℝ (Fin n)`: for any finite set `J : Finset ι`
with `n + 2 ≤ J.card` and affine parameters `w : ι → EuclideanSpace ℝ (Fin n)`, `b : ι → ℝ`, there
exist weights `α : ι → ℝ` such that `∑ i ∈ J, α i • w i = 0`, `∑ i ∈ J, α i = 0`,
`0 ≤ ∑ i ∈ J, α i * b i`, and `∃ i ∈ J, α i ≠ 0`. -/
private theorem exists_radon_weights {ι : Type*} (J : Finset ι)
    (hcard : n + 2 ≤ J.card) (w : ι → EuclideanSpace ℝ (Fin n)) (b : ι → ℝ) :
    ∃ α : ι → ℝ,
      (∑ i ∈ J, α i • w i = 0) ∧
      (∑ i ∈ J, α i = 0) ∧
      (0 ≤ ∑ i ∈ J, α i * b i) ∧
      (∃ i ∈ J, α i ≠ 0) := by
  classical
  let Ψ : (J → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ) :=
    { toFun := fun c ↦ (∑ i : J, c i • w i.1, ∑ i : J, c i)
      map_add' := fun c₁ c₂ ↦ by
        ext <;> simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        ext <;> simp [mul_smul, ← Finset.smul_sum, Finset.mul_sum] }
  have hsum := LinearMap.finrank_range_add_finrank_ker Ψ
  have hcod : Module.finrank ℝ (EuclideanSpace ℝ (Fin n) × ℝ) = n + 1 := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
  have hle : Module.finrank ℝ (LinearMap.range Ψ) ≤ n + 1 := by
    simpa [hcod] using Submodule.finrank_le (LinearMap.range Ψ)
  have hdom : Module.finrank ℝ (J → ℝ) = J.card := by
    rw [Module.finrank_pi, Fintype.card_coe]
  rw [hdom] at hsum
  have hpos : 0 < Module.finrank ℝ (LinearMap.ker Ψ) := by omega
  obtain ⟨⟨c, hc_ker⟩, hc_ne⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ)).mp hpos
  have hc_ne' : ∃ i : J, c i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hc_ne (Subtype.ext (funext hall))
  have hΨc : Ψ c = 0 := LinearMap.mem_ker.mp hc_ker
  have hcw : ∑ i : J, c i • w i.1 = 0 := congrArg Prod.fst hΨc
  have hc1 : ∑ i : J, c i = 0 := congrArg Prod.snd hΨc
  let α₁ : ι → ℝ := fun i ↦ if hi : i ∈ J then c ⟨i, hi⟩ else 0
  have hα₁w : ∑ i ∈ J, α₁ i • w i = 0 := by
    rw [← Finset.sum_attach J]
    simpa [α₁] using hcw
  have hα₁1 : ∑ i ∈ J, α₁ i = 0 := by
    rw [← Finset.sum_attach J]
    simpa [α₁] using hc1
  obtain ⟨⟨i₀, hi₀J⟩, hi₀_ne⟩ := hc_ne'
  have hα₁_ne : α₁ i₀ ≠ 0 := by simpa [α₁, hi₀J] using hi₀_ne
  rcases le_total 0 (∑ i ∈ J, α₁ i * b i) with hpos_b | hneg_b
  · exact ⟨α₁, hα₁w, hα₁1, hpos_b, ⟨i₀, hi₀J, hα₁_ne⟩⟩
  · refine ⟨fun i ↦ -α₁ i, ?_, ?_, ?_, ⟨i₀, hi₀J, neg_ne_zero.mpr hα₁_ne⟩⟩
    · simp [neg_smul, Finset.sum_neg_distrib, hα₁w]
    · simp [Finset.sum_neg_distrib, hα₁1]
    · have hsum_neg : (∑ i ∈ J, (-α₁ i) * b i) = -(∑ i ∈ J, α₁ i * b i) := by
        simp [neg_mul, Finset.sum_neg_distrib]
      rw [hsum_neg]
      linarith

/-- Pointwise domination across a Radon sign split: if `Icomp` and `Ineg` are nonempty finite sets
and `∑ i ∈ Icomp, α i * a i + ∑ j ∈ Ineg, α j * a j ≥ 0` where `α i ≥ 0` on `Icomp`, `α j < 0` on
`Ineg`, and `∑ i ∈ Icomp, α i + ∑ j ∈ Ineg, α j = 0`, then
`finsetInfOrZero Ineg a ≤ finsetSupOrZero Icomp a`. -/
private theorem finsetInfOrZero_le_finsetSupOrZero_of_radon {ι : Type*}
    {Icomp Ineg : Finset ι} (hIcomp : Icomp.Nonempty) (hIneg : Ineg.Nonempty)
    {α a : ι → ℝ} (hcomp_nonneg : ∀ i ∈ Icomp, 0 ≤ α i) (hneg_lt : ∀ j ∈ Ineg, α j < 0)
    (hsum_zero : (∑ i ∈ Icomp, α i) + (∑ j ∈ Ineg, α j) = 0)
    (hsum_a : 0 ≤ (∑ i ∈ Icomp, α i * a i) + (∑ j ∈ Ineg, α j * a j)) :
    finsetInfOrZero Ineg a ≤ finsetSupOrZero Icomp a := by
  let S : ℝ := ∑ j ∈ Ineg, (-α j)
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun j hj ↦ neg_pos.mpr (hneg_lt j hj)) hIneg
  have hS_comp : ∑ i ∈ Icomp, α i = S := by
    dsimp [S]
    rw [Finset.sum_neg_distrib]
    linarith
  have hupper : ∑ i ∈ Icomp, α i * a i ≤ S * finsetSupOrZero Icomp a := by
    rw [finsetSupOrZero_of_nonempty hIcomp, ← hS_comp, Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_left (Finset.le_sup' a hi) (hcomp_nonneg i hi)
  have hlower : S * finsetInfOrZero Ineg a ≤ ∑ j ∈ Ineg, (-α j) * a j := by
    rw [finsetInfOrZero_of_nonempty hIneg, Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj ↦
      mul_le_mul_of_nonneg_left (Finset.inf'_le a hj) (neg_nonneg.mpr (hneg_lt j hj).le)
  have hmid : ∑ j ∈ Ineg, (-α j) * a j ≤ ∑ i ∈ Icomp, α i * a i := by
    have h1 : (∑ j ∈ Ineg, (-α j) * a j) = -(∑ j ∈ Ineg, α j * a j) := by
      simp [neg_mul, Finset.sum_neg_distrib]
    linarith
  exact le_of_mul_le_mul_left (hlower.trans (hmid.trans hupper)) hS_pos

/-- For nonempty `Icomp` and `T`, the supremum over `j ∈ T` of `finsetSupOrZero (Icomp ∪ {j}) a`
coincides with `finsetSupOrZero (Icomp ∪ T) a`. -/
private theorem finsetSupOrZero_sup_union_singleton {ι : Type*} [DecidableEq ι]
    {Icomp T : Finset ι} (hIcomp : Icomp.Nonempty) (hT : T.Nonempty) (a : ι → ℝ) :
    finsetSupOrZero T (fun j ↦ finsetSupOrZero (Icomp ∪ {j}) a) =
      finsetSupOrZero (Icomp ∪ T) a := by
  have hUT : (Icomp ∪ T).Nonempty := hIcomp.mono Finset.subset_union_left
  rw [finsetSupOrZero_of_nonempty hT, finsetSupOrZero_of_nonempty hUT]
  refine le_antisymm
    (Finset.sup'_le hT _ fun j hj ↦ ?_)
    (Finset.sup'_le hUT _ fun k hk ↦ ?_)
  · have hUj : (Icomp ∪ {j}).Nonempty := hIcomp.mono Finset.subset_union_left
    rw [finsetSupOrZero_of_nonempty hUj]
    refine Finset.sup'_le hUj _ fun k hk ↦ Finset.le_sup' a ?_
    rcases Finset.mem_union.mp hk with hkI | hkj
    · exact Finset.mem_union_left T hkI
    · rw [Finset.mem_singleton.mp hkj]
      exact Finset.mem_union_right Icomp hj
  · rcases Finset.mem_union.mp hk with hkI | hkT
    · obtain ⟨j₀, hj₀⟩ := hT
      have hUj₀ : (Icomp ∪ {j₀}).Nonempty := hIcomp.mono Finset.subset_union_left
      refine (Finset.le_sup' a (Finset.mem_union_left {j₀} hkI)).trans ?_
      rw [← finsetSupOrZero_of_nonempty hUj₀]
      exact Finset.le_sup' (fun j ↦ finsetSupOrZero (Icomp ∪ {j}) a) hj₀
    · have hUk : (Icomp ∪ {k}).Nonempty := hIcomp.mono Finset.subset_union_left
      have hmem_k : k ∈ Icomp ∪ {k} := Finset.mem_union_right Icomp (Finset.mem_singleton_self k)
      refine (Finset.le_sup' a hmem_k).trans ?_
      rw [← finsetSupOrZero_of_nonempty hUk]
      exact Finset.le_sup' (fun j ↦ finsetSupOrZero (Icomp ∪ {j}) a) hkT

/-- Every finite supremum `finsetSupOrZero J (fun i ↦ ⟪w i, x⟫ + b i)` of affine functions on
`EuclideanSpace ℝ (Fin n)` is representable by an $n$-HH model, regardless of the cardinality of
`J`. -/
private theorem isOrderHH_finsetSupOrZero_affine {ι : Type*}
    (w : ι → EuclideanSpace ℝ (Fin n)) (b : ι → ℝ) :
    ∀ (m : ℕ) (J : Finset ι), J.card = m →
      IsOrderHH n (fun x ↦ finsetSupOrZero J (fun i ↦ ⟪w i, x⟫ + b i)) := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro J hJcard
    by_cases hle : m ≤ n + 1
    · exact isOrderHH_finsetSupOrZero_of_card_le J (hJcard ▸ hle) w b
    · have hge : n + 2 ≤ J.card := by omega
      obtain ⟨α, hαw, hα1, hαb, i₀, hi₀J, hαi₀⟩ := exists_radon_weights J hge w b
      let Ineg : Finset ι := J.filter fun i ↦ α i < 0
      let Icomp : Finset ι := J.filter fun i ↦ 0 ≤ α i
      have hunion : Icomp ∪ Ineg = J := by
        ext i
        simp only [Icomp, Ineg, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h ↦ h.elim And.left And.left,
          fun hi ↦ (le_or_gt 0 (α i)).elim (fun h ↦ Or.inl ⟨hi, h⟩) (fun h ↦ Or.inr ⟨hi, h⟩)⟩
      have hdisj : Disjoint Icomp Ineg :=
        Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ not_lt_of_ge h₁ h₂
      have hsum_split (g : ι → ℝ) :
          (∑ i ∈ Icomp, g i) + (∑ j ∈ Ineg, g j) = ∑ i ∈ J, g i := by
        rw [← Finset.sum_union hdisj, hunion]
      have hIneg : Ineg.Nonempty := by
        by_contra hne
        have hIneg0 : Ineg = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        have hcomp_eq : Icomp = J := by rwa [hIneg0, Finset.union_empty] at hunion
        have hnonneg : ∀ i ∈ J, 0 ≤ α i := fun i hi ↦ by
          rw [← hcomp_eq] at hi
          exact (Finset.mem_filter.mp hi).2
        have hall0 : ∀ i ∈ J, α i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hα1
        exact hαi₀ (hall0 i₀ hi₀J)
      have hIcomp : Icomp.Nonempty := by
        by_contra hne
        have hIcomp0 : Icomp = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        have hneg_eq : Ineg = J := by rwa [hIcomp0, Finset.empty_union] at hunion
        have hlt : ∀ j ∈ J, α j < 0 := fun j hj ↦ by
          rw [← hneg_eq] at hj
          exact (Finset.mem_filter.mp hj).2
        have hsum_neg : ∑ j ∈ J, α j < 0 := Finset.sum_neg hlt (hneg_eq ▸ hIneg)
        linarith
      let P : Finset (Finset ι) := Ineg.powerset.filter Finset.Nonempty
      have hIneg_mem : Ineg ∈ P :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, hIneg⟩
      let s : ℝ := (-1 : ℝ) ^ (Ineg.card - 1)
      have hs_sq : s * s = 1 := by
        dsimp [s]
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      have hident (x : EuclideanSpace ℝ (Fin n)) :
          finsetSupOrZero J (fun i ↦ ⟪w i, x⟫ + b i) =
            s * finsetSupOrZero Icomp (fun i ↦ ⟪w i, x⟫ + b i) -
              ∑ T ∈ P.erase Ineg,
                s * (-1 : ℝ) ^ (T.card - 1) *
                  finsetSupOrZero (Icomp ∪ T) (fun i ↦ ⟪w i, x⟫ + b i) := by
        let ℓ : ι → ℝ := fun i ↦ ⟪w i, x⟫ + b i
        have hdom : finsetInfOrZero Ineg ℓ ≤ finsetSupOrZero Icomp ℓ := by
          refine finsetInfOrZero_le_finsetSupOrZero_of_radon hIcomp hIneg
            (fun i hi ↦ (Finset.mem_filter.mp hi).2)
            (fun j hj ↦ (Finset.mem_filter.mp hj).2)
            (by rw [hsum_split, hα1]) ?_
          rw [hsum_split]
          have hexpand : (∑ i ∈ J, α i * ℓ i) = ⟪∑ i ∈ J, α i • w i, x⟫ + ∑ i ∈ J, α i * b i := by
            simp only [ℓ, mul_add, Finset.sum_add_distrib, sum_inner, real_inner_smul_left]
          rw [hexpand, hαw, inner_zero_left, zero_add]
          exact hαb
        have hmin_eq :
            finsetSupOrZero Icomp ℓ =
              Ineg.inf' hIneg (fun j ↦ finsetSupOrZero (Icomp ∪ {j}) ℓ) := by
          have h1 : ∀ j ∈ Ineg,
              finsetSupOrZero (Icomp ∪ {j}) ℓ = max (finsetSupOrZero Icomp ℓ) (ℓ j) := fun j _ ↦ by
            have hUj : (Icomp ∪ {j}).Nonempty := hIcomp.mono Finset.subset_union_left
            rw [finsetSupOrZero_of_nonempty hUj, finsetSupOrZero_of_nonempty hIcomp]
            refine le_antisymm
              (Finset.sup'_le hUj _ fun k hk ↦ ?_)
              (max_le (Finset.sup'_le hIcomp _ fun k hk ↦
                Finset.le_sup' ℓ (Finset.mem_union_left {j} hk))
                (Finset.le_sup' ℓ (Finset.mem_union_right Icomp (Finset.mem_singleton_self j))))
            rcases Finset.mem_union.mp hk with hkI | hkj
            · exact (Finset.le_sup' ℓ hkI).trans (le_max_left _ _)
            · rw [Finset.mem_singleton.mp hkj]
              exact le_max_right _ _
          refine le_antisymm
            (Finset.le_inf' hIneg _ fun j hj ↦ by rw [h1 j hj]; exact le_max_left _ _) ?_
          obtain ⟨j₀, hj₀, hj₀_eq⟩ := Finset.exists_mem_eq_inf' hIneg ℓ
          refine (Finset.inf'_le (fun j ↦ finsetSupOrZero (Icomp ∪ {j}) ℓ) hj₀).trans ?_
          rw [h1 j₀ hj₀, ← hj₀_eq, ← finsetInfOrZero_of_nonempty hIneg]
          exact max_le le_rfl hdom
        have hIE := finset_inf'_eq_sum_powerset_sup' Ineg hIneg
          (fun j ↦ finsetSupOrZero (Icomp ∪ {j}) ℓ)
        rw [← hmin_eq] at hIE
        have hIE' :
            finsetSupOrZero Icomp ℓ =
              ∑ T ∈ P, (-1 : ℝ) ^ (T.card - 1) * finsetSupOrZero (Icomp ∪ T) ℓ := by
          rw [hIE]
          refine Finset.sum_congr rfl fun T hT ↦ ?_
          rw [finsetSupOrZero_sup_union_singleton hIcomp (Finset.mem_filter.mp hT).2 ℓ]
        rw [← Finset.add_sum_erase P _ hIneg_mem, hunion] at hIE'
        have hmul := congrArg (s * ·) hIE'
        dsimp [s, ℓ] at hmul ⊢
        rw [mul_add, ← mul_assoc, hs_sq, one_mul, Finset.mul_sum] at hmul
        have hmul' :
            s * finsetSupOrZero Icomp (fun i ↦ ⟪w i, x⟫ + b i) =
              finsetSupOrZero J (fun i ↦ ⟪w i, x⟫ + b i) +
                ∑ T ∈ P.erase Ineg,
                  s * (-1 : ℝ) ^ (T.card - 1) *
                    finsetSupOrZero (Icomp ∪ T) (fun i ↦ ⟪w i, x⟫ + b i) := by
          rw [hmul]
          congr 1
          exact Finset.sum_congr rfl fun T _ ↦ (mul_assoc _ _ _).symm
        linarith
      have hcard_comp : Icomp.card < m := by
        rw [← hJcard]
        refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦ ?_⟩
        obtain ⟨j₀, hj₀⟩ := hIneg
        have hj₀_comp : j₀ ∈ Icomp := hsub (Finset.mem_filter.mp hj₀).1
        exact Finset.disjoint_left.mp hdisj hj₀_comp hj₀
      have hHH_comp : IsOrderHH n (fun x ↦ finsetSupOrZero Icomp (fun i ↦ ⟪w i, x⟫ + b i)) :=
        ih Icomp.card hcard_comp Icomp rfl
      have hHH_sum : IsOrderHH n (fun x ↦
          ∑ T ∈ P.erase Ineg,
            s * (-1 : ℝ) ^ (T.card - 1) *
              finsetSupOrZero (Icomp ∪ T) (fun i ↦ ⟪w i, x⟫ + b i)) := by
        refine IsOrderHH.sum fun T hT ↦ ?_
        have hT_ne : T ≠ Ineg := (Finset.mem_erase.mp hT).1
        have hT_sub : T ⊆ Ineg :=
          Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hT).2).1
        have hcard_UT : (Icomp ∪ T).card < m := by
          rw [← hJcard]
          refine Finset.card_lt_card ⟨?_, fun hsub ↦ hT_ne ?_⟩
          · rw [← hunion]
            exact Finset.union_subset_union Subset.rfl hT_sub
          · refine Finset.Subset.antisymm hT_sub fun j hj ↦ ?_
            have hjJ : j ∈ Icomp ∪ T := hsub (Finset.mem_filter.mp hj).1
            exact (Finset.mem_union.mp hjJ).resolve_left
              (Finset.disjoint_right.mp hdisj hj)
        exact (ih (Icomp ∪ T).card hcard_UT (Icomp ∪ T) rfl).const_smul
          (s * (-1 : ℝ) ^ (T.card - 1))
      convert (hHH_comp.const_smul s).sub hHH_sum using 1
      funext x
      exact hident x

/-- Every nonempty finite pointwise supremum `x ↦ S.sup' hS (fun i ↦ ⟪w i, x⟫ + b i)` of affine
functions on `EuclideanSpace ℝ (Fin n)` is representable by an $n$-HH model. -/
theorem isOrderHH_finset_sup'_affine {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (w : ι → EuclideanSpace ℝ (Fin n)) (b : ι → ℝ) :
    IsOrderHH n (fun x ↦ S.sup' hS fun i ↦ ⟪w i, x⟫ + b i) := by
  have h := isOrderHH_finsetSupOrZero_affine w b S.card S rfl
  convert h using 1
  funext x
  exact (finsetSupOrZero_of_nonempty hS _).symm

/-- Every totalized finite pointwise infimum `x ↦ finsetInfOrZero S (fun i ↦ ⟪w i, x⟫ + b i)` of
affine functions on `EuclideanSpace ℝ (Fin n)` is representable by an $n$-HH model. -/
private theorem isOrderHH_finsetInfOrZero_affine {ι : Type*} (S : Finset ι)
    (w : ι → EuclideanSpace ℝ (Fin n)) (b : ι → ℝ) :
    IsOrderHH n (fun x ↦ finsetInfOrZero S fun i ↦ ⟪w i, x⟫ + b i) := by
  classical
  by_cases hS : S.Nonempty
  · have hsum : IsOrderHH n (fun x ↦
        ∑ J ∈ S.powerset.filter Finset.Nonempty,
          (-1 : ℝ) ^ (J.card - 1) * finsetSupOrZero J (fun i ↦ ⟪w i, x⟫ + b i)) :=
      IsOrderHH.sum fun J _ ↦
        (isOrderHH_finsetSupOrZero_affine w b J.card J rfl).const_smul ((-1 : ℝ) ^ (J.card - 1))
    convert hsum using 1
    funext x
    rw [finsetInfOrZero_of_nonempty hS]
    exact finset_inf'_eq_sum_powerset_sup' S hS (fun i ↦ ⟪w i, x⟫ + b i)
  · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    subst hS0
    convert isOrderHH_zero (n := n) n using 1
    ext x
    simp

/-- Every nonempty finite pointwise infimum `x ↦ S.inf' hS (fun i ↦ ⟪w i, x⟫ + b i)` of affine
functions on `EuclideanSpace ℝ (Fin n)` is representable by an $n$-HH model. -/
theorem isOrderHH_finset_inf'_affine {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (w : ι → EuclideanSpace ℝ (Fin n)) (b : ι → ℝ) :
    IsOrderHH n (fun x ↦ S.inf' hS fun i ↦ ⟪w i, x⟫ + b i) := by
  have h := isOrderHH_finsetInfOrZero_affine S w b
  convert h using 1
  funext x
  exact (finsetInfOrZero_of_nonempty hS _).symm

/-- Every finite maximum of finite minima of affine functions on `EuclideanSpace ℝ (Fin n)` is
representable by an $n$-HH model. -/
theorem isOrderHH_finset_sup'_inf'_affine {κ : Type*} {ζ : κ → Type*}
    (I : Finset κ) (hI : I.Nonempty)
    (S : ∀ k, Finset (ζ k)) (hS : ∀ k, (S k).Nonempty)
    (w : ∀ k, ζ k → EuclideanSpace ℝ (Fin n)) (b : ∀ k, ζ k → ℝ) :
    IsOrderHH n (fun x ↦
      I.sup' hI fun k ↦ (S k).inf' (hS k) fun j ↦ ⟪w k j, x⟫ + b k j) := by
  classical
  have hflatten (K : Finset κ) (hK : K.Nonempty) (x : EuclideanSpace ℝ (Fin n)) :
      finsetInfOrZero K (fun k ↦ (S k).inf' (hS k) fun j ↦ ⟪w k j, x⟫ + b k j) =
        finsetInfOrZero (K.sigma S) (fun p : Σ k, ζ k ↦ ⟪w p.1 p.2, x⟫ + b p.1 p.2) := by
    have ⟨k₀, hk₀⟩ := hK
    have ⟨j₀, hj₀⟩ := hS k₀
    have hsig : (K.sigma S).Nonempty := ⟨⟨k₀, j₀⟩, Finset.mem_sigma.mpr ⟨hk₀, hj₀⟩⟩
    rw [finsetInfOrZero_of_nonempty hK, finsetInfOrZero_of_nonempty hsig]
    refine le_antisymm
      (Finset.le_inf' hsig _ fun p hp ↦ ?_)
      (Finset.le_inf' hK _ fun k hk ↦ ?_)
    · obtain ⟨hk, hj⟩ := Finset.mem_sigma.mp hp
      exact (Finset.inf'_le _ hk).trans (Finset.inf'_le (fun j ↦ ⟪w p.1 j, x⟫ + b p.1 j) hj)
    · refine Finset.le_inf' (hS k) _ fun j hj ↦ ?_
      have hmem : (⟨k, j⟩ : Σ k, ζ k) ∈ K.sigma S := Finset.mem_sigma.mpr ⟨hk, hj⟩
      exact Finset.inf'_le (fun p : Σ k, ζ k ↦ ⟪w p.1 p.2, x⟫ + b p.1 p.2) hmem
  have hsum : IsOrderHH n (fun x ↦
      ∑ K ∈ I.powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (K.card - 1) *
          finsetInfOrZero (K.sigma S) (fun p : Σ k, ζ k ↦ ⟪w p.1 p.2, x⟫ + b p.1 p.2)) :=
    IsOrderHH.sum fun K _ ↦
      (isOrderHH_finsetInfOrZero_affine (K.sigma S) (fun p ↦ w p.1 p.2)
        (fun p ↦ b p.1 p.2)).const_smul ((-1 : ℝ) ^ (K.card - 1))
  convert hsum using 1
  funext x
  rw [finset_sup'_eq_sum_powerset_inf' I hI
    (fun k ↦ (S k).inf' (hS k) fun j ↦ ⟪w k j, x⟫ + b k j)]
  refine Finset.sum_congr rfl fun K hK ↦ ?_
  rw [hflatten K (Finset.mem_filter.mp hK).2 x]

end RadonReduction

/-! ### Part 3: Hoffman–Lipschitz Max-Min Representation & Theorem 1.3 -/

section HoffmanMaxMinAndUpperBound

variable {n : ℕ}

/-- For a finite family of real numbers `u : ι → ℝ`, the sum of positive parts
`∑ j ∈ S, max 0 (u j)` equals the supremum of `∑ j ∈ T, u j` over all subsets `T ⊆ S`. -/
private theorem sum_max_zero_eq_sup'_powerset {ι : Type*}
    (S : Finset ι) (u : ι → ℝ) :
    (∑ j ∈ S, max 0 (u j)) =
      S.powerset.sup' S.powerset_nonempty (fun T ↦ ∑ j ∈ T, u j) := by
  classical
  let Tpos : Finset ι := S.filter fun j ↦ 0 ≤ u j
  have hTpos_mem : Tpos ∈ S.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  refine le_antisymm ?_ (Finset.sup'_le S.powerset_nonempty _ fun T hT ↦ ?_)
  · have heq : (∑ j ∈ S, max 0 (u j)) = ∑ j ∈ Tpos, u j := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : 0 ≤ u j
      · rw [ite_eq_left hj, max_eq_right hj]
      · rw [ite_eq_right hj, max_eq_left (le_of_not_ge hj)]
    rw [heq]
    exact Finset.le_sup' (fun T ↦ ∑ j ∈ T, u j) hTpos_mem
  · refine (Finset.sum_le_sum fun j _ ↦ le_max_right 0 (u j)).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.mem_powerset.mp hT)
      fun j _ _ ↦ le_max_left 0 (u j)

/-- For a finite family of nonnegative reals, `√(∑ j, u j ^ 2) ≤ ∑ j, u j`. -/
private theorem sqrt_sum_sq_le_sum_of_nonneg {ι : Type*} (S : Finset ι) {u : ι → ℝ}
    (hu : ∀ j ∈ S, 0 ≤ u j) :
    Real.sqrt (∑ j ∈ S, (u j) ^ 2) ≤ ∑ j ∈ S, u j := by
  rw [← Real.sqrt_sq (Finset.sum_nonneg hu)]
  exact Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg hu)

/-- Every CPWL function `f : EuclideanSpace ℝ (Fin n) → ℝ` coincides globally with a finite maximum
of finite minima of affine functions. -/
theorem IsCPWL.exists_max_min_affine {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsCPWL f) :
    ∃ (m : ℕ) (I : Finset (Fin m)) (hI : I.Nonempty) (r : Fin m → ℕ)
      (u : ∀ k : Fin m, Finset (Fin (r k)) → EuclideanSpace ℝ (Fin n))
      (d : ∀ k : Fin m, Finset (Fin (r k)) → ℝ),
      ∀ x : EuclideanSpace ℝ (Fin n),
        f x = I.sup' hI fun k ↦
          (Finset.univ : Finset (Finset (Fin (r k)))).inf' Finset.univ_nonempty
            fun T ↦ ⟪u k T, x⟫ + d k T := by
  classical
  have hf_pa : TauCeti.IsPiecewiseAffineOn f Set.univ := (isCPWL_iff_isPiecewiseAffineOn f).mp hf
  obtain ⟨m, C, A, hC, hcov, heq⟩ := TauCeti.isPiecewiseAffineOn_iff.mp hf_pa
  have hLip : LipschitzOnWith (Finset.univ.sup fun k : Fin m ↦ ‖(A k).contLinear‖₊) f Set.univ :=
    TauCeti.lipschitzOnWith_sup_of_isConvexPolyhedron_cover convex_univ
      (fun k _ ↦ hC k) (by simpa using hcov) (fun k _ ↦ heq k)
  let K : ℝ := ↑(Finset.univ.sup fun k : Fin m ↦ ‖(A k).contLinear‖₊)
  have hK_nonneg : 0 ≤ K := NNReal.coe_nonneg _
  have hf_lip (x y : EuclideanSpace ℝ (Fin n)) : |f x - f y| ≤ K * ‖x - y‖ := by
    simpa [Real.dist_eq, dist_eq_norm, K] using
      hLip.dist_le_mul x (Set.mem_univ x) y (Set.mem_univ y)
  have hA_lip (k : Fin m) (x y : EuclideanSpace ℝ (Fin n)) :
      |A k x - A k y| ≤ K * ‖x - y‖ := by
    have hsub : A k x - A k y = (A k).contLinear (x - y) := by
      simpa using ((A k).contLinear_apply_vsub x y).symm
    rw [hsub, ← Real.norm_eq_abs]
    refine ((A k).contLinear.le_opNorm (x - y)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact_mod_cast Finset.le_sup (f := fun j : Fin m ↦ ‖(A j).contLinear‖₊) (Finset.mem_univ k)
  choose wA bA hA_eq using fun k : Fin m ↦ continuousAffineMap_eq_affineFunc (A k)
  choose r a b hC_eq using fun k : Fin m ↦
    TauCeti.isConvexPolyhedron_iff_exists_inner_le.mp (hC k)
  let I : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ (C k).Nonempty
  have hI : I.Nonempty := by
    obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ (0 : EuclideanSpace ℝ (Fin n))))
    exact ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, ⟨0, hk₀⟩⟩⟩
  have hHoff : ∀ k : Fin m, ∃ ck > 0, (C k).Nonempty →
      ∀ x : EuclideanSpace ℝ (Fin n), ∃ p ∈ C k,
        ‖x - p‖ ≤ ck * ∑ j : Fin (r k), max 0 (⟪a k j, x⟫ - b k j) := fun k ↦ by
    by_cases hne : (C k).Nonempty
    · have hne' :
          ({x : EuclideanSpace ℝ (Fin n) | ∀ j : Fin (r k), ⟪a k j, x⟫ ≤ b k j}).Nonempty := by
        rwa [← hC_eq k]
      obtain ⟨ck, hck_pos, hck⟩ := TauCeti.exists_hoffman_bound (a k) (b k) hne'
      refine ⟨ck, hck_pos, fun _ x ↦ ?_⟩
      let Pset := {x : EuclideanSpace ℝ (Fin n) | ∀ j : Fin (r k), ⟪a k j, x⟫ ≤ b k j}
      let p := GameTheory.hilbertProjection Pset hne'
        (TauCeti.isConvexPolyhedron_halfspaceInter (a k) (b k)).isClosed.isComplete
        (TauCeti.isConvexPolyhedron_halfspaceInter (a k) (b k)).convex x
      have hp : p ∈ C k := by
        rw [hC_eq k]
        exact GameTheory.hilbertProjection_mem Pset hne'
          (TauCeti.isConvexPolyhedron_halfspaceInter (a k) (b k)).isClosed.isComplete
          (TauCeti.isConvexPolyhedron_halfspaceInter (a k) (b k)).convex x
      refine ⟨p, hp, (hck x).trans (mul_le_mul_of_nonneg_left ?_ hck_pos.le)⟩
      exact sqrt_sum_sq_le_sum_of_nonneg Finset.univ fun _ _ ↦ le_max_left 0 _
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hne⟩
  choose ck hck_pos hck_bound using hHoff
  let M : Fin m → ℝ := fun k ↦ 2 * K * ck k
  let u : ∀ k : Fin m, Finset (Fin (r k)) → EuclideanSpace ℝ (Fin n) :=
    fun k T ↦ wA k - M k • ∑ j ∈ T, a k j
  let d : ∀ k : Fin m, Finset (Fin (r k)) → ℝ :=
    fun k T ↦ bA k + M k * ∑ j ∈ T, b k j
  refine ⟨m, I, hI, r, u, d, fun x ↦ ?_⟩
  have hterm (k : Fin m) :
      (Finset.univ : Finset (Finset (Fin (r k)))).inf' Finset.univ_nonempty
          (fun T ↦ ⟪u k T, x⟫ + d k T) =
        A k x - M k * ∑ j : Fin (r k), max 0 (⟪a k j, x⟫ - b k j) := by
    let U : Finset (Fin (r k)) := Finset.univ
    have hmax := sum_max_zero_eq_sup'_powerset U (fun j ↦ ⟪a k j, x⟫ - b k j)
    change _ = A k x - M k * ∑ j ∈ U, max 0 (⟪a k j, x⟫ - b k j)
    rw [hmax]
    have hM_nonneg : 0 ≤ M k := by
      dsimp [M]
      positivity [hK_nonneg, (hck_pos k).le]
    have hT_eval (T : Finset (Fin (r k))) :
        ⟪u k T, x⟫ + d k T = A k x - M k * ∑ j ∈ T, (⟪a k j, x⟫ - b k j) := by
      rw [hA_eq k, affineFunc_apply]
      dsimp [u, d]
      rw [inner_sub_left, real_inner_smul_left, sum_inner, Finset.sum_sub_distrib]
      ring
    refine le_antisymm ?_ ?_
    · obtain ⟨T₀, _, hT₀⟩ := Finset.exists_mem_eq_sup' U.powerset_nonempty
        (fun T : Finset (Fin (r k)) ↦ ∑ j ∈ T, (⟪a k j, x⟫ - b k j))
      rw [hT₀, ← hT_eval T₀]
      exact Finset.inf'_le _ (Finset.mem_univ T₀)
    · refine Finset.le_inf' Finset.univ_nonempty _ fun T _ ↦ ?_
      rw [hT_eval T]
      have hle_sup : (∑ j ∈ T, (⟪a k j, x⟫ - b k j)) ≤
          U.powerset.sup' U.powerset_nonempty
            (fun T' ↦ ∑ j ∈ T', (⟪a k j, x⟫ - b k j)) :=
        Finset.le_sup' (fun T' : Finset (Fin (r k)) ↦ ∑ j ∈ T', (⟪a k j, x⟫ - b k j))
          (Finset.mem_powerset.mpr (Finset.subset_univ T))
      linarith [mul_le_mul_of_nonneg_left hle_sup hM_nonneg]
  refine le_antisymm ?_ (Finset.sup'_le hI _ fun k hk ↦ ?_)
  · obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ x))
    have hk₀I : k₀ ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, ⟨x, hk₀⟩⟩
    refine le_trans ?_ (Finset.le_sup'
      (fun k ↦ (Finset.univ : Finset (Finset (Fin (r k)))).inf' Finset.univ_nonempty
        (fun T ↦ ⟪u k T, x⟫ + d k T)) hk₀I)
    rw [hterm k₀, heq k₀ ⟨Set.mem_univ x, hk₀⟩]
    have hzero : ∑ j : Fin (r k₀), max 0 (⟪a k₀ j, x⟫ - b k₀ j) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ max_eq_left (sub_nonpos.mpr ?_)
      have hxC := hk₀
      rw [hC_eq k₀] at hxC
      exact hxC j
    rw [hzero, mul_zero, sub_zero]
  · rw [hterm k]
    have hne : (C k).Nonempty := (Finset.mem_filter.mp hk).2
    obtain ⟨p, hpC, hp_dist⟩ := hck_bound k hne x
    have hfp : f p = A k p := heq k ⟨Set.mem_univ p, hpC⟩
    have hdiff : A k x - f x ≤ 2 * K * ‖x - p‖ := by
      have h1 : A k x - A k p ≤ K * ‖x - p‖ := (le_abs_self _).trans (hA_lip k x p)
      have h2 : f p - f x ≤ K * ‖x - p‖ := by
        have := (le_abs_self (f p - f x)).trans (hf_lip p x)
        rwa [norm_sub_rev] at this
      linarith
    have hbound : 2 * K * ‖x - p‖ ≤ M k * ∑ j : Fin (r k), max 0 (⟪a k j, x⟫ - b k j) := by
      dsimp [M]
      rw [mul_assoc (2 * K)]
      exact mul_le_mul_of_nonneg_left hp_dist (by linarith)
    linarith

/-- Every CPWL function `f : EuclideanSpace ℝ (Fin n) → ℝ` is representable by an $n$-order hinging
hyperplane ($n$-HH) model. -/
theorem IsCPWL.isOrderHH {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsCPWL f) :
    IsOrderHH n f := by
  obtain ⟨m, I, hI, r, u, d, hfeq⟩ := hf.exists_max_min_affine
  have hHH := isOrderHH_finset_sup'_inf'_affine I hI
    (fun k ↦ (Finset.univ : Finset (Finset (Fin (r k)))))
    (fun _ ↦ Finset.univ_nonempty) u d
  convert hHH using 1
  funext x
  exact hfeq x

/-- Universal representation power of $n$-order hinging hyperplanes (Wang and Sun (2005),
Theorem 1.3): for any `n : ℕ` and any CPWL function
`f : EuclideanSpace ℝ (Fin n) → ℝ`, there exists an $n$-HH model `g` which exactly represents
`f`. -/
theorem exists_orderHH_eq_of_isCPWL
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsCPWL f) :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ, IsOrderHH n g ∧ g = f :=
  ⟨f, hf.isOrderHH, rfl⟩

/-- Exact characterization of CPWL functions on `EuclideanSpace ℝ (Fin n)`: a function `f` is an
$n$-order hinging hyperplane ($n$-HH) model if and only if `f` is a CPWL function. -/
theorem isOrderHH_self_iff_isCPWL (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsOrderHH n f ↔ IsCPWL f :=
  ⟨IsOrderHH.isCPWL, IsCPWL.isOrderHH⟩

end HoffmanMaxMinAndUpperBound

end Papers.arxiv_2101_11286
