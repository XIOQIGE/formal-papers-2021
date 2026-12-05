module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Heejune Kim, "Cutoff phenomenon of the Glauber dynamics for the Ising model on complete
multipartite graphs in the high temperature regime", arXiv:2102.05279,
https://arxiv.org/abs/2102.05279. Original paper copyright (c) 2021 Heejune Kim, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2102_05279.SlowMixing

import PaperLib.LinearAlgebra.Matrix.SymmetricPerron

/-!
# Extremal Perron Weights and Spectral Perturbation Bounds

This module establishes extremal bounds, Lipschitz perturbation estimates, continuity, and
cutoff-time decay bounds for the Perron weights, critical inverse temperature, and spectral gap
parameter of the Glauber dynamics for the Ising model on complete multipartite graphs from Heejune
Kim, *Cutoff phenomenon of the Glauber dynamics for the Ising model on complete multipartite graphs
in the high temperature regime* (`arXiv:2102.05279`):

1. **Extremal Perron weights and block proportions**: `perronLeftMin`, `perronLeftMax`, and
   `partPropMin`, together with positivity, upper/lower bounds, and attainment under monotone
   proportions.
2. **Spectral perturbation and continuity**: the Lipschitz perturbation bound `abs_invBetaCr_sub_le`
   for `invBetaCr`, sequential continuity of `invBetaCr`, `perronLeftVec`, `perronLeftMin`,
   `perronLeftMax`, `partPropMin`, and `upsilon`.
3. **High-temperature characterization and eigenvalue decay**: `upsilon_pos_iff_lt_betaCrTop`, the
   $O(\log n)$ cutoff-time rounding bound `eventually_abs_cutoffTime_canonicalSizes_sub_le` for
   `canonicalSizes`, and exponential upper bounds `perronEigenvalue_le_exp` and
   `pow_perronEigenvalue_le_inv_sqrt_of_cutoffTime_le`.

## Main declarations

- `perronLeftMin`, `perronLeftMax`, `partPropMin`
- `perronLeftMax_le_one`, `perronLeftMax_eq_zero`, `perronLeftMin_eq_last`
- `abs_invBetaCr_sub_le`
- `tendsto_invBetaCr`, `tendsto_perronLeftVec`, `tendsto_perronLeftMin`, `tendsto_perronLeftMax`,
  `tendsto_partPropMin`, `tendsto_upsilon`
- `upsilon_pos_iff_lt_betaCrTop`
- `eventually_abs_cutoffTime_canonicalSizes_sub_le`
- `perronEigenvalue_le_exp`, `pow_perronEigenvalue_le_inv_sqrt_of_cutoffTime_le`

## Source correspondence

In `main.tex` (`arXiv:2102.05279`):
- Section `\label{section2}` and Section `\label{section5}`: spectral perturbation of `invBetaCr`
  and `perronLeftVec` under `canonicalSizes` rounding, unified high-temperature condition
  `upsilon_pos_iff_lt_betaCrTop`, and cutoff-time exponential eigenvalue bounds.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2102_05279

open Filter Finset Matrix
open scoped BigOperators Topology

section SpectralPerturbation

/-- Minimum coordinate $\min_{i} a_i(p)$ of the canonical $\ell^1$-normalized left Perron
eigenvector `perronLeftVec p`. -/
noncomputable def perronLeftMin {m : ℕ} (hm : 0 < m) (p : Fin m → ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (perronLeftVec p)

/-- Definitional unfolding of `perronLeftMin`. -/
theorem perronLeftMin_def {m : ℕ} (hm : 0 < m) (p : Fin m → ℝ) :
    perronLeftMin hm p = Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (perronLeftVec p) := by
  rfl

/-- Maximum coordinate $\max_{i} a_i(p)$ of the canonical $\ell^1$-normalized left Perron
eigenvector `perronLeftVec p`. -/
noncomputable def perronLeftMax {m : ℕ} (hm : 0 < m) (p : Fin m → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (perronLeftVec p)

/-- Definitional unfolding of `perronLeftMax`. -/
theorem perronLeftMax_def {m : ℕ} (hm : 0 < m) (p : Fin m → ℝ) :
    perronLeftMax hm p = Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (perronLeftVec p) := by
  rfl

/-- Minimum block proportion $\min_{i} p_i$ across all $m$ parts. -/
noncomputable def partPropMin {m : ℕ} (hm : 0 < m) (p : Fin m → ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ p

/-- Definitional unfolding of `partPropMin`. -/
theorem partPropMin_def {m : ℕ} (hm : 0 < m) (p : Fin m → ℝ) :
    partPropMin hm p = Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ p := by
  rfl

/-- `partPropMin hm p` is strictly positive whenever all coordinates of `p` are positive. -/
theorem partPropMin_pos {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ} (hp : ∀ i, 0 < p i) :
    0 < partPropMin hm p :=
  (Finset.lt_inf'_iff _).mpr fun i _ ↦ hp i

/-- `partPropMin hm p` bounds every coordinate `p i` from below. -/
theorem partPropMin_le {m : ℕ} (hm : 0 < m) (p : Fin m → ℝ) (i : Fin m) :
    partPropMin hm p ≤ p i :=
  Finset.inf'_le _ (Finset.mem_univ i)

/-- `perronLeftMin hm p` is strictly positive whenever all coordinates of `p` are positive. -/
theorem perronLeftMin_pos {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ} (hp : ∀ i, 0 < p i) :
    0 < perronLeftMin hm p :=
  (Finset.lt_inf'_iff _).mpr fun i _ ↦ perronLeftVec_pos hp i

/-- `perronLeftMin hm p` bounds every Perron weight `perronLeftVec p i` from below. -/
theorem perronLeftMin_le {m : ℕ} (hm : 0 < m) (p : Fin m → ℝ) (i : Fin m) :
    perronLeftMin hm p ≤ perronLeftVec p i :=
  Finset.inf'_le _ (Finset.mem_univ i)

/-- Every Perron weight `perronLeftVec p i` is bounded above by `perronLeftMax hm p`. -/
theorem le_perronLeftMax {m : ℕ} (hm : 0 < m) (p : Fin m → ℝ) (i : Fin m) :
    perronLeftVec p i ≤ perronLeftMax hm p :=
  Finset.le_sup' (perronLeftVec p) (Finset.mem_univ i)

/-- `perronLeftMax hm p` is strictly positive whenever all coordinates of `p` are positive. -/
theorem perronLeftMax_pos {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ} (hp : ∀ i, 0 < p i) :
    0 < perronLeftMax hm p :=
  (perronLeftVec_pos hp ⟨0, hm⟩).trans_le (le_perronLeftMax hm p ⟨0, hm⟩)

/-- Since `∑ i, perronLeftVec p i = 1`, `perronLeftMax hm p ≤ 1` for strictly positive `p`. -/
theorem perronLeftMax_le_one {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ} (hp : ∀ i, 0 < p i) :
    perronLeftMax hm p ≤ 1 := by
  rw [perronLeftMax_def]
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  calc perronLeftVec p i
      ≤ ∑ j : Fin m, perronLeftVec p j :=
        Finset.single_le_sum (fun j _ ↦ (perronLeftVec_pos hp j).le) (Finset.mem_univ i)
    _ = 1 := sum_perronLeftVec_eq_one hm hp

/-- When `p` is monotone (`p 0 ≤ ... ≤ p (m - 1)`), `perronLeftMax hm p` is attained at index `0`.
-/
theorem perronLeftMax_eq_zero {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ} (hp : ∀ i, 0 < p i)
    (hmono : Monotone p) :
    perronLeftMax hm p = perronLeftVec p ⟨0, hm⟩ := by
  have : NeZero m := ⟨hm.ne'⟩
  refine le_antisymm ?_ (le_perronLeftMax hm p ⟨0, hm⟩)
  rw [perronLeftMax_def]
  refine Finset.sup'_le _ _ fun i _ ↦ ?_
  exact antitone_perronLeftVec hp hmono (Fin.zero_le i)

/-- When `p` is monotone (`p 0 ≤ ... ≤ p (m - 1)`), `perronLeftMin hm p` is attained at index
`m - 1`. -/
theorem perronLeftMin_eq_last {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ} (hp : ∀ i, 0 < p i)
    (hmono : Monotone p) :
    perronLeftMin hm p = perronLeftVec p ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := by
  refine le_antisymm (perronLeftMin_le hm p _) ?_
  rw [perronLeftMin_def]
  refine Finset.le_inf' _ _ fun i _ ↦ ?_
  have hle : i ≤ (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : Fin m) := by
    change i.1 ≤ m - 1
    have := i.2
    omega
  exact antitone_perronLeftVec hp hmono hle

/-- **Lipschitz perturbation bound for `invBetaCr`**: for strictly positive vectors `p, p'` with
`∀ i, |p' i - p i| ≤ δ` (`0 ≤ δ`),
$$|\mathrm{invBetaCr}(p') - \mathrm{invBetaCr}(p)| \le \frac{\delta}{\min_i a_i(p)}.$$ -/
theorem abs_invBetaCr_sub_le {m : ℕ} (hm : 0 < m) {p p' : Fin m → ℝ}
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, 0 < p' i) {δ : ℝ} (hδ : 0 ≤ δ)
    (hdiff : ∀ i, |p' i - p i| ≤ δ) :
    |invBetaCr p' - invBetaCr p| ≤ δ / perronLeftMin hm p := by
  have hamin_pos : 0 < perronLeftMin hm p := perronLeftMin_pos hm hp
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm2
  · rw [invBetaCr_eq_zero_of_one p', invBetaCr_eq_zero_of_one p, sub_self, abs_zero]
    exact div_nonneg hδ hamin_pos.le
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have hM' := isIrreducible_interactionMatrix hm2 hp'
    obtain ⟨s, hs_pos, w, hw_pos, hM'w⟩ := hM'.exists_mulVec_eq_smul
    have hs_eq : invBetaCr p' = s := by
      rw [invBetaCr_def]
      exact Matrix.perronRoot_eq_of_isIrreducible_mulVec hM' hs_pos.le hw_pos hM'w
    subst hs_eq
    set a := perronLeftVec p
    have ha_eig := perronLeftVec_vecMul_interactionMatrix hm hp
    have hcoord (j : Fin m) :
        |(a ᵥ* interactionMatrix p') j - invBetaCr p * a j| ≤
          (δ / perronLeftMin hm p) * a j := by
      have hj_eq : (a ᵥ* interactionMatrix p') j - invBetaCr p * a j =
          ∑ i : Fin m, a i * (if i = j then 0 else p' i - p i) := by
        have ha_j := congrFun ha_eig j
        simp only [Matrix.vecMul, dotProduct, interactionMatrix_apply, Pi.smul_apply,
          smul_eq_mul] at ha_j ⊢
        rw [← ha_j, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> ring
      rw [hj_eq]
      calc |∑ i : Fin m, a i * (if i = j then 0 else p' i - p i)|
          ≤ ∑ i : Fin m, |a i * (if i = j then 0 else p' i - p i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin m, a i * δ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul, abs_of_pos (perronLeftVec_pos hp i)]
            refine mul_le_mul_of_nonneg_left ?_ (perronLeftVec_pos hp i).le
            split_ifs
            · simpa using hδ
            · exact hdiff i
        _ = δ := by rw [← Finset.sum_mul, sum_perronLeftVec_eq_one hm hp, one_mul]
        _ = (δ / perronLeftMin hm p) * perronLeftMin hm p :=
            (div_mul_cancel₀ δ hamin_pos.ne').symm
        _ ≤ (δ / perronLeftMin hm p) * a j :=
            mul_le_mul_of_nonneg_left (perronLeftMin_le hm p j) (div_nonneg hδ hamin_pos.le)
    have haw_pos : 0 < a ⬝ᵥ w :=
      Finset.sum_pos (fun j _ ↦ mul_pos (perronLeftVec_pos hp j) (hw_pos j)) Finset.univ_nonempty
    have hdot_eq : (invBetaCr p' - invBetaCr p) * (a ⬝ᵥ w) =
        ∑ j : Fin m, ((a ᵥ* interactionMatrix p') j - invBetaCr p * a j) * w j := by
      have h1 : (a ᵥ* interactionMatrix p') ⬝ᵥ w = invBetaCr p' * (a ⬝ᵥ w) := by
        rw [← Matrix.dotProduct_mulVec, hM'w, dotProduct_smul, smul_eq_mul]
      calc (invBetaCr p' - invBetaCr p) * (a ⬝ᵥ w)
          = (a ᵥ* interactionMatrix p') ⬝ᵥ w - invBetaCr p * (a ⬝ᵥ w) := by linarith
        _ = ∑ j : Fin m, ((a ᵥ* interactionMatrix p') j - invBetaCr p * a j) * w j := by
            simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hmul_le : |invBetaCr p' - invBetaCr p| * (a ⬝ᵥ w) ≤
        (δ / perronLeftMin hm p) * (a ⬝ᵥ w) := by
      calc |invBetaCr p' - invBetaCr p| * (a ⬝ᵥ w)
          = |(invBetaCr p' - invBetaCr p) * (a ⬝ᵥ w)| := by
            rw [abs_mul, abs_of_pos haw_pos]
        _ = |∑ j : Fin m, ((a ᵥ* interactionMatrix p') j - invBetaCr p * a j) * w j| := by
            rw [hdot_eq]
        _ ≤ ∑ j : Fin m, |((a ᵥ* interactionMatrix p') j - invBetaCr p * a j) * w j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin m, ((δ / perronLeftMin hm p) * a j) * w j := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, abs_of_pos (hw_pos j)]
            exact mul_le_mul_of_nonneg_right (hcoord j) (hw_pos j).le
        _ = (δ / perronLeftMin hm p) * (a ⬝ᵥ w) := by
            simp only [dotProduct, Finset.mul_sum, mul_assoc]
    exact le_of_mul_le_mul_right hmul_le haw_pos

/-- Continuity of `invBetaCr` along any family `q` converging coordinatewise to a strictly positive
vector `p`. -/
theorem tendsto_invBetaCr {α : Type*} {l : Filter α} {m : ℕ} {p : Fin m → ℝ}
    {q : α → Fin m → ℝ} (hp : ∀ i, 0 < p i)
    (hq : ∀ i, Tendsto (fun r ↦ q r i) l (𝓝 (p i))) :
    Tendsto (fun r ↦ invBetaCr (q r)) l (𝓝 (invBetaCr p)) := by
  by_cases hm0 : m = 0
  · subst hm0
    have hconst : ∀ r, invBetaCr (q r) = invBetaCr p := fun r ↦ by
      congr 1; ext i; exact i.elim0
    simp_rw [hconst]
    exact tendsto_const_nhds
  · have hm : 0 < m := Nat.pos_of_ne_zero hm0
    have hamin_pos : 0 < perronLeftMin hm p := perronLeftMin_pos hm hp
    rw [Metric.tendsto_nhds]
    intro ε hε
    set δ : ℝ := ε * perronLeftMin hm p / 2
    have hδ_pos : 0 < δ := half_pos (mul_pos hε hamin_pos)
    have hev_pos : ∀ᶠ r in l, ∀ i : Fin m, 0 < q r i :=
      Filter.eventually_all.mpr fun i ↦ (hq i).eventually (Ioi_mem_nhds (hp i))
    have hev_dist : ∀ᶠ r in l, ∀ i : Fin m, |q r i - p i| ≤ δ :=
      Filter.eventually_all.mpr fun i ↦ by
        filter_upwards [Metric.tendsto_nhds.mp (hq i) δ hδ_pos] with r hr
        rw [Real.dist_eq] at hr
        exact hr.le
    filter_upwards [hev_pos, hev_dist] with r hr_pos hr_dist
    rw [Real.dist_eq]
    calc |invBetaCr (q r) - invBetaCr p|
        ≤ δ / perronLeftMin hm p := abs_invBetaCr_sub_le hm hp hr_pos hδ_pos.le hr_dist
      _ = ε / 2 := by dsimp only [δ]; field_simp [hamin_pos.ne']
      _ < ε := half_lt_self hε

/-- Coordinatewise continuity of `perronLeftVec` along any family `q` converging to a strictly
positive vector `p`. -/
theorem tendsto_perronLeftVec {α : Type*} {l : Filter α} {m : ℕ} {p : Fin m → ℝ}
    {q : α → Fin m → ℝ} (hp : ∀ i, 0 < p i)
    (hq : ∀ i, Tendsto (fun r ↦ q r i) l (𝓝 (p i))) (i : Fin m) :
    Tendsto (fun r ↦ perronLeftVec (q r) i) l (𝓝 (perronLeftVec p i)) := by
  have hm : 0 < m := Fin.pos i
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hinv := tendsto_invBetaCr hp hq
  have hterm : ∀ j : Fin m,
      Tendsto (fun r ↦ (invBetaCr (q r) + q r j)⁻¹) l (𝓝 ((invBetaCr p + p j)⁻¹)) :=
    fun j ↦ (hinv.add (hq j)).inv₀ (add_pos_of_nonneg_of_pos (invBetaCr_nonneg p) (hp j)).ne'
  have hsum : Tendsto (fun r ↦ ∑ j : Fin m, (invBetaCr (q r) + q r j)⁻¹) l
      (𝓝 (∑ j : Fin m, (invBetaCr p + p j)⁻¹)) :=
    tendsto_finsetSum _ fun j _ ↦ hterm j
  have hden_pos : 0 < ∑ j : Fin m, (invBetaCr p + p j)⁻¹ :=
    Finset.sum_pos (fun j _ ↦ inv_pos.mpr (add_pos_of_nonneg_of_pos (invBetaCr_nonneg p) (hp j)))
      Finset.univ_nonempty
  simp_rw [perronLeftVec_def]
  exact (hterm i).div hsum hden_pos.ne'

private lemma tendsto_finset_inf' {α ι : Type*} {l : Filter α} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → α → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun r ↦ s.inf' hs (fun i ↦ f i r)) l (𝓝 (s.inf' hs g)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    simp_rw [Finset.inf'_cons ht]
    exact (hf a (Finset.mem_cons_self a t)).min
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma tendsto_finset_sup' {α ι : Type*} {l : Filter α} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → α → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun r ↦ s.sup' hs (fun i ↦ f i r)) l (𝓝 (s.sup' hs g)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    simp_rw [Finset.sup'_cons ht]
    exact (hf a (Finset.mem_cons_self a t)).max
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Continuity of `perronLeftMin` along any family `q` converging to a strictly positive `p`. -/
theorem tendsto_perronLeftMin {α : Type*} {l : Filter α} {m : ℕ} (hm : 0 < m)
    {p : Fin m → ℝ} {q : α → Fin m → ℝ} (hp : ∀ i, 0 < p i)
    (hq : ∀ i, Tendsto (fun r ↦ q r i) l (𝓝 (p i))) :
    Tendsto (fun r ↦ perronLeftMin hm (q r)) l (𝓝 (perronLeftMin hm p)) := by
  simp_rw [perronLeftMin_def]
  exact tendsto_finset_inf' _ fun i _ ↦ tendsto_perronLeftVec hp hq i

/-- Continuity of `perronLeftMax` along any family `q` converging to a strictly positive `p`. -/
theorem tendsto_perronLeftMax {α : Type*} {l : Filter α} {m : ℕ} (hm : 0 < m)
    {p : Fin m → ℝ} {q : α → Fin m → ℝ} (hp : ∀ i, 0 < p i)
    (hq : ∀ i, Tendsto (fun r ↦ q r i) l (𝓝 (p i))) :
    Tendsto (fun r ↦ perronLeftMax hm (q r)) l (𝓝 (perronLeftMax hm p)) := by
  simp_rw [perronLeftMax_def]
  exact tendsto_finset_sup' _ fun i _ ↦ tendsto_perronLeftVec hp hq i

/-- Continuity of `partPropMin` along any family `q` converging coordinatewise to `p`. -/
theorem tendsto_partPropMin {α : Type*} {l : Filter α} {m : ℕ} (hm : 0 < m)
    {p : Fin m → ℝ} {q : α → Fin m → ℝ}
    (hq : ∀ i, Tendsto (fun r ↦ q r i) l (𝓝 (p i))) :
    Tendsto (fun r ↦ partPropMin hm (q r)) l (𝓝 (partPropMin hm p)) := by
  simp_rw [partPropMin_def]
  exact tendsto_finset_inf' _ fun i _ ↦ hq i

/-- Continuity of `upsilon` along any family `q` converging to a strictly positive `p`. -/
theorem tendsto_upsilon {α : Type*} {l : Filter α} {m : ℕ} {p : Fin m → ℝ}
    {q : α → Fin m → ℝ} (hp : ∀ i, 0 < p i)
    (hq : ∀ i, Tendsto (fun r ↦ q r i) l (𝓝 (p i))) (β : ℝ) :
    Tendsto (fun r ↦ upsilon (q r) β) l (𝓝 (upsilon p β)) := by
  simp_rw [upsilon_def]
  exact tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_invBetaCr hp hq))

/-- Unified high-temperature characterization across both `m = 1` (`betaCrTop p = ⊤`,
`upsilon p β = 1`) and `2 ≤ m` (`betaCrTop p = betaCr p`):
for `0 < m` and strictly positive `p`, `0 < upsilon p β ↔ (β : WithTop ℝ) < betaCrTop p`. -/
theorem upsilon_pos_iff_lt_betaCrTop {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ}
    (hp : ∀ i, 0 < p i) (β : ℝ) :
    0 < upsilon p β ↔ (β : WithTop ℝ) < betaCrTop p := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm2
  · rw [upsilon_eq_one_of_one p β, betaCrTop_of_one p]
    exact ⟨fun _ ↦ WithTop.coe_lt_top β, fun _ ↦ zero_lt_one⟩
  · rw [upsilon_pos_iff_lt_betaCr hm2 hp β, betaCrTop_of_two_le hm2 p, WithTop.coe_lt_coe]

/-- **Integer block-rounding perturbation of `cutoffTime`**: for `0 < m`, strictly positive
proportions `p` summing to `1`, and `0 < upsilon p β`, the cutoff time associated with
`partProp (canonicalSizes p n)` differs from `cutoffTime p β n` by $O(\log n)$ as $n \to \infty$. -/
theorem eventually_abs_cutoffTime_canonicalSizes_sub_le {m : ℕ} (hm : 0 < m)
    {p : Fin m → ℝ} (hp : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1)
    {β : ℝ} (hυ : 0 < upsilon p β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      |cutoffTime (partProp (canonicalSizes p n)) β n - cutoffTime p β n| ≤
        C * Real.log (n : ℝ) := by
  have hp_nn : ∀ i, 0 ≤ p i := fun i ↦ (hp i).le
  have hamin_pos : 0 < perronLeftMin hm p := perronLeftMin_pos hm hp
  set C : ℝ := |β| * (m : ℝ) / (perronLeftMin hm p * upsilon p β ^ 2)
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC_nn, ?_⟩
  have htend_υ : Tendsto (fun n : ℕ ↦ upsilon (partProp (canonicalSizes p n)) β)
      atTop (𝓝 (upsilon p β)) :=
    tendsto_upsilon hp (fun i ↦ tendsto_partProp_canonicalSizes hp_nn hp_sum i) β
  have hev_υ : ∀ᶠ n : ℕ in atTop, upsilon p β / 2 ≤ upsilon (partProp (canonicalSizes p n)) β :=
    htend_υ.eventually (Ici_mem_nhds (half_lt_self hυ))
  filter_upwards [eventually_ge_atTop 1, eventually_canonicalSizes_pos hp hp_sum, hev_υ]
    with n hn1 hcan_pos hυ_n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  set pn : Fin m → ℝ := partProp (canonicalSizes p n)
  have hpn_pos : ∀ i, 0 < pn i := fun i ↦ partProp_pos (hcan_pos i)
  have hυ_n_pos : 0 < upsilon pn β := lt_of_lt_of_le (half_pos hυ) hυ_n
  have hdiff_p : ∀ i, |pn i - p i| ≤ (m : ℝ) / (n : ℝ) :=
    abs_partProp_canonicalSizes_sub_le hp_nn hp_sum (by omega)
  have hinv_le : |invBetaCr pn - invBetaCr p| ≤ ((m : ℝ) / (n : ℝ)) / perronLeftMin hm p :=
    abs_invBetaCr_sub_le hm hp hpn_pos (by positivity) hdiff_p
  have hυ_diff : upsilon p β - upsilon pn β = β * (invBetaCr pn - invBetaCr p) := by
    rw [upsilon_def, upsilon_def]; ring
  have hcut_diff : cutoffTime pn β n - cutoffTime p β n =
      ((upsilon p β - upsilon pn β) * (n : ℝ) / (2 * upsilon pn β * upsilon p β)) *
        Real.log (n : ℝ) := by
    rw [cutoffTime_def, cutoffTime_def]
    have h1 : upsilon pn β ≠ 0 := hυ_n_pos.ne'
    have h2 : upsilon p β ≠ 0 := hυ.ne'
    field_simp [h1, h2]
  rw [hcut_diff, hυ_diff, abs_mul, abs_of_nonneg hlog_nn]
  refine mul_le_mul_of_nonneg_right ?_ hlog_nn
  have hnum_le : |β * (invBetaCr pn - invBetaCr p) * (n : ℝ)| ≤
      |β| * (m : ℝ) / perronLeftMin hm p := by
    rw [abs_mul, abs_mul, abs_of_pos hn_pos, mul_assoc]
    calc |β| * (|invBetaCr pn - invBetaCr p| * (n : ℝ))
        ≤ |β| * ((((m : ℝ) / (n : ℝ)) / perronLeftMin hm p) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hinv_le hn_pos.le) (abs_nonneg β)
      _ = |β| * (m : ℝ) / perronLeftMin hm p := by
          field_simp [hn_pos.ne', hamin_pos.ne']
  have hden_ge : upsilon p β ^ 2 ≤ 2 * upsilon pn β * upsilon p β := by nlinarith
  have hden_pos : 0 < 2 * upsilon pn β * upsilon p β := by positivity
  rw [abs_div, abs_of_pos hden_pos]
  calc |β * (invBetaCr pn - invBetaCr p) * (n : ℝ)| / (2 * upsilon pn β * upsilon p β)
      ≤ (|β| * (m : ℝ) / perronLeftMin hm p) / (2 * upsilon pn β * upsilon p β) :=
        div_le_div_of_nonneg_right hnum_le hden_pos.le
    _ ≤ (|β| * (m : ℝ) / perronLeftMin hm p) / upsilon p β ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hυ) hden_ge
    _ = C := by dsimp only [C]; rw [div_div]

/-- Elementary exponential upper bound `g_n = 1 - υ / n ≤ exp (-υ / n)` for `perronEigenvalue`. -/
theorem perronEigenvalue_le_exp {m : ℕ} (p : Fin m → ℝ) (n : ℕ) (β : ℝ) :
    perronEigenvalue p n β ≤ Real.exp (-upsilon p β / (n : ℝ)) := by
  rw [perronEigenvalue_eq_one_sub_upsilon_div]
  have h := Real.add_one_le_exp (-upsilon p β / (n : ℝ))
  rw [neg_div] at h ⊢
  linarith

/-- At any step `t : ℕ` with `cutoffTime p β n ≤ t` (`1 ≤ n`, `0 ≤ β`, `0 < upsilon p β`),
`perronEigenvalue p n β ^ t ≤ 1 / √n`. -/
theorem pow_perronEigenvalue_le_inv_sqrt_of_cutoffTime_le {m : ℕ} {p : Fin m → ℝ}
    {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ : 0 ≤ β) (hυ : 0 < upsilon p β)
    {t : ℕ} (ht : cutoffTime p β n ≤ (t : ℝ)) :
    perronEigenvalue p n β ^ t ≤ 1 / Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hg_nn : 0 ≤ perronEigenvalue p n β := perronEigenvalue_nonneg p hn hβ
  have hexp_le : -(t : ℝ) * upsilon p β / (n : ℝ) ≤ -Real.log (n : ℝ) / 2 := by
    have hmul := mul_le_mul_of_nonneg_right ht (div_nonneg hυ.le hn_pos.le)
    rw [cutoffTime_def] at hmul
    have hsimp : (1 / (2 * upsilon p β)) * (n : ℝ) * Real.log (n : ℝ) *
        (upsilon p β / (n : ℝ)) = Real.log (n : ℝ) / 2 := by
      field_simp [hυ.ne', hn_pos.ne']
    rw [hsimp, mul_div_assoc'] at hmul
    rw [neg_mul, neg_div, neg_div, neg_le_neg_iff]
    exact hmul
  have hexp_sqrt : Real.exp (-Real.log (n : ℝ) / 2) = 1 / Real.sqrt (n : ℝ) := by
    have hsq : Real.exp (Real.log (n : ℝ) / 2) = Real.sqrt (n : ℝ) := by
      refine ((Real.sqrt_eq_iff_eq_sq hn_pos.le (Real.exp_pos _).le).mpr ?_).symm
      rw [sq, ← Real.exp_add, add_halves, Real.exp_log hn_pos]
    rw [show -Real.log (n : ℝ) / 2 = -(Real.log (n : ℝ) / 2) by ring, Real.exp_neg, hsq, one_div]
  calc perronEigenvalue p n β ^ t
      ≤ Real.exp (-upsilon p β / (n : ℝ)) ^ t :=
        pow_le_pow_left₀ hg_nn (perronEigenvalue_le_exp p n β) t
    _ = Real.exp (-(t : ℝ) * upsilon p β / (n : ℝ)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-Real.log (n : ℝ) / 2) := Real.exp_le_exp.mpr hexp_le
    _ = 1 / Real.sqrt (n : ℝ) := hexp_sqrt

end SpectralPerturbation

end Papers.arxiv_2102_05279
