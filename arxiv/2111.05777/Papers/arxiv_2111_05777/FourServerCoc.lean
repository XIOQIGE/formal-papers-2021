module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ellen Cardinaels, Sem Borst, Johan S. H.
   van Leeuwaarden, "Power-of-two sampling in redundancy systems: the impact of assignment
   constraints", arXiv:2111.05777, https://arxiv.org/abs/2111.05777. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05777.PowerOfD
public import Papers.arxiv_2111_05777.RingPolicy

/-!
# Four-Server Cancel-on-Completion Stationary Queue-Length Closed Forms

This module derives the exact stationary queue-length distributions for four-server redundancy
cancel-on-completion (c.o.c.) systems under the classical uniform complete-graph policy, the
heterogeneous ring policy with parameter $\varepsilon$, and the homogeneous ring policy
(`arXiv:2111.05777v2`), verified under standard Lean axioms.

## Main declarations

* `alphaCoeff_uniformPolicy_four_eq_completeHomogPoly`,
  `cocQueuePMF_uniformPolicy_eq_hyperCocQueuePMF`,
  `cocQueuePMF_uniformPolicy_four_zero_toReal`,
  `cocQueuePMF_uniformPolicy_four_toReal`: complete homogeneous polynomial representation,
  bridge to `hyperCocQueuePMF`, empty-system probability, and partial-fraction stationary law for
  the four-server uniform complete graph.
* `alphaCoeff_hetRingPolicy_four_eq_completeHomogPoly`,
  `cocNormConst_hetRingPolicy_four_eq`,
  `cocQueuePMF_hetRingPolicy_four_zero_toReal`,
  `cocQueuePMF_hetRingPolicy_four_eq_completeHomogPoly`: exact permutation-averaged complete
  homogeneous polynomial representation for all $\varepsilon \in \mathbb{R}$ and nonsingular
  stationary law for all $\varepsilon \in [0, 1]$.
* `cocQueuePMF_hetRingPolicy_four_toReal`,
  `cocQueuePMF_hetRingPolicy_four_one_third_toReal`,
  `cocQueuePMF_hetRingPolicy_four_two_thirds_toReal`,
  `hetRing_four_partial_fraction_discrepancy_at_one_third`: generic partial-fraction expansion for
  $\varepsilon \in (0, 1) \setminus \{1 / 3, 2 / 3\}$, confluent double-root closed forms at the
  resonance points $\varepsilon = 1 / 3$ and $\varepsilon = 2 / 3$, and counterexample witnessing
  the removable pole at $\varepsilon = 1 / 3$.
* `cocQueuePMF_homRingPolicy_four_zero_toReal`,
  `cocQueuePMF_homRingPolicy_four_toReal`: stationary queue-length distribution for the
  four-server homogeneous ring ($\varepsilon = 1 / 2$).

## Source correspondence

Source file: `redundancy_systems_light_traffic_arxiv.tex`
(`arXiv:2111.05777v2`):

* Subsection 3.1 & Appendix A.1:
  `alphaCoeff_uniformPolicy_four_eq_completeHomogPoly`,
  `cocQueuePMF_uniformPolicy_eq_hyperCocQueuePMF`,
  `cocQueuePMF_uniformPolicy_four_zero_toReal`, `cocQueuePMF_uniformPolicy_four_toReal`.
* Subsection 3.1 & Appendix A.1:
  `alphaCoeff_hetRingPolicy_four_eq_completeHomogPoly`,
  `cocQueuePMF_hetRingPolicy_four_zero_toReal`,
  `cocQueuePMF_hetRingPolicy_four_eq_completeHomogPoly`,
  `cocQueuePMF_hetRingPolicy_four_toReal`,
  `cocQueuePMF_hetRingPolicy_four_one_third_toReal`,
  `cocQueuePMF_hetRingPolicy_four_two_thirds_toReal`,
  `cocQueuePMF_homRingPolicy_four_zero_toReal`, `cocQueuePMF_homRingPolicy_four_toReal`.

## Formalization Notes

In `\label{lem:heterogen_ring4}`, the four-term simple-pole
partial-fraction expansion is stated for all $\varepsilon \in (0, 1)$, but at
$\varepsilon = 1 / 3$ and $\varepsilon = 2 / 3$ the eigenvalues $(1 - \varepsilon)\rho$ or
$\varepsilon\rho$ collide with $2\rho / 3$, causing the denominators
$2 - 9\varepsilon(1 - \varepsilon)$ and $2 - 3(1 - \varepsilon)$ (or $2 - 3\varepsilon$) to vanish
(`hetRing_four_partial_fraction_discrepancy_at_one_third`). We prove the nonsingular complete
homogeneous representation on $[0, 1]$, the partial-fraction formula on
$(0, 1) \setminus \{1 / 3, 2 / 3\}$, and the exact confluent double-root closed forms at
$\varepsilon = 1 / 3$ and $\varepsilon = 2 / 3$.
-/

public section

namespace Papers.arxiv_2111_05777

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators ENNReal

/-! ### 1. Four-Server Uniform Complete Graph Stationary Law -/

section UniformFour

/-- Scaled degree-$q$ occupancy polynomial of `uniformPolicy 4` in terms of `completeHomogPoly`
at $(\rho / 3, 2\rho / 3, \rho)$. -/
theorem alphaCoeff_uniformPolicy_four_eq_completeHomogPoly (rho : ℝ) (q : ℕ) :
    (4 * rho) ^ q * alphaCoeff 4 (uniformPolicy 4) q =
      completeHomogPoly 3 q ![rho / 3, 2 * rho / 3, rho] := by
  rw [← hyperAlphaCoeff_uniformHyperPolicy_two 4 q]
  have h := mul_pow_hyperAlphaCoeff_uniformHyperPolicy (N := 4) (d := 2)
    (by decide) (by decide) rho q
  simpa only [Nat.cast_ofNat] using h.trans <| by
    congr 1; ext i; (fin_cases i <;> simp); ring

/-- For $N \ge 2$ and $0 < \lambda < \mu$, the power-of-two stationary queue-length `PMF` under
`uniformPolicy N` coincides with `hyperCocQueuePMF N 2 lam mu`. -/
theorem cocQueuePMF_uniformPolicy_eq_hyperCocQueuePMF {N : ℕ} (hN : 2 ≤ N) {lam mu : ℝ}
    (hlam : 0 < lam) (hlt : lam < mu) :
    cocQueuePMF N lam mu (uniformPolicy N) (isProbDist_uniformPolicy hN)
      ((isCocStable_uniformPolicy_iff hN (hlam.trans hlt)).mpr ⟨hlam, hlt⟩) =
      hyperCocQueuePMF N 2 lam mu (by decide) hN hlam hlt := by
  let hP := isProbDist_uniformPolicy hN
  let hStab := (isCocStable_uniformPolicy_iff hN (hlam.trans hlt)).mpr ⟨hlam, hlt⟩
  let x : Fin (N - 2 + 1) → ℝ := fun i ↦
    (lam / mu) * (((2 + i.val - 1).choose 1 : ℕ) : ℝ) / (((N - 1).choose 1 : ℕ) : ℝ)
  have hterm : ∀ k : ℕ, alphaCoeff N (uniformPolicy N) k * ((N : ℝ) * lam / mu) ^ k =
      completeHomogPoly (N - 2 + 1) k x := fun k ↦ by
    rw [mul_div_assoc (N : ℝ) lam mu, mul_comm, ← hyperAlphaCoeff_uniformHyperPolicy_two N k,
      mul_pow_hyperAlphaCoeff_uniformHyperPolicy (by decide) hN (lam / mu) k]
  have hx_lt : ∀ i : Fin (N - 2 + 1), |x i| < 1 := fun i ↦ by
    have hmu : 0 < mu := hlam.trans hlt
    have hden_pos : (0 : ℝ) < (((N - 1).choose 1 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hch_le : (((2 + i.val - 1).choose 1 : ℕ) : ℝ) ≤ (((N - 1).choose 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_le_choose 1 (by omega)
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (div_pos hlam hmu).le (Nat.cast_nonneg _))
      hden_pos.le)]
    exact ((div_le_iff₀ hden_pos).mpr
      (mul_le_mul_of_nonneg_left hch_le (div_pos hlam hmu).le)).trans_lt ((div_lt_one hmu).mpr hlt)
  have hzero : (cocQueuePMF N lam mu (uniformPolicy N) hP hStab 0).toReal =
      (hyperCocQueuePMF N 2 lam mu (by decide) hN hlam hlt 0).toReal := by
    rw [cocQueuePMF_zero_toReal, cocNormConst_def,
      tsum_cocUnnormWeight_eq_tsum_alphaCoeff hP hStab,
      hyperCocQueuePMF_uniformHyperPolicy_zero_toReal (by decide) hN hlam hlt]
    simp_rw [hterm]
    rw [(hasSum_completeHomogPoly hx_lt).tsum_eq, ← Finset.prod_inv_distrib]
    simp [x]
  ext q
  have hreal : (cocQueuePMF N lam mu (uniformPolicy N) hP hStab q).toReal =
      (hyperCocQueuePMF N 2 lam mu (by decide) hN hlam hlt q).toReal := by
    rw [cocQueuePMF_apply_toReal_eq_zero_mul_alphaCoeff, mul_assoc, hterm q, hzero,
      hyperCocQueuePMF_apply_toReal_eq_completeHomogPoly (by decide) hN hlam hlt q]
  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top (cocQueuePMF N lam mu _ hP hStab) q),
    ← ENNReal.ofReal_toReal (PMF.apply_ne_top (hyperCocQueuePMF N 2 lam mu _ hN hlam hlt) q),
    hreal]

/-- Empty-system stationary probability
$\frac{1}{9}(1 - \rho)(3 - \rho)(3 - 2\rho)$ for the four-server uniform complete graph
($\rho = \lambda / \mu$). -/
theorem cocQueuePMF_uniformPolicy_four_zero_toReal {lam mu : ℝ}
    (hlam : 0 < lam) (hlt : lam < mu) :
    (cocQueuePMF 4 lam mu (uniformPolicy 4) (isProbDist_uniformPolicy (by decide))
      ((isCocStable_uniformPolicy_iff (by decide) (hlam.trans hlt)).mpr ⟨hlam, hlt⟩) 0).toReal =
      (1 / 9 : ℝ) * (1 - lam / mu) * (3 - lam / mu) * (3 - 2 * (lam / mu)) := by
  rw [cocQueuePMF_uniformPolicy_eq_hyperCocQueuePMF (by decide) hlam hlt,
    hyperCocQueuePMF_uniformHyperPolicy_zero_toReal (by decide) (by decide) hlam hlt]
  change (∏ i : Fin 3, (1 - (lam / mu) * (((2 + i.val - 1).choose 1 : ℕ) : ℝ) /
    (((3 : ℕ).choose 1 : ℕ) : ℝ))) = _
  rw [Fin.prod_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.choose_one_right, Nat.cast_ofNat]
  ring

/-- Closed-form stationary queue-length distribution for the four-server uniform complete graph:
for $0 < \lambda < \mu$ and all $q \in \mathbb{N}$,
$\mathbb{P}\{Q^*_4 = q\} = \frac{1}{9}(1 - \rho)(3 - \rho)(3 - 2\rho)
  \{-4(2\rho / 3)^q + \frac{1}{2}(\rho / 3)^q + \frac{9}{2}\rho^q\}$ with $\rho = \lambda / \mu$. -/
theorem cocQueuePMF_uniformPolicy_four_toReal {lam mu : ℝ}
    (hlam : 0 < lam) (hlt : lam < mu) (q : ℕ) :
    (cocQueuePMF 4 lam mu (uniformPolicy 4) (isProbDist_uniformPolicy (by decide))
      ((isCocStable_uniformPolicy_iff (by decide) (hlam.trans hlt)).mpr ⟨hlam, hlt⟩) q).toReal =
      (1 / 9 : ℝ) * (1 - lam / mu) * (3 - lam / mu) * (3 - 2 * (lam / mu)) *
        (-4 * (2 * (lam / mu) / 3) ^ q + (1 / 2 : ℝ) * ((lam / mu) / 3) ^ q +
          (9 / 2 : ℝ) * (lam / mu) ^ q) := by
  set ρ := lam / mu
  have hrho : 0 < ρ := div_pos hlam (hlam.trans hlt)
  rw [cocQueuePMF_apply_toReal_eq_zero_mul_alphaCoeff,
    cocQueuePMF_uniformPolicy_four_zero_toReal hlam hlt]
  simp only [Nat.cast_ofNat]
  rw [show (4 : ℝ) * lam / mu = 4 * ρ by ring, mul_assoc,
    mul_comm (alphaCoeff 4 (uniformPolicy 4) q),
    alphaCoeff_uniformPolicy_four_eq_completeHomogPoly ρ q]
  congr 1
  have hab : ρ / 3 ≠ 2 * ρ / 3 := by linarith
  have hac : ρ / 3 ≠ ρ := by linarith
  have hbc : 2 * ρ / 3 ≠ ρ := by linarith
  rw [completeHomogPoly_three_distinct hab hac hbc q,
    show (ρ / 3) ^ 2 / ((ρ / 3 - 2 * ρ / 3) * (ρ / 3 - ρ)) = 1 / 2 by
      field_simp [sub_ne_zero.mpr hab, sub_ne_zero.mpr hac]; ring,
    show (2 * ρ / 3) ^ 2 / ((2 * ρ / 3 - ρ / 3) * (2 * ρ / 3 - ρ)) = -4 by
      field_simp [sub_ne_zero.mpr hab.symm, sub_ne_zero.mpr hbc]; ring,
    show ρ ^ 2 / ((ρ - ρ / 3) * (ρ - 2 * ρ / 3)) = 9 / 2 by
      field_simp [sub_ne_zero.mpr hac.symm, sub_ne_zero.mpr hbc.symm]; ring]
  ring

end UniformFour

/-! ### 2. Four-Server Heterogeneous and Homogeneous Ring Closed Forms -/

section HetRingFour

/-- For $\varepsilon \in [0, 1]$, `hetRingPolicy 4 eps` is a probability distribution on
`ServerPair 4`. -/
theorem isProbDist_hetRingPolicy_four_of_mem_Icc {eps : ℝ} (heps : eps ∈ Set.Icc (0 : ℝ) 1) :
    IsProbDist (hetRingPolicy 4 eps) :=
  isProbDist_hetRingPolicy (by decide) (by decide) heps

private lemma sum_hetRingPolicy_four_subset (eps : ℝ) (T : Finset (Fin 4)) :
    (∑ e ∈ Finset.univ.filter (fun e : ServerPair 4 ↦ pairServers e ⊆ T),
        hetRingPolicy 4 eps e) =
      (if (0 : Fin 4) ∈ T ∧ (1 : Fin 4) ∈ T then (1 - eps) / 2 else 0) +
        (if (1 : Fin 4) ∈ T ∧ (2 : Fin 4) ∈ T then eps / 2 else 0) +
        (if (2 : Fin 4) ∈ T ∧ (3 : Fin 4) ∈ T then (1 - eps) / 2 else 0) +
        (if (3 : Fin 4) ∈ T ∧ (0 : Fin 4) ∈ T then eps / 2 else 0) := by
  rw [Finset.sum_filter]
  have hmem : ∀ e : ServerPair 4,
      (if pairServers e ⊆ T then hetRingPolicy 4 eps e else 0) =
      ∑ k : Fin 4,
        if ringEdge (by decide) k = e then
          if pairServers e ⊆ T then
            if Even k.val then (1 - eps) * (2 / (4 : ℝ)) else eps * (2 / (4 : ℝ))
          else 0
        else 0 := fun e ↦ by
    simp only [hetRingPolicy_def, show (3 : ℕ) ≤ 4 by decide, ↓reduceDIte]
    by_cases hsub : pairServers e ⊆ T <;> simp [hsub]
  simp_rw [hmem]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, pairServers_ringEdge,
    Finset.insert_subset_iff, Finset.singleton_subset_iff]
  rw [Fin.sum_univ_four]
  have h0 : ringSucc (0 : Fin 4) = 1 := Fin.ext (by simp [val_ringSucc])
  have h1 : ringSucc (1 : Fin 4) = 2 := Fin.ext (by simp [val_ringSucc])
  have h2 : ringSucc (2 : Fin 4) = 3 := Fin.ext (by simp [val_ringSucc])
  have h3 : ringSucc (3 : Fin 4) = 0 := Fin.ext (by simp [val_ringSucc])
  simp only [h0, h1, h2, h3, show Even (0 : Fin 4).val by decide,
    show ¬ Even (1 : Fin 4).val by decide, show Even (2 : Fin 4).val by decide,
    show ¬ Even (3 : Fin 4).val by decide, ↓reduceIte]
  split_ifs <;> ring

private lemma hetRing_tailCoord_zero (eps : ℝ) (π : Equiv.Perm (Fin 4)) :
    (∑ e ∈ Finset.univ.filter (fun e : ServerPair 4 ↦ pairServers e ⊆ tailFinset π 0),
        hetRingPolicy 4 eps e) / ((4 - (0 : Fin 4).val : ℕ) : ℝ) = 1 / 4 := by
  rw [tailFinset_zero π, sum_hetRingPolicy_four_subset]
  simp only [Finset.mem_univ, and_self, ↓reduceIte, Fin.val_zero, Nat.sub_zero, Nat.cast_ofNat]
  ring

private lemma hetRing_tailCoord_one (eps : ℝ) (π : Equiv.Perm (Fin 4)) :
    (∑ e ∈ Finset.univ.filter (fun e : ServerPair 4 ↦ pairServers e ⊆ tailFinset π 1),
        hetRingPolicy 4 eps e) / ((4 - (1 : Fin 4).val : ℕ) : ℝ) = 1 / 6 := by
  have hmem : ∀ v : Fin 4, v ∈ tailFinset π 1 ↔ v ≠ π 0 := fun v ↦ by
    rw [mem_tailFinset]
    refine ⟨fun h heq ↦ absurd (by rwa [heq, π.symm_apply_apply] at h) (by decide), fun hne ↦ ?_⟩
    exact Fin.le_iff_val_le_val.mpr (Nat.one_le_iff_ne_zero.mpr fun hv ↦
      hne (by rw [← (Fin.ext hv : π.symm v = 0), π.apply_symm_apply]))
  rw [sum_hetRingPolicy_four_subset]
  simp only [hmem, Fin.val_one, show (4 - 1 : ℕ) = 3 from rfl, Nat.cast_ofNat]
  rcases h : π 0 with ⟨_ | _ | _ | _ | n, hn⟩ <;> first | omega | (simp [Fin.ext_iff]; ring)

private lemma hetRing_tailCoord_three (eps : ℝ) (π : Equiv.Perm (Fin 4)) :
    (∑ e ∈ Finset.univ.filter (fun e : ServerPair 4 ↦ pairServers e ⊆ tailFinset π 3),
        hetRingPolicy 4 eps e) / ((4 - (3 : Fin 4).val : ℕ) : ℝ) = 0 := by
  have hmem : ∀ v : Fin 4, v ∈ tailFinset π 3 ↔ v = π 3 := fun v ↦ by
    rw [mem_tailFinset]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, π.symm_apply_apply]⟩
    have h3 : π.symm v = 3 := le_antisymm (Fin.le_last _) h
    rw [← h3, π.apply_symm_apply]
  rw [sum_hetRingPolicy_four_subset]
  simp only [hmem]
  rcases h : π 3 with ⟨_ | _ | _ | _ | n, hn⟩ <;> first | omega | simp [Fin.ext_iff]

private lemma tailFinset_four_two (π : Equiv.Perm (Fin 4)) :
    tailFinset π 2 = {π 2, π 3} := by
  ext v
  rw [mem_tailFinset, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> simp [π.symm_apply_apply]⟩
  have hval : (π.symm v).val = 2 ∨ (π.symm v).val = 3 := by
    have hlt := (π.symm v).isLt
    have hle : 2 ≤ (π.symm v).val := Fin.le_iff_val_le_val.mp h
    omega
  rcases hval with h2 | h3
  · left; have heq : π.symm v = 2 := Fin.ext h2; rw [← heq, π.apply_symm_apply]
  · right; have heq : π.symm v = 3 := Fin.ext h3; rw [← heq, π.apply_symm_apply]

private lemma tailFinset_mul_left (σ π : Equiv.Perm (Fin 4)) :
    tailFinset (σ * π) 2 = (tailFinset π 2).image σ := by
  rw [tailFinset_four_two, tailFinset_four_two, Finset.image_insert, Finset.image_singleton]; rfl

private def permEvenFour : Finset (Equiv.Perm (Fin 4)) :=
  Finset.univ.filter fun π ↦ tailFinset π 2 = {0, 1} ∨ tailFinset π 2 = {2, 3}

private def permOddFour : Finset (Equiv.Perm (Fin 4)) :=
  Finset.univ.filter fun π ↦ tailFinset π 2 = {1, 2} ∨ tailFinset π 2 = {3, 0}

private def permDiagFour : Finset (Equiv.Perm (Fin 4)) :=
  Finset.univ.filter fun π ↦ tailFinset π 2 = {0, 2} ∨ tailFinset π 2 = {1, 3}

private lemma pair_fin4_trichotomy {a b : Fin 4} (hab : a ≠ b) :
    (({a, b} : Finset (Fin 4)) = {0, 1} ∨ ({a, b} : Finset (Fin 4)) = {2, 3}) ∨
      (({a, b} : Finset (Fin 4)) = {1, 2} ∨ ({a, b} : Finset (Fin 4)) = {3, 0}) ∨
      (({a, b} : Finset (Fin 4)) = {0, 2} ∨ ({a, b} : Finset (Fin 4)) = {1, 3}) := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide

private lemma permFour_partition :
    Disjoint permEvenFour permOddFour ∧
      Disjoint (permEvenFour ∪ permOddFour) permDiagFour ∧
      (permEvenFour ∪ permOddFour) ∪ permDiagFour = Finset.univ ∧
      permEvenFour.card = 8 ∧ permOddFour.card = 8 ∧ permDiagFour.card = 8 := by
  have hd12 : Disjoint permEvenFour permOddFour := by
    dsimp only [permEvenFour, permOddFour]; rw [Finset.disjoint_filter]
    intro π _ h1 h2
    rcases h1 with h | h <;> rcases h2 with h' | h' <;> exact absurd (h.symm.trans h') (by decide)
  have hd123 : Disjoint (permEvenFour ∪ permOddFour) permDiagFour := by
    rw [Finset.disjoint_union_left]; dsimp only [permEvenFour, permOddFour, permDiagFour]
    refine ⟨?_, ?_⟩ <;> rw [Finset.disjoint_filter] <;> intro π _ h1 h2 <;>
      rcases h1 with h | h <;> rcases h2 with h' | h' <;> exact absurd (h.symm.trans h') (by decide)
  have huniv : (permEvenFour ∪ permOddFour) ∪ permDiagFour = Finset.univ := by
    ext π
    simp only [Finset.mem_union, permEvenFour, permOddFour, permDiagFour, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true, tailFinset_four_two]
    rcases pair_fin4_trichotomy (π.injective.ne (by decide : (2 : Fin 4) ≠ 3)) with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hc_odd : permEvenFour.card = permOddFour.card :=
    Finset.card_bij (fun π _ ↦ Equiv.swap (1 : Fin 4) 3 * π)
      (fun π hπ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [tailFinset_mul_left]; rcases (Finset.mem_filter.mp hπ).2 with h | h <;> rw [h] <;>
          decide⟩)
      (fun _ _ _ _ heq ↦ mul_left_cancel heq)
      (fun π hπ ↦ ⟨Equiv.swap (1 : Fin 4) 3 * π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [tailFinset_mul_left]; rcases (Finset.mem_filter.mp hπ).2 with h | h <;> rw [h] <;>
          decide⟩, by simp⟩)
  have hc_diag : permEvenFour.card = permDiagFour.card :=
    Finset.card_bij (fun π _ ↦ Equiv.swap (1 : Fin 4) 2 * π)
      (fun π hπ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [tailFinset_mul_left]; rcases (Finset.mem_filter.mp hπ).2 with h | h <;> rw [h] <;>
          decide⟩)
      (fun _ _ _ _ heq ↦ mul_left_cancel heq)
      (fun π hπ ↦ ⟨Equiv.swap (1 : Fin 4) 2 * π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [tailFinset_mul_left]; rcases (Finset.mem_filter.mp hπ).2 with h | h <;> rw [h] <;>
          decide⟩, by simp⟩)
  have hsum_card : (permEvenFour ∪ permOddFour ∪ permDiagFour).card = 24 := by
    rw [huniv, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; decide
  rw [Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12] at hsum_card
  exact ⟨hd12, hd123, huniv, by omega, by omega, by omega⟩

private lemma vec4_snoc_zero (a b c : ℝ) :
    (![a, b, c, (0 : ℝ)] : Fin 4 → ℝ) = Fin.snoc ![a, b, c] 0 := by ext i; fin_cases i <;> rfl

private lemma vec3_snoc_zero (a b : ℝ) :
    (![a, b, (0 : ℝ)] : Fin 3 → ℝ) = Fin.snoc ![a, b] 0 := by ext i; fin_cases i <;> rfl

private lemma hetRing_tailVec_eq (eps c : ℝ) (π : Equiv.Perm (Fin 4))
    (hc : (∑ e ∈ Finset.univ.filter (fun e : ServerPair 4 ↦ pairServers e ⊆ tailFinset π 2),
      hetRingPolicy 4 eps e) / 2 = c) :
    (fun s : Fin 4 ↦
      (∑ e ∈ Finset.univ.filter (fun e : ServerPair 4 ↦ pairServers e ⊆ tailFinset π s),
        hetRingPolicy 4 eps e) / ((4 - s.val : ℕ) : ℝ)) = ![1 / 4, 1 / 6, c, 0] := by
  ext s; fin_cases s
  · exact hetRing_tailCoord_zero eps π
  · exact hetRing_tailCoord_one eps π
  · simpa using hc
  · exact hetRing_tailCoord_three eps π

/-- Exact complete homogeneous symmetric polynomial formula for the scaled degree-$q$ occupancy
polynomial of `hetRingPolicy 4 eps`, valid for **all** $\varepsilon, \rho \in \mathbb{R}$ and
$q \in \mathbb{N}$. -/
theorem alphaCoeff_hetRingPolicy_four_eq_completeHomogPoly (eps rho : ℝ) (q : ℕ) :
    (4 * rho) ^ q * alphaCoeff 4 (hetRingPolicy 4 eps) q =
      (1 / 3 : ℝ) *
        (completeHomogPoly 3 q ![rho, 2 * rho / 3, (1 - eps) * rho] +
          completeHomogPoly 3 q ![rho, 2 * rho / 3, eps * rho] +
          completeHomogPoly 2 q ![rho, 2 * rho / 3]) := by
  let g (π : Equiv.Perm (Fin 4)) : ℝ :=
    completeHomogPoly 4 q (fun s : Fin 4 ↦
      (∑ e ∈ Finset.univ.filter (fun e : ServerPair 4 ↦ pairServers e ⊆ tailFinset π s),
        hetRingPolicy 4 eps e) / ((4 - s.val : ℕ) : ℝ))
  obtain ⟨hd12, hd123, huniv, hc1, hc2, hc3⟩ := permFour_partition
  have hg_even : ∀ π ∈ permEvenFour,
      g π = completeHomogPoly 3 q ![1 / 4, 1 / 6, (1 - eps) / 4] := fun π hπ ↦ by
    dsimp only [g]
    rw [hetRing_tailVec_eq eps ((1 - eps) / 4) π (by
        rcases (Finset.mem_filter.mp hπ).2 with h | h <;>
          (rw [sum_hetRingPolicy_four_subset, h]; simp; ring)),
      vec4_snoc_zero, completeHomogPoly_snoc_zero]
  have hg_odd : ∀ π ∈ permOddFour,
      g π = completeHomogPoly 3 q ![1 / 4, 1 / 6, eps / 4] := fun π hπ ↦ by
    dsimp only [g]
    rw [hetRing_tailVec_eq eps (eps / 4) π (by
        rcases (Finset.mem_filter.mp hπ).2 with h | h <;>
          (rw [sum_hetRingPolicy_four_subset, h]; simp; ring)),
      vec4_snoc_zero, completeHomogPoly_snoc_zero]
  have hg_diag : ∀ π ∈ permDiagFour,
      g π = completeHomogPoly 2 q ![1 / 4, 1 / 6] := fun π hπ ↦ by
    dsimp only [g]
    rw [hetRing_tailVec_eq eps 0 π (by
        rcases (Finset.mem_filter.mp hπ).2 with h | h <;>
          (rw [sum_hetRingPolicy_four_subset, h]; simp)),
      vec4_snoc_zero, completeHomogPoly_snoc_zero, vec3_snoc_zero, completeHomogPoly_snoc_zero]
  rw [alphaCoeff_eq_avg_completeHomogPoly (by decide : 2 ≤ 4) (hetRingPolicy 4 eps) q]
  change (4 * rho) ^ q * ((((4 : ℕ).factorial : ℝ))⁻¹ * ∑ π ∈ Finset.univ, g π) = _
  rw [← huniv, Finset.sum_union hd123, Finset.sum_union hd12,
    Finset.sum_congr rfl hg_even, Finset.sum_congr rfl hg_odd, Finset.sum_congr rfl hg_diag,
    Finset.sum_const, Finset.sum_const, Finset.sum_const, hc1, hc2, hc3]
  simp only [nsmul_eq_mul, show ((4 : ℕ).factorial : ℕ) = 24 by decide, Nat.cast_ofNat]
  have hsmul (c : ℝ) : (4 * rho) • (![1 / 4, 1 / 6, c / 4] : Fin 3 → ℝ) =
      ![rho, 2 * rho / 3, c * rho] := by ext i; fin_cases i <;> simp <;> ring
  have hsmul3 : (4 * rho) • (![1 / 4, 1 / 6] : Fin 2 → ℝ) = ![rho, 2 * rho / 3] := by
    ext i; fin_cases i <;> simp <;> ring
  have h1 := completeHomogPoly_smul 3 q (4 * rho) ![1 / 4, 1 / 6, (1 - eps) / 4]
  have h2 := completeHomogPoly_smul 3 q (4 * rho) ![1 / 4, 1 / 6, eps / 4]
  have h3 := completeHomogPoly_smul 2 q (4 * rho) ![1 / 4, 1 / 6]
  rw [hsmul (1 - eps)] at h1; rw [hsmul eps] at h2; rw [hsmul3] at h3
  rw [h1, h2, h3]; ring

private lemma hetRing_coord_abs_lt_one {ρ t : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : Fin 3) :
    |(![ρ, 2 * ρ / 3, t * ρ] : Fin 3 → ℝ) i| < 1 := by
  fin_cases i
  · dsimp; rw [abs_of_pos hρ0]; exact hρ1
  · dsimp; rw [abs_of_pos (by linarith)]; linarith
  · dsimp
    have hnn : 0 ≤ t * ρ := mul_nonneg ht.1 hρ0.le
    have hle : t * ρ ≤ 1 * ρ := mul_le_mul_of_nonneg_right ht.2 hρ0.le
    rw [abs_of_nonneg hnn]; linarith

/-- Normalization constant `cocNormConst 4 lam mu (hetRingPolicy 4 eps)` on $\varepsilon \in [0, 1]$
for $0 < \lambda < \mu$. -/
theorem cocNormConst_hetRingPolicy_four_eq {eps lam mu : ℝ}
    (heps : eps ∈ Set.Icc (0 : ℝ) 1) (hlam : 0 < lam) (hlt : lam < mu) :
    cocNormConst 4 lam mu (hetRingPolicy 4 eps) =
      (1 - lam / mu) * (1 - (1 - eps) * (lam / mu)) * (1 - eps * (lam / mu)) *
        (3 - 2 * (lam / mu)) /
        (3 - 2 * (lam / mu) + (1 - eps) * eps * (lam / mu) ^ 2) := by
  have hmu : 0 < mu := hlam.trans hlt
  set ρ := lam / mu
  have hρ_pos : 0 < ρ := div_pos hlam hmu
  have hρ_lt : ρ < 1 := (div_lt_one hmu).mpr hlt
  have hb1 := hetRing_coord_abs_lt_one hρ_pos hρ_lt ⟨sub_nonneg.mpr heps.2, by linarith [heps.1]⟩
  have hb2 := hetRing_coord_abs_lt_one hρ_pos hρ_lt heps
  have hb3 : ∀ i : Fin 2, |(![ρ, 2 * ρ / 3] : Fin 2 → ℝ) i| < 1 := fun i ↦ by
    fin_cases i
    · dsimp; rw [abs_of_pos hρ_pos]; exact hρ_lt
    · dsimp; rw [abs_of_pos (by linarith)]; linarith
  have hsum_series : HasSum (fun q : ℕ ↦ alphaCoeff 4 (hetRingPolicy 4 eps) q *
      ((4 : ℝ) * lam / mu) ^ q)
      ((1 / 3 : ℝ) *
        ((∏ i : Fin 3, (1 - (![ρ, 2 * ρ / 3, (1 - eps) * ρ] : Fin 3 → ℝ) i)⁻¹) +
          (∏ i : Fin 3, (1 - (![ρ, 2 * ρ / 3, eps * ρ] : Fin 3 → ℝ) i)⁻¹) +
          (∏ i : Fin 2, (1 - (![ρ, 2 * ρ / 3] : Fin 2 → ℝ) i)⁻¹))) := by
    have hterm : (fun q : ℕ ↦ alphaCoeff 4 (hetRingPolicy 4 eps) q * ((4 : ℝ) * lam / mu) ^ q) =
        fun q : ℕ ↦ (1 / 3 : ℝ) *
          (completeHomogPoly 3 q ![ρ, 2 * ρ / 3, (1 - eps) * ρ] +
            completeHomogPoly 3 q ![ρ, 2 * ρ / 3, eps * ρ] +
            completeHomogPoly 2 q ![ρ, 2 * ρ / 3]) := funext fun q ↦ by
      rw [show (4 : ℝ) * lam / mu = 4 * ρ by ring, mul_comm,
        alphaCoeff_hetRingPolicy_four_eq_completeHomogPoly]
    rw [hterm]
    exact (((hasSum_completeHomogPoly hb1).add (hasSum_completeHomogPoly hb2)).add
      (hasSum_completeHomogPoly hb3)).mul_left (1 / 3 : ℝ)
  rw [cocNormConst_def, tsum_cocUnnormWeight_eq_tsum_alphaCoeff
    (isProbDist_hetRingPolicy_four_of_mem_Icc heps)
    (isCocStable_hetRingPolicy_four_of_mem_Icc heps hlam hlt)]
  simp only [Nat.cast_ofNat] at hsum_series ⊢
  rw [hsum_series.tsum_eq, Fin.prod_univ_three, Fin.prod_univ_three, Fin.prod_univ_two]
  dsimp
  have hd1 : 1 - ρ ≠ 0 := by linarith
  have hd2 : 1 - 2 * ρ / 3 ≠ 0 := by linarith
  have hd4 : 1 - (1 - eps) * ρ ≠ 0 := by
    have hle : (1 - eps) * ρ ≤ 1 * ρ :=
      mul_le_mul_of_nonneg_right (by linarith [heps.1]) hρ_pos.le
    linarith
  have hd5 : 1 - eps * ρ ≠ 0 := by
    have hle : eps * ρ ≤ 1 * ρ := mul_le_mul_of_nonneg_right heps.2 hρ_pos.le
    linarith
  have hsum_val : (1 / 3 : ℝ) *
      ((1 - ρ)⁻¹ * (1 - 2 * ρ / 3)⁻¹ * (1 - (1 - eps) * ρ)⁻¹ +
        (1 - ρ)⁻¹ * (1 - 2 * ρ / 3)⁻¹ * (1 - eps * ρ)⁻¹ +
        (1 - ρ)⁻¹ * (1 - 2 * ρ / 3)⁻¹) =
      (3 - 2 * ρ + (1 - eps) * eps * ρ ^ 2) /
        ((1 - ρ) * (1 - (1 - eps) * ρ) * (1 - eps * ρ) * (3 - 2 * ρ)) := by
    have hd_prod : (1 - ρ) * (1 - (1 - eps) * ρ) * (1 - eps * ρ) * (3 - 2 * ρ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hd1 hd4) hd5) (by linarith)
    rw [eq_div_iff hd_prod]
    calc (1 / 3 : ℝ) *
          ((1 - ρ)⁻¹ * (1 - 2 * ρ / 3)⁻¹ * (1 - (1 - eps) * ρ)⁻¹ +
            (1 - ρ)⁻¹ * (1 - 2 * ρ / 3)⁻¹ * (1 - eps * ρ)⁻¹ +
            (1 - ρ)⁻¹ * (1 - 2 * ρ / 3)⁻¹) *
          ((1 - ρ) * (1 - (1 - eps) * ρ) * (1 - eps * ρ) * (3 - 2 * ρ))
        = ((1 - ρ)⁻¹ * (1 - ρ)) * ((1 - 2 * ρ / 3)⁻¹ * (1 - 2 * ρ / 3)) *
            (((1 - (1 - eps) * ρ)⁻¹ * (1 - (1 - eps) * ρ)) * (1 - eps * ρ) +
              (1 - (1 - eps) * ρ) * ((1 - eps * ρ)⁻¹ * (1 - eps * ρ)) +
              (1 - (1 - eps) * ρ) * (1 - eps * ρ)) := by ring
      _ = 3 - 2 * ρ + (1 - eps) * eps * ρ ^ 2 := by
            rw [inv_mul_cancel₀ hd1, inv_mul_cancel₀ hd2, inv_mul_cancel₀ hd4,
              inv_mul_cancel₀ hd5]
            ring
  rw [hsum_val, inv_div]

/-- Empty-system stationary probability for the four-server heterogeneous ring system, valid for
all $\varepsilon \in [0, 1]$ and $0 < \lambda < \mu$. -/
theorem cocQueuePMF_hetRingPolicy_four_zero_toReal {eps lam mu : ℝ}
    (heps : eps ∈ Set.Icc (0 : ℝ) 1) (hlam : 0 < lam) (hlt : lam < mu) :
    (cocQueuePMF 4 lam mu (hetRingPolicy 4 eps)
      (isProbDist_hetRingPolicy_four_of_mem_Icc heps)
      (isCocStable_hetRingPolicy_four_of_mem_Icc heps hlam hlt) 0).toReal =
      (1 - lam / mu) * (1 - (1 - eps) * (lam / mu)) * (1 - eps * (lam / mu)) *
        (3 - 2 * (lam / mu)) /
        (3 - 2 * (lam / mu) + (1 - eps) * eps * (lam / mu) ^ 2) := by
  rw [cocQueuePMF_zero_toReal, cocNormConst_hetRingPolicy_four_eq heps hlam hlt]

/-- Nonsingular complete homogeneous symmetric polynomial closed form for the stationary
queue-length distribution of the four-server heterogeneous ring system, valid for **all**
$\varepsilon \in [0, 1]$, $0 < \lambda < \mu$, and $q \in \mathbb{N}$ (including the resonance
points $\varepsilon = 1 / 3, 2 / 3$ and disconnected endpoints $\varepsilon = 0, 1$). -/
theorem cocQueuePMF_hetRingPolicy_four_eq_completeHomogPoly {eps lam mu : ℝ}
    (heps : eps ∈ Set.Icc (0 : ℝ) 1) (hlam : 0 < lam) (hlt : lam < mu) (q : ℕ) :
    (cocQueuePMF 4 lam mu (hetRingPolicy 4 eps)
      (isProbDist_hetRingPolicy_four_of_mem_Icc heps)
      (isCocStable_hetRingPolicy_four_of_mem_Icc heps hlam hlt) q).toReal =
      (1 - lam / mu) * (1 - (1 - eps) * (lam / mu)) * (1 - eps * (lam / mu)) *
        (3 - 2 * (lam / mu)) /
        (3 - 2 * (lam / mu) + (1 - eps) * eps * (lam / mu) ^ 2) *
        ((1 / 3 : ℝ) *
          (completeHomogPoly 3 q ![lam / mu, 2 * (lam / mu) / 3, (1 - eps) * (lam / mu)] +
            completeHomogPoly 3 q ![lam / mu, 2 * (lam / mu) / 3, eps * (lam / mu)] +
            completeHomogPoly 2 q ![lam / mu, 2 * (lam / mu) / 3])) := by
  rw [cocQueuePMF_apply_toReal_eq_zero_mul_alphaCoeff,
    cocQueuePMF_hetRingPolicy_four_zero_toReal heps hlam hlt]
  simp only [Nat.cast_ofNat]
  rw [show (4 : ℝ) * lam / mu = 4 * (lam / mu) by ring,
    mul_assoc, mul_comm (alphaCoeff 4 (hetRingPolicy 4 eps) q),
    alphaCoeff_hetRingPolicy_four_eq_completeHomogPoly eps (lam / mu) q]

private lemma completeHomogPoly_hetRing_part (t ρ : ℝ) (hρ : ρ ≠ 0)
    (ht1 : 1 - t ≠ 0) (ht2 : 2 - 3 * t ≠ 0) (q : ℕ) :
    completeHomogPoly 3 q ![ρ, 2 * ρ / 3, t * ρ] =
      3 / (1 - t) * ρ ^ q + (-4 / (2 - 3 * t)) * (2 * ρ / 3) ^ q +
        3 * t ^ 2 / ((1 - t) * (2 - 3 * t)) * (t * ρ) ^ q := by
  have hab : ρ ≠ 2 * ρ / 3 := fun h ↦ hρ (by linarith)
  have hac : ρ ≠ t * ρ := fun h ↦ ht1 (mul_right_cancel₀ hρ (by linarith))
  have hbc : 2 * ρ / 3 ≠ t * ρ := fun h ↦ ht2 (mul_right_cancel₀ hρ (by linarith))
  rw [completeHomogPoly_three_distinct hab hac hbc q]
  have hc1 : ρ ^ 2 / ((ρ - 2 * ρ / 3) * (ρ - t * ρ)) = 3 / (1 - t) := by
    rw [div_eq_div_iff (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hac)) ht1]; ring
  have hc2 : (2 * ρ / 3) ^ 2 / ((2 * ρ / 3 - ρ) * (2 * ρ / 3 - t * ρ)) = -4 / (2 - 3 * t) := by
    rw [div_eq_div_iff (mul_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hbc)) ht2]; ring
  have hc3 : (t * ρ) ^ 2 / ((t * ρ - ρ) * (t * ρ - 2 * ρ / 3)) =
      3 * t ^ 2 / ((1 - t) * (2 - 3 * t)) := by
    rw [div_eq_div_iff (mul_ne_zero (sub_ne_zero.mpr hac.symm) (sub_ne_zero.mpr hbc.symm))
      (mul_ne_zero ht1 ht2)]; ring
  rw [hc1, hc2, hc3]

private lemma completeHomogPoly_hetRing_two {ρ : ℝ} (hρ : 0 < ρ) (q : ℕ) :
    completeHomogPoly 2 q ![ρ, 2 * ρ / 3] = 3 * ρ ^ q + (-2) * (2 * ρ / 3) ^ q := by
  have hab : ρ ≠ 2 * ρ / 3 := by linarith
  rw [completeHomogPoly_two_ne hab q,
    show ρ / (ρ - 2 * ρ / 3) = 3 by rw [div_eq_iff (sub_ne_zero.mpr hab)]; ring,
    show (2 * ρ / 3) / (2 * ρ / 3 - ρ) = -2 by rw [div_eq_iff (sub_ne_zero.mpr hab.symm)]; ring]

/-- Partial-fraction stationary queue-length distribution for the four-server heterogeneous ring
system on the non-resonant locus $\varepsilon \in (0, 1)$ with $\varepsilon \ne 1 / 3$ and
$\varepsilon \ne 2 / 3$ ($0 < \lambda < \mu$, $q \in \mathbb{N}$). -/
theorem cocQueuePMF_hetRingPolicy_four_toReal {eps lam mu : ℝ}
    (heps : eps ∈ Set.Ioo (0 : ℝ) 1) (heps1 : eps ≠ 1 / 3) (heps2 : eps ≠ 2 / 3)
    (hlam : 0 < lam) (hlt : lam < mu) (q : ℕ) :
    (cocQueuePMF 4 lam mu (hetRingPolicy 4 eps)
      (isProbDist_hetRingPolicy_four heps)
      (isCocStable_hetRingPolicy_four heps hlam hlt) q).toReal =
      (1 - lam / mu) * (1 - (1 - eps) * (lam / mu)) * (1 - eps * (lam / mu)) *
        (3 - 2 * (lam / mu)) /
        (3 - 2 * (lam / mu) + (1 - eps) * eps * (lam / mu) ^ 2) *
        (6 * eps * (1 - eps) / (2 - 9 * eps * (1 - eps)) * (2 * (lam / mu) / 3) ^ q +
          (1 - eps) ^ 2 / (eps * (2 - 3 * (1 - eps))) * ((1 - eps) * (lam / mu)) ^ q +
          eps ^ 2 / ((1 - eps) * (2 - 3 * eps)) * (eps * (lam / mu)) ^ q +
          (1 + eps * (1 - eps)) / (eps * (1 - eps)) * (lam / mu) ^ q) := by
  rw [cocQueuePMF_hetRingPolicy_four_eq_completeHomogPoly (Set.Ioo_subset_Icc_self heps) hlam hlt q]
  congr 1
  set ρ := lam / mu
  have hρ_pos : 0 < ρ := div_pos hlam (hlam.trans hlt)
  have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
  have he0 : eps ≠ 0 := heps.1.ne'
  have he1 : 1 - eps ≠ 0 := (sub_pos.mpr heps.2).ne'
  have hr1 : 2 - 3 * (1 - eps) ≠ 0 := fun h ↦ heps1 (by linarith)
  have hr2 : 2 - 3 * eps ≠ 0 := fun h ↦ heps2 (by linarith)
  have hfac : 2 - 9 * eps * (1 - eps) = -(2 - 3 * (1 - eps)) * (2 - 3 * eps) := by ring
  have hsub1 : 1 - (1 - eps) = eps := by ring
  have h1 := completeHomogPoly_hetRing_part (1 - eps) ρ hρ_ne (by rw [hsub1]; exact he0) hr1 q
  rw [hsub1] at h1
  have h2 := completeHomogPoly_hetRing_part eps ρ hρ_ne he1 hr2 q
  have h3 := completeHomogPoly_hetRing_two hρ_pos q
  have hc_rho : (1 / 3 : ℝ) * (3 / eps + 3 / (1 - eps) + 3) =
      (1 + eps * (1 - eps)) / (eps * (1 - eps)) := by field_simp [he0, he1]; ring
  have hc_two_thirds : (1 / 3 : ℝ) * (-4 / (2 - 3 * (1 - eps)) + -4 / (2 - 3 * eps) + -2) =
      6 * eps * (1 - eps) / (2 - 9 * eps * (1 - eps)) := by
    rw [hfac]; field_simp [hr1, hr2]; ring
  have hc_1 : (1 / 3 : ℝ) * (3 * (1 - eps) ^ 2 / (eps * (2 - 3 * (1 - eps)))) =
      (1 - eps) ^ 2 / (eps * (2 - 3 * (1 - eps))) := by ring
  have hc_2 : (1 / 3 : ℝ) * (3 * eps ^ 2 / ((1 - eps) * (2 - 3 * eps))) =
      eps ^ 2 / ((1 - eps) * (2 - 3 * eps)) := by ring
  rw [h1, h2, h3]
  linear_combination
    (ρ ^ q) * hc_rho + ((2 * ρ / 3) ^ q) * hc_two_thirds +
      (((1 - eps) * ρ) ^ q) * hc_1 + ((eps * ρ) ^ q) * hc_2

/-- Confluent double-root closed form for the stationary queue-length distribution of the
four-server heterogeneous ring system at the resonance point $\varepsilon = 1 / 3$
($0 < \lambda < \mu$, $q \in \mathbb{N}$). -/
theorem cocQueuePMF_hetRingPolicy_four_one_third_toReal {lam mu : ℝ}
    (hlam : 0 < lam) (hlt : lam < mu) (q : ℕ) :
    (cocQueuePMF 4 lam mu (hetRingPolicy 4 (1 / 3))
      (isProbDist_hetRingPolicy_four ⟨by norm_num, by norm_num⟩)
      (isCocStable_hetRingPolicy_four ⟨by norm_num, by norm_num⟩ hlam hlt) q).toReal =
      (1 - lam / mu) * (1 - (2 / 3 : ℝ) * (lam / mu)) * (1 - (1 / 3 : ℝ) * (lam / mu)) *
        (3 - 2 * (lam / mu)) /
        (3 - 2 * (lam / mu) + (2 / 9 : ℝ) * (lam / mu) ^ 2) *
        (-((2 * (q : ℝ) + 14) / 3) * (2 * (lam / mu) / 3) ^ q +
          (1 / 6 : ℝ) * ((lam / mu) / 3) ^ q +
          (11 / 2 : ℝ) * (lam / mu) ^ q) := by
  have heps_icc : (1 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [cocQueuePMF_hetRingPolicy_four_eq_completeHomogPoly heps_icc hlam hlt q]
  set ρ := lam / mu
  have hρ_pos : 0 < ρ := div_pos hlam (hlam.trans hlt)
  have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
  have hpref : (1 - ρ) * (1 - (1 - (1 / 3 : ℝ)) * ρ) * (1 - (1 / 3 : ℝ) * ρ) * (3 - 2 * ρ) /
      (3 - 2 * ρ + (1 - (1 / 3 : ℝ)) * (1 / 3 : ℝ) * ρ ^ 2) =
      (1 - ρ) * (1 - (2 / 3 : ℝ) * ρ) * (1 - (1 / 3 : ℝ) * ρ) * (3 - 2 * ρ) /
      (3 - 2 * ρ + (2 / 9 : ℝ) * ρ ^ 2) := by ring
  rw [hpref]
  congr 1
  have hperm : (![ρ, 2 * ρ / 3, (1 - (1 / 3 : ℝ)) * ρ] : Fin 3 → ℝ) =
      ![2 * ρ / 3, 2 * ρ / 3, ρ] ∘ Equiv.swap (0 : Fin 3) 2 := by
    ext i
    fin_cases i
    · simp
    · simp [Equiv.swap_apply_def]
    · simp; ring
  have hthird : (1 / 3 : ℝ) * ρ = ρ / 3 := by ring
  have hdouble : completeHomogPoly 3 q ![2 * ρ / 3, 2 * ρ / 3, ρ] =
      9 * ρ ^ q + (-(2 * (q : ℝ) + 8)) * (2 * ρ / 3) ^ q := by
    have hab : 2 * ρ / 3 ≠ ρ := by linarith
    rw [completeHomogPoly_three_double hab q]
    have ha : ρ ^ 2 / (ρ - 2 * ρ / 3) ^ 2 = 9 := by
      rw [div_eq_iff (pow_ne_zero 2 (sub_ne_zero.mpr hab.symm))]; ring
    have hb : ((q : ℝ) + 1) * (2 * ρ / 3) / (2 * ρ / 3 - ρ) -
        (2 * ρ / 3) * ρ / (2 * ρ / 3 - ρ) ^ 2 = -(2 * (q : ℝ) + 8) := by
      have hd1 : 2 * ρ / 3 - ρ ≠ 0 := sub_ne_zero.mpr hab
      have hd2 : (2 * ρ / 3 - ρ) ^ 2 ≠ 0 := pow_ne_zero 2 hd1
      field_simp [hd1, hd2]; ring
    rw [ha, hb]
  have hdist := completeHomogPoly_hetRing_part (1 / 3) ρ hρ_ne (by norm_num) (by norm_num) q
  rw [hthird] at hdist
  rw [hperm, completeHomogPoly_comp_equiv, hdouble, hthird, hdist,
    completeHomogPoly_hetRing_two hρ_pos q]
  ring

/-- Confluent double-root closed form for the stationary queue-length distribution of the
four-server heterogeneous ring system at the symmetric resonance point $\varepsilon = 2 / 3$
($0 < \lambda < \mu$, $q \in \mathbb{N}$). -/
theorem cocQueuePMF_hetRingPolicy_four_two_thirds_toReal {lam mu : ℝ}
    (hlam : 0 < lam) (hlt : lam < mu) (q : ℕ) :
    (cocQueuePMF 4 lam mu (hetRingPolicy 4 (2 / 3))
      (isProbDist_hetRingPolicy_four ⟨by norm_num, by norm_num⟩)
      (isCocStable_hetRingPolicy_four ⟨by norm_num, by norm_num⟩ hlam hlt) q).toReal =
      (1 - lam / mu) * (1 - (2 / 3 : ℝ) * (lam / mu)) * (1 - (1 / 3 : ℝ) * (lam / mu)) *
        (3 - 2 * (lam / mu)) /
        (3 - 2 * (lam / mu) + (2 / 9 : ℝ) * (lam / mu) ^ 2) *
        (-((2 * (q : ℝ) + 14) / 3) * (2 * (lam / mu) / 3) ^ q +
          (1 / 6 : ℝ) * ((lam / mu) / 3) ^ q +
          (11 / 2 : ℝ) * (lam / mu) ^ q) := by
  have hsymm := congrArg (fun p : PMF ℕ ↦ (p q).toReal)
    (cocQueuePMF_hetRingPolicy_four_symm (eps := 1 / 3) ⟨by norm_num, by norm_num⟩ hlam hlt)
  have heq : (1 - (1 / 3 : ℝ)) = 2 / 3 := by norm_num
  have hpmf : cocQueuePMF 4 lam mu (hetRingPolicy 4 (2 / 3))
      (isProbDist_hetRingPolicy_four ⟨by norm_num, by norm_num⟩)
      (isCocStable_hetRingPolicy_four ⟨by norm_num, by norm_num⟩ hlam hlt) =
      cocQueuePMF 4 lam mu (hetRingPolicy 4 (1 - 1 / 3))
      (isProbDist_hetRingPolicy_four ⟨by norm_num, by norm_num⟩)
      (isCocStable_hetRingPolicy_four ⟨by norm_num, by norm_num⟩ hlam hlt) :=
    cocQueuePMF_eq_of_alphaCoeff_eq _ _ _ _ fun k ↦ by rw [heq]
  rw [hpmf, hsymm, cocQueuePMF_hetRingPolicy_four_one_third_toReal hlam hlt q]

/-- Counterexample witnessing the resonance pole at $\varepsilon = 1 / 3 \in (0, 1)$ in the
unrestricted four-term partial-fraction display: for $\lambda = 1 / 2$,
$\mu = 1$, and $q = 0$, both denominators $2 - 9\varepsilon(1 - \varepsilon)$ and
$2 - 3(1 - \varepsilon)$ vanish and the literal division expression disagrees with
`(cocQueuePMF 4 (1 / 2) 1 (hetRingPolicy 4 (1 / 3)) ... 0).toReal`. -/
theorem hetRing_four_partial_fraction_discrepancy_at_one_third :
    let eps : ℝ := 1 / 3
    let lam : ℝ := 1 / 2
    let mu : ℝ := 1
    let ρ : ℝ := lam / mu
    eps ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < lam ∧ lam < mu ∧
      2 - 9 * eps * (1 - eps) = 0 ∧
      2 - 3 * (1 - eps) = 0 ∧
      (1 - ρ) * (1 - (1 - eps) * ρ) * (1 - eps * ρ) * (3 - 2 * ρ) /
          (3 - 2 * ρ + (1 - eps) * eps * ρ ^ 2) *
          (6 * eps * (1 - eps) / (2 - 9 * eps * (1 - eps)) * (2 * ρ / 3) ^ (0 : ℕ) +
            (1 - eps) ^ 2 / (eps * (2 - 3 * (1 - eps))) * ((1 - eps) * ρ) ^ (0 : ℕ) +
            eps ^ 2 / ((1 - eps) * (2 - 3 * eps)) * (eps * ρ) ^ (0 : ℕ) +
            (1 + eps * (1 - eps)) / (eps * (1 - eps)) * ρ ^ (0 : ℕ)) ≠
        (cocQueuePMF 4 lam mu (hetRingPolicy 4 eps)
          (isProbDist_hetRingPolicy_four ⟨by norm_num, by norm_num⟩)
          (isCocStable_hetRingPolicy_four ⟨by norm_num, by norm_num⟩
            (by norm_num) (by norm_num)) 0).toReal := by
  dsimp only
  rw [cocQueuePMF_hetRingPolicy_four_zero_toReal ⟨by norm_num, by norm_num⟩
    (by norm_num) (by norm_num)]
  refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  norm_num

private lemma homRing_four_prefactor_eq {ρ : ℝ} (hρ_lt : ρ < 1) :
    (1 - ρ) * (1 - (1 - (1 / 2 : ℝ)) * ρ) * (1 - (1 / 2 : ℝ) * ρ) * (3 - 2 * ρ) /
        (3 - 2 * ρ + (1 - (1 / 2 : ℝ)) * (1 / 2 : ℝ) * ρ ^ 2) =
      (1 - ρ) * (2 - ρ) * (3 - 2 * ρ) / (6 - ρ) := by
  have hd1 : 6 - ρ ≠ 0 := by linarith
  have hd2 : 3 - 2 * ρ + (1 - (1 / 2 : ℝ)) * (1 / 2 : ℝ) * ρ ^ 2 ≠ 0 := by
    have hfac : 3 - 2 * ρ + (1 - (1 / 2 : ℝ)) * (1 / 2 : ℝ) * ρ ^ 2 =
        (6 - ρ) * (2 - ρ) / 4 := by ring
    rw [hfac]
    exact div_ne_zero (mul_ne_zero hd1 (by linarith)) (by norm_num)
  rw [div_eq_div_iff hd2 hd1]
  ring

/-- Empty-system stationary probability
$\frac{(1 - \rho)(2 - \rho)(3 - 2\rho)}{6 - \rho}$ for the four-server homogeneous ring
($\varepsilon = 1 / 2$, $\rho = \lambda / \mu$). -/
theorem cocQueuePMF_homRingPolicy_four_zero_toReal {lam mu : ℝ}
    (hlam : 0 < lam) (hlt : lam < mu) :
    (cocQueuePMF 4 lam mu (homRingPolicy 4)
      (isProbDist_homRingPolicy (by decide))
      (isCocStable_homRingPolicy_four hlam hlt) 0).toReal =
      (1 - lam / mu) * (2 - lam / mu) * (3 - 2 * (lam / mu)) / (6 - lam / mu) := by
  have heq : cocQueuePMF 4 lam mu (homRingPolicy 4)
      (isProbDist_homRingPolicy (by decide)) (isCocStable_homRingPolicy_four hlam hlt) =
      cocQueuePMF 4 lam mu (hetRingPolicy 4 (1 / 2))
      (isProbDist_hetRingPolicy_four_of_mem_Icc ⟨by norm_num, by norm_num⟩)
      (isCocStable_hetRingPolicy_four_of_mem_Icc ⟨by norm_num, by norm_num⟩ hlam hlt) :=
    cocQueuePMF_eq_of_alphaCoeff_eq _ _ _ _ fun q ↦ by rw [homRingPolicy_def]
  rw [heq, cocQueuePMF_hetRingPolicy_four_zero_toReal ⟨by norm_num, by norm_num⟩ hlam hlt]
  exact homRing_four_prefactor_eq ((div_lt_one (hlam.trans hlt)).mpr hlt)

/-- Closed-form stationary queue-length distribution for the four-server homogeneous ring
($\varepsilon = 1 / 2$, $0 < \lambda < \mu$, $q \in \mathbb{N}$):
$\mathbb{P}\{Q^{\mathrm{hom}}_4 = q\} = \frac{(1 - \rho)(2 - \rho)(3 - 2\rho)}{6 - \rho}
  \{-6(2\rho / 3)^q + 2(\rho / 2)^q + 5\rho^q\}$ with $\rho = \lambda / \mu$. -/
theorem cocQueuePMF_homRingPolicy_four_toReal {lam mu : ℝ}
    (hlam : 0 < lam) (hlt : lam < mu) (q : ℕ) :
    (cocQueuePMF 4 lam mu (homRingPolicy 4)
      (isProbDist_homRingPolicy (by decide))
      (isCocStable_homRingPolicy_four hlam hlt) q).toReal =
      (1 - lam / mu) * (2 - lam / mu) * (3 - 2 * (lam / mu)) / (6 - lam / mu) *
        (-6 * (2 * (lam / mu) / 3) ^ q + 2 * ((lam / mu) / 2) ^ q +
          5 * (lam / mu) ^ q) := by
  have heq : cocQueuePMF 4 lam mu (homRingPolicy 4)
      (isProbDist_homRingPolicy (by decide)) (isCocStable_homRingPolicy_four hlam hlt) =
      cocQueuePMF 4 lam mu (hetRingPolicy 4 (1 / 2))
      (isProbDist_hetRingPolicy_four ⟨by norm_num, by norm_num⟩)
      (isCocStable_hetRingPolicy_four ⟨by norm_num, by norm_num⟩ hlam hlt) :=
    cocQueuePMF_eq_of_alphaCoeff_eq _ _ _ _ fun k ↦ by rw [homRingPolicy_def]
  rw [heq, cocQueuePMF_hetRingPolicy_four_toReal ⟨by norm_num, by norm_num⟩
    (by norm_num) (by norm_num) hlam hlt q,
    homRing_four_prefactor_eq ((div_lt_one (hlam.trans hlt)).mpr hlt)]
  congr 1
  have hh1 : (1 - (1 / 2 : ℝ)) * (lam / mu) = (lam / mu) / 2 := by ring
  have hh2 : (1 / 2 : ℝ) * (lam / mu) = (lam / mu) / 2 := by ring
  rw [hh1, hh2]
  ring

end HetRingFour

end Papers.arxiv_2111_05777
