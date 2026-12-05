module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Batya Kenig, "Approximate Implication with
   d-Separation", arXiv:2105.14463 (v1), https://arxiv.org/abs/2105.14463. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_14463.ExactImplication
public import PaperLib.Probability.GraphicalModel.BayesianNetwork

import PaperLib.InformationTheory.Entropy.IMeasure
import PaperLib.Probability.GraphicalModel.DSeparation
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.StdBasis

/-!
# Active-Trail Polymatroid Completeness for d-Separation

Linear-subspace polymatroid construction establishing completeness of `d`-separation with respect
to polymatroids (`gammaSet`) and positive polymatroids (`deltaSet`, for marginal consequents) in
Batya Kenig, *"Approximate Implication with d-Separation"* (`arXiv:2105.14463v1`).

Given an acyclic digraph `D` with a strict topological ordering `e : Fin n ≃ I` and an active
trail `γ` from `a ∈ A` to `b ∈ B` given `C` with `K` interior colliders, we assign each vertex a
subspace of `Fin (K + 1) → ℚ` spanned by basis vectors along the `K + 1` collider-free segments
and adjacent sums along directed paths from each collider into `C`. The resulting linear-rank
polymatroid satisfies every local Markov independence `({e i}; prefix \ pa | pa)` while giving
`I_h(A; B | C) = 1 > 0`. When `C = ∅`, the trail has zero colliders and yields a single-atom
positive polymatroid in `deltaSet`.

## Main declarations

- `Papers.arxiv_2105_14463.linearPolymatroid`: subspace-dimension polymatroid rank function
  `S ↦ (Module.finrank ℚ (⨆ i ∈ S, W i) : ℝ)`.
- `Papers.arxiv_2105_14463.isPolymatroidRank_linearPolymatroid`: every subspace family induces
  a polymatroid rank function in `gammaSet`.
- `Papers.arxiv_2105_14463.exists_polymatroid_witness_of_not_dSeparated`: completeness of
  `d`-separation against `gammaSet` on ordered acyclic digraphs.
- `Papers.arxiv_2105_14463.exists_positive_polymatroid_witness_of_not_dSeparated_empty`:
  completeness of unconditional (`C = ∅`) `d`-separation against `deltaSet`.

## Source correspondence

Supports the completeness direction of d-separation and recursive-basis exact implication in
Sections 1, 2.3, 4.1, and 6 of `mainNoFDs.tex`
(`arXiv:2105.14463v1`).

## Formalization notes

None for this module. See `Papers/arxiv_2105_14463/README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open Finset InformationTheory Relation

namespace Papers.arxiv_2105_14463

/-! ### 1. Linear-Subspace Polymatroids -/

section LinearPolymatroid

/-- The linear polymatroid rank function `S ↦ finrank_ℚ (⨆ i ∈ S, W i)` associated with a family
`W` of subspaces of `Fin m → ℚ`. -/
def linearPolymatroid {I : Type*} {m : ℕ} (W : I → Submodule ℚ (Fin m → ℚ)) (S : Finset I) : ℝ :=
  (Module.finrank ℚ (⨆ i ∈ S, W i : Submodule ℚ (Fin m → ℚ)) : ℝ)

/-- Definitional unfolding of `linearPolymatroid`. -/
lemma linearPolymatroid_def {I : Type*} {m : ℕ} (W : I → Submodule ℚ (Fin m → ℚ)) (S : Finset I) :
    linearPolymatroid W S = (Module.finrank ℚ (⨆ i ∈ S, W i : Submodule ℚ (Fin m → ℚ)) : ℝ) := rfl

private lemma biSup_union_eq {I : Type*} [DecidableEq I] {m : ℕ}
    (W : I → Submodule ℚ (Fin m → ℚ)) (S T : Finset I) :
    (⨆ i ∈ S ∪ T, W i) = (⨆ i ∈ S, W i) ⊔ (⨆ i ∈ T, W i) := by
  apply le_antisymm
  · refine iSup₂_le fun i hi ↦ ?_
    rcases Finset.mem_union.mp hi with hiS | hiT
    · exact le_sup_of_le_left (le_iSup₂ (f := fun j _ ↦ W j) i hiS)
    · exact le_sup_of_le_right (le_iSup₂ (f := fun j _ ↦ W j) i hiT)
  · refine sup_le ?_ ?_
    · exact iSup₂_le fun i hiS ↦ le_iSup₂ (f := fun j _ ↦ W j) i (Finset.mem_union_left T hiS)
    · exact iSup₂_le fun i hiT ↦ le_iSup₂ (f := fun j _ ↦ W j) i (Finset.mem_union_right S hiT)

private lemma biSup_inter_le {I : Type*} [DecidableEq I] {m : ℕ}
    (W : I → Submodule ℚ (Fin m → ℚ)) (S T : Finset I) :
    (⨆ i ∈ S ∩ T, W i) ≤ (⨆ i ∈ S, W i) ⊓ (⨆ i ∈ T, W i) := by
  refine iSup₂_le fun i hi ↦ ?_
  rcases Finset.mem_inter.mp hi with ⟨hiS, hiT⟩
  exact le_inf (le_iSup₂ (f := fun j _ ↦ W j) i hiS) (le_iSup₂ (f := fun j _ ↦ W j) i hiT)

/-- Every family of subspaces `W : I → Submodule ℚ (Fin m → ℚ)` induces a polymatroid rank
function in `gammaSet I`. -/
theorem isPolymatroidRank_linearPolymatroid {I : Type*} [DecidableEq I] {m : ℕ}
    (W : I → Submodule ℚ (Fin m → ℚ)) :
    IsPolymatroidRank (linearPolymatroid W) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [linearPolymatroid_def]
  · intro S T hST
    rw [linearPolymatroid_def, linearPolymatroid_def]
    exact Nat.cast_le.mpr (Submodule.finrank_mono (iSup₂_le fun i hi ↦
      le_iSup₂ (f := fun j _ ↦ W j) i (hST hi)))
  · intro S T
    rw [linearPolymatroid_def, linearPolymatroid_def, linearPolymatroid_def, linearPolymatroid_def,
      biSup_union_eq]
    let US : Submodule ℚ (Fin m → ℚ) := ⨆ i ∈ S, W i
    let UT : Submodule ℚ (Fin m → ℚ) := ⨆ i ∈ T, W i
    let Ucap : Submodule ℚ (Fin m → ℚ) := ⨆ i ∈ S ∩ T, W i
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq US UT
    have hle : Module.finrank ℚ Ucap ≤ Module.finrank ℚ (US ⊓ UT : Submodule ℚ (Fin m → ℚ)) :=
      Submodule.finrank_mono (biSup_inter_le W S T)
    have hnat : Module.finrank ℚ (US ⊔ UT : Submodule ℚ (Fin m → ℚ)) +
        Module.finrank ℚ Ucap ≤
        Module.finrank ℚ US + Module.finrank ℚ UT := by omega
    exact_mod_cast hnat

private lemma condMutualInfo_linearPolymatroid_eq_zero_of_inf_le {I : Type*} [DecidableEq I]
    {m : ℕ} (W : I → Submodule ℚ (Fin m → ℚ)) {X Y Z : Finset I}
    (hinf : (⨆ i ∈ X, W i) ⊓ (⨆ i ∈ Z ∪ Y, W i) ≤ (⨆ i ∈ Z, W i)) :
    condMutualInfo (linearPolymatroid W) X Y Z = 0 := by
  let UX : Submodule ℚ (Fin m → ℚ) := ⨆ i ∈ X, W i
  let UY : Submodule ℚ (Fin m → ℚ) := ⨆ i ∈ Y, W i
  let UZ : Submodule ℚ (Fin m → ℚ) := ⨆ i ∈ Z, W i
  let UZY : Submodule ℚ (Fin m → ℚ) := ⨆ i ∈ Z ∪ Y, W i
  have hUYZ : (⨆ i ∈ Y ∪ Z, W i) = UZY := by simp only [UZY, Finset.union_comm Y Z]
  have hZle : UZ ≤ UZY := iSup₂_le fun i hi ↦
    le_iSup₂ (f := fun j _ ↦ W j) i (Finset.mem_union_left Y hi)
  have hinf_eq : UX ⊓ UZ = UX ⊓ UZY := by
    refine le_antisymm (inf_le_inf_left UX hZle) ?_
    exact le_inf inf_le_left hinf
  have hmod1 := Submodule.finrank_sup_add_finrank_inf_eq UZ UX
  have hmod2 := Submodule.finrank_sup_add_finrank_inf_eq UZY UX
  rw [inf_comm UZ UX, hinf_eq, inf_comm UX UZY] at hmod1
  rw [condMutualInfo_def, linearPolymatroid_def, linearPolymatroid_def,
    linearPolymatroid_def, linearPolymatroid_def,
    biSup_union_eq W X Z, hUYZ, biSup_union_eq W (X ∪ Y) Z, biSup_union_eq W X Y]
  have hsup_eq : (UX ⊔ UY) ⊔ UZ = UZY ⊔ UX := by
    rw [show UZY = UZ ⊔ UY from biSup_union_eq W Z Y]
    ac_rfl
  change (Module.finrank ℚ (UX ⊔ UZ : Submodule ℚ (Fin m → ℚ)) : ℝ) +
      (Module.finrank ℚ UZY : ℝ) -
      (Module.finrank ℚ ((UX ⊔ UY) ⊔ UZ : Submodule ℚ (Fin m → ℚ)) : ℝ) -
      (Module.finrank ℚ UZ : ℝ) = 0
  rw [hsup_eq, sup_comm UX UZ]
  have hnat : Module.finrank ℚ (UZ ⊔ UX : Submodule ℚ (Fin m → ℚ)) + Module.finrank ℚ UZY =
      Module.finrank ℚ (UZY ⊔ UX : Submodule ℚ (Fin m → ℚ)) + Module.finrank ℚ UZ := by omega
  have hreal : (Module.finrank ℚ (UZ ⊔ UX : Submodule ℚ (Fin m → ℚ)) : ℝ) +
      (Module.finrank ℚ UZY : ℝ) =
      (Module.finrank ℚ (UZY ⊔ UX : Submodule ℚ (Fin m → ℚ)) : ℝ) +
      (Module.finrank ℚ UZ : ℝ) := by exact_mod_cast hnat
  linarith

end LinearPolymatroid

/-! ### 2. Alternating-Sum Kernel and Spanning Basis in `Fin (K + 1) → ℚ` -/

section AlternatingKernel

private def vecT (K : ℕ) (m : Fin (K + 1)) : Fin (K + 1) → ℚ :=
  Pi.single m (1 : ℚ)

private def vecP (K : ℕ) (j : Fin K) : Fin (K + 1) → ℚ :=
  Pi.single j.castSucc (1 : ℚ) + Pi.single j.succ (1 : ℚ)

private def altSum (K : ℕ) : (Fin (K + 1) → ℚ) →ₗ[ℚ] ℚ where
  toFun x := ∑ m : Fin (K + 1), (-1 : ℚ) ^ m.val * x m
  map_add' x y := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring

private lemma altSum_vecT (K : ℕ) (m : Fin (K + 1)) :
    altSum K (vecT K m) = (-1 : ℚ) ^ m.val := by
  simp [altSum, vecT, Pi.single_apply]

private lemma altSum_vecP (K : ℕ) (j : Fin K) :
    altSum K (vecP K j) = 0 := by
  rw [vecP, map_add]
  have h1 : altSum K (Pi.single j.castSucc (1 : ℚ)) = (-1 : ℚ) ^ j.val := by
    simpa [vecT] using altSum_vecT K j.castSucc
  have h2 : altSum K (Pi.single j.succ (1 : ℚ)) = (-1 : ℚ) ^ (j.val + 1) := by
    simpa [vecT] using altSum_vecT K j.succ
  rw [h1, h2, pow_succ]
  ring

private lemma ker_altSum_le_span_vecP (K : ℕ) :
    LinearMap.ker (altSum K) ≤ ⨆ j : Fin K, Submodule.span ℚ {vecP K j} := by
  intro x hx
  rw [LinearMap.mem_ker] at hx
  let pAlt : ℕ → ℚ := fun k ↦
    ∑ r : Fin (K + 1) with r.val ≤ k, (-1 : ℚ) ^ r.val * x r
  let y : Fin (K + 1) → ℚ :=
    ∑ j : Fin K, ((-1 : ℚ) ^ j.val * pAlt j.val) • vecP K j
  have hy_mem : y ∈ ⨆ j : Fin K, Submodule.span ℚ {vecP K j} := by
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    exact Submodule.mem_iSup_of_mem j
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
  have hy_eq : y = x := by
    ext m
    simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecP, Pi.add_apply, mul_add]
    rw [Finset.sum_add_distrib]
    have hsum1 : ∑ j : Fin K, (-1 : ℚ) ^ j.val * pAlt j.val *
        (Pi.single j.castSucc (1 : ℚ) : Fin (K + 1) → ℚ) m =
        if hm : m.val < K then (-1 : ℚ) ^ m.val * pAlt m.val else 0 := by
      split_ifs with hm
      · let jm : Fin K := ⟨m.val, hm⟩
        rw [Finset.sum_eq_single jm]
        · have hjm : jm.castSucc = m := Fin.ext rfl
          simp [hjm, jm]
        · intro j _ hjne
          have hne : m ≠ j.castSucc := fun heq ↦ hjne (Fin.ext (by
            have := congrArg Fin.val heq; simpa [jm] using this.symm))
          simp [hne]
        · intro h; exact (h (Finset.mem_univ jm)).elim
      · refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : m ≠ j.castSucc := fun heq ↦ hm (by
          have := congrArg Fin.val heq; simp only [Fin.val_castSucc] at this; omega)
        simp [hne]
    have hsum2 : ∑ j : Fin K, (-1 : ℚ) ^ j.val * pAlt j.val *
        (Pi.single j.succ (1 : ℚ) : Fin (K + 1) → ℚ) m =
        if hm : 0 < m.val then (-1 : ℚ) ^ (m.val - 1) * pAlt (m.val - 1) else 0 := by
      split_ifs with hm
      · let jm : Fin K := ⟨m.val - 1, by omega⟩
        rw [Finset.sum_eq_single jm]
        · have hjm : jm.succ = m := Fin.ext (by simp [jm]; omega)
          simp [hjm, jm]
        · intro j _ hjne
          have hne : m ≠ j.succ := fun heq ↦ hjne (Fin.ext (by
            have := congrArg Fin.val heq; simp only [Fin.val_succ] at this; simp [jm]; omega))
          simp [hne]
        · intro h; exact (h (Finset.mem_univ jm)).elim
      · refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : m ≠ j.succ := fun heq ↦ hm (by
          have := congrArg Fin.val heq; simp only [Fin.val_succ] at this; omega)
        simp [hne]
    rw [hsum1, hsum2]
    have hpAlt_step : ∀ (t : Fin (K + 1)), 0 < t.val →
        pAlt t.val = pAlt (t.val - 1) + (-1 : ℚ) ^ t.val * x t := by
      intro t ht
      have hfilt : Finset.univ.filter (fun r : Fin (K + 1) ↦ r.val ≤ t.val) =
          insert t (Finset.univ.filter (fun r : Fin (K + 1) ↦ r.val ≤ t.val - 1)) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot : t ∉ Finset.univ.filter (fun r : Fin (K + 1) ↦ r.val ≤ t.val - 1) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      dsimp only [pAlt]
      rw [hfilt, Finset.sum_insert hnot, add_comm]
    have hpAlt_zero : pAlt 0 = x 0 := by
      have hfilt : Finset.univ.filter (fun r : Fin (K + 1) ↦ r.val ≤ 0) = {0} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
          Fin.val_zero]
        omega
      dsimp only [pAlt]
      rw [hfilt]
      simp
    have hpAlt_last : pAlt K = 0 := by
      have hfilt : Finset.univ.filter (fun r : Fin (K + 1) ↦ r.val ≤ K) = Finset.univ := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact Nat.le_of_lt_succ r.isLt
      dsimp only [pAlt]
      rw [hfilt]
      simpa [altSum] using hx
    have hpow_sq : ∀ n : ℕ, (-1 : ℚ) ^ n * (-1 : ℚ) ^ n = 1 := fun n ↦ by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    by_cases hlt : m.val < K
    · by_cases hpos : 0 < m.val
      · simp only [hlt, hpos, ↓reduceDIte]
        rw [hpAlt_step m hpos]
        have hpow : (-1 : ℚ) ^ m.val = -((-1 : ℚ) ^ (m.val - 1)) := by
          have : m.val = (m.val - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
          ring
        have hsq := hpow_sq m.val
        calc
          (-1 : ℚ) ^ m.val * (pAlt (m.val - 1) + (-1 : ℚ) ^ m.val * x m) +
              (-1 : ℚ) ^ (m.val - 1) * pAlt (m.val - 1)
              = ((-1 : ℚ) ^ m.val + (-1 : ℚ) ^ (m.val - 1)) * pAlt (m.val - 1) +
                ((-1 : ℚ) ^ m.val * (-1 : ℚ) ^ m.val) * x m := by ring
          _ = ((-1 : ℚ) ^ m.val + (-1 : ℚ) ^ (m.val - 1)) * pAlt (m.val - 1) + 1 * x m := by
              rw [hsq]
          _ = x m := by rw [hpow]; ring
      · have hm0 : m = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
        subst hm0
        rw [dite_eq_left hlt, dite_eq_right hpos]
        simp [hpAlt_zero]
    · have hmK : m.val = K := by omega
      by_cases hpos : 0 < m.val
      · simp only [hlt, hpos, ↓reduceDIte]
        have hstep := hpAlt_step m hpos
        rw [hmK, hpAlt_last] at hstep
        have hpprev : pAlt (K - 1) = -((-1 : ℚ) ^ K * x m) := by linarith
        rw [hmK, hpprev]
        have hpow : (-1 : ℚ) ^ K = -((-1 : ℚ) ^ (K - 1)) := by
          have : K = (K - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
          ring
        have hsq := hpow_sq (K - 1)
        calc
          0 + (-1 : ℚ) ^ (K - 1) * -((-1 : ℚ) ^ K * x m)
              = ((-1 : ℚ) ^ (K - 1) * (-1 : ℚ) ^ (K - 1)) * x m := by rw [hpow]; ring
          _ = x m := by rw [hsq, one_mul]
      · have hK0 : K = 0 := by omega
        have hm0 : m = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
        subst hm0
        simp only [hlt, hpos, ↓reduceDIte, add_zero]
        have h0 : x 0 = 0 := by
          have h1 : pAlt 0 = pAlt K := congrArg pAlt hK0.symm
          rw [hpAlt_zero, hpAlt_last] at h1
          exact h1
        exact h0.symm
  exact hy_eq ▸ hy_mem

private lemma finrank_ker_altSum (K : ℕ) :
    Module.finrank ℚ (LinearMap.ker (altSum K)) = K := by
  have hsurj : LinearMap.range (altSum K) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro q
    refine ⟨q • vecT K 0, ?_⟩
    rw [map_smul, altSum_vecT]
    simp
  have hrt := LinearMap.finrank_range_add_finrank_ker (altSum K)
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrt
  omega

private lemma finrank_sup_eq_succ_of_notMem_ker (K : ℕ) {U : Submodule ℚ (Fin (K + 1) → ℚ)}
    {v : Fin (K + 1) → ℚ} (hvU : v ∈ U) (hvker : altSum K v ≠ 0) :
    Module.finrank ℚ (LinearMap.ker (altSum K) ⊔ U : Submodule ℚ (Fin (K + 1) → ℚ)) = K + 1 := by
  have hlt : LinearMap.ker (altSum K) < LinearMap.ker (altSum K) ⊔ U := by
    refine lt_of_le_of_ne le_sup_left fun heq ↦ hvker ?_
    have hvmem : v ∈ LinearMap.ker (altSum K) := heq.symm ▸ Submodule.mem_sup_right hvU
    exact LinearMap.mem_ker.mp hvmem
  have hlt_fr : Module.finrank ℚ (LinearMap.ker (altSum K)) <
      Module.finrank ℚ (LinearMap.ker (altSum K) ⊔ U : Submodule ℚ (Fin (K + 1) → ℚ)) :=
    Submodule.finrank_lt_finrank_of_lt hlt
  have hle_top :
      Module.finrank ℚ (LinearMap.ker (altSum K) ⊔ U : Submodule ℚ (Fin (K + 1) → ℚ)) ≤ K + 1 := by
    have h1 := Submodule.finrank_le (LinearMap.ker (altSum K) ⊔ U)
    simpa [Module.finrank_fin_fun] using h1
  rw [finrank_ker_altSum K] at hlt_fr
  omega

end AlternatingKernel

/-! ### 3. Directed Path Finsets and Active-Trail Segment Decomposition -/

section ActiveTrailDecomposition

private lemma exists_directed_finset_path {I : Type*} {D : Digraph I}
    {u v : I} (huv : ReflTransGen D.Adj u v) :
    ∃ P : Finset I, u ∈ P ∧ v ∈ P ∧ (∀ w ∈ P, ReflTransGen D.Adj u w) ∧
      ∀ w ∈ P, w ≠ u → ∃ p ∈ P, D.Adj p w := by
  classical
  induction huv with
  | refl =>
    exact ⟨{u}, Finset.mem_singleton_self u, Finset.mem_singleton_self u,
      fun w hw ↦ by rw [Finset.mem_singleton.mp hw],
      fun w hw hne ↦ (hne (Finset.mem_singleton.mp hw)).elim⟩
  | @tail b c hub hbc ih =>
    rcases ih with ⟨P, huP, hbP, hreach, hpar⟩
    refine ⟨insert c P, Finset.mem_insert_of_mem huP, Finset.mem_insert_self c P, ?_, ?_⟩
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hwP
      · exact hub.tail hbc
      · exact hreach w hwP
    · intro w hw hne
      rcases Finset.mem_insert.mp hw with rfl | hwP
      · exact ⟨b, Finset.mem_insert_of_mem hbP, hbc⟩
      · rcases hpar w hwP hne with ⟨p, hpP, hpw⟩
        exact ⟨p, Finset.mem_insert_of_mem hpP, hpw⟩

private lemma directed_tree_of_colliderFree_segment {I : Type*} {n : ℕ} [DecidableEq I]
    {D : Digraph I} {e : Fin n ≃ I}
    (hord : ∀ ⦃u v : I⦄, D.Adj u v → e.symm u < e.symm v)
    {a b : I} {γ : D.toSimpleGraphInclusive.Walk a b}
    {lo hi : ℕ} (hlohi : lo ≤ hi) (hhi : hi ≤ γ.length)
    (hno_col : ∀ r ∈ Finset.Icc lo hi, 0 < r → r < γ.length →
      ¬ (D.Adj (γ.getVert (r - 1)) (γ.getVert r) ∧ D.Adj (γ.getVert (r + 1)) (γ.getVert r))) :
    ∃ s ∈ (Finset.Icc lo hi).image γ.getVert,
      (∀ v ∈ (Finset.Icc lo hi).image γ.getVert, e.symm s ≤ e.symm v) ∧
      (∀ v ∈ (Finset.Icc lo hi).image γ.getVert, v ≠ s →
        ∃ p ∈ (Finset.Icc lo hi).image γ.getVert, D.Adj p v) := by
  have hne : (Finset.Icc lo hi).Nonempty := ⟨lo, Finset.mem_Icc.mpr ⟨le_rfl, hlohi⟩⟩
  obtain ⟨r₀, hr₀_mem, hr₀_min⟩ :=
    Finset.exists_min_image (Finset.Icc lo hi) (fun r ↦ e.symm (γ.getVert r)) hne
  have hr₀_bounds := Finset.mem_Icc.mp hr₀_mem
  have hadj_right : ∀ d : ℕ, ∀ r : ℕ, r - r₀ = d → r₀ < r → r ≤ hi →
      D.Adj (γ.getVert (r - 1)) (γ.getVert r) := by
    intro d
    induction d with
    | zero => intro r hd hlt; omega
    | succ d ih =>
      intro r hd hlt hrhi
      have hskel := γ.adj_getVert_succ (i := r - 1) (by omega)
      rw [show r - 1 + 1 = r by omega] at hskel
      simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hskel
      rcases hskel.2 with hfwd | hbwd
      · exact hfwd
      · exfalso
        by_cases hd0 : d = 0
        · have hr1 : r - 1 = r₀ := by omega
          rw [hr1] at hbwd
          have hlt_ord := hord hbwd
          have hmin := hr₀_min r (Finset.mem_Icc.mpr ⟨by omega, hrhi⟩)
          exact not_lt_of_ge hmin hlt_ord
        · have hprev := ih (r - 1) (by omega) (by omega) (by omega)
          have hcol := hno_col (r - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (by omega) (by omega)
          rw [show r - 1 + 1 = r by omega] at hcol
          exact hcol ⟨hprev, hbwd⟩
  have hadj_left : ∀ d : ℕ, ∀ r : ℕ, r₀ - r = d → lo ≤ r → r < r₀ →
      D.Adj (γ.getVert (r + 1)) (γ.getVert r) := by
    intro d
    induction d with
    | zero => intro r hd _ hlt; omega
    | succ d ih =>
      intro r hd hlor hlt
      have hskel := γ.adj_getVert_succ (i := r) (by omega)
      simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hskel
      rcases hskel.2 with hfwd | hbwd
      · exfalso
        by_cases hd0 : d = 0
        · have hr1 : r + 1 = r₀ := by omega
          rw [hr1] at hfwd
          have hlt_ord := hord hfwd
          have hmin := hr₀_min r (Finset.mem_Icc.mpr ⟨hlor, by omega⟩)
          exact not_lt_of_ge hmin hlt_ord
        · have hnext := ih (r + 1) (by omega) (by omega) (by omega)
          have hcol := hno_col (r + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            (by omega) (by omega)
          rw [show r + 1 - 1 = r by omega, show r + 1 + 1 = r + 2 by omega] at hcol
          exact hcol ⟨hfwd, hnext⟩
      · exact hbwd
  refine ⟨γ.getVert r₀, Finset.mem_image_of_mem γ.getVert hr₀_mem, ?_, ?_⟩
  · intro v hv
    rcases Finset.mem_image.mp hv with ⟨r, hr, rfl⟩
    exact hr₀_min r hr
  · intro v hv hvne
    rcases Finset.mem_image.mp hv with ⟨r, hr, rfl⟩
    have hr_bounds := Finset.mem_Icc.mp hr
    have hr_ne : r ≠ r₀ := fun heq ↦ hvne (congrArg γ.getVert heq)
    rcases lt_or_gt_of_ne hr_ne with hlt | hgt
    · exact ⟨γ.getVert (r + 1),
        Finset.mem_image_of_mem γ.getVert (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
        hadj_left (r₀ - r) r rfl hr_bounds.1 hlt⟩
    · exact ⟨γ.getVert (r - 1),
        Finset.mem_image_of_mem γ.getVert (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
        hadj_right (r - r₀) r rfl hgt hr_bounds.2⟩

private lemma symm_le_of_reflTransGen {I : Type*} {n : ℕ} {D : Digraph I} {e : Fin n ≃ I}
    (hord : ∀ ⦃u v : I⦄, D.Adj u v → e.symm u < e.symm v) {u v : I}
    (huv : ReflTransGen D.Adj u v) : e.symm u ≤ e.symm v := by
  induction huv with
  | refl => exact le_rfl
  | tail _ hxy ih => exact ih.trans (le_of_lt (hord hxy))

/-- **Polymatroid completeness of `d`-separation on ordered acyclic digraphs**: if `A` and `B` are
not d-separated given `C` in an acyclic digraph `D` ordered by `e : Fin n ≃ I`, then there exists a
polymatroid rank function `h ∈ gammaSet I` vanishing on every ordered local Markov triple
`({e i}; {e j | j < i} \ pa(e i) | pa(e i))` while satisfying `0 < condMutualInfo h A B C`. -/
theorem exists_polymatroid_witness_of_not_dSeparated {I : Type*} {n : ℕ} [DecidableEq I]
    {D : Digraph I} (hD : D.IsAcyclic) {e : Fin n ≃ I}
    (hord : ∀ ⦃u v : I⦄, D.Adj u v → e.symm u < e.symm v)
    {R B : Fin n → Finset I}
    (hcov : ∀ i, R i ∪ B i = (Finset.univ.filter (· < i)).image e)
    (hpa : ∀ i u, D.Adj u (e i) ↔ u ∈ B i)
    {A Bset C : Finset I}
    (hnot : ¬ D.DSeparated (A : Set I) (Bset : Set I) (C : Set I)) :
    ∃ h ∈ gammaSet I,
      (∀ i : Fin n, condMutualInfo h {e i} (R i) (B i) = 0) ∧
      0 < condMutualInfo h A Bset C := by
  classical
  rw [Digraph.dSeparated_iff] at hnot
  push Not at hnot
  rcases hnot with ⟨a, haA, b, hbB, γ, hγ⟩
  let L : ℕ := γ.length
  let isCol : ℕ → Prop := fun k ↦
    0 < k ∧ k < L ∧ D.Adj (γ.getVert (k - 1)) (γ.getVert k) ∧
      D.Adj (γ.getVert (k + 1)) (γ.getVert k)
  let Q : Finset ℕ := (Finset.Ioo 0 L).filter isCol
  let K : ℕ := Q.card
  let q : Fin K ↪o ℕ := Q.orderEmbOfFin rfl
  have hq_mem : ∀ j : Fin K, q j ∈ Q := fun j ↦ Q.orderEmbOfFin_mem rfl j
  have hq_col : ∀ j : Fin K, isCol (q j) := fun j ↦ (Finset.mem_filter.mp (hq_mem j)).2
  have hq_gap : ∀ (j₁ j₂ : Fin K), j₁ < j₂ → q j₁ + 1 < q j₂ := by
    intro j₁ j₂ hjlt
    have hlt : q j₁ < q j₂ := q.strictMono hjlt
    by_contra hle
    have heq : q j₂ = q j₁ + 1 := by omega
    have hc1 := hq_col j₁
    have hc2 := hq_col j₂
    dsimp only [isCol] at hc1 hc2
    rw [heq, show q j₁ + 1 - 1 = q j₁ by omega] at hc2
    exact hD.isOriented.not_adj_symm hc1.2.2.2 hc2.2.2.1
  let lo : Fin (K + 1) → ℕ := fun m ↦
    if hm : m.val = 0 then 0 else q ⟨m.val - 1, by omega⟩ + 1
  let hi : Fin (K + 1) → ℕ := fun m ↦
    if hm : m.val = K then L else q ⟨m.val, by omega⟩ - 1
  have hlohi : ∀ m : Fin (K + 1), lo m ≤ hi m := by
    intro m
    dsimp only [lo, hi]
    split_ifs with h0 hK
    · exact Nat.zero_le L
    · have := (hq_col ⟨m.val, by omega⟩).1; omega
    · have := (hq_col ⟨m.val - 1, by omega⟩).2.1; omega
    · have hlt_fin : (⟨m.val - 1, by omega⟩ : Fin K) < ⟨m.val, by omega⟩ :=
        Fin.mk_lt_mk.mpr (by omega)
      have := hq_gap ⟨m.val - 1, by omega⟩ ⟨m.val, by omega⟩ hlt_fin
      omega
  have hhi_le : ∀ m : Fin (K + 1), hi m ≤ L := by
    intro m
    dsimp only [hi]
    split_ifs with hK
    · exact le_rfl
    · have := (hq_col ⟨m.val, by omega⟩).2.1; omega
  have hseg_no_col : ∀ m : Fin (K + 1), ∀ r ∈ Finset.Icc (lo m) (hi m), 0 < r → r < L →
      ¬ (D.Adj (γ.getVert (r - 1)) (γ.getVert r) ∧ D.Adj (γ.getVert (r + 1)) (γ.getVert r)) := by
    intro m r hr h0 hL hcol
    have hrQ : r ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨h0, hL⟩, h0, hL, hcol⟩
    obtain ⟨j, hj⟩ := (Q.range_orderEmbOfFin rfl).symm.subset hrQ
    have hrb := Finset.mem_Icc.mp hr
    have hlo_b : lo m ≤ q j := hj ▸ hrb.1
    have hhi_b : q j ≤ hi m := hj ▸ hrb.2
    dsimp only [lo] at hlo_b
    dsimp only [hi] at hhi_b
    by_cases h0m : m.val = 0
    · by_cases hKm : m.val = K
      · have hjK : j.val < K := j.isLt
        omega
      · simp only [hKm, ↓reduceDIte] at hhi_b
        have hlt : q j < q ⟨m.val, by omega⟩ := by
          have := (hq_col ⟨m.val, by omega⟩).1; omega
        have hjlt := q.lt_iff_lt.mp hlt
        simp only [Fin.lt_def, h0m] at hjlt
        omega
    · simp only [h0m, ↓reduceDIte] at hlo_b
      have hgt : q ⟨m.val - 1, by omega⟩ < q j := by omega
      have hjgt := q.lt_iff_lt.mp hgt
      by_cases hKm : m.val = K
      · simp only [Fin.lt_def] at hjgt
        omega
      · simp only [hKm, ↓reduceDIte] at hhi_b
        have hlt : q j < q ⟨m.val, by omega⟩ := by
          have := (hq_col ⟨m.val, by omega⟩).1; omega
        have hjlt := q.lt_iff_lt.mp hlt
        simp only [Fin.lt_def] at hjgt hjlt
        omega
  let T : Fin (K + 1) → Finset I := fun m ↦ (Finset.Icc (lo m) (hi m)).image γ.getVert
  have hT_tree : ∀ m : Fin (K + 1), ∃ s ∈ T m,
      (∀ v ∈ T m, e.symm s ≤ e.symm v) ∧
      (∀ v ∈ T m, v ≠ s → ∃ p ∈ T m, D.Adj p v) := fun m ↦
    directed_tree_of_colliderFree_segment hord (hlohi m) (hhi_le m) (hseg_no_col m)
  let s : Fin (K + 1) → I := fun m ↦ Classical.choose (hT_tree m)
  have hs_spec : ∀ m : Fin (K + 1), s m ∈ T m ∧ (∀ v ∈ T m, e.symm (s m) ≤ e.symm v) ∧
      (∀ v ∈ T m, v ≠ s m → ∃ p ∈ T m, D.Adj p v) := fun m ↦
    Classical.choose_spec (hT_tree m)
  have hcol_anc : ∀ j : Fin K, ∃ c ∈ C, ReflTransGen D.Adj (γ.getVert (q j)) c := by
    intro j
    have hc := hq_col j
    have hact := (hγ.1.2.2 (q j - 1) (by omega)).1
    rw [show q j - 1 + 1 = q j by omega, show q j - 1 + 2 = q j + 1 by omega] at hact
    obtain ⟨c, hcC, hreach⟩ := hact ⟨hc.2.2.1, hc.2.2.2⟩
    exact ⟨c, hcC, hreach⟩
  have hP_ex : ∀ j : Fin K, ∃ P : Finset I,
      γ.getVert (q j) ∈ P ∧ (∃ c ∈ C, c ∈ P) ∧
      (∀ w ∈ P, ReflTransGen D.Adj (γ.getVert (q j)) w) ∧
      (∀ w ∈ P, w ≠ γ.getVert (q j) → ∃ p ∈ P, D.Adj p w) := by
    intro j
    obtain ⟨c, hcC, hreach⟩ := hcol_anc j
    obtain ⟨P, hqP, hcP, hre, hpar⟩ := exists_directed_finset_path hreach
    exact ⟨P, hqP, ⟨c, hcC, hcP⟩, hre, hpar⟩
  let P : Fin K → Finset I := fun j ↦ Classical.choose (hP_ex j)
  have hP_spec : ∀ j : Fin K, γ.getVert (q j) ∈ P j ∧ (∃ c ∈ C, c ∈ P j) ∧
      (∀ w ∈ P j, ReflTransGen D.Adj (γ.getVert (q j)) w) ∧
      (∀ w ∈ P j, w ≠ γ.getVert (q j) → ∃ p ∈ P j, D.Adj p w) := fun j ↦
    Classical.choose_spec (hP_ex j)
  have hq_left_mem : ∀ j : Fin K, γ.getVert (q j - 1) ∈ T j.castSucc := by
    intro j
    have hhi_eq : hi j.castSucc = q j - 1 := by
      dsimp only [hi]
      have hne : j.castSucc.val ≠ K := by simp only [Fin.val_castSucc]; omega
      simp only [hne, ↓reduceDIte]
      rfl
    exact Finset.mem_image_of_mem γ.getVert
      (Finset.mem_Icc.mpr ⟨hhi_eq ▸ hlohi j.castSucc, hhi_eq ▸ le_rfl⟩)
  have hq_right_mem : ∀ j : Fin K, γ.getVert (q j + 1) ∈ T j.succ := by
    intro j
    have hlo_eq : lo j.succ = q j + 1 := by
      dsimp only [lo]
      have hne : j.succ.val ≠ 0 := by simp
      simp only [hne, ↓reduceDIte]
      rfl
    exact Finset.mem_image_of_mem γ.getVert
      (Finset.mem_Icc.mpr ⟨hlo_eq ▸ le_rfl, hlo_eq ▸ hlohi j.succ⟩)
  let W : I → Submodule ℚ (Fin (K + 1) → ℚ) := fun v ↦
    (⨆ m : Fin (K + 1), if v ∈ T m then Submodule.span ℚ {vecT K m} else ⊥) ⊔
      (⨆ j : Fin K, if v ∈ P j then Submodule.span ℚ {vecP K j} else ⊥)
  have hvecT_mem_W : ∀ (m : Fin (K + 1)) (v : I), v ∈ T m → vecT K m ∈ W v := by
    intro m v hv
    refine Submodule.mem_sup_left (Submodule.mem_iSup_of_mem m ?_)
    simp [hv]
  have hvecP_mem_W : ∀ (j : Fin K) (v : I), v ∈ P j → vecP K j ∈ W v := by
    intro j v hv
    refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem j ?_)
    simp [hv]
  have hMarkov : ∀ i : Fin n,
      condMutualInfo (linearPolymatroid W) {e i} (R i) (B i) = 0 := by
    intro i
    let pref : Finset I := (Finset.univ.filter (· < i)).image e
    have hBR_eq : B i ∪ R i = pref := by rw [Finset.union_comm, hcov i]
    refine condMutualInfo_linearPolymatroid_eq_zero_of_inf_le W ?_
    rw [hBR_eq]
    let UB : Submodule ℚ (Fin (K + 1) → ℚ) := ⨆ u ∈ B i, W u
    let Upref : Submodule ℚ (Fin (K + 1) → ℚ) := ⨆ u ∈ pref, W u
    let Ssrc : Submodule ℚ (Fin (K + 1) → ℚ) :=
      ⨆ m : Fin (K + 1), if e i = s m then Submodule.span ℚ {vecT K m} else ⊥
    have hUB_le_Upref : UB ≤ Upref := iSup₂_le fun u hu ↦
      le_iSup₂ (f := fun w _ ↦ W w) u (hBR_eq ▸ Finset.mem_union_left (R i) hu)
    have hW_le : W (e i) ≤ UB ⊔ Ssrc := by
      refine sup_le (iSup_le fun m ↦ ?_) (iSup_le fun j ↦ ?_)
      · split_ifs with hm
        · by_cases hsrc : e i = s m
          · refine le_sup_of_le_right (le_iSup_of_le m ?_)
            simp [hsrc]
          · obtain ⟨p, hpTm, hpadj⟩ := (hs_spec m).2.2 (e i) hm hsrc
            have hpB : p ∈ B i := (hpa i p).mp hpadj
            refine le_sup_of_le_left (Submodule.span_le.mpr ?_)
            rintro x rfl
            exact Submodule.mem_iSup_of_mem p
              (Submodule.mem_iSup_of_mem hpB (hvecT_mem_W m p hpTm))
        · exact bot_le
      · split_ifs with hj
        · refine le_sup_of_le_left (Submodule.span_le.mpr ?_)
          rintro x rfl
          by_cases hqeq : e i = γ.getVert (q j)
          · have hc := hq_col j
            have hp1B : γ.getVert (q j - 1) ∈ B i := (hpa i _).mp (hqeq ▸ hc.2.2.1)
            have hp2B : γ.getVert (q j + 1) ∈ B i := (hpa i _).mp (hqeq ▸ hc.2.2.2)
            have hv1 : vecT K j.castSucc ∈ UB :=
              Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hp1B
                (hvecT_mem_W j.castSucc _ (hq_left_mem j)))
            have hv2 : vecT K j.succ ∈ UB :=
              Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hp2B
                (hvecT_mem_W j.succ _ (hq_right_mem j)))
            exact UB.add_mem hv1 hv2
          · obtain ⟨p, hpPj, hpadj⟩ := (hP_spec j).2.2.2 (e i) hj hqeq
            have hpB : p ∈ B i := (hpa i p).mp hpadj
            exact Submodule.mem_iSup_of_mem p
              (Submodule.mem_iSup_of_mem hpB (hvecP_mem_W j p hpPj))
        · exact bot_le
    have hUpref_zero : ∀ x ∈ Upref, ∀ m : Fin (K + 1), e i = s m → x m = 0 := by
      intro x hx m hsrc
      have hle_coord : Upref ≤ LinearMap.ker (LinearMap.proj m) := by
        refine iSup₂_le fun u hu ↦ ?_
        have hult : e.symm u < i := by
          rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
          simpa using (Finset.mem_filter.mp hk).2
        have hult_s : e.symm u < e.symm (s m) := by
          rw [← hsrc, e.symm_apply_apply]; exact hult
        refine sup_le (iSup_le fun m' ↦ ?_) (iSup_le fun j ↦ ?_)
        · split_ifs with hm'
          · refine Submodule.span_le.mpr ?_
            rintro v rfl
            change LinearMap.proj m (vecT K m') = 0
            rw [LinearMap.proj_apply]
            have hne : m ≠ m' := by
              rintro rfl
              exact not_lt_of_ge ((hs_spec m).2.1 u hm') hult_s
            simp [vecT, hne]
          · exact bot_le
        · split_ifs with hj
          · refine Submodule.span_le.mpr ?_
            rintro v rfl
            change LinearMap.proj m (vecP K j) = 0
            rw [LinearMap.proj_apply]
            have hne1 : m ≠ j.castSucc := by
              rintro rfl
              have h1 := (hs_spec j.castSucc).2.1 _ (hq_left_mem j)
              have h2 := hord (hq_col j).2.2.1
              have h3 := symm_le_of_reflTransGen hord ((hP_spec j).2.2.1 u hj)
              exact not_lt_of_ge (h1.trans ((le_of_lt h2).trans h3)) hult_s
            have hne2 : m ≠ j.succ := by
              rintro rfl
              have h1 := (hs_spec j.succ).2.1 _ (hq_right_mem j)
              have h2 := hord (hq_col j).2.2.2
              have h3 := symm_le_of_reflTransGen hord ((hP_spec j).2.2.1 u hj)
              exact not_lt_of_ge (h1.trans ((le_of_lt h2).trans h3)) hult_s
            simp [vecP, hne1, hne2]
          · exact bot_le
      exact LinearMap.mem_ker.mp (hle_coord hx)
    have hSsrc_zero : ∀ z ∈ Ssrc, ∀ m : Fin (K + 1), e i ≠ s m → z m = 0 := by
      intro z hz m hne
      have hle_coord : Ssrc ≤ LinearMap.ker (LinearMap.proj m) := by
        refine iSup_le fun m' ↦ ?_
        split_ifs with hsrc'
        · refine Submodule.span_le.mpr ?_
          rintro v rfl
          change LinearMap.proj m (vecT K m') = 0
          rw [LinearMap.proj_apply]
          have hmm' : m ≠ m' := fun heq ↦ hne (heq ▸ hsrc')
          simp [vecT, hmm']
        · exact bot_le
      exact LinearMap.mem_ker.mp (hle_coord hz)
    intro x ⟨hxW, hxpref⟩
    have hxW' : x ∈ W (e i) := by
      simpa using hxW
    rcases Submodule.mem_sup.mp (hW_le hxW') with ⟨y, hyB, z, hzS, rfl⟩
    have hzpref : z ∈ Upref := by
      have : y + z - y ∈ Upref := Upref.sub_mem hxpref (hUB_le_Upref hyB)
      simpa using this
    have hz0 : z = 0 := by
      ext m
      by_cases hsrc : e i = s m
      · exact hUpref_zero z hzpref m hsrc
      · exact hSsrc_zero z hzS m hsrc
    simpa [hz0] using hyB
  have hUC_eq : (⨆ u ∈ C, W u) = LinearMap.ker (altSum K) := by
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun u huC ↦ sup_le (iSup_le fun m ↦ ?_) (iSup_le fun j ↦ ?_)
      · split_ifs with hm
        · exfalso
          rcases Finset.mem_image.mp hm with ⟨r, hr, rfl⟩
          have hrb := Finset.mem_Icc.mp hr
          by_cases hr0 : r = 0
          · rw [hr0, SimpleGraph.Walk.getVert_zero] at huC
            exact hγ.1.1 huC
          · by_cases hrL : r = L
            · rw [hrL, SimpleGraph.Walk.getVert_length] at huC
              exact hγ.1.2.1 huC
            · have hrlt : r < L := lt_of_le_of_ne (hrb.2.trans (hhi_le m)) hrL
              have hnc := hseg_no_col m r hr (Nat.pos_of_ne_zero hr0) hrlt
              have hact := (hγ.1.2.2 (r - 1) (by omega)).2
              rw [show r - 1 + 1 = r by omega, show r - 1 + 2 = r + 1 by omega] at hact
              exact hact hnc huC
        · exact bot_le
      · split_ifs with hj
        · refine Submodule.span_le.mpr ?_
          rintro v rfl
          exact LinearMap.mem_ker.mpr (altSum_vecP K j)
        · exact bot_le
    · refine (ker_altSum_le_span_vecP K).trans (iSup_le fun j ↦ ?_)
      obtain ⟨c, hcC, hcPj⟩ := (hP_spec j).2.1
      refine Submodule.span_le.mpr ?_
      rintro v rfl
      exact Submodule.mem_iSup_of_mem c (Submodule.mem_iSup_of_mem hcC (hvecP_mem_W j c hcPj))
  have ha_T0 : a ∈ T 0 := by
    have hlo0 : lo 0 = 0 := by simp [lo]
    exact Finset.mem_image.mpr ⟨0, Finset.mem_Icc.mpr ⟨by omega, Nat.zero_le _⟩,
      γ.getVert_zero⟩
  have hb_TK : b ∈ T (Fin.last K) := by
    have hhiK : hi (Fin.last K) = L := by simp [hi]
    have hloK : lo (Fin.last K) ≤ L := hhiK ▸ hlohi (Fin.last K)
    exact Finset.mem_image.mpr ⟨L, Finset.mem_Icc.mpr ⟨hloK, by omega⟩,
      γ.getVert_length⟩
  have hfr_C : Module.finrank ℚ (⨆ u ∈ C, W u : Submodule ℚ (Fin (K + 1) → ℚ)) = K := by
    rw [hUC_eq, finrank_ker_altSum K]
  have hfr_CA : Module.finrank ℚ (⨆ u ∈ C ∪ A, W u : Submodule ℚ (Fin (K + 1) → ℚ)) = K + 1 := by
    rw [biSup_union_eq, hUC_eq]
    refine finrank_sup_eq_succ_of_notMem_ker K
      (Submodule.mem_iSup_of_mem a
        (Submodule.mem_iSup_of_mem (Finset.mem_coe.mp haA) (hvecT_mem_W 0 a ha_T0))) ?_
    rw [altSum_vecT]
    norm_num
  have hfr_CB : Module.finrank ℚ (⨆ u ∈ C ∪ Bset, W u : Submodule ℚ (Fin (K + 1) → ℚ)) = K + 1 := by
    rw [biSup_union_eq, hUC_eq]
    refine finrank_sup_eq_succ_of_notMem_ker K
      (Submodule.mem_iSup_of_mem b
        (Submodule.mem_iSup_of_mem (Finset.mem_coe.mp hbB) (hvecT_mem_W (Fin.last K) b hb_TK))) ?_
    rw [altSum_vecT]
    exact pow_ne_zero _ (by norm_num)
  have hfr_CAB : Module.finrank ℚ (⨆ u ∈ C ∪ A ∪ Bset, W u : Submodule ℚ (Fin (K + 1) → ℚ)) =
      K + 1 := by
    refine le_antisymm ?_ ?_
    · simpa [Module.finrank_fin_fun] using Submodule.finrank_le (⨆ u ∈ C ∪ A ∪ Bset, W u)
    · calc
        K + 1 = Module.finrank ℚ (⨆ u ∈ C ∪ A, W u : Submodule ℚ (Fin (K + 1) → ℚ)) := hfr_CA.symm
        _ ≤ Module.finrank ℚ (⨆ u ∈ C ∪ A ∪ Bset, W u : Submodule ℚ (Fin (K + 1) → ℚ)) :=
          Submodule.finrank_mono (iSup₂_le fun u hu ↦
            le_iSup₂ (f := fun w _ ↦ W w) u (Finset.mem_union_left Bset hu))
  refine ⟨linearPolymatroid W, isPolymatroidRank_linearPolymatroid W, hMarkov, ?_⟩
  rw [condMutualInfo_def, linearPolymatroid_def, linearPolymatroid_def,
    linearPolymatroid_def, linearPolymatroid_def,
    Finset.union_comm A C, Finset.union_comm Bset C,
    show A ∪ Bset ∪ C = C ∪ A ∪ Bset by ac_rfl,
    hfr_CA, hfr_CB, hfr_CAB, hfr_C]
  push_cast
  linarith

/-- **Positive-polymatroid completeness of unconditional (`C = ∅`) `d`-separation**: if `A` and `B`
are not d-separated given `∅` in an acyclic digraph `D` ordered by `e : Fin n ≃ I`, then there
exists a positive polymatroid `h ∈ deltaSet I` vanishing on every ordered local Markov triple
`({e i}; R i | B i)` while satisfying `0 < condMutualInfo h A B ∅`. -/
theorem exists_positive_polymatroid_witness_of_not_dSeparated_empty {I : Type*} {n : ℕ}
    [Fintype I] [DecidableEq I] {D : Digraph I} {e : Fin n ≃ I}
    (hord : ∀ ⦃u v : I⦄, D.Adj u v → e.symm u < e.symm v)
    {R B : Fin n → Finset I}
    (hcov : ∀ i, R i ∪ B i = (Finset.univ.filter (· < i)).image e)
    (hpa : ∀ i u, D.Adj u (e i) ↔ u ∈ B i)
    {A Bset : Finset I}
    (hnot : ¬ D.DSeparated (A : Set I) (Bset : Set I) (∅ : Set I)) :
    ∃ h ∈ deltaSet I,
      (∀ i : Fin n, condMutualInfo h {e i} (R i) (B i) = 0) ∧
      0 < condMutualInfo h A Bset ∅ := by
  classical
  rw [Digraph.dSeparated_iff] at hnot
  push Not at hnot
  rcases hnot with ⟨a, haA, b, hbB, γ, hγ⟩
  have hno_col : ∀ r ∈ Finset.Icc 0 γ.length, 0 < r → r < γ.length →
      ¬ (D.Adj (γ.getVert (r - 1)) (γ.getVert r) ∧ D.Adj (γ.getVert (r + 1)) (γ.getVert r)) := by
    intro r _ h0 hL hcol
    have hact := (hγ.1.2.2 (r - 1) (by omega)).1
    rw [show r - 1 + 1 = r by omega, show r - 1 + 2 = r + 1 by omega] at hact
    have hmem := hact hcol
    simp at hmem
  let T₀ : Finset I := (Finset.Icc 0 γ.length).image γ.getVert
  obtain ⟨s₀, hs₀_mem, hs₀_min, hs₀_par⟩ :=
    directed_tree_of_colliderFree_segment hord (Nat.zero_le _) le_rfl hno_col
  have ha_T₀ : a ∈ T₀ :=
    Finset.mem_image.mpr ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩, γ.getVert_zero⟩
  have hb_T₀ : b ∈ T₀ :=
    Finset.mem_image.mpr ⟨γ.length, Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩, γ.getVert_length⟩
  let μ : Finset I → ℝ := fun S ↦ if S = T₀ then 1 else 0
  have hμ : ∀ S : Finset I, S.Nonempty → 0 ≤ μ S := fun S _ ↦ by
    dsimp only [μ]; split_ifs <;> norm_num
  refine ⟨polymatroidOfAtoms μ, isPositivePolymatroid_polymatroidOfAtoms hμ, ?_, ?_⟩
  · intro i
    rw [condMutualInfo_polymatroidOfAtoms]
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    dsimp only [μ]
    refine ite_eq_right_iff.mpr fun hSeq ↦ ?_
    rw [hSeq, mem_iMeasureSet_iff] at hS
    rcases hS with ⟨hL, hR, hC⟩
    rcases hL with ⟨u, hu⟩
    obtain ⟨huT, hu_sing⟩ := Finset.mem_inter.mp hu
    rw [Finset.mem_singleton] at hu_sing
    subst hu_sing
    by_cases hsrc : e i = s₀
    · rcases hR with ⟨w, hw⟩
      obtain ⟨hwT, hwR⟩ := Finset.mem_inter.mp hw
      have hwpref : w ∈ (Finset.univ.filter (· < i)).image e :=
        hcov i ▸ Finset.mem_union_left (B i) hwR
      rcases Finset.mem_image.mp hwpref with ⟨k, hk, rfl⟩
      have hklt : k < i := (Finset.mem_filter.mp hk).2
      have hle := hs₀_min (e k) hwT
      rw [← hsrc, e.symm_apply_apply, e.symm_apply_apply] at hle
      exact (not_lt_of_ge hle hklt).elim
    · obtain ⟨p, hpT, hpadj⟩ := hs₀_par (e i) huT hsrc
      exact (Finset.disjoint_left.mp hC hpT ((hpa i p).mp hpadj)).elim
  · rw [condMutualInfo_polymatroidOfAtoms]
    have hT₀_mem : T₀ ∈ iMeasureSet A Bset ∅ := by
      rw [mem_iMeasureSet_iff]
      exact ⟨⟨a, Finset.mem_inter.mpr ⟨ha_T₀, haA⟩⟩,
        ⟨b, Finset.mem_inter.mpr ⟨hb_T₀, hbB⟩⟩, Finset.disjoint_empty_right _⟩
    rw [Finset.sum_eq_single T₀ (fun S _ hne ↦ by simp [μ, hne]) (fun h ↦ absurd hT₀_mem h)]
    simp [μ]

end ActiveTrailDecomposition

end Papers.arxiv_2105_14463

end
