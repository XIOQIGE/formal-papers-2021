module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander van der Grinten, Eugenio
   Angriman, Maria Predari, Henning Meyerhenke, "New Approximation Algorithms for Forest
   Closeness Centrality -- for Individual Vertices and Vertex Groups", arXiv:2101.06192,
   https://arxiv.org/abs/2101.06192. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06192.Defs

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Forest Distance and Effective Resistance in the Augmented Graph (Section 4.1)

This module establishes the exact algebraic relationship between the parametric forest matrix
`Ω_α = (α L + I)⁻¹` of a weighted graph `G = (V, E, w)` and the Moore–Penrose pseudoinverse
`L_⋆†` of the augmented graph `G_⋆` (`arXiv:2101.06192`, Section 4.1):

## Main results

- `WeightedGraph.augmentedLaplacian_pinv_eq`: closed-form formula for `L_⋆†`:
  `L_⋆†[u⋆, u⋆] = n / (n + 1)²`, `L_⋆†[u⋆, v] = -1 / (n + 1)²`, and
  `L_⋆†[v₁, v₂] = Ω_α[v₁, v₂] - (n + 2) / (n + 1)²`.
- `WeightedGraph.forestDist_eq_augmented_effRes`: **Proposition 2** (`forest-resistance`,
  `main.tex:531-536`): `ρ_α(v₁, v₂) = r_{G_⋆}(v₁, v₂)` for all `v₁, v₂ ∈ V`.
- `WeightedGraph.augmented_effRes_pivot`: `r_{G_⋆}(u⋆, v) = Ω_α[v, v]` for all `v ∈ V`.
- `WeightedGraph.forestFarness_eq_sum_augmented_effRes_orig`,
  `WeightedGraph.augmented_electricalFarness_eq_forestFarness_add_diag`,
  `WeightedGraph.forestCloseness_le_iff_augmented_electricalCloseness_le`:
  sharp characterizations for **Corollary 1** (`fcl-elcl`, `main.tex:556-559`) and the singleton
  group compatibility claim (`main.tex:768-774`).
- `counterexample_fcl_elcl_k2`: explicit counterexample on `K₂` (`α = 1`) showing that including
  the universal vertex `u⋆` in the electrical farness sum shifts farness by `+ Ω[v, v] = 2 / 3`
  (`2 / 3 ≠ 4 / 3`, closeness `3 ≠ 9 / 4`), while preserving exact vertex rankings on `V`.
-/

public section

open Finset Matrix

namespace Papers.arxiv_2101_06192

namespace WeightedGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Moore–Penrose Pseudoinverse and Effective Resistance Identities -/

/-- On a connected weighted graph, `L * L† = P` (`centeringProj V`). -/
theorem laplacian_mul_pinv_eq_centeringProj {G : WeightedGraph V}
    (hconn : G.supportGraph.Connected) :
    G.laplacian * G.laplacian.pinv = centeringProj V := by
  have _ : Nonempty V := hconn.nonempty
  obtain ⟨r⟩ := hconn.nonempty
  let M : Matrix {v : V // v ∉ ({r} : Finset V)} {v : V // v ∉ ({r} : Finset V)} ℝ :=
    (G.laplacianSub {r})⁻¹
  let B : Matrix V V ℝ := Matrix.of fun u v ↦
    if hu : u ∉ ({r} : Finset V) then
      if hv : v ∉ ({r} : Finset V) then M ⟨u, hu⟩ ⟨v, hv⟩ else 0
    else 0
  have hMsymm : M.IsSymm := by
    change ((G.laplacianSub {r})⁻¹)ᵀ = (G.laplacianSub {r})⁻¹
    rw [Matrix.transpose_nonsing_inv, (G.isSymm_laplacianSub {r}).eq]
  have hB_symm : B.IsSymm := by
    ext u v
    simp only [Matrix.transpose_apply, B, Matrix.of_apply]
    by_cases hv : v = r <;> by_cases hu : u = r
    · subst hv; subst hu; simp
    · subst hv; simp [hu]
    · subst hu; simp [hv]
    · have hv' : v ∉ ({r} : Finset V) := by simp [hv]
      have hu' : u ∉ ({r} : Finset V) := by simp [hu]
      simp only [hv', hu']
      exact hMsymm.apply ⟨u, hu'⟩ ⟨v, hv'⟩
  have hLB : ∀ u v : V, v ≠ r → (G.laplacian * B) u v = (if u = v then 1 else 0) -
      (if u = r then 1 else 0) := by
    intro u v hv
    have hv' : v ∉ ({r} : Finset V) := by simp [hv]
    have hrest : ∀ w : V, w ≠ r → (G.laplacian * B) w v = if w = v then 1 else 0 := by
      intro w hw
      have hw' : w ∉ ({r} : Finset V) := by simp [hw]
      rw [Matrix.mul_apply]
      have h1 : ∑ z : V, G.laplacian w z * B z v =
          ∑ z ∈ Finset.univ.filter (fun x : V ↦ x ∉ ({r} : Finset V)),
            G.laplacian w z * B z v := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun z _ hz ↦ ?_).symm
        have hzr : z = r := by simpa using hz
        subst hzr; simp [B]
      rw [h1, ← sum_subtype_notMem {r} (fun z ↦ G.laplacian w z * B z v)]
      have hsub : ∑ z : {x : V // x ∉ ({r} : Finset V)}, G.laplacian w z.1 * B z.1 v =
          ∑ z : {x : V // x ∉ ({r} : Finset V)}, G.laplacianSub {r} ⟨w, hw'⟩ z * M z ⟨v, hv'⟩ :=
        Finset.sum_congr rfl fun z _ ↦ by
          have hz : z.1 ≠ r := by simpa using z.2
          simp [B, hz, hv]
      rw [hsub]
      have hunit := G.isUnit_laplacianSub hconn (Finset.singleton_nonempty r)
      have hmul := congr_fun (congr_fun (Matrix.mul_nonsing_inv (G.laplacianSub {r})
        (Matrix.isUnit_iff_isUnit_det _ |>.mp hunit)) ⟨w, hw'⟩) ⟨v, hv'⟩
      simpa [Matrix.mul_apply, Matrix.one_apply, Subtype.ext_iff, M] using hmul
    by_cases hu : u = r
    · subst hu
      have hcol : ∑ w : V, (G.laplacian * B) w v = 0 := by
        calc
          ∑ w : V, (G.laplacian * B) w v = ∑ w : V, ∑ z : V, G.laplacian w z * B z v := by
            simp_rw [Matrix.mul_apply]
          _ = ∑ z : V, (∑ w : V, G.laplacian w z) * B z v := by
            rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
          _ = 0 := Finset.sum_eq_zero fun z _ ↦ by rw [G.sum_laplacian_col z, zero_mul]
      have hsum_split : (G.laplacian * B) u v +
          ∑ w ∈ Finset.univ.erase u, (G.laplacian * B) w v = 0 := by
        have h := Finset.add_sum_erase Finset.univ (fun w ↦ (G.laplacian * B) w v)
          (Finset.mem_univ u)
        linarith
      have herase : ∑ w ∈ Finset.univ.erase u, (G.laplacian * B) w v = 1 := by
        rw [Finset.sum_congr rfl fun w hw ↦ hrest w (Finset.ne_of_mem_erase hw)]
        simp [hv]
      simp only [hv.symm, ite_false, ite_true]
      linarith
    · simp only [hu, ite_false, sub_zero]
      exact hrest u hu
  have hLBP : G.laplacian * (centeringProj V * B * centeringProj V) = centeringProj V := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, G.laplacian_mul_centeringProj]
    ext u v
    rw [Matrix.mul_apply]
    have hzero : (G.laplacian * B) u r = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun z _ ↦ by simp [B]
    have hsplit : ∑ w : V, (G.laplacian * B) u w * centeringProj V w v =
        ∑ w ∈ Finset.univ.erase r, ((if u = w then 1 else 0) - (if u = r then 1 else 0)) *
          centeringProj V w v := by
      have h := Finset.add_sum_erase Finset.univ
        (fun w ↦ (G.laplacian * B) u w * centeringProj V w v) (Finset.mem_univ r)
      rw [hzero, zero_mul, zero_add] at h
      rw [← h]
      refine Finset.sum_congr rfl fun w hw ↦ by rw [hLB u w (Finset.ne_of_mem_erase hw)]
    rw [hsplit]
    have hsumP : ∑ w : V, centeringProj V w v = 0 := by
      have h := congr_fun (centeringProj_mulVec_one (V := V)) v
      simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply] at h
      simpa only [← isSymm_centeringProj.apply] using h
    have hsumP_erase : ∑ w ∈ Finset.univ.erase r, centeringProj V w v = -centeringProj V r v := by
      have := Finset.add_sum_erase Finset.univ (fun w ↦ centeringProj V w v) (Finset.mem_univ r)
      linarith
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, hsumP_erase]
    have hite1 : ∑ x ∈ Finset.univ.erase r, (if u = x then (1 : ℝ) else 0) * centeringProj V x v =
        if u ∈ Finset.univ.erase r then centeringProj V u v else 0 := by
      simp_rw [ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq]
    rw [hite1]
    by_cases hur : u = r
    · subst hur
      simp
    · have hu_mem : u ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hur, Finset.mem_univ u⟩
      simp [hur, hu_mem]
  let Q : Matrix V V ℝ := centeringProj V * B * centeringProj V
  have hQ_symm : Q.IsSymm := by
    rw [Matrix.IsSymm]
    dsimp only [Q]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, isSymm_centeringProj.eq,
      hB_symm.eq, Matrix.mul_assoc]
  have hQL : Q * G.laplacian = centeringProj V := by
    calc
      Q * G.laplacian = (G.laplacianᵀ * Qᵀ)ᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]
      _ = (G.laplacian * Q)ᵀ := by rw [G.isSymm_laplacian.eq, hQ_symm.eq]
      _ = centeringProj V := by rw [hLBP, isSymm_centeringProj.eq]
  have hMP : Matrix.IsMoorePenroseInverse G.laplacian Q := by
    rw [Matrix.isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hLBP, G.centeringProj_mul_laplacian]
    · rw [hQL]
      dsimp only [Q]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, centeringProj_mul_self]
    · rw [hLBP]; exact isHermitian_centeringProj
    · rw [hQL]; exact isHermitian_centeringProj
  rw [← hMP.eq_pinv, hLBP]

/-- On a connected weighted graph, `L† * L = P`. -/
theorem pinv_mul_laplacian_eq_centeringProj {G : WeightedGraph V}
    (hconn : G.supportGraph.Connected) :
    G.laplacian.pinv * G.laplacian = centeringProj V := by
  calc
    G.laplacian.pinv * G.laplacian = (G.laplacianᵀ * G.laplacian.pinvᵀ)ᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]
    _ = (G.laplacian * G.laplacian.pinv)ᵀ := by
      rw [G.isSymm_laplacian.eq, G.isSymm_laplacian_pinv.eq]
    _ = centeringProj V := by
      rw [G.laplacian_mul_pinv_eq_centeringProj hconn, isSymm_centeringProj.eq]

omit [DecidableEq V] in
/-- On a connected weighted graph, `L† *ᵥ 1 = 0`. -/
theorem laplacian_pinv_mulVec_one {G : WeightedGraph V}
    (hconn : G.supportGraph.Connected) :
    G.laplacian.pinv *ᵥ (1 : V → ℝ) = 0 := by
  classical
  have _ : Nonempty V := hconn.nonempty
  calc
    G.laplacian.pinv *ᵥ (1 : V → ℝ)
        = (G.laplacian.pinv * G.laplacian * G.laplacian.pinv) *ᵥ 1 := by
            rw [Matrix.pinv_mul_self_mul_pinv]
    _ = G.laplacian.pinv *ᵥ ((G.laplacian * G.laplacian.pinv) *ᵥ 1) := by
            rw [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    _ = 0 := by
            rw [G.laplacian_mul_pinv_eq_centeringProj hconn, centeringProj_mulVec_one,
              Matrix.mulVec_zero]

omit [DecidableEq V] in
/-- For every weighted graph, `L†` is positive semidefinite. -/
theorem posSemidef_laplacian_pinv (G : WeightedGraph V) :
    G.laplacian.pinv.PosSemidef := by
  classical
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr G.isSymm_laplacian_pinv) fun x ↦ ?_
  rw [star_trivial]
  have h1 : x ⬝ᵥ (G.laplacian.pinv *ᵥ x) =
      (G.laplacian.pinv *ᵥ x) ⬝ᵥ (G.laplacian *ᵥ (G.laplacian.pinv *ᵥ x)) := by
    calc
      x ⬝ᵥ (G.laplacian.pinv *ᵥ x)
          = x ⬝ᵥ ((G.laplacian.pinv * G.laplacian * G.laplacian.pinv) *ᵥ x) := by
              rw [Matrix.pinv_mul_self_mul_pinv]
      _ = x ⬝ᵥ (G.laplacian.pinv *ᵥ (G.laplacian *ᵥ (G.laplacian.pinv *ᵥ x))) := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = (G.laplacian.pinvᵀ *ᵥ x) ⬝ᵥ (G.laplacian *ᵥ (G.laplacian.pinv *ᵥ x)) := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = (G.laplacian.pinv *ᵥ x) ⬝ᵥ (G.laplacian *ᵥ (G.laplacian.pinv *ᵥ x)) := by
              rw [G.isSymm_laplacian_pinv.eq]
  rw [h1]
  exact G.dotProduct_laplacian_mulVec_nonneg _

/-- Effective resistance as a quadratic form `(e_u - e_v)ᵀ L† (e_u - e_v)`. -/
theorem effRes_eq_quad (G : WeightedGraph V) (u v : V) :
    G.effRes u v =
      (Pi.single u (1 : ℝ) - Pi.single v 1) ⬝ᵥ
        (G.laplacian.pinv *ᵥ (Pi.single u (1 : ℝ) - Pi.single v 1)) := by
  rw [effRes_eq]
  simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, Matrix.mulVec_single,
    MulOpposite.op_one, one_smul, single_dotProduct, one_mul, Matrix.col_apply]
  have hsym : G.laplacian.pinv v u = G.laplacian.pinv u v := G.isSymm_laplacian_pinv.apply u v
  linarith

omit [DecidableEq V] in
@[simp]
theorem effRes_self (G : WeightedGraph V) (u : V) : G.effRes u u = 0 := by
  rw [effRes_eq]; ring

omit [DecidableEq V] in
/-- Effective resistance is symmetric. -/
theorem effRes_symm (G : WeightedGraph V) (u v : V) : G.effRes u v = G.effRes v u := by
  rw [effRes_eq, effRes_eq, G.isSymm_laplacian_pinv.apply u v]; ring

omit [DecidableEq V] in
/-- Effective resistance is nonnegative for every weighted graph. -/
theorem effRes_nonneg (G : WeightedGraph V) (u v : V) :
    0 ≤ G.effRes u v := by
  classical
  rw [effRes_eq_quad]
  have h := G.posSemidef_laplacian_pinv.dotProduct_mulVec_nonneg
    (Pi.single u (1 : ℝ) - Pi.single v 1)
  simpa only [star_trivial] using h

/-- Exact formula for `(L_{-{r}})⁻¹` in terms of `L†` on any connected weighted graph:
`((L_{-{r}})⁻¹)[u, w] = L†[u, w] - L†[u, r] - L†[r, w] + L†[r, r]`. -/
theorem laplacianSub_singleton_inv_apply {G : WeightedGraph V}
    (hconn : G.supportGraph.Connected) (r : V) (u w : {x : V // x ∉ ({r} : Finset V)}) :
    (G.laplacianSub {r})⁻¹ u w =
      G.laplacian.pinv u.1 w.1 - G.laplacian.pinv u.1 r -
        G.laplacian.pinv r w.1 + G.laplacian.pinv r r := by
  have _ : Nonempty V := hconn.nonempty
  let Q : Matrix {x : V // x ∉ ({r} : Finset V)} {x : V // x ∉ ({r} : Finset V)} ℝ :=
    Matrix.of fun a b ↦
      G.laplacian.pinv a.1 b.1 - G.laplacian.pinv a.1 r -
        G.laplacian.pinv r b.1 + G.laplacian.pinv r r
  have hmul : G.laplacianSub {r} * Q = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    have ha : a.1 ≠ r := by simpa using a.2
    have hsplit : ∑ z : {x : V // x ∉ ({r} : Finset V)}, G.laplacianSub {r} a z * Q z b =
        ∑ z : V, G.laplacian a.1 z * (G.laplacian.pinv z b.1 - G.laplacian.pinv z r -
          G.laplacian.pinv r b.1 + G.laplacian.pinv r r) := by
      have hzero : G.laplacian a.1 r * (G.laplacian.pinv r b.1 - G.laplacian.pinv r r -
          G.laplacian.pinv r b.1 + G.laplacian.pinv r r) = 0 := by ring
      have h1 : ∑ z : V, G.laplacian a.1 z * (G.laplacian.pinv z b.1 - G.laplacian.pinv z r -
            G.laplacian.pinv r b.1 + G.laplacian.pinv r r) =
          ∑ z ∈ Finset.univ.filter (fun x : V ↦ x ∉ ({r} : Finset V)),
            G.laplacian a.1 z * (G.laplacian.pinv z b.1 - G.laplacian.pinv z r -
              G.laplacian.pinv r b.1 + G.laplacian.pinv r r) := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun z _ hz ↦ ?_).symm
        have hzr : z = r := by simpa using hz
        subst hzr; exact hzero
      rw [h1, ← sum_subtype_notMem {r}]
      refine Finset.sum_congr rfl fun z _ ↦ by simp [Q]
    rw [hsplit]
    have hrow0 : ∑ z : V, G.laplacian a.1 z = 0 := G.sum_laplacian_row a.1
    have hstep : ∑ z : V, G.laplacian a.1 z * (G.laplacian.pinv z b.1 - G.laplacian.pinv z r -
          G.laplacian.pinv r b.1 + G.laplacian.pinv r r) =
        (G.laplacian * G.laplacian.pinv) a.1 b.1 - (G.laplacian * G.laplacian.pinv) a.1 r +
          (G.laplacian.pinv r r - G.laplacian.pinv r b.1) * (∑ z : V, G.laplacian a.1 z) := by
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ by ring
    rw [hstep, hrow0, mul_zero, add_zero, G.laplacian_mul_pinv_eq_centeringProj hconn,
      centeringProj_apply, centeringProj_apply]
    by_cases hab : a = b
    · subst hab; simp [ha]
    · have hab' : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
      simp [ha, hab, hab']
  have hunit := G.isUnit_laplacianSub hconn (Finset.singleton_nonempty r)
  have hQeq : (G.laplacianSub {r})⁻¹ = Q := by
    calc
      (G.laplacianSub {r})⁻¹ = (G.laplacianSub {r})⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (G.laplacianSub {r})⁻¹ * (G.laplacianSub {r} * Q) := by rw [hmul]
      _ = ((G.laplacianSub {r})⁻¹ * G.laplacianSub {r}) * Q := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * Q := by
            rw [Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hunit)]
      _ = Q := Matrix.one_mul _
  rw [hQeq]
  rfl

/-- Diagonal entry of `(L_{-{r}})⁻¹` equals effective resistance `r(r, u)`. -/
theorem laplacianSub_singleton_inv_diag {G : WeightedGraph V}
    (hconn : G.supportGraph.Connected) (r : V) (u : {x : V // x ∉ ({r} : Finset V)}) :
    (G.laplacianSub {r})⁻¹ u u = G.effRes r u.1 := by
  rw [G.laplacianSub_singleton_inv_apply hconn r u u, effRes_eq,
    G.isSymm_laplacian_pinv.apply r u.1]
  ring

/-- Trace of `(L_{-{r}})⁻¹` equals electrical farness of `r` (Izmailian et al. 2013;
`main.tex:768-770`). -/
theorem trace_laplacianSub_singleton_inv {G : WeightedGraph V}
    (hconn : G.supportGraph.Connected) (r : V) :
    (G.laplacianSub {r})⁻¹.trace = G.electricalFarness r := by
  simp only [Matrix.trace, Matrix.diag_apply]
  simp_rw [G.laplacianSub_singleton_inv_diag hconn r]
  rw [electricalFarness_eq_sum_erase, sum_subtype_notMem {r} (fun v ↦ G.effRes r v)]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x
  simp

/-- Potential characterization of effective resistance: if `L φ = e_u - e_v`, then
`r(u, v) = φ u - φ v`. -/
theorem effRes_eq_sub_of_laplacian_mulVec {G : WeightedGraph V}
    (hconn : G.supportGraph.Connected) {u v : V} {φ : V → ℝ}
    (hφ : G.laplacian *ᵥ φ = Pi.single u (1 : ℝ) - Pi.single v 1) :
    G.effRes u v = φ u - φ v := by
  have h1 : (Pi.single u (1 : ℝ) - Pi.single v 1) ⬝ᵥ (centeringProj V *ᵥ φ) = φ u - φ v := by
    have hP : ∀ w : V, (centeringProj V *ᵥ φ) w =
        φ w - (Fintype.card V : ℝ)⁻¹ * ∑ z : V, φ z := by
      intro w
      rw [Matrix.mulVec, dotProduct]
      simp_rw [centeringProj_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum]
    simp only [sub_dotProduct, single_dotProduct, one_mul, hP]
    ring
  have hmul : G.laplacian.pinv *ᵥ (Pi.single u (1 : ℝ) - Pi.single v 1) = centeringProj V *ᵥ φ := by
    rw [← hφ, Matrix.mulVec_mulVec, G.pinv_mul_laplacian_eq_centeringProj hconn]
  rw [G.effRes_eq_quad u v, hmul, h1]

/-! ### Closed-Form Pseudoinverse of `L_⋆` -/

/-- Exact closed-form formula for the Moore–Penrose pseudoinverse `L_⋆†` of the augmented
graph Laplacian `L_⋆`. -/
noncomputable def augmentedLaplacianPinv (G : WeightedGraph V) (α : ℝ) :
    Matrix (Option V) (Option V) ℝ :=
  let n : ℝ := (Fintype.card V : ℝ)
  Matrix.of fun x y ↦
    match x, y with
    | none, none => n / (n + 1) ^ 2
    | none, some _ => -(1 / (n + 1) ^ 2)
    | some _, none => -(1 / (n + 1) ^ 2)
    | some u, some v => G.forestMatrix α u v - (n + 2) / (n + 1) ^ 2

@[simp]
theorem augmentedLaplacianPinv_none_none (G : WeightedGraph V) (α : ℝ) :
    G.augmentedLaplacianPinv α none none =
      (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) + 1) ^ 2 := by
  rfl

@[simp]
theorem augmentedLaplacianPinv_none_some (G : WeightedGraph V) (α : ℝ) (v : V) :
    G.augmentedLaplacianPinv α none (some v) = -(1 / ((Fintype.card V : ℝ) + 1) ^ 2) := by
  rfl

@[simp]
theorem augmentedLaplacianPinv_some_none (G : WeightedGraph V) (α : ℝ) (v : V) :
    G.augmentedLaplacianPinv α (some v) none = -(1 / ((Fintype.card V : ℝ) + 1) ^ 2) := by
  rfl

@[simp]
theorem augmentedLaplacianPinv_some_some (G : WeightedGraph V) (α : ℝ) (u v : V) :
    G.augmentedLaplacianPinv α (some u) (some v) =
      G.forestMatrix α u v - ((Fintype.card V : ℝ) + 2) / ((Fintype.card V : ℝ) + 1) ^ 2 := by
  rfl

/-- `augmentedLaplacianPinv G α` is symmetric. -/
theorem isSymm_augmentedLaplacianPinv (G : WeightedGraph V) (α : ℝ) :
    (G.augmentedLaplacianPinv α).IsSymm := by
  ext x y
  cases x <;> cases y <;> simp [(G.isSymm_forestMatrix α).apply]

/-- Row sums of `augmentedLaplacianPinv G α` vanish. -/
theorem sum_augmentedLaplacianPinv_row (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α)
    (x : Option V) :
    ∑ y : Option V, G.augmentedLaplacianPinv α x y = 0 := by
  have hn1 : ((Fintype.card V : ℝ) + 1) ≠ 0 := by positivity
  rw [Fintype.sum_option]
  cases x with
  | none =>
    simp only [augmentedLaplacianPinv_none_none, augmentedLaplacianPinv_none_some,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hn1]
    ring
  | some u =>
    simp only [augmentedLaplacianPinv_some_none, augmentedLaplacianPinv_some_some,
      Finset.sum_sub_distrib, G.sum_forestMatrix_row hα u, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    field_simp [hn1]
    ring

/-- Left multiplication of `L_⋆` by `augmentedLaplacianPinv G α` yields `centeringProj (Option V)`.
-/
theorem augmentedLaplacian_mul_augmentedLaplacianPinv (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α) :
    (G.augmentedGraph α hα).laplacian * G.augmentedLaplacianPinv α = centeringProj (Option V) := by
  have hn1 : ((Fintype.card V : ℝ) + 1) ≠ 0 := by positivity
  have hcard : (Fintype.card (Option V) : ℝ) = (Fintype.card V : ℝ) + 1 := by
    rw [Fintype.card_option, Nat.cast_add, Nat.cast_one]
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_option, centeringProj_apply, hcard]
  cases x <;> cases y
  · simp only [augmentedGraph_laplacian_none_none, augmentedLaplacianPinv_none_none,
      augmentedGraph_laplacian_none_some, augmentedLaplacianPinv_some_none,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ite_true]
    field_simp [hn1]
    ring
  · rename_i v
    simp only [augmentedGraph_laplacian_none_none, augmentedLaplacianPinv_none_some,
      augmentedGraph_laplacian_none_some, augmentedLaplacianPinv_some_some, neg_one_mul,
      Finset.sum_neg_distrib, Finset.sum_sub_distrib, G.sum_forestMatrix_col hα v,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, reduceCtorEq, ite_false]
    field_simp [hn1]
    ring
  · rename_i u
    have hrow : ∑ w : V, G.shiftedLaplacian α u w = 1 := by
      have h := congr_fun (G.shiftedLaplacian_mulVec_one α) u
      simpa [Matrix.mulVec, dotProduct] using h
    simp only [augmentedGraph_laplacian_some_none, augmentedLaplacianPinv_none_none,
      augmentedGraph_laplacian_some_some, augmentedLaplacianPinv_some_none,
      ← Finset.sum_mul, hrow, reduceCtorEq, ite_false]
    field_simp [hn1]
    ring
  · rename_i u v
    have hrow : ∑ w : V, G.shiftedLaplacian α u w = 1 := by
      have h := congr_fun (G.shiftedLaplacian_mulVec_one α) u
      simpa [Matrix.mulVec, dotProduct] using h
    have hmul : ∑ w : V, G.shiftedLaplacian α u w * G.forestMatrix α w v =
        if u = v then 1 else 0 := by
      have h := congr_fun (congr_fun (G.shiftedLaplacian_mul_forestMatrix hα) u) v
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    simp only [augmentedGraph_laplacian_some_none, augmentedLaplacianPinv_none_some,
      augmentedGraph_laplacian_some_some, augmentedLaplacianPinv_some_some, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul, hrow, hmul, Option.some.injEq]
    split_ifs <;> (field_simp [hn1]; ring)

/-- Exact closed-form Moore–Penrose pseudoinverse of `L_⋆`:
`(G.augmentedGraph α hα).laplacian.pinv = G.augmentedLaplacianPinv α`. -/
theorem augmentedLaplacian_pinv_eq (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α) :
    (G.augmentedGraph α hα).laplacian.pinv = G.augmentedLaplacianPinv α := by
  have hLQ : (G.augmentedGraph α hα).laplacian * G.augmentedLaplacianPinv α =
      centeringProj (Option V) := G.augmentedLaplacian_mul_augmentedLaplacianPinv hα
  have hQL : G.augmentedLaplacianPinv α * (G.augmentedGraph α hα).laplacian =
      centeringProj (Option V) := by
    calc
      G.augmentedLaplacianPinv α * (G.augmentedGraph α hα).laplacian
          = ((G.augmentedGraph α hα).laplacianᵀ * (G.augmentedLaplacianPinv α)ᵀ)ᵀ := by
              rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]
      _ = ((G.augmentedGraph α hα).laplacian * G.augmentedLaplacianPinv α)ᵀ := by
              rw [(G.augmentedGraph α hα).isSymm_laplacian.eq,
                (G.isSymm_augmentedLaplacianPinv α).eq]
      _ = centeringProj (Option V) := by
              rw [hLQ, isSymm_centeringProj.eq]
  have hPQ : centeringProj (Option V) * G.augmentedLaplacianPinv α =
      G.augmentedLaplacianPinv α := by
    ext x y
    rw [Matrix.mul_apply]
    have hcol : ∑ w : Option V, G.augmentedLaplacianPinv α w y = 0 := by
      simpa only [← (G.isSymm_augmentedLaplacianPinv α).apply] using
        G.sum_augmentedLaplacianPinv_row hα y
    simp_rw [centeringProj_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum, hcol, mul_zero, sub_zero]
  have hMP : Matrix.IsMoorePenroseInverse (G.augmentedGraph α hα).laplacian
      (G.augmentedLaplacianPinv α) := by
    rw [Matrix.isMoorePenroseInverse_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hLQ, (G.augmentedGraph α hα).centeringProj_mul_laplacian]
    · rw [hQL, hPQ]
    · rw [hLQ]; exact isHermitian_centeringProj
    · rw [hQL]; exact isHermitian_centeringProj
  exact hMP.eq_pinv.symm

omit [DecidableEq V] in
/-- Entry `(none, none)` of `L_⋆†` equals `n / (n + 1)²`. -/
theorem augmentedLaplacian_pinv_none_none (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α) :
    (G.augmentedGraph α hα).laplacian.pinv none none =
      (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) + 1) ^ 2 := by
  classical
  rw [G.augmentedLaplacian_pinv_eq hα, augmentedLaplacianPinv_none_none]

omit [DecidableEq V] in
/-- Entry `(none, some v)` of `L_⋆†` equals `-1 / (n + 1)²`. -/
theorem augmentedLaplacian_pinv_none_some (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α) (v : V) :
    (G.augmentedGraph α hα).laplacian.pinv none (some v) =
      -(1 / ((Fintype.card V : ℝ) + 1) ^ 2) := by
  classical
  rw [G.augmentedLaplacian_pinv_eq hα, augmentedLaplacianPinv_none_some]

omit [DecidableEq V] in
/-- Entry `(some v, none)` of `L_⋆†` equals `-1 / (n + 1)²`. -/
theorem augmentedLaplacian_pinv_some_none (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α) (v : V) :
    (G.augmentedGraph α hα).laplacian.pinv (some v) none =
      -(1 / ((Fintype.card V : ℝ) + 1) ^ 2) := by
  classical
  rw [G.augmentedLaplacian_pinv_eq hα, augmentedLaplacianPinv_some_none]

/-- Entry `(some u, some v)` of `L_⋆†` equals `Ω_α[u, v] - (n + 2) / (n + 1)²`. -/
theorem augmentedLaplacian_pinv_some_some (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α) (u v : V) :
    (G.augmentedGraph α hα).laplacian.pinv (some u) (some v) =
      G.forestMatrix α u v - ((Fintype.card V : ℝ) + 2) / ((Fintype.card V : ℝ) + 1) ^ 2 := by
  rw [G.augmentedLaplacian_pinv_eq hα, augmentedLaplacianPinv_some_some]

/-- **Proposition 2** (`forest-resistance`, `main.tex:531-536`; Chebotarev & Shamis 2000):
for every weighted graph `G` and every pair `(v₁, v₂) ∈ V × V`, the parametric forest distance
`ρ_α(v₁, v₂)` in `G` equals the effective resistance `r_{G_⋆}(v₁, v₂)` in the augmented graph
`G_⋆`. -/
theorem forestDist_eq_augmented_effRes (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α) (v₁ v₂ : V) :
    G.forestDist α v₁ v₂ = (G.augmentedGraph α hα).effRes (some v₁) (some v₂) := by
  rw [forestDist_eq, effRes_eq, G.augmentedLaplacian_pinv_some_some hα v₁ v₁,
    G.augmentedLaplacian_pinv_some_some hα v₂ v₂, G.augmentedLaplacian_pinv_some_some hα v₁ v₂]
  ring

/-- Exact pivot effective resistance: for every `v ∈ V`, the effective resistance `r_{G_⋆}(u⋆, v)`
between the universal vertex `u⋆ = none` and `some v` equals `Ω_α[v, v]` directly. -/
theorem augmented_effRes_pivot (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α) (v : V) :
    (G.augmentedGraph α hα).effRes none (some v) = G.forestMatrix α v v := by
  rw [effRes_eq, G.augmentedLaplacian_pinv_none_none hα,
    G.augmentedLaplacian_pinv_some_some hα v v, G.augmentedLaplacian_pinv_none_some hα v]
  ring

/-- The minimum-norm solution `x = L_⋆† e_{u⋆}` to the linear system
`L_⋆ x = e_{u⋆} - (1 / (n + 1)) * 1` in Algorithm 1 Line 11 (`main.tex:643`). -/
noncomputable def pivotColumnSolution (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α) :
    Option V → ℝ :=
  (G.augmentedGraph α hα).laplacian.pinv *ᵥ Pi.single none 1

/-- `pivotColumnSolution` solves `L_⋆ x = e_{u⋆} - (1 / (n + 1)) * 1`. -/
theorem augmentedLaplacian_mulVec_pivotColumnSolution (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α) :
    (G.augmentedGraph α hα).laplacian *ᵥ G.pivotColumnSolution hα =
      Pi.single none (1 : ℝ) - (((Fintype.card V : ℝ) + 1)⁻¹) • (1 : Option V → ℝ) := by
  unfold pivotColumnSolution
  rw [Matrix.mulVec_mulVec,
    (G.augmentedGraph α hα).laplacian_mul_pinv_eq_centeringProj (G.augmentedGraph_connected α hα)]
  ext x
  rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply, centeringProj_apply,
    Pi.sub_apply, Pi.single_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
    Fintype.card_option, Nat.cast_add, Nat.cast_one]

/-- Closed-form entries of `pivotColumnSolution`: `x(none) = n / (n + 1)²`. -/
theorem pivotColumnSolution_none (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α) :
    G.pivotColumnSolution hα none = (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) + 1) ^ 2 := by
  unfold pivotColumnSolution
  rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
    G.augmentedLaplacian_pinv_none_none hα]

/-- Closed-form entries of `pivotColumnSolution`: `x(some v) = -1 / (n + 1)²`. -/
theorem pivotColumnSolution_some (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α) (v : V) :
    G.pivotColumnSolution hα (some v) = -(1 / ((Fintype.card V : ℝ) + 1) ^ 2) := by
  unfold pivotColumnSolution
  rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
    G.augmentedLaplacian_pinv_some_none hα v]

/-- Sum of entries of `pivotColumnSolution` vanishes (`x ⊥ 1`). -/
theorem sum_pivotColumnSolution (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α) :
    ∑ x : Option V, G.pivotColumnSolution hα x = 0 := by
  rw [Fintype.sum_option, G.pivotColumnSolution_none hα]
  simp_rw [G.pivotColumnSolution_some hα]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Exact `L_⋆`-energy of `pivotColumnSolution`: `xᵀ L_⋆ x = n / (n + 1)²`. -/
theorem dotProduct_augmentedLaplacian_pivotColumnSolution (G : WeightedGraph V) {α : ℝ}
    (hα : 0 ≤ α) :
    G.pivotColumnSolution hα ⬝ᵥ
        ((G.augmentedGraph α hα).laplacian *ᵥ G.pivotColumnSolution hα) =
      (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) + 1) ^ 2 := by
  rw [G.augmentedLaplacian_mulVec_pivotColumnSolution hα, dotProduct_sub, dotProduct_single,
    mul_one, dotProduct_smul, smul_eq_mul]
  have hsum : G.pivotColumnSolution hα ⬝ᵥ (1 : Option V → ℝ) = 0 := by
    simpa [dotProduct] using G.sum_pivotColumnSolution hα
  rw [hsum, mul_zero, sub_zero, G.pivotColumnSolution_none hα]

/-- Exact reconstruction identity for Algorithm 1 Line 13 (`main.tex:647`):
`r_{G_⋆}(u⋆, v) - x(u⋆) + 2 x(v) = L_⋆†[v, v] = Ω_α[v, v] - (n + 2) / (n + 1)²`. -/
theorem augmented_effRes_sub_pivotSolution (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α) (v : V) :
    (G.augmentedGraph α hα).effRes none (some v) - G.pivotColumnSolution hα none +
        2 * G.pivotColumnSolution hα (some v) =
      G.forestMatrix α v v - ((Fintype.card V : ℝ) + 2) / ((Fintype.card V : ℝ) + 1) ^ 2 := by
  rw [G.augmented_effRes_pivot hα v, G.pivotColumnSolution_none hα,
    G.pivotColumnSolution_some hα]
  ring

/-! ### Corollary 1 (`fcl-elcl`) and Exact Relationship with Augmented Electrical Closeness -/

/-- **Corollary 1 (restricted sum, sharp form)** (`fcl-elcl`, `main.tex:556-559`):
forest farness of `v` in `G` equals the sum of effective resistances in `G_⋆` from `some v` over
all *original* vertices `some w` (`w ∈ V \ {v}`). -/
theorem forestFarness_eq_sum_augmented_effRes_orig (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α)
    (v : V) :
    G.forestFarness α v =
      ∑ w ∈ Finset.univ.erase v, (G.augmentedGraph α hα).effRes (some v) (some w) := by
  rw [forestFarness_eq_sum_erase]
  refine Finset.sum_congr rfl fun w _ ↦ G.forestDist_eq_augmented_effRes hα v w

/-- **Corollary 1 (full augmented-graph electrical farness, exact shift)**:
summing effective resistances in `G_⋆` over *all* vertices of `G_⋆` (including the universal vertex
`u⋆ = none`) adds `r_{G_⋆}(v, u⋆) = Ω_α[v, v] > 0` to `forestFarness G α v`. -/
theorem augmented_electricalFarness_eq_forestFarness_add_diag (G : WeightedGraph V) {α : ℝ}
    (hα : 0 ≤ α) (v : V) :
    (G.augmentedGraph α hα).electricalFarness (some v) =
      G.forestFarness α v + G.forestMatrix α v v := by
  rw [electricalFarness_eq_sum_erase]
  have hsum : ∑ x ∈ Finset.univ.erase (some v), (G.augmentedGraph α hα).effRes (some v) x =
      ∑ x : Option V, (G.augmentedGraph α hα).effRes (some v) x := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (some v)), effRes_self, zero_add]
  rw [hsum, Fintype.sum_option, effRes_symm, G.augmented_effRes_pivot hα v]
  have horig : ∑ w : V, (G.augmentedGraph α hα).effRes (some v) (some w) = G.forestFarness α v := by
    rw [G.forestFarness_eq_sum_univ]
    refine Finset.sum_congr rfl fun w _ ↦ (G.forestDist_eq_augmented_effRes hα v w).symm
  rw [horig, add_comm]

/-- Exact formula for singleton group forest farness (`main.tex:768-774`):
`ρ({v}) = tr((L_⋆)_{-{v}}⁻¹) = electricalFarness G_⋆ (some v) = forestFarness G α v + Ω_α[v, v]`.
-/
theorem groupForestFarness_singleton_eq_forestFarness_add_diag (G : WeightedGraph V) {α : ℝ}
    (hα : 0 ≤ α) (v : V) :
    G.groupForestFarness α hα {v} = G.forestFarness α v + G.forestMatrix α v v := by
  rw [groupForestFarness_eq_trace, groupLaplacianSub_eq, Finset.image_singleton,
    (G.augmentedGraph α hα).trace_laplacianSub_singleton_inv (G.augmentedGraph_connected α hα),
    G.augmented_electricalFarness_eq_forestFarness_add_diag hα v]

/-- **Corollary 1 (ranking equivalence)**: for `|V| ≥ 2`, forest closeness in `G` and full
electrical closeness in `G_⋆` induce the exact same vertex ordering on `V`. -/
theorem forestCloseness_le_iff_augmented_electricalCloseness_le (G : WeightedGraph V) {α : ℝ}
    (hα : 0 ≤ α) (hcard : 2 ≤ Fintype.card V) (u v : V) :
    G.forestCloseness α u ≤ G.forestCloseness α v ↔
      (G.augmentedGraph α hα).electricalCloseness (some u) ≤
        (G.augmentedGraph α hα).electricalCloseness (some v) := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast (show 0 < Fintype.card V by omega)
  have hn1_pos : (0 : ℝ) < (Fintype.card (Option V) : ℝ) := by
    rw [Fintype.card_option, Nat.cast_add, Nat.cast_one]; linarith
  have hfu : 0 < G.forestFarness α u := G.forestFarness_pos hα hcard u
  have hfv : 0 < G.forestFarness α v := G.forestFarness_pos hα hcard v
  have heu : 0 < (G.augmentedGraph α hα).electricalFarness (some u) := by
    rw [G.augmented_electricalFarness_eq_forestFarness_add_diag hα u]
    linarith [G.forestMatrix_diag_pos hα u]
  have hev : 0 < (G.augmentedGraph α hα).electricalFarness (some v) := by
    rw [G.augmented_electricalFarness_eq_forestFarness_add_diag hα v]
    linarith [G.forestMatrix_diag_pos hα v]
  rw [forestCloseness_eq, forestCloseness_eq, electricalCloseness_eq, electricalCloseness_eq,
    div_le_div_iff₀ hfu hfv, div_le_div_iff₀ heu hev, mul_le_mul_iff_right₀ hn_pos,
    mul_le_mul_iff_right₀ hn1_pos,
    G.augmented_electricalFarness_eq_forestFarness_add_diag hα u,
    G.augmented_electricalFarness_eq_forestFarness_add_diag hα v,
    G.forestFarness_eq_card_mul_diag_add_trace_sub_two hα u,
    G.forestFarness_eq_card_mul_diag_add_trace_sub_two hα v]
  have h1 : (Fintype.card V : ℝ) * G.forestMatrix α v v + (G.forestMatrix α).trace - 2 ≤
      (Fintype.card V : ℝ) * G.forestMatrix α u u + (G.forestMatrix α).trace - 2 ↔
      G.forestMatrix α v v ≤ G.forestMatrix α u u := by
    constructor <;> intro h <;> nlinarith
  have h2 : (Fintype.card V : ℝ) * G.forestMatrix α v v + (G.forestMatrix α).trace - 2 +
      G.forestMatrix α v v ≤
      (Fintype.card V : ℝ) * G.forestMatrix α u u + (G.forestMatrix α).trace - 2 +
      G.forestMatrix α u u ↔
      G.forestMatrix α v v ≤ G.forestMatrix α u u := by
    constructor <;> intro h <;> nlinarith
  exact h1.trans h2.symm

end WeightedGraph

/-! ### Explicit Counterexample on `K₂` for Formalization Note 1 (`fcl-elcl` & singleton group) -/

/-- **Counterexample for Corollary 1 (`fcl-elcl`, `main.tex:556-559`) and singleton group farness
compatibility (`main.tex:768-774`)**: on the complete graph `K₂` (`V = Fin 2`, unit weights,
`α = 1`), `Ω = [[2/3, 1/3], [1/3, 2/3]]`, so:
- `forestFarness K₂ 1 0 = 2 / 3` and `forestCloseness K₂ 1 0 = 3`,
- whereas in `G_⋆ ≅ K₃`, `electricalFarness G_⋆ (some 0) = groupForestFarness K₂ 1 {0} = 4 / 3`
  and `electricalCloseness G_⋆ (some 0) = 9 / 4`.
Hence literal numerical equality fails (`2 / 3 ≠ 4 / 3` and `3 ≠ 9 / 4`), while exact restricted
equality and ranking equivalence hold by `forestFarness_eq_sum_augmented_effRes_orig` and
`forestCloseness_le_iff_augmented_electricalCloseness_le`. -/
theorem counterexample_fcl_elcl_k2 :
    let G : WeightedGraph (Fin 2) := WeightedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))
    G.forestFarness 1 0 = 2 / 3 ∧
      G.forestCloseness 1 0 = 3 ∧
      (G.augmentedGraph 1 zero_le_one).electricalFarness (some 0) = 4 / 3 ∧
      (G.augmentedGraph 1 zero_le_one).electricalCloseness (some 0) = 9 / 4 ∧
      G.groupForestFarness 1 zero_le_one {0} = 4 / 3 ∧
      G.forestFarness 1 0 ≠ (G.augmentedGraph 1 zero_le_one).electricalFarness (some 0) ∧
      G.forestCloseness 1 0 ≠ (G.augmentedGraph 1 zero_le_one).electricalCloseness (some 0) := by
  intro G
  let Ω₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 / 3 else 1 / 3
  have hΩ_mul : G.shiftedLaplacian 1 * Ω₀ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, WeightedGraph.shiftedLaplacian_eq]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_mul, Matrix.one_apply,
      WeightedGraph.laplacian_apply, G, WeightedGraph.weightedDegree_ofSimpleGraph,
      WeightedGraph.ofSimpleGraph_weight, Ω₀, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;>
      simp [SimpleGraph.degree, SimpleGraph.neighborFinset, Finset.card_compl] <;> norm_num
  have hΩ_eq : G.forestMatrix 1 = Ω₀ := by
    have hunit := G.isUnit_shiftedLaplacian zero_le_one
    rw [WeightedGraph.forestMatrix_eq]
    calc
      (G.shiftedLaplacian 1)⁻¹ = (G.shiftedLaplacian 1)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (G.shiftedLaplacian 1)⁻¹ * (G.shiftedLaplacian 1 * Ω₀) := by rw [hΩ_mul]
      _ = ((G.shiftedLaplacian 1)⁻¹ * G.shiftedLaplacian 1) * Ω₀ := (Matrix.mul_assoc _ _ _).symm
      _ = Ω₀ := by
            rw [Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hunit),
              Matrix.one_mul]
  have hdiag0 : G.forestMatrix 1 0 0 = 2 / 3 := by rw [hΩ_eq]; simp [Ω₀]
  have hdiag1 : G.forestMatrix 1 1 1 = 2 / 3 := by rw [hΩ_eq]; simp [Ω₀]
  have htr : (G.forestMatrix 1).trace = 4 / 3 := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, hdiag0, hdiag1]
    norm_num
  have hff : G.forestFarness 1 0 = 2 / 3 := by
    rw [G.forestFarness_eq_card_mul_diag_add_trace_sub_two zero_le_one 0, hdiag0, htr,
      Fintype.card_fin]
    norm_num
  have hfc : G.forestCloseness 1 0 = 3 := by
    rw [WeightedGraph.forestCloseness_eq, hff, Fintype.card_fin]
    norm_num
  have hef : (G.augmentedGraph 1 zero_le_one).electricalFarness (some 0) = 4 / 3 := by
    rw [G.augmented_electricalFarness_eq_forestFarness_add_diag zero_le_one 0, hff, hdiag0]
    norm_num
  have hec : (G.augmentedGraph 1 zero_le_one).electricalCloseness (some 0) = 9 / 4 := by
    rw [WeightedGraph.electricalCloseness_eq, hef, Fintype.card_option, Fintype.card_fin]
    norm_num
  have hgf : G.groupForestFarness 1 zero_le_one {0} = 4 / 3 := by
    rw [G.groupForestFarness_singleton_eq_forestFarness_add_diag zero_le_one 0, hff, hdiag0]
    norm_num
  refine ⟨hff, hfc, hef, hec, hgf, ?_, ?_⟩
  · rw [hff, hef]; norm_num
  · rw [hfc, hec]; norm_num

end Papers.arxiv_2101_06192
