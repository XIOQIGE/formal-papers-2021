module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiquan Ren, "Simplicial-like Identities
   for The Paths and The Regular Paths on Discrete Sets", arXiv:2107.09868,
   https://arxiv.org/abs/2107.09868. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2107_09868.Defs

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Simplicial-Like Identities for Weighted Face and Co-Face Maps on Paths

Graded path-algebra laws, coordinate vertex partial derivatives and differentiations, weighted face
and co-face maps, `EuclideanSpace` inner-product bridges, Main Result I, and comparison with
classical simplicial operators from Shiquan Ren, *"Simplicial-like Identities for The Paths and The
Regular Paths on Discrete Sets"*, `arXiv:2107.09868v1` (Section 2 intro and Subsections 2.1, 2.2,
and 2.4), formalized under standard Lean axioms.

## Main declarations

- Path-algebra laws: `gradedPathJoin_smul_smul`, `gradedPathJoin_mul_assoc`,
  `gradedPathJoin_left_distrib`, `gradedPathJoin_right_distrib`.
- Vertex calculus: `diffCoord_zero_elemPath`, `diffCoord_last_elemPath`,
  `partialCoord_comp_partialCoord`, `partialCoordSucc_comp_diffCoord`, `diffCoord_comp_diffCoord`.
- Euclidean bridges and Main Result I: `vertexInner_eq_euclideanSpace_inner`,
  `vertexL2Norm_eq_euclideanSpace_norm`, `weightedFaceSucc_elemPath`, `weightedCoface_elemPath`,
  `weightedFace_comp_weightedFace`, `weightedFaceSucc_comp_weightedCoface`,
  `weightedCoface_comp_weightedCoface`, `weightedFaceSucc_comp_weightedCoface_self`.
- Simplicial comparison and counterexamples: `weightedFace_const_one_eq`,
  `simplicialDegeneracy_elemPath_eq_weightedCoface`, `weightedFace_const_one_comp`,
  `weightedFaceSucc_const_one_comp_simplicialDegeneracy_castSucc`,
  `weightedFaceSucc_const_one_comp_simplicialDegeneracy_succ`, `counterexample_prop_2_5_1_diag`,
  `counterexample_prop_2_5_1_succ`, `simplicialDegeneracy_comp_simplicialDegeneracy'`.

## Source correspondence

- `main.tex` (`arXiv:2107.09868v1`): eq. (2.3), eqs. (2.8)–(2.9), Lemmas 2.1–2.3,
  Definition 2.6, Proposition 2.4, Theorem 2.5 and Corollary 2.6, eqs. (2.21), (2.23), (2.24),
  and Proposition 2.13.

## Formalization notes

- In `arXiv:2107.09868v1`, Proposition 2.13 writes $\partial_i^1 s_j = \mathrm{id}$ for
  $i = j, j + 1$. Since $\delta_i = (-1)^i \partial_i^1$ (eq. (2.21)) satisfies
  $\delta_j s_j = \delta_{j+1} s_j = \mathrm{id}$, the sharp identity is
  $\partial_i^1 s_j = (-1)^i \mathrm{id}$ for $i = j, j + 1$, proved here alongside `Fin 3`
  counterexamples `counterexample_prop_2_5_1_diag` and `counterexample_prop_2_5_1_succ`.
-/

@[expose] public section

namespace Papers.arxiv_2107_09868

open PathComplex

/-! ### Graded path-algebra laws -/

/-- Bilinearity $(r \cdot \xi) * (s \cdot \eta) = (r s) \cdot (\xi * \eta)$ on
`GradedPathSpace V`. -/
theorem gradedPathJoin_smul_smul {V : Type*} (r s : ℝ) (ξ η : GradedPathSpace V) :
    (r • ξ) * (s • η) = (r * s) • (ξ * η) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]

/-- Associativity $(\xi * \eta) * \theta = \xi * (\eta * \theta)$ on `GradedPathSpace V`. -/
theorem gradedPathJoin_mul_assoc {V : Type*} (ξ η θ : GradedPathSpace V) :
    (ξ * η) * θ = ξ * (η * θ) :=
  gradedPathJoin_assoc V ξ η θ

/-- Left distributivity $\xi * (\eta + \theta) = \xi * \eta + \xi * \theta$ on
`GradedPathSpace V`. -/
theorem gradedPathJoin_left_distrib {V : Type*} (ξ η θ : GradedPathSpace V) :
    ξ * (η + θ) = ξ * η + ξ * θ :=
  mul_add ξ η θ

/-- Right distributivity $(\eta + \theta) * \xi = \eta * \xi + \theta * \xi$ on
`GradedPathSpace V`. -/
theorem gradedPathJoin_right_distrib {V : Type*} (ξ η θ : GradedPathSpace V) :
    (η + θ) * ξ = η * ξ + θ * ξ :=
  add_mul η θ ξ

/-! ### Coordinate vertex partial derivatives and partial differentiations -/

/-- Initial-slot evaluation $d_0 v(e_p) = e_{v p}$ via `Fin.cons`. -/
theorem diffCoord_zero_elemPath {V : Type*} (v : V) (n : ℕ) (p : Fin (n + 1) → V) :
    diffCoord v n 0 (elemPath p) = elemPath (Fin.cons v p) := by
  rw [diffCoord_elemPath, Fin.val_zero, pow_zero, one_smul]
  congr 1; ext i; exact Fin.cases (by simp) (fun _ ↦ by simp) i

/-- Final-slot evaluation $d_{n+1} v(e_p) = (-1)^{n+1} e_{p v}$ via `Fin.snoc`. -/
theorem diffCoord_last_elemPath {V : Type*} (v : V) (n : ℕ) (p : Fin (n + 1) → V) :
    diffCoord v n (Fin.last (n + 1)) (elemPath p) =
      (-1 : ℝ) ^ (n + 1) • elemPath (Fin.snoc p v) := by
  rw [diffCoord_elemPath, Fin.val_last]; congr 2; ext i
  refine Fin.lastCases (by simp) (fun k ↦ ?_) i
  have hsucc : (Fin.last (n + 1)).succAbove k = k.castSucc := by
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_last]
    exact ite_eq_left_iff.mpr fun h ↦ False.elim (h k.isLt)
  rw [← hsucc, Fin.insertNth_apply_succAbove, hsucc, Fin.snoc_castSucc]

private noncomputable def emptyPathAtZero (V : Type*) : PathSpaceAt V (((0 : ℕ) : ℤ) - 1) :=
  emptyPath V

private lemma partialCoord_zero_elemPath_at {V : Type*} (v : V) (i : Fin 1) (p : Fin 1 → V) :
    partialCoord v 0 i (elemPath p) = kroneckerDelta v (p 0) • emptyPathAtZero V :=
  partialCoord_zero_elemPath v i p

private lemma diffCoordPrev_zero_emptyPathAtZero {V : Type*} (v : V) (k : Fin 1) :
    diffCoordPrev v 0 k (emptyPathAtZero V) = elemPath (fun _ : Fin 1 ↦ v) :=
  diffCoordPrev_zero_emptyPath v k

private lemma insertNth_eval {V : Type*} {n : ℕ} (i : Fin (n + 2)) (a : V) (p : Fin (n + 1) → V)
    (x : Fin (n + 2)) :
    Fin.insertNth (α := fun _ ↦ V) i a p x =
      if hx : x.val < i.val then p ⟨x.val, by grind⟩
      else if x.val = i.val then a
      else p ⟨x.val - 1, by grind⟩ := by
  split_ifs with hx hxe
  · have h : i.succAbove ⟨x.val, by grind⟩ = x := by
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]; rfl
    exact (congrArg (i.insertNth (α := fun _ ↦ V) a p) h).symm.trans
      (Fin.insertNth_apply_succAbove (α := fun _ ↦ V) i a p _)
  · obtain rfl : x = i := Fin.ext hxe
    exact Fin.insertNth_apply_same (α := fun _ ↦ V) x a p
  · have h : i.succAbove ⟨x.val - 1, by grind⟩ = x := by
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
      rw [ite_eq_right_iff.mpr fun h ↦ by omega]; ext; simp; omega
    exact (congrArg (i.insertNth (α := fun _ ↦ V) a p) h).symm.trans
      (Fin.insertNth_apply_succAbove (α := fun _ ↦ V) i a p _)

private lemma succAbove_comp_succAbove_lt {m : ℕ} {i j : Fin (m + 3)} (hij : i < j) :
    j.succAbove ∘ (⟨i.val, by grind⟩ : Fin (m + 2)).succAbove =
      i.succAbove ∘ (⟨j.val - 1, by grind⟩ : Fin (m + 2)).succAbove := by
  ext k; simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def]
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega

/-- Anti-commutation $\frac{\partial_i}{\partial u} \circ \frac{\partial_j}{\partial v} =
- \frac{\partial_{j-1}}{\partial v} \circ \frac{\partial_i}{\partial u}$ for $i < j$ from
$\Lambda_{m+2}(V)$ to $\Lambda_m(V)$. -/
theorem partialCoordSucc_comp_partialCoordSucc {V : Type*} (u v : V) (m : ℕ) {i j : Fin (m + 3)}
    (hij : i < j) :
    partialCoordSucc u m ⟨i.val, by grind⟩ ∘ₗ partialCoordSucc v (m + 1) j =
      -(partialCoordSucc v m ⟨j.val - 1, by grind⟩ ∘ₗ partialCoordSucc u (m + 1) i) := by
  have hij_val : i.val < j.val := Fin.lt_def.mp hij
  refine pathSpace_linearMap_ext fun p ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, partialCoordSucc_elemPath, map_smul,
    smul_smul, ← neg_smul, Function.comp_apply]
  have hji : j.succAbove ⟨i.val, by grind⟩ = i := by
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hij_val)]; rfl
  have hij' : i.succAbove ⟨j.val - 1, by grind⟩ = j := by
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    rw [ite_eq_right_iff.mpr fun h ↦ by omega]; ext; simp; omega
  have hjpow : (-1 : ℝ) ^ j.val = -((-1 : ℝ) ^ (j.val - 1)) := by
    conv_lhs => rw [(by omega : j.val = (j.val - 1) + 1), pow_succ]
    ring
  rw [hji, hij', Function.comp_assoc, succAbove_comp_succAbove_lt hij, ← Function.comp_assoc]
  congr 1; rw [hjpow]; ring

/-- Anti-commutation $\frac{\partial_i}{\partial u} \circ \frac{\partial_j}{\partial v} =
- \frac{\partial_{j-1}}{\partial v} \circ \frac{\partial_i}{\partial u}$ for $i < j$ and all
$n = m + 1 \ge 1$ into $\Lambda_{m-1}(V)$. -/
theorem partialCoord_comp_partialCoord {V : Type*} (u v : V) (m : ℕ) {i j : Fin (m + 2)}
    (hij : i < j) :
    partialCoord u m ⟨i.val, by grind⟩ ∘ₗ partialCoordSucc v m j =
      -(partialCoord v m ⟨j.val - 1, by grind⟩ ∘ₗ partialCoordSucc u m i) := by
  rcases m with _ | k
  · have hi : i = 0 := by fin_cases i <;> fin_cases j <;> simp_all
    have hj : j = 1 := by subst hi; fin_cases j <;> simp_all
    subst hi hj; refine pathSpace_linearMap_ext fun p ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, partialCoordSucc_elemPath, map_smul,
      partialCoord_zero_elemPath_at, Fin.val_zero, Fin.val_one, pow_zero, pow_one, smul_smul,
      ← neg_smul]
    have h1 : (p ∘ (1 : Fin 2).succAbove) 0 = p 0 := rfl
    have h0 : (p ∘ (0 : Fin 2).succAbove) 0 = p 1 := rfl
    rw [h1, h0]; congr 1; ring
  · simp only [partialCoord_succ_def, LinearMap.comp_assoc]
    rw [partialCoordSucc_comp_partialCoordSucc u v k hij, LinearMap.comp_neg]

private lemma insertNth_comp_succAbove_succ_lt {V : Type*} {m : ℕ} {i j : Fin (m + 3)}
    (hij : i < j) (v : V) (p : Fin (m + 2) → V) :
    j.insertNth v p ∘ i.succAbove =
      (⟨j.val - 1, by grind⟩ : Fin (m + 2)).insertNth v
        (p ∘ (⟨i.val, by grind⟩ : Fin (m + 2)).succAbove) := by
  have hij_val : i.val < j.val := Fin.lt_def.mp hij
  set j' : Fin (m + 2) := ⟨j.val - 1, by grind⟩
  ext t; rcases eq_or_ne t j' with rfl | hne
  · have hij' : i.succAbove j' = j := by
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, j']
      rw [ite_eq_right_iff.mpr fun h ↦ by omega]; ext; simp; omega
    simp [Function.comp_apply, hij']
  · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hne
    have hs := congr_fun (succAbove_comp_succAbove_lt hij).symm s
    simp only [Function.comp_apply] at hs ⊢
    rw [hs, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]; rfl

private lemma insertNth_comp_succAbove_succ_gt {V : Type*} {m : ℕ} {i j : Fin (m + 3)}
    (hij : j < i) (v : V) (p : Fin (m + 2) → V) :
    j.insertNth v p ∘ i.succAbove =
      (⟨j.val, by grind⟩ : Fin (m + 2)).insertNth v
        (p ∘ (⟨i.val - 1, by grind⟩ : Fin (m + 2)).succAbove) := by
  have hij_val : j.val < i.val := Fin.lt_def.mp hij
  set j' : Fin (m + 2) := ⟨j.val, by grind⟩
  ext t; rcases eq_or_ne t j' with rfl | hne
  · have hij' : i.succAbove j' = j := by
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, j']
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hij_val)]; rfl
    simp [Function.comp_apply, hij']
  · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hne
    have hs := congr_fun (succAbove_comp_succAbove_lt hij) s
    simp only [Function.comp_apply] at hs ⊢
    rw [hs, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]; rfl

/-- Off-diagonal commutation $\frac{\partial_i}{\partial u} \circ d_j v =
- d_{j-1} v \circ \frac{\partial_i}{\partial u}$ ($i < j$) on $\Lambda_n(V)$ for all $n \ge 0$. -/
theorem partialCoordSucc_comp_diffCoord_of_lt {V : Type*} (u v : V) (n : ℕ) {i j : Fin (n + 2)}
    (hij : i < j) :
    partialCoordSucc u n i ∘ₗ diffCoord v n j =
      -(diffCoordPrev v n ⟨j.val - 1, by grind⟩ ∘ₗ partialCoord u n ⟨i.val, by grind⟩) := by
  have hij_val : i.val < j.val := Fin.lt_def.mp hij
  refine pathSpace_linearMap_ext fun p ↦ ?_
  have hpi : j.insertNth (α := fun _ ↦ V) v p i = p ⟨i.val, by grind⟩ := by
    rw [insertNth_eval]; split_ifs; rfl
  rcases n with _ | m
  · have hi : i = 0 := by fin_cases i <;> fin_cases j <;> simp_all
    have hj : j = 1 := by subst hi; fin_cases j <;> simp_all
    subst hi hj
    have hpath : (1 : Fin 2).insertNth v p ∘ (0 : Fin 2).succAbove = fun _ ↦ v := by
      ext k; fin_cases k; exact Fin.insertNth_apply_same (α := fun _ ↦ V) 1 v p
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, diffCoord_elemPath, map_smul,
      partialCoordSucc_elemPath, partialCoord_zero_elemPath_at, diffCoordPrev_zero_emptyPathAtZero,
      hpi, hpath, Fin.val_zero, Fin.val_one, pow_zero, pow_one, smul_smul, ← neg_smul, one_mul,
      neg_mul]
    rfl
  · have hjpow : (-1 : ℝ) ^ j.val = -((-1 : ℝ) ^ (j.val - 1)) := by
      (conv_lhs => rw [(by omega : j.val = (j.val - 1) + 1), pow_succ]); ring
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, diffCoord_elemPath, map_smul,
      partialCoordSucc_elemPath, partialCoord_succ_elemPath, diffCoordPrev_succ,
      LinearEquiv.coe_coe, pathSpaceAtSuccSubOne_symm_self, hpi,
      insertNth_comp_succAbove_succ_lt hij v p, smul_smul, ← neg_smul]
    congr 1; rw [hjpow]; ring

/-- Pure `PathSpace` specialization of `partialCoordSucc_comp_diffCoord_of_lt` at $n = m + 1$. -/
theorem partialCoordSucc_comp_diffCoord_succ_of_lt {V : Type*} (u v : V) (m : ℕ)
    {i j : Fin (m + 3)} (hij : i < j) :
    partialCoordSucc u (m + 1) i ∘ₗ diffCoord v (m + 1) j =
      -(diffCoord v m ⟨j.val - 1, by grind⟩ ∘ₗ partialCoordSucc u m ⟨i.val, by grind⟩) := by
  rw [partialCoordSucc_comp_diffCoord_of_lt u v (m + 1) hij]; ext ξ; simp [partialCoord_succ_def]

/-- Diagonal commutation $\frac{\partial_i}{\partial u} \circ d_i v = \delta(u, v)\,\mathrm{id}$
on $\Lambda_n(V)$ for all $n \ge 0$. -/
theorem partialCoordSucc_comp_diffCoord_eq {V : Type*} (u v : V) (n : ℕ) (i : Fin (n + 2)) :
    partialCoordSucc u n i ∘ₗ diffCoord v n i = kroneckerDelta u v • LinearMap.id := by
  refine pathSpace_linearMap_ext fun p ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, diffCoord_elemPath,
    map_smul, partialCoordSucc_elemPath, smul_smul]
  have hsame : i.insertNth (α := fun _ ↦ V) v p i = v :=
    Fin.insertNth_apply_same (α := fun _ ↦ V) i v p
  have hcomp : i.insertNth (α := fun _ ↦ V) v p ∘ i.succAbove = p := by
    ext k; exact Fin.insertNth_apply_succAbove (α := fun _ ↦ V) i v p k
  have hpow : (-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (i : ℕ) = 1 := by rw [← mul_pow]; norm_num
  rw [hsame, hcomp]; congr 1; rw [← mul_assoc, hpow, one_mul]

/-- Off-diagonal commutation $\frac{\partial_i}{\partial u} \circ d_j v =
- d_j v \circ \frac{\partial_{i-1}}{\partial u}$ ($j < i$) on $\Lambda_n(V)$ for all $n \ge 0$. -/
theorem partialCoordSucc_comp_diffCoord_of_gt {V : Type*} (u v : V) (n : ℕ) {i j : Fin (n + 2)}
    (hij : j < i) :
    partialCoordSucc u n i ∘ₗ diffCoord v n j =
      -(diffCoordPrev v n ⟨j.val, by grind⟩ ∘ₗ partialCoord u n ⟨i.val - 1, by grind⟩) := by
  have hij_val : j.val < i.val := Fin.lt_def.mp hij
  refine pathSpace_linearMap_ext fun p ↦ ?_
  have hpi : j.insertNth (α := fun _ ↦ V) v p i = p ⟨i.val - 1, by grind⟩ := by
    rw [insertNth_eval]; split_ifs <;> first | rfl | omega
  rcases n with _ | m
  · have hj : j = 0 := by fin_cases i <;> fin_cases j <;> simp_all
    have hi : i = 1 := by subst hj; fin_cases i <;> simp_all
    subst hi hj
    have hpath : (0 : Fin 2).insertNth v p ∘ (1 : Fin 2).succAbove = fun _ ↦ v := by
      ext k; fin_cases k; exact Fin.insertNth_apply_same (α := fun _ ↦ V) 0 v p
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, diffCoord_elemPath, map_smul,
      partialCoordSucc_elemPath, partialCoord_zero_elemPath_at, diffCoordPrev_zero_emptyPathAtZero,
      hpi, hpath, Fin.val_zero, Fin.val_one, pow_zero, pow_one, smul_smul, ← neg_smul, one_mul,
      neg_mul]
    rfl
  · have hipow : (-1 : ℝ) ^ i.val = -((-1 : ℝ) ^ (i.val - 1)) := by
      (conv_lhs => rw [(by omega : i.val = (i.val - 1) + 1), pow_succ]); ring
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, diffCoord_elemPath, map_smul,
      partialCoordSucc_elemPath, partialCoord_succ_elemPath, diffCoordPrev_succ,
      LinearEquiv.coe_coe, pathSpaceAtSuccSubOne_symm_self, hpi,
      insertNth_comp_succAbove_succ_gt hij v p, smul_smul, ← neg_smul]
    congr 1; rw [hipow]; ring

/-- Pure `PathSpace` specialization of `partialCoordSucc_comp_diffCoord_of_gt` at $n = m + 1$. -/
theorem partialCoordSucc_comp_diffCoord_succ_of_gt {V : Type*} (u v : V) (m : ℕ)
    {i j : Fin (m + 3)} (hij : j < i) :
    partialCoordSucc u (m + 1) i ∘ₗ diffCoord v (m + 1) j =
      -(diffCoord v m ⟨j.val, by grind⟩ ∘ₗ partialCoordSucc u m ⟨i.val - 1, by grind⟩) := by
  rw [partialCoordSucc_comp_diffCoord_of_gt u v (m + 1) hij]; ext ξ; simp [partialCoord_succ_def]

/-- Complete three-branch commutation law for $\frac{\partial_i}{\partial u} \circ d_j v$ on
$\Lambda_n(V)$ for all $n \ge 0$ and all $i, j \in \mathrm{Fin}(n + 2)$. -/
theorem partialCoordSucc_comp_diffCoord {V : Type*} (u v : V) (n : ℕ) (i j : Fin (n + 2)) :
    partialCoordSucc u n i ∘ₗ diffCoord v n j =
      if hij : i < j then
        -(diffCoordPrev v n ⟨j.val - 1, by grind⟩ ∘ₗ partialCoord u n ⟨i.val, by grind⟩)
      else if heq : i = j then
        kroneckerDelta u v • LinearMap.id
      else
        -(diffCoordPrev v n ⟨j.val, by grind⟩ ∘ₗ partialCoord u n ⟨i.val - 1, by grind⟩) := by
  split_ifs with hij heq
  · exact partialCoordSucc_comp_diffCoord_of_lt u v n hij
  · subst heq; exact partialCoordSucc_comp_diffCoord_eq u v n i
  · exact partialCoordSucc_comp_diffCoord_of_gt u v n
      (lt_of_le_of_ne (not_lt.mp hij) (Ne.symm heq))

private lemma insertNth_comm_of_le {V : Type*} {n : ℕ} {i j : Fin (n + 2)} (hij : i ≤ j)
    (u v : V) (p : Fin (n + 1) → V) :
    Fin.insertNth (α := fun _ ↦ V) i.castSucc u (Fin.insertNth (α := fun _ ↦ V) j v p) =
      Fin.insertNth (α := fun _ ↦ V) j.succ v (Fin.insertNth (α := fun _ ↦ V) i u p) := by
  have := Fin.le_def.mp hij
  ext x; simp only [insertNth_eval, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | rfl | omega

/-- Anti-commutation $d_i u \circ d_j v = - d_{j+1} v \circ d_i u$ on $\Lambda_n(V)$ for all
$n \ge 0$ and $i \le j$. -/
theorem diffCoord_comp_diffCoord {V : Type*} (u v : V) (n : ℕ) {i j : Fin (n + 2)} (hij : i ≤ j) :
    diffCoord u (n + 1) i.castSucc ∘ₗ diffCoord v n j =
      -(diffCoord v (n + 1) j.succ ∘ₗ diffCoord u n i) := by
  refine pathSpace_linearMap_ext fun p ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, diffCoord_elemPath, map_smul, smul_smul,
    ← neg_smul, Fin.val_castSucc, Fin.val_succ, pow_succ, insertNth_comm_of_le hij u v p]
  congr 1; ring

/-! ### Weighted face and co-face maps, Euclidean inner product, and simplicial-like identities -/

/-- Identification of `vertexInner V f g` with the `EuclideanSpace ℝ V` inner product. -/
theorem vertexInner_eq_euclideanSpace_inner (V : Type*) [Fintype V] (f g : V → ℝ) :
    vertexInner V f g = inner ℝ (WithLp.toLp 2 f) (WithLp.toLp 2 g) := by
  rw [vertexInner_def, PiLp.inner_apply]; exact Finset.sum_congr rfl fun v _ ↦ by simp [mul_comm]

/-- Identification of `vertexL2Norm V f` with the `EuclideanSpace ℝ V` norm `‖WithLp.toLp 2 f‖`. -/
theorem vertexL2Norm_eq_euclideanSpace_norm (V : Type*) [Fintype V] (f : V → ℝ) :
    vertexL2Norm V f = ‖WithLp.toLp 2 f‖ := by
  rw [vertexL2Norm_def, vertexL2NormSq_def, vertexInner_def, EuclideanSpace.norm_eq]
  congr 1; exact Finset.sum_congr rfl fun v _ ↦ by simp [sq]

/-- Explicit action $\partial_i^f(e_p) = (-1)^i f(p_i) e_{p \circ \mathrm{succAbove}_i}$ on
$\Lambda_{m+1}(V)$. -/
@[simp, grind =]
theorem weightedFaceSucc_elemPath {V : Type*} [Fintype V] (f : V → ℝ) (m : ℕ) (i : Fin (m + 2))
    (p : Fin (m + 2) → V) :
    weightedFaceSucc f m i (elemPath p) =
      ((-1 : ℝ) ^ (i : ℕ) * f (p i)) • elemPath (p ∘ i.succAbove) := by
  rw [weightedFaceSucc_def, LinearMap.sum_apply]
  have hsum : ∑ v : V, (f v • partialCoordSucc v m i) (elemPath p) =
      (∑ v : V, (-1 : ℝ) ^ (i : ℕ) * (f v * kroneckerDelta v (p i))) •
        elemPath (p ∘ i.succAbove) := by
    rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [LinearMap.smul_apply, partialCoordSucc_elemPath, smul_smul]; congr 1; ring
  rw [hsum, ← Finset.mul_sum, sum_mul_kroneckerDelta]

/-- Explicit action $\partial_0^f(e_p) = f(p_0) e_\emptyset$ on $\Lambda_0(V)$. -/
@[grind =]
theorem weightedFace_zero_elemPath {V : Type*} [Fintype V] (f : V → ℝ) (i : Fin 1)
    (p : Fin 1 → V) :
    weightedFace f 0 i (elemPath p) = f (p 0) • emptyPath V := by
  change weightedFace f 0 i (elemPath p) = f (p 0) • emptyPathAtZero V
  rw [weightedFace_def, LinearMap.sum_apply]
  have hsum : ∑ v : V, (f v • partialCoord v 0 i) (elemPath p) =
      (∑ v : V, f v * kroneckerDelta v (p 0)) • emptyPathAtZero V := by
    rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [LinearMap.smul_apply, partialCoord_zero_elemPath_at, smul_smul]
  rw [hsum, sum_mul_kroneckerDelta]

/-- Explicit action of `weightedFace` in positive degree $n = m + 1$ on $e_p$. -/
@[grind =]
theorem weightedFace_succ_elemPath {V : Type*} [Fintype V] (f : V → ℝ) (m : ℕ) (i : Fin (m + 2))
    (p : Fin (m + 2) → V) :
    weightedFace f (m + 1) i (elemPath p) =
      ((-1 : ℝ) ^ (i : ℕ) * f (p i)) •
        pathSpaceAtSuccSubOne V m (elemPath (p ∘ i.succAbove)) := by
  rw [weightedFace_succ_eq, LinearMap.comp_apply, LinearEquiv.coe_coe, weightedFaceSucc_elemPath,
    map_smul]

/-- Explicit action $d_j^f(e_p) = \sum_{v \in V} (-1)^j f(v) e_{\mathrm{insertNth}_j(v, p)}$ on
$\Lambda_n(V)$. -/
@[simp, grind =]
theorem weightedCoface_elemPath {V : Type*} [Fintype V] (f : V → ℝ) (n : ℕ) (j : Fin (n + 2))
    (p : Fin (n + 1) → V) :
    weightedCoface f n j (elemPath p) =
      ∑ v : V, ((-1 : ℝ) ^ (j : ℕ) * f v) • elemPath (j.insertNth v p) := by
  rw [weightedCoface_def, LinearMap.sum_apply]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [LinearMap.smul_apply, diffCoord_elemPath, smul_smul, mul_comm]

private lemma sum_smul_comp_sum_smul {V : Type*} [Fintype V] {D E F : Type*}
    [AddCommGroup D] [Module ℝ D] [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (f g : V → ℝ) (A : V → E →ₗ[ℝ] F) (B : V → D →ₗ[ℝ] E) :
    (∑ u : V, f u • A u) ∘ₗ (∑ v : V, g v • B v) =
      ∑ u : V, ∑ v : V, (f u * g v) • (A u ∘ₗ B v) := by
  ext x; simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by rw [mul_comm]

private lemma sum_smul_comp_neg_comm {V : Type*} [Fintype V] {D E₁ E₂ F : Type*}
    [AddCommGroup D] [Module ℝ D] [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] [AddCommGroup F] [Module ℝ F]
    (f g : V → ℝ) (A : V → E₁ →ₗ[ℝ] F) (B : V → D →ₗ[ℝ] E₁)
    (C : V → E₂ →ₗ[ℝ] F) (G : V → D →ₗ[ℝ] E₂) (h : ∀ u v, A u ∘ₗ B v = -(C v ∘ₗ G u)) :
    (∑ u : V, f u • A u) ∘ₗ (∑ v : V, g v • B v) =
      -((∑ v : V, g v • C v) ∘ₗ (∑ u : V, f u • G u)) := by
  rw [sum_smul_comp_sum_smul, sum_smul_comp_sum_smul]
  simp_rw [h, smul_neg, Finset.sum_neg_distrib]; rw [Finset.sum_comm]
  congr 1; exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ by rw [mul_comm]

/-- First simplicial-like identity (`PathSpaceAt` form for all $n = m + 1 \ge 1$):
$\partial_i^f \circ \partial_j^g = - \partial_{j-1}^g \circ \partial_i^f$ for $i < j$. -/
theorem weightedFace_comp_weightedFace {V : Type*} [Fintype V] (f g : V → ℝ) (m : ℕ)
    {i j : Fin (m + 2)} (hij : i < j) :
    weightedFace f m ⟨i.val, by grind⟩ ∘ₗ weightedFaceSucc g m j =
      -(weightedFace g m ⟨j.val - 1, by grind⟩ ∘ₗ weightedFaceSucc f m i) := by
  rw [weightedFace_def, weightedFaceSucc_def, weightedFace_def, weightedFaceSucc_def]
  exact sum_smul_comp_neg_comm f g _ _ _ _ fun u v ↦ partialCoord_comp_partialCoord u v m hij

/-- First simplicial-like identity in positive target degrees ($\Lambda_{m+2}(V) \to \Lambda_m(V)$):
$\partial_i^f \circ \partial_j^g = - \partial_{j-1}^g \circ \partial_i^f$ for $i < j$. -/
theorem weightedFaceSucc_comp_weightedFaceSucc {V : Type*} [Fintype V] (f g : V → ℝ) (m : ℕ)
    {i j : Fin (m + 3)} (hij : i < j) :
    weightedFaceSucc f m ⟨i.val, by grind⟩ ∘ₗ weightedFaceSucc g (m + 1) j =
      -(weightedFaceSucc g m ⟨j.val - 1, by grind⟩ ∘ₗ weightedFaceSucc f (m + 1) i) := by
  rw [weightedFaceSucc_def, weightedFaceSucc_def, weightedFaceSucc_def, weightedFaceSucc_def]
  exact sum_smul_comp_neg_comm f g _ _ _ _ fun u v ↦
    partialCoordSucc_comp_partialCoordSucc u v m hij

/-- Second simplicial-like identity (`i < j` branch) on $\Lambda_n(V)$ for all $n \ge 0$:
$\partial_i^f \circ d_j^g = - d_{j-1}^g \circ \partial_i^f$. -/
theorem weightedFaceSucc_comp_weightedCoface_of_lt {V : Type*} [Fintype V] (f g : V → ℝ) (n : ℕ)
    {i j : Fin (n + 2)} (hij : i < j) :
    weightedFaceSucc f n i ∘ₗ weightedCoface g n j =
      -(weightedCofacePrev g n ⟨j.val - 1, by grind⟩ ∘ₗ weightedFace f n ⟨i.val, by grind⟩) := by
  rw [weightedFaceSucc_def, weightedCoface_def, weightedCofacePrev_def, weightedFace_def]
  exact sum_smul_comp_neg_comm f g _ _ _ _ fun u v ↦
    partialCoordSucc_comp_diffCoord_of_lt u v n hij

/-- Pure `PathSpace` specialization of `weightedFaceSucc_comp_weightedCoface_of_lt` at
$n = m + 1$. -/
theorem weightedFaceSucc_comp_weightedCoface_succ_of_lt {V : Type*} [Fintype V] (f g : V → ℝ)
    (m : ℕ) {i j : Fin (m + 3)} (hij : i < j) :
    weightedFaceSucc f (m + 1) i ∘ₗ weightedCoface g (m + 1) j =
      -(weightedCoface g m ⟨j.val - 1, by grind⟩ ∘ₗ weightedFaceSucc f m ⟨i.val, by grind⟩) := by
  rw [weightedFaceSucc_comp_weightedCoface_of_lt f g (m + 1) hij]
  ext ξ; simp [weightedFace_succ_eq]

/-- Second simplicial-like identity (diagonal $i = j$ branch) on $\Lambda_n(V)$ for all $n \ge 0$:
$\partial_i^f \circ d_i^g = \langle f, g \rangle^V \mathrm{id}$. -/
theorem weightedFaceSucc_comp_weightedCoface_eq {V : Type*} [Fintype V] (f g : V → ℝ) (n : ℕ)
    (i : Fin (n + 2)) :
    weightedFaceSucc f n i ∘ₗ weightedCoface g n i = vertexInner V f g • LinearMap.id := by
  rw [weightedFaceSucc_def, weightedCoface_def, sum_smul_comp_sum_smul]
  simp_rw [partialCoordSucc_comp_diffCoord_eq, smul_smul, ← Finset.sum_smul]
  congr 1; rw [vertexInner_def]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hinner : ∑ v : V, f u * g v * kroneckerDelta u v =
      f u * ∑ v : V, g v * kroneckerDelta v u := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by rw [kroneckerDelta_comm, mul_assoc]
  rw [hinner, sum_mul_kroneckerDelta]

/-- Second simplicial-like identity (`j < i` branch) on $\Lambda_n(V)$ for all $n \ge 0$:
$\partial_i^f \circ d_j^g = - d_j^g \circ \partial_{i-1}^f$. -/
theorem weightedFaceSucc_comp_weightedCoface_of_gt {V : Type*} [Fintype V] (f g : V → ℝ) (n : ℕ)
    {i j : Fin (n + 2)} (hij : j < i) :
    weightedFaceSucc f n i ∘ₗ weightedCoface g n j =
      -(weightedCofacePrev g n ⟨j.val, by grind⟩ ∘ₗ weightedFace f n ⟨i.val - 1, by grind⟩) := by
  rw [weightedFaceSucc_def, weightedCoface_def, weightedCofacePrev_def, weightedFace_def]
  exact sum_smul_comp_neg_comm f g _ _ _ _ fun u v ↦
    partialCoordSucc_comp_diffCoord_of_gt u v n hij

/-- Pure `PathSpace` specialization of `weightedFaceSucc_comp_weightedCoface_of_gt` at
$n = m + 1$. -/
theorem weightedFaceSucc_comp_weightedCoface_succ_of_gt {V : Type*} [Fintype V] (f g : V → ℝ)
    (m : ℕ) {i j : Fin (m + 3)} (hij : j < i) :
    weightedFaceSucc f (m + 1) i ∘ₗ weightedCoface g (m + 1) j =
      -(weightedCoface g m ⟨j.val, by grind⟩ ∘ₗ weightedFaceSucc f m ⟨i.val - 1, by grind⟩) := by
  rw [weightedFaceSucc_comp_weightedCoface_of_gt f g (m + 1) hij]
  ext ξ; simp [weightedFace_succ_eq]

/-- Complete three-branch second simplicial-like identity for $\partial_i^f \circ d_j^g$ on
$\Lambda_n(V)$ for all $n \ge 0$ and all $i, j \in \mathrm{Fin}(n + 2)$. -/
theorem weightedFaceSucc_comp_weightedCoface {V : Type*} [Fintype V] (f g : V → ℝ) (n : ℕ)
    (i j : Fin (n + 2)) :
    weightedFaceSucc f n i ∘ₗ weightedCoface g n j =
      if hij : i < j then
        -(weightedCofacePrev g n ⟨j.val - 1, by grind⟩ ∘ₗ weightedFace f n ⟨i.val, by grind⟩)
      else if heq : i = j then
        vertexInner V f g • LinearMap.id
      else
        -(weightedCofacePrev g n ⟨j.val, by grind⟩ ∘ₗ weightedFace f n ⟨i.val - 1, by grind⟩) := by
  split_ifs with hij heq
  · exact weightedFaceSucc_comp_weightedCoface_of_lt f g n hij
  · subst heq; exact weightedFaceSucc_comp_weightedCoface_eq f g n i
  · exact weightedFaceSucc_comp_weightedCoface_of_gt f g n
      (lt_of_le_of_ne (not_lt.mp hij) (Ne.symm heq))

/-- Third simplicial-like identity $d_i^f \circ d_j^g = - d_{j+1}^g \circ d_i^f$ on $\Lambda_n(V)$
for all $n \ge 0$ and $i \le j$. -/
theorem weightedCoface_comp_weightedCoface {V : Type*} [Fintype V] (f g : V → ℝ) (n : ℕ)
    {i j : Fin (n + 2)} (hij : i ≤ j) :
    weightedCoface f (n + 1) i.castSucc ∘ₗ weightedCoface g n j =
      -(weightedCoface g (n + 1) j.succ ∘ₗ weightedCoface f n i) := by
  rw [weightedCoface_def, weightedCoface_def, weightedCoface_def, weightedCoface_def]
  exact sum_smul_comp_neg_comm f g _ _ _ _ fun u v ↦ diffCoord_comp_diffCoord u v n hij

/-- Diagonal $L^2$-norm scaling identity $\partial_i^f \circ d_i^f = \|f\|_2^2\,\mathrm{id}$ on
$\Lambda_n(V)$ for all $i \in \mathrm{Fin}(n + 2)$. -/
theorem weightedFaceSucc_comp_weightedCoface_self {V : Type*} [Fintype V] (f : V → ℝ) (n : ℕ)
    (i : Fin (n + 2)) :
    weightedFaceSucc f n i ∘ₗ weightedCoface f n i = vertexL2Norm V f ^ 2 • LinearMap.id := by
  rw [weightedFaceSucc_comp_weightedCoface_eq, vertexL2Norm_sq, vertexL2NormSq_def]

/-- Specialization of `weightedFaceSucc_comp_weightedCoface_self` to $i \in \mathrm{Fin}(n + 1)$. -/
theorem weightedFaceSucc_comp_weightedCoface_self_castSucc {V : Type*} [Fintype V] (f : V → ℝ)
    (n : ℕ) (i : Fin (n + 1)) :
    weightedFaceSucc f n i.castSucc ∘ₗ weightedCoface f n i.castSucc =
      vertexL2Norm V f ^ 2 • LinearMap.id :=
  weightedFaceSucc_comp_weightedCoface_self f n i.castSucc

/-! ### Comparison with classical simplicial face and degeneracy operators -/

/-- Constant-$1$ weight identity $(-1)^i \partial_i^1 = \delta_i$ (`simplicialFaceSucc`) in
positive degrees. -/
theorem weightedFaceSucc_const_one_eq {V : Type*} [Fintype V] (m : ℕ) (i : Fin (m + 2)) :
    (-1 : ℝ) ^ (i : ℕ) • weightedFaceSucc (fun _ : V ↦ (1 : ℝ)) m i =
      simplicialFaceSucc V m i := by
  refine pathSpace_linearMap_ext fun p ↦ ?_
  rw [LinearMap.smul_apply, weightedFaceSucc_elemPath, simplicialFaceSucc_elemPath, smul_smul,
    mul_one, ← mul_pow]; norm_num

/-- Constant-$1$ weight identity $(-1)^i \partial_i^1 = \delta_i$ (`simplicialFace`) for all
$n \ge 0$. -/
theorem weightedFace_const_one_eq {V : Type*} [Fintype V] (n : ℕ) (i : Fin (n + 1)) :
    (-1 : ℝ) ^ (i : ℕ) • weightedFace (fun _ : V ↦ (1 : ℝ)) n i = simplicialFace V n i := by
  rcases n with _ | m
  · have hi : i = 0 := Fin.eq_zero i
    subst hi; refine pathSpace_linearMap_ext fun p ↦ ?_
    rw [Fin.val_zero, pow_zero, one_smul, weightedFace_zero_elemPath, simplicialFace_zero_elemPath,
      one_smul]
  · rw [weightedFace_succ_eq, simplicialFace_succ_def, ← LinearMap.comp_smul,
      weightedFaceSucc_const_one_eq]

private lemma weightedCoface_vertexIndicator_eq {V : Type*} [Fintype V] (w : V) (n : ℕ)
    (j : Fin (n + 2)) : weightedCoface (vertexIndicator w) n j = diffCoord w n j := by
  rw [weightedCoface_def]
  have hcomm : ∑ v : V, vertexIndicator w v • diffCoord v n j =
      ∑ v : V, kroneckerDelta v w • diffCoord v n j :=
    Finset.sum_congr rfl fun v _ ↦ by rw [vertexIndicator_apply, kroneckerDelta_comm]
  rw [hcomm, sum_kroneckerDelta_smul]

/-- Action of $s_i$ on $e_p$ via `diffCoord` at slot $i$: $s_i(e_p) = (-1)^i d_i(p_i)(e_p)$. -/
theorem simplicialDegeneracy_elemPath_eq_diffCoord {V : Type*} (n : ℕ) (i : Fin (n + 1))
    (p : Fin (n + 1) → V) :
    simplicialDegeneracy V n i (elemPath p) =
      (-1 : ℝ) ^ (i : ℕ) • diffCoord (p i) n i.castSucc (elemPath p) := by
  rw [simplicialDegeneracy_elemPath, diffCoord_elemPath, Fin.val_castSucc, smul_smul, ← mul_pow]
  norm_num

/-- Action of $s_i$ on $e_p$ via $d_i^{\chi_{p_i}}$: $s_i(e_p) = (-1)^i d_i^{\chi_{p_i}}(e_p)$. -/
theorem simplicialDegeneracy_elemPath_eq_weightedCoface {V : Type*} [Fintype V] (n : ℕ)
    (i : Fin (n + 1)) (p : Fin (n + 1) → V) :
    simplicialDegeneracy V n i (elemPath p) =
      (-1 : ℝ) ^ (i : ℕ) • weightedCoface (vertexIndicator (p i)) n i.castSucc (elemPath p) := by
  rw [weightedCoface_vertexIndicator_eq, simplicialDegeneracy_elemPath_eq_diffCoord]

private lemma insertNth_castSucc_eq_insertNth_succ {V : Type*} {n : ℕ} (i : Fin (n + 1))
    (p : Fin (n + 1) → V) :
    Fin.insertNth (α := fun _ ↦ V) i.castSucc (p i) p =
      Fin.insertNth (α := fun _ ↦ V) i.succ (p i) p := by
  ext x; simp only [insertNth_eval, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | rfl | omega | (congr 1; ext; simp; omega)

/-- Action of $s_i$ on $e_p$ via `diffCoord` at slot $i + 1$:
$s_i(e_p) = (-1)^{i+1} d_{i+1}(p_i)(e_p)$. -/
theorem simplicialDegeneracy_elemPath_eq_diffCoord_succ {V : Type*} (n : ℕ) (i : Fin (n + 1))
    (p : Fin (n + 1) → V) :
    simplicialDegeneracy V n i (elemPath p) =
      (-1 : ℝ) ^ ((i : ℕ) + 1) • diffCoord (p i) n i.succ (elemPath p) := by
  rw [simplicialDegeneracy_elemPath, insertNth_castSucc_eq_insertNth_succ, diffCoord_elemPath,
    Fin.val_succ, smul_smul, ← mul_pow]; norm_num

/-- Action of $s_i$ on $e_p$ via $d_{i+1}^{\chi_{p_i}}$:
$s_i(e_p) = (-1)^{i+1} d_{i+1}^{\chi_{p_i}}(e_p)$. -/
theorem simplicialDegeneracy_elemPath_eq_weightedCoface_succ {V : Type*} [Fintype V] (n : ℕ)
    (i : Fin (n + 1)) (p : Fin (n + 1) → V) :
    simplicialDegeneracy V n i (elemPath p) =
      (-1 : ℝ) ^ ((i : ℕ) + 1) • weightedCoface (vertexIndicator (p i)) n i.succ (elemPath p) := by
  rw [weightedCoface_vertexIndicator_eq, simplicialDegeneracy_elemPath_eq_diffCoord_succ]

/-- First simplicial identity in terms of $\partial_i^1$ (`PathSpaceAt` form):
$\partial_i^1 \circ \partial_j^1 = - \partial_{j-1}^1 \circ \partial_i^1$ for $i < j$. -/
theorem weightedFace_const_one_comp {V : Type*} [Fintype V] (m : ℕ) {i j : Fin (m + 2)}
    (hij : i < j) :
    weightedFace (fun _ : V ↦ (1 : ℝ)) m ⟨i.val, by grind⟩ ∘ₗ
        weightedFaceSucc (fun _ : V ↦ (1 : ℝ)) m j =
      -(weightedFace (fun _ : V ↦ (1 : ℝ)) m ⟨j.val - 1, by grind⟩ ∘ₗ
        weightedFaceSucc (fun _ : V ↦ (1 : ℝ)) m i) :=
  weightedFace_comp_weightedFace (fun _ ↦ 1) (fun _ ↦ 1) m hij

/-- First simplicial identity in terms of $\partial_i^1$ in positive target degrees:
$\partial_i^1 \circ \partial_j^1 = - \partial_{j-1}^1 \circ \partial_i^1$ for $i < j$. -/
theorem weightedFaceSucc_const_one_comp {V : Type*} [Fintype V] (m : ℕ) {i j : Fin (m + 3)}
    (hij : i < j) :
    weightedFaceSucc (fun _ : V ↦ (1 : ℝ)) m ⟨i.val, by grind⟩ ∘ₗ
        weightedFaceSucc (fun _ : V ↦ (1 : ℝ)) (m + 1) j =
      -(weightedFaceSucc (fun _ : V ↦ (1 : ℝ)) m ⟨j.val - 1, by grind⟩ ∘ₗ
        weightedFaceSucc (fun _ : V ↦ (1 : ℝ)) (m + 1) i) :=
  weightedFaceSucc_comp_weightedFaceSucc (fun _ ↦ 1) (fun _ ↦ 1) m hij

private lemma weightedFaceSucc_const_one_eq_smul_simplicialFaceSucc {V : Type*} [Fintype V]
    (m : ℕ) (i : Fin (m + 2)) :
    weightedFaceSucc (fun _ : V ↦ (1 : ℝ)) m i =
      (-1 : ℝ) ^ (i : ℕ) • simplicialFaceSucc V m i := by
  rw [← weightedFaceSucc_const_one_eq, smul_smul, ← mul_pow]; norm_num

/-- Second simplicial identity for $\partial_i^1$ and $s_j$ (`i < j` branch):
$\partial_i^1 \circ s_j = s_{j-1} \circ \partial_i^1$. -/
theorem weightedFaceSucc_const_one_comp_simplicialDegeneracy_of_lt {V : Type*} [Fintype V] (m : ℕ)
    {j : Fin (m + 2)} {i : Fin (m + 3)} (hij : i < j.castSucc) :
    weightedFaceSucc (fun _ : V ↦ (1 : ℝ)) (m + 1) i ∘ₗ simplicialDegeneracy V (m + 1) j =
      simplicialDegeneracy V m ⟨j.val - 1, by grind⟩ ∘ₗ
        weightedFaceSucc (fun _ : V ↦ (1 : ℝ)) m ⟨i.val, by grind⟩ := by
  rw [weightedFaceSucc_const_one_eq_smul_simplicialFaceSucc,
    weightedFaceSucc_const_one_eq_smul_simplicialFaceSucc, LinearMap.smul_comp,
    LinearMap.comp_smul, simplicialFaceSucc_comp_simplicialDegeneracy_of_lt V m hij]

/-- Second simplicial identity for $\partial_i^1$ and $s_j$ (repaired diagonal branch $i = j$):
$\partial_j^1 \circ s_j = (-1)^j \mathrm{id}$. -/
theorem weightedFaceSucc_const_one_comp_simplicialDegeneracy_castSucc {V : Type*} [Fintype V]
    (n : ℕ) (j : Fin (n + 1)) :
    weightedFaceSucc (fun _ : V ↦ (1 : ℝ)) n j.castSucc ∘ₗ simplicialDegeneracy V n j =
      (-1 : ℝ) ^ (j : ℕ) • LinearMap.id := by
  rw [weightedFaceSucc_const_one_eq_smul_simplicialFaceSucc, Fin.val_castSucc,
    LinearMap.smul_comp, simplicialFaceSucc_comp_simplicialDegeneracy_castSucc]

/-- Second simplicial identity for $\partial_i^1$ and $s_j$ (repaired branch $i = j + 1$):
$\partial_{j+1}^1 \circ s_j = (-1)^{j+1} \mathrm{id}$. -/
theorem weightedFaceSucc_const_one_comp_simplicialDegeneracy_succ {V : Type*} [Fintype V]
    (n : ℕ) (j : Fin (n + 1)) :
    weightedFaceSucc (fun _ : V ↦ (1 : ℝ)) n j.succ ∘ₗ simplicialDegeneracy V n j =
      (-1 : ℝ) ^ ((j : ℕ) + 1) • LinearMap.id := by
  rw [weightedFaceSucc_const_one_eq_smul_simplicialFaceSucc, Fin.val_succ,
    LinearMap.smul_comp, simplicialFaceSucc_comp_simplicialDegeneracy_succ]

/-- Second simplicial identity for $\partial_i^1$ and $s_j$ (`i > j + 1` branch):
$\partial_i^1 \circ s_j = - s_j \circ \partial_{i-1}^1$. -/
theorem weightedFaceSucc_const_one_comp_simplicialDegeneracy_of_gt {V : Type*} [Fintype V] (m : ℕ)
    {j : Fin (m + 2)} {i : Fin (m + 3)} (hij : j.succ < i) :
    weightedFaceSucc (fun _ : V ↦ (1 : ℝ)) (m + 1) i ∘ₗ simplicialDegeneracy V (m + 1) j =
      -(simplicialDegeneracy V m ⟨j.val, by grind⟩ ∘ₗ
        weightedFaceSucc (fun _ : V ↦ (1 : ℝ)) m ⟨i.val - 1, by grind⟩) := by
  rw [weightedFaceSucc_const_one_eq_smul_simplicialFaceSucc,
    weightedFaceSucc_const_one_eq_smul_simplicialFaceSucc, LinearMap.smul_comp,
    LinearMap.comp_smul, simplicialFaceSucc_comp_simplicialDegeneracy_of_gt V m hij, ← neg_smul]
  congr 1; have h := Fin.lt_def.mp hij; rw [Fin.val_succ] at h
  (conv_lhs => rw [(by omega : i.val = (i.val - 1) + 1), pow_succ]); ring

/-- Counterexample on `Fin 3` ($n = 1$, $i = j = 1$, $p = (0, 1)$) refuting
$\partial_1^1(s_1(e_{01})) = e_{01}$: in fact $\partial_1^1(s_1(e_{01})) = -e_{01}$. -/
theorem counterexample_prop_2_5_1_diag :
    weightedFaceSucc (fun _ : Fin 3 ↦ (1 : ℝ)) 1 1
      (simplicialDegeneracy (Fin 3) 1 1 (elemPath ![0, 1])) ≠ elemPath ![0, 1] := fun h ↦ by
  have hdiag := DFunLike.congr_fun
    (weightedFaceSucc_const_one_comp_simplicialDegeneracy_castSucc (V := Fin 3) 1 1)
    (elemPath ![0, 1])
  change weightedFaceSucc (fun _ : Fin 3 ↦ (1 : ℝ)) 1 1
      (simplicialDegeneracy (Fin 3) 1 1 (elemPath ![0, 1])) =
    (-1 : ℝ) ^ 1 • elemPath ![0, 1] at hdiag
  have heval := DFunLike.congr_fun (h.symm.trans hdiag) ![0, 1]
  rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, elemPath_apply_self] at heval; norm_num at heval

/-- Counterexample on `Fin 3` ($n = 1$, $j = 0$, $i = 1$, $p = (0, 1)$) refuting
$\partial_1^1(s_0(e_{01})) = e_{01}$: in fact $\partial_1^1(s_0(e_{01})) = -e_{01}$. -/
theorem counterexample_prop_2_5_1_succ :
    weightedFaceSucc (fun _ : Fin 3 ↦ (1 : ℝ)) 1 1
      (simplicialDegeneracy (Fin 3) 1 0 (elemPath ![0, 1])) ≠ elemPath ![0, 1] := fun h ↦ by
  have hsucc := DFunLike.congr_fun
    (weightedFaceSucc_const_one_comp_simplicialDegeneracy_succ (V := Fin 3) 1 0)
    (elemPath ![0, 1])
  change weightedFaceSucc (fun _ : Fin 3 ↦ (1 : ℝ)) 1 1
      (simplicialDegeneracy (Fin 3) 1 0 (elemPath ![0, 1])) =
    (-1 : ℝ) ^ (0 + 1) • elemPath ![0, 1] at hsucc
  have heval := DFunLike.congr_fun (h.symm.trans hsucc) ![0, 1]
  rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, elemPath_apply_self] at heval; norm_num at heval

/-- Third simplicial identity $s_i \circ s_j = s_{j+1} \circ s_i$ for $i \le j$, derived from
`simplicialDegeneracy_elemPath_eq_diffCoord` and `diffCoord_comp_diffCoord`. -/
theorem simplicialDegeneracy_comp_simplicialDegeneracy' {V : Type*} (n : ℕ) {i j : Fin (n + 1)}
    (hij : i ≤ j) :
    simplicialDegeneracy V (n + 1) i.castSucc ∘ₗ simplicialDegeneracy V n j =
      simplicialDegeneracy V (n + 1) j.succ ∘ₗ simplicialDegeneracy V n i := by
  have hij_val : i.val ≤ j.val := Fin.le_def.mp hij
  refine pathSpace_linearMap_ext fun p ↦ ?_
  simp only [LinearMap.comp_apply]
  have hq₁ : j.castSucc.insertNth (α := fun _ ↦ V) (p j) p i.castSucc = p i := by
    simp only [insertNth_eval, Fin.val_castSucc]
    split_ifs <;> first | rfl | omega | exact congrArg p (Fin.ext (by omega))
  have hq₂ : i.castSucc.insertNth (α := fun _ ↦ V) (p i) p j.succ = p j := by
    simp only [insertNth_eval, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> first | omega | exact congrArg p (Fin.ext (by dsimp))
  have hlhs : simplicialDegeneracy V (n + 1) i.castSucc (simplicialDegeneracy V n j (elemPath p)) =
      ((-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (j : ℕ)) • diffCoord (p i) (n + 1) i.castSucc.castSucc
        (diffCoord (p j) n j.castSucc (elemPath p)) := by
    rw [simplicialDegeneracy_elemPath, simplicialDegeneracy_elemPath_eq_diffCoord, hq₁,
      Fin.val_castSucc]
    conv_rhs => rw [diffCoord_elemPath, map_smul, Fin.val_castSucc, smul_smul]
    rw [mul_assoc, ← mul_pow]; norm_num
  have hrhs : simplicialDegeneracy V (n + 1) j.succ (simplicialDegeneracy V n i (elemPath p)) =
      ((-1 : ℝ) ^ ((j : ℕ) + 1) * (-1 : ℝ) ^ (i : ℕ)) •
        diffCoord (p j) (n + 1) j.castSucc.succ (diffCoord (p i) n i.castSucc (elemPath p)) := by
    have hjcast : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
    rw [simplicialDegeneracy_elemPath, simplicialDegeneracy_elemPath_eq_diffCoord, hq₂,
      Fin.val_succ, hjcast]
    conv_rhs => rw [diffCoord_elemPath, map_smul, Fin.val_castSucc, smul_smul]
    rw [mul_assoc, ← mul_pow]; norm_num
  have hcomm := DFunLike.congr_fun
    (diffCoord_comp_diffCoord (p i) (p j) n (Fin.castSucc_le_castSucc_iff.mpr hij)) (elemPath p)
  simp only [LinearMap.comp_apply, LinearMap.neg_apply] at hcomm
  rw [hlhs, hrhs, hcomm, smul_neg, ← neg_smul, pow_succ]; congr 1; ring

/-! ### Non-vacuity witnesses on `Fin 3` -/

/-- Non-vacuity witness on `Fin 3`: `weightedFace (![1, 2, 3] : Fin 3 → ℝ) 1 0` is nonzero. -/
theorem weightedFace_fin_three_ne_zero :
    weightedFace (![1, 2, 3] : Fin 3 → ℝ) 1 0 ≠ 0 := fun h ↦ by
  have heval := DFunLike.congr_fun
    (congrArg (pathSpaceAtSuccSubOne (Fin 3) 0).symm.toLinearMap.comp h) (elemPath ![0, 1])
  rw [pathSpaceAtSuccSubOne_symm_comp_weightedFace, LinearMap.comp_zero, LinearMap.zero_apply,
    weightedFaceSucc_elemPath] at heval
  simp only [Fin.val_zero, pow_zero, Matrix.cons_val_zero, one_mul, one_smul] at heval
  exact elemPath_ne_zero _ heval

/-- Non-vacuity witness on `Fin 3`: `weightedCoface (![1, 2, 3] : Fin 3 → ℝ) 1 0` is nonzero. -/
theorem weightedCoface_fin_three_ne_zero :
    weightedCoface (![1, 2, 3] : Fin 3 → ℝ) 1 0 ≠ 0 := fun h ↦ by
  have heval := DFunLike.congr_fun h (elemPath ![0, 1])
  rw [weightedCoface_elemPath, LinearMap.zero_apply, Fin.sum_univ_three] at heval
  let q := Fin.insertNth (α := fun _ ↦ Fin 3) (0 : Fin (1 + 2)) 0 ![0, 1]
  have hpt := DFunLike.congr_fun heval q
  have h1 : elemPath (Fin.insertNth (α := fun _ ↦ Fin 3) (0 : Fin (1 + 2)) 1 ![0, 1]) q = 0 :=
    elemPath_apply_of_ne fun e ↦ absurd (congr_fun e 0) (by simp [q])
  have h2 : elemPath (Fin.insertNth (α := fun _ ↦ Fin 3) (0 : Fin (1 + 2)) 2 ![0, 1]) q = 0 :=
    elemPath_apply_of_ne fun e ↦ absurd (congr_fun e 0) (by simp [q])
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_zero, Pi.add_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul, Fin.val_zero, pow_zero, one_mul, Matrix.cons_val_zero, h1, h2]
    at hpt
  change elemPath q q + _ + _ = 0 at hpt
  rw [elemPath_apply_self] at hpt; norm_num at hpt

end Papers.arxiv_2107_09868
