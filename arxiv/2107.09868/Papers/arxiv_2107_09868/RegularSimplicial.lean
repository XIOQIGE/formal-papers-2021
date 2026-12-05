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

public import Papers.arxiv_2107_09868.Defs

import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Regular Weighted Face/Co-Face Maps and Simplicial-Like Identities

Section 3 introduction and Subsection 3.1 of Shiquan Ren, *"Simplicial-like Identities for The
Paths and The Regular Paths on Discrete Sets"*, `arXiv:2107.09868v1`, formalized under standard Lean
axioms.

## Main declarations

- Regularity & basis formulas: `isRegularPath_succAbove_iff`, `isRegularPath_insertNth_iff`,
  `regularWeightedFaceSucc_regElemPath_internal`, `regularProj_comp_simplicialDegeneracy_eq_zero`,
  `regularWeightedCoface_regElemPath`.
- Main Result II & witnesses: `regularWeightedFace_comp_regularWeightedFace`,
  `regularWeightedFaceSucc_comp_regularWeightedCoface_of_le_sub_two`,
  `regularWeightedFaceSucc_comp_regularWeightedCoface_eq`,
  `regularWeightedFaceSucc_comp_regularWeightedCoface_of_add_two_le`,
  `regularWeightedCoface_comp_regularWeightedCoface`, `counterexample_thm_3_1_1_not_scalar_id`.

## Source correspondence

- `main.tex` (`arXiv:2107.09868v1`): Definition 3.1, eq. (3.1), Definition 3.2, eq. (3.2),
  Theorem 3.1, and Remarks 4--5.

## Formalization notes

- In Theorem 3.1(ii) ($i = j$), $\langle f, g \rangle^{V \setminus \{v_{j-1}, v_j\}}$ depends
  on the regular basis path rather than being a path-independent scalar multiple of $\mathrm{id}$
  (`counterexample_thm_3_1_1_not_scalar_id`); formalized via `regularDiagInner`.
-/

@[expose] public section

namespace Papers.arxiv_2107_09868

open PathComplex

/-! ### Tuple index helpers and regularity of vertex deletion/insertion -/

private lemma succAbove_of_lt {N : ℕ} (i : Fin (N + 1)) {k : Fin N} (h : k.val < i.val) :
    i.succAbove k = k.castSucc := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]; split_ifs; omega

private lemma succAbove_of_ge {N : ℕ} (i : Fin (N + 1)) {k : Fin N} (h : i.val ≤ k.val) :
    i.succAbove k = k.succ := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]; split_ifs; · omega
  · rfl

private lemma insertNth_same {V : Type*} {n : ℕ} (j : Fin (n + 2)) (v : V) (p : Fin (n + 1) → V) :
    Fin.insertNth (α := fun _ ↦ V) j v p j = v := by simp

private lemma insertNth_succAbove {V : Type*} {n : ℕ} (j : Fin (n + 2)) (v : V)
    (p : Fin (n + 1) → V) (k : Fin (n + 1)) :
    Fin.insertNth (α := fun _ ↦ V) j v p (j.succAbove k) = p k := by simp

private lemma insertNth_of_lt {V : Type*} {n : ℕ} (j : Fin (n + 2)) {x : Fin (n + 2)}
    (h : x.val < j.val) (v : V) (p : Fin (n + 1) → V) :
    Fin.insertNth (α := fun _ ↦ V) j v p x = p ⟨x.val, by omega⟩ := by
  conv_lhs => rw [show x = j.succAbove ⟨x.val, by omega⟩ by
    rw [succAbove_of_lt j (by dsimp; omega)]; rfl]
  exact insertNth_succAbove j v p ⟨x.val, by omega⟩

private lemma insertNth_of_gt {V : Type*} {n : ℕ} (j : Fin (n + 2)) {x : Fin (n + 2)}
    (h : j.val < x.val) (v : V) (p : Fin (n + 1) → V) :
    Fin.insertNth (α := fun _ ↦ V) j v p x = p ⟨x.val - 1, by omega⟩ := by
  conv_lhs => rw [show x = j.succAbove ⟨x.val - 1, by omega⟩ by
    rw [succAbove_of_ge j (by dsimp; omega)]; ext; dsimp; omega]
  exact insertNth_succAbove j v p ⟨x.val - 1, by omega⟩

/-- Deleting the initial vertex $p_0$ of a regular $(m + 1)$-path preserves regularity. -/
theorem isRegularPath_succAbove_zero {V : Type*} {m : ℕ} {p : Fin (m + 2) → V}
    (hp : IsRegularPath p) : IsRegularPath (p ∘ (0 : Fin (m + 2)).succAbove) := by
  rw [isRegularPath_iff] at hp ⊢; intro k; simp only [Function.comp_apply, Fin.succAbove_zero]
  exact (Fin.ext rfl : k.castSucc.succ = k.succ.castSucc) ▸ hp k.succ

/-- Deleting the final vertex $p_{m+1}$ of a regular $(m + 1)$-path preserves regularity. -/
theorem isRegularPath_succAbove_last {V : Type*} {m : ℕ} {p : Fin (m + 2) → V}
    (hp : IsRegularPath p) : IsRegularPath (p ∘ (Fin.last (m + 1)).succAbove) := by
  rw [isRegularPath_iff] at hp ⊢; intro k; simp only [Function.comp_apply, Fin.succAbove_last]
  exact (Fin.ext rfl : k.succ.castSucc = k.castSucc.succ) ▸ hp k.castSucc

/-- Deleting an internal vertex $p_i$ ($1 \le i \le m$) from a regular $(m + 1)$-path yields a
regular $m$-path if and only if $p_{i-1} \ne p_{i+1}$. -/
theorem isRegularPath_succAbove_iff {V : Type*} {m : ℕ} {p : Fin (m + 2) → V}
    (hp : IsRegularPath p) (i : Fin (m + 2)) (h0 : 0 < i.val) (hm : i.val < m + 1) :
    IsRegularPath (p ∘ i.succAbove) ↔ p ⟨i.val - 1, by omega⟩ ≠ p ⟨i.val + 1, by omega⟩ := by
  rw [isRegularPath_iff] at hp ⊢; refine ⟨fun h ↦ ?_, fun hne k ↦ ?_⟩
  · have hk := h ⟨i.val - 1, by omega⟩
    rwa [Function.comp_apply, Function.comp_apply, succAbove_of_lt i (by dsimp; omega),
      succAbove_of_ge i (by dsimp; omega),
      show (⟨i.val - 1, by omega⟩ : Fin m).castSucc.castSucc = ⟨i.val - 1, by omega⟩ from
        Fin.ext rfl,
      show (⟨i.val - 1, by omega⟩ : Fin m).succ.succ = ⟨i.val + 1, by omega⟩ by
        ext; dsimp; omega] at hk
  · simp only [Function.comp_apply]
    rcases lt_trichotomy k.val (i.val - 1) with hlt | heq | hgt
    · rw [succAbove_of_lt i (by dsimp; omega), succAbove_of_lt i (by dsimp; omega)]
      exact hp ⟨k.val, by omega⟩
    · rw [succAbove_of_lt i (by dsimp; omega), succAbove_of_ge i (by dsimp; omega),
        show k.castSucc.castSucc = ⟨i.val - 1, by omega⟩ by ext; dsimp; omega,
        show k.succ.succ = ⟨i.val + 1, by omega⟩ by ext; dsimp; omega]
      exact hne
    · rw [succAbove_of_ge i (by dsimp; omega), succAbove_of_ge i (by dsimp; omega)]
      exact hp ⟨k.val + 1, by omega⟩

/-- Indicator characterization of internal vertex-deletion regularity: for $1 \le i \le m$,
`p ∘ i.succAbove` is regular if and only if $\epsilon(p_{i-1}, p_{i+1}) = 1$. -/
theorem isRegularPath_succAbove_iff_complementDelta {V : Type*} {m : ℕ} {p : Fin (m + 2) → V}
    (hp : IsRegularPath p) (i : Fin (m + 2)) (h0 : 0 < i.val) (hm : i.val < m + 1) :
    IsRegularPath (p ∘ i.succAbove) ↔
      complementDelta (p ⟨i.val - 1, by omega⟩) (p ⟨i.val + 1, by omega⟩) = 1 := by
  classical
  rw [isRegularPath_succAbove_iff hp i h0 hm, complementDelta_apply]
  split_ifs with heq <;> simp [heq]

/-- Inserting vertex $v$ at slot $j \in \mathrm{Fin}(n + 2)$ of a regular $n$-path $p$ produces a
regular $(n + 1)$-path if and only if $v \in \mathrm{allowedInsertFinset}\, p\, j$. -/
theorem isRegularPath_insertNth_iff {V : Type*} [Fintype V] {n : ℕ} {p : Fin (n + 1) → V}
    (hp : IsRegularPath p) (j : Fin (n + 2)) (v : V) :
    IsRegularPath (j.insertNth v p) ↔ v ∈ allowedInsertFinset p j := by
  rw [isRegularPath_iff] at hp ⊢; rw [mem_allowedInsertFinset_iff]
  refine ⟨fun h ↦ ⟨fun h0 ↦ ?_, fun hn ↦ ?_⟩, fun ⟨hprev, hnext⟩ k ↦ ?_⟩
  · have hk := h ⟨j.val - 1, by have := j.isLt; omega⟩
    rw [insertNth_of_lt j (by dsimp; omega), show (⟨j.val - 1, _⟩ : Fin (n + 1)).succ = j by
      ext; dsimp; omega, insertNth_same] at hk; exact hk.symm
  · have hk := h ⟨j.val, hn⟩
    rwa [show (⟨j.val, hn⟩ : Fin (n + 1)).castSucc = j from Fin.ext rfl, insertNth_same,
      insertNth_of_gt j (by dsimp; omega)] at hk
  · rcases lt_trichotomy (k.val + 1) j.val with hlt | heq | hgt
    · rw [insertNth_of_lt j (by dsimp; omega), insertNth_of_lt j (by dsimp; omega)]
      exact hp ⟨k.val, by omega⟩
    · rw [insertNth_of_lt j (by dsimp; omega), show k.succ = j by ext; dsimp; omega, insertNth_same,
        show (⟨k.castSucc.val, _⟩ : Fin (n + 1)) = ⟨j.val - 1, by omega⟩ by ext; dsimp; omega]
      exact (hprev (by omega)).symm
    · rcases eq_or_lt_of_le (by omega : j.val ≤ k.val) with heq' | hgt'
      · rw [show k.castSucc = j from Fin.ext heq'.symm, insertNth_same,
          insertNth_of_gt j (by dsimp; omega),
          show (⟨k.succ.val - 1, _⟩ : Fin (n + 1)) = ⟨j.val, by omega⟩ by ext; dsimp; omega]
        exact hnext (by omega)
      · rw [insertNth_of_gt j (by dsimp; omega), insertNth_of_gt j (by dsimp; omega),
          show (⟨k.castSucc.val - 1, _⟩ : Fin (n + 1)) = (⟨k.val - 1, by omega⟩ : Fin n).castSucc
            from Fin.ext rfl,
          show (⟨k.succ.val - 1, _⟩ : Fin (n + 1)) = (⟨k.val - 1, by omega⟩ : Fin n).succ by
            ext; dsimp; omega]
        exact hp ⟨k.val - 1, by omega⟩

/-- At $j = 0$, `allowedInsertFinset p 0` consists of all vertices $v \ne p_0$. -/
@[grind =] theorem mem_allowedInsertFinset_zero_iff {V : Type*} [Fintype V] {n : ℕ}
    (p : Fin (n + 1) → V) (v : V) : v ∈ allowedInsertFinset p 0 ↔ v ≠ p 0 := by
  rw [mem_allowedInsertFinset_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h (Nat.zero_lt_succ n), fun h ↦ ⟨fun h0 ↦ absurd h0 (lt_irrefl 0), fun _ ↦ h⟩⟩

/-- At an internal slot $1 \le j \le n$, `allowedInsertFinset p j` consists of all vertices
distinct from both $p_{j-1}$ and $p_j$. -/
theorem mem_allowedInsertFinset_internal_iff {V : Type*} [Fintype V] {n : ℕ}
    (p : Fin (n + 1) → V) (j : Fin (n + 2)) (h0 : 0 < j.val) (hn : j.val < n + 1) (v : V) :
    v ∈ allowedInsertFinset p j ↔ v ≠ p ⟨j.val - 1, by omega⟩ ∧ v ≠ p ⟨j.val, hn⟩ := by
  rw [mem_allowedInsertFinset_iff]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁ h0, h₂ hn⟩, fun ⟨h₁, h₂⟩ ↦ ⟨fun _ ↦ h₁, fun _ ↦ h₂⟩⟩

/-- At $j = n + 1$, `allowedInsertFinset p (Fin.last (n + 1))` consists of all $v \ne p_n$. -/
@[grind =] theorem mem_allowedInsertFinset_last_iff {V : Type*} [Fintype V] {n : ℕ}
    (p : Fin (n + 1) → V) (v : V) :
    v ∈ allowedInsertFinset p (Fin.last (n + 1)) ↔ v ≠ p (Fin.last n) := by
  rw [mem_allowedInsertFinset_iff]
  exact ⟨fun ⟨h, _⟩ ↦ by simpa [Fin.last] using h (Nat.zero_lt_succ n),
    fun h ↦ ⟨fun _ ↦ by simpa [Fin.last] using h, fun hn ↦ absurd hn (lt_irrefl _)⟩⟩

/-! ### Explicit basis formulas, degeneracy annihilation, and regular inner-product adjointness -/

private lemma weightedFace_zero_elemPath {V : Type*} [Fintype V] (f : V → ℝ) (i : Fin 1)
    (p : Fin 1 → V) : weightedFace f 0 i (elemPath p) = f (p 0) • emptyPath V := by
  let e : PathSpaceAt V (((0 : ℕ) : ℤ) - 1) := emptyPath V
  change weightedFace f 0 i (elemPath p) = f (p 0) • e
  rw [weightedFace_def, LinearMap.sum_apply]
  have h : ∀ v : V, (f v • partialCoord v 0 i) (elemPath p) =
      (f v * kroneckerDelta v (p 0)) • e := fun v ↦ by
    rw [LinearMap.smul_apply, partialCoord_zero_elemPath]
    exact smul_smul (f v) (kroneckerDelta v (p 0)) e
  simp_rw [h, ← Finset.sum_smul, sum_mul_kroneckerDelta]

private lemma weightedFaceSucc_elemPath {V : Type*} [Fintype V] (f : V → ℝ) (m : ℕ)
    (i : Fin (m + 2)) (p : Fin (m + 2) → V) :
    weightedFaceSucc f m i (elemPath p) =
      ((-1 : ℝ) ^ (i : ℕ) * f (p i)) • elemPath (p ∘ i.succAbove) := by
  rw [weightedFaceSucc_def, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, partialCoordSucc_elemPath, smul_smul, ← Finset.sum_smul]
  congr 1
  rw [show ∑ v : V, f v * ((-1 : ℝ) ^ (i : ℕ) * kroneckerDelta v (p i)) =
    (-1 : ℝ) ^ (i : ℕ) * ∑ v : V, f v * kroneckerDelta v (p i) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, sum_mul_kroneckerDelta]

private lemma weightedCoface_elemPath {V : Type*} [Fintype V] (f : V → ℝ) (n : ℕ)
    (j : Fin (n + 2)) (p : Fin (n + 1) → V) :
    weightedCoface f n j (elemPath p) =
      ∑ v : V, ((-1 : ℝ) ^ (j : ℕ) * f v) • elemPath (j.insertNth v p) := by
  rw [weightedCoface_def, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun v _ ↦ by
    rw [LinearMap.smul_apply, diffCoord_elemPath, smul_smul, mul_comm]

/-- In degree $0$, the regular $f$-weighted face map sends $[e_p]$ to $f(p_0) e_\emptyset$. -/
@[grind =] theorem regularWeightedFace_zero_regElemPath {V : Type*} [Fintype V]
    (f : V → ℝ) (i : Fin 1) (p : RegularElementaryPath V 0) :
    regularWeightedFace f 0 i (regElemPath p) = f (p.1 0) • emptyPath V := by
  rw [regularWeightedFace_def, LinearMap.comp_apply, LinearMap.comp_apply, regularLift_regElemPath,
    weightedFace_zero_elemPath]; rfl

/-- General quotient-projection evaluation of `regularWeightedFaceSucc` on a regular basis path. -/
theorem regularWeightedFaceSucc_regElemPath {V : Type*} [Fintype V] (f : V → ℝ) (m : ℕ)
    (i : Fin (m + 2)) (p : RegularElementaryPath V (m + 1)) :
    regularWeightedFaceSucc f m i (regElemPath p) =
      ((-1 : ℝ) ^ (i : ℕ) * f (p.1 i)) • regularProj V m (elemPath (p.1 ∘ i.succAbove)) := by
  rw [regularWeightedFaceSucc_def, LinearMap.comp_apply, LinearMap.comp_apply,
    regularLift_regElemPath, weightedFaceSucc_elemPath, map_smul]

/-- Explicit $i = 0$ formula for `regularWeightedFaceSucc`:
$\tilde{\partial}_0^f([e_p]) = f(p_0) [e_{p_1 \ldots p_{m+1}}]$. -/
@[simp, grind =] theorem regularWeightedFaceSucc_regElemPath_zero {V : Type*} [Fintype V]
    (f : V → ℝ) (m : ℕ) (p : RegularElementaryPath V (m + 1)) :
    regularWeightedFaceSucc f m 0 (regElemPath p) =
      f (p.1 0) • regElemPath ⟨p.1 ∘ (0 : Fin (m + 2)).succAbove,
        isRegularPath_succAbove_zero p.2⟩ := by
  rw [regularWeightedFaceSucc_regElemPath, Fin.val_zero, pow_zero, one_mul,
    regularProj_elemPath_of_isRegularPath (isRegularPath_succAbove_zero p.2)]

/-- Explicit internal-index formula ($1 \le i \le m$) for `regularWeightedFaceSucc`:
$\tilde{\partial}_i^f([e_p]) = (-1)^i \epsilon(p_{i-1}, p_{i+1}) f(p_i) [e_{p \setminus \{i\}}]$. -/
theorem regularWeightedFaceSucc_regElemPath_internal {V : Type*} [Fintype V] (f : V → ℝ)
    (m : ℕ) (p : RegularElementaryPath V (m + 1)) (i : Fin (m + 2))
    (h0 : 0 < i.val) (hm : i.val < m + 1) :
    regularWeightedFaceSucc f m i (regElemPath p) =
      ((-1 : ℝ) ^ (i : ℕ) *
        complementDelta (p.1 ⟨i.val - 1, by omega⟩) (p.1 ⟨i.val + 1, by omega⟩) *
        f (p.1 i)) • regularProj V m (elemPath (p.1 ∘ i.succAbove)) := by
  rw [regularWeightedFaceSucc_regElemPath]
  by_cases hne : p.1 ⟨i.val - 1, by omega⟩ = p.1 ⟨i.val + 1, by omega⟩
  · have hirreg : ¬ IsRegularPath (p.1 ∘ i.succAbove) := by
      rw [isRegularPath_succAbove_iff p.2 i h0 hm]; exact not_not.mpr hne
    rw [regularProj_elemPath_of_not_isRegularPath hirreg, smul_zero, smul_zero]
  · rw [complementDelta_of_ne hne, mul_one]

/-- Explicit $i = m + 1$ formula for `regularWeightedFaceSucc`:
$\tilde{\partial}_{m+1}^f([e_p]) = (-1)^{m+1} f(p_{m+1}) [e_{p_0 \ldots p_m}]$. -/
@[simp, grind =] theorem regularWeightedFaceSucc_regElemPath_last {V : Type*} [Fintype V]
    (f : V → ℝ) (m : ℕ) (p : RegularElementaryPath V (m + 1)) :
    regularWeightedFaceSucc f m (Fin.last (m + 1)) (regElemPath p) =
      ((-1 : ℝ) ^ (m + 1) * f (p.1 (Fin.last (m + 1)))) •
        regElemPath ⟨p.1 ∘ (Fin.last (m + 1)).succAbove, isRegularPath_succAbove_last p.2⟩ := by
  rw [regularWeightedFaceSucc_regElemPath, Fin.val_last,
    regularProj_elemPath_of_isRegularPath (isRegularPath_succAbove_last p.2)]

/-- Every simplicial degeneracy map $s_i \colon \Lambda_n(V) \to \Lambda_{n+1}(V)$ projects to
zero in the regular quotient $\mathcal{R}_{n+1}(V)$. -/
theorem regularProj_comp_simplicialDegeneracy_eq_zero (V : Type*) (n : ℕ) (i : Fin (n + 1)) :
    (regularProj V (n + 1)).comp (simplicialDegeneracy V n i) = 0 :=
  regularProj_comp_simplicialDegeneracy V n i

/-- Explicit basis formula for the $j$-th $f$-weighted regular co-face map on a regular $n$-path:
$\tilde{d}_j^f([e_p]) = \sum_{v \in \mathrm{allowedInsertFinset}(p, j)} (-1)^j f(v)
[e_{\mathrm{insertNth}\, j\, v\, p}]$. -/
theorem regularWeightedCoface_regElemPath {V : Type*} [Fintype V] (f : V → ℝ) (n : ℕ)
    (j : Fin (n + 2)) (p : RegularElementaryPath V n) :
    regularWeightedCoface f n j (regElemPath p) =
      ∑ v ∈ allowedInsertFinset p.1 j,
        ((-1 : ℝ) ^ (j : ℕ) * f v) • regularProj V (n + 1) (elemPath (j.insertNth v p.1)) := by
  rw [regularWeightedCoface_def, LinearMap.comp_apply, LinearMap.comp_apply,
    regularLift_regElemPath, weightedCoface_elemPath, map_sum]
  simp_rw [map_smul]
  refine (Finset.sum_subset (Finset.subset_univ (allowedInsertFinset p.1 j)) fun v _ hv ↦ ?_).symm
  rw [regularProj_elemPath_of_not_isRegularPath (by rwa [isRegularPath_insertNth_iff p.2]),
    smul_zero]

/-- Subtype `regElemPath` form of the explicit basis formula for `regularWeightedCoface`. -/
theorem regularWeightedCoface_regElemPath_subtype {V : Type*} [Fintype V] (f : V → ℝ) (n : ℕ)
    (j : Fin (n + 2)) (p : RegularElementaryPath V n) :
    regularWeightedCoface f n j (regElemPath p) =
      ∑ v : {v : V // v ∈ allowedInsertFinset p.1 j},
        ((-1 : ℝ) ^ (j : ℕ) * f v.1) •
          regElemPath ⟨j.insertNth v.1 p.1, (isRegularPath_insertNth_iff p.2 j v.1).mpr v.2⟩ := by
  rw [regularWeightedCoface_regElemPath, ← Finset.sum_attach, Finset.attach_eq_univ]
  exact Finset.sum_congr rfl fun v _ ↦ by
    rw [regularProj_elemPath_of_isRegularPath ((isRegularPath_insertNth_iff p.2 j v.1).mpr v.2)]

private lemma pathInner_weightedCoface_weightedFaceSucc {V : Type*} [Fintype V] (f : V → ℝ)
    (n : ℕ) (j : Fin (n + 2)) (ξ : PathSpace V n) (η : PathSpace V (n + 1)) :
    pathInner V (n + 1) (weightedCoface f n j ξ) η =
      pathInner V n ξ (weightedFaceSucc f n j η) := by
  have hmap : (pathInner V (n + 1)).comp (weightedCoface f n j) =
      LinearMap.compl₂ (pathInner V n) (weightedFaceSucc f n j) := by
    refine pathSpace_linearMap_ext fun p ↦ pathSpace_linearMap_ext fun q ↦ ?_
    classical
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.compl₂_apply,
      weightedCoface_elemPath, weightedFaceSucc_elemPath, map_sum, LinearMap.sum_apply,
      map_smul, LinearMap.smul_apply, smul_eq_mul, pathInner_elemPath]
    have hiff : ∀ v : V, j.insertNth v p = q ↔ v = q j ∧ p = q ∘ j.succAbove := fun v ↦
      ⟨fun h ↦ ⟨by rw [← h, insertNth_same],
          funext fun k ↦ by rw [← h]; exact (insertNth_succAbove j v p k).symm⟩,
        fun ⟨hv, hp⟩ ↦ by
          rw [hv, hp]; ext x; rcases eq_or_ne x j with rfl | hne
          · exact insertNth_same x (q x) (q ∘ x.succAbove)
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
            exact insertNth_succAbove j (q j) (q ∘ j.succAbove) k⟩
    by_cases hp : p = q ∘ j.succAbove
    · rw [Finset.sum_eq_single (q j)]
      · have hqj : j.insertNth (q j) p = q := (hiff (q j)).mpr ⟨rfl, hp⟩
        simp only [hqj, ↓reduceIte]; simp only [hp, ↓reduceIte]
      · intro v _ hv; split_ifs with h₁
        · exact False.elim (hv ((hiff v).mp h₁).1)
        · ring
      · exact fun habs ↦ False.elim (habs (Finset.mem_univ _))
    · simp only [hp, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      split_ifs with h₁
      · exact False.elim (hp ((hiff v).mp h₁).2)
      · ring
  exact DFunLike.congr_fun (DFunLike.congr_fun hmap ξ) η

private lemma pathInner_regularLift_regularProj_left {V : Type*} {k : ℕ} (ζ : PathSpace V k)
    {w : PathSpace V k} (hw : w ∈ regularSubmodule V k) :
    pathInner V k (regularLift V k (regularProj V k ζ)) w = pathInner V k ζ w := by
  have h0 := pathInner_eq_zero_of_mem_irregular_of_mem_regular
    (sub_regularLift_regularProj_mem_irregularSubmodule ζ) hw
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h0; exact h0.symm

/-- Adjointness of `regularWeightedCoface` and `regularWeightedFaceSucc` under `regularPathInner`:
$\langle \tilde{d}_j^f(x), y \rangle_{\mathcal{R}} =
\langle x, \tilde{\partial}_j^f(y) \rangle_{\mathcal{R}}$. -/
theorem regularPathInner_regularWeightedCoface {V : Type*} [Fintype V] (f : V → ℝ) (n : ℕ)
    (j : Fin (n + 2)) (x : RegularPathSpace V n) (y : RegularPathSpace V (n + 1)) :
    regularPathInner V (n + 1) (regularWeightedCoface f n j x) y =
      regularPathInner V n x (regularWeightedFaceSucc f n j y) := by
  rw [regularPathInner_def, regularPathInner_def, regularWeightedCoface_def,
    regularWeightedFaceSucc_def, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.comp_apply,
    pathInner_regularLift_regularProj_left _ (regularLift_mem_regularSubmodule y),
    pathInner_weightedCoface_weightedFaceSucc, pathInner_symm (regularLift V n x),
    ← pathInner_regularLift_regularProj_left _ (regularLift_mem_regularSubmodule x), pathInner_symm]

/-! ### Simplicial-like identities for regular paths (Main Result II) -/

private lemma insertNth_castSucc_comm_of_le {V : Type*} {n : ℕ} {i j : Fin (n + 2)}
    (hij : i.val ≤ j.val) (u v : V) (p : Fin (n + 1) → V) :
    Fin.insertNth (α := fun _ ↦ V) i.castSucc u (Fin.insertNth (α := fun _ ↦ V) j v p) =
      Fin.insertNth (α := fun _ ↦ V) j.succ v (Fin.insertNth (α := fun _ ↦ V) i u p) := by
  ext x; rcases lt_trichotomy x.val i.val with h₁ | h₂ | h₃
  · rw [insertNth_of_lt i.castSucc (by dsimp; omega), insertNth_of_lt j (by dsimp; omega),
      insertNth_of_lt j.succ (by dsimp; omega), insertNth_of_lt i (by dsimp; omega)]
  · rw [show x = i.castSucc from Fin.ext h₂, insertNth_same,
      insertNth_of_lt j.succ (by dsimp; omega)]
    exact (insertNth_same i u p).symm
  · rcases lt_trichotomy x.val (j.val + 1) with h₄ | h₅ | h₆
    · rw [insertNth_of_gt i.castSucc (by dsimp; omega), insertNth_of_lt j (by dsimp; omega),
        insertNth_of_lt j.succ (by dsimp; omega), insertNth_of_gt i (by dsimp; omega)]
    · rw [show x = j.succ from Fin.ext h₅, insertNth_same,
        insertNth_of_gt i.castSucc (by dsimp; omega),
        show (⟨j.succ.val - 1, _⟩ : Fin (n + 2)) = j by ext; simp, insertNth_same]
    · rw [insertNth_of_gt i.castSucc (by dsimp; omega), insertNth_of_gt j (by dsimp; omega),
        insertNth_of_gt j.succ (by dsimp; omega), insertNth_of_gt i (by dsimp; omega)]

private lemma allowedInsertFinset_insertNth_castSucc_of_lt {V : Type*} [Fintype V] {n : ℕ}
    (p : Fin (n + 1) → V) {i j : Fin (n + 2)} (hij : i.val + 1 ≤ j.val) (v : V) :
    allowedInsertFinset (j.insertNth v p) i.castSucc = allowedInsertFinset p i := by
  ext u; simp only [mem_allowedInsertFinset_iff, Fin.val_castSucc]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun h0 ↦ ?_, fun _ ↦ ?_⟩, fun ⟨h₁, h₂⟩ ↦ ⟨fun h0 ↦ ?_, fun _ ↦ ?_⟩⟩
  · have hu := h₁ h0; rwa [insertNth_of_lt j (by dsimp; omega)] at hu
  · have hu := h₂ (by omega); rwa [insertNth_of_lt j (by dsimp; omega)] at hu
  · rw [insertNth_of_lt j (by dsimp; omega)]; exact h₁ h0
  · rw [insertNth_of_lt j (by dsimp; omega)]; exact h₂ (by omega)

private lemma allowedInsertFinset_insertNth_succ_of_lt {V : Type*} [Fintype V] {n : ℕ}
    (p : Fin (n + 1) → V) {i j : Fin (n + 2)} (hij : i.val + 1 ≤ j.val) (u : V) :
    allowedInsertFinset (i.insertNth u p) j.succ = allowedInsertFinset p j := by
  ext v; simp only [mem_allowedInsertFinset_iff, Fin.val_succ]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩, fun ⟨h₁, h₂⟩ ↦ ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩⟩
  · have hv := h₁ (by omega); rwa [insertNth_of_gt i (by dsimp; omega)] at hv
  · have hv := h₂ (by omega); rwa [insertNth_of_gt i (by dsimp; omega)] at hv
  · rw [insertNth_of_gt i (by dsimp; omega)]; exact h₁ (by omega)
  · rw [insertNth_of_gt i (by dsimp; omega)]; exact h₂ (by omega)

/-- Third simplicial-like identity for regular weighted co-face maps:
$\tilde{d}_i^f \circ \tilde{d}_j^g = - \tilde{d}_{j+1}^g \circ \tilde{d}_i^f$ for $i + 1 \le j$. -/
theorem regularWeightedCoface_comp_regularWeightedCoface {V : Type*} [Fintype V]
    (f g : V → ℝ) (n : ℕ) {i j : Fin (n + 2)} (hij : i.val + 1 ≤ j.val) :
    (regularWeightedCoface f (n + 1) i.castSucc).comp (regularWeightedCoface g n j) =
      - ((regularWeightedCoface g (n + 1) j.succ).comp (regularWeightedCoface f n i)) := by
  refine regularPathSpace_linearMap_ext fun p ↦ ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.neg_apply,
    regularWeightedCoface_regElemPath, map_sum, map_smul]
  have hL : ∀ v ∈ allowedInsertFinset p.1 j,
      ((-1 : ℝ) ^ (j : ℕ) * g v) • regularWeightedCoface f (n + 1) i.castSucc
          (regularProj V (n + 1) (elemPath (j.insertNth v p.1))) =
        ∑ u ∈ allowedInsertFinset p.1 i, ((-1 : ℝ) ^ (i.val + j.val) * f u * g v) •
          regularProj V (n + 2) (elemPath (i.castSucc.insertNth u (j.insertNth v p.1))) := by
    intro v hv
    rw [regularProj_elemPath_of_isRegularPath ((isRegularPath_insertNth_iff p.2 j v).mpr hv),
      regularWeightedCoface_regElemPath, allowedInsertFinset_insertNth_castSucc_of_lt p.1 hij,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [Fin.val_castSucc, smul_smul, pow_add]; ring_nf
  have hR : ∀ u ∈ allowedInsertFinset p.1 i,
      ((-1 : ℝ) ^ (i : ℕ) * f u) • regularWeightedCoface g (n + 1) j.succ
          (regularProj V (n + 1) (elemPath (i.insertNth u p.1))) =
        ∑ v ∈ allowedInsertFinset p.1 j, (- ((-1 : ℝ) ^ (i.val + j.val) * f u * g v)) •
          regularProj V (n + 2) (elemPath (i.castSucc.insertNth u (j.insertNth v p.1))) := by
    intro u hu
    rw [regularProj_elemPath_of_isRegularPath ((isRegularPath_insertNth_iff p.2 i u).mpr hu),
      regularWeightedCoface_regElemPath, allowedInsertFinset_insertNth_succ_of_lt p.1 hij,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by
      rw [Fin.val_succ, ← insertNth_castSucc_comm_of_le (by omega) u v p.1, smul_smul, pow_add,
        pow_succ]; ring_nf
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, ← Finset.sum_neg_distrib, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [neg_smul, neg_neg]

/-- First simplicial-like identity for regular weighted face maps in positive target degrees:
$\tilde{\partial}_i^f \circ \tilde{\partial}_j^g =
- \tilde{\partial}_{j-1}^g \circ \tilde{\partial}_i^f$ whenever $i + 2 \le j$. -/
theorem regularWeightedFaceSucc_comp_regularWeightedFaceSucc {V : Type*} [Fintype V]
    (f g : V → ℝ) (m : ℕ) {i j : Fin (m + 3)} (hij : i.val + 2 ≤ j.val) :
    (regularWeightedFaceSucc f m ⟨i.val, by omega⟩).comp
        (regularWeightedFaceSucc g (m + 1) j) =
      - ((regularWeightedFaceSucc g m ⟨j.val - 1, by omega⟩).comp
        (regularWeightedFaceSucc f (m + 1) i)) := by
  let a : Fin (m + 2) := ⟨i.val, by omega⟩
  let b : Fin (m + 2) := ⟨j.val - 1, by omega⟩
  have hab : a.val + 1 ≤ b.val := by dsimp [a, b]; omega
  have ha : a.castSucc = i := Fin.ext rfl
  have hb : b.succ = j := by ext; dsimp [b]; omega
  suffices h : ∀ (x : RegularPathSpace V (m + 2)) (y : RegularPathSpace V m),
      regularPathInner V m
        (regularWeightedFaceSucc f m a (regularWeightedFaceSucc g (m + 1) j x) +
          regularWeightedFaceSucc g m b (regularWeightedFaceSucc f (m + 1) i x)) y = 0 by
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.neg_apply]
    exact eq_neg_iff_add_eq_zero.mpr ((regularPathInner_self_eq_zero_iff _).mp (h x _))
  intro x y
  have hcoface := DFunLike.congr_fun
    (regularWeightedCoface_comp_regularWeightedCoface (i := a) (j := b) f g m hab) y
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.neg_apply, ha, hb] at hcoface
  rw [map_add, LinearMap.add_apply,
    regularPathInner_symm _ y, ← regularPathInner_regularWeightedCoface,
    ← regularPathInner_regularWeightedCoface,
    regularPathInner_symm _ y, ← regularPathInner_regularWeightedCoface,
    ← regularPathInner_regularWeightedCoface, hcoface, map_neg, LinearMap.neg_apply, add_neg_cancel]

/-- First simplicial-like identity for regular weighted face maps into `RegularPathSpaceAt`:
$\tilde{\partial}_i^f \circ \tilde{\partial}_j^g =
- \tilde{\partial}_{j-1}^g \circ \tilde{\partial}_i^f$ for all $m \ge 0$ and $i + 2 \le j$. -/
theorem regularWeightedFace_comp_regularWeightedFace {V : Type*} [Fintype V]
    (f g : V → ℝ) (m : ℕ) {i j : Fin (m + 2)} (hij : i.val + 2 ≤ j.val) :
    (regularWeightedFace f m ⟨i.val, by omega⟩).comp (regularWeightedFaceSucc g m j) =
      - ((regularWeightedFace g m ⟨j.val - 1, by omega⟩).comp (regularWeightedFaceSucc f m i)) := by
  rcases m with _ | k
  · omega
  · rw [regularWeightedFace_succ_eq, regularWeightedFace_succ_eq, LinearMap.comp_assoc,
      LinearMap.comp_assoc, regularWeightedFaceSucc_comp_regularWeightedFaceSucc f g k hij,
      LinearMap.comp_neg]

private lemma insertNth_comp_succAbove_of_le_sub_two {V : Type*} {m : ℕ}
    {i j : Fin (m + 3)} (hij : i.val + 2 ≤ j.val) (v : V) (p : Fin (m + 2) → V) :
    j.insertNth v p ∘ i.succAbove =
      (⟨j.val - 1, by omega⟩ : Fin (m + 2)).insertNth v
        (p ∘ (⟨i.val, by omega⟩ : Fin (m + 2)).succAbove) := by
  let j' : Fin (m + 2) := ⟨j.val - 1, by omega⟩
  let i' : Fin (m + 2) := ⟨i.val, by omega⟩
  ext t; simp only [Function.comp_apply]
  rcases lt_trichotomy t.val (j.val - 1) with hlt | heq | hgt
  · rw [insertNth_of_lt j' hlt, Function.comp_apply]
    by_cases hti : t.val < i.val
    · rw [succAbove_of_lt i hti, insertNth_of_lt j (by dsimp; omega),
        succAbove_of_lt i' (by dsimp [i']; omega)]; rfl
    · rw [succAbove_of_ge i (by omega), insertNth_of_lt j (by dsimp; omega),
        succAbove_of_ge i' (by dsimp [i']; omega)]; rfl
  · rw [show t = j' from Fin.ext heq, succAbove_of_ge i (by dsimp [j']; omega),
      show j'.succ = j by ext; dsimp [j']; omega, insertNth_same, insertNth_same]
  · rw [succAbove_of_ge i (by omega), insertNth_of_gt j (by dsimp; omega),
      insertNth_of_gt j' (by dsimp [j']; omega), Function.comp_apply,
      succAbove_of_ge i' (by dsimp [i']; omega)]
    congr 1; ext; dsimp; omega

private lemma allowedInsertFinset_succAbove_of_le_sub_two {V : Type*} [Fintype V] {m : ℕ}
    (p : Fin (m + 2) → V) {i j : Fin (m + 3)} (hij : i.val + 2 ≤ j.val) :
    allowedInsertFinset (p ∘ (⟨i.val, by omega⟩ : Fin (m + 2)).succAbove)
        ⟨j.val - 1, by omega⟩ = allowedInsertFinset p j := by
  let i' : Fin (m + 2) := ⟨i.val, by omega⟩
  ext v; simp only [mem_allowedInsertFinset_iff, Function.comp_apply]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩, fun ⟨h₁, h₂⟩ ↦ ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩⟩
  · have hv := h₁ (by omega)
    rw [succAbove_of_ge i' (by dsimp [i']; omega)] at hv; convert hv using 2; ext; dsimp; omega
  · have hv := h₂ (by omega)
    rw [succAbove_of_ge i' (by dsimp [i']; omega)] at hv; convert hv using 2; ext; dsimp; omega
  · rw [succAbove_of_ge i' (by dsimp [i']; omega)]; convert h₁ (by omega) using 2; ext; dsimp; omega
  · rw [succAbove_of_ge i' (by dsimp [i']; omega)]; convert h₂ (by omega) using 2; ext; dsimp; omega

/-- Second simplicial-like identity (`i + 2 ≤ j` branch, positive degree $n = m + 1$):
$\tilde{\partial}_i^f \circ \tilde{d}_j^g = - \tilde{d}_{j-1}^g \circ \tilde{\partial}_i^f$. -/
theorem regularWeightedFaceSucc_comp_regularWeightedCoface_succ_of_le_sub_two {V : Type*}
    [Fintype V] (f g : V → ℝ) (m : ℕ) {i j : Fin (m + 3)} (hij : i.val + 2 ≤ j.val) :
    (regularWeightedFaceSucc f (m + 1) i).comp (regularWeightedCoface g (m + 1) j) =
      - ((regularWeightedCoface g m ⟨j.val - 1, by omega⟩).comp
        (regularWeightedFaceSucc f m ⟨i.val, by omega⟩)) := by
  refine regularPathSpace_linearMap_ext fun p ↦ ?_
  let j' : Fin (m + 2) := ⟨j.val - 1, by omega⟩
  let i' : Fin (m + 2) := ⟨i.val, by omega⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.neg_apply,
    regularWeightedCoface_regElemPath, map_sum, map_smul, regularWeightedFaceSucc_regElemPath]
  by_cases hq : IsRegularPath (p.1 ∘ i'.succAbove)
  · rw [regularProj_elemPath_of_isRegularPath hq, regularWeightedCoface_regElemPath,
      allowedInsertFinset_succAbove_of_le_sub_two p.1 hij, Finset.smul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [regularProj_elemPath_of_isRegularPath ((isRegularPath_insertNth_iff p.2 j v).mpr hv),
      regularWeightedFaceSucc_regElemPath]; dsimp only
    rw [insertNth_of_lt j (by omega), insertNth_comp_succAbove_of_le_sub_two hij v p.1,
      smul_smul, smul_smul, ← neg_smul]; congr 1
    have hpow : (-1 : ℝ) ^ j.val = - ((-1 : ℝ) ^ (j.val - 1)) := by
      conv_lhs => rw [show j.val = (j.val - 1) + 1 by omega, pow_succ]
      ring
    change (-1 : ℝ) ^ j.val * g v * ((-1 : ℝ) ^ i.val * f (p.1 i')) =
      -((-1 : ℝ) ^ i.val * f (p.1 i') * ((-1 : ℝ) ^ (j.val - 1) * g v))
    rw [hpow]; ring
  · rw [regularProj_elemPath_of_not_isRegularPath hq, map_zero, smul_zero, neg_zero]
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    rw [regularProj_elemPath_of_isRegularPath ((isRegularPath_insertNth_iff p.2 j v).mpr hv),
      regularWeightedFaceSucc_regElemPath]
    dsimp only
    rw [insertNth_comp_succAbove_of_le_sub_two hij v p.1]
    have hirreg : ¬ IsRegularPath (j'.insertNth v (p.1 ∘ i'.succAbove)) := fun hreg ↦ hq fun k ↦ by
      by_cases hki : k.val < i.val
      · have hs := hreg ⟨k.val, by omega⟩
        rwa [insertNth_of_lt j' (by dsimp [j']; omega),
          insertNth_of_lt j' (by dsimp [j']; omega)] at hs
      · rw [Function.comp_apply, Function.comp_apply, succAbove_of_ge i' (by dsimp [i']; omega),
          succAbove_of_ge i' (by dsimp [i']; omega)]
        exact p.2 ⟨k.val + 1, by omega⟩
    rw [regularProj_elemPath_of_not_isRegularPath hirreg, smul_zero, smul_zero]

/-- Second simplicial-like identity (`i + 2 ≤ j` branch, all $n \ge 0$):
$\tilde{\partial}_i^f \circ \tilde{d}_j^g = - \tilde{d}_{j-1}^g \circ \tilde{\partial}_i^f$. -/
theorem regularWeightedFaceSucc_comp_regularWeightedCoface_of_le_sub_two {V : Type*}
    [Fintype V] (f g : V → ℝ) (n : ℕ) {i j : Fin (n + 2)} (hij : i.val + 2 ≤ j.val) :
    (regularWeightedFaceSucc f n i).comp (regularWeightedCoface g n j) =
      - ((regularWeightedCofacePrev g n ⟨j.val - 1, by omega⟩).comp
        (regularWeightedFace f n ⟨i.val, by omega⟩)) := by
  rcases n with _ | m
  · omega
  · refine LinearMap.ext fun x ↦ ?_
    rw [regularWeightedCofacePrev_succ, regularWeightedFace_succ_eq]
    simpa only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearMap.neg_apply,
      regularPathSpaceAtSuccSubOne_symm_self] using DFunLike.congr_fun
      (regularWeightedFaceSucc_comp_regularWeightedCoface_succ_of_le_sub_two f g m hij) x

/-- Basis evaluation of the $i = j$ face/co-face composition on a regular $n$-path:
$\tilde{\partial}_j^f(\tilde{d}_j^g([e_p])) =
\langle f, g \rangle^{\mathrm{allowedInsertFinset}(p, j)} [e_p]$. -/
@[simp, grind =] theorem regularWeightedFaceSucc_regularWeightedCoface_regElemPath {V : Type*}
    [Fintype V] (f g : V → ℝ) (n : ℕ) (j : Fin (n + 2)) (p : RegularElementaryPath V n) :
    regularWeightedFaceSucc f n j (regularWeightedCoface g n j (regElemPath p)) =
      vertexInnerOn (allowedInsertFinset p.1 j) f g • regElemPath p := by
  rw [regularWeightedCoface_regElemPath, map_sum, vertexInnerOn_def, Finset.sum_smul]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [map_smul,
    regularProj_elemPath_of_isRegularPath ((isRegularPath_insertNth_iff p.2 j v).mpr hv),
    regularWeightedFaceSucc_regElemPath]
  dsimp only
  have hcomp : (j.insertNth v p.1) ∘ j.succAbove = p.1 := funext (insertNth_succAbove j v p.1)
  rw [insertNth_same j v p.1, hcomp, regularProj_elemPath_of_isRegularPath p.2, smul_smul]
  congr 1
  have hsq : (-1 : ℝ) ^ (j : ℕ) * (-1 : ℝ) ^ (j : ℕ) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc ((-1 : ℝ) ^ (j : ℕ) * g v) * ((-1 : ℝ) ^ (j : ℕ) * f v)
      = ((-1 : ℝ) ^ (j : ℕ) * (-1 : ℝ) ^ (j : ℕ)) * (f v * g v) := by ring
    _ = f v * g v := by rw [hsq, one_mul]

/-- Second simplicial-like identity (`i = j` branch, all $n \ge 0$):
$\tilde{\partial}_j^f \circ \tilde{d}_j^g = \mathrm{regularDiagInner}\, f\, g\, n\, j$. -/
@[simp, grind =] theorem regularWeightedFaceSucc_comp_regularWeightedCoface_eq {V : Type*}
    [Fintype V] (f g : V → ℝ) (n : ℕ) (j : Fin (n + 2)) :
    (regularWeightedFaceSucc f n j).comp (regularWeightedCoface g n j) =
      regularDiagInner f g n j :=
  regularPathSpace_linearMap_ext fun p ↦ by
    rw [LinearMap.comp_apply, regularWeightedFaceSucc_regularWeightedCoface_regElemPath,
      regularDiagInner_regElemPath]

/-- Counterexample on `Fin 3` ($n = 0$, $j = 0$, $f = g = \chi_0$): the diagonal operator
$\tilde{\partial}_0^{\chi_0} \circ \tilde{d}_0^{\chi_0}$ on $\mathcal{R}_0(\mathrm{Fin}\, 3)$
annihilates $[e_0]$ while fixing $[e_1]$, and is not a scalar multiple of `LinearMap.id`. -/
theorem counterexample_thm_3_1_1_not_scalar_id :
    ¬ ∃ c : ℝ,
      (regularWeightedFaceSucc (vertexIndicator (0 : Fin 3)) 0 0).comp
        (regularWeightedCoface (vertexIndicator (0 : Fin 3)) 0 0) = c • LinearMap.id := by
  rintro ⟨c, hc⟩
  let p₀ : RegularElementaryPath (Fin 3) 0 := ⟨![0], isRegularPath_zero _⟩
  let p₁ : RegularElementaryPath (Fin 3) 0 := ⟨![1], isRegularPath_zero _⟩
  have h0 := DFunLike.congr_fun hc (regElemPath p₀)
  have h1 := DFunLike.congr_fun hc (regElemPath p₁)
  rw [regularWeightedFaceSucc_comp_regularWeightedCoface_eq, regularDiagInner_regElemPath,
    LinearMap.smul_apply, LinearMap.id_apply] at h0 h1
  have hinner0 : vertexInnerOn (allowedInsertFinset p₀.1 0)
      (vertexIndicator (0 : Fin 3)) (vertexIndicator (0 : Fin 3)) = 0 := by
    rw [vertexInnerOn_def]; refine Finset.sum_eq_zero fun v hv ↦ ?_
    rw [mem_allowedInsertFinset_zero_iff] at hv; change v ≠ 0 at hv
    rw [vertexIndicator_apply, kroneckerDelta_of_ne hv.symm, zero_mul]
  have hinner1 : vertexInnerOn (allowedInsertFinset p₁.1 0)
      (vertexIndicator (0 : Fin 3)) (vertexIndicator (0 : Fin 3)) = 1 := by
    rw [vertexInnerOn_def, Finset.sum_eq_single (0 : Fin 3)]
    · rw [vertexIndicator_apply, kroneckerDelta_self, mul_one]
    · intro v _ hv0; rw [vertexIndicator_apply, kroneckerDelta_of_ne hv0.symm, zero_mul]
    · exact fun habs ↦ False.elim (habs ((mem_allowedInsertFinset_zero_iff ![1] 0).mpr (by decide)))
  rw [hinner0, zero_smul] at h0
  have hc0 : c = 0 := (smul_eq_zero.mp h0.symm).resolve_right (regElemPath_ne_zero p₀)
  rw [hinner1, one_smul, hc0, zero_smul] at h1
  exact regElemPath_ne_zero p₁ h1

/-- Second simplicial-like identity (`j + 2 ≤ i` branch, positive degree $n = m + 1$):
$\tilde{\partial}_i^f \circ \tilde{d}_j^g = - \tilde{d}_j^g \circ \tilde{\partial}_{i-1}^f$. -/
theorem regularWeightedFaceSucc_comp_regularWeightedCoface_succ_of_add_two_le {V : Type*}
    [Fintype V] (f g : V → ℝ) (m : ℕ) {i j : Fin (m + 3)} (hij : j.val + 2 ≤ i.val) :
    (regularWeightedFaceSucc f (m + 1) i).comp (regularWeightedCoface g (m + 1) j) =
      - ((regularWeightedCoface g m ⟨j.val, by omega⟩).comp
        (regularWeightedFaceSucc f m ⟨i.val - 1, by omega⟩)) := by
  suffices h : ∀ (x y : RegularPathSpace V (m + 1)),
      regularPathInner V (m + 1)
        (regularWeightedFaceSucc f (m + 1) i (regularWeightedCoface g (m + 1) j x) +
          regularWeightedCoface g m ⟨j.val, by omega⟩
            (regularWeightedFaceSucc f m ⟨i.val - 1, by omega⟩ x)) y = 0 by
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.neg_apply]
    exact eq_neg_iff_add_eq_zero.mpr ((regularPathInner_self_eq_zero_iff _).mp (h x _))
  intro x y
  have hadj := DFunLike.congr_fun
    (regularWeightedFaceSucc_comp_regularWeightedCoface_succ_of_le_sub_two
      (i := j) (j := i) g f m hij) y
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.neg_apply] at hadj
  rw [map_add, LinearMap.add_apply,
    regularPathInner_symm _ y, ← regularPathInner_regularWeightedCoface,
    regularPathInner_symm (regularWeightedCoface f (m + 1) i y),
    regularPathInner_regularWeightedCoface, hadj, map_neg,
    regularPathInner_regularWeightedCoface,
    regularPathInner_symm (regularWeightedFaceSucc f m ⟨i.val - 1, by omega⟩ x),
    ← regularPathInner_regularWeightedCoface, regularPathInner_symm _ x, neg_add_cancel]

/-- Second simplicial-like identity (`j + 2 ≤ i` branch, all $n \ge 0$):
$\tilde{\partial}_i^f \circ \tilde{d}_j^g = - \tilde{d}_j^g \circ \tilde{\partial}_{i-1}^f$. -/
theorem regularWeightedFaceSucc_comp_regularWeightedCoface_of_add_two_le {V : Type*}
    [Fintype V] (f g : V → ℝ) (n : ℕ) {i j : Fin (n + 2)} (hij : j.val + 2 ≤ i.val) :
    (regularWeightedFaceSucc f n i).comp (regularWeightedCoface g n j) =
      - ((regularWeightedCofacePrev g n ⟨j.val, by omega⟩).comp
        (regularWeightedFace f n ⟨i.val - 1, by omega⟩)) := by
  rcases n with _ | m
  · omega
  · refine LinearMap.ext fun x ↦ ?_
    rw [regularWeightedCofacePrev_succ, regularWeightedFace_succ_eq]
    simpa only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearMap.neg_apply,
      regularPathSpaceAtSuccSubOne_symm_self] using DFunLike.congr_fun
      (regularWeightedFaceSucc_comp_regularWeightedCoface_succ_of_add_two_le f g m hij) x

/-! ### Adjacent-index counterexamples on `Fin 3` -/

private lemma regularWeightedCoface_indicator_of_notMem {V : Type*} [Fintype V] (v₀ : V) (n : ℕ)
    (j : Fin (n + 2)) (p : RegularElementaryPath V n) (hv₀ : v₀ ∉ allowedInsertFinset p.1 j) :
    regularWeightedCoface (vertexIndicator v₀) n j (regElemPath p) = 0 := by
  rw [regularWeightedCoface_regElemPath]
  refine Finset.sum_eq_zero fun v hv ↦ ?_
  have hne : v₀ ≠ v := fun h ↦ hv₀ (h ▸ hv)
  rw [vertexIndicator_apply, kroneckerDelta_of_ne hne, mul_zero, zero_smul]

private lemma regularWeightedCoface_indicator_of_mem {V : Type*} [Fintype V] (v₀ : V) (n : ℕ)
    (j : Fin (n + 2)) (p : RegularElementaryPath V n) (hv₀ : v₀ ∈ allowedInsertFinset p.1 j) :
    regularWeightedCoface (vertexIndicator v₀) n j (regElemPath p) =
      (-1 : ℝ) ^ (j : ℕ) •
        regElemPath ⟨j.insertNth v₀ p.1, (isRegularPath_insertNth_iff p.2 j v₀).mpr hv₀⟩ := by
  rw [regularWeightedCoface_regElemPath, Finset.sum_eq_single v₀]
  · rw [vertexIndicator_apply, kroneckerDelta_self, mul_one,
      regularProj_elemPath_of_isRegularPath ((isRegularPath_insertNth_iff p.2 j v₀).mpr hv₀)]
  · intro v _ hne; rw [vertexIndicator_apply, kroneckerDelta_of_ne hne.symm, mul_zero, zero_smul]
  · exact fun habs ↦ False.elim (habs hv₀)

/-- On `Fin 3`, the first simplicial-like identity fails at $i = 0, j = 1$ ($i = j - 1$) in
degree $n = 2$: on $[e_{010}]$, $\tilde{\partial}_0^1(\tilde{\partial}_1^1([e_{010}])) = 0$ while
$- \tilde{\partial}_0^1(\tilde{\partial}_0^1([e_{010}])) = - [e_0] \ne 0$. -/
theorem regularWeightedFaceSucc_comp_ne_adjacent :
    (regularWeightedFaceSucc (fun _ : Fin 3 ↦ 1) 0 0).comp
        (regularWeightedFaceSucc (fun _ : Fin 3 ↦ 1) 1 1) ≠
      - ((regularWeightedFaceSucc (fun _ : Fin 3 ↦ 1) 0 0).comp
        (regularWeightedFaceSucc (fun _ : Fin 3 ↦ 1) 1 0)) := by
  intro h
  let p : RegularElementaryPath (Fin 3) 2 := ⟨![0, 1, 0], fun k ↦ by fin_cases k <;> decide⟩
  have heval := DFunLike.congr_fun h (regElemPath p)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.neg_apply] at heval
  have hlhs : regularWeightedFaceSucc (fun _ : Fin 3 ↦ 1) 1 1 (regElemPath p) = 0 := by
    rw [regularWeightedFaceSucc_regElemPath, regularProj_elemPath_of_not_isRegularPath
      (fun hreg ↦ absurd (hreg 0) (by decide)), smul_zero]
  rw [hlhs, map_zero, regularWeightedFaceSucc_regElemPath_zero, one_smul,
    regularWeightedFaceSucc_regElemPath_zero, one_smul, eq_neg_iff_add_eq_zero, zero_add] at heval
  exact regElemPath_ne_zero _ heval

/-- On `Fin 3`, the $i \le j - 2$ branch of the second simplicial-like identity fails at $i = 0$,
$j = 1$ ($i = j - 1$) in degree $n = 1$: for $f = 1$ and $g = \chi_0$ on $[e_{01}]$,
$\tilde{\partial}_0^f(\tilde{d}_1^g([e_{01}])) = 0$ while
$- \tilde{d}_0^g(\tilde{\partial}_0^f([e_{01}])) = - [e_{01}] \ne 0$. -/
theorem regularWeightedFaceSucc_comp_regularWeightedCoface_ne_pred :
    (regularWeightedFaceSucc (fun _ : Fin 3 ↦ 1) 1 0).comp
        (regularWeightedCoface (vertexIndicator (0 : Fin 3)) 1 1) ≠
      - ((regularWeightedCoface (vertexIndicator (0 : Fin 3)) 0 0).comp
        (regularWeightedFaceSucc (fun _ : Fin 3 ↦ 1) 0 0)) := by
  intro h
  let p : RegularElementaryPath (Fin 3) 1 := ⟨![0, 1], fun k ↦ by fin_cases k; decide⟩
  let q : RegularElementaryPath (Fin 3) 0 :=
    ⟨p.1 ∘ (0 : Fin 2).succAbove, isRegularPath_succAbove_zero p.2⟩
  have heval := DFunLike.congr_fun h (regElemPath p)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.neg_apply] at heval
  have hnm : (0 : Fin 3) ∉ allowedInsertFinset p.1 1 :=
    fun hv ↦ ((mem_allowedInsertFinset_iff p.1 1 0).mp hv).1 (by decide) rfl
  have hm : (0 : Fin 3) ∈ allowedInsertFinset q.1 0 :=
    (mem_allowedInsertFinset_zero_iff q.1 0).mpr (by simp [p, q])
  rw [regularWeightedCoface_indicator_of_notMem 0 1 1 p hnm, map_zero,
    regularWeightedFaceSucc_regElemPath_zero, one_smul,
    regularWeightedCoface_indicator_of_mem 0 0 0 q hm,
    Fin.val_zero, pow_zero, one_smul, eq_neg_iff_add_eq_zero, zero_add] at heval
  exact regElemPath_ne_zero _ heval

/-- On `Fin 3`, the $i \ge j + 2$ branch of the second simplicial-like identity fails at $i = 1$,
$j = 0$ ($i = j + 1$) in degree $n = 1$: for $f = 1$ and $g = \chi_1$ on $[e_{10}]$,
$\tilde{\partial}_1^f(\tilde{d}_0^g([e_{10}])) = 0$ while
$- \tilde{d}_0^g(\tilde{\partial}_0^f([e_{10}])) = - [e_{10}] \ne 0$. -/
theorem regularWeightedFaceSucc_comp_regularWeightedCoface_ne_succ :
    (regularWeightedFaceSucc (fun _ : Fin 3 ↦ 1) 1 1).comp
        (regularWeightedCoface (vertexIndicator (1 : Fin 3)) 1 0) ≠
      - ((regularWeightedCoface (vertexIndicator (1 : Fin 3)) 0 0).comp
        (regularWeightedFaceSucc (fun _ : Fin 3 ↦ 1) 0 0)) := by
  intro h
  let p : RegularElementaryPath (Fin 3) 1 := ⟨![1, 0], fun k ↦ by fin_cases k; decide⟩
  let q : RegularElementaryPath (Fin 3) 0 :=
    ⟨p.1 ∘ (0 : Fin 2).succAbove, isRegularPath_succAbove_zero p.2⟩
  have heval := DFunLike.congr_fun h (regElemPath p)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.neg_apply] at heval
  have hnm : (1 : Fin 3) ∉ allowedInsertFinset p.1 0 :=
    fun hv ↦ (mem_allowedInsertFinset_zero_iff p.1 1).mp hv rfl
  have hm : (1 : Fin 3) ∈ allowedInsertFinset q.1 0 :=
    (mem_allowedInsertFinset_zero_iff q.1 1).mpr (by simp [p, q])
  rw [regularWeightedCoface_indicator_of_notMem 1 1 0 p hnm, map_zero,
    regularWeightedFaceSucc_regElemPath_zero, one_smul,
    regularWeightedCoface_indicator_of_mem 1 0 0 q hm,
    Fin.val_zero, pow_zero, one_smul, eq_neg_iff_add_eq_zero, zero_add] at heval
  exact regElemPath_ne_zero _ heval

/-- On `Fin 3`, the third simplicial-like identity fails at $i = j = 0$ in degree $n = 0$: for
$f = \chi_0$ and $g = \chi_1$ on $[e_0]$,
$\tilde{d}_0^f(\tilde{d}_0^g([e_0])) = [e_{010}] \ne 0$ while
$- \tilde{d}_1^g(\tilde{d}_0^f([e_0])) = 0$. -/
theorem regularWeightedCoface_comp_regularWeightedCoface_ne_self :
    (regularWeightedCoface (vertexIndicator (0 : Fin 3)) 1 0).comp
        (regularWeightedCoface (vertexIndicator (1 : Fin 3)) 0 0) ≠
      - ((regularWeightedCoface (vertexIndicator (1 : Fin 3)) 1 1).comp
        (regularWeightedCoface (vertexIndicator (0 : Fin 3)) 0 0)) := by
  intro h
  let p : RegularElementaryPath (Fin 3) 0 := ⟨![0], isRegularPath_zero _⟩
  have hm1 : (1 : Fin 3) ∈ allowedInsertFinset p.1 0 :=
    (mem_allowedInsertFinset_zero_iff p.1 1).mpr (by decide)
  let q : RegularElementaryPath (Fin 3) 1 :=
    ⟨(0 : Fin 2).insertNth 1 p.1, (isRegularPath_insertNth_iff p.2 0 1).mpr hm1⟩
  have heval := DFunLike.congr_fun h (regElemPath p)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.neg_apply] at heval
  have hnm0 : (0 : Fin 3) ∉ allowedInsertFinset p.1 0 :=
    fun hv ↦ (mem_allowedInsertFinset_zero_iff p.1 0).mp hv rfl
  have hm0 : (0 : Fin 3) ∈ allowedInsertFinset q.1 0 :=
    (mem_allowedInsertFinset_zero_iff q.1 0).mpr (by simp [p, q])
  rw [regularWeightedCoface_indicator_of_notMem 0 0 0 p hnm0, map_zero, neg_zero,
    regularWeightedCoface_indicator_of_mem 1 0 0 p hm1, Fin.val_zero, pow_zero, one_smul,
    regularWeightedCoface_indicator_of_mem 0 1 0 q hm0, Fin.val_zero, pow_zero, one_smul] at heval
  exact regElemPath_ne_zero _ heval

end Papers.arxiv_2107_09868
