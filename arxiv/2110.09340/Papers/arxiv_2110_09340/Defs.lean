module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Van Tu Le, "Fixed points of Koch's maps",
   arXiv:2110.09340 (v1), https://arxiv.org/abs/2110.09340, DOI: https://doi.org/10.1090/ecgd/370.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Polynomial.PostcriticallyFinite
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Topology.Bornology.Constructions

/-!
# Koch's Maps, Sequence Spaces, and Moduli Subspaces

This module formalizes the foundational dynamical definitions, Sarah Koch's coordinate maps
$G_{k,m}$, associated post-critically finite polynomials $P_z$, and the infinite-sequence
construction $F_{k,m} \colon \mathcal{M}_{k,m} \to \mathcal{M}_{k,m}$ from Van Tu Le,
*Fixed points of Koch's maps* (`arXiv:2110.09340v1`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2110_09340

open Polynomial Set Function
open scoped ContDiff

/-! ### General dynamical notions on complex normed spaces -/

section GeneralDynamics

variable {E : Type*}

/-- A point $z$ is preperiodic for $f \colon E \to E$ with preperiod bound $k$ and positive period
$m \ge 1$ if $f^{\circ (k+m)}(z) = f^{\circ k}(z)$. -/
def IsPreperiodicOf (f : E → E) (z : E) (k m : ℕ) : Prop :=
  1 ≤ m ∧ f^[k + m] z = f^[k] z

lemma isPreperiodicOf_def (f : E → E) (z : E) (k m : ℕ) :
    IsPreperiodicOf f z k m = (1 ≤ m ∧ f^[k + m] z = f^[k] z) := by rfl

@[simp] lemma isPreperiodicOf_iff {f : E → E} {z : E} {k m : ℕ} :
    IsPreperiodicOf f z k m ↔ 1 ≤ m ∧ f^[k + m] z = f^[k] z := by rfl

lemma isPreperiodicOf_zero_iff {f : E → E} {z : E} {m : ℕ} :
    IsPreperiodicOf f z 0 m ↔ 1 ≤ m ∧ IsPeriodicPt f m z := by
  simp [IsPeriodicPt, IsFixedPt]

lemma IsPreperiodicOf.isPeriodicPt_iterate {f : E → E} {z : E} {k m : ℕ}
    (h : IsPreperiodicOf f z k m) : IsPeriodicPt f m (f^[k] z) := by
  rw [isPreperiodicOf_iff] at h
  rw [IsPeriodicPt, IsFixedPt, ← iterate_add_apply, add_comm]
  exact h.2

lemma IsPreperiodicOf.of_le_left {f : E → E} {z : E} {k m k' m' : ℕ}
    (h : IsPreperiodicOf f z k m) (h' : IsPreperiodicOf f z k' m') (hkk' : k ≤ k') :
    IsPreperiodicOf f z k m' := by
  have h1 := isPreperiodicOf_iff.mp h
  have h1' := isPreperiodicOf_iff.mp h'
  rw [isPreperiodicOf_iff]
  refine ⟨h1'.1, ?_⟩
  have hper : IsPeriodicPt f ((k' - k) * m) (f^[k] z) :=
    h.isPeriodicPt_iterate.const_mul (k' - k)
  have hle : k' - k ≤ (k' - k) * m := Nat.le_mul_of_pos_right _ h1.1
  let r := (k' - k) * m - (k' - k)
  have hstep := congrArg (f^[r]) h1'.2
  have hlhs : (f^[r]) ((f^[k' + m']) z) = (f^[m']) ((f^[(k' - k) * m]) ((f^[k]) z)) := by
    rw [← iterate_add_apply, ← iterate_add_apply, ← iterate_add_apply]; congr 1; omega
  have hrhs : (f^[r]) ((f^[k']) z) = (f^[(k' - k) * m]) ((f^[k]) z) := by
    rw [← iterate_add_apply, ← iterate_add_apply]; congr 1; omega
  rw [hlhs, hrhs, hper.eq, ← iterate_add_apply, add_comm] at hstep
  exact hstep

/-- Exact preperiod $k$ and exact period $m$ of a preperiodic point $z$ under $f$. -/
def IsExactPreperiodic (f : E → E) (z : E) (k m : ℕ) : Prop :=
  IsPreperiodicOf f z k m ∧
    (∀ k' m', IsPreperiodicOf f z k' m' → k ≤ k') ∧
    (∀ m', IsPreperiodicOf f z k m' → m ≤ m')

lemma isExactPreperiodic_def (f : E → E) (z : E) (k m : ℕ) :
    IsExactPreperiodic f z k m =
      (IsPreperiodicOf f z k m ∧
        (∀ k' m', IsPreperiodicOf f z k' m' → k ≤ k') ∧
        (∀ m', IsPreperiodicOf f z k m' → m ≤ m')) := by rfl

@[simp] lemma isExactPreperiodic_iff {f : E → E} {z : E} {k m : ℕ} :
    IsExactPreperiodic f z k m ↔
      IsPreperiodicOf f z k m ∧
        (∀ k' m', IsPreperiodicOf f z k' m' → k ≤ k') ∧
        (∀ m', IsPreperiodicOf f z k m' → m ≤ m') := by rfl

lemma IsExactPreperiodic.dvd_of_isPreperiodicOf {f : E → E} {z : E} {k m k' m' : ℕ}
    (hex : IsExactPreperiodic f z k m) (h' : IsPreperiodicOf f z k' m') : m ∣ m' := by
  rcases isExactPreperiodic_iff.mp hex with ⟨hkm, hmink, hminm⟩
  have hm' : IsPreperiodicOf f z k m' := hkm.of_le_left h' (hmink k' m' h')
  by_contra hndvd
  have hmod_pos : 1 ≤ m' % m :=
    Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
  have hlt : m' % m < m := Nat.mod_lt m' (isPreperiodicOf_iff.mp hkm).1
  have hq : IsPeriodicPt f ((m' / m) * m) (f^[k] z) :=
    hkm.isPeriodicPt_iterate.const_mul (m' / m)
  have hmod_eq : f^[k + m' % m] z = f^[k] z := by
    have h1 : f^[k + m'] z = f^[m' % m] (f^[(m' / m) * m] (f^[k] z)) := by
      rw [← iterate_add_apply, ← iterate_add_apply]; congr 1
      have := Nat.div_add_mod m' m; have := Nat.mul_comm m (m' / m); omega
    rw [hq.eq, ← iterate_add_apply, add_comm (m' % m) k] at h1
    exact h1.symm.trans (isPreperiodicOf_iff.mp hm').2
  exact absurd (hminm (m' % m) (isPreperiodicOf_iff.mpr ⟨hmod_pos, hmod_eq⟩)) (not_le_of_gt hlt)

lemma IsExactPreperiodic.unique {f : E → E} {z : E} {k₁ m₁ k₂ m₂ : ℕ}
    (h₁ : IsExactPreperiodic f z k₁ m₁) (h₂ : IsExactPreperiodic f z k₂ m₂) :
    k₁ = k₂ ∧ m₁ = m₂ := by
  rcases isExactPreperiodic_iff.mp h₁ with ⟨hp₁, hk₁, hm₁⟩
  rcases isExactPreperiodic_iff.mp h₂ with ⟨hp₂, hk₂, hm₂⟩
  have hk : k₁ = k₂ := le_antisymm (hk₁ k₂ m₂ hp₂) (hk₂ k₁ m₁ hp₁)
  subst hk
  exact ⟨rfl, le_antisymm (hm₁ m₂ hp₂) (hm₂ m₁ hp₁)⟩

theorem existsUnique_isExactPreperiodic {f : E → E} {z : E}
    (h : ∃ k m, IsPreperiodicOf f z k m) :
    ∃! p : ℕ × ℕ, IsExactPreperiodic f z p.1 p.2 := by
  classical
  let k₀ := Nat.find h
  have hk₀ : ∃ m, IsPreperiodicOf f z k₀ m := Nat.find_spec h
  let m₀ := Nat.find hk₀
  have hex₀ : IsExactPreperiodic f z k₀ m₀ :=
    isExactPreperiodic_iff.mpr ⟨Nat.find_spec hk₀, fun k' m' h' ↦ Nat.find_min' h ⟨m', h'⟩,
      fun m' h' ↦ Nat.find_min' hk₀ h'⟩
  refine ⟨(k₀, m₀), hex₀, fun ⟨k₁, m₁⟩ h₁ ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := h₁.unique hex₀; rfl

variable [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Eigenvalue $\mu \in \mathbb{C}$ of $f \colon E \to E$ along the $m$-periodic orbit of $z$. -/
def HasOrbitEigenvalue (f : E → E) (m : ℕ) (z : E) (μ : ℂ) : Prop :=
  1 ≤ m ∧ IsPeriodicPt f m z ∧ Module.End.HasEigenvalue ((fderiv ℂ (f^[m]) z).toLinearMap) μ

lemma hasOrbitEigenvalue_def (f : E → E) (m : ℕ) (z : E) (μ : ℂ) :
    HasOrbitEigenvalue f m z μ =
      (1 ≤ m ∧ IsPeriodicPt f m z ∧
        Module.End.HasEigenvalue ((fderiv ℂ (f^[m]) z).toLinearMap) μ) := by rfl

@[simp] lemma hasOrbitEigenvalue_iff {f : E → E} {m : ℕ} {z : E} {μ : ℂ} :
    HasOrbitEigenvalue f m z μ ↔
      1 ≤ m ∧ IsPeriodicPt f m z ∧
        Module.End.HasEigenvalue ((fderiv ℂ (f^[m]) z).toLinearMap) μ := by rfl

/-- Eigenvalue $\mu \in \mathbb{C}$ of $f \colon E \to E$ at a fixed point $z$. -/
def HasFixedPtEigenvalue (f : E → E) (z : E) (μ : ℂ) : Prop :=
  IsFixedPt f z ∧ Module.End.HasEigenvalue ((fderiv ℂ f z).toLinearMap) μ

lemma hasFixedPtEigenvalue_def (f : E → E) (z : E) (μ : ℂ) :
    HasFixedPtEigenvalue f z μ =
      (IsFixedPt f z ∧ Module.End.HasEigenvalue ((fderiv ℂ f z).toLinearMap) μ) := by rfl

@[simp] lemma hasFixedPtEigenvalue_iff {f : E → E} {z : E} {μ : ℂ} :
    HasFixedPtEigenvalue f z μ ↔
      IsFixedPt f z ∧ Module.End.HasEigenvalue ((fderiv ℂ f z).toLinearMap) μ := by rfl

lemma hasOrbitEigenvalue_one_iff {f : E → E} {z : E} {μ : ℂ} :
    HasOrbitEigenvalue f 1 z μ ↔ HasFixedPtEigenvalue f z μ := by simp [IsPeriodicPt]

/-- Critical set $C(f) = \{z \in E \mid D_z f \text{ is not bijective}\}$. -/
def criticalSet (f : E → E) : Set E := {z | ¬ Function.Bijective (fderiv ℂ f z)}

lemma criticalSet_def (f : E → E) :
    criticalSet f = {z | ¬ Function.Bijective (fderiv ℂ f z)} := by rfl

@[simp] lemma mem_criticalSet_iff {f : E → E} {z : E} :
    z ∈ criticalSet f ↔ ¬ Function.Bijective (fderiv ℂ f z) := by rfl

/-- Critical value set $CV(f) = f(C(f))$. -/
def criticalValueSet (f : E → E) : Set E := f '' criticalSet f

lemma criticalValueSet_def (f : E → E) : criticalValueSet f = f '' criticalSet f := by rfl

@[simp] lemma mem_criticalValueSet_iff {f : E → E} {w : E} :
    w ∈ criticalValueSet f ↔ ∃ z ∈ criticalSet f, f z = w := by rfl

/-- Post-critical set $PC(f) = \bigcup_{j \ge 1} f^{\circ j}(C(f))$. -/
def postCriticalSet (f : E → E) : Set E := ⋃ j ≥ 1, (f^[j]) '' criticalSet f

lemma postCriticalSet_def (f : E → E) :
    postCriticalSet f = ⋃ j ≥ 1, (f^[j]) '' criticalSet f := by rfl

lemma mem_postCriticalSet_iff {f : E → E} {w : E} :
    w ∈ postCriticalSet f ↔ ∃ j ≥ 1, ∃ z ∈ criticalSet f, (f^[j]) z = w := by
  simp [postCriticalSet_def]

lemma criticalValueSet_subset_postCriticalSet (f : E → E) :
    criticalValueSet f ⊆ postCriticalSet f := by
  rintro w ⟨z, hz, rfl⟩; exact mem_postCriticalSet_iff.mpr ⟨1, le_rfl, z, hz, rfl⟩

lemma mapsTo_postCriticalSet (f : E → E) : MapsTo f (postCriticalSet f) (postCriticalSet f) := by
  intro w hw
  rcases mem_postCriticalSet_iff.mp hw with ⟨j, hj, z, hz, rfl⟩
  exact mem_postCriticalSet_iff.mpr ⟨j + 1, by omega, z, hz, iterate_succ_apply' f j z⟩

lemma image_postCriticalSet_subset (f : E → E) : f '' postCriticalSet f ⊆ postCriticalSet f :=
  (mapsTo_postCriticalSet f).image_subset

end GeneralDynamics

/-! ### Original Koch maps $G_{k,m}$ and associated polynomials $P_z$ -/

section KochMapG

/-- One-indexed coordinate lookup on `Fin N → ℂ` with $0$ outside $\{1, \dots, N\}$. -/
def tupleAtZero {N : ℕ} (x : Fin N → ℂ) (idx : ℕ) : ℂ :=
  if h : 1 ≤ idx ∧ idx ≤ N then x ⟨idx - 1, by omega⟩ else 0

lemma tupleAtZero_def {N : ℕ} (x : Fin N → ℂ) (idx : ℕ) :
    tupleAtZero x idx = if h : 1 ≤ idx ∧ idx ≤ N then x ⟨idx - 1, by omega⟩ else 0 := by rfl

@[simp] lemma tupleAtZero_zero {N : ℕ} (x : Fin N → ℂ) : tupleAtZero x 0 = 0 := by
  simp [tupleAtZero_def]

@[simp] lemma tupleAtZero_succ {N : ℕ} (x : Fin N → ℂ) (r : Fin N) :
    tupleAtZero x (r.1 + 1) = x r := by
  have h : 1 ≤ r.1 + 1 ∧ r.1 + 1 ≤ N := ⟨by omega, by omega⟩
  simp [tupleAtZero_def, h]

lemma tupleAtZero_of_bounds {N : ℕ} (x : Fin N → ℂ) {idx : ℕ} (h1 : 1 ≤ idx) (h2 : idx ≤ N) :
    tupleAtZero x idx = x ⟨idx - 1, by omega⟩ := by simp [tupleAtZero_def, h1, h2]

/-- Shift term $\tau_1(x)$ in $G_{k,m}$: $-x_{m-1}$ if $k = 0$, and
$-(\beta x_{k+m-1} - x_{k-1}) / (\beta - 1)$ if $k \ge 1$. -/
noncomputable def kochShiftTerm (β : ℂ) (k : ℕ) (m : ℕ+)
    (x : Fin (k + (m : ℕ) - 1) → ℂ) : ℂ :=
  if k = 0 then -tupleAtZero x ((m : ℕ) - 1)
  else -(β * tupleAtZero x (k + (m : ℕ) - 1) - tupleAtZero x (k - 1)) / (β - 1)

lemma kochShiftTerm_def (β : ℂ) (k : ℕ) (m : ℕ+) (x : Fin (k + (m : ℕ) - 1) → ℂ) :
    kochShiftTerm β k m x =
      if k = 0 then -tupleAtZero x ((m : ℕ) - 1)
      else -(β * tupleAtZero x (k + (m : ℕ) - 1) - tupleAtZero x (k - 1)) / (β - 1) := by rfl

@[simp] lemma kochShiftTerm_zero (β : ℂ) (m : ℕ+) (x : Fin (0 + (m : ℕ) - 1) → ℂ) :
    kochShiftTerm β 0 m x = -tupleAtZero x ((m : ℕ) - 1) := by rfl

lemma kochShiftTerm_of_ne_zero (β : ℂ) {k : ℕ} (hk : k ≠ 0) (m : ℕ+)
    (x : Fin (k + (m : ℕ) - 1) → ℂ) :
    kochShiftTerm β k m x =
      -(β * tupleAtZero x (k + (m : ℕ) - 1) - tupleAtZero x (k - 1)) / (β - 1) := by
  simp [kochShiftTerm_def, hk]

/-- Sarah Koch's coordinate map $G_{k,m} \colon \mathbb{C}^{k+m-1} \to \mathbb{C}^{k+m-1}$. -/
noncomputable def kochMapG (d : ℕ) (β : ℂ) (k : ℕ) (m : ℕ+)
    (x : Fin (k + (m : ℕ) - 1) → ℂ) : Fin (k + (m : ℕ) - 1) → ℂ :=
  if k = 0 then
    fun r ↦ (if r.1 = 0 then 0 else x ⟨r.1 - 1, by omega⟩ ^ d) - tupleAtZero x ((m : ℕ) - 1) ^ d
  else
    fun r ↦ ((if r.1 = 0 then 0 else x ⟨r.1 - 1, by omega⟩) + kochShiftTerm β k m x) ^ d

lemma kochMapG_def (d : ℕ) (β : ℂ) (k : ℕ) (m : ℕ+) :
    kochMapG d β k m = fun x ↦
      if k = 0 then
        fun r ↦
          (if r.1 = 0 then 0 else x ⟨r.1 - 1, by omega⟩ ^ d) - tupleAtZero x ((m : ℕ) - 1) ^ d
      else
        fun r ↦ ((if r.1 = 0 then 0 else x ⟨r.1 - 1, by omega⟩) + kochShiftTerm β k m x) ^ d := by
  rfl

@[simp] lemma kochMapG_zero_apply (d : ℕ) (β : ℂ) (m : ℕ+) (x : Fin (0 + (m : ℕ) - 1) → ℂ)
    (r : Fin (0 + (m : ℕ) - 1)) :
    kochMapG d β 0 m x r =
      (if r.1 = 0 then 0 else x ⟨r.1 - 1, by omega⟩ ^ d) - tupleAtZero x ((m : ℕ) - 1) ^ d := by
  rfl

lemma kochMapG_of_ne_zero_apply (d : ℕ) (β : ℂ) {k : ℕ} (hk : k ≠ 0) (m : ℕ+)
    (x : Fin (k + (m : ℕ) - 1) → ℂ) (r : Fin (k + (m : ℕ) - 1)) :
    kochMapG d β k m x r =
      ((if r.1 = 0 then 0 else x ⟨r.1 - 1, by omega⟩) + kochShiftTerm β k m x) ^ d := by
  simp [kochMapG_def, hk]

lemma kochMapG_apply_eq_tupleAtZero {d : ℕ} (hd : 1 ≤ d) (β : ℂ) (k : ℕ) (m : ℕ+)
    (x : Fin (k + (m : ℕ) - 1) → ℂ) (r : Fin (k + (m : ℕ) - 1)) :
    kochMapG d β k m x r =
      if k = 0 then tupleAtZero x r.1 ^ d - tupleAtZero x ((m : ℕ) - 1) ^ d
      else (tupleAtZero x r.1 + kochShiftTerm β k m x) ^ d := by
  have hprev : (if r.1 = 0 then (0 : ℂ) else x ⟨r.1 - 1, by omega⟩) = tupleAtZero x r.1 := by
    split_ifs with hr0 <;> [simp [hr0]; rw [tupleAtZero_of_bounds x (by omega) (by omega)]]
  by_cases hk : k = 0
  · subst hk
    simp only [kochMapG_zero_apply, ↓reduceIte]
    split_ifs with hr0
    · simp [hr0, zero_pow (by omega : d ≠ 0)]
    · rw [tupleAtZero_of_bounds x (idx := r.1) (by omega) (by omega)]
  · rw [kochMapG_of_ne_zero_apply d β hk, ite_eq_right_iff.mpr fun h ↦ absurd h hk, hprev]

theorem contDiff_kochMapG (d : ℕ) (β : ℂ) (k : ℕ) (m : ℕ+) :
    ContDiff ℂ ⊤ (kochMapG d β k m) := by
  have hproj : ∀ j : Fin (k + (m : ℕ) - 1),
      ContDiff ℂ ⊤ (fun x : Fin (k + (m : ℕ) - 1) → ℂ ↦ x j) :=
    fun j ↦ contDiff_apply ℂ (fun _ : Fin (k + (m : ℕ) - 1) ↦ ℂ) j
  have htuple : ∀ idx : ℕ, ContDiff ℂ ⊤ (fun x : Fin (k + (m : ℕ) - 1) → ℂ ↦ tupleAtZero x idx) :=
    fun idx ↦ by
      by_cases h : 1 ≤ idx ∧ idx ≤ k + (m : ℕ) - 1
      · have heq : (fun x : Fin (k + (m : ℕ) - 1) → ℂ ↦ tupleAtZero x idx) =
            fun x ↦ x ⟨idx - 1, by omega⟩ := funext fun x ↦ tupleAtZero_of_bounds x h.1 h.2
        exact heq ▸ hproj ⟨idx - 1, by omega⟩
      · have heq : (fun x : Fin (k + (m : ℕ) - 1) → ℂ ↦ tupleAtZero x idx) = fun _ ↦ 0 := by
          ext x; simp [tupleAtZero_def, h]
        exact heq ▸ contDiff_const
  have hshift : ContDiff ℂ ⊤ (kochShiftTerm β k m) := by
    by_cases hk : k = 0
    · have heq : kochShiftTerm β k m = fun x ↦ -tupleAtZero x ((m : ℕ) - 1) := by
        ext x; simp [kochShiftTerm_def, hk]
      exact heq ▸ (htuple _).neg
    · have heq : kochShiftTerm β k m = fun x ↦
          -(β * tupleAtZero x (k + (m : ℕ) - 1) - tupleAtZero x (k - 1)) * (β - 1)⁻¹ := by
        ext x; simp [kochShiftTerm_def, hk, div_eq_mul_inv]
      exact heq ▸ (((contDiff_const.mul (htuple _)).sub (htuple _)).neg).mul contDiff_const
  rw [contDiff_pi]; intro r
  by_cases hk : k = 0
  · subst hk; simp only [kochMapG_zero_apply]
    refine ContDiff.sub ?_ ((htuple _).pow d)
    by_cases hr0 : r.1 = 0
    · simpa [hr0] using contDiff_const
    · simpa [hr0] using (hproj ⟨r.1 - 1, by omega⟩).pow d
  · simp only [kochMapG_of_ne_zero_apply d β hk]
    refine ContDiff.pow (ContDiff.add ?_ hshift) d
    by_cases hr0 : r.1 = 0
    · simpa [hr0] using contDiff_const
    · simpa [hr0] using hproj ⟨r.1 - 1, by omega⟩

theorem differentiable_kochMapG (d : ℕ) (β : ℂ) (k : ℕ) (m : ℕ+) :
    Differentiable ℂ (kochMapG d β k m) :=
  (contDiff_kochMapG d β k m).differentiable (by simp)

/-- Polynomial $P_z \in \mathbb{C}[X]$ associated to $z \in \mathbb{C}^{k+m-1}$. -/
noncomputable def associatedPolyG (d : ℕ) (β : ℂ) (k : ℕ) (m : ℕ+)
    (z : Fin (k + (m : ℕ) - 1) → ℂ) : ℂ[X] :=
  if k = 0 then X ^ d - C (tupleAtZero z ((m : ℕ) - 1) ^ d)
  else (X + C (kochShiftTerm β k m z)) ^ d

lemma associatedPolyG_def (d : ℕ) (β : ℂ) (k : ℕ) (m : ℕ+)
    (z : Fin (k + (m : ℕ) - 1) → ℂ) :
    associatedPolyG d β k m z =
      if k = 0 then X ^ d - C (tupleAtZero z ((m : ℕ) - 1) ^ d)
      else (X + C (kochShiftTerm β k m z)) ^ d := by rfl

@[simp] lemma eval_associatedPolyG (d : ℕ) (β : ℂ) (k : ℕ) (m : ℕ+)
    (z : Fin (k + (m : ℕ) - 1) → ℂ) (t : ℂ) :
    (associatedPolyG d β k m z).eval t =
      if k = 0 then t ^ d - tupleAtZero z ((m : ℕ) - 1) ^ d
      else (t + kochShiftTerm β k m z) ^ d := by
  by_cases hk : k = 0 <;> simp [associatedPolyG_def, hk]

theorem associatedPolyG_iterate_eval_zero_eq {d : ℕ} (hd : 1 ≤ d) {β : ℂ} {k : ℕ} {m : ℕ+}
    {z : Fin (k + (m : ℕ) - 1) → ℂ} (hz : IsFixedPt (kochMapG d β k m) z)
    (r : Fin (k + (m : ℕ) - 1)) :
    z r = ((associatedPolyG d β k m z).eval^[r.1 + 1]) 0 := by
  obtain ⟨n, hn⟩ := r
  induction n with
  | zero =>
    have hfix := congrFun hz ⟨0, hn⟩
    rw [kochMapG_apply_eq_tupleAtZero hd] at hfix
    simpa [iterate_one, eval_associatedPolyG] using hfix.symm
  | succ n ih =>
    have hfix := congrFun hz ⟨n + 1, hn⟩
    have hts : tupleAtZero z (⟨n + 1, hn⟩ : Fin (k + (m : ℕ) - 1)).1 = z ⟨n, by omega⟩ :=
      tupleAtZero_succ z ⟨n, by omega⟩
    rw [kochMapG_apply_eq_tupleAtZero hd, hts, ← eval_associatedPolyG] at hfix
    rw [← hfix, ih (by omega), ← iterate_succ_apply' (associatedPolyG d β k m z).eval (n + 1) 0]

lemma tupleAtZero_eq_associatedPolyG_iterate {d : ℕ} (hd : 1 ≤ d) {β : ℂ} {k : ℕ} {m : ℕ+}
    {z : Fin (k + (m : ℕ) - 1) → ℂ} (hz : IsFixedPt (kochMapG d β k m) z) {idx : ℕ}
    (hidx : idx ≤ k + (m : ℕ) - 1) :
    tupleAtZero z idx = ((associatedPolyG d β k m z).eval^[idx]) 0 := by
  rcases eq_or_ne idx 0 with rfl | h0
  · simp
  · have hlt : idx - 1 < k + (m : ℕ) - 1 := by omega
    rw [tupleAtZero_of_bounds z (by omega) hidx,
      associatedPolyG_iterate_eval_zero_eq hd hz ⟨idx - 1, hlt⟩]
    have hsub : (⟨idx - 1, hlt⟩ : Fin (k + (m : ℕ) - 1)).1 + 1 = idx := by
      change idx - 1 + 1 = idx; omega
    rw [hsub]

theorem associatedPolyG_zero_eval_last (d : ℕ) (β : ℂ) (m : ℕ+)
    (z : Fin (0 + (m : ℕ) - 1) → ℂ) :
    (associatedPolyG d β 0 m z).eval (tupleAtZero z ((m : ℕ) - 1)) = 0 := by
  simp [associatedPolyG_def]

theorem associatedPolyG_eval_last_eq {d : ℕ} {β : ℂ} (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    {k : ℕ} (hk : k ≠ 0) (m : ℕ+) (z : Fin (k + (m : ℕ) - 1) → ℂ) :
    (associatedPolyG d β k m z).eval (tupleAtZero z (k + (m : ℕ) - 1)) =
      (associatedPolyG d β k m z).eval (tupleAtZero z (k - 1)) := by
  have hβsub : β - 1 ≠ 0 := sub_ne_zero.mpr hβ1
  simp only [eval_associatedPolyG, hk, ↓reduceIte, kochShiftTerm_of_ne_zero β hk]
  set a := tupleAtZero z (k + (m : ℕ) - 1)
  set b := tupleAtZero z (k - 1)
  have hrel : b + -(β * a - b) / (β - 1) = β * (a + -(β * a - b) / (β - 1)) := by
    field_simp [hβsub]; ring
  rw [hrel, mul_pow, hβd, one_mul]

theorem isPreperiodicOf_associatedPolyG_zero {d : ℕ} (hd : 2 ≤ d) {β : ℂ} (hβd : β ^ d = 1)
    (hβ1 : β ≠ 1) {k : ℕ} {m : ℕ+} {z : Fin (k + (m : ℕ) - 1) → ℂ}
    (hz : IsFixedPt (kochMapG d β k m) z) :
    IsPreperiodicOf (associatedPolyG d β k m z).eval 0 k m := by
  rw [isPreperiodicOf_iff]; refine ⟨m.pos, ?_⟩
  set P := associatedPolyG d β k m z
  by_cases hk : k = 0
  · subst hk
    have h1 := tupleAtZero_eq_associatedPolyG_iterate (by omega) hz (by omega : (m : ℕ) - 1 ≤ _)
    have h2 : (0 + (m : ℕ) : ℕ) = ((m : ℕ) - 1) + 1 := by have := m.pos; omega
    rw [h2, iterate_succ_apply' P.eval, ← h1, associatedPolyG_zero_eval_last, iterate_zero_apply]
  · have h1 := tupleAtZero_eq_associatedPolyG_iterate (by omega) hz
      (le_rfl : k + (m : ℕ) - 1 ≤ _)
    have h2 := tupleAtZero_eq_associatedPolyG_iterate (by omega) hz
      (by have := m.pos; omega : k - 1 ≤ _)
    have hev := associatedPolyG_eval_last_eq hβd hβ1 hk m z
    rw [h1, h2, ← iterate_succ_apply' P.eval, ← iterate_succ_apply' P.eval,
      Nat.succ_eq_add_one, Nat.succ_eq_add_one,
      show k + (m : ℕ) - 1 + 1 = k + (m : ℕ) by have := m.pos; omega,
      show k - 1 + 1 = k by omega] at hev
    exact hev

private lemma iterate_mem_range_of_isPreperiodicOf {f : ℂ → ℂ} {x : ℂ} {k m : ℕ}
    (h : IsPreperiodicOf f x k m) (n : ℕ) :
    f^[n] x ∈ (Finset.range (k + m)).image (fun i ↦ f^[i] x) := by
  rcases isPreperiodicOf_iff.mp h with ⟨hm, hper⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hlt : n < k + m
    · exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hlt)
    · have hsub_lt : n - m < n := Nat.sub_lt (by omega) hm
      have heq : f^[n] x = f^[n - m] x := by
        have hn : n = (n - m - k) + (k + m) := by omega
        conv_lhs => rw [hn]
        rw [iterate_add_apply, hper, ← iterate_add_apply, show n - m - k + k = n - m by omega]
      exact heq ▸ ih (n - m) hsub_lt

theorem isPostcriticallyFinite_associatedPolyG {d : ℕ} (hd : 2 ≤ d) {β : ℂ} (hβd : β ^ d = 1)
    (hβ1 : β ≠ 1) {k : ℕ} {m : ℕ+} {z : Fin (k + (m : ℕ) - 1) → ℂ}
    (hz : IsFixedPt (kochMapG d β k m) z) :
    (associatedPolyG d β k m z).IsPostcriticallyFinite := by
  set P := associatedPolyG d β k m z
  have hpre := isPreperiodicOf_associatedPolyG_zero hd hβd hβ1 hz
  rw [isPostcriticallyFinite_iff]
  refine ((Finset.range (k + (m : ℕ))).image (fun i ↦ P.eval^[i] 0)).finite_toSet.subset ?_
  intro w hw
  rcases mem_postCriticalSet.mp hw with ⟨n, hn, c, hc, rfl⟩
  rw [mem_criticalPoints] at hc
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hk : k = 0
  · subst hk
    have hc0 : c = 0 := by
      simp only [P, associatedPolyG_def, ↓reduceIte, derivative_sub, derivative_X_pow,
        derivative_C, sub_zero, eval_mul, eval_C, eval_pow, eval_X, mul_eq_zero,
        pow_eq_zero_iff (by omega : d - 1 ≠ 0)] at hc
      exact hc.resolve_left hd0
    subst hc0; exact Finset.mem_coe.mpr (iterate_mem_range_of_isPreperiodicOf hpre n)
  · have hcs : c + kochShiftTerm β k m z = 0 := by
      simp only [P, associatedPolyG_def, hk, ↓reduceIte, derivative_pow, derivative_add,
        derivative_X, derivative_C, add_zero, mul_one, eval_mul, eval_C, eval_pow, eval_add,
        eval_X, mul_eq_zero, pow_eq_zero_iff (by omega : d - 1 ≠ 0)] at hc
      exact hc.resolve_left hd0
    have hev0 : P.eval c = 0 := by
      simp [P, eval_associatedPolyG, hk, hcs, zero_pow (by omega : d ≠ 0)]
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨j, rfl⟩
    rw [iterate_succ_apply, hev0]
    exact Finset.mem_coe.mpr (iterate_mem_range_of_isPreperiodicOf hpre j)

end KochMapG

/-! ### Sequence space $\mathcal{E} = \mathbb{C}^{\mathbb{N}^*}$, $\mathcal{L}$,
$\mathcal{H}_{k,m}$, $\pi_{k,m}$, $\mathcal{Q}$, and $F_{k,m}$ -/

section SequenceMaps

/-- Zero-extended lookup on $\mathcal{E} = (\mathbb{N}_+ \to \mathbb{C})$ with $x_0 = 0$. -/
def seqAtZero (x : ℕ+ → ℂ) (n : ℕ) : ℂ := if h : 0 < n then x ⟨n, h⟩ else 0

lemma seqAtZero_def (x : ℕ+ → ℂ) (n : ℕ) :
    seqAtZero x n = if h : 0 < n then x ⟨n, h⟩ else 0 := by rfl

@[simp] lemma seqAtZero_zero (x : ℕ+ → ℂ) : seqAtZero x 0 = 0 := by rfl

@[simp] lemma seqAtZero_pnat (x : ℕ+ → ℂ) (i : ℕ+) : seqAtZero x (i : ℕ) = x i := by
  rw [seqAtZero_def]; split_ifs with h <;> [rfl; exact absurd i.pos h]

lemma seqAtZero_of_pos (x : ℕ+ → ℂ) {n : ℕ} (hn : 0 < n) : seqAtZero x n = x ⟨n, hn⟩ := by
  rw [seqAtZero_def]; split_ifs; rfl

@[simp] lemma seqAtZero_zero_seq (n : ℕ) : seqAtZero 0 n = 0 := by
  rw [seqAtZero_def]; split_ifs <;> rfl

@[simp] lemma seqAtZero_add (x y : ℕ+ → ℂ) (n : ℕ) :
    seqAtZero (x + y) n = seqAtZero x n + seqAtZero y n := by
  by_cases hn : 0 < n
  · rw [seqAtZero_of_pos _ hn, seqAtZero_of_pos _ hn, seqAtZero_of_pos _ hn]; rfl
  · rw [show n = 0 by omega]; simp

@[simp] lemma seqAtZero_sub (x y : ℕ+ → ℂ) (n : ℕ) :
    seqAtZero (x - y) n = seqAtZero x n - seqAtZero y n := by
  by_cases hn : 0 < n
  · rw [seqAtZero_of_pos _ hn, seqAtZero_of_pos _ hn, seqAtZero_of_pos _ hn]; rfl
  · rw [show n = 0 by omega]; simp

@[simp] lemma seqAtZero_neg (x : ℕ+ → ℂ) (n : ℕ) :
    seqAtZero (-x) n = -seqAtZero x n := by
  by_cases hn : 0 < n
  · rw [seqAtZero_of_pos _ hn, seqAtZero_of_pos _ hn]; rfl
  · rw [show n = 0 by omega]; simp

@[simp] lemma seqAtZero_smul (c : ℂ) (x : ℕ+ → ℂ) (n : ℕ) :
    seqAtZero (c • x) n = c * seqAtZero x n := by
  by_cases hn : 0 < n
  · rw [seqAtZero_of_pos _ hn, seqAtZero_of_pos _ hn]; rfl
  · rw [show n = 0 by omega]; simp

/-- Linear functional evaluating `seqAtZero` at $n \in \mathbb{N}$. -/
def seqAtZeroLinear (n : ℕ) : (ℕ+ → ℂ) →ₗ[ℂ] ℂ where
  toFun x := seqAtZero x n
  map_add' x y := seqAtZero_add x y n
  map_smul' c x := seqAtZero_smul c x n

@[simp] lemma seqAtZeroLinear_apply (n : ℕ) (x : ℕ+ → ℂ) :
    seqAtZeroLinear n x = seqAtZero x n := by rfl

/-- The subspace $\mathcal{L} \subset \mathcal{E}$ of constant sequences. -/
def constSubspace : Submodule ℂ (ℕ+ → ℂ) where
  carrier := {x | ∀ i j : ℕ+, x i = x j}
  add_mem' {x y} hx hy i j := by simp [hx i j, hy i j]
  zero_mem' _ _ := rfl
  smul_mem' c {x} hx i j := by simp [hx i j]

@[simp] lemma mem_constSubspace_iff {x : ℕ+ → ℂ} :
    x ∈ constSubspace ↔ ∀ i j : ℕ+, x i = x j := by rfl

lemma mem_constSubspace_iff_forall_eq_one {x : ℕ+ → ℂ} :
    x ∈ constSubspace ↔ ∀ i : ℕ+, x i = x 1 := by
  rw [mem_constSubspace_iff]
  exact ⟨fun h i ↦ h i 1, fun h i j ↦ (h i).trans (h j).symm⟩

lemma const_mem_constSubspace (c : ℂ) : (fun _ : ℕ+ ↦ c) ∈ constSubspace := by
  rw [mem_constSubspace_iff]; exact fun _ _ ↦ rfl

theorem finrank_constSubspace : Module.finrank ℂ constSubspace = 1 := by
  let e : ℂ ≃ₗ[ℂ] constSubspace :=
    { toFun := fun c ↦ ⟨fun _ ↦ c, const_mem_constSubspace c⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun x ↦ x.1 1
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦
        Subtype.ext (funext fun i ↦ ((mem_constSubspace_iff.mp x.2) i 1).symm) }
  rw [← e.finrank_eq, Module.finrank_self]

/-- Hyperplane $\mathcal{H}_{k,m} = \{x \in \mathcal{E} \mid \beta x_{k+m} - x_k = 0\}$. -/
def hyperSubspace (β : ℂ) (k : ℕ) (m : ℕ+) : Submodule ℂ (ℕ+ → ℂ) :=
  LinearMap.ker (β • seqAtZeroLinear (k + (m : ℕ)) - seqAtZeroLinear k)

@[simp] lemma mem_hyperSubspace_iff {β : ℂ} {k : ℕ} {m : ℕ+} {x : ℕ+ → ℂ} :
    x ∈ hyperSubspace β k m ↔ β * seqAtZero x (k + (m : ℕ)) - seqAtZero x k = 0 := by
  simp [hyperSubspace]

lemma mem_hyperSubspace_zero_iff {β : ℂ} (hβ0 : β ≠ 0) {m : ℕ+} {x : ℕ+ → ℂ} :
    x ∈ hyperSubspace β 0 m ↔ x m = 0 := by simp [mem_hyperSubspace_iff, hβ0]

/-- Scalar shift $\kappa(x)$ subtracted by $\pi_{k,m}$. -/
noncomputable def projHyperShift (β : ℂ) (k : ℕ) (m : ℕ+) (x : ℕ+ → ℂ) : ℂ :=
  if k = 0 then x m else (β * seqAtZero x (k + (m : ℕ)) - seqAtZero x k) / (β - 1)

lemma projHyperShift_def (β : ℂ) (k : ℕ) (m : ℕ+) (x : ℕ+ → ℂ) :
    projHyperShift β k m x =
      if k = 0 then x m else (β * seqAtZero x (k + (m : ℕ)) - seqAtZero x k) / (β - 1) := by rfl

@[simp] lemma projHyperShift_zero_seq (β : ℂ) (k : ℕ) (m : ℕ+) :
    projHyperShift β k m 0 = 0 := by rw [projHyperShift_def]; split_ifs <;> simp

/-- Linear projection $\pi_{k,m} \colon \mathcal{E} \to \mathcal{E}$ onto $\mathcal{H}_{k,m}$
parallel to $\mathcal{L}$. -/
noncomputable def projHyper (β : ℂ) (k : ℕ) (m : ℕ+) : (ℕ+ → ℂ) →ₗ[ℂ] (ℕ+ → ℂ) where
  toFun x i := x i - projHyperShift β k m x
  map_add' x y := by ext i; by_cases hk : k = 0 <;> simp [projHyperShift_def, hk] <;> ring
  map_smul' c x := by ext i; by_cases hk : k = 0 <;> simp [projHyperShift_def, hk] <;> ring

lemma projHyper_def (β : ℂ) (k : ℕ) (m : ℕ+) :
    ⇑(projHyper β k m) = fun x i ↦ x i - projHyperShift β k m x := by rfl

@[simp] lemma projHyper_apply (β : ℂ) (k : ℕ) (m : ℕ+) (x : ℕ+ → ℂ) (i : ℕ+) :
    projHyper β k m x i = x i - projHyperShift β k m x := by rfl

lemma projHyper_mem_hyperSubspace {β : ℂ} (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) (x : ℕ+ → ℂ) :
    projHyper β k m x ∈ hyperSubspace β k m := by
  have hβsub : β - 1 ≠ 0 := sub_ne_zero.mpr hβ1
  rw [mem_hyperSubspace_iff]
  by_cases hk : k = 0
  · subst hk; simp [projHyperShift_def]
  · let ik : ℕ+ := ⟨k, Nat.pos_of_ne_zero hk⟩
    have h1 : seqAtZero (projHyper β k m x) (k + (m : ℕ)) = projHyper β k m x (ik + m) :=
      seqAtZero_pnat _ (ik + m)
    have h2 : seqAtZero (projHyper β k m x) k = projHyper β k m x ik := seqAtZero_pnat _ ik
    have h3 : seqAtZero x (k + (m : ℕ)) = x (ik + m) := seqAtZero_pnat x (ik + m)
    have h4 : seqAtZero x k = x ik := seqAtZero_pnat x ik
    rw [h1, h2, projHyper_apply, projHyper_apply, projHyperShift_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h hk, h3, h4]
    field_simp [hβsub]; ring

lemma projHyper_eq_self_of_mem {β : ℂ} (hβ0 : β ≠ 0) {k : ℕ} {m : ℕ+} {x : ℕ+ → ℂ}
    (hx : x ∈ hyperSubspace β k m) : projHyper β k m x = x := by
  ext i; rw [projHyper_apply, sub_eq_self, projHyperShift_def]
  split_ifs with hk
  · subst hk; exact (mem_hyperSubspace_zero_iff hβ0).mp hx
  · rw [mem_hyperSubspace_iff.mp hx, zero_div]

theorem ker_projHyper {β : ℂ} (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) :
    LinearMap.ker (projHyper β k m) = constSubspace := by
  have hβsub : β - 1 ≠ 0 := sub_ne_zero.mpr hβ1
  ext x; rw [LinearMap.mem_ker, funext_iff, mem_constSubspace_iff]
  constructor
  · intro h i j
    exact (sub_eq_zero.mp (h i)).trans (sub_eq_zero.mp (h j)).symm
  · intro hx i
    change x i - projHyperShift β k m x = 0
    rw [sub_eq_zero, projHyperShift_def]
    split_ifs with hk
    · exact hx i m
    · let ik : ℕ+ := ⟨k, Nat.pos_of_ne_zero hk⟩
      have h1 : seqAtZero x (k + (m : ℕ)) = x (ik + m) := seqAtZero_pnat x (ik + m)
      have h2 : seqAtZero x k = x ik := seqAtZero_pnat x ik
      rw [h1, h2, hx (ik + m) i, hx ik i]
      field_simp [hβsub]

/-- Direct-sum decomposition $\mathcal{E} = \mathcal{H}_{k,m} \oplus \mathcal{L}$. -/
theorem isCompl_hyperSubspace_constSubspace {β : ℂ} (hβ0 : β ≠ 0) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) : IsCompl (hyperSubspace β k m) constSubspace := by
  let p : (ℕ+ → ℂ) →ₗ[ℂ] hyperSubspace β k m :=
    (projHyper β k m).codRestrict (hyperSubspace β k m) (projHyper_mem_hyperSubspace hβ1 k m)
  have hp : ∀ x : hyperSubspace β k m, p x = x := fun x ↦
    Subtype.ext (projHyper_eq_self_of_mem hβ0 x.2)
  have hker : LinearMap.ker p = constSubspace := by
    rw [LinearMap.ker_codRestrict, ker_projHyper hβ1]
  exact hker ▸ LinearMap.isCompl_of_proj hp

theorem projHyper_eq_projection {β : ℂ} (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) :
    projHyper β k m =
      (hyperSubspace β k m).projection constSubspace
        (isCompl_hyperSubspace_constSubspace hβ0 hβ1 k m) := by
  have hc := isCompl_hyperSubspace_constSubspace hβ0 hβ1 k m
  ext x i
  conv_lhs => rw [← Submodule.projection_add_projection_eq_self hc x]
  rw [map_add, projHyper_eq_self_of_mem hβ0 (Submodule.projection_apply_mem hc x)]
  have hz : (constSubspace.projection (hyperSubspace β k m) hc.symm x) ∈
      LinearMap.ker (projHyper β k m) := by
    rw [ker_projHyper hβ1]; exact Submodule.projection_apply_mem hc.symm x
  rw [LinearMap.mem_ker.mp hz, add_zero]

/-- Degree-$d$ power-and-shift map $\mathcal{Q} \colon \mathcal{E} \to \mathcal{E}$. -/
def powerShift (d : ℕ) (x : ℕ+ → ℂ) : ℕ+ → ℂ :=
  fun i ↦ if (i : ℕ) = 1 then 0 else seqAtZero x ((i : ℕ) - 1) ^ d

lemma powerShift_def (d : ℕ) :
    powerShift d = fun x (i : ℕ+) ↦
      if (i : ℕ) = 1 then 0 else seqAtZero x ((i : ℕ) - 1) ^ d := by rfl

lemma powerShift_apply (d : ℕ) (x : ℕ+ → ℂ) (i : ℕ+) :
    powerShift d x i = if (i : ℕ) = 1 then 0 else seqAtZero x ((i : ℕ) - 1) ^ d := by rfl

@[simp] lemma powerShift_apply_one (d : ℕ) (x : ℕ+ → ℂ) : powerShift d x 1 = 0 := by rfl

lemma powerShift_apply_of_two_le (d : ℕ) (x : ℕ+ → ℂ) {i : ℕ+} (hi : 2 ≤ (i : ℕ)) :
    powerShift d x i = seqAtZero x ((i : ℕ) - 1) ^ d := by
  rw [powerShift_apply, ite_eq_right_iff.mpr fun h ↦ by omega]

lemma powerShift_apply_eq_seqAtZero_pow {d : ℕ} (hd : 1 ≤ d) (x : ℕ+ → ℂ) (i : ℕ+) :
    powerShift d x i = seqAtZero x ((i : ℕ) - 1) ^ d := by
  rw [powerShift_apply]; split_ifs with hi <;> [simp [hi, zero_pow (by omega : d ≠ 0)]; rfl]

lemma powerShift_smul (d : ℕ) (c : ℂ) (x : ℕ+ → ℂ) :
    powerShift d (c • x) = (c ^ d) • powerShift d x := by
  ext i; change powerShift d (c • x) i = c ^ d * powerShift d x i
  rw [powerShift_apply, powerShift_apply]; split_ifs <;> simp [mul_pow]

@[simp] lemma powerShift_zero_seq {d : ℕ} (hd : 1 ≤ d) : powerShift d (0 : ℕ+ → ℂ) = 0 := by
  ext i; change powerShift d 0 i = 0
  rw [powerShift_apply_eq_seqAtZero_pow hd, seqAtZero_zero_seq, zero_pow (by omega : d ≠ 0)]

/-- Sequence Koch map $F_{k,m} = \pi_{k,m} \circ \mathcal{Q} \colon \mathcal{E} \to \mathcal{E}$.
-/
noncomputable def kochSeqMap (d : ℕ) (β : ℂ) (k : ℕ) (m : ℕ+) (x : ℕ+ → ℂ) : ℕ+ → ℂ :=
  projHyper β k m (powerShift d x)

lemma kochSeqMap_def (d : ℕ) (β : ℂ) (k : ℕ) (m : ℕ+) :
    kochSeqMap d β k m = fun x ↦ projHyper β k m (powerShift d x) := by rfl

lemma kochSeqMap_apply (d : ℕ) (β : ℂ) (k : ℕ) (m : ℕ+) (x : ℕ+ → ℂ) :
    kochSeqMap d β k m x = projHyper β k m (powerShift d x) := by rfl

theorem kochSeqMap_apply_one {d : ℕ} (hd : 1 ≤ d) (β : ℂ) (k : ℕ) (m : ℕ+) (x : ℕ+ → ℂ) :
    kochSeqMap d β k m x 1 =
      if k = 0 then -seqAtZero x ((m : ℕ) - 1) ^ d
      else -(β * seqAtZero x (k + (m : ℕ) - 1) ^ d - seqAtZero x (k - 1) ^ d) / (β - 1) := by
  rw [kochSeqMap_apply, projHyper_apply, powerShift_apply_one, zero_sub, projHyperShift_def]
  split_ifs with hk
  · subst hk; rw [powerShift_apply_eq_seqAtZero_pow hd]
  · let ik : ℕ+ := ⟨k, Nat.pos_of_ne_zero hk⟩
    have h1 : seqAtZero (powerShift d x) (k + (m : ℕ)) = powerShift d x (ik + m) :=
      seqAtZero_pnat _ (ik + m)
    have h2 : seqAtZero (powerShift d x) k = powerShift d x ik := seqAtZero_pnat _ ik
    rw [h1, h2, powerShift_apply_eq_seqAtZero_pow hd, powerShift_apply_eq_seqAtZero_pow hd,
      neg_div]
    rfl

lemma kochSeqMap_mem_hyperSubspace (d : ℕ) {β : ℂ} (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+)
    (x : ℕ+ → ℂ) : kochSeqMap d β k m x ∈ hyperSubspace β k m :=
  projHyper_mem_hyperSubspace hβ1 k m (powerShift d x)

lemma kochSeqMap_apply_of_two_le (d : ℕ) (β : ℂ) (k : ℕ) (m : ℕ+) (x : ℕ+ → ℂ)
    {i : ℕ+} (hi : 2 ≤ (i : ℕ)) :
    kochSeqMap d β k m x i = seqAtZero x ((i : ℕ) - 1) ^ d + kochSeqMap d β k m x 1 := by
  rw [kochSeqMap_apply, projHyper_apply, projHyper_apply, powerShift_apply_of_two_le d x hi,
    powerShift_apply_one, zero_sub, sub_eq_add_neg]

lemma kochSeqMap_apply_eq_add_one {d : ℕ} (hd : 1 ≤ d) (β : ℂ) (k : ℕ) (m : ℕ+)
    (x : ℕ+ → ℂ) (i : ℕ+) :
    kochSeqMap d β k m x i = seqAtZero x ((i : ℕ) - 1) ^ d + kochSeqMap d β k m x 1 := by
  by_cases hi : (i : ℕ) = 1
  · rw [show i = 1 from Subtype.ext hi]; simp [zero_pow (by omega : d ≠ 0)]
  · exact kochSeqMap_apply_of_two_le d β k m x (by have := i.pos; omega)

/-- Explicit characterization of $F_{k,m}(x) = y$. -/
theorem kochSeqMap_eq_iff {d : ℕ} {β : ℂ} (hβ0 : β ≠ 0) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) (x y : ℕ+ → ℂ) :
    kochSeqMap d β k m x = y ↔
      β * seqAtZero y (k + (m : ℕ)) - seqAtZero y k = 0 ∧
        ∀ i : ℕ+, 2 ≤ (i : ℕ) → y i = seqAtZero x ((i : ℕ) - 1) ^ d + y 1 := by
  constructor
  · rintro rfl
    exact ⟨mem_hyperSubspace_iff.mp (kochSeqMap_mem_hyperSubspace d hβ1 k m x),
      fun i hi ↦ kochSeqMap_apply_of_two_le d β k m x hi⟩
  · rintro ⟨hyH, hyi⟩
    have hconst : y - powerShift d x ∈ constSubspace := by
      rw [mem_constSubspace_iff_forall_eq_one]; intro i
      by_cases hi1 : (i : ℕ) = 1
      · rw [show i = 1 from Subtype.ext hi1]
      · have hi2 : 2 ≤ (i : ℕ) := by have := i.pos; omega
        simp [Pi.sub_apply, powerShift_apply_of_two_le d x hi2, hyi i hi2]
    have hker : projHyper β k m (y - powerShift d x) = 0 := by
      rw [← LinearMap.mem_ker, ker_projHyper hβ1]; exact hconst
    rw [map_sub, projHyper_eq_self_of_mem hβ0 (mem_hyperSubspace_iff.mpr hyH),
      sub_eq_zero] at hker
    exact hker.symm

lemma kochSeqMap_smul (d : ℕ) (β : ℂ) (k : ℕ) (m : ℕ+) (c : ℂ) (x : ℕ+ → ℂ) :
    kochSeqMap d β k m (c • x) = (c ^ d) • kochSeqMap d β k m x := by
  rw [kochSeqMap_apply, powerShift_smul, map_smul, kochSeqMap_apply]

end SequenceMaps

/-! ### Preperiodic subspaces $\mathcal{P}_{k,m}$, moduli subspaces $\mathcal{M}_{k,m}$, and
restricted maps -/

section ModuliSubspace

/-- Subspace $\mathcal{P}_{k,m} = \{x \in \mathcal{E} \mid \forall i \ge k + 1, x_{i+m} = x_i\}$.
-/
def preperSubspace (k : ℕ) (m : ℕ+) : Submodule ℂ (ℕ+ → ℂ) where
  carrier := {x | ∀ i : ℕ+, k + 1 ≤ (i : ℕ) → x (i + m) = x i}
  add_mem' {x y} hx hy i hi := by
    change x (i + m) + y (i + m) = x i + y i; rw [hx i hi, hy i hi]
  zero_mem' _ _ := rfl
  smul_mem' c {x} hx i hi := by change c * x (i + m) = c * x i; rw [hx i hi]

@[simp] lemma mem_preperSubspace_iff {k : ℕ} {m : ℕ+} {x : ℕ+ → ℂ} :
    x ∈ preperSubspace k m ↔ ∀ i : ℕ+, k + 1 ≤ (i : ℕ) → x (i + m) = x i := by rfl

lemma seqAtZero_add_mul_of_mem_preperSubspace {k : ℕ} {m : ℕ+} {x : ℕ+ → ℂ}
    (hx : x ∈ preperSubspace k m) {n : ℕ} (hn : k + 1 ≤ n) (t : ℕ) :
    seqAtZero x (n + t * (m : ℕ)) = seqAtZero x n := by
  rw [mem_preperSubspace_iff] at hx
  induction t with
  | zero => simp
  | succ t ih =>
    let j : ℕ+ := ⟨n + t * (m : ℕ), Nat.add_pos_left (by omega) _⟩
    have hj_val : (j : ℕ) = n + t * (m : ℕ) := rfl
    have hstep : n + (t + 1) * (m : ℕ) = ((j + m : ℕ+) : ℕ) := by rw [PNat.add_coe, hj_val]; ring
    rw [hstep, seqAtZero_pnat, hx j (by rw [hj_val]; omega), ← seqAtZero_pnat x j, hj_val, ih]

private def preperIdxNat (k m n : ℕ) : ℕ :=
  if n ≤ k then n - 1 else k + (n - (k + 1)) % m

private lemma preperIdxNat_lt (k : ℕ) (m : ℕ+) (i : ℕ+) :
    preperIdxNat k m i < k + (m : ℕ) := by
  simp only [preperIdxNat]
  split_ifs with h
  · have := i.pos; omega
  · have := Nat.mod_lt ((i : ℕ) - (k + 1)) m.pos; omega

private def preperIdx (k : ℕ) (m : ℕ+) (i : ℕ+) : Fin (k + (m : ℕ)) :=
  ⟨preperIdxNat k m i, preperIdxNat_lt k m i⟩

private lemma preperIdx_succ_eq (k : ℕ) (m : ℕ+) (r : Fin (k + (m : ℕ))) :
    preperIdx k m ⟨r.1 + 1, Nat.succ_pos r.1⟩ = r := by
  ext; change preperIdxNat k m (r.1 + 1) = r.1
  simp only [preperIdxNat]
  split_ifs with h
  · omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

private lemma preperIdx_add_period (k : ℕ) (m : ℕ+) {i : ℕ+} (hi : k + 1 ≤ (i : ℕ)) :
    preperIdx k m (i + m) = preperIdx k m i := by
  ext; change preperIdxNat k m ((i : ℕ) + (m : ℕ)) = preperIdxNat k m i
  simp only [preperIdxNat]
  rw [ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega,
    show (i : ℕ) + (m : ℕ) - (k + 1) = ((i : ℕ) - (k + 1)) + (m : ℕ) by omega, Nat.add_mod_right]

private lemma apply_eq_apply_preperIdx {k : ℕ} {m : ℕ+} {x : ℕ+ → ℂ}
    (hx : x ∈ preperSubspace k m) (i : ℕ+) :
    x i = x ⟨(preperIdx k m i).1 + 1, Nat.succ_pos _⟩ := by
  by_cases hik : (i : ℕ) ≤ k
  · congr 1; apply Subtype.ext
    change (i : ℕ) = preperIdxNat k m i + 1
    simp only [preperIdxNat, hik, ↓reduceIte]; have := i.pos; omega
  · have hdecomp : (i : ℕ) =
        (k + 1 + ((i : ℕ) - (k + 1)) % (m : ℕ)) + (((i : ℕ) - (k + 1)) / (m : ℕ)) * (m : ℕ) := by
      have hdiv := Nat.div_add_mod ((i : ℕ) - (k + 1)) (m : ℕ)
      have hcomm := Nat.mul_comm (m : ℕ) (((i : ℕ) - (k + 1)) / (m : ℕ))
      omega
    have hseq := seqAtZero_add_mul_of_mem_preperSubspace hx
      (n := k + 1 + ((i : ℕ) - (k + 1)) % (m : ℕ)) (by omega) (((i : ℕ) - (k + 1)) / (m : ℕ))
    rw [← hdecomp, seqAtZero_pnat, seqAtZero_of_pos x (Nat.pos_of_ne_zero (by omega))] at hseq
    rw [hseq]; congr 1; apply Subtype.ext
    change k + 1 + ((i : ℕ) - (k + 1)) % (m : ℕ) = preperIdxNat k m i + 1
    simp only [preperIdxNat, hik, ↓reduceIte]; omega

/-- Coordinate isomorphism $\mathcal{P}_{k,m} \simeq_{\mathbb{C}} \mathbb{C}^{k+m}$. -/
def preperCoordEquiv (k : ℕ) (m : ℕ+) :
    ↥(preperSubspace k m) ≃ₗ[ℂ] (Fin (k + (m : ℕ)) → ℂ) where
  toFun x r := (x : ℕ+ → ℂ) ⟨r.1 + 1, Nat.succ_pos r.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨fun i ↦ f (preperIdx k m i),
    mem_preperSubspace_iff.mpr fun _ hi ↦ congrArg f (preperIdx_add_period k m hi)⟩
  left_inv x := Subtype.ext (funext fun i ↦ (apply_eq_apply_preperIdx x.2 i).symm)
  right_inv f := funext fun r ↦ congrArg f (preperIdx_succ_eq k m r)

@[simp] lemma preperCoordEquiv_apply (k : ℕ) (m : ℕ+) (x : ↥(preperSubspace k m))
    (r : Fin (k + (m : ℕ))) :
    preperCoordEquiv k m x r = (x : ℕ+ → ℂ) ⟨r.1 + 1, Nat.succ_pos r.1⟩ := by rfl

scoped instance instFiniteDimensionalPreperSubspace (k : ℕ) (m : ℕ+) :
    FiniteDimensional ℂ ↥(preperSubspace k m) :=
  Module.Finite.equiv (preperCoordEquiv k m).symm

theorem finrank_preperSubspace (k : ℕ) (m : ℕ+) :
    Module.finrank ℂ ↥(preperSubspace k m) = k + (m : ℕ) := by
  rw [(preperCoordEquiv k m).finrank_eq, Module.finrank_fin_fun]

/-- Moduli subspace $\mathcal{M}_{k,m} = \mathcal{P}_{k,m} \cap \mathcal{H}_{k,m}$. -/
def moduliSubspace (β : ℂ) (k : ℕ) (m : ℕ+) : Submodule ℂ (ℕ+ → ℂ) :=
  preperSubspace k m ⊓ hyperSubspace β k m

lemma moduliSubspace_def (β : ℂ) (k : ℕ) (m : ℕ+) :
    moduliSubspace β k m = preperSubspace k m ⊓ hyperSubspace β k m := by rfl

@[simp] lemma mem_moduliSubspace_iff {β : ℂ} {k : ℕ} {m : ℕ+} {x : ℕ+ → ℂ} :
    x ∈ moduliSubspace β k m ↔ x ∈ preperSubspace k m ∧ x ∈ hyperSubspace β k m := by rfl

lemma moduliSubspace_le_preperSubspace (β : ℂ) (k : ℕ) (m : ℕ+) :
    moduliSubspace β k m ≤ preperSubspace k m := by rw [moduliSubspace_def]; exact inf_le_left

lemma moduliSubspace_le_hyperSubspace (β : ℂ) (k : ℕ) (m : ℕ+) :
    moduliSubspace β k m ≤ hyperSubspace β k m := by rw [moduliSubspace_def]; exact inf_le_right

scoped instance instFiniteDimensionalModuliSubspace (β : ℂ) (k : ℕ) (m : ℕ+) :
    FiniteDimensional ℂ ↥(moduliSubspace β k m) :=
  Module.Finite.of_injective
    (Submodule.inclusion (moduliSubspace_le_preperSubspace β k m))
    (Submodule.inclusion_injective _)

/-- Truncation linear map from `moduliSubspace β k m` to its first $k + m$ entries. -/
@[expose] def moduliTruncLinear (β : ℂ) (k : ℕ) (m : ℕ+) :
    ↥(moduliSubspace β k m) →ₗ[ℂ] (Fin (k + (m : ℕ)) → ℂ) where
  toFun x r := (x : ℕ+ → ℂ) ⟨r.1 + 1, Nat.succ_pos r.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma moduliTruncLinear_apply (β : ℂ) (k : ℕ) (m : ℕ+)
    (x : ↥(moduliSubspace β k m)) (r : Fin (k + (m : ℕ))) :
    moduliTruncLinear β k m x r = (x : ℕ+ → ℂ) ⟨r.1 + 1, Nat.succ_pos r.1⟩ := by rfl

lemma injective_moduliTruncLinear (β : ℂ) (k : ℕ) (m : ℕ+) :
    Function.Injective (moduliTruncLinear β k m) := by
  intro x y hxy; ext i
  rw [apply_eq_apply_preperIdx (mem_moduliSubspace_iff.mp x.2).1 i,
    apply_eq_apply_preperIdx (mem_moduliSubspace_iff.mp y.2).1 i]
  exact congrFun hxy (preperIdx k m i)

lemma moduliSubspace_uniformity_eq (β : ℂ) (k : ℕ) (m : ℕ+) :
    @uniformity ↥(moduliSubspace β k m) inferInstance =
      @uniformity ↥(moduliSubspace β k m)
        (NormedAddCommGroup.induced ↥(moduliSubspace β k m) (Fin (k + (m : ℕ)) → ℂ)
          (moduliTruncLinear β k m) (injective_moduliTruncLinear β k m)).toUniformSpace := by
  let f := moduliTruncLinear β k m
  let proj : (ℕ+ → ℂ) → (Fin (k + (m : ℕ)) → ℂ) := fun g r ↦ g ⟨r.1 + 1, Nat.succ_pos r.1⟩
  let extF : (Fin (k + (m : ℕ)) → ℂ) → (ℕ+ → ℂ) := fun g i ↦ g (preperIdx k m i)
  have hproj : UniformContinuous proj :=
    uniformContinuous_pi.mpr fun r ↦ Pi.uniformContinuous_proj _ _
  have hext : UniformContinuous extF :=
    uniformContinuous_pi.mpr fun i ↦ Pi.uniformContinuous_proj _ _
  have hf_eq : (⇑f : ↥(moduliSubspace β k m) → _) = proj ∘ Subtype.val := rfl
  have hval_eq : (Subtype.val : ↥(moduliSubspace β k m) → _) = extF ∘ ⇑f :=
    funext fun x ↦ funext fun i ↦ apply_eq_apply_preperIdx (mem_moduliSubspace_iff.mp x.2).1 i
  change Filter.comap (Prod.map Subtype.val Subtype.val) (uniformity (ℕ+ → ℂ)) =
    Filter.comap (Prod.map ⇑f ⇑f) (uniformity (Fin (k + (m : ℕ)) → ℂ))
  apply le_antisymm
  · rw [hf_eq, ← Prod.map_comp_map, ← Filter.comap_comap]
    exact Filter.comap_mono hproj.le_comap
  · rw [hval_eq, ← Prod.map_comp_map, ← Filter.comap_comap]
    exact Filter.comap_mono hext.le_comap

lemma moduliSubspace_isBounded_iff (β : ℂ) (k : ℕ) (m : ℕ+)
    (s : Set ↥(moduliSubspace β k m)) :
    @Bornology.IsBounded _ (inferInstance : Bornology ↥(moduliSubspace β k m)) s ↔
      @Bornology.IsBounded _
        (((NormedAddCommGroup.induced ↥(moduliSubspace β k m) (Fin (k + (m : ℕ)) → ℂ)
          (moduliTruncLinear β k m)
          (injective_moduliTruncLinear β k m)).toMetricSpace.replaceUniformity
            (moduliSubspace_uniformity_eq β k m)).toBornology) s := by
  let f := moduliTruncLinear β k m
  change @Bornology.IsBounded _ (Bornology.induced Subtype.val) s ↔
    @Bornology.IsBounded _ (Bornology.induced ⇑f) s
  rw [@Bornology.isBounded_induced _ _ _ Subtype.val s,
    @Bornology.isBounded_induced _ _ _ ⇑f s,
    ← Bornology.forall_isBounded_image_eval_iff, ← Bornology.forall_isBounded_image_eval_iff]
  simp only [Set.image_image]
  exact ⟨fun h r ↦ h ⟨r.1 + 1, Nat.succ_pos r.1⟩, fun h i ↦ by
    have heq : (fun x : ↥(moduliSubspace β k m) ↦ (x : ℕ+ → ℂ) i) =
        fun x ↦ f x (preperIdx k m i) :=
      funext fun x ↦ apply_eq_apply_preperIdx (mem_moduliSubspace_iff.mp x.2).1 i
    simpa [heq] using h (preperIdx k m i)⟩

lemma moduliSubspace_dist_eq (β : ℂ) (k : ℕ) (m : ℕ+)
    (x y : ↥(moduliSubspace β k m)) :
    dist (moduliTruncLinear β k m x) (moduliTruncLinear β k m y) =
      ‖moduliTruncLinear β k m (-x + y)‖ := by
  rw [dist_eq_norm_neg_add, map_add, map_neg]

lemma moduliSubspace_norm_smul_le (β : ℂ) (k : ℕ) (m : ℕ+)
    (c : ℂ) (x : ↥(moduliSubspace β k m)) :
    ‖moduliTruncLinear β k m (c • x)‖ ≤ ‖c‖ * ‖moduliTruncLinear β k m x‖ := by
  rw [map_smul]; exact norm_smul_le c _

/-- Canonical `NormedAddCommGroup` structure on `↥(moduliSubspace β k m)`. -/
noncomputable scoped instance instNormedAddCommGroupModuliSubspace
    (β : ℂ) (k : ℕ) (m : ℕ+) : NormedAddCommGroup ↥(moduliSubspace β k m) :=
  { toAddCommGroup := inferInstance
    toMetricSpace :=
      ((NormedAddCommGroup.induced ↥(moduliSubspace β k m) (Fin (k + (m : ℕ)) → ℂ)
        (moduliTruncLinear β k m)
        (injective_moduliTruncLinear β k m)).toMetricSpace.replaceUniformity
          (moduliSubspace_uniformity_eq β k m)).replaceBornology
            (moduliSubspace_isBounded_iff β k m)
    norm := fun x ↦ ‖moduliTruncLinear β k m x‖
    dist_eq := moduliSubspace_dist_eq β k m }

/-- Canonical `NormedSpace ℂ` structure on `↥(moduliSubspace β k m)`. -/
noncomputable scoped instance instNormedSpaceModuliSubspace
    (β : ℂ) (k : ℕ) (m : ℕ+) : NormedSpace ℂ ↥(moduliSubspace β k m) :=
  { (inferInstance : Module ℂ ↥(moduliSubspace β k m)) with
    norm_smul_le := moduliSubspace_norm_smul_le β k m }

private noncomputable def moduliCoordExt (β : ℂ) (k : ℕ) (m : ℕ+)
    (c : Fin (k + (m : ℕ) - 1) → ℂ) : Fin (k + (m : ℕ)) → ℂ :=
  fun r ↦ if hr : r.1 < k + (m : ℕ) - 1 then c ⟨r.1, hr⟩ else β⁻¹ * tupleAtZero c k

private lemma moduliCoordExt_mem (β : ℂ) (hβ0 : β ≠ 0) (k : ℕ) (m : ℕ+)
    (c : Fin (k + (m : ℕ) - 1) → ℂ) :
    ((preperCoordEquiv k m).symm (moduliCoordExt β k m c) : ℕ+ → ℂ) ∈ moduliSubspace β k m := by
  let y := (preperCoordEquiv k m).symm (moduliCoordExt β k m c)
  rw [mem_moduliSubspace_iff]; refine ⟨y.2, ?_⟩
  rw [mem_hyperSubspace_iff]
  have hkm : 0 < k + (m : ℕ) := Nat.add_pos_right _ m.pos
  let rlast : Fin (k + (m : ℕ)) := ⟨k + (m : ℕ) - 1, by have := m.pos; omega⟩
  have hlast : (y : ℕ+ → ℂ) ⟨k + (m : ℕ), hkm⟩ = β⁻¹ * tupleAtZero c k := by
    have hr := congrFun ((preperCoordEquiv k m).apply_symm_apply (moduliCoordExt β k m c)) rlast
    rw [preperCoordEquiv_apply] at hr
    have hp : (⟨rlast.1 + 1, Nat.succ_pos _⟩ : ℕ+) = ⟨k + (m : ℕ), hkm⟩ :=
      Subtype.ext (show k + (m : ℕ) - 1 + 1 = k + (m : ℕ) by have := m.pos; omega)
    rw [← hp, hr]; simp [moduliCoordExt, rlast]
  rw [seqAtZero_of_pos _ hkm, hlast]
  by_cases hk : k = 0
  · subst hk; simp
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    have hklt : k - 1 < k + (m : ℕ) - 1 := by have := m.pos; omega
    let rk : Fin (k + (m : ℕ)) := ⟨k - 1, by have := m.pos; omega⟩
    have hvalk : (y : ℕ+ → ℂ) ⟨k, hkpos⟩ = tupleAtZero c k := by
      have hr := congrFun ((preperCoordEquiv k m).apply_symm_apply (moduliCoordExt β k m c)) rk
      rw [preperCoordEquiv_apply] at hr
      have hp : (⟨rk.1 + 1, Nat.succ_pos _⟩ : ℕ+) = ⟨k, hkpos⟩ :=
        Subtype.ext (show k - 1 + 1 = k by omega)
      rw [← hp, hr, tupleAtZero_of_bounds c (by omega) (by have := m.pos; omega)]
      simp [moduliCoordExt, rk, hklt]
    rw [seqAtZero_of_pos _ hkpos, hvalk, ← mul_assoc, mul_inv_cancel₀ hβ0, one_mul, sub_self]

/-- Coordinate linear isomorphism $i_{k,m} \colon \mathcal{M}_{k,m} \xrightarrow{\sim}
\mathbb{C}^{k+m-1}$ when $\beta \ne 0$. -/
noncomputable def moduliCoordEquiv (β : ℂ) (hβ0 : β ≠ 0) (k : ℕ) (m : ℕ+) :
    ↥(moduliSubspace β k m) ≃ₗ[ℂ] (Fin (k + (m : ℕ) - 1) → ℂ) where
  toFun x r := (x : ℕ+ → ℂ) ⟨r.1 + 1, Nat.succ_pos r.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ⟨(preperCoordEquiv k m).symm (moduliCoordExt β k m c),
    moduliCoordExt_mem β hβ0 k m c⟩
  left_inv x := by
    apply injective_moduliTruncLinear β k m; ext r
    rw [moduliTruncLinear_apply, moduliTruncLinear_apply]
    let c₀ : Fin (k + (m : ℕ) - 1) → ℂ := fun j ↦ (x : ℕ+ → ℂ) ⟨j.1 + 1, Nat.succ_pos j.1⟩
    have hr := congrFun ((preperCoordEquiv k m).apply_symm_apply (moduliCoordExt β k m c₀)) r
    rw [preperCoordEquiv_apply] at hr; rw [hr]
    by_cases hlt : r.1 < k + (m : ℕ) - 1
    · simp [moduliCoordExt, hlt, c₀]
    · simp only [moduliCoordExt, hlt, ↓reduceDIte]
      have hxH := mem_hyperSubspace_iff.mp (mem_moduliSubspace_iff.mp x.2).2
      have hkm : 0 < k + (m : ℕ) := Nat.add_pos_right _ m.pos
      let ikm : ℕ+ := ⟨k + (m : ℕ), hkm⟩
      have hp : (⟨r.1 + 1, Nat.succ_pos r.1⟩ : ℕ+) = ikm :=
        Subtype.ext (show r.1 + 1 = k + (m : ℕ) by have := r.2; have := m.pos; omega)
      have hikm : (x : ℕ+ → ℂ) ikm = seqAtZero (x : ℕ+ → ℂ) (k + (m : ℕ)) :=
        (seqAtZero_pnat (x : ℕ+ → ℂ) ikm).symm
      rw [hp, hikm]
      have hsol : seqAtZero (x : ℕ+ → ℂ) (k + (m : ℕ)) = β⁻¹ * seqAtZero (x : ℕ+ → ℂ) k := by
        rw [← sub_eq_zero.mp hxH, ← mul_assoc, inv_mul_cancel₀ hβ0, one_mul]
      rw [hsol]; congr 1
      by_cases hk : k = 0
      · subst hk; simp
      · rw [tupleAtZero_of_bounds _ (by omega) (by have := m.pos; omega),
          seqAtZero_of_pos _ (Nat.pos_of_ne_zero hk)]
        exact congrArg (x : ℕ+ → ℂ) (Subtype.ext (show k - 1 + 1 = k by omega))
  right_inv c := by
    ext r
    have hr := congrFun ((preperCoordEquiv k m).apply_symm_apply (moduliCoordExt β k m c))
      ⟨r.1, by omega⟩
    rw [preperCoordEquiv_apply] at hr
    simpa [moduliCoordExt, r.2] using hr

@[simp] lemma moduliCoordEquiv_apply (β : ℂ) (hβ0 : β ≠ 0) (k : ℕ) (m : ℕ+)
    (x : ↥(moduliSubspace β k m)) (r : Fin (k + (m : ℕ) - 1)) :
    moduliCoordEquiv β hβ0 k m x r = (x : ℕ+ → ℂ) ⟨r.1 + 1, Nat.succ_pos r.1⟩ := by rfl

lemma tupleAtZero_moduliCoordEquiv (β : ℂ) (hβ0 : β ≠ 0) (k : ℕ) (m : ℕ+)
    (x : ↥(moduliSubspace β k m)) {idx : ℕ} (hidx : idx ≤ k + (m : ℕ) - 1) :
    tupleAtZero (moduliCoordEquiv β hβ0 k m x) idx = seqAtZero (x : ℕ+ → ℂ) idx := by
  rcases eq_or_ne idx 0 with rfl | h0
  · simp
  · rw [tupleAtZero_of_bounds _ (by omega) hidx, moduliCoordEquiv_apply,
      seqAtZero_of_pos _ (Nat.pos_of_ne_zero h0)]
    exact congrArg (x : ℕ+ → ℂ) (Subtype.ext (show idx - 1 + 1 = idx by omega))

/-- Continuous linear equivalence $i_{k,m} \colon \mathcal{M}_{k,m} \simeq_L \mathbb{C}^{k+m-1}$.
-/
noncomputable def moduliCoordCLE (β : ℂ) (hβ0 : β ≠ 0) (k : ℕ) (m : ℕ+) :
    ↥(moduliSubspace β k m) ≃L[ℂ] (Fin (k + (m : ℕ) - 1) → ℂ) :=
  (moduliCoordEquiv β hβ0 k m).toContinuousLinearEquiv

@[simp] lemma moduliCoordCLE_apply (β : ℂ) (hβ0 : β ≠ 0) (k : ℕ) (m : ℕ+)
    (x : ↥(moduliSubspace β k m)) (r : Fin (k + (m : ℕ) - 1)) :
    moduliCoordCLE β hβ0 k m x r = (x : ℕ+ → ℂ) ⟨r.1 + 1, Nat.succ_pos r.1⟩ := by rfl

@[simp] lemma moduliCoordCLE_toLinearEquiv (β : ℂ) (hβ0 : β ≠ 0) (k : ℕ) (m : ℕ+) :
    (moduliCoordCLE β hβ0 k m).toLinearEquiv = moduliCoordEquiv β hβ0 k m := by rfl

theorem finrank_moduliSubspace {β : ℂ} (hβ0 : β ≠ 0) (k : ℕ) (m : ℕ+) :
    Module.finrank ℂ ↥(moduliSubspace β k m) = k + (m : ℕ) - 1 := by
  rw [(moduliCoordEquiv β hβ0 k m).finrank_eq, Module.finrank_fin_fun]

lemma rootOfUnity_ne_zero {d : ℕ} (hd : 1 ≤ d) {β : ℂ} (hβd : β ^ d = 1) : β ≠ 0 := by
  rintro rfl; rw [zero_pow (by omega : d ≠ 0)] at hβd; exact zero_ne_one hβd

theorem mapsTo_kochSeqMap_moduliSubspace {d : ℕ} (hd : 1 ≤ d) {β : ℂ} (hβd : β ^ d = 1)
    (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) :
    MapsTo (kochSeqMap d β k m) (moduliSubspace β k m) (moduliSubspace β k m) := by
  intro x hx
  rw [SetLike.mem_coe, mem_moduliSubspace_iff] at hx ⊢
  rcases hx with ⟨hxP, hxH⟩
  refine ⟨mem_preperSubspace_iff.mpr ?_, kochSeqMap_mem_hyperSubspace d hβ1 k m x⟩
  intro i hi
  rw [kochSeqMap_apply_eq_add_one hd β k m x (i + m), kochSeqMap_apply_eq_add_one hd β k m x i,
    PNat.add_coe]
  congr 1
  by_cases hik : (i : ℕ) = k + 1
  · rw [show (i : ℕ) + (m : ℕ) - 1 = k + (m : ℕ) by omega, show (i : ℕ) - 1 = k by omega,
      ← sub_eq_zero.mp (mem_hyperSubspace_iff.mp hxH), mul_pow, hβd, one_mul]
  · let j : ℕ+ := ⟨(i : ℕ) - 1, by omega⟩
    have hj1 : (i : ℕ) + (m : ℕ) - 1 = ((j + m : ℕ+) : ℕ) := by
      rw [PNat.add_coe]; change (i : ℕ) + (m : ℕ) - 1 = (i : ℕ) - 1 + (m : ℕ); omega
    have hj2 : (i : ℕ) - 1 = (j : ℕ) := rfl
    rw [hj1, hj2, seqAtZero_pnat, seqAtZero_pnat,
      (mem_preperSubspace_iff.mp hxP) j (by change k + 1 ≤ (i : ℕ) - 1; omega)]

/-- Restricted moduli map $F_{k,m} \colon \mathcal{M}_{k,m} \to \mathcal{M}_{k,m}$. -/
noncomputable def moduliMap (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) (x : ↥(moduliSubspace β k m)) : ↥(moduliSubspace β k m) :=
  ⟨kochSeqMap d β k m x, mapsTo_kochSeqMap_moduliSubspace (by omega) hβd hβ1 k m x.2⟩

lemma moduliMap_def (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) (x : ↥(moduliSubspace β k m)) :
    moduliMap d β hd hβd hβ1 k m x =
      ⟨kochSeqMap d β k m x, mapsTo_kochSeqMap_moduliSubspace (by omega) hβd hβ1 k m x.2⟩ := by
  rfl

@[simp] lemma coe_moduliMap_apply (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) (x : ↥(moduliSubspace β k m)) :
    (moduliMap d β hd hβd hβ1 k m x : ℕ+ → ℂ) = kochSeqMap d β k m x := by rfl

@[simp] lemma coe_iterate_moduliMap_apply (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1)
    (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) (n : ℕ) (x : ↥(moduliSubspace β k m)) :
    (((moduliMap d β hd hβd hβ1 k m)^[n] x : ↥(moduliSubspace β k m)) : ℕ+ → ℂ) =
      (kochSeqMap d β k m)^[n] (x : ℕ+ → ℂ) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [iterate_succ_apply, ih]

theorem moduliMap_smul (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) (c : ℂ) (x : ↥(moduliSubspace β k m)) :
    moduliMap d β hd hβd hβ1 k m (c • x) = (c ^ d) • moduliMap d β hd hβd hβ1 k m x := by
  ext i
  rw [SetLike.val_smul, coe_moduliMap_apply, SetLike.val_smul, coe_moduliMap_apply]
  exact congrFun (kochSeqMap_smul d β k m c x) i

@[simp] theorem moduliMap_eq_zero_iff (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) (x : ↥(moduliSubspace β k m)) :
    moduliMap d β hd hβd hβ1 k m x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hker : powerShift d x ∈ LinearMap.ker (projHyper β k m) := congrArg Subtype.val h
    rw [ker_projHyper hβ1, mem_constSubspace_iff_forall_eq_one] at hker
    ext i
    let j : ℕ+ := ⟨(i : ℕ) + 1, Nat.succ_pos _⟩
    have hi := hker j
    have hge2 : 2 ≤ (j : ℕ) := by change 2 ≤ (i : ℕ) + 1; have := i.pos; omega
    have hjsub : (j : ℕ) - 1 = (i : ℕ) := rfl
    rw [powerShift_apply_one, powerShift_apply_of_two_le d x hge2, hjsub, seqAtZero_pnat,
      pow_eq_zero_iff (by omega : d ≠ 0)] at hi
    exact hi
  · rintro rfl; ext i
    simp [coe_moduliMap_apply, kochSeqMap_apply, powerShift_zero_seq (by omega : 1 ≤ d)]

theorem surjective_moduliMap (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) : Function.Surjective (moduliMap d β hd hβd hβ1 k m) := by
  have hβ0 : β ≠ 0 := rootOfUnity_ne_zero (by omega) hβd
  intro y
  rcases mem_moduliSubspace_iff.mp y.2 with ⟨hyP, hyH⟩
  have hroot : ∀ r : Fin (k + (m : ℕ) - 1),
      ∃ c : ℂ, c ^ d = (y : ℕ+ → ℂ) ⟨r.1 + 2, by omega⟩ - (y : ℕ+ → ℂ) 1 :=
    fun _ ↦ IsAlgClosed.exists_pow_nat_eq _ (by omega : 0 < d)
  choose c hc using hroot
  let x := (moduliCoordEquiv β hβ0 k m).symm c
  rcases mem_moduliSubspace_iff.mp x.2 with ⟨hxP, hxH⟩
  refine ⟨x, Subtype.ext ?_⟩
  rw [coe_moduliMap_apply, kochSeqMap_eq_iff hβ0 hβ1]
  refine ⟨mem_hyperSubspace_iff.mp hyH, ?_⟩
  have hbase : ∀ (n : ℕ) (hn2 : 2 ≤ n) (_ : n ≤ k + (m : ℕ)),
      (y : ℕ+ → ℂ) ⟨n, by omega⟩ = seqAtZero (x : ℕ+ → ℂ) (n - 1) ^ d + (y : ℕ+ → ℂ) 1 := by
    intro n hn2 hnk
    let r : Fin (k + (m : ℕ) - 1) := ⟨n - 2, by have := m.pos; omega⟩
    have hxr : seqAtZero (x : ℕ+ → ℂ) (n - 1) = c r := by
      have h1 := congrFun ((moduliCoordEquiv β hβ0 k m).apply_symm_apply c) r
      rw [moduliCoordEquiv_apply] at h1
      rw [seqAtZero_of_pos _ (by omega), ← h1]
      exact congrArg (x : ℕ+ → ℂ) (Subtype.ext (show n - 1 = n - 2 + 1 by omega))
    have hyr : (y : ℕ+ → ℂ) ⟨r.1 + 2, by omega⟩ = (y : ℕ+ → ℂ) ⟨n, by omega⟩ :=
      congrArg (y : ℕ+ → ℂ) (Subtype.ext (show n - 2 + 2 = n by omega))
    rw [hxr, hc r, hyr, sub_add_cancel]
  suffices hall : ∀ (n : ℕ) (hn : 2 ≤ n),
      (y : ℕ+ → ℂ) ⟨n, by omega⟩ = seqAtZero (x : ℕ+ → ℂ) (n - 1) ^ d + (y : ℕ+ → ℂ) 1 from
    fun ⟨n, hn⟩ hi ↦ hall n hi
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hi
    by_cases hle : n ≤ k + (m : ℕ)
    · exact hbase n hi hle
    · by_cases heq1 : n = k + (m : ℕ) + 1
      · subst heq1
        let ik1 : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
        have hy_per : (y : ℕ+ → ℂ) ⟨k + (m : ℕ) + 1, by omega⟩ = (y : ℕ+ → ℂ) ik1 := by
          rw [← (mem_preperSubspace_iff.mp hyP) ik1 le_rfl]
          exact congrArg (y : ℕ+ → ℂ)
            (Subtype.ext (show k + (m : ℕ) + 1 = k + 1 + (m : ℕ) by omega))
        have hx_pow : seqAtZero (x : ℕ+ → ℂ) (k + (m : ℕ) + 1 - 1) ^ d =
            seqAtZero (x : ℕ+ → ℂ) k ^ d := by
          rw [show k + (m : ℕ) + 1 - 1 = k + (m : ℕ) by omega,
            ← sub_eq_zero.mp (mem_hyperSubspace_iff.mp hxH), mul_pow, hβd, one_mul]
        rw [hy_per, hx_pow]
        by_cases hk : k = 0
        · subst hk; simp [ik1, zero_pow (by omega : d ≠ 0)]
        · exact hbase (k + 1) (by omega) (by have := m.pos; omega)
      · let j1 : ℕ+ := ⟨n - (m : ℕ), by omega⟩
        have hy_per : (y : ℕ+ → ℂ) ⟨n, by omega⟩ = (y : ℕ+ → ℂ) j1 := by
          rw [← (mem_preperSubspace_iff.mp hyP) j1 (by change k + 1 ≤ n - (m : ℕ); omega)]
          exact congrArg (y : ℕ+ → ℂ)
            (Subtype.ext (show n = n - (m : ℕ) + (m : ℕ) by omega))
        let j2 : ℕ+ := ⟨n - (m : ℕ) - 1, by omega⟩
        have hx_per : seqAtZero (x : ℕ+ → ℂ) (n - 1) =
            seqAtZero (x : ℕ+ → ℂ) (n - (m : ℕ) - 1) := by
          rw [seqAtZero_of_pos _ (by omega), seqAtZero_of_pos _ (by omega),
            ← (mem_preperSubspace_iff.mp hxP) j2 (by change k + 1 ≤ n - (m : ℕ) - 1; omega)]
          exact congrArg (x : ℕ+ → ℂ)
            (Subtype.ext (show n - 1 = n - (m : ℕ) - 1 + (m : ℕ) by omega))
        rw [hy_per, hx_per]
        exact ih (n - (m : ℕ)) (Nat.sub_lt (by omega) m.pos) (by omega)

@[simp] theorem range_moduliMap (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) : Set.range (moduliMap d β hd hβd hβ1 k m) = Set.univ :=
  (surjective_moduliMap d β hd hβd hβ1 k m).range_eq

theorem contDiff_moduliMap (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) : ContDiff ℂ ⊤ (moduliMap d β hd hβd hβ1 k m) := by
  have hβ0 : β ≠ 0 := rootOfUnity_ne_zero (by omega) hβd
  let e := moduliCoordCLE β hβ0 k m
  let coordMap : (Fin (k + (m : ℕ) - 1) → ℂ) → (Fin (k + (m : ℕ) - 1) → ℂ) :=
    fun c ↦ e (moduliMap d β hd hβd hβ1 k m (e.symm c))
  have hfactor : moduliMap d β hd hβd hβ1 k m = e.symm ∘ coordMap ∘ e := by
    ext x i; simp [coordMap]
  have hval : ∀ idx : ℕ, ContDiff ℂ ⊤
      (fun c : Fin (k + (m : ℕ) - 1) → ℂ ↦ seqAtZero (e.symm c : ℕ+ → ℂ) idx) := fun idx ↦ by
    rcases eq_or_ne idx 0 with rfl | h0
    · simpa using contDiff_const
    · let hlin : (Fin (k + (m : ℕ) - 1) → ℂ) →L[ℂ] ℂ :=
        (ContinuousLinearMap.proj (R := ℂ) (preperIdx k m ⟨idx, Nat.pos_of_ne_zero h0⟩)).comp
          ((moduliTruncLinear β k m).toContinuousLinearMap.comp e.symm.toContinuousLinearMap)
      have heq : (fun c : Fin (k + (m : ℕ) - 1) → ℂ ↦ seqAtZero (e.symm c : ℕ+ → ℂ) idx) =
          ⇑hlin := funext fun c ↦ by
        rw [seqAtZero_of_pos _ (Nat.pos_of_ne_zero h0)]
        exact apply_eq_apply_preperIdx (mem_moduliSubspace_iff.mp (e.symm c).2).1
          ⟨idx, Nat.pos_of_ne_zero h0⟩
      exact heq ▸ hlin.contDiff
  have hy1 : ContDiff ℂ ⊤
      (fun c : Fin (k + (m : ℕ) - 1) → ℂ ↦ kochSeqMap d β k m (e.symm c) 1) := by
    by_cases hk : k = 0
    · have heq : (fun c ↦ kochSeqMap d β k m (e.symm c) 1) =
          fun c ↦ -seqAtZero (e.symm c : ℕ+ → ℂ) ((m : ℕ) - 1) ^ d := by
        ext c; simp [kochSeqMap_apply_one (by omega : 1 ≤ d), hk]
      exact heq ▸ ((hval _).pow d).neg
    · have heq : (fun c ↦ kochSeqMap d β k m (e.symm c) 1) =
          fun c ↦ -(β * seqAtZero (e.symm c : ℕ+ → ℂ) (k + (m : ℕ) - 1) ^ d -
            seqAtZero (e.symm c : ℕ+ → ℂ) (k - 1) ^ d) * (β - 1)⁻¹ := by
        ext c; simp [kochSeqMap_apply_one (by omega : 1 ≤ d), hk, div_eq_mul_inv]
      exact heq ▸ (((contDiff_const.mul ((hval _).pow d)).sub ((hval _).pow d)).neg).mul
        contDiff_const
  have hcoord : ContDiff ℂ ⊤ coordMap := by
    rw [contDiff_pi]; intro r
    have hfun : (fun c ↦ coordMap c r) = fun c ↦
        seqAtZero (e.symm c : ℕ+ → ℂ) r.1 ^ d + kochSeqMap d β k m (e.symm c) 1 := by
      ext c
      change e (moduliMap d β hd hβd hβ1 k m (e.symm c)) r = _
      rw [moduliCoordCLE_apply, coe_moduliMap_apply,
        kochSeqMap_apply_eq_add_one (by omega : 1 ≤ d) β k m (e.symm c)
          ⟨r.1 + 1, Nat.succ_pos r.1⟩]
      rfl
    exact hfun ▸ ((hval r.1).pow d).add hy1
  rw [hfactor]
  exact e.symm.contDiff.comp (hcoord.comp e.contDiff)

theorem differentiable_moduliMap (d : ℕ) (β : ℂ) (hd : 2 ≤ d) (hβd : β ^ d = 1) (hβ1 : β ≠ 1)
    (k : ℕ) (m : ℕ+) : Differentiable ℂ (moduliMap d β hd hβd hβ1 k m) :=
  (contDiff_moduliMap d β hd hβd hβ1 k m).differentiable (by simp)

private lemma partial_period_of_mem_range_iterate {d : ℕ} (hd : 2 ≤ d) {β : ℂ} (hβd : β ^ d = 1)
    (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) :
    ∀ {n : ℕ}, 2 ≤ n → ∀ {y : ℕ+ → ℂ}, y ∈ Set.range ((kochSeqMap d β k m)^[n]) →
      ∀ i : ℕ+, k + 1 ≤ (i : ℕ) → (i : ℕ) ≤ k + n - 1 → y (i + m) = y i := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hn with h1 | hgt
    · have hn1 : n = 1 := by omega
      subst hn1
      rintro y ⟨x, rfl⟩ i hi1 hi2
      let z := kochSeqMap d β k m x
      change kochSeqMap d β k m z (i + m) = kochSeqMap d β k m z i
      rw [kochSeqMap_apply_eq_add_one (by omega) β k m z (i + m),
        kochSeqMap_apply_eq_add_one (by omega) β k m z i, PNat.add_coe,
        show (i : ℕ) + (m : ℕ) - 1 = k + (m : ℕ) by omega, show (i : ℕ) - 1 = k by omega,
        ← sub_eq_zero.mp (mem_hyperSubspace_iff.mp
          (kochSeqMap_mem_hyperSubspace d hβ1 k m x)), mul_pow, hβd, one_mul]
    · have hn2 : 2 ≤ n := by omega
      rintro y ⟨w, rfl⟩ i hi1 hi2
      rw [iterate_succ_apply']
      let x := (kochSeqMap d β k m)^[n] w
      have hx_mem : x ∈ Set.range ((kochSeqMap d β k m)^[n]) := ⟨w, rfl⟩
      have hxH : x ∈ hyperSubspace β k m := by
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨n', hn'⟩
        simpa [x, hn', iterate_succ_apply'] using
          kochSeqMap_mem_hyperSubspace d hβ1 k m ((kochSeqMap d β k m)^[n'] w)
      change kochSeqMap d β k m x (i + m) = kochSeqMap d β k m x i
      rw [kochSeqMap_apply_eq_add_one (by omega) β k m x (i + m),
        kochSeqMap_apply_eq_add_one (by omega) β k m x i, PNat.add_coe]
      by_cases hik : (i : ℕ) = k + 1
      · rw [show (i : ℕ) + (m : ℕ) - 1 = k + (m : ℕ) by omega, show (i : ℕ) - 1 = k by omega,
          ← sub_eq_zero.mp (mem_hyperSubspace_iff.mp hxH), mul_pow, hβd, one_mul]
      · let j : ℕ+ := ⟨(i : ℕ) - 1, by omega⟩
        have hj1 : (i : ℕ) + (m : ℕ) - 1 = ((j + m : ℕ+) : ℕ) := by
          rw [PNat.add_coe]; change (i : ℕ) + (m : ℕ) - 1 = (i : ℕ) - 1 + (m : ℕ); omega
        have hj2 : (i : ℕ) - 1 = (j : ℕ) := rfl
        rw [hj1, hj2, seqAtZero_pnat, seqAtZero_pnat,
          ih hn2 hx_mem j (by change k + 1 ≤ (i : ℕ) - 1; omega)
            (by change (i : ℕ) - 1 ≤ k + n - 1; omega)]

/-- Largest invariant subspace theorem:
$\bigcap_{n \ge 1} F_{k,m}^{\circ n}(\mathcal{E}) = \mathcal{M}_{k,m}$. -/
theorem iInter_range_iterate_kochSeqMap {d : ℕ} (hd : 2 ≤ d) {β : ℂ} (hβd : β ^ d = 1)
    (hβ1 : β ≠ 1) (k : ℕ) (m : ℕ+) :
    (⋂ n ≥ 1, Set.range ((kochSeqMap d β k m)^[n])) =
      (moduliSubspace β k m : Set (ℕ+ → ℂ)) := by
  apply Set.Subset.antisymm
  · intro y hy
    simp only [Set.mem_iInter] at hy
    rcases hy 1 le_rfl with ⟨w₁, hw₁⟩
    have hyH : y ∈ hyperSubspace β k m := hw₁ ▸ kochSeqMap_mem_hyperSubspace d hβ1 k m w₁
    rw [SetLike.mem_coe, mem_moduliSubspace_iff]
    refine ⟨mem_preperSubspace_iff.mpr fun i hi ↦ ?_, hyH⟩
    exact partial_period_of_mem_range_iterate hd hβd hβ1 k m (n := (i : ℕ) - k + 1)
      (by omega) (hy ((i : ℕ) - k + 1) (by omega)) i hi (by omega)
  · intro y hy
    simp only [Set.mem_iInter]; intro n _
    obtain ⟨x, hx⟩ := (surjective_moduliMap d β hd hβd hβ1 k m).iterate n ⟨y, hy⟩
    exact ⟨x.1, by simpa using congrArg Subtype.val hx⟩

end ModuliSubspace

end Papers.arxiv_2110_09340

end
