module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Vargas-Calderón, Nicolas Parra-A.,
   Herbert Vinck-Posada, Fabio A. González, "Many-Qudit representation for the Travelling
   Salesman Problem Optimisation", arXiv:2102.13298, https://arxiv.org/abs/2102.13298, DOI:
   https://doi.org/10.7566/JPSJ.90.114002. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Complexity.Problems.TSP.Symmetric
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Quotient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Travelling Salesman Problem Carriers, Hilbert-Space Scaling, and Linear Benchmark

Core definitions and foundational results for *Many-Qudit Representation for the Travelling Salesman
Problem Optimisation* by V. Vargas-Calderón, N. Parra-A., H. Vinck-Posada, and F. A. González
(`arXiv:2102.13298`, `70060.tex`), formalized under standard Lean axioms.

## Main definitions

* `Papers.«arxiv-2102.13298».nextPos`, `Papers.«arxiv-2102.13298».tourLength`,
  `Papers.«arxiv-2102.13298».IsValidTour`, `Papers.«arxiv-2102.13298».optTourLength`,
  `Papers.«arxiv-2102.13298».IsOptimalTour`: cyclic tour length, permutation validity, and optimal
  TSP tours for an `N × N` real distance matrix (`70060.tex:93, 121–129`).
* `Papers.«arxiv-2102.13298».cyclicShift`, `Papers.«arxiv-2102.13298».cyclicShiftBy`,
  `Papers.«arxiv-2102.13298».reverseConfig`, `Papers.«arxiv-2102.13298».DirectedRoute`,
  `Papers.«arxiv-2102.13298».UnorientedRoute`: cyclic translation and dihedral symmetries on TSP
  tours (`70060.tex:76, 169, 248`).
* `Papers.«arxiv-2102.13298».toTSPInstance`: conversion from finite natural-number distance matrices
  to canonical `Cslib.Complexity.TSPInstance` decision instances (`70060.tex:67, 76`).
* `Papers.«arxiv-2102.13298».QubitTSPSpace`, `Papers.«arxiv-2102.13298».QuditTSPSpace`,
  `Papers.«arxiv-2102.13298».qubitTSPSpaceEquiv`: `N²`-qubit and `N`-qudit Hilbert spaces
  (`70060.tex:67, 80, 102, 117`).
* `Papers.«arxiv-2102.13298».linearCoord`, `Papers.«arxiv-2102.13298».linearDist`: the cities-on-a-
  line benchmark `x_n = n`, `d_{i,j} = |x_i - x_j|` (`70060.tex:165, 169, 266`).

## Main results

* `Papers.«arxiv-2102.13298».card_directedRoute`,
  `Papers.«arxiv-2102.13298».card_unorientedRoute`: `(N - 1)!` directed cyclic routes for `N ≥ 1`
  and `(N - 1)! / 2` unoriented cyclic routes for `N ≥ 3` (`70060.tex:76`).
* `Papers.«arxiv-2102.13298».tsp_npComplete`, `Papers.«arxiv-2102.13298».tsp_npHard`,
  `Papers.«arxiv-2102.13298».symTSP_npComplete`,
  `Papers.«arxiv-2102.13298».toTSPInstance_mem_TSP_iff`: NP-completeness and NP-hardness of TSP and
  exact equivalence between `Cslib.Complexity.TSP` membership and `optTourLength ≤ bound`
  (`70060.tex:67, 76`).
* `Papers.«arxiv-2102.13298».finrank_qubitTSPSpace`,
  `Papers.«arxiv-2102.13298».finrank_quditTSPSpace`,
  `Papers.«arxiv-2102.13298».qudit_dim_eq_two_rpow_mul_logb`,
  `Papers.«arxiv-2102.13298».finrank_quditTSPSpace_lt_finrank_qubitTSPSpace`,
  `Papers.«arxiv-2102.13298».tendsto_stirling_ratio`,
  `Papers.«arxiv-2102.13298».tendsto_validTour_fraction_zero`: Hilbert-space dimensions `2^{N²}` vs.
  `N^N = 2^{N log₂ N}`, strict dimension reduction, and Stirling asymptotic comparison with `N!`
  (`70060.tex:67, 80, 102, 117, 190, 194`).
* `Papers.«arxiv-2102.13298».optTourLength_linearDist`,
  `Papers.«arxiv-2102.13298».isOptimalTour_linearDist_refl`,
  `Papers.«arxiv-2102.13298».linearDist_fin4_degeneracy`: optimal linear-TSP tour length `2(N - 1)`,
  optimality of `(1, 2, …, N)`, and four-city degeneracy (`70060.tex:165, 169, 266`).
-/

public section

open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2102_13298

/-! ### 1. Cyclic positions, TSP tours, and optimal tour length -/

/-- Cyclic successor `k ↦ (k + 1) mod N` on tour positions `Fin N`. -/
def nextPos {N : ℕ} [NeZero N] (k : Fin N) : Fin N :=
  ⟨(k.val + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩

/-- Cyclic shift `k ↦ (k + r) mod N` on tour positions `Fin N`. -/
def shiftPos {N : ℕ} [NeZero N] (r k : Fin N) : Fin N :=
  ⟨(k.val + r.val) % N, Nat.mod_lt _ (NeZero.pos N)⟩

/-- Cyclic predecessor `k ↦ (k + N - 1) mod N` on tour positions `Fin N`. -/
def prevPos {N : ℕ} [NeZero N] (k : Fin N) : Fin N :=
  ⟨(k.val + (N - 1)) % N, Nat.mod_lt _ (NeZero.pos N)⟩

@[simp]
theorem prevPos_nextPos {N : ℕ} [NeZero N] (k : Fin N) : prevPos (nextPos k) = k := by
  have hpos : 0 < N := NeZero.pos N
  ext
  simp only [prevPos, nextPos, Nat.mod_add_mod]
  rw [show k.val + 1 + (N - 1) = k.val + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]

@[simp]
theorem nextPos_prevPos {N : ℕ} [NeZero N] (k : Fin N) : nextPos (prevPos k) = k := by
  have hpos : 0 < N := NeZero.pos N
  ext
  simp only [prevPos, nextPos, Nat.mod_add_mod]
  rw [show k.val + (N - 1) + 1 = k.val + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]

/-- The cyclic successor permutation `k ↦ (k + 1) mod N` on `Fin N`. -/
def nextPosEquiv (N : ℕ) [NeZero N] : Equiv.Perm (Fin N) where
  toFun := nextPos
  invFun := prevPos
  left_inv := prevPos_nextPos
  right_inv := nextPos_prevPos

@[simp]
theorem nextPosEquiv_apply {N : ℕ} [NeZero N] (k : Fin N) : nextPosEquiv N k = nextPos k := by
  rfl

/-- Underlying natural-number value of `nextPos k`. -/
theorem val_nextPos {N : ℕ} [NeZero N] (k : Fin N) : (nextPos k).val = (k.val + 1) % N := by
  rfl

/-- Value of `nextPos k` before wrap-around (`k + 1 < N`). -/
theorem val_nextPos_of_lt {N : ℕ} [NeZero N] {k : Fin N} (hk : k.val + 1 < N) :
    (nextPos k).val = k.val + 1 := by
  exact Nat.mod_eq_of_lt hk

/-- Value of `nextPos k` at the wrap-around position (`k + 1 = N`). -/
theorem val_nextPos_of_eq {N : ℕ} [NeZero N] {k : Fin N} (hk : k.val + 1 = N) :
    (nextPos k).val = 0 := by
  simp [nextPos, hk]

@[simp] theorem nextPos_fin4_zero : nextPos (0 : Fin 4) = 1 := by rfl
@[simp] theorem nextPos_fin4_one : nextPos (1 : Fin 4) = 2 := by rfl
@[simp] theorem nextPos_fin4_two : nextPos (2 : Fin 4) = 3 := by rfl
@[simp] theorem nextPos_fin4_three : nextPos (3 : Fin 4) = 0 := by rfl

/-- The cyclic shift permutation `k ↦ (k + r) mod N` on `Fin N`. -/
def shiftPosEquiv {N : ℕ} [NeZero N] (r : Fin N) : Equiv.Perm (Fin N) where
  toFun := shiftPos r
  invFun k := ⟨(k.val + (N - r.val)) % N, Nat.mod_lt _ (NeZero.pos N)⟩
  left_inv k := by
    ext
    simp only [shiftPos, Nat.mod_add_mod]
    rw [show k.val + r.val + (N - r.val) = k.val + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt k.isLt]
  right_inv k := by
    ext
    simp only [shiftPos, Nat.mod_add_mod]
    rw [show k.val + (N - r.val) + r.val = k.val + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt k.isLt]

theorem nextPos_ne_self {N : ℕ} [NeZero N] (hN : 2 ≤ N) (k : Fin N) : nextPos k ≠ k := by
  intro h
  have hv : (k.val + 1) % N = k.val := congr_arg Fin.val h
  by_cases hk : k.val + 1 < N
  · rw [Nat.mod_eq_of_lt hk] at hv; omega
  · have hkeq : k.val + 1 = N := by omega
    rw [hkeq, Nat.mod_self] at hv; omega

theorem prevPos_ne_self {N : ℕ} [NeZero N] (hN : 2 ≤ N) (k : Fin N) : prevPos k ≠ k := by
  intro h
  have := congr_arg nextPos h
  rw [nextPos_prevPos] at this
  exact nextPos_ne_self hN k this.symm

theorem nextPos_ne_prevPos {N : ℕ} [NeZero N] (hN : 3 ≤ N) (k : Fin N) :
    nextPos k ≠ prevPos k := by
  intro h
  have h1 : nextPos (nextPos k) = k := by simpa using congr_arg nextPos h
  have hv : (k.val + 1 + 1) % N = k.val := by
    simpa [nextPos, Nat.mod_add_mod] using congr_arg Fin.val h1
  by_cases hk : k.val + 2 < N
  · rw [Nat.mod_eq_of_lt (by omega : k.val + 1 + 1 < N)] at hv; omega
  · rw [show k.val + 1 + 1 = (k.val + 2 - N) + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : k.val + 2 - N < N)] at hv
    omega

theorem shiftPos_nextPos {N : ℕ} [NeZero N] (r k : Fin N) :
    shiftPos r (nextPos k) = nextPos (shiftPos r k) := by
  apply Fin.ext
  simp only [shiftPos, nextPos, Nat.mod_add_mod]
  congr 1
  omega

/-- Closed tour length `d_{n_1, n_2} + d_{n_2, n_3} + … + d_{n_N, n_1}` of an `N`-qudit occupation
sequence `n : Fin N → Fin N` (`70060.tex:93, 125–126`). -/
def tourLength {N : ℕ} [NeZero N] (d : Matrix (Fin N) (Fin N) ℝ) (n : Fin N → Fin N) : ℝ :=
  ∑ k : Fin N, d (n k) (n (nextPos k))

/-- Sum expansion of `tourLength d n` over cyclic positions `k : Fin N`. -/
theorem tourLength_eq_sum {N : ℕ} [NeZero N] (d : Matrix (Fin N) (Fin N) ℝ) (n : Fin N → Fin N) :
    tourLength d n = ∑ k : Fin N, d (n k) (n (nextPos k)) := by
  rfl

/-- Closed tour length of a constant repeated-city sequence equals `N · d_{i,i}`. -/
@[simp]
theorem tourLength_const {N : ℕ} [NeZero N] (d : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    tourLength d (fun _ ↦ i) = (N : ℝ) * d i i := by
  simp [tourLength]

/-- Explicit 4-step expansion of `tourLength` for 4-city configurations. -/
theorem tourLength_fin4 (d : Matrix (Fin 4) (Fin 4) ℝ) (n : Fin 4 → Fin 4) :
    tourLength d n = d (n 0) (n 1) + d (n 1) (n 2) + d (n 2) (n 3) + d (n 3) (n 0) := by
  simp only [tourLength, Fin.sum_univ_four, nextPos_fin4_zero, nextPos_fin4_one, nextPos_fin4_two,
    nextPos_fin4_three]

/-- A qudit configuration `n : Fin N → Fin N` represents a valid TSP tour when every city is visited
exactly once, i.e., `n` is a permutation of `Fin N` (`70060.tex:121, 126`). -/
def IsValidTour {N : ℕ} (n : Fin N → Fin N) : Prop :=
  Function.Bijective n

/-- Extracts bijectivity from `IsValidTour n`. -/
theorem IsValidTour.bijective {N : ℕ} {n : Fin N → Fin N} (hn : IsValidTour n) :
    Function.Bijective n :=
  hn

/-- Extracts injectivity from `IsValidTour n`. -/
theorem IsValidTour.injective {N : ℕ} {n : Fin N → Fin N} (hn : IsValidTour n) :
    Function.Injective n :=
  hn.1

/-- Constructs `IsValidTour n` from bijectivity. -/
theorem IsValidTour.of_bijective {N : ℕ} {n : Fin N → Fin N} (hn : Function.Bijective n) :
    IsValidTour n :=
  hn

/-- On finite `Fin N`, a configuration is a valid tour iff distinct sites occupy distinct cities
(`n_i ≠ n_j` for `i ≠ j`, `70060.tex:121`). -/
theorem isValidTour_iff_injective {N : ℕ} (n : Fin N → Fin N) :
    IsValidTour n ↔ Function.Injective n :=
  ⟨Function.Bijective.injective, Finite.injective_iff_bijective.mp⟩

/-- A configuration is a valid tour iff it equals `⇑π` for a permutation `π : Equiv.Perm (Fin N)`.
-/
theorem isValidTour_iff_exists_perm {N : ℕ} (n : Fin N → Fin N) :
    IsValidTour n ↔ ∃ π : Equiv.Perm (Fin N), n = ⇑π :=
  ⟨fun h ↦ ⟨Equiv.ofBijective n h, rfl⟩, fun ⟨π, h⟩ ↦ h ▸ π.bijective⟩

/-- Every permutation `π : Equiv.Perm (Fin N)` is a valid tour. -/
theorem isValidTour_perm {N : ℕ} (π : Equiv.Perm (Fin N)) : IsValidTour (⇑π) :=
  π.bijective

/-- The number of ordered valid tour configurations in `Fin N → Fin N` is `N!` (`70060.tex:194`). -/
theorem card_validTours (N : ℕ) :
    Nat.card {n : Fin N → Fin N // IsValidTour n} = N.factorial := by
  have e : Equiv.Perm (Fin N) ≃ {n : Fin N → Fin N // IsValidTour n} :=
    { toFun := fun π ↦ ⟨⇑π, π.bijective⟩
      invFun := fun x ↦ Equiv.ofBijective x.1 x.2
      left_inv := fun π ↦ by ext; rfl
      right_inv := fun x ↦ by ext; rfl }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

/-- Minimum TSP tour length over all valid tours `π : Equiv.Perm (Fin N)` (`70060.tex:93, 126`). -/
noncomputable def optTourLength {N : ℕ} [NeZero N] (d : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun π : Equiv.Perm (Fin N) ↦ tourLength d π

/-- Predicate stating that `π` is a globally shortest TSP tour for distance matrix `d`. -/
def IsOptimalTour {N : ℕ} [NeZero N] (d : Matrix (Fin N) (Fin N) ℝ)
    (π : Equiv.Perm (Fin N)) : Prop :=
  tourLength d π = optTourLength d

/-- Extracts the tour-length identity `tourLength d π = optTourLength d` from `IsOptimalTour d π`.
-/
theorem IsOptimalTour.tourLength_eq {N : ℕ} [NeZero N] {d : Matrix (Fin N) (Fin N) ℝ}
    {π : Equiv.Perm (Fin N)} (h : IsOptimalTour d π) :
    tourLength d π = optTourLength d :=
  h

/-- Constructs `IsOptimalTour d π` from `tourLength d π = optTourLength d`. -/
theorem IsOptimalTour.of_tourLength_eq {N : ℕ} [NeZero N] {d : Matrix (Fin N) (Fin N) ℝ}
    {π : Equiv.Perm (Fin N)} (h : tourLength d π = optTourLength d) :
    IsOptimalTour d π :=
  h

/-- Every valid tour has length at least `optTourLength d`. -/
theorem optTourLength_le_tourLength {N : ℕ} [NeZero N] (d : Matrix (Fin N) (Fin N) ℝ)
    (π : Equiv.Perm (Fin N)) : optTourLength d ≤ tourLength d π :=
  Finset.inf'_le _ (Finset.mem_univ π)

/-- Every valid configuration `n` satisfying `IsValidTour n` has length at least `optTourLength d`.
-/
theorem optTourLength_le_of_isValidTour {N : ℕ} [NeZero N] (d : Matrix (Fin N) (Fin N) ℝ)
    {n : Fin N → Fin N} (hn : IsValidTour n) : optTourLength d ≤ tourLength d n :=
  optTourLength_le_tourLength d (Equiv.ofBijective n hn)

/-- At least one globally optimal TSP tour exists for every `N ≥ 1` and distance matrix `d`. -/
theorem exists_isOptimalTour {N : ℕ} [NeZero N] (d : Matrix (Fin N) (Fin N) ℝ) :
    ∃ π : Equiv.Perm (Fin N), IsOptimalTour d π := by
  obtain ⟨π, _, hπ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun π : Equiv.Perm (Fin N) ↦ tourLength d π)
  exact ⟨π, hπ.symm⟩

/-- A tour `π` is optimal iff its length is at most that of every permutation `π'`. -/
theorem isOptimalTour_iff_forall_le {N : ℕ} [NeZero N] (d : Matrix (Fin N) (Fin N) ℝ)
    (π : Equiv.Perm (Fin N)) :
    IsOptimalTour d π ↔ ∀ π' : Equiv.Perm (Fin N), tourLength d π ≤ tourLength d π' := by
  refine ⟨fun h π' ↦ h.symm ▸ optTourLength_le_tourLength d π', fun h ↦ le_antisymm ?_
    (optTourLength_le_tourLength d π)⟩
  obtain ⟨π₀, hπ₀⟩ := exists_isOptimalTour d
  exact hπ₀ ▸ h π₀

/-- Nonnegative distances yield nonnegative tour lengths and optimal tour length. -/
theorem tourLength_nonneg {N : ℕ} [NeZero N] {d : Matrix (Fin N) (Fin N) ℝ}
    (hd : ∀ i j, 0 ≤ d i j) (n : Fin N → Fin N) : 0 ≤ tourLength d n :=
  Finset.sum_nonneg fun _ _ ↦ hd _ _

/-- Nonnegative distances yield `0 ≤ optTourLength d`. -/
theorem optTourLength_nonneg {N : ℕ} [NeZero N] {d : Matrix (Fin N) (Fin N) ℝ}
    (hd : ∀ i j, 0 ≤ d i j) : 0 ≤ optTourLength d := by
  obtain ⟨π, hπ⟩ := exists_isOptimalTour d
  exact hπ ▸ tourLength_nonneg hd π

/-! ### 2. Translational & reversal symmetries and `(N - 1)! / 2` route count -/

/-- One-step cyclic translation `(n_1, n_2, …, n_N) ↦ (n_2, …, n_N, n_1)` of a qudit configuration
(`70060.tex:169, 248`). -/
def cyclicShift {N : ℕ} [NeZero N] (n : Fin N → Fin N) : Fin N → Fin N :=
  fun k ↦ n (nextPos k)

/-- `r`-step cyclic translation `k ↦ n_{(k + r) mod N}` of a qudit configuration. -/
def cyclicShiftBy {N : ℕ} [NeZero N] (r : Fin N) (n : Fin N → Fin N) : Fin N → Fin N :=
  fun k ↦ n (shiftPos r k)

@[simp]
theorem cyclicShift_apply {N : ℕ} [NeZero N] (n : Fin N → Fin N) (k : Fin N) :
    cyclicShift n k = n (nextPos k) := by
  rfl

/-- Applying `cyclicShift` after `cyclicShiftBy r` equals `cyclicShiftBy (nextPos r)`. -/
theorem cyclicShift_cyclicShiftBy {N : ℕ} [NeZero N] (r : Fin N) (n : Fin N → Fin N) :
    cyclicShift (cyclicShiftBy r n) = cyclicShiftBy (nextPos r) n := by
  funext k
  apply congr_arg n
  apply Fin.ext
  simp only [shiftPos, nextPos, Nat.mod_add_mod, Nat.add_mod_mod]
  congr 1
  omega

/-- Reversal `(n_1, n_2, …, n_N) ↦ (n_N, …, n_2, n_1)` of a qudit configuration. -/
def reverseConfig {N : ℕ} (n : Fin N → Fin N) : Fin N → Fin N :=
  fun k ↦ n k.rev

/-- `r`-step cyclic shift preserves valid tours. -/
theorem isValidTour_cyclicShiftBy {N : ℕ} [NeZero N] (r : Fin N) (n : Fin N → Fin N) :
    IsValidTour (cyclicShiftBy r n) ↔ IsValidTour n :=
  ⟨fun h ↦ by
    have : n = cyclicShiftBy r n ∘ (shiftPosEquiv r).symm :=
      funext fun k ↦ congr_arg n ((shiftPosEquiv r).apply_symm_apply k).symm
    rw [this]; exact h.comp (shiftPosEquiv r).symm.bijective,
   fun h ↦ h.comp (shiftPosEquiv r).bijective⟩

/-- One-step cyclic shift preserves valid tours. -/
theorem isValidTour_cyclicShift {N : ℕ} [NeZero N] (n : Fin N → Fin N) :
    IsValidTour (cyclicShift n) ↔ IsValidTour n :=
  ⟨fun h ↦ by
    have : n = cyclicShift n ∘ (nextPosEquiv N).symm :=
      funext fun k ↦ congr_arg n (nextPos_prevPos k).symm
    rw [this]; exact h.comp (nextPosEquiv N).symm.bijective,
   fun h ↦ h.comp (nextPosEquiv N).bijective⟩

/-- Cyclic translation by `r` leaves the closed tour length strictly invariant (`70060.tex:169`). -/
@[simp]
theorem tourLength_cyclicShiftBy {N : ℕ} [NeZero N] (d : Matrix (Fin N) (Fin N) ℝ) (r : Fin N)
    (n : Fin N → Fin N) : tourLength d (cyclicShiftBy r n) = tourLength d n := by
  unfold tourLength cyclicShiftBy
  calc
    ∑ k : Fin N, d (n (shiftPos r k)) (n (shiftPos r (nextPos k)))
      = ∑ k : Fin N, d (n (shiftPos r k)) (n (nextPos (shiftPos r k))) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [shiftPos_nextPos]
    _ = ∑ k : Fin N, d (n k) (n (nextPos k)) :=
        Equiv.sum_comp (shiftPosEquiv r) fun k ↦ d (n k) (n (nextPos k))

/-- One-step cyclic translation leaves the closed tour length strictly invariant (`70060.tex:169`).
-/
@[simp]
theorem tourLength_cyclicShift {N : ℕ} [NeZero N] (d : Matrix (Fin N) (Fin N) ℝ)
    (n : Fin N → Fin N) : tourLength d (cyclicShift n) = tourLength d n := by
  unfold tourLength cyclicShift
  exact Equiv.sum_comp (nextPosEquiv N) fun k ↦ d (n k) (n (nextPos k))

private lemma rev_nextPos_eq_prevPos_rev {N : ℕ} [NeZero N] (k : Fin N) :
    (nextPos k).rev = prevPos k.rev := by
  have hpos : 0 < N := NeZero.pos N
  apply Fin.ext
  simp only [Fin.val_rev, nextPos, prevPos]
  by_cases hk : k.val + 1 < N
  · rw [Nat.mod_eq_of_lt hk,
      show N - (k.val + 1) + (N - 1) = (N - (k.val + 2)) + N by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · have hkeq : k.val + 1 = N := by omega
    rw [hkeq, Nat.mod_self, Nat.sub_self, zero_add, zero_add, Nat.mod_eq_of_lt (by omega)]

/-- Reversing a configuration leaves the tour length invariant for every symmetric distance matrix.
-/
theorem tourLength_reverseConfig {N : ℕ} [NeZero N] {d : Matrix (Fin N) (Fin N) ℝ}
    (hd : d.IsSymm) (n : Fin N → Fin N) : tourLength d (reverseConfig n) = tourLength d n := by
  unfold tourLength reverseConfig
  calc
    ∑ k : Fin N, d (n k.rev) (n (nextPos k).rev)
      = ∑ k : Fin N, d (n (Fin.revPerm k)) (n (prevPos (Fin.revPerm k))) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [rev_nextPos_eq_prevPos_rev]; rfl
    _ = ∑ k : Fin N, d (n k) (n (prevPos k)) :=
        Equiv.sum_comp Fin.revPerm fun k ↦ d (n k) (n (prevPos k))
    _ = ∑ k : Fin N, d (n (nextPos k)) (n (prevPos (nextPos k))) :=
        (Equiv.sum_comp (nextPosEquiv N) fun k ↦ d (n k) (n (prevPos k))).symm
    _ = ∑ k : Fin N, d (n k) (n (nextPos k)) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [prevPos_nextPos, hd.apply]

/-- Equivalence relation identifying permutations that differ by a cyclic shift of tour positions.
-/
def directedRouteSetoid (N : ℕ) [NeZero N] : Setoid (Equiv.Perm (Fin N)) where
  r π₁ π₂ := ∃ r : Fin N, (shiftPosEquiv r).trans π₁ = π₂
  iseqv := by
    refine ⟨fun π ↦ ⟨⟨0, NeZero.pos N⟩, by
        apply Equiv.ext; intro k
        exact congr_arg π (Fin.ext (by simp [shiftPosEquiv, shiftPos, Nat.mod_eq_of_lt k.isLt]))⟩,
      ?_, ?_⟩
    · rintro π₁ π₂ ⟨r, rfl⟩
      refine ⟨⟨(N - r.val) % N, Nat.mod_lt _ (NeZero.pos N)⟩, ?_⟩
      apply Equiv.ext; intro k
      apply congr_arg π₁; apply Fin.ext
      simp only [shiftPosEquiv, Equiv.coe_fn_mk, shiftPos]
      rw [Nat.add_mod_mod, Nat.mod_add_mod,
        show k.val + (N - r.val) + r.val = k.val + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt k.isLt]
    · rintro π₁ π₂ π₃ ⟨r₁, rfl⟩ ⟨r₂, rfl⟩
      refine ⟨⟨(r₂.val + r₁.val) % N, Nat.mod_lt _ (NeZero.pos N)⟩, ?_⟩
      apply Equiv.ext; intro k
      apply congr_arg π₁; apply Fin.ext
      simp only [shiftPosEquiv, Equiv.coe_fn_mk, shiftPos]
      rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]

/-- Directed cyclic TSP routes on `N` cities (permutations modulo cyclic position shifts). -/
abbrev DirectedRoute (N : ℕ) [NeZero N] : Type :=
  Quotient (directedRouteSetoid N)

private lemma negFin_invol {N : ℕ} [NeZero N] (r : Fin N) :
    (⟨(N - (N - r.val) % N) % N, Nat.mod_lt _ (NeZero.pos N)⟩ : Fin N) = r := by
  apply Fin.ext
  dsimp only
  by_cases hr0 : r.val = 0
  · simp [hr0]
  · rw [Nat.mod_eq_of_lt (by omega : N - r.val < N),
      show N - (N - r.val) = r.val by omega, Nat.mod_eq_of_lt r.isLt]

/-- There are exactly `(N - 1)!` distinct directed cyclic TSP routes on `N ≥ 1` cities. -/
theorem card_directedRoute (N : ℕ) [NeZero N] :
    Nat.card (DirectedRoute N) = (N - 1).factorial := by
  classical
  have hpos : 0 < N := NeZero.pos N
  let zeroFin : Fin N := ⟨0, hpos⟩
  let normalize : Equiv.Perm (Fin N) → Equiv.Perm (Fin N) :=
    fun π ↦ (shiftPosEquiv (π.symm zeroFin)).trans π
  have hnorm_rel : ∀ π, (directedRouteSetoid N).r π (normalize π) :=
    fun π ↦ ⟨π.symm zeroFin, rfl⟩
  have hnorm_eq : ∀ {π₁ π₂}, (directedRouteSetoid N).r π₁ π₂ → normalize π₁ = normalize π₂ := by
    rintro π₁ π₂ ⟨r, rfl⟩
    ext k
    simp only [normalize, Equiv.trans_apply, Equiv.symm_trans_apply, shiftPosEquiv,
      Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, shiftPos]
    apply congr_arg Fin.val
    apply congr_arg π₁
    apply Fin.ext
    dsimp only
    rw [Nat.add_mod_mod, Nat.mod_add_mod,
      show k.val + ((π₁.symm zeroFin).val + (N - r.val)) + r.val =
        (k.val + (π₁.symm zeroFin).val) + N by omega, Nat.add_mod_right]
  let rep : DirectedRoute N → Equiv.Perm (Fin N) :=
    Quotient.lift normalize fun _ _ h ↦ hnorm_eq h
  let e : DirectedRoute N × Fin N ≃ Equiv.Perm (Fin N) :=
    { toFun := fun ⟨q, r⟩ ↦ (shiftPosEquiv r).trans (rep q)
      invFun := fun π ↦
        (Quotient.mk (directedRouteSetoid N) π,
          ⟨(N - (π.symm zeroFin).val) % N, Nat.mod_lt _ hpos⟩)
      left_inv := fun ⟨q, r⟩ ↦ by
        refine Quotient.inductionOn q (fun π ↦ ?_)
        have hq : Quotient.mk (directedRouteSetoid N)
            ((shiftPosEquiv r).trans (normalize π)) = Quotient.mk _ π :=
          Quotient.sound ((directedRouteSetoid N).symm
            ((directedRouteSetoid N).trans (hnorm_rel π) ⟨r, rfl⟩))
        have hr : (⟨(N - (((shiftPosEquiv r).trans (normalize π)).symm zeroFin).val) % N,
            Nat.mod_lt _ hpos⟩ : Fin N) = r := by
          have hsym : ((shiftPosEquiv r).trans (normalize π)).symm zeroFin =
              ⟨(N - r.val) % N, Nat.mod_lt _ hpos⟩ := by
            apply ((shiftPosEquiv r).trans (normalize π)).injective
            simp only [Equiv.apply_symm_apply, normalize, Equiv.trans_apply, shiftPosEquiv,
              Equiv.coe_fn_mk, shiftPos]
            have hz : ((N - r.val) % N + r.val) % N = 0 := by
              rw [Nat.mod_add_mod, show N - r.val + r.val = N by omega, Nat.mod_self]
            have hfin : (⟨(((N - r.val) % N + r.val) % N + (π.symm zeroFin).val) % N,
                Nat.mod_lt _ hpos⟩ : Fin N) = π.symm zeroFin := by
              apply Fin.ext; dsimp only
              rw [hz, zero_add, Nat.mod_eq_of_lt (π.symm zeroFin).isLt]
            rw [hfin, Equiv.apply_symm_apply]
          rw [hsym]
          exact negFin_invol r
        exact Prod.ext hq hr
      right_inv := fun π ↦ by
        apply Equiv.ext; intro k
        change normalize π (shiftPos ⟨(N - (π.symm zeroFin).val) % N, Nat.mod_lt _ hpos⟩ k) = π k
        simp only [normalize, Equiv.trans_apply, shiftPosEquiv, Equiv.coe_fn_mk, shiftPos]
        apply congr_arg π
        apply Fin.ext; dsimp only
        rw [Nat.add_mod_mod, Nat.mod_add_mod,
          show k.val + (N - (π.symm zeroFin).val) + (π.symm zeroFin).val = k.val + N by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt] }
  rw [Nat.card_eq_fintype_card]
  have hcard := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin] at hcard
  have hfac : N.factorial = (N - 1).factorial * N := by
    cases N with
    | zero => omega
    | succ m => simp [Nat.factorial_succ, mul_comm]
  exact Nat.eq_of_mul_eq_mul_right hpos (hcard.trans hfac)

private lemma shiftPosEquiv_trans_revPerm {N : ℕ} [NeZero N] (r : Fin N) :
    (shiftPosEquiv r).trans Fin.revPerm =
      Fin.revPerm.trans (shiftPosEquiv ⟨(N - r.val) % N, Nat.mod_lt _ (NeZero.pos N)⟩) := by
  have hpos : 0 < N := NeZero.pos N
  ext k
  simp only [Equiv.trans_apply, shiftPosEquiv, Equiv.coe_fn_mk, shiftPos, Fin.revPerm_apply,
    Fin.val_rev]
  by_cases hkr : k.val + r.val < N
  · rw [Nat.mod_eq_of_lt hkr]
    by_cases hr0 : r.val = 0
    · simp [hr0, Nat.mod_eq_of_lt (by omega : N - (k.val + 1) < N)]
    · rw [Nat.mod_eq_of_lt (by omega : N - r.val < N),
        show N - (k.val + 1) + (N - r.val) = (N - (k.val + r.val + 1)) + N by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [show k.val + r.val = (k.val + r.val - N) + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : k.val + r.val - N < N),
      Nat.mod_eq_of_lt (by omega : N - r.val < N),
      Nat.mod_eq_of_lt (by omega : N - (k.val + 1) + (N - r.val) < N)]
    omega

/-- Dihedral equivalence relation identifying permutations that represent the same unoriented closed
TSP route (equal up to cyclic shift and orientation reversal, `70060.tex:76`). -/
def unorientedRouteSetoid (N : ℕ) [NeZero N] : Setoid (Equiv.Perm (Fin N)) where
  r π₁ π₂ := (directedRouteSetoid N).r π₁ π₂ ∨
    (directedRouteSetoid N).r (Fin.revPerm.trans π₁) π₂
  iseqv := by
    have hrev_rel : ∀ {a b}, (directedRouteSetoid N).r a b →
        (directedRouteSetoid N).r (Fin.revPerm.trans a) (Fin.revPerm.trans b) := by
      rintro a b ⟨r, rfl⟩
      refine ⟨⟨(N - r.val) % N, Nat.mod_lt _ (NeZero.pos N)⟩, ?_⟩
      have h := shiftPosEquiv_trans_revPerm (⟨(N - r.val) % N, Nat.mod_lt _ (NeZero.pos N)⟩ : Fin N)
      ext k
      simp only [Equiv.trans_apply, Fin.revPerm_apply]
      have hk := Equiv.congr_fun h k
      simp only [Equiv.trans_apply, Fin.revPerm_apply] at hk
      rw [hk, negFin_invol r]
    have hrev_inv : ∀ a : Equiv.Perm (Fin N), Fin.revPerm.trans (Fin.revPerm.trans a) = a := by
      intro a; ext k; simp
    refine ⟨fun π ↦ Or.inl ((directedRouteSetoid N).refl π), ?_, ?_⟩
    · intro π₁ π₂ h
      rcases h with h | h
      · exact Or.inl ((directedRouteSetoid N).symm h)
      · right
        have := hrev_rel ((directedRouteSetoid N).symm h)
        rwa [hrev_inv] at this
    · intro π₁ π₂ π₃ h₁₂ h₂₃
      rcases h₁₂ with h₁₂ | h₁₂ <;> rcases h₂₃ with h₂₃ | h₂₃
      · exact Or.inl ((directedRouteSetoid N).trans h₁₂ h₂₃)
      · exact Or.inr ((directedRouteSetoid N).trans (hrev_rel h₁₂) h₂₃)
      · exact Or.inr ((directedRouteSetoid N).trans h₁₂ h₂₃)
      · left
        have := (directedRouteSetoid N).trans (hrev_rel h₁₂) h₂₃
        rwa [hrev_inv] at this

/-- Unoriented cyclic TSP routes on `N` cities (permutations modulo dihedral symmetries). -/
abbrev UnorientedRoute (N : ℕ) [NeZero N] : Type :=
  Quotient (unorientedRouteSetoid N)

/-- For `N ≥ 3` cities, no tour equals any cyclic shift of its own reversal. -/
private lemma not_directedRel_revPerm {N : ℕ} [NeZero N] (hN : 3 ≤ N) (π : Equiv.Perm (Fin N)) :
    ¬(directedRouteSetoid N).r (Fin.revPerm.trans π) π := by
  rintro ⟨r, hr⟩
  have hk : ∀ k : Fin N, π (shiftPos r k).rev = π k := fun k ↦ by
    have := Equiv.congr_fun hr k
    simpa [Equiv.trans_apply, shiftPosEquiv] using this
  have hinj : ∀ k : Fin N, (shiftPos r k).rev = k := fun k ↦ π.injective (hk k)
  have h0 := congr_arg Fin.val (hinj ⟨0, by omega⟩)
  have h1 := congr_arg Fin.val (hinj ⟨1, by omega⟩)
  simp only [Fin.val_rev, shiftPos, zero_add, Nat.mod_eq_of_lt r.isLt] at h0 h1
  have hrval : r.val = N - 1 := by omega
  rw [hrval, show 1 + (N - 1) = N by omega, Nat.mod_self] at h1
  omega

/-- **Brute-force unoriented TSP route count** (`70060.tex:76`): for `N ≥ 3` cities, there are
exactly `(N - 1)! / 2` distinct unoriented cyclic routes (with `2 ∣ (N - 1)!`). -/
theorem card_unorientedRoute {N : ℕ} [NeZero N] (hN : 3 ≤ N) :
    Nat.card (UnorientedRoute N) = (N - 1).factorial / 2 ∧
      2 * Nat.card (UnorientedRoute N) = (N - 1).factorial := by
  classical
  rw [Nat.card_eq_fintype_card]
  let revD : DirectedRoute N → DirectedRoute N :=
    Quotient.map (fun π ↦ Fin.revPerm.trans π) fun a b ⟨r, hr⟩ ↦ by
      subst hr
      refine ⟨⟨(N - r.val) % N, Nat.mod_lt _ (NeZero.pos N)⟩, ?_⟩
      ext k
      have hk := Equiv.congr_fun
        (shiftPosEquiv_trans_revPerm ⟨(N - r.val) % N, Nat.mod_lt _ (NeZero.pos N)⟩) k
      simp only [Equiv.trans_apply, Fin.revPerm_apply] at hk ⊢
      rw [hk, negFin_invol r]
  have hrev_invol : ∀ q, revD (revD q) = q :=
    Quotient.ind fun π ↦ Quotient.sound ⟨⟨0, by omega⟩, by
      apply Equiv.ext; intro k
      simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev, shiftPosEquiv, Equiv.coe_fn_mk,
        shiftPos, add_zero]
      exact congr_arg π (Fin.ext (Nat.mod_eq_of_lt k.isLt))⟩
  have hrev_ne : ∀ q, revD q ≠ q :=
    Quotient.ind fun π h ↦ not_directedRel_revPerm hN π (Quotient.exact h)
  let proj : DirectedRoute N → UnorientedRoute N :=
    Quotient.map id fun _ _ h ↦ Or.inl h
  have hproj_surj : Function.Surjective proj := Quotient.ind fun π ↦ ⟨Quotient.mk _ π, rfl⟩
  have hproj_eq : ∀ q₁ q₂, proj q₁ = proj q₂ ↔ q₁ = q₂ ∨ revD q₁ = q₂ :=
    Quotient.ind₂ fun π₁ π₂ ↦ by
      change Quotient.mk (unorientedRouteSetoid N) π₁ =
          Quotient.mk (unorientedRouteSetoid N) π₂ ↔
        Quotient.mk (directedRouteSetoid N) π₁ = Quotient.mk (directedRouteSetoid N) π₂ ∨
          Quotient.mk (directedRouteSetoid N) (Fin.revPerm.trans π₁) =
            Quotient.mk (directedRouteSetoid N) π₂
      simp only [Quotient.eq]
      rfl
  have hfiber : ∀ u : UnorientedRoute N,
      (Finset.univ.filter fun q : DirectedRoute N ↦ proj q = u).card = 2 := by
    intro u
    obtain ⟨q, rfl⟩ := hproj_surj u
    have hset : (Finset.univ.filter fun x : DirectedRoute N ↦ proj x = proj q) = {q, revD q} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rw [eq_comm, hproj_eq]
      exact or_congr eq_comm eq_comm
    rw [hset, Finset.card_pair (hrev_ne q).symm]
  have hsum : Fintype.card (DirectedRoute N) = 2 * Fintype.card (UnorientedRoute N) := by
    have := Finset.card_eq_sum_card_image proj (Finset.univ : Finset (DirectedRoute N))
    have himg : Finset.univ.image proj = Finset.univ :=
      Finset.eq_univ_of_forall fun u ↦ by
        obtain ⟨q, rfl⟩ := hproj_surj u
        exact Finset.mem_image_of_mem proj (Finset.mem_univ q)
    rw [Finset.card_univ, himg] at this
    simp only [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at this
    exact this
  rw [← Nat.card_eq_fintype_card (α := DirectedRoute N), card_directedRoute N] at hsum
  exact ⟨by omega, hsum.symm⟩

/-- Symmetric tour length descends cleanly to `UnorientedRoute N` (`70060.tex:76`). -/
noncomputable def unorientedTourLength {N : ℕ} [NeZero N] {d : Matrix (Fin N) (Fin N) ℝ}
    (hd : d.IsSymm) : UnorientedRoute N → ℝ :=
  Quotient.lift (fun π ↦ tourLength d π) fun π₁ π₂ h ↦ by
    rcases h with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact (tourLength_cyclicShiftBy d r π₁).symm
    · calc
        tourLength d π₁ = tourLength d (reverseConfig π₁) := (tourLength_reverseConfig hd π₁).symm
        _ = tourLength d (cyclicShiftBy r (reverseConfig π₁)) :=
          (tourLength_cyclicShiftBy d r (reverseConfig π₁)).symm
        _ = tourLength d ((shiftPosEquiv r).trans (Fin.revPerm.trans π₁)) := rfl

/-! ### 3. NP-completeness recall and bridge to `Cslib.Complexity.TSP` -/

/-- Recall of the NP-completeness of the decision Travelling Salesman Problem (`70060.tex:67`). -/
public theorem tsp_npComplete :
    Cslib.Complexity.NPComplete Cslib.Complexity.encTSP Cslib.Complexity.TSP :=
  Cslib.Complexity.TSP_npComplete

/-- Recall of the NP-hardness of the Travelling Salesman Problem (`70060.tex:76`). -/
public theorem tsp_npHard :
    Cslib.Complexity.NPHard Cslib.Complexity.encTSP Cslib.Complexity.TSP :=
  Cslib.Complexity.TSP_npHard

/-- Recall of the NP-completeness of the symmetric Travelling Salesman Problem (`70060.tex:67, 76`).
-/
public theorem symTSP_npComplete :
    Cslib.Complexity.NPComplete Cslib.Complexity.encSymTSP Cslib.Complexity.SymTSP :=
  Cslib.Complexity.SymTSP_npComplete

/-- Converts an `N × N` natural-number distance matrix `D` and tour budget `bound` into a canonical
`Cslib.Complexity.TSPInstance`. -/
def toTSPInstance {N : ℕ} (D : Matrix (Fin N) (Fin N) ℕ) (bound : ℕ) :
    Cslib.Complexity.TSPInstance where
  dist := List.ofFn fun i : Fin N ↦ List.ofFn fun j : Fin N ↦ D i j
  bound := bound

private lemma tspDist_toTSPInstance {N : ℕ} (D : Matrix (Fin N) (Fin N) ℕ) (bound : ℕ)
    (i j : Fin N) :
    Cslib.Complexity.TSP.dist (toTSPInstance D bound).dist i.val j.val = D i j := by
  simp [Cslib.Complexity.TSP.dist, toTSPInstance, List.getD_eq_getElem?_getD, i.isLt, j.isLt]

private lemma tspTourLength_ofFn_perm {N : ℕ} [NeZero N] (D : Matrix (Fin N) (Fin N) ℕ)
    (bound : ℕ) (π : Equiv.Perm (Fin N)) :
    ((Cslib.Complexity.TSP.tourLength (toTSPInstance D bound).dist
        (List.ofFn fun k : Fin N ↦ (π k).val) : ℕ) : ℝ) =
      tourLength (D.map (Nat.cast : ℕ → ℝ)) π := by
  have hpos : 0 < N := NeZero.pos N
  let p : List ℕ := List.ofFn fun k : Fin N ↦ (π k).val
  have hlen : p.length = N := List.length_ofFn
  have hzip :
      List.zipWith (Cslib.Complexity.TSP.dist (toTSPInstance D bound).dist) p (p.rotate 1) =
        List.ofFn fun k : Fin N ↦ D (π k) (π (nextPos k)) := by
    apply List.ext_getElem (by simp [hlen])
    intro k hk1 hk2
    have hkN : k < N := by simpa using hk2
    rw [List.getElem_zipWith, List.getElem_rotate, List.getElem_ofFn]
    have hp2 : p[(k + 1) % p.length]'(Nat.mod_lt _ (by omega)) = (π (nextPos ⟨k, hkN⟩)).val := by
      simp [p, hlen, nextPos]
    rw [hp2]
    simpa [p] using tspDist_toTSPInstance D bound (π ⟨k, hkN⟩) (π (nextPos ⟨k, hkN⟩))
  change (((List.zipWith (Cslib.Complexity.TSP.dist (toTSPInstance D bound).dist)
      p (p.rotate 1)).sum : ℕ) : ℝ) = _
  rw [hzip, Fin.sum_ofFn, Nat.cast_sum]
  rfl

/-- **Exact bridge to `Cslib.Complexity.TSP`**: for `N ≥ 1`, a distance matrix `D` with budget
`bound` belongs to `Cslib.Complexity.TSP` if and only if the optimal TSP tour length satisfies
`optTourLength (D.map Nat.cast) ≤ bound`. -/
theorem toTSPInstance_mem_TSP_iff {N : ℕ} [NeZero N] (D : Matrix (Fin N) (Fin N) ℕ) (bound : ℕ) :
    toTSPInstance D bound ∈ Cslib.Complexity.TSP ↔
      optTourLength (D.map (Nat.cast : ℕ → ℝ)) ≤ (bound : ℝ) := by
  have hlen : (toTSPInstance D bound).dist.length = N := by simp [toTSPInstance]
  constructor
  · rintro ⟨p, hp, hle⟩
    rw [hlen] at hp
    have hplen : p.length = N := by simpa using hp.length_eq
    have hmem : ∀ k : Fin N, p[k.val]'(hplen ▸ k.isLt) < N := fun k ↦
      List.mem_range.mp (hp.subset (List.getElem_mem _))
    let f : Fin N → Fin N := fun k ↦ ⟨p[k.val]'(hplen ▸ k.isLt), hmem k⟩
    have hnodup : p.Nodup := hp.nodup_iff.mpr List.nodup_range
    have hinj : Function.Injective f := fun a b hab ↦
      Fin.ext ((hnodup.getElem_inj_iff (hi := hplen ▸ a.isLt) (hj := hplen ▸ b.isLt)).mp
        (congr_arg Fin.val hab))
    let π : Equiv.Perm (Fin N) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
    have hpeq : p = List.ofFn fun k : Fin N ↦ (π k).val :=
      List.ext_getElem (by simp [hplen]) fun k hk _ ↦ by simp [π, f]
    rw [hpeq] at hle
    have hreal : ((Cslib.Complexity.TSP.tourLength (toTSPInstance D bound).dist
        (List.ofFn fun k : Fin N ↦ (π k).val) : ℕ) : ℝ) ≤ (bound : ℝ) := by exact_mod_cast hle
    rw [tspTourLength_ofFn_perm] at hreal
    exact le_trans (optTourLength_le_tourLength _ π) hreal
  · intro hopt
    obtain ⟨π, hπ⟩ := exists_isOptimalTour (D.map (Nat.cast : ℕ → ℝ))
    let p : List ℕ := List.ofFn fun k : Fin N ↦ (π k).val
    refine ⟨p, ?_, ?_⟩
    · rw [hlen]
      have hnodup : p.Nodup := List.nodup_ofFn.mpr fun a b hab ↦ π.injective (Fin.ext hab)
      refine (List.perm_ext_iff_of_nodup hnodup List.nodup_range).mpr fun x ↦ ?_
      simp only [p, List.mem_ofFn, List.mem_range]
      refine ⟨fun ⟨k, hk⟩ ↦ hk ▸ (π k).isLt, fun hx ↦ ⟨π.symm ⟨x, hx⟩, by simp⟩⟩
    · have hreal : ((Cslib.Complexity.TSP.tourLength (toTSPInstance D bound).dist p : ℕ) : ℝ) ≤
          (bound : ℝ) := by
        rw [tspTourLength_ofFn_perm, hπ]
        exact hopt
      exact_mod_cast hreal

/-! ### 4. Qubit vs. many-qudit Hilbert spaces, dimension reduction, and Stirling asymptotics -/

/-- The `N²`-qubit Hilbert space `ℂ^{{0,1}^{N × N}}` of the conventional QUBO/Ising representation
of an `N`-city TSP (`70060.tex:67, 80, 102`). -/
abbrev QubitTSPSpace (N : ℕ) : Type :=
  EuclideanSpace ℂ (Fin N × Fin N → Bool)

/-- The `N`-qudit Hilbert space `(ℂ^N)^{⊗ N} ≅ ℂ^{{1,…,N}^N}` of `N` `N`-level qudits encoding an
`N`-city TSP (`70060.tex:67, 82, 117`). -/
abbrev QuditTSPSpace (N : ℕ) : Type :=
  EuclideanSpace ℂ (Fin N → Fin N)

/-- Canonical linear isometric identification between `QubitTSPSpace N` and `Cslib.Quantum.Qubits
(N ^ 2)` (`70060.tex:80, 102`). -/
noncomputable def qubitTSPSpaceEquiv (N : ℕ) :
    QubitTSPSpace N ≃ₗᵢ[ℂ] Cslib.Quantum.Qubits (N ^ 2) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ <|
    Equiv.arrowCongr
      (finProdFinEquiv.trans (finCongr (sq N).symm))
      (Equiv.refl Bool)

/-- The QUBO/Ising qubit Hilbert space has complex dimension `2 ^ (N ^ 2)`
(`70060.tex:67, 80, 102, 190`). -/
theorem finrank_qubitTSPSpace (N : ℕ) :
    Module.finrank ℂ (QubitTSPSpace N) = 2 ^ (N ^ 2) := by
  rw [finrank_euclideanSpace, Fintype.card_fun, Fintype.card_bool, Fintype.card_prod,
    Fintype.card_fin, sq]

/-- The many-qudit Hilbert space has complex dimension `N ^ N` (`70060.tex:117, 194`). -/
theorem finrank_quditTSPSpace (N : ℕ) :
    Module.finrank ℂ (QuditTSPSpace N) = N ^ N := by
  rw [finrank_euclideanSpace, Fintype.card_fun, Fintype.card_fin]

/-- Binary-logarithm identity `dim(QuditTSPSpace N) = N ^ N = 2 ^ (N log₂ N)` for every `N ≥ 1`
(`70060.tex:67, 82, 117, 190, 194`). -/
theorem qudit_dim_eq_two_rpow_mul_logb {N : ℕ} (hN : 1 ≤ N) :
    ((Module.finrank ℂ (QuditTSPSpace N) : ℕ) : ℝ) =
      (2 : ℝ) ^ ((N : ℝ) * Real.logb 2 (N : ℝ)) := by
  have hpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [finrank_quditTSPSpace, Nat.cast_pow, mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_logb (by norm_num) (by norm_num) hpos, Real.rpow_natCast]

/-- **Strict Hilbert-space dimension reduction** (`70060.tex:67, 82, 117, 190`): for every `N ≥ 1`,
the many-qudit Hilbert space dimension `N ^ N` is strictly smaller than the QUBO qubit Hilbert space
dimension `2 ^ (N ^ 2)`. -/
theorem finrank_quditTSPSpace_lt_finrank_qubitTSPSpace {N : ℕ} (hN : 1 ≤ N) :
    Module.finrank ℂ (QuditTSPSpace N) < Module.finrank ℂ (QubitTSPSpace N) := by
  rw [finrank_quditTSPSpace, finrank_qubitTSPSpace, sq, pow_mul]
  exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)

/-- The dimension ratio `dim(QuditTSPSpace N) / dim(QubitTSPSpace N) = N ^ N / 2 ^ (N ^ 2)` decays
to `0` as `N → ∞` (`70060.tex:67, 190`). -/
theorem tendsto_qudit_div_qubit_dim :
    Filter.Tendsto
      (fun N : ℕ ↦
        ((Module.finrank ℂ (QuditTSPSpace N) : ℕ) : ℝ) /
          ((Module.finrank ℂ (QubitTSPSpace N) : ℕ) : ℝ))
      Filter.atTop (𝓝 0) := by
  have hbound : ∀ᶠ N : ℕ in Filter.atTop,
      ((Module.finrank ℂ (QuditTSPSpace N) : ℕ) : ℝ) /
          ((Module.finrank ℂ (QubitTSPSpace N) : ℕ) : ℝ) ≤ ((1 / 2 : ℝ) ^ N) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    rw [finrank_quditTSPSpace, finrank_qubitTSPSpace, sq, pow_mul, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_pow, ← div_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ N
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hnat : 2 * N ≤ 2 ^ N := by
      induction N, hN using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have hk2 : 2 ≤ 2 ^ k := le_trans (by omega) ih
        calc
          2 * (k + 1) = 2 * k + 2 := by ring
          _ ≤ 2 ^ k + 2 ^ k := add_le_add ih hk2
          _ = 2 ^ (k + 1) := by ring
    have hreal : (2 : ℝ) * (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast hnat
    simp only [one_mul, Nat.cast_ofNat]
    linarith
  exact squeeze_zero'
    (Filter.Eventually.of_forall fun N ↦ by positivity)
    hbound
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

/-- The number of ordered valid tours `N!` never exceeds the many-qudit Hilbert-space dimension
`N ^ N`, and is strictly smaller for all `N ≥ 2` (`70060.tex:194`). -/
theorem factorial_lt_finrank_quditTSPSpace {N : ℕ} (hN : 2 ≤ N) :
    N.factorial < Module.finrank ℂ (QuditTSPSpace N) := by
  classical
  have hcard : Fintype.card (Fin N → Fin N) = N ^ N := by simp
  rw [finrank_quditTSPSpace, ← card_validTours N, Nat.card_eq_fintype_card, ← hcard]
  refine Fintype.card_lt_of_injective_not_surjective
    (Subtype.val : {n : Fin N → Fin N // IsValidTour n} → (Fin N → Fin N))
    Subtype.val_injective ?_
  intro hsurj
  obtain ⟨⟨f, hf⟩, hfeq⟩ := hsurj (fun _ : Fin N ↦ ⟨0, by omega⟩)
  have h01 : (⟨0, by omega⟩ : Fin N) = ⟨1, by omega⟩ :=
    hf.injective ((congr_fun hfeq ⟨0, by omega⟩).trans (congr_fun hfeq ⟨1, by omega⟩).symm)
  exact absurd (congr_arg Fin.val h01) (by norm_num)

/-- **Stirling asymptotic for the number of valid tours** (`70060.tex:194`):
`N! / (√(2 π N) · N^N e^{-N}) → 1` as `N → ∞`. -/
theorem tendsto_stirling_ratio :
    Filter.Tendsto
      (fun N : ℕ ↦
        (N.factorial : ℝ) / (Real.sqrt (2 * Real.pi * N) * ((N : ℝ) ^ N * Real.exp (-(N : ℝ)))))
      Filter.atTop (𝓝 1) := by
  have hpi : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  have hst := (Stirling.tendsto_stirlingSeq_sqrt_pi.div_const (Real.sqrt Real.pi))
  rw [div_self hpi] at hst
  refine hst.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Stirling.stirlingSeq, div_pow, ← Real.exp_nat_mul, mul_one, Real.exp_neg, ← div_eq_mul_inv,
    show (2 : ℝ) * Real.pi * N = Real.pi * (2 * N) by ring,
    Real.sqrt_mul (le_of_lt Real.pi_pos)]
  field_simp

/-- The valid-tour fraction `N! / N^N` decays exponentially to `0` as `N → ∞` (`N! ≪ N^N`,
`70060.tex:194`), bounded above by `N · (1/2)^{N-1}` and asymptotically `√(2 π N) e^{-N}`. -/
theorem tendsto_validTour_fraction_zero :
    Filter.Tendsto (fun N : ℕ ↦ (N.factorial : ℝ) / (N : ℝ) ^ N) Filter.atTop (𝓝 0) := by
  have hbound : ∀ᶠ N : ℕ in Filter.atTop, (N.factorial : ℝ) / (N : ℝ) ^ N ≤ 2 / (N : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    have hfact : N.factorial ≤ 2 * N ^ (N - 1) := by
      induction N, hN using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have hpow : k ^ (k - 1) ≤ (k + 1) ^ (k - 1) :=
          Nat.pow_le_pow_left (Nat.le_succ k) (k - 1)
        calc
          (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
          _ ≤ (k + 1) * (2 * k ^ (k - 1)) := Nat.mul_le_mul_left _ ih
          _ ≤ (k + 1) * (2 * (k + 1) ^ (k - 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hpow)
          _ = 2 * ((k + 1) ^ (k - 1) * (k + 1)) := by ring
          _ = 2 * (k + 1) ^ k := by rw [← pow_succ, show k - 1 + 1 = k by omega]
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    rw [div_le_div_iff₀ (pow_pos hNpos N) hNpos,
      show (2 : ℝ) * (N : ℝ) ^ N = (2 * (N : ℝ) ^ (N - 1)) * (N : ℝ) by
        rw [mul_assoc, ← pow_succ, show N - 1 + 1 = N by omega]]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfact) (le_of_lt hNpos)
  have hzero : Filter.Tendsto (fun N : ℕ ↦ (2 : ℝ) / (N : ℝ)) Filter.atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact squeeze_zero' (Filter.Eventually.of_forall fun N ↦ by positivity) hbound hzero

/-- Exponential decay rate `(N! / N^N)^{1/N} → e^{-1}` as `N → ∞` (`N! ~ N^N e^{-N}`,
`70060.tex:194`). -/
theorem tendsto_validTour_fraction_root :
    Filter.Tendsto (fun N : ℕ ↦ ((N.factorial : ℝ) / (N : ℝ) ^ N) ^ (1 / (N : ℝ)))
      Filter.atTop (𝓝 (Real.exp (-1))) := by
  have hlog :
      Filter.Tendsto (fun N : ℕ ↦ Real.log ((N.factorial : ℝ) / (N : ℝ) ^ N) / (N : ℝ))
        Filter.atTop (𝓝 (-1)) := by
    have hst := (Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_stirling_ratio
    rw [Real.log_one] at hst
    have hdiv1 :
        Filter.Tendsto
          (fun N : ℕ ↦
            Real.log ((N.factorial : ℝ) /
              (Real.sqrt (2 * Real.pi * N) * ((N : ℝ) ^ N * Real.exp (-(N : ℝ))))) / (N : ℝ))
          Filter.atTop (𝓝 0) := by
      simpa using hst.div_atTop tendsto_natCast_atTop_atTop
    have hdiv2 :
        Filter.Tendsto (fun N : ℕ ↦ Real.log (Real.sqrt (2 * Real.pi * N)) / (N : ℝ))
          Filter.atTop (𝓝 0) := by
      have hsq : ∀ᶠ N : ℕ in Filter.atTop,
          Real.log (Real.sqrt (2 * Real.pi * N)) / (N : ℝ) =
            (Real.log (2 * Real.pi) / (2 * (N : ℝ))) + (1 / 2) * (Real.log N / (N : ℝ)) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with N hN
        have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
        have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
        rw [Real.log_sqrt (by positivity), Real.log_mul (ne_of_gt h2pi) (ne_of_gt hNpos)]
        ring
      refine Filter.Tendsto.congr' (hsq.mono fun _ h ↦ h.symm) ?_
      have ht1 : Filter.Tendsto (fun N : ℕ ↦ Real.log (2 * Real.pi) / (2 * (N : ℝ)))
          Filter.atTop (𝓝 0) := by
        have : Filter.Tendsto (fun N : ℕ ↦ (2 : ℝ) * N) Filter.atTop Filter.atTop :=
          Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
        exact tendsto_const_nhds.div_atTop this
      have ht2 : Filter.Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) * (Real.log N / (N : ℝ)))
          Filter.atTop (𝓝 0) := by
        have hln : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (𝓝 0) := by
          simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
        simpa using (hln.comp tendsto_natCast_atTop_atTop).const_mul (1 / 2 : ℝ)
      simpa using ht1.add ht2
    have hcomb := (hdiv1.add hdiv2).add (tendsto_const_nhds (x := (-1 : ℝ)))
    simp only [zero_add] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hfpos : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
    have hsqpos : (0 : ℝ) < Real.sqrt (2 * Real.pi * N) :=
      Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) hNpos)
    have hpowpos : (0 : ℝ) < (N : ℝ) ^ N := pow_pos hNpos N
    have hexppos : (0 : ℝ) < Real.exp (-(N : ℝ)) := Real.exp_pos _
    rw [Real.log_div (ne_of_gt hfpos) (ne_of_gt (mul_pos hsqpos (mul_pos hpowpos hexppos))),
      Real.log_mul (ne_of_gt hsqpos) (ne_of_gt (mul_pos hpowpos hexppos)),
      Real.log_mul (ne_of_gt hpowpos) (ne_of_gt hexppos), Real.log_exp,
      Real.log_div (ne_of_gt hfpos) (ne_of_gt hpowpos)]
    field_simp
    ring
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlog
  refine hexp.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hpos : (0 : ℝ) < (N.factorial : ℝ) / (N : ℝ) ^ N :=
    div_pos (by exact_mod_cast Nat.factorial_pos N) (pow_pos (by exact_mod_cast hN) N)
  simp only [Function.comp_apply, Real.rpow_def_of_pos hpos]
  ring_nf

/-! ### 5. Linear (cities-on-a-line) TSP benchmark (`70060.tex:165, 169, 266`) -/

/-- Coordinate `x_n = n` (`n ∈ {1, …, N}`) of the `i`-th city in the linear-layout TSP benchmark
(`70060.tex:169, 266`). -/
def linearCoord {N : ℕ} (i : Fin N) : ℝ :=
  (i.val : ℝ) + 1

/-- Euclidean distance matrix `d_{i,j} = |x_i - x_j|` of `N` cities on a line with coordinates
`x_n = n` (`70060.tex:169, 266`). -/
def linearDist (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ |linearCoord i - linearCoord j|

@[simp]
theorem linearDist_apply {N : ℕ} (i j : Fin N) :
    linearDist N i j = |(i.val : ℝ) - (j.val : ℝ)| := by
  simp [linearDist, linearCoord]

/-- `linearDist N` is symmetric. -/
theorem isSymm_linearDist (N : ℕ) : (linearDist N).IsSymm := by
  ext i j
  simp [abs_sub_comm]

/-- Self-distances vanish in `linearDist N`. -/
theorem linearDist_self {N : ℕ} (i : Fin N) : linearDist N i i = 0 := by
  simp

/-- All entries of `linearDist N` are nonnegative. -/
theorem linearDist_nonneg {N : ℕ} (i j : Fin N) : 0 ≤ linearDist N i j := by
  simp [abs_nonneg]

/-- Distinct cities have strictly positive distance in `linearDist N`. -/
theorem linearDist_pos_of_ne {N : ℕ} {i j : Fin N} (hij : i ≠ j) : 0 < linearDist N i j := by
  rw [linearDist_apply, abs_pos, sub_ne_zero]
  exact_mod_cast Fin.val_ne_of_ne hij

/-- The sequential tour `(1, 2, …, N)` has exact tour length `2(N - 1)` for every `N ≥ 1`
(`70060.tex:165, 169, 266`). -/
theorem tourLength_linearDist_refl (N : ℕ) [NeZero N] :
    tourLength (linearDist N) (Equiv.refl (Fin N)) = 2 * ((N : ℝ) - 1) := by
  cases N with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    cases m with
    | zero =>
      simp [tourLength, nextPos]
    | succ r =>
      unfold tourLength
      rw [Fin.sum_univ_castSucc]
      have hinit : ∀ k : Fin (r + 1),
          linearDist (r + 2) k.castSucc (nextPos k.castSucc) = 1 := by
        intro k
        have hlt : k.val + 1 < r + 2 := by omega
        simp only [linearDist_apply, nextPos, Fin.val_castSucc,
          Nat.mod_eq_of_lt hlt, Nat.cast_add, Nat.cast_one]
        rw [show (k.val : ℝ) - ((k.val : ℝ) + 1) = -1 by ring, abs_neg, abs_one]
      have hlast :
          linearDist (r + 2) (Fin.last (r + 1)) (nextPos (Fin.last (r + 1))) = (r : ℝ) + 1 := by
        simp only [linearDist_apply, nextPos, Fin.val_last,
          show r + 1 + 1 = r + 2 by ring, Nat.mod_self, Nat.cast_zero, sub_zero, Nat.cast_add,
          Nat.cast_one]
        exact abs_of_nonneg (by positivity)
      simp only [Equiv.refl_apply, hinit, hlast, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
      ring

private lemma abs_diff_le_chain_sum {N : ℕ} [NeZero N] (f : Fin N → ℝ) (a : Fin N) :
    ∀ len : ℕ,
      |f a - f ⟨(a.val + len) % N, Nat.mod_lt _ (NeZero.pos N)⟩| ≤
        ∑ j ∈ Finset.range len,
          |f ⟨(a.val + j) % N, Nat.mod_lt _ (NeZero.pos N)⟩ -
            f (nextPos ⟨(a.val + j) % N, Nat.mod_lt _ (NeZero.pos N)⟩)|
  | 0 => by simp [Nat.mod_eq_of_lt a.isLt]
  | len + 1 => by
    rw [Finset.sum_range_succ]
    set u : Fin N := ⟨(a.val + len) % N, Nat.mod_lt _ (NeZero.pos N)⟩
    have hnext : nextPos u = ⟨(a.val + (len + 1)) % N, Nat.mod_lt _ (NeZero.pos N)⟩ := by
      ext; simp [u, nextPos, Nat.mod_add_mod, Nat.add_assoc]
    rw [← hnext]
    have hstep := abs_diff_le_chain_sum f a len
    linarith [abs_sub_le (f a) (f u) (f (nextPos u))]

/-- Every valid tour of the `N`-city linear TSP has length at least `2(N - 1)`
(`70060.tex:165, 169`). -/
theorem two_mul_sub_one_le_tourLength_linearDist (N : ℕ) [NeZero N] (π : Equiv.Perm (Fin N)) :
    2 * ((N : ℝ) - 1) ≤ tourLength (linearDist N) π := by
  have hpos : 0 < N := NeZero.pos N
  by_cases hN1 : N = 1
  · subst hN1
    simpa using tourLength_nonneg linearDist_nonneg π
  have hN2 : 2 ≤ N := by omega
  let cMin : Fin N := ⟨0, hpos⟩
  let cMax : Fin N := ⟨N - 1, by omega⟩
  let a : Fin N := π.symm cMin
  let b : Fin N := π.symm cMax
  have hab : a ≠ b := fun h ↦ by
    have := congr_arg Fin.val (congr_arg π h)
    simp only [a, b, Equiv.apply_symm_apply, cMin, cMax] at this
    omega
  let d₁ : ℕ := (b.val + N - a.val) % N
  have hd₁_pos : 0 < d₁ := by
    by_contra h0
    have hd0 : (b.val + N - a.val) % N = 0 := by omega
    by_cases hle : a.val ≤ b.val
    · rw [show b.val + N - a.val = (b.val - a.val) + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hd0
      exact hab (Fin.ext (by omega))
    · rw [Nat.mod_eq_of_lt (by omega : b.val + N - a.val < N)] at hd0
      omega
  have hd₁_lt : d₁ < N := Nat.mod_lt _ hpos
  let d₂ : ℕ := N - d₁
  have ha_d₁ : (⟨(a.val + d₁) % N, Nat.mod_lt _ hpos⟩ : Fin N) = b := by
    ext
    simp only [d₁, Nat.add_mod_mod]
    rw [show a.val + (b.val + N - a.val) = b.val + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt b.isLt]
  have hb_d₂ : (⟨(b.val + d₂) % N, Nat.mod_lt _ hpos⟩ : Fin N) = a := by
    have hsum : (a.val + d₁ + d₂) % N = a.val := by
      rw [show a.val + d₁ + d₂ = a.val + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt a.isLt]
    apply Fin.ext; dsimp only
    have hbval : b.val = (a.val + d₁) % N := (congr_arg Fin.val ha_d₁).symm
    rw [hbval, Nat.mod_add_mod, hsum]
  let f : Fin N → ℝ := fun k ↦ ((π k).val : ℝ)
  let step : Fin N → ℝ := fun k ↦ |f k - f (nextPos k)|
  -- Step 1: Decompose the cyclic tour sum starting at `a` into `[0, d₁)` and `[d₁, N)`.
  have htour :
      tourLength (linearDist N) π =
        (∑ j ∈ Finset.range d₁, step ⟨(a.val + j) % N, Nat.mod_lt _ hpos⟩) +
          ∑ j ∈ Finset.range d₂, step ⟨(b.val + j) % N, Nat.mod_lt _ hpos⟩ := by
    have hshift :
        tourLength (linearDist N) π =
          ∑ k : Fin N, step ⟨(k.val + a.val) % N, Nat.mod_lt _ hpos⟩ := by
      simpa [tourLength, step, f, shiftPosEquiv, shiftPos] using
        (Equiv.sum_comp (shiftPosEquiv a) step).symm
    rw [hshift, Fin.sum_univ_eq_sum_range (fun j ↦ step ⟨(j + a.val) % N, Nat.mod_lt _ hpos⟩)]
    have hrange : Finset.range N = Finset.range (d₁ + d₂) := by congr 1; omega
    rw [hrange, Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ congr_arg step (Fin.ext (by dsimp only; rw [add_comm]))
    · refine Finset.sum_congr rfl fun j _ ↦ congr_arg step (Fin.ext ?_)
      dsimp only
      have hbval : b.val = (a.val + d₁) % N := (congr_arg Fin.val ha_d₁).symm
      rw [hbval, Nat.mod_add_mod]
      congr 1; omega
  -- Step 2: Apply the triangle inequality along each directed arc `a → b` and `b → a`.
  have harc1 := abs_diff_le_chain_sum f a d₁
  have harc2 := abs_diff_le_chain_sum f b d₂
  rw [ha_d₁] at harc1
  rw [hb_d₂] at harc2
  have hfa : f a = 0 := by simp [f, a, cMin]
  have hfb : f b = (N : ℝ) - 1 := by
    simp only [f, b, Equiv.apply_symm_apply, cMax]
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hval1 : |f a - f b| = (N : ℝ) - 1 := by
    rw [hfa, hfb, zero_sub, abs_neg, abs_of_nonneg (by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      linarith)]
  have hval2 : |f b - f a| = (N : ℝ) - 1 := by rw [abs_sub_comm, hval1]
  rw [hval1] at harc1
  rw [hval2] at harc2
  rw [htour]
  linarith

/-- **Optimal tour length of the linear TSP** (`70060.tex:165, 169`): for `N ≥ 1` cities on a line
with coordinates `x_n = n`, the minimum TSP tour length is `2(N - 1)`. -/
@[simp]
theorem optTourLength_linearDist (N : ℕ) [NeZero N] :
    optTourLength (linearDist N) = 2 * ((N : ℝ) - 1) :=
  le_antisymm
    (le_trans (optTourLength_le_tourLength (linearDist N) (Equiv.refl (Fin N)))
      (le_of_eq (tourLength_linearDist_refl N)))
    (Finset.le_inf' _ _ fun π _ ↦ two_mul_sub_one_le_tourLength_linearDist N π)

/-- The ordered tour `(1, 2, …, N)` solves the `N`-city linear TSP (`70060.tex:266`). -/
theorem isOptimalTour_linearDist_refl (N : ℕ) [NeZero N] :
    IsOptimalTour (linearDist N) (Equiv.refl (Fin N)) := by
  rw [IsOptimalTour, tourLength_linearDist_refl, optTourLength_linearDist]

/-- **Four-city linear-TSP ground-state degeneracy and Fig. 1 benchmark** (`70060.tex:119, 266`
fn 5): in the 4-city linear TSP (optimal length `6`), the three tours `1 → 2 → 3 → 4 → 1`,
`1 → 4 → 3 → 2 → 1`, and `1 → 2 → 4 → 3 → 1` are pairwise distinct tours anchored at city `1` that
all attain the global minimum length `6`, whereas the Fig. 1 crossing tour `1 → 3 → 2 → 4 → 1` has
strictly larger length `8`. -/
theorem linearDist_fin4_degeneracy :
    let π₁ : Equiv.Perm (Fin 4) := Equiv.refl (Fin 4)
    let π₂ : Equiv.Perm (Fin 4) := Equiv.swap 1 3
    let π₃ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
    let πFig1 : Equiv.Perm (Fin 4) := Equiv.swap 1 2
    π₁ ≠ π₂ ∧ π₁ ≠ π₃ ∧ π₂ ≠ π₃ ∧
      π₁ 0 = 0 ∧ π₂ 0 = 0 ∧ π₃ 0 = 0 ∧
      IsOptimalTour (linearDist 4) π₁ ∧
      IsOptimalTour (linearDist 4) π₂ ∧
      IsOptimalTour (linearDist 4) π₃ ∧
      optTourLength (linearDist 4) = 6 ∧
      tourLength (linearDist 4) πFig1 = 8 := by
  dsimp only
  refine ⟨?_, ?_, ?_, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := Equiv.congr_fun h 1; norm_num [Equiv.swap_apply_def] at this
  · intro h; have := Equiv.congr_fun h 2; norm_num at this
  · intro h; have := Equiv.congr_fun h 1; norm_num [Equiv.swap_apply_def] at this
  · exact isOptimalTour_linearDist_refl 4
  · rw [IsOptimalTour, optTourLength_linearDist]
    simp only [tourLength, Fin.sum_univ_four, linearDist_apply, nextPos]
    norm_num [Equiv.swap_apply_def]
  · rw [IsOptimalTour, optTourLength_linearDist]
    simp only [tourLength, Fin.sum_univ_four, linearDist_apply, nextPos]
    norm_num [Equiv.swap_apply_def]
  · rw [optTourLength_linearDist]; norm_num
  · simp only [tourLength, Fin.sum_univ_four, linearDist_apply, nextPos]
    norm_num [Equiv.swap_apply_def]

end Papers.arxiv_2102_13298
