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

public import Papers.arxiv_2111_05777.ProductForm

import Mathlib.Tactic.FinCases

/-!
# Heterogeneous and Homogeneous Ring Edge-Selection Policies

This module formalizes the cycle graph structure and the heterogeneous and homogeneous ring
edge-selection probability distributions on `ServerPair N` for parallel-server redundancy systems
with assignment constraints (`arXiv:2111.05777v2`), verified under standard Lean axioms.

## Main declarations

* `ringSucc`, `cycleShiftPerm`, `ringEdge`: cyclic server successor $k \mapsto (k + 1) \bmod N$,
  bundled cyclic server permutation on `Fin N`, and cycle edges $\{k, (k + 1) \bmod N\}$ with
  injectivity for $N \ge 3$.
* `hetRingPolicy`, `homRingPolicy`: heterogeneous and homogeneous ring edge-selection policies on
  `ServerPair N`, evaluation on cycle and non-cycle edges, explicit four-server edge weights, and
  `edgeSupport` characterizations.
* `isProbDist_hetRingPolicy`, `isProbDist_homRingPolicy`: probability-distribution proofs for
  `hetRingPolicy N eps` (even $N \ge 4$, $\varepsilon \in [0, 1]$) and `homRingPolicy N`
  ($N \ge 3$).
* `hetRingPolicy_one_sub_eq_perm`, `alphaCoeff_hetRingPolicy_one_sub`,
  `homRingPolicy_permServerPair_cycleShiftPerm`: cyclic shift symmetry
  $\varepsilon \leftrightarrow 1 - \varepsilon$ of `hetRingPolicy`, invariance of `alphaCoeff`
  around $\varepsilon = 1 / 2$, and rotational invariance of `homRingPolicy`.
* `isCocStable_hetRingPolicy_four`, `isCocStable_homRingPolicy_four`,
  `cocQueuePMF_hetRingPolicy_four_symm`: subset-expansion stability of four-server heterogeneous
  and homogeneous ring systems for $0 < \lambda < \mu$ and symmetry of the stationary
  queue-length distribution around $\varepsilon = 1 / 2$.

## Source correspondence

Source file: `redundancy_systems_light_traffic_arxiv.tex`
(`arXiv:2111.05777v2`):

* Subsection 3.1: `ringSucc`, `ringEdge`, `ringEdge_injective`, `hetRingPolicy`,
  `homRingPolicy`, `hetRingPolicy_ringEdge`, `homRingPolicy_ringEdge`, `hetRingPolicy_fig1_example`,
  `isProbDist_hetRingPolicy`, `isProbDist_homRingPolicy`, `isCocStable_hetRingPolicy_four`,
  `isCocStable_homRingPolicy_four`.
* Subsection 3.1 symmetry discussion:
  `cycleShiftPerm`, `hetRingPolicy_one_sub_eq_perm`, `alphaCoeff_hetRingPolicy_one_sub`,
  `cocQueuePMF_hetRingPolicy_four_symm`.
* Section 4.2: `homRingPolicy`, `edgeSupport_homRingPolicy`,
  `edgeSupport_homRingPolicy_four`, `homRingPolicy_permServerPair_cycleShiftPerm`.

## Formalization Notes

None.
-/

public section

open ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2111_05777

/-! ### Cycle Successor, Cyclic Server Shift, and Ring Edges -/

section CycleEdges

/-- Cyclic successor $k \mapsto (k + 1) \bmod N$ on `Fin N`. -/
def ringSucc {N : ℕ} (k : Fin N) : Fin N :=
  ⟨(k.val + 1) % N, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩

/-- Definitional unfolding of `ringSucc`. -/
theorem ringSucc_def {N : ℕ} (k : Fin N) :
    ringSucc k = ⟨(k.val + 1) % N, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩ := by rfl

@[simp, grind =]
theorem val_ringSucc {N : ℕ} (k : Fin N) : (ringSucc k).val = (k.val + 1) % N := by rfl

/-- On $N \ge 2$ servers, no server equals its cyclic successor. -/
theorem ringSucc_ne_self {N : ℕ} (hN : 2 ≤ N) (k : Fin N) : ringSucc k ≠ k := by
  intro h
  have hval : (k.val + 1) % N = k.val := congrArg Fin.val h
  by_cases hlt : k.val + 1 < N
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · have heq : k.val + 1 = N := by omega
    rw [heq, Nat.mod_self] at hval; omega

/-- For even $N$, `ringSucc` flips the parity of `Fin.val`. -/
theorem even_val_ringSucc_iff {N : ℕ} (hEven : Even N) (k : Fin N) :
    Even (ringSucc k).val ↔ ¬ Even k.val := by
  rw [val_ringSucc]
  by_cases hlt : k.val + 1 < N
  · rw [Nat.mod_eq_of_lt hlt, Nat.even_add_one]
  · have heq : k.val + 1 = N := by omega
    have hnot : ¬ Even k.val := by rwa [← Nat.even_add_one, heq]
    rw [heq, Nat.mod_self]
    exact iff_of_true Even.zero hnot

/-- Cyclic shift permutation $k \mapsto (k + 1) \bmod N$ of the $N$ servers. -/
def cycleShiftPerm (N : ℕ) : Equiv.Perm (Fin N) where
  toFun := ringSucc
  invFun k := ⟨(k.val + N - 1) % N, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩
  left_inv k := by
    ext
    simp only [val_ringSucc]
    by_cases hlt : k.val + 1 < N
    · have h1 : (k.val + 1) % N + N - 1 = k.val + N := by rw [Nat.mod_eq_of_lt hlt]; omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
    · have heq : k.val + 1 = N := by omega
      have h1 : (k.val + 1) % N + N - 1 = N - 1 := by rw [heq, Nat.mod_self]; omega
      rw [h1, Nat.mod_eq_of_lt (by omega)]; omega
  right_inv k := by
    ext
    simp only [val_ringSucc]
    by_cases hk0 : k.val = 0
    · have h1 : (k.val + N - 1) % N = N - 1 := by
        rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      have h2 : N - 1 + 1 = N := by omega
      rw [h1, h2, Nat.mod_self, hk0]
    · have h1 : k.val + N - 1 = (k.val - 1) + N := by omega
      have hlt : k.val - 1 < N := by omega
      have h2 : (k.val - 1) + 1 = k.val := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt, h2, Nat.mod_eq_of_lt k.isLt]

/-- Definitional characterization of `cycleShiftPerm` on elements of `Fin N`. -/
theorem cycleShiftPerm_def (N : ℕ) (k : Fin N) : cycleShiftPerm N k = ringSucc k := by rfl

@[simp, grind =]
theorem cycleShiftPerm_apply {N : ℕ} (k : Fin N) : cycleShiftPerm N k = ringSucc k := by rfl

@[simp, grind =]
theorem ringSucc_symm_cycleShiftPerm {N : ℕ} (k : Fin N) :
    ringSucc ((cycleShiftPerm N).symm k) = k :=
  (cycleShiftPerm N).apply_symm_apply k

/-- `ringSucc` is injective on `Fin N`. -/
theorem ringSucc_injective {N : ℕ} : Function.Injective (@ringSucc N) :=
  (cycleShiftPerm N).injective

/-- The $k$-th cycle edge $\{k, (k + 1) \bmod N\}$ in an $N$-server system ($N \ge 2$). -/
def ringEdge {N : ℕ} (hN : 2 ≤ N) (k : Fin N) : ServerPair N :=
  mkServerPair k (ringSucc k) (ringSucc_ne_self hN k).symm

/-- Definitional unfolding of `ringEdge`. -/
theorem ringEdge_def {N : ℕ} (hN : 2 ≤ N) (k : Fin N) :
    ringEdge hN k = mkServerPair k (ringSucc k) (ringSucc_ne_self hN k).symm := by rfl

@[simp, grind =]
theorem pairServers_ringEdge {N : ℕ} (hN : 2 ≤ N) (k : Fin N) :
    pairServers (ringEdge hN k) = {k, ringSucc k} := by
  rw [ringEdge_def, pairServers_mkServerPair]

@[simp, grind =]
theorem permServerPair_cycleShiftPerm_ringEdge {N : ℕ} (hN : 2 ≤ N) (k : Fin N) :
    permServerPair (cycleShiftPerm N) (ringEdge hN k) = ringEdge hN (ringSucc k) := by
  apply pairServers_injective
  rw [pairServers_permServerPair, pairServers_ringEdge, pairServers_ringEdge,
    Finset.image_insert, Finset.image_singleton, cycleShiftPerm_apply, cycleShiftPerm_apply]

/-- For $N \ge 3$ servers, the $N$ cycle edges `ringEdge _ k` ($k \in \mathrm{Fin}\,N$) are
pairwise distinct. -/
theorem ringEdge_injective {N : ℕ} (hN : 3 ≤ N) :
    Function.Injective (ringEdge (by omega : 2 ≤ N)) := by
  intro j k h
  have hpair : ({j, ringSucc j} : Finset (Fin N)) = {k, ringSucc k} := by
    simpa only [pairServers_ringEdge] using congrArg pairServers h
  have hj_mem : j ∈ ({k, ringSucc k} : Finset (Fin N)) := hpair ▸ by simp
  have hk_mem : k ∈ ({j, ringSucc j} : Finset (Fin N)) := hpair.symm ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj_mem hk_mem
  rcases hj_mem with rfl | hjk
  · rfl
  · rcases hk_mem with rfl | hkj
    · rfl
    · exfalso
      have hjv : j.val = (k.val + 1) % N := by rw [hjk, val_ringSucc]
      have hkv : k.val = (j.val + 1) % N := by rw [hkj, val_ringSucc]
      by_cases h1 : k.val + 1 < N <;> by_cases h2 : j.val + 1 < N
      · rw [Nat.mod_eq_of_lt h1] at hjv; rw [Nat.mod_eq_of_lt h2] at hkv; omega
      · have hjN : j.val + 1 = N := by omega
        rw [Nat.mod_eq_of_lt h1] at hjv; rw [hjN, Nat.mod_self] at hkv; omega
      · have hkN : k.val + 1 = N := by omega
        rw [hkN, Nat.mod_self] at hjv; rw [Nat.mod_eq_of_lt h2] at hkv; omega
      · have hkN : k.val + 1 = N := by omega
        have hjN : j.val + 1 = N := by omega
        rw [hkN, Nat.mod_self] at hjv; omega

end CycleEdges

/-! ### Heterogeneous and Homogeneous Ring Policies -/

section RingPolicies

/-- Heterogeneous ring edge-selection policy on $N$ servers with parameter
$\varepsilon \in \mathbb{R}$: for $N \ge 3$, assigns weight $(1 - \varepsilon) \cdot 2 / N$ to
cycle edges `ringEdge _ k` with $k$ even (odd $1$-indexed server $i = k + 1$), weight
$\varepsilon \cdot 2 / N$ to cycle edges with $k$ odd (even $1$-indexed server $i = k + 1$), and
$0$ to all non-cycle server pairs (and for $N < 3$). -/
noncomputable def hetRingPolicy (N : ℕ) (eps : ℝ) (e : ServerPair N) : ℝ :=
  if hN : 3 ≤ N then
    ∑ k : Fin N,
      if ringEdge (by omega) k = e then
        if Even k.val then (1 - eps) * (2 / (N : ℝ)) else eps * (2 / (N : ℝ))
      else 0
  else 0

/-- Definitional unfolding of `hetRingPolicy`. -/
theorem hetRingPolicy_def (N : ℕ) (eps : ℝ) (e : ServerPair N) :
    hetRingPolicy N eps e =
      if hN : 3 ≤ N then
        ∑ k : Fin N,
          if ringEdge (by omega) k = e then
            if Even k.val then (1 - eps) * (2 / (N : ℝ)) else eps * (2 / (N : ℝ))
          else 0
      else 0 := by rfl

/-- Homogeneous ring edge-selection policy on $N$ servers ($\varepsilon = 1 / 2$), assigning uniform
weight $1 / N$ to each cycle edge for $N \ge 3$ and $0$ to all non-cycle server pairs. -/
noncomputable def homRingPolicy (N : ℕ) : ServerPair N → ℝ :=
  hetRingPolicy N (1 / 2)

/-- Definitional unfolding of `homRingPolicy`. -/
theorem homRingPolicy_def (N : ℕ) : homRingPolicy N = hetRingPolicy N (1 / 2) := by rfl

/-- Pointwise relation between `homRingPolicy` and `hetRingPolicy` at $\varepsilon = 1 / 2$. -/
theorem homRingPolicy_apply (N : ℕ) (e : ServerPair N) :
    homRingPolicy N e = hetRingPolicy N (1 / 2) e := by rfl

/-- On $N \ge 3$ servers, `hetRingPolicy N eps` evaluates at the $k$-th cycle edge to
$(1 - \varepsilon) \cdot 2 / N$ if $k$ is even and $\varepsilon \cdot 2 / N$ if $k$ is odd. -/
theorem hetRingPolicy_ringEdge {N : ℕ} (hN : 3 ≤ N) (eps : ℝ) (k : Fin N) :
    hetRingPolicy N eps (ringEdge (by omega) k) =
      if Even k.val then (1 - eps) * (2 / (N : ℝ)) else eps * (2 / (N : ℝ)) := by
  rw [hetRingPolicy_def]
  simp only [hN, ↓reduceDIte]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    have hne : ringEdge (by omega) j ≠ ringEdge (by omega) k := (ringEdge_injective hN).ne hjk
    simp [hne]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- `hetRingPolicy N eps e` vanishes whenever $e$ is distinct from all cycle edges `ringEdge hN k`.
-/
theorem hetRingPolicy_eq_zero_of_forall_ne_ringEdge {N : ℕ} {hN : 2 ≤ N} (eps : ℝ)
    {e : ServerPair N} (he : ∀ k : Fin N, ringEdge hN k ≠ e) :
    hetRingPolicy N eps e = 0 := by
  rw [hetRingPolicy_def]
  split_ifs with h3
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : ringEdge (by omega) k ≠ e := he k
    simp [hne]
  · rfl

/-- On $N \ge 3$ servers, `homRingPolicy N` assigns uniform weight $N^{-1}$ to every cycle edge. -/
theorem homRingPolicy_ringEdge {N : ℕ} (hN : 3 ≤ N) (k : Fin N) :
    homRingPolicy N (ringEdge (by omega) k) = ((N : ℝ))⁻¹ := by
  rw [homRingPolicy_apply, hetRingPolicy_ringEdge hN]
  split_ifs <;> ring

/-- `homRingPolicy N e` vanishes whenever $e$ is distinct from all cycle edges `ringEdge hN k`. -/
theorem homRingPolicy_eq_zero_of_forall_ne_ringEdge {N : ℕ} {hN : 2 ≤ N} {e : ServerPair N}
    (he : ∀ k : Fin N, ringEdge hN k ≠ e) :
    homRingPolicy N e = 0 :=
  hetRingPolicy_eq_zero_of_forall_ne_ringEdge (1 / 2) he

/-- For $\varepsilon \in [0, 1]$, `hetRingPolicy N eps` is pointwise nonnegative. -/
theorem hetRingPolicy_nonneg {N : ℕ} {eps : ℝ} (heps : eps ∈ Set.Icc (0 : ℝ) 1)
    (e : ServerPair N) : 0 ≤ hetRingPolicy N eps e := by
  rw [hetRingPolicy_def]
  split_ifs with hN
  · refine Finset.sum_nonneg fun k _ ↦ ?_
    split_ifs with hke hk_even
    · exact mul_nonneg (sub_nonneg.mpr heps.2) (div_nonneg zero_le_two (Nat.cast_nonneg N))
    · exact mul_nonneg heps.1 (div_nonneg zero_le_two (Nat.cast_nonneg N))
    · exact le_rfl
  · exact le_rfl

/-- `homRingPolicy N` is pointwise nonnegative for every $N$. -/
theorem homRingPolicy_nonneg (N : ℕ) (e : ServerPair N) : 0 ≤ homRingPolicy N e :=
  hetRingPolicy_nonneg ⟨by norm_num, by norm_num⟩ e

/-- For even $N \ge 4$ and $\varepsilon \in [0, 1]$, `hetRingPolicy N eps` is a probability
distribution on `ServerPair N`. -/
theorem isProbDist_hetRingPolicy {N : ℕ} (hN : 4 ≤ N) (hEven : Even N) {eps : ℝ}
    (heps : eps ∈ Set.Icc (0 : ℝ) 1) : IsProbDist (hetRingPolicy N eps) := by
  rw [isProbDist_iff]
  refine ⟨hetRingPolicy_nonneg heps, ?_⟩
  have h3 : 3 ≤ N := by omega
  simp_rw [hetRingPolicy_def]
  simp only [h3, ↓reduceDIte]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  let f : Fin N → ℝ := fun k ↦
    if Even k.val then (1 - eps) * (2 / (N : ℝ)) else eps * (2 / (N : ℝ))
  change (∑ k : Fin N, f k) = 1
  have hshift : (∑ k : Fin N, f (ringSucc k)) = ∑ k : Fin N, f k :=
    Equiv.sum_comp (cycleShiftPerm N) f
  have hpair : ∀ k : Fin N, f k + f (ringSucc k) = 2 / (N : ℝ) := fun k ↦ by
    simp only [f, even_val_ringSucc_iff hEven k]
    by_cases hk : Even k.val <;> simp [hk] <;> ring
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hdouble : (∑ k : Fin N, f k) + (∑ k : Fin N, f k) = 2 := by
    calc (∑ k : Fin N, f k) + (∑ k : Fin N, f k)
        = (∑ k : Fin N, f k) + (∑ k : Fin N, f (ringSucc k)) := by rw [hshift]
      _ = ∑ k : Fin N, (f k + f (ringSucc k)) := Finset.sum_add_distrib.symm
      _ = ∑ _k : Fin N, (2 / (N : ℝ)) := Finset.sum_congr rfl fun k _ ↦ hpair k
      _ = (N : ℝ) * (2 / (N : ℝ)) := by simp
      _ = 2 := mul_div_cancel₀ 2 hN_ne
  linarith

/-- Specialization of `isProbDist_hetRingPolicy` to open intervals $\varepsilon \in (0, 1)$. -/
theorem isProbDist_hetRingPolicy_of_mem_Ioo {N : ℕ} (hN : 4 ≤ N) (hEven : Even N) {eps : ℝ}
    (heps : eps ∈ Set.Ioo (0 : ℝ) 1) : IsProbDist (hetRingPolicy N eps) :=
  isProbDist_hetRingPolicy hN hEven (Set.Ioo_subset_Icc_self heps)

/-- For $N = 4$ and $\varepsilon \in (0, 1)$, `hetRingPolicy 4 eps` is a probability distribution
on `ServerPair 4`. -/
theorem isProbDist_hetRingPolicy_four {eps : ℝ} (heps : eps ∈ Set.Ioo (0 : ℝ) 1) :
    IsProbDist (hetRingPolicy 4 eps) :=
  isProbDist_hetRingPolicy_of_mem_Ioo (by decide) (by decide) heps

/-- For every $N \ge 3$, `homRingPolicy N` is a probability distribution on `ServerPair N`. -/
theorem isProbDist_homRingPolicy {N : ℕ} (hN : 3 ≤ N) : IsProbDist (homRingPolicy N) := by
  rw [isProbDist_iff]
  refine ⟨homRingPolicy_nonneg N, ?_⟩
  simp_rw [homRingPolicy_apply, hetRingPolicy_def]
  simp only [hN, ↓reduceDIte]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hterm : ∀ k : Fin N,
      (if Even k.val then (1 - (1 / 2 : ℝ)) * (2 / (N : ℝ)) else (1 / 2 : ℝ) * (2 / (N : ℝ))) =
        ((N : ℝ))⁻¹ := fun k ↦ by split_ifs <;> ring
  simp_rw [hterm]
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hN_ne]

/-- On $N \ge 3$ servers with $\varepsilon \in (0, 1)$, `edgeSupport (hetRingPolicy N eps)` consists
precisely of the $N$ cycle edges. -/
theorem edgeSupport_hetRingPolicy {N : ℕ} (hN : 3 ≤ N) {eps : ℝ}
    (heps : eps ∈ Set.Ioo (0 : ℝ) 1) :
    edgeSupport (hetRingPolicy N eps) = Finset.univ.image (ringEdge (by omega)) := by
  ext e
  rw [mem_edgeSupport_iff, Finset.mem_image]
  constructor
  · intro hpos
    by_contra! hne
    have h0 := hetRingPolicy_eq_zero_of_forall_ne_ringEdge eps fun k ↦ hne k (Finset.mem_univ k)
    linarith
  · rintro ⟨k, _, rfl⟩
    rw [hetRingPolicy_ringEdge hN]
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    split_ifs
    · exact mul_pos (sub_pos.mpr heps.2) (div_pos zero_lt_two hN_pos)
    · exact mul_pos heps.1 (div_pos zero_lt_two hN_pos)

/-- On $N \ge 3$ servers, `edgeSupport (homRingPolicy N)` consists precisely of the $N$ cycle edges.
-/
theorem edgeSupport_homRingPolicy {N : ℕ} (hN : 3 ≤ N) :
    edgeSupport (homRingPolicy N) = Finset.univ.image (ringEdge (by omega)) :=
  edgeSupport_hetRingPolicy hN ⟨by norm_num, by norm_num⟩

/-- On $N \ge 3$ servers with $\varepsilon \in (0, 1)$, `hetRingPolicy N eps` has exactly $N$
supported edges. -/
theorem card_edgeSupport_hetRingPolicy {N : ℕ} (hN : 3 ≤ N) {eps : ℝ}
    (heps : eps ∈ Set.Ioo (0 : ℝ) 1) :
    (edgeSupport (hetRingPolicy N eps)).card = N := by
  rw [edgeSupport_hetRingPolicy hN heps, Finset.card_image_of_injective _ (ringEdge_injective hN),
    Finset.card_univ, Fintype.card_fin]

/-- On $N \ge 3$ servers, `homRingPolicy N` has exactly $N$ supported edges. -/
theorem card_edgeSupport_homRingPolicy {N : ℕ} (hN : 3 ≤ N) :
    (edgeSupport (homRingPolicy N)).card = N :=
  card_edgeSupport_hetRingPolicy hN ⟨by norm_num, by norm_num⟩

end RingPolicies

/-! ### Cyclic Symmetry Around $\varepsilon = 1 / 2$ -/

section Symmetry

/-- For even $N \ge 4$, replacing $\varepsilon$ by $1 - \varepsilon$ in `hetRingPolicy` is induced
by the cyclic server shift `cycleShiftPerm N`. -/
theorem hetRingPolicy_one_sub_eq_perm {N : ℕ} (hN : 4 ≤ N) (hEven : Even N) (eps : ℝ)
    (e : ServerPair N) :
    hetRingPolicy N (1 - eps) e = hetRingPolicy N eps (permServerPair (cycleShiftPerm N) e) := by
  have h3 : 3 ≤ N := by omega
  rw [hetRingPolicy_def, hetRingPolicy_def]
  simp only [h3, ↓reduceDIte]
  let g : Fin N → ℝ := fun k ↦
    if ringEdge (by omega) k = permServerPair (cycleShiftPerm N) e then
      if Even k.val then (1 - eps) * (2 / (N : ℝ)) else eps * (2 / (N : ℝ))
    else 0
  change _ = ∑ k : Fin N, g k
  rw [← Equiv.sum_comp (cycleShiftPerm N) g]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [g, cycleShiftPerm_apply, ← permServerPair_cycleShiftPerm_ringEdge (by omega : 2 ≤ N),
    (permServerPair (cycleShiftPerm N)).injective.eq_iff, even_val_ringSucc_iff hEven k]
  by_cases hke : ringEdge (by omega) k = e
  · subst hke
    by_cases hk : Even k.val <;> simp [hk]
  · simp [hke]

/-- Functional form of `hetRingPolicy_one_sub_eq_perm`. -/
theorem hetRingPolicy_one_sub_comp {N : ℕ} (hN : 4 ≤ N) (hEven : Even N) (eps : ℝ) :
    hetRingPolicy N (1 - eps) = hetRingPolicy N eps ∘ permServerPair (cycleShiftPerm N) :=
  funext (hetRingPolicy_one_sub_eq_perm hN hEven eps)

/-- For even $N \ge 4$, the occupancy polynomial $\alpha_q$ of `hetRingPolicy N eps` is symmetric
under $\varepsilon \mapsto 1 - \varepsilon$. -/
theorem alphaCoeff_hetRingPolicy_one_sub {N : ℕ} (hN : 4 ≤ N) (hEven : Even N) (eps : ℝ)
    (q : ℕ) :
    alphaCoeff N (hetRingPolicy N (1 - eps)) q = alphaCoeff N (hetRingPolicy N eps) q := by
  rw [hetRingPolicy_one_sub_comp hN hEven eps, alphaCoeff_perm]

/-- Rotational invariance of `homRingPolicy N` under `cycleShiftPerm N`. -/
@[simp, grind =]
theorem homRingPolicy_permServerPair_cycleShiftPerm (N : ℕ) (e : ServerPair N) :
    homRingPolicy N (permServerPair (cycleShiftPerm N) e) = homRingPolicy N e := by
  by_cases h3 : 3 ≤ N
  · rw [homRingPolicy_apply, homRingPolicy_apply, hetRingPolicy_def, hetRingPolicy_def]
    simp only [h3, ↓reduceDIte]
    let g : Fin N → ℝ := fun k ↦
      if ringEdge (by omega) k = permServerPair (cycleShiftPerm N) e then
        if Even k.val then (1 - (1 / 2 : ℝ)) * (2 / (N : ℝ)) else (1 / 2 : ℝ) * (2 / (N : ℝ))
      else 0
    change (∑ k : Fin N, g k) = _
    rw [← Equiv.sum_comp (cycleShiftPerm N) g]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [g, cycleShiftPerm_apply, ← permServerPair_cycleShiftPerm_ringEdge (by omega : 2 ≤ N),
      (permServerPair (cycleShiftPerm N)).injective.eq_iff]
    split_ifs <;> ring
  · rw [homRingPolicy_apply, homRingPolicy_apply, hetRingPolicy_def, hetRingPolicy_def]
    simp [h3]

end Symmetry

/-! ### Four-Server Evaluations, Stability, and Stationary Queue-Length Symmetry -/

section FourServers

/-- Cycle edge $0$ on four servers is $\{0, 1\}$. -/
theorem ringEdge_four_zero :
    ringEdge (by decide : 2 ≤ 4) 0 = mkServerPair 0 1 (by decide) := by
  apply pairServers_injective; rw [pairServers_ringEdge, pairServers_mkServerPair]; decide

/-- Cycle edge $1$ on four servers is $\{1, 2\}$. -/
theorem ringEdge_four_one :
    ringEdge (by decide : 2 ≤ 4) 1 = mkServerPair 1 2 (by decide) := by
  apply pairServers_injective; rw [pairServers_ringEdge, pairServers_mkServerPair]; decide

/-- Cycle edge $2$ on four servers is $\{2, 3\}$. -/
theorem ringEdge_four_two :
    ringEdge (by decide : 2 ≤ 4) 2 = mkServerPair 2 3 (by decide) := by
  apply pairServers_injective; rw [pairServers_ringEdge, pairServers_mkServerPair]; decide

/-- Cycle edge $3$ on four servers is $\{3, 0\}$. -/
theorem ringEdge_four_three :
    ringEdge (by decide : 2 ≤ 4) 3 = mkServerPair 3 0 (by decide) := by
  apply pairServers_injective; rw [pairServers_ringEdge, pairServers_mkServerPair]; decide

@[simp, grind =]
theorem hetRingPolicy_four_01 (eps : ℝ) (h : (0 : Fin 4) ≠ 1 := by decide) :
    hetRingPolicy 4 eps (mkServerPair 0 1 h) = (1 - eps) / 2 := by
  rw [← ringEdge_four_zero, hetRingPolicy_ringEdge (by decide : 3 ≤ 4)]
  simp only [Fin.val_zero, Even.zero, ↓reduceIte, Nat.cast_ofNat]; ring

@[simp, grind =]
theorem hetRingPolicy_four_12 (eps : ℝ) (h : (1 : Fin 4) ≠ 2 := by decide) :
    hetRingPolicy 4 eps (mkServerPair 1 2 h) = eps / 2 := by
  rw [← ringEdge_four_one, hetRingPolicy_ringEdge (by decide : 3 ≤ 4)]
  have hodd : ¬ Even (1 : Fin 4).val := by decide
  simp only [hodd, ↓reduceIte, Nat.cast_ofNat]; ring

@[simp, grind =]
theorem hetRingPolicy_four_23 (eps : ℝ) (h : (2 : Fin 4) ≠ 3 := by decide) :
    hetRingPolicy 4 eps (mkServerPair 2 3 h) = (1 - eps) / 2 := by
  rw [← ringEdge_four_two, hetRingPolicy_ringEdge (by decide : 3 ≤ 4)]
  have hev : Even (2 : Fin 4).val := by decide
  simp only [hev, ↓reduceIte, Nat.cast_ofNat]; ring

@[simp, grind =]
theorem hetRingPolicy_four_30 (eps : ℝ) (h : (3 : Fin 4) ≠ 0 := by decide) :
    hetRingPolicy 4 eps (mkServerPair 3 0 h) = eps / 2 := by
  rw [← ringEdge_four_three, hetRingPolicy_ringEdge (by decide : 3 ≤ 4)]
  have hodd : ¬ Even (3 : Fin 4).val := by decide
  simp only [hodd, ↓reduceIte, Nat.cast_ofNat]; ring

@[simp, grind =]
theorem hetRingPolicy_four_03 (eps : ℝ) (h : (0 : Fin 4) ≠ 3 := by decide) :
    hetRingPolicy 4 eps (mkServerPair 0 3 h) = eps / 2 := by
  rw [mkServerPair_comm, hetRingPolicy_four_30]

@[simp, grind =]
theorem hetRingPolicy_four_02 (eps : ℝ) (h : (0 : Fin 4) ≠ 2 := by decide) :
    hetRingPolicy 4 eps (mkServerPair 0 2 h) = 0 := by
  refine hetRingPolicy_eq_zero_of_forall_ne_ringEdge (hN := (by decide : 2 ≤ 4)) eps fun k heq ↦ ?_
  have hpair : ({k, ringSucc k} : Finset (Fin 4)) = {0, 2} := by
    simpa only [pairServers_ringEdge, pairServers_mkServerPair] using congrArg pairServers heq
  fin_cases k <;> exact absurd hpair (by decide)

@[simp, grind =]
theorem hetRingPolicy_four_13 (eps : ℝ) (h : (1 : Fin 4) ≠ 3 := by decide) :
    hetRingPolicy 4 eps (mkServerPair 1 3 h) = 0 := by
  refine hetRingPolicy_eq_zero_of_forall_ne_ringEdge (hN := (by decide : 2 ≤ 4)) eps fun k heq ↦ ?_
  have hpair : ({k, ringSucc k} : Finset (Fin 4)) = {1, 3} := by
    simpa only [pairServers_ringEdge, pairServers_mkServerPair] using congrArg pairServers heq
  fin_cases k <;> exact absurd hpair (by decide)

@[simp, grind =]
theorem homRingPolicy_four_01 (h : (0 : Fin 4) ≠ 1 := by decide) :
    homRingPolicy 4 (mkServerPair 0 1 h) = 1 / 4 := by
  rw [homRingPolicy_apply, hetRingPolicy_four_01]; norm_num

@[simp, grind =]
theorem homRingPolicy_four_12 (h : (1 : Fin 4) ≠ 2 := by decide) :
    homRingPolicy 4 (mkServerPair 1 2 h) = 1 / 4 := by
  rw [homRingPolicy_apply, hetRingPolicy_four_12]; norm_num

@[simp, grind =]
theorem homRingPolicy_four_23 (h : (2 : Fin 4) ≠ 3 := by decide) :
    homRingPolicy 4 (mkServerPair 2 3 h) = 1 / 4 := by
  rw [homRingPolicy_apply, hetRingPolicy_four_23]; norm_num

@[simp, grind =]
theorem homRingPolicy_four_30 (h : (3 : Fin 4) ≠ 0 := by decide) :
    homRingPolicy 4 (mkServerPair 3 0 h) = 1 / 4 := by
  rw [homRingPolicy_apply, hetRingPolicy_four_30]; norm_num

@[simp, grind =]
theorem homRingPolicy_four_03 (h : (0 : Fin 4) ≠ 3 := by decide) :
    homRingPolicy 4 (mkServerPair 0 3 h) = 1 / 4 := by
  rw [homRingPolicy_apply, hetRingPolicy_four_03]; norm_num

@[simp, grind =]
theorem homRingPolicy_four_02 (h : (0 : Fin 4) ≠ 2 := by decide) :
    homRingPolicy 4 (mkServerPair 0 2 h) = 0 := by
  rw [homRingPolicy_apply, hetRingPolicy_four_02]

@[simp, grind =]
theorem homRingPolicy_four_13 (h : (1 : Fin 4) ≠ 3 := by decide) :
    homRingPolicy 4 (mkServerPair 1 3 h) = 0 := by
  rw [homRingPolicy_apply, hetRingPolicy_four_13]

/-- Concrete check of `hetRingPolicy 4 (3 / 4)` matching the four-server example weights $1 / 8$
and $3 / 8$. -/
theorem hetRingPolicy_fig1_example :
    hetRingPolicy 4 (3 / 4) (mkServerPair 0 1 (by decide)) = 1 / 8 ∧
      hetRingPolicy 4 (3 / 4) (mkServerPair 1 2 (by decide)) = 3 / 8 ∧
      hetRingPolicy 4 (3 / 4) (mkServerPair 2 3 (by decide)) = 1 / 8 ∧
      hetRingPolicy 4 (3 / 4) (mkServerPair 3 0 (by decide)) = 3 / 8 := by
  simp only [hetRingPolicy_four_01, hetRingPolicy_four_12, hetRingPolicy_four_23,
    hetRingPolicy_four_30]
  norm_num

/-- Explicit four-edge support `{01, 12, 23, 30}` of `hetRingPolicy 4 eps` for
$\varepsilon \in (0, 1)$. -/
theorem edgeSupport_hetRingPolicy_four {eps : ℝ} (heps : eps ∈ Set.Ioo (0 : ℝ) 1) :
    edgeSupport (hetRingPolicy 4 eps) =
      {mkServerPair 0 1 (by decide), mkServerPair 1 2 (by decide),
        mkServerPair 2 3 (by decide), mkServerPair 3 0 (by decide)} := by
  rw [edgeSupport_hetRingPolicy (by decide : 3 ≤ 4) heps]
  have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rw [huniv]
  simp only [Finset.image_insert, Finset.image_singleton, ringEdge_four_zero, ringEdge_four_one,
    ringEdge_four_two, ringEdge_four_three]

/-- Explicit four-edge support `{01, 12, 23, 30}` of `homRingPolicy 4`. -/
theorem edgeSupport_homRingPolicy_four :
    edgeSupport (homRingPolicy 4) =
      {mkServerPair 0 1 (by decide), mkServerPair 1 2 (by decide),
        mkServerPair 2 3 (by decide), mkServerPair 3 0 (by decide)} :=
  edgeSupport_hetRingPolicy_four ⟨by norm_num, by norm_num⟩

private lemma hetRingPolicy_four_le_half {eps : ℝ} (heps : eps ∈ Set.Icc (0 : ℝ) 1)
    (e : ServerPair 4) : hetRingPolicy 4 eps e ≤ 1 / 2 := by
  by_cases hex : ∃ k : Fin 4, ringEdge (by decide) k = e
  · obtain ⟨k, rfl⟩ := hex
    rw [hetRingPolicy_ringEdge (by decide : 3 ≤ 4)]
    split_ifs <;> linarith [heps.1, heps.2]
  · push Not at hex
    rw [hetRingPolicy_eq_zero_of_forall_ne_ringEdge eps hex]
    norm_num

/-- For $\varepsilon \in [0, 1]$ and $0 < \lambda < \mu$, `hetRingPolicy 4 eps` satisfies the
four-server redundancy c.o.c. stability condition `IsCocStable 4 lam mu (hetRingPolicy 4 eps)`. -/
theorem isCocStable_hetRingPolicy_four_of_mem_Icc {eps lam mu : ℝ}
    (heps : eps ∈ Set.Icc (0 : ℝ) 1) (hlam : 0 < lam) (hlt : lam < mu) :
    IsCocStable 4 lam mu (hetRingPolicy 4 eps) := by
  have hmu : 0 < mu := hlam.trans hlt
  have hP : IsProbDist (hetRingPolicy 4 eps) :=
    isProbDist_hetRingPolicy (by decide) (by decide) heps
  rw [isCocStable_iff]
  refine ⟨hlam, hmu, fun S hS _ ↦ ?_⟩
  set U := coveredEdgeSet S
  have hU_ge : 2 ≤ U.card := two_le_card_coveredEdgeSet hS
  have hU_le : U.card ≤ 4 := (Finset.card_le_univ U).trans_eq (Fintype.card_fin 4)
  have hcases : U.card = 2 ∨ U.card = 3 ∨ U.card = 4 := by omega
  rcases hcases with hU2 | hU3 | hU4
  · have hScard : S.card = 1 := by
      have hle : S.card ≤ 1 := by
        simpa [U, hU2] using card_le_choose_two_coveredEdgeSet S
      have hge : 1 ≤ S.card := Finset.card_pos.mpr hS
      omega
    obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hScard
    have he_le : hetRingPolicy 4 eps e ≤ 1 / 2 := hetRingPolicy_four_le_half heps e
    rw [Finset.sum_singleton, hU2]
    push_cast
    nlinarith
  · have hex_out : ∃ v : Fin 4, v ∉ U := by
      by_contra! hall
      have hU_univ : U = Finset.univ := Finset.eq_univ_of_forall hall
      have h4 : U.card = 4 := by simp [hU_univ]
      omega
    obtain ⟨v, hv⟩ := hex_out
    let k₂ : Fin 4 := (cycleShiftPerm 4).symm v
    let e₁ : ServerPair 4 := ringEdge (by decide) v
    let e₂ : ServerPair 4 := ringEdge (by decide) k₂
    have hk₂_succ : ringSucc k₂ = v := ringSucc_symm_cycleShiftPerm v
    have hvk₂ : v ≠ k₂ := fun h ↦ ringSucc_ne_self (by decide) v (by simpa [← h] using hk₂_succ)
    have he₁₂ : e₁ ≠ e₂ := (ringEdge_injective (by decide : 3 ≤ 4)).ne hvk₂
    have he₁_not : e₁ ∉ S := fun hm ↦ hv (mem_coveredEdgeSet_iff.mpr ⟨e₁, hm, by simp [e₁]⟩)
    have he₂_not : e₂ ∉ S := fun hm ↦
      hv (mem_coveredEdgeSet_iff.mpr ⟨e₂, hm, by simp [e₂, hk₂_succ]⟩)
    have he₁₂_sum : hetRingPolicy 4 eps e₁ + hetRingPolicy 4 eps e₂ = 1 / 2 := by
      simp only [e₁, e₂, ← hk₂_succ, hetRingPolicy_ringEdge (by decide : 3 ≤ 4),
        even_val_ringSucc_iff (by decide : Even 4) k₂]
      by_cases hk : Even k₂.val <;> simp [hk] <;> ring
    have htot : hetRingPolicy 4 eps e₁ +
        (hetRingPolicy 4 eps e₂ + ∑ e ∈ S, hetRingPolicy 4 eps e) ≤ 1 := by
      classical
      have he₁_nin : e₁ ∉ insert e₂ S := by simp [he₁₂, he₁_not]
      rw [← Finset.sum_insert he₂_not, ← Finset.sum_insert he₁_nin, ← hP.sum_eq_one]
      exact Finset.sum_le_univ_sum_of_nonneg hP.nonneg
    have hS_le : ∑ e ∈ S, hetRingPolicy 4 eps e ≤ 1 / 2 := by linarith
    rw [hU3]
    push_cast
    nlinarith
  · have hS_le : ∑ e ∈ S, hetRingPolicy 4 eps e ≤ 1 :=
      hP.sum_eq_one ▸ Finset.sum_le_univ_sum_of_nonneg hP.nonneg
    rw [hU4]
    push_cast
    nlinarith

/-- For $\varepsilon \in (0, 1)$ and $0 < \lambda < \mu$, `hetRingPolicy 4 eps` satisfies
`IsCocStable 4 lam mu (hetRingPolicy 4 eps)`. -/
theorem isCocStable_hetRingPolicy_four {eps lam mu : ℝ} (heps : eps ∈ Set.Ioo (0 : ℝ) 1)
    (hlam : 0 < lam) (hlt : lam < mu) :
    IsCocStable 4 lam mu (hetRingPolicy 4 eps) :=
  isCocStable_hetRingPolicy_four_of_mem_Icc (Set.Ioo_subset_Icc_self heps) hlam hlt

/-- Exact stability characterization for the four-server heterogeneous ring system
($\varepsilon \in (0, 1)$): `IsCocStable 4 lam mu (hetRingPolicy 4 eps)` holds iff
$0 < \lambda < \mu$. -/
theorem isCocStable_hetRingPolicy_four_iff {eps lam mu : ℝ} (heps : eps ∈ Set.Ioo (0 : ℝ) 1) :
    IsCocStable 4 lam mu (hetRingPolicy 4 eps) ↔ 0 < lam ∧ lam < mu :=
  ⟨fun h ↦ ⟨h.lam_pos, h.lam_lt_mu (isProbDist_hetRingPolicy_four heps)⟩,
    fun ⟨hlam, hlt⟩ ↦ isCocStable_hetRingPolicy_four heps hlam hlt⟩

/-- For $0 < \lambda < \mu$, `homRingPolicy 4` satisfies `IsCocStable 4 lam mu (homRingPolicy 4)`.
-/
theorem isCocStable_homRingPolicy_four {lam mu : ℝ} (hlam : 0 < lam) (hlt : lam < mu) :
    IsCocStable 4 lam mu (homRingPolicy 4) :=
  isCocStable_hetRingPolicy_four ⟨by norm_num, by norm_num⟩ hlam hlt

/-- Exact stability characterization for the four-server homogeneous ring system:
`IsCocStable 4 lam mu (homRingPolicy 4)` holds iff $0 < \lambda < \mu$. -/
theorem isCocStable_homRingPolicy_four_iff {lam mu : ℝ} :
    IsCocStable 4 lam mu (homRingPolicy 4) ↔ 0 < lam ∧ lam < mu :=
  isCocStable_hetRingPolicy_four_iff ⟨by norm_num, by norm_num⟩

/-- Two stable policies on $N$ servers with identical occupancy polynomials $\alpha_q$ induce the
same stationary queue-length `PMF`. -/
theorem cocQueuePMF_eq_of_alphaCoeff_eq {N : ℕ} {lam mu : ℝ} {P₁ P₂ : ServerPair N → ℝ}
    (hP₁ : IsProbDist P₁) (hStab₁ : IsCocStable N lam mu P₁)
    (hP₂ : IsProbDist P₂) (hStab₂ : IsCocStable N lam mu P₂)
    (halpha : ∀ q : ℕ, alphaCoeff N P₁ q = alphaCoeff N P₂ q) :
    cocQueuePMF N lam mu P₁ hP₁ hStab₁ = cocQueuePMF N lam mu P₂ hP₂ hStab₂ := by
  have hnorm : cocNormConst N lam mu P₁ = cocNormConst N lam mu P₂ := by
    rw [cocNormConst_def, cocNormConst_def, tsum_cocUnnormWeight_eq_tsum_alphaCoeff hP₁ hStab₁,
      tsum_cocUnnormWeight_eq_tsum_alphaCoeff hP₂ hStab₂]
    exact congrArg Inv.inv (tsum_congr fun q ↦ by rw [halpha q])
  ext q
  have hreal : (cocQueuePMF N lam mu P₁ hP₁ hStab₁ q).toReal =
      (cocQueuePMF N lam mu P₂ hP₂ hStab₂ q).toReal := by
    rw [cocQueuePMF_apply_toReal_eq_zero_mul_alphaCoeff N hP₁ hStab₁ q,
      cocQueuePMF_apply_toReal_eq_zero_mul_alphaCoeff N hP₂ hStab₂ q,
      cocQueuePMF_zero_toReal N hP₁ hStab₁, cocQueuePMF_zero_toReal N hP₂ hStab₂, hnorm, halpha q]
  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top (cocQueuePMF N lam mu P₁ hP₁ hStab₁) q),
    ← ENNReal.ofReal_toReal (PMF.apply_ne_top (cocQueuePMF N lam mu P₂ hP₂ hStab₂) q), hreal]

/-- Symmetry of the stationary queue-length `PMF` of the four-server heterogeneous ring system
around $\varepsilon = 1 / 2$: replacing $\varepsilon \in (0, 1)$ by $1 - \varepsilon$ leaves
`cocQueuePMF` unchanged. -/
theorem cocQueuePMF_hetRingPolicy_four_symm {eps lam mu : ℝ} (heps : eps ∈ Set.Ioo (0 : ℝ) 1)
    (hlam : 0 < lam) (hlt : lam < mu) :
    cocQueuePMF 4 lam mu (hetRingPolicy 4 (1 - eps))
      (isProbDist_hetRingPolicy_four ⟨by linarith [heps.2], by linarith [heps.1]⟩)
      (isCocStable_hetRingPolicy_four ⟨by linarith [heps.2], by linarith [heps.1]⟩ hlam hlt) =
    cocQueuePMF 4 lam mu (hetRingPolicy 4 eps)
      (isProbDist_hetRingPolicy_four heps)
      (isCocStable_hetRingPolicy_four heps hlam hlt) :=
  cocQueuePMF_eq_of_alphaCoeff_eq _ _ _ _
    (alphaCoeff_hetRingPolicy_one_sub (by decide) (by decide) eps)

end FourServers


end Papers.arxiv_2111_05777
