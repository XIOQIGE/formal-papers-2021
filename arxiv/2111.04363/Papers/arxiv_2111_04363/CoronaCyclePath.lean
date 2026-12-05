module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhipeng Gao, Changqing Xi, Jun Yue, "The
   restrained double Roman domination and graph operations", arXiv:2111.04363 (v1),
   https://arxiv.org/abs/2111.04363. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_04363.Corona

/-!
# Double Roman and Restrained Double Roman Domination of Cycle and Path Coronas

Exact formulas and structural triple-weight inequalities for double Roman domination and restrained
double Roman domination on the cycle coronas $C_n \odot K_1$ and path coronas $P_n \odot K_1$ in
standard Lean axioms.

## Main declarations

- **Cyclic shift and arithmetic infrastructure**:
  `cycShift`, `cycShift_def`, `val_cycShift`, `cycNext1`, `cycNext2`,
  `val_cycNext1`, `val_cycNext2`, `ceil_seven_mul_div_three`,
  `ceil_seven_mul_div_three_mod_three`.
- **Consecutive triple-weight lower bounds on $C_n \odot K_1$ and $P_n \odot K_1$**:
  `seven_le_coronaUnitWeight_triple_cycleGraph_of_drd`,
  `seven_le_coronaUnitWeight_triple_cycleGraph`,
  `seven_le_coronaUnitWeight_triple_pathGraph_of_drd`,
  `seven_le_coronaUnitWeight_triple_pathGraph`.
- **Double Roman domination number of $C_n \odot K_1$**:
  `doubleRomanDominationNumber_cycleGraph_corona_unit`,
  `doubleRomanDominationNumber_cycleGraph_corona_unit_eq_div`,
  `doubleRomanDominationNumber_cycleGraph_corona_unit_mod_three`,
  `doubleRomanDominationNumber_cycleGraph_corona_of_unique`.
- **Restrained double Roman domination number of $C_n \odot K_1$**:
  `cycleGraph_corona_unit_claim_ge_nine`,
  `cycleGraph_corona_unit_claim_card_eq_eight`,
  `restrainedDoubleRomanDominationNumber_cycleGraph_corona_unit`,
  `restrainedDoubleRomanDominationNumber_cycleGraph_corona_of_unique`.
- **Restrained double Roman domination number of $P_n \odot K_1$**:
  `restrainedDoubleRomanDominationNumber_pathGraph_corona_unit`,
  `restrainedDoubleRomanDominationNumber_pathGraph_corona_of_unique`.

## Source correspondence

Corresponds to Section 5 of `arXiv:2111.04363v1`
(`The-restrained-double-Roman-domination-number-and-graph-operations.tex`, lines 617–727):
- Section 5, Theorem 5.4, `` (lines 618–629): exact formula
  $\gamma_{dR}(C_n \odot K_1) = \lceil 7n / 3 \rceil$ and residue-class forms modulo $3$.
- Section 5, Lemma 5.5, `` (lines 632–642): triple unit-weight lower bound
  $f_j + f_{j+1} + f_{j+2} \ge 7$ on $C_n \odot K_1$ and $P_n \odot K_1$.
- Section 5, Theorem 5.6, `` (lines 645–698), together with Claim 5.1,
  `` (lines 672–683), and Claim 5.2, `` (lines 685–690): exact
  formula for $\gamma_{rdR}(C_n \odot K_1)$.
- Section 5, Theorem 5.7, `` (lines 700–726): exact formula for
  $\gamma_{rdR}(P_n \odot K_1)$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_04363

/-! ### 1. Cyclic Shifts, Cycle Adjacency, and Ceiling Arithmetic -/

section Infrastructure

/-- Cyclic shift of `j : Fin n` forward by `k` steps modulo `n`. -/
def cycShift {n : ℕ} (k : ℕ) (j : Fin n) : Fin n :=
  ⟨(j.1 + k) % n, Nat.mod_lt _ j.pos⟩

/-- Definitional unfolding of `cycShift`. -/
lemma cycShift_def {n : ℕ} (k : ℕ) (j : Fin n) :
    cycShift k j = ⟨(j.1 + k) % n, Nat.mod_lt _ j.pos⟩ := rfl

/-- Underlying natural-number value of `cycShift k j`. -/
@[simp, grind =]
lemma val_cycShift {n : ℕ} (k : ℕ) (j : Fin n) :
    (cycShift k j).1 = (j.1 + k) % n := rfl

/-- Cyclic one-step successor `(j + 1) mod n` on `Fin n`. -/
abbrev cycNext1 {n : ℕ} (j : Fin n) : Fin n := cycShift 1 j

/-- Cyclic two-step successor `(j + 2) mod n` on `Fin n`. -/
abbrev cycNext2 {n : ℕ} (j : Fin n) : Fin n := cycShift 2 j

/-- Underlying natural-number value of `cycNext1 j`. -/
lemma val_cycNext1 {n : ℕ} (j : Fin n) : (cycNext1 j).1 = (j.1 + 1) % n := rfl

/-- Underlying natural-number value of `cycNext2 j`. -/
lemma val_cycNext2 {n : ℕ} (j : Fin n) : (cycNext2 j).1 = (j.1 + 2) % n := rfl

private lemma cycShift_cycShift {n : ℕ} (a b : ℕ) (j : Fin n) :
    cycShift b (cycShift a j) = cycShift (a + b) j := by
  ext
  simp [cycShift, Nat.add_assoc]

private lemma cycNext1_cycNext1 {n : ℕ} (j : Fin n) :
    cycNext1 (cycNext1 j) = cycNext2 j :=
  cycShift_cycShift 1 1 j

private def cycShiftEquiv (n k : ℕ) : Fin n ≃ Fin n where
  toFun := cycShift k
  invFun := cycShift (n - k % n)
  left_inv j := by
    ext
    have hk : k % n < n := Nat.mod_lt k j.pos
    have heq : j.1 + k + (n - k % n) = j.1 + n * (k / n) + n := by
      have := Nat.div_add_mod k n; omega
    simp only [cycShift, Nat.mod_add_mod, heq, Nat.add_mod_right, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt j.2]
  right_inv j := by
    ext
    have hk : k % n < n := Nat.mod_lt k j.pos
    have heq : j.1 + (n - k % n) + k = j.1 + n * (k / n) + n := by
      have := Nat.div_add_mod k n; omega
    simp only [cycShift, Nat.mod_add_mod, heq, Nat.add_mod_right, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt j.2]

private lemma cycShift_injective {n : ℕ} (k : ℕ) : Function.Injective (cycShift (n := n) k) :=
  (cycShiftEquiv n k).injective

private lemma cycleGraph_adj_iff_cycNext1 {n : ℕ} (hn : 2 ≤ n) (u v : Fin n) :
    (SimpleGraph.cycleGraph n).Adj u v ↔ v = cycNext1 u ∨ u = cycNext1 v := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 : ∀ w : Fin (m + 2), w + 1 = cycNext1 w := fun w ↦ by
    ext
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m + 2), val_cycNext1]
  rw [← SimpleGraph.mem_neighborSet, SimpleGraph.cycleGraph_neighborSet, Set.mem_insert_iff,
    Set.mem_singleton_iff, eq_sub_iff_add_eq, eq_comm (b := u), h1 u, h1 v, or_comm]

private lemma cycleGraph_adj_cycNext1 {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    (SimpleGraph.cycleGraph n).Adj j (cycNext1 j) :=
  (cycleGraph_adj_iff_cycNext1 hn j (cycNext1 j)).mpr (Or.inl rfl)

private lemma cycleGraph_adj_cycNext1_iff {n : ℕ} (hn : 2 ≤ n) (j w : Fin n) :
    (SimpleGraph.cycleGraph n).Adj (cycNext1 j) w ↔ w = cycNext2 j ∨ w = j := by
  rw [cycleGraph_adj_iff_cycNext1 hn (cycNext1 j) w, cycNext1_cycNext1,
    (cycShift_injective 1).eq_iff, eq_comm (a := j)]

private def cycShiftIso (n k : ℕ) : SimpleGraph.cycleGraph n ≃g SimpleGraph.cycleGraph n where
  toEquiv := cycShiftEquiv n k
  map_rel_iff' {u v} := by
    by_cases hn : 2 ≤ n
    · change (SimpleGraph.cycleGraph n).Adj (cycShift k u) (cycShift k v) ↔
        (SimpleGraph.cycleGraph n).Adj u v
      have hcomm : ∀ x : Fin n, cycNext1 (cycShift k x) = cycShift k (cycNext1 x) := fun x ↦ by
        ext; simp [Nat.add_right_comm]
      rw [cycleGraph_adj_iff_cycNext1 hn, cycleGraph_adj_iff_cycNext1 hn, hcomm u, hcomm v,
        (cycShift_injective k).eq_iff, (cycShift_injective k).eq_iff]
    · obtain _ | _ | n := n
      · exact u.elim0
      · simp [SimpleGraph.cycleGraph_one_adj]
      · omega

private lemma corona_mono_left {V W : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂)
    (H : SimpleGraph W) : G₁.corona H ≤ G₂.corona H := by
  intro x y hadj
  rcases x with u | p <;> rcases y with v | q
  · exact h hadj
  · exact hadj
  · exact hadj
  · exact hadj

/-- Natural-number identity $\lceil 7n / 3 \rceil = \lfloor (7n + 2) / 3 \rfloor$ for every
`n : ℕ`. -/
theorem ceil_seven_mul_div_three (n : ℕ) : ⌈(7 * n : ℚ) / 3⌉₊ = (7 * n + 2) / 3 := by
  have h3pos : (0 : ℚ) < 3 := by decide
  apply le_antisymm
  · rw [Nat.ceil_le, div_le_iff₀ h3pos]
    exact_mod_cast (by omega : 7 * n ≤ (7 * n + 2) / 3 * 3)
  · set k := ⌈(7 * n : ℚ) / 3⌉₊
    have hk : (7 * n : ℚ) ≤ (k : ℚ) * 3 := (div_le_iff₀ h3pos).mp (Nat.le_ceil _)
    have hnat : 7 * n ≤ k * 3 := by exact_mod_cast hk
    omega

/-- Piecewise residue-class expansion of $\lceil 7n / 3 \rceil$ modulo `3`. -/
theorem ceil_seven_mul_div_three_mod_three (n : ℕ) :
    ⌈(7 * n : ℚ) / 3⌉₊ =
      if n % 3 = 0 then 7 * n / 3
      else if n % 3 = 1 then (7 * n + 2) / 3
      else (7 * n + 1) / 3 := by
  rw [ceil_seven_mul_div_three]
  split_ifs <;> omega

private lemma sum_range_ite_mod_three_three_two (m : ℕ) :
    ∑ j ∈ Finset.range m, (if j % 3 = 0 then 3 else 2) = (7 * m + 2) / 3 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with h | h | h <;> simp [h] <;> omega

private lemma sum_cycTripleSum {n : ℕ} (f : Fin n ⊕ Fin n × Unit → ℕ) :
    ∑ j : Fin n,
      (coronaUnitWeight f j + coronaUnitWeight f (cycNext1 j) +
        coronaUnitWeight f (cycNext2 j)) =
      3 * drdWeight f := by
  simp only [Finset.sum_add_distrib]
  have h1 : ∑ j : Fin n, coronaUnitWeight f (cycNext1 j) = ∑ j : Fin n, coronaUnitWeight f j :=
    Equiv.sum_comp (cycShiftEquiv n 1) (coronaUnitWeight f)
  have h2 : ∑ j : Fin n, coronaUnitWeight f (cycNext2 j) = ∑ j : Fin n, coronaUnitWeight f j :=
    Equiv.sum_comp (cycShiftEquiv n 2) (coronaUnitWeight f)
  rw [h1, h2, sum_coronaUnitWeight]
  omega

end Infrastructure

/-! ### 2. Consecutive Triple-Weight Lower Bounds on $C_n \odot K_1$ and $P_n \odot K_1$ -/

section TripleWeightLemmas

/-- Under any double Roman dominating function on $C_n \odot K_1$ ($n \ge 3$), every three
cyclically consecutive base-leaf pairs carry combined weight at least `7`. -/
theorem seven_le_coronaUnitWeight_triple_cycleGraph_of_drd {n : ℕ} (hn : 3 ≤ n)
    {f : Fin n ⊕ Fin n × Unit → ℕ}
    (hf : IsDoubleRomanDominating ((SimpleGraph.cycleGraph n).corona (⊤ : SimpleGraph Unit)) f)
    (j : Fin n) :
    7 ≤ coronaUnitWeight f j + coronaUnitWeight f (cycNext1 j) +
      coronaUnitWeight f (cycNext2 j) := by
  have hj0 := two_le_coronaUnitWeight_of_drd hf j
  have hj1 := two_le_coronaUnitWeight_of_drd hf (cycNext1 j)
  have hj2 := two_le_coronaUnitWeight_of_drd hf (cycNext2 j)
  by_contra hlt
  obtain ⟨v, hadj, -, hv3⟩ :=
    exists_adj_two_le_inl_of_coronaUnitWeight_eq_two hf (u := cycNext1 j) (by omega)
  rcases (cycleGraph_adj_cycNext1_iff (by omega) j v).mp hadj with rfl | rfl <;> omega

/-- Under any restrained double Roman dominating function on $C_n \odot K_1$ ($n \ge 3$), every
three cyclically consecutive base-leaf pairs carry combined weight at least `7`. -/
theorem seven_le_coronaUnitWeight_triple_cycleGraph {n : ℕ} (hn : 3 ≤ n)
    {f : Fin n ⊕ Fin n × Unit → ℕ}
    (hf : IsRestrainedDoubleRomanDominating
      ((SimpleGraph.cycleGraph n).corona (⊤ : SimpleGraph Unit)) f)
    (j : Fin n) :
    7 ≤ coronaUnitWeight f j + coronaUnitWeight f (cycNext1 j) +
      coronaUnitWeight f (cycNext2 j) :=
  seven_le_coronaUnitWeight_triple_cycleGraph_of_drd hn hf.1 j

/-- Under any double Roman dominating function on $P_n \odot K_1$, every three consecutive
base-leaf pairs `j, j + 1, j + 2` (`j + 2 < n`) carry combined weight at least `7`. -/
theorem seven_le_coronaUnitWeight_triple_pathGraph_of_drd {n : ℕ}
    {f : Fin n ⊕ Fin n × Unit → ℕ}
    (hf : IsDoubleRomanDominating ((SimpleGraph.pathGraph n).corona (⊤ : SimpleGraph Unit)) f)
    (j : ℕ) (hj : j + 2 < n) :
    7 ≤ coronaUnitWeight f ⟨j, by omega⟩ + coronaUnitWeight f ⟨j + 1, by omega⟩ +
      coronaUnitWeight f ⟨j + 2, hj⟩ := by
  let u₀ : Fin n := ⟨j, by omega⟩
  let u₁ : Fin n := ⟨j + 1, by omega⟩
  let u₂ : Fin n := ⟨j + 2, hj⟩
  change 7 ≤ coronaUnitWeight f u₀ + coronaUnitWeight f u₁ + coronaUnitWeight f u₂
  have h0 := two_le_coronaUnitWeight_of_drd hf u₀
  have h1 := two_le_coronaUnitWeight_of_drd hf u₁
  have h2 := two_le_coronaUnitWeight_of_drd hf u₂
  by_contra hlt
  obtain ⟨v, hadj, -, hv3⟩ :=
    exists_adj_two_le_inl_of_coronaUnitWeight_eq_two hf (u := u₁) (by omega)
  rw [SimpleGraph.pathGraph_adj] at hadj
  rcases hadj with hv | hv
  · have hv_eq : v = u₂ := Fin.ext (by dsimp [u₁, u₂] at hv ⊢; omega)
    rw [hv_eq] at hv3; omega
  · have hv_eq : v = u₀ := Fin.ext (by dsimp [u₀, u₁] at hv ⊢; omega)
    rw [hv_eq] at hv3; omega

/-- Under any restrained double Roman dominating function on $P_n \odot K_1$, every three
consecutive base-leaf pairs `j, j + 1, j + 2` (`j + 2 < n`) carry combined weight at least `7`. -/
theorem seven_le_coronaUnitWeight_triple_pathGraph {n : ℕ}
    {f : Fin n ⊕ Fin n × Unit → ℕ}
    (hf : IsRestrainedDoubleRomanDominating
      ((SimpleGraph.pathGraph n).corona (⊤ : SimpleGraph Unit)) f)
    (j : ℕ) (hj : j + 2 < n) :
    7 ≤ coronaUnitWeight f ⟨j, by omega⟩ + coronaUnitWeight f ⟨j + 1, by omega⟩ +
      coronaUnitWeight f ⟨j + 2, hj⟩ :=
  seven_le_coronaUnitWeight_triple_pathGraph_of_drd hf.1 j hj

end TripleWeightLemmas

/-! ### 3. Exact Double Roman Domination Number of $C_n \odot K_1$ -/

section CycleCoronaDRD

private def cycleCoronaBaseDRD (n : ℕ) : Fin n ⊕ Fin n × Unit → ℕ
  | .inl i => if i.1 % 3 = 0 then 2 else 0
  | .inr (i, _) => if i.1 % 3 = 0 then 1 else 2

private lemma isDoubleRomanDominating_cycleCoronaBaseDRD {n : ℕ} (hn : 3 ≤ n) :
    IsDoubleRomanDominating ((SimpleGraph.cycleGraph n).corona (⊤ : SimpleGraph Unit))
      (cycleCoronaBaseDRD n) := by
  refine ⟨fun x ↦ by rcases x with i | ⟨i, _⟩ <;> dsimp [cycleCoronaBaseDRD] <;> split_ifs <;>
      decide, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rcases x with i | ⟨i, _⟩
    · have hi0 : i.1 % 3 ≠ 0 := fun h ↦ by simp [cycleCoronaBaseDRD, h] at hx
      have hleaf : cycleCoronaBaseDRD n (.inr (i, ())) = 2 := by simp [cycleCoronaBaseDRD, hi0]
      rcases (by omega : i.1 % 3 = 1 ∨ i.1 % 3 = 2) with hr1 | hr2
      · let v : Fin n := ⟨i.1 - 1, by omega⟩
        have hadj : (SimpleGraph.cycleGraph n).Adj i v :=
          (cycleGraph_adj_iff_cycNext1 (by omega) i v).mpr (Or.inr (Fin.ext (by
            rw [val_cycNext1, show v.1 + 1 = i.1 by dsimp [v]; omega, Nat.mod_eq_of_lt i.2])))
        have hv0 : v.1 % 3 = 0 := by dsimp [v]; omega
        exact Or.inl ⟨.inr (i, ()), .inl v, by simp, SimpleGraph.corona_adj_inl_inr.mpr rfl,
          SimpleGraph.corona_adj_inl_inl.mpr hadj, hleaf, by simp [cycleCoronaBaseDRD, hv0]⟩
      · let v : Fin n := cycNext1 i
        have hadj : (SimpleGraph.cycleGraph n).Adj i v := cycleGraph_adj_cycNext1 (by omega) i
        have hv0 : v.1 % 3 = 0 := by
          by_cases hlt : i.1 + 1 < n
          · simp [v, Nat.mod_eq_of_lt hlt]; omega
          · have heq : i.1 + 1 = n := by omega
            simp [v, heq]
        exact Or.inl ⟨.inr (i, ()), .inl v, by simp, SimpleGraph.corona_adj_inl_inr.mpr rfl,
          SimpleGraph.corona_adj_inl_inl.mpr hadj, hleaf, by simp [cycleCoronaBaseDRD, hv0]⟩
    · dsimp [cycleCoronaBaseDRD] at hx; split_ifs at hx
  · rcases x with i | ⟨i, ⟨⟩⟩
    · dsimp [cycleCoronaBaseDRD] at hx; split_ifs at hx; omega
    · have hi0 : i.1 % 3 = 0 := by
        by_contra h; simp [cycleCoronaBaseDRD, h] at hx
      exact ⟨.inl i, SimpleGraph.corona_adj_inr_inl.mpr rfl, by simp [cycleCoronaBaseDRD, hi0]⟩

private lemma drdWeight_cycleCoronaBaseDRD (n : ℕ) :
    drdWeight (cycleCoronaBaseDRD n) = (7 * n + 2) / 3 := by
  rw [← sum_coronaUnitWeight]
  have hc : ∀ i : Fin n, coronaUnitWeight (cycleCoronaBaseDRD n) i =
      if i.1 % 3 = 0 then 3 else 2 := fun i ↦ by
    rw [coronaUnitWeight_def]; dsimp [cycleCoronaBaseDRD]; split_ifs <;> rfl
  simp_rw [hc]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ if j % 3 = 0 then 3 else 2),
    sum_range_ite_mod_three_three_two]

/-- Exact double Roman domination number of $C_n \odot K_1$ ($n \ge 3$):
$\gamma_{dR}(C_n \odot K_1) = \lceil 7n / 3 \rceil$. -/
theorem doubleRomanDominationNumber_cycleGraph_corona_unit {n : ℕ} (hn : 3 ≤ n) :
    doubleRomanDominationNumber ((SimpleGraph.cycleGraph n).corona (⊤ : SimpleGraph Unit)) =
      ⌈(7 * n : ℚ) / 3⌉₊ := by
  rw [ceil_seven_mul_div_three]
  apply le_antisymm
  · exact (doubleRomanDominationNumber_le_of_isDoubleRomanDominating
      (isDoubleRomanDominating_cycleCoronaBaseDRD hn)).trans_eq (drdWeight_cycleCoronaBaseDRD n)
  · rw [le_doubleRomanDominationNumber_iff]
    intro f hf
    have hsum : 7 * n ≤ 3 * drdWeight f := by
      calc 7 * n = ∑ _j : Fin n, 7 := by simp [Nat.mul_comm]
        _ ≤ ∑ j : Fin n,
              (coronaUnitWeight f j + coronaUnitWeight f (cycNext1 j) +
                coronaUnitWeight f (cycNext2 j)) :=
            Finset.sum_le_sum fun j _ ↦ seven_le_coronaUnitWeight_triple_cycleGraph_of_drd hn hf j
        _ = 3 * drdWeight f := sum_cycTripleSum f
    omega

/-- Quotient-division form $\gamma_{dR}(C_n \odot K_1) = (7n + 2) / 3$ for $n \ge 3$. -/
theorem doubleRomanDominationNumber_cycleGraph_corona_unit_eq_div {n : ℕ} (hn : 3 ≤ n) :
    doubleRomanDominationNumber ((SimpleGraph.cycleGraph n).corona (⊤ : SimpleGraph Unit)) =
      (7 * n + 2) / 3 := by
  rw [doubleRomanDominationNumber_cycleGraph_corona_unit hn, ceil_seven_mul_div_three]

/-- Residue-class form of $\gamma_{dR}(C_n \odot K_1)$ ($n \ge 3$) modulo `3`: $7n / 3$ when
$n \equiv 0 \pmod{3}$, $(7n + 2) / 3$ when $n \equiv 1 \pmod{3}$, and $(7n + 1) / 3$ when
$n \equiv 2 \pmod{3}$. -/
theorem doubleRomanDominationNumber_cycleGraph_corona_unit_mod_three {n : ℕ} (hn : 3 ≤ n) :
    doubleRomanDominationNumber ((SimpleGraph.cycleGraph n).corona (⊤ : SimpleGraph Unit)) =
      if n % 3 = 0 then 7 * n / 3
      else if n % 3 = 1 then (7 * n + 2) / 3
      else (7 * n + 1) / 3 := by
  rw [doubleRomanDominationNumber_cycleGraph_corona_unit hn, ceil_seven_mul_div_three_mod_three]

/-- Transfer of $\gamma_{dR}(C_n \odot H) = \lceil 7n / 3 \rceil$ ($n \ge 3$) to any singleton
fiber graph `H` (`[Unique W]`). -/
theorem doubleRomanDominationNumber_cycleGraph_corona_of_unique {W : Type*} [Unique W] {n : ℕ}
    (hn : 3 ≤ n) (H : SimpleGraph W) :
    doubleRomanDominationNumber ((SimpleGraph.cycleGraph n).corona H) = ⌈(7 * n : ℚ) / 3⌉₊ := by
  rw [doubleRomanDominationNumber_corona_of_unique,
    doubleRomanDominationNumber_cycleGraph_corona_unit hn]

end CycleCoronaDRD

/-! ### 4. Upper-Bound RDRD Constructions on $P_n \odot K_1$ ($n \ge 3$) -/

section PathCoronaUpperBound

private def pathCoronaRDRD (n : ℕ) : Fin n ⊕ Fin n × Unit → ℕ
  | .inl i =>
      if n % 3 = 2 ∧ i.1 = n - 1 then 1
      else if i.1 % 3 = 0 then 2 else 0
  | .inr (i, _) =>
      if n % 3 = 0 ∧ i.1 = n - 1 then 3
      else if i.1 % 3 = 0 then 1 else 2

private lemma isRestrainedDoubleRomanDominating_pathCoronaRDRD {n : ℕ} (hn : 3 ≤ n) :
    IsRestrainedDoubleRomanDominating ((SimpleGraph.pathGraph n).corona (⊤ : SimpleGraph Unit))
      (pathCoronaRDRD n) := by
  have hadjL : ∀ (i : Fin n) (h : 1 ≤ i.1),
      (SimpleGraph.pathGraph n).Adj i ⟨i.1 - 1, by omega⟩ :=
    fun _ _ ↦ SimpleGraph.pathGraph_adj.mpr (Or.inr (by dsimp; omega))
  have hadjR : ∀ (i : Fin n) (h : i.1 + 1 < n),
      (SimpleGraph.pathGraph n).Adj i ⟨i.1 + 1, h⟩ :=
    fun _ _ ↦ SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
  refine ⟨⟨fun x ↦ by rcases x with i | ⟨i, _⟩ <;> dsimp [pathCoronaRDRD] <;> split_ifs <;> decide,
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩, fun x hx ↦ ?_⟩
  · rcases x with i | ⟨i, _⟩
    · have hnot2last : ¬ (n % 3 = 2 ∧ i.1 = n - 1) := fun h ↦ by simp [pathCoronaRDRD, h] at hx
      have hi0 : i.1 % 3 ≠ 0 := fun h ↦ by simp [pathCoronaRDRD, hnot2last, h] at hx
      by_cases h0last : n % 3 = 0 ∧ i.1 = n - 1
      · exact Or.inr ⟨.inr (i, ()), SimpleGraph.corona_adj_inl_inr.mpr rfl,
          by simp [pathCoronaRDRD, h0last]⟩
      · have hleaf : pathCoronaRDRD n (.inr (i, ())) = 2 := by
          simp [pathCoronaRDRD, h0last, hi0]
        rcases (by omega : i.1 % 3 = 1 ∨ i.1 % 3 = 2) with hr1 | hr2
        · let v : Fin n := ⟨i.1 - 1, by omega⟩
          have hv_val : pathCoronaRDRD n (.inl v) = 2 := by
            dsimp [pathCoronaRDRD, v]; split_ifs <;> omega
          exact Or.inl ⟨.inr (i, ()), .inl v, by simp, SimpleGraph.corona_adj_inl_inr.mpr rfl,
            SimpleGraph.corona_adj_inl_inl.mpr (hadjL i (by omega)), hleaf, hv_val⟩
        · have hlt : i.1 + 1 < n := by have := i.2; omega
          let v : Fin n := ⟨i.1 + 1, hlt⟩
          have hv_val : pathCoronaRDRD n (.inl v) = 2 := by
            dsimp [pathCoronaRDRD, v]; split_ifs <;> omega
          exact Or.inl ⟨.inr (i, ()), .inl v, by simp, SimpleGraph.corona_adj_inl_inr.mpr rfl,
            SimpleGraph.corona_adj_inl_inl.mpr (hadjR i hlt), hleaf, hv_val⟩
    · dsimp [pathCoronaRDRD] at hx; split_ifs at hx
  · rcases x with i | ⟨i, ⟨⟩⟩
    · have h2last : n % 3 = 2 ∧ i.1 = n - 1 := by
        by_contra h; dsimp [pathCoronaRDRD] at hx; split_ifs at hx; omega
      exact ⟨.inr (i, ()), SimpleGraph.corona_adj_inl_inr.mpr rfl,
        by dsimp [pathCoronaRDRD]; split_ifs <;> omega⟩
    · have hi0 : ¬ (n % 3 = 0 ∧ i.1 = n - 1) ∧ i.1 % 3 = 0 := by
        by_contra h; dsimp [pathCoronaRDRD] at hx; split_ifs at hx <;> omega
      exact ⟨.inl i, SimpleGraph.corona_adj_inr_inl.mpr rfl,
        by dsimp [pathCoronaRDRD]; split_ifs <;> omega⟩
  · rcases x with i | ⟨i, _⟩
    · have hnot2last : ¬ (n % 3 = 2 ∧ i.1 = n - 1) := fun h ↦ by simp [pathCoronaRDRD, h] at hx
      have hi0 : i.1 % 3 ≠ 0 := fun h ↦ by simp [pathCoronaRDRD, hnot2last, h] at hx
      rcases (by omega : i.1 % 3 = 1 ∨ i.1 % 3 = 2) with hr1 | hr2
      · have hlt : i.1 + 1 < n := by have := i.2; omega
        let w : Fin n := ⟨i.1 + 1, hlt⟩
        exact ⟨.inl w, SimpleGraph.corona_adj_inl_inl.mpr (hadjR i hlt),
          by dsimp [pathCoronaRDRD, w]; split_ifs <;> omega⟩
      · let w : Fin n := ⟨i.1 - 1, by omega⟩
        exact ⟨.inl w, SimpleGraph.corona_adj_inl_inl.mpr (hadjL i (by omega)),
          by dsimp [pathCoronaRDRD, w]; split_ifs <;> omega⟩
    · dsimp [pathCoronaRDRD] at hx; split_ifs at hx

private lemma drdWeight_pathCoronaRDRD {n : ℕ} (hn : 3 ≤ n) :
    drdWeight (pathCoronaRDRD n) =
      if n % 3 = 1 then ⌈(7 * n : ℚ) / 3⌉₊ else ⌈(7 * n : ℚ) / 3⌉₊ + 1 := by
  rw [← sum_coronaUnitWeight, ceil_seven_mul_div_three]
  let g : ℕ → ℕ := fun j ↦
    if j = n - 1 then 3 else if j % 3 = 0 then 3 else 2
  have hc : ∀ i : Fin n, coronaUnitWeight (pathCoronaRDRD n) i = g i.1 := fun i ↦ by
    have := i.2
    rw [coronaUnitWeight_def]; dsimp [pathCoronaRDRD, g]
    split_ifs <;> omega
  simp_rw [hc]
  rw [Fin.sum_univ_eq_sum_range g, show n = (n - 1) + 1 by omega, Finset.sum_range_succ]
  have hinit : ∑ j ∈ Finset.range (n - 1), g j =
      ∑ j ∈ Finset.range (n - 1), (if j % 3 = 0 then 3 else 2) :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [Finset.mem_range] at hj
      dsimp [g]; split_ifs <;> omega
  have hlast : g (n - 1) = 3 := by simp [g]
  rw [hinit, sum_range_ite_mod_three_three_two, hlast]
  split_ifs <;> omega

private lemma pathGraph_corona_unit_rdrd_le {n : ℕ} (hn : 3 ≤ n) :
    restrainedDoubleRomanDominationNumber
      ((SimpleGraph.pathGraph n).corona (⊤ : SimpleGraph Unit)) ≤
    if n % 3 = 1 then ⌈(7 * n : ℚ) / 3⌉₊ else ⌈(7 * n : ℚ) / 3⌉₊ + 1 :=
  (restrainedDoubleRomanDominationNumber_le_of_isRestrainedDoubleRomanDominating
    (isRestrainedDoubleRomanDominating_pathCoronaRDRD hn)).trans_eq (drdWeight_pathCoronaRDRD hn)

end PathCoronaUpperBound

/-! ### 5. Exact Restrained Double Roman Domination Number of $C_n \odot K_1$ -/

section CycleCoronaRDRD

/-- On $C_n \odot K_1$ with $n \ge 3$ and $n \equiv 2 \pmod{3}$, if some cyclically consecutive
triple of base-leaf pairs under an RDRD-function `f` has combined weight at least `9`, then
`⌈(7 * n : ℚ) / 3⌉₊ + 1 ≤ drdWeight f`. -/
theorem cycleGraph_corona_unit_claim_ge_nine {n : ℕ} (hn : 3 ≤ n) (hmod : n % 3 = 2)
    {f : Fin n ⊕ Fin n × Unit → ℕ}
    (hf : IsRestrainedDoubleRomanDominating
      ((SimpleGraph.cycleGraph n).corona (⊤ : SimpleGraph Unit)) f)
    (h9 : ∃ j : Fin n,
      9 ≤ coronaUnitWeight f j + coronaUnitWeight f (cycNext1 j) +
        coronaUnitWeight f (cycNext2 j)) :
    ⌈(7 * n : ℚ) / 3⌉₊ + 1 ≤ drdWeight f := by
  rw [ceil_seven_mul_div_three]
  obtain ⟨j₁, hj₁⟩ := h9
  let t : Fin n → ℕ := fun j ↦
    coronaUnitWeight f j + coronaUnitWeight f (cycNext1 j) + coronaUnitWeight f (cycNext2 j)
  have htot : 3 * drdWeight f = t j₁ + ∑ j ∈ Finset.univ.erase j₁, t j := by
    rw [← sum_cycTripleSum f, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₁)]
  have hrest : 7 * (n - 1) ≤ ∑ j ∈ Finset.univ.erase j₁, t j := by
    calc 7 * (n - 1) = ∑ _j ∈ Finset.univ.erase j₁, 7 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₁),
            Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ j ∈ Finset.univ.erase j₁, t j :=
          Finset.sum_le_sum fun j _ ↦ seven_le_coronaUnitWeight_triple_cycleGraph hn hf j
  have hj₁' : 9 ≤ t j₁ := hj₁
  omega

private lemma cycleGraph_corona_unit_refute_unique_eight {n : ℕ} (hn : 3 ≤ n) (hmod : n % 3 = 2)
    {g : Fin n ⊕ Fin n × Unit → ℕ}
    (hg : IsRestrainedDoubleRomanDominating
      ((SimpleGraph.cycleGraph n).corona (⊤ : SimpleGraph Unit)) g)
    (ht0 : coronaUnitWeight g ⟨0, by omega⟩ + coronaUnitWeight g (cycNext1 ⟨0, by omega⟩) +
      coronaUnitWeight g (cycNext2 ⟨0, by omega⟩) = 8)
    (ht_ne : ∀ i : Fin n, i ≠ ⟨0, by omega⟩ →
      coronaUnitWeight g i + coronaUnitWeight g (cycNext1 i) +
        coronaUnitWeight g (cycNext2 i) = 7) :
    False := by
  have hn5 : 5 ≤ n := by omega
  obtain ⟨w, hw_def⟩ : ∃ w : ℕ → ℕ,
      ∀ m, w m = coronaUnitWeight g ⟨m % n, Nat.mod_lt m (by omega)⟩ := ⟨_, fun _ ↦ rfl⟩
  have hw_lt : ∀ (m : ℕ) (hm : m < n), coronaUnitWeight g ⟨m, hm⟩ = w m := fun m hm ↦ by
    rw [hw_def]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt hm).symm
  have htriple : ∀ (m : ℕ) (hm : m < n),
      coronaUnitWeight g ⟨m, hm⟩ + coronaUnitWeight g (cycNext1 ⟨m, hm⟩) +
        coronaUnitWeight g (cycNext2 ⟨m, hm⟩) = w m + w (m + 1) + w (m + 2) := fun m hm ↦ by
    rw [hw_lt m hm, hw_def (m + 1), hw_def (m + 2)]
    rfl
  have hsum0 : w 0 + w 1 + w 2 = 8 := (htriple 0 (by omega)).symm.trans ht0
  have hsum7 : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hm2 : m < n), w m + w (m + 1) + w (m + 2) = 7 :=
    fun m hm1 hm2 ↦
      (htriple m hm2).symm.trans (ht_ne ⟨m, hm2⟩ fun hEq ↦ by
        have := congrArg Fin.val hEq; dsimp at this; omega)
  have hw03 : w 0 = w 3 + 1 := by
    have h1 : w 1 + w 2 + w 3 = 7 := hsum7 1 (by omega) (by omega)
    omega
  have hw_step : ∀ k m : ℕ, 1 ≤ m → m + 3 * k ≤ n + 1 → w (m + 3 * k) = w m := by
    intro k
    induction k with
    | zero => intro m _ _; simp
    | succ k ih =>
      intro m hm1 hle
      have h1 := hsum7 (m + 3 * k) (by omega) (by omega)
      have h2 := hsum7 (m + 3 * k + 1) (by omega) (by omega)
      rw [show m + 3 * k + 1 + 1 = m + 3 * k + 2 by omega,
        show m + 3 * k + 1 + 2 = m + 3 * k + 3 by omega] at h2
      have h3 : w (m + 3 * k + 3) = w (m + 3 * k) := by omega
      rw [show m + 3 * (k + 1) = m + 3 * k + 3 by omega, h3, ih m hm1 (by omega)]
  let q := n / 3
  have hq : 1 ≤ q ∧ n = 3 * q + 2 := ⟨by omega, by omega⟩
  have hw02 : w 0 = w 2 := by
    have hper : w n = w 0 := by rw [hw_def n, hw_def 0]; congr 1; exact Fin.ext (by simp)
    have hst := hw_step q 2 (by omega) (by omega)
    rw [show 2 + 3 * q = n by omega] at hst
    omega
  have hw13 : w 1 = w 3 := by
    have hper : w (n + 1) = w 1 := by
      rw [hw_def (n + 1), hw_def 1]; congr 1
      exact Fin.ext (by simp [Nat.add_comm n 1, Nat.add_mod_right])
    have hst := hw_step q 3 (by omega) (by omega)
    rw [show 3 + 3 * q = n + 1 by omega] at hst
    omega
  have hw_vals : w 0 = 3 ∧ w 1 = 2 ∧ w 2 = 3 ∧ w 3 = 2 := by omega
  have hw4 : w 4 = 2 := by
    have h41 : w 4 = w 1 := hw_step 1 1 (by omega) (by omega)
    omega
  have hwn1 : w (n - 1) = 2 := by
    have hst := hw_step q 1 (by omega) (by omega)
    rw [show 1 + 3 * q = n - 1 by omega] at hst
    omega
  have hwn2 : w (n - 2) = 2 := by
    have hst := hw_step (q - 1) 3 (by omega) (by omega)
    rw [show 3 + 3 * (q - 1) = n - 2 by omega] at hst
    omega
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let i3 : Fin n := ⟨3, by omega⟩
  let i4 : Fin n := ⟨4, by omega⟩
  let in2 : Fin n := ⟨n - 2, by omega⟩
  let in1 : Fin n := ⟨n - 1, by omega⟩
  have hi1_w : coronaUnitWeight g i1 = 2 := (hw_lt 1 (by omega)).trans hw_vals.2.1
  have hi1_0 : g (.inl i1) = 0 := ((coronaUnitWeight_eq_two_iff_of_rdrd hg i1).mp hi1_w).1
  obtain ⟨z, hadjz, hgz0⟩ := exists_adj_inl_eq_zero_of_rdrd hg hi1_0
  have hi0_next : cycNext1 i0 = i1 :=
    Fin.ext (by simp [i0, i1, Nat.mod_eq_of_lt (by omega : 1 < n)])
  have hz_cases : z = i2 ∨ z = i0 := by
    rw [← hi0_next, cycleGraph_adj_cycNext1_iff (by omega) i0 z] at hadjz
    refine hadjz.imp (fun h ↦ h.trans ?_) id
    exact Fin.ext (by simp [i0, i2, Nat.mod_eq_of_lt (by omega : 2 < n)])
  rcases hz_cases with rfl | rfl
  · have hi3_w : coronaUnitWeight g i3 = 2 := (hw_lt 3 (by omega)).trans hw_vals.2.2.2
    obtain ⟨v, hadjv, hgv2, hvw3⟩ :=
      exists_adj_two_le_inl_of_coronaUnitWeight_eq_two hg.1 hi3_w
    have hi2_next : cycNext1 i2 = i3 :=
      Fin.ext (by simp [i2, i3, Nat.mod_eq_of_lt (by omega : 3 < n)])
    rw [← hi2_next, cycleGraph_adj_cycNext1_iff (by omega) i2 v] at hadjv
    rcases hadjv with hv4 | rfl
    · have hv_eq : v = i4 :=
        hv4.trans (Fin.ext (by simp [i2, i4, Nat.mod_eq_of_lt (by omega : 4 < n)]))
      rw [hv_eq, hw_lt 4 (by omega)] at hvw3
      omega
    · omega
  · have hin1_w : coronaUnitWeight g in1 = 2 := (hw_lt (n - 1) (by omega)).trans hwn1
    obtain ⟨v, hadjv, hgv2, hvw3⟩ :=
      exists_adj_two_le_inl_of_coronaUnitWeight_eq_two hg.1 hin1_w
    have hin2_next : cycNext1 in2 = in1 := Fin.ext (by
      simp [in2, in1, show n - 2 + 1 = n - 1 by omega, Nat.mod_eq_of_lt (by omega : n - 1 < n)])
    rw [← hin2_next, cycleGraph_adj_cycNext1_iff (by omega) in2 v] at hadjv
    rcases hadjv with hv0 | rfl
    · have hv_eq : v = i0 :=
        hv0.trans (Fin.ext (by simp [in2, i0, show n - 2 + 2 = n by omega]))
      rw [hv_eq] at hgv2
      omega
    · rw [hw_lt (n - 2) (by omega)] at hvw3
      omega

/-- On $C_n \odot K_1$ with $n \ge 3$ and $n \equiv 2 \pmod{3}$, if every cyclically consecutive
triple of base-leaf pairs under an RDRD-function `f` has combined weight at most `8`, then at least
two such triples have combined weight equal to `8`. -/
theorem cycleGraph_corona_unit_claim_card_eq_eight {n : ℕ} (hn : 3 ≤ n) (hmod : n % 3 = 2)
    {f : Fin n ⊕ Fin n × Unit → ℕ}
    (hf : IsRestrainedDoubleRomanDominating
      ((SimpleGraph.cycleGraph n).corona (⊤ : SimpleGraph Unit)) f)
    (hle8 : ∀ j : Fin n,
      coronaUnitWeight f j + coronaUnitWeight f (cycNext1 j) +
        coronaUnitWeight f (cycNext2 j) ≤ 8) :
    2 ≤ (Finset.univ.filter fun j : Fin n ↦
      coronaUnitWeight f j + coronaUnitWeight f (cycNext1 j) +
        coronaUnitWeight f (cycNext2 j) = 8).card := by
  let t : Fin n → ℕ := fun j ↦
    coronaUnitWeight f j + coronaUnitWeight f (cycNext1 j) + coronaUnitWeight f (cycNext2 j)
  let S : Finset (Fin n) := Finset.univ.filter fun j ↦ t j = 8
  change 2 ≤ S.card
  have ht_eq : ∀ j : Fin n, t j = 7 + if j ∈ S then 1 else 0 := fun j ↦ by
    have h7 : 7 ≤ t j := seven_le_coronaUnitWeight_triple_cycleGraph hn hf j
    have h8 : t j ≤ 8 := hle8 j
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> omega
  have hsum : 3 * drdWeight f = 7 * n + S.card := by
    calc 3 * drdWeight f = ∑ j : Fin n, t j := (sum_cycTripleSum f).symm
      _ = ∑ j : Fin n, (7 + if j ∈ S then 1 else 0) := Finset.sum_congr rfl fun j _ ↦ ht_eq j
      _ = 7 * n + S.card := by simp [Finset.sum_add_distrib, S, Nat.mul_comm]
  by_cases hcard1 : S.card = 1
  · exfalso
    obtain ⟨j₀, hSj₀⟩ := Finset.card_eq_one.mp hcard1
    let e := SimpleGraph.Iso.coronaCongr (cycShiftIso n j₀.1)
      (SimpleGraph.Iso.refl (G := (⊤ : SimpleGraph Unit)))
    let g : Fin n ⊕ Fin n × Unit → ℕ := f ∘ e
    have hg : IsRestrainedDoubleRomanDominating
        ((SimpleGraph.cycleGraph n).corona (⊤ : SimpleGraph Unit)) g := hf.comp_iso e
    have hgw : ∀ i : Fin n, coronaUnitWeight g i = coronaUnitWeight f (cycShift j₀.1 i) :=
      fun _ ↦ rfl
    have hgt : ∀ i : Fin n,
        coronaUnitWeight g i + coronaUnitWeight g (cycNext1 i) +
          coronaUnitWeight g (cycNext2 i) = t (cycShift j₀.1 i) := fun i ↦ by
      simp only [hgw, t, cycShift_cycShift, Nat.add_comm]
    let i0 : Fin n := ⟨0, by omega⟩
    have hi0_shift : cycShift j₀.1 i0 = j₀ :=
      Fin.ext (by simp [val_cycShift, i0, Nat.mod_eq_of_lt j₀.2])
    have hj₀_mem : j₀ ∈ S := hSj₀ ▸ Finset.mem_singleton_self j₀
    have ht0 : coronaUnitWeight g i0 + coronaUnitWeight g (cycNext1 i0) +
        coronaUnitWeight g (cycNext2 i0) = 8 := by
      rw [hgt i0, hi0_shift]
      exact (Finset.mem_filter.mp hj₀_mem).2
    have ht_ne : ∀ i : Fin n, i ≠ i0 →
        coronaUnitWeight g i + coronaUnitWeight g (cycNext1 i) +
          coronaUnitWeight g (cycNext2 i) = 7 := fun i hne ↦ by
      rw [hgt i]
      have hne' : cycShift j₀.1 i ≠ j₀ := fun hEq ↦
        hne (cycShift_injective j₀.1 (hEq.trans hi0_shift.symm))
      have hnotMem : cycShift j₀.1 i ∉ S := by simp [hSj₀, hne']
      have := ht_eq (cycShift j₀.1 i)
      simp only [hnotMem, ↓reduceIte, Nat.add_zero] at this
      exact this
    exact cycleGraph_corona_unit_refute_unique_eight hn hmod hg ht0 ht_ne
  · omega

private lemma isRestrainedDoubleRomanDominating_cycleCoronaBaseDRD {n : ℕ} (hn : 3 ≤ n)
    (hmod : n % 3 = 0) :
    IsRestrainedDoubleRomanDominating
      ((SimpleGraph.cycleGraph n).corona (⊤ : SimpleGraph Unit)) (cycleCoronaBaseDRD n) := by
  refine ⟨isDoubleRomanDominating_cycleCoronaBaseDRD hn, fun x hx ↦ ?_⟩
  rcases x with i | ⟨i, _⟩
  · have hi0 : i.1 % 3 ≠ 0 := fun h ↦ by simp [cycleCoronaBaseDRD, h] at hx
    rcases (by omega : i.1 % 3 = 1 ∨ i.1 % 3 = 2) with hr1 | hr2
    · have hlt : i.1 + 1 < n := by have := i.2; omega
      let w : Fin n := cycNext1 i
      have hw_val : w.1 = i.1 + 1 := by simp [w, Nat.mod_eq_of_lt hlt]
      exact ⟨.inl w, SimpleGraph.corona_adj_inl_inl.mpr (cycleGraph_adj_cycNext1 (by omega) i),
        by dsimp [cycleCoronaBaseDRD]; split_ifs <;> omega⟩
    · let w : Fin n := ⟨i.1 - 1, by omega⟩
      have hadj : (SimpleGraph.cycleGraph n).Adj i w :=
        (cycleGraph_adj_iff_cycNext1 (by omega) i w).mpr (Or.inr (Fin.ext (by
          rw [val_cycNext1, show w.1 + 1 = i.1 by dsimp [w]; omega, Nat.mod_eq_of_lt i.2])))
      exact ⟨.inl w, SimpleGraph.corona_adj_inl_inl.mpr hadj,
        by dsimp [cycleCoronaBaseDRD, w]; split_ifs <;> omega⟩
  · dsimp [cycleCoronaBaseDRD] at hx; split_ifs at hx

/-- Exact restrained double Roman domination number of $C_n \odot K_1$ ($n \ge 3$):
$\gamma_{rdR}(C_n \odot K_1) = \lceil 7n / 3 \rceil + 1$ if $n \equiv 2 \pmod{3}$, and
$\lceil 7n / 3 \rceil$ if $n \equiv 0, 1 \pmod{3}$. -/
theorem restrainedDoubleRomanDominationNumber_cycleGraph_corona_unit {n : ℕ} (hn : 3 ≤ n) :
    restrainedDoubleRomanDominationNumber
      ((SimpleGraph.cycleGraph n).corona (⊤ : SimpleGraph Unit)) =
    if n % 3 = 2 then ⌈(7 * n : ℚ) / 3⌉₊ + 1 else ⌈(7 * n : ℚ) / 3⌉₊ := by
  have hle_path : restrainedDoubleRomanDominationNumber
      ((SimpleGraph.cycleGraph n).corona (⊤ : SimpleGraph Unit)) ≤
    restrainedDoubleRomanDominationNumber
      ((SimpleGraph.pathGraph n).corona (⊤ : SimpleGraph Unit)) :=
    restrainedDoubleRomanDominationNumber_anti
      (corona_mono_left SimpleGraph.pathGraph_le_cycleGraph (⊤ : SimpleGraph Unit))
  split_ifs with hmod2
  · apply le_antisymm
    · exact hle_path.trans ((pathGraph_corona_unit_rdrd_le hn).trans_eq (by simp [hmod2]))
    · rw [le_restrainedDoubleRomanDominationNumber_iff]
      intro f hf
      by_cases hex9 : ∃ j : Fin n,
          9 ≤ coronaUnitWeight f j + coronaUnitWeight f (cycNext1 j) +
            coronaUnitWeight f (cycNext2 j)
      · exact cycleGraph_corona_unit_claim_ge_nine hn hmod2 hf hex9
      · push Not at hex9
        have hle8 : ∀ j : Fin n,
            coronaUnitWeight f j + coronaUnitWeight f (cycNext1 j) +
              coronaUnitWeight f (cycNext2 j) ≤ 8 := fun j ↦ Nat.le_of_lt_succ (hex9 j)
        have hcard2 := cycleGraph_corona_unit_claim_card_eq_eight hn hmod2 hf hle8
        let t : Fin n → ℕ := fun j ↦
          coronaUnitWeight f j + coronaUnitWeight f (cycNext1 j) + coronaUnitWeight f (cycNext2 j)
        let S : Finset (Fin n) := Finset.univ.filter fun j ↦ t j = 8
        have ht_eq : ∀ j : Fin n, t j = 7 + if j ∈ S then 1 else 0 := fun j ↦ by
          have h7 : 7 ≤ t j := seven_le_coronaUnitWeight_triple_cycleGraph hn hf j
          have h8 : t j ≤ 8 := hle8 j
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs <;> omega
        have hsum : 3 * drdWeight f = 7 * n + S.card := by
          calc 3 * drdWeight f = ∑ j : Fin n, t j := (sum_cycTripleSum f).symm
            _ = ∑ j : Fin n, (7 + if j ∈ S then 1 else 0) :=
                Finset.sum_congr rfl fun j _ ↦ ht_eq j
            _ = 7 * n + S.card := by simp [Finset.sum_add_distrib, S, Nat.mul_comm]
        rw [ceil_seven_mul_div_three]
        change 2 ≤ S.card at hcard2
        omega
  · apply le_antisymm
    · rcases (by omega : n % 3 = 0 ∨ n % 3 = 1) with hm0 | hm1
      · rw [ceil_seven_mul_div_three]
        exact (restrainedDoubleRomanDominationNumber_le_of_isRestrainedDoubleRomanDominating
          (isRestrainedDoubleRomanDominating_cycleCoronaBaseDRD hn hm0)).trans_eq
          (drdWeight_cycleCoronaBaseDRD n)
      · exact hle_path.trans ((pathGraph_corona_unit_rdrd_le hn).trans_eq (by simp [hm1]))
    · rw [← doubleRomanDominationNumber_cycleGraph_corona_unit hn]
      exact doubleRomanDominationNumber_le_restrainedDoubleRomanDominationNumber _

/-- Transfer of $\gamma_{rdR}(C_n \odot H)$ ($n \ge 3$) to any singleton fiber graph `H`
(`[Unique W]`). -/
theorem restrainedDoubleRomanDominationNumber_cycleGraph_corona_of_unique {W : Type*} [Unique W]
    {n : ℕ} (hn : 3 ≤ n) (H : SimpleGraph W) :
    restrainedDoubleRomanDominationNumber ((SimpleGraph.cycleGraph n).corona H) =
      if n % 3 = 2 then ⌈(7 * n : ℚ) / 3⌉₊ + 1 else ⌈(7 * n : ℚ) / 3⌉₊ := by
  rw [restrainedDoubleRomanDominationNumber_corona_of_unique,
    restrainedDoubleRomanDominationNumber_cycleGraph_corona_unit hn]

end CycleCoronaRDRD

/-! ### 6. Exact Restrained Double Roman Domination Number of $P_n \odot K_1$ -/

section PathCoronaRDRD

private lemma sum_range_three_mul (g : ℕ → ℕ) (m : ℕ) :
    ∑ i ∈ Finset.range (3 * m), g i =
      ∑ k ∈ Finset.range m, (g (3 * k) + g (3 * k + 1) + g (3 * k + 2)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 3 * (m + 1) = 3 * m + 1 + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    omega

private lemma pathGraph_corona_unit_rdrd_mod_zero_ge {n : ℕ} (hn : 3 ≤ n) (hmod : n % 3 = 0) :
    ⌈(7 * n : ℚ) / 3⌉₊ + 1 ≤
      restrainedDoubleRomanDominationNumber
        ((SimpleGraph.pathGraph n).corona (⊤ : SimpleGraph Unit)) := by
  rw [ceil_seven_mul_div_three, le_restrainedDoubleRomanDominationNumber_iff]
  intro f hf
  let m := n / 3
  have hm : 1 ≤ m ∧ n = 3 * m := ⟨by omega, by omega⟩
  have hgoal_eq : (7 * n + 2) / 3 + 1 = 7 * m + 1 := by omega
  rw [hgoal_eq]
  by_contra hlt
  have hle_7m : drdWeight f ≤ 7 * m := by omega
  let g : ℕ → ℕ := fun i ↦ if h : i < n then coronaUnitWeight f ⟨i, h⟩ else 0
  have hg_lt : ∀ (i : ℕ) (hi : i < n), g i = coronaUnitWeight f ⟨i, hi⟩ := fun i hi ↦ by
    simp [g, hi]
  have htot : drdWeight f =
      ∑ k ∈ Finset.range m, (g (3 * k) + g (3 * k + 1) + g (3 * k + 2)) := by
    rw [← sum_coronaUnitWeight]
    have hcongr : ∑ u : Fin n, coronaUnitWeight f u = ∑ u : Fin n, g u.1 :=
      Finset.sum_congr rfl fun u _ ↦ (hg_lt u.1 u.2).symm
    rw [hcongr, Fin.sum_univ_eq_sum_range g, hm.2, sum_range_three_mul]
  have hblk_ge : ∀ k ∈ Finset.range m, 7 ≤ g (3 * k) + g (3 * k + 1) + g (3 * k + 2) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [hg_lt (3 * k) (by omega), hg_lt (3 * k + 1) (by omega), hg_lt (3 * k + 2) (by omega)]
    exact seven_le_coronaUnitWeight_triple_pathGraph hf (3 * k) (by omega)
  have hsum_ge : 7 * m ≤ ∑ k ∈ Finset.range m, (g (3 * k) + g (3 * k + 1) + g (3 * k + 2)) := by
    simpa [Nat.mul_comm] using Finset.sum_le_sum hblk_ge
  have hsum_eq : ∑ _k ∈ Finset.range m, 7 =
      ∑ k ∈ Finset.range m, (g (3 * k) + g (3 * k + 1) + g (3 * k + 2)) := by
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
  have hblk_eq : ∀ (k : ℕ) (hk : k < m),
      coronaUnitWeight f ⟨3 * k, by omega⟩ + coronaUnitWeight f ⟨3 * k + 1, by omega⟩ +
        coronaUnitWeight f ⟨3 * k + 2, by omega⟩ = 7 := by
    intro k hk
    have heq := ((Finset.sum_eq_sum_iff_of_le hblk_ge).mp hsum_eq k (Finset.mem_range.mpr hk)).symm
    rwa [hg_lt (3 * k) (by omega), hg_lt (3 * k + 1) (by omega), hg_lt (3 * k + 2) (by omega)]
      at heq
  have hend0 : 3 ≤ coronaUnitWeight f ⟨0, by omega⟩ :=
    three_le_coronaUnitWeight_of_rdrd_of_adj_subsingleton hf fun y₁ y₂ h₁ h₂ ↦ by
      rw [SimpleGraph.pathGraph_adj] at h₁ h₂
      exact Fin.ext (by dsimp at h₁ h₂; omega)
  have hend_last : 3 ≤ coronaUnitWeight f ⟨n - 1, by omega⟩ :=
    three_le_coronaUnitWeight_of_rdrd_of_adj_subsingleton hf fun y₁ y₂ h₁ h₂ ↦ by
      rw [SimpleGraph.pathGraph_adj] at h₁ h₂
      have := y₁.2; have := y₂.2
      exact Fin.ext (by dsimp at h₁ h₂; omega)
  have hstep : ∀ k : ℕ, (hk : k < m) → 3 ≤ coronaUnitWeight f ⟨3 * k, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; exact hend0
    | succ k ih =>
      intro hk1
      have h3k := ih (by omega)
      have hb := hblk_eq k (by omega)
      have h1 := two_le_coronaUnitWeight_of_rdrd hf ⟨3 * k + 1, by omega⟩
      have h2 := two_le_coronaUnitWeight_of_rdrd hf ⟨3 * k + 2, by omega⟩
      obtain ⟨v, hadj, -, hv3⟩ := exists_adj_two_le_inl_of_coronaUnitWeight_eq_two hf.1
        (u := ⟨3 * k + 2, by omega⟩) (by omega)
      rw [SimpleGraph.pathGraph_adj] at hadj
      rcases hadj with hv | hv
      · have hv_eq : v = ⟨3 * (k + 1), by omega⟩ := Fin.ext (by dsimp at hv ⊢; omega)
        rwa [hv_eq] at hv3
      · have hv_eq : v = ⟨3 * k + 1, by omega⟩ := Fin.ext (by dsimp at hv ⊢; omega)
        rw [hv_eq] at hv3; omega
  have hlast_blk := hblk_eq (m - 1) (by omega)
  have hlast_3k := hstep (m - 1) (by omega)
  have hlast_1 := two_le_coronaUnitWeight_of_rdrd hf ⟨3 * (m - 1) + 1, by omega⟩
  have hlast_2 := two_le_coronaUnitWeight_of_rdrd hf ⟨3 * (m - 1) + 2, by omega⟩
  have hidx : (⟨3 * (m - 1) + 2, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hidx] at hlast_blk
  omega

/-- Exact restrained double Roman domination number of $P_n \odot K_1$ ($n \ge 1$):
$\gamma_{rdR}(P_n \odot K_1) = \lceil 7n / 3 \rceil$ if $n \equiv 1 \pmod{3}$, and
$\lceil 7n / 3 \rceil + 1$ if $n \equiv 0, 2 \pmod{3}$. -/
theorem restrainedDoubleRomanDominationNumber_pathGraph_corona_unit {n : ℕ} (hn : 1 ≤ n) :
    restrainedDoubleRomanDominationNumber
      ((SimpleGraph.pathGraph n).corona (⊤ : SimpleGraph Unit)) =
    if n % 3 = 1 then ⌈(7 * n : ℚ) / 3⌉₊ else ⌈(7 * n : ℚ) / 3⌉₊ + 1 := by
  rcases (by omega : n = 1 ∨ n = 2 ∨ 3 ≤ n) with rfl | rfl | hn3
  · rw [ceil_seven_mul_div_three]
    have hub := restrainedDoubleRomanDominationNumber_corona_unit_le_three_mul_card
      (SimpleGraph.pathGraph 1)
    have hlb := two_mul_card_add_one_le_restrainedDoubleRomanDominationNumber_corona_unit
      (SimpleGraph.pathGraph 1)
    simp only [Fintype.card_fin] at hub hlb
    simp only [↓reduceIte]
    omega
  · rw [SimpleGraph.pathGraph_two_eq_top,
      restrainedDoubleRomanDominationNumber_top_corona_unit (by decide), ceil_seven_mul_div_three]
    decide
  · apply le_antisymm (pathGraph_corona_unit_rdrd_le hn3)
    have hge_cyc : restrainedDoubleRomanDominationNumber
        ((SimpleGraph.cycleGraph n).corona (⊤ : SimpleGraph Unit)) ≤
      restrainedDoubleRomanDominationNumber
        ((SimpleGraph.pathGraph n).corona (⊤ : SimpleGraph Unit)) :=
      restrainedDoubleRomanDominationNumber_anti
        (corona_mono_left SimpleGraph.pathGraph_le_cycleGraph (⊤ : SimpleGraph Unit))
    rw [restrainedDoubleRomanDominationNumber_cycleGraph_corona_unit hn3] at hge_cyc
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with hm0 | hm1 | hm2
    · simpa [hm0] using pathGraph_corona_unit_rdrd_mod_zero_ge hn3 hm0
    · simpa [hm1] using hge_cyc
    · simpa [hm2] using hge_cyc

/-- Transfer of $\gamma_{rdR}(P_n \odot H)$ ($n \ge 1$) to any singleton fiber graph `H`
(`[Unique W]`). -/
theorem restrainedDoubleRomanDominationNumber_pathGraph_corona_of_unique {W : Type*} [Unique W]
    {n : ℕ} (hn : 1 ≤ n) (H : SimpleGraph W) :
    restrainedDoubleRomanDominationNumber ((SimpleGraph.pathGraph n).corona H) =
      if n % 3 = 1 then ⌈(7 * n : ℚ) / 3⌉₊ else ⌈(7 * n : ℚ) / 3⌉₊ + 1 := by
  rw [restrainedDoubleRomanDominationNumber_corona_of_unique,
    restrainedDoubleRomanDominationNumber_pathGraph_corona_unit hn]

end PathCoronaRDRD

end Papers.arxiv_2111_04363
