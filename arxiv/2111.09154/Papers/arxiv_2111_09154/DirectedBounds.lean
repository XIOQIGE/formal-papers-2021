module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohit Konda, David Grimsman, Jason Marden,
   "Execution Order Matters in Greedy Algorithms with Limited Information", arXiv:2111.09154,
   https://arxiv.org/abs/2111.09154. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Combinatorics.Digraph.Basic
public import Papers.arxiv_2111_09154.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Combinatorics.Digraph.ArrowWalk

/-!
# Directed Communication Time Bounds (`arXiv:2111.09154`, Proposition 2)

Formalization of Proposition 2 (`prop:worstdir`, Eqs. `eq:gtworstbdir` and `eq:gtworstwdir`,
`main.tex:268-299`, Appendix `main.tex:408-436`) for strongly connected directed graphs on `n ≥ 3`
vertices, together with the extremal directed cycle `dirCycle n` (`fig:dircom1`) and petal-stem
digraph `worstBestDigraph n` (`fig:dircom2`).

## Main definitions

- `Papers.arxiv_2111_09154.dirCycle`: the directed `n`-cycle `C_n` (`main.tex:275,410`).
- `Papers.arxiv_2111_09154.worstBestDigraph`: the petal-stem digraph `D_n` attaining the worst
  best-ordering communication time `⌊n/2⌋ · ⌈n/2⌉` (`main.tex:284,416`).

## Main results

- `Papers.arxiv_2111_09154.dirMaxCommTime_le_sq_sub_one`: `T_max(D) ≤ (n - 1)^2` for every
  strongly connected digraph `D`.
- `Papers.arxiv_2111_09154.dirMaxCommTime_dirCycle`: `T_max(C_n) = (n - 1)^2` (`main.tex:412`).
- `Papers.arxiv_2111_09154.dirMinCommTime_le_half_mul_ceil`: `T_min(D) ≤ ⌊n/2⌋ · ⌈n/2⌉` via the
  longest-simple-path ordering construction (`main.tex:422-435`).
- `Papers.arxiv_2111_09154.dirMinCommTime_worstBestDigraph`:
  `T_min(D_n) = ⌊n/2⌋ · ⌈n/2⌉` (`main.tex:416-420`).
- `Papers.arxiv_2111_09154.prop_worstdir_min`, `Papers.arxiv_2111_09154.prop_worstdir_max`,
  `Papers.arxiv_2111_09154.prop_worstdir`: **Proposition 2** (`prop:worstdir`,
  Eqs. `eq:gtworstbdir`, `eq:gtworstwdir`).
-/

public section

namespace Papers.arxiv_2111_09154

open TauCeti

/-! ### Arithmetic Bridge for `⌊n / 2⌋ · ⌈n / 2⌉` -/

private theorem nat_floor_div_two (n : ℕ) : Nat.floor ((n : ℝ) / 2) = n / 2 := by
  rw [Nat.floor_eq_iff (by positivity)]
  have hmod := Nat.div_add_mod n 2
  have hlt : n % 2 < 2 := Nat.mod_lt n (by decide)
  have hcast : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) + ((n % 2 : ℕ) : ℝ) := by exact_mod_cast hmod.symm
  have hrem0 : (0 : ℝ) ≤ ((n % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hrem2 : ((n % 2 : ℕ) : ℝ) < 2 := by exact_mod_cast hlt
  constructor <;> linarith

private theorem nat_ceil_div_two (n : ℕ) : Nat.ceil ((n : ℝ) / 2) = (n + 1) / 2 := by
  cases n with
  | zero => simp
  | succ m =>
    have hpos : (m + 1 + 1) / 2 ≠ 0 := by omega
    rw [Nat.ceil_eq_iff hpos]
    have hrem : (m + 1) % 2 = 0 ∨ (m + 1) % 2 = 1 := by omega
    rcases hrem with h0 | h1
    · have hq : (m + 1 + 1) / 2 = (m + 1) / 2 := by omega
      have hge1 : 1 ≤ (m + 1) / 2 := by omega
      have hcast : (m : ℝ) + 1 = 2 * (((m + 1) / 2 : ℕ) : ℝ) := by
        have hnat : m + 1 = 2 * ((m + 1) / 2) := by omega
        exact_mod_cast hnat
      rw [hq, Nat.cast_sub hge1]
      push_cast
      constructor <;> linarith
    · have hq : (m + 1 + 1) / 2 = (m + 1) / 2 + 1 := by omega
      have hcast : (m : ℝ) + 1 = 2 * (((m + 1) / 2 : ℕ) : ℝ) + 1 := by
        have hnat : m + 1 = 2 * ((m + 1) / 2) + 1 := by omega
        exact_mod_cast hnat
      rw [hq, Nat.add_sub_cancel]
      push_cast
      constructor <;> linarith

private theorem nat_floor_div_two_mul_ceil_div_two (n : ℕ) :
    Nat.floor ((n : ℝ) / 2) * Nat.ceil ((n : ℝ) / 2) = (n / 2) * ((n + 1) / 2) := by
  rw [nat_floor_div_two, nat_ceil_div_two]

/-! ### Worst-Ordering Upper Bound and Directed Cycle (`eq:gtworstwdir`) -/

section DirectedWorst

variable {V : Type*}

private theorem dirCommTime_finCongr {n m : ℕ} (h : n = m) (D : Digraph V) (π : V ≃ Fin n) :
    dirCommTime D (π.trans (finCongr h)) = dirCommTime D π := by
  subst h
  rfl

/-- For any strongly connected digraph `D` and ordering `π`, `T(D, π) ≤ (|V| - 1)^2`
(`main.tex:414`). -/
theorem dirCommTime_le_sq_sub_one [Fintype V] {D : Digraph V} (hD : IsStronglyConnected D)
    (π : V ≃ Fin (Fintype.card V)) :
    dirCommTime D π ≤ (Fintype.card V - 1) ^ 2 := by
  rw [dirCommTime_eq_sum]
  calc
    ∑ i : Fin (Fintype.card V - 1),
        dirDist D (π.symm ⟨i.val, by omega⟩) (π.symm ⟨i.val + 1, by omega⟩)
        ≤ ∑ _i : Fin (Fintype.card V - 1), (Fintype.card V - 1) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          obtain ⟨p, hp, hlen⟩ := exists_isPath_length_eq_dirDist
            ((isStronglyConnected_iff D).mp hD
              (π.symm ⟨i.val, by omega⟩) (π.symm ⟨i.val + 1, by omega⟩))
          rw [← hlen]
          exact ArrowWalk.IsPath.length_le_card_sub_one hp
    _ = (Fintype.card V - 1) ^ 2 := by
          simp [pow_two]

/-- For every strongly connected digraph `D`, `T_max(D) ≤ (|V| - 1)^2` (`main.tex:414`). -/
theorem dirMaxCommTime_le_sq_sub_one [Fintype V] {D : Digraph V} (hD : IsStronglyConnected D) :
    dirMaxCommTime D ≤ (Fintype.card V - 1) ^ 2 := by
  obtain ⟨π, hπ⟩ := exists_dirCommTime_eq_dirMaxCommTime D
  rw [← hπ]
  exact dirCommTime_le_sq_sub_one hD π

/-- The directed `n`-cycle `C_n` on `Fin n` with edges `i → (i + 1) mod n` (`main.tex:275,410`). -/
def dirCycle (n : ℕ) : Digraph (Fin n) where
  Adj i j := (i.val + 1) % n = j.val

private theorem exists_dirCycleWalk {n : ℕ} (hn : 1 ≤ n) (i : Fin n) (k : ℕ) :
    ∃ w : ArrowWalk (dirCycle n).AdjHom i ⟨(i.val + k) % n, Nat.mod_lt _ hn⟩,
      w.length = k := by
  induction k with
  | zero =>
    have h : (⟨(i.val + 0) % n, Nat.mod_lt _ hn⟩ : Fin n) = i := by
      ext
      simpa using Nat.mod_eq_of_lt i.isLt
    rw [h]
    exact ⟨ArrowWalk.nil (Q := (dirCycle n).AdjHom) i, rfl⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    have hadj : (dirCycle n).Adj ⟨(i.val + k) % n, Nat.mod_lt _ hn⟩
        ⟨(i.val + (k + 1)) % n, Nat.mod_lt _ hn⟩ := by
      change ((i.val + k) % n + 1) % n = (i.val + (k + 1)) % n
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
    exact ⟨w.cons ⟨hadj⟩, by change w.length + 1 = k + 1; omega⟩

private theorem dirCycle_walk_mod {n : ℕ} {i j : Fin n} (w : ArrowWalk (dirCycle n).AdjHom i j) :
    (i.val + w.length) % n = j.val := by
  induction w with
  | nil => simpa using Nat.mod_eq_of_lt i.isLt
  | @cons b c p e ih =>
    have he : (b.val + 1) % n = c.val := e.down
    change (i.val + (ArrowWalk.length p + 1)) % n = c.val
    calc
      (i.val + (ArrowWalk.length p + 1)) % n = ((i.val + ArrowWalk.length p) + 1) % n := by
        rw [add_assoc]
      _ = ((i.val + ArrowWalk.length p) % n + 1) % n := by
        rw [Nat.mod_add_mod]
      _ = (b.val + 1) % n := by rw [ih]
      _ = c.val := he

private theorem dirCycle_dest {n : ℕ} (hn : 1 ≤ n) (i j : Fin n) :
    (⟨(i.val + (j.val + n - i.val) % n) % n, Nat.mod_lt _ hn⟩ : Fin n) = j := by
  ext
  dsimp only
  have hi : i.val < n := i.isLt
  have hj : j.val < n := j.isLt
  by_cases hle : i.val ≤ j.val
  · have h1 : (j.val + n - i.val) % n = j.val - i.val := by
      rw [show j.val + n - i.val = (j.val - i.val) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [h1, show i.val + (j.val - i.val) = j.val by omega, Nat.mod_eq_of_lt hj]
  · have h1 : (j.val + n - i.val) % n = j.val + n - i.val :=
      Nat.mod_eq_of_lt (by omega)
    rw [h1, show i.val + (j.val + n - i.val) = j.val + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hj]

/-- The directed `n`-cycle `dirCycle n` is strongly connected for every `n ≥ 1`. -/
theorem dirCycle_stronglyConnected {n : ℕ} (hn : 1 ≤ n) :
    IsStronglyConnected (dirCycle n) := by
  rw [isStronglyConnected_iff_nonempty_arrowWalk]
  intro i j
  obtain ⟨w, _⟩ := exists_dirCycleWalk hn i ((j.val + n - i.val) % n)
  rw [dirCycle_dest hn i j] at w
  exact ⟨w⟩

/-- Exact directed distance in `dirCycle n`: `dirDist (dirCycle n) i j = (j + n - i) % n`. -/
theorem dirDist_dirCycle {n : ℕ} (hn : 1 ≤ n) (i j : Fin n) :
    dirDist (dirCycle n) i j = (j.val + n - i.val) % n := by
  let d : ℕ := (j.val + n - i.val) % n
  have hd_lt : d < n := Nat.mod_lt _ hn
  have hdest : (⟨(i.val + d) % n, Nat.mod_lt _ hn⟩ : Fin n) = j := dirCycle_dest hn i j
  have hle : dirDist (dirCycle n) i j ≤ d := by
    have hle' : dirDist (dirCycle n) i ⟨(i.val + d) % n, Nat.mod_lt _ hn⟩ ≤ d := by
      obtain ⟨w, hw⟩ := exists_dirCycleWalk hn i d
      exact le_trans (dirDist_le w) (le_of_eq hw)
    rwa [hdest] at hle'
  have hge : d ≤ dirDist (dirCycle n) i j := by
    obtain ⟨w, hw⟩ := exists_arrowWalk_length_eq_dirDist
      ((isStronglyConnected_iff (dirCycle n)).mp (dirCycle_stronglyConnected hn) i j)
    have hmod := dirCycle_walk_mod w
    rw [hw] at hmod
    by_contra hlt
    push Not at hlt
    have hlt_n : dirDist (dirCycle n) i j < n := lt_trans hlt hd_lt
    have hi : i.val < n := i.isLt
    have h1 : (i.val + d) % n = j.val := congrArg Fin.val hdest
    have h2 : (i.val + dirDist (dirCycle n) i j) % n = (i.val + d) % n := hmod.trans h1.symm
    by_cases h1' : i.val + dirDist (dirCycle n) i j < n <;> by_cases h2' : i.val + d < n
    · rw [Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h2'] at h2; omega
    · rw [Nat.mod_eq_of_lt h1', Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by omega)] at h2
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt h2'] at h2
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2
      omega
  exact le_antisymm hle hge

/-- Exact worst-ordering communication time on the directed cycle `C_n`:
`T_max(C_n) = (n - 1)^2` (`main.tex:412`). -/
theorem dirMaxCommTime_dirCycle {n : ℕ} (hn : 1 ≤ n) :
    dirMaxCommTime (dirCycle n) = (n - 1) ^ 2 := by
  have hub : dirMaxCommTime (dirCycle n) ≤ (n - 1) ^ 2 := by
    simpa [Fintype.card_fin] using dirMaxCommTime_le_sq_sub_one (dirCycle_stronglyConnected hn)
  have hlb : (n - 1) ^ 2 ≤ dirMaxCommTime (dirCycle n) := by
    let π : Fin n ≃ Fin n :=
      { toFun := fun i ↦ ⟨n - 1 - i.val, by omega⟩
        invFun := fun i ↦ ⟨n - 1 - i.val, by omega⟩
        left_inv := fun i ↦ by ext; dsimp; omega
        right_inv := fun i ↦ by ext; dsimp; omega }
    have hcomm : dirCommTime (dirCycle n) π = (n - 1) ^ 2 := by
      rw [dirCommTime_eq_sum]
      have hterm : ∀ i : Fin (n - 1),
          dirDist (dirCycle n) (π.symm ⟨i.val, by omega⟩) (π.symm ⟨i.val + 1, by omega⟩) =
            n - 1 := by
        intro i
        rw [dirDist_dirCycle hn]
        dsimp [π]
        have hsub : n - 1 - (i.val + 1) + n - (n - 1 - i.val) = n - 1 := by omega
        rw [hsub]
        exact Nat.mod_eq_of_lt (by omega)
      simp [hterm, pow_two]
    have hle := le_dirMaxCommTime (dirCycle n) (π.trans (finCongr (Fintype.card_fin n).symm))
    rw [dirCommTime_finCongr (Fintype.card_fin n).symm] at hle
    omega
  exact le_antisymm hub hlb

/-- Concrete witness for Figure `fig:dircom1` (`main.tex:279`): on the `6`-node directed cycle
`C_6`, the worst ordering requires `5 × 5 = 25` communication steps. -/
theorem dirMaxCommTime_dirCycle_six : dirMaxCommTime (dirCycle 6) = 25 := by
  simpa using dirMaxCommTime_dirCycle (n := 6) (by decide)

end DirectedWorst

/-! ### Best-Ordering Upper Bound via Longest Simple Path (`main.tex:422-435`) -/

section DirectedBestUpper

variable {V : Type*}

private theorem isChain_getElem {α : Type*} {R : α → α → Prop} {l : List α}
    (h : l.IsChain R) {i : ℕ} (hi : i + 1 < l.length) :
    R l[i] l[i + 1] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases t with
    | nil => simp at hi
    | cons b rest =>
      rw [List.isChain_cons_cons] at h
      cases i with
      | zero => exact h.1
      | succ j =>
        exact ih h.2 (by simpa using hi)

private theorem exists_adj_crossing_of_chain {D : Digraph V} {l : List V} {S : Finset V} {a b : V}
    (hchain : l.IsChain D.Adj) (hhead : l.head? = some a) (hlast : l.getLast? = some b)
    (ha : a ∈ S) (hb : b ∉ S) :
    ∃ y ∈ S, ∃ z ∉ S, D.Adj y z := by
  induction l generalizing a with
  | nil => simp at hhead
  | cons x t ih =>
    have hxa : x = a := Option.some.inj hhead
    subst hxa
    cases t with
    | nil =>
      have hab : x = b := Option.some.inj hlast
      exact (hb (hab ▸ ha)).elim
    | cons y rest =>
      rw [List.isChain_cons_cons] at hchain
      by_cases hy : y ∈ S
      · rw [List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)] at hlast
        exact ih hchain.2 rfl hlast hy
      · exact ⟨x, ha, y, hy, hchain.1⟩

private theorem prod_sub_le_half_mul_ceil (n L : ℕ) (hL : L ≤ n) :
    L * (n - L) ≤ (n / 2) * ((n + 1) / 2) := by
  set a := n / 2
  set b := (n + 1) / 2
  have hab : a + b = n := by omega
  have hle_ab : a ≤ b := by omega
  have hdiff : b ≤ a + 1 := by omega
  by_cases hLa : L ≤ a
  · zify [hL, hLa, le_trans hLa hle_ab]
    nlinarith
  · have hbL : b ≤ L := by omega
    zify [hL, hbL]
    nlinarith

/-- For every strongly connected digraph `D` on `n ≥ 1` vertices, there exists an ordering `π`
with `T(D, π) ≤ ⌊n/2⌋ · ⌈n/2⌉`, hence `T_min(D) ≤ ⌊n/2⌋ · ⌈n/2⌉` (`main.tex:422-435`). -/
theorem dirMinCommTime_le_half_mul_ceil [Fintype V] {D : Digraph V} (hD : IsStronglyConnected D)
    (hn : 1 ≤ Fintype.card V) :
    dirMinCommTime D ≤ (Fintype.card V / 2) * ((Fintype.card V + 1) / 2) := by
  classical
  let n := Fintype.card V
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let vBase : V := Classical.arbitrary V
  -- Choose a longest simple directed path `p` in `D`.
  let S : Set ℕ :=
    {k : ℕ | ∃ (u v : V) (p : ArrowWalk D.AdjHom u v), p.IsPath ∧ p.length = k}
  have hSne : S.Nonempty := ⟨0, vBase, vBase, ArrowWalk.nil (Q := D.AdjHom) vBase, by
    rw [ArrowWalk.isPath_def]; simp, rfl⟩
  have hSbdd : BddAbove S := ⟨n - 1, by
    rintro k ⟨u, v, p, hp, rfl⟩
    exact ArrowWalk.IsPath.length_le_card_sub_one hp⟩
  obtain ⟨u₀, v₀, p, hp_path, hp_max⟩ := Nat.sSup_mem hSne hSbdd
  let L : ℕ := p.length
  let vs : List V := p.vertices
  let l : ℕ := vs.length
  have hvs_nodup : vs.Nodup := (ArrowWalk.isPath_def p).mp hp_path
  have hvs_chain : vs.IsChain D.Adj := Digraph.isChain_vertices p
  have hl_eq : l = L + 1 := by
    change p.vertices.length = p.length + 1
    rw [ArrowWalk.vertices_eq_cons_map_target_arrows, List.length_cons, List.length_map,
      ArrowWalk.length_arrows]
  have hL_le : L ≤ n - 1 := ArrowWalk.IsPath.length_le_card_sub_one hp_path
  have hl_le : l ≤ n := by omega
  have hdist_le_L : ∀ a b : V, dirDist D a b ≤ L := by
    intro a b
    obtain ⟨q, hq_path, hq_len⟩ :=
      exists_isPath_length_eq_dirDist ((isStronglyConnected_iff D).mp hD a b)
    have hq_mem : q.length ∈ S := ⟨a, b, q, hq_path, rfl⟩
    have hle : q.length ≤ sSup S := le_csSup hSbdd hq_mem
    omega
  by_cases hfull : l = n
  · -- Case 1: `p` is already a Hamiltonian directed path (`l = n`).
    let f : Fin n → V := fun i ↦ vs[i.val]'(by omega)
    have hfinj : Function.Injective f := by
      intro i j hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hvs_nodup).mp hij)
    let π : V ≃ Fin n :=
      (Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hfinj, by simp [n]⟩)).symm
    have hπ_symm : ∀ i : Fin n, π.symm i = vs[i.val]'(by omega) := fun _ ↦ rfl
    have hcomm : dirCommTime D π ≤ n - 1 := by
      rw [dirCommTime_eq_sum]
      calc
        ∑ i : Fin (n - 1),
            dirDist D (π.symm ⟨i.val, by omega⟩) (π.symm ⟨i.val + 1, by omega⟩)
            ≤ ∑ _i : Fin (n - 1), 1 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [hπ_symm, hπ_symm]
              exact dirDist_le_one_of_adj (isChain_getElem hvs_chain (by dsimp; omega))
        _ = n - 1 := by simp
    have hbound : n - 1 ≤ (n / 2) * ((n + 1) / 2) := by
      have h1 := prod_sub_le_half_mul_ceil n 1 hn
      simpa using h1
    exact le_trans (dirMinCommTime_le D π) (le_trans hcomm hbound)
  · -- Case 2: `l < n`; pick an exiting edge `vJ → vBar` from `p.vertices` to its complement.
    have hl_lt : l < n := by omega
    have hL_pos : 1 ≤ L := by
      have hcard2 : 2 ≤ n := by omega
      have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨x, hx⟩ := exists_ne u₀
      obtain ⟨q, hq_path, hq_len⟩ :=
        exists_isPath_length_eq_dirDist ((isStronglyConnected_iff D).mp hD u₀ x)
      have hq_pos : 0 < q.length := by
        rw [hq_len]
        exact dirDist_pos_of_ne ((isStronglyConnected_iff D).mp hD u₀ x) hx.symm
      have hq_le : q.length ≤ L := by
        have hq_mem : q.length ∈ S := ⟨u₀, x, q, hq_path, rfl⟩
        have hle : q.length ≤ sSup S := le_csSup hSbdd hq_mem
        omega
      omega
    have hex_out : ∃ x : V, x ∉ vs.toFinset := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset V) ⊆ vs.toFinset := fun x _ ↦ hall x
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_univ, List.toFinset_card_of_nodup hvs_nodup] at hcard
      omega
    obtain ⟨xOut, hxOut⟩ := hex_out
    obtain ⟨wOut⟩ := (isStronglyConnected_iff_nonempty_arrowWalk D).mp hD u₀ xOut
    have hu₀_mem : u₀ ∈ vs.toFinset := by
      rw [List.mem_toFinset]
      have hhead : vs.head? = some u₀ := by
        change p.vertices.head? = some u₀
        rw [ArrowWalk.vertices_eq_cons_map_target_arrows]
        rfl
      exact List.mem_of_head? hhead
    have hw_head : wOut.vertices.head? = some u₀ := by
      rw [ArrowWalk.vertices_eq_cons_map_target_arrows]
      rfl
    obtain ⟨vJ, hvJ_mem, vBar, hvBar_nmem, hJBar_adj⟩ :=
      exists_adj_crossing_of_chain (Digraph.isChain_vertices wOut) hw_head
        (ArrowWalk.vertices_getLast? wOut) hu₀_mem hxOut
    have hvJ_list : vJ ∈ vs := List.mem_toFinset.mp hvJ_mem
    have hvBar_list : vBar ∉ vs := fun h ↦ hvBar_nmem (List.mem_toFinset.mpr h)
    obtain ⟨J, hJ_lt, hJ_eq⟩ := List.getElem_of_mem hvJ_list
    -- Build the ordering `ord = vs.take (J + 1) ++ [vBar] ++ rest ++ vs.drop (J + 1)`.
    let restFin : Finset V := (Finset.univ \ vs.toFinset).erase vBar
    let rest : List V := restFin.toList
    have hrest_nodup : rest.Nodup := Finset.nodup_toList restFin
    have hvBar_diff : vBar ∈ Finset.univ \ vs.toFinset :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ vBar, hvBar_nmem⟩
    have hrest_len : rest.length = n - l - 1 := by
      rw [Finset.length_toList, Finset.card_erase_of_mem hvBar_diff,
        Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        List.toFinset_card_of_nodup hvs_nodup]
    let p1 : List V := vs.take (J + 1)
    let p2 : List V := vs.drop (J + 1)
    have hp1_len : p1.length = J + 1 := by
      simp [p1, Nat.min_eq_left (by omega : J + 1 ≤ vs.length)]
    have hp2_len : p2.length = l - (J + 1) := by
      simp [p2, l]
    let ord : List V := p1 ++ [vBar] ++ rest ++ p2
    have hord_len : ord.length = n := by
      simp only [ord, List.length_append, List.length_singleton, hp1_len, hrest_len, hp2_len]
      omega
    have hvs_split : p1 ++ p2 = vs := List.take_append_drop (J + 1) vs
    have hp1_nodup : p1.Nodup := (List.nodup_append.mp (hvs_split.symm ▸ hvs_nodup)).1
    have hp2_nodup : p2.Nodup := (List.nodup_append.mp (hvs_split.symm ▸ hvs_nodup)).2.1
    have hp12_disj : ∀ x ∈ p1, x ∉ p2 := fun x hx1 hx2 ↦
      (List.nodup_append.mp (hvs_split.symm ▸ hvs_nodup)).2.2 x hx1 x hx2 rfl
    have hp1_sub : ∀ x ∈ p1, x ∈ vs := fun x hx ↦ hvs_split ▸ List.mem_append_left p2 hx
    have hp2_sub : ∀ x ∈ p2, x ∈ vs := fun x hx ↦ hvs_split ▸ List.mem_append_right p1 hx
    have hrest_mem : ∀ x ∈ rest, x ∉ vs ∧ x ≠ vBar := by
      intro x hx
      have hx' : x ∈ restFin := Finset.mem_toList.mp hx
      simp only [restFin, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and,
        List.mem_toFinset] at hx'
      exact ⟨hx'.2, hx'.1⟩
    have hord_nodup : ord.Nodup := by
      have h1 : (p1 ++ [vBar]).Nodup := by
        rw [List.nodup_append]
        refine ⟨hp1_nodup, List.nodup_singleton vBar, fun x hx y hy heq ↦ ?_⟩
        rw [List.mem_singleton] at hy
        subst hy; subst heq
        exact hvBar_list (hp1_sub x hx)
      have h2 : (p1 ++ [vBar] ++ rest).Nodup := by
        rw [List.nodup_append]
        refine ⟨h1, hrest_nodup, fun x hx y hy heq ↦ ?_⟩
        subst heq
        have ⟨hy_nvs, hy_nbar⟩ := hrest_mem x hy
        rcases List.mem_append.mp hx with hxp1 | hxbar
        · exact hy_nvs (hp1_sub x hxp1)
        · exact hy_nbar (List.mem_singleton.mp hxbar)
      rw [List.nodup_append]
      refine ⟨h2, hp2_nodup, fun x hx y hy heq ↦ ?_⟩
      subst heq
      rcases List.mem_append.mp hx with h12 | hxrest
      · rcases List.mem_append.mp h12 with hxp1 | hxbar
        · exact hp12_disj x hxp1 hy
        · rw [List.mem_singleton] at hxbar
          exact hvBar_list (hxbar ▸ hp2_sub x hy)
      · exact (hrest_mem x hxrest).1 (hp2_sub x hy)
    let f : Fin n → V := fun i ↦ ord[i.val]'(by omega)
    have hfinj : Function.Injective f := by
      intro i j hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hord_nodup).mp hij)
    let π : V ≃ Fin n :=
      (Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hfinj, by simp [n]⟩)).symm
    have hπ_symm : ∀ i : Fin n, π.symm i = ord[i.val]'(by omega) := fun _ ↦ rfl
    -- Element access lemmas for the 3 relevant segments of `ord`.
    have hpre_len : (p1 ++ [vBar] ++ rest).length = n - l + J + 1 := by
      simp only [List.length_append, List.length_singleton, hp1_len, hrest_len]
      omega
    have hord_p1 : ∀ k : ℕ, (hk : k < J + 1) →
        ord[k]'(by omega) = vs[k]'(by omega) := by
      intro k hk
      have h1 : k < (p1 ++ [vBar] ++ rest).length := by omega
      have h2 : k < (p1 ++ [vBar]).length := by
        simp only [List.length_append, List.length_singleton, hp1_len]; omega
      have h3 : k < p1.length := by omega
      dsimp only [ord]
      rw [List.getElem_append_left h1, List.getElem_append_left h2,
        List.getElem_append_left h3]
      exact List.getElem_take
    have hord_bar : ord[J + 1]'(by omega) = vBar := by
      have h1 : J + 1 < (p1 ++ [vBar] ++ rest).length := by omega
      have h2 : J + 1 < (p1 ++ [vBar]).length := by
        simp only [List.length_append, List.length_singleton, hp1_len]; omega
      have h3 : p1.length ≤ J + 1 := by omega
      dsimp only [ord]
      rw [List.getElem_append_left h1, List.getElem_append_left h2,
        List.getElem_append_right h3]
      simp [hp1_len]
    have hord_p2 : ∀ k : ℕ, (hk1 : n - l + J + 1 ≤ k) → (hk2 : k < n) →
        ord[k]'(by omega) = vs[k - (n - l)]'(by omega) := by
      intro k hk1 hk2
      have h1 : (p1 ++ [vBar] ++ rest).length ≤ k := by omega
      dsimp only [ord]
      rw [List.getElem_append_right h1]
      dsimp only [p2]
      rw [List.getElem_drop]
      congr 1
      omega
    -- Partition `Fin (n - 1)` into the `good` adjacent steps and the remaining steps.
    let good : Finset (Fin (n - 1)) :=
      Finset.univ.filter (fun i : Fin (n - 1) ↦ i.val ≤ J ∨ n - l + J + 1 ≤ i.val)
    have hgood_adj : ∀ i ∈ good,
        dirDist D (π.symm ⟨i.val, by omega⟩) (π.symm ⟨i.val + 1, by omega⟩) ≤ 1 := by
      intro i hi
      simp only [good, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [hπ_symm, hπ_symm]
      rcases hi with hle | hge
      · by_cases hlt : i.val < J
        · rw [hord_p1 i.val (by omega), hord_p1 (i.val + 1) (by omega)]
          exact dirDist_le_one_of_adj (isChain_getElem hvs_chain (by omega))
        · have heq : i.val = J := by omega
          have hleft : ord[i.val]'(by omega) = vJ := by
            have := hord_p1 i.val (by omega)
            rw [this]
            simpa [heq] using hJ_eq
          have hright : ord[i.val + 1]'(by omega) = vBar := by
            simpa [heq] using hord_bar
          rw [hleft, hright]
          exact dirDist_le_one_of_adj hJBar_adj
      · rw [hord_p2 i.val hge (by omega), hord_p2 (i.val + 1) (by omega) (by omega)]
        have hstep : i.val + 1 - (n - l) = (i.val - (n - l)) + 1 := by omega
        have hlt_len : (i.val - (n - l)) + 1 < vs.length := by omega
        have hadj := isChain_getElem hvs_chain hlt_len
        have hcongr : vs[i.val + 1 - (n - l)]'(by omega) =
            vs[(i.val - (n - l)) + 1]'hlt_len := by
          congr 1
        rw [hcongr]
        exact dirDist_le_one_of_adj hadj
    -- Compute `good.card ≥ L`.
    have hgood_card : L ≤ good.card := by
      let g1 : Finset (Fin (n - 1)) := Finset.univ.filter (fun i : Fin (n - 1) ↦ i.val ≤ J)
      let g2 : Finset (Fin (n - 1)) :=
        Finset.univ.filter (fun i : Fin (n - 1) ↦ n - l + J + 1 ≤ i.val)
      have hdisj : Disjoint g1 g2 := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [g1, g2, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
        omega
      have hunion : good = g1 ∪ g2 := by
        ext i
        simp [good, g1, g2]
      have hg1_card : g1.card = J + 1 := by
        have hbij : g1.card = (Finset.univ : Finset (Fin (J + 1))).card := by
          refine Finset.card_bij (fun (i : Fin (n - 1)) (hi : i ∈ g1) ↦
              (⟨i.val, by
                simp only [g1, Finset.mem_filter, Finset.mem_univ, true_and] at hi
                omega⟩ : Fin (J + 1))) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
          · intro k _
            exact ⟨⟨k.val, by omega⟩, by
              simp only [g1, Finset.mem_filter, Finset.mem_univ, true_and]; omega,
              by ext; rfl⟩
        simpa using hbij
      have hg2_card : g2.card = (n - 1) - (n - l + J + 1) := by
        have hbij : g2.card =
            (Finset.univ : Finset (Fin ((n - 1) - (n - l + J + 1)))).card := by
          refine Finset.card_bij (fun (i : Fin (n - 1)) (hi : i ∈ g2) ↦
              (⟨i.val - (n - l + J + 1), by
                simp only [g2, Finset.mem_filter, Finset.mem_univ, true_and] at hi
                omega⟩ : Fin ((n - 1) - (n - l + J + 1)))) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a ha b hb hab
            simp only [g2, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            have hval := congrArg Fin.val hab
            dsimp at hval
            exact Fin.ext (by omega)
          · intro k _
            exact ⟨⟨n - l + J + 1 + k.val, by omega⟩, by
              simp only [g2, Finset.mem_filter, Finset.mem_univ, true_and]; omega,
              by ext; dsimp; omega⟩
        simpa using hbij
      rw [hunion, Finset.card_union_of_disjoint hdisj, hg1_card, hg2_card]
      omega
    have hgood_le : good.card ≤ n - 1 := by
      have := Finset.card_le_univ good
      simpa using this
    -- Sum over `good` (each ≤ 1) and `goodᶜ` (each ≤ L).
    have hcomm : dirCommTime D π ≤ L * (n - L) := by
      rw [dirCommTime_eq_sum, ← Finset.sum_add_sum_compl good]
      have hsum1 :
          ∑ i ∈ good, dirDist D (π.symm ⟨i.val, by omega⟩) (π.symm ⟨i.val + 1, by omega⟩) ≤
            good.card := by
        calc
          ∑ i ∈ good, dirDist D (π.symm ⟨i.val, by omega⟩) (π.symm ⟨i.val + 1, by omega⟩)
              ≤ ∑ _i ∈ good, 1 := Finset.sum_le_sum hgood_adj
          _ = good.card := by simp
      have hsum2 :
          ∑ i ∈ goodᶜ, dirDist D (π.symm ⟨i.val, by omega⟩) (π.symm ⟨i.val + 1, by omega⟩) ≤
            (n - 1 - good.card) * L := by
        calc
          ∑ i ∈ goodᶜ, dirDist D (π.symm ⟨i.val, by omega⟩) (π.symm ⟨i.val + 1, by omega⟩)
              ≤ ∑ _i ∈ goodᶜ, L := Finset.sum_le_sum fun i _ ↦ hdist_le_L _ _
          _ = goodᶜ.card * L := by simp
          _ = (n - 1 - good.card) * L := by
                rw [Finset.card_compl, Fintype.card_fin]
      have halg : good.card + (n - 1 - good.card) * L ≤ L * (n - L) := by
        have hn' : 1 ≤ n := hn
        zify [hgood_le, hn', show L ≤ n by omega]
        nlinarith
      omega
    exact le_trans (dirMinCommTime_le D π)
      (le_trans hcomm (prod_sub_le_half_mul_ceil n L (by omega)))

end DirectedBestUpper

/-! ### Petal-Stem Lower Bound Construction `D_n` and Proposition 2 (`main.tex:416-420`) -/

section DirectedBestLower

/-- Number of stem vertices `⌈n / 2⌉ - 1` in the extremal digraph `D_n` (`main.tex:416`). -/
private def stemLen (n : ℕ) : ℕ := (n + 1) / 2 - 1

/-- The extremal petal-stem digraph `D_n` on `Fin n` (`main.tex:284,416`):
- stem edges `j → j + 1` for `0 ≤ j < ⌈n/2⌉ - 2`,
- fan-out edges `(⌈n/2⌉ - 2) → j` for all petals `j ≥ ⌈n/2⌉ - 1`,
- return edges `j → 0` for all petals `j ≥ ⌈n/2⌉ - 1`. -/
def worstBestDigraph (n : ℕ) : Digraph (Fin n) where
  Adj u v :=
    (u.val + 1 < stemLen n ∧ v.val = u.val + 1) ∨
    (u.val + 1 = stemLen n ∧ stemLen n ≤ v.val) ∨
    (stemLen n ≤ u.val ∧ v.val = 0)

private theorem worstBestDigraph_reach_stem {n : ℕ} (hn : 3 ≤ n) {a b : ℕ}
    (hab : a ≤ b) (hb : b < stemLen n) :
    Relation.ReflTransGen (worstBestDigraph n).Adj ⟨a, by simp [stemLen] at hb ⊢; omega⟩
      ⟨b, by simp [stemLen] at hb ⊢; omega⟩ := by
  suffices ∀ d : ℕ, (hd : a + d < stemLen n) →
      Relation.ReflTransGen (worstBestDigraph n).Adj ⟨a, by simp [stemLen] at hd ⊢; omega⟩
        ⟨a + d, by simp [stemLen] at hd ⊢; omega⟩ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    exact this d hb
  intro d
  induction d with
  | zero => intro _; exact Relation.ReflTransGen.refl
  | succ d ih =>
    intro hd
    have hprev := ih (by omega)
    have hadj : (worstBestDigraph n).Adj
        ⟨a + d, by simp [stemLen] at hd ⊢; omega⟩
        ⟨a + (d + 1), by simp [stemLen] at hd ⊢; omega⟩ := by
      left
      exact ⟨by dsimp; omega, by dsimp; omega⟩
    exact hprev.tail hadj

/-- The petal-stem digraph `worstBestDigraph n` is strongly connected for every `n ≥ 3`. -/
theorem worstBestDigraph_stronglyConnected {n : ℕ} (hn : 3 ≤ n) :
    IsStronglyConnected (worstBestDigraph n) := by
  have hk_pos : 1 ≤ stemLen n := by simp [stemLen]; omega
  have hk_lt : stemLen n < n := by simp [stemLen]; omega
  let v0 : Fin n := ⟨0, by omega⟩
  let vEnd : Fin n := ⟨stemLen n - 1, by omega⟩
  let vPetal : Fin n := ⟨stemLen n, hk_lt⟩
  have hto0 : ∀ u : Fin n, Relation.ReflTransGen (worstBestDigraph n).Adj u v0 := by
    intro u
    by_cases hu : u.val < stemLen n
    · have h1 : Relation.ReflTransGen (worstBestDigraph n).Adj u vEnd := by
        simpa [vEnd] using worstBestDigraph_reach_stem hn (a := u.val) (b := stemLen n - 1)
          (by omega) (by omega)
      have h2 : (worstBestDigraph n).Adj vEnd vPetal := by
        right; left
        exact ⟨by simp [vEnd]; omega, le_rfl⟩
      have h3 : (worstBestDigraph n).Adj vPetal v0 := by
        right; right
        exact ⟨le_rfl, rfl⟩
      exact (h1.tail h2).tail h3
    · have h1 : (worstBestDigraph n).Adj u v0 := by
        right; right
        exact ⟨by omega, rfl⟩
      exact Relation.ReflTransGen.single h1
  have hfrom0 : ∀ v : Fin n, Relation.ReflTransGen (worstBestDigraph n).Adj v0 v := by
    intro v
    by_cases hv : v.val < stemLen n
    · simpa [v0] using worstBestDigraph_reach_stem hn (a := 0) (b := v.val) (Nat.zero_le _) hv
    · have h1 : Relation.ReflTransGen (worstBestDigraph n).Adj v0 vEnd := by
        simpa [v0, vEnd] using worstBestDigraph_reach_stem hn (a := 0) (b := stemLen n - 1)
          (Nat.zero_le _) (by omega)
      have h2 : (worstBestDigraph n).Adj vEnd v := by
        right; left
        exact ⟨by simp [vEnd]; omega, by omega⟩
      exact h1.tail h2
  rw [isStronglyConnected_iff]
  intro u v
  exact (hto0 u).trans (hfrom0 v)

/-- Stem-progress potential `Φ(x) = x + 1` on stem vertices and `0` on petals. -/
private def stemPotential (n : ℕ) (x : Fin n) : ℕ :=
  if x.val < stemLen n then x.val + 1 else 0

private theorem stemPotential_le_add_length {n : ℕ} {u x : Fin n}
    (w : ArrowWalk (worstBestDigraph n).AdjHom u x) :
    stemPotential n x ≤ stemPotential n u + w.length := by
  induction w with
  | nil => simp
  | @cons y z p e ih =>
    have he : (worstBestDigraph n).Adj y z := e.down
    change stemPotential n z ≤ stemPotential n u + (ArrowWalk.length p + 1)
    rcases he with ⟨hy, hz⟩ | ⟨hy, hz⟩ | ⟨hy, hz⟩
    · have hy_lt : y.val < stemLen n := by omega
      have hz_lt : z.val < stemLen n := by omega
      simp only [stemPotential, hy_lt, hz_lt, ↓reduceIte] at ih ⊢
      omega
    · have hz_nlt : ¬ z.val < stemLen n := by omega
      simp only [stemPotential, hz_nlt, ↓reduceIte]
      omega
    · have hy_nlt : ¬ y.val < stemLen n := by omega
      by_cases hz_lt : z.val < stemLen n
      · simp only [stemPotential, hy_nlt, hz_lt, ↓reduceIte] at ih ⊢
        omega
      · simp only [stemPotential, hz_lt, ↓reduceIte]
        omega

/-- Every pair of distinct petals in `D_n` has directed distance at least `⌈n / 2⌉`
(`main.tex:420`). -/
theorem dirDist_worstBestDigraph_petal_ge {n : ℕ} (hn : 3 ≤ n) {u v : Fin n}
    (hu : (n + 1) / 2 - 1 ≤ u.val) (hv : (n + 1) / 2 - 1 ≤ v.val) (hne : u ≠ v) :
    (n + 1) / 2 ≤ dirDist (worstBestDigraph n) u v := by
  obtain ⟨w, hw⟩ := exists_arrowWalk_length_eq_dirDist
    ((isStronglyConnected_iff (worstBestDigraph n)).mp (worstBestDigraph_stronglyConnected hn) u v)
  rw [← hw]
  cases w with
  | nil => exact (hne rfl).elim
  | @cons y _ p e =>
    have he : (worstBestDigraph n).Adj y v := e.down
    have hy_eq : y.val + 1 = stemLen n := by
      rcases he with ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
      · simp only [stemLen] at h1; omega
      · exact h1
      · simp only [stemLen] at h2 ⊢; omega
    have hpot := stemPotential_le_add_length p
    have hy_lt : y.val < stemLen n := by omega
    have hu_nlt : ¬ u.val < stemLen n := by simp only [stemLen]; omega
    simp only [stemPotential, hy_lt, hu_nlt, ↓reduceIte] at hpot
    change (n + 1) / 2 ≤ ArrowWalk.length p + 1
    simp only [stemLen] at hy_eq
    omega

/-- Exact best-ordering communication time on `D_n`: `T_min(D_n) = ⌊n/2⌋ · ⌈n/2⌉`
(`main.tex:416-420`). -/
theorem dirMinCommTime_worstBestDigraph {n : ℕ} (hn : 3 ≤ n) :
    dirMinCommTime (worstBestDigraph n) = (n / 2) * ((n + 1) / 2) := by
  have hub : dirMinCommTime (worstBestDigraph n) ≤ (n / 2) * ((n + 1) / 2) := by
    simpa [Fintype.card_fin] using
      dirMinCommTime_le_half_mul_ceil (worstBestDigraph_stronglyConnected hn)
        (by rw [Fintype.card_fin]; omega)
  have hlb : (n / 2) * ((n + 1) / 2) ≤ dirMinCommTime (worstBestDigraph n) := by
    obtain ⟨π₀, hπ₀⟩ := exists_dirCommTime_eq_dirMinCommTime (worstBestDigraph n)
    let π : Fin n ≃ Fin n := π₀.trans (finCongr (Fintype.card_fin n))
    have hπ : dirCommTime (worstBestDigraph n) π = dirMinCommTime (worstBestDigraph n) := by
      rw [← hπ₀]
      exact dirCommTime_finCongr (Fintype.card_fin n) (worstBestDigraph n) π₀
    rw [← hπ]
    -- Let `P` be the set of ordering positions occupied by petals of `D_n`.
    let P : Finset (Fin n) :=
      Finset.univ.filter (fun i : Fin n ↦ stemLen n ≤ (π.symm i).val)
    have hP_card : P.card = n / 2 + 1 := by
      have hbij : P.card = (Finset.univ : Finset (Fin (n / 2 + 1))).card := by
        refine Finset.card_bij
          (fun (i : Fin n) (hi : i ∈ P) ↦
            (⟨(π.symm i).val - stemLen n, by
              simp only [stemLen]
              omega⟩ : Fin (n / 2 + 1))) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a ha b hb hab
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          have hval := congrArg Fin.val hab
          dsimp at hval
          have hsymm : π.symm a = π.symm b := Fin.ext (by omega)
          exact π.symm.injective hsymm
        · intro k _
          let v : Fin n := ⟨stemLen n + k.val, by simp [stemLen]; omega⟩
          refine ⟨π v, ?_, ?_⟩
          · simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
            dsimp [v]; omega
          · ext
            simp only [Equiv.symm_apply_apply]
            dsimp [v]; omega
      simpa using hbij
    let pos : Fin (n / 2 + 1) ↪o Fin n := P.orderEmbOfFin hP_card
    have hpos_mem : ∀ r : Fin (n / 2 + 1), pos r ∈ P := fun r ↦
      Finset.orderEmbOfFin_mem P hP_card r
    let I : Fin (n / 2) → Finset (Fin (n - 1)) := fun r ↦
      Finset.univ.filter (fun i : Fin (n - 1) ↦
        (pos ⟨r.val, by omega⟩).val ≤ i.val ∧ i.val < (pos ⟨r.val + 1, by omega⟩).val)
    have hI_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (n / 2))) I := by
      intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (⟨r₁.val + 1, by omega⟩ : Fin (n / 2 + 1)) ≤ ⟨r₂.val, by omega⟩ :=
          Fin.le_def.mpr (by dsimp; have := Fin.lt_def.mp hlt; omega)
        have hpos_le : (pos ⟨r₁.val + 1, by omega⟩).val ≤ (pos ⟨r₂.val, by omega⟩).val :=
          Fin.le_def.mp (pos.monotone hle)
        omega
      · have hle : (⟨r₂.val + 1, by omega⟩ : Fin (n / 2 + 1)) ≤ ⟨r₁.val, by omega⟩ :=
          Fin.le_def.mpr (by dsimp; have := Fin.lt_def.mp hgt; omega)
        have hpos_le : (pos ⟨r₂.val + 1, by omega⟩).val ≤ (pos ⟨r₁.val, by omega⟩).val :=
          Fin.le_def.mp (pos.monotone hle)
        omega
    have hI_ge : ∀ r : Fin (n / 2),
        (n + 1) / 2 ≤
          ∑ i ∈ I r,
            dirDist (worstBestDigraph n) (π.symm ⟨i.val, by omega⟩)
              (π.symm ⟨i.val + 1, by omega⟩) := by
      intro r
      let pA : Fin n := pos ⟨r.val, by omega⟩
      let pB : Fin n := pos ⟨r.val + 1, by omega⟩
      have hpAB_lt : pA < pB :=
        pos.strictMono (Fin.lt_def.mpr (by simp))
      have hpA_petal : (n + 1) / 2 - 1 ≤ (π.symm pA).val := by
        have hm := hpos_mem ⟨r.val, by omega⟩
        simpa [P, pA, stemLen] using hm
      have hpB_petal : (n + 1) / 2 - 1 ≤ (π.symm pB).val := by
        have hm := hpos_mem ⟨r.val + 1, by omega⟩
        simpa [P, pB, stemLen] using hm
      have hne_petals : π.symm pA ≠ π.symm pB := fun heq ↦
        ne_of_lt hpAB_lt (π.symm.injective heq)
      have hdist := dirDist_worstBestDigraph_petal_ge hn hpA_petal hpB_petal hne_petals
      have htri := dirDist_le_sum_filter (worstBestDigraph_stronglyConnected hn) π
        (a := pA.val) (b := pB.val) (le_of_lt (Fin.lt_def.mp hpAB_lt)) pB.isLt
      exact le_trans hdist htri
    rw [dirCommTime_eq_sum]
    calc
      (n / 2) * ((n + 1) / 2)
          = ∑ _r : Fin (n / 2), ((n + 1) / 2) := by simp
      _ ≤ ∑ r : Fin (n / 2),
            ∑ i ∈ I r,
              dirDist (worstBestDigraph n) (π.symm ⟨i.val, by omega⟩)
                (π.symm ⟨i.val + 1, by omega⟩) :=
            Finset.sum_le_sum fun r _ ↦ hI_ge r
      _ = ∑ i ∈ Finset.univ.biUnion I,
            dirDist (worstBestDigraph n) (π.symm ⟨i.val, by omega⟩)
              (π.symm ⟨i.val + 1, by omega⟩) :=
            (Finset.sum_biUnion hI_disj).symm
      _ ≤ ∑ i : Fin (n - 1),
            dirDist (worstBestDigraph n) (π.symm ⟨i.val, by omega⟩)
              (π.symm ⟨i.val + 1, by omega⟩) :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  exact le_antisymm hub hlb

/-- Concrete witness for Figure `fig:dircom2` (`main.tex:279`): on the `8`-node petal-stem digraph
`D_8`, the best ordering requires `4 × 4 = 16` communication steps. -/
theorem dirMinCommTime_worstBestDigraph_eight :
    dirMinCommTime (worstBestDigraph 8) = 16 := by
  simpa using dirMinCommTime_worstBestDigraph (n := 8) (by decide)

/-- **Proposition 2, Eq. `eq:gtworstbdir` (`main.tex:288-296`)**: For any `n ≥ 3` agents, the
maximum of `T_min(D)` over all strongly connected directed graphs `D` on `n` vertices equals
`⌊n / 2⌋ · ⌈n / 2⌉`. -/
theorem prop_worstdir_min {n : ℕ} (hn : 3 ≤ n) :
    IsGreatest
      {t : ℕ | ∃ D : Digraph (Fin n), IsStronglyConnected D ∧ dirMinCommTime D = t}
      (Nat.floor ((n : ℝ) / 2) * Nat.ceil ((n : ℝ) / 2)) ∧
    sSup {t : ℕ | ∃ D : Digraph (Fin n), IsStronglyConnected D ∧ dirMinCommTime D = t} =
      Nat.floor ((n : ℝ) / 2) * Nat.ceil ((n : ℝ) / 2) := by
  rw [nat_floor_div_two_mul_ceil_div_two]
  let S : Set ℕ :=
    {t : ℕ | ∃ D : Digraph (Fin n), IsStronglyConnected D ∧ dirMinCommTime D = t}
  have hmem : (n / 2) * ((n + 1) / 2) ∈ S :=
    ⟨worstBestDigraph n, worstBestDigraph_stronglyConnected hn,
      dirMinCommTime_worstBestDigraph hn⟩
  have hub : ∀ t ∈ S, t ≤ (n / 2) * ((n + 1) / 2) := by
    rintro _ ⟨D, hD, rfl⟩
    simpa [Fintype.card_fin] using
      dirMinCommTime_le_half_mul_ceil hD (by rw [Fintype.card_fin]; omega)
  have hgr : IsGreatest S ((n / 2) * ((n + 1) / 2)) := ⟨hmem, hub⟩
  exact ⟨hgr, hgr.csSup_eq⟩

/-- **Proposition 2, Eq. `eq:gtworstwdir` (`main.tex:288-296`)**: For any `n ≥ 3` agents, the
maximum of `T_max(D)` over all strongly connected directed graphs `D` on `n` vertices equals
`(n - 1)^2`. -/
theorem prop_worstdir_max {n : ℕ} (hn : 3 ≤ n) :
    IsGreatest
      {t : ℕ | ∃ D : Digraph (Fin n), IsStronglyConnected D ∧ dirMaxCommTime D = t}
      ((n - 1) ^ 2) ∧
    sSup {t : ℕ | ∃ D : Digraph (Fin n), IsStronglyConnected D ∧ dirMaxCommTime D = t} =
      (n - 1) ^ 2 := by
  let S : Set ℕ :=
    {t : ℕ | ∃ D : Digraph (Fin n), IsStronglyConnected D ∧ dirMaxCommTime D = t}
  have hmem : (n - 1) ^ 2 ∈ S :=
    ⟨dirCycle n, dirCycle_stronglyConnected (by omega), dirMaxCommTime_dirCycle (by omega)⟩
  have hub : ∀ t ∈ S, t ≤ (n - 1) ^ 2 := by
    rintro _ ⟨D, hD, rfl⟩
    simpa [Fintype.card_fin] using dirMaxCommTime_le_sq_sub_one hD
  have hgr : IsGreatest S ((n - 1) ^ 2) := ⟨hmem, hub⟩
  exact ⟨hgr, hgr.csSup_eq⟩

/-- **Proposition 2 (`prop:worstdir`, `main.tex:288-296`)**: Combined best- and worst-ordering
communication-time guarantees over strongly connected directed graphs on `n ≥ 3` agents. -/
theorem prop_worstdir {n : ℕ} (hn : 3 ≤ n) :
    (IsGreatest
        {t : ℕ | ∃ D : Digraph (Fin n), IsStronglyConnected D ∧ dirMinCommTime D = t}
        (Nat.floor ((n : ℝ) / 2) * Nat.ceil ((n : ℝ) / 2)) ∧
      sSup {t : ℕ | ∃ D : Digraph (Fin n), IsStronglyConnected D ∧ dirMinCommTime D = t} =
        Nat.floor ((n : ℝ) / 2) * Nat.ceil ((n : ℝ) / 2)) ∧
    (IsGreatest
        {t : ℕ | ∃ D : Digraph (Fin n), IsStronglyConnected D ∧ dirMaxCommTime D = t}
        ((n - 1) ^ 2) ∧
      sSup {t : ℕ | ∃ D : Digraph (Fin n), IsStronglyConnected D ∧ dirMaxCommTime D = t} =
        (n - 1) ^ 2) :=
  ⟨prop_worstdir_min hn, prop_worstdir_max hn⟩

end DirectedBestLower

end Papers.arxiv_2111_09154
